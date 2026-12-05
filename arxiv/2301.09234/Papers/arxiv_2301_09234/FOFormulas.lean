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

public import Papers.arxiv_2301_09234.FOBands
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# First-Order Combinators, Block/Chain Predicates, and Base-Case Regularity

This module defines the annotated rectangle alphabet `RectAlpha Γ H R`, builds reusable
first-order word-formula combinators (named calls, bounded counting, relativized Hintikka
formulas, singly/doubly marked regularity), and defines the semantic and FO-formula layers for
Colcombet blocks, cuts, maximal runs, long chains, `Fixed` boundary blocks, external level-`0`
positions, pulled-back 2D interpretation relations, and exact finite-output base cases.

## Main definitions

* `Papers.arxiv_2301_09234.RectAlpha`, `maxChains`, `maxExt`: rectangle alphabet and bounds.
* `Papers.arxiv_2301_09234.finCard`: classical cardinality of a predicate on `Fin n`.
* `Papers.arxiv_2301_09234.wfCall1`, `wfCall2`, `wfCall3`, `wfCall4`, `wfConj`, `wfFinConj`,
  `wfFinsetDisj`: named-variable FO combinators.
* `Papers.arxiv_2301_09234.wfCountLt`, `wfCountLe`, `wfCountGtLe`, `wfHasBefore`, `wfNthPred`,
  `wfCardGe`, `wfCardEq`: bounded FO counting combinators.
* `Papers.arxiv_2301_09234.wfRelHintikka1`, `wfRelHintikka2`: relativized rank-`q` Hintikka
  formulas on subword intervals `[a, b]`.
* `Papers.arxiv_2301_09234.SameBlock`, `BlockStart`, `BlockEnd`, `UnionAt`, `CutAt`, `GoodAt`,
  `RunStartAt`, `RunEndAt`, `LongChainSpan`, `LongChainStart`, `ChainBounds`, `InMarginBlock`,
  `FixedSide`, `ExtAt`, `ExtNth`, `InChainAt`, `InCurInt`, `InRectDom`.

## Main results

* `Papers.arxiv_2301_09234.isRegular_markAt_of_formula1`, `isRegular_markAt2_of_fo`: unary and
  binary FO formulas define regular languages on singly and doubly marked words.
* `Papers.arxiv_2301_09234.isRegular_exactOutput`: exact finite output matching in base case
  `N = 0` is regular.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

/-! ## Rectangle alphabet, classical `finCard`, and named-variable FO combinators -/

/-- Annotated word alphabet for `R` rectangles over `H` Colcombet levels plus `4` endpoint marks
`(lo₁, lo₂, hi₁, hi₂)`. -/
abbrev RectAlpha (Γ : Type*) (H R : ℕ) : Type _ :=
  Γ × Fin H × (Fin R → Bool × Bool) × (Fin 4 → Bool)

/-- Upper bound on the number of active long chains at step `(H, R, C)`. -/
@[expose] def maxChains (H R C : ℕ) : ℕ := H * (6 * R * C + 4)

theorem maxChains_eq (H R C : ℕ) : maxChains H R C = H * (6 * R * C + 4) := rfl

/-- Upper bound on the number of external level-`0` positions at step `(R, C)`. -/
@[expose] def maxExt (R C : ℕ) : ℕ := 2 * R * C

theorem maxExt_eq (R C : ℕ) : maxExt R C = 2 * R * C := rfl

/-- Classical cardinality of `{ z : Fin n | P z }`, avoiding `DecidablePred` mismatches. -/
@[expose] noncomputable def finCard {n : ℕ} (P : Fin n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

theorem finCard_eq_filter_card {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    finCard P = (Finset.univ.filter P).card := by
  classical
  unfold finCard
  congr 1
  ext z
  simp

theorem finCard_congr {n : ℕ} {P Q : Fin n → Prop} (h : ∀ z, P z ↔ Q z) :
    finCard P = finCard Q := by
  classical
  simp only [finCard]
  congr 1
  ext z
  simp [h]

/-- Call a 1-free-variable formula at term `t₀`. -/
def wfCall1 {A α : Type*} {n : ℕ} (φ : (wordLanguage A).Formula (Fin 1))
    (t₀ : (wordLanguage A).Term (α ⊕ Fin n)) : (wordLanguage A).BoundedFormula α n :=
  wfSubstFormula ![t₀] φ

/-- Call a 2-free-variable formula at terms `(t₀, t₁)`. -/
def wfCall2 {A α : Type*} {n : ℕ} (φ : (wordLanguage A).Formula (Fin 2))
    (t₀ t₁ : (wordLanguage A).Term (α ⊕ Fin n)) : (wordLanguage A).BoundedFormula α n :=
  wfSubstFormula ![t₀, t₁] φ

/-- Call a 3-free-variable formula at terms `(t₀, t₁, t₂)`. -/
def wfCall3 {A α : Type*} {n : ℕ} (φ : (wordLanguage A).Formula (Fin 3))
    (t₀ t₁ t₂ : (wordLanguage A).Term (α ⊕ Fin n)) : (wordLanguage A).BoundedFormula α n :=
  wfSubstFormula ![t₀, t₁, t₂] φ

/-- Call a 4-free-variable formula at terms `(t₀, t₁, t₂, t₃)`. -/
def wfCall4 {A α : Type*} {n : ℕ} (φ : (wordLanguage A).Formula (Fin 4))
    (t₀ t₁ t₂ t₃ : (wordLanguage A).Term (α ⊕ Fin n)) : (wordLanguage A).BoundedFormula α n :=
  wfSubstFormula ![t₀, t₁, t₂, t₃] φ

@[simp] theorem wfEval_wfCall1 {A α : Type*} {n : ℕ} (w : List A)
    (φ : (wordLanguage A).Formula (Fin 1)) (t₀ : (wordLanguage A).Term (α ⊕ Fin n))
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfCall1 φ t₀) v xs ↔ wfSat w φ ![wfTermEval w t₀ v xs] := by
  simp only [wfCall1, wfEval_wfSubstFormula]
  exact (congrArg (wfSat w φ) (funext fun i => by fin_cases i; rfl)).to_iff

@[simp] theorem wfEval_wfCall2 {A α : Type*} {n : ℕ} (w : List A)
    (φ : (wordLanguage A).Formula (Fin 2)) (t₀ t₁ : (wordLanguage A).Term (α ⊕ Fin n))
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfCall2 φ t₀ t₁) v xs ↔
      wfSat w φ ![wfTermEval w t₀ v xs, wfTermEval w t₁ v xs] := by
  simp only [wfCall2, wfEval_wfSubstFormula]
  exact (congrArg (wfSat w φ) (funext fun i => by fin_cases i <;> rfl)).to_iff

@[simp] theorem wfEval_wfCall3 {A α : Type*} {n : ℕ} (w : List A)
    (φ : (wordLanguage A).Formula (Fin 3)) (t₀ t₁ t₂ : (wordLanguage A).Term (α ⊕ Fin n))
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfCall3 φ t₀ t₁ t₂) v xs ↔
      wfSat w φ ![wfTermEval w t₀ v xs, wfTermEval w t₁ v xs, wfTermEval w t₂ v xs] := by
  simp only [wfCall3, wfEval_wfSubstFormula]
  exact (congrArg (wfSat w φ) (funext fun i => by fin_cases i <;> rfl)).to_iff

@[simp] theorem wfEval_wfCall4 {A α : Type*} {n : ℕ} (w : List A)
    (φ : (wordLanguage A).Formula (Fin 4)) (t₀ t₁ t₂ t₃ : (wordLanguage A).Term (α ⊕ Fin n))
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfCall4 φ t₀ t₁ t₂ t₃) v xs ↔
      wfSat w φ ![wfTermEval w t₀ v xs, wfTermEval w t₁ v xs,
        wfTermEval w t₂ v xs, wfTermEval w t₃ v xs] := by
  simp only [wfCall4, wfEval_wfSubstFormula]
  exact (congrArg (wfSat w φ) (funext fun i => by fin_cases i <;> rfl)).to_iff

/-- Conjunction of a finite list of bounded formulas. -/
def wfConj {A α : Type*} {n : ℕ} :
    List ((wordLanguage A).BoundedFormula α n) → (wordLanguage A).BoundedFormula α n
  | [] => ⊤
  | φ :: rest => φ ⊓ wfConj rest

@[simp] theorem wfEval_wfConj {A α : Type*} {n : ℕ} (w : List A)
    (l : List ((wordLanguage A).BoundedFormula α n))
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfConj l) v xs ↔ ∀ φ ∈ l, wfEval w φ v xs := by
  induction l with
  | nil => simp [wfConj]
  | cons φ rest ih => simp [wfConj, ih]

/-- Conjunction of a finitely indexed family of bounded formulas. -/
noncomputable def wfFinConj {A α ι : Type*} {n : ℕ} [Fintype ι]
    (f : ι → (wordLanguage A).BoundedFormula α n) : (wordLanguage A).BoundedFormula α n :=
  wfConj ((Finset.univ : Finset ι).toList.map f)

@[simp] theorem wfEval_wfFinConj {A α ι : Type*} {n : ℕ} [Fintype ι] (w : List A)
    (f : ι → (wordLanguage A).BoundedFormula α n)
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfFinConj f) v xs ↔ ∀ i : ι, wfEval w (f i) v xs := by
  simp [wfFinConj]

/-- Finite disjunction over a `Finset ι`. -/
noncomputable def wfFinsetDisj {A α ι : Type*} {n : ℕ}
    (S : Finset ι) (f : ι → (wordLanguage A).BoundedFormula α n) :
    (wordLanguage A).BoundedFormula α n :=
  wfDisj (S.toList.map f)

@[simp] theorem wfEval_wfFinsetDisj {A α ι : Type*} {n : ℕ} (w : List A)
    (S : Finset ι) (f : ι → (wordLanguage A).BoundedFormula α n)
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfFinsetDisj S f) v xs ↔ ∃ i ∈ S, wfEval w (f i) v xs := by
  simp [wfFinsetDisj]

private theorem snoc1_zero {α : Type*} (a : α) :
    Fin.snoc (α := fun _ => α) Fin.elim0 a 0 = a := by
  simp [Fin.snoc]

private theorem snoc2_zero {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 0 = a := by
  simp [Fin.snoc]

private theorem snoc2_one {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 1 = b := by
  simp [Fin.snoc]

private theorem vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private theorem vec4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl

private theorem vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

/-- Every unary formula `φ : Formula (Fin 1)` defines a regular language on `Marked A`. -/
theorem isRegular_markAt_of_formula1 {A : Type*} [Finite A]
    (φ : (wordLanguage A).Formula (Fin 1)) :
    Language.IsRegular { u : List (Marked A) |
      ∃ j : Fin u.length, u[j].isRight = true ∧
        wfSat (unmark u) φ ![j.cast (by simp [unmark])] } := by
  have h := isRegular_markAt_of_fo (Γ := A) (wfCall1 φ (wfBVar (0 : Fin 1)))
  have heq : { u : List (Marked A) |
      ∃ j : Fin u.length, u[j].isRight = true ∧
        wfSat (unmark u) φ ![j.cast (by simp [unmark_eq_map])] } =
      { u : List (Marked A) |
        ∃ j : Fin u.length, u[j].isRight = true ∧
          wfEval (unmark u) (wfCall1 φ (wfBVar (0 : Fin 1))) Empty.elim
            (fun _ => j.cast (by simp [unmark_eq_map])) } := by
    ext u
    refine exists_congr fun j => and_congr_right fun _ => ?_
    simp only [wfEval_wfCall1, wfTermEval_wfBVar]
  rw [heq]
  exact h

/-- Every binary formula `φ : Formula (Fin 2)` (arguments `(tPos, i)`) defines a regular language
on doubly marked words `Marked (Marked A)` where outer `Sum.inr` marks `i` and inner `Sum.inr`
marks `tPos`. -/
theorem isRegular_markAt2_of_fo {A : Type*} [Finite A]
    (φ : (wordLanguage A).Formula (Fin 2)) :
    Language.IsRegular { u : List (Marked (Marked A)) |
      ∃ tPos i : Fin u.length,
        (Sum.elim id id u[tPos]).isRight = true ∧
        u[i].isRight = true ∧
        wfSat (unmark (unmark u)) φ
          ![tPos.cast (by simp [unmark]), i.cast (by simp [unmark])] } := by
  have _ := Fintype.ofFinite A
  let unm2 : Marked (Marked A) → A := fun x => Sum.elim id id (Sum.elim id id x)
  let ψ : (wordLanguage (Marked (Marked A))).Sentence :=
    ∃' (wfLetterPred (fun c => (Sum.elim id id c).isRight) (wfBVar 0) ⊓
      ∃' (wfLetterPred Sum.isRight (wfBVar 1) ⊓
        wfPullback unm2 (wfCall2 φ (wfBVar 0) (wfBVar 1))))
  refine isRegular_of_wfSat_sentence ψ fun u => ?_
  rw [wfSat_iff_wfEval]
  change (∃ tPos i : Fin u.length, _) ↔ wfEval u ψ Empty.elim Fin.elim0
  simp only [ψ, wfEval_ex, wfEval_inf, wfEval_wfLetterPred, wfTermEval_wfBVar,
    snoc1_zero, snoc2_one]
  refine exists_congr fun tPos => ?_
  rw [exists_and_left]
  refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ => ?_
  rw [wfEval_wfPullback unm2 u (wfCall2 φ (wfBVar 0) (wfBVar 1))]
  simp only [wfEval_wfCall2, wfTermEval_wfBVar, snoc2_zero, snoc2_one]
  have hmap : u.map unm2 = unmark (unmark u) := by
    simp [unmark_eq_map, unm2, List.map_map, Function.comp_def]
  have hcast : ∀ (v₁ : Fin 2 → Fin (u.map unm2).length)
      (v₂ : Fin 2 → Fin (unmark (unmark u)).length),
      (∀ k, (v₁ k).1 = (v₂ k).1) →
      (wfSat (u.map unm2) φ v₁ ↔ wfSat (unmark (unmark u)) φ v₂) := by
    intro v₁ v₂ hveq
    revert v₁ hveq
    rw [hmap]
    intro v₁ hveq
    exact (congrArg (wfSat (unmark (unmark u)) φ) (funext fun k => Fin.ext (hveq k))).to_iff
  exact (hcast _ _ fun k => by fin_cases k <;> rfl).symm

/-! ## Bounded counting combinators in FO -/

/-- `wfCountLt P k` (free vars `(a, b)`): at least `k` positions `z` with `a ≤ z < b ∧ P(z)`. -/
def wfCountLt {A : Type*} (P : (wordLanguage A).Formula (Fin 1)) :
    ℕ → (wordLanguage A).Formula (Fin 2)
  | 0 => ⊤
  | k + 1 =>
    ∃' (wfLe (wfVar 0) (wfBVar 0) ⊓ wfLt (wfBVar 0) (wfVar 1) ⊓
      wfCall1 P (wfBVar 0) ⊓ wfCall2 (wfCountLt P k) (wfVar 0) (wfBVar 0))

theorem wfSat_wfCountLt {A : Type*} (w : List A) (P : (wordLanguage A).Formula (Fin 1)) :
    ∀ (k : ℕ) (a b : Fin w.length),
      wfSat w (wfCountLt P k) ![a, b] ↔
        k ≤ finCard fun z : Fin w.length => a ≤ z ∧ z < b ∧ wfSat w P ![z]
  | 0, a, b => by simp [wfCountLt, wfSat_iff_wfEval]
  | k + 1, a, b => by
    classical
    rw [wfSat_iff_wfEval, finCard_eq_filter_card]
    simp only [wfCountLt, wfEval_ex, wfEval_inf, wfEval_wfLe, wfEval_wfLt,
      wfEval_wfCall1, wfEval_wfCall2, wfTermEval_wfVar, wfTermEval_wfBVar,
      Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨y, ⟨⟨⟨hay, hyb⟩, hPy⟩, hcnt⟩⟩
      have hk := (wfSat_wfCountLt w P k a y).1 hcnt
      rw [finCard_eq_filter_card] at hk
      let S₁ := Finset.univ.filter fun z : Fin w.length => a ≤ z ∧ z < y ∧ wfSat w P ![z]
      let S₂ := Finset.univ.filter fun z : Fin w.length => a ≤ z ∧ z < b ∧ wfSat w P ![z]
      change k ≤ S₁.card at hk
      change k + 1 ≤ S₂.card
      have hsub : insert y S₁ ⊆ S₂ := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz1
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hay, hyb, hPy⟩
        · rcases (Finset.mem_filter.1 hz1).2 with ⟨haz, hzy, hPz⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, haz, lt_trans hzy hyb, hPz⟩
      have hnot : y ∉ S₁ := fun h => lt_irrefl y (Finset.mem_filter.1 h).2.2.1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hcard
      omega
    · intro hcard
      let S₂ := Finset.univ.filter fun z : Fin w.length => a ≤ z ∧ z < b ∧ wfSat w P ![z]
      change k + 1 ≤ S₂.card at hcard
      have hne : S₂.Nonempty := Finset.card_pos.1 (by omega)
      let y := S₂.max' hne
      have hy_mem : y ∈ S₂ := Finset.max'_mem S₂ hne
      rcases (Finset.mem_filter.1 hy_mem).2 with ⟨hay, hyb, hPy⟩
      refine ⟨y, ⟨⟨⟨hay, hyb⟩, hPy⟩, (wfSat_wfCountLt w P k a y).2 ?_⟩⟩
      rw [finCard_eq_filter_card]
      let S₁ := Finset.univ.filter fun z : Fin w.length => a ≤ z ∧ z < y ∧ wfSat w P ![z]
      change k ≤ S₁.card
      have hsub : S₂.erase y ⊆ S₁ := by
        intro z hz
        have hne_zy : z ≠ y := (Finset.mem_erase.1 hz).1
        have hz2 : z ∈ S₂ := (Finset.mem_erase.1 hz).2
        rcases (Finset.mem_filter.1 hz2).2 with ⟨haz, _, hPz⟩
        have hle : z ≤ y := Finset.le_max' S₂ z hz2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, haz, lt_of_le_of_ne hle hne_zy, hPz⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hy_mem] at hc
      omega

/-- `wfCountLe P k` (free vars `(a, b)`): at least `k` positions `z` with `a ≤ z ≤ b ∧ P(z)`. -/
def wfCountLe {A : Type*} (P : (wordLanguage A).Formula (Fin 1)) :
    ℕ → (wordLanguage A).Formula (Fin 2)
  | 0 => ⊤
  | k + 1 =>
    ∃' (wfLe (wfVar 0) (wfBVar 0) ⊓ wfLe (wfBVar 0) (wfVar 1) ⊓
      wfCall1 P (wfBVar 0) ⊓ wfCall2 (wfCountLt P k) (wfVar 0) (wfBVar 0))

theorem wfSat_wfCountLe {A : Type*} (w : List A) (P : (wordLanguage A).Formula (Fin 1))
    (k : ℕ) (a b : Fin w.length) :
    wfSat w (wfCountLe P k) ![a, b] ↔
      k ≤ finCard fun z : Fin w.length => a ≤ z ∧ z ≤ b ∧ wfSat w P ![z] := by
  classical
  cases k with
  | zero => simp [wfCountLe, wfSat_iff_wfEval]
  | succ k =>
    rw [wfSat_iff_wfEval, finCard_eq_filter_card]
    simp only [wfCountLe, wfEval_ex, wfEval_inf, wfEval_wfLe, wfEval_wfCall1, wfEval_wfCall2,
      wfTermEval_wfVar, wfTermEval_wfBVar, Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨y, ⟨⟨⟨hay, hyb⟩, hPy⟩, hcnt⟩⟩
      have hk := (wfSat_wfCountLt w P k a y).1 hcnt
      rw [finCard_eq_filter_card] at hk
      let S₁ := Finset.univ.filter fun z : Fin w.length => a ≤ z ∧ z < y ∧ wfSat w P ![z]
      let S₂ := Finset.univ.filter fun z : Fin w.length => a ≤ z ∧ z ≤ b ∧ wfSat w P ![z]
      change k ≤ S₁.card at hk
      change k + 1 ≤ S₂.card
      have hsub : insert y S₁ ⊆ S₂ := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz1
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hay, hyb, hPy⟩
        · rcases (Finset.mem_filter.1 hz1).2 with ⟨haz, hzy, hPz⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, haz, le_trans (le_of_lt hzy) hyb, hPz⟩
      have hnot : y ∉ S₁ := fun h => lt_irrefl y (Finset.mem_filter.1 h).2.2.1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      omega
    · intro hcard
      let S₂ := Finset.univ.filter fun z : Fin w.length => a ≤ z ∧ z ≤ b ∧ wfSat w P ![z]
      change k + 1 ≤ S₂.card at hcard
      have hne : S₂.Nonempty := Finset.card_pos.1 (by omega)
      let y := S₂.max' hne
      have hy_mem : y ∈ S₂ := Finset.max'_mem S₂ hne
      rcases (Finset.mem_filter.1 hy_mem).2 with ⟨hay, hyb, hPy⟩
      refine ⟨y, ⟨⟨⟨hay, hyb⟩, hPy⟩, (wfSat_wfCountLt w P k a y).2 ?_⟩⟩
      rw [finCard_eq_filter_card]
      let S₁ := Finset.univ.filter fun z : Fin w.length => a ≤ z ∧ z < y ∧ wfSat w P ![z]
      change k ≤ S₁.card
      have hsub : S₂.erase y ⊆ S₁ := by
        intro z hz
        have hne_zy : z ≠ y := (Finset.mem_erase.1 hz).1
        have hz2 : z ∈ S₂ := (Finset.mem_erase.1 hz).2
        rcases (Finset.mem_filter.1 hz2).2 with ⟨haz, _, hPz⟩
        have hle : z ≤ y := Finset.le_max' S₂ z hz2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, haz, lt_of_le_of_ne hle hne_zy, hPz⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hy_mem] at hc
      omega

/-- `wfCountGtLe P k` (free vars `(a, b)`): at least `k` positions `z` with `a < z ≤ b ∧ P(z)`. -/
def wfCountGtLe {A : Type*} (P : (wordLanguage A).Formula (Fin 1)) :
    ℕ → (wordLanguage A).Formula (Fin 2)
  | 0 => ⊤
  | k + 1 =>
    ∃' (wfLt (wfVar 0) (wfBVar 0) ⊓ wfLe (wfBVar 0) (wfVar 1) ⊓
      wfCall1 P (wfBVar 0) ⊓ wfCall2 (wfCountLe P (k + 1)) (wfBVar 0) (wfVar 1))

theorem wfSat_wfCountGtLe {A : Type*} (w : List A) (P : (wordLanguage A).Formula (Fin 1))
    (k : ℕ) (a b : Fin w.length) :
    wfSat w (wfCountGtLe P k) ![a, b] ↔
      k ≤ finCard fun z : Fin w.length => a < z ∧ z ≤ b ∧ wfSat w P ![z] := by
  classical
  cases k with
  | zero => simp [wfCountGtLe, wfSat_iff_wfEval]
  | succ k =>
    rw [wfSat_iff_wfEval, finCard_eq_filter_card]
    simp only [wfCountGtLe, wfEval_ex, wfEval_inf, wfEval_wfLt, wfEval_wfLe,
      wfEval_wfCall1, wfEval_wfCall2, wfTermEval_wfVar, wfTermEval_wfBVar,
      Fin.snoc_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    let S := Finset.univ.filter fun z : Fin w.length => a < z ∧ z ≤ b ∧ wfSat w P ![z]
    constructor
    · rintro ⟨y, ⟨⟨⟨hay, _⟩, _⟩, hcnt⟩⟩
      have hk := (wfSat_wfCountLe w P (k + 1) y b).1 hcnt
      rw [finCard_eq_filter_card] at hk
      let Sy := Finset.univ.filter fun z : Fin w.length => y ≤ z ∧ z ≤ b ∧ wfSat w P ![z]
      have hsub : Sy ⊆ S := by
        intro z hz
        rcases (Finset.mem_filter.1 hz).2 with ⟨hyz, hzb, hPz⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le hay hyz, hzb, hPz⟩
      exact le_trans hk (Finset.card_le_card hsub)
    · intro hcard
      change k + 1 ≤ S.card at hcard
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      let y := S.min' hne
      have hy_mem : y ∈ S := Finset.min'_mem S hne
      rcases (Finset.mem_filter.1 hy_mem).2 with ⟨hay, hyb, hPy⟩
      refine ⟨y, ⟨⟨⟨hay, hyb⟩, hPy⟩, (wfSat_wfCountLe w P (k + 1) y b).2 ?_⟩⟩
      rw [finCard_eq_filter_card]
      let Sy := Finset.univ.filter fun z : Fin w.length => y ≤ z ∧ z ≤ b ∧ wfSat w P ![z]
      have hsub : S ⊆ Sy := by
        intro z hz
        rcases (Finset.mem_filter.1 hz).2 with ⟨_, hzb, hPz⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.min'_le S z hz, hzb, hPz⟩
      exact le_trans hcard (Finset.card_le_card hsub)

/-- `wfHasBefore P c` (free var `x`): at least `c` positions `< x` satisfy `P`. -/
def wfHasBefore {A : Type*} (P : (wordLanguage A).Formula (Fin 1)) :
    ℕ → (wordLanguage A).Formula (Fin 1)
  | 0 => ⊤
  | c + 1 =>
    ∃' (wfLt (wfBVar 0) (wfVar 0) ⊓ wfCall1 P (wfBVar 0) ⊓ wfCall1 (wfHasBefore P c) (wfBVar 0))

theorem wfSat_wfHasBefore {A : Type*} (w : List A) (P : (wordLanguage A).Formula (Fin 1)) :
    ∀ (c : ℕ) (x : Fin w.length),
      wfSat w (wfHasBefore P c) ![x] ↔
        c ≤ finCard fun z : Fin w.length => z < x ∧ wfSat w P ![z]
  | 0, x => by simp [wfHasBefore, wfSat_iff_wfEval]
  | c + 1, x => by
    classical
    rw [wfSat_iff_wfEval, finCard_eq_filter_card]
    simp only [wfHasBefore, wfEval_ex, wfEval_inf, wfEval_wfLt, wfEval_wfCall1,
      wfTermEval_wfVar, wfTermEval_wfBVar, Fin.snoc_zero, Matrix.cons_val_zero]
    constructor
    · rintro ⟨y, ⟨hyx, hPy⟩, hcnt⟩
      have hc := (wfSat_wfHasBefore w P c y).1 hcnt
      rw [finCard_eq_filter_card] at hc
      let S₁ := Finset.univ.filter fun z : Fin w.length => z < y ∧ wfSat w P ![z]
      let S₂ := Finset.univ.filter fun z : Fin w.length => z < x ∧ wfSat w P ![z]
      change c ≤ S₁.card at hc
      change c + 1 ≤ S₂.card
      have hsub : insert y S₁ ⊆ S₂ := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz1
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hyx, hPy⟩
        · rcases (Finset.mem_filter.1 hz1).2 with ⟨hzy, hPz⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_trans hzy hyx, hPz⟩
      have hnot : y ∉ S₁ := fun h => lt_irrefl y (Finset.mem_filter.1 h).2.1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hcard
      omega
    · intro hcard
      let S₂ := Finset.univ.filter fun z : Fin w.length => z < x ∧ wfSat w P ![z]
      change c + 1 ≤ S₂.card at hcard
      have hne : S₂.Nonempty := Finset.card_pos.1 (by omega)
      let y := S₂.max' hne
      have hy_mem : y ∈ S₂ := Finset.max'_mem S₂ hne
      rcases (Finset.mem_filter.1 hy_mem).2 with ⟨hyx, hPy⟩
      refine ⟨y, ⟨hyx, hPy⟩, (wfSat_wfHasBefore w P c y).2 ?_⟩
      rw [finCard_eq_filter_card]
      let S₁ := Finset.univ.filter fun z : Fin w.length => z < y ∧ wfSat w P ![z]
      change c ≤ S₁.card
      have hsub : S₂.erase y ⊆ S₁ := by
        intro z hz
        have hne_zy : z ≠ y := (Finset.mem_erase.1 hz).1
        have hz2 : z ∈ S₂ := (Finset.mem_erase.1 hz).2
        have hPz : wfSat w P ![z] := (Finset.mem_filter.1 hz2).2.2
        exact Finset.mem_filter.2
          ⟨Finset.mem_univ _, lt_of_le_of_ne (Finset.le_max' S₂ z hz2) hne_zy, hPz⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hy_mem] at hc
      omega

/-- `wfNthPred P c` (free var `x`): `P(x)` holds and exactly `c` positions `< x` satisfy `P`. -/
def wfNthPred {A : Type*} (P : (wordLanguage A).Formula (Fin 1)) (c : ℕ) :
    (wordLanguage A).Formula (Fin 1) :=
  P ⊓ wfHasBefore P c ⊓ ∼(wfHasBefore P (c + 1))

theorem wfSat_wfNthPred {A : Type*} (w : List A) (P : (wordLanguage A).Formula (Fin 1))
    (c : ℕ) (x : Fin w.length) :
    wfSat w (wfNthPred P c) ![x] ↔
      wfSat w P ![x] ∧ finCard (fun z : Fin w.length => z < x ∧ wfSat w P ![z]) = c := by
  rw [wfSat_iff_wfEval]
  simp only [wfNthPred, wfEval_inf, wfEval_not]
  simp only [← wfSat_iff_wfEval, wfSat_wfHasBefore]
  rw [and_assoc]
  exact and_congr_right fun _ => by omega

/-- `wfCardGe P n`: at least `n` positions in the whole word satisfy `P`. -/
def wfCardGe {A : Type*} (P : (wordLanguage A).Formula (Fin 1)) : ℕ → (wordLanguage A).Sentence
  | 0 => ⊤
  | n + 1 => ∃' (wfCall1 P (wfBVar 0) ⊓ wfCall1 (wfHasBefore P n) (wfBVar 0))

theorem wfSat_wfCardGe {A : Type*} (w : List A) (P : (wordLanguage A).Formula (Fin 1))
    (n : ℕ) :
    wfSat w (wfCardGe P n) Empty.elim ↔
      n ≤ finCard fun z : Fin w.length => wfSat w P ![z] := by
  classical
  cases n with
  | zero => simp [wfCardGe, wfSat_iff_wfEval]
  | succ n =>
    rw [wfSat_iff_wfEval, finCard_eq_filter_card]
    simp only [wfCardGe, wfEval_ex, wfEval_inf, wfEval_wfCall1, wfTermEval_wfBVar, Fin.snoc_zero]
    let S := Finset.univ.filter fun z : Fin w.length => wfSat w P ![z]
    constructor
    · rintro ⟨y, hPy, hcnt⟩
      have hn := (wfSat_wfHasBefore w P n y).1 hcnt
      rw [finCard_eq_filter_card] at hn
      let Sy := Finset.univ.filter fun z : Fin w.length => z < y ∧ wfSat w P ![z]
      change n ≤ Sy.card at hn
      change n + 1 ≤ S.card
      have hsub : insert y Sy ⊆ S := by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hzy
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hPy⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hzy).2.2⟩
      have hnot : y ∉ Sy := fun h => lt_irrefl y (Finset.mem_filter.1 h).2.1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      omega
    · intro hcard
      change n + 1 ≤ S.card at hcard
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      let y := S.max' hne
      have hy_mem : y ∈ S := Finset.max'_mem S hne
      have hPy : wfSat w P ![y] := (Finset.mem_filter.1 hy_mem).2
      refine ⟨y, hPy, (wfSat_wfHasBefore w P n y).2 ?_⟩
      rw [finCard_eq_filter_card]
      let Sy := Finset.univ.filter fun z : Fin w.length => z < y ∧ wfSat w P ![z]
      change n ≤ Sy.card
      have hsub : S.erase y ⊆ Sy := by
        intro z hz
        have hne_zy : z ≠ y := (Finset.mem_erase.1 hz).1
        have hzS : z ∈ S := (Finset.mem_erase.1 hz).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          lt_of_le_of_ne (Finset.le_max' S z hzS) hne_zy, (Finset.mem_filter.1 hzS).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hy_mem] at hc
      omega

/-- `wfCardEq P n`: exactly `n` positions in the whole word satisfy `P`. -/
def wfCardEq {A : Type*} (P : (wordLanguage A).Formula (Fin 1)) (n : ℕ) :
    (wordLanguage A).Sentence :=
  wfCardGe P n ⊓ ∼(wfCardGe P (n + 1))

theorem wfSat_wfCardEq {A : Type*} (w : List A) (P : (wordLanguage A).Formula (Fin 1)) (n : ℕ) :
    wfSat w (wfCardEq P n) Empty.elim ↔
      finCard (fun z : Fin w.length => wfSat w P ![z]) = n := by
  rw [wfSat_iff_wfEval]
  simp only [wfCardEq, wfEval_inf, wfEval_not]
  simp only [← wfSat_iff_wfEval, wfSat_wfCardGe]
  omega

/-! ## Relativized Hintikka formulas on subword intervals `[a, b]` -/

/-- Relativized 1-pebble rank-`q` Hintikka formula on `(a, b, x)` pulled back along `π : A → Γ`. -/
noncomputable def wfRelHintikka1 {Γ A : Type*} [Finite Γ] [Fintype A] (π : A → Γ) {q : ℕ}
    (τ : RankType (wordLanguage Γ) q 1) : (wordLanguage A).Formula (Fin 3) :=
  let _ : Finite (Σ l, (wordLanguage Γ).Relations l) := inferInstance
  ∃' (wfEq (wfBVar 0) (wfVar 2) ⊓
    (wfPullback π (wfRelativizeRange (hintikka τ))).relabel
      (Sum.inl ∘ Fin.castAdd 1 : Fin 2 → Fin 3 ⊕ Fin 0))

theorem wfSat_wfRelHintikka1 {Γ A : Type*} [Finite Γ] [Fintype A] (π : A → Γ) {q : ℕ}
    (τ : RankType (wordLanguage Γ) q 1) (w : List A) {a b x : Fin w.length}
    (hax : a ≤ x) (hxb : x ≤ b) :
    let u := w.map π
    let sub := (u.drop a.1).take (b.1 + 1 - a.1)
    let x' : Fin sub.length := ⟨x.1 - a.1, by
      have hab : a.1 ≤ b.1 := le_trans hax hxb
      have hlen : sub.length = b.1 + 1 - a.1 := by
        dsimp only [sub, u]; rw [List.length_take, List.length_drop, List.length_map,
          Nat.min_eq_left]; omega
      have : x.1 ≤ b.1 := hxb
      have : a.1 ≤ x.1 := hax
      omega⟩
    wfSat w (wfRelHintikka1 π τ) ![a, b, x] ↔ wordRankType q sub ![x'] = τ := by
  intro u sub x'
  rw [wfSat_iff_wfEval]
  simp only [wfRelHintikka1, wfEval_ex, wfEval_inf, wfEval_wfEq, wfTermEval_wfBVar,
    wfTermEval_wfVar, snoc1_zero, vec3_two]
  let liftIdx : Fin sub.length → Fin u.length := fun i =>
    ⟨a.1 + i.1, by
      have hlen : sub.length = b.1 + 1 - a.1 := by
        dsimp only [sub, u]; rw [List.length_take, List.length_drop, List.length_map,
          Nat.min_eq_left]; omega
      have hi := i.2; have hb := b.2; simp only [u, List.length_map]; omega⟩
  have hrel_iff : ∀ z : Fin w.length, z = x →
      (wfEval w ((wfPullback π (wfRelativizeRange (hintikka τ))).relabel
          (Sum.inl ∘ Fin.castAdd 1 : Fin 2 → Fin 3 ⊕ Fin 0))
          ![a, b, x] (Fin.snoc Fin.elim0 z) ↔ wordRankType q sub ![x'] = τ) := by
    rintro z rfl
    have h1 : wfEval w ((wfPullback π (wfRelativizeRange (hintikka τ))).relabel
          (Sum.inl ∘ Fin.castAdd 1 : Fin 2 → Fin 3 ⊕ Fin 0))
          ![a, b, z] (Fin.snoc Fin.elim0 z) ↔
        wfEval w (wfPullback π (wfRelativizeRange (hintikka τ)))
          (![a, b, z] ∘ Fin.castAdd 1) (Fin.snoc Fin.elim0 z) := by
      let _ := wordStructure w
      rw [wfEval_iff_realize, wfEval_iff_realize, BoundedFormula.realize_relabel]
      have hfn : (Fin.snoc (α := fun _ => Fin w.length) Fin.elim0 z ∘ Fin.natAdd 0) =
          Fin.snoc Fin.elim0 z := funext fun i => by fin_cases i; rfl
      rw [hfn]
      rfl
    rw [h1, wfEval_wfPullback π w]
    have hv : (fun i : Fin 2 => ((![a, b, z] ∘ Fin.castAdd 1) i).cast (List.length_map π).symm) =
        (fun i : Fin 2 => if i = 0 then a.cast (List.length_map π).symm
          else b.cast (List.length_map π).symm) := by
      funext i; fin_cases i <;> rfl
    have hxs : (fun i : Fin 1 => (Fin.snoc (α := fun _ => Fin w.length) Fin.elim0 z i).cast
        (List.length_map π).symm) = liftIdx ∘ ![x'] := by
      funext i; fin_cases i; apply Fin.ext
      have : a.1 ≤ z.1 := hax
      simp [liftIdx, x', snoc1_zero]; omega
    rw [hv, hxs]
    have hrel := wfEval_wfRelativizeRange u (a := a.cast (List.length_map π).symm)
      (b := b.cast (List.length_map π).symm) (Fin.le_def.2 (le_trans hax hxb)) (hintikka τ) ![x']
    dsimp only at hrel
    refine hrel.trans ?_
    let _ := wordStructure sub
    rw [wfEval_iff_realize, Subsingleton.elim Empty.elim default, wordRankType_eq_rankType]
    exact realize_hintikka (M := Fin sub.length) τ ![x']
  constructor
  · rintro ⟨z, hz, hrel⟩
    exact (hrel_iff z hz).1 hrel
  · intro hrt
    exact ⟨x, rfl, (hrel_iff x rfl).2 hrt⟩

/-- Relativized 2-pebble rank-`q` Hintikka formula on `(a, b, x, y)` pulled back along `π`. -/
noncomputable def wfRelHintikka2 {Γ A : Type*} [Finite Γ] [Fintype A] (π : A → Γ) {q : ℕ}
    (τ : RankType (wordLanguage Γ) q 2) : (wordLanguage A).Formula (Fin 4) :=
  let _ : Finite (Σ l, (wordLanguage Γ).Relations l) := inferInstance
  ∃' (∃' (wfEq (wfBVar 0) (wfVar 2) ⊓ wfEq (wfBVar 1) (wfVar 3) ⊓
    (wfPullback π (wfRelativizeRange (hintikka τ))).relabel
      (Sum.inl ∘ Fin.castAdd 2 : Fin 2 → Fin 4 ⊕ Fin 0)))

theorem wfSat_wfRelHintikka2 {Γ A : Type*} [Finite Γ] [Fintype A] (π : A → Γ) {q : ℕ}
    (τ : RankType (wordLanguage Γ) q 2) (w : List A) {a b x y : Fin w.length}
    (hax : a ≤ x) (hxb : x ≤ b) (hay : a ≤ y) (hyb : y ≤ b) :
    let u := w.map π
    let sub := (u.drop a.1).take (b.1 + 1 - a.1)
    let x' : Fin sub.length := ⟨x.1 - a.1, by
      have hlen : sub.length = b.1 + 1 - a.1 := by
        dsimp only [sub, u]; rw [List.length_take, List.length_drop, List.length_map,
          Nat.min_eq_left]; omega
      have : a.1 ≤ x.1 := hax; have : x.1 ≤ b.1 := hxb; omega⟩
    let y' : Fin sub.length := ⟨y.1 - a.1, by
      have hlen : sub.length = b.1 + 1 - a.1 := by
        dsimp only [sub, u]; rw [List.length_take, List.length_drop, List.length_map,
          Nat.min_eq_left]; omega
      have : a.1 ≤ y.1 := hay; have : y.1 ≤ b.1 := hyb; omega⟩
    wfSat w (wfRelHintikka2 π τ) ![a, b, x, y] ↔ wordRankType q sub ![x', y'] = τ := by
  intro u sub x' y'
  rw [wfSat_iff_wfEval]
  simp only [wfRelHintikka2, wfEval_ex, wfEval_inf, wfEval_wfEq, wfTermEval_wfBVar,
    wfTermEval_wfVar, snoc2_zero, snoc2_one, vec4_two, vec4_three]
  let liftIdx : Fin sub.length → Fin u.length := fun i =>
    ⟨a.1 + i.1, by
      have hlen : sub.length = b.1 + 1 - a.1 := by
        dsimp only [sub, u]; rw [List.length_take, List.length_drop, List.length_map,
          Nat.min_eq_left]; omega
      have hi := i.2; have hb := b.2; simp only [u, List.length_map]; omega⟩
  have hrel_iff : ∀ z₁ z₂ : Fin w.length, z₁ = x → z₂ = y →
      (wfEval w ((wfPullback π (wfRelativizeRange (hintikka τ))).relabel
          (Sum.inl ∘ Fin.castAdd 2 : Fin 2 → Fin 4 ⊕ Fin 0))
          ![a, b, x, y] (Fin.snoc (Fin.snoc Fin.elim0 z₁) z₂) ↔
        wordRankType q sub ![x', y'] = τ) := by
    rintro z₁ z₂ rfl rfl
    have h1 : wfEval w ((wfPullback π (wfRelativizeRange (hintikka τ))).relabel
          (Sum.inl ∘ Fin.castAdd 2 : Fin 2 → Fin 4 ⊕ Fin 0))
          ![a, b, z₁, z₂] (Fin.snoc (Fin.snoc Fin.elim0 z₁) z₂) ↔
        wfEval w (wfPullback π (wfRelativizeRange (hintikka τ)))
          (![a, b, z₁, z₂] ∘ Fin.castAdd 2) (Fin.snoc (Fin.snoc Fin.elim0 z₁) z₂) := by
      let _ := wordStructure w
      rw [wfEval_iff_realize, wfEval_iff_realize, BoundedFormula.realize_relabel]
      have hfn : (Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc Fin.elim0 z₁) z₂ ∘
          Fin.natAdd 0) = Fin.snoc (Fin.snoc Fin.elim0 z₁) z₂ :=
        funext fun i => by fin_cases i <;> rfl
      rw [hfn]
      rfl
    rw [h1, wfEval_wfPullback π w]
    have hhv : (fun i : Fin 2 =>
        ((![a, b, z₁, z₂] ∘ Fin.castAdd 2) i).cast (List.length_map π).symm) =
        (fun i : Fin 2 => if i = 0 then a.cast (List.length_map π).symm
          else b.cast (List.length_map π).symm) := by
      funext i; fin_cases i <;> rfl
    have hhxs : (fun i : Fin 2 =>
        (Fin.snoc (α := fun _ => Fin w.length) (Fin.snoc Fin.elim0 z₁) z₂ i).cast
          (List.length_map π).symm) = liftIdx ∘ ![x', y'] := by
      funext i; fin_cases i <;> apply Fin.ext
      · have : a.1 ≤ z₁.1 := hax; simp [liftIdx, x', snoc1_zero]; omega
      · have : a.1 ≤ z₂.1 := hay; simp [liftIdx, y', snoc2_one]; omega
    rw [hhv, hhxs]
    have hrel := wfEval_wfRelativizeRange u (a := a.cast (List.length_map π).symm)
      (b := b.cast (List.length_map π).symm) (Fin.le_def.2 (le_trans hax hxb))
      (hintikka τ) ![x', y']
    dsimp only at hrel
    refine hrel.trans ?_
    let _ := wordStructure sub
    rw [wfEval_iff_realize, Subsingleton.elim Empty.elim default, wordRankType_eq_rankType]
    exact realize_hintikka (M := Fin sub.length) τ ![x', y']
  constructor
  · rintro ⟨z₁, z₂, ⟨hz₁, hz₂⟩, hrel⟩
    exact (hrel_iff z₁ z₂ hz₁ hz₂).1 hrel
  · intro hrt
    exact ⟨x, y, ⟨rfl, rfl⟩, (hrel_iff x y rfl rfl).2 hrt⟩

/-! ## Block, Cut, Run, Long-Chain, Fixed, and External predicates & FO formulas -/

/-- Two positions lie in the same Colcombet `L`-block (`0 ≤ L ≤ H`). -/
@[expose] def SameBlock {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (L : Fin (H + 1)) (x y : Fin w.length) : Prop :=
  ∀ z : Fin w.length, (x ≤ z ∧ z < y) ∨ (y ≤ z ∧ z < x) → (w[z].2.1).1 < L.1

theorem sameBlock_iff {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (L : Fin (H + 1)) (x y : Fin w.length) :
    SameBlock w L x y ↔
      ∀ z : Fin w.length, (x ≤ z ∧ z < y) ∨ (y ≤ z ∧ z < x) → (w[z].2.1).1 < L.1 := Iff.rfl

/-- `x` is the leftmost position of its `L`-block. -/
@[expose] def BlockStart {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (L : Fin (H + 1)) (x : Fin w.length) : Prop :=
  ∀ y : Fin w.length, y < x → ¬ SameBlock w L y x

theorem blockStart_iff {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (L : Fin (H + 1)) (x : Fin w.length) :
    BlockStart w L x ↔ ∀ y : Fin w.length, y < x → ¬ SameBlock w L y x := Iff.rfl

/-- `x` is the rightmost position of its `L`-block. -/
@[expose] def BlockEnd {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (L : Fin (H + 1)) (x : Fin w.length) : Prop :=
  ∀ y : Fin w.length, x < y → ¬ SameBlock w L x y

/-- FO formula for `SameBlock`. -/
noncomputable def wfSameBlock {Γ : Type*} [Fintype Γ] {H R : ℕ} (L : Fin (H + 1)) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  ∀' (((wfLe (wfVar 0) (wfBVar 0) ⊓ wfLt (wfBVar 0) (wfVar 1)) ⊔
       (wfLe (wfVar 1) (wfBVar 0) ⊓ wfLt (wfBVar 0) (wfVar 0))) ⟹
    wfLetterPred (fun c => decide (c.2.1.1 < L.1)) (wfBVar 0))

theorem wfSat_wfSameBlock {Γ : Type*} [Fintype Γ] {H R : ℕ} (L : Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    wfSat w (wfSameBlock L) ![x, y] ↔ SameBlock w L x y := by
  rw [wfSat_iff_wfEval]
  simp [wfSameBlock, SameBlock, Fin.snoc_zero]

/-- FO formula for `BlockStart`. -/
noncomputable def wfBlockStart {Γ : Type*} [Fintype Γ] {H R : ℕ} (L : Fin (H + 1)) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  ∀' (wfLt (wfBVar 0) (wfVar 0) ⟹ ∼(wfCall2 (wfSameBlock L) (wfBVar 0) (wfVar 0)))

theorem wfSat_wfBlockStart {Γ : Type*} [Fintype Γ] {H R : ℕ} (L : Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfBlockStart L) ![x] ↔ BlockStart w L x := by
  rw [wfSat_iff_wfEval]
  simp [wfBlockStart, BlockStart, wfSat_wfSameBlock, Fin.snoc_zero]

/-- FO formula for `BlockEnd`. -/
noncomputable def wfBlockEnd {Γ : Type*} [Fintype Γ] {H R : ℕ} (L : Fin (H + 1)) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  ∀' (wfLt (wfVar 0) (wfBVar 0) ⟹ ∼(wfCall2 (wfSameBlock L) (wfVar 0) (wfBVar 0)))

theorem wfSat_wfBlockEnd {Γ : Type*} [Fintype Γ] {H R : ℕ} (L : Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfBlockEnd L) ![x] ↔ BlockEnd w L x := by
  rw [wfSat_iff_wfEval]
  simp [wfBlockEnd, BlockEnd, wfSat_wfSameBlock, Fin.snoc_zero]

/-- Position `x` belongs to some rectangle side of level `k.succ` (`1 ≤ k + 1 ≤ H`). -/
@[expose] def UnionAt {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (k : Fin H) (x : Fin w.length) : Prop :=
  ∃ r : Fin R, (lvl₁ r = k.succ ∧ (w[x].2.2.1 r).1 = true) ∨
    (lvl₂ r = k.succ ∧ (w[x].2.2.1 r).2 = true)

/-- Position `x`'s `k.castSucc`-block is a cut block at level `k.succ`. -/
@[expose] def CutAt {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (k : Fin H) (x : Fin w.length) : Prop :=
  ∃ z : Fin w.length, SameBlock w k.castSucc x z ∧
    (BlockStart w k.succ z ∨ BlockEnd w k.succ z ∨
      (∃ e : Fin 4, w[z].2.2.2 e = true) ∨
      (∃ r : Fin R, ((lvl₁ r).1 < k.succ.1 ∧ (w[z].2.2.1 r).1 = true) ∨
        ((lvl₂ r).1 < k.succ.1 ∧ (w[z].2.2.1 r).2 = true)))

/-- Non-cut positions inside `UnionAt k`. -/
@[expose] def GoodAt {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (k : Fin H) (x : Fin w.length) : Prop :=
  UnionAt lvl₁ lvl₂ w k x ∧ ¬ CutAt lvl₁ lvl₂ w k x

/-- Left endpoint of a maximal contiguous run of `GoodAt k`. -/
@[expose] def RunStartAt {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (k : Fin H) (x : Fin w.length) : Prop :=
  (GoodAt lvl₁ lvl₂ w k x ∧ ∀ y : Fin w.length, ¬ y < x) ∨
    (GoodAt lvl₁ lvl₂ w k x ∧
      ∃ p : Fin w.length, p < x ∧ (∀ z, p < z → ¬ z < x) ∧ ¬ GoodAt lvl₁ lvl₂ w k p)

/-- Right endpoint of a maximal contiguous run of `GoodAt k`. -/
@[expose] def RunEndAt {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (k : Fin H) (x : Fin w.length) : Prop :=
  (GoodAt lvl₁ lvl₂ w k x ∧ ∀ y : Fin w.length, y ≤ x) ∨
    (GoodAt lvl₁ lvl₂ w k x ∧
      ∃ s : Fin w.length, x < s ∧ (∀ z, x < z → ¬ z < s) ∧ ¬ GoodAt lvl₁ lvl₂ w k s)

/-- `[a, b]` is a long (`≥ chainMinLen = 256` sub-blocks) maximal run of `GoodAt k`. -/
@[expose] def LongChainSpan {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (k : Fin H) (a b : Fin w.length) : Prop :=
  a ≤ b ∧ RunStartAt lvl₁ lvl₂ w k a ∧ RunEndAt lvl₁ lvl₂ w k b ∧
    (∀ z : Fin w.length, a ≤ z → z ≤ b → GoodAt lvl₁ lvl₂ w k z) ∧
    chainMinLen ≤ finCard fun z : Fin w.length => a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z

/-- `a` is the left endpoint of a long chain at some level `k : Fin H`. -/
@[expose] def LongChainStart {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (a : Fin w.length) : Prop :=
  ∃ (k : Fin H) (b : Fin w.length), LongChainSpan lvl₁ lvl₂ w k a b

/-- `[a, b]` is the `c`-th long chain from left to right. -/
@[expose] def ChainBounds {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (c : ℕ) (a b : Fin w.length) : Prop :=
  LongChainStart lvl₁ lvl₂ w a ∧
    finCard (fun z : Fin w.length => z < a ∧ LongChainStart lvl₁ lvl₂ w z) = c ∧
    ∃ k : Fin H, LongChainSpan lvl₁ lvl₂ w k a b

/-- Position `z` lies inside the `c`-th long chain `[a, b]`. -/
@[expose] def InChainAt {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (c : ℕ) (z : Fin w.length) : Prop :=
  ∃ a b : Fin w.length, ChainBounds lvl₁ lvl₂ w c a b ∧ a ≤ z ∧ z ≤ b

/-- Position `x ∈ [a, b]` lies at least `loB` `L`-blocks inside both ends of `[a, b]`. -/
@[expose] def InMarginBlock {Γ : Type*} {H R : ℕ} (w : List (RectAlpha Γ H R))
    (L : Fin (H + 1)) (loB : ℕ) (a b x : Fin w.length) : Prop :=
  a ≤ x ∧ x ≤ b ∧ ∃ sx : Fin w.length,
    BlockStart w L sx ∧ SameBlock w L sx x ∧
    loB ≤ finCard (fun z : Fin w.length => a ≤ z ∧ z < sx ∧ BlockStart w L z) ∧
    loB ≤ finCard (fun z : Fin w.length => sx < z ∧ z ≤ b ∧ BlockStart w L z)

/-- Fixed (cut, short-run, or `52`-block boundary) positions inside `UnionAt k`. -/
@[expose] def FixedSide {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (k : Fin H) (x : Fin w.length) : Prop :=
  UnionAt lvl₁ lvl₂ w k x ∧
    ¬ ∃ a b : Fin w.length,
      LongChainSpan lvl₁ lvl₂ w k a b ∧ InMarginBlock w k.castSucc bandBuf a b x

/-- Position `x` is a level-`0` external rectangle position. -/
@[expose] def ExtAt {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (x : Fin w.length) : Prop :=
  ∃ r : Fin R, ((lvl₁ r).1 = 0 ∧ (w[x].2.2.1 r).1 = true) ∨
    ((lvl₂ r).1 = 0 ∧ (w[x].2.2.1 r).2 = true)

/-- `x` is the `e`-th external level-`0` position from left to right. -/
@[expose] def ExtNth {Γ : Type*} {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (e : ℕ) (x : Fin w.length) : Prop :=
  ExtAt lvl₁ lvl₂ w x ∧ finCard (fun z : Fin w.length => z < x ∧ ExtAt lvl₁ lvl₂ w z) = e

/-- FO formula for `UnionAt k`. -/
noncomputable def wfUnion {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  wfLetterPred (fun c => decide (∃ r : Fin R,
    (lvl₁ r = k.succ ∧ (c.2.2.1 r).1 = true) ∨ (lvl₂ r = k.succ ∧ (c.2.2.1 r).2 = true))) (wfVar 0)

theorem wfSat_wfUnion {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfUnion lvl₁ lvl₂ k) ![x] ↔ UnionAt lvl₁ lvl₂ w k x := by
  rw [wfSat_iff_wfEval]
  simp [wfUnion, UnionAt]

/-- FO formula for `CutAt k`. -/
noncomputable def wfCut {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  ∃' (wfCall2 (wfSameBlock k.castSucc) (wfVar 0) (wfBVar 0) ⊓
    (wfCall1 (wfBlockStart k.succ) (wfBVar 0) ⊔
     wfCall1 (wfBlockEnd k.succ) (wfBVar 0) ⊔
     wfLetterPred (fun c => decide (∃ e : Fin 4, c.2.2.2 e = true)) (wfBVar 0) ⊔
     wfLetterPred (fun c => decide (∃ r : Fin R,
       ((lvl₁ r).1 < k.succ.1 ∧ (c.2.2.1 r).1 = true) ∨
       ((lvl₂ r).1 < k.succ.1 ∧ (c.2.2.1 r).2 = true))) (wfBVar 0)))

theorem wfSat_wfCut {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfCut lvl₁ lvl₂ k) ![x] ↔ CutAt lvl₁ lvl₂ w k x := by
  rw [wfSat_iff_wfEval]
  simp only [wfCut, CutAt, wfEval_ex, wfEval_inf, wfEval_sup, wfEval_wfCall1, wfEval_wfCall2,
    wfEval_wfLetterPred, wfTermEval_wfVar, wfTermEval_wfBVar, Fin.snoc_zero,
    Matrix.cons_val_zero, wfSat_wfSameBlock, wfSat_wfBlockStart, wfSat_wfBlockEnd,
    decide_eq_true_eq, or_assoc]

/-- FO formula for `GoodAt k`. -/
noncomputable def wfGood {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  wfUnion lvl₁ lvl₂ k ⊓ ∼(wfCut lvl₁ lvl₂ k)

theorem wfSat_wfGood {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfGood lvl₁ lvl₂ k) ![x] ↔ GoodAt lvl₁ lvl₂ w k x := by
  rw [wfSat_iff_wfEval]
  simp only [wfGood, GoodAt, wfEval_inf, wfEval_not]
  simp only [← wfSat_iff_wfEval, wfSat_wfUnion, wfSat_wfCut]

/-- FO formula for `RunStartAt k`. -/
noncomputable def wfRunStart {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  (wfGood lvl₁ lvl₂ k ⊓ ∀' (∼(wfLt (wfBVar 0) (wfVar 0)))) ⊔
  (wfGood lvl₁ lvl₂ k ⊓
    ∃' (wfPred (wfBVar 0) (wfVar 0) ⊓ ∼(wfCall1 (wfGood lvl₁ lvl₂ k) (wfBVar 0))))

theorem wfSat_wfRunStart {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfRunStart lvl₁ lvl₂ k) ![x] ↔ RunStartAt lvl₁ lvl₂ w k x := by
  rw [wfSat_iff_wfEval]
  simp only [wfRunStart, RunStartAt, wfEval_sup, wfEval_inf, wfEval_all, wfEval_ex, wfEval_not,
    wfEval_wfLt, wfEval_wfPred, wfEval_wfCall1, wfTermEval_wfVar, wfTermEval_wfBVar,
    snoc1_zero, Matrix.cons_val_zero]
  simp only [← wfSat_iff_wfEval, wfSat_wfGood]
  refine or_congr Iff.rfl (and_congr_right fun _ => exists_congr fun p => ?_)
  constructor
  · rintro ⟨hp, hng⟩
    exact ⟨by omega, fun z hzp hzx => by omega, hng⟩
  · rintro ⟨hpx, hbet, hng⟩
    refine ⟨?_, hng⟩
    by_contra hne
    have hlt : p.1 + 1 < x.1 := by omega
    exact hbet ⟨p.1 + 1, by omega⟩ (by change p.1 < p.1 + 1; omega) hlt

/-- FO formula for `RunEndAt k`. -/
noncomputable def wfRunEnd {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  (wfGood lvl₁ lvl₂ k ⊓ wfMax (wfVar 0)) ⊔
  (wfGood lvl₁ lvl₂ k ⊓
    ∃' (wfPred (wfVar 0) (wfBVar 0) ⊓ ∼(wfCall1 (wfGood lvl₁ lvl₂ k) (wfBVar 0))))

theorem wfSat_wfRunEnd {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfRunEnd lvl₁ lvl₂ k) ![x] ↔ RunEndAt lvl₁ lvl₂ w k x := by
  rw [wfSat_iff_wfEval]
  simp only [wfRunEnd, RunEndAt, wfEval_sup, wfEval_inf, wfEval_ex, wfEval_not, wfEval_wfMax,
    wfEval_wfPred, wfEval_wfCall1, wfTermEval_wfVar, wfTermEval_wfBVar, snoc1_zero,
    Matrix.cons_val_zero]
  simp only [← wfSat_iff_wfEval, wfSat_wfGood]
  refine or_congr Iff.rfl (and_congr_right fun _ => exists_congr fun s => ?_)
  constructor
  · rintro ⟨hs, hng⟩
    exact ⟨by omega, fun z hxz hzs => by omega, hng⟩
  · rintro ⟨hxs, hbet, hng⟩
    refine ⟨?_, hng⟩
    by_contra hne
    have hlt : x.1 + 1 < s.1 := by omega
    exact hbet ⟨x.1 + 1, by omega⟩ (by change x.1 < x.1 + 1; omega) hlt

/-- FO formula for `LongChainSpan k`. -/
noncomputable def wfLongChainSpan {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (k : Fin H) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  wfLe (wfVar 0) (wfVar 1) ⊓
  wfCall1 (wfRunStart lvl₁ lvl₂ k) (wfVar 0) ⊓
  wfCall1 (wfRunEnd lvl₁ lvl₂ k) (wfVar 1) ⊓
  (∀' ((wfLe (wfVar 0) (wfBVar 0) ⊓ wfLe (wfBVar 0) (wfVar 1)) ⟹
    wfCall1 (wfGood lvl₁ lvl₂ k) (wfBVar 0))) ⊓
  wfCountLe (wfBlockStart k.castSucc) chainMinLen

theorem wfSat_wfLongChainSpan {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (k : Fin H) (w : List (RectAlpha Γ H R))
    (a b : Fin w.length) :
    wfSat w (wfLongChainSpan lvl₁ lvl₂ k) ![a, b] ↔ LongChainSpan lvl₁ lvl₂ w k a b := by
  rw [wfSat_iff_wfEval]
  simp only [wfLongChainSpan, LongChainSpan, wfEval_inf, wfEval_wfLe, wfEval_wfCall1,
    wfEval_all, wfEval_imp, wfTermEval_wfVar, wfTermEval_wfBVar, snoc1_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, wfSat_wfRunStart, wfSat_wfRunEnd, wfSat_wfGood]
  simp only [← wfSat_iff_wfEval, wfSat_wfCountLe]
  have hfc : finCard (fun z : Fin w.length =>
        a ≤ z ∧ z ≤ b ∧ wfSat w (wfBlockStart k.castSucc) ![z]) =
      finCard (fun z : Fin w.length => a ≤ z ∧ z ≤ b ∧ BlockStart w k.castSucc z) :=
    finCard_congr fun z =>
      and_congr_right fun _ => and_congr_right fun _ => wfSat_wfBlockStart _ _ _
  rw [hfc]
  tauto

/-- FO formula for `LongChainStart`. -/
noncomputable def wfLongChainStart {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  wfFinDisj fun k : Fin H => ∃' (wfCall2 (wfLongChainSpan lvl₁ lvl₂ k) (wfVar 0) (wfBVar 0))

theorem wfSat_wfLongChainStart {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (w : List (RectAlpha Γ H R)) (a : Fin w.length) :
    wfSat w (wfLongChainStart lvl₁ lvl₂) ![a] ↔ LongChainStart lvl₁ lvl₂ w a := by
  rw [wfSat_iff_wfEval]
  simp [wfLongChainStart, LongChainStart, wfSat_wfLongChainSpan, snoc1_zero]

/-- FO formula for `ChainBounds c`. -/
noncomputable def wfChainBounds {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (c : ℕ) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  wfCall1 (wfNthPred (wfLongChainStart lvl₁ lvl₂) c) (wfVar 0) ⊓
  wfFinDisj fun k : Fin H => wfLongChainSpan lvl₁ lvl₂ k

theorem wfSat_wfChainBounds {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (c : ℕ) (w : List (RectAlpha Γ H R))
    (a b : Fin w.length) :
    wfSat w (wfChainBounds lvl₁ lvl₂ c) ![a, b] ↔ ChainBounds lvl₁ lvl₂ w c a b := by
  rw [wfSat_iff_wfEval]
  simp only [wfChainBounds, ChainBounds, wfEval_inf, wfEval_wfCall1, wfEval_wfFinDisj,
    wfTermEval_wfVar, Matrix.cons_val_zero, wfSat_wfNthPred, wfSat_wfLongChainStart]
  simp only [← wfSat_iff_wfEval, wfSat_wfLongChainSpan]
  tauto

/-- FO formula for `InChainAt c`. -/
noncomputable def wfInChain {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (c : ℕ) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  ∃' (∃' (wfCall2 (wfChainBounds lvl₁ lvl₂ c) (wfBVar 0) (wfBVar 1) ⊓
    wfLe (wfBVar 0) (wfVar 0) ⊓ wfLe (wfVar 0) (wfBVar 1)))

theorem wfSat_wfInChain {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (c : ℕ) (w : List (RectAlpha Γ H R)) (z : Fin w.length) :
    wfSat w (wfInChain lvl₁ lvl₂ c) ![z] ↔ InChainAt lvl₁ lvl₂ w c z := by
  rw [wfSat_iff_wfEval]
  simp only [wfInChain, InChainAt, wfEval_ex, wfEval_inf, wfEval_wfCall2, wfEval_wfLe,
    wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_zero, snoc2_one,
    Matrix.cons_val_zero, wfSat_wfChainBounds]
  exact exists_congr fun _ => exists_congr fun _ => by tauto

/-- FO formula for `InMarginBlock L loB` (free vars `(a, b, x)`). -/
noncomputable def wfInMarginBlock {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (L : Fin (H + 1)) (loB : ℕ) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 3) :=
  wfLe (wfVar 0) (wfVar 2) ⊓ wfLe (wfVar 2) (wfVar 1) ⊓
  ∃' (wfCall1 (wfBlockStart L) (wfBVar 0) ⊓
      wfCall2 (wfSameBlock L) (wfBVar 0) (wfVar 2) ⊓
      wfCall2 (wfCountLt (wfBlockStart L) loB) (wfVar 0) (wfBVar 0) ⊓
      wfCall2 (wfCountGtLe (wfBlockStart L) loB) (wfBVar 0) (wfVar 1))

theorem wfSat_wfInMarginBlock {Γ : Type*} [Fintype Γ] {H R : ℕ} (L : Fin (H + 1)) (loB : ℕ)
    (w : List (RectAlpha Γ H R)) (a b x : Fin w.length) :
    wfSat w (wfInMarginBlock L loB) ![a, b, x] ↔ InMarginBlock w L loB a b x := by
  rw [wfSat_iff_wfEval]
  simp only [wfInMarginBlock, InMarginBlock, wfEval_inf, wfEval_wfLe, wfEval_ex,
    wfEval_wfCall1, wfEval_wfCall2, wfTermEval_wfVar, wfTermEval_wfBVar, snoc1_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two,
    wfSat_wfBlockStart, wfSat_wfSameBlock, wfSat_wfCountLt, wfSat_wfCountGtLe]
  constructor
  · rintro ⟨⟨hax, hxb⟩, sx, ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩⟩
    exact ⟨hax, hxb, sx, hs1, hs2, hs3, hs4⟩
  · rintro ⟨hax, hxb, sx, hs1, hs2, hs3, hs4⟩
    exact ⟨⟨hax, hxb⟩, sx, ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩⟩

/-- FO formula for `FixedSide k`. -/
noncomputable def wfFixedSide {Γ : Type*} [Fintype Γ] {H R : ℕ}
    (lvl₁ lvl₂ : Fin R → Fin (H + 1)) (k : Fin H) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  wfUnion lvl₁ lvl₂ k ⊓
  ∼(∃' (∃' (wfCall2 (wfLongChainSpan lvl₁ lvl₂ k) (wfBVar 0) (wfBVar 1) ⊓
    wfCall3 (wfInMarginBlock k.castSucc bandBuf) (wfBVar 0) (wfBVar 1) (wfVar 0))))

theorem wfSat_wfFixedSide {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (k : Fin H) (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfFixedSide lvl₁ lvl₂ k) ![x] ↔ FixedSide lvl₁ lvl₂ w k x := by
  rw [wfSat_iff_wfEval]
  simp only [wfFixedSide, FixedSide, wfEval_inf, wfEval_not, wfEval_ex, wfEval_wfCall2,
    wfEval_wfCall3, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_zero, snoc2_one,
    Matrix.cons_val_zero, wfSat_wfLongChainSpan, wfSat_wfInMarginBlock]
  simp only [← wfSat_iff_wfEval, wfSat_wfUnion]

/-- FO formula for `ExtAt`. -/
noncomputable def wfExt {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1)) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  wfLetterPred (fun c => decide (∃ r : Fin R,
    ((lvl₁ r).1 = 0 ∧ (c.2.2.1 r).1 = true) ∨ ((lvl₂ r).1 = 0 ∧ (c.2.2.1 r).2 = true))) (wfVar 0)

theorem wfSat_wfExt {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfExt lvl₁ lvl₂) ![x] ↔ ExtAt lvl₁ lvl₂ w x := by
  rw [wfSat_iff_wfEval]
  simp [wfExt, ExtAt]

/-- FO formula for `ExtNth e`. -/
noncomputable def wfExtNth {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (e : ℕ) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 1) :=
  wfNthPred (wfExt lvl₁ lvl₂) e

theorem wfSat_wfExtNth {Γ : Type*} [Fintype Γ] {H R : ℕ} (lvl₁ lvl₂ : Fin R → Fin (H + 1))
    (e : ℕ) (w : List (RectAlpha Γ H R)) (x : Fin w.length) :
    wfSat w (wfExtNth lvl₁ lvl₂ e) ![x] ↔ ExtNth lvl₁ lvl₂ w e x := by
  rw [wfExtNth, wfSat_wfNthPred, wfSat_wfExt, ExtNth]
  have hfc : finCard (fun z : Fin w.length => z < x ∧ wfSat w (wfExt lvl₁ lvl₂) ![z]) =
      finCard (fun z : Fin w.length => z < x ∧ ExtAt lvl₁ lvl₂ w z) :=
    finCard_congr fun z => and_congr_right fun _ => wfSat_wfExt _ _ _ _
  rw [hfc]

/-! ## Interpreter, interval, and `N = 0` exact-output formulas -/

/-- Pullback of `I.letter c` to `RectAlpha Γ H R`. -/
noncomputable def wfInterpLetter {Γ Ω : Type*} [Fintype Γ] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (c : Ω) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  wfPullback Prod.fst (I.letter c)

theorem wfSat_wfInterpLetter {Γ Ω : Type*} [Fintype Γ] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (c : Ω) (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    wfSat w (wfInterpLetter (H := H) (R := R) I c) ![x, y] ↔
      I.relLetter (w.map Prod.fst) c
        (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) := by
  rw [wfSat_iff_wfEval, wfInterpLetter, wfEval_wfPullback]
  rw [TwoDimFOInterp.relLetter_iff, wfSat_iff_wfEval]
  have hv : (fun a : Fin 2 => ((![x, y] : Fin 2 → Fin w.length) a).cast
      (List.length_map Prod.fst).symm) =
      TwoDimFOInterp.pairAssign (x.cast (List.length_map Prod.fst).symm,
        y.cast (List.length_map Prod.fst).symm) := by
    funext a; fin_cases a <;> simp
  have h0 : (fun i : Fin 0 => (Fin.elim0 i : Fin w.length).cast (List.length_map Prod.fst).symm) =
      Fin.elim0 := funext fun i => i.elim0
  rw [hv, h0]

/-- Pullback of `p ∈ I.dom u` to `RectAlpha Γ H R`. -/
noncomputable def wfInterpDom {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  wfFinDisj fun c : Ω => wfInterpLetter (H := H) (R := R) I c

theorem wfSat_wfInterpDom {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    wfSat w (wfInterpDom (H := H) (R := R) I) ![x, y] ↔
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
        I.dom (w.map Prod.fst) := by
  rw [wfSat_iff_wfEval, wfInterpDom, wfEval_wfFinDisj]
  simp only [← wfSat_iff_wfEval, wfSat_wfInterpLetter, TwoDimFOInterp.mem_dom_iff]

/-- Pullback of `I.relLe u (x₁, x₂) (y₁, y₂)` to `RectAlpha Γ H R` (`Fin 4`). -/
noncomputable def wfInterpLe {Γ Ω : Type*} [Fintype Γ] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 4) :=
  wfSubstFormula (fun p : Fin 2 × Fin 2 => wfVar (fin2ProdEquivFin4 p))
    (wfPullback Prod.fst I.le)

theorem wfSat_wfInterpLe {Γ Ω : Type*} [Fintype Γ] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (w : List (RectAlpha Γ H R)) (x₁ x₂ y₁ y₂ : Fin w.length) :
    wfSat w (wfInterpLe (H := H) (R := R) I) ![x₁, x₂, y₁, y₂] ↔
      I.relLe (w.map Prod.fst)
        (x₁.cast (List.length_map Prod.fst).symm, x₂.cast (List.length_map Prod.fst).symm)
        (y₁.cast (List.length_map Prod.fst).symm, y₂.cast (List.length_map Prod.fst).symm) := by
  rw [wfSat_iff_wfEval, wfInterpLe, wfEval_wfSubstFormula, wfSat_iff_wfEval, wfEval_wfPullback]
  rw [TwoDimFOInterp.relLe_iff, wfSat_iff_wfEval]
  have hv : (fun a : Fin 2 × Fin 2 =>
      (wfTermEval w (wfVar (fin2ProdEquivFin4 a)) ![x₁, x₂, y₁, y₂] Fin.elim0).cast
        (List.length_map Prod.fst).symm) =
      TwoDimFOInterp.pairPairAssign
        (x₁.cast (List.length_map Prod.fst).symm, x₂.cast (List.length_map Prod.fst).symm)
        (y₁.cast (List.length_map Prod.fst).symm, y₂.cast (List.length_map Prod.fst).symm) := by
    funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;>
      simp [fin2ProdEquivFin4_zero_zero, fin2ProdEquivFin4_zero_one,
        fin2ProdEquivFin4_one_zero, fin2ProdEquivFin4_one_one]
  have h0 : (fun i : Fin 0 => (Fin.elim0 i : Fin w.length).cast (List.length_map Prod.fst).symm) =
      Fin.elim0 := funext fun i => i.elim0
  rw [hv, h0]

/-- Pullback of `I.relLt u (x₁, x₂) (y₁, y₂)` to `RectAlpha Γ H R` (`Fin 4`). -/
noncomputable def wfInterpLt {Γ Ω : Type*} [Fintype Γ] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 4) :=
  wfInterpLe (H := H) (R := R) I ⊓
  ∼(wfCall4 (wfInterpLe (H := H) (R := R) I) (wfVar 2) (wfVar 3) (wfVar 0) (wfVar 1))

theorem wfSat_wfInterpLt {Γ Ω : Type*} [Fintype Γ] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (w : List (RectAlpha Γ H R)) (x₁ x₂ y₁ y₂ : Fin w.length) :
    wfSat w (wfInterpLt (H := H) (R := R) I) ![x₁, x₂, y₁, y₂] ↔
      I.relLt (w.map Prod.fst)
        (x₁.cast (List.length_map Prod.fst).symm, x₂.cast (List.length_map Prod.fst).symm)
        (y₁.cast (List.length_map Prod.fst).symm, y₂.cast (List.length_map Prod.fst).symm) := by
  rw [wfSat_iff_wfEval, wfInterpLt, wfEval_inf, wfEval_not, wfEval_wfCall4]
  simp only [wfTermEval_wfVar, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_two, vec4_three]
  simp only [← wfSat_iff_wfEval, wfSat_wfInterpLe]
  rfl

/-- Semantic membership of `(x, y)` in the current interval marked by `w[z].2.2.2`. -/
@[expose] def InCurInt {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool)
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) : Prop :=
  let u := w.map Prod.fst
  let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
  (hasLo = true → ∃ l₁ l₂ : Fin w.length, w[l₁].2.2.2 0 = true ∧ w[l₂].2.2.2 1 = true ∧
    (if loStrict then I.relLt u (castP l₁, castP l₂) (castP x, castP y)
     else I.relLe u (castP l₁, castP l₂) (castP x, castP y))) ∧
  (hasHi = true → ∃ h₁ h₂ : Fin w.length, w[h₁].2.2.2 2 = true ∧ w[h₂].2.2.2 3 = true ∧
    (if hiStrict then I.relLt u (castP x, castP y) (castP h₁, castP h₂)
     else I.relLe u (castP x, castP y) (castP h₁, castP h₂)))

theorem inCurInt_iff {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    let u := w.map Prod.fst
    let castP : Fin w.length → Fin u.length := fun i => i.cast (List.length_map Prod.fst).symm
    InCurInt I loStrict hiStrict hasLo hasHi w x y ↔
      (hasLo = true → ∃ l₁ l₂ : Fin w.length, w[l₁].2.2.2 0 = true ∧ w[l₂].2.2.2 1 = true ∧
        (if loStrict then I.relLt u (castP l₁, castP l₂) (castP x, castP y)
         else I.relLe u (castP l₁, castP l₂) (castP x, castP y))) ∧
      (hasHi = true → ∃ h₁ h₂ : Fin w.length, w[h₁].2.2.2 2 = true ∧ w[h₂].2.2.2 3 = true ∧
        (if hiStrict then I.relLt u (castP x, castP y) (castP h₁, castP h₂)
         else I.relLe u (castP x, castP y) (castP h₁, castP h₂))) := Iff.rfl

/-- FO formula for `InCurInt`. -/
noncomputable def wfInCurInt {Γ Ω : Type*} [Fintype Γ] {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  let fLo : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
    if hasLo then
      ∃' (∃' (wfLetterPred (fun c => c.2.2.2 0) (wfBVar 0) ⊓
        wfLetterPred (fun c => c.2.2.2 1) (wfBVar 1) ⊓
        wfCall4 (if loStrict then wfInterpLt I else wfInterpLe I)
          (wfBVar 0) (wfBVar 1) (wfVar 0) (wfVar 1)))
    else ⊤
  let fHi : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
    if hasHi then
      ∃' (∃' (wfLetterPred (fun c => c.2.2.2 2) (wfBVar 0) ⊓
        wfLetterPred (fun c => c.2.2.2 3) (wfBVar 1) ⊓
        wfCall4 (if hiStrict then wfInterpLt I else wfInterpLe I)
          (wfVar 0) (wfVar 1) (wfBVar 0) (wfBVar 1)))
    else ⊤
  fLo ⊓ fHi

theorem wfSat_wfInCurInt {Γ Ω : Type*} [Fintype Γ] {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    wfSat w (wfInCurInt (H := H) (R := R) I loStrict hiStrict hasLo hasHi) ![x, y] ↔
      InCurInt I loStrict hiStrict hasLo hasHi w x y := by
  rw [wfSat_iff_wfEval]
  unfold wfInCurInt InCurInt
  rw [wfEval_inf]
  refine and_congr ?_ ?_
  · cases hasLo
    · simp
    · simp only [↓reduceIte, true_imp_iff, wfEval_ex, wfEval_inf, wfEval_wfLetterPred,
        wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_zero, snoc2_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine exists_congr fun l₁ => exists_congr fun l₂ => ?_
      cases loStrict <;> simp [wfSat_wfInterpLe, wfSat_wfInterpLt, and_assoc]
  · cases hasHi
    · simp
    · simp only [↓reduceIte, true_imp_iff, wfEval_ex, wfEval_inf, wfEval_wfLetterPred,
        wfEval_wfCall4, wfTermEval_wfVar, wfTermEval_wfBVar, snoc2_zero, snoc2_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine exists_congr fun h₁ => exists_congr fun h₂ => ?_
      cases hiStrict <;> simp [wfSat_wfInterpLe, wfSat_wfInterpLt, and_assoc]

/-- Pair `(x, y)` lies in the active evaluation set of `w`: in `I.dom`, `InCurInt`, and some
rectangle `U₁(r) × U₂(r)`. -/
@[expose] def InRectDom {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R))
    (x y : Fin w.length) : Prop :=
  (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
      I.dom (w.map Prod.fst) ∧
  InCurInt I loStrict hiStrict hasLo hasHi w x y ∧
  ∃ r : Fin R, (w[x].2.2.1 r).1 = true ∧ (w[y].2.2.1 r).2 = true

theorem inRectDom_iff {Γ Ω : Type*} {H R : ℕ} (I : TwoDimFOInterp Γ Ω)
    (loStrict hiStrict hasLo hasHi : Bool) (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    InRectDom I loStrict hiStrict hasLo hasHi w x y ↔
      (x.cast (List.length_map Prod.fst).symm, y.cast (List.length_map Prod.fst).symm) ∈
          I.dom (w.map Prod.fst) ∧
      InCurInt I loStrict hiStrict hasLo hasHi w x y ∧
      ∃ r : Fin R, (w[x].2.2.1 r).1 = true ∧ (w[y].2.2.1 r).2 = true := Iff.rfl

/-- FO formula for `InRectDom`. -/
noncomputable def wfInRectDom {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (loStrict hiStrict hasLo hasHi : Bool) :
    (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2) :=
  wfInterpDom I ⊓ wfInCurInt I loStrict hiStrict hasLo hasHi ⊓
  wfFinDisj fun r : Fin R =>
    wfLetterPred (fun c => (c.2.2.1 r).1) (wfVar 0) ⊓
    wfLetterPred (fun c => (c.2.2.1 r).2) (wfVar 1)

theorem wfSat_wfInRectDom {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (loStrict hiStrict hasLo hasHi : Bool)
    (w : List (RectAlpha Γ H R)) (x y : Fin w.length) :
    wfSat w (wfInRectDom (H := H) (R := R) I loStrict hiStrict hasLo hasHi) ![x, y] ↔
      InRectDom I loStrict hiStrict hasLo hasHi w x y := by
  rw [wfSat_iff_wfEval]
  simp only [wfInRectDom, InRectDom, wfEval_inf, wfEval_wfFinDisj, wfEval_wfLetterPred,
    wfTermEval_wfVar, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [← wfSat_iff_wfEval, wfSat_wfInterpDom, wfSat_wfInCurInt]
  tauto

/-- Recursive tail formula: elements of `P` strictly above `(lo₁, lo₂)` in `I.relLt` are exactly
`k` elements with output letters `v 0, ..., v (k - 1)`. -/
@[expose] noncomputable def wfExactOutputFrom {Γ Ω : Type*} [Fintype Γ] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (P : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2)) :
    ∀ {k : ℕ}, (Fin k → Ω) → (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2)
  | 0, _ =>
    ∀' (∀' (wfCall2 P (wfBVar 0) (wfBVar 1) ⟹
      ∼(wfCall4 (wfInterpLt I) (wfVar 0) (wfVar 1) (wfBVar 0) (wfBVar 1))))
  | _ + 1, v =>
    ∃' (∃' (wfCall2 P (wfBVar 0) (wfBVar 1) ⊓
      wfCall4 (wfInterpLt I) (wfVar 0) (wfVar 1) (wfBVar 0) (wfBVar 1) ⊓
      wfCall2 (wfInterpLetter I (v 0)) (wfBVar 0) (wfBVar 1) ⊓
      (∀' (∀' ((wfCall2 P (wfBVar 2) (wfBVar 3) ⊓
          wfCall4 (wfInterpLt I) (wfVar 0) (wfVar 1) (wfBVar 2) (wfBVar 3)) ⟹
        wfCall4 (wfInterpLe I) (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3)))) ⊓
      wfCall2 (wfExactOutputFrom I P (v ∘ Fin.succ)) (wfBVar 0) (wfBVar 1)))

theorem wfExactOutputFrom_zero {Γ Ω : Type*} [Fintype Γ] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (P : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2))
    (v : Fin 0 → Ω) :
    wfExactOutputFrom I P v =
      ∀' (∀' (wfCall2 P (wfBVar 0) (wfBVar 1) ⟹
        ∼(wfCall4 (wfInterpLt I) (wfVar 0) (wfVar 1) (wfBVar 0) (wfBVar 1)))) := rfl

theorem wfExactOutputFrom_succ {Γ Ω : Type*} [Fintype Γ] {H R k : ℕ}
    (I : TwoDimFOInterp Γ Ω) (P : (wordLanguage (RectAlpha Γ H R)).Formula (Fin 2))
    (v : Fin (k + 1) → Ω) :
    wfExactOutputFrom I P v =
      ∃' (∃' (wfCall2 P (wfBVar 0) (wfBVar 1) ⊓
        wfCall4 (wfInterpLt I) (wfVar 0) (wfVar 1) (wfBVar 0) (wfBVar 1) ⊓
        wfCall2 (wfInterpLetter I (v 0)) (wfBVar 0) (wfBVar 1) ⊓
        (∀' (∀' ((wfCall2 P (wfBVar 2) (wfBVar 3) ⊓
            wfCall4 (wfInterpLt I) (wfVar 0) (wfVar 1) (wfBVar 2) (wfBVar 3)) ⟹
          wfCall4 (wfInterpLe I) (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3)))) ⊓
        wfCall2 (wfExactOutputFrom I P (v ∘ Fin.succ)) (wfBVar 0) (wfBVar 1))) := rfl

/-- FO sentence stating that the sorted output of `InRectDom` is exactly `List.ofFn v`. -/
@[expose] noncomputable def wfExactOutput {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (loStrict hiStrict hasLo hasHi : Bool) :
    ∀ {k : ℕ}, (Fin k → Ω) → (wordLanguage (RectAlpha Γ H R)).Sentence
  | 0, _ =>
    ∀' (∀' (∼(wfCall2 (wfInRectDom I loStrict hiStrict hasLo hasHi) (wfBVar 0) (wfBVar 1))))
  | _ + 1, v =>
    let P := wfInRectDom I loStrict hiStrict hasLo hasHi
    ∃' (∃' (wfCall2 P (wfBVar 0) (wfBVar 1) ⊓
      wfCall2 (wfInterpLetter I (v 0)) (wfBVar 0) (wfBVar 1) ⊓
      (∀' (∀' (wfCall2 P (wfBVar 2) (wfBVar 3) ⟹
        wfCall4 (wfInterpLe I) (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3)))) ⊓
      wfCall2 (wfExactOutputFrom I P (v ∘ Fin.succ)) (wfBVar 0) (wfBVar 1)))

theorem wfExactOutput_zero {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R : ℕ}
    (I : TwoDimFOInterp Γ Ω) (loStrict hiStrict hasLo hasHi : Bool) (v : Fin 0 → Ω) :
    wfExactOutput (H := H) (R := R) I loStrict hiStrict hasLo hasHi v =
      ∀' (∀' (∼(wfCall2 (wfInRectDom (H := H) (R := R) I loStrict hiStrict hasLo hasHi)
        (wfBVar 0) (wfBVar 1)))) :=
  rfl

theorem wfExactOutput_succ {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] {H R k : ℕ}
    (I : TwoDimFOInterp Γ Ω) (loStrict hiStrict hasLo hasHi : Bool) (v : Fin (k + 1) → Ω) :
    let P := wfInRectDom (H := H) (R := R) I loStrict hiStrict hasLo hasHi
    wfExactOutput (H := H) (R := R) I loStrict hiStrict hasLo hasHi v =
      ∃' (∃' (wfCall2 P (wfBVar 0) (wfBVar 1) ⊓
        wfCall2 (wfInterpLetter I (v 0)) (wfBVar 0) (wfBVar 1) ⊓
        (∀' (∀' (wfCall2 P (wfBVar 2) (wfBVar 3) ⟹
          wfCall4 (wfInterpLe I) (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3)))) ⊓
        wfCall2 (wfExactOutputFrom I P (v ∘ Fin.succ)) (wfBVar 0) (wfBVar 1))) := rfl

/-- Exact finite-output language for base case `N = 0` is regular. -/
theorem isRegular_exactOutput {Γ Ω : Type*} [Finite Γ] [Fintype Ω] {H R k : ℕ}
    (I : TwoDimFOInterp Γ Ω) (loStrict hiStrict hasLo hasHi : Bool) (v : Fin k → Ω) :
    let _ := Fintype.ofFinite Γ
    Language.IsRegular { w : List (RectAlpha Γ H R) |
      wfSat w (wfExactOutput I loStrict hiStrict hasLo hasHi v) Empty.elim } := by
  let _ := Fintype.ofFinite Γ
  exact isRegular_of_wfSat_sentence _ fun _ => Iff.rfl

end Papers.arxiv_2301_09234
