module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Bhaskar, Jane Chandlee, Adam
   Jardine, "Rational functions via recursive schemes", arXiv:2302.03074,
   https://arxiv.org/abs/2302.03074. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strings, Boolean Monadic Recursive Schemes, and Interpretations

This module formalizes Sections 2–4 of Bhaskar, Chandlee, and Jardine,
*"Rational functions via recursive schemes"* (`arXiv:2302.03074`):

- Strings as finite relational/functional structures (`strMin`, `strMax`, `strSucc`, `strPred`).
- Two-sorted BMRS syntax (`SortType`, `Term`) and big-step operational semantics (`Eval`).
- Headless schemes (`HeadlessBMRS`), multiheaded schemes (`MultiHeadBMRS`),
  and one-way subclasses (`IsPredBMRS`, `IsSuccBMRS`).
- Order-preserving `m`-fold interpretations (`Interpretation`), well-definedness (`WellDefined`),
  strictness (`Strict`), and induced string transductions (`transduction`, `def:transduction`).
- Reindexing of recursive function names (`reindex`) and syntactic left-right duality (`dual`).
-/

public section

namespace Papers.arxiv_2302_03074

/-! ## Section 2: Strings as finite structures -/

/-- The minimum-index predicate on a string `s`: true iff `x = 0`. -/
@[expose] def strMin {α : Type*} (s : List α) (x : Fin s.length) : Bool :=
  decide (x.val = 0)

/-- The maximum-index predicate on a string `s`: true iff `x = |s| - 1`. -/
@[expose] def strMax {α : Type*} (s : List α) (x : Fin s.length) : Bool :=
  decide (x.val + 1 = s.length)

/-- The successor function on indices of `s`, fixing the greatest index `|s| - 1`. -/
@[expose] def strSucc {α : Type*} (s : List α) (x : Fin s.length) : Fin s.length :=
  if h : x.val + 1 < s.length then ⟨x.val + 1, h⟩ else x

/-- The predecessor function on indices of `s`, fixing the least index `0`. -/
@[expose] def strPred {α : Type*} (s : List α) (x : Fin s.length) : Fin s.length :=
  ⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩

theorem strMin_eq_true_iff {α : Type*} {s : List α} {x : Fin s.length} :
    strMin s x = true ↔ x.val = 0 := by
  simp [strMin]

theorem strMin_eq_false_iff {α : Type*} {s : List α} {x : Fin s.length} :
    strMin s x = false ↔ 0 < x.val := by
  simp [strMin, Nat.pos_iff_ne_zero]

theorem strMax_eq_true_iff {α : Type*} {s : List α} {x : Fin s.length} :
    strMax s x = true ↔ x.val + 1 = s.length := by
  simp [strMax]

theorem strMax_eq_false_iff {α : Type*} {s : List α} {x : Fin s.length} :
    strMax s x = false ↔ x.val + 1 < s.length := by
  simp only [strMax, decide_eq_false_iff_not]
  have hx := x.isLt
  omega

theorem strSucc_val {α : Type*} {s : List α} {x : Fin s.length} :
    (strSucc s x).val = if x.val + 1 < s.length then x.val + 1 else x.val := by
  unfold strSucc
  split_ifs <;> rfl

theorem strSucc_eq_of_lt {α : Type*} {s : List α} {x : Fin s.length} (h : x.val + 1 < s.length) :
    strSucc s x = ⟨x.val + 1, h⟩ := by
  simp [strSucc, h]

theorem strSucc_eq_self {α : Type*} {s : List α} {x : Fin s.length} (h : x.val + 1 = s.length) :
    strSucc s x = x := by
  have hlt : ¬ x.val + 1 < s.length := by omega
  simp [strSucc, hlt]

theorem strPred_val {α : Type*} {s : List α} {x : Fin s.length} :
    (strPred s x).val = x.val - 1 := rfl

theorem strPred_eq_self {α : Type*} {s : List α} {x : Fin s.length} (h : x.val = 0) :
    strPred s x = x := by
  ext
  simp [strPred, h]

/-- Reversing an index in `s` to the corresponding index in `s.reverse`. -/
@[expose] def revIdx {α : Type*} {s : List α} (x : Fin s.length) : Fin s.reverse.length :=
  ⟨s.length - 1 - x.val, by simp only [List.length_reverse]; omega⟩

theorem revIdx_val {α : Type*} {s : List α} (x : Fin s.length) :
    (revIdx x).val = s.length - 1 - x.val := rfl

theorem revIdx_getElem {α : Type*} {s : List α} (x : Fin s.length) :
    s.reverse[(revIdx x).val]'(revIdx x).isLt = s[x.val]'x.isLt := by
  simp only [revIdx_val, List.getElem_reverse]
  congr 1
  have := x.isLt
  omega

theorem strMin_revIdx {α : Type*} {s : List α} (x : Fin s.length) :
    strMin s.reverse (revIdx x) = strMax s x := by
  apply Bool.eq_iff_iff.mpr
  simp only [strMin_eq_true_iff, strMax_eq_true_iff, revIdx_val]
  have := x.isLt
  omega

theorem strMax_revIdx {α : Type*} {s : List α} (x : Fin s.length) :
    strMax s.reverse (revIdx x) = strMin s x := by
  apply Bool.eq_iff_iff.mpr
  simp only [strMin_eq_true_iff, strMax_eq_true_iff, revIdx_val, List.length_reverse]
  have := x.isLt
  omega

theorem strSucc_revIdx {α : Type*} {s : List α} (x : Fin s.length) :
    strSucc s.reverse (revIdx x) = revIdx (strPred s x) := by
  ext
  simp only [strSucc_val, revIdx_val, strPred_val, List.length_reverse]
  have := x.isLt
  split_ifs <;> omega

theorem strPred_revIdx {α : Type*} {s : List α} (x : Fin s.length) :
    strPred s.reverse (revIdx x) = revIdx (strSucc s x) := by
  ext
  simp only [strPred_val, revIdx_val, strSucc_val]
  have := x.isLt
  split_ifs <;> omega

/-! ## Section 3: Boolean monadic recursive schemes -/

/-- The two types of BMRS expressions: string indices (`ind`) and booleans (`bool`). -/
inductive SortType : Type
  | ind
  | bool
  deriving DecidableEq

/-- Typed `α`-terms over a type `F` of recursive function names (Figure `fig:terms`). -/
inductive Term (α : Type*) (F : Type*) : SortType → Type _
  | var : Term α F .ind
  | pred : Term α F .ind → Term α F .ind
  | succ : Term α F .ind → Term α F .ind
  | tt : Term α F .bool
  | ff : Term α F .bool
  | call : F → Term α F .ind → Term α F .bool
  | char : α → Term α F .ind → Term α F .bool
  | isMax : Term α F .ind → Term α F .bool
  | isMin : Term α F .ind → Term α F .bool
  | ite {τ : SortType} : Term α F .bool → Term α F τ → Term α F τ → Term α F τ

namespace Term

/-- Semantic value type of sort `τ` over string `s`. -/
abbrev Value {α : Type*} (s : List α) : SortType → Type
  | .ind => Fin s.length
  | .bool => Bool

/-- A term contains no occurrence of the successor primitive `S`. -/
def HasNoSucc {α F : Type*} : {τ : SortType} → Term α F τ → Prop
  | _, .var => True
  | _, .pred t => t.HasNoSucc
  | _, .succ _ => False
  | _, .tt => True
  | _, .ff => True
  | _, .call _ t => t.HasNoSucc
  | _, .char _ t => t.HasNoSucc
  | _, .isMax t => t.HasNoSucc
  | _, .isMin t => t.HasNoSucc
  | _, .ite c t₁ t₂ => c.HasNoSucc ∧ t₁.HasNoSucc ∧ t₂.HasNoSucc

/-- A term contains no occurrence of the predecessor primitive `P`. -/
def HasNoPred {α F : Type*} : {τ : SortType} → Term α F τ → Prop
  | _, .var => True
  | _, .pred _ => False
  | _, .succ t => t.HasNoPred
  | _, .tt => True
  | _, .ff => True
  | _, .call _ t => t.HasNoPred
  | _, .char _ t => t.HasNoPred
  | _, .isMax t => t.HasNoPred
  | _, .isMin t => t.HasNoPred
  | _, .ite c t₁ t₂ => c.HasNoPred ∧ t₁.HasNoPred ∧ t₂.HasNoPred

/-- Rename recursive function symbols along `g : F → G`. -/
def mapFun {α F G : Type*} (g : F → G) : {τ : SortType} → Term α F τ → Term α G τ
  | _, .var => .var
  | _, .pred t => .pred (t.mapFun g)
  | _, .succ t => .succ (t.mapFun g)
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .call f t => .call (g f) (t.mapFun g)
  | _, .char σ t => .char σ (t.mapFun g)
  | _, .isMax t => .isMax (t.mapFun g)
  | _, .isMin t => .isMin (t.mapFun g)
  | _, .ite c t₁ t₂ => .ite (c.mapFun g) (t₁.mapFun g) (t₂.mapFun g)

/-- Left-right syntactic dual of a term: swaps `pred ↔ succ` and `isMin ↔ isMax`. -/
def dual {α F : Type*} : {τ : SortType} → Term α F τ → Term α F τ
  | _, .var => .var
  | _, .pred t => .succ t.dual
  | _, .succ t => .pred t.dual
  | _, .tt => .tt
  | _, .ff => .ff
  | _, .call f t => .call f t.dual
  | _, .char σ t => .char σ t.dual
  | _, .isMax t => .isMin t.dual
  | _, .isMin t => .isMax t.dual
  | _, .ite c t₁ t₂ => .ite c.dual t₁.dual t₂.dual

/-- Boolean negation encoded via `if-then-else`. -/
def not {α F : Type*} (t : Term α F .bool) : Term α F .bool :=
  .ite t .ff .tt

/-- Boolean conjunction encoded via `if-then-else`. -/
def and {α F : Type*} (t₁ t₂ : Term α F .bool) : Term α F .bool :=
  .ite t₁ t₂ .ff

/-- Boolean disjunction encoded via `if-then-else`. -/
def or {α F : Type*} (t₁ t₂ : Term α F .bool) : Term α F .bool :=
  .ite t₁ .tt t₂

/-- Finite conjunction of a list of boolean terms via `if-then-else`. -/
def bigAnd {α F : Type*} : List (Term α F .bool) → Term α F .bool
  | [] => .tt
  | t :: ts => .ite t (bigAnd ts) .ff

/-- Finite disjunction of a list of boolean terms via `if-then-else`. -/
def bigOr {α F : Type*} : List (Term α F .bool) → Term α F .bool
  | [] => .ff
  | t :: ts => .ite t .tt (bigOr ts)

theorem mapFun_id {α F : Type*} {τ : SortType} (t : Term α F τ) :
    t.mapFun id = t := by
  induction t <;> simp [mapFun, *]

theorem mapFun_comp {α F G H : Type*} (g₁ : F → G) (g₂ : G → H) {τ : SortType}
    (t : Term α F τ) : (t.mapFun g₁).mapFun g₂ = t.mapFun (g₂ ∘ g₁) := by
  induction t <;> simp [mapFun, *]

theorem dual_dual {α F : Type*} {τ : SortType} (t : Term α F τ) :
    t.dual.dual = t := by
  induction t <;> simp [dual, *]

theorem hasNoSucc_mapFun {α F G : Type*} {g : F → G} {τ : SortType} {t : Term α F τ}
    (h : t.HasNoSucc) : (t.mapFun g).HasNoSucc := by
  induction t with
  | var | tt | ff => trivial
  | pred _ ih | call _ _ ih | char _ _ ih | isMax _ ih | isMin _ ih => exact ih h
  | succ _ _ => exact h
  | ite _ _ _ ihc ih₁ ih₂ => exact ⟨ihc h.1, ih₁ h.2.1, ih₂ h.2.2⟩

theorem hasNoPred_mapFun {α F G : Type*} {g : F → G} {τ : SortType} {t : Term α F τ}
    (h : t.HasNoPred) : (t.mapFun g).HasNoPred := by
  induction t with
  | var | tt | ff => trivial
  | succ _ ih | call _ _ ih | char _ _ ih | isMax _ ih | isMin _ ih => exact ih h
  | pred _ _ => exact h
  | ite _ _ _ ihc ih₁ ih₂ => exact ⟨ihc h.1, ih₁ h.2.1, ih₂ h.2.2⟩

theorem hasNoSucc_dual_iff {α F : Type*} {τ : SortType} (t : Term α F τ) :
    t.dual.HasNoSucc ↔ t.HasNoPred := by
  induction t with
  | var | tt | ff => simp [dual, HasNoSucc, HasNoPred]
  | pred _ _ => simp [dual, HasNoSucc, HasNoPred]
  | succ _ ih => simp [dual, HasNoSucc, HasNoPred, ih]
  | call _ _ ih | char _ _ ih | isMax _ ih | isMin _ ih => simp [dual, HasNoSucc, HasNoPred, ih]
  | ite _ _ _ ihc ih₁ ih₂ => simp [dual, HasNoSucc, HasNoPred, ihc, ih₁, ih₂]

theorem hasNoPred_dual_iff {α F : Type*} {τ : SortType} (t : Term α F τ) :
    t.dual.HasNoPred ↔ t.HasNoSucc := by
  simpa [dual_dual] using (hasNoSucc_dual_iff t.dual).symm

theorem hasNoSucc_not {α F : Type*} {t : Term α F .bool} (h : t.HasNoSucc) :
    t.not.HasNoSucc := ⟨h, trivial, trivial⟩

theorem hasNoSucc_and {α F : Type*} {t₁ t₂ : Term α F .bool}
    (h₁ : t₁.HasNoSucc) (h₂ : t₂.HasNoSucc) : (t₁.and t₂).HasNoSucc := ⟨h₁, h₂, trivial⟩

theorem hasNoSucc_or {α F : Type*} {t₁ t₂ : Term α F .bool}
    (h₁ : t₁.HasNoSucc) (h₂ : t₂.HasNoSucc) : (t₁.or t₂).HasNoSucc := ⟨h₁, trivial, h₂⟩

theorem hasNoSucc_bigAnd {α F : Type*} {ts : List (Term α F .bool)}
    (h : ∀ t ∈ ts, t.HasNoSucc) : (bigAnd ts).HasNoSucc := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
      exact ⟨h t List.mem_cons_self, ih (fun u hu ↦ h u (List.mem_cons_of_mem _ hu)), trivial⟩

theorem hasNoSucc_bigOr {α F : Type*} {ts : List (Term α F .bool)}
    (h : ∀ t ∈ ts, t.HasNoSucc) : (bigOr ts).HasNoSucc := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
      exact ⟨h t List.mem_cons_self, trivial, ih (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))⟩

@[simp] theorem hasNoSucc_var {α F : Type*} :
    (Term.var : Term α F .ind).HasNoSucc := by trivial
@[simp] theorem hasNoSucc_pred {α F : Type*} {t : Term α F .ind} :
    (Term.pred t).HasNoSucc ↔ t.HasNoSucc := by rfl
@[simp] theorem not_hasNoSucc_succ {α F : Type*} {t : Term α F .ind} :
    ¬ (Term.succ t).HasNoSucc := by exact id
@[simp] theorem hasNoSucc_tt {α F : Type*} :
    (Term.tt : Term α F .bool).HasNoSucc := by trivial
@[simp] theorem hasNoSucc_ff {α F : Type*} :
    (Term.ff : Term α F .bool).HasNoSucc := by trivial
@[simp] theorem hasNoSucc_call {α F : Type*} {f : F} {t : Term α F .ind} :
    (Term.call f t).HasNoSucc ↔ t.HasNoSucc := by rfl
@[simp] theorem hasNoSucc_char {α F : Type*} {σ : α} {t : Term α F .ind} :
    (Term.char σ t).HasNoSucc ↔ t.HasNoSucc := by rfl
@[simp] theorem hasNoSucc_isMax {α F : Type*} {t : Term α F .ind} :
    (Term.isMax t).HasNoSucc ↔ t.HasNoSucc := by rfl
@[simp] theorem hasNoSucc_isMin {α F : Type*} {t : Term α F .ind} :
    (Term.isMin t).HasNoSucc ↔ t.HasNoSucc := by rfl
theorem hasNoSucc_ite_iff {α F : Type*} {τ : SortType} {c : Term α F .bool}
    {t₁ t₂ : Term α F τ} :
    (Term.ite c t₁ t₂).HasNoSucc ↔ c.HasNoSucc ∧ t₁.HasNoSucc ∧ t₂.HasNoSucc := by rfl

@[simp] theorem hasNoPred_var {α F : Type*} :
    (Term.var : Term α F .ind).HasNoPred := by trivial
@[simp] theorem not_hasNoPred_pred {α F : Type*} {t : Term α F .ind} :
    ¬ (Term.pred t).HasNoPred := by exact id
@[simp] theorem hasNoPred_succ {α F : Type*} {t : Term α F .ind} :
    (Term.succ t).HasNoPred ↔ t.HasNoPred := by rfl
@[simp] theorem hasNoPred_tt {α F : Type*} :
    (Term.tt : Term α F .bool).HasNoPred := by trivial
@[simp] theorem hasNoPred_ff {α F : Type*} :
    (Term.ff : Term α F .bool).HasNoPred := by trivial
@[simp] theorem hasNoPred_call {α F : Type*} {f : F} {t : Term α F .ind} :
    (Term.call f t).HasNoPred ↔ t.HasNoPred := by rfl
@[simp] theorem hasNoPred_char {α F : Type*} {σ : α} {t : Term α F .ind} :
    (Term.char σ t).HasNoPred ↔ t.HasNoPred := by rfl
@[simp] theorem hasNoPred_isMax {α F : Type*} {t : Term α F .ind} :
    (Term.isMax t).HasNoPred ↔ t.HasNoPred := by rfl
@[simp] theorem hasNoPred_isMin {α F : Type*} {t : Term α F .ind} :
    (Term.isMin t).HasNoPred ↔ t.HasNoPred := by rfl
theorem hasNoPred_ite_iff {α F : Type*} {τ : SortType} {c : Term α F .bool}
    {t₁ t₂ : Term α F τ} :
    (Term.ite c t₁ t₂).HasNoPred ↔ c.HasNoPred ∧ t₁.HasNoPred ∧ t₂.HasNoPred := by rfl

@[simp] theorem mapFun_var {α F G : Type*} (g : F → G) :
    (Term.var : Term α F .ind).mapFun g = .var := by rfl
@[simp] theorem mapFun_pred {α F G : Type*} (g : F → G) (t : Term α F .ind) :
    (Term.pred t).mapFun g = .pred (t.mapFun g) := by rfl
@[simp] theorem mapFun_succ {α F G : Type*} (g : F → G) (t : Term α F .ind) :
    (Term.succ t).mapFun g = .succ (t.mapFun g) := by rfl
@[simp] theorem mapFun_tt {α F G : Type*} (g : F → G) :
    (Term.tt : Term α F .bool).mapFun g = .tt := by rfl
@[simp] theorem mapFun_ff {α F G : Type*} (g : F → G) :
    (Term.ff : Term α F .bool).mapFun g = .ff := by rfl
@[simp] theorem mapFun_call {α F G : Type*} (g : F → G) (f : F) (t : Term α F .ind) :
    (Term.call f t).mapFun g = .call (g f) (t.mapFun g) := by rfl
@[simp] theorem mapFun_char {α F G : Type*} (g : F → G) (σ : α) (t : Term α F .ind) :
    (Term.char σ t).mapFun g = .char σ (t.mapFun g) := by rfl
@[simp] theorem mapFun_isMax {α F G : Type*} (g : F → G) (t : Term α F .ind) :
    (Term.isMax t).mapFun g = .isMax (t.mapFun g) := by rfl
@[simp] theorem mapFun_isMin {α F G : Type*} (g : F → G) (t : Term α F .ind) :
    (Term.isMin t).mapFun g = .isMin (t.mapFun g) := by rfl
@[simp] theorem mapFun_ite {α F G : Type*} (g : F → G) {τ : SortType} (c : Term α F .bool)
    (t₁ t₂ : Term α F τ) :
    (Term.ite c t₁ t₂).mapFun g = .ite (c.mapFun g) (t₁.mapFun g) (t₂.mapFun g) := by rfl

end Term

/-- A headless `α`-boolean monadic recursive scheme over function-name type `F`. -/
@[ext]
structure HeadlessBMRS (α : Type*) (F : Type*) where
  /-- The defining boolean term `T^f` for each recursive function symbol `f : F`. -/
  defs : F → Term α F .bool

namespace HeadlessBMRS

/-- Big-step operational semantics `s, x ⊢_p T → v` (Figure `fig:semantics`). -/
inductive Eval {α F : Type*} (p : HeadlessBMRS α F) (s : List α) :
    Fin s.length → {τ : SortType} → Term α F τ → Term.Value s τ → Prop
  | var (x : Fin s.length) :
      p.Eval s x .var x
  | tt (x : Fin s.length) :
      p.Eval s x .tt true
  | ff (x : Fin s.length) :
      p.Eval s x .ff false
  | pred {x v : Fin s.length} {t : Term α F .ind} :
      p.Eval s x t v → p.Eval s x (.pred t) (strPred s v)
  | succ {x v : Fin s.length} {t : Term α F .ind} :
      p.Eval s x t v → p.Eval s x (.succ t) (strSucc s v)
  | isMin {x v : Fin s.length} {t : Term α F .ind} :
      p.Eval s x t v → p.Eval s x (.isMin t) (strMin s v)
  | isMax {x v : Fin s.length} {t : Term α F .ind} :
      p.Eval s x t v → p.Eval s x (.isMax t) (strMax s v)
  | charTrue {x v : Fin s.length} {σ : α} {t : Term α F .ind} :
      p.Eval s x t v → s[v.val]'v.isLt = σ → p.Eval s x (.char σ t) true
  | charFalse {x v : Fin s.length} {σ : α} {t : Term α F .ind} :
      p.Eval s x t v → s[v.val]'v.isLt ≠ σ → p.Eval s x (.char σ t) false
  | call {x v : Fin s.length} {f : F} {t : Term α F .ind} {w : Bool} :
      p.Eval s x t v → p.Eval s v (p.defs f) w → p.Eval s x (.call f t) w
  | iteTrue {x : Fin s.length} {τ : SortType} {c : Term α F .bool}
      {t₁ t₂ : Term α F τ} {v : Term.Value s τ} :
      p.Eval s x c true → p.Eval s x t₁ v → p.Eval s x (.ite c t₁ t₂) v
  | iteFalse {x : Fin s.length} {τ : SortType} {c : Term α F .bool}
      {t₁ t₂ : Term α F τ} {v : Term.Value s τ} :
      p.Eval s x c false → p.Eval s x t₂ v → p.Eval s x (.ite c t₁ t₂) v

/-- Big-step evaluation is deterministic. -/
theorem Eval.deterministic {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {τ : SortType} {t : Term α F τ} {v₁ v₂ : Term.Value s τ}
    (h₁ : p.Eval s x t v₁) (h₂ : p.Eval s x t v₂) : v₁ = v₂ := by
  induction h₁ with
  | var => cases h₂; rfl
  | tt => cases h₂; rfl
  | ff => cases h₂; rfl
  | pred _ ih => cases h₂ with | pred h => exact congrArg (strPred s) (ih h)
  | succ _ ih => cases h₂ with | succ h => exact congrArg (strSucc s) (ih h)
  | isMin _ ih => cases h₂ with | isMin h => exact congrArg (strMin s) (ih h)
  | isMax _ ih => cases h₂ with | isMax h => exact congrArg (strMax s) (ih h)
  | charTrue ht hch ih =>
      cases h₂ with
      | charTrue _ _ => rfl
      | charFalse ht' hne => cases ih ht'; exact absurd hch hne
  | charFalse ht hne ih =>
      cases h₂ with
      | charTrue ht' hch => cases ih ht'; exact absurd hch hne
      | charFalse _ _ => rfl
  | call ht hb ih₁ ih₂ =>
      cases h₂ with
      | call ht' hb' =>
          cases ih₁ ht'
          exact ih₂ hb'
  | iteTrue hc ht ihc iht =>
      cases h₂ with
      | iteTrue _ ht' => exact iht ht'
      | iteFalse hc' _ => exact absurd (ihc hc') Bool.false_ne_true.symm
  | iteFalse hc ht ihc iht =>
      cases h₂ with
      | iteTrue hc' _ => exact absurd (ihc hc') Bool.false_ne_true
      | iteFalse _ ht' => exact iht ht'

theorem eval_not_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {t : Term α F .bool} {b : Bool} :
    p.Eval s x t.not b ↔ p.Eval s x t (!b) := by
  constructor
  · intro h
    cases h with
    | iteTrue hc hv => cases hv; exact hc
    | iteFalse hc hv => cases hv; exact hc
  · intro h
    cases b with
    | true => exact .iteFalse h (.tt x)
    | false => exact .iteTrue h (.ff x)

theorem eval_and_true_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {t₁ t₂ : Term α F .bool} :
    p.Eval s x (t₁.and t₂) true ↔ p.Eval s x t₁ true ∧ p.Eval s x t₂ true := by
  constructor
  · intro h
    cases h with
    | iteTrue h₁ h₂ => exact ⟨h₁, h₂⟩
    | iteFalse _ hff => cases hff
  · rintro ⟨h₁, h₂⟩
    exact .iteTrue h₁ h₂

theorem eval_and_false_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {t₁ t₂ : Term α F .bool} :
    p.Eval s x (t₁.and t₂) false ↔
      p.Eval s x t₁ false ∨ (p.Eval s x t₁ true ∧ p.Eval s x t₂ false) := by
  constructor
  · intro h
    cases h with
    | iteTrue h₁ h₂ => exact Or.inr ⟨h₁, h₂⟩
    | iteFalse h₁ _ => exact Or.inl h₁
  · rintro (h₁ | ⟨h₁, h₂⟩)
    · exact .iteFalse h₁ (.ff x)
    · exact .iteTrue h₁ h₂

theorem eval_or_true_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {t₁ t₂ : Term α F .bool} :
    p.Eval s x (t₁.or t₂) true ↔
      p.Eval s x t₁ true ∨ (p.Eval s x t₁ false ∧ p.Eval s x t₂ true) := by
  constructor
  · intro h
    cases h with
    | iteTrue h₁ _ => exact Or.inl h₁
    | iteFalse h₁ h₂ => exact Or.inr ⟨h₁, h₂⟩
  · rintro (h₁ | ⟨h₁, h₂⟩)
    · exact .iteTrue h₁ (.tt x)
    · exact .iteFalse h₁ h₂

theorem eval_or_false_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {t₁ t₂ : Term α F .bool} :
    p.Eval s x (t₁.or t₂) false ↔ p.Eval s x t₁ false ∧ p.Eval s x t₂ false := by
  constructor
  · intro h
    cases h with
    | iteTrue _ htt => cases htt
    | iteFalse h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact .iteFalse h₁ h₂

theorem eval_bigAnd_true_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {ts : List (Term α F .bool)} :
    p.Eval s x (Term.bigAnd ts) true ↔ ∀ t ∈ ts, p.Eval s x t true := by
  induction ts with
  | nil =>
      constructor
      · intro _ _ ht; cases ht
      · intro _; exact .tt x
  | cons t ts ih =>
      simp only [Term.bigAnd, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro h
        cases h with
        | iteTrue ht hts => exact ⟨ht, ih.mp hts⟩
        | iteFalse _ hff => cases hff
      · rintro ⟨ht, hts⟩
        exact .iteTrue ht (ih.mpr hts)

theorem eval_bigAnd_false_of_mem {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {ts : List (Term α F .bool)}
    (hterm : ∀ t ∈ ts, ∃ b, p.Eval s x t b) {t₀ : Term α F .bool} (hmem : t₀ ∈ ts)
    (hfalse : p.Eval s x t₀ false) : p.Eval s x (Term.bigAnd ts) false := by
  induction ts with
  | nil => cases hmem
  | cons t ts ih =>
      rcases hterm t List.mem_cons_self with ⟨b, hb⟩
      cases b with
      | false => exact .iteFalse hb (.ff x)
      | true =>
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact absurd (hb.deterministic hfalse) Bool.false_ne_true.symm
          · exact .iteTrue hb (ih (fun u hu ↦ hterm u (List.mem_cons_of_mem _ hu)) hmem')

theorem eval_bigOr_false_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {ts : List (Term α F .bool)} :
    p.Eval s x (Term.bigOr ts) false ↔ ∀ t ∈ ts, p.Eval s x t false := by
  induction ts with
  | nil =>
      constructor
      · intro _ _ ht; cases ht
      · intro _; exact .ff x
  | cons t ts ih =>
      simp only [Term.bigOr, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro h
        cases h with
        | iteTrue _ htt => cases htt
        | iteFalse ht hts => exact ⟨ht, ih.mp hts⟩
      · rintro ⟨ht, hts⟩
        exact .iteFalse ht (ih.mpr hts)

theorem eval_bigOr_true_of_mem {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {ts : List (Term α F .bool)}
    (hterm : ∀ t ∈ ts, ∃ b, p.Eval s x t b) {t₀ : Term α F .bool} (hmem : t₀ ∈ ts)
    (htrue : p.Eval s x t₀ true) : p.Eval s x (Term.bigOr ts) true := by
  induction ts with
  | nil => cases hmem
  | cons t ts ih =>
      rcases hterm t List.mem_cons_self with ⟨b, hb⟩
      cases b with
      | true => exact .iteTrue hb (.tt x)
      | false =>
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact absurd (hb.deterministic htrue) Bool.false_ne_true
          · exact .iteFalse hb (ih (fun u hu ↦ hterm u (List.mem_cons_of_mem _ hu)) hmem')

/-- Embedding a headless BMRS along a map `g : F → G` into a larger scheme `q` that agrees on
the image of `g` preserves all big-step evaluations. -/
theorem eval_mapFun_of_defs {α F G : Type*} {p : HeadlessBMRS α F} {q : HeadlessBMRS α G}
    (g : F → G) (hdefs : ∀ f, q.defs (g f) = (p.defs f).mapFun g)
    {s : List α} {x : Fin s.length} {τ : SortType} {t : Term α F τ} {v : Term.Value s τ}
    (h : p.Eval s x t v) : q.Eval s x (t.mapFun g) v := by
  induction h with
  | var x => exact .var x
  | tt x => exact .tt x
  | ff x => exact .ff x
  | pred _ ih => exact .pred ih
  | succ _ ih => exact .succ ih
  | isMin _ ih => exact .isMin ih
  | isMax _ ih => exact .isMax ih
  | charTrue _ hch ih => exact .charTrue ih hch
  | charFalse _ hne ih => exact .charFalse ih hne
  | call _ _ ih₁ ih₂ =>
      refine .call ih₁ ?_
      rw [hdefs]
      exact ih₂
  | iteTrue _ _ ihc iht => exact .iteTrue ihc iht
  | iteFalse _ _ ihc iht => exact .iteFalse ihc iht

/-- Conversely, evaluating a renamed term in `q` pulls back to `p` when `q` agrees on `g`. -/
theorem eval_of_mapFun_defs {α F G : Type*} {p : HeadlessBMRS α F} {q : HeadlessBMRS α G}
    (g : F → G) (hdefs : ∀ f, q.defs (g f) = (p.defs f).mapFun g)
    {s : List α} {x : Fin s.length} {τ : SortType} {t : Term α F τ} {v : Term.Value s τ}
    (h : q.Eval s x (t.mapFun g) v) : p.Eval s x t v := by
  generalize hu : t.mapFun g = u at h
  induction h with
  | var x =>
      cases t <;> cases hu
      exact .var x
  | tt x =>
      cases t <;> cases hu
      exact .tt x
  | ff x =>
      cases t <;> cases hu
      exact .ff x
  | pred _ ih =>
      cases t <;> cases hu
      exact .pred (ih rfl)
  | succ _ ih =>
      cases t <;> cases hu
      exact .succ (ih rfl)
  | isMin _ ih =>
      cases t <;> cases hu
      exact .isMin (ih rfl)
  | isMax _ ih =>
      cases t <;> cases hu
      exact .isMax (ih rfl)
  | charTrue _ hch ih =>
      cases t <;> cases hu
      exact .charTrue (ih rfl) hch
  | charFalse _ hne ih =>
      cases t <;> cases hu
      exact .charFalse (ih rfl) hne
  | call _ _ ih₁ ih₂ =>
      cases t with
      | call f t' =>
          cases hu
          exact .call (ih₁ rfl) (ih₂ (hdefs f).symm)
      | _ => cases hu
  | iteTrue _ _ ihc iht =>
      cases t with
      | ite c t₁ t₂ =>
          cases hu
          exact .iteTrue (ihc rfl) (iht rfl)
      | _ => cases hu
  | iteFalse _ _ ihc iht =>
      cases t with
      | ite c t₁ t₂ =>
          cases hu
          exact .iteFalse (ihc rfl) (iht rfl)
      | _ => cases hu

theorem eval_mapFun_iff_of_defs {α F G : Type*} {p : HeadlessBMRS α F} {q : HeadlessBMRS α G}
    (g : F → G) (hdefs : ∀ f, q.defs (g f) = (p.defs f).mapFun g)
    {s : List α} {x : Fin s.length} {τ : SortType} {t : Term α F τ} {v : Term.Value s τ} :
    q.Eval s x (t.mapFun g) v ↔ p.Eval s x t v :=
  ⟨eval_of_mapFun_defs g hdefs, eval_mapFun_of_defs g hdefs⟩

/-- Reindex the recursive function names of a headless BMRS along an equivalence. -/
def reindex {α F G : Type*} (e : F ≃ G) (p : HeadlessBMRS α F) : HeadlessBMRS α G where
  defs g := (p.defs (e.symm g)).mapFun e

theorem eval_reindex_iff {α F G : Type*} (e : F ≃ G) (p : HeadlessBMRS α F)
    {s : List α} {x : Fin s.length} {τ : SortType} {t : Term α F τ} {v : Term.Value s τ} :
    (p.reindex e).Eval s x (t.mapFun e) v ↔ p.Eval s x t v :=
  eval_mapFun_iff_of_defs e (fun f ↦ by simp [reindex])

/-- Left-right syntactic dual of a headless BMRS. -/
def dual {α F : Type*} (p : HeadlessBMRS α F) : HeadlessBMRS α F where
  defs f := (p.defs f).dual

/-- Value dualization between `s` and `s.reverse`. -/
@[expose] def dualValue {α : Type*} {s : List α} :
    {τ : SortType} → Term.Value s τ → Term.Value s.reverse τ
  | .ind, v => revIdx v
  | .bool, b => b

theorem eval_dual_of_eval {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {τ : SortType} {t : Term α F τ} {v : Term.Value s τ}
    (h : p.Eval s x t v) : p.dual.Eval s.reverse (revIdx x) t.dual (dualValue v) := by
  induction h with
  | var x => exact .var (revIdx x)
  | tt x => exact .tt (revIdx x)
  | ff x => exact .ff (revIdx x)
  | pred _ ih =>
      change p.dual.Eval s.reverse (revIdx _) (.succ _) (revIdx (strPred s _))
      rw [← strSucc_revIdx]
      exact .succ ih
  | succ _ ih =>
      change p.dual.Eval s.reverse (revIdx _) (.pred _) (revIdx (strSucc s _))
      rw [← strPred_revIdx]
      exact .pred ih
  | isMin _ ih =>
      change p.dual.Eval s.reverse (revIdx _) (.isMax _) (strMin s _)
      rw [← strMax_revIdx]
      exact .isMax ih
  | isMax _ ih =>
      change p.dual.Eval s.reverse (revIdx _) (.isMin _) (strMax s _)
      rw [← strMin_revIdx]
      exact .isMin ih
  | charTrue _ hch ih =>
      exact .charTrue ih (by simp only [dualValue]; rw [revIdx_getElem]; exact hch)
  | charFalse _ hne ih =>
      exact .charFalse ih (by simp only [dualValue]; rw [revIdx_getElem]; exact hne)
  | call _ _ ih₁ ih₂ =>
      exact .call ih₁ ih₂
  | iteTrue _ _ ihc iht => exact .iteTrue ihc iht
  | iteFalse _ _ ihc iht => exact .iteFalse ihc iht

theorem eval_dual_bool_iff {α F : Type*} {p : HeadlessBMRS α F} {s : List α}
    {x : Fin s.length} {t : Term α F .bool} {b : Bool} :
    p.dual.Eval s.reverse (revIdx x) t.dual b ↔ p.Eval s x t b := by
  constructor
  · intro h
    have h' := eval_dual_of_eval h
    have hdual : p.dual.dual = p := by
      ext f
      exact Term.dual_dual _
    have ht : t.dual.dual = t := Term.dual_dual t
    have hx : ∀ (u : List α) (hu : u = s) (y : Fin u.length),
        y.val = x.val → p.Eval u y t b → p.Eval s x t b := by
      rintro _ rfl y hy hev
      have : y = x := Fin.ext hy
      rwa [← this]
    refine hx s.reverse.reverse (List.reverse_reverse s) (revIdx (revIdx x)) ?_ ?_
    · simp only [revIdx_val, List.length_reverse]
      have := x.isLt
      omega
    · simpa only [hdual, ht, dualValue] using h'
  · exact eval_dual_of_eval

/-- A headless BMRS is a predecessor scheme (`BMRS^P`) if `S` never occurs. -/
def IsPredBMRS {α F : Type*} (p : HeadlessBMRS α F) : Prop :=
  ∀ f, (p.defs f).HasNoSucc

/-- A headless BMRS is a successor scheme (`BMRS^S`) if `P` never occurs. -/
def IsSuccBMRS {α F : Type*} (p : HeadlessBMRS α F) : Prop :=
  ∀ f, (p.defs f).HasNoPred

theorem isPredBMRS_iff {α F : Type*} {p : HeadlessBMRS α F} :
    p.IsPredBMRS ↔ ∀ f, (p.defs f).HasNoSucc := by rfl

theorem isSuccBMRS_iff {α F : Type*} {p : HeadlessBMRS α F} :
    p.IsSuccBMRS ↔ ∀ f, (p.defs f).HasNoPred := by rfl

end HeadlessBMRS

/-- A multiheaded `α`-BMRS: a headless body together with a collection of head terms. -/
@[ext]
structure MultiHeadBMRS (α : Type*) (F : Type*) (I : Type*) extends HeadlessBMRS α F where
  /-- Head terms indexed by `I`. -/
  heads : I → Term α F .bool

/-! ## Section 4: Order-preserving interpretations and transductions -/

/-- An `m`-fold order-preserving BMRS interpretation `π : α × m → β`
(defining a string function `List β → List α`). -/
@[ext]
structure Interpretation (α : Type*) (β : Type*) (m : ℕ) (F : Type*)
    extends HeadlessBMRS β F where
  /-- The head term `π(σ, i)` for each output character `σ : α` and copy `i : Fin m`. -/
  head : α → Fin m → Term β F .bool

namespace Interpretation

/-- View an interpretation as a multiheaded `β`-BMRS with head index type `α × Fin m`. -/
def toMultiHeadBMRS {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) :
    MultiHeadBMRS β F (α × Fin m) where
  toHeadlessBMRS := π.toHeadlessBMRS
  heads p := π.head p.1 p.2

/-- An interpretation is a `BMRS^P` interpretation if `S` occurs in neither body nor heads. -/
def IsPredBMRS {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) : Prop :=
  π.toHeadlessBMRS.IsPredBMRS ∧ ∀ σ i, (π.head σ i).HasNoSucc

/-- An interpretation is a `BMRS^S` interpretation if `P` occurs in neither body nor heads. -/
def IsSuccBMRS {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) : Prop :=
  π.toHeadlessBMRS.IsSuccBMRS ∧ ∀ σ i, (π.head σ i).HasNoPred

/-- Well-definedness of an interpretation (Definition 9): at every `s, i, x`, at most one
`σ : α` evaluates `π(σ, i)` to `true`, and every other `τ : α` evaluates `π(τ, i)` to `false`. -/
def WellDefined {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) : Prop :=
  ∀ (s : List β) (i : Fin m) (x : Fin s.length),
    (∀ σ₁ σ₂, π.Eval s x (π.head σ₁ i) true → π.Eval s x (π.head σ₂ i) true → σ₁ = σ₂) ∧
    (∀ τ, π.Eval s x (π.head τ i) true ∨ π.Eval s x (π.head τ i) false)

/-- Strictness of an interpretation (Definition 9): well-defined and at every `s, i, x`,
exactly one `σ : α` evaluates `π(σ, i)` to `true`. -/
def Strict {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) : Prop :=
  π.WellDefined ∧ ∀ (s : List β) (i : Fin m) (x : Fin s.length),
    ∃ σ, π.Eval s x (π.head σ i) true

theorem isPredBMRS_iff {α β F : Type*} {m : ℕ} {π : Interpretation α β m F} :
    π.IsPredBMRS ↔ π.toHeadlessBMRS.IsPredBMRS ∧ ∀ σ i, (π.head σ i).HasNoSucc := by rfl

theorem isSuccBMRS_iff {α β F : Type*} {m : ℕ} {π : Interpretation α β m F} :
    π.IsSuccBMRS ↔ π.toHeadlessBMRS.IsSuccBMRS ∧ ∀ σ i, (π.head σ i).HasNoPred := by rfl

theorem wellDefined_iff {α β F : Type*} {m : ℕ} {π : Interpretation α β m F} :
    π.WellDefined ↔ ∀ (s : List β) (i : Fin m) (x : Fin s.length),
      (∀ σ₁ σ₂, π.Eval s x (π.head σ₁ i) true → π.Eval s x (π.head σ₂ i) true → σ₁ = σ₂) ∧
      (∀ τ, π.Eval s x (π.head τ i) true ∨ π.Eval s x (π.head τ i) false) := by rfl

theorem strict_iff {α β F : Type*} {m : ℕ} {π : Interpretation α β m F} :
    π.Strict ↔ π.WellDefined ∧ ∀ (s : List β) (i : Fin m) (x : Fin s.length),
      ∃ σ, π.Eval s x (π.head σ i) true := by rfl

theorem Strict.wellDefined {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (h : π.Strict) : π.WellDefined := by exact h.1

theorem Strict.exists_char {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (h : π.Strict) (s : List β) (i : Fin m) (x : Fin s.length) :
    ∃ σ, π.Eval s x (π.head σ i) true := by exact h.2 s i x

theorem WellDefined.eval_false_of_ne {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.WellDefined) {s : List β} {i : Fin m} {x : Fin s.length} {σ τ : α}
    (hσ : π.Eval s x (π.head σ i) true) (hne : τ ≠ σ) :
    π.Eval s x (π.head τ i) false := by
  rcases (hπ s i x).2 τ with hτ | hτ
  · exact absurd ((hπ s i x).1 τ σ hτ hσ) hne
  · exact hτ

theorem WellDefined.eval_false_of_not_exists {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.WellDefined) {s : List β} {i : Fin m} {x : Fin s.length}
    (hnone : ¬ ∃ σ, π.Eval s x (π.head σ i) true) (τ : α) :
    π.Eval s x (π.head τ i) false := by
  rcases (hπ s i x).2 τ with hτ | hτ
  · exact absurd ⟨τ, hτ⟩ hnone
  · exact hτ

theorem strict_iff_existsUnique {α β F : Type*} {m : ℕ} {π : Interpretation α β m F} :
    π.Strict ↔ ∀ (s : List β) (i : Fin m) (x : Fin s.length),
      ∃ σ, π.Eval s x (π.head σ i) true ∧
        ∀ τ, τ ≠ σ → π.Eval s x (π.head τ i) false := by
  constructor
  · intro ⟨hwd, hex⟩ s i x
    rcases hex s i x with ⟨σ, hσ⟩
    exact ⟨σ, hσ, fun τ hne ↦ hwd.eval_false_of_ne hσ hne⟩
  · intro h
    refine ⟨fun s i x ↦ ⟨?_, ?_⟩, fun s i x ↦ ?_⟩
    · intro σ₁ σ₂ h₁ h₂
      rcases h s i x with ⟨σ, _, hne⟩
      by_contra hne12
      by_cases h1 : σ₁ = σ
      · subst h1
        have hf := hne σ₂ (Ne.symm hne12)
        exact absurd (h₂.deterministic hf) Bool.false_ne_true.symm
      · have hf := hne σ₁ h1
        exact absurd (h₁.deterministic hf) Bool.false_ne_true.symm
    · intro τ
      rcases h s i x with ⟨σ, hσ, hne⟩
      by_cases hτσ : τ = σ
      · left; exact hτσ ▸ hσ
      · right; exact hne τ hτσ
    · rcases h s i x with ⟨σ, hσ, _⟩
      exact ⟨σ, hσ⟩

/-- The optional character emitted by `π` at input index `q` and copy `r`. -/
noncomputable def emitAt {α β F : Type*} {m : ℕ} (π : Interpretation α β m F)
    (s : List β) (q : Fin s.length) (r : Fin m) : Option α := by
  classical
  exact if h : ∃ σ, π.Eval s q (π.head σ r) true then some h.choose else none

theorem emitAt_eq_some_iff {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.WellDefined) {s : List β} {q : Fin s.length} {r : Fin m} {σ : α} :
    π.emitAt s q r = some σ ↔ π.Eval s q (π.head σ r) true := by
  classical
  unfold emitAt
  split_ifs with h
  · constructor
    · intro heq
      have hch : h.choose = σ := Option.some.inj heq
      exact hch ▸ h.choose_spec
    · intro hσ
      exact congrArg some ((hπ s r q).1 h.choose σ h.choose_spec hσ)
  · constructor
    · intro heq; cases heq
    · intro hσ; exact absurd ⟨σ, hσ⟩ h

theorem emitAt_eq_none_iff {α β F : Type*} {m : ℕ} (π : Interpretation α β m F)
    {s : List β} {q : Fin s.length} {r : Fin m} :
    π.emitAt s q r = none ↔ ¬ ∃ σ, π.Eval s q (π.head σ r) true := by
  classical
  unfold emitAt
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The block of characters emitted by `π` at input index `q` in copy order `0, ..., m - 1`. -/
noncomputable def emitBlock {α β F : Type*} {m : ℕ} (π : Interpretation α β m F)
    (s : List β) (q : Fin s.length) : List α :=
  (List.finRange m).filterMap (π.emitAt s q)

/-- The transduction `⟦π⟧ : List β → List α` induced by an interpretation `π`
(`def:transduction`). -/
noncomputable def transduction {α β F : Type*} {m : ℕ} (π : Interpretation α β m F)
    (s : List β) : List α :=
  (List.finRange s.length).flatMap (π.emitBlock s)

/-- Two interpretations with identical head evaluations induce the same transduction. -/
theorem transduction_congr_eval {α β F₁ F₂ : Type*} {m : ℕ}
    {π₁ : Interpretation α β m F₁} {π₂ : Interpretation α β m F₂} (s : List β)
    (h : ∀ (q : Fin s.length) (r : Fin m) (σ : α),
      π₁.Eval s q (π₁.head σ r) true ↔ π₂.Eval s q (π₂.head σ r) true) :
    π₁.transduction s = π₂.transduction s := by
  unfold transduction emitBlock
  congr 1
  funext q
  congr 1
  funext r
  classical
  unfold emitAt
  have hpred : (fun σ ↦ π₁.Eval s q (π₁.head σ r) true) =
      (fun σ ↦ π₂.Eval s q (π₂.head σ r) true) := by
    funext σ
    exact propext (h q r σ)
  simp only [hpred]

theorem transduction_eq_flatMap_emitBlock {α β F : Type*} {m : ℕ}
    (π : Interpretation α β m F) (s : List β) :
    π.transduction s = (List.finRange s.length).flatMap (π.emitBlock s) := by rfl

theorem emitBlock_eq_filterMap {α β F : Type*} {m : ℕ}
    (π : Interpretation α β m F) (s : List β) (q : Fin s.length) :
    π.emitBlock s q = (List.finRange m).filterMap (π.emitAt s q) := by rfl

theorem transduction_nil {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) :
    π.transduction [] = [] := by
  simp [transduction]

theorem length_emitBlock_le {α β F : Type*} {m : ℕ} (π : Interpretation α β m F)
    (s : List β) (q : Fin s.length) :
    (π.emitBlock s q).length ≤ m := by
  unfold emitBlock
  calc
    ((List.finRange m).filterMap (π.emitAt s q)).length
        ≤ (List.finRange m).length := List.length_filterMap_le _ _
    _ = m := List.length_finRange

private theorem list_sum_map_le {ι : Type*} (l : List ι) (f : ι → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := h a List.mem_cons_self
      have hl := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
      have : c * (l.length + 1) = c + c * l.length := by ring
      omega

private theorem list_sum_map_const {ι : Type*} (l : List ι) (c : ℕ) :
    (l.map (fun _ ↦ c)).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring

theorem length_transduction_le {α β F : Type*} {m : ℕ} (π : Interpretation α β m F)
    (s : List β) :
    (π.transduction s).length ≤ m * s.length := by
  unfold transduction
  rw [List.length_flatMap]
  have h := list_sum_map_le (List.finRange s.length) (fun q ↦ (π.emitBlock s q).length) m
    (fun q _ ↦ length_emitBlock_le π s q)
  simpa only [List.length_finRange] using h

/-- Lexicographic list of all `(q, r)` pairs in `Fin n × Fin m` (`q` more significant). -/
def lexPairs (n m : ℕ) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap (fun q ↦ (List.finRange m).map (fun r ↦ (q, r)))

/-- The active index pairs `J` of `π` on `s` in lexicographic order (`def:transduction`). -/
noncomputable def activePairs {α β F : Type*} {m : ℕ} (π : Interpretation α β m F)
    (s : List β) : List (Fin s.length × Fin m) :=
  (lexPairs s.length m).filter (fun p ↦ (π.emitAt s p.1 p.2).isSome)

theorem transduction_eq_filterMap_lexPairs {α β F : Type*} {m : ℕ}
    (π : Interpretation α β m F) (s : List β) :
    π.transduction s = (lexPairs s.length m).filterMap (fun p ↦ π.emitAt s p.1 p.2) := by
  unfold transduction emitBlock lexPairs
  rw [List.filterMap_flatMap]
  congr 1
  funext q
  rw [List.filterMap_map]
  rfl

theorem length_transduction_eq_activePairs {α β F : Type*} {m : ℕ}
    (π : Interpretation α β m F) (s : List β) :
    (π.transduction s).length = (π.activePairs s).length := by
  rw [transduction_eq_filterMap_lexPairs, activePairs]
  induction lexPairs s.length m with
  | nil => rfl
  | cons p ps ih =>
      cases h : π.emitAt s p.1 p.2 <;> simp [h, ih]

/-- Exact character characterization of `def:transduction`: index `x` of `⟦π⟧(s)` carries `σ`
iff the `x`-th lexicographic active pair `(q, r) ∈ J` satisfies `s, q ⊢ π(σ, r) → ⊤`. -/
theorem transduction_getElem_eq_iff {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.WellDefined) (s : List β) (x : Fin (π.transduction s).length) (σ : α) :
    (π.transduction s)[x.val]'x.isLt = σ ↔
      let p := (π.activePairs s)[x.val]'(by rw [← length_transduction_eq_activePairs]; exact x.isLt)
      π.Eval s p.1 (π.head σ p.2) true := by
  have haux : ∀ (l : List (Fin s.length × Fin m)) (k : ℕ)
      (hk₁ : k < (l.filterMap (fun p ↦ π.emitAt s p.1 p.2)).length)
      (hk₂ : k < (l.filter (fun p ↦ (π.emitAt s p.1 p.2).isSome)).length),
      (l.filterMap (fun p ↦ π.emitAt s p.1 p.2))[k]'hk₁ = σ ↔
        let p := (l.filter (fun p ↦ (π.emitAt s p.1 p.2).isSome))[k]'hk₂
        π.Eval s p.1 (π.head σ p.2) true := by
    intro l
    induction l with
    | nil =>
        intro k hk₁
        cases hk₁
    | cons p ps ih =>
        intro k hk₁ hk₂
        cases hp : π.emitAt s p.1 p.2 with
        | none =>
            simp only [List.filterMap_cons, List.filter_cons, hp, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte] at hk₁ hk₂ ⊢
            exact ih k hk₁ hk₂
        | some τ =>
            simp only [List.filterMap_cons, List.filter_cons, hp, Option.isSome_some,
              ↓reduceIte] at hk₁ hk₂ ⊢
            cases k with
            | zero =>
                simp only [List.getElem_cons_zero]
                have hτ : π.Eval s p.1 (π.head τ p.2) true := (emitAt_eq_some_iff hπ).mp hp
                constructor
                · intro h; subst h; exact hτ
                · intro hσ; exact (hπ s p.2 p.1).1 τ σ hτ hσ
            | succ k' =>
                simp only [List.getElem_cons_succ]
                exact ih k' _ _
  have h1 := haux (lexPairs s.length m) x.val
    (by rw [← transduction_eq_filterMap_lexPairs]; exact x.isLt)
    (by rw [← activePairs, ← length_transduction_eq_activePairs]; exact x.isLt)
  dsimp only at h1 ⊢
  convert h1 using 1
  · simp only [transduction_eq_filterMap_lexPairs]
  · rfl

/-- For a strict interpretation, `emitBlock s q` has exact length `m`. -/
theorem length_emitBlock_of_strict {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.Strict) (s : List β) (q : Fin s.length) :
    (π.emitBlock s q).length = m := by
  unfold emitBlock
  have hsome : ∀ r ∈ List.finRange m, (π.emitAt s q r).isSome := by
    intro r _
    rcases hπ.2 s r q with ⟨σ, hσ⟩
    rw [(emitAt_eq_some_iff hπ.1).mpr hσ]
    rfl
  have haux : ∀ (l : List (Fin m)), (∀ r ∈ l, (π.emitAt s q r).isSome) →
      (l.filterMap (π.emitAt s q)).length = l.length := by
    intro l hl
    induction l with
    | nil => rfl
    | cons r rs ih =>
        have hr := hl r List.mem_cons_self
        cases h : π.emitAt s q r with
        | none => simp [h] at hr
        | some σ =>
            simp only [List.filterMap_cons, h, List.length_cons]
            exact congrArg Nat.succ (ih (fun r' hr' ↦ hl r' (List.mem_cons_of_mem _ hr')))
  rw [haux _ hsome, List.length_finRange]

/-- Strict specialization of `def:transduction`: `|⟦π⟧(s)| = m * |s|`. -/
theorem length_transduction_of_strict {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.Strict) (s : List β) :
    (π.transduction s).length = m * s.length := by
  unfold transduction
  rw [List.length_flatMap]
  have hmap : (List.finRange s.length).map (fun q ↦ (π.emitBlock s q).length) =
      (List.finRange s.length).map (fun _ ↦ m) := by
    refine List.map_congr_left ?_
    intro q _
    exact length_emitBlock_of_strict hπ s q
  rw [hmap, list_sum_map_const, List.length_finRange]

/-- Strict specialization of `def:transduction`: for `x < m * |s|`, index `x` carries `σ` iff
`s, (x / m) ⊢ π(σ, x % m) → ⊤`. -/
theorem transduction_getElem_of_strict {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.Strict) (s : List β) (x : Fin (π.transduction s).length) (σ : α) :
    have hm : 0 < m := by
      have hx : x.val < m * s.length :=
        length_transduction_of_strict hπ s ▸ x.isLt
      by_contra h0
      have : m = 0 := by omega
      simp [this] at hx
    have hq : x.val / m < s.length := by
      have hx : x.val < m * s.length :=
        length_transduction_of_strict hπ s ▸ x.isLt
      exact Nat.div_lt_of_lt_mul hx
    (π.transduction s)[x.val]'x.isLt = σ ↔
      π.Eval s ⟨x.val / m, hq⟩ (π.head σ ⟨x.val % m, Nat.mod_lt _ hm⟩) true := by
  intro hm hq
  have h1 : ∀ (n : ℕ) (f : Fin n → Fin m → α) (k : ℕ) (hk : k < m * n),
      have hlen : ((List.finRange n).flatMap (fun q ↦ (List.finRange m).map (f q))).length =
          m * n := by
        rw [List.length_flatMap]
        have hmap : (List.finRange n).map (fun q ↦ ((List.finRange m).map (f q)).length) =
            (List.finRange n).map (fun _ ↦ m) := by
          refine List.map_congr_left ?_
          intro q _
          simp
        rw [hmap, list_sum_map_const, List.length_finRange]
      ((List.finRange n).flatMap (fun q ↦ (List.finRange m).map (f q)))[k]'(by omega) =
        f ⟨k / m, Nat.div_lt_of_lt_mul hk⟩ ⟨k % m, Nat.mod_lt _ hm⟩ := by
    intro n f k hk
    induction n generalizing k with
    | zero => simp at hk
    | succ n ih =>
        have hfr : List.finRange (n + 1) =
            (0 : Fin (n + 1)) :: (List.finRange n).map Fin.succ := List.finRange_succ
        have hfm : (List.finRange (n + 1)).flatMap (fun q ↦ (List.finRange m).map (f q)) =
            (List.finRange m).map (f 0) ++
              (List.finRange n).flatMap (fun q ↦ (List.finRange m).map (f q.succ)) := by
          rw [hfr, List.flatMap_cons, List.flatMap_map]
        simp only [hfm]
        by_cases hkm : k < m
        · rw [List.getElem_append_left (by simp [hkm])]
          simp only [List.getElem_map, List.getElem_finRange]
          congr 1
          · ext; exact (Nat.div_eq_of_lt hkm).symm
          · ext; exact (Nat.mod_eq_of_lt hkm).symm
        · rw [List.getElem_append_right (by simp; omega)]
          have hlen0 : ((List.finRange m).map (f 0)).length = m := by simp
          simp only [hlen0]
          have hk' : k - m < m * n := by
            have : m * (n + 1) = m * n + m := by ring
            omega
          have hih := ih (fun q r ↦ f q.succ r) (k - m) hk'
          convert hih using 2
          · ext
            simp only [Fin.val_succ]
            have := Nat.div_eq_sub_div hm (Nat.le_of_not_lt hkm)
            omega
          · ext
            have := Nat.mod_eq_sub_mod (Nat.le_of_not_lt hkm)
            omega
  let f : Fin s.length → Fin m → α := fun q r ↦ (hπ.2 s r q).choose
  have hf_eval : ∀ q r, π.Eval s q (π.head (f q r) r) true := fun q r ↦ (hπ.2 s r q).choose_spec
  have htr : π.transduction s =
      (List.finRange s.length).flatMap (fun q ↦ (List.finRange m).map (f q)) := by
    unfold transduction emitBlock
    congr 1
    funext q
    have haux : ∀ (l : List (Fin m)),
        l.filterMap (π.emitAt s q) = l.map (f q) := by
      intro l
      induction l with
      | nil => rfl
      | cons r rs ih =>
          have h1 : π.emitAt s q r = some (f q r) :=
            (emitAt_eq_some_iff hπ.1).mpr (hf_eval q r)
          simp [h1, ih]
    exact haux (List.finRange m)
  have hx' : x.val < m * s.length :=
    length_transduction_of_strict hπ s ▸ x.isLt
  have hget : (π.transduction s)[x.val]'x.isLt =
      f ⟨x.val / m, hq⟩ ⟨x.val % m, Nat.mod_lt _ hm⟩ := by
    have hsub := h1 s.length f x.val hx'
    convert hsub using 1
    simp [htr]
  rw [hget]
  constructor
  · intro heq
    rw [← heq]
    exact hf_eval _ _
  · intro hev
    exact (hπ.1 s _ _).1 _ _ (hf_eval _ _) hev

/-- Reindex the recursive function names of an interpretation along an equivalence. -/
def reindex {α β F G : Type*} {m : ℕ} (e : F ≃ G) (π : Interpretation α β m F) :
    Interpretation α β m G where
  toHeadlessBMRS := π.toHeadlessBMRS.reindex e
  head σ i := (π.head σ i).mapFun e

theorem eval_reindex_head_iff {α β F G : Type*} {m : ℕ} (e : F ≃ G)
    (π : Interpretation α β m F) {s : List β} {x : Fin s.length} {σ : α} {i : Fin m} {b : Bool} :
    (π.reindex e).Eval s x ((π.reindex e).head σ i) b ↔ π.Eval s x (π.head σ i) b :=
  HeadlessBMRS.eval_reindex_iff e π.toHeadlessBMRS

theorem wellDefined_reindex_iff {α β F G : Type*} {m : ℕ} (e : F ≃ G)
    (π : Interpretation α β m F) :
    (π.reindex e).WellDefined ↔ π.WellDefined := by
  simp only [WellDefined, eval_reindex_head_iff]

theorem strict_reindex_iff {α β F G : Type*} {m : ℕ} (e : F ≃ G)
    (π : Interpretation α β m F) :
    (π.reindex e).Strict ↔ π.Strict := by
  simp only [Strict, wellDefined_reindex_iff, eval_reindex_head_iff]

theorem transduction_reindex {α β F G : Type*} {m : ℕ} (e : F ≃ G)
    (π : Interpretation α β m F) (s : List β) :
    (π.reindex e).transduction s = π.transduction s := by
  unfold transduction emitBlock
  congr 1
  funext q
  congr 1
  funext r
  classical
  unfold emitAt
  have hpred : (fun σ ↦ (π.reindex e).Eval s q ((π.reindex e).head σ r) true) =
      (fun σ ↦ π.Eval s q (π.head σ r) true) := by
    funext σ
    exact propext (eval_reindex_head_iff e π)
  simp only [hpred]

theorem isPredBMRS_reindex_iff {α β F G : Type*} {m : ℕ} (e : F ≃ G)
    (π : Interpretation α β m F) :
    (π.reindex e).IsPredBMRS ↔ π.IsPredBMRS := by
  constructor
  · rintro ⟨hb, hh⟩
    refine ⟨fun f ↦ ?_, fun σ i ↦ ?_⟩
    · have h1 := hb (e f)
      simp only [reindex, HeadlessBMRS.reindex, Equiv.symm_apply_apply] at h1
      have h2 := Term.hasNoSucc_mapFun (g := e.symm) h1
      rwa [Term.mapFun_comp, Equiv.symm_comp_self, Term.mapFun_id] at h2
    · have h1 := hh σ i
      simp only [reindex] at h1
      have h2 := Term.hasNoSucc_mapFun (g := e.symm) h1
      rwa [Term.mapFun_comp, Equiv.symm_comp_self, Term.mapFun_id] at h2
  · rintro ⟨hb, hh⟩
    refine ⟨fun g ↦ Term.hasNoSucc_mapFun (hb (e.symm g)),
      fun σ i ↦ Term.hasNoSucc_mapFun (hh σ i)⟩

theorem isSuccBMRS_reindex_iff {α β F G : Type*} {m : ℕ} (e : F ≃ G)
    (π : Interpretation α β m F) :
    (π.reindex e).IsSuccBMRS ↔ π.IsSuccBMRS := by
  constructor
  · rintro ⟨hb, hh⟩
    refine ⟨fun f ↦ ?_, fun σ i ↦ ?_⟩
    · have h1 := hb (e f)
      simp only [reindex, HeadlessBMRS.reindex, Equiv.symm_apply_apply] at h1
      have h2 := Term.hasNoPred_mapFun (g := e.symm) h1
      rwa [Term.mapFun_comp, Equiv.symm_comp_self, Term.mapFun_id] at h2
    · have h1 := hh σ i
      simp only [reindex] at h1
      have h2 := Term.hasNoPred_mapFun (g := e.symm) h1
      rwa [Term.mapFun_comp, Equiv.symm_comp_self, Term.mapFun_id] at h2
  · rintro ⟨hb, hh⟩
    refine ⟨fun g ↦ Term.hasNoPred_mapFun (hb (e.symm g)),
      fun σ i ↦ Term.hasNoPred_mapFun (hh σ i)⟩

/-- Left-right syntactic dual of an interpretation: dualizes terms and reverses copy order. -/
def dual {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) : Interpretation α β m F where
  toHeadlessBMRS := π.toHeadlessBMRS.dual
  head σ i := (π.head σ i.rev).dual

theorem isPredBMRS_dual_iff {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) :
    π.dual.IsPredBMRS ↔ π.IsSuccBMRS := by
  constructor
  · rintro ⟨hb, hh⟩
    refine ⟨fun f ↦ (Term.hasNoSucc_dual_iff _).mp (hb f), fun σ i ↦ ?_⟩
    have h := (Term.hasNoSucc_dual_iff _).mp (hh σ i.rev)
    simpa [Fin.rev_rev] using h
  · rintro ⟨hb, hh⟩
    exact ⟨fun f ↦ (Term.hasNoSucc_dual_iff _).mpr (hb f),
      fun σ i ↦ (Term.hasNoSucc_dual_iff _).mpr (hh σ i.rev)⟩

theorem isSuccBMRS_dual_iff {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) :
    π.dual.IsSuccBMRS ↔ π.IsPredBMRS := by
  constructor
  · rintro ⟨hb, hh⟩
    refine ⟨fun f ↦ (Term.hasNoPred_dual_iff _).mp (hb f), fun σ i ↦ ?_⟩
    have h := (Term.hasNoPred_dual_iff _).mp (hh σ i.rev)
    simpa [Fin.rev_rev] using h
  · rintro ⟨hb, hh⟩
    exact ⟨fun f ↦ (Term.hasNoPred_dual_iff _).mpr (hb f),
      fun σ i ↦ (Term.hasNoPred_dual_iff _).mpr (hh σ i.rev)⟩

theorem wellDefined_dual {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.WellDefined) : π.dual.WellDefined := by
  intro s i x
  have hev : ∀ σ b, π.dual.Eval s x (π.dual.head σ i) b ↔
      π.Eval s.reverse (revIdx x) (π.head σ i.rev) b := by
    intro σ b
    have h1 := HeadlessBMRS.eval_dual_bool_iff (p := π.toHeadlessBMRS) (s := s.reverse)
      (x := revIdx x) (t := π.head σ i.rev) (b := b)
    have hrev : ∀ (u : List β) (hu : u = s) (y : Fin u.length), y.val = x.val →
        (π.dual.Eval u y (π.dual.head σ i) b ↔ π.dual.Eval s x (π.dual.head σ i) b) := by
      rintro _ rfl y hy
      have : y = x := Fin.ext hy
      rw [this]
    rw [← hrev s.reverse.reverse (List.reverse_reverse s) (revIdx (revIdx x))
      (by simp [revIdx_val, List.length_reverse]; have := x.isLt; omega)]
    exact h1
  refine ⟨fun σ₁ σ₂ h₁ h₂ ↦ (hπ s.reverse i.rev (revIdx x)).1 σ₁ σ₂
      ((hev σ₁ true).mp h₁) ((hev σ₂ true).mp h₂),
    fun τ ↦ ?_⟩
  rcases (hπ s.reverse i.rev (revIdx x)).2 τ with ht | hf
  · exact Or.inl ((hev τ true).mpr ht)
  · exact Or.inr ((hev τ false).mpr hf)

private theorem filterMap_reverse {α β : Type*} (f : α → Option β) (l : List α) :
    (l.reverse.filterMap f) = (l.filterMap f).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.reverse_cons, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      cases f a <;> simp [ih]

private theorem flatMap_reverse {α β : Type*} (f : α → List β) (l : List α) :
    (l.flatMap f).reverse = l.reverse.flatMap (fun a ↦ (f a).reverse) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp [List.flatMap_cons, List.reverse_append, ih]

private theorem finRange_reverse (n : ℕ) :
    (List.finRange n).reverse = (List.finRange n).map Fin.rev := by
  refine List.ext_getElem (by simp) ?_
  intro i h₁ h₂
  simp only [List.getElem_reverse, List.getElem_finRange, List.length_finRange,
    List.getElem_map]
  ext
  simp only [Fin.val_rev, Fin.val_cast]
  omega

/-- Semantic left-right duality: `⟦π.dual⟧(s) = (⟦π⟧(s.reverse)).reverse`. -/
theorem transduction_dual {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.WellDefined) (s : List β) :
    π.dual.transduction s = (π.transduction s.reverse).reverse := by
  unfold transduction emitBlock
  rw [flatMap_reverse, finRange_reverse, List.flatMap_map]
  have hwd := wellDefined_dual hπ
  have heq_len : List.finRange s.reverse.length =
      (List.finRange s.length).map (fun q ↦ Fin.cast (List.length_reverse.symm) q) := by
    refine List.ext_getElem (by simp) ?_
    intro i _ _
    simp
  rw [heq_len, List.flatMap_map]
  congr 1
  funext q
  rw [← filterMap_reverse, finRange_reverse, List.filterMap_map]
  congr 1
  funext r
  have hrev_idx : (Fin.cast List.length_reverse.symm q).rev = revIdx q := by
    ext
    simp only [Fin.val_rev, Fin.val_cast, revIdx_val, List.length_reverse]
    omega
  rw [hrev_idx]
  have hev : ∀ σ, π.dual.Eval s q (π.dual.head σ r) true ↔
      π.Eval s.reverse (revIdx q) (π.head σ r.rev) true := by
    intro σ
    have h1 := HeadlessBMRS.eval_dual_bool_iff (p := π.toHeadlessBMRS) (s := s.reverse)
      (x := revIdx q) (t := π.head σ r.rev) (b := true)
    have hrev : ∀ (u : List β) (hu : u = s) (y : Fin u.length), y.val = q.val →
        (π.dual.Eval u y (π.dual.head σ r) true ↔ π.dual.Eval s q (π.dual.head σ r) true) := by
      rintro _ rfl y hy
      have : y = q := Fin.ext hy
      rw [this]
    rw [← hrev s.reverse.reverse (List.reverse_reverse s) (revIdx (revIdx q))
      (by simp [revIdx_val, List.length_reverse]; have := q.isLt; omega)]
    exact h1
  simp only [Function.comp_apply]
  cases h : π.emitAt s.reverse (revIdx q) r.rev with
  | none =>
      rw [emitAt_eq_none_iff] at h ⊢
      intro ⟨σ, hσ⟩
      exact h ⟨σ, (hev σ).mp hσ⟩
  | some σ =>
      rw [emitAt_eq_some_iff hπ] at h
      exact (emitAt_eq_some_iff hwd).mpr ((hev σ).mpr h)

end Interpretation

/-! ## Section 4 Example (`main.tex:486-499`): `aaaa ↦ 789789789789` -/

/-- The Section 4 illustrative 3-fold interpretation mapping `a^n ↦ (7, 8, 9)^n`. -/
def section4Example : Interpretation (Fin 3) Unit 3 Empty where
  defs := Empty.elim
  head σ i := if σ = i then .char () .var else .ff

theorem section4Example_strict : section4Example.Strict := by
  rw [Interpretation.strict_iff_existsUnique]
  intro s i x
  refine ⟨i, ?_, fun τ hne ↦ ?_⟩
  · simp only [section4Example, ↓reduceIte]
    exact .charTrue (.var x) (Subsingleton.elim _ _)
  · simp only [section4Example, hne, ↓reduceIte]
    exact .ff x

theorem section4Example_transduction_four :
    section4Example.transduction [(), (), (), ()] =
      [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2] := by
  have hlen : (section4Example.transduction [(), (), (), ()]).length = 12 := by
    rw [Interpretation.length_transduction_of_strict section4Example_strict]
    rfl
  refine List.ext_getElem (by simpa using hlen) ?_
  intro k hk₁ hk₂
  have h := Interpretation.transduction_getElem_of_strict section4Example_strict
    [(), (), (), ()] ⟨k, hk₁⟩ ([0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2][k]'hk₂)
  refine h.mpr ?_
  have hmod : ([0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2][k]'hk₂ : Fin 3) =
      ⟨k % 3, Nat.mod_lt _ (by omega)⟩ := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp at hk₂
      omega
  simp only [section4Example, hmod, ↓reduceIte]
  exact .charTrue (.var _) (Subsingleton.elim _ _)

end Papers.arxiv_2302_03074

end
