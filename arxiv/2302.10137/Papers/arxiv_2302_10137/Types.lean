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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

/-!
# Kinds, Pre-types, and Kinding for Pluralistic HOL

This module formalizes Section 2.1 (kinds, type-formers, pre-types, type-variable substitution,
and the kinding relation) of Martin Berger and Dominic P. Mulligan, *"A modest proposal: explicit
support for foundational pluralism"* (`arXiv:2302.10137`, `main.tex`,
lines 206–295).

## Main definitions

* `Papers.arxiv_2302_10137.Kind`: the grammar of kinds `κ ::= ⋆ | ⋆ ⇒ κ`, isomorphic to `ℕ`.
* `Papers.arxiv_2302_10137.TyFormer`: countably infinite family of type-formers indexed by
  kind, containing distinguished `prop : ⋆`, `arr : ⋆ ⇒ ⋆ ⇒ ⋆`, `bool : ⋆`, and `set : ⋆ ⇒ ⋆`.
* `Papers.arxiv_2302_10137.PreType`: pre-types `τ ::= α | F:κ | τ τ'`.
* `Papers.arxiv_2302_10137.PreType.ftv` and `Papers.arxiv_2302_10137.PreType.subst`: free
  type variables and type-variable substitution.
* `Papers.arxiv_2302_10137.HasKind`: the kinding relation `⊢ τ : κ` with rules `(Kv)`, `(Kf)`,
  and `(Ka)`.

## Main results

* `kind_equiv_nat`: kinds are isomorphic to `ℕ` (`main.tex:214`).
* `PreType.subst_id`: `lemm.pre-type.type-variable.substitution.identity` (`main.tex:236-239`).
* `PreType.subst_of_notMem_ftv`:
  `lemm.pre-type.type-variable.substitution.garbage.collection` (`main.tex:241-244`).
* `PreType.subst_comm`: `lemm.pre-type.type-variable.substitution.commute` (`main.tex:246-249`).
* `PreType.ftv_subst_subset`:
  `lemm.pre-type.type-variable.substitution.free.type-variable.reducing` (`main.tex:251-254`).
* `HasKind.subst`:
  `lemm.pre-type.type-variable.substitution.preserves.kinding` (`main.tex:283-286`).
* `HasKind.unique`: `lemm.kinding.relation.unicity` (`main.tex:288-291`).
-/

public section

namespace Papers.arxiv_2302_10137

/-- Grammar of kinds `κ ::= ⋆ | ⋆ ⇒ κ` (`main.tex:210-212`). -/
inductive Kind : Type
  | star : Kind
  | arrow : Kind → Kind
  deriving DecidableEq, Repr

/-- Convert a kind to its arity as a natural number. -/
def Kind.toNat : Kind → ℕ
  | .star => 0
  | .arrow κ => κ.toNat + 1

/-- Convert a natural number arity to the corresponding kind. -/
def Kind.ofNat : ℕ → Kind
  | 0 => .star
  | n + 1 => .arrow (.ofNat n)

@[simp]
theorem Kind.toNat_star : Kind.star.toNat = 0 := by rfl

@[simp]
theorem Kind.toNat_arrow (κ : Kind) : (Kind.arrow κ).toNat = κ.toNat + 1 := by rfl

@[simp]
theorem Kind.ofNat_zero : Kind.ofNat 0 = .star := by rfl

@[simp]
theorem Kind.ofNat_succ (n : ℕ) : Kind.ofNat (n + 1) = .arrow (.ofNat n) := by rfl

theorem Kind.ofNat_toNat (κ : Kind) : Kind.ofNat κ.toNat = κ := by
  induction κ with
  | star => simp
  | arrow κ ih => simp [ih]

theorem Kind.toNat_ofNat (n : ℕ) : (Kind.ofNat n).toNat = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Kinds are isomorphic to the natural numbers (`main.tex:214`). -/
def kindEquivNat : Kind ≃ ℕ where
  toFun := Kind.toNat
  invFun := Kind.ofNat
  left_inv := Kind.ofNat_toNat
  right_inv := Kind.toNat_ofNat

/-- Type-formers associated with each kind `κ`, containing distinguished `prop : ⋆`,
`arr : ⋆ ⇒ ⋆ ⇒ ⋆`, `bool : ⋆`, `set : ⋆ ⇒ ⋆`, and a countably infinite supply `user κ n`
at every kind (`main.tex:219-229`, `1051`, `1068`). -/
inductive TyFormer : Kind → Type
  | prop : TyFormer .star
  | arr : TyFormer (.arrow (.arrow .star))
  | bool : TyFormer .star
  | set : TyFormer (.arrow .star)
  | user (κ : Kind) (n : ℕ) : TyFormer κ
  deriving DecidableEq, Repr

/-- At every kind `κ`, there are infinitely many type-formers (`main.tex:219`). -/
theorem tyFormer_user_injective (κ : Kind) : Function.Injective (TyFormer.user κ) := by
  intro m n h
  cases h
  rfl

/-- Grammar of pre-types `τ ::= α | F:κ | τ τ'` (`main.tex:231-233`). -/
inductive PreType : Type
  | var (α : ℕ) : PreType
  | former (κ : Kind) (F : TyFormer κ) : PreType
  | app (τ₁ τ₂ : PreType) : PreType
  deriving DecidableEq, Repr

namespace PreType

/-- Distinguished type of propositions `Prop : ⋆` (`main.tex:223-226`). -/
@[expose] def prop : PreType := .former .star .prop

/-- Distinguished function-arrow type-former `(→) : ⋆ ⇒ ⋆ ⇒ ⋆` (`main.tex:223`). -/
@[expose] def arrFormer : PreType := .former (.arrow (.arrow .star)) .arr

/-- Function type `τ₁ → τ₂`, represented as `((→) τ₁) τ₂` (`main.tex:293-294`). -/
@[expose] def arrow (τ₁ τ₂ : PreType) : PreType := .app (.app arrFormer τ₁) τ₂

/-- Distinguished Boolean datatype `Bool : ⋆` (`main.tex:227`, `1051`). -/
@[expose] def bool : PreType := .former .star .bool

/-- Distinguished set type-former `Set : ⋆ ⇒ ⋆` (`main.tex:1068`). -/
def setFormer : PreType := .former (.arrow .star) .set

/-- Set type `Set τ` (`main.tex:1068`). -/
def set (τ : PreType) : PreType := .app setFormer τ

theorem arrow_inj {τ₁ τ₂ σ₁ σ₂ : PreType} (h : arrow τ₁ τ₂ = arrow σ₁ σ₂) :
    τ₁ = σ₁ ∧ τ₂ = σ₂ := by
  cases h
  exact ⟨rfl, rfl⟩

/-- No pre-type equals a function type with itself as domain. -/
theorem ne_arrow_left (τ σ : PreType) : τ ≠ arrow τ σ := by
  intro h
  have hsz := congrArg sizeOf h
  have hlt : sizeOf τ < sizeOf (arrow τ σ) := by
    simp only [arrow, arrFormer, PreType.app.sizeOf_spec]
    omega
  omega

/-- `Prop` is distinct from every function type `τ₁ → τ₂`. -/
theorem prop_ne_arrow (τ₁ τ₂ : PreType) : prop ≠ arrow τ₁ τ₂ := by
  intro h
  cases h

/-- `Bool` is distinct from `Prop`. -/
theorem bool_ne_prop : bool ≠ prop := by
  intro h
  cases h

/-- The finite set `ftv(τ)` of free type variables occurring in a pre-type `τ` (`main.tex:234`). -/
def ftv : PreType → Finset ℕ
  | .var α => {α}
  | .former _ _ => ∅
  | .app τ₁ τ₂ => τ₁.ftv ∪ τ₂.ftv

@[simp]
theorem ftv_var (α : ℕ) : (PreType.var α).ftv = {α} := by rfl

@[simp]
theorem ftv_former (κ : Kind) (F : TyFormer κ) : (PreType.former κ F).ftv = ∅ := by rfl

@[simp]
theorem ftv_app (τ₁ τ₂ : PreType) : (PreType.app τ₁ τ₂).ftv = τ₁.ftv ∪ τ₂.ftv := by rfl

@[simp]
theorem ftv_prop : PreType.prop.ftv = ∅ := by rfl

@[simp]
theorem ftv_bool : PreType.bool.ftv = ∅ := by rfl

@[simp]
theorem ftv_arrow (τ₁ τ₂ : PreType) : (PreType.arrow τ₁ τ₂).ftv = τ₁.ftv ∪ τ₂.ftv := by
  simp [arrow, arrFormer]

@[simp]
theorem ftv_set (τ : PreType) : (PreType.set τ).ftv = τ.ftv := by
  simp [set, setFormer]

/-- Type-variable substitution `τ[β := τ']` on pre-types (`main.tex:234`). -/
def subst (τ : PreType) (β : ℕ) (τ' : PreType) : PreType :=
  match τ with
  | .var α => if α = β then τ' else .var α
  | .former κ F => .former κ F
  | .app τ₁ τ₂ => .app (τ₁.subst β τ') (τ₂.subst β τ')

@[simp]
theorem subst_var (α β : ℕ) (τ' : PreType) :
    (PreType.var α).subst β τ' = if α = β then τ' else .var α := by rfl

@[simp]
theorem subst_former (κ : Kind) (F : TyFormer κ) (β : ℕ) (τ' : PreType) :
    (PreType.former κ F).subst β τ' = .former κ F := by rfl

@[simp]
theorem subst_app (τ₁ τ₂ : PreType) (β : ℕ) (τ' : PreType) :
    (PreType.app τ₁ τ₂).subst β τ' = .app (τ₁.subst β τ') (τ₂.subst β τ') := by rfl

@[simp]
theorem subst_prop (β : ℕ) (τ' : PreType) : PreType.prop.subst β τ' = .prop := by rfl

@[simp]
theorem subst_bool (β : ℕ) (τ' : PreType) : PreType.bool.subst β τ' = .bool := by rfl

@[simp]
theorem subst_arrow (τ₁ τ₂ : PreType) (β : ℕ) (τ' : PreType) :
    (PreType.arrow τ₁ τ₂).subst β τ' = PreType.arrow (τ₁.subst β τ') (τ₂.subst β τ') := by rfl

@[simp]
theorem subst_set (τ : PreType) (β : ℕ) (τ' : PreType) :
    (PreType.set τ).subst β τ' = PreType.set (τ.subst β τ') := by rfl

/-- `lemm.pre-type.type-variable.substitution.identity` (`main.tex:236-239`):
`τ[α := α] = τ`. -/
@[simp]
theorem subst_id (τ : PreType) (α : ℕ) : τ.subst α (.var α) = τ := by
  induction τ with
  | var γ =>
    simp only [subst_var]
    split_ifs with h
    · subst h; rfl
    · rfl
  | former _ _ => rfl
  | app τ₁ τ₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- `lemm.pre-type.type-variable.substitution.garbage.collection` (`main.tex:241-244`):
If `β ∉ ftv(τ)`, then `τ[β := τ'] = τ`. -/
theorem subst_of_notMem_ftv {τ τ' : PreType} {β : ℕ} (h : β ∉ τ.ftv) :
    τ.subst β τ' = τ := by
  induction τ with
  | var α =>
    simp only [ftv_var, Finset.mem_singleton] at h
    simp [subst_var, Ne.symm h]
  | former _ _ => rfl
  | app τ₁ τ₂ ih₁ ih₂ =>
    simp only [ftv_app, Finset.mem_union, not_or] at h
    simp [ih₁ h.1, ih₂ h.2]

/-- `lemm.pre-type.type-variable.substitution.commute` (`main.tex:246-249`):
Under the permutative convention (`β ≠ γ`, `main.tex:217`), if `β ∉ ftv(τ'')`, then
`τ[β := τ'][γ := τ''] = τ[γ := τ''][β := τ'[γ := τ'']]`. -/
theorem subst_comm {τ τ' τ'' : PreType} {β γ : ℕ} (hβγ : β ≠ γ) (hβ : β ∉ τ''.ftv) :
    (τ.subst β τ').subst γ τ'' = (τ.subst γ τ'').subst β (τ'.subst γ τ'') := by
  induction τ with
  | var α =>
    by_cases hαβ : α = β
    · subst hαβ
      simp [subst_var, hβγ]
    · by_cases hαγ : α = γ
      · subst hαγ
        simp [subst_var, hαβ, subst_of_notMem_ftv hβ]
      · simp [subst_var, hαβ, hαγ]
  | former _ _ => rfl
  | app τ₁ τ₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- `lemm.pre-type.type-variable.substitution.free.type-variable.reducing` (`main.tex:251-254`):
`ftv(τ[β := τ']) ⊆ (ftv(τ) \ {β}) ∪ ftv(τ')`. -/
theorem ftv_subst_subset (τ τ' : PreType) (β : ℕ) :
    (τ.subst β τ').ftv ⊆ (τ.ftv.erase β) ∪ τ'.ftv := by
  induction τ with
  | var α =>
    intro γ hγ
    simp only [subst_var] at hγ
    split_ifs at hγ with h
    · exact Finset.mem_union_right _ hγ
    · simp only [ftv_var, Finset.mem_singleton] at hγ
      subst hγ
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, Finset.mem_singleton_self γ⟩)
  | former _ _ => simp
  | app τ₁ τ₂ ih₁ ih₂ =>
    intro γ hγ
    simp only [subst_app, ftv_app, Finset.mem_union] at hγ
    rcases hγ with hγ | hγ
    · rcases Finset.mem_union.mp (ih₁ hγ) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_left _ h1.2⟩)
      · exact Finset.mem_union_right _ h2
    · rcases Finset.mem_union.mp (ih₂ hγ) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_right _ h1.2⟩)
      · exact Finset.mem_union_right _ h2

end PreType

/-- The kinding relation `⊢ τ : κ` on pre-types (`main.tex:256-280`), with rules `(Kv)`, `(Kf)`,
and `(Ka)`. -/
inductive HasKind : PreType → Kind → Prop
  | var (α : ℕ) : HasKind (.var α) .star
  | former (κ : Kind) (F : TyFormer κ) : HasKind (.former κ F) κ
  | app {τ τ' : PreType} {κ : Kind} :
      HasKind τ (.arrow κ) → HasKind τ' .star → HasKind (.app τ τ') κ

namespace HasKind

/-- `Prop` is a well-kinded type (`⊢ Prop : ⋆`). -/
theorem prop : HasKind .prop .star :=
  .former .star .prop

/-- `Bool` is a well-kinded type (`⊢ Bool : ⋆`). -/
theorem bool : HasKind .bool .star :=
  .former .star .bool

/-- Whenever `⊢ τ₁ : ⋆` and `⊢ τ₂ : ⋆`, the function type `τ₁ → τ₂` has kind `⋆`
(`main.tex:293`). -/
theorem arrow {τ₁ τ₂ : PreType} (h₁ : HasKind τ₁ .star) (h₂ : HasKind τ₂ .star) :
    HasKind (τ₁.arrow τ₂) .star :=
  .app (.app (.former _ .arr) h₁) h₂

/-- Whenever `⊢ τ : ⋆`, `Set τ` has kind `⋆` (`main.tex:1068`). -/
theorem set {τ : PreType} (h : HasKind τ .star) : HasKind τ.set .star :=
  .app (.former _ .set) h

/-- Inversion for kinding of a function type `τ₁ → τ₂`. -/
theorem arrow_inv {τ₁ τ₂ : PreType} {κ : Kind} (h : HasKind (τ₁.arrow τ₂) κ) :
    κ = .star ∧ HasKind τ₁ .star ∧ HasKind τ₂ .star := by
  cases h with
  | app hfun h₂ =>
    cases hfun with
    | app harr h₁ =>
      cases harr
      exact ⟨rfl, h₁, h₂⟩

/-- `lemm.pre-type.type-variable.substitution.preserves.kinding` (`main.tex:283-286`):
If `⊢ τ : κ` and `⊢ τ' : ⋆`, then `⊢ τ[β := τ'] : κ`. -/
theorem subst {τ τ' : PreType} {κ : Kind} {β : ℕ}
    (hτ : HasKind τ κ) (hτ' : HasKind τ' .star) : HasKind (τ.subst β τ') κ := by
  induction hτ with
  | var α =>
    simp only [PreType.subst_var]
    split_ifs
    · exact hτ'
    · exact .var α
  | former κ F => exact .former κ F
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂

/-- `lemm.kinding.relation.unicity` (`main.tex:288-291`):
If `⊢ τ : κ` and `⊢ τ : κ'`, then `κ = κ'`. -/
theorem unique {τ : PreType} {κ κ' : Kind} (h₁ : HasKind τ κ) (h₂ : HasKind τ κ') :
    κ = κ' := by
  induction h₁ generalizing κ' with
  | var _ =>
    cases h₂
    rfl
  | former _ _ =>
    cases h₂
    rfl
  | app _ _ ih₁ _ =>
    cases h₂ with
    | app h₂' _ =>
      have heq := ih₁ h₂'
      cases heq
      rfl

/-- The function-arrow type-former `(→)` does not have kind `⋆`. -/
theorem not_arrFormer_star : ¬ HasKind PreType.arrFormer .star := by
  intro h
  have huniq := HasKind.unique h (.former _ .arr)
  cases huniq

end HasKind

end Papers.arxiv_2302_10137

end
