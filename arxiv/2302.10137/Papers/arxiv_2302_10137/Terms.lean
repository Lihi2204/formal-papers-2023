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

public import Papers.arxiv_2302_10137.Types
import Cslib.Foundations.Data.HasFresh
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert

/-!
# Explicitly-Typed Lambda-Terms, Substitutions, and Typing

This module formalizes Section 2.1 (constants, explicitly-typed `λ`-terms up to `α`-equivalence,
type-variable substitution, capture-avoiding term substitution, and the typing relation) of Martin
Berger and Dominic P. Mulligan, *"A modest proposal: explicit support for foundational pluralism"*
(`arXiv:2302.10137`, `main.tex`, lines 296–446).

Terms up to `α`-equivalence are represented canonically via locally closed locally nameless terms
(`Term`), so `α`-equivalence coincides with Lean propositional equality `=` (`main.tex:335`),
while surface constructors `Term.var`, `Term.const`, `Term.app`, and `Term.lam` expose the exact
named grammar of `main.tex:333`.

## Main definitions

* `Papers.arxiv_2302_10137.ConstName`: logical connectives, quantifiers, Boolean constants, and
  a countably infinite family of user constants.
* `Papers.arxiv_2302_10137.TermVar`: explicitly-typed term variables `x:τ`.
* `Papers.arxiv_2302_10137.PreTerm` and `Papers.arxiv_2302_10137.Term`: locally nameless
  pre-terms and locally closed `λ`-terms identified up to `α`-equivalence.
* `Papers.arxiv_2302_10137.Term.fv`, `Term.ftv`, `Term.typeSubst`, `Term.subst`: free term
  variables, free type variables, type-variable substitution, and capture-avoiding substitution.
* `Papers.arxiv_2302_10137.HasType`: the typing relation `⊢ r : τ` (`(Tv)`, `(Tc)`, `(Ta)`,
  `(Tl)`).

## Main results

* `Term.typeSubst_id`, `Term.typeSubst_of_notMem_ftv`, `Term.typeSubst_comm`,
  `Term.ftv_typeSubst_subset`: type-variable substitution lemmas (`main.tex:343-361`).
* `Term.subst_id`, `Term.subst_of_notMem_fv`, `Term.fv_subst_subset`, `Term.subst_comm`:
  capture-avoiding term substitution lemmas (`main.tex:366-384`).
* `HasType.implies_kinding`, `HasType.unique`, `HasType.typeSubst`, `HasType.subst`: typing
  metatheory lemmas (`main.tex:424-442`).
-/

public section

namespace Papers.arxiv_2302_10137

/-- Constant names, including the logical connectives and quantifiers (`main.tex:300-308`),
the Boolean constructors and recursor (`main.tex:1051-1057`), and a countably infinite family of
additional constant names (`main.tex:296`). Note that `⟷` coincides with `=` at type `Prop`
(`main.tex:444-445`). -/
inductive ConstName : Type
  | top : ConstName
  | bot : ConstName
  | and : ConstName
  | or : ConstName
  | imp : ConstName
  | not : ConstName
  | eq : ConstName
  | all : ConstName
  | ex : ConstName
  | btrue : ConstName
  | bfalse : ConstName
  | ite : ConstName
  | user (n : ℕ) : ConstName
  deriving DecidableEq, Repr

/-- Explicitly-typed term variables `x:τ` (`main.tex:296-299`). Variables with distinct pre-types
are distinct. -/
@[ext]
structure TermVar : Type where
  /-- Variable identifier. -/
  name : ℕ
  /-- Pre-type annotation carried by the variable. -/
  ty : PreType
  deriving DecidableEq, Repr

/-- Apply a type-variable substitution to a term variable's type annotation. -/
def TermVar.typeSubst (v : TermVar) (β : ℕ) (τ' : PreType) : TermVar :=
  ⟨v.name, v.ty.subst β τ'⟩

@[simp]
theorem TermVar.typeSubst_name (v : TermVar) (β : ℕ) (τ' : PreType) :
    (v.typeSubst β τ').name = v.name := by rfl

@[simp]
theorem TermVar.typeSubst_ty (v : TermVar) (β : ℕ) (τ' : PreType) :
    (v.typeSubst β τ').ty = v.ty.subst β τ' := by rfl

@[simp]
theorem TermVar.typeSubst_id (v : TermVar) (β : ℕ) :
    v.typeSubst β (.var β) = v := by
  ext
  · rfl
  · simp

/-- Locally nameless raw pre-terms underlying `λ`-terms up to `α`-equivalence. -/
inductive PreTerm : Type
  | bvar (k : ℕ) : PreTerm
  | fvar (v : TermVar) : PreTerm
  | const (c : ConstName) (τ : PreType) : PreTerm
  | app (r s : PreTerm) : PreTerm
  | lam (τ : PreType) (body : PreTerm) : PreTerm
  deriving DecidableEq, Repr

namespace PreTerm

/-- Structural size of a pre-term, invariant under variable opening. -/
def depthSize : PreTerm → ℕ
  | .bvar _ => 1
  | .fvar _ => 1
  | .const _ _ => 1
  | .app r s => r.depthSize + s.depthSize + 1
  | .lam _ body => body.depthSize + 1

/-- Local closure at binder depth `k`: every bound variable index is strictly below `k`. -/
def IsLCAt : PreTerm → ℕ → Prop
  | .bvar i, k => i < k
  | .fvar _, _ => True
  | .const _ _, _ => True
  | .app r s, k => r.IsLCAt k ∧ s.IsLCAt k
  | .lam _ body, k => body.IsLCAt (k + 1)

/-- Local closure (`IsLCAt 0`). -/
def IsLC (t : PreTerm) : Prop := t.IsLCAt 0

/-- Opening bound index `k` with pre-term `u`. -/
def openRec : PreTerm → ℕ → PreTerm → PreTerm
  | .bvar i, k, u => if i = k then u else .bvar i
  | .fvar v, _, _ => .fvar v
  | .const c τ, _, _ => .const c τ
  | .app r s, k, u => .app (r.openRec k u) (s.openRec k u)
  | .lam τ body, k, u => .lam τ (body.openRec (k + 1) u)

/-- Closing free variable `v` into bound index `k`. -/
def closeRec : PreTerm → ℕ → TermVar → PreTerm
  | .bvar i, _, _ => .bvar i
  | .fvar w, k, v => if w = v then .bvar k else .fvar w
  | .const c τ, _, _ => .const c τ
  | .app r s, k, v => .app (r.closeRec k v) (s.closeRec k v)
  | .lam τ body, k, v => .lam τ (body.closeRec (k + 1) v)

/-- Free term variables `fv(t)` of a pre-term. -/
def fv : PreTerm → Finset TermVar
  | .bvar _ => ∅
  | .fvar v => {v}
  | .const _ _ => ∅
  | .app r s => r.fv ∪ s.fv
  | .lam _ body => body.fv

/-- Free type variables `ftv(t)` of a pre-term. -/
def ftv : PreTerm → Finset ℕ
  | .bvar _ => ∅
  | .fvar v => v.ty.ftv
  | .const _ τ => τ.ftv
  | .app r s => r.ftv ∪ s.ftv
  | .lam τ body => τ.ftv ∪ body.ftv

/-- Type-variable substitution `t[β := τ']` on pre-terms. -/
def typeSubst : PreTerm → ℕ → PreType → PreTerm
  | .bvar i, _, _ => .bvar i
  | .fvar v, β, τ' => .fvar (v.typeSubst β τ')
  | .const c τ, β, τ' => .const c (τ.subst β τ')
  | .app r s, β, τ' => .app (r.typeSubst β τ') (s.typeSubst β τ')
  | .lam τ body, β, τ' => .lam (τ.subst β τ') (body.typeSubst β τ')

/-- Capture-avoiding free-variable substitution `t[v := s]` on pre-terms. -/
def subst : PreTerm → TermVar → PreTerm → PreTerm
  | .bvar i, _, _ => .bvar i
  | .fvar w, v, s => if w = v then s else .fvar w
  | .const c τ, _, _ => .const c τ
  | .app r₁ r₂, v, s => .app (r₁.subst v s) (r₂.subst v s)
  | .lam τ body, v, s => .lam τ (body.subst v s)

@[simp] theorem depthSize_bvar (i : ℕ) : (PreTerm.bvar i).depthSize = 1 := by rfl
@[simp] theorem depthSize_fvar (v : TermVar) : (PreTerm.fvar v).depthSize = 1 := by rfl
@[simp] theorem depthSize_const (c : ConstName) (τ : PreType) :
    (PreTerm.const c τ).depthSize = 1 := by rfl
@[simp] theorem depthSize_app (r s : PreTerm) :
    (PreTerm.app r s).depthSize = r.depthSize + s.depthSize + 1 := by rfl
@[simp] theorem depthSize_lam (τ : PreType) (body : PreTerm) :
    (PreTerm.lam τ body).depthSize = body.depthSize + 1 := by rfl

@[simp] theorem isLCAt_bvar (k i : ℕ) : (PreTerm.bvar i).IsLCAt k ↔ i < k := by rfl
@[simp] theorem isLCAt_fvar (k : ℕ) (v : TermVar) : (PreTerm.fvar v).IsLCAt k ↔ True := by rfl
@[simp] theorem isLC_fvar (v : TermVar) : (PreTerm.fvar v).IsLC := by trivial
@[simp] theorem isLCAt_const (k : ℕ) (c : ConstName) (τ : PreType) :
    (PreTerm.const c τ).IsLCAt k ↔ True := by rfl
theorem isLCAt_app_iff (k : ℕ) (r s : PreTerm) :
    (PreTerm.app r s).IsLCAt k ↔ r.IsLCAt k ∧ s.IsLCAt k := by rfl
@[simp] theorem isLCAt_lam (k : ℕ) (τ : PreType) (body : PreTerm) :
    (PreTerm.lam τ body).IsLCAt k ↔ body.IsLCAt (k + 1) := by rfl

@[simp] theorem fv_bvar (i : ℕ) : (PreTerm.bvar i).fv = ∅ := by rfl
@[simp] theorem fv_fvar (v : TermVar) : (PreTerm.fvar v).fv = {v} := by rfl
@[simp] theorem fv_const (c : ConstName) (τ : PreType) : (PreTerm.const c τ).fv = ∅ := by rfl
@[simp] theorem fv_app (r s : PreTerm) : (PreTerm.app r s).fv = r.fv ∪ s.fv := by rfl
@[simp] theorem fv_lam (τ : PreType) (body : PreTerm) : (PreTerm.lam τ body).fv = body.fv := by rfl

@[simp] theorem ftv_bvar (i : ℕ) : (PreTerm.bvar i).ftv = ∅ := by rfl
@[simp] theorem ftv_fvar (v : TermVar) : (PreTerm.fvar v).ftv = v.ty.ftv := by rfl
@[simp] theorem ftv_const (c : ConstName) (τ : PreType) : (PreTerm.const c τ).ftv = τ.ftv := by rfl
@[simp] theorem ftv_app (r s : PreTerm) : (PreTerm.app r s).ftv = r.ftv ∪ s.ftv := by rfl
@[simp] theorem ftv_lam (τ : PreType) (body : PreTerm) :
    (PreTerm.lam τ body).ftv = τ.ftv ∪ body.ftv := by rfl

@[simp] theorem openRec_bvar (k i : ℕ) (u : PreTerm) :
    (PreTerm.bvar i).openRec k u = if i = k then u else .bvar i := by rfl
@[simp] theorem openRec_fvar (k : ℕ) (u : PreTerm) (v : TermVar) :
    (PreTerm.fvar v).openRec k u = .fvar v := by rfl
@[simp] theorem openRec_const (k : ℕ) (u : PreTerm) (c : ConstName) (τ : PreType) :
    (PreTerm.const c τ).openRec k u = .const c τ := by rfl
@[simp] theorem openRec_app (k : ℕ) (u r s : PreTerm) :
    (PreTerm.app r s).openRec k u = .app (r.openRec k u) (s.openRec k u) := by rfl
@[simp] theorem openRec_lam (k : ℕ) (u body : PreTerm) (τ : PreType) :
    (PreTerm.lam τ body).openRec k u = .lam τ (body.openRec (k + 1) u) := by rfl

@[simp] theorem closeRec_bvar (k i : ℕ) (v : TermVar) :
    (PreTerm.bvar i).closeRec k v = .bvar i := by rfl
@[simp] theorem closeRec_fvar (k : ℕ) (v w : TermVar) :
    (PreTerm.fvar w).closeRec k v = if w = v then .bvar k else .fvar w := by rfl
@[simp] theorem closeRec_const (k : ℕ) (v : TermVar) (c : ConstName) (τ : PreType) :
    (PreTerm.const c τ).closeRec k v = .const c τ := by rfl
@[simp] theorem closeRec_app (k : ℕ) (v : TermVar) (r s : PreTerm) :
    (PreTerm.app r s).closeRec k v = .app (r.closeRec k v) (s.closeRec k v) := by rfl
@[simp] theorem closeRec_lam (k : ℕ) (v : TermVar) (τ : PreType) (body : PreTerm) :
    (PreTerm.lam τ body).closeRec k v = .lam τ (body.closeRec (k + 1) v) := by rfl

@[simp] theorem typeSubst_bvar (i β : ℕ) (τ' : PreType) :
    (PreTerm.bvar i).typeSubst β τ' = .bvar i := by rfl
@[simp] theorem typeSubst_fvar (v : TermVar) (β : ℕ) (τ' : PreType) :
    (PreTerm.fvar v).typeSubst β τ' = .fvar (v.typeSubst β τ') := by rfl
@[simp] theorem typeSubst_const (c : ConstName) (τ : PreType) (β : ℕ) (τ' : PreType) :
    (PreTerm.const c τ).typeSubst β τ' = .const c (τ.subst β τ') := by rfl
@[simp] theorem typeSubst_app (r s : PreTerm) (β : ℕ) (τ' : PreType) :
    (PreTerm.app r s).typeSubst β τ' = .app (r.typeSubst β τ') (s.typeSubst β τ') := by rfl
@[simp] theorem typeSubst_lam (τ : PreType) (body : PreTerm) (β : ℕ) (τ' : PreType) :
    (PreTerm.lam τ body).typeSubst β τ' = .lam (τ.subst β τ') (body.typeSubst β τ') := by rfl

@[simp] theorem subst_bvar (i : ℕ) (v : TermVar) (s : PreTerm) :
    (PreTerm.bvar i).subst v s = .bvar i := by rfl
@[simp] theorem subst_fvar (w v : TermVar) (s : PreTerm) :
    (PreTerm.fvar w).subst v s = if w = v then s else .fvar w := by rfl
@[simp] theorem subst_const (c : ConstName) (τ : PreType) (v : TermVar) (s : PreTerm) :
    (PreTerm.const c τ).subst v s = .const c τ := by rfl
@[simp] theorem subst_app (r₁ r₂ : PreTerm) (v : TermVar) (s : PreTerm) :
    (PreTerm.app r₁ r₂).subst v s = .app (r₁.subst v s) (r₂.subst v s) := by rfl
@[simp] theorem subst_lam (τ : PreType) (body : PreTerm) (v : TermVar) (s : PreTerm) :
    (PreTerm.lam τ body).subst v s = .lam τ (body.subst v s) := by rfl

@[simp]
theorem depthSize_openRec_fvar (t : PreTerm) (k : ℕ) (v : TermVar) :
    (t.openRec k (.fvar v)).depthSize = t.depthSize := by
  induction t generalizing k with
  | bvar i =>
    simp only [openRec_bvar]
    split_ifs <;> simp
  | fvar _ => rfl
  | const _ _ => rfl
  | app r s ihr ihs => simp [ihr, ihs]
  | lam τ body ih => simp [ih]

@[simp]
theorem depthSize_subst_fvar (t : PreTerm) (v w : TermVar) :
    (t.subst v (.fvar w)).depthSize = t.depthSize := by
  induction t with
  | bvar _ => rfl
  | fvar z =>
    simp only [subst_fvar]
    split_ifs <;> rfl
  | const _ _ => rfl
  | app r s ihr ihs => simp [ihr, ihs]
  | lam _ body ih => simp [ih]

@[simp]
theorem depthSize_typeSubst (t : PreTerm) (β : ℕ) (τ' : PreType) :
    (t.typeSubst β τ').depthSize = t.depthSize := by
  induction t with
  | bvar _ => rfl
  | fvar _ => rfl
  | const _ _ => rfl
  | app r s ihr ihs => simp [ihr, ihs]
  | lam _ body ih => simp [ih]

theorem fv_openRec_subset (t u : PreTerm) (k : ℕ) :
    (t.openRec k u).fv ⊆ t.fv ∪ u.fv := by
  induction t generalizing k with
  | bvar i =>
    simp only [openRec_bvar]
    split_ifs <;> simp
  | fvar _ => simp
  | const _ _ => simp
  | app r s ihr ihs =>
    intro w hw
    simp only [openRec_app, fv_app, Finset.mem_union] at hw ⊢
    rcases hw with hw | hw
    · rcases Finset.mem_union.mp (ihr k hw) with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases Finset.mem_union.mp (ihs k hw) with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | lam _ body ih => exact ih (k + 1)

theorem isLCAt_mono {t : PreTerm} {k k' : ℕ} (hk : k ≤ k') (h : t.IsLCAt k) : t.IsLCAt k' := by
  induction t generalizing k k' with
  | bvar i =>
    simp only [isLCAt_bvar] at h ⊢
    exact Nat.lt_of_lt_of_le h hk
  | fvar _ => trivial
  | const _ _ => trivial
  | app r s ihr ihs =>
    rw [isLCAt_app_iff] at h ⊢
    exact ⟨ihr hk h.1, ihs hk h.2⟩
  | lam _ body ih =>
    simp only [isLCAt_lam] at h ⊢
    exact ih (Nat.add_le_add_right hk 1) h

theorem isLCAt_of_isLC {t : PreTerm} (h : t.IsLC) (k : ℕ) : t.IsLCAt k :=
  isLCAt_mono (Nat.zero_le k) h

theorem openRec_eq_of_isLCAt {t u : PreTerm} {k k' : ℕ} (h : t.IsLCAt k') (hk : k' ≤ k) :
    t.openRec k u = t := by
  induction t generalizing k k' with
  | bvar i =>
    simp only [isLCAt_bvar] at h
    simp [Nat.ne_of_lt (Nat.lt_of_lt_of_le h hk)]
  | fvar _ => rfl
  | const _ _ => rfl
  | app r s ihr ihs =>
    rw [isLCAt_app_iff] at h
    simp [ihr h.1 hk, ihs h.2 hk]
  | lam _ body ih =>
    simp only [isLCAt_lam] at h
    simp [ih h (Nat.add_le_add_right hk 1)]

theorem isLCAt_openRec {t u : PreTerm} {k : ℕ} (ht : t.IsLCAt (k + 1)) (hu : u.IsLC) :
    (t.openRec k u).IsLCAt k := by
  induction t generalizing k with
  | bvar i =>
    simp only [isLCAt_bvar] at ht
    simp only [openRec_bvar]
    split_ifs with h
    · exact isLCAt_of_isLC hu k
    · simp only [isLCAt_bvar]; omega
  | fvar _ => trivial
  | const _ _ => trivial
  | app r s ihr ihs =>
    rw [isLCAt_app_iff] at ht
    rw [openRec_app, isLCAt_app_iff]
    exact ⟨ihr ht.1, ihs ht.2⟩
  | lam _ body ih =>
    simp only [isLCAt_lam] at ht
    simp only [openRec_lam, isLCAt_lam]
    exact ih ht

theorem isLCAt_closeRec {t : PreTerm} {k : ℕ} (ht : t.IsLCAt k) (v : TermVar) :
    (t.closeRec k v).IsLCAt (k + 1) := by
  induction t generalizing k with
  | bvar i =>
    simp only [isLCAt_bvar] at ht
    simp only [closeRec_bvar, isLCAt_bvar]; omega
  | fvar w =>
    simp only [closeRec_fvar]
    split_ifs
    · simp only [isLCAt_bvar]; omega
    · trivial
  | const _ _ => trivial
  | app r s ihr ihs =>
    rw [isLCAt_app_iff] at ht
    rw [closeRec_app, isLCAt_app_iff]
    exact ⟨ihr ht.1, ihs ht.2⟩
  | lam _ body ih =>
    simp only [isLCAt_lam] at ht
    simp only [closeRec_lam, isLCAt_lam]
    exact ih ht

theorem isLCAt_typeSubst {t : PreTerm} {k : ℕ} (ht : t.IsLCAt k) (β : ℕ) (τ' : PreType) :
    (t.typeSubst β τ').IsLCAt k := by
  induction t generalizing k with
  | bvar _ => exact ht
  | fvar _ => trivial
  | const _ _ => trivial
  | app r s ihr ihs =>
    rw [isLCAt_app_iff] at ht
    rw [typeSubst_app, isLCAt_app_iff]
    exact ⟨ihr ht.1, ihs ht.2⟩
  | lam _ body ih =>
    simp only [isLCAt_lam] at ht
    simp only [typeSubst_lam, isLCAt_lam]
    exact ih ht

theorem isLCAt_subst {t s : PreTerm} {k : ℕ} (ht : t.IsLCAt k) (hs : s.IsLC) (v : TermVar) :
    (t.subst v s).IsLCAt k := by
  induction t generalizing k with
  | bvar _ => exact ht
  | fvar w =>
    simp only [subst_fvar]
    split_ifs
    · exact isLCAt_of_isLC hs k
    · trivial
  | const _ _ => trivial
  | app r₁ r₂ ih₁ ih₂ =>
    rw [isLCAt_app_iff] at ht
    rw [subst_app, isLCAt_app_iff]
    exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | lam _ body ih =>
    simp only [isLCAt_lam] at ht
    simp only [subst_lam, isLCAt_lam]
    exact ih ht

theorem openRec_closeRec_eq_subst {t u : PreTerm} {k : ℕ} {v : TermVar} (ht : t.IsLCAt k) :
    (t.closeRec k v).openRec k u = t.subst v u := by
  induction t generalizing k with
  | bvar i =>
    simp only [isLCAt_bvar] at ht
    simp [Nat.ne_of_lt ht]
  | fvar w =>
    simp only [closeRec_fvar, subst_fvar]
    split_ifs <;> simp
  | const _ _ => rfl
  | app r s ihr ihs =>
    rw [isLCAt_app_iff] at ht
    simp [ihr ht.1, ihs ht.2]
  | lam _ body ih =>
    simp only [isLCAt_lam] at ht
    simp [ih ht]

theorem closeRec_openRec_eq_self {t : PreTerm} {k : ℕ} {v : TermVar} (hv : v ∉ t.fv) :
    (t.openRec k (.fvar v)).closeRec k v = t := by
  induction t generalizing k with
  | bvar i =>
    simp only [openRec_bvar]
    split_ifs with h
    · subst h; simp
    · simp
  | fvar w =>
    simp only [fv_fvar, Finset.mem_singleton] at hv
    simp [Ne.symm hv]
  | const _ _ => rfl
  | app r s ihr ihs =>
    simp only [fv_app, Finset.mem_union, not_or] at hv
    simp [ihr hv.1, ihs hv.2]
  | lam _ body ih =>
    simp only [fv_lam] at hv
    simp [ih hv]

theorem closeRec_eq_of_notMem_fv {t : PreTerm} {k : ℕ} {v : TermVar} (hv : v ∉ t.fv) :
    t.closeRec k v = t := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar w =>
    simp only [fv_fvar, Finset.mem_singleton] at hv
    simp [Ne.symm hv]
  | const _ _ => rfl
  | app r s ihr ihs =>
    simp only [fv_app, Finset.mem_union, not_or] at hv
    simp [ihr hv.1, ihs hv.2]
  | lam _ body ih =>
    simp only [fv_lam] at hv
    simp [ih hv]

theorem fv_closeRec (t : PreTerm) (k : ℕ) (v : TermVar) :
    (t.closeRec k v).fv = t.fv.erase v := by
  induction t generalizing k with
  | bvar _ => simp
  | fvar w =>
    simp only [closeRec_fvar, fv_fvar]
    split_ifs with h
    · subst h; simp
    · ext a
      simp only [fv_fvar, Finset.mem_singleton, Finset.mem_erase]
      exact ⟨fun ha => ⟨ha ▸ h, ha⟩, fun ha => ha.2⟩
  | const _ _ => simp
  | app r s ihr ihs =>
    simp [ihr, ihs, Finset.erase_union_distrib]
  | lam _ body ih => simp [ih]

theorem ftv_closeRec_union (t : PreTerm) (k : ℕ) (v : TermVar) :
    v.ty.ftv ∪ (t.closeRec k v).ftv = v.ty.ftv ∪ t.ftv := by
  induction t generalizing k with
  | bvar _ => simp
  | fvar w =>
    simp only [closeRec_fvar]
    split_ifs with h
    · subst h; simp
    · simp
  | const _ _ => simp
  | app r s ihr ihs =>
    simp only [closeRec_app, ftv_app]
    calc
      v.ty.ftv ∪ ((r.closeRec k v).ftv ∪ (s.closeRec k v).ftv)
        = (v.ty.ftv ∪ (r.closeRec k v).ftv) ∪ (v.ty.ftv ∪ (s.closeRec k v).ftv) := by
            ext a; simp [or_left_comm]
      _ = (v.ty.ftv ∪ r.ftv) ∪ (v.ty.ftv ∪ s.ftv) := by rw [ihr, ihs]
      _ = v.ty.ftv ∪ (r.ftv ∪ s.ftv) := by ext a; simp [or_left_comm]
  | lam τ body ih =>
    simp only [closeRec_lam, ftv_lam]
    calc
      v.ty.ftv ∪ (τ.ftv ∪ (body.closeRec (k + 1) v).ftv)
        = τ.ftv ∪ (v.ty.ftv ∪ (body.closeRec (k + 1) v).ftv) := by
            ext a; simp [or_left_comm]
      _ = τ.ftv ∪ (v.ty.ftv ∪ body.ftv) := by rw [ih]
      _ = v.ty.ftv ∪ (τ.ftv ∪ body.ftv) := by ext a; simp [or_left_comm]

theorem openRec_subst_comm {t u s : PreTerm} {k : ℕ} {v : TermVar} (hs : s.IsLC) :
    (t.openRec k u).subst v s = (t.subst v s).openRec k (u.subst v s) := by
  induction t generalizing k with
  | bvar i =>
    simp only [openRec_bvar, subst_bvar]
    split_ifs <;> simp
  | fvar w =>
    simp only [openRec_fvar, subst_fvar]
    split_ifs
    · exact (openRec_eq_of_isLCAt hs (Nat.zero_le k)).symm
    · rfl
  | const _ _ => rfl
  | app r₁ r₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam _ body ih => simp [ih]

theorem openRec_typeSubst_comm (t u : PreTerm) (k β : ℕ) (τ' : PreType) :
    (t.openRec k u).typeSubst β τ' = (t.typeSubst β τ').openRec k (u.typeSubst β τ') := by
  induction t generalizing k with
  | bvar i =>
    simp only [openRec_bvar, typeSubst_bvar]
    split_ifs <;> simp
  | fvar _ => rfl
  | const _ _ => rfl
  | app r₁ r₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam _ body ih => simp [ih]

theorem closeRec_subst_comm {t s : PreTerm} {k : ℕ} {v w : TermVar}
    (hvw : v ≠ w) (hv : v ∉ s.fv) :
    (t.subst w s).closeRec k v = (t.closeRec k v).subst w s := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar z =>
    by_cases hzw : z = w
    · subst hzw
      simp [Ne.symm hvw, closeRec_eq_of_notMem_fv hv]
    · by_cases hzv : z = v
      · subst hzv; simp [hzw]
      · simp [hzw, hzv]
  | const _ _ => rfl
  | app r₁ r₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam _ body ih => simp [ih]

theorem closeRec_typeSubst_comm {t : PreTerm} {k β : ℕ} {v : TermVar} {τ' : PreType}
    (hfresh : ∀ w ∈ t.fv, w ≠ v → w.typeSubst β τ' ≠ v.typeSubst β τ') :
    (t.closeRec k v).typeSubst β τ' = (t.typeSubst β τ').closeRec k (v.typeSubst β τ') := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar w =>
    simp only [closeRec_fvar, typeSubst_fvar]
    by_cases hwv : w = v
    · subst hwv; simp
    · have hne := hfresh w (by simp) hwv
      simp [hwv, hne]
  | const _ _ => rfl
  | app r₁ r₂ ih₁ ih₂ =>
    simp only [closeRec_app, typeSubst_app]
    rw [ih₁ (fun w hw => hfresh w (Finset.mem_union_left _ hw)),
      ih₂ (fun w hw => hfresh w (Finset.mem_union_right _ hw))]
  | lam _ body ih =>
    simp only [closeRec_lam, typeSubst_lam]
    rw [ih (fun w hw => hfresh w hw)]

theorem typeSubst_id (t : PreTerm) (β : ℕ) : t.typeSubst β (.var β) = t := by
  induction t with
  | bvar _ => rfl
  | fvar v => simp
  | const c τ => simp
  | app r s ihr ihs => simp [ihr, ihs]
  | lam τ body ih => simp [ih]

theorem typeSubst_of_notMem_ftv {t : PreTerm} {β : ℕ} {τ' : PreType} (h : β ∉ t.ftv) :
    t.typeSubst β τ' = t := by
  induction t with
  | bvar _ => rfl
  | fvar v =>
    simp only [ftv_fvar] at h
    simp only [typeSubst_fvar, TermVar.typeSubst, PreType.subst_of_notMem_ftv h]
  | const c τ =>
    simp only [ftv_const] at h
    simp [PreType.subst_of_notMem_ftv h]
  | app r s ihr ihs =>
    simp only [ftv_app, Finset.mem_union, not_or] at h
    simp [ihr h.1, ihs h.2]
  | lam τ body ih =>
    simp only [ftv_lam, Finset.mem_union, not_or] at h
    simp [PreType.subst_of_notMem_ftv h.1, ih h.2]

theorem typeSubst_comm {t : PreTerm} {β γ : ℕ} {τ' τ'' : PreType}
    (hβγ : β ≠ γ) (hβ : β ∉ τ''.ftv) :
    (t.typeSubst β τ').typeSubst γ τ'' =
      (t.typeSubst γ τ'').typeSubst β (τ'.subst γ τ'') := by
  induction t with
  | bvar _ => rfl
  | fvar v =>
    simp only [typeSubst_fvar, TermVar.typeSubst]
    rw [PreType.subst_comm hβγ hβ]
  | const c τ =>
    simp only [typeSubst_const]
    rw [PreType.subst_comm hβγ hβ]
  | app r s ihr ihs => simp [ihr, ihs]
  | lam τ body ih =>
    simp only [typeSubst_lam]
    rw [PreType.subst_comm hβγ hβ, ih]

theorem ftv_typeSubst_subset (t : PreTerm) (β : ℕ) (τ' : PreType) :
    (t.typeSubst β τ').ftv ⊆ (t.ftv.erase β) ∪ τ'.ftv := by
  induction t with
  | bvar _ => simp
  | fvar v => exact PreType.ftv_subst_subset v.ty τ' β
  | const c τ => exact PreType.ftv_subst_subset τ τ' β
  | app r s ihr ihs =>
    intro α hα
    simp only [typeSubst_app, ftv_app, Finset.mem_union] at hα
    rcases hα with hα | hα
    · rcases Finset.mem_union.mp (ihr hα) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_left _ h1.2⟩)
      · exact Finset.mem_union_right _ h2
    · rcases Finset.mem_union.mp (ihs hα) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_right _ h1.2⟩)
      · exact Finset.mem_union_right _ h2
  | lam τ body ih =>
    intro α hα
    simp only [typeSubst_lam, ftv_lam, Finset.mem_union] at hα
    rcases hα with hα | hα
    · rcases Finset.mem_union.mp (PreType.ftv_subst_subset τ τ' β hα) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_left _ h1.2⟩)
      · exact Finset.mem_union_right _ h2
    · rcases Finset.mem_union.mp (ih hα) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_right _ h1.2⟩)
      · exact Finset.mem_union_right _ h2

theorem subst_id (t : PreTerm) (v : TermVar) : t.subst v (.fvar v) = t := by
  induction t with
  | bvar _ => rfl
  | fvar w =>
    simp only [subst_fvar]
    split_ifs with h
    · subst h; rfl
    · rfl
  | const _ _ => rfl
  | app r s ihr ihs => simp [ihr, ihs]
  | lam _ body ih => simp [ih]

theorem subst_of_notMem_fv {t s : PreTerm} {v : TermVar} (h : v ∉ t.fv) :
    t.subst v s = t := by
  induction t with
  | bvar _ => rfl
  | fvar w =>
    simp only [fv_fvar, Finset.mem_singleton] at h
    simp [Ne.symm h]
  | const _ _ => rfl
  | app r₁ r₂ ih₁ ih₂ =>
    simp only [fv_app, Finset.mem_union, not_or] at h
    simp [ih₁ h.1, ih₂ h.2]
  | lam _ body ih =>
    simp only [fv_lam] at h
    simp [ih h]

theorem fv_subst_subset (t s : PreTerm) (v : TermVar) :
    (t.subst v s).fv ⊆ (t.fv.erase v) ∪ s.fv := by
  induction t with
  | bvar _ => simp
  | fvar w =>
    intro z hz
    simp only [subst_fvar] at hz
    split_ifs at hz with h
    · exact Finset.mem_union_right _ hz
    · simp only [fv_fvar, Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, Finset.mem_singleton_self z⟩)
  | const _ _ => simp
  | app r₁ r₂ ih₁ ih₂ =>
    intro z hz
    simp only [subst_app, fv_app, Finset.mem_union] at hz
    rcases hz with hz | hz
    · rcases Finset.mem_union.mp (ih₁ hz) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_left _ h1.2⟩)
      · exact Finset.mem_union_right _ h2
    · rcases Finset.mem_union.mp (ih₂ hz) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_union_right _ h1.2⟩)
      · exact Finset.mem_union_right _ h2
  | lam _ body ih => exact ih

theorem subst_comm {r s t : PreTerm} {v w : TermVar} (hvw : v ≠ w) (hv : v ∉ t.fv) :
    (r.subst v s).subst w t = (r.subst w t).subst v (s.subst w t) := by
  induction r with
  | bvar _ => rfl
  | fvar z =>
    by_cases hzv : z = v
    · subst hzv; simp [hvw]
    · by_cases hzw : z = w
      · subst hzw; simp [hzv, subst_of_notMem_fv hv]
      · simp [hzv, hzw]
  | const _ _ => rfl
  | app r₁ r₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | lam _ body ih => simp [ih]

theorem closeRec_subst_alpha {t : PreTerm} {k : ℕ} {v w : TermVar}
    (ht : t.IsLCAt k) (hw : w ∉ t.fv) :
    (t.subst v (.fvar w)).closeRec k w = t.closeRec k v := by
  by_cases hvw : v = w
  · subst hvw; simp [subst_id]
  · calc
      (t.subst v (.fvar w)).closeRec k w
        = ((t.closeRec k v).openRec k (.fvar w)).closeRec k w := by
            rw [openRec_closeRec_eq_subst ht]
      _ = t.closeRec k v := by
            apply closeRec_openRec_eq_self
            rw [fv_closeRec]
            intro hmem
            exact hw (Finset.mem_of_mem_erase hmem)

end PreTerm

/-- Explicitly-typed `λ`-terms identified up to `α`-equivalence (`main.tex:331-335`),
represented canonically as locally closed locally nameless pre-terms. -/
@[ext]
structure Term : Type where
  /-- Underlying locally nameless pre-term. -/
  raw : PreTerm
  /-- Local closure invariant guaranteeing no dangling bound variables. -/
  lc : raw.IsLC

instance : DecidableEq Term := fun r s =>
  match decEq r.raw s.raw with
  | isTrue h => isTrue (Term.ext h)
  | isFalse h => isFalse (fun h' => h (congrArg Term.raw h'))

namespace Term

/-- Term variable `x:τ` (`main.tex:333`). -/
def var (x : ℕ) (τ : PreType) : Term := ⟨.fvar ⟨x, τ⟩, trivial⟩

/-- Constant `C:τ` (`main.tex:333`). -/
def const (c : ConstName) (τ : PreType) : Term := ⟨.const c τ, trivial⟩

/-- Application `r s` (`main.tex:333`). -/
def app (r s : Term) : Term := ⟨.app r.raw s.raw, ⟨r.lc, s.lc⟩⟩

/-- Lambda abstraction `λ x:τ. r`, binding `x:τ` up to `α`-equivalence (`main.tex:333-335`). -/
def lam (x : ℕ) (τ : PreType) (r : Term) : Term :=
  ⟨.lam τ (r.raw.closeRec 0 ⟨x, τ⟩), PreTerm.isLCAt_closeRec r.lc ⟨x, τ⟩⟩

/-- Free term variables `fv(r)` (`main.tex:339`). -/
def fv (r : Term) : Finset TermVar := r.raw.fv

/-- Free type variables `ftv(r)` (`main.tex:339`). -/
def ftv (r : Term) : Finset ℕ := r.raw.ftv

/-- Type-variable substitution `r[β := τ']` on terms (`main.tex:340`). -/
def typeSubst (r : Term) (β : ℕ) (τ' : PreType) : Term :=
  ⟨r.raw.typeSubst β τ', PreTerm.isLCAt_typeSubst r.lc β τ'⟩

/-- Capture-avoiding term substitution `r[x:τ := s]` (`main.tex:340`). -/
def subst (r : Term) (v : TermVar) (s : Term) : Term :=
  ⟨r.raw.subst v s.raw, PreTerm.isLCAt_subst r.lc s.lc v⟩

@[simp] theorem raw_var (x : ℕ) (τ : PreType) : (Term.var x τ).raw = .fvar ⟨x, τ⟩ := by rfl
@[simp] theorem raw_const (c : ConstName) (τ : PreType) :
    (Term.const c τ).raw = .const c τ := by rfl
@[simp] theorem raw_app (r s : Term) : (Term.app r s).raw = .app r.raw s.raw := by rfl
@[simp] theorem raw_lam (x : ℕ) (τ : PreType) (r : Term) :
    (Term.lam x τ r).raw = .lam τ (r.raw.closeRec 0 ⟨x, τ⟩) := by rfl
@[simp] theorem raw_typeSubst (r : Term) (β : ℕ) (τ' : PreType) :
    (r.typeSubst β τ').raw = r.raw.typeSubst β τ' := by rfl
@[simp] theorem raw_subst (r : Term) (v : TermVar) (s : Term) :
    (r.subst v s).raw = r.raw.subst v s.raw := by rfl
@[simp] theorem raw_fv (r : Term) : r.raw.fv = r.fv := by rfl

theorem openRec_closeRec_eq_subst (r : Term) (v : TermVar) (u : PreTerm) :
    (r.raw.closeRec 0 v).openRec 0 u = r.raw.subst v u :=
  PreTerm.openRec_closeRec_eq_subst r.lc

@[simp] theorem fv_var (x : ℕ) (τ : PreType) : (Term.var x τ).fv = {⟨x, τ⟩} := by rfl
@[simp] theorem fv_const (c : ConstName) (τ : PreType) : (Term.const c τ).fv = ∅ := by rfl
@[simp] theorem fv_app (r s : Term) : (Term.app r s).fv = r.fv ∪ s.fv := by rfl
@[simp] theorem fv_lam (x : ℕ) (τ : PreType) (r : Term) :
    (Term.lam x τ r).fv = r.fv.erase ⟨x, τ⟩ := PreTerm.fv_closeRec r.raw 0 ⟨x, τ⟩

@[simp] theorem ftv_var (x : ℕ) (τ : PreType) : (Term.var x τ).ftv = τ.ftv := by rfl
@[simp] theorem ftv_const (c : ConstName) (τ : PreType) : (Term.const c τ).ftv = τ.ftv := by rfl
@[simp] theorem ftv_app (r s : Term) : (Term.app r s).ftv = r.ftv ∪ s.ftv := by rfl
@[simp] theorem ftv_lam (x : ℕ) (τ : PreType) (r : Term) :
    (Term.lam x τ r).ftv = τ.ftv ∪ r.ftv := PreTerm.ftv_closeRec_union r.raw 0 ⟨x, τ⟩

@[simp] theorem typeSubst_var (x : ℕ) (τ : PreType) (β : ℕ) (τ' : PreType) :
    (Term.var x τ).typeSubst β τ' = Term.var x (τ.subst β τ') := by rfl
@[simp] theorem typeSubst_const (c : ConstName) (τ : PreType) (β : ℕ) (τ' : PreType) :
    (Term.const c τ).typeSubst β τ' = Term.const c (τ.subst β τ') := by rfl
@[simp] theorem typeSubst_app (r s : Term) (β : ℕ) (τ' : PreType) :
    (Term.app r s).typeSubst β τ' = Term.app (r.typeSubst β τ') (s.typeSubst β τ') := by rfl

theorem typeSubst_lam_of_fresh {x : ℕ} {τ : PreType} {r : Term} {β : ℕ} {τ' : PreType}
    (hfresh : ∀ w ∈ r.fv, w ≠ ⟨x, τ⟩ → w.typeSubst β τ' ≠ ⟨x, τ.subst β τ'⟩) :
    (Term.lam x τ r).typeSubst β τ' = Term.lam x (τ.subst β τ') (r.typeSubst β τ') := by
  ext
  exact congrArg (PreTerm.lam (τ.subst β τ')) (PreTerm.closeRec_typeSubst_comm hfresh)

@[simp] theorem subst_var (x : ℕ) (τ : PreType) (v : TermVar) (s : Term) :
    (Term.var x τ).subst v s = if ⟨x, τ⟩ = v then s else Term.var x τ := by
  ext
  change (PreTerm.fvar ⟨x, τ⟩).subst v s.raw = _
  simp only [PreTerm.subst_fvar]
  split_ifs <;> rfl

@[simp] theorem subst_const (c : ConstName) (τ : PreType) (v : TermVar) (s : Term) :
    (Term.const c τ).subst v s = Term.const c τ := by rfl

@[simp] theorem subst_app (r₁ r₂ : Term) (v : TermVar) (s : Term) :
    (Term.app r₁ r₂).subst v s = Term.app (r₁.subst v s) (r₂.subst v s) := by rfl

@[simp] theorem subst_lam_self (x : ℕ) (τ : PreType) (r s : Term) :
    (Term.lam x τ r).subst ⟨x, τ⟩ s = Term.lam x τ r := by
  ext
  change PreTerm.lam τ ((r.raw.closeRec 0 ⟨x, τ⟩).subst ⟨x, τ⟩ s.raw) = _
  rw [PreTerm.subst_of_notMem_fv (by rw [PreTerm.fv_closeRec]; exact Finset.notMem_erase _ _)]
  rfl

theorem subst_lam_of_ne {x : ℕ} {τ : PreType} {r s : Term} {v : TermVar}
    (hne : ⟨x, τ⟩ ≠ v) (hfresh : ⟨x, τ⟩ ∉ s.fv) :
    (Term.lam x τ r).subst v s = Term.lam x τ (r.subst v s) := by
  ext
  exact congrArg (PreTerm.lam τ) (PreTerm.closeRec_subst_comm hne hfresh).symm

/-- `α`-renaming of a bound variable yields the exact same `Term` (`main.tex:335`). -/
theorem lam_alpha {x y : ℕ} {τ : PreType} {r : Term} (hy : ⟨y, τ⟩ ∉ r.fv) :
    Term.lam x τ r = Term.lam y τ (r.subst ⟨x, τ⟩ (Term.var y τ)) := by
  ext
  exact congrArg (PreTerm.lam τ) (PreTerm.closeRec_subst_alpha r.lc hy).symm

/-- Two `α`-equivalent lambda abstractions substitute identically on any argument. -/
theorem subst_eq_of_lam_eq {x y : ℕ} {τ : PreType} {r r' s : Term}
    (h : Term.lam x τ r = Term.lam y τ r') :
    r.subst ⟨x, τ⟩ s = r'.subst ⟨y, τ⟩ s := by
  have hraw : r.raw.closeRec 0 ⟨x, τ⟩ = r'.raw.closeRec 0 ⟨y, τ⟩ :=
    (PreTerm.lam.inj (congrArg Term.raw h)).2
  ext
  calc
    r.raw.subst ⟨x, τ⟩ s.raw
      = (r.raw.closeRec 0 ⟨x, τ⟩).openRec 0 s.raw :=
          (PreTerm.openRec_closeRec_eq_subst r.lc).symm
    _ = (r'.raw.closeRec 0 ⟨y, τ⟩).openRec 0 s.raw := by rw [hraw]
    _ = r'.raw.subst ⟨y, τ⟩ s.raw := PreTerm.openRec_closeRec_eq_subst r'.lc

/-- `lemm.term.type-variable.substitution.identity` (`main.tex:343-346`):
`r[β := β] = r`. -/
@[simp]
theorem typeSubst_id (r : Term) (β : ℕ) : r.typeSubst β (.var β) = r := by
  ext; exact PreTerm.typeSubst_id r.raw β

/-- `lemm.term.type-variable.substitution.garbage.collection` (`main.tex:348-351`):
If `β ∉ ftv(r)`, then `r[β := τ'] = r`. -/
theorem typeSubst_of_notMem_ftv {r : Term} {β : ℕ} {τ' : PreType} (h : β ∉ r.ftv) :
    r.typeSubst β τ' = r := by
  ext; exact PreTerm.typeSubst_of_notMem_ftv h

/-- `lemm.term.type-variable.substitution.commute` (`main.tex:353-356`):
Under the permutative convention (`β ≠ γ`, `main.tex:217`), if `β ∉ ftv(τ'')`, then
`r[β := τ'][γ := τ''] = r[γ := τ''][β := τ'[γ := τ'']]`. -/
theorem typeSubst_comm {r : Term} {β γ : ℕ} {τ' τ'' : PreType}
    (hβγ : β ≠ γ) (hβ : β ∉ τ''.ftv) :
    (r.typeSubst β τ').typeSubst γ τ'' =
      (r.typeSubst γ τ'').typeSubst β (τ'.subst γ τ'') := by
  ext; exact PreTerm.typeSubst_comm hβγ hβ

/-- `lemm.term.type-variable.substitution.free.type-variable.reducing` (`main.tex:358-361`):
`ftv(r[β := τ']) ⊆ (ftv(r) \ {β}) ∪ ftv(τ')`. -/
theorem ftv_typeSubst_subset (r : Term) (β : ℕ) (τ' : PreType) :
    (r.typeSubst β τ').ftv ⊆ (r.ftv.erase β) ∪ τ'.ftv :=
  PreTerm.ftv_typeSubst_subset r.raw β τ'

/-- `lemm.term.capture-avoiding.substitution.identity` (`main.tex:366-369`):
`r[x:τ := x:τ] = r`. -/
@[simp]
theorem subst_id (r : Term) (x : ℕ) (τ : PreType) :
    r.subst ⟨x, τ⟩ (Term.var x τ) = r := by
  ext; exact PreTerm.subst_id r.raw ⟨x, τ⟩

/-- `lemm.term.capture-avoiding.substitution.garbage.collect` (`main.tex:371-374`):
If `x:τ ∉ fv(r)`, then `r[x:τ := s] = r`. -/
theorem subst_of_notMem_fv {r s : Term} {v : TermVar} (h : v ∉ r.fv) :
    r.subst v s = r := by
  ext; exact PreTerm.subst_of_notMem_fv h

/-- `lemm.term.capture-avoiding.substitution.reduces.free.variables` (`main.tex:376-379`):
`fv(r[x:τ := s]) ⊆ (fv(r) \ {x:τ}) ∪ fv(s)`. -/
theorem fv_subst_subset (r s : Term) (v : TermVar) :
    (r.subst v s).fv ⊆ (r.fv.erase v) ∪ s.fv :=
  PreTerm.fv_subst_subset r.raw s.raw v

/-- `lemm.term.capture-avoiding.substitution.commute` (`main.tex:381-384`):
Under the permutative convention (`x:τ ≠ y:τ'`, `main.tex:300`), if `x:τ ∉ fv(t)`, then
`r[x:τ := s][y:τ' := t] = r[y:τ' := t][x:τ := s[y:τ' := t]]`. -/
theorem subst_comm {r s t : Term} {v w : TermVar} (hvw : v ≠ w) (hv : v ∉ t.fv) :
    (r.subst v s).subst w t = (r.subst w t).subst v (s.subst w t) := by
  ext; exact PreTerm.subst_comm hvw hv

/-! ### Logical connectives, equality, and quantifiers (`main.tex:300-309`, `336-337`, `444-445`) -/

/-- Truth constant `⊤ : Prop`. -/
@[expose] def top : Term := .const .top .prop

/-- Falsity constant `⊥ : Prop`. -/
@[expose] def bot : Term := .const .bot .prop

/-- Negation `¬φ`. -/
@[expose] def not (φ : Term) : Term := .app (.const .not (PreType.prop.arrow .prop)) φ

/-- Conjunction `φ ∧ ψ`. -/
@[expose] def and (φ ψ : Term) : Term :=
  .app (.app (.const .and (PreType.prop.arrow (PreType.prop.arrow .prop))) φ) ψ

/-- Disjunction `φ ∨ ψ`. -/
@[expose] def or (φ ψ : Term) : Term :=
  .app (.app (.const .or (PreType.prop.arrow (PreType.prop.arrow .prop))) φ) ψ

/-- Implication `φ ⟶ ψ`. -/
@[expose] def imp (φ ψ : Term) : Term :=
  .app (.app (.const .imp (PreType.prop.arrow (PreType.prop.arrow .prop))) φ) ψ

/-- Polymorphic equality `r =_τ s` at pre-type `τ` (`main.tex:306`). -/
@[expose] def eq (τ : PreType) (r s : Term) : Term :=
  .app (.app (.const .eq (τ.arrow (τ.arrow .prop))) r) s

/-- Bi-implication `φ ⟷ ψ`, coinciding with equality at type `Prop` (`main.tex:444-445`). -/
@[expose] def iff (φ ψ : Term) : Term := eq .prop φ ψ

/-- Equality at type `Prop` coincides with bi-implication (`main.tex:444-445`). -/
theorem iff_eq_eq (φ ψ : Term) : φ.iff ψ = Term.eq .prop φ ψ := by rfl

/-- Universal quantification `∀ x:τ. φ` (`main.tex:307`, `336`). -/
@[expose] def all (x : ℕ) (τ : PreType) (φ : Term) : Term :=
  .app (.const .all ((τ.arrow .prop).arrow .prop)) (.lam x τ φ)

/-- Existential quantification `∃ x:τ. φ` (`main.tex:307`, `336`). -/
@[expose] def ex (x : ℕ) (τ : PreType) (φ : Term) : Term :=
  .app (.const .ex ((τ.arrow .prop).arrow .prop)) (.lam x τ φ)

/-- `α`-renaming for universal quantification. -/
theorem all_alpha {x y : ℕ} {τ : PreType} {φ : Term} (hy : ⟨y, τ⟩ ∉ φ.fv) :
    Term.all x τ φ = Term.all y τ (φ.subst ⟨x, τ⟩ (Term.var y τ)) := by
  simp only [all]
  rw [lam_alpha hy]

/-- `α`-renaming for existential quantification. -/
theorem ex_alpha {x y : ℕ} {τ : PreType} {φ : Term} (hy : ⟨y, τ⟩ ∉ φ.fv) :
    Term.ex x τ φ = Term.ex y τ (φ.subst ⟨x, τ⟩ (Term.var y τ)) := by
  simp only [ex]
  rw [lam_alpha hy]

/-- Capture-avoiding substitution under `∃` when the binder avoids `v` and `fv(s)`. -/
theorem subst_ex_of_ne {x : ℕ} {τ : PreType} {φ s : Term} {v : TermVar}
    (hne : ⟨x, τ⟩ ≠ v) (hfresh : ⟨x, τ⟩ ∉ s.fv) :
    (Term.ex x τ φ).subst v s = Term.ex x τ (φ.subst v s) := by
  simp only [ex, subst_app, subst_const, subst_lam_of_ne hne hfresh]

/-- Negation as application of the `¬` constant. -/
theorem not_eq_app (φ : Term) :
    φ.not = Term.app (Term.const .not (PreType.prop.arrow .prop)) φ := by rfl

@[simp] theorem fv_top : Term.top.fv = ∅ := by rfl
@[simp] theorem fv_bot : Term.bot.fv = ∅ := by rfl
@[simp] theorem fv_not (φ : Term) : φ.not.fv = φ.fv := by simp [not]
@[simp] theorem fv_and (φ ψ : Term) : (φ.and ψ).fv = φ.fv ∪ ψ.fv := by simp [and]
@[simp] theorem fv_or (φ ψ : Term) : (φ.or ψ).fv = φ.fv ∪ ψ.fv := by simp [or]
@[simp] theorem fv_imp (φ ψ : Term) : (φ.imp ψ).fv = φ.fv ∪ ψ.fv := by simp [imp]
@[simp] theorem fv_eq (τ : PreType) (r s : Term) : (Term.eq τ r s).fv = r.fv ∪ s.fv := by
  simp [eq]
@[simp] theorem fv_iff (φ ψ : Term) : (φ.iff ψ).fv = φ.fv ∪ ψ.fv := by simp [iff]
@[simp] theorem fv_all (x : ℕ) (τ : PreType) (φ : Term) :
    (Term.all x τ φ).fv = φ.fv.erase ⟨x, τ⟩ := by simp [all]
@[simp] theorem fv_ex (x : ℕ) (τ : PreType) (φ : Term) :
    (Term.ex x τ φ).fv = φ.fv.erase ⟨x, τ⟩ := by simp [ex]

@[simp] theorem ftv_top : Term.top.ftv = ∅ := by simp [top]
@[simp] theorem ftv_bot : Term.bot.ftv = ∅ := by simp [bot]
@[simp] theorem ftv_not (φ : Term) : φ.not.ftv = φ.ftv := by simp [not]
@[simp] theorem ftv_and (φ ψ : Term) : (φ.and ψ).ftv = φ.ftv ∪ ψ.ftv := by simp [and]
@[simp] theorem ftv_or (φ ψ : Term) : (φ.or ψ).ftv = φ.ftv ∪ ψ.ftv := by simp [or]
@[simp] theorem ftv_imp (φ ψ : Term) : (φ.imp ψ).ftv = φ.ftv ∪ ψ.ftv := by simp [imp]
@[simp] theorem ftv_eq (τ : PreType) (r s : Term) :
    (Term.eq τ r s).ftv = τ.ftv ∪ r.ftv ∪ s.ftv := by
  simp [eq, Finset.union_assoc]
@[simp] theorem ftv_iff (φ ψ : Term) : (φ.iff ψ).ftv = φ.ftv ∪ ψ.ftv := by simp [iff]
@[simp] theorem ftv_all (x : ℕ) (τ : PreType) (φ : Term) :
    (Term.all x τ φ).ftv = τ.ftv ∪ φ.ftv := by
  simp [all]
@[simp] theorem ftv_ex (x : ℕ) (τ : PreType) (φ : Term) :
    (Term.ex x τ φ).ftv = τ.ftv ∪ φ.ftv := by
  simp [ex]

@[simp] theorem subst_top (v : TermVar) (s : Term) : Term.top.subst v s = .top := by rfl
@[simp] theorem subst_bot (v : TermVar) (s : Term) : Term.bot.subst v s = .bot := by rfl
@[simp] theorem subst_not (φ : Term) (v : TermVar) (s : Term) :
    φ.not.subst v s = (φ.subst v s).not := by rfl
@[simp] theorem subst_and (φ ψ : Term) (v : TermVar) (s : Term) :
    (φ.and ψ).subst v s = (φ.subst v s).and (ψ.subst v s) := by rfl
@[simp] theorem subst_or (φ ψ : Term) (v : TermVar) (s : Term) :
    (φ.or ψ).subst v s = (φ.subst v s).or (ψ.subst v s) := by rfl
@[simp] theorem subst_imp (φ ψ : Term) (v : TermVar) (s : Term) :
    (φ.imp ψ).subst v s = (φ.subst v s).imp (ψ.subst v s) := by rfl
@[simp] theorem subst_eq (τ : PreType) (r₁ r₂ : Term) (v : TermVar) (s : Term) :
    (Term.eq τ r₁ r₂).subst v s = Term.eq τ (r₁.subst v s) (r₂.subst v s) := by rfl
@[simp] theorem subst_iff (φ ψ : Term) (v : TermVar) (s : Term) :
    (φ.iff ψ).subst v s = (φ.subst v s).iff (ψ.subst v s) := by rfl

@[simp] theorem typeSubst_top (β : ℕ) (τ' : PreType) :
    Term.top.typeSubst β τ' = .top := by simp [top]
@[simp] theorem typeSubst_bot (β : ℕ) (τ' : PreType) :
    Term.bot.typeSubst β τ' = .bot := by simp [bot]
@[simp] theorem typeSubst_not (φ : Term) (β : ℕ) (τ' : PreType) :
    φ.not.typeSubst β τ' = (φ.typeSubst β τ').not := by simp [not]
@[simp] theorem typeSubst_and (φ ψ : Term) (β : ℕ) (τ' : PreType) :
    (φ.and ψ).typeSubst β τ' = (φ.typeSubst β τ').and (ψ.typeSubst β τ') := by simp [and]
@[simp] theorem typeSubst_or (φ ψ : Term) (β : ℕ) (τ' : PreType) :
    (φ.or ψ).typeSubst β τ' = (φ.typeSubst β τ').or (ψ.typeSubst β τ') := by simp [or]
@[simp] theorem typeSubst_imp (φ ψ : Term) (β : ℕ) (τ' : PreType) :
    (φ.imp ψ).typeSubst β τ' = (φ.typeSubst β τ').imp (ψ.typeSubst β τ') := by simp [imp]
@[simp] theorem typeSubst_eq (τ : PreType) (r₁ r₂ : Term) (β : ℕ) (τ' : PreType) :
    (Term.eq τ r₁ r₂).typeSubst β τ' =
      Term.eq (τ.subst β τ') (r₁.typeSubst β τ') (r₂.typeSubst β τ') := by simp [eq]
@[simp] theorem typeSubst_iff (φ ψ : Term) (β : ℕ) (τ' : PreType) :
    (φ.iff ψ).typeSubst β τ' = (φ.typeSubst β τ').iff (ψ.typeSubst β τ') := by simp [iff]

end Term

/-- Locally nameless typing relation on pre-terms (cofinite `λ`-rule), inducing `HasType` on
`Term` (`main.tex:386-419`). -/
inductive HasTypeRaw : PreTerm → PreType → Prop
  | var {v : TermVar} : HasKind v.ty .star → HasTypeRaw (.fvar v) v.ty
  | const {c : ConstName} {τ : PreType} : HasKind τ .star → HasTypeRaw (.const c τ) τ
  | app {r s : PreTerm} {τ τ' : PreType} :
      HasTypeRaw r (τ.arrow τ') → HasTypeRaw s τ → HasTypeRaw (.app r s) τ'
  | lam {τ τ' : PreType} {body : PreTerm} (L : Finset ℕ) :
      HasKind τ .star →
      (∀ x ∉ L, HasTypeRaw (body.openRec 0 (.fvar ⟨x, τ⟩)) τ') →
      HasTypeRaw (.lam τ body) (τ.arrow τ')

/-- The typing relation `⊢ r : τ` on `λ`-terms (`main.tex:386-419`). -/
@[expose] def HasType (r : Term) (τ : PreType) : Prop := HasTypeRaw r.raw τ

theorem HasTypeRaw.implies_kinding {r : PreTerm} {τ : PreType} (h : HasTypeRaw r τ) :
    HasKind τ .star := by
  induction h with
  | var hk => exact hk
  | const hk => exact hk
  | app _ _ ih₁ _ => exact (HasKind.arrow_inv ih₁).2.2
  | lam L hk _ ih =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists L
    exact HasKind.arrow hk (ih x hx)

private theorem hasTypeRaw_unique {r : PreTerm} {τ τ' : PreType}
    (h₁ : HasTypeRaw r τ) (h₂ : HasTypeRaw r τ') : τ = τ' := by
  induction h₁ generalizing τ' with
  | var _ => cases h₂; rfl
  | const _ => cases h₂; rfl
  | app _ _ ih₁ _ =>
    cases h₂ with
    | app h₂' _ => exact (PreType.arrow_inj (ih₁ h₂')).2
  | lam L₁ _ _ ih =>
    cases h₂ with
    | lam L₂ _ hbody₂ =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂)
      simp only [Finset.mem_union, not_or] at hx
      exact congrArg (PreType.arrow _) (ih x hx.1 (hbody₂ x hx.2))

theorem HasTypeRaw.typeSubst {r : PreTerm} {τ τ' : PreType} {β : ℕ}
    (hr : HasTypeRaw r τ) (hτ' : HasKind τ' .star) :
    HasTypeRaw (r.typeSubst β τ') (τ.subst β τ') := by
  induction hr with
  | var hk => exact .var (HasKind.subst hk hτ')
  | const hk => exact .const (HasKind.subst hk hτ')
  | app _ _ ih₁ ih₂ =>
    rw [PreType.subst_arrow] at ih₁
    exact .app ih₁ ih₂
  | @lam τ₀ τ₁ body L hk _ ih =>
    rw [PreType.subst_arrow]
    refine .lam L (HasKind.subst hk hτ') (fun x hx => ?_)
    have hcomm := PreTerm.openRec_typeSubst_comm body (.fvar ⟨x, τ₀⟩) 0 β τ'
    simpa [PreTerm.typeSubst_fvar, TermVar.typeSubst, hcomm] using ih x hx

theorem HasTypeRaw.subst {r s : PreTerm} {τ : PreType} {v : TermVar}
    (hr : HasTypeRaw r τ) (hs : HasTypeRaw s v.ty) (hslc : s.IsLC) :
    HasTypeRaw (r.subst v s) τ := by
  induction hr with
  | var hk =>
    simp only [PreTerm.subst_fvar]
    split_ifs with h
    · subst h; exact hs
    · exact .var hk
  | const hk => exact .const hk
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | @lam τ₀ τ₁ body L hk _ ih =>
    refine .lam (L ∪ {v.name}) hk (fun x hx => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    have hne : (⟨x, τ₀⟩ : TermVar) ≠ v := fun heq => hx.2 (congrArg TermVar.name heq)
    have hcomm := PreTerm.openRec_subst_comm (t := body) (u := .fvar ⟨x, τ₀⟩) (k := 0) (v := v) hslc
    simpa [PreTerm.subst_fvar, hne, hcomm] using ih x hx.1

private theorem hasTypeRaw_of_subst_aux :
    ∀ n : ℕ, ∀ {t s : PreTerm} {σ : PreType} {v : TermVar},
      t.depthSize ≤ n →
      HasTypeRaw (t.subst v s) σ →
      HasTypeRaw s v.ty →
      s.IsLC →
      HasTypeRaw t σ
  | 0, t, _, _, _, hsz, _, _, _ => by
    cases t <;> simp at hsz
  | n + 1, t, s, σ, v, hsz, hts, hs, hslc => by
    cases t with
    | bvar k =>
      simp only [PreTerm.subst_bvar] at hts
      cases hts
    | fvar w =>
      simp only [PreTerm.subst_fvar] at hts
      split_ifs at hts with hwv
      · subst hwv
        have heq := hasTypeRaw_unique hts hs
        subst heq
        exact .var (HasTypeRaw.implies_kinding hs)
      · exact hts
    | const c τ₀ =>
      simpa only [PreTerm.subst_const] using hts
    | app r₁ r₂ =>
      simp only [PreTerm.subst_app] at hts
      cases hts with
      | app h₁ h₂ =>
        simp only [PreTerm.depthSize_app] at hsz
        exact .app
          (hasTypeRaw_of_subst_aux n (by omega) h₁ hs hslc)
          (hasTypeRaw_of_subst_aux n (by omega) h₂ hs hslc)
    | lam τ₀ body =>
      simp only [PreTerm.subst_lam] at hts
      cases hts with
      | lam L hk hbody =>
        simp only [PreTerm.depthSize_lam] at hsz
        refine .lam (L ∪ {v.name}) hk (fun x hx => ?_)
        simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
        have hne : (⟨x, τ₀⟩ : TermVar) ≠ v := fun heq => hx.2 (congrArg TermVar.name heq)
        have hopen : (body.openRec 0 (.fvar ⟨x, τ₀⟩)).subst v s =
            (body.subst v s).openRec 0 (.fvar ⟨x, τ₀⟩) := by
          rw [PreTerm.openRec_subst_comm hslc]
          simp [hne]
        have hsz' : (body.openRec 0 (.fvar ⟨x, τ₀⟩)).depthSize ≤ n := by
          rw [PreTerm.depthSize_openRec_fvar]; omega
        exact hasTypeRaw_of_subst_aux n hsz' (hopen.symm ▸ hbody x hx.1) hs hslc

namespace HasType

/-- Rule `(Tv)` (`main.tex:388-393`): if `⊢ τ : ⋆`, then `⊢ x:τ : τ`. -/
theorem var {x : ℕ} {τ : PreType} (h : HasKind τ .star) : HasType (Term.var x τ) τ :=
  HasTypeRaw.var h

/-- Rule `(Tc)` (`main.tex:395-400`): if `⊢ τ : ⋆`, then `⊢ C:τ : τ`. -/
theorem const {c : ConstName} {τ : PreType} (h : HasKind τ .star) : HasType (Term.const c τ) τ :=
  HasTypeRaw.const h

/-- Rule `(Ta)` (`main.tex:402-409`): if `⊢ r : τ → τ'` and `⊢ s : τ`, then `⊢ r s : τ'`. -/
theorem app {r s : Term} {τ τ' : PreType} (hr : HasType r (τ.arrow τ')) (hs : HasType s τ) :
    HasType (Term.app r s) τ' :=
  HasTypeRaw.app hr hs

/-- Rule `(Tl)` (`main.tex:411-418`): if `⊢ r : τ'` and `⊢ τ : ⋆`, then `⊢ λ x:τ. r : τ → τ'`. -/
theorem lam {x : ℕ} {τ τ' : PreType} {r : Term}
    (hr : HasType r τ') (hτ : HasKind τ .star) : HasType (Term.lam x τ r) (τ.arrow τ') := by
  refine HasTypeRaw.lam ∅ hτ (fun z _ => ?_)
  rw [PreTerm.openRec_closeRec_eq_subst r.lc]
  exact HasTypeRaw.subst hr (HasTypeRaw.var hτ) trivial

/-- Inversion for `(Tv)`. -/
theorem var_inv {x : ℕ} {τ σ : PreType} (h : HasType (Term.var x τ) σ) :
    σ = τ ∧ HasKind τ .star := by
  cases h with
  | var hk => exact ⟨rfl, hk⟩

/-- Inversion for `(Tc)`. -/
theorem const_inv {c : ConstName} {τ σ : PreType} (h : HasType (Term.const c τ) σ) :
    σ = τ ∧ HasKind τ .star := by
  cases h with
  | const hk => exact ⟨rfl, hk⟩

/-- Inversion for `(Ta)`. -/
theorem app_inv {r s : Term} {τ' : PreType} (h : HasType (Term.app r s) τ') :
    ∃ τ, HasType r (τ.arrow τ') ∧ HasType s τ := by
  cases h with
  | app hr hs => exact ⟨_, hr, hs⟩

/-- Inversion for `(Tl)`. -/
theorem lam_inv {x : ℕ} {τ σ : PreType} {r : Term} (h : HasType (Term.lam x τ r) σ) :
    ∃ τ', σ = τ.arrow τ' ∧ HasType r τ' ∧ HasKind τ .star := by
  cases h with
  | @lam _ τ' _ L hτ hbody =>
    obtain ⟨z, hz⟩ := Cslib.HasFresh.fresh_exists (L ∪ r.fv.image TermVar.name)
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hz
    have hbody_z := hbody z hz.1
    rw [PreTerm.openRec_closeRec_eq_subst r.lc] at hbody_z
    have hz_not_fv : (⟨z, τ⟩ : TermVar) ∉ r.fv := fun hmem => hz.2 ⟨z, τ⟩ hmem rfl
    have hback : (r.raw.subst ⟨x, τ⟩ (.fvar ⟨z, τ⟩)).subst ⟨z, τ⟩ (.fvar ⟨x, τ⟩) = r.raw := by
      have hlc_z : (PreTerm.fvar ⟨z, τ⟩).IsLC := trivial
      have hstep : (r.raw.subst ⟨x, τ⟩ (.fvar ⟨z, τ⟩)).subst ⟨z, τ⟩ (.fvar ⟨x, τ⟩) =
          ((r.raw.subst ⟨x, τ⟩ (.fvar ⟨z, τ⟩)).closeRec 0 ⟨z, τ⟩).openRec 0 (.fvar ⟨x, τ⟩) :=
        (PreTerm.openRec_closeRec_eq_subst (PreTerm.isLCAt_subst r.lc hlc_z _)).symm
      rw [hstep, PreTerm.closeRec_subst_alpha r.lc hz_not_fv,
        PreTerm.openRec_closeRec_eq_subst r.lc, PreTerm.subst_id]
    have hr : HasType r τ' := by
      change HasTypeRaw r.raw τ'
      rw [← hback]
      exact HasTypeRaw.subst hbody_z (HasTypeRaw.var hτ) trivial
    exact ⟨τ', rfl, hr, hτ⟩

/-- `lemm.typing.relation.implies.kinding` (`main.tex:424-427`):
If `⊢ r : τ`, then `⊢ τ : ⋆`. -/
theorem implies_kinding {r : Term} {τ : PreType} (h : HasType r τ) : HasKind τ .star :=
  HasTypeRaw.implies_kinding h

/-- `lemm.typing.relation.unicity` (`main.tex:429-432`):
If `⊢ r : τ` and `⊢ r : τ'`, then `τ = τ'`. -/
theorem unique {r : Term} {τ τ' : PreType} (h₁ : HasType r τ) (h₂ : HasType r τ') : τ = τ' :=
  hasTypeRaw_unique h₁ h₂

/-- `lemm.typing.relation.type-variable.substitution` (`main.tex:434-437`):
If `⊢ r : τ` and `⊢ τ' : ⋆`, then `⊢ r[β := τ'] : τ[β := τ']`. -/
theorem typeSubst {r : Term} {τ τ' : PreType} {β : ℕ}
    (hr : HasType r τ) (hτ' : HasKind τ' .star) :
    HasType (r.typeSubst β τ') (τ.subst β τ') :=
  HasTypeRaw.typeSubst hr hτ'

/-- `lemm.typing.relation.capture-avoiding.substitution` (`main.tex:439-442`):
If `⊢ r : τ` and `⊢ s : τ'`, then `⊢ r[y:τ' := s] : τ`. -/
theorem subst {r s : Term} {τ τ' : PreType} {y : ℕ}
    (hr : HasType r τ) (hs : HasType s τ') : HasType (r.subst ⟨y, τ'⟩ s) τ :=
  HasTypeRaw.subst hr hs s.lc

/-- Typing reflection across capture-avoiding substitution: if `⊢ r[x:τ := s] : σ` and
`⊢ s : τ`, then `⊢ r : σ`. -/
theorem of_subst {r s : Term} {σ τ : PreType} {x : ℕ}
    (hrs : HasType (r.subst ⟨x, τ⟩ s) σ) (hs : HasType s τ) : HasType r σ :=
  hasTypeRaw_of_subst_aux r.raw.depthSize (Nat.le_refl _) hrs hs s.lc

/-! ### Typing rules for logical connectives and quantifiers -/

theorem top : HasType Term.top .prop := HasType.const HasKind.prop
theorem bot : HasType Term.bot .prop := HasType.const HasKind.prop

theorem not {φ : Term} (hφ : HasType φ .prop) : HasType φ.not .prop :=
  HasType.app (HasType.const (HasKind.arrow HasKind.prop HasKind.prop)) hφ

theorem and {φ ψ : Term} (hφ : HasType φ .prop) (hψ : HasType ψ .prop) :
    HasType (φ.and ψ) .prop :=
  HasType.app
    (HasType.app
      (HasType.const (HasKind.arrow HasKind.prop (HasKind.arrow HasKind.prop HasKind.prop))) hφ)
    hψ

theorem or {φ ψ : Term} (hφ : HasType φ .prop) (hψ : HasType ψ .prop) :
    HasType (φ.or ψ) .prop :=
  HasType.app
    (HasType.app
      (HasType.const (HasKind.arrow HasKind.prop (HasKind.arrow HasKind.prop HasKind.prop))) hφ)
    hψ

theorem imp {φ ψ : Term} (hφ : HasType φ .prop) (hψ : HasType ψ .prop) :
    HasType (φ.imp ψ) .prop :=
  HasType.app
    (HasType.app
      (HasType.const (HasKind.arrow HasKind.prop (HasKind.arrow HasKind.prop HasKind.prop))) hφ)
    hψ

theorem eq {τ : PreType} {r s : Term} (hr : HasType r τ) (hs : HasType s τ) :
    HasType (Term.eq τ r s) .prop :=
  have hτ := hr.implies_kinding
  HasType.app
    (HasType.app (HasType.const (HasKind.arrow hτ (HasKind.arrow hτ HasKind.prop))) hr) hs

theorem iff {φ ψ : Term} (hφ : HasType φ .prop) (hψ : HasType ψ .prop) :
    HasType (φ.iff ψ) .prop :=
  HasType.eq hφ hψ

theorem all {x : ℕ} {τ : PreType} {φ : Term} (hφ : HasType φ .prop) (hτ : HasKind τ .star) :
    HasType (Term.all x τ φ) .prop :=
  HasType.app
    (HasType.const (HasKind.arrow (HasKind.arrow hτ HasKind.prop) HasKind.prop))
    (HasType.lam hφ hτ)

theorem ex {x : ℕ} {τ : PreType} {φ : Term} (hφ : HasType φ .prop) (hτ : HasKind τ .star) :
    HasType (Term.ex x τ φ) .prop :=
  HasType.app
    (HasType.const (HasKind.arrow (HasKind.arrow hτ HasKind.prop) HasKind.prop))
    (HasType.lam hφ hτ)

theorem not_inv {φ : Term} (h : HasType φ.not .prop) : HasType φ .prop := by
  obtain ⟨_, hfun, hφ⟩ := HasType.app_inv h
  obtain ⟨heq, _⟩ := HasType.const_inv hfun
  cases (PreType.arrow_inj heq).1
  exact hφ

private theorem binop_inv {c : ConstName} {τ : PreType} {r s : Term}
    (h : HasType (Term.app (Term.app (Term.const c (τ.arrow (τ.arrow .prop))) r) s) .prop) :
    HasType r τ ∧ HasType s τ := by
  obtain ⟨_, h₁, hs⟩ := HasType.app_inv h
  obtain ⟨_, hfun, hr⟩ := HasType.app_inv h₁
  obtain ⟨heq, _⟩ := HasType.const_inv hfun
  have h1 := PreType.arrow_inj heq
  have h2 := PreType.arrow_inj h1.2
  cases h1.1
  cases h2.1
  exact ⟨hr, hs⟩

theorem and_inv {φ ψ : Term} (h : HasType (φ.and ψ) .prop) :
    HasType φ .prop ∧ HasType ψ .prop :=
  binop_inv h

theorem or_inv {φ ψ : Term} (h : HasType (φ.or ψ) .prop) :
    HasType φ .prop ∧ HasType ψ .prop :=
  binop_inv h

theorem imp_inv {φ ψ : Term} (h : HasType (φ.imp ψ) .prop) :
    HasType φ .prop ∧ HasType ψ .prop :=
  binop_inv h

theorem eq_inv {τ : PreType} {r s : Term} (h : HasType (Term.eq τ r s) .prop) :
    HasType r τ ∧ HasType s τ ∧ HasKind τ .star := by
  obtain ⟨hr, hs⟩ := binop_inv h
  exact ⟨hr, hs, hr.implies_kinding⟩

theorem iff_inv {φ ψ : Term} (h : HasType (φ.iff ψ) .prop) :
    HasType φ .prop ∧ HasType ψ .prop :=
  let ⟨hφ, hψ, _⟩ := HasType.eq_inv h
  ⟨hφ, hψ⟩

theorem all_inv {x : ℕ} {τ : PreType} {φ : Term} (h : HasType (Term.all x τ φ) .prop) :
    HasType φ .prop ∧ HasKind τ .star := by
  obtain ⟨_, hfun, hlam⟩ := HasType.app_inv h
  obtain ⟨heq, _⟩ := HasType.const_inv hfun
  obtain ⟨_, hlam_eq, hφ, hτ⟩ := HasType.lam_inv hlam
  have h1 := (PreType.arrow_inj heq).1
  rw [h1] at hlam_eq
  cases (PreType.arrow_inj hlam_eq).2
  exact ⟨hφ, hτ⟩

theorem ex_inv {x : ℕ} {τ : PreType} {φ : Term} (h : HasType (Term.ex x τ φ) .prop) :
    HasType φ .prop ∧ HasKind τ .star := by
  obtain ⟨_, hfun, hlam⟩ := HasType.app_inv h
  obtain ⟨heq, _⟩ := HasType.const_inv hfun
  obtain ⟨_, hlam_eq, hφ, hτ⟩ := HasType.lam_inv hlam
  have h1 := (PreType.arrow_inj heq).1
  rw [h1] at hlam_eq
  cases (PreType.arrow_inj hlam_eq).2
  exact ⟨hφ, hτ⟩

end HasType

end Papers.arxiv_2302_10137

end
