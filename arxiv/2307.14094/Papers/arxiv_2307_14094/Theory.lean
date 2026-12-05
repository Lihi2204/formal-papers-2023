module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayuka Matsumi, Naoki Nishida, Misaki
   Kojima, Donghoon Shin, "On Singleton Self-Loop Removal for Termination of LCTRSs with
   Bit-Vector Arithmetic", arXiv:2307.14094, https://arxiv.org/abs/2307.14094. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.BitVec
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Tactic.Common

/-!
# Bit-Vector Theory Signature, Terms, and Valuations

This module defines the bit-vector and core Boolean theory signature `Σ_theory`, semantic value
domains (`Bool` and `BitVec w`), pure theory terms `T(Σ_theory, V)`, total semantic evaluation,
variable sets, and substitutions following Section 2 of Ayuka Matsumi, Naoki Nishida, Misaki
Kojima, and Donghoon Shin, *On Singleton Self-Loop Removal for Termination of LCTRSs with
Bit-Vector Arithmetic* (`arXiv:2307.14094`).

## Main definitions

- `TheorySort`, `TheoryVal`, `ExtraTheory`, `TheorySym`: theory sorts (`bool`, `bv w`), semantic
  domains (`Bool`, `BitVec w`), extensible theory signatures, and core/bit-vector operators.
- `TheoryTerm`, `Valuation`, `Valuation.update`: well-sorted pure theory terms, valuations, and
  single-variable updates.
- `TheoryTerm.eval`, `TheoryTerm.vars`, `TheoryTerm.subst`: semantic evaluation, variable sets,
  and simultaneous substitution with coincidence (`eval_congr`) and substitution (`eval_subst`)
  lemmas.
-/

public section

namespace Papers.arxiv_2307_14094

universe u v

/-! ### Theory Sorts, Values, and Bit-Vector Theory Symbols -/

/-- Basic theory sorts for BV-LCTRSs: Boolean sort `bool` and fixed-width bit-vector sorts
`bv width` (Section 2 of `arXiv:2307.14094`, where standard sorts take `width ≥ 1`). -/
inductive TheorySort : Type where
  /-- The Boolean sort `bool`. -/
  | bool : TheorySort
  /-- The `width`-bit bit-vector sort `bv_width`. -/
  | bv (width : ℕ) : TheorySort
  deriving DecidableEq

/-- Semantic value domain for each theory sort: `Bool` for `bool` and `BitVec w` for `bv w`. -/
abbrev TheoryVal : TheorySort → Type
  | .bool => Bool
  | .bv w => BitVec w

/-- Default semantic value for every theory sort (`false` for `bool`, `0#w` for `bv w`). -/
def TheoryVal.default : (s : TheorySort) → TheoryVal s
  | .bool => false
  | .bv w => BitVec.zero w

/-- An extensible collection of additional bit-vector / theory function symbols beyond the built-in
core Boolean and bit-vector arithmetic symbols. -/
structure ExtraTheory : Type (u + 1) where
  /-- The type of extra theory function symbols. -/
  Sym : Type u
  /-- The arity of each extra theory symbol. -/
  arity : Sym → ℕ
  /-- The argument sorts of each extra theory symbol. -/
  argSort : (f : Sym) → Fin (arity f) → TheorySort
  /-- The return sort of each extra theory symbol. -/
  retSort : Sym → TheorySort
  /-- The fixed semantic interpretation of each extra theory symbol. -/
  eval : (f : Sym) → ((j : Fin (arity f)) → TheoryVal (argSort f j)) → TheoryVal (retSort f)

/-- The empty collection of extra theory symbols (using only the built-in core + BV signature). -/
def ExtraTheory.empty : ExtraTheory.{0} where
  Sym := PEmpty
  arity := PEmpty.elim
  argSort f := PEmpty.elim f
  retSort := PEmpty.elim
  eval f := PEmpty.elim f

/-- Theory function symbols `Σ_theory` for BV-LCTRSs: semantic values (`Val`), core Boolean
connectives, standard bit-vector arithmetic and signed/unsigned comparisons, plus optional
extra theory symbols `Ext`. -/
inductive TheorySym (Ext : ExtraTheory.{u}) : Type u where
  /-- A semantic value constant `v : s` in `Val`. -/
  | val (s : TheorySort) (v : TheoryVal s) : TheorySym Ext
  /-- Boolean negation `¬`. -/
  | bnot : TheorySym Ext
  /-- Boolean conjunction `∧`. -/
  | band : TheorySym Ext
  /-- Boolean disjunction `∨`. -/
  | bor : TheorySym Ext
  /-- Boolean implication `⇒`. -/
  | bimp : TheorySym Ext
  /-- Boolean bi-implication `⇔`. -/
  | biff : TheorySym Ext
  /-- Bit-vector addition `+_{bv_w}`. -/
  | bvAdd (w : ℕ) : TheorySym Ext
  /-- Bit-vector subtraction `-_{bv_w}`. -/
  | bvSub (w : ℕ) : TheorySym Ext
  /-- Bit-vector multiplication `×_{bv_w}`. -/
  | bvMul (w : ℕ) : TheorySym Ext
  /-- Bit-vector unary negation. -/
  | bvNeg (w : ℕ) : TheorySym Ext
  /-- Bit-vector equality `=_{bv_w}`. -/
  | bvEq (w : ℕ) : TheorySym Ext
  /-- Unsigned strict less-than `<_{bv_w, U}`. -/
  | bvUlt (w : ℕ) : TheorySym Ext
  /-- Unsigned less-than-or-equal `≤_{bv_w, U}`. -/
  | bvUle (w : ℕ) : TheorySym Ext
  /-- Unsigned greater-than-or-equal `≥_{bv_w, U}`. -/
  | bvUge (w : ℕ) : TheorySym Ext
  /-- Signed strict less-than `<_{bv_w, S}`. -/
  | bvSlt (w : ℕ) : TheorySym Ext
  /-- Signed less-than-or-equal `≤_{bv_w, S}`. -/
  | bvSle (w : ℕ) : TheorySym Ext
  /-- Signed greater-than-or-equal `≥_{bv_w, S}`. -/
  | bvSge (w : ℕ) : TheorySym Ext
  /-- An additional theory symbol from `Ext`. -/
  | extra (f : Ext.Sym) : TheorySym Ext

namespace TheorySym

variable {Ext : ExtraTheory.{u}}

/-- Whether a theory symbol is a value constant in `Val`. -/
def IsVal : TheorySym Ext → Prop
  | .val _ _ => True
  | _ => False

/-- The arity of a theory symbol. -/
abbrev arity : TheorySym Ext → ℕ
  | .val _ _ => 0
  | .bnot => 1
  | .band => 2
  | .bor => 2
  | .bimp => 2
  | .biff => 2
  | .bvAdd _ => 2
  | .bvSub _ => 2
  | .bvMul _ => 2
  | .bvNeg _ => 1
  | .bvEq _ => 2
  | .bvUlt _ => 2
  | .bvUle _ => 2
  | .bvUge _ => 2
  | .bvSlt _ => 2
  | .bvSle _ => 2
  | .bvSge _ => 2
  | .extra f => Ext.arity f

/-- The argument sorts of a theory symbol. -/
abbrev argSort : (f : TheorySym Ext) → Fin f.arity → TheorySort
  | .val _ _, j => Fin.elim0 j
  | .bnot, _ => .bool
  | .band, _ => .bool
  | .bor, _ => .bool
  | .bimp, _ => .bool
  | .biff, _ => .bool
  | .bvAdd w, _ => .bv w
  | .bvSub w, _ => .bv w
  | .bvMul w, _ => .bv w
  | .bvNeg w, _ => .bv w
  | .bvEq w, _ => .bv w
  | .bvUlt w, _ => .bv w
  | .bvUle w, _ => .bv w
  | .bvUge w, _ => .bv w
  | .bvSlt w, _ => .bv w
  | .bvSle w, _ => .bv w
  | .bvSge w, _ => .bv w
  | .extra f, j => Ext.argSort f j

/-- The return sort of a theory symbol. -/
abbrev retSort : TheorySym Ext → TheorySort
  | .val s _ => s
  | .bnot => .bool
  | .band => .bool
  | .bor => .bool
  | .bimp => .bool
  | .biff => .bool
  | .bvAdd w => .bv w
  | .bvSub w => .bv w
  | .bvMul w => .bv w
  | .bvNeg w => .bv w
  | .bvEq _ => .bool
  | .bvUlt _ => .bool
  | .bvUle _ => .bool
  | .bvUge _ => .bool
  | .bvSlt _ => .bool
  | .bvSle _ => .bool
  | .bvSge _ => .bool
  | .extra f => Ext.retSort f

/-- Standard bit-vector and core Boolean semantic interpretation of a theory symbol. -/
def eval : (f : TheorySym Ext) →
    ((j : Fin f.arity) → TheoryVal (f.argSort j)) → TheoryVal f.retSort
  | .val _ v, _ => v
  | .bnot, args => !(args 0)
  | .band, args => args 0 && args 1
  | .bor, args => args 0 || args 1
  | .bimp, args => !(args 0) || args 1
  | .biff, args => args 0 == args 1
  | .bvAdd _, args => args 0 + args 1
  | .bvSub _, args => args 0 - args 1
  | .bvMul _, args => args 0 * args 1
  | .bvNeg _, args => -(args 0)
  | .bvEq _, args => args 0 == args 1
  | .bvUlt _, args => BitVec.ult (args 0) (args 1)
  | .bvUle _, args => BitVec.ule (args 0) (args 1)
  | .bvUge _, args => BitVec.ule (args 1) (args 0)
  | .bvSlt _, args => BitVec.slt (args 0) (args 1)
  | .bvSle _, args => BitVec.sle (args 0) (args 1)
  | .bvSge _, args => BitVec.sle (args 1) (args 0)
  | .extra f, args => Ext.eval f args

@[simp]
theorem isVal_val (s : TheorySort) (v : TheoryVal s) :
    (TheorySym.val (Ext := Ext) s v).IsVal := by trivial

@[simp]
theorem not_isVal_bnot : ¬ (TheorySym.bnot (Ext := Ext)).IsVal := by exact id

@[simp]
theorem not_isVal_band : ¬ (TheorySym.band (Ext := Ext)).IsVal := by exact id

@[simp]
theorem not_isVal_bor : ¬ (TheorySym.bor (Ext := Ext)).IsVal := by exact id

@[simp]
theorem not_isVal_bimp : ¬ (TheorySym.bimp (Ext := Ext)).IsVal := by exact id

@[simp]
theorem not_isVal_biff : ¬ (TheorySym.biff (Ext := Ext)).IsVal := by exact id

@[simp]
theorem not_isVal_bvAdd (w : ℕ) : ¬ (TheorySym.bvAdd (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvSub (w : ℕ) : ¬ (TheorySym.bvSub (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvMul (w : ℕ) : ¬ (TheorySym.bvMul (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvNeg (w : ℕ) : ¬ (TheorySym.bvNeg (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvEq (w : ℕ) : ¬ (TheorySym.bvEq (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvUlt (w : ℕ) : ¬ (TheorySym.bvUlt (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvUle (w : ℕ) : ¬ (TheorySym.bvUle (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvUge (w : ℕ) : ¬ (TheorySym.bvUge (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvSlt (w : ℕ) : ¬ (TheorySym.bvSlt (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvSle (w : ℕ) : ¬ (TheorySym.bvSle (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_bvSge (w : ℕ) : ¬ (TheorySym.bvSge (Ext := Ext) w).IsVal := by exact id

@[simp]
theorem not_isVal_extra (f : Ext.Sym) : ¬ (TheorySym.extra (Ext := Ext) f).IsVal := by exact id

/-- Characterization of value symbols. -/
theorem isVal_iff {f : TheorySym Ext} : f.IsVal ↔ ∃ s v, f = .val s v := by
  cases f <;> simp [IsVal]

@[simp]
theorem eval_val (s : TheorySort) (v : TheoryVal s)
    (args : (j : Fin (TheorySym.val (Ext := Ext) s v).arity) →
      TheoryVal ((TheorySym.val (Ext := Ext) s v).argSort j)) :
    (TheorySym.val (Ext := Ext) s v).eval args = v := by rfl

@[simp]
theorem eval_bvAdd (w : ℕ) (args : Fin 2 → BitVec w) :
    (TheorySym.bvAdd (Ext := Ext) w).eval args = args 0 + args 1 := by rfl

@[simp]
theorem eval_bvSub (w : ℕ) (args : Fin 2 → BitVec w) :
    (TheorySym.bvSub (Ext := Ext) w).eval args = args 0 - args 1 := by rfl

@[simp]
theorem eval_bvSlt (w : ℕ) (args : Fin 2 → BitVec w) :
    (TheorySym.bvSlt (Ext := Ext) w).eval args = BitVec.slt (args 0) (args 1) := by rfl

@[simp]
theorem eval_bvSge (w : ℕ) (args : Fin 2 → BitVec w) :
    (TheorySym.bvSge (Ext := Ext) w).eval args = BitVec.sle (args 1) (args 0) := by rfl

@[simp]
theorem eval_bvUlt (w : ℕ) (args : Fin 2 → BitVec w) :
    (TheorySym.bvUlt (Ext := Ext) w).eval args = BitVec.ult (args 0) (args 1) := by rfl

end TheorySym

/-- Pure theory terms `T(Σ_theory, V)` of a given theory sort `s`. -/
inductive TheoryTerm (Ext : ExtraTheory.{u}) (TVar : TheorySort → Type v) :
    TheorySort → Type (max u v) where
  /-- A theory-sorted variable. -/
  | var {s : TheorySort} (x : TVar s) : TheoryTerm Ext TVar s
  /-- Application of a theory function symbol to well-sorted argument theory terms. -/
  | app (f : TheorySym Ext)
      (args : (j : Fin f.arity) → TheoryTerm Ext TVar (f.argSort j)) :
      TheoryTerm Ext TVar f.retSort

/-- A well-sorted semantic valuation assigning a value in `TheoryVal s` to every theory variable
of sort `s`. -/
abbrev Valuation (TVar : TheorySort → Type v) : Type v :=
  ∀ s : TheorySort, TVar s → TheoryVal s

namespace Valuation

variable {TVar : TheorySort → Type v}

/-- Update a valuation `σ` at a single variable `(s, x)` to value `val`. -/
noncomputable def update (σ : Valuation TVar) {s : TheorySort} (x : TVar s) (val : TheoryVal s) :
    Valuation TVar :=
  fun s' y =>
    if hs : s' = s then
      let _ := Classical.decEq (TVar s)
      if hs ▸ y = x then hs ▸ val else σ s' y
    else
      σ s' y

@[simp]
theorem update_self (σ : Valuation TVar) {s : TheorySort} (x : TVar s) (val : TheoryVal s) :
    σ.update x val s x = val := by
  simp [update]

/-- Updating `σ` at `(s, x)` leaves every distinct variable `(s', y)` unchanged. -/
theorem update_ne (σ : Valuation TVar) {s s' : TheorySort} {x : TVar s} {y : TVar s'}
    (h : (⟨s', y⟩ : Σ t, TVar t) ≠ ⟨s, x⟩) (val : TheoryVal s) :
    σ.update x val s' y = σ s' y := by
  unfold update
  split_ifs with hs hy
  · subst hs
    exfalso
    exact h (by simpa using congrArg (Sigma.mk s') hy)
  · rfl
  · rfl

/-- Updating `σ` at `x : TVar s` leaves every distinct variable `y : TVar s` of the same sort
unchanged. -/
theorem update_same_sort_ne (σ : Valuation TVar) {s : TheorySort} {x y : TVar s}
    (h : y ≠ x) (val : TheoryVal s) :
    σ.update x val s y = σ s y := by
  apply update_ne
  intro heq
  exact h (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)

end Valuation

namespace TheoryTerm

variable {Ext : ExtraTheory.{u}} {TVar : TheorySort → Type v}

/-- A constant value term in `TheoryTerm`. -/
def val (s : TheorySort) (c : TheoryVal s) : TheoryTerm Ext TVar s :=
  .app (.val s c) (fun j => Fin.elim0 j)

/-- Boolean constant `true`. -/
def btrue : TheoryTerm Ext TVar .bool := .val .bool true

/-- Boolean constant `false`. -/
def bfalse : TheoryTerm Ext TVar .bool := .val .bool false

/-- Bit-vector constant `b : BitVec w`. -/
def bvConst {w : ℕ} (b : BitVec w) : TheoryTerm Ext TVar (.bv w) := .val (.bv w) b

/-- Boolean negation term. -/
def bnot (t : TheoryTerm Ext TVar .bool) : TheoryTerm Ext TVar .bool :=
  .app .bnot (fun _ => t)

/-- Boolean conjunction `t₁ ∧ t₂`. -/
def band (t₁ t₂ : TheoryTerm Ext TVar .bool) : TheoryTerm Ext TVar .bool :=
  .app .band (fun j => if j = 0 then t₁ else t₂)

/-- Boolean disjunction `t₁ ∨ t₂`. -/
def bor (t₁ t₂ : TheoryTerm Ext TVar .bool) : TheoryTerm Ext TVar .bool :=
  .app .bor (fun j => if j = 0 then t₁ else t₂)

/-- Bit-vector addition `t₁ + t₂`. -/
def bvAdd {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar (.bv w) :=
  .app (.bvAdd w) (fun j => if j = 0 then t₁ else t₂)

/-- Bit-vector subtraction `t₁ - t₂`. -/
def bvSub {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar (.bv w) :=
  .app (.bvSub w) (fun j => if j = 0 then t₁ else t₂)

/-- Bit-vector equality `t₁ =_{bv_w} t₂`. -/
def bvEq {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar .bool :=
  .app (.bvEq w) (fun j => if j = 0 then t₁ else t₂)

/-- Bit-vector disequality `t₁ ≠_{bv_w} t₂`. -/
def bvNe {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar .bool :=
  bnot (bvEq t₁ t₂)

/-- Bit-vector unsigned strict less-than `t₁ <_U t₂`. -/
def bvUlt {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar .bool :=
  .app (.bvUlt w) (fun j => if j = 0 then t₁ else t₂)

/-- Bit-vector unsigned less-than-or-equal `t₁ ≤_U t₂`. -/
def bvUle {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar .bool :=
  .app (.bvUle w) (fun j => if j = 0 then t₁ else t₂)

/-- Bit-vector unsigned greater-than-or-equal `t₁ ≥_U t₂`. -/
def bvUge {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar .bool :=
  .app (.bvUge w) (fun j => if j = 0 then t₁ else t₂)

/-- Bit-vector signed strict less-than `t₁ <_S t₂`. -/
def bvSlt {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar .bool :=
  .app (.bvSlt w) (fun j => if j = 0 then t₁ else t₂)

/-- Bit-vector signed less-than-or-equal `t₁ ≤_S t₂`. -/
def bvSle {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar .bool :=
  .app (.bvSle w) (fun j => if j = 0 then t₁ else t₂)

/-- Bit-vector signed greater-than-or-equal `t₁ ≥_S t₂`. -/
def bvSge {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) : TheoryTerm Ext TVar .bool :=
  .app (.bvSge w) (fun j => if j = 0 then t₁ else t₂)

/-- Total semantic evaluation `⟦t⟧_σ` of a theory term under valuation `σ`. -/
def eval (σ : Valuation TVar) : {s : TheorySort} → TheoryTerm Ext TVar s → TheoryVal s
  | _, .var x => σ _ x
  | _, .app f args => f.eval fun j => (args j).eval σ

/-- Set of sorted variables `Var(t)` occurring in a theory term `t`. -/
def vars : {s : TheorySort} → TheoryTerm Ext TVar s → Set (Σ s, TVar s)
  | s, .var x => {⟨s, x⟩}
  | _, .app _ args => ⋃ j, (args j).vars

/-- Simultaneous substitution of theory terms for theory variables. -/
def subst (θ : ∀ s, TVar s → TheoryTerm Ext TVar s) :
    {s : TheorySort} → TheoryTerm Ext TVar s → TheoryTerm Ext TVar s
  | s, .var x => θ s x
  | _, .app f args => .app f fun j => (args j).subst θ

@[simp]
theorem eval_var (σ : Valuation TVar) {s : TheorySort} (x : TVar s) :
    (TheoryTerm.var (Ext := Ext) x).eval σ = σ s x := by rfl

@[simp]
theorem eval_app (σ : Valuation TVar) (f : TheorySym Ext)
    (args : (j : Fin f.arity) → TheoryTerm Ext TVar (f.argSort j)) :
    (TheoryTerm.app f args).eval σ = f.eval (fun j => (args j).eval σ) := by rfl

@[simp]
theorem eval_val (σ : Valuation TVar) (s : TheorySort) (c : TheoryVal s) :
    (TheoryTerm.val (Ext := Ext) (TVar := TVar) s c).eval σ = c := by rfl

@[simp]
theorem eval_btrue (σ : Valuation TVar) :
    (TheoryTerm.btrue (Ext := Ext) (TVar := TVar)).eval σ = true := by rfl

@[simp]
theorem eval_bfalse (σ : Valuation TVar) :
    (TheoryTerm.bfalse (Ext := Ext) (TVar := TVar)).eval σ = false := by rfl

@[simp]
theorem eval_bvConst {w : ℕ} (σ : Valuation TVar) (b : BitVec w) :
    (TheoryTerm.bvConst (Ext := Ext) (TVar := TVar) b).eval σ = b := by rfl

@[simp]
theorem eval_bnot (σ : Valuation TVar) (t : TheoryTerm Ext TVar .bool) :
    (bnot t).eval σ = !(t.eval σ) := by rfl

@[simp]
theorem eval_band (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar .bool) :
    (band t₁ t₂).eval σ = (t₁.eval σ && t₂.eval σ) := by rfl

@[simp]
theorem eval_bor (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar .bool) :
    (bor t₁ t₂).eval σ = (t₁.eval σ || t₂.eval σ) := by rfl

@[simp]
theorem eval_bvAdd {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvAdd t₁ t₂).eval σ = t₁.eval σ + t₂.eval σ := by rfl

@[simp]
theorem eval_bvSub {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvSub t₁ t₂).eval σ = t₁.eval σ - t₂.eval σ := by rfl

@[simp]
theorem eval_bvEq {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvEq t₁ t₂).eval σ = (t₁.eval σ == t₂.eval σ) := by rfl

@[simp]
theorem eval_bvNe {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvNe t₁ t₂).eval σ = !(t₁.eval σ == t₂.eval σ) := by rfl

@[simp]
theorem eval_bvUlt {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvUlt t₁ t₂).eval σ = BitVec.ult (t₁.eval σ) (t₂.eval σ) := by rfl

@[simp]
theorem eval_bvUle {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvUle t₁ t₂).eval σ = BitVec.ule (t₁.eval σ) (t₂.eval σ) := by rfl

@[simp]
theorem eval_bvUge {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvUge t₁ t₂).eval σ = BitVec.ule (t₂.eval σ) (t₁.eval σ) := by rfl

@[simp]
theorem eval_bvSlt {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvSlt t₁ t₂).eval σ = BitVec.slt (t₁.eval σ) (t₂.eval σ) := by rfl

@[simp]
theorem eval_bvSle {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvSle t₁ t₂).eval σ = BitVec.sle (t₁.eval σ) (t₂.eval σ) := by rfl

@[simp]
theorem eval_bvSge {w : ℕ} (σ : Valuation TVar) (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvSge t₁ t₂).eval σ = BitVec.sle (t₂.eval σ) (t₁.eval σ) := by rfl

/-- Equation lemma for `TheoryTerm.val` as a nullary `.app`. -/
theorem val_eq_app (s : TheorySort) (c : TheoryVal s) :
    TheoryTerm.val (Ext := Ext) (TVar := TVar) s c = .app (.val s c) (fun j => Fin.elim0 j) := by
  rfl

@[simp]
theorem subst_var (θ : ∀ s, TVar s → TheoryTerm Ext TVar s) {s : TheorySort} (x : TVar s) :
    (TheoryTerm.var (Ext := Ext) x).subst θ = θ s x := by rfl

@[simp]
theorem subst_app (θ : ∀ s, TVar s → TheoryTerm Ext TVar s) (f : TheorySym Ext)
    (args : (j : Fin f.arity) → TheoryTerm Ext TVar (f.argSort j)) :
    (TheoryTerm.app f args).subst θ = .app f (fun j => (args j).subst θ) := by rfl

@[simp]
theorem vars_var {s : TheorySort} (x : TVar s) :
    (TheoryTerm.var (Ext := Ext) x).vars = {⟨s, x⟩} := by rfl

@[simp]
theorem vars_app (f : TheorySym Ext)
    (args : (j : Fin f.arity) → TheoryTerm Ext TVar (f.argSort j)) :
    (TheoryTerm.app f args).vars = ⋃ j, (args j).vars := by rfl

@[simp]
theorem vars_val (s : TheorySort) (c : TheoryVal s) :
    (TheoryTerm.val (Ext := Ext) (TVar := TVar) s c).vars = ∅ := by
  simp [val]

@[simp]
theorem vars_btrue :
    (TheoryTerm.btrue (Ext := Ext) (TVar := TVar)).vars = ∅ :=
  vars_val .bool true

@[simp]
theorem vars_bfalse :
    (TheoryTerm.bfalse (Ext := Ext) (TVar := TVar)).vars = ∅ :=
  vars_val .bool false

@[simp]
theorem vars_bvConst {w : ℕ} (b : BitVec w) :
    (TheoryTerm.bvConst (Ext := Ext) (TVar := TVar) b).vars = ∅ :=
  vars_val (.bv w) b

@[simp]
theorem vars_bnot (t : TheoryTerm Ext TVar .bool) :
    (bnot t).vars = t.vars := by
  ext p; simp [bnot]

@[simp]
theorem vars_bvAdd {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvAdd t₁ t₂).vars = t₁.vars ∪ t₂.vars := by
  ext p; simp [bvAdd, Fin.exists_fin_two]

@[simp]
theorem vars_bvSub {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvSub t₁ t₂).vars = t₁.vars ∪ t₂.vars := by
  ext p; simp [bvSub, Fin.exists_fin_two]

@[simp]
theorem vars_bvEq {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvEq t₁ t₂).vars = t₁.vars ∪ t₂.vars := by
  ext p; simp [bvEq, Fin.exists_fin_two]

@[simp]
theorem vars_bvNe {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvNe t₁ t₂).vars = t₁.vars ∪ t₂.vars := by
  simp [bvNe]

@[simp]
theorem vars_bvUlt {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvUlt t₁ t₂).vars = t₁.vars ∪ t₂.vars := by
  ext p; simp [bvUlt, Fin.exists_fin_two]

@[simp]
theorem vars_bvSlt {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvSlt t₁ t₂).vars = t₁.vars ∪ t₂.vars := by
  ext p; simp [bvSlt, Fin.exists_fin_two]

@[simp]
theorem vars_bvSge {w : ℕ} (t₁ t₂ : TheoryTerm Ext TVar (.bv w)) :
    (bvSge t₁ t₂).vars = t₁.vars ∪ t₂.vars := by
  ext p; simp [bvSge, Fin.exists_fin_two]

/-- Coincidence lemma: evaluating a theory term depends only on the values assigned to its
variables. -/
theorem eval_congr {s : TheorySort} (t : TheoryTerm Ext TVar s) {σ₁ σ₂ : Valuation TVar}
    (h : ∀ p ∈ t.vars, σ₁ p.1 p.2 = σ₂ p.1 p.2) :
    t.eval σ₁ = t.eval σ₂ := by
  induction t with
  | var x => exact h ⟨_, x⟩ rfl
  | app f args ih =>
    simp only [eval_app]
    congr 1
    funext j
    exact ih j fun p hp => h p (Set.mem_iUnion.mpr ⟨j, hp⟩)

/-- Substitution lemma for theory terms: evaluating `tθ` under `σ` equals evaluating `t` under
the valuation `x ↦ ⟦θ(x)⟧_σ`. -/
theorem eval_subst {s : TheorySort} (t : TheoryTerm Ext TVar s)
    (θ : ∀ s', TVar s' → TheoryTerm Ext TVar s') (σ : Valuation TVar) :
    (t.subst θ).eval σ = t.eval (fun s' x => (θ s' x).eval σ) := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [subst, eval_app]
    congr 1
    funext j
    exact ih j

end TheoryTerm

end Papers.arxiv_2307_14094

end
