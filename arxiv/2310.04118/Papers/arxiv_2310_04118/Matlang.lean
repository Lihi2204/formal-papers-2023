module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2310_04118.Semiring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Matrix Query Languages (`sum-MATLANG`, `MATLANG`, `fc-MATLANG`, `qh-MATLANG`)

This module formalizes matrix schemas, instances, syntax, typing, semantics, fragments, and
fixed-dimension analysis (`fixDim`) from Sections 2–6 of `arXiv:2310.04118`.

## Main definitions
- `SizeSym`, `MatType`, `MatSchema`, `MatInstance`, `MatInstance.size`
- `VecVar`, `SumMatlangExpr`, `SumMatlangExpr.HasType`, `SumMatlangExpr.evalEntry`,
  `SumMatlangExpr.evalMat`, `SumMatlangQuery`
- `MatlangExpr`, `MatlangExpr.HasType`, `MatlangExpr.toSumMatlang`, `MatlangExpr.evalEntry`,
  `MatlangExpr.Equiv`
- Fragments: `SumMatlangExpr.IsConj`, `SumMatlangExpr.NoRepeatMat`, `SumMatlangExpr.fixDim`,
  `MatlangExpr.IsFc`, `MatlangExpr.IsSimpFc`, `MatlangExpr.IsSimple`,
  `MatlangExpr.IsScalarFreeSimple`, `MatlangExpr.IsQh`, `MatlangExpr.IsDiagonal`
-/

namespace Papers.arxiv_2310_04118

public section

/-- Convert a natural number `n` to the positive natural number `n + 1 : ℕ+`. -/
@[expose] public def succPNat (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩

@[simp] public theorem succPNat_val (n : ℕ) : (succPNat n : ℕ) = n + 1 := rfl

@[simp] public theorem succPNat_zero : succPNat 0 = 1 := rfl

public theorem succPNat_pred {i : ℕ+} : succPNat (i.val - 1) = i := by
  apply PNat.eq
  have := i.pos
  simp only [succPNat_val]
  omega

public theorem sum_fin_congr {α : Type*} [AddCommMonoid α] {m n : ℕ} (h : m = n)
    (f : ℕ → α) : (∑ k : Fin m, f k.val) = ∑ k : Fin n, f k.val := by
  subst h; rfl

/-- Size symbols: the distinguished symbol `1` together with named size symbols `s : S`. -/
public inductive SizeSym (S : Type*) where
  | one : SizeSym S
  | sym (s : S) : SizeSym S
  deriving DecidableEq, Repr

/-- A matrix type is a pair `(α, β)` of size symbols. -/
public abbrev MatType (S : Type*) := SizeSym S × SizeSym S

/-- A type is a vector type if at least one of its dimensions is `1`. -/
@[expose] public def MatType.IsVector {S : Type*} (t : MatType S) : Prop :=
  t.1 = .one ∨ t.2 = .one

/-- A type is a scalar type if it is `(1, 1)`. -/
@[expose] public def MatType.IsScalar {S : Type*} (t : MatType S) : Prop :=
  t = (.one, .one)

/-- A matrix schema consists of finite sets of matrix symbols and size symbols, with `1` always
present and all matrix symbol types lying in the schema's size symbols. -/
public structure MatSchema (M S : Type*) [DecidableEq M] [DecidableEq S] where
  /-- Finite set of matrix symbols in the schema. -/
  mats : Finset M
  /-- Finite set of size symbols in the schema. -/
  sizes : Finset (SizeSym S)
  /-- Fixed type assigned to each matrix symbol. -/
  typeOf : M → MatType S
  /-- The special size symbol `1` is always in the schema. -/
  one_mem : SizeSym.one ∈ sizes
  /-- Both size symbols in the type of any schema matrix symbol belong to the schema. -/
  type_mem : ∀ A ∈ mats, (typeOf A).1 ∈ sizes ∧ (typeOf A).2 ∈ sizes

namespace MatSchema

variable {M S : Type*} [DecidableEq M] [DecidableEq S]

/-- Extend a matrix schema `Sch` by a fresh matrix symbol `H` of type `t` whose size symbols
already belong to `Sch`. -/
@[expose] public def extend (Sch : MatSchema M S) (H : M) (t : MatType S)
    (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes) : MatSchema M S where
  mats := insert H Sch.mats
  sizes := Sch.sizes
  typeOf A := if A = H then t else Sch.typeOf A
  one_mem := Sch.one_mem
  type_mem A hA := by
    by_cases hAH : A = H
    · simp [hAH, ht₁, ht₂]
    · simp only [hAH, ↓reduceIte]
      exact Sch.type_mem A (Finset.mem_of_mem_insert_of_ne hA hAH)

end MatSchema

/-- A `K`-matrix instance over a matrix schema `Sch`. -/
@[ext]
public structure MatInstance (K : Type*) {M S : Type*} [DecidableEq M] [DecidableEq S]
    (Sch : MatSchema M S) where
  /-- Positive integer dimension assigned to each size symbol in `Sch`. -/
  sizeVal : ∀ α : SizeSym S, α ∈ Sch.sizes → ℕ+
  /-- The distinguished size symbol `1` always maps to `1`. -/
  sizeVal_one : sizeVal .one Sch.one_mem = 1
  /-- Matrix of dimension `α^I × β^I` assigned to each matrix symbol `A : (α, β)` in `Sch`. -/
  matVal : ∀ (A : M) (hA : A ∈ Sch.mats),
    Matrix (Fin (sizeVal (Sch.typeOf A).1 (Sch.type_mem A hA).1))
           (Fin (sizeVal (Sch.typeOf A).2 (Sch.type_mem A hA).2)) K

namespace MatInstance

variable {K M S : Type*} [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}

/-- Dimension assigned to a size symbol `α ∈ Sch.sizes`. -/
@[expose] public def dim (I : MatInstance K Sch) (α : SizeSym S) (hα : α ∈ Sch.sizes) : ℕ+ :=
  I.sizeVal α hα

/-- Totalized matrix entry `(A^I)_{i, j}` indexed by `i, j : ℕ+` (returning `0` outside bounds). -/
@[expose] public def entry [Zero K] (I : MatInstance K Sch) (A : M) (hA : A ∈ Sch.mats)
    (i j : ℕ+) : K :=
  let m := (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 : ℕ)
  let n := (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 : ℕ)
  if hi : i.val - 1 < m then
    if hj : j.val - 1 < n then
      I.matVal A hA ⟨i.val - 1, hi⟩ ⟨j.val - 1, hj⟩
    else 0
  else 0

/-- Number of nonzero entries in `A^I`. -/
@[expose] public noncomputable def matSize [Zero K] (I : MatInstance K Sch) (A : M)
    (hA : A ∈ Sch.mats) : ℕ := by
  classical
  exact (Finset.univ.filter fun p :
      Fin (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1) ×
      Fin (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2) =>
    I.matVal A hA p.1 p.2 ≠ 0).card

/-- Sparse size `‖I‖` of a matrix instance `I` (sum of nonzero entry counts plus number of size
symbols). -/
@[expose] public noncomputable def size [Zero K] (I : MatInstance K Sch) : ℕ :=
  (Sch.mats.attach.sum fun A => I.matSize A.1 A.2) + Sch.sizes.card

/-- Extend a matrix instance `I` over `Sch` by assigning matrix `matH` to a fresh symbol `H`. -/
@[expose] public def extend (I : MatInstance K Sch) (H : M) (hH : H ∉ Sch.mats)
    (t : MatType S) (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes)
    (matH : Matrix (Fin (I.dim t.1 ht₁)) (Fin (I.dim t.2 ht₂)) K) :
    MatInstance K (Sch.extend H t ht₁ ht₂) where
  sizeVal := I.sizeVal
  sizeVal_one := I.sizeVal_one
  matVal A hA := by
    by_cases hAH : A = H
    · subst hAH
      simpa [MatSchema.extend, MatInstance.dim] using matH
    · have hmem : A ∈ Sch.mats := Finset.mem_of_mem_insert_of_ne hA hAH
      simpa [MatSchema.extend, hAH] using I.matVal A hmem

end MatInstance

/-- Vector variables in `sum-MATLANG`, each carrying a fixed size symbol `α` (representing vector
type `(α, 1)`). -/
@[ext]
public structure VecVar (S : Type*) where
  /-- Identifier of the vector variable. -/
  id : ℕ
  /-- Size symbol `α` of the vector variable (its type is `(α, 1)`). -/
  size : SizeSym S
  deriving DecidableEq, Repr

/-- Syntax of `sum-MATLANG` expressions over matrix symbols `M` and size symbols `S`. -/
public inductive SumMatlangExpr (M S : Type*) where
  | mat (A : M) : SumMatlangExpr M S
  | vec (v : VecVar S) : SumMatlangExpr M S
  | trans (e : SumMatlangExpr M S) : SumMatlangExpr M S
  | mul (e₁ e₂ : SumMatlangExpr M S) : SumMatlangExpr M S
  | add (e₁ e₂ : SumMatlangExpr M S) : SumMatlangExpr M S
  | smul (e₁ e₂ : SumMatlangExpr M S) : SumMatlangExpr M S
  | hadamard (e₁ e₂ : SumMatlangExpr M S) : SumMatlangExpr M S
  | sumIter (v : VecVar S) (e : SumMatlangExpr M S) : SumMatlangExpr M S
  deriving DecidableEq, Repr

namespace SumMatlangExpr

variable {M S : Type*} [DecidableEq M] [DecidableEq S]

/-- Typing judgment `Sch ⊢ e : (α, β)` for `sum-MATLANG` expressions. -/
public inductive HasType (Sch : MatSchema M S) : SumMatlangExpr M S → MatType S → Prop where
  | mat {A : M} (hA : A ∈ Sch.mats) : HasType Sch (.mat A) (Sch.typeOf A)
  | vec {v : VecVar S} (hv : v.size ∈ Sch.sizes) : HasType Sch (.vec v) (v.size, .one)
  | trans {e α β} (he : HasType Sch e (α, β)) : HasType Sch (.trans e) (β, α)
  | mul {e₁ e₂ α β γ} (h₁ : HasType Sch e₁ (α, β)) (h₂ : HasType Sch e₂ (β, γ)) :
      HasType Sch (.mul e₁ e₂) (α, γ)
  | add {e₁ e₂ α β} (h₁ : HasType Sch e₁ (α, β)) (h₂ : HasType Sch e₂ (α, β)) :
      HasType Sch (.add e₁ e₂) (α, β)
  | smul {e₁ e₂ α β} (h₁ : HasType Sch e₁ (.one, .one)) (h₂ : HasType Sch e₂ (α, β)) :
      HasType Sch (.smul e₁ e₂) (α, β)
  | hadamard {e₁ e₂ α β} (h₁ : HasType Sch e₁ (α, β)) (h₂ : HasType Sch e₂ (α, β)) :
      HasType Sch (.hadamard e₁ e₂) (α, β)
  | sumIter {v : VecVar S} {e α β} (hv : v.size ∈ Sch.sizes) (he : HasType Sch e (α, β)) :
      HasType Sch (.sumIter v e) (α, β)

public theorem HasType.unique {Sch : MatSchema M S} {e : SumMatlangExpr M S} {t₁ t₂ : MatType S}
    (h₁ : HasType Sch e t₁) (h₂ : HasType Sch e t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | mat _ => cases h₂; rfl
  | vec _ => cases h₂; rfl
  | trans _ ih =>
    cases h₂ with | trans h₂ =>
    have := ih h₂
    cases this; rfl
  | mul _ _ ih₁ ih₂ =>
    cases h₂ with | mul h₁' h₂' =>
    have eq₁ := ih₁ h₁'
    have eq₂ := ih₂ h₂'
    cases eq₁; cases eq₂; rfl
  | add _ _ ih₁ _ =>
    cases h₂ with | add h₁' _ => exact ih₁ h₁'
  | smul _ _ _ ih₂ =>
    cases h₂ with | smul _ h₂' => exact ih₂ h₂'
  | hadamard _ _ ih₁ _ =>
    cases h₂ with | hadamard h₁' _ => exact ih₁ h₁'
  | sumIter _ _ ih =>
    cases h₂ with | sumIter _ he' => exact ih he'

public theorem HasType.sizes_mem {Sch : MatSchema M S} {e : SumMatlangExpr M S} {t : MatType S}
    (h : HasType Sch e t) : t.1 ∈ Sch.sizes ∧ t.2 ∈ Sch.sizes := by
  induction h with
  | mat hA => exact Sch.type_mem _ hA
  | vec hv => exact ⟨hv, Sch.one_mem⟩
  | trans _ ih => exact ⟨ih.2, ih.1⟩
  | mul _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | add _ _ ih₁ _ => exact ih₁
  | smul _ _ _ ih₂ => exact ih₂
  | hadamard _ _ ih₁ _ => exact ih₁
  | sumIter _ _ ih => exact ih

/-- Free vector variables of a `sum-MATLANG` expression. -/
@[expose] public def freeVars : SumMatlangExpr M S → Finset (VecVar S)
  | .mat _ => ∅
  | .vec v => {v}
  | .trans e => e.freeVars
  | .mul e₁ e₂ => e₁.freeVars ∪ e₂.freeVars
  | .add e₁ e₂ => e₁.freeVars ∪ e₂.freeVars
  | .smul e₁ e₂ => e₁.freeVars ∪ e₂.freeVars
  | .hadamard e₁ e₂ => e₁.freeVars ∪ e₂.freeVars
  | .sumIter v e => e.freeVars.erase v

/-- Multiset (as a list) of matrix symbol occurrences in a `sum-MATLANG` expression. -/
@[expose] public def matOccs : SumMatlangExpr M S → List M
  | .mat A => [A]
  | .vec _ => []
  | .trans e => e.matOccs
  | .mul e₁ e₂ => e₁.matOccs ++ e₂.matOccs
  | .add e₁ e₂ => e₁.matOccs ++ e₂.matOccs
  | .smul e₁ e₂ => e₁.matOccs ++ e₂.matOccs
  | .hadamard e₁ e₂ => e₁.matOccs ++ e₂.matOccs
  | .sumIter _ e => e.matOccs

/-- A `sum-MATLANG` expression does not repeat matrix symbols. -/
@[expose] public def NoRepeatMat (e : SumMatlangExpr M S) : Prop :=
  e.matOccs.Nodup

/-- `conj-MATLANG`: the fragment of `sum-MATLANG` without matrix addition `+`. -/
@[expose] public def IsConj : SumMatlangExpr M S → Prop
  | .mat _ => True
  | .vec _ => True
  | .trans e => e.IsConj
  | .mul e₁ e₂ => e₁.IsConj ∧ e₂.IsConj
  | .add _ _ => False
  | .smul e₁ e₂ => e₁.IsConj ∧ e₂.IsConj
  | .hadamard e₁ e₂ => e₁.IsConj ∧ e₂.IsConj
  | .sumIter _ e => e.IsConj

/-- Fixed dimensions `fixDim(e) ⊆ {0, 1}` of a `conj-MATLANG` expression (`def:fix-dim`).
Represented as a pair of Booleans `(rowFixed, colFixed)`. -/
@[expose] public def fixDim : SumMatlangExpr M S → Bool × Bool
  | .mat _ => (true, true)
  | .vec _ => (false, true)
  | .trans e => let p := e.fixDim; (p.2, p.1)
  | .mul e₁ e₂ => (e₁.fixDim.1, e₂.fixDim.2)
  | .add e₁ e₂ => (e₁.fixDim.1 && e₂.fixDim.1, e₁.fixDim.2 && e₂.fixDim.2)
  | .smul _ e₂ => e₂.fixDim
  | .hadamard e₁ e₂ => (e₁.fixDim.1 || e₂.fixDim.1, e₁.fixDim.2 || e₂.fixDim.2)
  | .sumIter _ e => e.fixDim

/-- An expression has guarded dimensions if `fixDim(e) = {0, 1}` (`def:fix-dim`). -/
@[expose] public def HasGuardedDims (e : SumMatlangExpr M S) : Prop :=
  e.fixDim = (true, true)

/-- Vector valuation mapping each vector variable `v : (α, 1)` to a column vector (totalized as
`ℕ+ → K`, zero outside `1..α^I`). -/
public abbrev VecVal (K : Type*) (S : Type*) := VecVar S → ℕ+ → K

/-- The `k`-th canonical basis vector `b_k` (1-indexed, `k : ℕ+`): `1` at `k` and `0` elsewhere. -/
@[expose] public def canonVec {K : Type*} [Zero K] [One K] (k : ℕ+) : ℕ+ → K :=
  fun i => if i = k then 1 else 0

/-- Totalized dimension helper returning `I.dim α hα` if `α ∈ Sch.sizes` and `1` otherwise. -/
@[expose] public def dimOf {K : Type*} {Sch : MatSchema M S} (I : MatInstance K Sch)
    (α : SizeSym S) : ℕ+ :=
  if h : α ∈ Sch.sizes then I.dim α h else 1

public theorem dimOf_eq_dim {K : Type*} {Sch : MatSchema M S} (I : MatInstance K Sch)
    {α : SizeSym S} (hα : α ∈ Sch.sizes) : dimOf I α = I.dim α hα := by
  simp [dimOf, hα]

/-- Static type inference for `sum-MATLANG` expressions (matching `HasType` on well-typed
expressions). -/
@[expose] public def inferType (Sch : MatSchema M S) : SumMatlangExpr M S → Option (MatType S)
  | .mat A => if A ∈ Sch.mats then some (Sch.typeOf A) else none
  | .vec v => if v.size ∈ Sch.sizes then some (v.size, .one) else none
  | .trans e => (inferType Sch e).map fun t => (t.2, t.1)
  | .mul e₁ e₂ =>
    match inferType Sch e₁, inferType Sch e₂ with
    | some (α, β₁), some (β₂, γ) => if β₁ = β₂ then some (α, γ) else none
    | _, _ => none
  | .add e₁ e₂ =>
    match inferType Sch e₁, inferType Sch e₂ with
    | some t₁, some t₂ => if t₁ = t₂ then some t₁ else none
    | _, _ => none
  | .smul e₁ e₂ =>
    match inferType Sch e₁, inferType Sch e₂ with
    | some (.one, .one), some t₂ => some t₂
    | _, _ => none
  | .hadamard e₁ e₂ =>
    match inferType Sch e₁, inferType Sch e₂ with
    | some t₁, some t₂ => if t₁ = t₂ then some t₁ else none
    | _, _ => none
  | .sumIter v e =>
    if v.size ∈ Sch.sizes then inferType Sch e else none

public theorem inferType_eq_some_iff {Sch : MatSchema M S} {e : SumMatlangExpr M S}
    {t : MatType S} : inferType Sch e = some t ↔ HasType Sch e t := by
  constructor
  · induction e generalizing t with
    | mat A =>
      simp only [inferType]
      split_ifs with hA
      · intro h; injection h with ht; subst ht; exact .mat hA
      · intro h; cases h
    | vec v =>
      simp only [inferType]
      split_ifs with hv
      · intro h; injection h with ht; subst ht; exact .vec hv
      · intro h; cases h
    | trans e ih =>
      simp only [inferType]
      cases h : inferType Sch e with
      | none => simp
      | some t' =>
        simp only [Option.map_some, Option.some.injEq]
        intro ht
        rcases t' with ⟨α, β⟩
        subst ht
        exact .trans (ih h)
    | mul e₁ e₂ ih₁ ih₂ =>
      simp only [inferType]
      cases h₁ : inferType Sch e₁ with
      | none => simp
      | some t₁ =>
        cases h₂ : inferType Sch e₂ with
        | none => simp
        | some t₂ =>
          rcases t₁ with ⟨α, β₁⟩; rcases t₂ with ⟨β₂, γ⟩
          dsimp only
          split_ifs with hβ
          · intro ht; injection ht with ht; subst ht; subst hβ
            exact .mul (ih₁ h₁) (ih₂ h₂)
          · intro h; cases h
    | add e₁ e₂ ih₁ ih₂ =>
      simp only [inferType]
      cases h₁ : inferType Sch e₁ with
      | none => simp
      | some t₁ =>
        cases h₂ : inferType Sch e₂ with
        | none => simp
        | some t₂ =>
          dsimp only
          split_ifs with heq
          · intro ht; injection ht with ht; subst ht; subst heq
            exact .add (ih₁ h₁) (ih₂ h₂)
          · intro h; cases h
    | smul e₁ e₂ ih₁ ih₂ =>
      simp only [inferType]
      cases h₁ : inferType Sch e₁ with
      | none => simp
      | some t₁ =>
        rcases t₁ with ⟨α₁, β₁⟩
        cases α₁ with
        | one =>
          cases β₁ with
          | one =>
            cases h₂ : inferType Sch e₂ with
            | none => simp
            | some t₂ =>
              dsimp only
              intro ht; injection ht with ht; subst ht
              exact .smul (ih₁ h₁) (ih₂ h₂)
          | sym _ => intro h; cases h
        | sym _ => intro h; cases h
    | hadamard e₁ e₂ ih₁ ih₂ =>
      simp only [inferType]
      cases h₁ : inferType Sch e₁ with
      | none => simp
      | some t₁ =>
        cases h₂ : inferType Sch e₂ with
        | none => simp
        | some t₂ =>
          dsimp only
          split_ifs with heq
          · intro ht; injection ht with ht; subst ht; subst heq
            exact .hadamard (ih₁ h₁) (ih₂ h₂)
          · intro h; cases h
    | sumIter v e ih =>
      simp only [inferType]
      split_ifs with hv
      · intro h; exact .sumIter hv (ih h)
      · intro h; cases h
  · intro h
    induction h with
    | mat hA => simp [inferType, hA]
    | vec hv => simp [inferType, hv]
    | trans _ ih => simp [inferType, ih]
    | mul _ _ ih₁ ih₂ => simp [inferType, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp [inferType, ih₁, ih₂]
    | smul _ _ ih₁ ih₂ => simp [inferType, ih₁, ih₂]
    | hadamard _ _ ih₁ ih₂ => simp [inferType, ih₁, ih₂]
    | sumIter hv _ ih => simp [inferType, hv, ih]

/-- Entry-wise semantics `⟦e⟧(I, μ)_{i, j}` of a `sum-MATLANG` expression (1-indexed `i, j : ℕ+`,
returning `0` outside the matrix dimensions). -/
@[expose] public def evalEntry {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (μ : VecVal K S) : SumMatlangExpr M S → ℕ+ → ℕ+ → K
  | .mat A, i, j =>
    if hA : A ∈ Sch.mats then I.entry A hA i j else 0
  | .vec v, i, j =>
    if i ≤ dimOf I v.size ∧ j = 1 then μ v i else 0
  | .trans e, i, j => evalEntry I μ e j i
  | .mul e₁ e₂, i, j =>
    match inferType Sch e₁ with
    | some (_, β) =>
      ∑ k : Fin (dimOf I β),
        evalEntry I μ e₁ i (succPNat k.val) *
        evalEntry I μ e₂ (succPNat k.val) j
    | none => 0
  | .add e₁ e₂, i, j => evalEntry I μ e₁ i j + evalEntry I μ e₂ i j
  | .smul e₁ e₂, i, j => evalEntry I μ e₁ 1 1 * evalEntry I μ e₂ i j
  | .hadamard e₁ e₂, i, j => evalEntry I μ e₁ i j * evalEntry I μ e₂ i j
  | .sumIter v e, i, j =>
    ∑ k : Fin (dimOf I v.size),
      evalEntry I (Function.update μ v (canonVec (succPNat k.val))) e i j

/-- Matrix-valued semantics `⟦e⟧(I, μ)` of a well-typed `sum-MATLANG` expression as a Mathlib
`Matrix (Fin (I.dim α)) (Fin (I.dim β)) K`. -/
@[expose] public def evalMat {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (μ : VecVal K S) {e : SumMatlangExpr M S} {t : MatType S}
    (ht : HasType Sch e t) :
    Matrix (Fin (I.dim t.1 ht.sizes_mem.1)) (Fin (I.dim t.2 ht.sizes_mem.2)) K :=
  Matrix.of fun i j => evalEntry I μ e (succPNat i.val) (succPNat j.val)

public theorem evalEntry_eq_zero_of_out_of_bounds {K : Type*} [CommSemiring K]
    {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S) {e : SumMatlangExpr M S}
    {t : MatType S} (ht : HasType Sch e t) {i j : ℕ+}
    (hout : ¬ (i ≤ I.dim t.1 ht.sizes_mem.1 ∧ j ≤ I.dim t.2 ht.sizes_mem.2)) :
    evalEntry I μ e i j = 0 := by
  induction ht generalizing μ i j with
  | mat hA =>
    simp only [evalEntry, hA, ↓reduceDIte, MatInstance.entry]
    by_cases hi : i.val - 1 < (I.dim (Sch.typeOf _).1 (Sch.type_mem _ hA).1 : ℕ)
    · by_cases hj : j.val - 1 < (I.dim (Sch.typeOf _).2 (Sch.type_mem _ hA).2 : ℕ)
      · exfalso; apply hout
        have hi' : (i : ℕ) ≤ I.dim (Sch.typeOf _).1 (Sch.type_mem _ hA).1 := by
          have := i.pos; omega
        have hj' : (j : ℕ) ≤ I.dim (Sch.typeOf _).2 (Sch.type_mem _ hA).2 := by
          have := j.pos; omega
        exact ⟨hi', hj'⟩
      · simp [hi, hj]
    · simp [hi]
  | vec hv =>
    simp only [evalEntry, dimOf, hv, ↓reduceDIte]
    split_ifs with h
    · exfalso; apply hout
      refine ⟨h.1, ?_⟩
      change j ≤ I.sizeVal .one Sch.one_mem
      rw [h.2, I.sizeVal_one]
    · rfl
  | trans _ ih =>
    simp only [evalEntry]
    exact ih μ (fun h => hout ⟨h.2, h.1⟩)
  | mul h₁ h₂ ih₁ ih₂ =>
    simp only [evalEntry, inferType_eq_some_iff.mpr h₁]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : i ≤ I.dim _ h₁.sizes_mem.1
    · have hj : ¬ j ≤ I.dim _ h₂.sizes_mem.2 := fun hj => hout ⟨hi, hj⟩
      rw [ih₂ μ (fun h => hj h.2), mul_zero]
    · rw [ih₁ μ (fun h => hi h.1), zero_mul]
  | add _ _ ih₁ ih₂ =>
    simp only [evalEntry]
    rw [ih₁ μ hout, ih₂ μ hout, add_zero]
  | smul _ _ _ ih₂ =>
    simp only [evalEntry]
    rw [ih₂ μ hout, mul_zero]
  | hadamard _ _ ih₁ _ =>
    simp only [evalEntry]
    rw [ih₁ μ hout, zero_mul]
  | sumIter _ _ ih =>
    simp only [evalEntry]
    apply Finset.sum_eq_zero
    intro k _
    exact ih _ hout

public theorem evalEntry_congr_vecVal {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) {μ₁ μ₂ : VecVal K S} {e : SumMatlangExpr M S}
    (h : ∀ v ∈ e.freeVars, ∀ i : ℕ+, μ₁ v i = μ₂ v i) (i j : ℕ+) :
    evalEntry I μ₁ e i j = evalEntry I μ₂ e i j := by
  induction e generalizing μ₁ μ₂ i j with
  | mat _ => rfl
  | vec v =>
    simp only [evalEntry]
    split_ifs with hcond
    · exact h v (Finset.mem_singleton_self v) i
    · rfl
  | trans e ih => exact ih h j i
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalEntry]
    cases inferType Sch e₁ with
    | none => rfl
    | some t =>
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih₁ (fun v hv => h v (Finset.mem_union_left _ hv)) i (succPNat k.val),
          ih₂ (fun v hv => h v (Finset.mem_union_right _ hv)) (succPNat k.val) j]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalEntry]
    rw [ih₁ (fun v hv => h v (Finset.mem_union_left _ hv)),
        ih₂ (fun v hv => h v (Finset.mem_union_right _ hv))]
  | smul e₁ e₂ ih₁ ih₂ =>
    simp only [evalEntry]
    rw [ih₁ (fun v hv => h v (Finset.mem_union_left _ hv)),
        ih₂ (fun v hv => h v (Finset.mem_union_right _ hv))]
  | hadamard e₁ e₂ ih₁ ih₂ =>
    simp only [evalEntry]
    rw [ih₁ (fun v hv => h v (Finset.mem_union_left _ hv)),
        ih₂ (fun v hv => h v (Finset.mem_union_right _ hv))]
  | sumIter v e ih =>
    simp only [evalEntry]
    refine Finset.sum_congr rfl fun k _ => ?_
    apply ih
    intro w hw l
    by_cases hwv : w = v
    · subst hwv; simp
    · simp only [Function.update_of_ne hwv]
      exact h w (Finset.mem_erase.mpr ⟨hwv, hw⟩) l

/-- Empty (all-zero) vector valuation for evaluating closed `sum-MATLANG` expressions. -/
@[expose] public def emptyVecVal (K : Type*) [Zero K] (S : Type*) : VecVal K S :=
  fun _ _ => 0

public theorem evalMat_mul {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (μ : VecVal K S) {e₁ e₂ : SumMatlangExpr M S} {α β γ : SizeSym S}
    (h₁ : HasType Sch e₁ (α, β)) (h₂ : HasType Sch e₂ (β, γ)) :
    evalMat I μ (HasType.mul h₁ h₂) = evalMat I μ h₁ * evalMat I μ h₂ := by
  ext i j
  simp only [evalMat, Matrix.of_apply, Matrix.mul_apply, evalEntry,
    inferType_eq_some_iff.mpr h₁]
  exact sum_fin_congr (congrArg PNat.val (dimOf_eq_dim I h₁.sizes_mem.2))
    (fun k => evalEntry I μ e₁ (succPNat i.val) (succPNat k) *
              evalEntry I μ e₂ (succPNat k) (succPNat j.val))

public theorem evalMat_trans {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (μ : VecVal K S) {e : SumMatlangExpr M S} {α β : SizeSym S}
    (h : HasType Sch e (α, β)) :
    evalMat I μ (HasType.trans h) = (evalMat I μ h).transpose := by
  ext i j; rfl

public theorem evalMat_add {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (μ : VecVal K S) {e₁ e₂ : SumMatlangExpr M S} {α β : SizeSym S}
    (h₁ : HasType Sch e₁ (α, β)) (h₂ : HasType Sch e₂ (α, β)) :
    evalMat I μ (HasType.add h₁ h₂) = evalMat I μ h₁ + evalMat I μ h₂ := by
  ext i j; rfl

end SumMatlangExpr

/-- A `sum-MATLANG` query `H := e` over matrix schema `Sch`. -/
public structure SumMatlangQuery (M S : Type*) [DecidableEq M] [DecidableEq S]
    (Sch : MatSchema M S) where
  /-- Output matrix symbol `H`. -/
  head : M
  /-- `H` is fresh (does not occur in `Sch`). -/
  head_not_mem : head ∉ Sch.mats
  /-- Type of `H` and `e`. -/
  outType : MatType S
  /-- Body expression `e`. -/
  body : SumMatlangExpr M S
  /-- `e` is well-typed with type `outType`. -/
  wellTyped : body.HasType Sch outType
  /-- `e` has no free vector variables. -/
  closed : body.freeVars = ∅

namespace SumMatlangQuery

variable {M S : Type*} [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}

/-- Extended schema `Sch(Q) = Sch ∪ {H}` of a `sum-MATLANG` query. -/
@[expose] public def extSchema (Q : SumMatlangQuery M S Sch) : MatSchema M S :=
  Sch.extend Q.head Q.outType Q.wellTyped.sizes_mem.1 Q.wellTyped.sizes_mem.2

/-- Evaluate a `sum-MATLANG` query `Q` on a matrix instance `I`, returning an instance over
`Q.extSchema`. -/
@[expose] public def eval {K : Type*} [CommSemiring K] (Q : SumMatlangQuery M S Sch)
    (I : MatInstance K Sch) : MatInstance K Q.extSchema :=
  I.extend Q.head Q.head_not_mem Q.outType Q.wellTyped.sizes_mem.1 Q.wellTyped.sizes_mem.2
    (Q.body.evalMat I (SumMatlangExpr.emptyVecVal K S) Q.wellTyped)

/-- Sparse answer set `Answer(Q, I)` of nonzero output entries `(i, j, k)`. -/
@[expose] public def answerSet {K : Type*} [CommSemiring K] (Q : SumMatlangQuery M S Sch)
    (I : MatInstance K Sch) : Set (ℕ+ × ℕ+ × K) :=
  { p | p.1 ≤ I.dim Q.outType.1 Q.wellTyped.sizes_mem.1 ∧
        p.2.1 ≤ I.dim Q.outType.2 Q.wellTyped.sizes_mem.2 ∧
        p.2.2 = Q.body.evalEntry I (SumMatlangExpr.emptyVecVal K S) p.1 p.2.1 ∧
        p.2.2 ≠ 0 }

/-- `Q` is a `conj-MATLANG` query. -/
@[expose] public def IsConj (Q : SumMatlangQuery M S Sch) : Prop :=
  Q.body.IsConj

/-- `Q` does not repeat matrix symbols. -/
@[expose] public def NoRepeatMat (Q : SumMatlangQuery M S Sch) : Prop :=
  Q.body.NoRepeatMat

/-- `Q` has guarded dimensions (`fixDim(e) = {0, 1}`). -/
@[expose] public def HasGuardedDims (Q : SumMatlangQuery M S Sch) : Prop :=
  Q.body.HasGuardedDims

end SumMatlangQuery

/-- Syntax of `MATLANG` expressions (with explicit `ones` and `iden` primitives). -/
public inductive MatlangExpr (M S : Type*) where
  | mat (A : M) : MatlangExpr M S
  | ones (α : SizeSym S) : MatlangExpr M S
  | iden (α : SizeSym S) : MatlangExpr M S
  | trans (e : MatlangExpr M S) : MatlangExpr M S
  | mul (e₁ e₂ : MatlangExpr M S) : MatlangExpr M S
  | add (e₁ e₂ : MatlangExpr M S) : MatlangExpr M S
  | smul (e₁ e₂ : MatlangExpr M S) : MatlangExpr M S
  | hadamard (e₁ e₂ : MatlangExpr M S) : MatlangExpr M S
  deriving DecidableEq, Repr

namespace MatlangExpr

/-- Translation of `MATLANG` expressions into `sum-MATLANG` (`1^α ↦ Σ v. v`,
`I^α ↦ Σ v. v · v^T`). -/
@[expose] public def toSumMatlang {M S : Type*} : MatlangExpr M S → SumMatlangExpr M S
  | .mat A => .mat A
  | .ones α => .sumIter ⟨0, α⟩ (.vec ⟨0, α⟩)
  | .iden α => .sumIter ⟨0, α⟩ (.mul (.vec ⟨0, α⟩) (.trans (.vec ⟨0, α⟩)))
  | .trans e => .trans e.toSumMatlang
  | .mul e₁ e₂ => .mul e₁.toSumMatlang e₂.toSumMatlang
  | .add e₁ e₂ => .add e₁.toSumMatlang e₂.toSumMatlang
  | .smul e₁ e₂ => .smul e₁.toSumMatlang e₂.toSumMatlang
  | .hadamard e₁ e₂ => .hadamard e₁.toSumMatlang e₂.toSumMatlang

public theorem toSumMatlang_closed {M S : Type*} [DecidableEq S] (e : MatlangExpr M S) :
    e.toSumMatlang.freeVars = ∅ := by
  induction e with
  | mat _ => rfl
  | ones α => simp [toSumMatlang, SumMatlangExpr.freeVars]
  | iden α => simp [toSumMatlang, SumMatlangExpr.freeVars]
  | trans _ ih => exact ih
  | mul _ _ ih₁ ih₂ => simp [toSumMatlang, SumMatlangExpr.freeVars, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp [toSumMatlang, SumMatlangExpr.freeVars, ih₁, ih₂]
  | smul _ _ ih₁ ih₂ => simp [toSumMatlang, SumMatlangExpr.freeVars, ih₁, ih₂]
  | hadamard _ _ ih₁ ih₂ => simp [toSumMatlang, SumMatlangExpr.freeVars, ih₁, ih₂]

variable {M S : Type*} [DecidableEq M] [DecidableEq S]

/-- Typing judgment `Sch ⊢ e : (α, β)` for `MATLANG` expressions. -/
public inductive HasType (Sch : MatSchema M S) : MatlangExpr M S → MatType S → Prop where
  | mat {A : M} (hA : A ∈ Sch.mats) : HasType Sch (.mat A) (Sch.typeOf A)
  | ones {α : SizeSym S} (hα : α ∈ Sch.sizes) : HasType Sch (.ones α) (α, .one)
  | iden {α : SizeSym S} (hα : α ∈ Sch.sizes) : HasType Sch (.iden α) (α, α)
  | trans {e α β} (he : HasType Sch e (α, β)) : HasType Sch (.trans e) (β, α)
  | mul {e₁ e₂ α β γ} (h₁ : HasType Sch e₁ (α, β)) (h₂ : HasType Sch e₂ (β, γ)) :
      HasType Sch (.mul e₁ e₂) (α, γ)
  | add {e₁ e₂ α β} (h₁ : HasType Sch e₁ (α, β)) (h₂ : HasType Sch e₂ (α, β)) :
      HasType Sch (.add e₁ e₂) (α, β)
  | smul {e₁ e₂ α β} (h₁ : HasType Sch e₁ (.one, .one)) (h₂ : HasType Sch e₂ (α, β)) :
      HasType Sch (.smul e₁ e₂) (α, β)
  | hadamard {e₁ e₂ α β} (h₁ : HasType Sch e₁ (α, β)) (h₂ : HasType Sch e₂ (α, β)) :
      HasType Sch (.hadamard e₁ e₂) (α, β)

public theorem HasType.unique {Sch : MatSchema M S} {e : MatlangExpr M S} {t₁ t₂ : MatType S}
    (h₁ : HasType Sch e t₁) (h₂ : HasType Sch e t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | mat _ => cases h₂; rfl
  | ones _ => cases h₂; rfl
  | iden _ => cases h₂; rfl
  | trans _ ih =>
    cases h₂ with | trans h₂ =>
    have := ih h₂; cases this; rfl
  | mul _ _ ih₁ ih₂ =>
    cases h₂ with | mul h₁' h₂' =>
    have eq₁ := ih₁ h₁'; have eq₂ := ih₂ h₂'; cases eq₁; cases eq₂; rfl
  | add _ _ ih₁ _ =>
    cases h₂ with | add h₁' _ => exact ih₁ h₁'
  | smul _ _ _ ih₂ =>
    cases h₂ with | smul _ h₂' => exact ih₂ h₂'
  | hadamard _ _ ih₁ _ =>
    cases h₂ with | hadamard h₁' _ => exact ih₁ h₁'

public theorem HasType.sizes_mem {Sch : MatSchema M S} {e : MatlangExpr M S} {t : MatType S}
    (h : HasType Sch e t) : t.1 ∈ Sch.sizes ∧ t.2 ∈ Sch.sizes := by
  induction h with
  | mat hA => exact Sch.type_mem _ hA
  | ones hα => exact ⟨hα, Sch.one_mem⟩
  | iden hα => exact ⟨hα, hα⟩
  | trans _ ih => exact ⟨ih.2, ih.1⟩
  | mul _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | add _ _ ih₁ _ => exact ih₁
  | smul _ _ _ ih₂ => exact ih₂
  | hadamard _ _ ih₁ _ => exact ih₁

public theorem toSumMatlang_hasType {Sch : MatSchema M S} {e : MatlangExpr M S} {t : MatType S}
    (h : HasType Sch e t) : e.toSumMatlang.HasType Sch t := by
  induction h with
  | mat hA => exact .mat hA
  | ones hα => exact .sumIter hα (.vec hα)
  | iden hα => exact .sumIter hα (.mul (.vec hα) (.trans (.vec hα)))
  | trans _ ih => exact .trans ih
  | mul _ _ ih₁ ih₂ => exact .mul ih₁ ih₂
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | smul _ _ ih₁ ih₂ => exact .smul ih₁ ih₂
  | hadamard _ _ ih₁ ih₂ => exact .hadamard ih₁ ih₂

/-- Entry-wise semantics `⟦e⟧(I)_{i, j}` of a `MATLANG` expression. -/
@[expose] public def evalEntry {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (e : MatlangExpr M S) (i j : ℕ+) : K :=
  e.toSumMatlang.evalEntry I (SumMatlangExpr.emptyVecVal K S) i j

public theorem evalEntry_mat {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) {A : M} (hA : A ∈ Sch.mats) (i j : ℕ+) :
    evalEntry I (.mat A) i j = I.entry A hA i j := by
  simp [evalEntry, toSumMatlang, SumMatlangExpr.evalEntry, hA]

public theorem evalEntry_ones {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) {α : SizeSym S} (hα : α ∈ Sch.sizes) (i j : ℕ+) :
    evalEntry I (.ones α) i j = if i ≤ I.dim α hα ∧ j = 1 then 1 else 0 := by
  simp only [evalEntry, toSumMatlang, SumMatlangExpr.evalEntry, Function.update_self,
    SumMatlangExpr.canonVec]
  have hdim : SumMatlangExpr.dimOf I α = I.dim α hα := SumMatlangExpr.dimOf_eq_dim I hα
  rw [sum_fin_congr (congrArg PNat.val hdim)
    (fun k => if i ≤ SumMatlangExpr.dimOf I α ∧ j = 1 then
      if i = succPNat k then (1 : K) else 0 else 0)]
  simp only [hdim]
  by_cases hcond : i ≤ I.dim α hα ∧ j = 1
  · simp only [hcond]
    have hi : i.val - 1 < (I.dim α hα : ℕ) := by
      have h1 := i.pos; have h2 : (i : ℕ) ≤ I.dim α hα := hcond.1; omega
    rw [Finset.sum_eq_single ⟨i.val - 1, hi⟩]
    · simp [succPNat_pred]
    · intro b _ hne
      have hneq : i ≠ succPNat b.val := by
        intro heq; apply hne; ext; dsimp
        have := congrArg PNat.val heq
        simp only [succPNat_val] at this
        have := i.pos; omega
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hcond]

public theorem evalEntry_iden {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) {α : SizeSym S} (hα : α ∈ Sch.sizes) (i j : ℕ+) :
    evalEntry I (.iden α) i j = if i ≤ I.dim α hα ∧ i = j then 1 else 0 := by
  simp only [evalEntry, toSumMatlang, SumMatlangExpr.evalEntry, SumMatlangExpr.inferType, hα,
    ↓reduceIte, Function.update_self, SumMatlangExpr.canonVec]
  have hdim : SumMatlangExpr.dimOf I α = I.dim α hα := SumMatlangExpr.dimOf_eq_dim I hα
  have hdim1 : (SumMatlangExpr.dimOf I .one : ℕ) = 1 := by
    simp [SumMatlangExpr.dimOf, Sch.one_mem, MatInstance.dim, I.sizeVal_one]
  rw [sum_fin_congr (congrArg PNat.val hdim)
    (fun k => ∑ x : Fin (SumMatlangExpr.dimOf I .one),
      (if i ≤ SumMatlangExpr.dimOf I α ∧ succPNat x.val = 1 then
        if i = succPNat k then (1 : K) else 0 else 0) *
      (if j ≤ SumMatlangExpr.dimOf I α ∧ succPNat x.val = 1 then
        if j = succPNat k then (1 : K) else 0 else 0))]
  simp only [hdim]
  have hinner : ∀ k : Fin (I.dim α hα),
      (∑ x : Fin (SumMatlangExpr.dimOf I .one),
        (if i ≤ I.dim α hα ∧ succPNat x.val = 1 then
          if i = succPNat k.val then (1 : K) else 0 else 0) *
        (if j ≤ I.dim α hα ∧ succPNat x.val = 1 then
          if j = succPNat k.val then (1 : K) else 0 else 0)) =
      (if i ≤ I.dim α hα then if i = succPNat k.val then (1 : K) else 0 else 0) *
      (if j ≤ I.dim α hα then if j = succPNat k.val then (1 : K) else 0 else 0) := by
    intro k
    rw [sum_fin_congr hdim1 (fun x =>
      (if i ≤ I.dim α hα ∧ succPNat x = 1 then
        if i = succPNat k.val then (1 : K) else 0 else 0) *
      (if j ≤ I.dim α hα ∧ succPNat x = 1 then
        if j = succPNat k.val then (1 : K) else 0 else 0)), Fin.sum_univ_one]
    simp
  simp only [hinner]
  by_cases hcond : i ≤ I.dim α hα ∧ i = j
  · rcases hcond with ⟨hi, rfl⟩
    simp only [hi, true_and, ↓reduceIte]
    have hi' : i.val - 1 < (I.dim α hα : ℕ) := by
      have h1 := i.pos; have h2 : (i : ℕ) ≤ I.dim α hα := hi; omega
    rw [Finset.sum_eq_single ⟨i.val - 1, hi'⟩]
    · simp [succPNat_pred]
    · intro b _ hne
      have hneq : i ≠ succPNat b.val := by
        intro heq; apply hne; ext; dsimp
        have := congrArg PNat.val heq
        simp only [succPNat_val] at this
        have := i.pos; omega
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hcond, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i = succPNat k.val
    · by_cases hjk : j = succPNat k.val
      · exfalso; apply hcond
        refine ⟨?_, hik.trans hjk.symm⟩
        rw [hik]; exact k.isLt
      · simp [hjk]
    · simp [hik]

public theorem evalEntry_trans {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (e : MatlangExpr M S) (i j : ℕ+) :
    evalEntry I (.trans e) i j = evalEntry I e j i := rfl

public theorem evalEntry_add {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (e₁ e₂ : MatlangExpr M S) (i j : ℕ+) :
    evalEntry I (.add e₁ e₂) i j = evalEntry I e₁ i j + evalEntry I e₂ i j := rfl

public theorem evalEntry_smul {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (e₁ e₂ : MatlangExpr M S) (i j : ℕ+) :
    evalEntry I (.smul e₁ e₂) i j = evalEntry I e₁ 1 1 * evalEntry I e₂ i j := rfl

public theorem evalEntry_hadamard {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (e₁ e₂ : MatlangExpr M S) (i j : ℕ+) :
    evalEntry I (.hadamard e₁ e₂) i j = evalEntry I e₁ i j * evalEntry I e₂ i j := rfl

public theorem evalEntry_mul {K : Type*} [CommSemiring K] {Sch : MatSchema M S}
    (I : MatInstance K Sch) {e₁ e₂ : MatlangExpr M S} {α β γ : SizeSym S}
    (h₁ : HasType Sch e₁ (α, β)) (_h₂ : HasType Sch e₂ (β, γ)) (i j : ℕ+) :
    evalEntry I (.mul e₁ e₂) i j =
      ∑ k : Fin (I.dim β h₁.sizes_mem.2),
        evalEntry I e₁ i (succPNat k.val) *
        evalEntry I e₂ (succPNat k.val) j := by
  simp only [evalEntry, toSumMatlang, SumMatlangExpr.evalEntry,
    SumMatlangExpr.inferType_eq_some_iff.mpr (toSumMatlang_hasType h₁)]
  exact sum_fin_congr (congrArg PNat.val (SumMatlangExpr.dimOf_eq_dim I h₁.sizes_mem.2))
    (fun k => evalEntry I e₁ i (succPNat k) * evalEntry I e₂ (succPNat k) j)

public theorem evalEntry_eq_zero_of_out_of_bounds {K : Type*} [CommSemiring K]
    {Sch : MatSchema M S} (I : MatInstance K Sch) {e : MatlangExpr M S} {t : MatType S}
    (ht : HasType Sch e t) {i j : ℕ+}
    (hout : ¬ (i ≤ I.dim t.1 ht.sizes_mem.1 ∧ j ≤ I.dim t.2 ht.sizes_mem.2)) :
    evalEntry I e i j = 0 :=
  SumMatlangExpr.evalEntry_eq_zero_of_out_of_bounds I _ (toSumMatlang_hasType ht) hout

/-- Semantic equivalence of two `MATLANG` expressions over schema `Sch` and semiring `K`. -/
@[expose] public def Equiv (K : Type*) [CommSemiring K] (Sch : MatSchema M S)
    (e₁ e₂ : MatlangExpr M S) : Prop :=
  ∀ (I : MatInstance K Sch) (i j : ℕ+), evalEntry I e₁ i j = evalEntry I e₂ i j

/-- `fc-MATLANG` expressions (Section 4): no addition, and in `e₁ · e₂` at least one factor has a
vector type. -/
public inductive IsFc (Sch : MatSchema M S) : MatlangExpr M S → Prop where
  | mat {A : M} (hA : A ∈ Sch.mats) : IsFc Sch (.mat A)
  | ones {α : SizeSym S} (hα : α ∈ Sch.sizes) : IsFc Sch (.ones α)
  | iden {α : SizeSym S} (hα : α ∈ Sch.sizes) : IsFc Sch (.iden α)
  | trans {e} (he : IsFc Sch e) : IsFc Sch (.trans e)
  | smul {e₁ e₂} (h₁ : IsFc Sch e₁) (h₂ : IsFc Sch e₂) : IsFc Sch (.smul e₁ e₂)
  | hadamard {e₁ e₂} (h₁ : IsFc Sch e₁) (h₂ : IsFc Sch e₂) : IsFc Sch (.hadamard e₁ e₂)
  | mul_left_vec {e₁ e₂ t₁} (h₁ : IsFc Sch e₁) (h₂ : IsFc Sch e₂)
      (ht₁ : HasType Sch e₁ t₁) (hv₁ : t₁.IsVector) : IsFc Sch (.mul e₁ e₂)
  | mul_right_vec {e₁ e₂ t₂} (h₁ : IsFc Sch e₁) (h₂ : IsFc Sch e₂)
      (ht₂ : HasType Sch e₂ t₂) (hv₂ : t₂.IsVector) : IsFc Sch (.mul e₁ e₂)

/-- Simplified `fc-MATLANG` expressions (Appendix A.3): multiplication is restricted to
`e · 1^α` and `e · (1^α)^T`. -/
public inductive IsSimpFc (Sch : MatSchema M S) : MatlangExpr M S → Prop where
  | mat {A : M} (hA : A ∈ Sch.mats) : IsSimpFc Sch (.mat A)
  | ones {α : SizeSym S} (hα : α ∈ Sch.sizes) : IsSimpFc Sch (.ones α)
  | iden {α : SizeSym S} (hα : α ∈ Sch.sizes) : IsSimpFc Sch (.iden α)
  | trans {e} (he : IsSimpFc Sch e) : IsSimpFc Sch (.trans e)
  | smul {e₁ e₂} (h₁ : IsSimpFc Sch e₁) (h₂ : IsSimpFc Sch e₂) : IsSimpFc Sch (.smul e₁ e₂)
  | hadamard {e₁ e₂} (h₁ : IsSimpFc Sch e₁) (h₂ : IsSimpFc Sch e₂) : IsSimpFc Sch (.hadamard e₁ e₂)
  | mul_ones {e α} (he : IsSimpFc Sch e) (hα : α ∈ Sch.sizes) :
      IsSimpFc Sch (.mul e (.ones α))
  | mul_ones_trans {e α} (he : IsSimpFc Sch e) (hα : α ∈ Sch.sizes) :
      IsSimpFc Sch (.mul e (.trans (.ones α)))

/-- `simple-MATLANG` expressions (Section 5): multiplication is restricted to `e · 1^α`. -/
public inductive IsSimple (Sch : MatSchema M S) : MatlangExpr M S → Prop where
  | mat {A : M} (hA : A ∈ Sch.mats) : IsSimple Sch (.mat A)
  | ones {α : SizeSym S} (hα : α ∈ Sch.sizes) : IsSimple Sch (.ones α)
  | iden {α : SizeSym S} (hα : α ∈ Sch.sizes) : IsSimple Sch (.iden α)
  | trans {e} (he : IsSimple Sch e) : IsSimple Sch (.trans e)
  | smul {e₁ e₂} (h₁ : IsSimple Sch e₁) (h₂ : IsSimple Sch e₂) : IsSimple Sch (.smul e₁ e₂)
  | hadamard {e₁ e₂} (h₁ : IsSimple Sch e₁) (h₂ : IsSimple Sch e₂) : IsSimple Sch (.hadamard e₁ e₂)
  | mul_ones {e α} (he : IsSimple Sch e) (hα : α ∈ Sch.sizes) :
      IsSimple Sch (.mul e (.ones α))

/-- Scalar-multiplication-free `simple-MATLANG` expressions. -/
public inductive IsScalarFreeSimple (Sch : MatSchema M S) : MatlangExpr M S → Prop where
  | mat {A : M} (hA : A ∈ Sch.mats) : IsScalarFreeSimple Sch (.mat A)
  | ones {α : SizeSym S} (hα : α ∈ Sch.sizes) : IsScalarFreeSimple Sch (.ones α)
  | iden {α : SizeSym S} (hα : α ∈ Sch.sizes) : IsScalarFreeSimple Sch (.iden α)
  | trans {e} (he : IsScalarFreeSimple Sch e) : IsScalarFreeSimple Sch (.trans e)
  | hadamard {e₁ e₂} (h₁ : IsScalarFreeSimple Sch e₁) (h₂ : IsScalarFreeSimple Sch e₂) :
      IsScalarFreeSimple Sch (.hadamard e₁ e₂)
  | mul_ones {e α} (he : IsScalarFreeSimple Sch e) (hα : α ∈ Sch.sizes) :
      IsScalarFreeSimple Sch (.mul e (.ones α))

/-- `qh-MATLANG` expressions (Section 5): two-layered fragment built on top of `simple-MATLANG`. -/
public inductive IsQh (Sch : MatSchema M S) : MatlangExpr M S → Prop where
  | simple {e} (he : IsSimple Sch e) : IsQh Sch e
  | colExpand {e₁ e₂ α} (h₁ : IsSimple Sch e₁) (h₂ : IsSimple Sch e₂) (hα : α ∈ Sch.sizes) :
      IsQh Sch (.hadamard e₁ (.mul e₂ (.trans (.ones α))))
  | rowExpand {e₁ e₂ α} (h₁ : IsSimple Sch e₁) (h₂ : IsSimple Sch e₂) (hα : α ∈ Sch.sizes) :
      IsQh Sch (.hadamard (.mul (.ones α) e₁) e₂)
  | bothExpand {e₁ e₂ α β} (h₁ : IsSimple Sch e₁) (h₂ : IsSimple Sch e₂)
      (hα : α ∈ Sch.sizes) (hβ : β ∈ Sch.sizes) :
      IsQh Sch (.hadamard (.mul (.ones α) e₁) (.mul e₂ (.trans (.ones β))))

public theorem IsScalarFreeSimple.toSimple {Sch : MatSchema M S} {e : MatlangExpr M S}
    (h : IsScalarFreeSimple Sch e) : IsSimple Sch e := by
  induction h with
  | mat hA => exact .mat hA
  | ones hα => exact .ones hα
  | iden hα => exact .iden hα
  | trans _ ih => exact .trans ih
  | hadamard _ _ ih₁ ih₂ => exact .hadamard ih₁ ih₂
  | mul_ones _ hα ih => exact .mul_ones ih hα

public theorem IsSimple.toSimpFc {Sch : MatSchema M S} {e : MatlangExpr M S}
    (h : IsSimple Sch e) : IsSimpFc Sch e := by
  induction h with
  | mat hA => exact .mat hA
  | ones hα => exact .ones hα
  | iden hα => exact .iden hα
  | trans _ ih => exact .trans ih
  | smul _ _ ih₁ ih₂ => exact .smul ih₁ ih₂
  | hadamard _ _ ih₁ ih₂ => exact .hadamard ih₁ ih₂
  | mul_ones _ hα ih => exact .mul_ones ih hα

public theorem IsSimpFc.toFc {Sch : MatSchema M S} {e : MatlangExpr M S}
    (h : IsSimpFc Sch e) : IsFc Sch e := by
  induction h with
  | mat hA => exact .mat hA
  | ones hα => exact .ones hα
  | iden hα => exact .iden hα
  | trans _ ih => exact .trans ih
  | smul _ _ ih₁ ih₂ => exact .smul ih₁ ih₂
  | hadamard _ _ ih₁ ih₂ => exact .hadamard ih₁ ih₂
  | mul_ones _ hα ih => exact .mul_right_vec ih (.ones hα) (.ones hα) (Or.inr rfl)
  | mul_ones_trans _ hα ih =>
    exact .mul_right_vec ih (.trans (.ones hα)) (.trans (.ones hα)) (Or.inl rfl)

public theorem IsQh.toFc {Sch : MatSchema M S} {e : MatlangExpr M S} (h : IsQh Sch e) :
    IsFc Sch e := by
  cases h with
  | simple he => exact he.toSimpFc.toFc
  | colExpand h₁ h₂ hα =>
    exact .hadamard h₁.toSimpFc.toFc
      (.mul_right_vec h₂.toSimpFc.toFc (.trans (.ones hα)) (.trans (.ones hα)) (Or.inl rfl))
  | rowExpand h₁ h₂ hα =>
    exact .hadamard
      (.mul_left_vec (.ones hα) h₁.toSimpFc.toFc (.ones hα) (Or.inr rfl)) h₂.toSimpFc.toFc
  | bothExpand h₁ h₂ hα hβ =>
    exact .hadamard
      (.mul_left_vec (.ones hα) h₁.toSimpFc.toFc (.ones hα) (Or.inr rfl))
      (.mul_right_vec h₂.toSimpFc.toFc (.trans (.ones hβ)) (.trans (.ones hβ)) (Or.inl rfl))

public theorem toSumMatlang_isConj_of_isFc {Sch : MatSchema M S} {e : MatlangExpr M S}
    (h : IsFc Sch e) : e.toSumMatlang.IsConj := by
  induction h with
  | mat _ => trivial
  | ones _ => trivial
  | iden _ => exact ⟨trivial, trivial⟩
  | trans _ ih => exact ih
  | smul _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | hadamard _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul_left_vec _ _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mul_right_vec _ _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- **Definition (`def:diagonal-expressions`)**: A well-typed expression `e : (α, α)` is a
*diagonal expression* (over `K` and `Sch`) if `α ≠ 1` and `⟦e⟧(I)_{i, j} = 0` for all `i ≠ j`
and all matrix instances `I` over `Sch`. -/
@[expose] public def IsDiagonal (K : Type*) [CommSemiring K] (Sch : MatSchema M S)
    (e : MatlangExpr M S) : Prop :=
  ∃ α : SizeSym S, α ≠ .one ∧ HasType Sch e (α, α) ∧
    ∀ (I : MatInstance K Sch) (i j : ℕ+), i ≠ j → evalEntry I e i j = 0

end MatlangExpr

/-! ## Public Semantic API Lemmas -/

section MatlangAPI

variable {K M S : Type*}

public theorem MatType.IsScalar_eq (t : MatType S) : t.IsScalar = (t = (.one, .one)) := rfl

public theorem MatSchema.extend_eq [DecidableEq M] [DecidableEq S] (Sch : MatSchema M S)
    (H : M) (t : MatType S) (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes) :
    (Sch.extend H t ht₁ ht₂).mats = insert H Sch.mats ∧
      (Sch.extend H t ht₁ ht₂).sizes = Sch.sizes ∧
      (∀ A, (Sch.extend H t ht₁ ht₂).typeOf A = if A = H then t else Sch.typeOf A) :=
  ⟨rfl, rfl, fun _ => rfl⟩

public theorem MatSchema.extend_mats [DecidableEq M] [DecidableEq S] (Sch : MatSchema M S)
    (H : M) (t : MatType S) (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes) :
    (Sch.extend H t ht₁ ht₂).mats = insert H Sch.mats := rfl

public theorem MatSchema.extend_sizes [DecidableEq M] [DecidableEq S] (Sch : MatSchema M S)
    (H : M) (t : MatType S) (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes) :
    (Sch.extend H t ht₁ ht₂).sizes = Sch.sizes := rfl

public theorem MatSchema.extend_typeOf [DecidableEq M] [DecidableEq S] (Sch : MatSchema M S)
    (H : M) (t : MatType S) (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes) (A : M) :
    (Sch.extend H t ht₁ ht₂).typeOf A = if A = H then t else Sch.typeOf A := rfl

public theorem MatInstance.dim_eq [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (α : SizeSym S) (hα : α ∈ Sch.sizes) :
    I.dim α hα = I.sizeVal α hα := rfl

public theorem MatInstance.entry_eq [Zero K] [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (A : M) (hA : A ∈ Sch.mats) (i j : ℕ+) :
    I.entry A hA i j =
      if hi : i.val - 1 < (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1 : ℕ) then
        if hj : j.val - 1 < (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2 : ℕ) then
          I.matVal A hA ⟨i.val - 1, hi⟩ ⟨j.val - 1, hj⟩
        else 0
      else 0 := rfl

public theorem MatInstance.matSize_eq [Zero K] [DecidableEq M] [DecidableEq S]
    {Sch : MatSchema M S} (I : MatInstance K Sch) (A : M) (hA : A ∈ Sch.mats) :
    I.matSize A hA = by
      classical
      exact (Finset.univ.filter fun p :
          Fin (I.dim (Sch.typeOf A).1 (Sch.type_mem A hA).1) ×
          Fin (I.dim (Sch.typeOf A).2 (Sch.type_mem A hA).2) =>
        I.matVal A hA p.1 p.2 ≠ 0).card := rfl

public theorem MatInstance.size_eq [Zero K] [DecidableEq M] [DecidableEq S]
    {Sch : MatSchema M S} (I : MatInstance K Sch) :
    I.size = (Sch.mats.attach.sum fun A => I.matSize A.1 A.2) + Sch.sizes.card := rfl

public theorem MatInstance.extend_sizeVal [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (H : M) (hH : H ∉ Sch.mats) (t : MatType S)
    (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes)
    (matH : Matrix (Fin (I.dim t.1 ht₁)) (Fin (I.dim t.2 ht₂)) K)
    (α : SizeSym S) (hα : α ∈ (Sch.extend H t ht₁ ht₂).sizes) :
    (I.extend H hH t ht₁ ht₂ matH).sizeVal α hα = I.sizeVal α hα := rfl

public theorem MatInstance.extend_dim [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (H : M) (hH : H ∉ Sch.mats) (t : MatType S)
    (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes)
    (matH : Matrix (Fin (I.dim t.1 ht₁)) (Fin (I.dim t.2 ht₂)) K)
    (α : SizeSym S) (hα : α ∈ (Sch.extend H t ht₁ ht₂).sizes) :
    (I.extend H hH t ht₁ ht₂ matH).dim α hα = I.dim α hα := rfl

public theorem MatInstance.extend_matVal_self [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (H : M) (hH : H ∉ Sch.mats) (t : MatType S)
    (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes)
    (matH : Matrix (Fin (I.dim t.1 ht₁)) (Fin (I.dim t.2 ht₂)) K)
    (hmem : H ∈ (Sch.extend H t ht₁ ht₂).mats) :
    (I.extend H hH t ht₁ ht₂ matH).matVal H hmem =
      cast (by simp [MatSchema.extend, MatInstance.dim, MatInstance.extend]) matH := by
  simp [MatInstance.extend, eq_mpr_eq_cast]; rfl

public theorem MatInstance.extend_matVal_ne [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (H : M) (hH : H ∉ Sch.mats) (t : MatType S)
    (ht₁ : t.1 ∈ Sch.sizes) (ht₂ : t.2 ∈ Sch.sizes)
    (matH : Matrix (Fin (I.dim t.1 ht₁)) (Fin (I.dim t.2 ht₂)) K)
    {A : M} (hA : A ∈ (Sch.extend H t ht₁ ht₂).mats) (hAH : A ≠ H) :
    (I.extend H hH t ht₁ ht₂ matH).matVal A hA =
      cast (by simp [MatSchema.extend, MatInstance.extend, hAH])
        (I.matVal A (Finset.mem_of_mem_insert_of_ne hA hAH)) := by
  simp [MatInstance.extend, hAH, eq_mpr_eq_cast]

@[simp] public theorem SumMatlangExpr.freeVars_mat [DecidableEq S] (A : M) :
    (SumMatlangExpr.mat A : SumMatlangExpr M S).freeVars = ∅ := rfl
@[simp] public theorem SumMatlangExpr.freeVars_vec [DecidableEq S] (v : VecVar S) :
    (SumMatlangExpr.vec v : SumMatlangExpr M S).freeVars = {v} := rfl
@[simp] public theorem SumMatlangExpr.freeVars_trans [DecidableEq S] (e : SumMatlangExpr M S) :
    e.trans.freeVars = e.freeVars := rfl
@[simp] public theorem SumMatlangExpr.freeVars_mul [DecidableEq S] (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.mul e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := rfl
@[simp] public theorem SumMatlangExpr.freeVars_add [DecidableEq S] (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.add e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := rfl
@[simp] public theorem SumMatlangExpr.freeVars_smul [DecidableEq S] (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.smul e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := rfl
@[simp] public theorem SumMatlangExpr.freeVars_hadamard [DecidableEq S]
    (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.hadamard e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := rfl
@[simp] public theorem SumMatlangExpr.freeVars_sumIter [DecidableEq S] (v : VecVar S)
    (e : SumMatlangExpr M S) :
    (SumMatlangExpr.sumIter v e).freeVars = e.freeVars.erase v := rfl

@[simp] public theorem SumMatlangExpr.matOccs_mat (A : M) :
    (SumMatlangExpr.mat A : SumMatlangExpr M S).matOccs = [A] := rfl
@[simp] public theorem SumMatlangExpr.matOccs_vec (v : VecVar S) :
    (SumMatlangExpr.vec v : SumMatlangExpr M S).matOccs = [] := rfl
@[simp] public theorem SumMatlangExpr.matOccs_trans (e : SumMatlangExpr M S) :
    e.trans.matOccs = e.matOccs := rfl
@[simp] public theorem SumMatlangExpr.matOccs_mul (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.mul e₂).matOccs = e₁.matOccs ++ e₂.matOccs := rfl
@[simp] public theorem SumMatlangExpr.matOccs_add (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.add e₂).matOccs = e₁.matOccs ++ e₂.matOccs := rfl
@[simp] public theorem SumMatlangExpr.matOccs_smul (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.smul e₂).matOccs = e₁.matOccs ++ e₂.matOccs := rfl
@[simp] public theorem SumMatlangExpr.matOccs_hadamard (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.hadamard e₂).matOccs = e₁.matOccs ++ e₂.matOccs := rfl
@[simp] public theorem SumMatlangExpr.matOccs_sumIter (v : VecVar S) (e : SumMatlangExpr M S) :
    (SumMatlangExpr.sumIter v e).matOccs = e.matOccs := rfl

@[simp] public theorem SumMatlangExpr.IsConj_mat (A : M) :
    (SumMatlangExpr.mat A : SumMatlangExpr M S).IsConj = True := rfl
@[simp] public theorem SumMatlangExpr.IsConj_vec (v : VecVar S) :
    (SumMatlangExpr.vec v : SumMatlangExpr M S).IsConj = True := rfl
@[simp] public theorem SumMatlangExpr.IsConj_trans (e : SumMatlangExpr M S) :
    e.trans.IsConj = e.IsConj := rfl
@[simp] public theorem SumMatlangExpr.IsConj_mul (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.mul e₂).IsConj = (e₁.IsConj ∧ e₂.IsConj) := rfl
@[simp] public theorem SumMatlangExpr.IsConj_add (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.add e₂).IsConj = False := rfl
@[simp] public theorem SumMatlangExpr.IsConj_smul (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.smul e₂).IsConj = (e₁.IsConj ∧ e₂.IsConj) := rfl
@[simp] public theorem SumMatlangExpr.IsConj_hadamard (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.hadamard e₂).IsConj = (e₁.IsConj ∧ e₂.IsConj) := rfl
@[simp] public theorem SumMatlangExpr.IsConj_sumIter (v : VecVar S) (e : SumMatlangExpr M S) :
    (SumMatlangExpr.sumIter v e).IsConj = e.IsConj := rfl

@[simp] public theorem SumMatlangExpr.fixDim_mat (A : M) :
    (SumMatlangExpr.mat A : SumMatlangExpr M S).fixDim = (true, true) := rfl
@[simp] public theorem SumMatlangExpr.fixDim_vec (v : VecVar S) :
    (SumMatlangExpr.vec v : SumMatlangExpr M S).fixDim = (false, true) := rfl
@[simp] public theorem SumMatlangExpr.fixDim_trans (e : SumMatlangExpr M S) :
    e.trans.fixDim = (e.fixDim.2, e.fixDim.1) := rfl
@[simp] public theorem SumMatlangExpr.fixDim_mul (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.mul e₂).fixDim = (e₁.fixDim.1, e₂.fixDim.2) := rfl
@[simp] public theorem SumMatlangExpr.fixDim_add (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.add e₂).fixDim = (e₁.fixDim.1 && e₂.fixDim.1, e₁.fixDim.2 && e₂.fixDim.2) := rfl
@[simp] public theorem SumMatlangExpr.fixDim_smul (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.smul e₂).fixDim = e₂.fixDim := rfl
@[simp] public theorem SumMatlangExpr.fixDim_hadamard (e₁ e₂ : SumMatlangExpr M S) :
    (e₁.hadamard e₂).fixDim = (e₁.fixDim.1 || e₂.fixDim.1, e₁.fixDim.2 || e₂.fixDim.2) := rfl
@[simp] public theorem SumMatlangExpr.fixDim_sumIter (v : VecVar S) (e : SumMatlangExpr M S) :
    (SumMatlangExpr.sumIter v e).fixDim = e.fixDim := rfl

public theorem SumMatlangExpr.canonVec_eq [Zero K] [One K] (k i : ℕ+) :
    (SumMatlangExpr.canonVec (K := K) k) i = if i = k then 1 else 0 := rfl

public theorem SumMatlangExpr.dimOf_eq [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (I : MatInstance K Sch) (α : SizeSym S) :
    SumMatlangExpr.dimOf I α = if h : α ∈ Sch.sizes then I.dim α h else 1 := rfl

@[simp] public theorem SumMatlangExpr.evalEntry_mat [CommSemiring K] [DecidableEq M] [DecidableEq S]
    {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S) (A : M) (i j : ℕ+) :
    SumMatlangExpr.evalEntry I μ (.mat A) i j =
      if hA : A ∈ Sch.mats then I.entry A hA i j else 0 := rfl
@[simp] public theorem SumMatlangExpr.evalEntry_vec [CommSemiring K] [DecidableEq M] [DecidableEq S]
    {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S) (v : VecVar S) (i j : ℕ+) :
    SumMatlangExpr.evalEntry I μ (.vec v) i j =
      if i ≤ SumMatlangExpr.dimOf I v.size ∧ j = 1 then μ v i else 0 := rfl
@[simp] public theorem SumMatlangExpr.evalEntry_trans [CommSemiring K] [DecidableEq M]
    [DecidableEq S] {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S)
    (e : SumMatlangExpr M S) (i j : ℕ+) :
    SumMatlangExpr.evalEntry I μ (.trans e) i j = SumMatlangExpr.evalEntry I μ e j i := rfl
@[simp] public theorem SumMatlangExpr.evalEntry_mul [CommSemiring K] [DecidableEq M] [DecidableEq S]
    {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S)
    (e₁ e₂ : SumMatlangExpr M S) (i j : ℕ+) :
    SumMatlangExpr.evalEntry I μ (.mul e₁ e₂) i j =
      match SumMatlangExpr.inferType Sch e₁ with
      | some (_, β) =>
        ∑ k : Fin (SumMatlangExpr.dimOf I β),
          SumMatlangExpr.evalEntry I μ e₁ i (succPNat k.val) *
          SumMatlangExpr.evalEntry I μ e₂ (succPNat k.val) j
      | none => 0 := rfl
@[simp] public theorem SumMatlangExpr.evalEntry_add [CommSemiring K] [DecidableEq M] [DecidableEq S]
    {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S)
    (e₁ e₂ : SumMatlangExpr M S) (i j : ℕ+) :
    SumMatlangExpr.evalEntry I μ (.add e₁ e₂) i j =
      SumMatlangExpr.evalEntry I μ e₁ i j + SumMatlangExpr.evalEntry I μ e₂ i j := rfl
@[simp] public theorem SumMatlangExpr.evalEntry_smul [CommSemiring K] [DecidableEq M]
    [DecidableEq S] {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S)
    (e₁ e₂ : SumMatlangExpr M S) (i j : ℕ+) :
    SumMatlangExpr.evalEntry I μ (.smul e₁ e₂) i j =
      SumMatlangExpr.evalEntry I μ e₁ 1 1 * SumMatlangExpr.evalEntry I μ e₂ i j := rfl
@[simp] public theorem SumMatlangExpr.evalEntry_hadamard [CommSemiring K] [DecidableEq M]
    [DecidableEq S] {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S)
    (e₁ e₂ : SumMatlangExpr M S) (i j : ℕ+) :
    SumMatlangExpr.evalEntry I μ (.hadamard e₁ e₂) i j =
      SumMatlangExpr.evalEntry I μ e₁ i j * SumMatlangExpr.evalEntry I μ e₂ i j := rfl
@[simp] public theorem SumMatlangExpr.evalEntry_sumIter [CommSemiring K] [DecidableEq M]
    [DecidableEq S] {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S)
    (v : VecVar S) (e : SumMatlangExpr M S) (i j : ℕ+) :
    SumMatlangExpr.evalEntry I μ (.sumIter v e) i j =
      ∑ k : Fin (SumMatlangExpr.dimOf I v.size),
        SumMatlangExpr.evalEntry I
          (Function.update μ v (SumMatlangExpr.canonVec (succPNat k.val))) e i j := rfl

public theorem SumMatlangExpr.evalMat_eq [CommSemiring K] [DecidableEq M] [DecidableEq S]
    {Sch : MatSchema M S} (I : MatInstance K Sch) (μ : VecVal K S)
    {e : SumMatlangExpr M S} {t : MatType S} (ht : SumMatlangExpr.HasType Sch e t) :
    SumMatlangExpr.evalMat I μ ht =
      Matrix.of fun i j => SumMatlangExpr.evalEntry I μ e (succPNat i.val) (succPNat j.val) :=
  rfl

public theorem SumMatlangQuery.extSchema_eq [DecidableEq M] [DecidableEq S] {Sch : MatSchema M S}
    (Q : SumMatlangQuery M S Sch) :
    Q.extSchema =
      Sch.extend Q.head Q.outType Q.wellTyped.sizes_mem.1 Q.wellTyped.sizes_mem.2 := rfl

public theorem SumMatlangQuery.eval_eq [CommSemiring K] [DecidableEq M] [DecidableEq S]
    {Sch : MatSchema M S} (Q : SumMatlangQuery M S Sch) (I : MatInstance K Sch) :
    Q.eval I =
      I.extend Q.head Q.head_not_mem Q.outType Q.wellTyped.sizes_mem.1 Q.wellTyped.sizes_mem.2
        (Q.body.evalMat I (SumMatlangExpr.emptyVecVal K S) Q.wellTyped) := rfl

end MatlangAPI

end

end Papers.arxiv_2310_04118
