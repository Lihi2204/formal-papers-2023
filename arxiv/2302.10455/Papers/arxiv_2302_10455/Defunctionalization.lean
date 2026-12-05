module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Danvy, "A Deforestation of Reducts:
   Refocusing", arXiv:2302.10455, https://arxiv.org/abs/2302.10455. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Prod
public import Papers.arxiv_2302_10455.ContextSOS
public import Papers.arxiv_2302_10455.ContinuationSOS

/-!
# Defunctionalization and Type Isomorphisms

This module formalizes Appendix A (`app:defunctionalization`) and the continuation-splitting
isomorphism of Section 3 (`main.tex:948-949`) of Olivier Danvy,
*"A Deforestation of Reducts: Refocusing"* (`arXiv:2302.10455`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2302_10455.TermArrowTerm`: ternary-sum defunctionalized representation of the
  recomposing continuation `Term → Term` (`TERM_ARROW_TERM`, `main.tex:2373`).
* `Papers.arxiv_2302_10455.applyTermArrowTerm`: dispatch function for `TermArrowTerm`
  (`DISPATCH_TERM_ARROW_TERM`, `main.tex:2379`).
* `Papers.arxiv_2302_10455.ValueOrDecompositionCCDef`, `decomposeTermCCDef`, `decomposeCCDef`,
  `reduceCCDef`: defunctionalized decomposition and one-step reduction (`main.tex:2385-2395`).
* `Papers.arxiv_2302_10455.termArrowTermEquivContext`: explicit type isomorphism
  `TermArrowTerm ≃ Context` (`main.tex:636-637, 2399-2405`).
* `Papers.arxiv_2302_10455.valueOrTermOrStuckArrowEquiv`: continuation-splitting isomorphism
  `(ValueOrTermOrStuck → α) ≃ (ValueOrTerm → α) × (String → α)` (`main.tex:948-949`), built on
  Mathlib's `Equiv.sumArrowEquivProdArrow`.

## Main results

* `Papers.arxiv_2302_10455.applyTermArrowTerm_eq_recomposeIO`: the isomorphism
  `termArrowTermEquivContext` intertwines `applyTermArrowTerm` and `recomposeIO`.
* `Papers.arxiv_2302_10455.reduceD_eq_reduceCCDef`: equivalence of direct-style `reduceD` and
  defunctionalized `reduceCCDef` (`REDUCE_D_AND_REDUCE_CC_DEF_ARE_EQUIVALENT`, `main.tex:2397`).
-/

public section

namespace Papers.arxiv_2302_10455

universe u

/-! ### Section 3: Continuation-Splitting Isomorphism -/

/-- Equivalence decomposing `ValueOrTermOrStuck` as `ValueOrTerm ⊕ String`. -/
def valueOrTermOrStuckEquivSum : ValueOrTermOrStuck ≃ ValueOrTerm ⊕ String where
  toFun
    | .value v => .inl (.value v)
    | .term t => .inl (.term t)
    | .stuck s => .inr s
  invFun
    | .inl (.value v) => .value v
    | .inl (.term t) => .term t
    | .inr s => .stuck s
  left_inv
    | .value _ => rfl
    | .term _ => rfl
    | .stuck _ => rfl
  right_inv
    | .inl (.value _) => rfl
    | .inl (.term _) => rfl
    | .inr _ => rfl

/-- Splitting an undelimited continuation `ValueOrTermOrStuck → α` into a non-stuck continuation
`ValueOrTerm → α` and an error continuation `String → α` via `(A + B → C) ≃ (A → C) × (B → C)`
(`main.tex:948-949`). -/
def valueOrTermOrStuckArrowEquiv (α : Type u) :
    (ValueOrTermOrStuck → α) ≃ (ValueOrTerm → α) × (String → α) :=
  (Equiv.arrowCongr valueOrTermOrStuckEquivSum (Equiv.refl α)).trans
    (Equiv.sumArrowEquivProdArrow ValueOrTerm String α)

/-! ### Appendix A: Defunctionalization of the Recomposing Continuation -/

/-- Defunctionalized first-order representation of the three `Term → Term` abstractions occurring
in `decomposeCC` and `decomposeTermCC` (`TERM_ARROW_TERM`, `main.tex:2373`). -/
inductive TermArrowTerm : Type
  /-- Represents the initial identity continuation `fun t ↦ t`. -/
  | id : TermArrowTerm
  /-- Represents `fun t₁' ↦ kr (.opr t₁' op t₂)`. -/
  | oprLeft : Operator → Term → TermArrowTerm → TermArrowTerm
  /-- Represents `fun t₂' ↦ kr (.opr (termOfValue v₁) op t₂')`. -/
  | oprRight : Value → Operator → TermArrowTerm → TermArrowTerm
  deriving DecidableEq, Repr

/-- Dispatch function interpreting `TermArrowTerm` as a `Term → Term` recomposing function
(`DISPATCH_TERM_ARROW_TERM`, `main.tex:2379`). -/
def applyTermArrowTerm : TermArrowTerm → Term → Term
  | .id, t => t
  | .oprLeft op t₂ kr, t₁ => applyTermArrowTerm kr (.opr t₁ op t₂)
  | .oprRight v₁ op kr, t₂ => applyTermArrowTerm kr (.opr (termOfValue v₁) op t₂)

@[simp]
theorem applyTermArrowTerm_id (t : Term) : applyTermArrowTerm .id t = t := by rfl

@[simp]
theorem applyTermArrowTerm_oprLeft (op : Operator) (t₂ : Term) (kr : TermArrowTerm) (t₁ : Term) :
    applyTermArrowTerm (.oprLeft op t₂ kr) t₁ = applyTermArrowTerm kr (.opr t₁ op t₂) := by rfl

@[simp]
theorem applyTermArrowTerm_oprRight (v₁ : Value) (op : Operator) (kr : TermArrowTerm)
    (t₂ : Term) :
    applyTermArrowTerm (.oprRight v₁ op kr) t₂ =
      applyTermArrowTerm kr (.opr (termOfValue v₁) op t₂) := by rfl

/-- Defunctionalized outcome of decomposition (`VALUE_OR_DECOMPOSITION_CC_DEF`, `main.tex:2385`). -/
inductive ValueOrDecompositionCCDef : Type
  /-- The term is a value. -/
  | value : Value → ValueOrDecompositionCCDef
  /-- The term decomposes into a potential redex, a decomposing continuation, and a
  defunctionalized recomposing continuation. -/
  | decomp :
      PotentialRedex → (Value → ValueOrDecompositionCCDef) → TermArrowTerm →
        ValueOrDecompositionCCDef

/-- Defunctionalized decomposition helper (`DECOMPOSE_TERM_KK_DEF`, `main.tex:2391`). -/
def decomposeTermCCDef (t : Term) (kd : Value → ValueOrDecompositionCCDef)
    (kr : TermArrowTerm) : ValueOrDecompositionCCDef :=
  match t with
  | .lit n => kd (.val n)
  | .opr t₁ op t₂ =>
    decomposeTermCCDef t₁
      (fun v₁ ↦
        decomposeTermCCDef t₂
          (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd kr)
          (.oprRight v₁ op kr))
      (.oprLeft op t₂ kr)

/-- Top-level defunctionalized decomposition (`DECOMPOSE_KK_DEF`, `main.tex:2393`). -/
def decomposeCCDef (t : Term) : ValueOrDecompositionCCDef :=
  decomposeTermCCDef t .value .id

/-- Defunctionalized one-step reduction (`REDUCE_KK_DEF`, `main.tex:2395`). -/
def reduceCCDef (t : Term) : ValueOrTermOrStuck :=
  match decomposeCCDef t with
  | .value v => .value v
  | .decomp pr _kd kr =>
    match contract pr with
    | .contractum t' => .term (applyTermArrowTerm kr t')
    | .error s => .stuck s

/-! ### Appendix A: Isomorphism `TermArrowTerm ≃ Context` and Reduction Equivalence -/

private def termArrowTermToContext : TermArrowTerm → Context
  | .id => []
  | .oprLeft op t₂ kr => .oprLeft op t₂ :: termArrowTermToContext kr
  | .oprRight v₁ op kr => .oprRight v₁ op :: termArrowTermToContext kr

private def contextToTermArrowTerm : Context → TermArrowTerm
  | [] => .id
  | .oprLeft op t₂ :: ctx => .oprLeft op t₂ (contextToTermArrowTerm ctx)
  | .oprRight v₁ op :: ctx => .oprRight v₁ op (contextToTermArrowTerm ctx)

private theorem contextToTermArrowTerm_toContext (k : TermArrowTerm) :
    contextToTermArrowTerm (termArrowTermToContext k) = k := by
  induction k with
  | id => rfl
  | oprLeft op t₂ kr ih =>
    simp only [termArrowTermToContext, contextToTermArrowTerm, ih]
  | oprRight v₁ op kr ih =>
    simp only [termArrowTermToContext, contextToTermArrowTerm, ih]

private theorem termArrowTermToContext_ofContext (ctx : Context) :
    termArrowTermToContext (contextToTermArrowTerm ctx) = ctx := by
  induction ctx with
  | nil => rfl
  | cons cf ctx ih =>
    cases cf with
    | oprLeft op t₂ =>
      simp only [contextToTermArrowTerm, termArrowTermToContext, ih]
    | oprRight v₁ op =>
      simp only [contextToTermArrowTerm, termArrowTermToContext, ih]

/-- Explicit type isomorphism between `TermArrowTerm` and `Context` (`List ControlFrame`),
mentioned at `main.tex:636-637` and `main.tex:2399-2405`. -/
def termArrowTermEquivContext : TermArrowTerm ≃ Context where
  toFun := termArrowTermToContext
  invFun := contextToTermArrowTerm
  left_inv := contextToTermArrowTerm_toContext
  right_inv := termArrowTermToContext_ofContext

@[simp]
theorem termArrowTermEquivContext_id : termArrowTermEquivContext .id = [] := by rfl

@[simp]
theorem termArrowTermEquivContext_oprLeft (op : Operator) (t₂ : Term) (kr : TermArrowTerm) :
    termArrowTermEquivContext (.oprLeft op t₂ kr) =
      .oprLeft op t₂ :: termArrowTermEquivContext kr := by rfl

@[simp]
theorem termArrowTermEquivContext_oprRight (v₁ : Value) (op : Operator) (kr : TermArrowTerm) :
    termArrowTermEquivContext (.oprRight v₁ op kr) =
      .oprRight v₁ op :: termArrowTermEquivContext kr := by rfl

@[simp]
theorem termArrowTermEquivContext_symm_nil : termArrowTermEquivContext.symm [] = .id := by rfl

@[simp]
theorem termArrowTermEquivContext_symm_oprLeft (op : Operator) (t₂ : Term) (ctx : Context) :
    termArrowTermEquivContext.symm (.oprLeft op t₂ :: ctx) =
      .oprLeft op t₂ (termArrowTermEquivContext.symm ctx) := by rfl

@[simp]
theorem termArrowTermEquivContext_symm_oprRight (v₁ : Value) (op : Operator) (ctx : Context) :
    termArrowTermEquivContext.symm (.oprRight v₁ op :: ctx) =
      .oprRight v₁ op (termArrowTermEquivContext.symm ctx) := by rfl

/-- The isomorphism `termArrowTermEquivContext` intertwines `applyTermArrowTerm` with
`recomposeIO` (`main.tex:2414-2416`). -/
theorem applyTermArrowTerm_eq_recomposeIO (k : TermArrowTerm) (t : Term) :
    applyTermArrowTerm k t = recomposeIO (termArrowTermEquivContext k) t := by
  induction k generalizing t with
  | id =>
    simp only [applyTermArrowTerm_id, termArrowTermEquivContext_id, recomposeIO_nil]
  | oprLeft op t₂ kr ih =>
    simp only [applyTermArrowTerm_oprLeft, termArrowTermEquivContext_oprLeft,
      recomposeIO_oprLeft, ih]
  | oprRight v₁ op kr ih =>
    simp only [applyTermArrowTerm_oprRight, termArrowTermEquivContext_oprRight,
      recomposeIO_oprRight, ih]

/-- Inverse direction of `applyTermArrowTerm_eq_recomposeIO`. -/
theorem recomposeIO_eq_applyTermArrowTerm (ctx : Context) (t : Term) :
    recomposeIO ctx t = applyTermArrowTerm (termArrowTermEquivContext.symm ctx) t := by
  rw [applyTermArrowTerm_eq_recomposeIO, Equiv.apply_symm_apply]

/-- Structural conversion from `ValueOrDecompositionCCDef` to `ValueOrDecompositionCK` along
`termArrowTermEquivContext`. -/
def ValueOrDecompositionCCDef.toCK : ValueOrDecompositionCCDef → ValueOrDecompositionCK
  | .value v => .value v
  | .decomp pr kd kr => .decomp pr (fun v ↦ (kd v).toCK) (termArrowTermEquivContext kr)

private theorem decomposeTermCCDef_toCK (t : Term)
    (kd : Value → ValueOrDecompositionCCDef) (kr : TermArrowTerm) :
    (decomposeTermCCDef t kd kr).toCK =
      decomposeTermCK t (fun v ↦ (kd v).toCK) (termArrowTermEquivContext kr) := by
  induction t generalizing kd kr with
  | lit n =>
    simp only [decomposeTermCCDef, decomposeTermCK_lit]
  | opr t₁ op t₂ ih₁ ih₂ =>
    rw [decomposeTermCCDef, decomposeTermCK_opr, ih₁]
    have hkd :
        (fun v₁ ↦
          (decomposeTermCCDef t₂
            (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd kr)
            (.oprRight v₁ op kr)).toCK) =
        (fun v₁ ↦
          decomposeTermCK t₂
            (fun v₂ ↦ .decomp (.opr v₁ op v₂) (fun v ↦ (kd v).toCK)
              (termArrowTermEquivContext kr))
            (.oprRight v₁ op :: termArrowTermEquivContext kr)) := by
      funext v₁
      rw [ih₂]
      rfl
    rw [hkd, termArrowTermEquivContext_oprLeft]

/-- Top-level equivalence between `decomposeCCDef` and `decomposeCK` across
`termArrowTermEquivContext`. -/
theorem decomposeCCDef_toCK (t : Term) : (decomposeCCDef t).toCK = decomposeCK t := by
  rw [decomposeCCDef, decomposeCK_eq, decomposeTermCCDef_toCK, termArrowTermEquivContext_id]
  rfl

/-- Defunctionalized `reduceCCDef` equals context-based `reduceCK`. -/
theorem reduceCCDef_eq_reduceCK (t : Term) : reduceCCDef t = reduceCK t := by
  have hto := decomposeCCDef_toCK t
  rw [reduceCCDef, reduceCK_eq]
  cases hdef : decomposeCCDef t with
  | value v =>
    rw [hdef] at hto
    simp only [ValueOrDecompositionCCDef.toCK] at hto
    rw [← hto]
  | decomp pr kd kr =>
    rw [hdef] at hto
    simp only [ValueOrDecompositionCCDef.toCK] at hto
    rw [← hto]
    dsimp only
    cases contract pr with
    | error s => rfl
    | contractum t' =>
      simp only [applyTermArrowTerm_eq_recomposeIO]

/-- Equivalence of direct-style `reduceD` and defunctionalized `reduceCCDef`
(`REDUCE_D_AND_REDUCE_CC_DEF_ARE_EQUIVALENT`, `main.tex:2397`). -/
theorem reduceD_eq_reduceCCDef (t : Term) : reduceD t = reduceCCDef t :=
  (reduceD_eq_reduceCK t).trans (reduceCCDef_eq_reduceCK t).symm

end Papers.arxiv_2302_10455
