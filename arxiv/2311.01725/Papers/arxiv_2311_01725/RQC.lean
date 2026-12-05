module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingsheng Ying, Zhicheng Zhang, "Quantum
   Recursive Programming with Quantum Case Statements", arXiv:2311.01725,
   https://arxiv.org/abs/2311.01725. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01725.QuantumArrays
public import Papers.arxiv_2311_01725.QC
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Quantum Circuits with Classical Variables and Quantum Recursion (`QC⁺`, `RQC⁺`, `RQC⁺⁺`)

This module formalizes Sections 4, 5.1–5.2, and 6.1–6.2 of Ying and Zhang,
*Quantum Recursive Programming with Quantum Case Statements* (`arXiv:2311.01725`):

* **Section 4.1–4.3**: Classical stores `Store`, simultaneous variable update `updateSimul`,
  typed quantum variable expressions `TypedQVarExpr`, syntax of `QC⁺` with local variable
  blocks (`begin local x̄ := t̄; C end`, Equation (7)), and `qv(C)` (Definition 4.1).
* **Section 5.1–5.2**: Parameterless quantum recursive programs `RQC⁺` with procedure
  declarations `P ⇐ C` and the copy rule `(CR)` (Equation (10)).
* **Section 6.1–6.2**: Parameterized quantum recursive programs `RQC⁺⁺` with procedure
  declarations `P(u₁, …, uₙ) ⇐ C` and the recursive call rule `(RC)` (Table 5).
* **Operational Semantics & Metatheory**: Mutual small-step/multi-step transition relations
  `RQCStep` / `RQCMultiStep` (Tables 2, 3, 5 plus standard classical `if`/`while` rules),
  big-step unitary semantics `RQCUnitEval`, adequacy (`rqcMultiStep_iff_unitEval`),
  unitary soundness (`rqcMultiStep_unitary_soundness`), determinism
  (`rqcMultiStep_term_deterministic`), faithful embedding of `QC` into `QC⁺`
  (`rqcMultiStep_embedQC_iff`), empty-block equivalence (`empty_block_multiStep_iff`,
  Section 4.3), and arity-0 `(CR)`/`(RC)` equivalence (`arity_zero_multiStep_cr_iff_rc`,
  Section 6.1).

## Main definitions

* `Papers.arxiv_2311_01725.Store`, `updateSimul`: classical states and simultaneous update.
* `Papers.arxiv_2311_01725.TypedQVarExpr`: classical-state-dependent typed quantum variable
  expressions.
* `Papers.arxiv_2311_01725.RQCProg`, `QCPlus`, `RQCPlus`, `RQCPlusPlus`: unified syntax and
  specializations for `QC⁺`, `RQC⁺`, and `RQC⁺⁺`.
* `Papers.arxiv_2311_01725.ProcDecl`, `ProcEnv`, `CallMode`: procedure environments and
  call semantics (`copy` for `(CR)`, `param` for `(RC)`).
* `Papers.arxiv_2311_01725.RQCStep`, `RQCMultiStep`, `RQCUnitEval`: small-step, multi-step,
  and big-step unitary operational semantics.

## Main results

* `Papers.arxiv_2311_01725.rqcMultiStep_iff_reflTransGen`,
  `rqcMultiStep_iff_exists_relatesInSteps`: equivalence with `Relation.ReflTransGen` and
  `Cslib`'s `Relation.RelatesInSteps`.
* `Papers.arxiv_2311_01725.rqcUnitEval_deterministic`, `rqcMultiStep_iff_unitEval`,
  `rqcMultiStep_term_deterministic`, `rqcMultiStep_unitary_soundness`: full adequacy,
  determinism, and unitarity of terminating `QC⁺`/`RQC⁺`/`RQC⁺⁺` executions.
* `Papers.arxiv_2311_01725.rqcMultiStep_embedQC_iff`: faithful embedding of `QC` into `QC⁺`.
* `Papers.arxiv_2311_01725.empty_block_multiStep_iff`: empty local-variable block equivalence
  (Section 4.3).
* `Papers.arxiv_2311_01725.arity_zero_multiStep_cr_iff_rc`: arity-0 procedure call
  equivalence between `(CR)` and `(RC)` (Section 6.1).
-/

public section

namespace Papers.arxiv_2311_01725

open scoped BigOperators Matrix
open Cslib.Quantum

/-! ### Classical Stores and Simultaneous Assignment (Section 4.2, Table 2) -/

/-- A classical state `σ` mapping classical variables to values (Section 4.2). -/
public abbrev Store (CVar CVal : Type) : Type := CVar → CVal

/-- Simultaneous classical variable assignment `σ[x̄ ← v̄]` (Table 2, rule `(AS)`):
for distinct variables `xs : Fin m ↪ CVar`, replaces each `xs i` with `vs i` and leaves all
other variables unchanged. -/
noncomputable def updateSimul {CVar CVal : Type} {m : ℕ}
    (σ : Store CVar CVal) (xs : Fin m ↪ CVar) (vs : Fin m → CVal) : Store CVar CVal := by
  classical
  exact fun x ↦ if h : ∃ i : Fin m, xs i = x then vs (Classical.choose h) else σ x

/-- Evaluating `σ[x̄ ← v̄]` at `xs i` yields `vs i`. -/
theorem updateSimul_apply_eq {CVar CVal : Type} {m : ℕ}
    (σ : Store CVar CVal) (xs : Fin m ↪ CVar) (vs : Fin m → CVal) (i : Fin m) :
    updateSimul σ xs vs (xs i) = vs i := by
  classical
  unfold updateSimul
  have hex : ∃ j : Fin m, xs j = xs i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact xs.injective (Classical.choose_spec hex)

/-- Evaluating `σ[x̄ ← v̄]` at a variable not in `xs` leaves `σ x` unchanged. -/
theorem updateSimul_apply_ne {CVar CVal : Type} {m : ℕ}
    (σ : Store CVar CVal) (xs : Fin m ↪ CVar) (vs : Fin m → CVal) {x : CVar}
    (hx : ∀ i : Fin m, xs i ≠ x) :
    updateSimul σ xs vs x = σ x := by
  classical
  unfold updateSimul
  have hnex : ¬ ∃ j : Fin m, xs j = x := fun ⟨j, hj⟩ ↦ hx j hj
  simp only [hnex, ↓reduceDIte]

/-- Simultaneous assignment of an empty variable tuple (`m = 0`) leaves the store unchanged. -/
theorem updateSimul_zero {CVar CVal : Type}
    (σ : Store CVar CVal) (xs : Fin 0 ↪ CVar) (vs : Fin 0 → CVal) :
    updateSimul σ xs vs = σ := by
  funext x
  exact updateSimul_apply_ne σ xs vs (fun i ↦ Fin.elim0 i)

/-- Reassigning `xs` to their current values in `σ` is the identity. -/
theorem updateSimul_self {CVar CVal : Type} {m : ℕ}
    (σ : Store CVar CVal) (xs : Fin m ↪ CVar) :
    updateSimul σ xs (fun i ↦ σ (xs i)) = σ := by
  classical
  funext x
  by_cases h : ∃ i : Fin m, xs i = x
  · rcases h with ⟨i, rfl⟩
    exact updateSimul_apply_eq σ xs (fun j ↦ σ (xs j)) i
  · exact updateSimul_apply_ne σ xs (fun j ↦ σ (xs j)) (fun i hi ↦ h ⟨i, hi⟩)

/-- Updating `xs` twice keeps only the second assignment. -/
theorem updateSimul_override {CVar CVal : Type} {m : ℕ}
    (σ : Store CVar CVal) (xs : Fin m ↪ CVar) (vs ws : Fin m → CVal) :
    updateSimul (updateSimul σ xs vs) xs ws = updateSimul σ xs ws := by
  classical
  funext x
  by_cases h : ∃ i : Fin m, xs i = x
  · rcases h with ⟨i, rfl⟩
    rw [updateSimul_apply_eq, updateSimul_apply_eq]
  · have hne : ∀ i : Fin m, xs i ≠ x := fun i hi ↦ h ⟨i, hi⟩
    rw [updateSimul_apply_ne _ xs ws hne, updateSimul_apply_ne _ xs vs hne,
      updateSimul_apply_ne _ xs ws hne]

/-- If `σ₁` agrees with `σ` outside `xs`, restoring `xs` to `σ(xs)` recovers `σ`. -/
theorem updateSimul_restore_of_eq_outside {CVar CVal : Type} {m : ℕ}
    (σ σ₁ : Store CVar CVal) (xs : Fin m ↪ CVar)
    (hout : ∀ x, (∀ i : Fin m, xs i ≠ x) → σ₁ x = σ x) :
    updateSimul σ₁ xs (fun i ↦ σ (xs i)) = σ := by
  classical
  funext x
  by_cases h : ∃ i : Fin m, xs i = x
  · rcases h with ⟨i, rfl⟩
    exact updateSimul_apply_eq σ₁ xs (fun j ↦ σ (xs j)) i
  · have hne : ∀ i : Fin m, xs i ≠ x := fun i hi ↦ h ⟨i, hi⟩
    rw [updateSimul_apply_ne σ₁ xs (fun j ↦ σ (xs j)) hne, hout x hne]

/-- Restoring `xs` after updating only `xs` recovers `σ` exactly. -/
theorem updateSimul_restore {CVar CVal : Type} {m : ℕ}
    (σ : Store CVar CVal) (xs : Fin m ↪ CVar) (vs : Fin m → CVal) :
    updateSimul (updateSimul σ xs vs) xs (fun i ↦ σ (xs i)) = σ := by
  rw [updateSimul_override, updateSimul_self]

/-! ### Typed Quantum Variable Expressions -/

/-- A quantum variable expression of static type `τ` evaluated in a classical store `σ`
(Sections 2.2 and 4.1). -/
@[ext]
structure TypedQVarExpr (CVar CVal : Type) {QVar QTy : Type}
    (tyOf : QVar → QTy) (τ : QTy) : Type where
  /-- Classical-state evaluation returning a concrete quantum variable address. -/
  eval : Store CVar CVal → QVar
  /-- Static type soundness: the evaluated variable always has type `τ`. -/
  ty_eq : ∀ σ, tyOf (eval σ) = τ

/-- A constant quantum variable `q` viewed as a `TypedQVarExpr`. -/
def TypedQVarExpr.ofConst {CVar CVal QVar QTy : Type} {tyOf : QVar → QTy} {τ : QTy}
    (q : QVar) (hq : tyOf q = τ) : TypedQVarExpr CVar CVal tyOf τ :=
  ⟨fun _ ↦ q, fun _ ↦ hq⟩

/-- Lifting a Section 2.2 syntactic quantum variable expression `QVarExpr` (Definition 2.1)
into a `TypedQVarExpr`. -/
def TypedQVarExpr.ofQVarExpr {CVar CVal SVar AVar QTy : Type}
    {ArrIdx : AVar → Type} {sTy : SVar → QTy} {aTy : AVar → QTy}
    (e : QVarExpr (Store CVar CVal) SVar AVar ArrIdx) :
    TypedQVarExpr CVar CVal (QVarAddr.ty (ArrIdx := ArrIdx) sTy aTy) (e.ty sTy aTy) :=
  ⟨fun σ ↦ evalQVar σ e, fun σ ↦ evalQVar_ty sTy aTy σ e⟩

/-! ### Unified Syntax of `QC⁺`, `RQC⁺`, and `RQC⁺⁺` (Sections 4–6) -/

section SyntaxAndSemantics

variable {CVar CVal QVar QTy Proc : Type} [DecidableEq QVar]
variable (tyOf : QVar → QTy) (B : QTy → Type)
variable [∀ τ, Fintype (B τ)] [∀ τ, DecidableEq (B τ)]
variable (arity : Proc → ℕ)

/-- Unified syntax for `QC⁺` (Definition 4.1, Equation (7)), `RQC⁺` (Section 5.1, Equation (8)),
and `RQC⁺⁺` (Section 6.1, Equation (13)):
* `skip`: no-op `skip`;
* `assign xs ts`: simultaneous classical assignment `x̄ := t̄`;
* `gate regs U`: unitary gate `U[q̄]` (allowing classical-state-dependent gate families
  such as `R_{n-m+1}[q[m]]` in Example 5.2 and `U_{k,x}[q[k+1]]` in Example 6.2);
* `seq C₁ C₂`: sequential composition `C₁; C₂`;
* `ite b C₁ C₂`: classical conditional `if b then C₁ else C₂ fi`;
* `while b C`: classical loop `while b do C od`;
* `qif regs basis branches`: quantum case statement `qif[q̄] (□_{i=1}^d |ψ_i⟩ → C_i) fiq`;
* `block xs ts body`: local-variable block `begin local x̄ := t̄; C end`;
* `call P args`: procedure call `P(t₁, …, t_{ar(P)})`. -/
inductive RQCProg : Type where
  | skip
  | assign {m : ℕ} (xs : Fin m ↪ CVar) (ts : Fin m → Store CVar CVal → CVal)
  | gate {k : ℕ} {τs : Fin k → QTy}
      (regs : (i : Fin k) → TypedQVarExpr CVar CVal tyOf (τs i))
      (U : Store CVar CVal → Matrix.unitaryGroup (RegBasis B τs) ℂ)
  | seq (C₁ C₂ : RQCProg)
  | ite (b : Store CVar CVal → Bool) (C₁ C₂ : RQCProg)
  | while (b : Store CVar CVal → Bool) (C : RQCProg)
  | qif {k d : ℕ} {τs : Fin k → QTy}
      (regs : (i : Fin k) → TypedQVarExpr CVar CVal tyOf (τs i))
      (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
      (branches : Fin d → RQCProg)
  | block {m : ℕ} (xs : Fin m ↪ CVar) (ts : Fin m → Store CVar CVal → CVal) (body : RQCProg)
  | call (P : Proc) (args : Fin (arity P) → Store CVar CVal → CVal)

/-- One-armed classical conditional `if b then C fi` abbreviating `if b then C else skip fi`
(Section 4.1, line 237). -/
def RQCProg.iteSkip (b : Store CVar CVal → Bool)
    (C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity) :
    RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity :=
  .ite b C .skip

/-- The finite set `qv(C)` of quantum variables occurring in `C` evaluated at classical store `σ`
(Definition 4.1, clauses (1)–(5), and Section 5.1 `qv(P) = ∅`). -/
@[expose] public def RQCProg.qvAt :
    RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity → Store CVar CVal → Finset QVar
  | .skip, _ => ∅
  | .assign _ _, _ => ∅
  | .gate regs _, σ => Finset.univ.image fun i ↦ (regs i).eval σ
  | .seq C₁ C₂, σ => C₁.qvAt σ ∪ C₂.qvAt σ
  | .ite _ C₁ C₂, σ => C₁.qvAt σ ∪ C₂.qvAt σ
  | .while _ C, σ => C.qvAt σ
  | .qif regs _ branches, σ =>
      (Finset.univ.image fun i ↦ (regs i).eval σ) ∪
        Finset.univ.biUnion fun i ↦ (branches i).qvAt σ
  | .block _ _ body, σ => body.qvAt σ
  | .call _ _, _ => ∅

/-- `QC⁺`: quantum circuits with classical variables and local blocks, without procedures
(Section 4). -/
public abbrev QCPlus (CVar CVal : Type) {QVar QTy : Type}
    (tyOf : QVar → QTy) (B : QTy → Type)
    [∀ τ, Fintype (B τ)] [∀ τ, DecidableEq (B τ)] : Type :=
  RQCProg (CVar := CVar) (CVal := CVal) (Proc := Empty) tyOf B Empty.elim

/-- `RQC⁺`: parameterless quantum recursive programs (`ar(P) = 0`, Section 5). -/
public abbrev RQCPlus (CVar CVal : Type) {QVar QTy : Type}
    (tyOf : QVar → QTy) (B : QTy → Type)
    [∀ τ, Fintype (B τ)] [∀ τ, DecidableEq (B τ)] (Proc : Type) : Type :=
  RQCProg (CVar := CVar) (CVal := CVal) (Proc := Proc) tyOf B (fun _ ↦ 0)

/-- `RQC⁺⁺`: parameterized quantum recursive programs (Section 6). -/
public abbrev RQCPlusPlus (CVar CVal : Type) {QVar QTy : Type}
    (tyOf : QVar → QTy) (B : QTy → Type)
    [∀ τ, Fintype (B τ)] [∀ τ, DecidableEq (B τ)] {Proc : Type} (arity : Proc → ℕ) : Type :=
  RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity

/-- A procedure declaration `P(u₁, …, u_{ar(P)}) ⇐ C` (Equations (9) and (14)). -/
structure ProcDecl (P : Proc) : Type where
  /-- Formal parameter list `u₁, …, u_{ar(P)}` (distinct classical simple variables). -/
  params : Fin (arity P) ↪ CVar
  /-- Procedure body `C`. -/
  body : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity

/-- A fixed environment `𝒟` of procedure declarations (Sections 5.1 and 6.1). -/
public abbrev ProcEnv : Type :=
  (P : Proc) → ProcDecl (CVar := CVar) (CVal := CVal) tyOf B arity P

/-- Procedure-call operational mode: `copy` selects the copy rule `(CR)` of Section 5.2
(Equation (10), for `ar(P) = 0`), while `param` selects the recursive rule `(RC)` of Section 6.2
(Table 5). -/
inductive CallMode : Type where
  | copy
  | param
  deriving DecidableEq

/-- A configuration `(C, σ, |ψ⟩)` over quantum variable set `X`, with `none` representing
termination `↓` (Sections 4.2, 5.2, 6.2). -/
public abbrev RQCConfig (X : Finset QVar) : Type :=
  Option (RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity) ×
    Store CVar CVal × QState tyOf B X

/-! ### Operational Semantics (Tables 2, 3, 5 and Equation (10)) -/

mutual

/-- Small-step transition relation `→` for `QC⁺`, `RQC⁺`, and `RQC⁺⁺`
(Tables 2, 3, 5, Equation (10), plus standard classical `if`/`while` rules),
mutually defined with its reflexive-transitive closure `RQCMultiStep` (`→*`) used in `(QC)`. -/
inductive RQCStep (mode : CallMode)
    (env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity) :
    (X : Finset QVar) →
      RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X →
      RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X → Prop where
  | sk {X : Finset QVar} (σ : Store CVar CVal) (ψ : QState tyOf B X) :
      RQCStep mode env X (some .skip, σ, ψ) (none, σ, ψ)
  | sc_step {X : Finset QVar}
      {C₁ C₁' C₂ : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
      {σ σ' : Store CVar CVal} {ψ ψ' : QState tyOf B X} :
      RQCStep mode env X (some C₁, σ, ψ) (some C₁', σ', ψ') →
      RQCStep mode env X (some (.seq C₁ C₂), σ, ψ) (some (.seq C₁' C₂), σ', ψ')
  | sc_term {X : Finset QVar}
      {C₁ C₂ : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
      {σ σ' : Store CVar CVal} {ψ ψ' : QState tyOf B X} :
      RQCStep mode env X (some C₁, σ, ψ) (none, σ', ψ') →
      RQCStep mode env X (some (.seq C₁ C₂), σ, ψ) (some C₂, σ', ψ')
  | as {X : Finset QVar} {m : ℕ} (xs : Fin m ↪ CVar)
      (ts : Fin m → Store CVar CVal → CVal)
      (σ : Store CVar CVal) (ψ : QState tyOf B X) :
      RQCStep mode env X (some (.assign xs ts), σ, ψ)
        (none, updateSimul σ xs (fun i ↦ ts i σ), ψ)
  | ga {X : Finset QVar} {k : ℕ} {τs : Fin k → QTy}
      (regs : (i : Fin k) → TypedQVarExpr CVar CVal tyOf (τs i))
      (U : Store CVar CVal → Matrix.unitaryGroup (RegBasis B τs) ℂ)
      (σ : Store CVar CVal) (ψ : QState tyOf B X)
      (hinj : Function.Injective fun i ↦ (regs i).eval σ)
      (hsub : regFinset ⟨fun i ↦ (regs i).eval σ, hinj⟩ ⊆ X) :
      RQCStep mode env X (some (.gate regs U), σ, ψ)
        (none, σ, unitaryEquiv
          (liftUnitary tyOf B X ⟨fun i ↦ (regs i).eval σ, hinj⟩
            (fun i ↦ (regs i).ty_eq σ) hsub (U σ)) ψ)
  | ite_true {X : Finset QVar} (b : Store CVar CVal → Bool)
      (C₁ C₂ : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
      (σ : Store CVar CVal) (ψ : QState tyOf B X) (hb : b σ = true) :
      RQCStep mode env X (some (.ite b C₁ C₂), σ, ψ) (some C₁, σ, ψ)
  | ite_false {X : Finset QVar} (b : Store CVar CVal → Bool)
      (C₁ C₂ : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
      (σ : Store CVar CVal) (ψ : QState tyOf B X) (hb : b σ = false) :
      RQCStep mode env X (some (.ite b C₁ C₂), σ, ψ) (some C₂, σ, ψ)
  | while_true {X : Finset QVar} (b : Store CVar CVal → Bool)
      (C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
      (σ : Store CVar CVal) (ψ : QState tyOf B X) (hb : b σ = true) :
      RQCStep mode env X (some (.while b C), σ, ψ) (some (.seq C (.while b C)), σ, ψ)
  | while_false {X : Finset QVar} (b : Store CVar CVal → Bool)
      (C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
      (σ : Store CVar CVal) (ψ : QState tyOf B X) (hb : b σ = false) :
      RQCStep mode env X (some (.while b C), σ, ψ) (none, σ, ψ)
  | qc {X : Finset QVar} {k d : ℕ} {τs : Fin k → QTy}
      (regs : (i : Fin k) → TypedQVarExpr CVar CVal tyOf (τs i))
      (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
      (branches : Fin d → RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
      (σ σ' : Store CVar CVal)
      (hinj : Function.Injective fun i ↦ (regs i).eval σ)
      (hsub : regFinset ⟨fun i ↦ (regs i).eval σ, hinj⟩ ⊆ X)
      (α : Fin d → ℂ)
      (θ θ' : Fin d → QState tyOf B (X \ regFinset ⟨fun i ↦ (regs i).eval σ, hinj⟩))
      (ψ : QState tyOf B X)
      (hψ : ψ = ∑ i : Fin d, α i •
        embedProd tyOf B X ⟨fun i ↦ (regs i).eval σ, hinj⟩
          (fun i ↦ (regs i).ty_eq σ) hsub (basis i) (θ i))
      (hbr : ∀ i : Fin d,
        RQCMultiStep mode env (X \ regFinset ⟨fun i ↦ (regs i).eval σ, hinj⟩)
          (some (branches i), σ, θ i) (none, σ', θ' i)) :
      RQCStep mode env X (some (.qif regs basis branches), σ, ψ)
        (none, σ', ∑ i : Fin d, α i •
          embedProd tyOf B X ⟨fun i ↦ (regs i).eval σ, hinj⟩
            (fun i ↦ (regs i).ty_eq σ) hsub (basis i) (θ' i))
  | bs {X : Finset QVar} {m : ℕ} (xs : Fin m ↪ CVar)
      (ts : Fin m → Store CVar CVal → CVal)
      (body : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
      (σ : Store CVar CVal) (ψ : QState tyOf B X) :
      RQCStep mode env X (some (.block xs ts body), σ, ψ)
        (some (.seq (.seq (.assign xs ts) body) (.assign xs (fun i _ ↦ σ (xs i)))), σ, ψ)
  | cr {X : Finset QVar} (P : Proc)
      (args : Fin (arity P) → Store CVar CVal → CVal)
      (σ : Store CVar CVal) (ψ : QState tyOf B X)
      (hmode : mode = .copy) (har : arity P = 0) :
      RQCStep mode env X (some (.call P args), σ, ψ) (some (env P).body, σ, ψ)
  | rc {X : Finset QVar} (P : Proc)
      (args : Fin (arity P) → Store CVar CVal → CVal)
      (σ : Store CVar CVal) (ψ : QState tyOf B X)
      (hmode : mode = .param) :
      RQCStep mode env X (some (.call P args), σ, ψ)
        (some (.block (env P).params args (env P).body), σ, ψ)

/-- Reflexive-transitive closure `→*` of `RQCStep`. -/
inductive RQCMultiStep (mode : CallMode)
    (env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity) :
    (X : Finset QVar) →
      RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X →
      RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X → Prop where
  | refl {X : Finset QVar}
      (cfg : RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X) :
      RQCMultiStep mode env X cfg cfg
  | head {X : Finset QVar}
      {cfg₁ cfg₂ cfg₃ : RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X} :
      RQCStep mode env X cfg₁ cfg₂ →
      RQCMultiStep mode env X cfg₂ cfg₃ →
      RQCMultiStep mode env X cfg₁ cfg₃

end

/-- A single `RQCStep` yields a one-step `RQCMultiStep`. -/
theorem rqcMultiStep_single {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {cfg₁ cfg₂ : RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X}
    (h : RQCStep tyOf B arity mode env X cfg₁ cfg₂) :
    RQCMultiStep tyOf B arity mode env X cfg₁ cfg₂ :=
  .head h (.refl cfg₂)

/-- Transitivity of `RQCMultiStep`. -/
theorem rqcMultiStep_trans {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {cfg₁ cfg₂ cfg₃ : RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X} :
    RQCMultiStep tyOf B arity mode env X cfg₁ cfg₂ →
    RQCMultiStep tyOf B arity mode env X cfg₂ cfg₃ →
    RQCMultiStep tyOf B arity mode env X cfg₁ cfg₃
  | .refl _, h23 => h23
  | .head hstep hrest, h23 => .head hstep (rqcMultiStep_trans hrest h23)

private theorem rqcMultiStep_to_reflTransGen {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {cfg₁ cfg₂ : RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X} :
    RQCMultiStep tyOf B arity mode env X cfg₁ cfg₂ →
    Relation.ReflTransGen (RQCStep tyOf B arity mode env X) cfg₁ cfg₂
  | .refl _ => .refl
  | .head hstep hrest => .head hstep (rqcMultiStep_to_reflTransGen hrest)

/-- `RQCMultiStep` coincides with `Relation.ReflTransGen (RQCStep ...)`. -/
theorem rqcMultiStep_iff_reflTransGen {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {cfg₁ cfg₂ : RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X} :
    RQCMultiStep tyOf B arity mode env X cfg₁ cfg₂ ↔
      Relation.ReflTransGen (RQCStep tyOf B arity mode env X) cfg₁ cfg₂ := by
  constructor
  · exact rqcMultiStep_to_reflTransGen tyOf B arity
  · intro h
    refine Relation.ReflTransGen.head_induction_on h (.refl _) ?_
    intro a b hab _ ih
    exact .head hab ih

/-- `RQCMultiStep` coincides with `∃ n, Relation.RelatesInSteps (RQCStep ...) cfg₁ cfg₂ n`
from `Cslib`. -/
theorem rqcMultiStep_iff_exists_relatesInSteps {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {cfg₁ cfg₂ : RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X} :
    RQCMultiStep tyOf B arity mode env X cfg₁ cfg₂ ↔
      ∃ n, Relation.RelatesInSteps (RQCStep tyOf B arity mode env X) cfg₁ cfg₂ n := by
  rw [rqcMultiStep_iff_reflTransGen]
  constructor
  · exact Relation.ReflTransGen.relatesInSteps
  · rintro ⟨n, hn⟩
    exact Relation.RelatesInSteps.reflTransGen hn

/-- Lift a terminating multi-step execution of `C₁` into `C₁; C₂` reaching `C₂`. -/
theorem rqcMultiStep_seq_left {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {C₁ C₂ : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ σ' : Store CVar CVal} {ψ ψ' : QState tyOf B X}
    (h : RQCMultiStep tyOf B arity mode env X (some C₁, σ, ψ) (none, σ', ψ')) :
    RQCMultiStep tyOf B arity mode env X (some (.seq C₁ C₂), σ, ψ) (some C₂, σ', ψ') := by
  have hrtg := (rqcMultiStep_iff_reflTransGen tyOf B arity).mp h
  have haux : ∀ cfg₁ cfg₂,
      Relation.ReflTransGen (RQCStep tyOf B arity mode env X) cfg₁ cfg₂ →
      ∀ (C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
        (σ₁ σ₂ : Store CVar CVal) (φ₁ φ₂ : QState tyOf B X),
        cfg₁ = (some C, σ₁, φ₁) → cfg₂ = (none, σ₂, φ₂) →
        RQCMultiStep tyOf B arity mode env X (some (.seq C C₂), σ₁, φ₁) (some C₂, σ₂, φ₂) := by
    intro cfg₁ cfg₂ hrel
    refine Relation.ReflTransGen.head_induction_on hrel ?_ ?_
    · intro C σ₁ σ₂ φ₁ φ₂ h1 h2
      rw [h1] at h2
      cases h2
    · intro a b hab hbc ih C σ₁ σ₂ φ₁ φ₂ ha hc
      subst ha
      rcases b with ⟨opt, σb, φb⟩
      cases opt with
      | none =>
          have hbe : σb = σ₂ ∧ φb = φ₂ := by
            have hinv : ∀ u v,
                Relation.ReflTransGen (RQCStep tyOf B arity mode env X) u v →
                ∀ s f, u = (none, s, f) → v = (none, s, f) := by
              intro u v huv
              refine Relation.ReflTransGen.head_induction_on huv ?_ ?_
              · intro s f h0; exact h0
              · intro x y hxy _ _ s f hx; subst hx; cases hxy
            have hfin := hinv _ _ hbc σb φb rfl
            rw [hc] at hfin
            exact ⟨(Prod.mk.inj (Prod.mk.inj hfin).2).1.symm,
              (Prod.mk.inj (Prod.mk.inj hfin).2).2.symm⟩
          rcases hbe with ⟨rfl, rfl⟩
          exact rqcMultiStep_single tyOf B arity (.sc_term hab)
      | some C' =>
          exact .head (.sc_step hab) (ih C' σb σ₂ φb φ₂ rfl hc)
  exact haux _ _ hrtg C₁ σ σ' ψ ψ' rfl rfl

/-! ### Big-Step Unitary Semantics, Adequacy, Unitarity, and Determinism -/

/-- Big-step unitary semantics `RQCUnitEval`: `(C, σ)` terminates in classical state `σ'`
with quantum unitary transformation `U : U(ℋ_X)`. -/
inductive RQCUnitEval (mode : CallMode)
    (env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity) :
    (X : Finset QVar) →
      RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity →
      Store CVar CVal → Store CVar CVal →
      Matrix.unitaryGroup (QConfig tyOf B X) ℂ → Prop where
  | skip {X : Finset QVar} (σ : Store CVar CVal) :
      RQCUnitEval mode env X .skip σ σ 1
  | assign {X : Finset QVar} {m : ℕ} (xs : Fin m ↪ CVar)
      (ts : Fin m → Store CVar CVal → CVal) (σ : Store CVar CVal) :
      RQCUnitEval mode env X (.assign xs ts) σ (updateSimul σ xs (fun i ↦ ts i σ)) 1
  | gate {X : Finset QVar} {k : ℕ} {τs : Fin k → QTy}
      (regs : (i : Fin k) → TypedQVarExpr CVar CVal tyOf (τs i))
      (U : Store CVar CVal → Matrix.unitaryGroup (RegBasis B τs) ℂ)
      (σ : Store CVar CVal)
      (hinj : Function.Injective fun i ↦ (regs i).eval σ)
      (hsub : regFinset ⟨fun i ↦ (regs i).eval σ, hinj⟩ ⊆ X) :
      RQCUnitEval mode env X (.gate regs U) σ σ
        (liftUnitary tyOf B X ⟨fun i ↦ (regs i).eval σ, hinj⟩
          (fun i ↦ (regs i).ty_eq σ) hsub (U σ))
  | seq {X : Finset QVar}
      {C₁ C₂ : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
      {σ σ₁ σ₂ : Store CVar CVal}
      {U₁ U₂ : Matrix.unitaryGroup (QConfig tyOf B X) ℂ} :
      RQCUnitEval mode env X C₁ σ σ₁ U₁ →
      RQCUnitEval mode env X C₂ σ₁ σ₂ U₂ →
      RQCUnitEval mode env X (.seq C₁ C₂) σ σ₂ (U₂ * U₁)
  | ite_true {X : Finset QVar} {b : Store CVar CVal → Bool}
      {C₁ C₂ : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
      {σ σ' : Store CVar CVal} {U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
      (hb : b σ = true) :
      RQCUnitEval mode env X C₁ σ σ' U →
      RQCUnitEval mode env X (.ite b C₁ C₂) σ σ' U
  | ite_false {X : Finset QVar} {b : Store CVar CVal → Bool}
      {C₁ C₂ : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
      {σ σ' : Store CVar CVal} {U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
      (hb : b σ = false) :
      RQCUnitEval mode env X C₂ σ σ' U →
      RQCUnitEval mode env X (.ite b C₁ C₂) σ σ' U
  | while_true {X : Finset QVar} {b : Store CVar CVal → Bool}
      {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
      {σ σ₁ σ₂ : Store CVar CVal}
      {U₁ U₂ : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
      (hb : b σ = true) :
      RQCUnitEval mode env X C σ σ₁ U₁ →
      RQCUnitEval mode env X (.while b C) σ₁ σ₂ U₂ →
      RQCUnitEval mode env X (.while b C) σ σ₂ (U₂ * U₁)
  | while_false {X : Finset QVar} {b : Store CVar CVal → Bool}
      {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
      {σ : Store CVar CVal} (hb : b σ = false) :
      RQCUnitEval mode env X (.while b C) σ σ 1
  | qif {X : Finset QVar} {k d : ℕ} {τs : Fin k → QTy}
      (regs : (i : Fin k) → TypedQVarExpr CVar CVal tyOf (τs i))
      (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs))
      (branches : Fin d → RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
      {σ σ' : Store CVar CVal}
      (hinj : Function.Injective fun i ↦ (regs i).eval σ)
      (hsub : regFinset ⟨fun i ↦ (regs i).eval σ, hinj⟩ ⊆ X)
      (Us : Fin d →
        Matrix.unitaryGroup (QConfig tyOf B (X \ regFinset ⟨fun i ↦ (regs i).eval σ, hinj⟩)) ℂ)
      (hbr : ∀ i : Fin d,
        RQCUnitEval mode env (X \ regFinset ⟨fun i ↦ (regs i).eval σ, hinj⟩)
          (branches i) σ σ' (Us i)) :
      RQCUnitEval mode env X (.qif regs basis branches) σ σ'
        (multiplexorUnitary tyOf B X ⟨fun i ↦ (regs i).eval σ, hinj⟩
          (fun i ↦ (regs i).ty_eq σ) hsub basis Us)
  | block {X : Finset QVar} {m : ℕ} (xs : Fin m ↪ CVar)
      (ts : Fin m → Store CVar CVal → CVal)
      {body : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
      {σ σ₁ : Store CVar CVal} {U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ} :
      RQCUnitEval mode env X body (updateSimul σ xs (fun i ↦ ts i σ)) σ₁ U →
      RQCUnitEval mode env X (.block xs ts body) σ
        (updateSimul σ₁ xs (fun i ↦ σ (xs i))) U
  | call_copy {X : Finset QVar} {P : Proc}
      {args : Fin (arity P) → Store CVar CVal → CVal}
      {σ σ' : Store CVar CVal} {U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
      (hmode : mode = .copy) (har : arity P = 0) :
      RQCUnitEval mode env X (env P).body σ σ' U →
      RQCUnitEval mode env X (.call P args) σ σ' U
  | call_param {X : Finset QVar} {P : Proc}
      {args : Fin (arity P) → Store CVar CVal → CVal}
      {σ σ' : Store CVar CVal} {U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
      (hmode : mode = .param) :
      RQCUnitEval mode env X (.block (env P).params args (env P).body) σ σ' U →
      RQCUnitEval mode env X (.call P args) σ σ' U

/-- Convenience rule for `if b then C fi` when `b σ = true`. -/
theorem RQCUnitEval.iteSkip_true {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {b : Store CVar CVal → Bool}
    {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ σ' : Store CVar CVal} {U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
    (hb : b σ = true) (h : RQCUnitEval tyOf B arity mode env X C σ σ' U) :
    RQCUnitEval tyOf B arity mode env X (RQCProg.iteSkip tyOf B arity b C) σ σ' U :=
  .ite_true hb h

/-- Convenience rule for `if b then C fi` when `b σ = false`. -/
theorem RQCUnitEval.iteSkip_false {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {b : Store CVar CVal → Bool}
    {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ : Store CVar CVal} (hb : b σ = false) :
    RQCUnitEval tyOf B arity mode env X (RQCProg.iteSkip tyOf B arity b C) σ σ 1 :=
  .ite_false hb (.skip σ)

/-- Convenience rule for `block` when the body leaves the initialized store unchanged. -/
theorem RQCUnitEval.block_preserve {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {m : ℕ} (xs : Fin m ↪ CVar) (ts : Fin m → Store CVar CVal → CVal)
    {body : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ : Store CVar CVal} {U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
    (h : RQCUnitEval tyOf B arity mode env X body (updateSimul σ xs (fun i ↦ ts i σ))
      (updateSimul σ xs (fun i ↦ ts i σ)) U) :
    RQCUnitEval tyOf B arity mode env X (.block xs ts body) σ σ U := by
  have hb := RQCUnitEval.block xs ts h
  rwa [updateSimul_restore] at hb

/-- Convenience rule for a parameterized procedure call `(RC)` whose body preserves the store. -/
theorem RQCUnitEval.call_param_preserve
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {P : Proc} {args : Fin (arity P) → Store CVar CVal → CVal}
    {σ : Store CVar CVal} {U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
    (h : RQCUnitEval tyOf B arity .param env X (env P).body
      (updateSimul σ (env P).params (fun i ↦ args i σ))
      (updateSimul σ (env P).params (fun i ↦ args i σ)) U) :
    RQCUnitEval tyOf B arity .param env X (.call P args) σ σ U :=
  .call_param rfl (.block_preserve tyOf B arity (env P).params args h)

private lemma fin_nonempty_of_basis {QTy : Type} (B : QTy → Type)
    [∀ τ, Fintype (B τ)] [∀ τ, Nonempty (B τ)] {k d : ℕ} {τs : Fin k → QTy}
    (basis : OrthonormalBasis (Fin d) ℂ (RegHilbert B τs)) : Nonempty (Fin d) := by
  classical
  by_contra h
  have hd0 : d = 0 := by
    cases d with
    | zero => rfl
    | succ m => exact (h ⟨⟨0, Nat.succ_pos m⟩⟩).elim
  subst hd0
  let x₀ : RegBasis B τs := fun i ↦ Classical.arbitrary (B (τs i))
  have hnorm : ‖(ket x₀ : RegHilbert B τs)‖ = 1 := norm_ket x₀
  have hrepr : basis.repr (ket x₀) = 0 := Subsingleton.elim _ _
  have hzero : ‖(ket x₀ : RegHilbert B τs)‖ = 0 := by
    rw [← basis.repr.norm_map, hrepr, norm_zero]
  rw [hnorm] at hzero
  exact one_ne_zero hzero

/-- Determinism of `RQCUnitEval`: when all quantum types have nonempty basis sets, every
program-store pair `(C, σ)` determines at most one final store `σ'` and unitary `U`. -/
theorem rqcUnitEval_deterministic [∀ τ, Nonempty (B τ)] {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ σ₁ σ₂ : Store CVar CVal}
    {U₁ U₂ : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
    (h₁ : RQCUnitEval tyOf B arity mode env X C σ σ₁ U₁)
    (h₂ : RQCUnitEval tyOf B arity mode env X C σ σ₂ U₂) :
    σ₁ = σ₂ ∧ U₁ = U₂ := by
  induction h₁ generalizing σ₂ with
  | skip =>
      cases h₂
      exact ⟨rfl, rfl⟩
  | assign =>
      cases h₂
      exact ⟨rfl, rfl⟩
  | gate =>
      cases h₂
      exact ⟨rfl, rfl⟩
  | seq _ _ ih1 ih2 =>
      cases h₂ with
      | seq h21 h22 =>
          obtain ⟨rfl, rfl⟩ := ih1 h21
          obtain ⟨rfl, rfl⟩ := ih2 h22
          exact ⟨rfl, rfl⟩
  | ite_true hb _ ih =>
      cases h₂ with
      | ite_true _ h2' => exact ih h2'
      | ite_false hb' _ => rw [hb] at hb'; cases hb'
  | ite_false hb _ ih =>
      cases h₂ with
      | ite_true hb' _ => rw [hb] at hb'; cases hb'
      | ite_false _ h2' => exact ih h2'
  | while_true hb _ _ ih1 ih2 =>
      cases h₂ with
      | while_true _ h21 h22 =>
          obtain ⟨rfl, rfl⟩ := ih1 h21
          obtain ⟨rfl, rfl⟩ := ih2 h22
          exact ⟨rfl, rfl⟩
      | while_false hb' => rw [hb] at hb'; cases hb'
  | while_false hb =>
      cases h₂ with
      | while_true hb' _ _ => rw [hb] at hb'; cases hb'
      | while_false _ => exact ⟨rfl, rfl⟩
  | qif regs basis branches hinj hsub Us _ ih =>
      cases h₂ with
      | qif _ _ _ _ _ Us₂ hbr₂ =>
          obtain ⟨i₀⟩ := fin_nonempty_of_basis B basis
          obtain ⟨rfl, _⟩ := ih i₀ (hbr₂ i₀)
          have hUs : Us = Us₂ := by
            funext i
            exact (ih i (hbr₂ i)).2
          subst hUs
          exact ⟨rfl, rfl⟩
  | block xs ts _ ih =>
      cases h₂ with
      | block _ _ h2' =>
          obtain ⟨rfl, rfl⟩ := ih h2'
          exact ⟨rfl, rfl⟩
  | call_copy hm _ _ ih =>
      cases h₂ with
      | call_copy _ _ h2' => exact ih h2'
      | call_param hm' _ => rw [hm] at hm'; cases hm'
  | call_param hm _ ih =>
      cases h₂ with
      | call_copy hm' _ _ => rw [hm] at hm'; cases hm'
      | call_param _ h2' => exact ih h2'

/-- Completeness of big-step `RQCUnitEval` with respect to small-step `RQCMultiStep`:
every derivation `RQCUnitEval X C σ σ' U` induces `(C, σ, |ψ⟩) →* (↓, σ', U|ψ⟩)` for all `|ψ⟩`. -/
theorem rqcMultiStep_of_unitEval {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ σ' : Store CVar CVal} {U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ}
    (h : RQCUnitEval tyOf B arity mode env X C σ σ' U) :
    ∀ ψ : QState tyOf B X,
      RQCMultiStep tyOf B arity mode env X (some C, σ, ψ) (none, σ', unitaryEquiv U ψ) := by
  induction h with
  | skip σ =>
      intro ψ
      rw [unitaryEquiv_one]
      exact rqcMultiStep_single tyOf B arity (.sk σ ψ)
  | assign xs ts σ =>
      intro ψ
      rw [unitaryEquiv_one]
      exact rqcMultiStep_single tyOf B arity (.as xs ts σ ψ)
  | gate regs U σ hinj hsub =>
      intro ψ
      exact rqcMultiStep_single tyOf B arity (.ga regs U σ ψ hinj hsub)
  | seq _ _ ih1 ih2 =>
      intro ψ
      rw [unitaryEquiv_mul]
      exact rqcMultiStep_trans tyOf B arity
        (rqcMultiStep_seq_left tyOf B arity (ih1 ψ)) (ih2 _)
  | ite_true hb _ ih =>
      intro ψ
      exact .head (.ite_true _ _ _ _ ψ hb) (ih ψ)
  | ite_false hb _ ih =>
      intro ψ
      exact .head (.ite_false _ _ _ _ ψ hb) (ih ψ)
  | while_true hb _ _ ih1 ih2 =>
      intro ψ
      rw [unitaryEquiv_mul]
      exact .head (.while_true _ _ _ ψ hb)
        (rqcMultiStep_trans tyOf B arity (rqcMultiStep_seq_left tyOf B arity (ih1 ψ)) (ih2 _))
  | while_false hb =>
      intro ψ
      rw [unitaryEquiv_one]
      exact rqcMultiStep_single tyOf B arity (.while_false _ _ _ ψ hb)
  | qif regs basis branches hinj hsub Us _ ih =>
      intro ψ
      let r : Fin _ ↪ QVar := ⟨fun i ↦ (regs i).eval _, hinj⟩
      let θ := sliceState tyOf B _ r (fun i ↦ (regs i).ty_eq _) hsub basis ψ
      have hdecomp : ψ = ∑ i, (1 : ℂ) •
          embedProd tyOf B _ r (fun i ↦ (regs i).ty_eq _) hsub (basis i) (θ i) := by
        simpa [one_smul] using
          (sum_embedProd_sliceState tyOf B _ r (fun i ↦ (regs i).ty_eq _) hsub basis ψ).symm
      have hstep := RQCStep.qc (tyOf := tyOf) (B := B) (arity := arity) (mode := mode) (env := env)
        regs basis branches _ _ hinj hsub (fun _ ↦ 1) θ (fun i ↦ unitaryEquiv (Us i) (θ i))
        ψ hdecomp (fun i ↦ ih i (θ i))
      have hout :
          (∑ i, (1 : ℂ) • embedProd tyOf B _ r (fun i ↦ (regs i).ty_eq _) hsub (basis i)
              (unitaryEquiv (Us i) (θ i))) =
            unitaryEquiv (multiplexorUnitary tyOf B _ r (fun i ↦ (regs i).ty_eq _) hsub basis Us)
              ψ := by
        conv_rhs => rw [hdecomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, unitaryEquiv_multiplexorUnitary_embedProd]
      rw [← hout]
      exact rqcMultiStep_single tyOf B arity hstep
  | @block Xb mb xs ts body σb σ₁ Ub _ ih =>
      intro ψ
      have h1 : RQCMultiStep tyOf B arity mode env Xb
          (some (.seq (.assign xs ts) body), σb, ψ)
          (none, σ₁, unitaryEquiv Ub ψ) :=
        rqcMultiStep_trans tyOf B arity
          (rqcMultiStep_seq_left tyOf B arity (rqcMultiStep_single tyOf B arity (.as xs ts σb ψ)))
          (ih ψ)
      have h2 : RQCMultiStep tyOf B arity mode env Xb
          (some (.seq (.seq (.assign xs ts) body) (.assign xs (fun i _ ↦ σb (xs i)))), σb, ψ)
          (none, updateSimul σ₁ xs (fun i ↦ σb (xs i)), unitaryEquiv Ub ψ) :=
        rqcMultiStep_trans tyOf B arity
          (rqcMultiStep_seq_left tyOf B arity h1)
          (rqcMultiStep_single tyOf B arity
            (.as xs (fun i _ ↦ σb (xs i)) σ₁ (unitaryEquiv Ub ψ)))
      exact .head (.bs xs ts body σb ψ) h2
  | call_copy hm har _ ih =>
      intro ψ
      exact .head (.cr _ _ _ ψ hm har) (ih ψ)
  | call_param hm _ ih =>
      intro ψ
      exact .head (.rc _ _ _ ψ hm) (ih ψ)

private def stepEvalInv (mode : CallMode)
    (env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity) {X : Finset QVar} :
    RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X →
    RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X → Prop
  | (some C, σ, ψ), (none, σ', ψ') =>
      ∃ U, RQCUnitEval tyOf B arity mode env X C σ σ' U ∧ ψ' = unitaryEquiv U ψ
  | (some C, σ, ψ), (some C', σ₁, ψ₁) =>
      ∀ σ' U', RQCUnitEval tyOf B arity mode env X C' σ₁ σ' U' →
        ∃ U, RQCUnitEval tyOf B arity mode env X C σ σ' U ∧
          unitaryEquiv U ψ = unitaryEquiv U' ψ₁
  | (none, σ, ψ), (none, σ', ψ') => σ' = σ ∧ ψ' = ψ
  | (none, _, _), (some _, _, _) => False

private theorem rqcMultiStep_to_evalInv {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {cfg₁ cfg₂ : RQCConfig (CVar := CVar) (CVal := CVal) tyOf B arity X}
    (h : RQCMultiStep tyOf B arity mode env X cfg₁ cfg₂) :
    stepEvalInv tyOf B arity mode env cfg₁ cfg₂ := by
  refine @RQCMultiStep.rec (CVar := CVar) (CVal := CVal) (QVar := QVar) (QTy := QTy)
      (Proc := Proc) _ tyOf B _ _ arity mode env
      (motive_1 := fun _ c₁ c₂ _ ↦ stepEvalInv tyOf B arity mode env c₁ c₂)
      (motive_2 := fun _ c₁ c₂ _ ↦ stepEvalInv tyOf B arity mode env c₁ c₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ X cfg₁ cfg₂ h
  · intro X' σ ψ
    exact ⟨1, .skip σ, (unitaryEquiv_one ψ).symm⟩
  · intro X' C₁ C₁' C₂ σ σ' ψ ψ' _ ih σf U' hU'
    cases hU' with
    | seq h1 h2 =>
        obtain ⟨U₁, hU₁, heq⟩ := ih _ _ h1
        refine ⟨_ * U₁, .seq hU₁ h2, ?_⟩
        rw [unitaryEquiv_mul, unitaryEquiv_mul, heq]
  · intro X' C₁ C₂ σ σ' ψ ψ' _ ih σf U₂ h2
    obtain ⟨U₁, hU₁, hψ₁⟩ := ih
    refine ⟨U₂ * U₁, .seq hU₁ h2, ?_⟩
    rw [unitaryEquiv_mul, ← hψ₁]
  · intro X' m xs ts σ ψ
    exact ⟨1, .assign xs ts σ, (unitaryEquiv_one ψ).symm⟩
  · intro X' k τs regs U σ ψ hinj hsub
    exact ⟨_, .gate regs U σ hinj hsub, rfl⟩
  · intro X' b C₁ C₂ σ ψ hb
    exact fun _ U' hU' ↦ ⟨U', .ite_true hb hU', rfl⟩
  · intro X' b C₁ C₂ σ ψ hb
    exact fun _ U' hU' ↦ ⟨U', .ite_false hb hU', rfl⟩
  · intro X' b C σ ψ hb σ' U' hU'
    cases hU' with
    | seq h1 h2 => exact ⟨_, .while_true hb h1 h2, rfl⟩
  · intro X' b C σ ψ hb
    exact ⟨1, .while_false hb, (unitaryEquiv_one ψ).symm⟩
  · intro X' k d τs regs basis branches σ σ' hinj hsub α θ θ' ψ hψ _ ih
    let Us := fun i ↦ Classical.choose (ih i)
    have hUs_eval : ∀ i, RQCUnitEval tyOf B arity mode env
        (X' \ regFinset ⟨fun j ↦ (regs j).eval σ, hinj⟩) (branches i) σ σ' (Us i) :=
      fun i ↦ (Classical.choose_spec (ih i)).1
    have hUs_eq : ∀ i, θ' i = unitaryEquiv (Us i) (θ i) :=
      fun i ↦ (Classical.choose_spec (ih i)).2
    refine ⟨multiplexorUnitary tyOf B X' ⟨fun j ↦ (regs j).eval σ, hinj⟩
      (fun j ↦ (regs j).ty_eq σ) hsub basis Us,
      .qif regs basis branches hinj hsub Us hUs_eval, ?_⟩
    rw [hψ, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, unitaryEquiv_multiplexorUnitary_embedProd, hUs_eq i]
  · intro X' m xs ts body σ ψ σ' U' hU'
    cases hU' with
    | seq h12 h3 =>
        cases h3 with
        | assign =>
            cases h12 with
            | seq h1 h2 =>
                cases h1 with
                | assign =>
                    refine ⟨_, .block xs ts h2, ?_⟩
                    rw [one_mul, mul_one]
  · intro X' P args σ ψ hm har
    exact fun _ U' hU' ↦ ⟨U', .call_copy hm har hU', rfl⟩
  · intro X' P args σ ψ hm
    exact fun _ U' hU' ↦ ⟨U', .call_param hm hU', rfl⟩
  · intro X' cfg
    rcases cfg with ⟨opt, σ, ψ⟩
    cases opt with
    | none => exact ⟨rfl, rfl⟩
    | some C => exact fun _ U' hU' ↦ ⟨U', hU', rfl⟩
  · intro X' c₁ c₂ c₃ hstep _ ih1 ih2
    rcases c₁ with ⟨opt₁, σ₁, ψ₁⟩
    rcases c₂ with ⟨opt₂, σ₂, ψ₂⟩
    rcases c₃ with ⟨opt₃, σ₃, ψ₃⟩
    cases opt₁ with
    | none => cases hstep
    | some C₁ =>
        cases opt₂ with
        | none =>
            cases opt₃ with
            | some _ => exact False.elim ih2
            | none =>
                rcases ih2 with ⟨rfl, rfl⟩
                exact ih1
        | some C₂ =>
            cases opt₃ with
            | none =>
                obtain ⟨U₂, hU₂, hψ'⟩ := ih2
                obtain ⟨U, hU, hψ⟩ := ih1 σ₃ U₂ hU₂
                exact ⟨U, hU, hψ'.trans hψ.symm⟩
            | some C₃ =>
                intro σ' U₃ hU₃
                obtain ⟨U₂, hU₂, h23⟩ := ih2 σ' U₃ hU₃
                obtain ⟨U, hU, h12⟩ := ih1 σ' U₂ hU₂
                exact ⟨U, hU, h12.trans h23⟩

/-- Soundness of small-step `RQCMultiStep` with respect to big-step unitary semantics
`RQCUnitEval`: every terminating execution `(C, σ, |ψ⟩) →* (↓, σ', |ψ'⟩)` is realized by a
unitary `U` satisfying `RQCUnitEval X C σ σ' U` and `|ψ'⟩ = U |ψ⟩`. -/
theorem rqcUnitEval_of_multiStep {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ σ' : Store CVar CVal} {ψ ψ' : QState tyOf B X}
    (h : RQCMultiStep tyOf B arity mode env X (some C, σ, ψ) (none, σ', ψ')) :
    ∃ U, RQCUnitEval tyOf B arity mode env X C σ σ' U ∧ ψ' = unitaryEquiv U ψ :=
  rqcMultiStep_to_evalInv tyOf B arity h

/-- Full adequacy between small-step `RQCMultiStep` and big-step unitary `RQCUnitEval`. -/
theorem rqcMultiStep_iff_unitEval {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ σ' : Store CVar CVal} {ψ ψ' : QState tyOf B X} :
    RQCMultiStep tyOf B arity mode env X (some C, σ, ψ) (none, σ', ψ') ↔
      ∃ U, RQCUnitEval tyOf B arity mode env X C σ σ' U ∧ ψ' = unitaryEquiv U ψ := by
  constructor
  · exact rqcUnitEval_of_multiStep tyOf B arity
  · rintro ⟨U, hU, rfl⟩
    exact rqcMultiStep_of_unitEval tyOf B arity hU ψ

/-- Unitary soundness of `QC⁺`, `RQC⁺`, and `RQC⁺⁺`: any terminating execution from `(C, σ, |ψ⟩)`
induces a unitary operator `U` (independent of `|ψ⟩`) acting uniformly on all input states and
preserving norm `‖ψ'‖ = ‖ψ‖`. -/
theorem rqcMultiStep_unitary_soundness {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ σ' : Store CVar CVal} {ψ ψ' : QState tyOf B X}
    (h : RQCMultiStep tyOf B arity mode env X (some C, σ, ψ) (none, σ', ψ')) :
    ∃ U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ,
      (∀ φ : QState tyOf B X,
        RQCMultiStep tyOf B arity mode env X (some C, σ, φ) (none, σ', unitaryEquiv U φ)) ∧
      ψ' = unitaryEquiv U ψ ∧ ‖ψ'‖ = ‖ψ‖ := by
  obtain ⟨U, hU, rfl⟩ := rqcUnitEval_of_multiStep tyOf B arity h
  exact ⟨U, rqcMultiStep_of_unitEval tyOf B arity hU, rfl, (unitaryEquiv U).norm_map ψ⟩

/-- Terminating determinism of `QC⁺`, `RQC⁺`, and `RQC⁺⁺`: when all quantum types are nonempty,
two terminating executions from the same configuration `(C, σ, |ψ⟩)` yield the same classical
state and quantum state. -/
theorem rqcMultiStep_term_deterministic [∀ τ, Nonempty (B τ)] {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    {C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity}
    {σ σ₁ σ₂ : Store CVar CVal} {ψ ψ₁ ψ₂ : QState tyOf B X}
    (h₁ : RQCMultiStep tyOf B arity mode env X (some C, σ, ψ) (none, σ₁, ψ₁))
    (h₂ : RQCMultiStep tyOf B arity mode env X (some C, σ, ψ) (none, σ₂, ψ₂)) :
    σ₁ = σ₂ ∧ ψ₁ = ψ₂ := by
  obtain ⟨U₁, hU₁, rfl⟩ := rqcUnitEval_of_multiStep tyOf B arity h₁
  obtain ⟨U₂, hU₂, rfl⟩ := rqcUnitEval_of_multiStep tyOf B arity h₂
  obtain ⟨rfl, rfl⟩ := rqcUnitEval_deterministic tyOf B arity hU₁ hU₂
  exact ⟨rfl, rfl⟩

/-! ### Structural Language Theorems (Sections 4.1, 4.3, 6.1) -/

/-- Faithful embedding of a pure quantum circuit `C ∈ QC` (Section 3) into `RQCProg`
(and in particular `QC⁺`, Section 4). -/
noncomputable def embedQC :
    QCircuit tyOf B → RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity
  | .gate r hr U => .gate (fun i ↦ TypedQVarExpr.ofConst (r i) (hr i)) (fun _ ↦ U)
  | .seq C₁ C₂ => .seq (embedQC C₁) (embedQC C₂)
  | .qif r hr basis branches =>
      .qif (fun i ↦ TypedQVarExpr.ofConst (r i) (hr i)) basis (fun i ↦ embedQC (branches i))

/-- Embedding `C ∈ QC` preserves the quantum variable set `qv(C)` at every classical store. -/
theorem qvAt_embedQC (σ : Store CVar CVal) :
    ∀ C : QCircuit tyOf B,
      RQCProg.qvAt tyOf B arity (embedQC (CVar := CVar) (CVal := CVal) tyOf B arity C) σ = C.qv
  | .gate r _ _ => by
      ext q
      simp [embedQC, RQCProg.qvAt, TypedQVarExpr.ofConst, mem_regFinset]
  | .seq C₁ C₂ => by
      simp [embedQC, RQCProg.qvAt, qvAt_embedQC σ C₁, qvAt_embedQC σ C₂]
  | .qif r _ _ branches => by
      have hreg : (Finset.univ.image fun i ↦ r i) = regFinset r := by
        ext q; simp [mem_regFinset]
      simp [embedQC, RQCProg.qvAt, TypedQVarExpr.ofConst, hreg,
        fun i ↦ qvAt_embedQC σ (branches i)]

/-- Embedded well-formed `QC` circuits evaluate in `RQCUnitEval` to their exact `denoteQC`
unitary while preserving the classical store `σ`. -/
theorem rqcUnitEval_embedQC {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} (σ : Store CVar CVal) :
    ∀ (C : QCircuit tyOf B) (X : Finset QVar) (hC : C.WellFormed) (hsub : C.qv ⊆ X),
      RQCUnitEval tyOf B arity mode env X
        (embedQC (CVar := CVar) (CVal := CVal) tyOf B arity C) σ σ
        (denoteQC tyOf B X C hC hsub)
  | .gate r hr U, X, hC, hsub => by
      rw [denoteQC_gate]
      exact .gate (fun i ↦ TypedQVarExpr.ofConst (r i) (hr i)) (fun _ ↦ U) σ r.injective hsub
  | .seq C₁ C₂, X, hC, hsub => by
      rw [denoteQC_seq]
      exact .seq (rqcUnitEval_embedQC σ C₁ X hC.1 (Finset.union_subset_iff.mp hsub).1)
        (rqcUnitEval_embedQC σ C₂ X hC.2 (Finset.union_subset_iff.mp hsub).2)
  | .qif r hr basis branches, X, hC, hsub => by
      rw [denoteQC_qif_eq_multiplexor]
      exact .qif (fun i ↦ TypedQVarExpr.ofConst (r i) (hr i)) basis
        (fun i ↦ embedQC (CVar := CVar) (CVal := CVal) tyOf B arity (branches i))
        r.injective (Finset.union_subset_iff.mp hsub).1 _
        (fun i ↦ rqcUnitEval_embedQC σ (branches i) (X \ regFinset r) (hC.2 i)
          (Finset.subset_sdiff.mpr
            ⟨Finset.Subset.trans
                (Finset.subset_biUnion_of_mem (fun j ↦ (branches j).qv) (Finset.mem_univ i))
                (Finset.union_subset_iff.mp hsub).2,
             (hC.1 i).symm⟩))

/-- Faithful operational embedding of `QC` into `QC⁺`/`RQC⁺`/`RQC⁺⁺`: for any well-formed
`C ∈ QC` over `X ⊇ qv(C)`, `(embedQC C, σ, |ψ⟩) →* (↓, σ', |ψ'⟩)` holds iff `σ' = σ` and
`(C, |ψ⟩) →* (↓, |ψ'⟩)` in `QC`. -/
theorem rqcMultiStep_embedQC_iff [∀ τ, Nonempty (B τ)] {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity}
    (X : Finset QVar) (C : QCircuit tyOf B) (hC : C.WellFormed) (hsub : C.qv ⊆ X)
    (σ σ' : Store CVar CVal) (ψ ψ' : QState tyOf B X) :
    RQCMultiStep tyOf B arity mode env X
        (some (embedQC (CVar := CVar) (CVal := CVal) tyOf B arity C), σ, ψ) (none, σ', ψ') ↔
      σ' = σ ∧ QCMultiStep tyOf B X (some C, ψ) (none, ψ') := by
  have heval := rqcUnitEval_embedQC (mode := mode) (env := env) tyOf B arity σ C X hC hsub
  rw [rqcMultiStep_iff_unitEval, qcMultiStep_iff_denoteQC tyOf B X C hC hsub]
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨rfl, rfl⟩ := rqcUnitEval_deterministic tyOf B arity hU heval
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨denoteQC tyOf B X C hC hsub, heval, rfl⟩

/-- Section 4.3 (line 274): a block statement with an empty local variable tuple (`m = 0`)
has the exact same big-step unitary semantics as its body `C`. -/
theorem empty_block_unitEval_iff {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    (xs : Fin 0 ↪ CVar) (ts : Fin 0 → Store CVar CVal → CVal)
    (C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
    (σ σ' : Store CVar CVal) (U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ) :
    RQCUnitEval tyOf B arity mode env X (.block xs ts C) σ σ' U ↔
      RQCUnitEval tyOf B arity mode env X C σ σ' U := by
  constructor
  · intro h
    cases h with
    | block _ _ hbody =>
        simpa only [updateSimul_zero] using hbody
  · intro h
    have hb := RQCUnitEval.block xs ts (by rwa [updateSimul_zero] :
      RQCUnitEval tyOf B arity mode env X C (updateSimul σ xs (fun i ↦ ts i σ)) σ' U)
    rwa [updateSimul_zero] at hb

/-- Section 4.3 (line 274): an empty local-variable block `begin local ε := ε; C end` is
operationally equivalent to `C`. -/
theorem empty_block_multiStep_iff {mode : CallMode}
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B arity} {X : Finset QVar}
    (xs : Fin 0 ↪ CVar) (ts : Fin 0 → Store CVar CVal → CVal)
    (C : RQCProg (CVar := CVar) (CVal := CVal) tyOf B arity)
    (σ σ' : Store CVar CVal) (ψ ψ' : QState tyOf B X) :
    RQCMultiStep tyOf B arity mode env X (some (.block xs ts C), σ, ψ) (none, σ', ψ') ↔
      RQCMultiStep tyOf B arity mode env X (some C, σ, ψ) (none, σ', ψ') := by
  rw [rqcMultiStep_iff_unitEval, rqcMultiStep_iff_unitEval]
  simp only [empty_block_unitEval_iff]

/-- Section 6.1 (line 349): when every procedure has arity `0`, the copy rule `(CR)` of `RQC⁺`
and the recursive call rule `(RC)` of `RQC⁺⁺` coincide on big-step unitary semantics. -/
theorem arity_zero_unitEval_cr_iff_rc
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B (fun _ : Proc ↦ 0)} {X : Finset QVar}
    (C : RQCPlus CVar CVal tyOf B Proc) (σ σ' : Store CVar CVal)
    (U : Matrix.unitaryGroup (QConfig tyOf B X) ℂ) :
    RQCUnitEval tyOf B (fun _ : Proc ↦ 0) .copy env X C σ σ' U ↔
      RQCUnitEval tyOf B (fun _ : Proc ↦ 0) .param env X C σ σ' U := by
  constructor
  · intro h
    induction h with
    | skip σ => exact .skip σ
    | assign xs ts σ => exact .assign xs ts σ
    | gate regs U σ hinj hsub => exact .gate regs U σ hinj hsub
    | seq _ _ ih1 ih2 => exact .seq ih1 ih2
    | ite_true hb _ ih => exact .ite_true hb ih
    | ite_false hb _ ih => exact .ite_false hb ih
    | while_true hb _ _ ih1 ih2 => exact .while_true hb ih1 ih2
    | while_false hb => exact .while_false hb
    | qif regs basis branches hinj hsub Us _ ih =>
        exact .qif regs basis branches hinj hsub Us ih
    | block xs ts _ ih => exact .block xs ts ih
    | call_copy _ _ _ ih =>
        exact .call_param rfl
          ((empty_block_unitEval_iff tyOf B (fun _ : Proc ↦ 0) _ _ _ _ _ _).mpr ih)
    | call_param hm _ => cases hm
  · intro h
    induction h with
    | skip σ => exact .skip σ
    | assign xs ts σ => exact .assign xs ts σ
    | gate regs U σ hinj hsub => exact .gate regs U σ hinj hsub
    | seq _ _ ih1 ih2 => exact .seq ih1 ih2
    | ite_true hb _ ih => exact .ite_true hb ih
    | ite_false hb _ ih => exact .ite_false hb ih
    | while_true hb _ _ ih1 ih2 => exact .while_true hb ih1 ih2
    | while_false hb => exact .while_false hb
    | qif regs basis branches hinj hsub Us _ ih =>
        exact .qif regs basis branches hinj hsub Us ih
    | block xs ts _ ih => exact .block xs ts ih
    | call_copy hm _ _ => cases hm
    | call_param _ _ ih =>
        exact .call_copy rfl rfl
          ((empty_block_unitEval_iff tyOf B (fun _ : Proc ↦ 0) _ _ _ _ _ _).mp ih)

/-- Section 6.1 (line 349): when every procedure has arity `0`, terminating operational executions
under `(CR)` and `(RC)` coincide identically. -/
theorem arity_zero_multiStep_cr_iff_rc
    {env : ProcEnv (CVar := CVar) (CVal := CVal) tyOf B (fun _ : Proc ↦ 0)} {X : Finset QVar}
    (C : RQCPlus CVar CVal tyOf B Proc) (σ σ' : Store CVar CVal) (ψ ψ' : QState tyOf B X) :
    RQCMultiStep tyOf B (fun _ : Proc ↦ 0) .copy env X (some C, σ, ψ) (none, σ', ψ') ↔
      RQCMultiStep tyOf B (fun _ : Proc ↦ 0) .param env X (some C, σ, ψ) (none, σ', ψ') := by
  rw [rqcMultiStep_iff_unitEval, rqcMultiStep_iff_unitEval]
  simp only [arity_zero_unitEval_cr_iff_rc]

end SyntaxAndSemantics

end Papers.arxiv_2311_01725
