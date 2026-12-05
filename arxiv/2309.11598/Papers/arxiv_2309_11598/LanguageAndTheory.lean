module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, James Walsh, "A theory
   satisfying a strong version of Tennenbaum's theorem", arXiv:2309.11598v1,
   https://arxiv.org/abs/2309.11598v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Guessability
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Int.Interval

import PaperLib.ModelTheory.Decidability.EffectiveProof
import Mathlib.ModelTheory.Satisfiability
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# The Counterexample Language, Theory, and $\mathbb{Z}$-Chain Geometry

This module formalizes Section 3 (`\label{sec:counterexample}`, lines 369–427) and Remark 3.1
(`\label{remark:generic}`, lines 428–436) of Lutz and Walsh (`arXiv:2309.11598v1`), consisting of:
languages `succPredLang` ($\{0, S, P\}$) and `counterexampleLang` ($\mathcal{L} = \{0, S, P, A\}$)
with `rfl`-reducing `ComputableLanguage` instances; shifted terms, numerals, pattern formulas, and
standard/path structures on $\mathbb{Z}$; the counterexample theory `counterexampleTheory` ($T$),
its satisfiability, Martin-Löf randomness and non-guessability of `modelPath M`, absence of
computable models, and recursive enumerability (`counterexampleTheory_isRE`); $\mathbb{Z}$-chain
geometry (`chainSignedDist`, `chainDist`, `nhd`); and `genericCounterexampleTheory`.
-/

public section

namespace Papers.arxiv_2309_11598

open Cardinal FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### 1. Languages, Finiteness, and Effective Encodings -/

/-- Function symbols of $\{0, S, P\}$: constant `zero` and unary `succ`, `pred`. -/
inductive SuccPredFunc : ℕ → Type
  | zero : SuccPredFunc 0
  | succ : SuccPredFunc 1
  | pred : SuccPredFunc 1
  deriving DecidableEq

/-- Relation symbols of $\mathcal{L} = \{0, S, P, A\}$: unary predicate `predA`. -/
inductive CounterexampleRel : ℕ → Type
  | predA : CounterexampleRel 1
  deriving DecidableEq

/-- The successor-predecessor language $\{0, S, P\}$ with no relation symbols. -/
@[expose]
def succPredLang : Language.{0, 0} := { Functions := SuccPredFunc, Relations := fun _ ↦ Empty }

theorem succPredLang_def :
    succPredLang = { Functions := SuccPredFunc, Relations := fun _ ↦ Empty } := rfl

/-- The counterexample language $\mathcal{L} = \{0, S, P, A\}$. -/
@[expose]
def counterexampleLang : Language.{0, 0} :=
  { Functions := SuccPredFunc, Relations := CounterexampleRel }

theorem counterexampleLang_def :
    counterexampleLang = { Functions := SuccPredFunc, Relations := CounterexampleRel } := rfl

/-- The canonical inclusion homomorphism $\{0, S, P\} \to \mathcal{L} = \{0, S, P, A\}$. -/
@[expose]
def succPredToCounterexample : succPredLang →ᴸ counterexampleLang where
  onFunction {_} f := f
  onRelation {_} r := r.elim

theorem succPredToCounterexample_def :
    succPredToCounterexample =
      { onFunction := fun {_} f ↦ f, onRelation := fun {_} r ↦ r.elim } := rfl
@[simp] theorem succPredToCounterexample_onFunction {n : ℕ} (f : succPredLang.Functions n) :
    succPredToCounterexample.onFunction f = f := rfl

/-- `succPredToCounterexample` is an injective language homomorphism. -/
theorem succPredToCounterexample_injective : succPredToCounterexample.Injective :=
  { onFunction := fun {_} _ _ h ↦ h, onRelation := fun {_} r ↦ r.elim }

private def succPredFuncEquivFin3 : (Σ n, SuccPredFunc n) ≃ Fin 3 where
  toFun | ⟨0, .zero⟩ => 0 | ⟨1, .succ⟩ => 1 | ⟨1, .pred⟩ => 2
  invFun | ⟨0, _⟩ => ⟨0, .zero⟩ | ⟨1, _⟩ => ⟨1, .succ⟩ | ⟨2, _⟩ => ⟨1, .pred⟩
  left_inv := fun ⟨_, f⟩ ↦ by cases f <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def counterexampleRelEquivFin1 : (Σ n, CounterexampleRel n) ≃ Fin 1 where
  toFun | ⟨1, .predA⟩ => 0
  invFun _ := ⟨1, .predA⟩
  left_inv := fun ⟨_, r⟩ ↦ by cases r; rfl
  right_inv i := by fin_cases i; rfl

/-- `succPredLang` has finitely many function symbols. -/
instance instFiniteSuccPredFunctions : Finite (Σ n, succPredLang.Functions n) :=
  Finite.of_equiv (Fin 3) succPredFuncEquivFin3.symm
/-- `succPredLang` has finitely many relation symbols. -/
instance instFiniteSuccPredRelations : Finite (Σ n, succPredLang.Relations n) :=
  @Finite.of_fintype _ (@Fintype.ofIsEmpty _ ⟨fun ⟨_, r⟩ ↦ r.elim⟩)
/-- `counterexampleLang` has finitely many function symbols. -/
instance instFiniteCounterexampleFunctions : Finite (Σ n, counterexampleLang.Functions n) :=
  Finite.of_equiv (Fin 3) succPredFuncEquivFin3.symm
/-- `counterexampleLang` has finitely many relation symbols. -/
instance instFiniteCounterexampleRelations : Finite (Σ n, counterexampleLang.Relations n) :=
  Finite.of_equiv (Fin 1) counterexampleRelEquivFin1.symm

private lemma computablePred_mem_natPairs (l : List (ℕ × ℕ)) :
    ComputablePred fun p : ℕ × ℕ ↦ p ∈ l := by
  have hmem : Primrec fun p : ℕ × ℕ ↦ l.foldr (fun q acc ↦ decide (p = q) || acc) false :=
    Primrec.list_foldr (Primrec.const l) (Primrec.const false)
      (Primrec.or.comp ((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hiff : ∀ (l' : List (ℕ × ℕ)) (p : ℕ × ℕ),
      (l'.foldr (fun q acc ↦ decide (p = q) || acc) false = true) ↔ p ∈ l' := by
    intro l' p; induction l' with | nil => simp | cons _ _ ih => simp [ih]
  exact (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (l.foldr (fun q acc ↦ decide (p = q) || acc) false) = true)
    (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq (hiff l)

private lemma computablePred_finiteRange (F : ℕ → Type) (enc : ∀ n, F n → ℕ)
    (l : List (Σ n, F n)) (hl : ∀ n (x : F n), ⟨n, x⟩ ∈ l) :
    ComputablePred fun p : ℕ × ℕ ↦ ∃ x : F p.1, enc p.1 x = p.2 := by
  refine (computablePred_mem_natPairs (l.map fun s ↦ (s.1, enc s.1 s.2))).of_eq fun p ↦ ?_
  rcases p with ⟨n, c⟩; simp only [List.mem_map, Prod.mk.injEq, Sigma.exists]
  exact ⟨fun ⟨_, x, _, h1, h2⟩ ↦ by subst h1; exact ⟨x, h2⟩, fun ⟨x, hx⟩ ↦ ⟨n, x, hl n x, rfl, hx⟩⟩

/-- Explicit computable language structure on `succPredLang` with symbol codes `0, 1, 2`. -/
instance instComputableLanguageSuccPred : ComputableLanguage succPredLang where
  encodeFunc {n} f := match n, f with | 0, .zero => 0 | 1, .succ => 1 | 1, .pred => 2
  encodeFunc_injective := by intro _ f₁ f₂ h; cases f₁ <;> cases f₂ <;> first | rfl | cases h
  encodeRel r := r.elim
  encodeRel_injective := by intro _ r; exact r.elim
  computablePred_funcRange := by
    exact computablePred_finiteRange SuccPredFunc
      (fun n f ↦ match n, f with | 0, .zero => 0 | 1, .succ => 1 | 1, .pred => 2)
      [⟨0, .zero⟩, ⟨1, .succ⟩, ⟨1, .pred⟩] (fun _ f ↦ by cases f <;> simp)
  computablePred_relRange := by
    exact computablePred_finiteRange (fun _ ↦ Empty) (fun _ ↦ Empty.elim) [] (fun _ r ↦ r.elim)

/-- Explicit computable language structure on `counterexampleLang` with function codes `0, 1, 2`
and relation code `0`. -/
instance instComputableLanguageCounterexample : ComputableLanguage counterexampleLang where
  encodeFunc {n} f := match n, f with | 0, .zero => 0 | 1, .succ => 1 | 1, .pred => 2
  encodeFunc_injective := by intro _ f₁ f₂ h; cases f₁ <;> cases f₂ <;> first | rfl | cases h
  encodeRel {n} r := match n, r with | 1, .predA => 0
  encodeRel_injective := by intro _ r₁ r₂ _; cases r₁; cases r₂; rfl
  computablePred_funcRange := by
    exact computablePred_finiteRange SuccPredFunc
      (fun n f ↦ match n, f with | 0, .zero => 0 | 1, .succ => 1 | 1, .pred => 2)
      [⟨0, .zero⟩, ⟨1, .succ⟩, ⟨1, .pred⟩] (fun _ f ↦ by cases f <;> simp)
  computablePred_relRange := by
    exact computablePred_finiteRange CounterexampleRel
      (fun n r ↦ match n, r with | 1, .predA => 0) [⟨1, .predA⟩] (fun _ r ↦ by cases r; simp)

@[simp] theorem encodeFunc_succPred_zero :
    ComputableLanguage.encodeFunc (L := succPredLang) SuccPredFunc.zero = 0 := rfl
@[simp] theorem encodeFunc_succPred_succ :
    ComputableLanguage.encodeFunc (L := succPredLang) SuccPredFunc.succ = 1 := rfl
@[simp] theorem encodeFunc_succPred_pred :
    ComputableLanguage.encodeFunc (L := succPredLang) SuccPredFunc.pred = 2 := rfl
@[simp] theorem encodeFunc_counterexample_zero :
    ComputableLanguage.encodeFunc (L := counterexampleLang) SuccPredFunc.zero = 0 := rfl
@[simp] theorem encodeFunc_counterexample_succ :
    ComputableLanguage.encodeFunc (L := counterexampleLang) SuccPredFunc.succ = 1 := rfl
@[simp] theorem encodeFunc_counterexample_pred :
    ComputableLanguage.encodeFunc (L := counterexampleLang) SuccPredFunc.pred = 2 := rfl
@[simp] theorem encodeRel_counterexample_predA :
    ComputableLanguage.encodeRel (L := counterexampleLang) CounterexampleRel.predA = 0 := rfl

/-! ### 2. Terms and Semantic Structure Operations -/

private lemma iterate_map_eq {α β : Type*} (F : α → β) (g : α → α) (h : β → β)
    (hstep : ∀ x, F (g x) = h (F x)) (n : ℕ) (x : α) : F (g^[n] x) = h^[n] (F x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]

/-- Interpretation of the constant symbol `0` in a `counterexampleLang`-structure `M`. -/
def zeroElem (M : Type*) [counterexampleLang.Structure M] : M :=
  Structure.funMap (L := counterexampleLang) SuccPredFunc.zero ![]
theorem zeroElem_def (M : Type*) [counterexampleLang.Structure M] :
    zeroElem M = Structure.funMap (L := counterexampleLang) SuccPredFunc.zero ![] := by rfl

/-- Interpretation of the unary successor symbol `S` in a `counterexampleLang`-structure `M`. -/
def succFn (M : Type*) [counterexampleLang.Structure M] (x : M) : M :=
  Structure.funMap (L := counterexampleLang) SuccPredFunc.succ ![x]
theorem succFn_def (M : Type*) [counterexampleLang.Structure M] (x : M) :
    succFn M x = Structure.funMap (L := counterexampleLang) SuccPredFunc.succ ![x] := by rfl

/-- Interpretation of the unary predecessor symbol `P` in a `counterexampleLang`-structure `M`. -/
def predFn (M : Type*) [counterexampleLang.Structure M] (x : M) : M :=
  Structure.funMap (L := counterexampleLang) SuccPredFunc.pred ![x]
theorem predFn_def (M : Type*) [counterexampleLang.Structure M] (x : M) :
    predFn M x = Structure.funMap (L := counterexampleLang) SuccPredFunc.pred ![x] := by rfl

/-- Interpretation of the unary predicate `A` in a `counterexampleLang`-structure `M`. -/
def relA (M : Type*) [counterexampleLang.Structure M] (x : M) : Prop :=
  Structure.RelMap (L := counterexampleLang) CounterexampleRel.predA ![x]
theorem relA_def (M : Type*) [counterexampleLang.Structure M] (x : M) :
    relA M x = Structure.RelMap (L := counterexampleLang) CounterexampleRel.predA ![x] := by rfl

@[simp] theorem funMap_zero_eq {M : Type*} [counterexampleLang.Structure M] (v : Fin 0 → M) :
    Structure.funMap (L := counterexampleLang) SuccPredFunc.zero v = zeroElem M :=
  congrArg (Structure.funMap (L := counterexampleLang) SuccPredFunc.zero) (Subsingleton.elim v ![])
@[simp] theorem funMap_succ_eq {M : Type*} [counterexampleLang.Structure M] (v : Fin 1 → M) :
    Structure.funMap (L := counterexampleLang) SuccPredFunc.succ v = succFn M (v 0) :=
  congrArg (Structure.funMap (L := counterexampleLang) SuccPredFunc.succ)
    (funext (Fin.forall_fin_one.mpr rfl))
@[simp] theorem funMap_pred_eq {M : Type*} [counterexampleLang.Structure M] (v : Fin 1 → M) :
    Structure.funMap (L := counterexampleLang) SuccPredFunc.pred v = predFn M (v 0) :=
  congrArg (Structure.funMap (L := counterexampleLang) SuccPredFunc.pred)
    (funext (Fin.forall_fin_one.mpr rfl))
@[simp] theorem relMap_predA_iff {M : Type*} [counterexampleLang.Structure M] (v : Fin 1 → M) :
    Structure.RelMap (L := counterexampleLang) CounterexampleRel.predA v ↔ relA M (v 0) :=
  (funext (Fin.forall_fin_one.mpr rfl) : v = ![v 0]) ▸ Iff.rfl

/-- Iterated integer shift $a + \underline{k}$ in a `counterexampleLang`-structure `M`. -/
def intShift (M : Type*) [counterexampleLang.Structure M] (k : ℤ) (x : M) : M :=
  match k with
  | Int.ofNat n => (succFn M)^[n] x
  | Int.negSucc n => (predFn M)^[n + 1] x
theorem intShift_def (M : Type*) [counterexampleLang.Structure M] (k : ℤ) (x : M) :
    intShift M k x = match k with
      | Int.ofNat n => (succFn M)^[n] x | Int.negSucc n => (predFn M)^[n + 1] x := by rfl
theorem intShift_ofNat (M : Type*) [counterexampleLang.Structure M] (n : ℕ) (x : M) :
    intShift M (Int.ofNat n) x = (succFn M)^[n] x := by rfl
@[simp] theorem intShift_natCast (M : Type*) [counterexampleLang.Structure M] (n : ℕ) (x : M) :
    intShift M (n : ℤ) x = (succFn M)^[n] x := by rfl
@[simp] theorem intShift_negSucc (M : Type*) [counterexampleLang.Structure M] (n : ℕ) (x : M) :
    intShift M (Int.negSucc n) x = (predFn M)^[n + 1] x := by rfl
theorem intShift_neg_natCast (M : Type*) [counterexampleLang.Structure M] (n : ℕ) (x : M) :
    intShift M (-(n : ℤ)) x = (predFn M)^[n] x := by cases n <;> rfl
@[simp] theorem intShift_zero (M : Type*) [counterexampleLang.Structure M] (x : M) :
    intShift M 0 x = x := by rfl
@[simp] theorem intShift_one (M : Type*) [counterexampleLang.Structure M] (x : M) :
    intShift M 1 x = succFn M x := by rfl
@[simp] theorem intShift_neg_one (M : Type*) [counterexampleLang.Structure M] (x : M) :
    intShift M (-1) x = predFn M x := by rfl

/-- Interpretation of the numeral $\underline{k}$ ($k \in \mathbb{Z}$) in `M`. -/
def intElem (M : Type*) [counterexampleLang.Structure M] (k : ℤ) : M := intShift M k (zeroElem M)
theorem intElem_def (M : Type*) [counterexampleLang.Structure M] (k : ℤ) :
    intElem M k = intShift M k (zeroElem M) := by rfl
@[simp] theorem intElem_zero (M : Type*) [counterexampleLang.Structure M] :
    intElem M 0 = zeroElem M := by rfl
@[simp] theorem intElem_one (M : Type*) [counterexampleLang.Structure M] :
    intElem M 1 = succFn M (zeroElem M) := by rfl
@[simp] theorem intElem_neg_one (M : Type*) [counterexampleLang.Structure M] :
    intElem M (-1) = predFn M (zeroElem M) := by rfl
theorem intElem_natCast (M : Type*) [counterexampleLang.Structure M] (n : ℕ) :
    intElem M (n : ℤ) = (succFn M)^[n] (zeroElem M) := by rfl

/-- The constant term `0` in `counterexampleLang.Term α`. -/
def zeroTerm {α : Type*} : counterexampleLang.Term α :=
  Term.func (L := counterexampleLang) SuccPredFunc.zero ![]
theorem zeroTerm_def {α : Type*} :
    (zeroTerm : counterexampleLang.Term α) =
      Term.func (L := counterexampleLang) SuccPredFunc.zero ![] := by rfl

/-- Application of the unary successor symbol `S` to a term `t`. -/
def succTerm {α : Type*} (t : counterexampleLang.Term α) : counterexampleLang.Term α :=
  Term.func (L := counterexampleLang) SuccPredFunc.succ ![t]
theorem succTerm_def {α : Type*} (t : counterexampleLang.Term α) :
    succTerm t = Term.func (L := counterexampleLang) SuccPredFunc.succ ![t] := by rfl

/-- Application of the unary predecessor symbol `P` to a term `t`. -/
def predTerm {α : Type*} (t : counterexampleLang.Term α) : counterexampleLang.Term α :=
  Term.func (L := counterexampleLang) SuccPredFunc.pred ![t]
theorem predTerm_def {α : Type*} (t : counterexampleLang.Term α) :
    predTerm t = Term.func (L := counterexampleLang) SuccPredFunc.pred ![t] := by rfl

/-- Syntactic integer shift $t + \underline{k}$ (`S^n(t)` for $k = n \ge 0$, `P^{n+1}(t)` for
$k = -(n + 1)$). -/
def shiftTerm {α : Type*} (t : counterexampleLang.Term α) (k : ℤ) : counterexampleLang.Term α :=
  match k with
  | Int.ofNat n => succTerm^[n] t
  | Int.negSucc n => predTerm^[n + 1] t
theorem shiftTerm_def {α : Type*} (t : counterexampleLang.Term α) (k : ℤ) :
    shiftTerm t k = match k with
      | Int.ofNat n => succTerm^[n] t | Int.negSucc n => predTerm^[n + 1] t := by rfl
@[simp] theorem shiftTerm_zero {α : Type*} (t : counterexampleLang.Term α) :
    shiftTerm t 0 = t := by rfl
@[simp] theorem shiftTerm_one {α : Type*} (t : counterexampleLang.Term α) :
    shiftTerm t 1 = succTerm t := by rfl
@[simp] theorem shiftTerm_neg_one {α : Type*} (t : counterexampleLang.Term α) :
    shiftTerm t (-1) = predTerm t := by rfl
theorem shiftTerm_natCast {α : Type*} (t : counterexampleLang.Term α) (n : ℕ) :
    shiftTerm t (n : ℤ) = succTerm^[n] t := by rfl
theorem shiftTerm_negSucc {α : Type*} (t : counterexampleLang.Term α) (n : ℕ) :
    shiftTerm t (Int.negSucc n) = predTerm^[n + 1] t := by rfl

/-- Natural-number numeral term $\underline{n} = S^n(0)$ in `counterexampleLang.Term α`. -/
def natLit {α : Type*} (n : ℕ) : counterexampleLang.Term α := succTerm^[n] zeroTerm
theorem natLit_def {α : Type*} (n : ℕ) :
    (natLit n : counterexampleLang.Term α) = succTerm^[n] zeroTerm := by rfl
@[simp] theorem natLit_zero {α : Type*} : (natLit 0 : counterexampleLang.Term α) = zeroTerm := by
  rfl
theorem natLit_succ {α : Type*} (n : ℕ) :
    (natLit (n + 1) : counterexampleLang.Term α) = succTerm (natLit n) :=
  Function.iterate_succ_apply' succTerm n zeroTerm

/-- Signed integer numeral term $\underline{k}$ ($k \in \mathbb{Z}$) in
`counterexampleLang.Term α`. -/
def intLit {α : Type*} (k : ℤ) : counterexampleLang.Term α := shiftTerm zeroTerm k
theorem intLit_def {α : Type*} (k : ℤ) :
    (intLit k : counterexampleLang.Term α) = shiftTerm zeroTerm k := by rfl
@[simp] theorem intLit_zero {α : Type*} : (intLit 0 : counterexampleLang.Term α) = zeroTerm := by
  rfl
@[simp] theorem intLit_natCast {α : Type*} (n : ℕ) :
    (intLit (n : ℤ) : counterexampleLang.Term α) = natLit n := by rfl

/-- Atomic bounded formula $A(t)$ in `counterexampleLang.BoundedFormula α k`. -/
def atomA {α : Type*} {k : ℕ} (t : counterexampleLang.Term (α ⊕ Fin k)) :
    counterexampleLang.BoundedFormula α k :=
  BoundedFormula.rel (L := counterexampleLang) CounterexampleRel.predA ![t]
theorem atomA_def {α : Type*} {k : ℕ} (t : counterexampleLang.Term (α ⊕ Fin k)) :
    atomA t = BoundedFormula.rel (L := counterexampleLang) CounterexampleRel.predA ![t] := by rfl

@[simp] theorem relabel_zeroTerm {α β : Type*} (g : α → β) :
    (zeroTerm : counterexampleLang.Term α).relabel g = zeroTerm :=
  congrArg (Term.func (L := counterexampleLang) SuccPredFunc.zero) (Subsingleton.elim _ ![])
@[simp] theorem relabel_succTerm {α β : Type*} (g : α → β) (t : counterexampleLang.Term α) :
    (succTerm t).relabel g = succTerm (t.relabel g) :=
  congrArg (Term.func (L := counterexampleLang) SuccPredFunc.succ)
    (funext (Fin.forall_fin_one.mpr rfl))
@[simp] theorem relabel_predTerm {α β : Type*} (g : α → β) (t : counterexampleLang.Term α) :
    (predTerm t).relabel g = predTerm (t.relabel g) :=
  congrArg (Term.func (L := counterexampleLang) SuccPredFunc.pred)
    (funext (Fin.forall_fin_one.mpr rfl))
@[simp] theorem relabel_shiftTerm {α β : Type*} (g : α → β) (t : counterexampleLang.Term α)
    (k : ℤ) : (shiftTerm t k).relabel g = shiftTerm (t.relabel g) k := by
  cases k with
  | ofNat n => exact iterate_map_eq (Term.relabel g) succTerm succTerm (relabel_succTerm g) n t
  | negSucc n =>
    exact iterate_map_eq (Term.relabel g) predTerm predTerm (relabel_predTerm g) (n + 1) t
@[simp] theorem relabel_natLit {α β : Type*} (g : α → β) (n : ℕ) :
    (natLit n : counterexampleLang.Term α).relabel g = natLit n := by
  rw [natLit_def, iterate_map_eq (Term.relabel g) succTerm succTerm (relabel_succTerm g),
    relabel_zeroTerm, ← natLit_def]
@[simp] theorem relabel_intLit {α β : Type*} (g : α → β) (k : ℤ) :
    (intLit k : counterexampleLang.Term α).relabel g = intLit k := by
  rw [intLit_def, relabel_shiftTerm, relabel_zeroTerm, ← intLit_def]

@[simp] theorem realize_zeroTerm {M : Type*} [counterexampleLang.Structure M] {α : Type*}
    (v : α → M) : (zeroTerm : counterexampleLang.Term α).realize v = zeroElem M :=
  congrArg (Structure.funMap (L := counterexampleLang) SuccPredFunc.zero) (Subsingleton.elim _ ![])
@[simp] theorem realize_succTerm {M : Type*} [counterexampleLang.Structure M] {α : Type*}
    (v : α → M) (t : counterexampleLang.Term α) :
    (succTerm t).realize v = succFn M (t.realize v) :=
  congrArg (Structure.funMap (L := counterexampleLang) SuccPredFunc.succ)
    (funext (Fin.forall_fin_one.mpr rfl))
@[simp] theorem realize_predTerm {M : Type*} [counterexampleLang.Structure M] {α : Type*}
    (v : α → M) (t : counterexampleLang.Term α) :
    (predTerm t).realize v = predFn M (t.realize v) :=
  congrArg (Structure.funMap (L := counterexampleLang) SuccPredFunc.pred)
    (funext (Fin.forall_fin_one.mpr rfl))
@[simp] theorem realize_shiftTerm {M : Type*} [counterexampleLang.Structure M] {α : Type*}
    (v : α → M) (t : counterexampleLang.Term α) (k : ℤ) :
    (shiftTerm t k).realize v = intShift M k (t.realize v) := by
  cases k with
  | ofNat n => exact iterate_map_eq (Term.realize v) succTerm (succFn M) (realize_succTerm v) n t
  | negSucc n =>
    exact iterate_map_eq (Term.realize v) predTerm (predFn M) (realize_predTerm v) (n + 1) t
@[simp] theorem realize_natLit {M : Type*} [counterexampleLang.Structure M] {α : Type*}
    (v : α → M) (n : ℕ) :
    (natLit n : counterexampleLang.Term α).realize v = intElem M (n : ℤ) := by
  rw [← intLit_natCast, intLit_def, realize_shiftTerm, realize_zeroTerm, ← intElem_def]
@[simp] theorem realize_intLit {M : Type*} [counterexampleLang.Structure M] {α : Type*}
    (v : α → M) (k : ℤ) :
    (intLit k : counterexampleLang.Term α).realize v = intElem M k := by
  rw [intLit_def, realize_shiftTerm, realize_zeroTerm, ← intElem_def]
@[simp] theorem realize_atomA {M : Type*} [counterexampleLang.Structure M] {α : Type*} {k : ℕ}
    (t : counterexampleLang.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    (atomA t).Realize v xs ↔ relA M (t.realize (Sum.elim v xs)) := by
  dsimp [atomA, relA, BoundedFormula.Realize]
  exact (funext (Fin.forall_fin_one.mpr rfl) :
    (fun i : Fin 1 ↦ (![t] i).realize (Sum.elim v xs)) = ![t.realize (Sum.elim v xs)]) ▸ Iff.rfl

/-! ### 3. Standard Integer Base Structure and Path Expansions -/

/-- The standard `succPredLang`-structure $(\mathbb{Z}, 0, \mathrm{Succ}, \mathrm{Pred})$ on
$\mathbb{Z}$. -/
instance intSuccPredStructure : succPredLang.Structure ℤ where
  funMap {n} f args := match n, f with
    | 0, .zero => 0 | 1, .succ => args 0 + 1 | 1, .pred => args 0 - 1
  RelMap {_} r _ := r.elim

theorem intSuccPredStructure_funMap_zero (args : Fin 0 → ℤ) :
    @Structure.funMap succPredLang ℤ intSuccPredStructure 0 SuccPredFunc.zero args = 0 := by rfl
theorem intSuccPredStructure_funMap_succ (args : Fin 1 → ℤ) :
    @Structure.funMap succPredLang ℤ intSuccPredStructure 1 SuccPredFunc.succ args =
      args 0 + 1 := by rfl
theorem intSuccPredStructure_funMap_pred (args : Fin 1 → ℤ) :
    @Structure.funMap succPredLang ℤ intSuccPredStructure 1 SuccPredFunc.pred args =
      args 0 - 1 := by rfl

/-- Expansion of $(\mathbb{Z}, 0, \mathrm{Succ}, \mathrm{Pred})$ to `counterexampleLang` by
interpreting $A(z)$ to hold iff $0 \le z$ and $X(z.\mathrm{toNat}) = \mathrm{true}$. -/
@[instance_reducible]
def intPathStructure (X : ℕ → Bool) : counterexampleLang.Structure ℤ where
  funMap {n} f args := match n, f with
    | 0, .zero => 0 | 1, .succ => args 0 + 1 | 1, .pred => args 0 - 1
  RelMap {n} r args := match n, r with
    | 1, .predA => 0 ≤ args 0 ∧ X (args 0).toNat = true

theorem intPathStructure_relMap_predA (X : ℕ → Bool) (args : Fin 1 → ℤ) :
    @Structure.RelMap counterexampleLang ℤ (intPathStructure X) 1 CounterexampleRel.predA args ↔
      0 ≤ args 0 ∧ X (args 0).toNat = true := by rfl

/-- `intPathStructure X` is an expansion of `intSuccPredStructure` along
`succPredToCounterexample`. -/
theorem succPredToCounterexample_isExpansionOn_intPath (X : ℕ → Bool) :
    @LHom.IsExpansionOn succPredLang counterexampleLang succPredToCounterexample ℤ
      intSuccPredStructure (intPathStructure X) := by
  let _ : counterexampleLang.Structure ℤ := intPathStructure X
  exact { map_onFunction := fun {_} f _ ↦ by cases f <;> rfl
          map_onRelation := fun {_} r _ ↦ r.elim }

/-! ### 4. Pattern Formulas and the Counterexample Theory $T$ -/

/-- Quantifier-free bounded formula $(\bigwedge_{\sigma(i)=0} \lnot A(t + \underline{i})) \land
(\bigwedge_{\sigma(i)=1} A(t + \underline{i}))$ matching $A$ on forward shifts of $t$ to
$\sigma \in 2^{<\omega}$. -/
def patternFormula {α : Type*} {k : ℕ} (t : counterexampleLang.Term (α ⊕ Fin k))
    (σ : List Bool) : counterexampleLang.BoundedFormula α k :=
  BoundedFormula.listInf
    (((List.range σ.length).filter fun i ↦ !(σ.getD i false)).map fun i : ℕ ↦
      ∼(atomA (shiftTerm t (i : ℤ)))) ⊓
  BoundedFormula.listInf
    (((List.range σ.length).filter fun i ↦ σ.getD i false).map fun i : ℕ ↦
      atomA (shiftTerm t (i : ℤ)))
theorem patternFormula_def {α : Type*} {k : ℕ} (t : counterexampleLang.Term (α ⊕ Fin k))
    (σ : List Bool) :
    patternFormula t σ =
      (BoundedFormula.listInf
        (((List.range σ.length).filter fun i ↦ !(σ.getD i false)).map fun i : ℕ ↦
          ∼(atomA (shiftTerm t (i : ℤ)))) ⊓
      BoundedFormula.listInf
        (((List.range σ.length).filter fun i ↦ σ.getD i false).map fun i : ℕ ↦
          atomA (shiftTerm t (i : ℤ)))) := by rfl

@[simp] theorem realize_patternFormula_iff {M : Type*} [counterexampleLang.Structure M]
    {α : Type*} {k : ℕ} (t : counterexampleLang.Term (α ⊕ Fin k)) (σ : List Bool)
    (v : α → M) (xs : Fin k → M) :
    (patternFormula t σ).Realize v xs ↔
      ∀ (i : ℕ) (hi : i < σ.length),
        (relA M (intShift M (i : ℤ) (t.realize (Sum.elim v xs))) ↔ σ[i] = true) := by
  rw [patternFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_listInf,
    BoundedFormula.realize_listInf]
  simp only [List.mem_map, List.mem_filter, List.mem_range, forall_exists_index, and_imp]
  refine ⟨fun ⟨hf, ht⟩ i hi ↦ ?_, fun hx ↦ ⟨fun _ i hi hgd hψ ↦ ?_, fun _ i hi hgd hψ ↦ ?_⟩⟩
  · cases hσi : σ[i]
    · simp only [Bool.false_eq_true, iff_false]
      simpa [BoundedFormula.realize_not, realize_atomA] using
        hf _ i hi (by simp [List.getD, hi, hσi]) rfl
    · simp only [iff_true]
      simpa [realize_atomA] using ht _ i hi (by simp [List.getD, hi, hσi]) rfl
  · subst hψ; have hσi : σ[i] = false := by simpa [List.getD, hi] using hgd
    have hnot : ¬ relA M (intShift M (i : ℤ) (t.realize (Sum.elim v xs))) := by
      rw [hx i hi, hσi]; exact Bool.false_ne_true
    simpa [BoundedFormula.realize_not, realize_atomA] using hnot
  · subst hψ; have hσi : σ[i] = true := by simpa [List.getD, hi] using hgd
    simpa [realize_atomA] using (hx i hi).mpr hσi

/-- Sentence matching $A$ on $\underline{0}, \ldots, \underline{|\sigma|-1}$ to $\sigma$. -/
def wordPatternSent (σ : List Bool) : counterexampleLang.Sentence := patternFormula zeroTerm σ
theorem wordPatternSent_def (σ : List Bool) : wordPatternSent σ = patternFormula zeroTerm σ := by
  rfl

/-- List of all binary words in `R` of length `n`. -/
noncomputable def levelWords (R : Set (List Bool)) (n : ℕ) : List (List Bool) :=
  @List.filter _ (fun σ ↦ @decide (σ ∈ R) (Classical.propDecidable _))
    (Computability.allBinaryWords n)
theorem levelWords_def (R : Set (List Bool)) (n : ℕ) :
    levelWords R n =
      @List.filter _ (fun σ ↦ @decide (σ ∈ R) (Classical.propDecidable _))
        (Computability.allBinaryWords n) := by rfl
@[simp] theorem mem_levelWords_iff {R : Set (List Bool)} {n : ℕ} {σ : List Bool} :
    σ ∈ levelWords R n ↔ σ.length = n ∧ σ ∈ R := by
  simp [levelWords_def, Computability.mem_allBinaryWords_iff, @decide_eq_true_iff (σ ∈ R)]

/-- Level-$n$ tree axiom $\bigvee_{\sigma \in R_n} \mathrm{wordPatternSent}(\sigma)$. -/
noncomputable def treeLevelSent (R : Set (List Bool)) (n : ℕ) : counterexampleLang.Sentence :=
  BoundedFormula.listSup ((levelWords R n).map wordPatternSent)
theorem treeLevelSent_def (R : Set (List Bool)) (n : ℕ) :
    treeLevelSent R n = BoundedFormula.listSup ((levelWords R n).map wordPatternSent) := by rfl

/-- The counterexample $\mathcal{L}$-theory $T$:
$\mathrm{Th}(\mathbb{Z}, 0, \mathrm{Succ}, \mathrm{Pred})$ together with the tree-path axioms over
`Computability.randomComplementTree`. -/
noncomputable def counterexampleTheory : counterexampleLang.Theory :=
  succPredToCounterexample.onTheory (succPredLang.completeTheory ℤ) ∪
    Set.range (treeLevelSent Computability.randomComplementTree)
theorem counterexampleTheory_def :
    counterexampleTheory =
      (succPredToCounterexample.onTheory (succPredLang.completeTheory ℤ) ∪
        Set.range (treeLevelSent Computability.randomComplementTree)) := by rfl

/-- The infinite binary sequence $n \mapsto \llbracket A(\underline{n}) \rrbracket^M$ coded on the
origin $\mathbb{N}$-ray of `M`. -/
noncomputable def modelPath (M : Type*) [counterexampleLang.Structure M] (n : ℕ) : Bool :=
  @decide (relA M (intElem M (n : ℤ))) (Classical.propDecidable _)
theorem modelPath_def (M : Type*) [counterexampleLang.Structure M] (n : ℕ) :
    modelPath M n = @decide (relA M (intElem M (n : ℤ))) (Classical.propDecidable _) := by rfl
@[simp] theorem modelPath_eq_true_iff {M : Type*} [counterexampleLang.Structure M] {n : ℕ} :
    modelPath M n = true ↔ relA M (intElem M (n : ℤ)) :=
  @decide_eq_true_iff _ (Classical.propDecidable _)
@[simp] theorem modelPath_eq_false_iff {M : Type*} [counterexampleLang.Structure M] {n : ℕ} :
    modelPath M n = false ↔ ¬ relA M (intElem M (n : ℤ)) :=
  @decide_eq_false_iff_not _ (Classical.propDecidable _)

theorem realize_wordPatternSent_iff (M : Type*) [counterexampleLang.Structure M] (σ : List Bool) :
    M ⊨ wordPatternSent σ ↔ Computability.prefixWord (modelPath M) σ.length = σ := by
  rw [Sentence.Realize, Formula.Realize, wordPatternSent_def, realize_patternFormula_iff,
    Computability.prefixWord_eq_iff]
  simp only [realize_zeroTerm, true_and]
  refine forall₂_congr fun i hi ↦ ?_
  rw [← intElem_def, ← modelPath_eq_true_iff]; cases modelPath M i <;> cases σ[i] <;> simp

theorem realize_treeLevelSent_iff (M : Type*) [counterexampleLang.Structure M]
    (R : Set (List Bool)) (n : ℕ) :
    M ⊨ treeLevelSent R n ↔ Computability.prefixWord (modelPath M) n ∈ R := by
  rw [Sentence.Realize, Formula.Realize, treeLevelSent_def, BoundedFormula.realize_listSup]
  refine ⟨fun ⟨_, hmem, hreal⟩ ↦ ?_, fun hpref ↦ ?_⟩
  · rcases List.mem_map.mp hmem with ⟨σ, hσ, rfl⟩
    rcases mem_levelWords_iff.mp hσ with ⟨rfl, hσR⟩
    rwa [(realize_wordPatternSent_iff M σ).mp hreal]
  · have hlen : (Computability.prefixWord (modelPath M) n).length = n := by
      simp [Computability.prefixWord_def]
    have hr : M ⊨ wordPatternSent (Computability.prefixWord (modelPath M) n) :=
      (realize_wordPatternSent_iff M _).mpr (by rw [hlen])
    rw [Sentence.Realize, Formula.Realize] at hr
    exact ⟨_, List.mem_map_of_mem (mem_levelWords_iff.mpr ⟨hlen, hpref⟩), hr⟩

/-! ### 5. Satisfiability, Path Randomness, Non-Computability, and `IsRE` -/

/-- For any infinite path $X$ through `Computability.randomComplementTree`, `intPathStructure X`
models `counterexampleTheory`. -/
theorem intPathStructure_models_counterexampleTheory {X : ℕ → Bool}
    (hX : X ∈ Computability.infinitePaths Computability.randomComplementTree) :
    @Theory.Model counterexampleLang ℤ (intPathStructure X) counterexampleTheory := by
  let _ : counterexampleLang.Structure ℤ := intPathStructure X
  have _ : succPredToCounterexample.IsExpansionOn ℤ :=
    succPredToCounterexample_isExpansionOn_intPath X
  have hZ : ℤ ⊨ succPredLang.completeTheory ℤ :=
    (Theory.model_iff _).mpr fun _ h ↦ Language.mem_completeTheory.mp h
  have hbase := (succPredToCounterexample.onTheory_model (succPredLang.completeTheory ℤ)).mpr hZ
  have hmp : modelPath ℤ = X := by
    funext n
    have helem : intElem ℤ (n : ℤ) = (n : ℤ) := by
      rw [intElem_natCast]
      exact (iterate_map_eq id (succFn ℤ) (· + 1) (fun _ ↦ rfl) n 0).trans (by
        induction n with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih]; omega)
    cases hXn : X n
    · refine modelPath_eq_false_iff.mpr ?_
      rw [helem]; change ¬ (0 ≤ (n : ℤ) ∧ X (n : ℤ).toNat = true); simp [hXn]
    · refine modelPath_eq_true_iff.mpr ?_
      rw [helem]; exact ⟨Int.natCast_nonneg n, by simpa using hXn⟩
  have htree : ℤ ⊨ Set.range (treeLevelSent Computability.randomComplementTree) := by
    rw [Theory.model_iff]; rintro _ ⟨n, rfl⟩
    rw [realize_treeLevelSent_iff, hmp, Computability.prefixWord_def]
    exact (Computability.mem_infinitePaths_iff.mp hX) n
  exact Theory.Model.union hbase htree

/-- The counterexample theory $T$ (`counterexampleTheory`) is satisfiable (consistent). -/
theorem counterexampleTheory_isSatisfiable : counterexampleTheory.IsSatisfiable := by
  obtain ⟨X, hX⟩ := Computability.exists_mem_infinitePaths_randomComplementTree
  let _ : counterexampleLang.Structure ℤ := intPathStructure X
  have _ : ℤ ⊨ counterexampleTheory := intPathStructure_models_counterexampleTheory hX
  exact ⟨Theory.ModelType.of counterexampleTheory ℤ⟩

/-- In any model $M \models T$, `modelPath M` is an infinite path through
`Computability.randomComplementTree`. -/
theorem modelPath_mem_infinitePaths (M : Type*) [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] :
    modelPath M ∈ Computability.infinitePaths Computability.randomComplementTree := by
  have _ : Nonempty M := ⟨zeroElem M⟩
  rw [Computability.mem_infinitePaths_iff]; intro n
  rw [← Computability.prefixWord_def, ← realize_treeLevelSent_iff]
  exact Theory.realize_sentence_of_mem counterexampleTheory (Or.inr ⟨n, rfl⟩)

/-- In any model $M \models T$, `modelPath M` is Martin-Löf random. -/
theorem isMartinLofRandom_modelPath (M : Type*) [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] : Computability.IsMartinLofRandom (modelPath M) :=
  Computability.isMartinLofRandom_of_mem_infinitePaths_randomComplementTree
    (modelPath_mem_infinitePaths M)

/-- In any model $M \models T$, `modelPath M` is not guessable. -/
theorem not_isGuessable_modelPath (M : Type*) [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] : ¬ Computability.IsGuessable (modelPath M) :=
  Computability.not_isGuessable_of_mem_infinitePaths_randomComplementTree
    (modelPath_mem_infinitePaths M)

/-- The counterexample theory $T$ admits no computable model on any `Primcodable` carrier `M`. -/
theorem not_computableModel_counterexampleTheory {M : Type*} [Primcodable M]
    [counterexampleLang.Structure M] [M ⊨ counterexampleTheory] :
    ¬ ((∀ {n : ℕ} (f : counterexampleLang.Functions n),
          Computable fun x : Fin n → M ↦ Structure.funMap f x) ∧
       (∀ {n : ℕ} (R : counterexampleLang.Relations n),
          ComputablePred fun x : Fin n → M ↦ Structure.RelMap R x)) := by
  rintro ⟨hf, hR⟩
  have hsing : Primrec fun x : M ↦ (fun _ : Fin 1 ↦ x) :=
    (Primrec.fin_curry (f := fun (x : M) (_ : Fin 1) ↦ x)).mpr Primrec.fst
  have hsucc : Computable (succFn M) :=
    ((hf SuccPredFunc.succ).comp hsing.to_comp).of_eq fun x ↦ funMap_succ_eq _
  have hrec : Computable fun n : ℕ ↦
      @Nat.rec (fun _ ↦ M) (zeroElem M) (fun _ ih ↦ succFn M ih) n :=
    Computable.nat_rec Computable.id (Computable.const (zeroElem M))
      (hsucc.comp (Computable.snd.comp Computable.snd)).to₂
  have hiter : Computable fun n : ℕ ↦ intElem M (n : ℤ) := hrec.of_eq fun n ↦ by
    rw [intElem_natCast]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]
  obtain ⟨_, hrelComp⟩ := hR CounterexampleRel.predA
  have hpathComp : Computable (modelPath M) :=
    (hrelComp.comp (hsing.to_comp.comp hiter)).of_eq fun n ↦ by
      have hiff := relMap_predA_iff (fun _ : Fin 1 ↦ intElem M (n : ℤ))
      by_cases h : relA M (intElem M (n : ℤ))
      · rw [decide_eq_true (hiff.mpr h), modelPath_eq_true_iff.mpr h]
      · rw [decide_eq_false (mt hiff.mp h), modelPath_eq_false_iff.mpr h]
  exact not_isGuessable_modelPath M (Computability.IsGuessable.of_computable hpathComp)

private def spSuccTerm {α : Type*} (t : succPredLang.Term α) : succPredLang.Term α :=
  Term.func (L := succPredLang) SuccPredFunc.succ ![t]
private def spPredTerm {α : Type*} (t : succPredLang.Term α) : succPredLang.Term α :=
  Term.func (L := succPredLang) SuccPredFunc.pred ![t]
private def predSuccSent : succPredLang.Sentence := ∀' ((spPredTerm (spSuccTerm (&0))).bdEqual (&0))
private def succPredSent : succPredLang.Sentence := ∀' ((spSuccTerm (spPredTerm (&0))).bdEqual (&0))
private def noCycleSent (n : ℕ) : succPredLang.Sentence :=
  ∀' (∼(((spSuccTerm)^[n + 1] (&0)).bdEqual (&0)))
private def succPredAxioms : succPredLang.Theory :=
  {predSuccSent, succPredSent} ∪ Set.range noCycleSent

private def spZero (M : Type*) [succPredLang.Structure M] : M :=
  Structure.funMap (L := succPredLang) SuccPredFunc.zero ![]
private def spSucc (M : Type*) [succPredLang.Structure M] (x : M) : M :=
  Structure.funMap (L := succPredLang) SuccPredFunc.succ ![x]
private def spPred (M : Type*) [succPredLang.Structure M] (x : M) : M :=
  Structure.funMap (L := succPredLang) SuccPredFunc.pred ![x]

private lemma spZero_eq {M : Type*} [succPredLang.Structure M] (v : Fin 0 → M) :
    Structure.funMap (L := succPredLang) SuccPredFunc.zero v = spZero M :=
  congrArg (Structure.funMap (L := succPredLang) SuccPredFunc.zero) (Subsingleton.elim v ![])
private lemma spSucc_eq {M : Type*} [succPredLang.Structure M] (v : Fin 1 → M) :
    Structure.funMap (L := succPredLang) SuccPredFunc.succ v = spSucc M (v 0) :=
  congrArg (Structure.funMap (L := succPredLang) SuccPredFunc.succ)
    (funext (Fin.forall_fin_one.mpr rfl))
private lemma spPred_eq {M : Type*} [succPredLang.Structure M] (v : Fin 1 → M) :
    Structure.funMap (L := succPredLang) SuccPredFunc.pred v = spPred M (v 0) :=
  congrArg (Structure.funMap (L := succPredLang) SuccPredFunc.pred)
    (funext (Fin.forall_fin_one.mpr rfl))

private lemma realize_spSucc {M : Type*} [succPredLang.Structure M] {α : Type*} (v : α → M)
    (t : succPredLang.Term α) : (spSuccTerm t).realize v = spSucc M (t.realize v) := spSucc_eq _
private lemma realize_spPred {M : Type*} [succPredLang.Structure M] {α : Type*} (v : α → M)
    (t : succPredLang.Term α) : (spPredTerm t).realize v = spPred M (t.realize v) := spPred_eq _
private lemma snoc_default_zero {M : Type*} (a : M) :
    (Fin.snoc (default : Fin 0 → M) a : Fin 1 → M) 0 = a := rfl
private lemma realize_spVar0 {M : Type*} [succPredLang.Structure M] (a : M) :
    (&0 : succPredLang.Term (Empty ⊕ Fin 1)).realize (Sum.elim default (Fin.snoc default a)) =
      a := rfl

private lemma models_succPredAxioms_iff {M : Type*} [succPredLang.Structure M] :
    M ⊨ succPredAxioms ↔
      (∀ a : M, spPred M (spSucc M a) = a) ∧
      (∀ a : M, spSucc M (spPred M a) = a) ∧
      (∀ (n : ℕ) (a : M), (spSucc M)^[n + 1] a ≠ a) := by
  have hiter : ∀ (n : ℕ) (a : M),
      ((spSuccTerm^[n] (&0 : succPredLang.Term (Empty ⊕ Fin 1)))).realize
        (Sum.elim default (Fin.snoc default a)) = (spSucc M)^[n] a := fun n a ↦ by
    rw [iterate_map_eq _ spSuccTerm (spSucc M) (realize_spSucc _), realize_spVar0]
  have hp : M ⊨ predSuccSent ↔ ∀ a : M, spPred M (spSucc M a) = a := by
    simp [Sentence.Realize, Formula.Realize, predSuccSent, realize_spPred, realize_spSucc,
      snoc_default_zero]
  have hs : M ⊨ succPredSent ↔ ∀ a : M, spSucc M (spPred M a) = a := by
    simp [Sentence.Realize, Formula.Realize, succPredSent, realize_spPred, realize_spSucc,
      snoc_default_zero]
  have hn : ∀ n : ℕ, M ⊨ noCycleSent n ↔ ∀ a : M, (spSucc M)^[n + 1] a ≠ a := fun n ↦ by
    rw [Sentence.Realize, Formula.Realize, noCycleSent, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ by
      rw [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, hiter (n + 1) a,
        realize_spVar0]
  rw [Theory.model_iff]
  refine ⟨fun h ↦ ⟨hp.mp (h _ (Or.inl (Or.inl rfl))), hs.mp (h _ (Or.inl (Or.inr rfl))),
    fun n ↦ (hn n).mp (h _ (Or.inr ⟨n, rfl⟩))⟩, ?_⟩
  rintro ⟨hPS, hSP, hNC⟩ _ ((rfl | rfl) | ⟨n, rfl⟩)
  · exact hp.mpr hPS
  · exact hs.mpr hSP
  · exact (hn n).mpr (hNC n)

private def spPerm (M : Type*) [succPredLang.Structure M] [M ⊨ succPredAxioms] : Equiv.Perm M where
  toFun := spSucc M
  invFun := spPred M
  left_inv := (models_succPredAxioms_iff.mp inferInstance).1
  right_inv := (models_succPredAxioms_iff.mp inferInstance).2.1

private lemma spPerm_zpow_injective {M : Type*} [succPredLang.Structure M] [M ⊨ succPredAxioms]
    (a : M) : Function.Injective fun k : ℤ ↦ ((spPerm M) ^ k) a := by
  have hlt_ne : ∀ k₁ k₂ : ℤ, k₁ < k₂ → ((spPerm M) ^ k₁) a ≠ ((spPerm M) ^ k₂) a := by
    intro k₁ k₂ hlt h
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Int.toNat_sub_of_le hlt.le ▸ by omega :
      (k₂ - k₁).toNat ≠ 0)
    have hdiff : k₂ = k₁ + ((n + 1 : ℕ) : ℤ) := by omega
    have hz : ((spPerm M) ^ ((n + 1 : ℕ) : ℤ)) (((spPerm M) ^ k₁) a) = ((spPerm M) ^ k₁) a := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, ← hdiff]; exact h.symm
    rw [zpow_natCast, Equiv.Perm.coe_pow] at hz
    exact (models_succPredAxioms_iff.mp (inferInstance : M ⊨ succPredAxioms)).2.2 n _ hz
  intro k₁ k₂ h; by_contra hne
  rcases lt_or_gt_of_ne hne with h₁ | h₂
  · exact hlt_ne k₁ k₂ h₁ h
  · exact hlt_ne k₂ k₁ h₂ h.symm

private lemma infinite_of_models_succPredAxioms (M : Type*) [succPredLang.Structure M]
    [M ⊨ succPredAxioms] [Nonempty M] : Infinite M :=
  let ⟨a⟩ := ‹Nonempty M›
  Infinite.of_injective (fun k : ℤ ↦ ((spPerm M) ^ k) a) (spPerm_zpow_injective a)

private lemma int_models_succPredAxioms : ℤ ⊨ succPredAxioms := by
  refine models_succPredAxioms_iff.mpr ⟨fun a ↦ by change a + 1 - 1 = a; omega,
    fun a ↦ by change a - 1 + 1 = a; omega, fun n a ↦ ?_⟩
  have hiter : ∀ k : ℕ, (spSucc ℤ)^[k] a = a + (k : ℤ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; change a + (k : ℤ) + 1 = a + ↑(k + 1); omega
  rw [hiter (n + 1)]; omega

private def zOrbitSetoid (M : Type*) [succPredLang.Structure M] [M ⊨ succPredAxioms] :
    Setoid M where
  r x y := ∃ k : ℤ, ((spPerm M) ^ k) x = y
  iseqv :=
    { refl := fun x ↦ ⟨0, by simp⟩
      symm := fun {_ _} ⟨k, hk⟩ ↦ ⟨-k, by
        rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
      trans := fun {_ _ _} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₂ + k₁, by
        rw [zpow_add, Equiv.Perm.mul_apply, hk₁, hk₂]⟩ }

private noncomputable def zOrbitRep (M : Type*) [succPredLang.Structure M] [M ⊨ succPredAxioms]
    (q : Quotient (zOrbitSetoid M)) : M := by
  classical exact if q = Quotient.mk (zOrbitSetoid M) (spZero M) then spZero M else q.out

private lemma zOrbitRep_mk_eq (M : Type*) [succPredLang.Structure M] [M ⊨ succPredAxioms]
    (q : Quotient (zOrbitSetoid M)) : Quotient.mk (zOrbitSetoid M) (zOrbitRep M q) = q := by
  classical
  let _ : Setoid M := zOrbitSetoid M
  dsimp [zOrbitRep]; split_ifs with hq
  · exact hq.symm
  · exact Quotient.out_eq q

private noncomputable def zOrbitDecomp (M : Type*) [succPredLang.Structure M]
    [M ⊨ succPredAxioms] : (Quotient (zOrbitSetoid M) × ℤ) ≃ M :=
  Equiv.ofBijective (fun p ↦ ((spPerm M) ^ p.2) (zOrbitRep M p.1)) ⟨
    fun ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h ↦ by
      dsimp at h
      have hrel : (zOrbitSetoid M).r (zOrbitRep M q₁) (zOrbitRep M q₂) :=
        ⟨-k₂ + k₁, by
          rw [zpow_add, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← zpow_add,
            neg_add_cancel, zpow_zero]; rfl⟩
      have hq : q₁ = q₂ := by
        rw [← zOrbitRep_mk_eq M q₁, ← zOrbitRep_mk_eq M q₂]; exact Quotient.sound hrel
      subst hq; exact Prod.ext rfl (spPerm_zpow_injective (zOrbitRep M q₁) h),
    fun x ↦ by
      let q := Quotient.mk (zOrbitSetoid M) x
      obtain ⟨k, hk⟩ := Quotient.exact (zOrbitRep_mk_eq M q); exact ⟨(q, k), hk⟩⟩

private lemma card_zOrbitQuotient_eq_aleph1 (M : Type) [succPredLang.Structure M]
    [M ⊨ succPredAxioms] (hM : #M = ℵ_ 1) : #(Quotient (zOrbitSetoid M)) = ℵ_ 1 := by
  have hprod : #(Quotient (zOrbitSetoid M)) * #ℤ = #M := by
    simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mk_congr (zOrbitDecomp M)
  rw [Cardinal.mk_int, hM] at hprod
  have haleph : ℵ₀ < ℵ_ 1 := Cardinal.aleph_zero ▸ Cardinal.aleph_lt_aleph.mpr zero_lt_one
  have hmax : max #(Quotient (zOrbitSetoid M)) ℵ₀ = ℵ_ 1 := by
    rw [← Cardinal.mul_eq_max' (hprod ▸ le_of_lt haleph), hprod]
  by_cases hle : #(Quotient (zOrbitSetoid M)) ≤ ℵ₀
  · rw [max_eq_right hle] at hmax; exact absurd hmax (ne_of_lt haleph)
  · push Not at hle; rwa [max_eq_left (le_of_lt hle)] at hmax

private lemma zOrbitDecomp_succ {M : Type*} [succPredLang.Structure M] [M ⊨ succPredAxioms]
    (q : Quotient (zOrbitSetoid M)) (k : ℤ) :
    spSucc M (zOrbitDecomp M (q, k)) = zOrbitDecomp M (q, k + 1) := by
  change ((spPerm M) ^ (1 : ℤ)) (((spPerm M) ^ k) (zOrbitRep M q)) =
    ((spPerm M) ^ (k + 1)) (zOrbitRep M q)
  rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm]

private lemma zOrbitDecomp_pred {M : Type*} [succPredLang.Structure M] [M ⊨ succPredAxioms]
    (q : Quotient (zOrbitSetoid M)) (k : ℤ) :
    spPred M (zOrbitDecomp M (q, k)) = zOrbitDecomp M (q, k - 1) := by
  change ((spPerm M) ^ (-1 : ℤ)) (((spPerm M) ^ k) (zOrbitRep M q)) =
    ((spPerm M) ^ (k - 1)) (zOrbitRep M q)
  rw [← Equiv.Perm.mul_apply, ← zpow_add]; ring_nf

private lemma aleph1_categorical_succPredAxioms :
    (ℵ_ 1 : Cardinal.{0}).Categorical succPredAxioms := by
  intro M N hM hN; classical
  obtain ⟨e₀⟩ := Cardinal.eq.mp
    ((card_zOrbitQuotient_eq_aleph1 M hM).trans (card_zOrbitQuotient_eq_aleph1 N hN).symm)
  let qM₀ := Quotient.mk (zOrbitSetoid M) (spZero M)
  let qN₀ := Quotient.mk (zOrbitSetoid N) (spZero N)
  let e := e₀.trans (Equiv.swap (e₀ qM₀) qN₀)
  have he₀ : e qM₀ = qN₀ := Equiv.swap_apply_left (e₀ qM₀) qN₀
  let iso : M ≃ N :=
    (zOrbitDecomp M).symm.trans ((Equiv.prodCongr e (Equiv.refl ℤ)).trans (zOrbitDecomp N))
  refine ⟨{ toEquiv := iso, map_rel' := fun {_} r _ ↦ r.elim, map_fun' := fun {_} f args ↦ ?_ }⟩
  change iso (Structure.funMap (L := succPredLang) f args) =
    Structure.funMap (L := succPredLang) f (iso ∘ args)
  cases f with
  | zero =>
    have hzM : zOrbitDecomp M (qM₀, 0) = spZero M := by simp [zOrbitDecomp, qM₀, zOrbitRep]
    have hzN : zOrbitDecomp N (qN₀, 0) = spZero N := by simp [zOrbitDecomp, qN₀, zOrbitRep]
    rw [spZero_eq, spZero_eq, ← hzM]; simp [iso, he₀, hzN]
  | succ =>
    rw [spSucc_eq, spSucc_eq]; dsimp
    obtain ⟨⟨q, k⟩, hx⟩ := (zOrbitDecomp M).surjective (args 0)
    rw [← hx, zOrbitDecomp_succ]; simp [iso, zOrbitDecomp_succ]
  | pred =>
    rw [spPred_eq, spPred_eq]; dsimp
    obtain ⟨⟨q, k⟩, hx⟩ := (zOrbitDecomp M).surjective (args 0)
    rw [← hx, zOrbitDecomp_pred]; simp [iso, zOrbitDecomp_pred]

private lemma succPredLang_card_le_aleph1 : succPredLang.card ≤ (ℵ_ 1 : Cardinal.{0}) :=
  le_of_lt ((Cardinal.lt_aleph0_of_finite succPredLang.Symbols).trans
    (Cardinal.aleph_zero ▸ Cardinal.aleph_lt_aleph.mpr zero_lt_one))

private lemma succPredAxioms_isComplete : succPredAxioms.IsComplete := by
  have _ : ℤ ⊨ succPredAxioms := int_models_succPredAxioms
  have haleph : (ℵ₀ : Cardinal.{0}) ≤ ℵ_ 1 :=
    Cardinal.aleph_zero ▸ le_of_lt (Cardinal.aleph_lt_aleph.mpr zero_lt_one)
  exact Cardinal.Categorical.isComplete (ℵ_ 1 : Cardinal.{0}) succPredAxioms
    aleph1_categorical_succPredAxioms haleph
    (by simpa using succPredLang_card_le_aleph1)
    ⟨Theory.ModelType.of succPredAxioms ℤ⟩
    fun M ↦ infinite_of_models_succPredAxioms M

private lemma completeTheory_eq_of_models_succPredAxioms (M : Type*) [succPredLang.Structure M]
    [M ⊨ succPredAxioms] [Nonempty M] :
    succPredLang.completeTheory M = succPredLang.completeTheory ℤ := by
  have _ : ℤ ⊨ succPredAxioms := int_models_succPredAxioms
  ext φ
  simp only [Language.mem_completeTheory]
  rcases succPredAxioms_isComplete.2 φ with h | h
  · exact iff_of_true (h.realize_sentence M) (h.realize_sentence ℤ)
  · exact iff_of_false (by simpa using h.realize_sentence M) (by simpa using h.realize_sentence ℤ)

private lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).filter (p a) := by
  have hcond : PrimrecPred fun x : α × β × List β ↦ p x.1 x.2.1 = true :=
    Primrec.eq.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true)
  have hfold := Primrec.list_foldr hf (Primrec.const ([] : List β))
    (Primrec.ite hcond
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b l ih => dsimp; cases h : p a b <;> simp [List.filter, h, ih]

private lemma succPredAxioms_isRE : succPredAxioms.IsRE := by
  have hfin : ({predSuccSent, succPredSent} : succPredLang.Theory).IsRE :=
    Theory.IsRE.of_finite (Set.toFinite _)
  have hstep : Primrec fun c : ℕ ↦ funcCode 1 1 (Encodable.encode [c]) :=
    primrec_funcCode.comp (((Primrec.const 1).pair (Primrec.const 1)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))
  let v0 : succPredLang.Term (Empty ⊕ Fin 1) := &0
  have hiter : Primrec fun k : ℕ ↦ encodeTerm (L := succPredLang) ((spSuccTerm)^[k] v0) :=
    (Primrec.nat_iterate Primrec.id (Primrec.const (encodeTerm v0))
      (hstep.comp Primrec.snd).to₂).of_eq fun k ↦
      (iterate_map_eq (encodeTerm (L := succPredLang)) spSuccTerm _ (fun _ ↦ rfl) k v0).symm
  have hnoCycle : Primrec fun n : ℕ ↦ encodeSentence (noCycleSent n) :=
    (primrec_allCode.comp (primrec_negCode.comp
      (primrec₂_equalCode.comp (hiter.comp Primrec.succ)
        (Primrec.const (encodeTerm v0))))).of_eq fun _ ↦ rfl
  exact hfin.union (Theory.IsRE.of_computable_range hnoCycle.to_comp)

private lemma encodeTerm_onTerm_succPred {α : Type*} [Encodable α] (t : succPredLang.Term α) :
    encodeTerm (succPredToCounterexample.onTerm t) = encodeTerm t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rw [LHom.onTerm, encodeTerm_func, encodeTerm_func, succPredToCounterexample_onFunction]
    have hc : @ComputableLanguage.encodeFunc counterexampleLang _ _ f =
        @ComputableLanguage.encodeFunc succPredLang _ _ f := by cases f <;> rfl
    rw [hc]; exact congrArg (funcCode _ _) (congrArg Encodable.encode (congrArg List.ofFn
      (funext ih)))

private lemma encodeBoundedFormula_onBoundedFormula_succPred {α : Type*} [Encodable α] {k : ℕ}
    (φ : succPredLang.BoundedFormula α k) :
    encodeBoundedFormula (succPredToCounterexample.onBoundedFormula φ) =
      encodeBoundedFormula φ := by
  induction φ with
  | falsum => rfl
  | equal _ _ => simp [LHom.onBoundedFormula, encodeTerm_onTerm_succPred]
  | rel r _ => exact r.elim
  | imp _ _ ih₁ ih₂ => simp [LHom.onBoundedFormula, ih₁, ih₂]
  | all _ ih => simp [LHom.onBoundedFormula, ih]

private lemma completeTheory_int_onTheory_isRE :
    (succPredToCounterexample.onTheory (succPredLang.completeTheory ℤ)).IsRE := by
  have hdecAx := Theory.isDecidable_of_isComplete_of_isRE succPredAxioms_isComplete
    succPredAxioms_isRE
  have hcongr : ∀ σ : succPredLang.Sentence,
      succPredAxioms ⊨ᵇ σ ↔ (succPredLang.completeTheory ℤ) ⊨ᵇ σ := fun σ ↦ by
    rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
    refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
    · have _ : ℤ ⊨ succPredAxioms := int_models_succPredAxioms
      exact M.is_model.realize_of_mem σ
        (Language.mem_completeTheory.mpr (h (Theory.ModelType.of succPredAxioms ℤ)))
    · have hZ : ℤ ⊨ succPredLang.completeTheory ℤ :=
        (Theory.model_iff _).mpr fun _ hmem ↦ Language.mem_completeTheory.mp hmem
      have hmem : σ ∈ succPredLang.completeTheory (M : Type) := by
        rw [completeTheory_eq_of_models_succPredAxioms (M : Type)]
        exact Language.mem_completeTheory.mpr (h (Theory.ModelType.of _ ℤ))
      exact Language.mem_completeTheory.mp hmem
  have hreZ : (succPredLang.completeTheory ℤ).IsRE :=
    ((Theory.isDecidable_congr hcongr).mp hdecAx).isRE_of_isDeductivelyClosed
      (Theory.completeTheory_isDeductivelyClosed ℤ)
  rw [Theory.isRE_iff] at hreZ ⊢
  refine hreZ.of_eq fun c ↦ ?_
  simp only [theoryCodes_iff, LHom.onTheory, Set.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  rw [encodeSentence_def, encodeSentence_def, encodeFormula_def, encodeFormula_def,
    LHom.onSentence, LHom.onFormula, encodeBoundedFormula_onBoundedFormula_succPred]

private lemma encodeBoundedFormula_listInf {α : Type*} [Encodable α] {k : ℕ}
    (fs : List (counterexampleLang.BoundedFormula α k)) :
    encodeBoundedFormula (BoundedFormula.listInf fs) =
      (fs.map encodeBoundedFormula).foldr andCode topCode := by
  induction fs with | nil => rfl | cons _ _ ih => simp [BoundedFormula.listInf_cons, ih]

private lemma encodeBoundedFormula_listSup {α : Type*} [Encodable α] {k : ℕ}
    (fs : List (counterexampleLang.BoundedFormula α k)) :
    encodeBoundedFormula (BoundedFormula.listSup fs) =
      (fs.map encodeBoundedFormula).foldr orCode falsumCode := by
  induction fs with | nil => rfl | cons _ _ ih => simp [BoundedFormula.listSup_cons, ih]

private lemma primrec_encodePatternFormula {k : ℕ}
    (t₀ : counterexampleLang.Term (Empty ⊕ Fin k)) :
    Primrec fun σ : List Bool ↦ encodeBoundedFormula (patternFormula t₀ σ) := by
  have hstep : Primrec fun c : ℕ ↦ funcCode 1 1 (Encodable.encode [c]) :=
    primrec_funcCode.comp (((Primrec.const 1).pair (Primrec.const 1)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))
  have ht : Primrec fun i : ℕ ↦ encodeTerm (shiftTerm t₀ (i : ℤ)) :=
    (Primrec.nat_iterate Primrec.id (Primrec.const (encodeTerm t₀))
      (hstep.comp Primrec.snd).to₂).of_eq fun i ↦ by
      rw [shiftTerm_natCast]
      exact (iterate_map_eq encodeTerm succTerm _ (fun _ ↦ rfl) i t₀).symm
  have hatom : Primrec fun i : ℕ ↦ encodeBoundedFormula (atomA (shiftTerm t₀ (i : ℤ))) :=
    (primrec_relCode.comp (((Primrec.const 1).pair (Primrec.const 0)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp ht (Primrec.const []))))).of_eq fun _ ↦ rfl
  have hrange : Primrec fun σ : List Bool ↦ List.range σ.length :=
    Primrec.list_range.comp Primrec.list_length
  have hget : Primrec₂ fun (σ : List Bool) (i : ℕ) ↦ σ.getD i false :=
    (Primrec.list_getD false).comp Primrec.fst Primrec.snd
  have hfoldAnd : Primrec fun l : List ℕ ↦ l.foldr andCode topCode :=
    Primrec.list_foldr Primrec.id (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (primrec₂_andCode.comp
    (hfoldAnd.comp (Primrec.list_map (primrec_list_filter hrange (Primrec.not.comp hget).to₂)
      ((primrec_negCode.comp hatom).comp Primrec.snd).to₂))
    (hfoldAnd.comp (Primrec.list_map (primrec_list_filter hrange hget)
      (hatom.comp Primrec.snd).to₂))).of_eq fun _ ↦ by
    rw [patternFormula_def, encodeBoundedFormula_inf, encodeBoundedFormula_listInf,
      encodeBoundedFormula_listInf, List.map_map, List.map_map]; rfl

/-- The counterexample theory $T$ (`counterexampleTheory`) is recursively enumerable (`IsRE`). -/
theorem counterexampleTheory_isRE : counterexampleTheory.IsRE := by
  classical
  have hmem : Primrec fun σ : List Bool ↦ decide (σ ∈ Computability.randomComplementTree) :=
    primrecPred_iff_primrec_decide.mp Computability.primrecPred_mem_randomComplementTree
  have hlevel : Primrec (levelWords Computability.randomComplementTree) :=
    (primrec_list_filter Computability.primrec_allBinaryWords (hmem.comp Primrec.snd).to₂).of_eq
      fun n ↦ by rw [levelWords_def]
  have hword : Primrec fun σ : List Bool ↦ encodeBoundedFormula (wordPatternSent σ) :=
    primrec_encodePatternFormula zeroTerm
  have hfoldOr : Primrec fun l : List ℕ ↦ l.foldr orCode falsumCode :=
    Primrec.list_foldr Primrec.id (Primrec.const falsumCode)
      (primrec₂_orCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have htreeCode : Primrec fun n : ℕ ↦
      encodeSentence (treeLevelSent Computability.randomComplementTree n) :=
    (hfoldOr.comp (Primrec.list_map hlevel (hword.comp Primrec.snd).to₂)).of_eq fun n ↦ by
      rw [encodeSentence_def, encodeFormula_def, treeLevelSent_def, encodeBoundedFormula_listSup,
        List.map_map]; rfl
  exact completeTheory_int_onTheory_isRE.union (Theory.IsRE.of_computable_range htreeCode.to_comp)

/-! ### 6. $\mathbb{Z}$-Chain Geometry, Signed Distance, Distance, and Neighborhoods -/

private lemma spSucc_reduct {M : Type*} [counterexampleLang.Structure M] (a : M) :
    @spSucc M (succPredToCounterexample.reduct M) a = succFn M a := by
  let _ : succPredLang.Structure M := succPredToCounterexample.reduct M
  exact (LHom.isExpansionOn_reduct succPredToCounterexample M).map_onFunction SuccPredFunc.succ ![a]

private lemma spPred_reduct {M : Type*} [counterexampleLang.Structure M] (a : M) :
    @spPred M (succPredToCounterexample.reduct M) a = predFn M a := by
  let _ : succPredLang.Structure M := succPredToCounterexample.reduct M
  exact (LHom.isExpansionOn_reduct succPredToCounterexample M).map_onFunction SuccPredFunc.pred ![a]

private lemma models_succPredAxioms_reduct (M : Type*) [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] :
    @Theory.Model succPredLang M (succPredToCounterexample.reduct M) succPredAxioms := by
  let _ : succPredLang.Structure M := succPredToCounterexample.reduct M
  have _ : succPredToCounterexample.IsExpansionOn M :=
    LHom.isExpansionOn_reduct succPredToCounterexample M
  have hbase : M ⊨ succPredToCounterexample.onTheory (succPredLang.completeTheory ℤ) :=
    Theory.Model.mono (inferInstance : M ⊨ counterexampleTheory) Set.subset_union_left
  have hZ := (succPredToCounterexample.onTheory_model (succPredLang.completeTheory ℤ)).mp hbase
  have _ : Nonempty M := ⟨spZero M⟩
  have _ := int_models_succPredAxioms
  rw [Theory.model_iff]; intro φ hφ
  exact hZ.realize_of_mem φ
    (Language.mem_completeTheory.mpr (Theory.realize_sentence_of_mem succPredAxioms hφ))

@[simp] theorem predFn_succFn {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) : predFn M (succFn M a) = a := by
  rw [← spSucc_reduct, ← spPred_reduct]
  let _ : succPredLang.Structure M := succPredToCounterexample.reduct M
  exact (models_succPredAxioms_iff.mp (models_succPredAxioms_reduct M)).1 a

@[simp] theorem succFn_predFn {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) : succFn M (predFn M a) = a := by
  rw [← spPred_reduct, ← spSucc_reduct]
  let _ : succPredLang.Structure M := succPredToCounterexample.reduct M
  exact (models_succPredAxioms_iff.mp (models_succPredAxioms_reduct M)).2.1 a

/-- Bundled permutation of `M` induced by `succFn M` and `predFn M` on any model of
`counterexampleTheory`. -/
def succEquiv (M : Type*) [counterexampleLang.Structure M] [M ⊨ counterexampleTheory] :
    Equiv.Perm M :=
  { toFun := succFn M, invFun := predFn M, left_inv := predFn_succFn, right_inv := succFn_predFn }

@[simp] theorem succEquiv_apply {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) : succEquiv M a = succFn M a := by rfl
@[simp] theorem succEquiv_symm_apply {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) : (succEquiv M).symm a = predFn M a := by rfl

private lemma intShift_eq_succEquiv_zpow {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (k : ℤ) (a : M) : intShift M k a = ((succEquiv M) ^ k) a := by
  cases k with
  | ofNat n => rw [intShift_ofNat, Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]; rfl
  | negSucc n =>
    rw [intShift_negSucc, Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one, zpow_natCast, ← inv_pow,
      Equiv.Perm.coe_pow]; rfl

theorem intShift_add {M : Type*} [counterexampleLang.Structure M] [M ⊨ counterexampleTheory]
    (k l : ℤ) (a : M) : intShift M (k + l) a = intShift M k (intShift M l a) := by
  rw [intShift_eq_succEquiv_zpow, intShift_eq_succEquiv_zpow, intShift_eq_succEquiv_zpow, zpow_add]
  rfl
theorem intShift_comm {M : Type*} [counterexampleLang.Structure M] [M ⊨ counterexampleTheory]
    (k l : ℤ) (a : M) : intShift M k (intShift M l a) = intShift M l (intShift M k a) := by
  rw [← intShift_add, ← intShift_add, add_comm]
@[simp] theorem intShift_neg_cancel {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (k : ℤ) (a : M) : intShift M (-k) (intShift M k a) = a := by
  rw [← intShift_add, neg_add_cancel, intShift_zero]
@[simp] theorem intShift_cancel_neg {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (k : ℤ) (a : M) : intShift M k (intShift M (-k) a) = a := by
  rw [← intShift_add, add_neg_cancel, intShift_zero]
@[simp] theorem succFn_intShift {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (k : ℤ) (a : M) :
    succFn M (intShift M k a) = intShift M (k + 1) a := by
  rw [← intShift_one M (intShift M k a), ← intShift_add, add_comm]
@[simp] theorem predFn_intShift {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (k : ℤ) (a : M) :
    predFn M (intShift M k a) = intShift M (k - 1) a := by
  rw [← intShift_neg_one M (intShift M k a), ← intShift_add, sub_eq_add_neg, add_comm]

theorem intShift_injective_right {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (k : ℤ) : Function.Injective (intShift M k) :=
  fun _ _ h ↦ by simpa using congrArg (intShift M (-k)) h

/-- Every $\mathbb{Z}$-orbit in a model of `counterexampleTheory` is torsion-free. -/
theorem intShift_injective_left {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) : Function.Injective fun k : ℤ ↦ intShift M k a := by
  let _ : succPredLang.Structure M := succPredToCounterexample.reduct M
  have _ := models_succPredAxioms_reduct M
  have hperm : succEquiv M = spPerm M := by ext x; exact (spSucc_reduct x).symm
  have heq : (fun k : ℤ ↦ intShift M k a) = fun k : ℤ ↦ ((spPerm M) ^ k) a := by
    funext k; rw [intShift_eq_succEquiv_zpow, hperm]
  rw [heq]; exact spPerm_zpow_injective (M := M) a

@[simp] theorem intShift_intElem {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (k l : ℤ) :
    intShift M k (intElem M l) = intElem M (l + k) := by
  rw [intElem_def, intElem_def, ← intShift_add, add_comm]
theorem intElem_add {M : Type*} [counterexampleLang.Structure M] [M ⊨ counterexampleTheory]
    (k l : ℤ) : intShift M k (intElem M l) = intElem M (l + k) := intShift_intElem k l
theorem intElem_injective {M : Type*} [counterexampleLang.Structure M] [M ⊨ counterexampleTheory] :
    Function.Injective (intElem M) := intShift_injective_left (zeroElem M)

/-- Signed distance from $a$ to $b$ in `M` (`k` if $b = a + \underline{k}$, else $\top$). -/
noncomputable def chainSignedDist (M : Type*) [counterexampleLang.Structure M] (a b : M) :
    WithTop ℤ :=
  by classical exact if h : ∃ k : ℤ, intShift M k a = b then (h.choose : WithTop ℤ) else ⊤
theorem chainSignedDist_def (M : Type*) [counterexampleLang.Structure M] (a b : M) :
    chainSignedDist M a b =
      @dite (WithTop ℤ) (∃ k : ℤ, intShift M k a = b) (Classical.propDecidable _)
        (fun h ↦ (h.choose : WithTop ℤ)) (fun _ ↦ ⊤) := by rfl

@[simp] theorem chainSignedDist_eq_coe_iff {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {a b : M} {k : ℤ} :
    chainSignedDist M a b = (k : WithTop ℤ) ↔ intShift M k a = b := by
  classical rw [chainSignedDist_def]; split_ifs with h
  · rw [WithTop.coe_inj]
    exact ⟨fun hk ↦ hk ▸ h.choose_spec,
      fun hk ↦ intShift_injective_left a (h.choose_spec.trans hk.symm)⟩
  · simp only [WithTop.top_ne_coe, false_iff]; exact fun hk ↦ h ⟨k, hk⟩

@[simp] theorem chainSignedDist_eq_top_iff {M : Type*} [counterexampleLang.Structure M] {a b : M} :
    chainSignedDist M a b = ⊤ ↔ ∀ k : ℤ, intShift M k a ≠ b := by
  classical rw [chainSignedDist_def]; split_ifs with h
  · simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]; exact h
  · simp only [true_iff]; exact fun k hk ↦ h ⟨k, hk⟩

@[simp] theorem chainSignedDist_intShift_right {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) (k : ℤ) :
    chainSignedDist M a (intShift M k a) = (k : WithTop ℤ) := chainSignedDist_eq_coe_iff.mpr rfl
@[simp] theorem chainSignedDist_intShift_left {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) (k : ℤ) :
    chainSignedDist M (intShift M k a) a = ((-k : ℤ) : WithTop ℤ) :=
  chainSignedDist_eq_coe_iff.mpr (intShift_neg_cancel k a)
@[simp] theorem chainSignedDist_self {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) :
    chainSignedDist M a a = ((0 : ℤ) : WithTop ℤ) :=
  chainSignedDist_eq_coe_iff.mpr (intShift_zero M a)

theorem chainSignedDist_symm_coe {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {a b : M} {k : ℤ} :
    chainSignedDist M a b = (k : WithTop ℤ) ↔
      chainSignedDist M b a = ((-k : ℤ) : WithTop ℤ) := by
  rw [chainSignedDist_eq_coe_iff, chainSignedDist_eq_coe_iff]
  exact ⟨fun h ↦ by rw [← h, intShift_neg_cancel], fun h ↦ by rw [← h, intShift_cancel_neg]⟩

theorem chainSignedDist_trans_coe {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {a b c : M} {k₁ k₂ : ℤ}
    (h₁ : chainSignedDist M a b = (k₁ : WithTop ℤ))
    (h₂ : chainSignedDist M b c = (k₂ : WithTop ℤ)) :
    chainSignedDist M a c = ((k₁ + k₂ : ℤ) : WithTop ℤ) := by
  rw [chainSignedDist_eq_coe_iff] at h₁ h₂ ⊢; rw [add_comm, intShift_add, h₁, h₂]

/-- Unsigned $\mathbb{Z}$-chain distance between $a$ and $b$ in `M`, valued in
$\mathbb{N}_\infty$. -/
noncomputable def chainDist (M : Type*) [counterexampleLang.Structure M] (a b : M) : ℕ∞ :=
  WithTop.recTopCoe ⊤ (fun k : ℤ ↦ (k.natAbs : ℕ∞)) (chainSignedDist M a b)
theorem chainDist_def (M : Type*) [counterexampleLang.Structure M] (a b : M) :
    chainDist M a b =
      WithTop.recTopCoe ⊤ (fun k : ℤ ↦ (k.natAbs : ℕ∞)) (chainSignedDist M a b) := by
  rfl

@[simp] theorem chainDist_intShift_right {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) (k : ℤ) :
    chainDist M a (intShift M k a) = (k.natAbs : ℕ∞) := by
  rw [chainDist_def, chainSignedDist_intShift_right, WithTop.recTopCoe_coe]
@[simp] theorem chainDist_intShift_left {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) (k : ℤ) :
    chainDist M (intShift M k a) a = (k.natAbs : ℕ∞) := by
  rw [chainDist_def, chainSignedDist_intShift_left, WithTop.recTopCoe_coe, Int.natAbs_neg]
@[simp] theorem chainDist_self {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] (a : M) : chainDist M a a = 0 := by
  rw [chainDist_def, chainSignedDist_self, WithTop.recTopCoe_coe, Int.natAbs_zero, Nat.cast_zero]
@[simp] theorem chainDist_eq_top_iff {M : Type*} [counterexampleLang.Structure M] {a b : M} :
    chainDist M a b = ⊤ ↔ chainSignedDist M a b = ⊤ := by
  rw [chainDist_def]; cases chainSignedDist M a b <;> simp

@[simp] theorem chainDist_eq_zero_iff {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {a b : M} : chainDist M a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ chainDist_self a⟩
  rw [chainDist_def] at h
  cases hs : chainSignedDist M a b with
  | top => simp [hs] at h
  | coe k =>
    rw [hs, WithTop.recTopCoe_coe, Nat.cast_eq_zero, Int.natAbs_eq_zero] at h
    subst h; simpa using chainSignedDist_eq_coe_iff.mp hs

theorem chainDist_comm {M : Type*} [counterexampleLang.Structure M] [M ⊨ counterexampleTheory]
    (a b : M) : chainDist M a b = chainDist M b a := by
  cases hs : chainSignedDist M a b with
  | top =>
    have htop : chainSignedDist M b a = ⊤ := by
      rw [chainSignedDist_eq_top_iff] at hs ⊢
      exact fun k hk ↦ hs (-k) (by rw [← hk, intShift_neg_cancel])
    rw [chainDist_def, chainDist_def, hs, htop]
  | coe k =>
    rw [chainDist_def, chainDist_def, hs, chainSignedDist_symm_coe.mp hs, WithTop.recTopCoe_coe,
      WithTop.recTopCoe_coe, Int.natAbs_neg]

theorem chainDist_triangle {M : Type*} [counterexampleLang.Structure M] [M ⊨ counterexampleTheory]
    (a b c : M) : chainDist M a c ≤ chainDist M a b + chainDist M b c := by
  cases hab : chainSignedDist M a b with
  | top => rw [chainDist_def M a b, hab, WithTop.recTopCoe_top, top_add]; exact le_top
  | coe k₁ =>
    cases hbc : chainSignedDist M b c with
    | top => rw [chainDist_eq_top_iff.mpr hbc, add_top]; exact le_top
    | coe k₂ =>
      rw [chainDist_def, chainDist_def, chainDist_def, hab, hbc, chainSignedDist_trans_coe hab hbc,
        WithTop.recTopCoe_coe, WithTop.recTopCoe_coe, WithTop.recTopCoe_coe, ← Nat.cast_add,
        Nat.cast_le]
      exact Int.natAbs_add_le k₁ k₂

theorem chainDist_le_coe_iff {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {a b : M} {r : ℕ} :
    chainDist M a b ≤ (r : ℕ∞) ↔ ∃ k : ℤ, k.natAbs ≤ r ∧ intShift M k a = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [chainDist_def] at h
    cases hs : chainSignedDist M a b with
    | top => rw [hs, WithTop.recTopCoe_top, top_le_iff] at h; exact absurd h (ENat.natCast_ne_top r)
    | coe k =>
      rw [hs, WithTop.recTopCoe_coe, Nat.cast_le] at h
      exact ⟨k, h, chainSignedDist_eq_coe_iff.mp hs⟩
  · rintro ⟨k, hkr, rfl⟩; rw [chainDist_intShift_right, Nat.cast_le]; exact hkr

/-- The finite $r$-neighborhood $\{a - \underline{r}, \ldots, a + \underline{r}\}$ of $a \in M$. -/
noncomputable def nhd (M : Type*) [counterexampleLang.Structure M] (r : ℕ) (a : M) : Finset M :=
  @Finset.image ℤ M (Classical.decEq M) (fun k ↦ intShift M k a) (Finset.Icc (-(r : ℤ)) (r : ℤ))
theorem nhd_def (M : Type*) [counterexampleLang.Structure M] (r : ℕ) (a : M) :
    nhd M r a =
      @Finset.image ℤ M (Classical.decEq M) (fun k ↦ intShift M k a)
        (Finset.Icc (-(r : ℤ)) (r : ℤ)) := by rfl

theorem mem_nhd_iff_exists {M : Type*} [counterexampleLang.Structure M] {r : ℕ} {a b : M} :
    b ∈ nhd M r a ↔ ∃ k : ℤ, -(r : ℤ) ≤ k ∧ k ≤ (r : ℤ) ∧ intShift M k a = b := by
  classical
  simp only [nhd_def, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨k, ⟨h1, h2⟩, hk⟩ ↦ ⟨k, h1, h2, hk⟩, fun ⟨k, h1, h2, hk⟩ ↦ ⟨k, ⟨h1, h2⟩, hk⟩⟩

@[simp] theorem mem_nhd_iff {M : Type*} [counterexampleLang.Structure M] [M ⊨ counterexampleTheory]
    {r : ℕ} {a b : M} : b ∈ nhd M r a ↔ chainDist M a b ≤ (r : ℕ∞) := by
  rw [mem_nhd_iff_exists, chainDist_le_coe_iff]
  exact exists_congr fun _ ↦ by rw [← and_assoc]; exact and_congr_left fun _ ↦ by omega

theorem intShift_mem_nhd_iff {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r : ℕ} {a : M} {k : ℤ} :
    intShift M k a ∈ nhd M r a ↔ k.natAbs ≤ r := by
  rw [mem_nhd_iff, chainDist_intShift_right, Nat.cast_le]

@[simp] theorem self_mem_nhd {M : Type*} [counterexampleLang.Structure M] (r : ℕ) (a : M) :
    a ∈ nhd M r a := mem_nhd_iff_exists.mpr ⟨0, by omega, by omega, intShift_zero M a⟩

@[simp] theorem nhd_zero {M : Type*} [counterexampleLang.Structure M] (a : M) :
    nhd M 0 a = {a} := by
  ext b; rw [mem_nhd_iff_exists, Finset.mem_singleton]
  refine ⟨fun ⟨k, h1, h2, hb⟩ ↦ ?_, ?_⟩
  · obtain rfl : k = 0 := by omega
    simpa using hb.symm
  · rintro rfl; exact ⟨0, le_rfl, le_rfl, intShift_zero M _⟩

theorem nhd_mono {M : Type*} [counterexampleLang.Structure M] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (a : M) :
    nhd M r₁ a ⊆ nhd M r₂ a := fun _ hb ↦ by
  obtain ⟨k, h1, h2, rfl⟩ := mem_nhd_iff_exists.mp hb
  exact mem_nhd_iff_exists.mpr ⟨k, by omega, by omega, rfl⟩

@[simp] theorem card_nhd {M : Type*} [counterexampleLang.Structure M] [M ⊨ counterexampleTheory]
    (r : ℕ) (a : M) : (nhd M r a).card = 2 * r + 1 := by
  classical
  rw [nhd_def, Finset.card_image_of_injective _ (intShift_injective_left a), Int.card_Icc]; omega

theorem nhd_subset_nhd_of_chainDist_le {M : Type*} [counterexampleLang.Structure M]
    [M ⊨ counterexampleTheory] {r₁ r₂ : ℕ} {a b : M} (h : chainDist M a b ≤ (r₁ : ℕ∞)) :
    nhd M r₂ b ⊆ nhd M (r₁ + r₂) a := fun c hc ↦ by
  rw [mem_nhd_iff] at hc ⊢
  exact (chainDist_triangle a b c).trans (by rw [Nat.cast_add]; exact add_le_add h hc)

/-! ### 7. Generic Extension of the Counterexample Theory -/

/-- Existential sentence $\exists x\, \mathrm{patternFormula}(x, \sigma)$ asserting that $\sigma$
occurs along some $\mathbb{Z}$-chain. -/
def genericPatternSent (σ : List Bool) : counterexampleLang.Sentence := ∃' (patternFormula (&0) σ)
theorem genericPatternSent_def (σ : List Bool) :
    genericPatternSent σ = ∃' (patternFormula (&0) σ) := by rfl

theorem realize_genericPatternSent_iff (M : Type*) [counterexampleLang.Structure M]
    (σ : List Bool) :
    M ⊨ genericPatternSent σ ↔
      ∃ x : M, ∀ (i : ℕ) (hi : i < σ.length),
        (relA M (intShift M (i : ℤ) x) ↔ σ[i] = true) := by
  rw [Sentence.Realize, Formula.Realize, genericPatternSent_def, BoundedFormula.realize_ex]
  exact exists_congr fun x ↦ by simp [realize_patternFormula_iff, snoc_default_zero]

/-- The generic extension of `counterexampleTheory` adjoining `genericPatternSent σ` for every
$\sigma \in 2^{<\omega}$. -/
noncomputable def genericCounterexampleTheory : counterexampleLang.Theory :=
  counterexampleTheory ∪ Set.range genericPatternSent
theorem genericCounterexampleTheory_def :
    genericCounterexampleTheory = counterexampleTheory ∪ Set.range genericPatternSent := by rfl

private structure GenericChain (X : ℕ → Bool) where
  idx : Unit ⊕ List Bool
  pos : ℤ

private instance instCounterexampleStructureGenericChain (X : ℕ → Bool) :
    counterexampleLang.Structure (GenericChain X) where
  funMap {n} f args := match n, f with
    | 0, .zero => ⟨Sum.inl (), 0⟩
    | 1, .succ => ⟨(args 0).idx, (args 0).pos + 1⟩
    | 1, .pred => ⟨(args 0).idx, (args 0).pos - 1⟩
  RelMap {n} r args := match n, r with
    | 1, .predA =>
      match (args 0).idx with
      | Sum.inl () => 0 ≤ (args 0).pos ∧ X (args 0).pos.toNat = true
      | Sum.inr σ => 0 ≤ (args 0).pos ∧ ∃ hlt : (args 0).pos.toNat < σ.length,
          σ[(args 0).pos.toNat] = true

private lemma intShift_genericChain_nat (X : ℕ → Bool) (n : ℕ) (idx : Unit ⊕ List Bool) (z : ℤ) :
    intShift (GenericChain X) (n : ℤ) ⟨idx, z⟩ = ⟨idx, z + (n : ℤ)⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [intShift_natCast, Function.iterate_succ_apply', ← intShift_natCast, ih]
    exact congrArg (GenericChain.mk idx) (by
      change z + (n : ℤ) + 1 = z + ↑(n + 1); omega)

/-- The generic extension `genericCounterexampleTheory` is satisfiable (consistent). -/
theorem genericCounterexampleTheory_isSatisfiable : genericCounterexampleTheory.IsSatisfiable := by
  obtain ⟨X, hX⟩ := Computability.exists_mem_infinitePaths_randomComplementTree
  let _ : succPredLang.Structure (GenericChain X) :=
    succPredToCounterexample.reduct (GenericChain X)
  have _ : succPredToCounterexample.IsExpansionOn (GenericChain X) :=
    LHom.isExpansionOn_reduct succPredToCounterexample (GenericChain X)
  have _ : Nonempty (GenericChain X) := ⟨⟨Sum.inl (), 0⟩⟩
  have hbase : GenericChain X ⊨ succPredToCounterexample.onTheory (succPredLang.completeTheory ℤ) :=
    by
    refine (succPredToCounterexample.onTheory_model (succPredLang.completeTheory ℤ)).mpr ?_
    have _ : GenericChain X ⊨ succPredAxioms := by
      refine models_succPredAxioms_iff.mpr ⟨fun ⟨i, z⟩ ↦ ?_, fun ⟨i, z⟩ ↦ ?_, fun n ⟨i, z⟩ ↦ ?_⟩
      · rw [spSucc_reduct, spPred_reduct]
        exact congrArg (GenericChain.mk i) (by change z + 1 - 1 = z; omega)
      · rw [spPred_reduct, spSucc_reduct]
        exact congrArg (GenericChain.mk i) (by change z - 1 + 1 = z; omega)
      · have hiter : ∀ k : ℕ, (spSucc (GenericChain X))^[k] ⟨i, z⟩ = ⟨i, z + (k : ℤ)⟩ := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih, spSucc_reduct]
            exact congrArg (GenericChain.mk i) (by change z + (k : ℤ) + 1 = z + ↑(k + 1); omega)
        rw [hiter (n + 1)]; intro heq
        have hz := congrArg GenericChain.pos heq; dsimp at hz; omega
    have hTh := completeTheory_eq_of_models_succPredAxioms (GenericChain X)
    rw [Theory.model_iff]; intro φ hφ; rw [← hTh] at hφ; exact Language.mem_completeTheory.mp hφ
  have hmp : modelPath (GenericChain X) = X := by
    funext n
    have helem : intElem (GenericChain X) (n : ℤ) = ⟨Sum.inl (), (n : ℤ)⟩ :=
      (intShift_genericChain_nat X n (Sum.inl ()) 0).trans
        (congrArg (GenericChain.mk _) (zero_add _))
    cases hXn : X n
    · refine modelPath_eq_false_iff.mpr ?_
      rw [helem]; change ¬ (0 ≤ (n : ℤ) ∧ X (n : ℤ).toNat = true); simp [hXn]
    · refine modelPath_eq_true_iff.mpr ?_
      rw [helem]; exact ⟨Int.natCast_nonneg n, by simpa using hXn⟩
  have htree : GenericChain X ⊨ Set.range (treeLevelSent Computability.randomComplementTree) := by
    rw [Theory.model_iff]; rintro _ ⟨n, rfl⟩
    rw [realize_treeLevelSent_iff, hmp, Computability.prefixWord_def]
    exact (Computability.mem_infinitePaths_iff.mp hX) n
  have hgen : GenericChain X ⊨ Set.range genericPatternSent := by
    rw [Theory.model_iff]; rintro _ ⟨σ, rfl⟩
    rw [realize_genericPatternSent_iff]; refine ⟨⟨Sum.inr σ, 0⟩, fun i hi ↦ ?_⟩
    rw [intShift_genericChain_nat, zero_add]
    change (0 ≤ (i : ℤ) ∧ ∃ hlt : (i : ℤ).toNat < σ.length, σ[(i : ℤ).toNat] = true) ↔
      σ[i] = true
    simp [Int.natCast_nonneg i, hi]
  have _ : GenericChain X ⊨ genericCounterexampleTheory :=
    Theory.Model.union (Theory.Model.union hbase htree) hgen
  exact ⟨Theory.ModelType.of genericCounterexampleTheory (GenericChain X)⟩

/-- The generic extension `genericCounterexampleTheory` is recursively enumerable (`IsRE`). -/
theorem genericCounterexampleTheory_isRE : genericCounterexampleTheory.IsRE := by
  have hgenSent : Primrec fun σ : List Bool ↦ encodeSentence (genericPatternSent σ) :=
    (primrec_exCode.comp (primrec_encodePatternFormula (&0))).of_eq fun _ ↦ rfl
  have hseq := hgenSent.comp Computability.primrec_binaryWordEquiv
  have hrangeEq : Set.range (fun n : ℕ ↦ genericPatternSent (Computability.binaryWordEquiv n)) =
      Set.range genericPatternSent := by
    ext φ; simp only [Set.mem_range]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨_, hn⟩,
      fun ⟨σ, hσ⟩ ↦ ⟨Computability.binaryWordEquiv.symm σ, by simpa using hσ⟩⟩
  exact counterexampleTheory_isRE.union (hrangeEq ▸ Theory.IsRE.of_computable_range hseq.to_comp)

end Papers.arxiv_2309_11598
