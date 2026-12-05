module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import Papers.arxiv_2302_13764.GuardedRecursionCore
public import Papers.arxiv_2302_13764.GuardedRecursionDefs

/-!
# Appendix B Definitions: Guarded Predicative Recursion (`GPR^i` and `GPR^i_bound`)

This module defines the syntax and semantics of discrete first-order logic with arbitrary numeric
predicates (`FO[Arb]`) extended by polylogarithmic guarded predicative recursion (`GPR^i` and
`GPR^i_bound`) from Appendix B (`Notation B.1`, `Definition B.2`,
`arxiv_ringcircs.tex:2417-2459`).

* `BoolFOFormula`: first-order logic over Boolean word structures `(Fin n, <, w)` with static
  numeric predicates `L_static`, dynamically bound predicates `DynAux ars`, and a `hasInput`
  flag syntactically enforcing input-independence of guard formulae `ξ`.
* `GPRBodyFormula`: strictly positive recursive body `θ(\bar x, \bar y_1, …, \bar y_{i+1}, P^+)`
  where `P` occurs only positively and only under guarded quantifiers.
* `GPRFormula`, `GPRSentence`, `GPRClass`: full `FO[Arb] + GPR^i` and `FO[Arb] + GPR^i_bound`
  language classes over `Bool`.
-/

namespace Papers.arxiv_2302_13764

open Cslib Cslib.Circuits

public section

/-- Interpretation of a family of relation symbols on a carrier `A`. -/
abbrev BoolRelInterp (A : Type) (L : ℕ → Type) : Type :=
  ∀ {k : ℕ}, L k → (Fin k → A) → Prop

/-- Extend a dynamic relation interpretation with a new relation of arity `ar`. -/
def consDynRel {A : Type} {ar : ℕ} {ars : List ℕ}
    (P : (Fin ar → A) → Prop) (auxD : BoolRelInterp A (DynAux ars)) :
    BoolRelInterp A (DynAux (ar :: ars)) :=
  fun {_} d args =>
    Fin.cases (motive := fun j : Fin (ars.length + 1) => (ar :: ars)[j] = _ → Prop)
      (fun h0 => P (args ∘ Fin.cast h0))
      (fun j' hj' => auxD ⟨j', hj'⟩ args)
      d.1 d.2

@[simp]
theorem consDynRel_zero {A : Type} {ar k : ℕ} {ars : List ℕ}
    (P : (Fin ar → A) → Prop) (auxD : BoolRelInterp A (DynAux ars))
    (h0 : (ar :: ars)[(0 : Fin (ars.length + 1))] = k) (args : Fin k → A) :
    consDynRel P auxD ⟨0, h0⟩ args = P (args ∘ Fin.cast h0) := by
  dsimp only [consDynRel]
  rw [Fin.cases_zero]

@[simp]
theorem consDynRel_succ {A : Type} {ar k : ℕ} {ars : List ℕ}
    (P : (Fin ar → A) → Prop) (auxD : BoolRelInterp A (DynAux ars))
    (j' : Fin ars.length) (hj' : (ar :: ars)[j'.succ] = k) (args : Fin k → A) :
    consDynRel P auxD ⟨j'.succ, hj'⟩ args = auxD ⟨j', hj'⟩ args := by
  dsimp only [consDynRel]
  rw [Fin.cases_succ]

/-- The unique dynamic relation interpretation for the empty binding list `[]`. -/
abbrev emptyDynRel (n : ℕ) : BoolRelInterp (Fin n) (DynAux []) :=
  fun {_} d _ => d.1.elim0

/-- First-order formulae over discrete Boolean word structures `(Fin n, <, w)` with static
numeric predicates `L_static` and dynamically bound predicates `DynAux ars` (`Appendix B`,
`arxiv_ringcircs.tex:2424-2458`). When `hasInput = false`, input-word predicates are syntactically
disallowed (used for input-independent guard formulae `ξ`). -/
inductive BoolFOFormula (hasInput : Bool) (L_static : ℕ → Type) (ars : List ℕ) : ℕ → Type
  | tt {v : ℕ} : BoolFOFormula hasInput L_static ars v
  | ff {v : ℕ} : BoolFOFormula hasInput L_static ars v
  | inputAt {v : ℕ} (h : hasInput = true) (x : Fin v) : BoolFOFormula hasInput L_static ars v
  | idxEq {v : ℕ} (x y : Fin v) : BoolFOFormula hasInput L_static ars v
  | idxLt {v : ℕ} (x y : Fin v) : BoolFOFormula hasInput L_static ars v
  | staticRel {v k : ℕ} (R : L_static k) (args : Fin k → Fin v) :
      BoolFOFormula hasInput L_static ars v
  | dynRel {v k : ℕ} (P : DynAux ars k) (args : Fin k → Fin v) :
      BoolFOFormula hasInput L_static ars v
  | not {v : ℕ} (φ : BoolFOFormula hasInput L_static ars v) :
      BoolFOFormula hasInput L_static ars v
  | and {v : ℕ} (φ ψ : BoolFOFormula hasInput L_static ars v) :
      BoolFOFormula hasInput L_static ars v
  | or {v : ℕ} (φ ψ : BoolFOFormula hasInput L_static ars v) :
      BoolFOFormula hasInput L_static ars v
  | imp {v : ℕ} (φ ψ : BoolFOFormula hasInput L_static ars v) :
      BoolFOFormula hasInput L_static ars v
  | iff {v : ℕ} (φ ψ : BoolFOFormula hasInput L_static ars v) :
      BoolFOFormula hasInput L_static ars v
  | ex {v : ℕ} (φ : BoolFOFormula hasInput L_static ars (v + 1)) :
      BoolFOFormula hasInput L_static ars v
  | all {v : ℕ} (φ : BoolFOFormula hasInput L_static ars (v + 1)) :
      BoolFOFormula hasInput L_static ars v

/-- Satisfaction of a `BoolFOFormula` on a Boolean word `w : Fin n → Bool`. -/
def BoolFOFormula.Realize {hasInput : Bool} {L_static : ℕ → Type} {ars : List ℕ} {n : ℕ}
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (auxD : BoolRelInterp (Fin n) (DynAux ars)) :
    ∀ {v : ℕ}, (Fin v → Fin n) → BoolFOFormula hasInput L_static ars v → Prop
  | _, _, .tt => True
  | _, _, .ff => False
  | _, env, .inputAt _ x => w (env x) = true
  | _, env, .idxEq x y => env x = env y
  | _, env, .idxLt x y => env x < env y
  | _, env, .staticRel R args => auxS R (fun j => env (args j))
  | _, env, .dynRel P args => auxD P (fun j => env (args j))
  | _, env, .not φ => ¬ φ.Realize w auxS auxD env
  | _, env, .and φ ψ => φ.Realize w auxS auxD env ∧ ψ.Realize w auxS auxD env
  | _, env, .or φ ψ => φ.Realize w auxS auxD env ∨ ψ.Realize w auxS auxD env
  | _, env, .imp φ ψ => φ.Realize w auxS auxD env → ψ.Realize w auxS auxD env
  | _, env, .iff φ ψ => φ.Realize w auxS auxD env ↔ ψ.Realize w auxS auxD env
  | _, env, .ex φ => ∃ a : Fin n, φ.Realize w auxS auxD (Fin.snoc env a)
  | _, env, .all φ => ∀ a : Fin n, φ.Realize w auxS auxD (Fin.snoc env a)

section BoolFORealizeSimp

variable {hasInput : Bool} {L_static : ℕ → Type} {ars : List ℕ} {n v : ℕ}
  (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
  (auxD : BoolRelInterp (Fin n) (DynAux ars)) (env : Fin v → Fin n)

@[simp]
theorem BoolFOFormula.realize_tt :
    (BoolFOFormula.tt (hasInput := hasInput) (L_static := L_static) (ars := ars)).Realize
      w auxS auxD env ↔ True := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_ff :
    (BoolFOFormula.ff (hasInput := hasInput) (L_static := L_static) (ars := ars)).Realize
      w auxS auxD env ↔ False := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_inputAt (h : hasInput = true) (x : Fin v) :
    (BoolFOFormula.inputAt (L_static := L_static) (ars := ars) h x).Realize w auxS auxD env ↔
      w (env x) = true := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_idxEq (x y : Fin v) :
    (BoolFOFormula.idxEq (hasInput := hasInput) (L_static := L_static) (ars := ars) x y).Realize
      w auxS auxD env ↔ env x = env y := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_idxLt (x y : Fin v) :
    (BoolFOFormula.idxLt (hasInput := hasInput) (L_static := L_static) (ars := ars) x y).Realize
      w auxS auxD env ↔ env x < env y := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_staticRel {k : ℕ} (R : L_static k) (args : Fin k → Fin v) :
    (BoolFOFormula.staticRel (hasInput := hasInput) (ars := ars) R args).Realize
      w auxS auxD env ↔ auxS R (fun j => env (args j)) := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_dynRel {k : ℕ} (P : DynAux ars k) (args : Fin k → Fin v) :
    (BoolFOFormula.dynRel (hasInput := hasInput) (L_static := L_static) P args).Realize
      w auxS auxD env ↔ auxD P (fun j => env (args j)) := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_not (φ : BoolFOFormula hasInput L_static ars v) :
    φ.not.Realize w auxS auxD env ↔ ¬ φ.Realize w auxS auxD env := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_and (φ ψ : BoolFOFormula hasInput L_static ars v) :
    (φ.and ψ).Realize w auxS auxD env ↔
      φ.Realize w auxS auxD env ∧ ψ.Realize w auxS auxD env := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_or (φ ψ : BoolFOFormula hasInput L_static ars v) :
    (φ.or ψ).Realize w auxS auxD env ↔
      φ.Realize w auxS auxD env ∨ ψ.Realize w auxS auxD env := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_imp (φ ψ : BoolFOFormula hasInput L_static ars v) :
    (φ.imp ψ).Realize w auxS auxD env ↔
      (φ.Realize w auxS auxD env → ψ.Realize w auxS auxD env) := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_iff (φ ψ : BoolFOFormula hasInput L_static ars v) :
    (φ.iff ψ).Realize w auxS auxD env ↔
      (φ.Realize w auxS auxD env ↔ ψ.Realize w auxS auxD env) := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_ex (φ : BoolFOFormula hasInput L_static ars (v + 1)) :
    φ.ex.Realize w auxS auxD env ↔ ∃ a : Fin n, φ.Realize w auxS auxD (Fin.snoc env a) := Iff.rfl

@[simp]
theorem BoolFOFormula.realize_all (φ : BoolFOFormula hasInput L_static ars (v + 1)) :
    φ.all.Realize w auxS auxD env ↔ ∀ a : Fin n, φ.Realize w auxS auxD (Fin.snoc env a) := Iff.rfl

end BoolFORealizeSimp

/-- Input-independent guard satisfaction (`hasInput = false, ars = []`) does not depend on `w`. -/
theorem BoolFOFormula.realize_input_indep {L_static : ℕ → Type} {n : ℕ}
    (auxS : BoolRelInterp (Fin n) L_static) (w₁ w₂ : Fin n → Bool)
    (auxD₁ auxD₂ : BoolRelInterp (Fin n) (DynAux [])) :
    ∀ {v : ℕ} (env : Fin v → Fin n) (ξ : BoolFOFormula false L_static [] v),
      ξ.Realize w₁ auxS auxD₁ env ↔ ξ.Realize w₂ auxS auxD₂ env
  | _, _, .tt => Iff.rfl
  | _, _, .ff => Iff.rfl
  | _, _, .inputAt h _ => nomatch h
  | _, _, .idxEq _ _ => Iff.rfl
  | _, _, .idxLt _ _ => Iff.rfl
  | _, _, .staticRel _ _ => Iff.rfl
  | _, _, .dynRel P _ => P.1.elim0
  | _, env, .not φ => not_congr (BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ env φ)
  | _, env, .and φ ψ =>
    and_congr (BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ env φ)
      (BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ env ψ)
  | _, env, .or φ ψ =>
    or_congr (BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ env φ)
      (BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ env ψ)
  | _, env, .imp φ ψ =>
    imp_congr (BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ env φ)
      (BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ env ψ)
  | _, env, .iff φ ψ =>
    iff_congr (BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ env φ)
      (BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ env ψ)
  | _, env, .ex φ =>
    exists_congr fun a =>
      BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ (Fin.snoc env a) φ
  | _, env, .all φ =>
    forall_congr' fun a =>
      BoolFOFormula.realize_input_indep auxS w₁ w₂ auxD₁ auxD₂ (Fin.snoc env a) φ

/-- Positive-only recursive body formula `θ(\bar x, \bar y_1, …, \bar y_{i+1}, P^+)` for
guarded predicative recursion (`Definition B.2`, `arxiv_ringcircs.tex:2436-2458`). The relation
variable `P` occurs only positively (`recCall`, combined with `and`, `or`, `guardedEx`,
`guardedAll`) and only inside guarded quantifiers whose guard formula `ξ` contains no input
relation symbol. -/
inductive GPRBodyFormula (L_static : ℕ → Type) (ars : List ℕ)
    (i : ℕ) (bounded : Bool) (kFix c kExtra : ℕ) : ℕ → Type
  | base {m : ℕ}
      (φ : BoolFOFormula true L_static ars (kFix + (m + 1) * (i * c + kExtra))) :
      GPRBodyFormula L_static ars i bounded kFix c kExtra m
  | recCall {m : ℕ} (idx : Fin m) :
      GPRBodyFormula L_static ars i bounded kFix c kExtra m
  | and {m : ℕ}
      (θ₁ θ₂ : GPRBodyFormula L_static ars i bounded kFix c kExtra m) :
      GPRBodyFormula L_static ars i bounded kFix c kExtra m
  | or {m : ℕ}
      (θ₁ θ₂ : GPRBodyFormula L_static ars i bounded kFix c kExtra m) :
      GPRBodyFormula L_static ars i bounded kFix c kExtra m
  | guardedEx {m : ℕ}
      (ξ : BoolFOFormula false L_static [] (kFix + (m + 2) * (i * c + kExtra)))
      (body : GPRBodyFormula L_static ars i bounded kFix c kExtra (m + 1)) :
      GPRBodyFormula L_static ars i bounded kFix c kExtra m
  | guardedAll {m : ℕ}
      (ξ : BoolFOFormula false L_static [] (kFix + (m + 2) * (i * c + kExtra)))
      (body : GPRBodyFormula L_static ars i bounded kFix c kExtra (m + 1)) :
      GPRBodyFormula L_static ars i bounded kFix c kExtra m

/-- Active guarded candidate set for a `GPR` quantifier (`Notation B.1`, `Definition B.2`,
with `topTwo` restriction for `GPR^i_bound`). Independent of the input word `w`. -/
noncomputable def activeGPRGuardSet {L_static : ℕ → Type} {i kFix c kExtra n m : ℕ}
    (bounded : Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) (zs : Fin m → RecCoord n i c kExtra)
    (ξ : BoolFOFormula false L_static [] (kFix + (m + 2) * (i * c + kExtra))) :
    Finset (RecCoord n i c kExtra) := by
  classical
  let raw : Finset (RecCoord n i c kExtra) :=
    Finset.univ.filter fun z =>
      recCoordGuard y z ∧
        ξ.Realize (fun _ => false) auxS (emptyDynRel n) (bodyEnv x y (Fin.snoc zs z))
  exact if bounded then @topTwo _ (recCoordLinearOrder n i c kExtra) raw else raw

theorem activeGPRGuardSet_subset_guard {L_static : ℕ → Type} {i kFix c kExtra n m : ℕ}
    (bounded : Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) (zs : Fin m → RecCoord n i c kExtra)
    (ξ : BoolFOFormula false L_static [] (kFix + (m + 2) * (i * c + kExtra)))
    {z : RecCoord n i c kExtra} (hz : z ∈ activeGPRGuardSet bounded auxS x y zs ξ) :
    recCoordGuard y z := by
  classical
  dsimp only [activeGPRGuardSet] at hz
  split_ifs at hz
  · exact (Finset.mem_filter.mp (@topTwo_subset _ (recCoordLinearOrder n i c kExtra) _ z hz)).2.1
  · exact (Finset.mem_filter.mp hz).2.1

theorem card_activeGPRGuardSet_le_two {L_static : ℕ → Type} {i kFix c kExtra n m : ℕ}
    (auxS : BoolRelInterp (Fin n) L_static)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) (zs : Fin m → RecCoord n i c kExtra)
    (ξ : BoolFOFormula false L_static [] (kFix + (m + 2) * (i * c + kExtra))) :
    (activeGPRGuardSet true auxS x y zs ξ).card ≤ 2 := by
  classical
  simpa [activeGPRGuardSet] using @card_topTwo_le_two _ (recCoordLinearOrder n i c kExtra) _

theorem activeGPRGuardSet_eq {L_static : ℕ → Type} {i kFix c kExtra n m : ℕ}
    (bounded : Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) (zs : Fin m → RecCoord n i c kExtra)
    (ξ : BoolFOFormula false L_static [] (kFix + (m + 2) * (i * c + kExtra)))
    {S : Finset (RecCoord n i c kExtra)}
    (hS : ∀ z, z ∈ S ↔ recCoordGuard y z ∧
      ξ.Realize (fun _ => false) auxS (emptyDynRel n) (bodyEnv x y (Fin.snoc zs z))) :
    activeGPRGuardSet bounded auxS x y zs ξ =
      if bounded then @topTwo _ (recCoordLinearOrder n i c kExtra) S else S := by
  classical
  have hraw : (Finset.univ.filter fun z =>
      recCoordGuard y z ∧
        ξ.Realize (fun _ => false) auxS (emptyDynRel n) (bodyEnv x y (Fin.snoc zs z))) = S := by
    ext z; simp [hS z]
  dsimp only [activeGPRGuardSet]
  rw [hraw]

/-- Satisfaction of a `GPRBodyFormula` given a table `tab : RecCoord n i c kExtra → Prop`. -/
noncomputable def GPRBodyFormula.Realize {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra n : ℕ}
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (auxD : BoolRelInterp (Fin n) (DynAux ars))
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
    (tab : RecCoord n i c kExtra → Prop) :
    ∀ {m : ℕ}, (Fin m → RecCoord n i c kExtra) →
      GPRBodyFormula L_static ars i bounded kFix c kExtra m → Prop
  | _, zs, .base φ => φ.Realize w auxS auxD (bodyEnv x y zs)
  | _, zs, .recCall idx => tab (zs idx)
  | _, zs, .and θ₁ θ₂ =>
    θ₁.Realize w auxS auxD x y tab zs ∧ θ₂.Realize w auxS auxD x y tab zs
  | _, zs, .or θ₁ θ₂ =>
    θ₁.Realize w auxS auxD x y tab zs ∨ θ₂.Realize w auxS auxD x y tab zs
  | _, zs, .guardedEx ξ body =>
    ∃ z ∈ activeGPRGuardSet bounded auxS x y zs ξ,
      body.Realize w auxS auxD x y tab (Fin.snoc zs z)
  | _, zs, .guardedAll ξ body =>
    ∀ z ∈ activeGPRGuardSet bounded auxS x y zs ξ,
      body.Realize w auxS auxD x y tab (Fin.snoc zs z)

section GPRBodyRealizeSimp

variable {L_static : ℕ → Type} {ars : List ℕ} {i : ℕ} {bounded : Bool} {kFix c kExtra n m : ℕ}
  (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
  (auxD : BoolRelInterp (Fin n) (DynAux ars))
  (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
  (tab : RecCoord n i c kExtra → Prop) (zs : Fin m → RecCoord n i c kExtra)

@[simp]
theorem GPRBodyFormula.realize_base
    (φ : BoolFOFormula true L_static ars (kFix + (m + 1) * (i * c + kExtra))) :
    (GPRBodyFormula.base (i := i) (bounded := bounded) (kFix := kFix) (c := c)
      (kExtra := kExtra) φ).Realize w auxS auxD x y tab zs ↔
      φ.Realize w auxS auxD (bodyEnv x y zs) := Iff.rfl

@[simp]
theorem GPRBodyFormula.realize_recCall (idx : Fin m) :
    (GPRBodyFormula.recCall (L_static := L_static) (ars := ars) (i := i) (bounded := bounded)
      (kFix := kFix) (c := c) (kExtra := kExtra) idx).Realize w auxS auxD x y tab zs ↔
      tab (zs idx) := Iff.rfl

@[simp]
theorem GPRBodyFormula.realize_and
    (θ₁ θ₂ : GPRBodyFormula L_static ars i bounded kFix c kExtra m) :
    (θ₁.and θ₂).Realize w auxS auxD x y tab zs ↔
      θ₁.Realize w auxS auxD x y tab zs ∧ θ₂.Realize w auxS auxD x y tab zs := Iff.rfl

@[simp]
theorem GPRBodyFormula.realize_or
    (θ₁ θ₂ : GPRBodyFormula L_static ars i bounded kFix c kExtra m) :
    (θ₁.or θ₂).Realize w auxS auxD x y tab zs ↔
      θ₁.Realize w auxS auxD x y tab zs ∨ θ₂.Realize w auxS auxD x y tab zs := Iff.rfl

@[simp]
theorem GPRBodyFormula.realize_guardedEx
    (ξ : BoolFOFormula false L_static [] (kFix + (m + 2) * (i * c + kExtra)))
    (body : GPRBodyFormula L_static ars i bounded kFix c kExtra (m + 1)) :
    (GPRBodyFormula.guardedEx ξ body).Realize w auxS auxD x y tab zs ↔
      ∃ z ∈ activeGPRGuardSet bounded auxS x y zs ξ,
        body.Realize w auxS auxD x y tab (Fin.snoc zs z) := Iff.rfl

@[simp]
theorem GPRBodyFormula.realize_guardedAll
    (ξ : BoolFOFormula false L_static [] (kFix + (m + 2) * (i * c + kExtra)))
    (body : GPRBodyFormula L_static ars i bounded kFix c kExtra (m + 1)) :
    (GPRBodyFormula.guardedAll ξ body).Realize w auxS auxD x y tab zs ↔
      ∀ z ∈ activeGPRGuardSet bounded auxS x y zs ξ,
        body.Realize w auxS auxD x y tab (Fin.snoc zs z) := Iff.rfl

end GPRBodyRealizeSimp

theorem GPRBodyFormula.realize_congr_table {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra n : ℕ}
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (auxD : BoolRelInterp (Fin n) (DynAux ars))
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
    {tab₁ tab₂ : RecCoord n i c kExtra → Prop}
    (htab : ∀ z, recCoordGuard y z → (tab₁ z ↔ tab₂ z)) :
    ∀ {m : ℕ} (zs : Fin m → RecCoord n i c kExtra),
      (∀ idx, recCoordGuard y (zs idx)) →
      ∀ (θ : GPRBodyFormula L_static ars i bounded kFix c kExtra m),
        θ.Realize w auxS auxD x y tab₁ zs ↔ θ.Realize w auxS auxD x y tab₂ zs
  | _, _, _, .base _ => Iff.rfl
  | _, zs, hzs, .recCall idx => htab (zs idx) (hzs idx)
  | _, zs, hzs, .and θ₁ θ₂ =>
    and_congr (GPRBodyFormula.realize_congr_table w auxS auxD x y htab zs hzs θ₁)
      (GPRBodyFormula.realize_congr_table w auxS auxD x y htab zs hzs θ₂)
  | _, zs, hzs, .or θ₁ θ₂ =>
    or_congr (GPRBodyFormula.realize_congr_table w auxS auxD x y htab zs hzs θ₁)
      (GPRBodyFormula.realize_congr_table w auxS auxD x y htab zs hzs θ₂)
  | _, zs, hzs, .guardedEx ξ body => by
    refine exists_congr fun z => and_congr_right fun hz => ?_
    refine GPRBodyFormula.realize_congr_table w auxS auxD x y htab (Fin.snoc zs z) ?_ body
    intro idx
    refine Fin.lastCases ?_ ?_ idx
    · simpa using activeGPRGuardSet_subset_guard bounded auxS x y zs ξ hz
    · intro idx'; simpa using hzs idx'
  | _, zs, hzs, .guardedAll ξ body => by
    refine forall_congr' fun z => imp_congr_right fun hz => ?_
    refine GPRBodyFormula.realize_congr_table w auxS auxD x y htab (Fin.snoc zs z) ?_ body
    intro idx
    refine Fin.lastCases ?_ ?_ idx
    · simpa using activeGPRGuardSet_subset_guard bounded auxS x y zs ξ hz
    · intro idx'; simpa using hzs idx'

/-- Well-founded evaluation of a guarded predicative recursion body `θ` at `(x, y)`. -/
noncomputable def gprRecVal {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra n : ℕ}
    (body : GPRBodyFormula L_static ars i bounded kFix c kExtra 0)
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (auxD : BoolRelInterp (Fin n) (DynAux ars))
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) : Prop :=
  WellFounded.fix (recCoordGuard_wf n i c kExtra)
    (fun y rec =>
      body.Realize w auxS auxD x y
        (fun z => ∃ h : recCoordGuard y z, rec z h) Fin.elim0)
    y

theorem gprRecVal_eq {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra n : ℕ}
    (body : GPRBodyFormula L_static ars i bounded kFix c kExtra 0)
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (auxD : BoolRelInterp (Fin n) (DynAux ars))
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) :
    gprRecVal body w auxS auxD x y ↔
      body.Realize w auxS auxD x y (gprRecVal body w auxS auxD x) Fin.elim0 := by
  unfold gprRecVal
  rw [WellFounded.fix_eq]
  refine GPRBodyFormula.realize_congr_table w auxS auxD x y ?_ Fin.elim0
    (fun idx => idx.elim0) body
  intro z hz
  exact ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨hz, hr⟩⟩

/-- Flattened `(kFix + (i * c + kExtra))`-ary relation defined by a `GPR` recursion body. -/
noncomputable def gprRecPred {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra n : ℕ}
    (body : GPRBodyFormula L_static ars i bounded kFix c kExtra 0)
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (auxD : BoolRelInterp (Fin n) (DynAux ars)) :
    (Fin (kFix + (i * c + kExtra)) → Fin n) → Prop :=
  fun args =>
    gprRecVal body w auxS auxD
      (fun j => args (Fin.castAdd (i * c + kExtra) j))
      (tupleToRecCoord fun j => args (Fin.natAdd kFix j))

theorem gprRecPred_apply {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra n : ℕ}
    (body : GPRBodyFormula L_static ars i bounded kFix c kExtra 0)
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (auxD : BoolRelInterp (Fin n) (DynAux ars))
    (args : Fin (kFix + (i * c + kExtra)) → Fin n) :
    gprRecPred body w auxS auxD args ↔
      gprRecVal body w auxS auxD
        (fun j => args (Fin.castAdd (i * c + kExtra) j))
        (tupleToRecCoord fun j => args (Fin.natAdd kFix j)) := Iff.rfl

/-- `FO[Arb] + GPR^i` (`bounded = false`) and `FO[Arb] + GPR^i_bound` (`bounded = true`)
formulae (`Definition B.2`, `arxiv_ringcircs.tex:2438-2458`). -/
inductive GPRFormula (L_static : ℕ → Type) (i : ℕ) (bounded : Bool) : List ℕ → ℕ → Type
  | fo {ars : List ℕ} {v : ℕ} (φ : BoolFOFormula true L_static ars v) :
      GPRFormula L_static i bounded ars v
  | recBind {ars : List ℕ} {v : ℕ} (kFix c kExtra : ℕ)
      (body : GPRBodyFormula L_static ars i bounded kFix c kExtra 0)
      (rest : GPRFormula L_static i bounded ((kFix + (i * c + kExtra)) :: ars) v) :
      GPRFormula L_static i bounded ars v

/-- Closed `GPR` sentence (`ars = []`, `v = 0`). -/
abbrev GPRSentence (L_static : ℕ → Type) (i : ℕ) (bounded : Bool) : Type :=
  GPRFormula L_static i bounded [] 0

/-- Satisfaction of a `GPRFormula` on a Boolean word `w : Fin n → Bool`. -/
noncomputable def GPRFormula.Realize {L_static : ℕ → Type} {i : ℕ} {bounded : Bool} {n : ℕ}
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static) :
    ∀ {ars : List ℕ} {v : ℕ},
      BoolRelInterp (Fin n) (DynAux ars) → (Fin v → Fin n) →
      GPRFormula L_static i bounded ars v → Prop
  | _, _, auxD, env, .fo φ => φ.Realize w auxS auxD env
  | _, _, auxD, env, .recBind _ _ _ body rest =>
    rest.Realize w auxS (consDynRel (gprRecPred body w auxS auxD) auxD) env

@[simp]
theorem GPRFormula.realize_fo {L_static : ℕ → Type} {i : ℕ} {bounded : Bool} {n : ℕ}
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
    {ars : List ℕ} {v : ℕ} (auxD : BoolRelInterp (Fin n) (DynAux ars)) (env : Fin v → Fin n)
    (φ : BoolFOFormula true L_static ars v) :
    (GPRFormula.fo (i := i) (bounded := bounded) φ).Realize w auxS auxD env ↔
      φ.Realize w auxS auxD env := Iff.rfl

@[simp]
theorem GPRFormula.realize_recBind {L_static : ℕ → Type} {i : ℕ} {bounded : Bool} {n : ℕ}
    (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_static)
    {ars : List ℕ} {v : ℕ} (auxD : BoolRelInterp (Fin n) (DynAux ars)) (env : Fin v → Fin n)
    (kFix c kExtra : ℕ)
    (body : GPRBodyFormula L_static ars i bounded kFix c kExtra 0)
    (rest : GPRFormula L_static i bounded ((kFix + (i * c + kExtra)) :: ars) v) :
    (GPRFormula.recBind kFix c kExtra body rest).Realize w auxS auxD env ↔
      rest.Realize w auxS (consDynRel (gprRecPred body w auxS auxD) auxD) env := Iff.rfl

/-- Language class `FO[Arb] + GPR^i` (`bounded = false`) and `FO[Arb] + GPR^i_bound`
(`bounded = true`) (`Corollary 4.19`, `Definition B.2`). -/
def GPRClass (i : ℕ) (bounded : Bool) : Set (Language Bool) :=
  { S : Language Bool |
    ∃ (L_static : ℕ → Type) (_ : ∀ k, Fintype (L_static k))
      (K : ℕ) (_ : ∀ k ≥ K, IsEmpty (L_static k))
      (φ : GPRSentence L_static i bounded),
      ∀ n : ℕ, ∃ auxS : BoolRelInterp (Fin n) L_static,
        ∀ w : Fin n → Bool,
          List.ofFn w ∈ S ↔ φ.Realize w auxS (emptyDynRel n) Fin.elim0 }

theorem mem_gprClass_iff {i : ℕ} {bounded : Bool} {S : Language Bool} :
    S ∈ GPRClass i bounded ↔
      ∃ (L_static : ℕ → Type) (_ : ∀ k, Fintype (L_static k))
        (K : ℕ) (_ : ∀ k ≥ K, IsEmpty (L_static k))
        (φ : GPRSentence L_static i bounded),
        ∀ n : ℕ, ∃ auxS : BoolRelInterp (Fin n) L_static,
          ∀ w : Fin n → Bool,
            List.ofFn w ∈ S ↔ φ.Realize w auxS (emptyDynRel n) Fin.elim0 := Iff.rfl

end

end Papers.arxiv_2302_13764
