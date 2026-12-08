module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Depth Frege Systems with Modular Counting Connectives $F_\ell(\mathrm{MOD}_p)$

This module formalizes the propositional proof systems $F(\mathrm{MOD}_p)$ and their
bounded-depth fragments $F_\ell(\mathrm{MOD}_p)$ over arbitrary propositional variable carriers,
together with the depth-$2$ encoding of multivariate polynomial equations over
$\mathbb{Z}/p\mathbb{Z}$ and the propositional and polynomial formulations of the pigeonhole
principle ($\mathrm{PHP}_n$, $\neg\mathrm{PHP}_n$, and $\neg\mathcal{PHP}_n$).

## Main declarations

- `ProofComplexity.ModPFormula`: DeMorgan formulas augmented with unbounded-arity
  $\mathrm{MOD}_{p,i}$ connectives, with derived connectives `ModPFormula.imp`, `ModPFormula.iff`,
  `ModPFormula.bigOr`, and `ModPFormula.bigAnd`.
- `ProofComplexity.ModPFormula.depth`, `ProofComplexity.ModPFormula.orSubdepth`,
  `ProofComplexity.ModPFormula.andSubdepth`, `ProofComplexity.ModPFormula.size`,
  `ProofComplexity.ModPFormula.eval`: exact alternating connective depth, formula size, and Boolean
  truth evaluation.
- `ProofComplexity.DeMorganSchema`, `ProofComplexity.FregeRule`, `ProofComplexity.FregeCalculus`,
  `ProofComplexity.IsModPAxiom`, `ProofComplexity.depth_mod_iff_axiom`,
  `ProofComplexity.six_le_depth_mod_iff_axiom`, `ProofComplexity.ModPFregeProof`: schematic
  DeMorgan Frege rules, $\mathrm{MOD}_p$-axioms (strictly the three canonical forms and exact
  depth $\ge 6$ of the inductive biconditional), bounded-depth $F_\ell(\mathrm{MOD}_p)$ proofs and
  refutations, and semantic soundness (`ModPFregeProof.sound`,
  `ModPFregeProof.IsRefutation.unsatisfiable`).
- `ProofComplexity.demorganFrege`, `ProofComplexity.polyToModPFormula`,
  `ProofComplexity.depth_polyToModPFormula_le`, `ProofComplexity.eval_polyToModPFormula_iff`:
  a concrete sound DeMorgan Frege calculus and canonical depth-$\le 2$ translation of
  `MvPolynomial σ (ZMod p)` equations.
- `ProofComplexity.phpFormula`, `ProofComplexity.negPHPFormula`,
  `ProofComplexity.depth_phpFormula_le`, `ProofComplexity.depth_negPHPFormula_le`,
  `ProofComplexity.eval_negPHPFormula`, `ProofComplexity.eval_phpFormula`: depth-$\le 3$
  propositional pigeonhole formulas and their Boolean evaluation tautology.
-/

@[expose] public section

namespace ProofComplexity

section Syntax

/-- Propositional formulas in the DeMorgan language augmented with unbounded-arity modular
counting connectives $\mathrm{MOD}_{p,i}$ over propositional variables `σ`. -/
inductive ModPFormula (p : ℕ) (σ : Type*) : Type _ where
  /-- Boolean constant (`false` for $0$, `true` for $1$). -/
  | const (b : Bool) : ModPFormula p σ
  /-- Propositional variable $x \in \sigma$. -/
  | var (x : σ) : ModPFormula p σ
  /-- Negation $\neg \varphi$. -/
  | neg (φ : ModPFormula p σ) : ModPFormula p σ
  /-- Binary disjunction $\varphi \vee \psi$. -/
  | or (φ ψ : ModPFormula p σ) : ModPFormula p σ
  /-- Binary conjunction $\varphi \wedge \psi$. -/
  | and (φ ψ : ModPFormula p σ) : ModPFormula p σ
  /-- Unbounded-arity modular counting connective $\mathrm{MOD}_{p,i}(\Gamma)$. -/
  | mod (i : ZMod p) (args : List (ModPFormula p σ)) : ModPFormula p σ

namespace ModPFormula

variable {p : ℕ} {σ : Type*}

/-- Material implication $\varphi \to \psi \coloneqq \neg \varphi \vee \psi$. -/
def imp (φ ψ : ModPFormula p σ) : ModPFormula p σ := φ.neg.or ψ

/-- Definitional expansion of `ModPFormula.imp`. -/
lemma imp_def (φ ψ : ModPFormula p σ) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Biconditional $\varphi \equiv \psi \coloneqq (\varphi \to \psi) \wedge (\psi \to \varphi)$. -/
def iff (φ ψ : ModPFormula p σ) : ModPFormula p σ := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `ModPFormula.iff`. -/
lemma iff_def (φ ψ : ModPFormula p σ) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Right-associated finite disjunction over a list of formulas. -/
def bigOr : List (ModPFormula p σ) → ModPFormula p σ
  | [] => const false
  | [φ] => φ
  | φ :: ψ :: l => φ.or (bigOr (ψ :: l))

/-- Right-associated finite conjunction over a list of formulas. -/
def bigAnd : List (ModPFormula p σ) → ModPFormula p σ
  | [] => const true
  | [φ] => φ
  | φ :: ψ :: l => φ.and (bigAnd (ψ :: l))

@[simp] lemma bigOr_nil : (bigOr ([] : List (ModPFormula p σ))) = const false := rfl

@[simp] lemma bigOr_singleton (φ : ModPFormula p σ) : bigOr [φ] = φ := rfl

@[simp] lemma bigOr_cons_cons (φ ψ : ModPFormula p σ) (l : List (ModPFormula p σ)) :
    bigOr (φ :: ψ :: l) = φ.or (bigOr (ψ :: l)) := rfl

@[simp] lemma bigAnd_nil : (bigAnd ([] : List (ModPFormula p σ))) = const true := rfl

@[simp] lemma bigAnd_singleton (φ : ModPFormula p σ) : bigAnd [φ] = φ := rfl

@[simp] lemma bigAnd_cons_cons (φ ψ : ModPFormula p σ) (l : List (ModPFormula p σ)) :
    bigAnd (φ :: ψ :: l) = φ.and (bigAnd (ψ :: l)) := rfl

mutual

/-- Syntactic size (total number of connective, constant, and variable occurrences) of a formula. -/
def size : ModPFormula p σ → ℕ
  | const _ => 1 | var _ => 1 | neg φ => size φ + 1
  | or a b => size a + size b + 1 | and a b => size a + size b + 1
  | mod _ l => sizeList l + 1

/-- Sum of syntactic sizes across a list of argument formulas. -/
def sizeList : List (ModPFormula p σ) → ℕ
  | [] => 0 | φ :: l => size φ + sizeList l

end

@[simp] lemma size_const (b : Bool) : (const b : ModPFormula p σ).size = 1 := rfl

@[simp] lemma size_var (x : σ) : (var x : ModPFormula p σ).size = 1 := rfl

@[simp] lemma size_neg (φ : ModPFormula p σ) : φ.neg.size = φ.size + 1 := rfl

@[simp] lemma size_or (a b : ModPFormula p σ) : (a.or b).size = a.size + b.size + 1 := rfl

@[simp] lemma size_and (a b : ModPFormula p σ) : (a.and b).size = a.size + b.size + 1 := rfl

@[simp] lemma size_mod (i : ZMod p) (l : List (ModPFormula p σ)) :
    (mod i l).size = sizeList l + 1 := rfl

@[simp] lemma sizeList_nil : sizeList ([] : List (ModPFormula p σ)) = 0 := rfl

@[simp] lemma sizeList_cons (φ : ModPFormula p σ) (l : List (ModPFormula p σ)) :
    sizeList (φ :: l) = φ.size + sizeList l := rfl

/-- `sizeList l` equals `(l.map size).sum`. -/
lemma sizeList_eq_sum_map (l : List (ModPFormula p σ)) :
    sizeList l = (l.map size).sum := by induction l <;> simp [*]

/-- Size of a `mod` formula expressed via `List.map` and `List.sum`. -/
lemma size_mod_eq (i : ZMod p) (l : List (ModPFormula p σ)) :
    (mod i l).size = (l.map size).sum + 1 := by rw [size_mod, sizeList_eq_sum_map]

/-- Every formula has strictly positive size. -/
lemma size_pos (φ : ModPFormula p σ) : 0 < φ.size := by cases φ <;> simp

/-- Every element of a formula list has size bounded by `sizeList l`. -/
lemma mem_size_le_sizeList {φ : ModPFormula p σ} {l : List (ModPFormula p σ)} (h : φ ∈ l) :
    φ.size ≤ sizeList l := by
  induction l with
  | nil => simp at h
  | cons ψ l ih =>
    exact (List.mem_cons.mp h).elim (by rintro rfl; simp) fun hm ↦ le_trans (ih hm) (by simp)

/-- Combined alternating depth triple `(depth φ, orSubdepth φ, andSubdepth φ)`. -/
def depthBundle : ModPFormula p σ → ℕ × ℕ × ℕ
  | const _ => (0, 0, 0) | var _ => (0, 0, 0)
  | neg φ => let d := (depthBundle φ).1 + 1; (d, d, d)
  | or a b => let sub := max (depthBundle a).2.1 (depthBundle b).2.1; (sub + 1, sub, sub + 1)
  | and a b => let sub := max (depthBundle a).2.2 (depthBundle b).2.2; (sub + 1, sub + 1, sub)
  | mod _ l => let d := depthBundleList l + 1; (d, d, d)
where
  /-- Maximum first-component depth over a list of formulas. -/
  depthBundleList : List (ModPFormula p σ) → ℕ
    | [] => 0 | φ :: l => max (depthBundle φ).1 (depthBundleList l)

/-- Exact alternating connective depth of a `ModPFormula`: constants and variables have depth $0$,
negation and $\mathrm{MOD}_{p,i}$ increment depth by $1$, and consecutive $\vee$ (resp. $\wedge$)
blocks collapse into a single layer. -/
def depth (φ : ModPFormula p σ) : ℕ := (depthBundle φ).1

/-- Auxiliary alternating subdepth inside a block of consecutive disjunctions. -/
def orSubdepth (φ : ModPFormula p σ) : ℕ := (depthBundle φ).2.1

/-- Auxiliary alternating subdepth inside a block of consecutive conjunctions. -/
def andSubdepth (φ : ModPFormula p σ) : ℕ := (depthBundle φ).2.2

/-- Maximum alternating depth across a list of argument formulas. -/
def depthList (l : List (ModPFormula p σ)) : ℕ := depthBundle.depthBundleList l

@[simp] lemma depth_const (b : Bool) : (const b : ModPFormula p σ).depth = 0 := rfl

@[simp] lemma depth_var (x : σ) : (var x : ModPFormula p σ).depth = 0 := rfl

@[simp] lemma depth_neg (φ : ModPFormula p σ) : φ.neg.depth = φ.depth + 1 := rfl

@[simp] lemma depth_or (a b : ModPFormula p σ) :
    (a.or b).depth = max a.orSubdepth b.orSubdepth + 1 := rfl

@[simp] lemma depth_and (a b : ModPFormula p σ) :
    (a.and b).depth = max a.andSubdepth b.andSubdepth + 1 := rfl

@[simp] lemma depth_mod (i : ZMod p) (l : List (ModPFormula p σ)) :
    (mod i l).depth = depthList l + 1 := rfl

@[simp] lemma orSubdepth_const (b : Bool) : (const b : ModPFormula p σ).orSubdepth = 0 := rfl

@[simp] lemma orSubdepth_var (x : σ) : (var x : ModPFormula p σ).orSubdepth = 0 := rfl

@[simp] lemma orSubdepth_neg (φ : ModPFormula p σ) : φ.neg.orSubdepth = φ.depth + 1 := rfl

@[simp] lemma orSubdepth_or (a b : ModPFormula p σ) :
    (a.or b).orSubdepth = max a.orSubdepth b.orSubdepth := rfl

@[simp] lemma orSubdepth_and (a b : ModPFormula p σ) : (a.and b).orSubdepth = (a.and b).depth := rfl

@[simp] lemma orSubdepth_mod (i : ZMod p) (l : List (ModPFormula p σ)) :
    (mod i l).orSubdepth = (mod i l).depth := rfl

@[simp] lemma andSubdepth_const (b : Bool) : (const b : ModPFormula p σ).andSubdepth = 0 := rfl

@[simp] lemma andSubdepth_var (x : σ) : (var x : ModPFormula p σ).andSubdepth = 0 := rfl

@[simp] lemma andSubdepth_neg (φ : ModPFormula p σ) : φ.neg.andSubdepth = φ.depth + 1 := rfl

@[simp] lemma andSubdepth_or (a b : ModPFormula p σ) : (a.or b).andSubdepth = (a.or b).depth := rfl

@[simp] lemma andSubdepth_and (a b : ModPFormula p σ) :
    (a.and b).andSubdepth = max a.andSubdepth b.andSubdepth := rfl

@[simp] lemma andSubdepth_mod (i : ZMod p) (l : List (ModPFormula p σ)) :
    (mod i l).andSubdepth = (mod i l).depth := rfl

@[simp] lemma depthList_nil : depthList ([] : List (ModPFormula p σ)) = 0 := rfl

@[simp] lemma depthList_cons (φ : ModPFormula p σ) (l : List (ModPFormula p σ)) :
    depthList (φ :: l) = max φ.depth (depthList l) := rfl

/-- `depthList` agrees with right-folding `max ∘ depth` from `0`. -/
lemma depthList_eq_foldr (l : List (ModPFormula p σ)) :
    depthList l = l.foldr (fun φ m ↦ max φ.depth m) 0 := by
  induction l <;> simp [*]

/-- Exact alternating depth of a $\mathrm{MOD}_{p,i}$ formula via `List.foldr`. -/
lemma depth_mod_eq (i : ZMod p) (l : List (ModPFormula p σ)) :
    (mod i l).depth = l.foldr (fun φ m ↦ max φ.depth m) 0 + 1 := by
  rw [depth_mod, depthList_eq_foldr]

/-- `depthList l ≤ d` iff every formula in `l` has depth `≤ d`. -/
lemma depthList_le_iff {l : List (ModPFormula p σ)} {d : ℕ} :
    depthList l ≤ d ↔ ∀ φ ∈ l, φ.depth ≤ d := by
  induction l <;> simp [*]

/-- `depthList (l₁ ++ l₂)` is the maximum of the two `depthList` values. -/
lemma depthList_append (l₁ l₂ : List (ModPFormula p σ)) :
    depthList (l₁ ++ l₂) = max (depthList l₁) (depthList l₂) := by
  induction l₁ <;> simp [*, max_assoc]

/-- The disjunction subdepth never exceeds the formula's own depth. -/
lemma orSubdepth_le_depth (φ : ModPFormula p σ) : φ.orSubdepth ≤ φ.depth := by cases φ <;> simp

/-- The conjunction subdepth never exceeds the formula's own depth. -/
lemma andSubdepth_le_depth (φ : ModPFormula p σ) : φ.andSubdepth ≤ φ.depth := by cases φ <;> simp

/-- Upper bound on `orSubdepth (bigOr l)`. -/
lemma orSubdepth_bigOr_le {l : List (ModPFormula p σ)} {d : ℕ}
    (h : ∀ φ ∈ l, φ.orSubdepth ≤ d) : (bigOr l).orSubdepth ≤ d := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    cases l with
    | nil => exact h φ (by simp)
    | cons ψ l' => exact max_le (h φ (by simp)) (ih fun χ hχ ↦ h χ (by simp [hχ]))

/-- Upper bound on `andSubdepth (bigAnd l)`. -/
lemma andSubdepth_bigAnd_le {l : List (ModPFormula p σ)} {d : ℕ}
    (h : ∀ φ ∈ l, φ.andSubdepth ≤ d) : (bigAnd l).andSubdepth ≤ d := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    cases l with
    | nil => exact h φ (by simp)
    | cons ψ l' => exact max_le (h φ (by simp)) (ih fun χ hχ ↦ h χ (by simp [hχ]))

/-- Upper bound on the depth of a finite disjunction `bigOr l`. -/
lemma depth_bigOr_le {l : List (ModPFormula p σ)} {d : ℕ}
    (h : ∀ φ ∈ l, φ.depth ≤ d) : (bigOr l).depth ≤ d + 1 := by
  cases l with
  | nil => simp
  | cons φ l =>
    cases l with
    | nil => exact le_trans (h φ (by simp)) (Nat.le_succ d)
    | cons ψ l' =>
      exact Nat.succ_le_succ <| max_le (le_trans (orSubdepth_le_depth φ) (h φ (by simp)))
        (orSubdepth_bigOr_le fun χ hχ ↦ le_trans (orSubdepth_le_depth χ) (h χ (by simp [hχ])))

/-- Upper bound on the depth of a finite conjunction `bigAnd l`. -/
lemma depth_bigAnd_le {l : List (ModPFormula p σ)} {d : ℕ}
    (h : ∀ φ ∈ l, φ.depth ≤ d) : (bigAnd l).depth ≤ d + 1 := by
  cases l with
  | nil => simp
  | cons φ l =>
    cases l with
    | nil => exact le_trans (h φ (by simp)) (Nat.le_succ d)
    | cons ψ l' =>
      exact Nat.succ_le_succ <| max_le (le_trans (andSubdepth_le_depth φ) (h φ (by simp)))
        (andSubdepth_bigAnd_le fun χ hχ ↦ le_trans (andSubdepth_le_depth χ) (h χ (by simp [hχ])))

mutual

/-- Boolean truth evaluation of a `ModPFormula` under an assignment `a : σ → Bool`. -/
def eval (a : σ → Bool) : ModPFormula p σ → Bool
  | const b => b
  | var x => a x
  | neg φ => !(eval a φ)
  | or φ ψ => eval a φ || eval a ψ
  | and φ ψ => eval a φ && eval a ψ
  | mod i l => decide (((evalCount a l : ℕ) : ZMod p) = i)

/-- Count of argument formulas in `l` evaluating to `true` under `a`. -/
def evalCount (a : σ → Bool) : List (ModPFormula p σ) → ℕ
  | [] => 0
  | φ :: l => (if eval a φ then 1 else 0) + evalCount a l

end

@[simp] lemma eval_const (a : σ → Bool) (b : Bool) : (const b : ModPFormula p σ).eval a = b := rfl

@[simp] lemma eval_var (a : σ → Bool) (x : σ) : (var x : ModPFormula p σ).eval a = a x := rfl

@[simp] lemma eval_neg (a : σ → Bool) (φ : ModPFormula p σ) : φ.neg.eval a = !(φ.eval a) := rfl

@[simp] lemma eval_or (a : σ → Bool) (φ ψ : ModPFormula p σ) :
    (φ.or ψ).eval a = (φ.eval a || ψ.eval a) := rfl

@[simp] lemma eval_and (a : σ → Bool) (φ ψ : ModPFormula p σ) :
    (φ.and ψ).eval a = (φ.eval a && ψ.eval a) := rfl

@[simp] lemma evalCount_nil (a : σ → Bool) : evalCount a ([] : List (ModPFormula p σ)) = 0 := rfl

@[simp] lemma evalCount_cons (a : σ → Bool) (φ : ModPFormula p σ) (l : List (ModPFormula p σ)) :
    evalCount a (φ :: l) = (if φ.eval a then 1 else 0) + evalCount a l := rfl

/-- `evalCount a l` agrees with `l.countP (fun φ ↦ φ.eval a)`. -/
lemma evalCount_eq_countP (a : σ → Bool) (l : List (ModPFormula p σ)) :
    evalCount a l = l.countP (fun φ ↦ φ.eval a) := by
  induction l with
  | nil => rfl
  | cons φ l ih => rw [evalCount_cons, List.countP_cons, ih, add_comm]

@[simp] lemma eval_mod (a : σ → Bool) (i : ZMod p) (l : List (ModPFormula p σ)) :
    (mod i l).eval a = decide (((l.countP (fun φ ↦ φ.eval a) : ℕ) : ZMod p) = i) := by
  change decide (((evalCount a l : ℕ) : ZMod p) = i) = _; rw [evalCount_eq_countP]

@[simp] lemma eval_imp (a : σ → Bool) (φ ψ : ModPFormula p σ) :
    (φ.imp ψ).eval a = (!(φ.eval a) || ψ.eval a) := rfl

@[simp] lemma eval_iff (a : σ → Bool) (φ ψ : ModPFormula p σ) :
    (φ.iff ψ).eval a = (φ.eval a == ψ.eval a) := by
  rw [iff_def, eval_and, eval_imp, eval_imp]; cases φ.eval a <;> cases ψ.eval a <;> rfl

/-- Evaluation of a finite disjunction `bigOr l`. -/
@[simp] lemma eval_bigOr (a : σ → Bool) (l : List (ModPFormula p σ)) :
    (bigOr l).eval a = l.any (fun φ ↦ φ.eval a) := by
  induction l with
  | nil => rfl
  | cons φ l ih => cases l <;> simp [ih]

/-- Evaluation of a finite conjunction `bigAnd l`. -/
@[simp] lemma eval_bigAnd (a : σ → Bool) (l : List (ModPFormula p σ)) :
    (bigAnd l).eval a = l.all (fun φ ↦ φ.eval a) := by
  induction l with
  | nil => rfl
  | cons φ l ih => cases l <;> simp [ih]

end ModPFormula

end Syntax

section FregeCalculus

/-- Schematic DeMorgan propositional formula over metavariables indexed by `ℕ`, used to state
finite schematic Frege rules. -/
inductive DeMorganSchema : Type where
  /-- Boolean constant schema. -/
  | const (b : Bool) : DeMorganSchema
  /-- Metavariable schema $A_n$. -/
  | var (n : ℕ) : DeMorganSchema
  /-- Negation schema. -/
  | neg (s : DeMorganSchema) : DeMorganSchema
  /-- Disjunction schema. -/
  | or (s₁ s₂ : DeMorganSchema) : DeMorganSchema
  /-- Conjunction schema. -/
  | and (s₁ s₂ : DeMorganSchema) : DeMorganSchema
  deriving DecidableEq

namespace DeMorganSchema

/-- Derived implication schema $s_1 \to s_2 \coloneqq \neg s_1 \vee s_2$. -/
def imp (s₁ s₂ : DeMorganSchema) : DeMorganSchema := s₁.neg.or s₂

/-- Derived biconditional schema $s_1 \equiv s_2$. -/
def iff (s₁ s₂ : DeMorganSchema) : DeMorganSchema := (s₁.imp s₂).and (s₂.imp s₁)

/-- Boolean truth evaluation of a `DeMorganSchema` under a metavariable valuation `v : ℕ → Bool`. -/
def eval (v : ℕ → Bool) : DeMorganSchema → Bool
  | const b => b
  | var n => v n
  | neg s => !(eval v s)
  | or s₁ s₂ => eval v s₁ || eval v s₂
  | and s₁ s₂ => eval v s₁ && eval v s₂

/-- Schematic instantiation of a `DeMorganSchema` into `ModPFormula p σ` via `ρ`. -/
def inst {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) : DeMorganSchema → ModPFormula p σ
  | const b => .const b
  | var n => ρ n
  | neg s => (inst ρ s).neg
  | or s₁ s₂ => (inst ρ s₁).or (inst ρ s₂)
  | and s₁ s₂ => (inst ρ s₁).and (inst ρ s₂)

@[simp] lemma eval_const (v : ℕ → Bool) (b : Bool) : (const b).eval v = b := rfl

@[simp] lemma eval_var (v : ℕ → Bool) (n : ℕ) : (var n).eval v = v n := rfl

@[simp] lemma eval_neg (v : ℕ → Bool) (s : DeMorganSchema) : s.neg.eval v = !(s.eval v) := rfl

@[simp] lemma eval_or (v : ℕ → Bool) (s₁ s₂ : DeMorganSchema) :
    (s₁.or s₂).eval v = (s₁.eval v || s₂.eval v) := rfl

@[simp] lemma eval_and (v : ℕ → Bool) (s₁ s₂ : DeMorganSchema) :
    (s₁.and s₂).eval v = (s₁.eval v && s₂.eval v) := rfl

@[simp] lemma inst_const {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (b : Bool) :
    (const b).inst ρ = .const b := rfl

@[simp] lemma inst_var {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (n : ℕ) :
    (var n).inst ρ = ρ n := rfl

@[simp] lemma inst_neg {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (s : DeMorganSchema) :
    s.neg.inst ρ = (s.inst ρ).neg := rfl

@[simp] lemma inst_or {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (s₁ s₂ : DeMorganSchema) :
    (s₁.or s₂).inst ρ = (s₁.inst ρ).or (s₂.inst ρ) := rfl

@[simp] lemma inst_and {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (s₁ s₂ : DeMorganSchema) :
    (s₁.and s₂).inst ρ = (s₁.inst ρ).and (s₂.inst ρ) := rfl

@[simp] lemma inst_imp {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (s₁ s₂ : DeMorganSchema) :
    (s₁.imp s₂).inst ρ = (s₁.inst ρ).imp (s₂.inst ρ) := rfl

@[simp] lemma inst_iff {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (s₁ s₂ : DeMorganSchema) :
    (s₁.iff s₂).inst ρ = (s₁.inst ρ).iff (s₂.inst ρ) := rfl

/-- Evaluating an instantiated `DeMorganSchema` equals evaluating the schema on the induced
metavariable valuation. -/
@[simp] lemma eval_inst {p : ℕ} {σ : Type*} (s : DeMorganSchema)
    (ρ : ℕ → ModPFormula p σ) (a : σ → Bool) :
    (s.inst ρ).eval a = s.eval (fun n ↦ (ρ n).eval a) := by
  induction s <;> simp [*]

end DeMorganSchema

/-- A single sound schematic inference rule (or axiom scheme when `premises = []`) in the DeMorgan
language. -/
structure FregeRule where
  /-- Schematic premise formulas of the rule. -/
  premises : List DeMorganSchema
  /-- Schematic conclusion formula of the rule. -/
  conclusion : DeMorganSchema
  /-- Semantic soundness: every valuation satisfying all premises satisfies the conclusion. -/
  sound : ∀ v : ℕ → Bool, (∀ s ∈ premises, s.eval v = true) → conclusion.eval v = true

/-- A Frege proof calculus specified by a finite list of sound schematic DeMorgan rules. -/
structure FregeCalculus where
  /-- Finite list of sound schematic rules. -/
  rules : List FregeRule

/-- The $\mathrm{MOD}_p$-axiom schemes of $F(\mathrm{MOD}_p)$:
1. $\mathrm{MOD}_{p,0}(\emptyset)$,
2. $\neg \mathrm{MOD}_{p,i}(\emptyset)$ for $i \neq 0$,
3. $\mathrm{MOD}_{p,i}(\Gamma, \psi) \equiv ((\mathrm{MOD}_{p,i}(\Gamma) \wedge \neg \psi)
   \vee (\mathrm{MOD}_{p,i-1}(\Gamma) \wedge \psi))$. -/
def IsModPAxiom (p : ℕ) {σ : Type*} (φ : ModPFormula p σ) : Prop :=
  φ = ModPFormula.mod 0 [] ∨
  (∃ i : ZMod p, i ≠ 0 ∧ φ = (ModPFormula.mod i []).neg) ∨
  (∃ (i : ZMod p) (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ),
    φ = (ModPFormula.mod i (Γ ++ [ψ])).iff
      (((ModPFormula.mod i Γ).and ψ.neg).or ((ModPFormula.mod (i - 1) Γ).and ψ)))

/-- Every $\mathrm{MOD}_p$-axiom evaluates to `true` under any Boolean assignment. -/
theorem IsModPAxiom.eval_eq_true {p : ℕ} {σ : Type*} {φ : ModPFormula p σ}
    (h : IsModPAxiom p φ) (a : σ → Bool) : φ.eval a = true := by
  rcases h with rfl | ⟨i, hi, rfl⟩ | ⟨i, Γ, ψ, rfl⟩
  · simp
  · simp [hi.symm]
  · have hstep : (((Γ ++ [ψ]).countP (fun χ ↦ χ.eval a) : ℕ) : ZMod p) =
        ((Γ.countP (fun χ ↦ χ.eval a) : ℕ) : ZMod p) + (if ψ.eval a then 1 else 0) := by
      simp only [List.countP_append, List.countP_cons, List.countP_nil, Nat.cast_add]
      cases ψ.eval a <;> simp
    have hiff : (((Γ.countP (fun χ ↦ χ.eval a) : ℕ) : ZMod p) + 1 = i) ↔
        (((Γ.countP (fun χ ↦ χ.eval a) : ℕ) : ZMod p) = i - 1) := by
      constructor <;> intro h
      · exact eq_sub_of_add_eq h
      · rw [h, sub_add_cancel]
    have hb : (ModPFormula.mod i (Γ ++ [ψ])).eval a =
        if ψ.eval a then (ModPFormula.mod (i - 1) Γ).eval a else (ModPFormula.mod i Γ).eval a := by
      simp only [ModPFormula.eval_mod, hstep]
      cases hψ : ψ.eval a
      · simp
      · simp only [↓reduceIte]
        by_cases hc : ((Γ.countP (fun φ ↦ φ.eval a) : ℕ) : ZMod p) = i - 1
        · rw [decide_eq_true (hiff.mpr hc), decide_eq_true hc]
        · have hc' : ¬ (((Γ.countP (fun φ ↦ φ.eval a) : ℕ) : ZMod p) + 1 = i) :=
            fun h ↦ hc (hiff.mp h)
          rw [decide_eq_false hc', decide_eq_false hc]
    simp only [ModPFormula.eval_iff, ModPFormula.eval_or, ModPFormula.eval_and,
      ModPFormula.eval_neg, hb]
    cases ψ.eval a <;> cases (ModPFormula.mod i Γ).eval a <;>
      cases (ModPFormula.mod (i - 1) Γ).eval a <;> rfl

/-- Exact alternating depth of the inductive biconditional $\mathrm{MOD}_p$-axiom schema:
$\mathrm{dp}(\mathrm{MOD}_{p,i}(\Gamma, \psi) \equiv \dots) =
\max(\mathrm{depthList}(\Gamma), \mathrm{dp}(\psi)) + 6$. -/
theorem depth_mod_iff_axiom {p : ℕ} {σ : Type*} (i : ZMod p)
    (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ) :
    ((ModPFormula.mod i (Γ ++ [ψ])).iff
      (((ModPFormula.mod i Γ).and ψ.neg).or ((ModPFormula.mod (i - 1) Γ).and ψ))).depth =
      max (ModPFormula.depthList Γ) ψ.depth + 6 := by
  have hψ := ModPFormula.andSubdepth_le_depth ψ
  simp only [ModPFormula.iff_def, ModPFormula.imp_def, ModPFormula.depth_and,
    ModPFormula.andSubdepth_or, ModPFormula.depth_or, ModPFormula.orSubdepth_neg,
    ModPFormula.orSubdepth_or, ModPFormula.orSubdepth_and, ModPFormula.orSubdepth_mod,
    ModPFormula.andSubdepth_mod, ModPFormula.andSubdepth_neg,
    ModPFormula.depth_mod, ModPFormula.depthList_append,
    ModPFormula.depthList_cons, ModPFormula.depthList_nil]
  omega

/-- Every biconditional $\mathrm{MOD}_p$-axiom has alternating depth at least `6`. -/
theorem six_le_depth_mod_iff_axiom {p : ℕ} {σ : Type*} (i : ZMod p)
    (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ) :
    6 ≤ ((ModPFormula.mod i (Γ ++ [ψ])).iff
      (((ModPFormula.mod i Γ).and ψ.neg).or ((ModPFormula.mod (i - 1) Γ).and ψ))).depth := by
  rw [depth_mod_iff_axiom]; omega

/-- A bounded-depth $F_\ell(\mathrm{MOD}_p)$ derivation from a finite hypothesis set `H` using the
rules of a Frege calculus `F` and the $\mathrm{MOD}_p$-axioms, with every line of depth `≤ ℓ`. -/
structure ModPFregeProof (F : FregeCalculus) (p : ℕ) {σ : Type*}
    (H : Finset (ModPFormula p σ)) (ℓ : ℕ) where
  /-- Sequence of proof lines. -/
  lines : List (ModPFormula p σ)
  /-- Every line in the derivation has alternating depth at most `ℓ`. -/
  depth_le : ∀ φ ∈ lines, φ.depth ≤ ℓ
  /-- Every line is either a hypothesis in `H`, a $\mathrm{MOD}_p$-axiom, or obtained from earlier
  lines by an instantiation of a rule in `F`. -/
  valid : ∀ (k : ℕ) (hk : k < lines.length),
    lines[k] ∈ H ∨
    IsModPAxiom p lines[k] ∨
    ∃ r ∈ F.rules, ∃ ρ : ℕ → ModPFormula p σ,
      lines[k] = r.conclusion.inst ρ ∧
      ∀ s ∈ r.premises, ∃ (j : ℕ) (hjk : j < k), lines[j]'(lt_trans hjk hk) = s.inst ρ

namespace ModPFregeProof

variable {F : FregeCalculus} {p : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)} {ℓ : ℕ}

/-- Number of lines (proof steps) in an $F_\ell(\mathrm{MOD}_p)$ derivation. -/
def steps (π : ModPFregeProof F p H ℓ) : ℕ := π.lines.length

/-- Definitional expansion of `ModPFregeProof.steps`. -/
lemma steps_def (π : ModPFregeProof F p H ℓ) : π.steps = π.lines.length := rfl

/-- Total syntactic size of an $F_\ell(\mathrm{MOD}_p)$ derivation. -/
def size (π : ModPFregeProof F p H ℓ) : ℕ := (π.lines.map ModPFormula.size).sum

/-- Definitional expansion of `ModPFregeProof.size`. -/
lemma size_def (π : ModPFregeProof F p H ℓ) :
    π.size = (π.lines.map ModPFormula.size).sum := rfl

/-- Predicate asserting that `π` derives `φ`. -/
def Proves (π : ModPFregeProof F p H ℓ) (φ : ModPFormula p σ) : Prop := φ ∈ π.lines

/-- Definitional expansion of `ModPFregeProof.Proves`. -/
lemma Proves_def (π : ModPFregeProof F p H ℓ) (φ : ModPFormula p σ) :
    π.Proves φ ↔ φ ∈ π.lines := Iff.rfl

/-- Predicate asserting that `π` is a refutation of `H`, i.e., derives `const false`. -/
def IsRefutation (π : ModPFregeProof F p H ℓ) : Prop := ModPFormula.const false ∈ π.lines

/-- Definitional expansion of `ModPFregeProof.IsRefutation`. -/
lemma IsRefutation_def (π : ModPFregeProof F p H ℓ) :
    π.IsRefutation ↔ ModPFormula.const false ∈ π.lines := Iff.rfl

/-- Soundness of $F_\ell(\mathrm{MOD}_p)$ derivations: every line holds under any assignment
satisfying all hypotheses in `H`. -/
theorem sound (π : ModPFregeProof F p H ℓ) (a : σ → Bool)
    (hH : ∀ ψ ∈ H, ψ.eval a = true) : ∀ φ ∈ π.lines, φ.eval a = true := by
  have hidx : ∀ (k : ℕ) (hk : k < π.lines.length), (π.lines[k]).eval a = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases π.valid k hk with hmem | hmod | ⟨r, _, ρ, hconcl, hprem⟩
      · exact hH _ hmem
      · exact hmod.eval_eq_true a
      · rw [hconcl, DeMorganSchema.eval_inst]
        apply r.sound
        intro s hs
        rcases hprem s hs with ⟨j, hjk, hj⟩
        have hjval := ih j hjk (lt_trans hjk hk)
        rw [hj, DeMorganSchema.eval_inst] at hjval
        exact hjval
  intro φ hφ
  rcases List.mem_iff_getElem.mp hφ with ⟨k, hk, hget⟩
  rw [← hget]
  exact hidx k hk

/-- Soundness for refutations: if `H` admits an $F_\ell(\mathrm{MOD}_p)$-refutation, then no
Boolean assignment satisfies all formulas in `H`. -/
theorem IsRefutation.unsatisfiable {π : ModPFregeProof F p H ℓ} (href : π.IsRefutation) :
    ¬ ∃ a : σ → Bool, ∀ ψ ∈ H, ψ.eval a = true := by
  rintro ⟨a, ha⟩
  have hfalse := π.sound a ha (.const false) href
  simp at hfalse

end ModPFregeProof

end FregeCalculus

section DemorganAndPolynomials

namespace DeMorganSchema

/-- Predicate asserting that a schema mentions only metavariables `0, 1, 2, 3`. -/
def UsesAtMost4 : DeMorganSchema → Bool
  | const _ => true | var n => decide (n < 4) | neg s => UsesAtMost4 s
  | or s₁ s₂ => UsesAtMost4 s₁ && UsesAtMost4 s₂
  | and s₁ s₂ => UsesAtMost4 s₁ && UsesAtMost4 s₂

/-- Evaluation of a schema mentioning only variables `< 4` depends only on variables `0..3`. -/
lemma eval_congr_of_usesAtMost4 {s : DeMorganSchema} (hs : s.UsesAtMost4 = true)
    {v₁ v₂ : ℕ → Bool} (h0 : v₁ 0 = v₂ 0) (h1 : v₁ 1 = v₂ 1)
    (h2 : v₁ 2 = v₂ 2) (h3 : v₁ 3 = v₂ 3) : s.eval v₁ = s.eval v₂ := by
  induction s with
  | const _ => rfl
  | var n =>
    simp only [UsesAtMost4, decide_eq_true_eq] at hs
    match n with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | n + 4 => omega
  | neg s ih => simp [ih hs]
  | or s₁ s₂ ih₁ ih₂ | and s₁ s₂ ih₁ ih₂ =>
    simp only [UsesAtMost4, Bool.and_eq_true] at hs; simp [ih₁ hs.1, ih₂ hs.2]

/-- Construct a verified `FregeRule` over metavariables `0, 1, 2, 3`. -/
def mkRule4 (prems : List DeMorganSchema) (concl : DeMorganSchema)
    (hvars : (concl :: prems).all UsesAtMost4 = true)
    (h : ∀ b₀ b₁ b₂ b₃ : Bool,
      let v : ℕ → Bool := fun k ↦
        match k with | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃ | _ => false
      (∀ s ∈ prems, s.eval v = true) → concl.eval v = true) : FregeRule where
  premises := prems
  conclusion := concl
  sound v hv := by
    let v₀ : ℕ → Bool := fun k ↦
      match k with | 0 => v 0 | 1 => v 1 | 2 => v 2 | 3 => v 3 | _ => false
    rw [eval_congr_of_usesAtMost4
      (List.all_eq_true.mp hvars concl List.mem_cons_self) (v₁ := v) (v₂ := v₀) rfl rfl rfl rfl]
    refine h (v 0) (v 1) (v 2) (v 3) fun s hs ↦ ?_
    rw [← eval_congr_of_usesAtMost4 (List.all_eq_true.mp hvars s (List.mem_cons_of_mem _ hs))
      (v₁ := v) (v₂ := v₀) rfl rfl rfl rfl]
    exact hv s hs

end DeMorganSchema

/-- Standard concrete DeMorgan Frege calculus equipped with finitely many sound schematic rules
covering constants, conjunction, disjunction, negation, DeMorgan laws, cut/resolution, and
bounded-depth clause propagation. -/
def demorganFrege : FregeCalculus where
  rules :=
    let A := DeMorganSchema.var 0; let B := DeMorganSchema.var 1
    let C := DeMorganSchema.var 2; let D := DeMorganSchema.var 3
    [ DeMorganSchema.mkRule4 [] (.const true) rfl (by decide)
    , DeMorganSchema.mkRule4 [] ((DeMorganSchema.const false).neg) rfl (by decide)
    , DeMorganSchema.mkRule4 [A, A.neg.or B] B rfl (by decide)
    , DeMorganSchema.mkRule4 [A, B] (A.and B) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.and B] A rfl (by decide)
    , DeMorganSchema.mkRule4 [A.and B] B rfl (by decide)
    , DeMorganSchema.mkRule4 [A] (A.or B) rfl (by decide)
    , DeMorganSchema.mkRule4 [B] (A.or B) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B] (B.or A) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B, A.neg.or C] (B.or C) rfl (by decide)
    , DeMorganSchema.mkRule4 [] (A.neg.or A) rfl (by decide)
    , DeMorganSchema.mkRule4 [.const false] A rfl (by decide)
    , DeMorganSchema.mkRule4 [A, A.neg] (.const false) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or (.const false)] A rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg, B.neg] (A.or B).neg rfl (by decide)
    , DeMorganSchema.mkRule4 [(A.or B).neg] A.neg rfl (by decide)
    , DeMorganSchema.mkRule4 [(A.or B).neg] B.neg rfl (by decide)
    , DeMorganSchema.mkRule4 [(A.and B).neg] (A.neg.or B.neg) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg.or B.neg] (A.and B).neg rfl (by decide)
    , DeMorganSchema.mkRule4 [A.and B] (B.and A) rfl (by decide)
    , DeMorganSchema.mkRule4 [(A.and B).neg] (B.and A).neg rfl (by decide)
    , DeMorganSchema.mkRule4 [A] (A.and A) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.and A] A rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg] (A.and A).neg rfl (by decide)
    , DeMorganSchema.mkRule4 [(A.and A).neg] A.neg rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B, A.neg] B rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B, A.neg.or C, B.neg.or C] C rfl (by decide)
    , DeMorganSchema.mkRule4 [B.or C] ((A.neg.and B).or (A.or C)) rfl (by decide)
    , DeMorganSchema.mkRule4 [B.neg.or C.neg] ((A.or B).neg.or (A.neg.and C).neg) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg.or (B.or C), C.neg.or D] (A.neg.or (B.or D)) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg.or (B.or C), A.neg.or (B.neg.or C)] (A.neg.or C) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg.or (B.or C), C.neg.or D, B.neg.or D]
        (A.neg.or D) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg.or (B.neg.or C), B, C.neg.or D] (A.neg.or D) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg.or (B.or C), B.neg, A] C rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg.or (B.neg.or C), B, A] C rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B, B.neg.or (A.or C)] (A.or C) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.neg.or B, B.neg.or (A.neg.or C)] (A.neg.or C) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B, A.or C.neg, B.neg.or (C.or D)] (A.or D) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B, A.or C, B.neg.or (C.neg.or D)] (A.or D) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B, A.neg.or C, B.neg.or (A.or D), C.neg.or (A.neg.or D)]
        D rfl (by decide)
    , DeMorganSchema.mkRule4 [(A.and B).neg.or C, A.or C, B.or C] C rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B.neg] (A.or (B.and C).neg) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or C.neg] (A.or (B.and C).neg) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B, A.or C] (A.or (B.and C)) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or B, A.neg.or B] B rfl (by decide)
    , DeMorganSchema.mkRule4 [] (A.neg.or (A.or B)) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or C] (A.or (B.or C)) rfl (by decide)
    , DeMorganSchema.mkRule4 [(A.or B).or C, A.neg.or C] (B.or C) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.or A] A rfl (by decide)
    , DeMorganSchema.mkRule4 [A.iff ((B.and C.neg).or (D.and C))]
        (A.neg.or (C.or B)) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.iff ((B.and C.neg).or (D.and C))]
        (A.neg.or (C.neg.or D)) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.iff ((B.and C.neg).or (D.and C))]
        (B.neg.or (C.or A)) rfl (by decide)
    , DeMorganSchema.mkRule4 [A.iff ((B.and C.neg).or (D.and C))]
        (D.neg.or (C.neg.or A)) rfl (by decide)
    ]

/-- Canonical duplicate-free list ordering of a finite set `s : Finset α`, obtained from
`Finset.toList` so no order typeclass on `α` is required. -/
noncomputable def canonicalFinsetList {α : Type*} (s : Finset α) : List α := s.toList

/-- Duplicate-freeness of `canonicalFinsetList s`. -/
lemma canonicalFinsetList_nodup {α : Type*} (s : Finset α) : (canonicalFinsetList s).Nodup :=
  s.nodup_toList

@[simp] lemma mem_canonicalFinsetList {α : Type*} {s : Finset α} {x : α} :
    x ∈ canonicalFinsetList s ↔ x ∈ s := Finset.mem_toList

/-- Length of `canonicalFinsetList s` equals `s.card`. -/
lemma length_canonicalFinsetList {α : Type*} (s : Finset α) :
    (canonicalFinsetList s).length = s.card := Finset.length_toList s

/-- Translate a monomial `m : σ →₀ ℕ` into a depth-`≤ 1` conjunction of its support variables
(ignoring exponent multiplicity since variables are Boolean in `{0, 1}`). -/
noncomputable def monomialToAnd (p : ℕ) {σ : Type*} (m : σ →₀ ℕ) : ModPFormula p σ :=
  ModPFormula.bigAnd ((canonicalFinsetList m.support).map ModPFormula.var)

/-- Definitional expansion of `monomialToAnd`. -/
lemma monomialToAnd_def (p : ℕ) {σ : Type*} (m : σ →₀ ℕ) :
    monomialToAnd p m =
      ModPFormula.bigAnd ((canonicalFinsetList m.support).map ModPFormula.var) := rfl

/-- Every monomial conjunction `monomialToAnd p m` has alternating depth at most `1`. -/
lemma depth_monomialToAnd_le (p : ℕ) {σ : Type*} (m : σ →₀ ℕ) :
    (monomialToAnd p m).depth ≤ 1 := by
  refine ModPFormula.depth_bigAnd_le fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨x, _, rfl⟩; simp

/-- Truth evaluation of `monomialToAnd p m` checks whether every variable in `m.support` is `true`.
-/
lemma eval_monomialToAnd (p : ℕ) {σ : Type*} (m : σ →₀ ℕ) (a : σ → Bool) :
    (monomialToAnd p m).eval a = decide (∀ x ∈ m.support, a x = true) := by
  rw [monomialToAnd, ModPFormula.eval_bigAnd, List.all_map]
  by_cases hall : ∀ x ∈ m.support, a x = true
  · rw [decide_eq_true hall, List.all_eq_true]
    exact fun x hx ↦ hall x (mem_canonicalFinsetList.mp hx)
  · rw [decide_eq_false hall, Bool.eq_false_iff]
    exact fun ht ↦ hall fun x hx ↦ List.all_eq_true.mp ht x (mem_canonicalFinsetList.mpr hx)

/-- Canonical depth-`≤ 2` formula in $F(\mathrm{MOD}_p)$ expressing the polynomial equation
`f = 0` over `{0, 1}`-assignments in `ZMod p`, obtained by repeating each monomial conjunction
`(f.coeff m).val` times inside `ModPFormula.mod 0`. -/
noncomputable def polyToModPFormula (p : ℕ) {σ : Type*}
    (f : MvPolynomial σ (ZMod p)) : ModPFormula p σ :=
  ModPFormula.mod 0 <| (canonicalFinsetList f.support).flatMap fun m ↦
    List.replicate (f.coeff m).val (monomialToAnd p m)

/-- Definitional expansion of `polyToModPFormula`. -/
lemma polyToModPFormula_def (p : ℕ) {σ : Type*}
    (f : MvPolynomial σ (ZMod p)) :
    polyToModPFormula p f = ModPFormula.mod 0 ((canonicalFinsetList f.support).flatMap fun m ↦
      List.replicate (f.coeff m).val (monomialToAnd p m)) := rfl

/-- Every polynomial equation `f = 0` translates to a `ModPFormula` of alternating depth `≤ 2`. -/
theorem depth_polyToModPFormula_le (p : ℕ) {σ : Type*}
    (f : MvPolynomial σ (ZMod p)) : (polyToModPFormula p f).depth ≤ 2 := by
  rw [polyToModPFormula, ModPFormula.depth_mod]
  refine Nat.succ_le_succ (ModPFormula.depthList_le_iff.mpr fun φ hφ ↦ ?_)
  rcases List.mem_flatMap.mp hφ with ⟨m, _, hm⟩
  rcases List.mem_replicate.mp hm with ⟨_, rfl⟩
  exact depth_monomialToAnd_le p m

private lemma countP_flatMap_replicate_monomial (p : ℕ) [Fact p.Prime] {σ : Type*}
    (f : MvPolynomial σ (ZMod p)) (a : σ → Bool) :
    ((((canonicalFinsetList f.support).flatMap fun m ↦
        List.replicate (f.coeff m).val (monomialToAnd p m)).countP
          (fun φ ↦ φ.eval a) : ℕ) : ZMod p) =
      MvPolynomial.eval (fun x ↦ if a x then (1 : ZMod p) else 0) f := by
  classical
  have hcount : ∀ l : List (σ →₀ ℕ),
      (((l.flatMap fun m ↦ List.replicate (f.coeff m).val (monomialToAnd p m)).countP
          (fun φ ↦ φ.eval a) : ℕ) : ZMod p) =
        (l.map fun m ↦
          f.coeff m * ∏ x ∈ m.support, (if a x then (1 : ZMod p) else 0) ^ m x).sum := by
    intro l; induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.flatMap_cons, List.countP_append, Nat.cast_add, ih, List.map_cons, List.sum_cons]
      congr 1; rw [List.countP_replicate, eval_monomialToAnd]
      by_cases hm : ∀ x ∈ m.support, a x = true
      · have hprod : (∏ x ∈ m.support, (if a x then (1 : ZMod p) else 0) ^ m x) = 1 :=
          Finset.prod_eq_one fun x hx ↦ by simp [hm x hx]
        rw [decide_eq_true hm, hprod, mul_one]; simp
      · push Not at hm; rcases hm with ⟨x₀, hx₀, hax₀⟩
        have hax₀' : a x₀ = false := Bool.eq_false_iff.mpr hax₀
        have hprod : (∏ x ∈ m.support, (if a x then (1 : ZMod p) else 0) ^ m x) = 0 :=
          Finset.prod_eq_zero hx₀ (by simp [hax₀', zero_pow (Finsupp.mem_support_iff.mp hx₀)])
        have hnot : ¬ (∀ x ∈ m.support, a x = true) := fun hall ↦ by
          have := hall x₀ hx₀; rw [hax₀'] at this; cases this
        rw [decide_eq_false hnot, hprod, mul_zero]; simp
  rw [hcount (canonicalFinsetList f.support), MvPolynomial.eval_eq,
    ← List.sum_toFinset _ (canonicalFinsetList_nodup f.support)]
  congr 1; ext m; simp

/-- Evaluating `polyToModPFormula p f` under `a : σ → Bool` returns `true` iff `f` vanishes at the
`{0, 1}`-assignment induced by `a`. -/
theorem eval_polyToModPFormula_iff (p : ℕ) [Fact p.Prime] {σ : Type*}
    (f : MvPolynomial σ (ZMod p)) (a : σ → Bool) :
    (polyToModPFormula p f).eval a = true ↔
      MvPolynomial.eval (fun x ↦ if a x then (1 : ZMod p) else 0) f = 0 := by
  rw [polyToModPFormula, ModPFormula.eval_mod, decide_eq_true_eq,
    countP_flatMap_replicate_monomial]

end DemorganAndPolynomials

section PigeonholeFrege

section PHPFormulas

/-- List of column-collision conjunctions $p_{i_1, j} \wedge p_{i_2, j}$ for $i_1 \neq i_2$. -/
def phpColPairs {p n : ℕ} : List (ModPFormula p (Fin (n + 1) × Fin n)) :=
  (List.finRange (n + 1)).flatMap fun i₁ ↦ (List.finRange (n + 1)).flatMap fun i₂ ↦
    if i₁ = i₂ then [] else
      (List.finRange n).map fun j ↦ (ModPFormula.var (i₁, j)).and (ModPFormula.var (i₂, j))

/-- Definitional expansion of `phpColPairs`. -/
lemma phpColPairs_def {p n : ℕ} :
    phpColPairs (p := p) (n := n) =
      (List.finRange (n + 1)).flatMap fun i₁ ↦ (List.finRange (n + 1)).flatMap fun i₂ ↦
        if i₁ = i₂ then [] else
          (List.finRange n).map fun j ↦ (ModPFormula.var (i₁, j)).and (ModPFormula.var (i₂, j)) :=
  rfl

/-- List of row-collision conjunctions $p_{i, j_1} \wedge p_{i, j_2}$ for $j_1 \neq j_2$. -/
def phpRowPairs {p n : ℕ} : List (ModPFormula p (Fin (n + 1) × Fin n)) :=
  (List.finRange (n + 1)).flatMap fun i ↦ (List.finRange n).flatMap fun j₁ ↦
    (List.finRange n).flatMap fun j₂ ↦
      if j₁ = j₂ then [] else [(ModPFormula.var (i, j₁)).and (ModPFormula.var (i, j₂))]

/-- Definitional expansion of `phpRowPairs`. -/
lemma phpRowPairs_def {p n : ℕ} :
    phpRowPairs (p := p) (n := n) =
      (List.finRange (n + 1)).flatMap fun i ↦ (List.finRange n).flatMap fun j₁ ↦
        (List.finRange n).flatMap fun j₂ ↦
          if j₁ = j₂ then [] else [(ModPFormula.var (i, j₁)).and (ModPFormula.var (i, j₂))] :=
  rfl

/-- Propositional pigeonhole tautology $\mathrm{PHP}_n$ in $F(\mathrm{MOD}_p)$:
$$\bigvee_{i \in [n+1]} \bigwedge_{j \in [n]} \neg p_{i,j} \;\vee\;
  \bigvee_{i_1 \neq i_2,\, j} (p_{i_1,j} \wedge p_{i_2,j}) \;\vee\;
  \bigvee_{i,\, j_1 \neq j_2} (p_{i,j_1} \wedge p_{i,j_2}).$$ -/
def phpFormula (p n : ℕ) : ModPFormula p (Fin (n + 1) × Fin n) :=
  (ModPFormula.bigOr <| (List.finRange (n + 1)).map fun i ↦
    ModPFormula.bigAnd <| (List.finRange n).map fun j ↦ (ModPFormula.var (i, j)).neg).or
  ((ModPFormula.bigOr phpColPairs).or (ModPFormula.bigOr phpRowPairs))

/-- DeMorgan-negated propositional pigeonhole contradiction $\neg\mathrm{PHP}_n$ of depth `≤ 3`:
$$\bigwedge_{i \in [n+1]} \bigvee_{j \in [n]} p_{i,j} \;\wedge\;
  \bigwedge_{i_1 \neq i_2,\, j} \neg(p_{i_1,j} \wedge p_{i_2,j}) \;\wedge\;
  \bigwedge_{i,\, j_1 \neq j_2} \neg(p_{i,j_1} \wedge p_{i,j_2}).$$ -/
def negPHPFormula (p n : ℕ) : ModPFormula p (Fin (n + 1) × Fin n) :=
  (ModPFormula.bigAnd <| (List.finRange (n + 1)).map fun i ↦
    ModPFormula.bigOr <| (List.finRange n).map fun j ↦ ModPFormula.var (i, j)).and
  ((ModPFormula.bigAnd (phpColPairs.map ModPFormula.neg)).and
    (ModPFormula.bigAnd (phpRowPairs.map ModPFormula.neg)))

/-- Every column-collision conjunction in `phpColPairs` has alternating depth `1`. -/
lemma depth_phpColPairs_eq {p n : ℕ} {φ : ModPFormula p (Fin (n + 1) × Fin n)}
    (hφ : φ ∈ phpColPairs) : φ.depth = 1 := by
  simp only [phpColPairs, List.mem_flatMap] at hφ
  rcases hφ with ⟨i₁, _, i₂, _, hφ⟩
  split_ifs at hφ
  · simp at hφ
  · rcases List.mem_map.mp hφ with ⟨j, _, rfl⟩; simp

/-- Every row-collision conjunction in `phpRowPairs` has alternating depth `1`. -/
lemma depth_phpRowPairs_eq {p n : ℕ} {φ : ModPFormula p (Fin (n + 1) × Fin n)}
    (hφ : φ ∈ phpRowPairs) : φ.depth = 1 := by
  simp only [phpRowPairs, List.mem_flatMap] at hφ
  rcases hφ with ⟨i, _, j₁, _, j₂, _, hφ⟩
  split_ifs at hφ <;> simp_all

private lemma eval_bigAnd_map_neg {p : ℕ} {σ α : Type*} (a : σ → Bool) (l : List α)
    (f : α → ModPFormula p σ) :
    (ModPFormula.bigAnd (l.map fun x ↦ (f x).neg)).eval a =
      !(ModPFormula.bigOr (l.map f)).eval a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l' =>
      simp only [List.map_cons, ModPFormula.bigAnd_cons_cons, ModPFormula.bigOr_cons_cons,
        ModPFormula.eval_and, ModPFormula.eval_or, ModPFormula.eval_neg, Bool.not_or]
      congr 1

/-- The alternating depth of `phpFormula p n` is at most `3`. -/
theorem depth_phpFormula_le (p n : ℕ) : (phpFormula p n).depth ≤ 3 := by
  rw [phpFormula]
  have hd1 : (ModPFormula.bigOr <| (List.finRange (n + 1)).map fun i ↦
      ModPFormula.bigAnd <| (List.finRange n).map fun j ↦
        (ModPFormula.var (p := p) (i, j)).neg).orSubdepth ≤ 2 := by
    refine ModPFormula.orSubdepth_bigOr_le fun φ hφ ↦ ?_
    rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
    refine le_trans (ModPFormula.orSubdepth_le_depth _) (ModPFormula.depth_bigAnd_le fun ψ hψ ↦ ?_)
    rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩; simp
  have hd2 : (ModPFormula.bigOr (phpColPairs (p := p) (n := n))).orSubdepth ≤ 2 :=
    le_trans (ModPFormula.orSubdepth_le_depth _)
      (ModPFormula.depth_bigOr_le fun _ h ↦ (depth_phpColPairs_eq h).le)
  have hd3 : (ModPFormula.bigOr (phpRowPairs (p := p) (n := n))).orSubdepth ≤ 2 :=
    le_trans (ModPFormula.orSubdepth_le_depth _)
      (ModPFormula.depth_bigOr_le fun _ h ↦ (depth_phpRowPairs_eq h).le)
  simp only [ModPFormula.depth_or, ModPFormula.orSubdepth_or]
  exact Nat.succ_le_succ (max_le hd1 (max_le hd2 hd3))

/-- The alternating depth of `negPHPFormula p n` is at most `3`. -/
theorem depth_negPHPFormula_le (p n : ℕ) : (negPHPFormula p n).depth ≤ 3 := by
  rw [negPHPFormula]
  have hd1 : (ModPFormula.bigAnd <| (List.finRange (n + 1)).map fun i ↦
      ModPFormula.bigOr <| (List.finRange n).map fun j ↦
        ModPFormula.var (p := p) (i, j)).andSubdepth ≤ 2 := by
    refine le_trans (ModPFormula.andSubdepth_le_depth _) (ModPFormula.depth_bigAnd_le fun φ hφ ↦ ?_)
    rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
    refine ModPFormula.depth_bigOr_le fun ψ hψ ↦ ?_
    rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩; simp
  have hd2 : (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map
      ModPFormula.neg)).andSubdepth ≤ 2 := by
    refine ModPFormula.andSubdepth_bigAnd_le fun φ hφ ↦ ?_
    rcases List.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
    simp [depth_phpColPairs_eq hψ]
  have hd3 : (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map
      ModPFormula.neg)).andSubdepth ≤ 2 := by
    refine ModPFormula.andSubdepth_bigAnd_le fun φ hφ ↦ ?_
    rcases List.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
    simp [depth_phpRowPairs_eq hψ]
  simp only [ModPFormula.depth_and, ModPFormula.andSubdepth_and]
  exact Nat.succ_le_succ (max_le hd1 (max_le hd2 hd3))

/-- `negPHPFormula p n` evaluates to the exact Boolean negation of `phpFormula p n`. -/
theorem eval_negPHPFormula (p n : ℕ) (a : Fin (n + 1) × Fin n → Bool) :
    (negPHPFormula p n).eval a = !(phpFormula p n).eval a := by
  rw [negPHPFormula, phpFormula, ModPFormula.eval_and, ModPFormula.eval_and, ModPFormula.eval_or,
    ModPFormula.eval_or, Bool.not_or, Bool.not_or]
  congr 1
  · simp only [ModPFormula.eval_bigAnd, ModPFormula.eval_bigOr, List.all_map, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false, Function.comp_apply,
      eval_bigAnd_map_neg, Bool.not_eq_false]
  · congr 1
    · have hid := eval_bigAnd_map_neg a (phpColPairs (p := p) (n := n)) id
      rw [List.map_id] at hid; exact hid
    · have hid := eval_bigAnd_map_neg a (phpRowPairs (p := p) (n := n)) id
      rw [List.map_id] at hid; exact hid

/-- The propositional pigeonhole formula `phpFormula p n` is a tautology: it evaluates to `true`
under every Boolean assignment. -/
theorem eval_phpFormula (p n : ℕ) (a : Fin (n + 1) × Fin n → Bool) :
    (phpFormula p n).eval a = true := by
  by_contra hfalse
  have hneg : (negPHPFormula p n).eval a = true := by
    rw [eval_negPHPFormula, Bool.eq_false_iff.mpr hfalse]; rfl
  simp only [negPHPFormula, ModPFormula.eval_and, ModPFormula.eval_bigAnd, Bool.and_eq_true,
    List.all_map, List.all_eq_true] at hneg
  rcases hneg with ⟨hhas, hcol, _⟩
  have hf : ∀ i : Fin (n + 1), ∃ j : Fin n, a (i, j) = true := fun i ↦ by
    have hi := hhas i (List.mem_finRange i)
    simp only [Function.comp_apply, ModPFormula.eval_bigOr, List.any_map, List.any_eq_true] at hi
    rcases hi with ⟨j, _, hij⟩; exact ⟨j, by simpa using hij⟩
  choose f hf_spec using hf
  have hinj : Function.Injective f := fun i₁ i₂ hfi ↦ by
    by_contra hne
    have hmem : (ModPFormula.var (p := p) (i₁, f i₁)).and (ModPFormula.var (i₂, f i₁)) ∈
        phpColPairs := by
      simp only [phpColPairs, List.mem_flatMap]
      exact ⟨i₁, List.mem_finRange _, i₂, List.mem_finRange _, by simp [hne, List.mem_finRange]⟩
    have hci := hcol _ hmem
    have h2 : a (i₂, f i₁) = true := hfi ▸ hf_spec i₂
    simp [hf_spec i₁, h2] at hci
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hle; omega

end PHPFormulas

end PigeonholeFrege

end ProofComplexity
