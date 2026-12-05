module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Amy, "Complete Equational Theories
   for the Sum-Over-Paths with Unbalanced Amplitudes", arXiv:2306.16369,
   https://arxiv.org/abs/2306.16369, DOI: https://doi.org/10.4204/EPTCS.384.8. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Papers.arxiv_2306_16369.RExpr

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Unbalanced Sum-Over-Paths: Semantics, Universality, Normal Forms, and Soundness

Formalizes the syntax, vector and linear-operator semantics, universality,
normal forms, uniqueness, and equational theory `≡_ℛ` of unbalanced
sum-over-paths from Section 3 of Matthew Amy, *Complete Equational Theories
for the Sum-Over-Paths with Unbalanced Amplitudes* (`arXiv:2306.16369`,
`main.tex:303-485`).

## Main definitions

- `Papers.arxiv_2306_16369.UnbalancedSOP`: unbalanced sum-over-paths
  `∑_{y⃗} r |f₁ ⋯ fₙ⟩` (Definition 3.2 `eq:unbalanced`, `main.tex:327-335`).
- `Papers.arxiv_2306_16369.UnbalancedSOP.eval` / `.denote` / `.toLinearMap`:
  vector semantics in `R^{2^n}` and linear-operator semantics
  `R^{2^n} →ₗ[R] R^{2^m}`.
- `Papers.arxiv_2306_16369.UnbalancedSOP.normalForm` / `.IsNormalForm`:
  canonical normal forms (Definition 3.6, `main.tex:386-391`).
- `Papers.arxiv_2306_16369.REquiv`: equational theory `≡_ℛ`
  (`fig:rewrite` / `fig:seqs`, `main.tex:472-485`).

## Main results

- `Papers.arxiv_2306_16369.unbalanced_universality`: Proposition 3.3
  (`main.tex:350-352`).
- `Papers.arxiv_2306_16369.unique_normal_form`: Proposition 3.8
  (`prop:unique`, `main.tex:402-404`).
- `Papers.arxiv_2306_16369.REquiv.sound`: soundness of `REquiv` over any
  commutative ring `R`.
-/

public section

namespace Papers.arxiv_2306_16369

/-- An unbalanced sum-over-paths expression `∑_{y⃗} r |f₁ ⋯ fₙ⟩` over a ring `R`
with `n` output qubits (Definition 3.2 `eq:unbalanced`, `main.tex:327-335`). -/
@[ext] structure UnbalancedSOP (R : Type*) (n : ℕ) where
  /-- List of summed (bound) Boolean variables `y⃗`. -/
  boundVars : List ℕ
  /-- Amplitude expression `r` in `RExpr R`. -/
  amp : RExpr R
  /-- Output basis state tuple `|f₁ ⋯ fₙ⟩`. -/
  ket : Fin n → BoolExpr

namespace UnbalancedSOP

/-- All variables occurring in the amplitude or output ket of `Ψ`. -/
def bodyFv {R : Type*} {n : ℕ} (Ψ : UnbalancedSOP R n) : Finset ℕ :=
  Ψ.amp.fv ∪ Finset.univ.biUnion fun i => (Ψ.ket i).fv

/-- Free variables `FV(Ψ)` of an unbalanced sum-over-paths (`main.tex:336`). -/
def fv {R : Type*} {n : ℕ} (Ψ : UnbalancedSOP R n) : Finset ℕ :=
  Ψ.bodyFv \ Ψ.boundVars.toFinset

/-- All variables appearing anywhere (free or bound) in `Ψ`. -/
def allVars {R : Type*} {n : ℕ} (Ψ : UnbalancedSOP R n) : Finset ℕ :=
  Ψ.bodyFv ∪ Ψ.boundVars.toFinset

/-- An unbalanced sum-over-paths is closed iff `FV(Ψ) = ∅` (`main.tex:336`). -/
def IsClosed {R : Type*} {n : ℕ} (Ψ : UnbalancedSOP R n) : Prop :=
  Ψ.fv = ∅

/-- Bind one additional summed variable `y` around `Ψ`. -/
def sumVar {R : Type*} {n : ℕ} (y : ℕ) (Ψ : UnbalancedSOP R n) : UnbalancedSOP R n :=
  ⟨y :: Ψ.boundVars, Ψ.amp, Ψ.ket⟩

/-- Multiply the amplitude of `Ψ` on the left by `s`. -/
def mulAmp {R : Type*} {n : ℕ} (s : RExpr R) (Ψ : UnbalancedSOP R n) : UnbalancedSOP R n :=
  ⟨Ψ.boundVars, .mul s Ψ.amp, Ψ.ket⟩

/-- Recursive helper evaluating `∑_{ys} amp |ket⟩` at environment `env`. -/
def evalAux {R : Type*} [CommRing R] {n : ℕ} :
    List ℕ → RExpr R → (Fin n → BoolExpr) → (ℕ → Bool) → (Fin n → Bool) → R
  | [], amp, ket, env, b =>
      if (fun i => (ket i).eval env) = b then amp.eval env else 0
  | y :: ys, amp, ket, env, b =>
      evalAux ys amp ket (Function.update env y false) b +
      evalAux ys amp ket (Function.update env y true) b

/-- Vector semantics of `Ψ` in `R^{2^n}` under an assignment `env` to free variables. -/
def eval {R : Type*} [CommRing R] {n : ℕ} (env : ℕ → Bool) (Ψ : UnbalancedSOP R n) :
    (Fin n → Bool) → R :=
  evalAux Ψ.boundVars Ψ.amp Ψ.ket env

/-- Denotation of a closed unbalanced sum-over-paths as a vector in `R^{2^n}`. -/
def denote {R : Type*} [CommRing R] {n : ℕ} (Ψ : UnbalancedSOP R n) :
    (Fin n → Bool) → R :=
  Ψ.eval (fun _ => false)

/-- Environment encoding an input bitstring `x : Fin n → Bool` on variable names
`inputVars : Fin n → ℕ` (defaulting to `false` elsewhere). -/
def inputEnv {n : ℕ} (inputVars : Fin n → ℕ) (x : Fin n → Bool) : ℕ → Bool :=
  fun v =>
    match (List.finRange n).find? (fun i => decide (inputVars i = v)) with
    | some i => x i
    | none => false

/-- Linear operator `R^{2^n} →ₗ[R] R^{2^m}` denoted by an open unbalanced sum `Ψ`
whose free input variables are `inputVars : Fin n → ℕ`. -/
def toLinearMap {R : Type*} [CommRing R] {n m : ℕ} (inputVars : Fin n → ℕ)
    (Ψ : UnbalancedSOP R m) :
    ((Fin n → Bool) → R) →ₗ[R] ((Fin m → Bool) → R) where
  toFun v := ∑ x : Fin n → Bool, v x • Ψ.eval (inputEnv inputVars x)
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Normal form with explicit variable tuple `vars : Fin n → ℕ`
(Definition 3.6, `main.tex:386-391`). -/
def normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) : UnbalancedSOP R n :=
  ⟨(List.finRange n).map vars, RExpr.normalForm vars coeff, fun i => .var (vars i)⟩

/-- Canonical normal form of a vector `coeff : (Fin n → Bool) → R` over
variables `0, 1, ..., n - 1` (Definition 3.6, `main.tex:386-391`). -/
def normalForm {R : Type*} [One R] {n : ℕ} (coeff : (Fin n → Bool) → R) :
    UnbalancedSOP R n :=
  normalFormWith Fin.val coeff

/-- Predicate asserting that `Ψ` is in canonical normal form (Definition 3.6). -/
def IsNormalForm {R : Type*} [One R] {n : ℕ} (Ψ : UnbalancedSOP R n) : Prop :=
  ∃ coeff : (Fin n → Bool) → R, Ψ = normalForm coeff

@[simp] theorem boundVars_sumVar {R : Type*} {n : ℕ} (y : ℕ) (Ψ : UnbalancedSOP R n) :
    (Ψ.sumVar y).boundVars = y :: Ψ.boundVars := by rfl

@[simp] theorem amp_sumVar {R : Type*} {n : ℕ} (y : ℕ) (Ψ : UnbalancedSOP R n) :
    (Ψ.sumVar y).amp = Ψ.amp := by rfl

@[simp] theorem ket_sumVar {R : Type*} {n : ℕ} (y : ℕ) (Ψ : UnbalancedSOP R n) :
    (Ψ.sumVar y).ket = Ψ.ket := by rfl

@[simp] theorem sumVar_mk {R : Type*} {n : ℕ} (y : ℕ) (ys : List ℕ) (r : RExpr R)
    (ket : Fin n → BoolExpr) :
    (UnbalancedSOP.mk ys r ket).sumVar y = ⟨y :: ys, r, ket⟩ := by rfl

@[simp] theorem boundVars_mulAmp {R : Type*} {n : ℕ} (s : RExpr R) (Ψ : UnbalancedSOP R n) :
    (Ψ.mulAmp s).boundVars = Ψ.boundVars := by rfl

@[simp] theorem amp_mulAmp {R : Type*} {n : ℕ} (s : RExpr R) (Ψ : UnbalancedSOP R n) :
    (Ψ.mulAmp s).amp = .mul s Ψ.amp := by rfl

@[simp] theorem ket_mulAmp {R : Type*} {n : ℕ} (s : RExpr R) (Ψ : UnbalancedSOP R n) :
    (Ψ.mulAmp s).ket = Ψ.ket := by rfl

@[simp] theorem mulAmp_mk {R : Type*} {n : ℕ} (s : RExpr R) (ys : List ℕ) (r : RExpr R)
    (ket : Fin n → BoolExpr) :
    (UnbalancedSOP.mk ys r ket).mulAmp s = ⟨ys, .mul s r, ket⟩ := by rfl

@[simp] theorem boundVars_normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) :
    (normalFormWith vars coeff).boundVars = (List.finRange n).map vars := by rfl

@[simp] theorem amp_normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) :
    (normalFormWith vars coeff).amp = RExpr.normalForm vars coeff := by rfl

@[simp] theorem ket_normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) :
    (normalFormWith vars coeff).ket = fun i => .var (vars i) := by rfl

theorem normalForm_eq_normalFormWith {R : Type*} [One R] {n : ℕ}
    (coeff : (Fin n → Bool) → R) :
    normalForm coeff = normalFormWith Fin.val coeff := by rfl

@[simp] theorem ket_normalForm {R : Type*} [One R] {n : ℕ}
    (coeff : (Fin n → Bool) → R) (i : Fin n) :
    (normalForm coeff).ket i = .var i.val := by rfl

/-- Membership characterization for `bodyFv`. -/
theorem mem_bodyFv_iff {R : Type*} {n : ℕ} {Ψ : UnbalancedSOP R n} {v : ℕ} :
    v ∈ Ψ.bodyFv ↔ v ∈ Ψ.amp.fv ∨ ∃ i : Fin n, v ∈ (Ψ.ket i).fv := by
  simp [bodyFv]

/-- Membership characterization for `fv`. -/
theorem mem_fv_iff {R : Type*} {n : ℕ} {Ψ : UnbalancedSOP R n} {v : ℕ} :
    v ∈ Ψ.fv ↔ (v ∈ Ψ.amp.fv ∨ ∃ i : Fin n, v ∈ (Ψ.ket i).fv) ∧ v ∉ Ψ.boundVars := by
  simp [fv, bodyFv]

/-- Membership characterization for `allVars`. -/
theorem mem_allVars_iff {R : Type*} {n : ℕ} {Ψ : UnbalancedSOP R n} {v : ℕ} :
    v ∈ Ψ.allVars ↔ v ∈ Ψ.amp.fv ∨ (∃ i : Fin n, v ∈ (Ψ.ket i).fv) ∨ v ∈ Ψ.boundVars := by
  simp [allVars, bodyFv]

/-- Characterization of closedness: every variable in the amplitude or ket is bound. -/
theorem isClosed_iff {R : Type*} {n : ℕ} {Ψ : UnbalancedSOP R n} :
    Ψ.IsClosed ↔ ∀ v, (v ∈ Ψ.amp.fv ∨ ∃ i : Fin n, v ∈ (Ψ.ket i).fv) → v ∈ Ψ.boundVars := by
  rw [IsClosed, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h v hv
    by_contra hnot
    exact h v (mem_fv_iff.mpr ⟨hv, hnot⟩)
  · intro h v hv
    rcases mem_fv_iff.mp hv with ⟨hbody, hnot⟩
    exact hnot (h v hbody)

/-- Evaluation of a sum with no bound variables at the default environment. -/
@[simp] theorem denote_nil {R : Type*} [CommRing R] {n : ℕ} (amp : RExpr R)
    (ket : Fin n → BoolExpr) (b : Fin n → Bool) :
    (UnbalancedSOP.mk [] amp ket).denote b =
      if (fun i => (ket i).eval (fun _ => false)) = b then amp.eval (fun _ => false) else 0 := by
  rfl

/-- Unfolding `eval` in terms of `evalAux`. -/
theorem eval_eq_evalAux {R : Type*} [CommRing R] {n : ℕ} (env : ℕ → Bool)
    (Ψ : UnbalancedSOP R n) :
    Ψ.eval env = evalAux Ψ.boundVars Ψ.amp Ψ.ket env := by rfl

/-- Unfolding `denote` as evaluation at the default environment `fun _ => false`. -/
theorem denote_eq_eval {R : Type*} [CommRing R] {n : ℕ} (Ψ : UnbalancedSOP R n) :
    Ψ.denote = Ψ.eval (fun _ => false) := by rfl

/-- Evaluation of `toLinearMap` on a vector `v`. -/
theorem toLinearMap_apply {R : Type*} [CommRing R] {n m : ℕ} (inputVars : Fin n → ℕ)
    (Ψ : UnbalancedSOP R m) (v : (Fin n → Bool) → R) :
    Ψ.toLinearMap inputVars v = ∑ x : Fin n → Bool, v x • Ψ.eval (inputEnv inputVars x) := by
  rfl

@[simp] theorem evalAux_nil {R : Type*} [CommRing R] {n : ℕ} (amp : RExpr R)
    (ket : Fin n → BoolExpr) (env : ℕ → Bool) (b : Fin n → Bool) :
    evalAux [] amp ket env b = if (fun i => (ket i).eval env) = b then amp.eval env else 0 := by
  rfl

@[simp] theorem evalAux_cons {R : Type*} [CommRing R] {n : ℕ} (y : ℕ) (ys : List ℕ)
    (amp : RExpr R) (ket : Fin n → BoolExpr) (env : ℕ → Bool) (b : Fin n → Bool) :
    evalAux (y :: ys) amp ket env b =
      evalAux ys amp ket (Function.update env y false) b +
      evalAux ys amp ket (Function.update env y true) b := by
  rfl

@[simp] theorem eval_sumVar {R : Type*} [CommRing R] {n : ℕ} (y : ℕ) (Ψ : UnbalancedSOP R n)
    (env : ℕ → Bool) (b : Fin n → Bool) :
    (Ψ.sumVar y).eval env b =
      Ψ.eval (Function.update env y false) b + Ψ.eval (Function.update env y true) b := by
  rfl

theorem inputEnv_apply {n : ℕ} {inputVars : Fin n → ℕ} (hinj : Function.Injective inputVars)
    (x : Fin n → Bool) (i : Fin n) :
    inputEnv inputVars x (inputVars i) = x i := by
  unfold inputEnv
  cases hfind : (List.finRange n).find? (fun j => decide (inputVars j = inputVars i)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp at hnone
  | some j =>
    have hsome := List.find?_some hfind
    simp only [decide_eq_true_eq] at hsome
    rw [hinj hsome]

theorem inputEnv_of_notMem {n : ℕ} (inputVars : Fin n → ℕ) (x : Fin n → Bool) {v : ℕ}
    (hv : ∀ i : Fin n, inputVars i ≠ v) : inputEnv inputVars x v = false := by
  unfold inputEnv
  have hnone : (List.finRange n).find? (fun j => decide (inputVars j = v)) = none := by
    rw [List.find?_eq_none]
    intro j _
    simp [hv j]
  rw [hnone]

theorem evalAux_congr {R : Type*} [CommRing R] {n : ℕ} (ys : List ℕ) (amp : RExpr R)
    (ket : Fin n → BoolExpr) {env₁ env₂ : ℕ → Bool}
    (h : ∀ v ∈ (amp.fv ∪ Finset.univ.biUnion fun i => (ket i).fv) \ ys.toFinset,
      env₁ v = env₂ v) :
    evalAux ys amp ket env₁ = evalAux ys amp ket env₂ := by
  induction ys generalizing env₁ env₂ with
  | nil =>
    funext b
    simp only [evalAux_nil]
    have hamp : amp.eval env₁ = amp.eval env₂ :=
      RExpr.eval_congr fun v hv => h v (by simp [hv])
    have hket : (fun i => (ket i).eval env₁) = (fun i => (ket i).eval env₂) := by
      funext i
      exact BoolExpr.eval_congr fun v hv => h v <| by
        simp only [List.toFinset_nil, Finset.sdiff_empty, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inr ⟨i, hv⟩
    rw [hamp, hket]
  | cons y ys ih =>
    funext b
    simp only [evalAux_cons]
    have hupd (c : Bool) :
        ∀ v ∈ (amp.fv ∪ Finset.univ.biUnion fun i => (ket i).fv) \ ys.toFinset,
          Function.update env₁ y c v = Function.update env₂ y c v := by
      intro v hv
      by_cases hvy : v = y
      · subst hvy; simp
      · simp only [Function.update_of_ne hvy]
        apply h
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at hv ⊢
        exact ⟨hv.1, hvy, hv.2⟩
    rw [ih (hupd false), ih (hupd true)]

/-- Evaluation of `Ψ` depends only on the values of its free variables `FV(Ψ)`. -/
theorem eval_congr {R : Type*} [CommRing R] {n : ℕ} {Ψ : UnbalancedSOP R n}
    {env₁ env₂ : ℕ → Bool} (h : ∀ v ∈ Ψ.fv, env₁ v = env₂ v) :
    Ψ.eval env₁ = Ψ.eval env₂ :=
  evalAux_congr Ψ.boundVars Ψ.amp Ψ.ket h

/-- For a closed sum-over-paths, `Ψ.eval env` is independent of `env` and equals `Ψ.denote`. -/
theorem eval_eq_denote_of_isClosed {R : Type*} [CommRing R] {n : ℕ} {Ψ : UnbalancedSOP R n}
    (h : Ψ.IsClosed) (env : ℕ → Bool) : Ψ.eval env = Ψ.denote :=
  eval_congr fun v hv => by rw [IsClosed] at h; simp [h] at hv

/-- Factoring out a scalar amplitude `s` whose free variables are disjoint from `ys`. -/
theorem evalAux_mul_left {R : Type*} [CommRing R] {n : ℕ} (ys : List ℕ) (s amp : RExpr R)
    (ket : Fin n → BoolExpr) (hs : Disjoint s.fv ys.toFinset) (env : ℕ → Bool)
    (b : Fin n → Bool) :
    evalAux ys (.mul s amp) ket env b = s.eval env * evalAux ys amp ket env b := by
  induction ys generalizing env with
  | nil =>
    simp only [evalAux_nil, RExpr.eval_mul, mul_ite, mul_zero]
  | cons y ys ih =>
    have hy : y ∉ s.fv := fun hmem => Finset.disjoint_left.mp hs hmem (by simp)
    have hys : Disjoint s.fv ys.toFinset :=
      hs.mono_right fun v hv => by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hv ⊢
        exact Or.inr hv
    simp only [evalAux_cons, ih hys, RExpr.eval_update_of_notMem hy, ← mul_add]

/-- Multiplication by `s` disjoint from `Ψ.boundVars` scales `Ψ.eval env` by `s.eval env`. -/
theorem eval_mulAmp {R : Type*} [CommRing R] {n : ℕ} (s : RExpr R) (Ψ : UnbalancedSOP R n)
    (hs : Disjoint s.fv Ψ.boundVars.toFinset) (env : ℕ → Bool) (b : Fin n → Bool) :
    (Ψ.mulAmp s).eval env b = s.eval env * Ψ.eval env b :=
  evalAux_mul_left Ψ.boundVars s Ψ.amp Ψ.ket hs env b

/-- Evaluation commutes with substitution for a variable not in `ys` when `g.fv` is disjoint
from `ys`. -/
theorem evalAux_subst {R : Type*} [CommRing R] {n : ℕ} (ys : List ℕ) (amp : RExpr R)
    (ket : Fin n → BoolExpr) (x : ℕ) (g : BoolExpr) (hx : x ∉ ys)
    (hg : Disjoint g.fv ys.toFinset) (env : ℕ → Bool) (b : Fin n → Bool) :
    evalAux ys (amp.subst x g) (fun i => (ket i).subst x g) env b =
      evalAux ys amp ket (Function.update env x (g.eval env)) b := by
  induction ys generalizing env with
  | nil =>
    simp only [evalAux_nil, RExpr.eval_subst, BoolExpr.eval_subst]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    have hy : y ∉ g.fv := fun hmem => Finset.disjoint_left.mp hg hmem (by simp)
    have hys : Disjoint g.fv ys.toFinset :=
      hg.mono_right fun v hv => by
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hv ⊢
        exact Or.inr hv
    simp only [evalAux_cons, ih hx.2 hys, BoolExpr.eval_update_of_notMem hy]
    rw [Function.update_comm (Ne.symm hx.1), Function.update_comm (Ne.symm hx.1)]

/-- `evalAux` is unchanged when swapping two adjacent bound variables. -/
theorem evalAux_swap {R : Type*} [CommRing R] {n : ℕ} (x y : ℕ) (ys : List ℕ) (amp : RExpr R)
    (ket : Fin n → BoolExpr) (env : ℕ → Bool) (b : Fin n → Bool) :
    evalAux (x :: y :: ys) amp ket env b = evalAux (y :: x :: ys) amp ket env b := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [evalAux_cons]
    rw [Function.update_comm hxy false false env, Function.update_comm hxy false true env,
      Function.update_comm hxy true false env, Function.update_comm hxy true true env]
    ring

/-- Summing over a duplicate-free list `l` of output indices with ket `|vars⟩`
fixes each `vars i` (`i ∈ l`) to `b i` and checks agreement outside `l`. -/
theorem evalAux_var_ket_list {R : Type*} [CommRing R] {m : ℕ}
    (l : List (Fin m)) (hl : l.Nodup) (vars : Fin m → ℕ) (hvars : Function.Injective vars)
    (amp : RExpr R) (env : ℕ → Bool) (b : Fin m → Bool) :
    evalAux (l.map vars) amp (fun i => .var (vars i)) env b =
      if ∀ i : Fin m, i ∉ l → env (vars i) = b i then
        amp.eval (fun v =>
          match l.find? (fun i => decide (vars i = v)) with
          | some i => b i
          | none => env v)
      else 0 := by
  induction l generalizing env with
  | nil =>
    simp only [List.map_nil, evalAux_nil, List.not_mem_nil, not_false_eq_true, forall_const,
      List.find?_nil, BoolExpr.eval_var]
    have hiff : ((fun i => env (vars i)) = b) ↔ (∀ i : Fin m, env (vars i) = b i) :=
      ⟨fun h i => congrFun h i, fun h => funext h⟩
    by_cases hall : ∀ i : Fin m, env (vars i) = b i
    · rw [ite_eq_left (hiff.mpr hall), ite_eq_left hall]
    · rw [ite_eq_right (mt hiff.mp hall), ite_eq_right hall]
  | cons i is ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, evalAux_cons, ih hl.2]
    have hcond (c : Bool) :
        (∀ j : Fin m, j ∉ is → Function.update env (vars i) c (vars j) = b j) ↔
          (c = b i ∧ ∀ j : Fin m, j ∉ i :: is → env (vars j) = b j) := by
      constructor
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · have hi := h i hl.1
          simpa using hi
        · simp only [List.mem_cons, not_or] at hj
          have hj' := h j hj.2
          rwa [Function.update_of_ne (fun heq => hj.1 (hvars heq))] at hj'
      · rintro ⟨hc, hrest⟩ j hj
        by_cases hji : j = i
        · subst hji; simpa using hc
        · rw [Function.update_of_ne (fun heq => hji (hvars heq))]
          exact hrest j (by simp [hji, hj])
    have henv_eq :
        (fun v =>
          match is.find? (fun j => decide (vars j = v)) with
          | some j => b j
          | none => Function.update env (vars i) (b i) v) =
        (fun v =>
          match (i :: is).find? (fun j => decide (vars j = v)) with
          | some j => b j
          | none => env v) := by
      funext v
      by_cases hv : vars i = v
      · subst hv
        have hnone : is.find? (fun j => decide (vars j = vars i)) = none := by
          rw [List.find?_eq_none]
          intro j hj
          simp only [decide_eq_true_eq]
          intro heq
          exact hl.1 (hvars heq ▸ hj)
        simp [hnone]
      · simp [hv, Function.update_of_ne (Ne.symm hv)]
    by_cases hrest : ∀ j : Fin m, j ∉ i :: is → env (vars j) = b j
    · cases hbi : b i
      · have ht : ¬(∀ j : Fin m, j ∉ is → Function.update env (vars i) true (vars j) = b j) := by
          rw [hcond]; simp [hbi]
        have hf : ∀ j : Fin m, j ∉ is → Function.update env (vars i) false (vars j) = b j := by
          rw [hcond]; exact ⟨hbi.symm, hrest⟩
        rw [ite_eq_left hf, ite_eq_right ht, ite_eq_left hrest, add_zero, ← hbi]
        exact congrArg (fun e => amp.eval e) henv_eq
      · have hf : ¬(∀ j : Fin m, j ∉ is → Function.update env (vars i) false (vars j) = b j) := by
          rw [hcond]; simp [hbi]
        have ht : ∀ j : Fin m, j ∉ is → Function.update env (vars i) true (vars j) = b j := by
          rw [hcond]; exact ⟨hbi.symm, hrest⟩
        rw [ite_eq_right hf, ite_eq_left ht, ite_eq_left hrest, zero_add, ← hbi]
        exact congrArg (fun e => amp.eval e) henv_eq
    · have hf : ¬(∀ j : Fin m, j ∉ is → Function.update env (vars i) false (vars j) = b j) := by
        rw [hcond]; exact fun h => hrest h.2
      have ht : ¬(∀ j : Fin m, j ∉ is → Function.update env (vars i) true (vars j) = b j) := by
        rw [hcond]; exact fun h => hrest h.2
      rw [ite_eq_right hf, ite_eq_right ht, ite_eq_right hrest, add_zero]

/-- Evaluating `normalFormWith vars coeff` yields `coeff` whenever `vars` is injective. -/
theorem eval_normalFormWith {R : Type*} [CommRing R] {n : ℕ} {vars : Fin n → ℕ}
    (hvars : Function.Injective vars) (coeff : (Fin n → Bool) → R) (env : ℕ → Bool) :
    (normalFormWith vars coeff).eval env = coeff := by
  funext b
  rw [eval, normalFormWith, evalAux_var_ket_list (List.finRange n) (List.nodup_finRange n)
    vars hvars]
  have hall : ∀ i : Fin n, i ∉ List.finRange n → env (vars i) = b i :=
    fun i hi => (hi (List.mem_finRange i)).elim
  rw [ite_eq_left hall, RExpr.eval_normalForm]
  congr 1
  funext i
  cases hfind : (List.finRange n).find? (fun j => decide (vars j = vars i)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp at hnone
  | some j =>
    have hsome := List.find?_some hfind
    simp only [decide_eq_true_eq] at hsome
    rw [hvars hsome]

/-- `normalFormWith vars coeff` is closed. -/
theorem isClosed_normalFormWith {R : Type*} [One R] {n : ℕ} (vars : Fin n → ℕ)
    (coeff : (Fin n → Bool) → R) : (normalFormWith vars coeff).IsClosed := by
  rw [IsClosed, fv, Finset.sdiff_eq_empty_iff_subset]
  intro v hv
  simp only [normalFormWith, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
  simp only [bodyFv, normalFormWith, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    BoolExpr.fv_var, Finset.mem_singleton, true_and] at hv
  rcases hv with hamp | ⟨i, rfl⟩
  · have := RExpr.fv_normalForm_subset vars coeff hamp
    simpa using this
  · exact ⟨i, rfl⟩

/-- `normalForm coeff` is closed. -/
theorem isClosed_normalForm {R : Type*} [One R] {n : ℕ} (coeff : (Fin n → Bool) → R) :
    (normalForm coeff).IsClosed :=
  isClosed_normalFormWith Fin.val coeff

/-- Evaluating the canonical normal form `normalForm coeff` recovers `coeff`. -/
@[simp] theorem denote_normalForm {R : Type*} [CommRing R] {n : ℕ}
    (coeff : (Fin n → Bool) → R) : (normalForm coeff).denote = coeff :=
  eval_normalFormWith Fin.val_injective coeff (fun _ => false)

/-- Evaluating `normalFormWith vars coeff` recovers `coeff` whenever `vars` is injective. -/
theorem denote_normalFormWith {R : Type*} [CommRing R] {n : ℕ} {vars : Fin n → ℕ}
    (hvars : Function.Injective vars) (coeff : (Fin n → Bool) → R) :
    (normalFormWith vars coeff).denote = coeff :=
  eval_normalFormWith hvars coeff (fun _ => false)

end UnbalancedSOP

/-- **Proposition 3.3 (Universality, `main.tex:350-352`)**:
Any linear operator `A : R^{2^n} →ₗ[R] R^{2^m}` over a commutative ring `R` can be
expressed as an unbalanced sum-over-paths `Ψ` over `R` with input variables
`0, ..., n - 1` (constructed directly as in `main.tex:345-347`). -/
theorem unbalanced_universality {R : Type*} [CommRing R] {n m : ℕ}
    (A : ((Fin n → Bool) → R) →ₗ[R] ((Fin m → Bool) → R)) :
    ∃ Ψ : UnbalancedSOP R m,
      Ψ.fv ⊆ Finset.univ.image (Fin.val : Fin n → ℕ) ∧
      Ψ.toLinearMap (Fin.val : Fin n → ℕ) = A := by
  let coeff : (Fin (n + m) → Bool) → R := fun z =>
    A (Pi.single (fun i : Fin n => z (Fin.castAdd m i)) 1)
      (fun j : Fin m => z (Fin.natAdd n j))
  let outVars : Fin m → ℕ := fun j => n + j.val
  let Ψ : UnbalancedSOP R m :=
    ⟨(List.finRange m).map outVars,
     RExpr.normalForm (Fin.val : Fin (n + m) → ℕ) coeff,
     fun j => .var (outVars j)⟩
  have hout_inj : Function.Injective outVars := fun j₁ j₂ h =>
    Fin.ext (Nat.add_left_cancel h)
  refine ⟨Ψ, ?_, ?_⟩
  · intro v hv
    simp only [UnbalancedSOP.fv, UnbalancedSOP.bodyFv, Ψ, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, BoolExpr.fv_var, Finset.mem_singleton, true_and,
      List.mem_toFinset, List.mem_map, List.mem_finRange] at hv
    rcases hv with ⟨hamp | ⟨j, rfl⟩, hnot⟩
    · have hmem := RExpr.fv_normalForm_subset (Fin.val : Fin (n + m) → ℕ) coeff hamp
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem ⊢
      rcases hmem with ⟨k, rfl⟩
      by_cases hkn : k.val < n
      · exact ⟨⟨k.val, hkn⟩, rfl⟩
      · exfalso
        apply hnot
        refine ⟨⟨k.val - n, by omega⟩, ?_⟩
        simp only [outVars]
        omega
    · exact (hnot ⟨j, rfl⟩).elim
  · ext v b
    have hbasis : ∀ x : Fin n → Bool,
        Ψ.eval (UnbalancedSOP.inputEnv (Fin.val : Fin n → ℕ) x) b =
          A (Pi.single x 1) b := by
      intro x
      rw [UnbalancedSOP.eval]
      dsimp only [Ψ]
      rw [UnbalancedSOP.evalAux_var_ket_list (List.finRange m) (List.nodup_finRange m)
        outVars hout_inj]
      have hall : ∀ j : Fin m, j ∉ List.finRange m →
          UnbalancedSOP.inputEnv (Fin.val : Fin n → ℕ) x (outVars j) = b j :=
        fun j hj => (hj (List.mem_finRange j)).elim
      rw [ite_eq_left hall, RExpr.eval_normalForm]
      have harg :
          (fun k : Fin (n + m) =>
            match (List.finRange m).find? (fun j => decide (outVars j = k.val)) with
            | some j => b j
            | none => UnbalancedSOP.inputEnv (Fin.val : Fin n → ℕ) x k.val) =
          Fin.append x b := by
        funext k
        by_cases hkn : k.val < n
        · have hk : k = Fin.castAdd m ⟨k.val, hkn⟩ := Fin.ext rfl
          have hnone : (List.finRange m).find? (fun j => decide (outVars j = k.val)) = none := by
            rw [List.find?_eq_none]
            intro j _
            simp only [decide_eq_true_eq, outVars]
            omega
          rw [hnone, hk]
          simp only [Fin.append_left]
          exact UnbalancedSOP.inputEnv_apply Fin.val_injective x ⟨k.val, hkn⟩
        · have hkm : k.val - n < m := by omega
          let j₀ : Fin m := ⟨k.val - n, hkm⟩
          have hk : k = Fin.natAdd n j₀ := Fin.ext (by dsimp [j₀]; omega)
          have hfind :
              (List.finRange m).find? (fun j => decide (outVars j = k.val)) = some j₀ := by
            cases hf : (List.finRange m).find? (fun j => decide (outVars j = k.val)) with
            | none =>
              have hnone := List.find?_eq_none.mp hf j₀ (List.mem_finRange j₀)
              simp only [decide_eq_true_eq, outVars, j₀] at hnone
              omega
            | some j =>
              have hsome := List.find?_some hf
              simp only [decide_eq_true_eq] at hsome
              congr 1
              apply hout_inj
              rw [hsome]
              dsimp [outVars, j₀]
              omega
          rw [hfind, hk, Fin.append_right]
      refine (congrArg coeff harg).trans ?_
      dsimp only [coeff]
      have hleft : (fun i : Fin n => Fin.append x b (Fin.castAdd m i)) = x := by
        funext i; exact Fin.append_left x b i
      have hright : (fun j : Fin m => Fin.append x b (Fin.natAdd n j)) = b := by
        funext j; exact Fin.append_right x b j
      rw [hleft, hright]
    have hv : v = ∑ x : Fin n → Bool, v x • Pi.single x (1 : R) := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp only [UnbalancedSOP.toLinearMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbasis]

/-- **Proposition 3.8 (`prop:unique`, `main.tex:402-404`)**:
Every vector `Ψ : (Fin n → Bool) → R` in `R^{2^n}` has a unique normal form. -/
theorem unique_normal_form {R : Type*} [CommRing R] {n : ℕ} (Ψ : (Fin n → Bool) → R) :
    ∃! S : UnbalancedSOP R n, S.IsNormalForm ∧ S.denote = Ψ := by
  refine ⟨UnbalancedSOP.normalForm Ψ, ⟨⟨Ψ, rfl⟩, UnbalancedSOP.denote_normalForm Ψ⟩, ?_⟩
  rintro S ⟨⟨coeff, rfl⟩, hden⟩
  rw [UnbalancedSOP.denote_normalForm] at hden
  rw [hden]

/-- Normal form coefficients are uniquely determined for any injective variable tuple. -/
theorem normalFormWith_coeff_unique {R : Type*} [CommRing R] {n : ℕ} {vars : Fin n → ℕ}
    (hvars : Function.Injective vars) {c₁ c₂ : (Fin n → Bool) → R}
    (h : (UnbalancedSOP.normalFormWith vars c₁).denote =
      (UnbalancedSOP.normalFormWith vars c₂).denote) : c₁ = c₂ := by
  simpa [UnbalancedSOP.denote_normalFormWith hvars] using h

/-- Equational theory `≡_ℛ` for unbalanced sums over a commutative ring `R`
(`fig:rewrite` / `fig:seqs`, `main.tex:472-485`), combining `BoolEquiv`,
`RExprEquiv`, bound-variable structural rules, Rules `(H)` and `(S)`, and
sum/amplitude congruences (`main.tex:238-241`). -/
inductive REquiv {R : Type*} [CommRing R] {n : ℕ} :
    UnbalancedSOP R n → UnbalancedSOP R n → Prop where
  /-- Reflexivity. -/
  | refl (Ψ : UnbalancedSOP R n) : REquiv Ψ Ψ
  /-- Symmetry. -/
  | symm {Ψ Φ : UnbalancedSOP R n} : REquiv Ψ Φ → REquiv Φ Ψ
  /-- Transitivity. -/
  | trans {Ψ Φ Χ : UnbalancedSOP R n} : REquiv Ψ Φ → REquiv Φ Χ → REquiv Ψ Χ
  /-- Congruence for `RExprEquiv` in the amplitude. -/
  | amp_congr (ys : List ℕ) {r₁ r₂ : RExpr R} (h : RExprEquiv r₁ r₂) (ket : Fin n → BoolExpr) :
      REquiv ⟨ys, r₁, ket⟩ ⟨ys, r₂, ket⟩
  /-- Congruence for `BoolEquiv` in the output ket. -/
  | ket_congr (ys : List ℕ) (r : RExpr R) {ket₁ ket₂ : Fin n → BoolExpr}
      (h : ∀ i, BoolEquiv (ket₁ i) (ket₂ i)) :
      REquiv ⟨ys, r, ket₁⟩ ⟨ys, r, ket₂⟩
  /-- Congruence under binding a summation variable (`main.tex:240`). -/
  | sumVar_congr (y : ℕ) {Ψ Φ : UnbalancedSOP R n} :
      REquiv Ψ Φ → REquiv (Ψ.sumVar y) (Φ.sumVar y)
  /-- Congruence under multiplying by a capture-free amplitude (`main.tex:240`). -/
  | mulAmp_congr (s : RExpr R) {Ψ Φ : UnbalancedSOP R n}
      (hΨ : Disjoint s.fv Ψ.boundVars.toFinset)
      (hΦ : Disjoint s.fv Φ.boundVars.toFinset) :
      REquiv Ψ Φ → REquiv (Ψ.mulAmp s) (Φ.mulAmp s)
  /-- Commutativity of adjacent summed variables (`main.tex:512`). -/
  | swap_bound (x y : ℕ) (ys : List ℕ) (r : RExpr R) (ket : Fin n → BoolExpr) :
      REquiv ⟨x :: y :: ys, r, ket⟩ ⟨y :: x :: ys, r, ket⟩
  /-- Alpha-renaming of a bound variable `x` to a fresh variable `y`. -/
  | alpha_rename (x y : ℕ) (ys : List ℕ) (r : RExpr R) (ket : Fin n → BoolExpr)
      (hx : x ∉ ys) (hy : y ∉ (UnbalancedSOP.mk ys r ket).allVars) :
      REquiv ⟨x :: ys, r, ket⟩
        ⟨y :: ys, r.subst x (.var y), fun i => (ket i).subst x (.var y)⟩
  /-- **Rule `(H)`** (`eq:iu`, `main.tex:474`):
  `∑_{x,y} (-1)^{y(x ⊕ f)} |Ψ(x)⟩ ≡ 2 |Ψ(f)⟩`. -/
  | ruleH (x y : ℕ) (f : BoolExpr) (Ψ : UnbalancedSOP R n)
      (hxy : x ≠ y) (hfx : x ∉ f.fv) (hfy : y ∉ f.fv)
      (hyΨ : y ∉ Ψ.allVars) (hxΨ : x ∉ Ψ.boundVars)
      (hfΨ : Disjoint f.fv Ψ.boundVars.toFinset) :
      REquiv
        ⟨x :: y :: Ψ.boundVars,
         .mul (.pow (.const (-1)) (.mul (.var y) (.xor (.var x) f))) Ψ.amp,
         Ψ.ket⟩
        ⟨Ψ.boundVars,
         .mul (.const 2) (Ψ.amp.subst x f),
         fun i => (Ψ.ket i).subst x f⟩
  /-- **Rule `(S)`** (`eq:s`, `main.tex:476`):
  `∑_y r(y) |Ψ⟩ ≡ (r(0) + r(1)) |Ψ⟩`. -/
  | ruleS (y : ℕ) (r : RExpr R) (Ψ : UnbalancedSOP R n)
      (hyΨ : y ∉ Ψ.allVars) (hrΨ : Disjoint r.fv Ψ.boundVars.toFinset) :
      REquiv
        ⟨y :: Ψ.boundVars, .mul r Ψ.amp, Ψ.ket⟩
        ⟨Ψ.boundVars, .mul (.add (r.subst y .zero) (r.subst y .one)) Ψ.amp, Ψ.ket⟩

namespace REquiv

private theorem evalAux_amp_congr {R : Type*} [CommRing R] {n : ℕ} (ys : List ℕ)
    {r₁ r₂ : RExpr R} (h : ∀ env, r₁.eval env = r₂.eval env) (ket : Fin n → BoolExpr)
    (env : ℕ → Bool) :
    UnbalancedSOP.evalAux ys r₁ ket env = UnbalancedSOP.evalAux ys r₂ ket env := by
  induction ys generalizing env with
  | nil =>
    funext b
    simp [h env]
  | cons y ys ih =>
    funext b
    simp only [UnbalancedSOP.evalAux_cons, ih]

private theorem evalAux_ket_congr {R : Type*} [CommRing R] {n : ℕ} (ys : List ℕ)
    (r : RExpr R) {ket₁ ket₂ : Fin n → BoolExpr}
    (h : ∀ i env, (ket₁ i).eval env = (ket₂ i).eval env) (env : ℕ → Bool) :
    UnbalancedSOP.evalAux ys r ket₁ env = UnbalancedSOP.evalAux ys r ket₂ env := by
  induction ys generalizing env with
  | nil =>
    funext b
    simp only [UnbalancedSOP.evalAux_nil]
    have hkeq : (fun i => (ket₁ i).eval env) = (fun i => (ket₂ i).eval env) :=
      funext fun i => h i env
    rw [hkeq]
  | cons y ys ih =>
    funext b
    simp only [UnbalancedSOP.evalAux_cons, ih]

/-- Soundness of `REquiv`: equivalent unbalanced sums denote the exact same function
of free variable assignments over any commutative ring `R`. -/
theorem sound {R : Type*} [CommRing R] {n : ℕ} {Ψ Φ : UnbalancedSOP R n}
    (h : REquiv Ψ Φ) (env : ℕ → Bool) : Ψ.eval env = Φ.eval env := by
  induction h generalizing env with
  | refl => rfl
  | symm _ ih => exact (ih env).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ env).trans (ih₂ env)
  | amp_congr ys hr ket =>
    exact evalAux_amp_congr ys (fun e => hr.sound e) ket env
  | ket_congr ys r hket =>
    exact evalAux_ket_congr ys r (fun i e => (hket i).sound e) env
  | sumVar_congr y _ ih =>
    funext b
    simp only [UnbalancedSOP.eval_sumVar, ih]
  | mulAmp_congr s hΨ hΦ _ ih =>
    funext b
    simp only [UnbalancedSOP.eval_mulAmp _ _ hΨ, UnbalancedSOP.eval_mulAmp _ _ hΦ, ih]
  | swap_bound x y ys r ket =>
    funext b
    exact UnbalancedSOP.evalAux_swap x y ys r ket env b
  | alpha_rename x y ys r ket hx hy =>
    funext b
    have hyb : y ∉ ys := fun hmem => hy (by simp [UnbalancedSOP.allVars, hmem])
    have hyfv : y ∉ (UnbalancedSOP.mk ys r ket).fv := by
      intro hmem
      apply hy
      simp only [UnbalancedSOP.fv, Finset.mem_sdiff] at hmem
      simp [UnbalancedSOP.allVars, hmem.1]
    have hdisj : Disjoint (BoolExpr.var y).fv ys.toFinset := by
      simp [hyb]
    simp only [UnbalancedSOP.eval, UnbalancedSOP.evalAux_cons]
    have hstep (c : Bool) :
        UnbalancedSOP.evalAux ys (r.subst x (.var y)) (fun i => (ket i).subst x (.var y))
          (Function.update env y c) b =
        UnbalancedSOP.evalAux ys r ket (Function.update env x c) b := by
      rw [UnbalancedSOP.evalAux_subst ys r ket x (.var y) hx hdisj]
      simp only [BoolExpr.eval_var, Function.update_self]
      have hcongr := UnbalancedSOP.evalAux_congr ys r ket
        (env₁ := Function.update (Function.update env y c) x c)
        (env₂ := Function.update env x c)
      apply congrFun (hcongr fun v hv => ?_) b
      by_cases hvx : v = x
      · subst hvx; simp
      · have hvy : v ≠ y := fun heq =>
          hyfv (by simpa [UnbalancedSOP.fv, UnbalancedSOP.bodyFv, heq] using hv)
        simp [Function.update_of_ne hvx, Function.update_of_ne hvy]
    rw [hstep false, hstep true]
  | ruleH x y f Ψ hxy hfx hfy hyΨ hxΨ hfΨ =>
    funext b
    simp only [UnbalancedSOP.eval, UnbalancedSOP.evalAux_cons]
    have hdisj : Disjoint (RExpr.pow (.const (-1 : R))
        (.mul (.var y) (.xor (.var x) f))).fv Ψ.boundVars.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv hvb
      simp only [RExpr.fv_pow, RExpr.fv_const, Finset.empty_union, BoolExpr.fv_mul,
        BoolExpr.fv_var, BoolExpr.fv_xor, Finset.mem_union, Finset.mem_singleton] at hv
      rw [List.mem_toFinset] at hvb
      rcases hv with rfl | rfl | hvf
      · exact hyΨ (by simp [UnbalancedSOP.allVars, hvb])
      · exact hxΨ hvb
      · exact Finset.disjoint_left.mp hfΨ hvf (by simpa using hvb)
    have hmul_c : Disjoint (RExpr.const (2 : R)).fv Ψ.boundVars.toFinset := by simp
    rw [UnbalancedSOP.evalAux_mul_left _ _ _ _ hdisj,
      UnbalancedSOP.evalAux_mul_left _ _ _ _ hdisj,
      UnbalancedSOP.evalAux_mul_left _ _ _ _ hdisj,
      UnbalancedSOP.evalAux_mul_left _ _ _ _ hdisj,
      UnbalancedSOP.evalAux_mul_left _ _ _ _ hmul_c,
      UnbalancedSOP.evalAux_subst Ψ.boundVars Ψ.amp Ψ.ket x f hxΨ hfΨ]
    have hyfv : y ∉ Ψ.fv := fun hmem => by
      apply hyΨ
      simp only [UnbalancedSOP.fv, Finset.mem_sdiff] at hmem
      simp [UnbalancedSOP.allVars, hmem.1]
    have hdrop (cx cy : Bool) :
        UnbalancedSOP.evalAux Ψ.boundVars Ψ.amp Ψ.ket
          (Function.update (Function.update env x cx) y cy) b =
        UnbalancedSOP.evalAux Ψ.boundVars Ψ.amp Ψ.ket (Function.update env x cx) b := by
      have hc := UnbalancedSOP.evalAux_congr Ψ.boundVars Ψ.amp Ψ.ket
        (env₁ := Function.update (Function.update env x cx) y cy)
        (env₂ := Function.update env x cx) fun v hv => by
        have hvy : v ≠ y := fun heq =>
          hyfv (by simpa [UnbalancedSOP.fv, UnbalancedSOP.bodyFv, heq] using hv)
        simp [Function.update_of_ne hvy]
      exact congrFun hc b
    rw [hdrop false false, hdrop false true, hdrop true false, hdrop true true]
    simp only [RExpr.eval_pow, RExpr.eval_const, BoolExpr.eval_mul, BoolExpr.eval_var,
      BoolExpr.eval_xor, Function.update_self, Function.update_of_ne hxy,
      BoolExpr.eval_update_of_notMem hfy, BoolExpr.eval_update_of_notMem hfx]
    cases hf : f.eval env <;> simp <;> ring
  | ruleS y r Ψ hyΨ hrΨ =>
    funext b
    simp only [UnbalancedSOP.eval, UnbalancedSOP.evalAux_cons]
    have hsub_disj : Disjoint (RExpr.add (r.subst y .zero) (r.subst y .one)).fv
        Ψ.boundVars.toFinset := by
      rw [Finset.disjoint_left]
      intro v hv hvb
      simp only [RExpr.fv_add, Finset.mem_union] at hv
      have hv' : v ∈ r.fv := by
        rcases hv with h0 | h1
        · have := RExpr.fv_subst_subset y .zero r h0
          simp only [BoolExpr.fv_zero, Finset.union_empty, Finset.mem_erase] at this
          exact this.2
        · have := RExpr.fv_subst_subset y .one r h1
          simp only [BoolExpr.fv_one, Finset.union_empty, Finset.mem_erase] at this
          exact this.2
      exact Finset.disjoint_left.mp hrΨ hv' hvb
    rw [UnbalancedSOP.evalAux_mul_left _ _ _ _ hrΨ,
      UnbalancedSOP.evalAux_mul_left _ _ _ _ hrΨ,
      UnbalancedSOP.evalAux_mul_left _ _ _ _ hsub_disj]
    have hyfv : y ∉ Ψ.fv := fun hmem => by
      apply hyΨ
      simp only [UnbalancedSOP.fv, Finset.mem_sdiff] at hmem
      simp [UnbalancedSOP.allVars, hmem.1]
    have hdrop (c : Bool) :
        UnbalancedSOP.evalAux Ψ.boundVars Ψ.amp Ψ.ket (Function.update env y c) b =
        UnbalancedSOP.evalAux Ψ.boundVars Ψ.amp Ψ.ket env b := by
      have hc := UnbalancedSOP.evalAux_congr Ψ.boundVars Ψ.amp Ψ.ket
        (env₁ := Function.update env y c) (env₂ := env) fun v hv => by
        have hvy : v ≠ y := fun heq =>
          hyfv (by simpa [UnbalancedSOP.fv, UnbalancedSOP.bodyFv, heq] using hv)
        simp [Function.update_of_ne hvy]
      exact congrFun hc b
    rw [hdrop false, hdrop true]
    simp only [RExpr.eval_add, RExpr.eval_subst, BoolExpr.eval_zero, BoolExpr.eval_one]
    ring

/-- Soundness for closed unbalanced sums: `REquiv Ψ Φ → Ψ.denote = Φ.denote`. -/
theorem sound_denote {R : Type*} [CommRing R] {n : ℕ} {Ψ Φ : UnbalancedSOP R n}
    (h : REquiv Ψ Φ) : Ψ.denote = Φ.denote :=
  h.sound (fun _ => false)

/-- Permuting bound summation variables preserves `REquiv`. -/
theorem perm_bound {R : Type*} [CommRing R] {n : ℕ} {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (r : RExpr R) (ket : Fin n → BoolExpr) :
    REquiv ⟨l₁, r, ket⟩ ⟨l₂, r, ket⟩ := by
  induction hp with
  | nil => exact refl _
  | cons x _ ih => exact sumVar_congr x ih
  | swap x y l => exact swap_bound y x l r ket
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Wrapping a list of outer bound variables preserves `REquiv`. -/
theorem sumVars_congr {R : Type*} [CommRing R] {n : ℕ} (ws : List ℕ)
    {Ψ Φ : UnbalancedSOP R n} (h : REquiv Ψ Φ) :
    REquiv ⟨ws ++ Ψ.boundVars, Ψ.amp, Ψ.ket⟩ ⟨ws ++ Φ.boundVars, Φ.amp, Φ.ket⟩ := by
  induction ws with
  | nil => exact h
  | cons w ws ih => exact sumVar_congr w ih

end REquiv

end Papers.arxiv_2306_16369
