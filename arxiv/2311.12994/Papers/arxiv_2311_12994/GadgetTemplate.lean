module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Kilian Risse, "Sum-of-Squares
   Lower Bounds for the Minimum Circuit Size Problem", arXiv:2311.12994,
   https://arxiv.org/abs/2311.12994. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12994.Restrictions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parametric Circuit Templates for Determined and Independent Restrictions

This module constructs the local multilinear interpolation operator (`boolFuncOnPoly`) and the
compositional parametric symbolic circuit builder (`SymWire`, `SymOutSpec`, `SymCircuit`,
`SymProg`) used in Sections 4 and 5 of Per Austrin and Kilian Risse, *"Sum-of-Squares Lower Bounds
for the Minimum Circuit Size Problem"* (arXiv:2311.12994) to produce natural, `m`-independent,
`k`-determined variable substitutions with bounded active variable counts for both general
(Figure 1) and monotone slice (Figure 2) circuits.

## Main definitions

* `Papers.«arxiv-2311.12994».boolFuncOnPoly`: local multilinear Lagrange interpolant over a
  coordinate subset `S : Finset (Fin m)`.
* `Papers.«arxiv-2311.12994».SymWire`, `Papers.«arxiv-2311.12994».SymOutSpec`,
  `Papers.«arxiv-2311.12994».SymCircuit`: parametric size-`s` circuit template and induced variable
  substitution `SymCircuit.toSubst`.
* `Papers.«arxiv-2311.12994».SymProg`: topologically ordered gate-prefix builder with `snoc`,
  `appendProgram`, and monotone repeater padding `toSymCircuit`.

## Main results

* `Papers.«arxiv-2311.12994».boolFuncOnPoly_spec`: multilinearity, support bound, and Boolean
  evaluation of `boolFuncOnPoly`.
* `Papers.«arxiv-2311.12994».SymCircuit.restriction_spec`: certifies `IsNaturalSubst`,
  `IsMIndependent`, `IsKDetermined`, monotone compatibility, and active twin variable counts.
* `Papers.«arxiv-2311.12994».SymProg.snoc_invariants`,
  `Papers.«arxiv-2311.12994».SymProg.appendProgram_spec`,
  `Papers.«arxiv-2311.12994».SymProg.toSymCircuit_spec`: invariant preservation across building and
  padding steps.

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023, Sections 3–5.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.Circuits MvPolynomial PaperLib PaperLib.ProofComplexity

/-! ### Local Multilinear Polynomial Interpolation over `S : Finset (Fin m)` -/

/-- Multilinear polynomial in `ℝ[Fin m]` interpolating `h : (Fin m → Bool) → Bool` on
coordinates `S : Finset (Fin m)`. -/
noncomputable def boolFuncOnPoly {m : ℕ} (S : Finset (Fin m))
    (h : (Fin m → Bool) → Bool) : MvPolynomial (Fin m) ℝ :=
  ∑ a : S → Bool,
    if h (fun i ↦ if hi : i ∈ S then a ⟨i, hi⟩ else false) then
      ∏ i : S, (if a i then (X i.1 : MvPolynomial (Fin m) ℝ) else 1 - X i.1)
    else 0

/-- `boolFuncOnPoly S h` is multilinear, supported on `S`, and evaluates to `bReal (h β)` on every
`β : Fin m → Bool` whenever `h` depends only on `S`. -/
theorem boolFuncOnPoly_spec {m : ℕ} (S : Finset (Fin m)) {h : (Fin m → Bool) → Bool}
    (hdep : ∀ β₁ β₂ : Fin m → Bool, (∀ i ∈ S, β₁ i = β₂ i) → h β₁ = h β₂) :
    (∀ j : Fin m, (boolFuncOnPoly S h).degreeOf j ≤ 1) ∧
    (boolFuncOnPoly S h).vars ⊆ S ∧
    ∀ β : Fin m → Bool, eval (boolPoint ℝ β) (boolFuncOnPoly S h) = bReal (h β) := by
  classical
  have hlit_vars : ∀ (i : Fin m) (b : Bool),
      (if b then (X i : MvPolynomial (Fin m) ℝ) else 1 - X i).vars ⊆ {i} := fun i b ↦ by
    cases b
    · refine (vars_sub_le 1 (X i)).trans ?_
      rw [MvPolynomial.vars_one, Finset.empty_union]; exact vars_X_subset_singleton i
    · exact vars_X_subset_singleton i
  have hdeg0 : ∀ {q : MvPolynomial (Fin m) ℝ} {u : Fin m}, u ∉ q.vars → q.degreeOf u = 0 :=
    fun {q u} hnot ↦ by
      rw [degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun e he ↦
        (Nat.eq_zero_of_not_pos fun hp ↦
          hnot (mem_vars_of_mem_support he (Finsupp.mem_support_iff.mpr hp.ne'))).le
  have hprod : ∀ (T : Finset (Fin m)) (f : Fin m → Bool),
      (∀ j, (∏ i ∈ T, (if f i then (X i : MvPolynomial (Fin m) ℝ) else 1 - X i)).degreeOf j ≤ 1) ∧
      (∏ i ∈ T, (if f i then (X i : MvPolynomial (Fin m) ℝ) else 1 - X i)).vars ⊆ T := by
    intro T f
    induction T using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert x T hx ih =>
      rw [Finset.prod_insert hx]
      have hxv : (if f x then (X x : MvPolynomial (Fin m) ℝ) else 1 - X x).vars ⊆ {x} :=
        hlit_vars x (f x)
      have hv : ((if f x then (X x : MvPolynomial (Fin m) ℝ) else 1 - X x) *
          ∏ i ∈ T, (if f i then X i else 1 - X i)).vars ⊆ insert x T := by
        refine (vars_mul _ _).trans ((Finset.union_subset_union hxv ih.2).trans ?_)
        intro y hy
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hy ⊢
        exact hy
      refine ⟨fun j ↦ ?_, hv⟩
      refine (degreeOf_mul_le j _ _).trans ?_
      by_cases hjx : j = x
      · subst hjx
        have h0 : (∏ i ∈ T, (if f i then (X i : MvPolynomial (Fin m) ℝ) else 1 - X i)).degreeOf j
            = 0 := hdeg0 fun hm ↦ hx (ih.2 hm)
        have h1 : (if f j then (X j : MvPolynomial (Fin m) ℝ) else 1 - X j).degreeOf j ≤ 1 := by
          cases f j
          · exact (degreeOf_sub_le j 1 (X j)).trans
              (max_le (by simp) ((degreeOf_le_totalDegree _ _).trans (totalDegree_var_le _)))
          · exact (degreeOf_le_totalDegree _ _).trans (totalDegree_var_le _)
        omega
      · have h0 : (if f x then (X x : MvPolynomial (Fin m) ℝ) else 1 - X x).degreeOf j = 0 :=
          hdeg0 fun hm ↦ hjx (Finset.mem_singleton.mp (hxv hm))
        have h1 := ih.1 j
        omega
  have hprodS : ∀ a : S → Bool,
      (∏ i : S, (if a i then (X i.1 : MvPolynomial (Fin m) ℝ) else 1 - X i.1)) =
        ∏ i ∈ S, (if (if hi : i ∈ S then a ⟨i, hi⟩ else false) then X i else 1 - X i) := fun a ↦ by
    rw [← Finset.prod_attach S]
    refine Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  have hsum_ml : ∀ (U : Finset (S → Bool)),
      (∀ j, (∑ a ∈ U, if h (fun i ↦ if hi : i ∈ S then a ⟨i, hi⟩ else false) then
        ∏ i : S, (if a i then (X i.1 : MvPolynomial (Fin m) ℝ) else 1 - X i.1)
        else 0).degreeOf j ≤ 1) ∧
      (∑ a ∈ U, if h (fun i ↦ if hi : i ∈ S then a ⟨i, hi⟩ else false) then
        ∏ i : S, (if a i then (X i.1 : MvPolynomial (Fin m) ℝ) else 1 - X i.1)
        else 0).vars ⊆ S := fun U ↦ by
    induction U using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert a U ha ih =>
      rw [Finset.sum_insert ha]
      split_ifs
      · rw [hprodS a]
        have hp := hprod S (fun i ↦ if hi : i ∈ S then a ⟨i, hi⟩ else false)
        exact ⟨fun j ↦ (degreeOf_add_le j _ _).trans (max_le (hp.1 j) (ih.1 j)),
          (vars_add_subset _ _).trans (Finset.union_subset hp.2 ih.2)⟩
      · simpa using ih
  refine ⟨(hsum_ml Finset.univ).1, (hsum_ml Finset.univ).2, fun β ↦ ?_⟩
  simp only [boolFuncOnPoly, map_sum]
  let a₀ : S → Bool := fun i ↦ β i.1
  rw [Finset.sum_eq_single a₀]
  · have heq : h (fun i ↦ if hi : i ∈ S then a₀ ⟨i, hi⟩ else false) = h β :=
      hdep _ β fun i hi ↦ by simp [a₀, hi]
    rw [heq]
    split_ifs with hh
    · rw [map_prod, show bReal (h β) = 1 by simp [hh]]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      cases hb : β i.1 <;> simp [a₀, hb]
    · have hf : h β = false := Bool.eq_false_iff.mpr hh
      simp [hf]
  · intro a _ hne
    have hex : ∃ i : S, a i ≠ β i.1 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    split_ifs
    · rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      cases ha : a i₀ <;> cases hb : β i₀.1 <;> simp_all
    · simp
  · intro h0; exact (h0 (Finset.mem_univ a₀)).elim

/-! ### Parametric Symbolic Circuit Template `SymCircuit` and Compositional Builder `SymProg` -/

/-- Source of an input wire to gate `v` in a parametric circuit template over `m` free Boolean
parameters `y_0, …, y_{m-1}` (§4, §5). -/
inductive SymWire (n m deg : ℕ) : Type
  /-- Fixed Boolean constant `b`. -/
  | const (b : Bool)
  /-- Parameter literal `y_j` (`isNeg = false`) or `ȳ_j` (`isNeg = true`). -/
  | param (j : Fin m) (isNeg : Bool)
  /-- Circuit input variable `x_i`. -/
  | input (i : Fin n)
  /-- Output of earlier gate `u < deg`. -/
  | gate (u : Fin deg)

/-- Cast a `SymWire n m g₁` along `g₁ ≤ g₂`. -/
@[expose]
def SymWire.castLE {n m g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : SymWire n m g₁ → SymWire n m g₂
  | .const b => .const b
  | .param j isNeg => .param j isNeg
  | .input i => .input i
  | .gate u => .gate ⟨u.val, lt_of_lt_of_le u.isLt h⟩

theorem SymWire.castLE_const {n m g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (b : Bool) :
    (SymWire.const b : SymWire n m g₁).castLE h = .const b := rfl
theorem SymWire.castLE_param {n m g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (j : Fin m) (b : Bool) :
    (SymWire.param j b : SymWire n m g₁).castLE h = .param j b := rfl
theorem SymWire.castLE_input {n m g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (i : Fin n) :
    (SymWire.input i : SymWire n m g₁).castLE h = .input i := rfl
theorem SymWire.castLE_gate {n m g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (u : Fin g₁) :
    (SymWire.gate u : SymWire n m g₁).castLE h = .gate ⟨u.val, lt_of_lt_of_le u.isLt h⟩ := rfl
theorem SymWire.castLE_eq_match {n m g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (w : SymWire n m g₁) :
    w.castLE h = match w with
      | .const b => .const b | .param j isNeg => .param j isNeg
      | .input i => .input i | .gate u => .gate ⟨u.val, lt_of_lt_of_le u.isLt h⟩ := rfl

/-- Restriction rule assigned to the evaluation variable `Out_α(v)` of gate `v` on input `α`. -/
inductive SymOutSpec (m deg : ℕ) : Type
  /-- Fix `Out_α(v)` to the Boolean constant `b`. -/
  | const (b : Bool)
  /-- Substitute `Out_α(v)` with parameter literal `y_j` (`isNeg = false`) or `ȳ_j` (`true`). -/
  | param (j : Fin m) (isNeg : Bool)
  /-- Substitute `Out_α(v)` with the same restriction target as earlier gate `u < deg`. -/
  | copy (u : Fin deg)
  /-- Leave `Out_α(v)` as an unset active evaluation variable. -/
  | free

/-- Cast a `SymOutSpec m g₁` along `g₁ ≤ g₂`. -/
@[expose]
def SymOutSpec.castLE {m g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : SymOutSpec m g₁ → SymOutSpec m g₂
  | .const b => .const b
  | .param j isNeg => .param j isNeg
  | .copy u => .copy ⟨u.val, lt_of_lt_of_le u.isLt h⟩
  | .free => .free

/-- Boolean test whether a `SymOutSpec` leaves its evaluation variable unset (`.free`). -/
@[expose]
def SymOutSpec.isFree {m d : ℕ} : SymOutSpec m d → Bool
  | .free => true
  | _ => false

theorem SymOutSpec.isFree_free {m d : ℕ} : (SymOutSpec.free : SymOutSpec m d).isFree = true
    := rfl
theorem SymOutSpec.isFree_const {m d : ℕ} (b : Bool) :
    (SymOutSpec.const b : SymOutSpec m d).isFree = false := rfl
theorem SymOutSpec.isFree_param {m d : ℕ} (j : Fin m) (b : Bool) :
    (SymOutSpec.param j b : SymOutSpec m d).isFree = false := rfl
theorem SymOutSpec.isFree_copy {m d : ℕ} (u : Fin d) :
    (SymOutSpec.copy u : SymOutSpec m d).isFree = false := rfl
theorem SymOutSpec.isFree_eq_match {m d : ℕ} (sp : SymOutSpec m d) :
    sp.isFree = match sp with | .free => true | _ => false := rfl

/-- Instantiate a `SymWire` under parameter assignment `β : Fin m → Bool`. -/
def SymWire.toEnc {n m deg : ℕ} (β : Fin m → Bool) : SymWire n m deg → EncWire n deg
  | .const b => .const b
  | .param j isNeg => .const (if isNeg then !(β j) else β j)
  | .input i => .input i
  | .gate u => .gate u

/-- Parametric symbolic circuit of size `s` on `n` input bits and `m` unset structural parameter
variables `Y_j = ConstantValue(paramGate j, true)`, together with a sound per-input restriction
schedule `outSpec` for all evaluation variables (§4, §5). -/
structure SymCircuit (n m s : ℕ) : Type where
  /-- Operation at each gate `v : Fin s`. -/
  op : Fin s → EncGateOp
  /-- Input wires of each gate `v : Fin s`. -/
  wire : (v : Fin s) → Bool → SymWire n m v.val
  /-- Distinct gates whose wire-`2` `ConstantValue` variables form the unset set `Y`. -/
  paramGate : Fin m ↪ Fin s
  /-- Wire `2` of `paramGate j` reads the positive parameter `y_j` itself. -/
  paramGate_wire : ∀ j : Fin m, wire (paramGate j) true = .param j false
  /-- Evaluation-variable restriction schedule for each `(α, v)`. -/
  outSpec : BitString n → (v : Fin s) → SymOutSpec m v.val

/-- Instantiate `S : SymCircuit n m s` at `β : Fin m → Bool` as an `EncodedCircuit n s`. -/
@[expose]
def SymCircuit.inst {n m s : ℕ} (S : SymCircuit n m s) (β : Fin m → Bool) : EncodedCircuit n s where
  op := S.op
  wire v a := (S.wire v a).toEnc β

/-- The `m` unset structural variables `Y_j = ConstantValue(paramGate j, true)`. -/
@[expose]
def SymCircuit.paramVar {n m s : ℕ} (S : SymCircuit n m s) : Fin m ↪ CircuitVar n s where
  toFun j := .constVal (S.paramGate j) true
  inj' j₁ j₂ h := S.paramGate.injective (by injection h)

/-- Substitution image assigned by `S` to `Out_α(v)`, resolved by well-founded topological
recursion on `v.val`. -/
def SymCircuit.outTarget {n m s : ℕ} (S : SymCircuit n m s) (α : BitString n)
    (v : Fin s) : Bool ⊕ Lit (CircuitVar n s) :=
  match S.outSpec α v with
  | .const b => .inl b
  | .param j isNeg => .inr (S.paramVar j, isNeg)
  | .copy u => S.outTarget α ⟨u.val, u.isLt.trans v.isLt⟩
  | .free => .inr (Lit.pos (.outWire α v))
termination_by v.val
decreasing_by exact u.isLt

/-- Unfolding equation for `SymCircuit.outTarget`. -/
theorem SymCircuit.outTarget_eq {n m s : ℕ} (S : SymCircuit n m s) (α : BitString n) (v : Fin s) :
    S.outTarget α v = match S.outSpec α v with
      | .const b => .inl b
      | .param j isNeg => .inr (S.paramVar j, isNeg)
      | .copy u => S.outTarget α ⟨u.val, u.isLt.trans v.isLt⟩
      | .free => .inr (Lit.pos (.outWire α v)) := by
  conv_lhs => unfold outTarget
  rfl

/-- Full twin variable substitution `ρ : VarSubst (CircuitVar n s)` defined by `S`. -/
def SymCircuit.toSubst {n m s : ℕ} (S : SymCircuit n m s) : VarSubst (CircuitVar n s)
  | .isNeg v => .inl (decide (S.op v = .neg))
  | .isOr v => .inl (decide (S.op v = .or))
  | .isAnd v => .inl (decide (S.op v = .and))
  | .isFromConst v a => .inl (match S.wire v a with
      | .const _ => true | .param _ _ => true | _ => false)
  | .isFromInput v a => .inl (match S.wire v a with | .input _ => true | _ => false)
  | .isFromGate v a => .inl (match S.wire v a with | .gate _ => true | _ => false)
  | .constVal v a => match S.wire v a with
      | .const b => .inl b
      | .param j isNeg => .inr (S.paramVar j, isNeg)
      | _ => .inl false
  | .isInput v a i => .inl (match S.wire v a with
      | .input j => decide (i = j) | _ => decide (i.val = 0))
  | .isGate v a u => .inl (match S.wire v a with
      | .gate u' => decide (u = u') | _ => decide (u.val = 0))
  | .outWire α v => S.outTarget α v
  | .inWire α v a => match S.wire v a with
      | .const b => .inl b
      | .param j isNeg => .inr (S.paramVar j, isNeg)
      | .input i => .inl (α i)
      | .gate u => S.outTarget α ⟨u.val, u.isLt.trans v.isLt⟩

/-- Soundness of `S.outSpec`: every non-`.free` evaluation rule agrees with `(S.inst β).evalGate`
for all parameter assignments `β : Fin m → Bool`. -/
def SymCircuit.SpecSound {n m s : ℕ} (S : SymCircuit n m s) : Prop :=
  ∀ (β : Fin m → Bool) (α : BitString n) (v : Fin s),
    match S.outSpec α v with
    | .const b => (S.inst β).evalGate α v = b
    | .param j isNeg => (S.inst β).evalGate α v = (if isNeg then !(β j) else β j)
    | .copy u => (S.inst β).evalGate α v = (S.inst β).evalGate α ⟨u.val, u.isLt.trans v.isLt⟩
    | .free => True

/-- Active unset variables `{Y_j | j < m} ∪ {Out_α(v) | outSpec α v = .free}` of `S.toSubst`. -/
noncomputable def SymCircuit.activeSet {n m s : ℕ} (S : SymCircuit n m s) :
    Finset (CircuitVar n s) :=
  (Finset.univ.image S.paramVar) ∪
    (Finset.univ.filter fun p : BitString n × Fin s ↦ (S.outSpec p.1 p.2).isFree = true).image
      (fun p ↦ CircuitVar.outWire p.1 p.2)

/-- Count of `.free` evaluation variables `Out_α(v)` in `S`. -/
def SymCircuit.freeCount {n m s : ℕ} (S : SymCircuit n m s) : ℕ :=
  (Finset.univ.filter fun p : BitString n × Fin s ↦ (S.outSpec p.1 p.2).isFree = true).card

/-- Automatic coordinate dependency set of wire `a` of gate `v` on input `α`, given per-gate
output dependency sets `deps : BitString n → Fin s → Finset (Fin m)`. -/
@[expose]
def SymCircuit.wireDeps {n m s : ℕ} (S : SymCircuit n m s)
    (deps : BitString n → Fin s → Finset (Fin m)) (α : BitString n) (v : Fin s)
    (a : Bool) : Finset (Fin m) :=
  match S.wire v a with
  | .const _ => ∅
  | .param j _ => {j}
  | .input _ => ∅
  | .gate u => deps α ⟨u.val, u.isLt.trans v.isLt⟩

/-- Master certification theorem for `S : SymCircuit n m s`: if `1 ≤ s`, `1 ≤ k`, `S.SpecSound`,
and each gate output `(α, v)` depends only on `deps α v : Finset (Fin m)` with
`(deps α v).card ≤ k`, then `ρ = S.toSubst` is natural, `m`-independent, `k`-determined (with
explicit `gout` and `gin`), monotone-compatible when `∀ v, S.op v ≠ .neg`, and satisfies the exact
active-variable hypotheses of the Atserias–Hakoniemi trade-off with `|U| ≤ m + S.freeCount`. -/
theorem SymCircuit.restriction_spec {n m s k : ℕ} (S : SymCircuit n m s) (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hsound : S.SpecSound) (deps : BitString n → Fin s → Finset (Fin m))
    (hcard : ∀ α v, (deps α v).card ≤ k)
    (hdep_out : ∀ α v (β₁ β₂ : Fin m → Bool),
      (∀ i ∈ deps α v, β₁ i = β₂ i) → (S.inst β₁).evalGate α v = (S.inst β₂).evalGate α v) :
    let ρ := S.toSubst
    let Y := S.paramVar
    let gout : Fin s → BitString n → MvPolynomial (Fin m) ℝ :=
      fun v α ↦ boolFuncOnPoly (deps α v) fun β ↦ (S.inst β).evalGate α v
    let gin : Fin s → BitString n → Bool → MvPolynomial (Fin m) ℝ :=
      fun v α a ↦ boolFuncOnPoly (S.wireDeps deps α v a) fun β ↦ (S.inst β).evalWire α v a
    IsNaturalSubst ρ ∧
    IsMIndependent ρ Y ∧
    IsKDetermined ρ k Y gout gin ∧
    ((∀ v, S.op v ≠ .neg) → ρ.comp (monotoneSubst n s) = ρ ∧
      IsMonotoneMIndependent ρ Y ∧ IsMonotoneKDetermined ρ k Y gout gin) ∧
    S.activeSet.card ≤ m + S.freeCount ∧
    (∀ f : BitString n → Bool,
      (∀ p ∈ ρ.restrict (circuitFormula s f), ∀ l ∈ p.vars, l.1 ∈ S.activeSet) ∧
      (∀ u ∈ S.activeSet, ∀ b : Bool, boolAxiom ℝ (u, b) ∈ ρ.restrict (circuitFormula s f)) ∧
      (∀ p ∈ ρ.restrict (circuitFormula s f), p.totalDegree ≤ 3)) := by
  classical
  intro ρ Y gout gin
  have hY : ∀ i : Fin m, (Y i).isStructure = true ∧ ρ (Y i) = .inr (Lit.pos (Y i)) := fun i ↦ by
    refine ⟨rfl, ?_⟩
    change S.toSubst (.constVal (S.paramGate i) true) = .inr (S.paramVar i, false)
    simp only [toSubst, S.paramGate_wire i]
  have hunset : UnsetStructVars ρ Y := ⟨hY, fun w hw ↦ by
    cases w with
    | constVal v a =>
      dsimp only [ρ, toSubst]
      cases S.wire v a with
      | const b => exact .inl ⟨b, rfl⟩
      | param j isNeg => exact .inr ⟨j, isNeg, rfl⟩
      | input _ => exact .inl ⟨false, rfl⟩
      | gate _ => exact .inl ⟨false, rfl⟩
    | outWire _ _ => simp [CircuitVar.isStructure_eq_match] at hw
    | inWire _ _ _ => simp [CircuitVar.isStructure_eq_match] at hw
    | _ => exact .inl ⟨_, rfl⟩⟩
  have hnat : IsNaturalSubst ρ := fun w l hw hrw ↦ by
    rcases hunset.2 w hw with ⟨b, hb⟩ | ⟨i, isNeg, hi⟩
    · rw [hb] at hrw; cases hrw
    · rw [hi] at hrw; injection hrw with hl; subst hl; rfl
  -- Any `σ'` obtained as `ρ.evalBool σ` satisfying `circuitFormula s T` has exact gate/wire evals
  -- matching `(S.inst (σ ∘ Y))`!
  have hdecode : ∀ (T : BitString n → Bool) (σ : CircuitVar n s → Bool),
      SatisfiesTwin (circuitFormula s T) (ρ.evalBool σ) →
      let β := σ ∘ Y
      (∀ α v, ρ.evalBool σ (.outWire α v) = (S.inst β).evalGate α v) ∧
      (∀ α v a, ρ.evalBool σ (.inWire α v a) = (S.inst β).evalWire α v a) ∧
      T = (S.inst β).eval := by
    intro T σ hsat β
    have hin_step : ∀ α (v : Fin s) a,
        (∀ u : Fin v.val, ρ.evalBool σ (.outWire α ⟨u.val, u.isLt.trans v.isLt⟩) =
          (S.inst β).evalGate α ⟨u.val, u.isLt.trans v.isLt⟩) →
        ρ.evalBool σ (.inWire α v a) = (S.inst β).evalWire α v a := fun α v a ih ↦ by
      cases hw : S.wire v a with
      | const b => simp [ρ, toSubst, EncodedCircuit.evalWire_eq_match, inst, hw, SymWire.toEnc]
      | param j isNeg =>
        cases isNeg <;>
          simp [ρ, toSubst, Lit.evalBool_eq_ite, EncodedCircuit.evalWire_eq_match, inst, hw,
            SymWire.toEnc, β, Y]
      | input i => simp [ρ, toSubst, EncodedCircuit.evalWire_eq_match, inst, hw, SymWire.toEnc]
      | gate u =>
        have h1 : ρ.evalBool σ (.inWire α v a) =
          ρ.evalBool σ (.outWire α ⟨u.val, u.isLt.trans v.isLt⟩) := by
          simp [ρ, toSubst, TwinVarSubst.evalBool_eq_match, hw]
        have h2 : (S.inst β).evalWire α v a =
          (S.inst β).evalGate α ⟨u.val, u.isLt.trans v.isLt⟩ := by
          simp [EncodedCircuit.evalWire_eq_match, inst, hw, SymWire.toEnc]
        rw [h1, h2]; exact ih u
    have hout : ∀ α (t : ℕ) (ht : t < s),
        ρ.evalBool σ (.outWire α ⟨t, ht⟩) = (S.inst β).evalGate α ⟨t, ht⟩ := by
      intro α t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        set v : Fin s := ⟨t, ht⟩
        have hw : ∀ a, ρ.evalBool σ (.inWire α v a) = (S.inst β).evalWire α v a :=
          fun a ↦ hin_step α v a fun u ↦ ih u.val u.isLt (u.isLt.trans ht)
        rw [EncodedCircuit.evalGate_eq, ← hw false, ← hw true]
        have hE : ∀ p ∈ circuitEvalAxioms n s,
            eval (boolPoint ℝ (Lit.evalBool (ρ.evalBool σ))) p = 0 :=
          fun p hp ↦ hsat p (by simp [circuitFormula_eq_append, hp])
        dsimp only [inst]
        cases hop : S.op v with
        | neg =>
          have h := hE (cvar (.isNeg v) * (cvar (.outWire α v) - cbar (.inWire α v false))) <| by
            simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; left; right
            exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
              List.mem_map_of_mem (List.mem_finRange v)⟩
          have hneg : ρ.evalBool σ (.isNeg v) = true := by
            simp [ρ, toSubst, hop]
          simp only [map_mul, map_sub, eval_cvar, eval_cbar, hneg, bReal_true, one_mul] at h
          cases h1 : ρ.evalBool σ (.outWire α v) <;>
            cases h2 : ρ.evalBool σ (.inWire α v false) <;> simp_all [EncGateOp.eval_eq_match]
        | or =>
          have h := hE (cvar (.isOr v) * (cvar (.outWire α v) -
              (1 - cbar (.inWire α v false) * cbar (.inWire α v true)))) <| by
            simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; right
            exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
              List.mem_map_of_mem (List.mem_finRange v)⟩
          have hor : ρ.evalBool σ (.isOr v) = true := by
            simp [ρ, toSubst, hop]
          simp only [map_mul, map_sub, map_one, eval_cvar, eval_cbar, hor, bReal_true, one_mul] at h
          cases h1 : ρ.evalBool σ (.outWire α v) <;>
            cases h2 : ρ.evalBool σ (.inWire α v false) <;>
            cases h3 : ρ.evalBool σ (.inWire α v true) <;> simp_all [EncGateOp.eval_eq_match]
        | and =>
          have h := hE (cvar (.isAnd v) * (cvar (.outWire α v) -
              cvar (.inWire α v false) * cvar (.inWire α v true))) <| by
            simp only [circuitEvalAxioms_eq_append, List.mem_append]; right
            exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
              List.mem_map_of_mem (List.mem_finRange v)⟩
          have hand : ρ.evalBool σ (.isAnd v) = true := by
            simp [ρ, toSubst, hop]
          simp only [map_mul, map_sub, eval_cvar, hand, bReal_true, one_mul] at h
          cases h1 : ρ.evalBool σ (.outWire α v) <;>
            cases h2 : ρ.evalBool σ (.inWire α v false) <;>
            cases h3 : ρ.evalBool σ (.inWire α v true) <;> simp_all [EncGateOp.eval_eq_match]
    have hout' : ∀ α (v : Fin s), ρ.evalBool σ (.outWire α v) = (S.inst β).evalGate α v :=
      fun α v ↦ hout α v.val v.isLt
    refine ⟨hout', fun α v a ↦ hin_step α v a (fun _ ↦ hout' α _), funext fun α ↦ ?_⟩
    have hO := hsat (cvar (.outWire α ⟨s - 1, by omega⟩) - boolConst (T α)) <| by
      simp only [circuitFormula_eq_append, List.mem_append]; left; right
      simp only [circuitOutputAxioms_eq_dite, show 0 < s by omega, ↓reduceDIte]
      exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ α))
    simp only [map_sub, eval_cvar, eval_boolConst, hout', EncodedCircuit.eval_eq_dite,
      show 0 < s by omega, ↓reduceDIte] at hO ⊢
    cases h1 : T α <;> cases h2 : (S.inst β).evalGate α ⟨s - 1, by omega⟩ <;> simp_all
  -- Construct canonical witness `σ_β` for every `β : Fin m → Bool`
  have hbuild : ∀ β : Fin m → Bool,
      let σ₀ : CircuitVar n s → Bool := (S.inst β).toAssign
      ((assignVarsSubst Y β).comp ρ).evalBool σ₀ = (S.inst β).toAssign := by
    intro β σ₀
    have heq_comp : ((assignVarsSubst Y β).comp ρ).evalBool σ₀ =
        ρ.evalBool ((assignVarsSubst Y β).evalBool σ₀) := by
      funext w
      rcases hw : ρ w with b | ⟨u, _ | _⟩
      · simp [hw]
      · simp [TwinVarSubst.toAtomSubst_eq_match, TwinVarSubst.evalBool_eq_match,
          Lit.evalBool_eq_ite, hw]
      · rcases ha : assignVarsSubst Y β u with b' | ⟨u', _ | _⟩ <;>
          simp [TwinVarSubst.toAtomSubst_eq_match, TwinVarSubst.evalBool_eq_match,
            Lit.evalBool_eq_ite, Lit.compl_eq_pair, hw, ha]
    rw [heq_comp]
    set σ := (assignVarsSubst Y β).evalBool σ₀
    have hσY : ∀ j : Fin m, σ (Y j) = β j := fun j ↦ by
      simp [σ, assignVarsSubst_apply_Y]
    have hσOut : ∀ α v, σ (.outWire α v) = (S.inst β).evalGate α v := fun α v ↦ by
      have hne : ∀ j, Y j ≠ .outWire α v := fun j h ↦ by cases h
      simp [σ, assignVarsSubst_apply_of_ne Y β hne, Lit.evalBool_eq_ite, Lit.pos_eq_pair, σ₀,
        EncodedCircuit.toAssign_eq_match]
    have houtT : ∀ α (t : ℕ) (ht : t < s),
        (match S.outTarget α ⟨t, ht⟩ with | .inl b => b | .inr l => Lit.evalBool σ l) =
          (S.inst β).evalGate α ⟨t, ht⟩ := by
      intro α t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        rw [S.outTarget_eq]
        have hsnd := hsound β α ⟨t, ht⟩
        cases hsp : S.outSpec α ⟨t, ht⟩ with
        | const b => rw [hsp] at hsnd; exact hsnd.symm
        | param j isNeg =>
          rw [hsp] at hsnd; rw [hsnd, ← hσY j]
          cases isNeg <;> rfl
        | copy u =>
          rw [hsp] at hsnd; rw [hsnd]
          exact ih u.val u.isLt (u.isLt.trans ht)
        | free => exact hσOut α ⟨t, ht⟩
    funext w
    cases w with
    | isNeg v => rfl
    | isOr v => rfl
    | isAnd v => rfl
    | isFromConst v a =>
      dsimp [ρ, toSubst, TwinVarSubst.evalBool_eq_match, EncodedCircuit.toAssign_eq_match, inst,
        SymWire.toEnc]
      cases S.wire v a <;> rfl
    | isFromInput v a =>
      dsimp [ρ, toSubst, TwinVarSubst.evalBool_eq_match, EncodedCircuit.toAssign_eq_match, inst,
        SymWire.toEnc]
      cases S.wire v a <;> rfl
    | isFromGate v a =>
      dsimp [ρ, toSubst, TwinVarSubst.evalBool_eq_match, EncodedCircuit.toAssign_eq_match, inst,
        SymWire.toEnc]
      cases S.wire v a <;> rfl
    | constVal v a =>
      dsimp [ρ, toSubst, TwinVarSubst.evalBool_eq_match, EncodedCircuit.toAssign_eq_match, inst,
        SymWire.toEnc]
      cases S.wire v a with
      | const _ => rfl
      | param j isNeg => cases isNeg <;> simp [Lit.evalBool_eq_ite, hσY j, Y]
      | input _ => rfl
      | gate _ => rfl
    | isInput v a i =>
      dsimp [ρ, toSubst, TwinVarSubst.evalBool_eq_match, EncodedCircuit.toAssign_eq_match, inst,
        SymWire.toEnc]
      cases S.wire v a <;> rfl
    | isGate v a u =>
      dsimp [ρ, toSubst, TwinVarSubst.evalBool_eq_match, EncodedCircuit.toAssign_eq_match, inst,
        SymWire.toEnc]
      cases S.wire v a <;> rfl
    | outWire α v =>
      dsimp only [ρ, toSubst, TwinVarSubst.evalBool_eq_match, EncodedCircuit.toAssign_eq_match]
      have h0 := houtT α v.val v.isLt
      cases hs0 : S.outTarget α v <;> simpa only [Fin.eta, hs0] using h0
    | inWire α v a =>
      cases hw : S.wire v a with
      | const _ => simp [ρ, toSubst, EncodedCircuit.toAssign_eq_match,
          EncodedCircuit.evalWire_eq_match, inst, hw, SymWire.toEnc]
      | param j isNeg =>
        cases isNeg <;> simp [ρ, toSubst, Lit.evalBool_eq_ite,
          EncodedCircuit.toAssign_eq_match, EncodedCircuit.evalWire_eq_match, inst, hw,
          SymWire.toEnc, hσY j, Y]
      | input _ => simp [ρ, toSubst, EncodedCircuit.toAssign_eq_match,
          EncodedCircuit.evalWire_eq_match, inst, hw, SymWire.toEnc]
      | gate u =>
        have h2 : (S.inst β).toAssign (.inWire α v a) =
            (S.inst β).evalGate α ⟨u.val, u.isLt.trans v.isLt⟩ := by
          simp [EncodedCircuit.toAssign_eq_match, EncodedCircuit.evalWire_eq_match, inst, hw,
            SymWire.toEnc]
        rw [h2]
        dsimp only [ρ, toSubst, TwinVarSubst.evalBool_eq_match]; rw [hw]
        have h0 := houtT α u.val (u.isLt.trans v.isLt)
        cases hs0 : S.outTarget α ⟨u.val, u.isLt.trans v.isLt⟩ <;> simpa only [hs0] using h0
  have hind : IsMIndependent ρ Y := ⟨hunset, fun β ↦ by
    refine ⟨(S.inst β).eval, ?_, fun T ⟨σ₀, hσ₀⟩ ↦ ?_⟩
    · refine ⟨(S.inst β).toAssign, (satisfiesTwin_restrict_iff _ _ _).mpr ?_⟩
      rw [hbuild β]
      exact satisfiesTwin_circuitFormula_toAssign hs (S.inst β) rfl
    · rw [satisfiesTwin_restrict_iff] at hσ₀
      let σ := (assignVarsSubst Y β).evalBool σ₀
      have hcomp : ((assignVarsSubst Y β).comp ρ).evalBool σ₀ = ρ.evalBool σ := by
        funext w
        rcases hw : ρ w with b | ⟨u, _ | _⟩
        · simp [hw]
        · simp [TwinVarSubst.toAtomSubst_eq_match, TwinVarSubst.evalBool_eq_match,
            Lit.evalBool_eq_ite, σ, hw]
        · rcases ha : assignVarsSubst Y β u with b' | ⟨u', _ | _⟩ <;>
            simp [TwinVarSubst.toAtomSubst_eq_match, TwinVarSubst.evalBool_eq_match,
              Lit.evalBool_eq_ite, Lit.compl_eq_pair, σ, hw, ha]
      rw [hcomp] at hσ₀
      have hσY : σ ∘ Y = β := funext fun j ↦ by
        simp [σ, assignVarsSubst_apply_Y]
      exact hσY ▸ (hdecode T σ hσ₀).2.2⟩
  have hcard_in : ∀ α v a, (S.wireDeps deps α v a).card ≤ k := fun α v a ↦ by
    dsimp only [wireDeps]
    cases S.wire v a with
    | const _ => simp
    | param j _ => simpa using hk
    | input _ => simp
    | gate u => exact hcard α _
  have hdep_in : ∀ α v a (β₁ β₂ : Fin m → Bool),
      (∀ i ∈ S.wireDeps deps α v a, β₁ i = β₂ i) →
        (S.inst β₁).evalWire α v a = (S.inst β₂).evalWire α v a := fun α v a β₁ β₂ hβ ↦ by
    dsimp only [wireDeps, EncodedCircuit.evalWire_eq_match, inst] at hβ ⊢
    cases hw : S.wire v a <;> rw [hw] at hβ <;> simp only [SymWire.toEnc]
    · rw [hβ _ (Finset.mem_singleton_self _)]
    · exact hdep_out α _ β₁ β₂ hβ
  have hkd : IsKDetermined ρ k Y gout gin := by
    refine ⟨hunset, fun v α ↦ ?_, fun v α a ↦ ?_, fun T hT σ hσ ↦ ?_⟩
    · obtain ⟨hml, hv, hev⟩ := boolFuncOnPoly_spec (deps α v) (hdep_out α v)
      exact ⟨hml, (Finset.card_le_card hv).trans (hcard α v), fun β ↦ ⟨_, hev β⟩⟩
    · obtain ⟨hml, hv, hev⟩ := boolFuncOnPoly_spec (S.wireDeps deps α v a) (hdep_in α v a)
      exact ⟨hml, (Finset.card_le_card hv).trans (hcard_in α v a), fun β ↦ ⟨_, hev β⟩⟩
    · obtain ⟨hout, hin, -⟩ := hdecode T σ ((satisfiesTwin_restrict_iff ρ _ σ).mp hσ)
      refine ⟨fun v α ↦ ?_, fun v α a ↦ ?_⟩
      · rw [hout α v, (boolFuncOnPoly_spec (deps α v) (hdep_out α v)).2.2 (σ ∘ Y)]
      · rw [hin α v a, (boolFuncOnPoly_spec (S.wireDeps deps α v a) (hdep_in α v a)).2.2 (σ ∘ Y)]
  have hmon : (∀ v, S.op v ≠ .neg) → ρ.comp (monotoneSubst n s) = ρ ∧
      IsMonotoneMIndependent ρ Y ∧ IsMonotoneKDetermined ρ k Y gout gin := fun hno ↦ by
    have hcomp : ρ.comp (monotoneSubst n s) = ρ := by
      funext w
      cases w with
      | isNeg v => simp [monotoneSubst_eq_match, ρ, toSubst, hno v]
      | _ => simp [monotoneSubst_eq_match, TwinVarSubst.toAtomSubst_eq_match, Lit.pos_eq_pair]
    exact ⟨hcomp, by simpa [isMonotoneMIndependent_iff, hcomp] using hind,
      by simpa [isMonotoneKDetermined_iff, hcomp] using hkd⟩
  have hcard_act : S.activeSet.card ≤ m + S.freeCount := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
    exact Finset.card_image_le.trans (by simp)
  have hout_mem : ∀ α (t : ℕ) (ht : t < s) (l : Lit (CircuitVar n s)),
      S.outTarget α ⟨t, ht⟩ = .inr l → l.1 ∈ S.activeSet := by
    intro α t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht l hl
      rw [S.outTarget_eq] at hl
      cases hsp : S.outSpec α ⟨t, ht⟩ with
      | const _ => rw [hsp] at hl; cases hl
      | param j isNeg =>
        rw [hsp] at hl; injection hl with heq; subst heq
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      | copy u =>
        rw [hsp] at hl
        exact ih u.val u.isLt (u.isLt.trans ht) l hl
      | free =>
        rw [hsp] at hl; injection hl with heq; subst heq
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨((α, ⟨t, ht⟩) : BitString n × Fin s), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp; rw [hsp]; rfl⟩, rfl⟩)
  have hr_mem : ∀ (w : CircuitVar n s) (l : Lit (CircuitVar n s)),
      ρ w = .inr l → l.1 ∈ S.activeSet := fun w l hrw ↦ by
    cases w with
    | constVal v a =>
      dsimp only [ρ, toSubst] at hrw
      cases hw : S.wire v a <;> rw [hw] at hrw
      · cases hrw
      · injection hrw with heq; subst heq
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · cases hrw
      · cases hrw
    | outWire α v => exact hout_mem α v.val v.isLt l hrw
    | inWire α v a =>
      dsimp only [ρ, toSubst] at hrw
      cases hw : S.wire v a <;> rw [hw] at hrw
      · cases hrw
      · injection hrw with heq; subst heq
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · cases hrw
      · rename_i u; exact hout_mem α u.val (u.isLt.trans v.isLt) l hrw
    | _ => cases hrw
  have hatom_vars : ∀ (l l' : Lit (CircuitVar n s)),
      l' ∈ (ρ.toAtomSubst.toPoly l).vars → l'.1 ∈ S.activeSet := by
    rintro ⟨w, _ | _⟩ l' hl'
    · rcases hw : ρ w with (_ | _) | l₀
      · simp [TwinVarSubst.toAtomSubst_eq_match, hw] at hl'
      · simp [TwinVarSubst.toAtomSubst_eq_match, hw] at hl'
      · simp only [TwinVarSubst.toAtomSubst_eq_match, hw, AtomSubst.toPoly_eq_match] at hl'
        have hl'₀ := Finset.mem_singleton.mp (vars_X_subset_singleton l₀ hl')
        rw [hl'₀]; exact hr_mem w l₀ hw
    · rcases hw : ρ w with (_ | _) | l₀
      · simp [TwinVarSubst.toAtomSubst_eq_match, hw] at hl'
      · simp [TwinVarSubst.toAtomSubst_eq_match, hw] at hl'
      · simp only [TwinVarSubst.toAtomSubst_eq_match, hw, AtomSubst.toPoly_eq_match] at hl'
        have hl'₀ := Finset.mem_singleton.mp (vars_X_subset_singleton l₀.compl hl')
        rw [hl'₀]; exact hr_mem w l₀ hw
  have hfix_act : ∀ u ∈ S.activeSet, ρ u = .inr (Lit.pos u) := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; exact (hY j).2
    · obtain ⟨⟨α, v⟩, hf, rfl⟩ := Finset.mem_image.mp h2
      have hisf : (S.outSpec α v).isFree = true := (Finset.mem_filter.mp hf).2
      dsimp only [ρ, toSubst]; rw [S.outTarget_eq]
      cases hsp : S.outSpec α v <;> simp [hsp, SymOutSpec.isFree] at hisf
      rfl
  refine ⟨hnat, hind, hkd, hmon, hcard_act, fun f ↦ ⟨?_, ?_, fun p hp ↦
    totalDegree_restrict_le ρ (fun _ ↦ totalDegree_le_three_of_mem_circuitFormula) hp⟩⟩
  · intro p hp l' hl'
    simp only [TwinVarSubst.restrict_eq_restrictSystem, AtomSubst.restrictSystem_eq_filter,
      List.mem_filter, List.mem_map,
      decide_eq_true_eq] at hp
    obtain ⟨⟨q, _, rfl⟩, _⟩ := hp
    have hq_vars : ∀ r : MvPolynomial (Lit (CircuitVar n s)) ℝ,
        l' ∈ (ρ.toAtomSubst.evalHom r).vars → l'.1 ∈ S.activeSet := fun r hr ↦ by
      rw [r.as_sum, map_sum] at hr
      obtain ⟨e, he, hl'e⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hr)
      simp only [AtomSubst.evalHom_eq_aeval, aeval_monomial, algebraMap_eq] at hl'e
      rcases Finset.mem_union.mp (vars_mul _ _ hl'e) with hc | hp'
      · simp [vars_C] at hc
      · rw [Finsupp.prod] at hp'
        obtain ⟨l, _, hlp⟩ := Finset.mem_biUnion.mp (vars_prod_le _ _ hp')
        exact hatom_vars l l' (vars_pow _ _ hlp)
    exact hq_vars q hl'
  · intro u hu b
    have hfu := hfix_act u hu
    have hev : ρ.toAtomSubst.evalHom (boolAxiom ℝ (u, b)) = boolAxiom ℝ (u, b) := by
      cases b <;> simp [boolAxiom_eq_sub, map_sub, map_pow, AtomSubst.evalHom_eq_aeval,
        TwinVarSubst.toAtomSubst_eq_match, hfu, Lit.pos_eq_pair, Lit.compl_eq_pair]
    have hne : boolAxiom ℝ ((u, b) : Lit (CircuitVar n s)) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval (fun _ ↦ (2 : ℝ))) h0
      simp at this; norm_num at this
    have hmem_cf : boolAxiom ℝ (u, b) ∈ circuitFormula s f :=
      List.mem_append_right _ (boolAxiom_mem_twinBoolAxioms (u, b))
    simp only [TwinVarSubst.restrict_eq_restrictSystem, AtomSubst.restrictSystem_eq_filter,
      List.mem_filter, List.mem_map,
      decide_eq_true_eq]
    exact ⟨⟨boolAxiom ℝ (u, b), hmem_cf, hev⟩, hne⟩

/-! ### Compositional Prefix Builder `SymProg n m g` -/

/-- Prefix of `g` topologically ordered parametric gates with restriction rules and soundness
invariant, supporting O(1) gate insertion (`snoc`), bulk import of `Cslib` Boolean/monotone
circuits (`appendProgram`), and padding to any target size `s ≥ g` (`toSymCircuit`). -/
structure SymProg (n m g : ℕ) : Type where
  /-- Operation at each gate `v : Fin g`. -/
  op : Fin g → EncGateOp
  /-- Input wires of each gate `v : Fin g`. -/
  wire : (v : Fin g) → Bool → SymWire n m v.val
  /-- Evaluation restriction schedule on each `(α, v)`. -/
  outSpec : BitString n → (v : Fin g) → SymOutSpec m v.val

/-- Instantiate `P : SymProg n m g` at `β : Fin m → Bool` as an `EncodedCircuit n g`. -/
@[expose]
def SymProg.inst {n m g : ℕ} (P : SymProg n m g) (β : Fin m → Bool) : EncodedCircuit n g :=
  ⟨P.op, fun v a ↦ (P.wire v a).toEnc β⟩

/-- Evaluate a `SymWire n m g` in `P : SymProg n m g` at `(β, α)`. -/
@[expose]
def SymProg.evalSymWire {n m g : ℕ} (P : SymProg n m g) (β : Fin m → Bool) (α : BitString n) :
    SymWire n m g → Bool
  | .const b => b
  | .param j isNeg => if isNeg then !(β j) else β j
  | .input i => α i
  | .gate u => (P.inst β).evalGate α u

theorem SymProg.evalSymWire_const {n m g : ℕ} (P : SymProg n m g) (β : Fin m → Bool)
    (α : BitString n) (b : Bool) : P.evalSymWire β α (.const b) = b := rfl
theorem SymProg.evalSymWire_param {n m g : ℕ} (P : SymProg n m g) (β : Fin m → Bool)
    (α : BitString n) (j : Fin m) (isNeg : Bool) :
    P.evalSymWire β α (.param j isNeg) = if isNeg then !(β j) else β j := rfl
theorem SymProg.evalSymWire_input {n m g : ℕ} (P : SymProg n m g) (β : Fin m → Bool)
    (α : BitString n) (i : Fin n) : P.evalSymWire β α (.input i) = α i := rfl
theorem SymProg.evalSymWire_gate {n m g : ℕ} (P : SymProg n m g) (β : Fin m → Bool)
    (α : BitString n) (u : Fin g) : P.evalSymWire β α (.gate u) = (P.inst β).evalGate α u := rfl
theorem SymProg.evalSymWire_eq_match {n m g : ℕ} (P : SymProg n m g) (β : Fin m → Bool)
    (α : BitString n) (w : SymWire n m g) : P.evalSymWire β α w = match w with
      | .const b => b | .param j isNeg => if isNeg then !(β j) else β j
      | .input i => α i | .gate u => (P.inst β).evalGate α u := rfl

/-- Soundness invariant on `P : SymProg n m g`. -/
@[expose]
def SymProg.Sound {n m g : ℕ} (P : SymProg n m g) : Prop :=
  ∀ (β : Fin m → Bool) (α : BitString n) (v : Fin g),
    match P.outSpec α v with
    | .const b => (P.inst β).evalGate α v = b
    | .param j isNeg => (P.inst β).evalGate α v = (if isNeg then !(β j) else β j)
    | .copy u => (P.inst β).evalGate α v = (P.inst β).evalGate α ⟨u.val, u.isLt.trans v.isLt⟩
    | .free => True

/-- Monotonicity invariant on `P : SymProg n m g`. -/
@[expose]
def SymProg.IsMonotone {n m g : ℕ} (P : SymProg n m g) : Prop :=
  ∀ v : Fin g, P.op v ≠ .neg

/-- Per-gate `k`-dependency invariant on `P : SymProg n m g`: for every `(α, v)`, the output
`(P.inst β).evalGate α v` depends on at most `k` coordinates of `β : Fin m → Bool`. -/
@[expose]
def SymProg.DependsOn {n m g : ℕ} (P : SymProg n m g) (k : ℕ) : Prop :=
  ∀ (α : BitString n) (v : Fin g), ∃ S : Finset (Fin m), S.card ≤ k ∧
    ∀ β₁ β₂ : Fin m → Bool, (∀ i ∈ S, β₁ i = β₂ i) →
      (P.inst β₁).evalGate α v = (P.inst β₂).evalGate α v

/-- Number of `.free` evaluation variables in `P : SymProg n m g`. -/
@[expose]
def SymProg.freeCount {n m g : ℕ} (P : SymProg n m g) : ℕ :=
  (Finset.univ.filter fun p : BitString n × Fin g ↦ (P.outSpec p.1 p.2).isFree = true).card

/-- Empty `SymProg` with `0` gates. -/
@[expose]
def SymProg.empty (n m : ℕ) : SymProg n m 0 :=
  ⟨Fin.elim0, fun v ↦ v.elim0, fun _ v ↦ v.elim0⟩

@[simp] theorem SymProg.freeCount_empty (n m : ℕ) : (SymProg.empty n m).freeCount = 0 := by
  simp [freeCount]

/-- Append one gate `(gop, w1, w2, spec)` to `P : SymProg n m g`. -/
@[expose]
def SymProg.snoc {n m g : ℕ} (P : SymProg n m g) (gop : EncGateOp)
    (w1 w2 : SymWire n m g) (spec : BitString n → SymOutSpec m g) : SymProg n m (g + 1) where
  op v := if hv : v.val < g then P.op ⟨v.val, hv⟩ else gop
  wire v a := if hv : v.val < g then P.wire ⟨v.val, hv⟩ a
    else (if a then w2 else w1).castLE (by omega)
  outSpec α v := if hv : v.val < g then P.outSpec α ⟨v.val, hv⟩
    else (spec α).castLE (by omega)

theorem SymProg.snoc_wire_eq_dite {n m g : ℕ} (P : SymProg n m g) (gop : EncGateOp)
    (w1 w2 : SymWire n m g) (spec : BitString n → SymOutSpec m g) (v : Fin (g + 1)) :
    (P.snoc gop w1 w2 spec).wire v = fun a ↦
      if hv : v.val < g then P.wire ⟨v.val, hv⟩ a
      else (if a then w2 else w1).castLE (Nat.le_of_not_lt hv) :=
  rfl

theorem SymProg.snoc_wire_last {n m g : ℕ} (P : SymProg n m g) (gop : EncGateOp)
    (w1 w2 : SymWire n m g) (spec : BitString n → SymOutSpec m g) (a : Bool) :
    (P.snoc gop w1 w2 spec).wire (Fin.last g) a = (if a then w2 else w1).castLE (Nat.le_refl g) :=
  by simp [snoc]

theorem SymProg.snoc_wire_of_lt {n m g : ℕ} (P : SymProg n m g) (gop : EncGateOp)
    (w1 w2 : SymWire n m g) (spec : BitString n → SymOutSpec m g) {t : ℕ} (ht : t < g) :
    (P.snoc gop w1 w2 spec).wire ⟨t, Nat.lt_succ_of_lt ht⟩ = P.wire ⟨t, ht⟩ := by
  funext a; simp [snoc, ht]

/-- Evaluating an old gate `v : Fin g` in `P.snoc` gives the same value as in `P`. -/
theorem SymProg.snoc_evalGate_lt {n m g : ℕ} (P : SymProg n m g) (gop : EncGateOp)
    (w1 w2 : SymWire n m g) (spec : BitString n → SymOutSpec m g) (β : Fin m → Bool)
    (α : BitString n) {k : ℕ} (hk : k < g) :
    ((P.snoc gop w1 w2 spec).inst β).evalGate α ⟨k, by omega⟩ =
      (P.inst β).evalGate α ⟨k, hk⟩ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [EncodedCircuit.evalGate_eq, EncodedCircuit.evalGate_eq]
    have hw : ∀ a, ((P.snoc gop w1 w2 spec).inst β).evalWire α ⟨k, by omega⟩ a =
        (P.inst β).evalWire α ⟨k, hk⟩ a := fun a ↦ by
      simp only [EncodedCircuit.evalWire_eq_match, inst, snoc, hk, ↓reduceDIte]
      cases P.wire ⟨k, hk⟩ a with
      | const _ => rfl
      | param _ _ => rfl
      | input _ => rfl
      | gate u => exact ih u.val u.isLt (u.isLt.trans hk)
    have hop : ((P.snoc gop w1 w2 spec).inst β).op ⟨k, by omega⟩ = (P.inst β).op ⟨k, hk⟩ := by
      simp [inst, snoc, hk]
    rw [hop, hw false, hw true]

/-- Evaluating the newly appended gate `Fin.last g` in `P.snoc`. -/
theorem SymProg.snoc_evalGate_last {n m g : ℕ} (P : SymProg n m g) (gop : EncGateOp)
    (w1 w2 : SymWire n m g) (spec : BitString n → SymOutSpec m g) (β : Fin m → Bool)
    (α : BitString n) :
    ((P.snoc gop w1 w2 spec).inst β).evalGate α (Fin.last g) =
      gop.eval (P.evalSymWire β α w1) (P.evalSymWire β α w2) := by
  rw [EncodedCircuit.evalGate_eq]
  have hop : ((P.snoc gop w1 w2 spec).inst β).op (Fin.last g) = gop := by simp [inst, snoc]
  have hw : ∀ (a : Bool),
      ((P.snoc gop w1 w2 spec).inst β).evalWire α (Fin.last g) a =
        P.evalSymWire β α (if a then w2 else w1) := fun a ↦ by
    have hwr : (P.snoc gop w1 w2 spec).wire (Fin.last g) a =
        (if a then w2 else w1).castLE (by simp) := by simp [snoc]
    simp only [EncodedCircuit.evalWire_eq_match, inst, hwr]
    cases (if a then w2 else w1) with
    | const _ => rfl
    | param _ _ => rfl
    | input _ => rfl
    | gate u => exact P.snoc_evalGate_lt gop w1 w2 spec β α u.isLt
  rw [hop, hw false, hw true]; rfl

/-- Evaluating any `SymWire.castLE` in `P.snoc` agrees with evaluating it in `P`. -/
theorem SymProg.snoc_evalSymWire_castLE {n m g : ℕ} (P : SymProg n m g) (gop : EncGateOp)
    (w1 w2 : SymWire n m g) (spec : BitString n → SymOutSpec m g) (β : Fin m → Bool)
    (α : BitString n) (w : SymWire n m g) :
    (P.snoc gop w1 w2 spec).evalSymWire β α (w.castLE (Nat.le_succ g)) = P.evalSymWire β α w := by
  cases w with
  | const _ => rfl
  | param _ _ => rfl
  | input _ => rfl
  | gate u => exact P.snoc_evalGate_lt gop w1 w2 spec β α u.isLt

/-- Invariant preservation for `SymProg.snoc` (soundness, per-gate `k`-dependency, monotonicity,
free variable count, and preservation of earlier wires). -/
theorem SymProg.snoc_invariants {n m g k : ℕ} (P : SymProg n m g) (gop : EncGateOp)
    (w1 w2 : SymWire n m g) (spec : BitString n → SymOutSpec m g)
    (hsnd : P.Sound) (hdep : P.DependsOn k)
    (hspec : ∀ β α, match spec α with
      | .const b => gop.eval (P.evalSymWire β α w1) (P.evalSymWire β α w2) = b
      | .param j isNeg =>
        gop.eval (P.evalSymWire β α w1) (P.evalSymWire β α w2) = if isNeg then !(β j) else β j
      | .copy u => gop.eval (P.evalSymWire β α w1) (P.evalSymWire β α w2) = (P.inst β).evalGate α u
      | .free => True)
    (hnew : ∀ α : BitString n, ∃ S : Finset (Fin m), S.card ≤ k ∧
      ∀ β₁ β₂ : Fin m → Bool, (∀ i ∈ S, β₁ i = β₂ i) →
        gop.eval (P.evalSymWire β₁ α w1) (P.evalSymWire β₁ α w2) =
          gop.eval (P.evalSymWire β₂ α w1) (P.evalSymWire β₂ α w2)) :
    (P.snoc gop w1 w2 spec).Sound ∧
    (P.snoc gop w1 w2 spec).DependsOn k ∧
    (P.IsMonotone → gop ≠ .neg → (P.snoc gop w1 w2 spec).IsMonotone) ∧
    (P.snoc gop w1 w2 spec).freeCount = P.freeCount +
      (Finset.univ.filter fun α : BitString n ↦ (spec α).isFree = true).card := by
  classical
  set Q := P.snoc gop w1 w2 spec
  refine ⟨fun β α v ↦ ?_, fun α v ↦ ?_, fun hmon hgop v ↦ ?_, ?_⟩
  · by_cases hv : v.val < g
    · have hsp : Q.outSpec α v = P.outSpec α ⟨v.val, hv⟩ := by simp [Q, snoc, hv]
      have hev := P.snoc_evalGate_lt gop w1 w2 spec β α hv
      have h0 := hsnd β α ⟨v.val, hv⟩
      rw [hsp]
      cases hs0 : P.outSpec α ⟨v.val, hv⟩ <;> rw [hs0] at h0
      · exact hev.trans h0
      · exact hev.trans h0
      · exact hev.trans (h0.trans (P.snoc_evalGate_lt gop w1 w2 spec β α _).symm)
      · trivial
    · have hveq : v = Fin.last g := Fin.ext (by have := v.isLt; simp [Fin.last]; omega)
      subst hveq
      have hsp : Q.outSpec α (Fin.last g) = (spec α).castLE (by simp) := by simp [Q, snoc]
      have hev := P.snoc_evalGate_last gop w1 w2 spec β α
      have h0 := hspec β α
      rw [hsp]
      cases hs0 : spec α <;> rw [hs0] at h0 <;> simp only [SymOutSpec.castLE]
      · exact hev.trans h0
      · exact hev.trans h0
      · exact hev.trans (h0.trans (P.snoc_evalGate_lt gop w1 w2 spec β α _).symm)
  · by_cases hv : v.val < g
    · obtain ⟨S, hSc, hSeq⟩ := hdep α ⟨v.val, hv⟩
      refine ⟨S, hSc, fun β₁ β₂ hβ ↦ ?_⟩
      rw [P.snoc_evalGate_lt gop w1 w2 spec β₁ α hv, P.snoc_evalGate_lt gop w1 w2 spec β₂ α hv]
      exact hSeq β₁ β₂ hβ
    · have hveq : v = Fin.last g := Fin.ext (by have := v.isLt; simp [Fin.last]; omega)
      subst hveq
      obtain ⟨S, hSc, hSeq⟩ := hnew α
      refine ⟨S, hSc, fun β₁ β₂ hβ ↦ ?_⟩
      rw [P.snoc_evalGate_last, P.snoc_evalGate_last]
      exact hSeq β₁ β₂ hβ
  · simp only [Q, snoc]; split_ifs with hv
    · exact hmon ⟨v.val, hv⟩
    · exact hgop
  · let S₁ := (Finset.univ.filter fun p : BitString n × Fin g ↦
      (P.outSpec p.1 p.2).isFree = true).map
      ⟨fun p ↦ (p.1, p.2.castSucc), fun a b h ↦ by
        injection h with h1 h2; exact Prod.ext h1 (Fin.castSucc_inj.mp h2)⟩
    let S₂ := (Finset.univ.filter fun α : BitString n ↦ (spec α).isFree = true).map
      ⟨fun α ↦ (α, Fin.last g), fun _ _ h ↦ by injection h⟩
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      obtain ⟨⟨_, u⟩, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      have : (Fin.last g).val = u.castSucc.val := congrArg (fun q ↦ q.2.val) heq
      simp only [Fin.val_last, Fin.val_castSucc] at this
      exact absurd this (ne_of_gt u.isLt)
    have hunion : (Finset.univ.filter fun p : BitString n × Fin (g + 1) ↦
        (Q.outSpec p.1 p.2).isFree = true) = S₁ ∪ S₂ := by
      ext ⟨α, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂,
        Finset.mem_map]
      by_cases hv : v.val < g
      · have hvc : (⟨v.val, hv⟩ : Fin g).castSucc = v := Fin.ext rfl
        have hnl : Fin.last g ≠ v := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        have hsp : Q.outSpec α v = P.outSpec α ⟨v.val, hv⟩ := by simp [Q, snoc, hv]
        rw [hsp]
        constructor
        · intro hf; exact .inl ⟨(α, ⟨v.val, hv⟩), hf, Prod.ext rfl hvc⟩
        · rintro (⟨⟨α', u⟩, hf, heq⟩ | ⟨_, _, heq⟩)
          · have hα : α' = α := congrArg Prod.fst heq
            have hu : u = ⟨v.val, hv⟩ := Fin.ext (congrArg (fun p ↦ p.2.val) heq)
            subst hα hu; exact hf
          · exact (hnl (congrArg Prod.snd heq)).elim
      · have hveq : v = Fin.last g := Fin.ext (by have := v.isLt; simp [Fin.last]; omega)
        subst hveq
        have hsp : (Q.outSpec α (Fin.last g)).isFree = (spec α).isFree := by
          simp only [Q, snoc, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          cases spec α <;> rfl
        rw [hsp]
        constructor
        · intro hf; exact .inr ⟨α, hf, rfl⟩
        · rintro (⟨⟨_, u⟩, _, heq⟩ | ⟨α', hf, heq⟩)
          · have hval : u.val = g := congrArg (fun q : BitString n × Fin (g + 1) ↦ q.2.val) heq
            exact (ne_of_lt u.isLt hval).elim
          · injection heq with hα _; subst hα; exact hf
    dsimp only [freeCount]
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Translate a `Wire n h` of an appended `Program` into a `SymWire n m (g + h)`. -/
@[expose]
def SymProg.ofProgramWire (m g : ℕ) {n h : ℕ} : Wire n h → SymWire n m (g + h)
  | .input i => .input i
  | .gate u => .gate ⟨g + u.val, by omega⟩

/-- Append a parameter-independent `Cslib` De Morgan `Program Boolean.signature n h` onto
`P : SymProg n m g`, fixing all new evaluation variables to constants (`0` added free vars). -/
def SymProg.appendProgram {n m g : ℕ} (P : SymProg n m g) :
    ∀ {h : ℕ}, Program Boolean.signature n h → SymProg n m (g + h)
  | 0, .empty => P
  | h + 1, .gate prog line =>
    let Q := P.appendProgram prog
    let gop : EncGateOp := match line.op with
      | .const _ => .or | .not => .neg | .and => .and | .or => .or
    let w1 : SymWire n m (g + h) := match line.op, line.wires with
      | .const b, _ => .const b
      | .not, ws => ofProgramWire m g (ws 0)
      | .and, ws => ofProgramWire m g (ws 0)
      | .or, ws => ofProgramWire m g (ws 0)
    let w2 : SymWire n m (g + h) := match line.op, line.wires with
      | .const b, _ => .const b
      | .not, _ => .const false
      | .and, ws => ofProgramWire m g (ws 1)
      | .or, ws => ofProgramWire m g (ws 1)
    Q.snoc gop w1 w2 fun α ↦ .const ((prog.gate line).eval Boolean.interpretation α (Fin.last h))

/-- Full specification of `SymProg.appendProgram`: preserves old gates, soundness, per-gate
`k`-dependency, `freeCount`, monotonicity (when no `.not` appears), and evaluates every program
wire to its exact `Cslib` trace. -/
theorem SymProg.appendProgram_spec {n m g h k : ℕ} (P : SymProg n m g)
    (prog : Program Boolean.signature n h) (hsnd : P.Sound) (hdep : P.DependsOn k) :
    let Q := P.appendProgram prog
    Q.Sound ∧ Q.DependsOn k ∧ Q.freeCount = P.freeCount ∧
    (∀ (t : ℕ) (ht : t < g), Q.wire ⟨t, by omega⟩ = P.wire ⟨t, ht⟩) ∧
    (∀ β α (t : ℕ) (ht : t < g),
      (Q.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩) ∧
    (∀ β α (w : Wire n h),
      Q.evalSymWire β α (ofProgramWire m g w) = prog.trace Boolean.interpretation α w) ∧
    (P.IsMonotone → (encodedCircuitOfProgram prog).IsMonotone → Q.IsMonotone) := by
  induction prog with
  | empty =>
    refine ⟨hsnd, hdep, rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ w ↦ ?_, fun hm _ ↦ hm⟩
    cases w with | input _ => rfl | gate u => exact u.elim0
  | @gate h prog line ih =>
    obtain ⟨hsQ, hdQ, hfQ, hwQ, holdQ, htrQ, hmQ⟩ := ih
    set Q := P.appendProgram prog
    have htr_ev : ∀ β α (w : Wire n h),
        Q.evalSymWire β α (ofProgramWire m g w) = prog.trace Boolean.interpretation α w := htrQ
    have hlast : ∀ β α,
        (match line.op with
          | .const _ => EncGateOp.or | .not => .neg | .and => .and | .or => .or).eval
          (Q.evalSymWire β α (match line.op, line.wires with
            | .const b, _ => .const b | .not, ws => ofProgramWire m g (ws 0)
            | .and, ws => ofProgramWire m g (ws 0) | .or, ws => ofProgramWire m g (ws 0)))
          (Q.evalSymWire β α (match line.op, line.wires with
            | .const b, _ => .const b | .not, _ => .const false
            | .and, ws => ofProgramWire m g (ws 1) | .or, ws => ofProgramWire m g (ws 1))) =
        (prog.gate line).eval Boolean.interpretation α (Fin.last h) := fun β α ↦ by
      have htr_eq : ∀ w : Wire n h, prog.trace Boolean.interpretation α w =
          Wire.elim α (prog.eval Boolean.interpretation α) w := fun w ↦ by cases w <;> rfl
      rw [Program.eval_gate_last]
      rcases line with ⟨op, ws⟩
      cases op
      · simp [EncGateOp.eval_eq_match, evalSymWire, Line.eval, Boolean.interpretation]
      · simp [EncGateOp.eval_eq_match, Line.eval, Boolean.interpretation, htr_ev, htr_eq]
      · simp [EncGateOp.eval_eq_match, Line.eval, Boolean.interpretation, htr_ev, htr_eq]
      · simp [EncGateOp.eval_eq_match, Line.eval, Boolean.interpretation, htr_ev, htr_eq]
    let gop : EncGateOp := match line.op with
      | .const _ => .or | .not => .neg | .and => .and | .or => .or
    let w1 : SymWire n m (g + h) := match line.op, line.wires with
      | .const b, _ => .const b | .not, ws => ofProgramWire m g (ws 0)
      | .and, ws => ofProgramWire m g (ws 0) | .or, ws => ofProgramWire m g (ws 0)
    let w2 : SymWire n m (g + h) := match line.op, line.wires with
      | .const b, _ => .const b | .not, _ => .const false
      | .and, ws => ofProgramWire m g (ws 1) | .or, ws => ofProgramWire m g (ws 1)
    let sp (α : BitString n) : SymOutSpec m (g + h) :=
      .const ((prog.gate line).eval Boolean.interpretation α (Fin.last h))
    have hinv := Q.snoc_invariants gop w1 w2 sp hsQ hdQ (fun β α ↦ hlast β α)
      (fun α ↦ ⟨∅, Nat.zero_le k, fun β₁ β₂ _ ↦ (hlast β₁ α).trans (hlast β₂ α).symm⟩)
    have hfr_eq : (Q.snoc gop w1 w2 sp).freeCount = P.freeCount := by
      rw [hinv.2.2.2, hfQ]; simp [sp, SymOutSpec.isFree]
    refine ⟨hinv.1, hinv.2.1, hfr_eq,
      fun t ht ↦ ?_, fun β α t ht ↦ ?_, fun β α w ↦ ?_, fun hP hpm ↦ ?_⟩
    · have hlt : t < g + h := by omega
      change (Q.snoc gop w1 w2 sp).wire ⟨t, _⟩ = _
      simp only [snoc, hlt, ↓reduceDIte]
      exact hwQ t ht
    · exact (Q.snoc_evalGate_lt gop w1 w2 sp β α (show t < g + h by omega)).trans (holdQ β α t ht)
    · cases w with
      | input _ => rfl
      | gate u =>
        by_cases hu : u.val < h
        · have hlt : g + u.val < g + h := by omega
          have h1 := Q.snoc_evalGate_lt gop w1 w2 sp β α hlt
          have h2 : Q.evalSymWire β α (ofProgramWire m g (.gate ⟨u.val, hu⟩)) =
              prog.eval Boolean.interpretation α ⟨u.val, hu⟩ := htrQ β α (.gate ⟨u.val, hu⟩)
          have h3 : (prog.gate line).eval Boolean.interpretation α u =
              prog.eval Boolean.interpretation α ⟨u.val, hu⟩ :=
            Program.eval_gate_castSucc prog line Boolean.interpretation α ⟨u.val, hu⟩
          exact h1.trans (h2.trans h3.symm)
        · have hueq : u = Fin.last h := Fin.ext (by have := u.isLt; simp [Fin.last]; omega)
          subst hueq
          change ((Q.snoc gop w1 w2 sp).inst β).evalGate α (Fin.last (g + h)) = _
          exact (Q.snoc_evalGate_last gop w1 w2 sp β α).trans (hlast β α)
    · refine hinv.2.2.1 (hmQ hP fun u ↦ ?_) ?_
      · have := hpm u.castSucc
        rwa [encodedCircuitOfProgram_op_castSucc] at this
      · have := hpm (Fin.last h)
        rw [encodedCircuitOfProgram_op_last] at this
        rcases line with ⟨op, ws⟩
        cases op <;> simp [gop] at this ⊢

/-- Pad a sound `P : SymProg n m g` (`1 ≤ g ≤ s`) with monotone repeater gates copying `g - 1`
(adding `0` free variables) to obtain a `SymCircuit n m s`. -/
def SymProg.toSymCircuit {n m g : ℕ} (P : SymProg n m g) (hg : 1 ≤ g)
    (paramGate : Fin m ↪ Fin g)
    (hpg : ∀ j : Fin m, P.wire (paramGate j) true = .param j false)
    (s : ℕ) (hs : g ≤ s) : SymCircuit n m s where
  op v := if hv : v.val < g then P.op ⟨v.val, hv⟩ else .or
  wire v a := if hv : v.val < g then P.wire ⟨v.val, hv⟩ a
    else if a then .const false else .gate ⟨g - 1, by omega⟩
  paramGate :=
    { toFun := fun j ↦ ⟨(paramGate j).val, lt_of_lt_of_le (paramGate j).isLt hs⟩
      inj' := fun j₁ j₂ h ↦ paramGate.injective (Fin.ext (by simpa using congrArg Fin.val h)) }
  paramGate_wire j := (dite_eq_left_of_eq_true (eq_true (paramGate j).isLt)).trans (hpg j)
  outSpec α v := if hv : v.val < g then P.outSpec α ⟨v.val, hv⟩ else .copy ⟨g - 1, by omega⟩

/-- Padding `P : SymProg n m g` to `SymCircuit n m s` preserves soundness, per-gate `k`-dependency,
output gate evaluation (`evalGate α ⟨s - 1, _⟩ = (P.inst β).evalGate α ⟨g - 1, _⟩`), monotonicity,
and exact `freeCount`. -/
theorem SymProg.toSymCircuit_spec {n m g s k : ℕ} (P : SymProg n m g) (hg : 1 ≤ g)
    (paramGate : Fin m ↪ Fin g)
    (hpg : ∀ j : Fin m, P.wire (paramGate j) true = .param j false) (hs : g ≤ s)
    (hsnd : P.Sound) (hdep : P.DependsOn k) :
    let S := P.toSymCircuit hg paramGate hpg s hs
    S.SpecSound ∧
    (∃ deps : BitString n → Fin s → Finset (Fin m),
      (∀ α v, (deps α v).card ≤ k) ∧
      ∀ α v (β₁ β₂ : Fin m → Bool), (∀ i ∈ deps α v, β₁ i = β₂ i) →
        (S.inst β₁).evalGate α v = (S.inst β₂).evalGate α v) ∧
    (∀ β α, (S.inst β).evalGate α ⟨s - 1, by omega⟩ =
      (P.inst β).evalGate α ⟨g - 1, by omega⟩) ∧
    (P.IsMonotone → ∀ v, S.op v ≠ .neg) ∧
    S.freeCount = P.freeCount := by
  classical
  intro S
  have hpre : ∀ β α (t : ℕ) (ht : t < g),
      (S.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩ := by
    intro β α t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rw [EncodedCircuit.evalGate_eq, EncodedCircuit.evalGate_eq]
      have hw : ∀ a, (S.inst β).evalWire α ⟨t, by omega⟩ a = (P.inst β).evalWire α ⟨t, ht⟩ a := by
        intro a; simp only [EncodedCircuit.evalWire_eq_match, SymCircuit.inst, inst, S,
          toSymCircuit, ht,
          ↓reduceDIte]
        cases P.wire ⟨t, ht⟩ a with
        | gate u => exact ih u.val u.isLt (u.isLt.trans ht)
        | _ => rfl
      have hop : (S.inst β).op ⟨t, by omega⟩ = (P.inst β).op ⟨t, ht⟩ := by
        simp [SymCircuit.inst, inst, S, toSymCircuit, ht]
      rw [hop, hw false, hw true]
  have hge : ∀ β α (v : Fin s), ¬ (v.val < g) →
      (S.inst β).evalGate α v = (P.inst β).evalGate α ⟨g - 1, by omega⟩ := fun β α v hv ↦ by
    rw [EncodedCircuit.evalGate_eq]
    have hop : (S.inst β).op v = .or := by simp [SymCircuit.inst, S, toSymCircuit, hv]
    have hw1 : (S.inst β).evalWire α v false = (S.inst β).evalGate α ⟨g - 1, by omega⟩ := by
      simp [EncodedCircuit.evalWire_eq_match, SymCircuit.inst, S, toSymCircuit, hv, SymWire.toEnc]
    have hw2 : (S.inst β).evalWire α v true = false := by
      simp [EncodedCircuit.evalWire_eq_match, SymCircuit.inst, S, toSymCircuit, hv, SymWire.toEnc]
    rw [hop, hw1, hw2, EncGateOp.eval_eq_match, Bool.or_false]
    exact hpre β α (g - 1) (by omega)
  have hdepS : ∀ (α : BitString n) (v : Fin s), ∃ D : Finset (Fin m), D.card ≤ k ∧
      ∀ β₁ β₂ : Fin m → Bool, (∀ i ∈ D, β₁ i = β₂ i) →
        (S.inst β₁).evalGate α v = (S.inst β₂).evalGate α v := fun α v ↦ by
    by_cases hv : v.val < g
    · obtain ⟨D, hDc, hDeq⟩ := hdep α ⟨v.val, hv⟩
      exact ⟨D, hDc, fun β₁ β₂ hβ ↦ by
        rw [hpre β₁ α v.val hv, hpre β₂ α v.val hv]; exact hDeq β₁ β₂ hβ⟩
    · obtain ⟨D, hDc, hDeq⟩ := hdep α ⟨g - 1, by omega⟩
      exact ⟨D, hDc, fun β₁ β₂ hβ ↦ by
        rw [hge β₁ α v hv, hge β₂ α v hv]; exact hDeq β₁ β₂ hβ⟩
  refine ⟨fun β α v ↦ ?_,
    ⟨fun α v ↦ Classical.choose (hdepS α v),
      fun α v ↦ (Classical.choose_spec (hdepS α v)).1,
      fun α v ↦ (Classical.choose_spec (hdepS α v)).2⟩,
    fun β α ↦ ?_, fun hmon v ↦ ?_, ?_⟩
  · by_cases hv : v.val < g
    · have hsp : S.outSpec α v = P.outSpec α ⟨v.val, hv⟩ := by simp [S, toSymCircuit, hv]
      have h0 := hsnd β α ⟨v.val, hv⟩
      rw [hsp]
      cases hs0 : P.outSpec α ⟨v.val, hv⟩ <;> rw [hs0] at h0
      · exact (hpre β α v.val hv).trans h0
      · exact (hpre β α v.val hv).trans h0
      · exact (hpre β α v.val hv).trans (h0.trans (hpre β α _ _).symm)
      · trivial
    · have hsp : S.outSpec α v = .copy ⟨g - 1, by omega⟩ := by simp [S, toSymCircuit, hv]
      rw [hsp]
      exact (hge β α v hv).trans (hpre β α (g - 1) (by omega)).symm
  · by_cases hv : s - 1 < g
    · have heq : s - 1 = g - 1 := by omega
      simpa [heq] using hpre β α (s - 1) hv
    · exact hge β α ⟨s - 1, by omega⟩ hv
  · simp only [S, toSymCircuit]; split_ifs with hv
    · exact hmon ⟨v.val, hv⟩
    · decide
  · let emb : BitString n × Fin g ↪ BitString n × Fin s :=
      ⟨fun p ↦ (p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt hs⟩),
       fun a b h ↦ by
         dsimp at h
         exact Prod.ext (congrArg (fun q : BitString n × Fin s ↦ q.1) h)
           (Fin.ext (congrArg (fun q : BitString n × Fin s ↦ q.2.val) h))⟩
    have heq : (Finset.univ.filter fun p : BitString n × Fin s ↦ (S.outSpec p.1 p.2).isFree = true)
        = (Finset.univ.filter fun p : BitString n × Fin g ↦
            (P.outSpec p.1 p.2).isFree = true).map emb := by
      ext ⟨α, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb, S,
        toSymCircuit]
      by_cases hv : v.val < g
      · simp only [hv, ↓reduceDIte]
        refine ⟨fun hf ↦ ⟨(α, ⟨v.val, hv⟩), hf, rfl⟩, fun ⟨⟨α', u⟩, hf, h⟩ ↦ ?_⟩
        have hα : α' = α := congrArg (fun q : BitString n × Fin s ↦ q.1) h
        have hu : u = ⟨v.val, hv⟩ := Fin.ext (congrArg (fun q : BitString n × Fin s ↦ q.2.val) h)
        subst hα hu; exact hf
      · simp only [hv, ↓reduceDIte, SymOutSpec.isFree, Bool.false_eq_true, false_iff]
        rintro ⟨⟨_, u⟩, _, h⟩
        have hval : u.val = v.val := congrArg (fun q : BitString n × Fin s ↦ q.2.val) h
        exact hv (hval ▸ u.isLt)
    dsimp only [SymCircuit.freeCount, freeCount]
    rw [heq, Finset.card_map]

end Papers.arxiv_2311_12994
