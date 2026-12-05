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

public import Papers.arxiv_2307_14094.SelfLoopRemoval

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to the Literal Statements of Theorems 3 and 4, and Non-Vacuity Witnesses

This module proves five concrete counterexamples showing that the literal statements of
Theorem 3 (`\label{teiri2}`, `main.tex:473-564`) and Theorem 4 (`\label{teiri3}`,
`main.tex:664-703`) in Ayuka Matsumi, Naoki Nishida, Misaki Kojima, and Donghoon Shin,
*On Singleton Self-Loop Removal for Termination of LCTRSs with Bit-Vector Arithmetic*
(`arXiv:2307.14094`), fail under standard LCTRS semantics without the variable-scoping repairs
formalized in `SelfLoopRemoval.lean`, together with a non-degenerate even-step (`a = 1`) witness
for `theorem_teiri2_repaired`.

## Main results

- `counterexample_teiri2_extra_var`, `counterexample_teiri3_extra_var` (**Bug A**): extra logical
  variable `y ∈ Var(φ) \ {x₁}` in `f(x₁) → f(x₁ + #b0001) [x₁ ≠ y]` breaks both literal
  Theorem 3 (`u = y`, `v = y + #b0001`) and literal Theorem 4 (`∀ x₁. x₁ ≠ y` unsatisfiable).
- `counterexample_teiri2_nonconstraint_var`, `counterexample_teiri3_nonconstraint_var` (**Bug B**):
  non-constraint rule variable `x₂ ∈ {x₁, x₂} \ Var(φ)` appearing in `t₁` in
  `{ g → #b0000, g → #b0001, f(x₁, x₂) → f((x₁ + #b0001) + (x₂ - x₂), x₂) [x₁ <_U #b0100] }`
  breaks both literal Theorem 3 (with constant `u, v` and zero extra variables) and literal
  Theorem 4.
- `counterexample_teiri3_loop_var_in_other_arg` (**Bug C**): 1-rule deterministic, confluent,
  regular BV-LCTRS `f(x₁, x₂) → f(x₁ + #b0001, ((x₂ + x₂) + x₂) - (x₁ + x₁)) [x₁ ≠ x₂]` with zero
  extra variables and `RhsConstraintVarsClosed` breaks literal Theorem 4 because `x₁ ∈ Var(t₂)`.
- `nonvacuity_teiri2_even_step`: non-degenerate 4-bit BV-LCTRS with even step `#b0110` (`a = 1`),
  satisfying `IsSingletonSelfLoop`, `RepairedTeiri2Hyp`, `procSSR = {∅}`, and `ChainFree`
  (outside the odd-step scope of Theorem 4).
-/

public section

namespace Papers.arxiv_2307_14094

/-- Countable natural-number-indexed variable family over the empty user-sort universe. -/
abbrev NatVar : SortExpr Empty → Type := fun _ => ℕ

/-! ### Shared Concrete Helpers -/

section ConcreteHelpers

/-- Default zero valuation on `NatVar`. -/
private def zeroVal : Valuation (TheoryVar NatVar)
  | .bool, _ => false
  | .bv w, _ => BitVec.zero w

/-- Convert a valuation on `NatVar` to a value substitution on any signature over `Empty` user
sorts. -/
private def valSubst {Sig : BVSignature.{0, 0, 0} Empty} (σ : Valuation (TheoryVar NatVar)) :
    Subst Sig NatVar
  | .theory ts, x => Term.val ts (σ ts x)
  | .user u, _ => Empty.elim u

/-- Substituting `valSubst σ` into `Term.ofTheory tt` produces a ground theory term that reduces
in `R` to `Term.val s (tt.eval σ)`. -/
private theorem reflTransGen_ofTheory_valSubst {Sig : BVSignature.{0, 0, 0} Empty}
    {R : LCTRS Sig NatVar} {s : TheorySort}
    (tt : TheoryTerm Sig.ext (TheoryVar NatVar) s) (σ : Valuation (TheoryVar NatVar)) :
    Relation.ReflTransGen (Step R)
      ((Term.ofTheory (Sig := Sig) tt).subst (valSubst σ))
      (Term.val s (tt.eval σ)) := by
  let θ : ∀ ts, TheoryVar NatVar ts → TheoryTerm Sig.ext (TheoryVar NatVar) ts :=
    fun ts x => TheoryTerm.val ts (σ ts x)
  have hsubst : (Term.ofTheory (Sig := Sig) tt).subst (valSubst σ) =
      Term.ofTheory (tt.subst θ) :=
    Term.ofTheory_subst_of_valuation tt (valSubst σ) σ (fun _ _ _ => rfl)
  have hclosed : (tt.subst θ).vars = ∅ := by
    have haux : ∀ {s' : TheorySort} (t : TheoryTerm Sig.ext (TheoryVar NatVar) s'),
        (t.subst θ).vars = ∅ := by
      intro s' t
      induction t with
      | var x => simp [θ]
      | app f args ih =>
        ext p
        simp only [TheoryTerm.subst_app, TheoryTerm.vars_app, Set.mem_iUnion,
          Set.mem_empty_iff_false, iff_false, not_exists]
        intro j hp
        rw [ih j] at hp
        exact hp
    exact haux tt
  have hev : (tt.subst θ).eval σ = tt.eval σ := by
    rw [TheoryTerm.eval_subst]
    apply TheoryTerm.eval_congr
    intro p _
    simp [θ]
  rw [hsubst, ← hev]
  exact reflTransGen_ofTheory_eval _ hclosed σ

/-- Congruence lifting of `ReflTransGen (Step R)` into both arguments of `bvAdd 4`. -/
private theorem reflTransGen_cong_bvAdd4 {Sig : BVSignature.{0, 0, 0} Empty}
    {R : LCTRS Sig NatVar} {a₁ a₂ b₁ b₂ : Term Sig NatVar (.theory (.bv 4))}
    (ha : Relation.ReflTransGen (Step R) a₁ a₂)
    (hb : Relation.ReflTransGen (Step R) b₁ b₂) :
    Relation.ReflTransGen (Step R)
      (Term.theory (.bvAdd 4) (fun j => if j.val = 0 then a₁ else b₁))
      (Term.theory (.bvAdd 4) (fun j => if j.val = 0 then a₂ else b₂)) := by
  have hleft : Relation.ReflTransGen (Step R)
      (Term.theory (.bvAdd 4) (fun j => if j.val = 0 then a₁ else b₁))
      (Term.theory (.bvAdd 4) (fun j => if j.val = 0 then a₂ else b₁)) := by
    induction ha with
    | refl => exact .refl
    | @tail u v _ hstep ih =>
      refine ih.tail ?_
      have hupd : Function.update (fun j : Fin 2 => if j.val = 0 then u else b₁) 0 v =
          (fun j : Fin 2 => if j.val = 0 then v else b₁) := by
        funext j; fin_cases j <;> rfl
      rw [← hupd]
      exact Step.congTheory (.bvAdd 4) _ 0 (by simpa using hstep)
  have hright : Relation.ReflTransGen (Step R)
      (Term.theory (.bvAdd 4) (fun j => if j.val = 0 then a₂ else b₁))
      (Term.theory (.bvAdd 4) (fun j => if j.val = 0 then a₂ else b₂)) := by
    induction hb with
    | refl => exact .refl
    | @tail u v _ hstep ih =>
      refine ih.tail ?_
      have hupd : Function.update (fun j : Fin 2 => if j.val = 0 then a₂ else u) 1 v =
          (fun j : Fin 2 => if j.val = 0 then a₂ else v) := by
        funext j; fin_cases j <;> rfl
      rw [← hupd]
      exact Step.congTheory (.bvAdd 4) _ 1 (by simpa using hstep)
  exact hleft.trans hright

/-- Congruence lifting of `ReflTransGen (Step R)` into both arguments of `bvSub 4`. -/
private theorem reflTransGen_cong_bvSub4 {Sig : BVSignature.{0, 0, 0} Empty}
    {R : LCTRS Sig NatVar} {a₁ a₂ b₁ b₂ : Term Sig NatVar (.theory (.bv 4))}
    (ha : Relation.ReflTransGen (Step R) a₁ a₂)
    (hb : Relation.ReflTransGen (Step R) b₁ b₂) :
    Relation.ReflTransGen (Step R)
      (Term.theory (.bvSub 4) (fun j => if j.val = 0 then a₁ else b₁))
      (Term.theory (.bvSub 4) (fun j => if j.val = 0 then a₂ else b₂)) := by
  have hleft : Relation.ReflTransGen (Step R)
      (Term.theory (.bvSub 4) (fun j => if j.val = 0 then a₁ else b₁))
      (Term.theory (.bvSub 4) (fun j => if j.val = 0 then a₂ else b₁)) := by
    induction ha with
    | refl => exact .refl
    | @tail u v _ hstep ih =>
      refine ih.tail ?_
      have hupd : Function.update (fun j : Fin 2 => if j.val = 0 then u else b₁) 0 v =
          (fun j : Fin 2 => if j.val = 0 then v else b₁) := by
        funext j; fin_cases j <;> rfl
      rw [← hupd]
      exact Step.congTheory (.bvSub 4) _ 0 (by simpa using hstep)
  have hright : Relation.ReflTransGen (Step R)
      (Term.theory (.bvSub 4) (fun j => if j.val = 0 then a₂ else b₁))
      (Term.theory (.bvSub 4) (fun j => if j.val = 0 then a₂ else b₂)) := by
    induction hb with
    | refl => exact .refl
    | @tail u v _ hstep ih =>
      refine ih.tail ?_
      have hupd : Function.update (fun j : Fin 2 => if j.val = 0 then a₂ else u) 1 v =
          (fun j : Fin 2 => if j.val = 0 then a₂ else v) := by
        funext j; fin_cases j <;> rfl
      rw [← hupd]
      exact Step.congTheory (.bvSub 4) _ 1 (by simpa using hstep)
  exact hleft.trans hright

/-- Convenience constant `bvStepConst 4 0 0#3 = 1#4`. -/
private theorem bvStepConst_4_0_0 : bvStepConst 4 0 (0#3) = 1#4 := by
  apply BitVec.eq_of_toNat_eq
  rw [bvStepConst_toNat (by omega)]
  rfl

/-- Convenience constant `bvPow2 4 0 = 1#4`. -/
private theorem bvPow2_4_0 : bvPow2 4 0 = 1#4 := by
  apply BitVec.eq_of_toNat_eq
  rw [bvPow2_toNat (by omega)]
  rfl

/-- Convenience constant `bvStepConst 4 1 1#2 = 6#4`. -/
private theorem bvStepConst_4_1_1 : bvStepConst 4 1 (1#2) = 6#4 := by
  apply BitVec.eq_of_toNat_eq
  rw [bvStepConst_toNat (by omega)]
  rfl

/-- Convenience constant `bvPow2 4 1 = 2#4`. -/
private theorem bvPow2_4_1 : bvPow2 4 1 = 2#4 := by
  apply BitVec.eq_of_toNat_eq
  rw [bvPow2_toNat (by omega)]
  rfl

/-- Helper: if `sr.extraConstraintVars = ∅`, then `sr.existsExtra σ ↔ sr.constraint.eval σ = true`.
-/
private theorem existsExtra_iff_of_empty {UserSort : Type _}
    {Sig : BVSignature UserSort} {Var : SortExpr UserSort → Type _}
    {sr : SingletonRule Sig Var} (hempty : sr.extraConstraintVars = ∅)
    (σ : Valuation (TheoryVar Var)) :
    sr.existsExtra σ ↔ sr.constraint.eval σ = true := by
  rw [SingletonRule.existsExtra_iff]
  constructor
  · rintro ⟨σ', hσ'_out, hσ'_ev⟩
    rw [← hσ'_ev]
    apply TheoryTerm.eval_congr
    intro p _
    have hnot : p ∉ sr.extraConstraintVars := by rw [hempty]; exact False.elim
    exact (hσ'_out p hnot).symm
  · intro h
    exact ⟨σ, fun _ _ => rfl, h⟩

/-- Helper: updating variable `0` leaves distinct variable `1` of sort `bv 4` unchanged. -/
private theorem update_bv4_zero_at_one (σ : Valuation (TheoryVar NatVar)) (b : BitVec 4) :
    σ.update (s := .bv 4) (0 : TheoryVar NatVar (.bv 4)) b (.bv 4) (1 : TheoryVar NatVar (.bv 4)) =
      σ (.bv 4) 1 :=
  Valuation.update_same_sort_ne (s := .bv 4) σ (x := (0 : ℕ)) (y := (1 : ℕ)) (by decide) b

end ConcreteHelpers

/-! ### Bug A: Extra Logical Variable `y ∈ Var(φ) \ {x₁}` -/

section CounterexampleA

/-- Term symbol for the Bug A counterexample: unary `f : bv_4 → bv_4`. -/
inductive SymA : Type where
  /-- The single unary defined symbol `f`. -/
  | f : SymA
  deriving DecidableEq

/-- Signature for Bug A (`f : bv_4 → bv_4`). -/
abbrev sigA : BVSignature.{0, 0, 0} Empty where
  ext := ExtraTheory.empty
  TermSym := SymA
  arity := fun _ => 1
  argSort := fun _ _ => .theory (.bv 4)
  retSort := fun _ => .theory (.bv 4)

/-- Right-hand side theory term `x₁ + #b0001` for Bug A (`x₁ = 0`). -/
def rhsTheoryA : TheoryTerm sigA.ext (TheoryVar NatVar) (.bv 4) :=
  TheoryTerm.bvAdd (.var 0) (.bvConst 1#4)

/-- Constraint `x₁ ≠_{bv_4} y` for Bug A (`x₁ = 0`, `y = 1`). -/
def constraintA : TheoryTerm sigA.ext (TheoryVar NatVar) .bool :=
  TheoryTerm.bvNe (.var (s := .bv 4) 0) (.var (s := .bv 4) 1)

/-- The single rewrite rule `f(x₁) → f(x₁ + #b0001) [x₁ ≠ y]`. -/
def ruleA : Rule sigA NatVar where
  lhsRoot := SymA.f
  lhsArgs := fun _ => .var 0
  rhs := Term.func (Sig := sigA) SymA.f fun _ => Term.ofTheory rhsTheoryA
  constraint := constraintA
  rhs_extra_theory := by
    intro p hp _
    simp only [rhsTheoryA, Term.vars_func, Set.mem_iUnion, Term.vars_ofTheory,
      TheoryTerm.vars_bvAdd, TheoryTerm.vars_var, TheoryTerm.vars_bvConst, Set.union_empty,
      Set.mem_image, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, _, rfl, rfl⟩
    exact ⟨.bv 4, rfl⟩

/-- The 1-rule BV-LCTRS `R_A = { f(x₁) → f(x₁ + #b0001) [x₁ ≠ y] }`. -/
def lctrsA : LCTRS sigA NatVar := { rules := {ruleA} }

/-- Singleton self-loop DP candidate `f#(x₁) → f#(x₁ + #b0001) [x₁ ≠ y]`. -/
abbrev srA : SingletonRule sigA NatVar where
  sym := SymA.f
  lhsVars := fun _ => 0
  lhsVars_injective := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂
  rhsArgs := fun _ => Term.ofTheory rhsTheoryA
  constraint := constraintA

private theorem srA_toDP_mem : srA.toDP ∈ dpSet lctrsA := by
  rw [mem_dpSet_iff]
  refine ⟨ruleA, rfl, ?_, ?_, ?_, ?_⟩
  · rw [SingletonRule.toDP_eq]; rfl
  · rw [SingletonRule.toDP_eq]; rfl
  · rw [SingletonRule.toDP_eq]
    exact (isDefined_iff lctrsA SymA.f).mpr ⟨ruleA, rfl, rfl⟩
  · rw [SingletonRule.toDP_eq, MarkedTerm.unmark_mk]
    exact Term.Subterm.refl _

private theorem srA_constraint_vars :
    constraintA.vars = {⟨.bv 4, (0 : ℕ)⟩, ⟨.bv 4, (1 : ℕ)⟩} := by
  ext p
  simp only [constraintA, TheoryTerm.vars_bvNe, TheoryTerm.vars_var, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem srA_rhsTheoryOnConstraint : srA.RhsTheoryOnConstraint := by
  rw [SingletonRule.rhsTheoryOnConstraint_iff]
  intro j _
  exact ⟨.bv 4, rfl, rhsTheoryA, castTheoryTerm_rfl _⟩

private theorem srA_rhsConstraintVarsClosed : srA.RhsConstraintVarsClosed := by
  rw [SingletonRule.rhsConstraintVarsClosed_iff]
  intro j _ p hp
  rw [Set.mem_inter_iff] at hp
  rcases hp with ⟨h1, _⟩
  simp only [rhsTheoryA, Term.vars_ofTheory, TheoryTerm.vars_bvAdd, TheoryTerm.vars_var,
    TheoryTerm.vars_bvConst, Set.union_empty, Set.mem_image, Set.mem_singleton_iff] at h1
  rcases h1 with ⟨_, rfl, rfl⟩
  rw [SingletonRule.mem_constraintLiftedVars_iff]
  refine ⟨⟨.bv 4, 0⟩, ?_, rfl⟩
  rw [srA_constraint_vars]
  simp

private theorem srA_preserves : srA.PreservesConstraint {j | j ≠ 0} := by
  rw [SingletonRule.preservesConstraint_iff]
  refine ⟨?_, srA_rhsTheoryOnConstraint, ?_⟩
  · intro k _
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    rw [SingletonRule.mem_constraintLiftedVars_iff]
    refine ⟨⟨.bv 4, 0⟩, ?_, rfl⟩
    rw [srA_constraint_vars]
    simp
  · intro σ
    have hEq : srA.applyRhsVal srA_rhsTheoryOnConstraint {j | j ≠ 0} σ = σ := by
      funext ts x
      apply srA.applyRhsVal_of_not_mem
      intro j hj
      exact absurd (Subsingleton.elim j 0) hj
    rw [hEq]

private def valA (m : ℕ) : Valuation (TheoryVar NatVar)
  | .bool, _ => false
  | .bv w, x =>
    if hw : w = 4 then
      hw ▸ (if x = 0 then BitVec.ofNat 4 m else BitVec.ofNat 4 (m + 1))
    else
      BitVec.zero w

private theorem srA_step_chain (k : ℕ) :
    srA.toDP.Respects (valSubst (valA k)) ∧
    Relation.ReflTransGen (MarkedStep lctrsA)
      (srA.toDP.rhs.subst (valSubst (valA k)))
      (srA.toDP.lhs.subst (valSubst (valA (k + 1)))) := by
  constructor
  · rw [DP.respects_iff]
    refine ⟨?_, ?_⟩
    · rw [Subst.satisfies_iff]
      refine ⟨valA k, fun ts x _ => rfl, ?_⟩
      rw [SingletonRule.toDP_eq]
      simp only [constraintA, TheoryTerm.eval_bvNe, TheoryTerm.eval_var]
      have hne : BitVec.ofNat 4 k ≠ BitVec.ofNat 4 (k + 1) := by
        intro h
        have hto := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hto
        omega
      simpa [valA, beq_iff_eq] using hne
    · intro p hp hnot
      rw [SingletonRule.toDP_eq] at hp hnot
      simp only [rhsTheoryA, MarkedTerm.vars_mk, Set.mem_iUnion, Term.vars_ofTheory,
        TheoryTerm.vars_bvAdd, TheoryTerm.vars_var, TheoryTerm.vars_bvConst, Set.union_empty,
        Set.mem_image, Set.mem_singleton_iff, Term.vars_var] at hp hnot
      rcases hp with ⟨_, _, rfl, rfl⟩
      exact absurd ⟨0, rfl⟩ hnot
  · rw [SingletonRule.toDP_eq]
    simp only [MarkedTerm.subst_mk]
    rw [reflTransGen_markedStep_iff]
    intro j
    simp only [Term.subst_var]
    have hstep := reflTransGen_ofTheory_valSubst (R := lctrsA) rhsTheoryA (valA k)
    have hev : rhsTheoryA.eval (valA k) = BitVec.ofNat 4 (k + 1) := by
      simp only [rhsTheoryA, TheoryTerm.eval_bvAdd, TheoryTerm.eval_var, TheoryTerm.eval_bvConst,
        valA, ↓reduceDIte, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
    rw [hev] at hstep
    simpa [valSubst, valA] using hstep

private theorem srA_isSingletonSelfLoop : srA.IsSingletonSelfLoop lctrsA := by
  rw [SingletonRule.isSingletonSelfLoop_iff, SingletonRule.formsSelfLoop_iff,
    SingletonRule.constraintSatisfiable_iff, chainStep_iff]
  refine ⟨⟨valSubst (valA 0), valSubst (valA 1), (srA_step_chain 0).1, (srA_step_chain 1).1,
    (srA_step_chain 0).2⟩, ⟨valA 0, ?_⟩⟩
  simp [constraintA, valA]

private theorem srA_not_chainFree : ¬ ChainFree lctrsA srA.toDPProblem := by
  rw [chainFree_iff, not_not, hasInfiniteChain_iff]
  exact ⟨fun _ => srA.toDP, fun m => valSubst (valA m),
    fun _ => by rw [SingletonRule.toDPProblem_eq]; rfl,
    fun k => (srA_step_chain k).1, fun k => (srA_step_chain k).2⟩

/-- **Disproof of literal Theorem 3 (`\label{teiri2}`, `main.tex:473-564`) via Bug A**:
the 1-rule BV-LCTRS `f(x₁) → f(x₁ + #b0001) [x₁ ≠ y]` satisfies all standing assumptions
(`srA.toDP ∈ dpSet lctrsA`, `IsSingletonSelfLoop`), `RhsConstraintVarsClosed`, and
`LiteralTeiri2Hyp` (with `a = 0`, `u = y`, `v = y + #b0001`), yet `{srA.toDP}` admits an infinite
dependency chain. -/
theorem counterexample_teiri2_extra_var :
    srA.toDP ∈ dpSet lctrsA ∧
    srA.IsSingletonSelfLoop lctrsA ∧
    srA.RhsConstraintVarsClosed ∧
    srA.LiteralTeiri2Hyp 0 4 rfl ∧
    ¬ ChainFree lctrsA srA.toDPProblem := by
  refine ⟨srA_toDP_mem, srA_isSingletonSelfLoop, srA_rhsConstraintVarsClosed, ?_,
    srA_not_chainFree⟩
  rw [SingletonRule.literalTeiri2Hyp_iff]
  refine ⟨srA_preserves, 0, by omega, 0#3, rhsTheoryA, castTheoryTerm_rfl _, ?_,
    srA_rhsTheoryOnConstraint, .var (s := .bv 4) 1, TheoryTerm.bvAdd (.var 1) (.bvConst 1#4),
    ?_, ?_, ?_, ?_⟩
  · intro σ
    simp only [rhsTheoryA, TheoryTerm.eval_bvAdd, TheoryTerm.eval_var, TheoryTerm.eval_bvConst,
      castTheoryVar_rfl, bvStepConst_4_0_0]
    abel
  · rw [srA_constraint_vars]; simp
  · rw [srA_constraint_vars]; simp
  · intro σ _
    have hy_inv : srA.applyRhsVal srA_rhsTheoryOnConstraint Set.univ σ (.bv 4) 1 =
        σ (.bv 4) 1 := by
      apply srA.applyRhsVal_of_not_mem
      intro j _ heq
      have h01 : (0 : ℕ) = 1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      omega
    refine ⟨?_, ?_, ?_⟩
    · simp [hy_inv]
    · simp [hy_inv]
    · simp only [TheoryTerm.eval_bvAdd, TheoryTerm.eval_var, TheoryTerm.eval_bvConst, bvPow2_4_0]
      have hsub : σ (.bv 4) 1 + 1#4 - σ (.bv 4) 1 = 1#4 := by abel
      rw [hsub]
      rfl
  · intro σ
    by_cases hmax : (σ (.bv 4) 1).toNat < 15
    · left
      intro b
      dsimp only
      intro hcon
      simp only [constraintA, TheoryTerm.eval_bvNe, TheoryTerm.eval_var, castTheoryVar_rfl,
        Valuation.update_self, update_bv4_zero_at_one, TheoryTerm.eval_bvAdd,
        TheoryTerm.eval_bvConst] at hcon ⊢
      have hne : b ≠ σ (.bv 4) 1 := by
        simpa [beq_iff_eq] using hcon
      have hne_nat : b.toNat ≠ (σ (.bv 4) 1).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
      have h1 : (1#4 : BitVec 4).toNat = 1 := rfl
      have hadd_nat : (σ (.bv 4) 1 + 1#4).toNat = (σ (.bv 4) 1).toNat + 1 := by
        rw [BitVec.toNat_add, h1]
        exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide, BitVec.ult_eq_decide,
        decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, hadd_nat]
      omega
    · right
      intro b
      dsimp only
      intro hcon
      simp only [constraintA, TheoryTerm.eval_bvNe, TheoryTerm.eval_var, castTheoryVar_rfl,
        Valuation.update_self, update_bv4_zero_at_one, TheoryTerm.eval_bvAdd,
        TheoryTerm.eval_bvConst] at hcon ⊢
      have hne : b ≠ σ (.bv 4) 1 := by
        simpa [beq_iff_eq] using hcon
      have hne_nat : b.toNat ≠ (σ (.bv 4) 1).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
      have h15 : (σ (.bv 4) 1).toNat = 15 := by
        have hlt := (σ (.bv 4) 1).isLt
        omega
      have hadd_nat : (σ (.bv 4) 1 + 1#4).toNat = 0 := by
        rw [BitVec.toNat_add, h15]
        rfl
      have hblt := b.isLt
      rw [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, decide_eq_true_eq,
        hadd_nat, h15]
      omega

/-- **Disproof of literal Theorem 4 (`\label{teiri3}`, `main.tex:664-703`) via Bug A**:
the same 1-rule BV-LCTRS `f(x₁) → f(x₁ + #b0001) [x₁ ≠ y]` satisfies all standing assumptions,
`RhsConstraintVarsClosed`, and `LiteralTeiri3Hyp`, yet `{srA.toDP}` admits an infinite chain. -/
theorem counterexample_teiri3_extra_var :
    srA.toDP ∈ dpSet lctrsA ∧
    srA.IsSingletonSelfLoop lctrsA ∧
    srA.RhsConstraintVarsClosed ∧
    srA.LiteralTeiri3Hyp 0 4 rfl ∧
    ¬ ChainFree lctrsA srA.toDPProblem := by
  refine ⟨srA_toDP_mem, srA_isSingletonSelfLoop, srA_rhsConstraintVarsClosed, ?_,
    srA_not_chainFree⟩
  rw [SingletonRule.literalTeiri3Hyp_iff]
  refine ⟨by omega, srA_preserves, 0#3, rhsTheoryA, castTheoryTerm_rfl _, ?_, ?_⟩
  · intro σ
    simp only [rhsTheoryA, TheoryTerm.eval_bvAdd, TheoryTerm.eval_var, TheoryTerm.eval_bvConst,
      castTheoryVar_rfl, bvStepConst_4_0_0]
    abel
  · rintro ⟨σ, hσ⟩
    have h := hσ (σ (.bv 4) 1)
    simp only [constraintA, TheoryTerm.eval_bvNe, TheoryTerm.eval_var, castTheoryVar_rfl,
      Valuation.update_self, update_bv4_zero_at_one, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true] at h

end CounterexampleA

/-! ### Bug B: Non-Constraint Rule Variable in `t_j` (Even with Zero Extra Variables) -/

section CounterexampleB

/-- Term symbols for Bug B: binary `f : bv_4 × bv_4 → bv_4` and constant `g : → bv_4`. -/
inductive SymB : Type where
  /-- Binary loop symbol `f`. -/
  | f : SymB
  /-- Non-deterministic constant `g` reducing to `#b0000` or `#b0001`. -/
  | g : SymB
  deriving DecidableEq

/-- Signature for Bug B. -/
abbrev sigB : BVSignature.{0, 0, 0} Empty where
  ext := ExtraTheory.empty
  TermSym := SymB
  arity
    | .f => 2
    | .g => 0
  argSort
    | .f, _ => .theory (.bv 4)
    | .g, j => Fin.elim0 j
  retSort _ := .theory (.bv 4)

/-- Right-hand side theory term `(x₁ + #b0001) + (x₂ - x₂)` for Bug B (`x₁ = 0`, `x₂ = 1`). -/
def rhsTheoryB0 : TheoryTerm sigB.ext (TheoryVar NatVar) (.bv 4) :=
  .app (.bvAdd 4) fun k =>
    if k.val = 0 then
      .app (.bvAdd 4) (fun m => if m.val = 0 then .var 0 else TheoryTerm.val (.bv 4) 1#4)
    else
      .app (.bvSub 4) (fun m => if m.val = 0 then .var 1 else .var 1)

private theorem eval_rhsTheoryB0 (σ : Valuation (TheoryVar NatVar)) :
    rhsTheoryB0.eval σ = (σ (.bv 4) 0 + 1#4) + (σ (.bv 4) 1 - σ (.bv 4) 1) := by
  simp only [rhsTheoryB0, TheoryTerm.eval_app, TheorySym.eval_bvAdd, TheorySym.eval_bvSub,
    Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, TheoryTerm.eval_var,
    TheoryTerm.eval_val]

private theorem vars_rhsTheoryB0 :
    rhsTheoryB0.vars = {⟨.bv 4, (0 : ℕ)⟩, ⟨.bv 4, (1 : ℕ)⟩} := by
  ext p
  simp only [rhsTheoryB0, TheoryTerm.vars_app, Set.mem_iUnion, Fin.exists_fin_two,
    Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, TheoryTerm.vars_var,
    TheoryTerm.vars_val, Set.mem_empty_iff_false, or_false, or_self, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- Constraint `x₁ <_U #b0100` for Bug B (contains only `x₁`, zero extra variables). -/
def constraintB : TheoryTerm sigB.ext (TheoryVar NatVar) .bool :=
  TheoryTerm.bvUlt (.var (s := .bv 4) 0) (.bvConst 4#4)

/-- Rule `g → #b0000 [true]`. -/
def ruleBg0 : Rule sigB NatVar where
  lhsRoot := SymB.g
  lhsArgs := fun j => Fin.elim0 j
  rhs := Term.val (.bv 4) 0#4
  constraint := TheoryTerm.val .bool true
  rhs_extra_theory := by intro p hp; simp at hp

/-- Rule `g → #b0001 [true]`. -/
def ruleBg1 : Rule sigB NatVar where
  lhsRoot := SymB.g
  lhsArgs := fun j => Fin.elim0 j
  rhs := Term.val (.bv 4) 1#4
  constraint := TheoryTerm.val .bool true
  rhs_extra_theory := by intro p hp; simp at hp

/-- Rule `f(x₁, x₂) → f((x₁ + #b0001) + (x₂ - x₂), x₂) [x₁ <_U #b0100]`. -/
def ruleBf : Rule sigB NatVar where
  lhsRoot := SymB.f
  lhsArgs := fun j => if j.val = 0 then .var 0 else .var 1
  rhs := Term.func (Sig := sigB) SymB.f fun j =>
    if j.val = 0 then Term.ofTheory rhsTheoryB0 else .var 1
  constraint := constraintB
  rhs_extra_theory := by
    intro p hp _
    simp only [Term.vars_func, Set.mem_iUnion, Fin.exists_fin_two, Fin.val_zero, Fin.val_one,
      ↓reduceIte, Nat.one_ne_zero, Term.vars_ofTheory, vars_rhsTheoryB0, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff, Term.vars_var] at hp
    rcases hp with ⟨_, rfl | rfl, rfl⟩ | rfl <;> exact ⟨.bv 4, rfl⟩

/-- The 3-rule BV-LCTRS `R_B` for Bug B. -/
def lctrsB : LCTRS sigB NatVar := { rules := {ruleBg0, ruleBg1, ruleBf} }

/-- Singleton self-loop DP candidate `f#(x₁, x₂) → f#((x₁ + #b0001) + (x₂ - x₂), x₂) [x₁ <_U 4]`.
-/
abbrev srB : SingletonRule sigB NatVar where
  sym := SymB.f
  lhsVars := fun j => if j.val = 0 then 0 else 1
  lhsVars_injective := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso; have h01 : (0 : ℕ) = 1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · exfalso; have h10 : (1 : ℕ) = 0 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · rfl
  rhsArgs := fun j => if j.val = 0 then Term.ofTheory rhsTheoryB0 else .var 1
  constraint := constraintB

private theorem srB_toDP_mem : srB.toDP ∈ dpSet lctrsB := by
  rw [mem_dpSet_iff]
  refine ⟨ruleBf, by simp [lctrsB], ?_, ?_, ?_, ?_⟩
  · rw [SingletonRule.toDP_eq]
    dsimp only [ruleBf]
    congr 1; funext j; fin_cases j <;> rfl
  · rw [SingletonRule.toDP_eq]; rfl
  · rw [SingletonRule.toDP_eq]
    exact (isDefined_iff lctrsB SymB.f).mpr ⟨ruleBf, by simp [lctrsB], rfl⟩
  · rw [SingletonRule.toDP_eq, MarkedTerm.unmark_mk]
    exact Term.Subterm.refl _

private theorem srB_constraint_vars :
    constraintB.vars = {⟨.bv 4, (0 : ℕ)⟩} := by
  ext p
  simp [constraintB]

private theorem srB_extraVars_empty : srB.extraConstraintVars = ∅ := by
  ext p
  rw [SingletonRule.mem_extraConstraintVars_iff]
  change (p ∈ constraintB.vars ∧ _) ↔ p ∈ (∅ : Set _)
  rw [srB_constraint_vars]
  simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and, not_forall,
    not_not]
  rintro rfl
  exact ⟨0, rfl⟩

private theorem srB_rhsTheoryOnConstraint : srB.RhsTheoryOnConstraint := by
  rw [SingletonRule.rhsTheoryOnConstraint_iff]
  intro j hj
  rw [SingletonRule.mem_constraintLiftedVars_iff] at hj
  rcases hj with ⟨q, hq, heq⟩
  change q ∈ constraintB.vars at hq
  rw [srB_constraint_vars, Set.mem_singleton_iff] at hq
  subst hq
  fin_cases j
  · exact ⟨.bv 4, rfl, rhsTheoryB0, castTheoryTerm_rfl _⟩
  · exfalso
    have h01 : (0 : ℕ) = 1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    omega

private theorem srB_preserves : srB.PreservesConstraint {j | j ≠ 0} := by
  rw [SingletonRule.preservesConstraint_iff]
  refine ⟨?_, srB_rhsTheoryOnConstraint, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by fin_cases k <;> simp_all
    subst hk0
    rw [SingletonRule.mem_constraintLiftedVars_iff]
    exact ⟨⟨.bv 4, 0⟩, by change _ ∈ constraintB.vars; rw [srB_constraint_vars]; rfl, rfl⟩
  · intro σ
    rw [existsExtra_iff_of_empty srB_extraVars_empty,
      existsExtra_iff_of_empty srB_extraVars_empty]
    have h0 : srB.applyRhsVal srB_rhsTheoryOnConstraint {j | j ≠ 0} σ (.bv 4) 0 =
        σ (.bv 4) 0 := by
      apply srB.applyRhsVal_of_not_mem
      intro j hj heq
      fin_cases j
      · exact hj rfl
      · have h10 : (1 : ℕ) = 0 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        omega
    change constraintB.eval σ = true ↔
      constraintB.eval (srB.applyRhsVal srB_rhsTheoryOnConstraint {j | j ≠ 0} σ) = true
    simp only [constraintB, TheoryTerm.eval_bvUlt, TheoryTerm.eval_var, TheoryTerm.eval_bvConst]
    rw [h0]

/-- The non-value substitution `γB` mapping `x₁ ↦ #b0000` and `x₂ ↦ g`. -/
private def substB : Subst sigB NatVar
  | .theory .bool, _ => Term.val .bool false
  | .theory (.bv w), x =>
    if hw : w = 4 then
      hw ▸
        (if x = 0 then Term.val (.bv 4) 0#4
         else Term.func (Sig := sigB) SymB.g fun j => Fin.elim0 j)
    else
      Term.val (.bv w) (BitVec.zero w)
  | .user u, _ => Empty.elim u

private theorem step_g_zero :
    Step lctrsB (Term.func (Sig := sigB) (Var := NatVar) SymB.g fun j => Fin.elim0 j)
      (Term.val (.bv 4) 0#4) := by
  have hresp : ruleBg0.Respects substB := by
    rw [Rule.respects_iff, Subst.satisfies_iff]
    refine ⟨⟨zeroVal, fun _ _ h => by simp [ruleBg0] at h, by simp [ruleBg0]⟩, ?_⟩
    intro p hp; simp [ruleBg0] at hp
  have h := Step.rule (R := lctrsB) (ρ := ruleBg0) (by simp [lctrsB]) substB hresp
  have hlhs : ruleBg0.lhs.subst substB = Term.func (Sig := sigB) SymB.g fun j => Fin.elim0 j := by
    rw [Rule.lhs_eq, Term.subst_func]
    congr 1; funext j; exact Fin.elim0 j
  have hrhs : ruleBg0.rhs.subst substB = Term.val (.bv 4) 0#4 := by
    simp [ruleBg0]
  rwa [hlhs, hrhs] at h

private theorem step_g_one :
    Step lctrsB (Term.func (Sig := sigB) (Var := NatVar) SymB.g fun j => Fin.elim0 j)
      (Term.val (.bv 4) 1#4) := by
  have hresp : ruleBg1.Respects substB := by
    rw [Rule.respects_iff, Subst.satisfies_iff]
    refine ⟨⟨zeroVal, fun _ _ h => by simp [ruleBg1] at h, by simp [ruleBg1]⟩, ?_⟩
    intro p hp; simp [ruleBg1] at hp
  have h := Step.rule (R := lctrsB) (ρ := ruleBg1) (by simp [lctrsB]) substB hresp
  have hlhs : ruleBg1.lhs.subst substB = Term.func (Sig := sigB) SymB.g fun j => Fin.elim0 j := by
    rw [Rule.lhs_eq, Term.subst_func]
    congr 1; funext j; exact Fin.elim0 j
  have hrhs : ruleBg1.rhs.subst substB = Term.val (.bv 4) 1#4 := by
    simp [ruleBg1]
  rwa [hlhs, hrhs] at h

private theorem srB_self_chain :
    srB.toDP.Respects substB ∧
    Relation.ReflTransGen (MarkedStep lctrsB)
      (srB.toDP.rhs.subst substB) (srB.toDP.lhs.subst substB) := by
  constructor
  · rw [DP.respects_iff]
    refine ⟨?_, ?_⟩
    · rw [Subst.satisfies_iff]
      refine ⟨zeroVal, ?_, ?_⟩
      · intro ts x hx
        rw [SingletonRule.toDP_eq] at hx
        change ⟨ts, x⟩ ∈ constraintB.vars at hx
        rw [srB_constraint_vars, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟩
        rfl
      · rw [SingletonRule.toDP_eq]
        simp [constraintB, zeroVal]
    · intro p hp hnot
      rw [SingletonRule.toDP_eq] at hp hnot
      simp only [MarkedTerm.vars_mk, Set.mem_iUnion, Fin.exists_fin_two, Fin.val_zero, Fin.val_one,
        ↓reduceIte, Nat.one_ne_zero, Term.vars_ofTheory, vars_rhsTheoryB0, Set.mem_image,
        Set.mem_insert_iff, Set.mem_singleton_iff, Term.vars_var] at hp hnot
      rcases hp with ⟨_, rfl | rfl, rfl⟩ | rfl
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact absurd (Or.inr rfl) hnot
  · rw [SingletonRule.toDP_eq]
    simp only [MarkedTerm.subst_mk]
    rw [reflTransGen_markedStep_iff]
    intro j
    fin_cases j
    · -- Arg 0: `((0#4 + 1#4) + (g - g)) →* 0#4`.
      simp only [↓reduceIte, Term.subst_var]
      have hterm : (Term.ofTheory (Sig := sigB) rhsTheoryB0).subst substB =
          Term.theory (.bvAdd 4) fun k =>
            if k.val = 0 then
              Term.theory (.bvAdd 4) (fun m =>
                if m.val = 0 then Term.val (.bv 4) 0#4 else Term.val (.bv 4) 1#4)
            else
              Term.theory (.bvSub 4) (fun m =>
                if m.val = 0 then Term.func (Sig := sigB) SymB.g fun j => Fin.elim0 j
                else Term.func (Sig := sigB) SymB.g fun j => Fin.elim0 j) := by
        simp only [rhsTheoryB0, Term.ofTheory_app, Term.subst_theory]
        congr 1; funext k
        fin_cases k
        · simp only [↓reduceIte, Term.ofTheory_app, Term.subst_theory]
          congr 1; funext m; fin_cases m
          · simp [substB]
          · simp
        · simp only [Nat.one_ne_zero, ↓reduceIte, Term.ofTheory_app, Term.subst_theory]
          congr 1; funext m; fin_cases m <;> simp [substB]
      rw [hterm]
      have hleft : Relation.ReflTransGen (Step lctrsB)
          (Term.theory (.bvAdd 4) fun m =>
            if m.val = 0 then Term.val (.bv 4) 0#4 else Term.val (.bv 4) 1#4)
          (Term.val (.bv 4) 1#4) := by
        let vals : (m : Fin 2) → TheoryVal (.bv 4) := fun m => if m.val = 0 then 0#4 else 1#4
        have hstep := Step.evalCalc (R := lctrsB) (.bvAdd 4) (by simp) vals
        have hargs : (fun m : Fin 2 => Term.val (Sig := sigB) (Var := NatVar) (.bv 4) (vals m)) =
            (fun m => if m.val = 0 then Term.val (.bv 4) 0#4 else Term.val (.bv 4) 1#4) := by
          funext m; fin_cases m <;> rfl
        have heval : (TheorySym.bvAdd (Ext := sigB.ext) 4).eval vals = 1#4 := by
          simp [vals]
        rw [hargs, heval] at hstep
        exact Relation.ReflTransGen.single hstep
      have hright : Relation.ReflTransGen (Step lctrsB)
          (Term.theory (.bvSub 4) fun m =>
            if m.val = 0 then Term.func (Sig := sigB) SymB.g fun j => Fin.elim0 j
            else Term.func (Sig := sigB) SymB.g fun j => Fin.elim0 j)
          (Term.val (.bv 4) 15#4) := by
        have hsub_args := reflTransGen_cong_bvSub4
          (Relation.ReflTransGen.single step_g_zero)
          (Relation.ReflTransGen.single step_g_one)
        let vals : (m : Fin 2) → TheoryVal (.bv 4) := fun m => if m.val = 0 then 0#4 else 1#4
        have hcalc := Step.evalCalc (R := lctrsB) (.bvSub 4) (by simp) vals
        have hargs : (fun m : Fin 2 => Term.val (Sig := sigB) (Var := NatVar) (.bv 4) (vals m)) =
            (fun m => if m.val = 0 then Term.val (.bv 4) 0#4 else Term.val (.bv 4) 1#4) := by
          funext m; fin_cases m <;> rfl
        have heval : (TheorySym.bvSub (Ext := sigB.ext) 4).eval vals = 15#4 := by
          simp [vals]
        rw [hargs, heval] at hcalc
        exact hsub_args.tail hcalc
      have hcomb := reflTransGen_cong_bvAdd4 hleft hright
      let valsF : (m : Fin 2) → TheoryVal (.bv 4) := fun m => if m.val = 0 then 1#4 else 15#4
      have hfinal := Step.evalCalc (R := lctrsB) (.bvAdd 4) (by simp) valsF
      have hargsF : (fun m : Fin 2 => Term.val (Sig := sigB) (Var := NatVar) (.bv 4) (valsF m)) =
          (fun m => if m.val = 0 then Term.val (.bv 4) 1#4 else Term.val (.bv 4) 15#4) := by
        funext m; fin_cases m <;> rfl
      have hevalF : (TheorySym.bvAdd (Ext := sigB.ext) 4).eval valsF = 0#4 := by
        simp [valsF]
      rw [hargsF, hevalF] at hfinal
      exact hcomb.tail hfinal
    · -- Arg 1: `g →* g` by reflexivity.
      simp only [Nat.one_ne_zero, ↓reduceIte, Term.subst_var]
      exact .refl

private theorem srB_isSingletonSelfLoop : srB.IsSingletonSelfLoop lctrsB := by
  rw [SingletonRule.isSingletonSelfLoop_iff, SingletonRule.formsSelfLoop_iff,
    SingletonRule.constraintSatisfiable_iff, chainStep_iff]
  refine ⟨⟨substB, substB, srB_self_chain.1, srB_self_chain.1, srB_self_chain.2⟩,
    ⟨zeroVal, by simp [constraintB, zeroVal]⟩⟩

private theorem srB_not_chainFree : ¬ ChainFree lctrsB srB.toDPProblem := by
  rw [chainFree_iff, not_not, hasInfiniteChain_iff]
  exact ⟨fun _ => srB.toDP, fun _ => substB,
    fun _ => by rw [SingletonRule.toDPProblem_eq]; rfl,
    fun _ => srB_self_chain.1, fun _ => srB_self_chain.2⟩

/-- **Disproof of literal Theorem 3 (`\label{teiri2}`, `main.tex:473-564`) via Bug B**:
even with zero extra variables (`srB.extraConstraintVars = ∅`) and constant bounds `u = 4#4`,
`v = 0#4`, a non-constraint rule variable `x₂ ∈ {x₁, x₂} \ Var(φ)` occurring in `t₁` allows a
non-value instantiation `x₂ ↦ g` that breaks `ChainFree`. -/
theorem counterexample_teiri2_nonconstraint_var :
    srB.toDP ∈ dpSet lctrsB ∧
    srB.IsSingletonSelfLoop lctrsB ∧
    srB.extraConstraintVars = ∅ ∧
    srB.LiteralTeiri2Hyp 0 4 rfl ∧
    ¬ ChainFree lctrsB srB.toDPProblem := by
  refine ⟨srB_toDP_mem, srB_isSingletonSelfLoop, srB_extraVars_empty, ?_, srB_not_chainFree⟩
  rw [SingletonRule.literalTeiri2Hyp_iff]
  refine ⟨srB_preserves, 0, by omega, 0#3, rhsTheoryB0, castTheoryTerm_rfl _, ?_,
    srB_rhsTheoryOnConstraint, .bvConst 4#4, .bvConst 0#4, by simp, by simp, ?_, ?_⟩
  · intro σ
    rw [eval_rhsTheoryB0]
    simp only [castTheoryVar_rfl, Fin.val_zero, ↓reduceIte, bvStepConst_4_0_0]
    abel
  · intro σ _
    refine ⟨by simp, by simp, ?_⟩
    simp only [TheoryTerm.eval_bvConst, bvPow2_4_0]
    rfl
  · intro σ
    right
    intro b
    dsimp only
    intro hcon
    simp only [constraintB, TheoryTerm.eval_bvUlt, TheoryTerm.eval_var,
      TheoryTerm.eval_bvConst, castTheoryVar_rfl, Fin.val_zero, ↓reduceIte,
      Valuation.update_self] at hcon ⊢
    refine ⟨?_, hcon⟩
    rw [BitVec.ule_eq_decide, decide_eq_true_eq]
    exact Nat.zero_le _

/-- **Disproof of literal Theorem 4 (`\label{teiri3}`, `main.tex:664-703`) via Bug B**:
the same zero-extra-variable BV-LCTRS `lctrsB` satisfies all standing assumptions and
`LiteralTeiri3Hyp`, yet `{srB.toDP}` admits an infinite chain. -/
theorem counterexample_teiri3_nonconstraint_var :
    srB.toDP ∈ dpSet lctrsB ∧
    srB.IsSingletonSelfLoop lctrsB ∧
    srB.extraConstraintVars = ∅ ∧
    srB.LiteralTeiri3Hyp 0 4 rfl ∧
    ¬ ChainFree lctrsB srB.toDPProblem := by
  refine ⟨srB_toDP_mem, srB_isSingletonSelfLoop, srB_extraVars_empty, ?_, srB_not_chainFree⟩
  rw [SingletonRule.literalTeiri3Hyp_iff]
  refine ⟨by omega, srB_preserves, 0#3, rhsTheoryB0, castTheoryTerm_rfl _, ?_, ?_⟩
  · intro σ
    rw [eval_rhsTheoryB0]
    simp only [castTheoryVar_rfl, Fin.val_zero, ↓reduceIte, bvStepConst_4_0_0]
    abel
  · rintro ⟨σ, hσ⟩
    have h := hσ 4#4
    simp [constraintB] at h

end CounterexampleB

/-! ### Bug C: Loop Variable `x_i` Appearing in Another Argument `t_j` (`j ≠ i`) in Theorem 4 -/

section CounterexampleC

/-- Term symbol for Bug C: single binary symbol `f : bv_4 × bv_4 → bv_4`. -/
inductive SymC : Type where
  /-- Binary symbol `f`. -/
  | f : SymC
  deriving DecidableEq

/-- Signature for Bug C (`f : bv_4 × bv_4 → bv_4`). -/
abbrev sigC : BVSignature.{0, 0, 0} Empty where
  ext := ExtraTheory.empty
  TermSym := SymC
  arity := fun _ => 2
  argSort := fun _ _ => .theory (.bv 4)
  retSort := fun _ => .theory (.bv 4)

/-- Right-hand side argument `t₁ = x₁ + #b0001` for Bug C. -/
def rhsTheoryC0 : TheoryTerm sigC.ext (TheoryVar NatVar) (.bv 4) :=
  TheoryTerm.bvAdd (.var 0) (.bvConst 1#4)

/-- Right-hand side argument `t₂ = ((x₂ + x₂) + x₂) - (x₁ + x₁)` for Bug C. -/
def rhsTheoryC1 : TheoryTerm sigC.ext (TheoryVar NatVar) (.bv 4) :=
  TheoryTerm.bvSub
    (TheoryTerm.bvAdd (TheoryTerm.bvAdd (.var 1) (.var 1)) (.var 1))
    (TheoryTerm.bvAdd (.var 0) (.var 0))

/-- Constraint `x₁ ≠_{bv_4} x₂` for Bug C. -/
def constraintC : TheoryTerm sigC.ext (TheoryVar NatVar) .bool :=
  TheoryTerm.bvNe (.var (s := .bv 4) 0) (.var (s := .bv 4) 1)

/-- The single deterministic, confluent, regular rule
`f(x₁, x₂) → f(x₁ + #b0001, ((x₂ + x₂) + x₂) - (x₁ + x₁)) [x₁ ≠ x₂]`. -/
def ruleC : Rule sigC NatVar where
  lhsRoot := SymC.f
  lhsArgs := fun j => if j.val = 0 then .var 0 else .var 1
  rhs := Term.func (Sig := sigC) SymC.f fun j =>
    if j.val = 0 then Term.ofTheory rhsTheoryC0 else Term.ofTheory rhsTheoryC1
  constraint := constraintC
  rhs_extra_theory := by
    intro p hp _
    simp only [Term.vars_func, Set.mem_iUnion, Fin.exists_fin_two, Fin.val_zero, Fin.val_one,
      ↓reduceIte, Nat.one_ne_zero] at hp
    rcases hp with h0 | h1
    · simp only [rhsTheoryC0, Term.vars_ofTheory, TheoryTerm.vars_bvAdd, TheoryTerm.vars_var,
        TheoryTerm.vars_bvConst, Set.union_empty, Set.mem_image, Set.mem_singleton_iff] at h0
      rcases h0 with ⟨_, rfl, rfl⟩
      exact ⟨.bv 4, rfl⟩
    · simp only [rhsTheoryC1, Term.vars_ofTheory, TheoryTerm.vars_bvSub, TheoryTerm.vars_bvAdd,
        TheoryTerm.vars_var, Set.mem_image, Set.mem_union, Set.mem_singleton_iff] at h1
      rcases h1 with ⟨_, ((rfl | rfl) | rfl) | (rfl | rfl), rfl⟩ <;> exact ⟨.bv 4, rfl⟩

/-- The 1-rule BV-LCTRS `R_C` for Bug C. -/
def lctrsC : LCTRS sigC NatVar := { rules := {ruleC} }

/-- Singleton self-loop DP candidate for Bug C. -/
abbrev srC : SingletonRule sigC NatVar where
  sym := SymC.f
  lhsVars := fun j => if j.val = 0 then 0 else 1
  lhsVars_injective := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso; have h01 : (0 : ℕ) = 1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · exfalso; have h10 : (1 : ℕ) = 0 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · rfl
  rhsArgs := fun j => if j.val = 0 then Term.ofTheory rhsTheoryC0 else Term.ofTheory rhsTheoryC1
  constraint := constraintC

private theorem srC_toDP_mem : srC.toDP ∈ dpSet lctrsC := by
  rw [mem_dpSet_iff]
  refine ⟨ruleC, rfl, ?_, ?_, ?_, ?_⟩
  · rw [SingletonRule.toDP_eq]
    dsimp only [ruleC]
    congr 1; funext j; fin_cases j <;> rfl
  · rw [SingletonRule.toDP_eq]; rfl
  · rw [SingletonRule.toDP_eq]
    exact (isDefined_iff lctrsC SymC.f).mpr ⟨ruleC, rfl, rfl⟩
  · rw [SingletonRule.toDP_eq, MarkedTerm.unmark_mk]
    exact Term.Subterm.refl _

private theorem srC_constraint_vars :
    constraintC.vars = {⟨.bv 4, (0 : ℕ)⟩, ⟨.bv 4, (1 : ℕ)⟩} := by
  ext p
  simp only [constraintC, TheoryTerm.vars_bvNe, TheoryTerm.vars_var, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem srC_extraVars_empty : srC.extraConstraintVars = ∅ := by
  ext p
  rw [SingletonRule.mem_extraConstraintVars_iff]
  change (p ∈ constraintC.vars ∧ _) ↔ p ∈ (∅ : Set _)
  rw [srC_constraint_vars]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
    not_and, not_forall, not_not]
  rintro (rfl | rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private theorem srC_rhsTheoryOnConstraint : srC.RhsTheoryOnConstraint := by
  rw [SingletonRule.rhsTheoryOnConstraint_iff]
  intro j _
  fin_cases j
  · exact ⟨.bv 4, rfl, rhsTheoryC0, castTheoryTerm_rfl _⟩
  · exact ⟨.bv 4, rfl, rhsTheoryC1, castTheoryTerm_rfl _⟩

private theorem srC_rhsConstraintVarsClosed : srC.RhsConstraintVarsClosed := by
  rw [SingletonRule.rhsConstraintVarsClosed_iff]
  intro j _ p hp
  rw [Set.mem_inter_iff] at hp
  rcases hp with ⟨_, h2⟩
  rw [SingletonRule.mem_lhsVarSet_iff] at h2
  rcases h2 with ⟨k, rfl⟩
  rw [SingletonRule.mem_constraintLiftedVars_iff]
  fin_cases k
  · exact ⟨⟨.bv 4, 0⟩, by change _ ∈ constraintC.vars; rw [srC_constraint_vars]; simp, rfl⟩
  · exact ⟨⟨.bv 4, 1⟩, by change _ ∈ constraintC.vars; rw [srC_constraint_vars]; simp, rfl⟩

private theorem bv4_three_eq_iff (a b : BitVec 4) :
    (a == ((b + b) + b) - (a + a)) = (a == b) := by
  have hiff : a = ((b + b) + b) - (a + a) ↔ a = b := by
    constructor
    · intro h
      have h3 : (3#4 : BitVec 4) * (b - a) = 0#4 := by
        have hsum : (b - a) + (b - a) + (b - a) = 0#4 := by
          have : (b - a) + (b - a) + (b - a) = (((b + b) + b) - (a + a)) - a := by abel
          rw [this, ← h]
          abel
        have hmul : (3#4 : BitVec 4) * (b - a) = (b - a) + (b - a) + (b - a) := by
          apply BitVec.eq_of_toNat_eq
          have h1 : (3#4 : BitVec 4).toNat = 3 := rfl
          simp only [BitVec.toNat_mul, BitVec.toNat_add, h1]
          omega
        rw [hmul, hsum]
      have hinv : (11#4 : BitVec 4) * (3#4 * (b - a)) = 0#4 := by
        rw [h3]
        rfl
      have h11 : (11#4 : BitVec 4) * 3#4 = 1#4 := rfl
      have hba : b - a = 0#4 := by
        calc b - a = 1#4 * (b - a) := by simp
          _ = ((11#4 : BitVec 4) * 3#4) * (b - a) := by rw [h11]
          _ = 11#4 * (3#4 * (b - a)) := by rw [mul_assoc]
          _ = 0#4 := hinv
      have hba' : b = a + (b - a) := by abel
      rw [hba] at hba'
      simpa using hba'.symm
    · rintro rfl
      abel
  cases h : (a == b)
  · have hne : a ≠ b := by simpa [beq_iff_eq] using h
    have hne' : a ≠ ((b + b) + b) - (a + a) := fun heq => hne (hiff.mp heq)
    simpa [beq_iff_eq] using hne'
  · have heq : a = b := by simpa [beq_iff_eq] using h
    have heq' : a = ((b + b) + b) - (a + a) := hiff.mpr heq
    simpa [beq_iff_eq] using heq'

private theorem srC_preserves : srC.PreservesConstraint {j | j ≠ 0} := by
  rw [SingletonRule.preservesConstraint_iff]
  refine ⟨?_, srC_rhsTheoryOnConstraint, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by fin_cases k <;> simp_all
    subst hk0
    rw [SingletonRule.mem_constraintLiftedVars_iff]
    exact ⟨⟨.bv 4, 0⟩, by change _ ∈ constraintC.vars; rw [srC_constraint_vars]; simp, rfl⟩
  · intro σ
    rw [existsExtra_iff_of_empty srC_extraVars_empty,
      existsExtra_iff_of_empty srC_extraVars_empty]
    have h0 : srC.applyRhsVal srC_rhsTheoryOnConstraint {j | j ≠ 0} σ (.bv 4) 0 =
        σ (.bv 4) 0 := by
      apply srC.applyRhsVal_of_not_mem
      intro j hj heq
      fin_cases j
      · exact hj rfl
      · have h10 : (1 : ℕ) = 0 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        omega
    have h1_mem : (⟨sigC.argSort srC.sym 1, srC.lhsVars 1⟩ : Σ s, NatVar s) ∈
        srC.constraintLiftedVars := by
      rw [SingletonRule.mem_constraintLiftedVars_iff]
      exact ⟨⟨.bv 4, 1⟩, by change _ ∈ constraintC.vars; rw [srC_constraint_vars]; simp, rfl⟩
    have h1 : srC.applyRhsVal srC_rhsTheoryOnConstraint {j | j ≠ 0} σ (.bv 4) 1 =
        rhsTheoryC1.eval σ := by
      simpa only [castTheoryVar_rfl, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] using
        srC.applyRhsVal_at_lhs (hTh := srC_rhsTheoryOnConstraint) (S := {j | j ≠ 0}) (j := 1) σ
          (by decide) rfl h1_mem (tt := rhsTheoryC1) (castTheoryTerm_rfl _)
    change constraintC.eval σ = true ↔
      constraintC.eval (srC.applyRhsVal srC_rhsTheoryOnConstraint {j | j ≠ 0} σ) = true
    simp only [constraintC, TheoryTerm.eval_bvNe, TheoryTerm.eval_var]
    rw [h0, h1]
    simp only [rhsTheoryC1, TheoryTerm.eval_bvSub, TheoryTerm.eval_bvAdd, TheoryTerm.eval_var,
      bv4_three_eq_iff]

/-- State sequence `(a_k, b_k)` for Bug C starting from `(0#4, 1#4)`. -/
private def seqC : ℕ → BitVec 4 × BitVec 4
  | 0 => (0#4, 1#4)
  | k + 1 =>
    let p := seqC k
    (p.1 + 1#4, ((p.2 + p.2) + p.2) - (p.1 + p.1))

private theorem seqC_diff_mod4 (k : ℕ) :
    ((seqC k).2 - (seqC k).1).toNat % 4 = 1 ∨ ((seqC k).2 - (seqC k).1).toNat % 4 = 2 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    set d : BitVec 4 := (seqC k).2 - (seqC k).1
    have hd' : (seqC (k + 1)).2 - (seqC (k + 1)).1 = ((d + d) + d) - 1#4 := by
      simp only [seqC, d]
      abel
    rw [hd']
    have hto : (((d + d) + d) - 1#4).toNat = (3 * d.toNat + 15) % 16 := by
      have h1 : (1#4 : BitVec 4).toNat = 1 := rfl
      simp only [BitVec.toNat_sub, BitVec.toNat_add, h1]
      omega
    rw [hto]
    have hlt := d.isLt
    omega

private theorem seqC_ne (k : ℕ) : (seqC k).1 ≠ (seqC k).2 := by
  intro heq
  have hsub : (seqC k).2 - (seqC k).1 = 0#4 := by rw [heq]; abel
  have hinv := seqC_diff_mod4 k
  rw [hsub] at hinv
  rcases hinv with h1 | h2
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)

private def valC (k : ℕ) : Valuation (TheoryVar NatVar)
  | .bool, _ => false
  | .bv w, x =>
    if hw : w = 4 then
      hw ▸ (if x = 0 then (seqC k).1 else (seqC k).2)
    else
      BitVec.zero w

private theorem srC_step_chain (k : ℕ) :
    srC.toDP.Respects (valSubst (valC k)) ∧
    Relation.ReflTransGen (MarkedStep lctrsC)
      (srC.toDP.rhs.subst (valSubst (valC k)))
      (srC.toDP.lhs.subst (valSubst (valC (k + 1)))) := by
  constructor
  · rw [DP.respects_iff]
    refine ⟨?_, ?_⟩
    · rw [Subst.satisfies_iff]
      refine ⟨valC k, fun ts x _ => rfl, ?_⟩
      rw [SingletonRule.toDP_eq]
      simp only [constraintC, TheoryTerm.eval_bvNe, TheoryTerm.eval_var, valC, ↓reduceDIte,
        ↓reduceIte]
      simpa [beq_iff_eq] using seqC_ne k
    · intro p hp hnot
      rw [SingletonRule.toDP_eq] at hp hnot
      simp only [rhsTheoryC0, rhsTheoryC1, MarkedTerm.vars_mk, Set.mem_iUnion, Fin.exists_fin_two,
        Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero, Term.vars_ofTheory,
        TheoryTerm.vars_bvAdd, TheoryTerm.vars_bvSub, TheoryTerm.vars_var, TheoryTerm.vars_bvConst,
        Set.union_empty, Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Term.vars_var]
        at hp hnot
      rcases hp with ⟨_, rfl, rfl⟩ | ⟨_, ((rfl | rfl) | rfl) | (rfl | rfl), rfl⟩
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inl rfl) hnot
  · rw [SingletonRule.toDP_eq]
    simp only [MarkedTerm.subst_mk]
    rw [reflTransGen_markedStep_iff]
    intro j
    fin_cases j
    · simp only [↓reduceIte, Term.subst_var]
      have hstep := reflTransGen_ofTheory_valSubst (R := lctrsC) rhsTheoryC0 (valC k)
      have hev : rhsTheoryC0.eval (valC k) = (seqC (k + 1)).1 := by
        simp [rhsTheoryC0, valC, seqC]
      rw [hev] at hstep
      simpa [valSubst, valC] using hstep
    · simp only [Nat.one_ne_zero, ↓reduceIte, Term.subst_var]
      have hstep := reflTransGen_ofTheory_valSubst (R := lctrsC) rhsTheoryC1 (valC k)
      have hev : rhsTheoryC1.eval (valC k) = (seqC (k + 1)).2 := by
        simp [rhsTheoryC1, valC, seqC]
      rw [hev] at hstep
      simpa [valSubst, valC] using hstep

private theorem srC_isSingletonSelfLoop : srC.IsSingletonSelfLoop lctrsC := by
  rw [SingletonRule.isSingletonSelfLoop_iff, SingletonRule.formsSelfLoop_iff,
    SingletonRule.constraintSatisfiable_iff, chainStep_iff]
  refine ⟨⟨valSubst (valC 0), valSubst (valC 1), (srC_step_chain 0).1, (srC_step_chain 1).1,
    (srC_step_chain 0).2⟩, ⟨valC 0, ?_⟩⟩
  simp [constraintC, valC, seqC]

private theorem srC_not_chainFree : ¬ ChainFree lctrsC srC.toDPProblem := by
  rw [chainFree_iff, not_not, hasInfiniteChain_iff]
  exact ⟨fun _ => srC.toDP, fun k => valSubst (valC k),
    fun _ => by rw [SingletonRule.toDPProblem_eq]; rfl,
    fun k => (srC_step_chain k).1, fun k => (srC_step_chain k).2⟩

/-- **Disproof of literal Theorem 4 (`\label{teiri3}`, `main.tex:664-703`) via Bug C**:
the 1-rule deterministic, confluent, regular BV-LCTRS
`f(x₁, x₂) → f(x₁ + #b0001, ((x₂ + x₂) + x₂) - (x₁ + x₁)) [x₁ ≠ x₂]` has zero extra variables
(`srC.extraConstraintVars = ∅`), satisfies `RhsConstraintVarsClosed`, `IsSingletonSelfLoop`, and
`LiteralTeiri3Hyp`, yet `{srC.toDP}` admits an infinite dependency chain because `x₁ ∈ Var(t₂)`. -/
theorem counterexample_teiri3_loop_var_in_other_arg :
    srC.toDP ∈ dpSet lctrsC ∧
    srC.IsSingletonSelfLoop lctrsC ∧
    srC.extraConstraintVars = ∅ ∧
    srC.RhsConstraintVarsClosed ∧
    srC.LiteralTeiri3Hyp 0 4 rfl ∧
    ¬ ChainFree lctrsC srC.toDPProblem := by
  refine ⟨srC_toDP_mem, srC_isSingletonSelfLoop, srC_extraVars_empty,
    srC_rhsConstraintVarsClosed, ?_, srC_not_chainFree⟩
  rw [SingletonRule.literalTeiri3Hyp_iff]
  refine ⟨by omega, srC_preserves, 0#3, rhsTheoryC0, castTheoryTerm_rfl _, ?_, ?_⟩
  · intro σ
    simp only [rhsTheoryC0, TheoryTerm.eval_bvAdd, TheoryTerm.eval_var, TheoryTerm.eval_bvConst,
      castTheoryVar_rfl, Fin.val_zero, ↓reduceIte, bvStepConst_4_0_0]
    abel
  · rintro ⟨σ, hσ⟩
    have h := hσ (σ (.bv 4) 1)
    simp only [constraintC, TheoryTerm.eval_bvNe, TheoryTerm.eval_var, castTheoryVar_rfl,
      Fin.val_zero, ↓reduceIte, Valuation.update_self, update_bv4_zero_at_one, beq_self_eq_true,
      Bool.not_true, Bool.false_eq_true] at h

end CounterexampleC

/-! ### Non-Degenerate Even-Step (`a = 1`) Joint Witness for Repaired Theorem 3 -/

section NonVacuityEvenStep

/-- Term symbol for the even-step (`a = 1`, step `#b0110`) witness: unary `f : bv_4 → bv_4`. -/
inductive SymD : Type where
  /-- Unary loop symbol `f`. -/
  | f : SymD
  deriving DecidableEq

/-- Signature for the even-step witness (`f : bv_4 → bv_4`). -/
abbrev sigD : BVSignature.{0, 0, 0} Empty where
  ext := ExtraTheory.empty
  TermSym := SymD
  arity := fun _ => 1
  argSort := fun _ _ => .theory (.bv 4)
  retSort := fun _ => .theory (.bv 4)

/-- Right-hand side theory term `x₁ + #b0110` (`#b0110 = 6 = (2 * 1 + 1) * 2^1`, so `a = 1`). -/
def rhsTheoryD : TheoryTerm sigD.ext (TheoryVar NatVar) (.bv 4) :=
  TheoryTerm.bvAdd (.var 0) (.bvConst 6#4)

/-- Constraint `x₁ <_U #b1110` (forbidden interval `[14, 16)` of width `2 = 2^1`). -/
def constraintD : TheoryTerm sigD.ext (TheoryVar NatVar) .bool :=
  TheoryTerm.bvUlt (.var (s := .bv 4) 0) (.bvConst 14#4)

/-- Rewrite rule `f(x₁) → f(x₁ + #b0110) [x₁ <_U #b1110]`. -/
def ruleD : Rule sigD NatVar where
  lhsRoot := SymD.f
  lhsArgs := fun _ => .var 0
  rhs := Term.func (Sig := sigD) SymD.f fun _ => Term.ofTheory rhsTheoryD
  constraint := constraintD
  rhs_extra_theory := by
    intro p hp _
    simp only [rhsTheoryD, Term.vars_func, Set.mem_iUnion, Term.vars_ofTheory,
      TheoryTerm.vars_bvAdd, TheoryTerm.vars_var, TheoryTerm.vars_bvConst, Set.union_empty,
      Set.mem_image, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, _, rfl, rfl⟩
    exact ⟨.bv 4, rfl⟩

/-- The 1-rule BV-LCTRS `R_D = { f(x₁) → f(x₁ + #b0110) [x₁ <_U #b1110] }`. -/
def lctrsD : LCTRS sigD NatVar := { rules := {ruleD} }

/-- Singleton self-loop DP candidate for the even-step (`a = 1`) witness. -/
abbrev srD : SingletonRule sigD NatVar where
  sym := SymD.f
  lhsVars := fun _ => 0
  lhsVars_injective := fun j₁ j₂ _ => Subsingleton.elim j₁ j₂
  rhsArgs := fun _ => Term.ofTheory rhsTheoryD
  constraint := constraintD

private def valD (b : BitVec 4) : Valuation (TheoryVar NatVar)
  | .bool, _ => false
  | .bv w, _ => if hw : w = 4 then hw ▸ b else BitVec.zero w

/-- **Non-degenerate even-step (`a = 1`) witness for `theorem_teiri2_repaired` and `procSSR`**:
the 4-bit BV-LCTRS `f(x₁) → f(x₁ + #b0110) [x₁ <_U #b1110]` has an even increment `#b0110 = 6`
(`a = 1`, outside Theorem 4's odd-step scope), forms a genuine self-loop (`0#4 → 6#4`), satisfies
`RepairedTeiri2Hyp` (with `a = 1`, `c = 1#2`, `u = 14#4`, `v = 0#4`), is removed by `procSSR`,
and is chain-free. -/
theorem nonvacuity_teiri2_even_step :
    srD.toDP ∈ dpSet lctrsD ∧
    srD.IsSingletonSelfLoop lctrsD ∧
    srD.RepairedTeiri2Hyp 0 4 rfl ∧
    procSSR (Sig := sigD) (Var := NatVar) srD.toDPProblem = {∅} ∧
    ChainFree lctrsD srD.toDPProblem := by
  have hmem : srD.toDP ∈ dpSet lctrsD := by
    rw [mem_dpSet_iff]
    refine ⟨ruleD, rfl, ?_, ?_, ?_, ?_⟩
    · rw [SingletonRule.toDP_eq]; rfl
    · rw [SingletonRule.toDP_eq]; rfl
    · rw [SingletonRule.toDP_eq]
      exact (isDefined_iff lctrsD SymD.f).mpr ⟨ruleD, rfl, rfl⟩
    · rw [SingletonRule.toDP_eq, MarkedTerm.unmark_mk]
      exact Term.Subterm.refl _
  have hcon_vars : constraintD.vars = {⟨.bv 4, (0 : ℕ)⟩} := by
    ext p; simp [constraintD]
  have hself : srD.IsSingletonSelfLoop lctrsD := by
    rw [SingletonRule.isSingletonSelfLoop_iff, SingletonRule.formsSelfLoop_iff,
      SingletonRule.constraintSatisfiable_iff, chainStep_iff]
    have hresp : ∀ b : BitVec 4, BitVec.ult b 14#4 = true →
        srD.toDP.Respects (valSubst (valD b)) := by
      intro b hb
      rw [DP.respects_iff]
      refine ⟨?_, ?_⟩
      · rw [Subst.satisfies_iff]
        refine ⟨valD b, fun _ _ _ => rfl, ?_⟩
        rw [SingletonRule.toDP_eq]
        simpa [constraintD, valD] using hb
      · intro p hp hnot
        rw [SingletonRule.toDP_eq] at hp hnot
        simp only [rhsTheoryD, MarkedTerm.vars_mk, Set.mem_iUnion, Term.vars_ofTheory,
          TheoryTerm.vars_bvAdd, TheoryTerm.vars_var, TheoryTerm.vars_bvConst, Set.union_empty,
          Set.mem_image, Set.mem_singleton_iff, Term.vars_var] at hp hnot
        rcases hp with ⟨_, _, rfl, rfl⟩
        exact absurd ⟨0, rfl⟩ hnot
    have hstep : Relation.ReflTransGen (MarkedStep lctrsD)
        (srD.toDP.rhs.subst (valSubst (valD 0#4)))
        (srD.toDP.lhs.subst (valSubst (valD 6#4))) := by
      rw [SingletonRule.toDP_eq]
      simp only [MarkedTerm.subst_mk]
      rw [reflTransGen_markedStep_iff]
      intro j
      simp only [Term.subst_var]
      have hs := reflTransGen_ofTheory_valSubst (R := lctrsD) rhsTheoryD (valD 0#4)
      have hev : rhsTheoryD.eval (valD 0#4) = 6#4 := by simp [rhsTheoryD, valD]
      rw [hev] at hs
      simpa [valSubst, valD] using hs
    exact ⟨⟨valSubst (valD 0#4), valSubst (valD 6#4), hresp 0#4 rfl, hresp 6#4 rfl, hstep⟩,
      ⟨valD 0#4, by simp [constraintD, valD]⟩⟩
  have hTh : srD.RhsTheoryOnConstraint := by
    rw [SingletonRule.rhsTheoryOnConstraint_iff]
    intro j _
    exact ⟨.bv 4, rfl, rhsTheoryD, castTheoryTerm_rfl _⟩
  have hpres : srD.PreservesConstraint {j | j ≠ 0} := by
    rw [SingletonRule.preservesConstraint_iff]
    refine ⟨?_, hTh, ?_⟩
    · intro k _
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      rw [SingletonRule.mem_constraintLiftedVars_iff]
      exact ⟨⟨.bv 4, 0⟩, by change _ ∈ constraintD.vars; rw [hcon_vars]; rfl, rfl⟩
    · intro σ
      have hEq : srD.applyRhsVal hTh {j | j ≠ 0} σ = σ := by
        funext ts x
        apply srD.applyRhsVal_of_not_mem
        intro j hj
        exact absurd (Subsingleton.elim j 0) hj
      rw [hEq]
  have hClosed : srD.RhsConstraintVarsClosed := by
    rw [SingletonRule.rhsConstraintVarsClosed_iff]
    intro j _ p hp
    rw [Set.mem_inter_iff] at hp
    rcases hp with ⟨h1, _⟩
    simp only [rhsTheoryD, Term.vars_ofTheory, TheoryTerm.vars_bvAdd, TheoryTerm.vars_var,
      TheoryTerm.vars_bvConst, Set.union_empty, Set.mem_image, Set.mem_singleton_iff] at h1
    rcases h1 with ⟨_, rfl, rfl⟩
    rw [SingletonRule.mem_constraintLiftedVars_iff]
    exact ⟨⟨.bv 4, 0⟩, by change _ ∈ constraintD.vars; rw [hcon_vars]; rfl, rfl⟩
  have hhyp : srD.RepairedTeiri2Hyp 0 4 rfl := by
    rw [SingletonRule.repairedTeiri2Hyp_iff]
    refine ⟨hpres, hClosed, 1, by omega, 1#2, rhsTheoryD, castTheoryTerm_rfl _, ?_, hTh,
      .bvConst 14#4, .bvConst 0#4, by simp, by simp, ?_, ?_⟩
    · intro σ
      simp only [rhsTheoryD, TheoryTerm.eval_bvAdd, TheoryTerm.eval_var, TheoryTerm.eval_bvConst,
        castTheoryVar_rfl, bvStepConst_4_1_1]
      abel
    · intro σ _
      refine ⟨by simp, by simp, ?_⟩
      simp only [TheoryTerm.eval_bvConst, bvPow2_4_1]
      rfl
    · intro σ
      right
      intro b
      dsimp only
      intro hcon
      simp only [constraintD, TheoryTerm.eval_bvUlt, TheoryTerm.eval_var,
        TheoryTerm.eval_bvConst, castTheoryVar_rfl, Valuation.update_self] at hcon ⊢
      refine ⟨?_, hcon⟩
      rw [BitVec.ule_eq_decide, decide_eq_true_eq]
      exact Nat.zero_le _
  exact ⟨hmem, hself, hhyp, procSSR_eq_empty_of_teiri2 hhyp,
    theorem_teiri2_repaired srD 0 4 rfl hhyp⟩

end NonVacuityEvenStep

end Papers.arxiv_2307_14094

end
