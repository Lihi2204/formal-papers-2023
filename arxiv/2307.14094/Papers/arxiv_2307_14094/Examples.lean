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

public import Papers.arxiv_2307_14094.DPFramework
public import Papers.arxiv_2307_14094.SelfLoopRemoval

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases

/-!
# Running Examples (Examples 1–4, Figure 1) and End-to-End Termination of `R_1`

This module formalizes all four running examples and Figure 1 of Ayuka Matsumi, Naoki Nishida,
Misaki Kojima, and Donghoon Shin, *On Singleton Self-Loop Removal for Termination of LCTRSs with
Bit-Vector Arithmetic* (`arXiv:2307.14094`), culminating in an end-to-end termination proof of
the running 4-bit counter BV-LCTRS `R_1` via the DP framework (`Proc_DG` + `Proc_SSR`).

## Main definitions

- `SymR1`, `sigR1`, `R1`: the 4-bit counting BV-LCTRS `R_1` from Example 1
  (`\label{ex:bv-lctrs}`, `main.tex:257-290`).
- `dp1`, `srP1`, `dp2`, `P1`: the dependency pairs `(1)`, `(2)` and singleton subproblem `P_1`
  from Example 2 (`\label{ex:DP}`, `main.tex:363-404`).
- `fig1Graph`: the 16-vertex acyclic directed graph on `BitVec 4` from Figure 1
  (`\label{fig:graph}`, `main.tex:454-465`).

## Main results

- `example1_reduction_sequence`: verifies the exact reduction trace from `cnt(#b0010)` to `#b0010`
  in Example 1 (`main.tex:284-289`).
- `dpSet_R1`, `depGraph_R1_edges`, `procDG_R1`: verifies `DP(R_1) = {(1), (2)}`, the exact edge
  set `{((1),(2)), ((2),(2))}` of `DG(DP(R_1))`, and `Proc_DG(DP(R_1)) = {P_1}` (Example 2).
- `fig1Graph_acyclic`, `example_fig1_chainFree`: verifies acyclicity of `fig1Graph` and deduces
  `ChainFree R1 P1` via `chainFree_of_acyclic_projection` (Figure 1).
- `example3_literal_uv_fails`: disproves the paper's literal `u = x + #b1000`, `v = x + #b1001`
  for Example 3 at `x = #b0000`, `i = #b1000` and records `(x + #b1001) - x = #b1001 ≠ #b0001`.
- `example3_repaired_teiri2`: verifies `srP1.RepairedTeiri2Hyp 1 4 rfl` with the repaired bounds
  `u = x`, `v = x + #b0001` and deduces `ChainFree R1 P1` (repaired Example 3).
- `example4_repaired_teiri3`: verifies `srP1.RepairedTeiri3Hyp 1 4 rfl`, `procSSR P1 = {∅}`, and
  `ChainFree R1 P1` (Example 4).
- `R1_terminating`: end-to-end proof that `R1` is terminating (`R1.Terminating`) combining
  Theorem 1, Theorem 2 (`procDG_isSound_finite`), and `procSSR_isSound`.
-/

public section

namespace Papers.arxiv_2307_14094

/-- Variable family for the running examples (`x = 0`, `i = 1`, `z = 2`). -/
abbrev R1Var : SortExpr Empty → Type := fun _ => ℕ

/-! ### Example 1: The 4-Bit Counting BV-LCTRS `R_1` -/

section Example1

/-- Term function symbols of `R_1` (`main.tex:270`): `cnt : bv_4 ⇒ bv_4` and
`u_1 : bv_4 × bv_4 × bv_4 ⇒ bv_4`. -/
inductive SymR1 : Type where
  /-- Entry-point symbol `cnt : bv_4 ⇒ bv_4`. -/
  | cnt : SymR1
  /-- Loop symbol `u_1 : bv_4 × bv_4 × bv_4 ⇒ bv_4`. -/
  | u1 : SymR1
  deriving DecidableEq

/-- Signature of `R_1` (`main.tex:270`). -/
abbrev sigR1 : BVSignature.{0, 0, 0} Empty where
  ext := ExtraTheory.empty
  TermSym := SymR1
  arity
    | .cnt => 1
    | .u1 => 3
  argSort
    | .cnt, _ => .theory (.bv 4)
    | .u1, _ => .theory (.bv 4)
  retSort _ := .theory (.bv 4)

/-- Pure theory term `i + #b0001` (`i = 1`). -/
def r1IncI : TheoryTerm sigR1.ext (TheoryVar R1Var) (.bv 4) :=
  .app (.bvAdd 4) fun k => match k.val with
    | 0 => .var 1
    | _ => TheoryTerm.val (.bv 4) 1#4

/-- Pure theory term `z + #b0001` (`z = 2`). -/
def r1IncZ : TheoryTerm sigR1.ext (TheoryVar R1Var) (.bv 4) :=
  .app (.bvAdd 4) fun k => match k.val with
    | 0 => .var 2
    | _ => TheoryTerm.val (.bv 4) 1#4

/-- Loop guard `i <_S x` (`x = 0`, `i = 1`). -/
def r1GuardLoop : TheoryTerm sigR1.ext (TheoryVar R1Var) .bool :=
  TheoryTerm.bvSlt (.var (s := .bv 4) 1) (.var (s := .bv 4) 0)

/-- Exit guard `i ≥_S x` (`x = 0`, `i = 1`). -/
def r1GuardExit : TheoryTerm sigR1.ext (TheoryVar R1Var) .bool :=
  TheoryTerm.bvSge (.var (s := .bv 4) 1) (.var (s := .bv 4) 0)

private theorem eval_r1IncI (σ : Valuation (TheoryVar R1Var)) :
    r1IncI.eval σ = σ (.bv 4) 1 + 1#4 := by
  simp [r1IncI]

private theorem eval_r1IncZ (σ : Valuation (TheoryVar R1Var)) :
    r1IncZ.eval σ = σ (.bv 4) 2 + 1#4 := by
  simp [r1IncZ]

private theorem vars_r1IncI : r1IncI.vars = {⟨.bv 4, (1 : ℕ)⟩} := by
  ext p
  simp only [r1IncI, TheoryTerm.vars_app, Set.mem_iUnion, Fin.exists_fin_two, Fin.val_zero,
    Fin.val_one, TheoryTerm.vars_var, TheoryTerm.vars_val, Set.mem_empty_iff_false, or_false,
    Set.mem_singleton_iff]

private theorem vars_r1IncZ : r1IncZ.vars = {⟨.bv 4, (2 : ℕ)⟩} := by
  ext p
  simp only [r1IncZ, TheoryTerm.vars_app, Set.mem_iUnion, Fin.exists_fin_two, Fin.val_zero,
    Fin.val_one, TheoryTerm.vars_var, TheoryTerm.vars_val, Set.mem_empty_iff_false, or_false,
    Set.mem_singleton_iff]

private theorem exists_fin3 {P : Fin 3 → Prop} : (∃ j : Fin 3, P j) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
  · rintro (h0 | h1 | h2)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩

/-- Rule 1 of `R_1`: `cnt(x) → u_1(x, #b0000, #b0000) [true]` (`main.tex:264`). -/
def ruleR1_cnt : Rule sigR1 R1Var where
  lhsRoot := SymR1.cnt
  lhsArgs := fun _ => .var 0
  rhs := Term.func (Sig := sigR1) SymR1.u1 fun j => match j.val with
    | 0 => .var 0
    | 1 => Term.val (.bv 4) 0#4
    | _ => Term.val (.bv 4) 0#4
  constraint := TheoryTerm.val .bool true
  rhs_extra_theory := by
    intro p hp _
    simp only [Term.vars_func, Set.mem_iUnion, exists_fin3, Fin.val_zero, Fin.val_one,
      Term.vars_var, Term.vars_val, Set.mem_empty_iff_false, or_false, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨.bv 4, rfl⟩

/-- Rule 2 of `R_1`: `u_1(x, i, z) → u_1(x, i + #b0001, z + #b0001) [i <_S x]`
(`main.tex:265`). -/
def ruleR1_loop : Rule sigR1 R1Var where
  lhsRoot := SymR1.u1
  lhsArgs := fun j => match j.val with
    | 0 => .var 0
    | 1 => .var 1
    | _ => .var 2
  rhs := Term.func (Sig := sigR1) SymR1.u1 fun j => match j.val with
    | 0 => .var 0
    | 1 => Term.ofTheory r1IncI
    | _ => Term.ofTheory r1IncZ
  constraint := r1GuardLoop
  rhs_extra_theory := by
    intro p hp _
    simp only [Term.vars_func, Set.mem_iUnion, exists_fin3, Fin.val_zero, Fin.val_one,
      Term.vars_var, Term.vars_ofTheory, vars_r1IncI, vars_r1IncZ, Set.mem_image,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact ⟨.bv 4, rfl⟩

/-- Rule 3 of `R_1`: `u_1(x, i, z) → z [i ≥_S x]` (`main.tex:266`). -/
def ruleR1_exit : Rule sigR1 R1Var where
  lhsRoot := SymR1.u1
  lhsArgs := fun j => match j.val with
    | 0 => .var 0
    | 1 => .var 1
    | _ => .var 2
  rhs := .var 2
  constraint := r1GuardExit
  rhs_extra_theory := by
    intro p hp _
    simp only [Term.vars_var, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨.bv 4, rfl⟩

/-- The running 4-bit counting BV-LCTRS `R_1` (Example 1, `main.tex:261-268`). -/
def R1 : LCTRS sigR1 R1Var :=
  { rules := {ruleR1_cnt, ruleR1_loop, ruleR1_exit} }

/-- Valuation assigning `(x, i, z) ↦ (vx, vi, vz)` on `bv 4` for the running examples. -/
def valR1 (vx vi vz : BitVec 4) : Valuation (TheoryVar R1Var)
  | .bool, _ => false
  | .bv w, n =>
    if hw : w = 4 then
      hw ▸ match n with | 0 => vx | 1 => vi | _ => vz
    else
      BitVec.zero w

/-- Value substitution induced by a valuation on `R1Var`. -/
private def valSubstR1 (σ : Valuation (TheoryVar R1Var)) : Subst sigR1 R1Var
  | .theory ts, x => Term.val ts (σ ts x)
  | .user u, _ => Empty.elim u

/-- Helper term constructor `cnt(a)` for `a : Term sigR1 R1Var (.theory (.bv 4))`. -/
def termCnt (a : Term sigR1 R1Var (.theory (.bv 4))) : Term sigR1 R1Var (.theory (.bv 4)) :=
  Term.func (Sig := sigR1) SymR1.cnt fun _ => a

/-- Helper term constructor `u_1(a, b, c)`. -/
def termU1 (a b c : Term sigR1 R1Var (.theory (.bv 4))) : Term sigR1 R1Var (.theory (.bv 4)) :=
  Term.func (Sig := sigR1) SymR1.u1 fun j => match j.val with
    | 0 => a
    | 1 => b
    | _ => c

/-- Helper term constructor `a +_{bv_4} b`. -/
def termAdd4 (a b : Term sigR1 R1Var (.theory (.bv 4))) : Term sigR1 R1Var (.theory (.bv 4)) :=
  Term.theory (.bvAdd 4) fun k => match k.val with
    | 0 => a
    | _ => b

private theorem step_cnt_val (vx : BitVec 4) :
    Step R1 (termCnt (Term.val (.bv 4) vx))
      (termU1 (Term.val (.bv 4) vx) (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 0#4)) := by
  let γ := valSubstR1 (valR1 vx 0#4 0#4)
  have hresp : ruleR1_cnt.Respects γ := by
    rw [Rule.respects_iff, Subst.satisfies_iff]
    refine ⟨⟨valR1 vx 0#4 0#4, fun _ _ h => by simp [ruleR1_cnt] at h, by simp [ruleR1_cnt]⟩, ?_⟩
    intro p hp hnot
    simp only [ruleR1_cnt, Rule.lhs_eq, Term.vars_func, Set.mem_iUnion, exists_fin3, Fin.val_zero,
      Fin.val_one, Term.vars_var, Term.vars_val, Set.mem_empty_iff_false, or_false,
      Set.mem_singleton_iff] at hp hnot
    subst hp
    exact absurd ⟨0, rfl⟩ hnot
  have h := Step.rule (R := R1) (ρ := ruleR1_cnt) (by simp [R1]) γ hresp
  have hlhs : ruleR1_cnt.lhs.subst γ = termCnt (Term.val (.bv 4) vx) := by
    rw [Rule.lhs_eq, Term.subst_func]
    unfold termCnt
    congr 1; funext j; simp [ruleR1_cnt, γ, valSubstR1, valR1]
  have hrhs : ruleR1_cnt.rhs.subst γ =
      termU1 (Term.val (.bv 4) vx) (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 0#4) := by
    unfold termU1
    simp only [ruleR1_cnt, Term.subst_func]
    congr 1; funext j; fin_cases j <;> simp [γ, valSubstR1, valR1]
  rwa [hlhs, hrhs] at h

private theorem step_loop_val (vx vi vz : BitVec 4) (hlt : BitVec.slt vi vx = true) :
    Step R1 (termU1 (Term.val (.bv 4) vx) (Term.val (.bv 4) vi) (Term.val (.bv 4) vz))
      (termU1 (Term.val (.bv 4) vx)
        (termAdd4 (Term.val (.bv 4) vi) (Term.val (.bv 4) 1#4))
        (termAdd4 (Term.val (.bv 4) vz) (Term.val (.bv 4) 1#4))) := by
  let γ := valSubstR1 (valR1 vx vi vz)
  have hresp : ruleR1_loop.Respects γ := by
    rw [Rule.respects_iff, Subst.satisfies_iff]
    refine ⟨⟨valR1 vx vi vz, fun _ _ _ => rfl, ?_⟩, ?_⟩
    · simpa [ruleR1_loop, r1GuardLoop, valR1] using hlt
    · intro p hp hnot
      simp only [ruleR1_loop, Rule.lhs_eq, Term.vars_func, Set.mem_iUnion, exists_fin3,
        Fin.val_zero, Fin.val_one, Term.vars_var, Term.vars_ofTheory, vars_r1IncI, vars_r1IncZ,
        Set.mem_image, Set.mem_singleton_iff] at hp hnot
      rcases hp with rfl | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr (Or.inl rfl)) hnot
      · exact absurd (Or.inr (Or.inr rfl)) hnot
  have h := Step.rule (R := R1) (ρ := ruleR1_loop) (by simp [R1]) γ hresp
  have hlhs : ruleR1_loop.lhs.subst γ =
      termU1 (Term.val (.bv 4) vx) (Term.val (.bv 4) vi) (Term.val (.bv 4) vz) := by
    rw [Rule.lhs_eq, Term.subst_func]
    unfold termU1
    congr 1; funext j; fin_cases j <;> simp [ruleR1_loop, γ, valSubstR1, valR1]
  have hrhs : ruleR1_loop.rhs.subst γ =
      termU1 (Term.val (.bv 4) vx)
        (termAdd4 (Term.val (.bv 4) vi) (Term.val (.bv 4) 1#4))
        (termAdd4 (Term.val (.bv 4) vz) (Term.val (.bv 4) 1#4)) := by
    unfold termU1 termAdd4
    simp only [ruleR1_loop, Term.subst_func]
    congr 1; funext j; fin_cases j
    · simp [γ, valSubstR1, valR1]
    · simp only [r1IncI, Term.ofTheory_app, Term.subst_theory]
      congr 1; funext k; fin_cases k
      · simp [γ, valSubstR1, valR1]
      · simp
    · simp only [r1IncZ, Term.ofTheory_app, Term.subst_theory]
      congr 1; funext k; fin_cases k
      · simp [γ, valSubstR1, valR1]
      · simp
  rwa [hlhs, hrhs] at h

private theorem step_exit_val (vx vi vz : BitVec 4) (hge : BitVec.sle vx vi = true) :
    Step R1 (termU1 (Term.val (.bv 4) vx) (Term.val (.bv 4) vi) (Term.val (.bv 4) vz))
      (Term.val (.bv 4) vz) := by
  let γ := valSubstR1 (valR1 vx vi vz)
  have hresp : ruleR1_exit.Respects γ := by
    rw [Rule.respects_iff, Subst.satisfies_iff]
    refine ⟨⟨valR1 vx vi vz, fun _ _ _ => rfl, ?_⟩, ?_⟩
    · simpa [ruleR1_exit, r1GuardExit, valR1] using hge
    · intro p hp hnot
      simp only [ruleR1_exit, Rule.lhs_eq, Term.vars_func, Set.mem_iUnion, exists_fin3,
        Fin.val_zero, Fin.val_one, Term.vars_var, Set.mem_singleton_iff] at hp hnot
      subst hp
      exact absurd (Or.inr (Or.inr rfl)) hnot
  have h := Step.rule (R := R1) (ρ := ruleR1_exit) (by simp [R1]) γ hresp
  have hlhs : ruleR1_exit.lhs.subst γ =
      termU1 (Term.val (.bv 4) vx) (Term.val (.bv 4) vi) (Term.val (.bv 4) vz) := by
    rw [Rule.lhs_eq, Term.subst_func]
    unfold termU1
    congr 1; funext j; fin_cases j <;> simp [ruleR1_exit, γ, valSubstR1, valR1]
  have hrhs : ruleR1_exit.rhs.subst γ = Term.val (.bv 4) vz := by
    simp [ruleR1_exit, γ, valSubstR1, valR1]
  rwa [hlhs, hrhs] at h

private theorem step_add4_calc (a b : BitVec 4) :
    Step R1 (termAdd4 (Term.val (.bv 4) a) (Term.val (.bv 4) b)) (Term.val (.bv 4) (a + b)) := by
  let vals : (k : Fin 2) → TheoryVal (.bv 4) := fun k => match k.val with | 0 => a | _ => b
  have h := Step.evalCalc (R := R1) (.bvAdd 4) (by simp) vals
  have hargs : (fun k : Fin 2 => Term.val (Sig := sigR1) (Var := R1Var) (.bv 4) (vals k)) =
      (fun k => match k.val with | 0 => Term.val (.bv 4) a | _ => Term.val (.bv 4) b) := by
    funext k; fin_cases k <;> rfl
  have hev : (TheorySym.bvAdd (Ext := sigR1.ext) 4).eval vals = a + b := by simp [vals]
  unfold termAdd4
  rwa [hargs, hev] at h

private theorem step_u1_arg1 {a b₁ b₂ c : Term sigR1 R1Var (.theory (.bv 4))}
    (h : Step R1 b₁ b₂) :
    Step R1 (termU1 a b₁ c) (termU1 a b₂ c) := by
  unfold termU1
  have hupd : Function.update
      (fun j : Fin 3 => match j.val with | 0 => a | 1 => b₁ | _ => c) 1 b₂ =
      (fun j : Fin 3 => match j.val with | 0 => a | 1 => b₂ | _ => c) := by
    funext j; fin_cases j <;> rfl
  rw [← hupd]
  exact Step.congFunc (R := R1) SymR1.u1 _ 1 (by simpa using h)

private theorem step_u1_arg2 {a b c₁ c₂ : Term sigR1 R1Var (.theory (.bv 4))}
    (h : Step R1 c₁ c₂) :
    Step R1 (termU1 a b c₁) (termU1 a b c₂) := by
  unfold termU1
  have hupd : Function.update
      (fun j : Fin 3 => match j.val with | 0 => a | 1 => b | _ => c₁) 2 c₂ =
      (fun j : Fin 3 => match j.val with | 0 => a | 1 => b | _ => c₂) := by
    funext j; fin_cases j <;> rfl
  rw [← hupd]
  exact Step.congFunc (R := R1) SymR1.u1 _ 2 (by simpa using h)

/-- **Example 1** (`\label{ex:bv-lctrs}`, `main.tex:284-289`): verifies the exact reduction
sequence
`cnt(#b0010) → u_1(#b0010, #b0000, #b0000) → u_1(#b0010, #b0000 + #b0001, #b0000 + #b0001) →
u_1(#b0010, #b0001, #b0000 + #b0001) →* #b0010`. -/
theorem example1_reduction_sequence :
    let t0 := termCnt (Term.val (.bv 4) 2#4)
    let t1 := termU1 (Term.val (.bv 4) 2#4) (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 0#4)
    let t2 := termU1 (Term.val (.bv 4) 2#4)
      (termAdd4 (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 1#4))
      (termAdd4 (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 1#4))
    let t3 := termU1 (Term.val (.bv 4) 2#4) (Term.val (.bv 4) 1#4)
      (termAdd4 (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 1#4))
    Step R1 t0 t1 ∧
    Step R1 t1 t2 ∧
    Step R1 t2 t3 ∧
    Relation.ReflTransGen (Step R1) t3 (Term.val (.bv 4) 2#4) ∧
    Relation.ReflTransGen (Step R1) t0 (Term.val (.bv 4) 2#4) := by
  have hs01 := step_cnt_val 2#4
  have hs12 := step_loop_val 2#4 0#4 0#4 rfl
  have hs23 := step_u1_arg1 (a := Term.val (.bv 4) 2#4)
    (c := termAdd4 (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 1#4))
    (step_add4_calc 0#4 1#4)
  have hs34 := step_u1_arg2 (a := Term.val (.bv 4) 2#4) (b := Term.val (.bv 4) 1#4)
    (step_add4_calc 0#4 1#4)
  have hs45 := step_loop_val 2#4 1#4 1#4 rfl
  have hs56 := step_u1_arg1 (a := Term.val (.bv 4) 2#4)
    (c := termAdd4 (Term.val (.bv 4) 1#4) (Term.val (.bv 4) 1#4))
    (step_add4_calc 1#4 1#4)
  have hs67 := step_u1_arg2 (a := Term.val (.bv 4) 2#4) (b := Term.val (.bv 4) 2#4)
    (step_add4_calc 1#4 1#4)
  have hs78 := step_exit_val 2#4 2#4 2#4 rfl
  have htail : Relation.ReflTransGen (Step R1)
      (termU1 (Term.val (.bv 4) 2#4) (Term.val (.bv 4) 1#4)
        (termAdd4 (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 1#4)))
      (Term.val (.bv 4) 2#4) :=
    (((((Relation.ReflTransGen.single hs34).tail hs45).tail hs56).tail hs67).tail hs78)
  have hfull : Relation.ReflTransGen (Step R1) (termCnt (Term.val (.bv 4) 2#4))
      (Term.val (.bv 4) 2#4) :=
    (((Relation.ReflTransGen.single hs01).tail hs12).tail hs23).trans htail
  exact ⟨hs01, hs12, hs23, htail, hfull⟩

end Example1

/-! ### Example 2: `DP(R_1)`, Exact Dependency Graph `DG(DP(R_1))`, and `Proc_DG` -/

section Example2

/-- Dependency pair `(1)` of `R_1`: `cnt#(x) → u_1#(x, #b0000, #b0000) [true]`
(`main.tex:371`). -/
def dp1 : DP sigR1 R1Var where
  lhs := ⟨SymR1.cnt, fun _ => .var 0⟩
  rhs := ⟨SymR1.u1, fun j => match j.val with
    | 0 => .var 0
    | 1 => Term.val (.bv 4) 0#4
    | _ => Term.val (.bv 4) 0#4⟩
  constraint := TheoryTerm.val .bool true

/-- Singleton self-loop DP candidate `(2)` of `R_1`:
`u_1#(x, i, z) → u_1#(x, i + #b0001, z + #b0001) [i <_S x]` (`main.tex:372`). -/
abbrev srP1 : SingletonRule sigR1 R1Var where
  sym := SymR1.u1
  lhsVars := fun j => match j.val with
    | 0 => 0
    | 1 => 1
    | _ => 2
  lhsVars_injective := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso; have h01 : (0 : ℕ) = 1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · exfalso; have h02 : (0 : ℕ) = 2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · exfalso; have h10 : (1 : ℕ) = 0 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · rfl
    · exfalso; have h12 : (1 : ℕ) = 2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · exfalso; have h20 : (2 : ℕ) = 0 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · exfalso; have h21 : (2 : ℕ) = 1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2; omega
    · rfl
  rhsArgs := fun j => match j.val with
    | 0 => .var 0
    | 1 => Term.ofTheory r1IncI
    | _ => Term.ofTheory r1IncZ
  constraint := r1GuardLoop

/-- Dependency pair `(2)` of `R_1` (`main.tex:372`). -/
def dp2 : DP sigR1 R1Var := srP1.toDP

/-- Singleton DP problem `P_1 = {(2)}` (`main.tex:399-403`). -/
def P1 : Set (DP sigR1 R1Var) := srP1.toDPProblem

/-- Dependency pairs `(1)` and `(2)` are distinct. -/
theorem dp1_ne_dp2 : dp1 ≠ dp2 := by
  intro h
  have hsym := congrArg (fun d : DP sigR1 R1Var => d.lhs.sym) h
  rw [dp2, SingletonRule.toDP_eq] at hsym
  cases hsym

/-- Helper: a `Term.func` node cannot occur as a subterm of a pure theory term `Term.ofTheory tt`.
-/
private theorem not_subterm_func_ofTheory {f : sigR1.TermSym}
    {args : (j : Fin (sigR1.arity f)) → Term sigR1 R1Var (sigR1.argSort f j)}
    {s : TheorySort} (tt : TheoryTerm sigR1.ext (TheoryVar R1Var) s) :
    ¬ Term.Subterm (Term.func f args) (Term.ofTheory tt) := by
  induction tt with
  | var x =>
    intro h
    rw [Term.ofTheory_var] at h
    cases h
  | app g gargs ih =>
    intro h
    rw [Term.ofTheory_app] at h
    rcases subterm_theory_inv h with ⟨hs, heq⟩ | ⟨j, hj⟩
    · have hf := congrArg Term.headFunc? heq
      rw [Term.headFunc?_cast, Term.headFunc?_func, Term.headFunc?_theory] at hf
      cases hf
    · exact ih j hj

/-- Helper: if `Term.func f args` is a subterm of `Term.func g gargs` whose arguments are all pure
theory terms, then `f = g` and `args = gargs`. -/
private theorem subterm_func_of_pure_args {f g : sigR1.TermSym}
    {args : (j : Fin (sigR1.arity f)) → Term sigR1 R1Var (sigR1.argSort f j)}
    {gargs : (j : Fin (sigR1.arity g)) → Term sigR1 R1Var (sigR1.argSort g j)}
    (hpure : ∀ j, ¬ Term.Subterm (Term.func f args) (gargs j))
    (hsub : Term.Subterm (Term.func f args) (Term.func g gargs)) :
    (⟨f, args⟩ : MarkedTerm sigR1 R1Var) = ⟨g, gargs⟩ := by
  rcases subterm_func_inv hsub with ⟨hs, heq⟩ | ⟨j, hj⟩
  · have heq' : Term.func f args = Term.func g gargs := heq
    have hf := congrArg Term.headFunc? heq'
    rw [Term.headFunc?_func, Term.headFunc?_func] at hf
    have hfg : f = g := Option.some.inj hf
    subst hfg
    injection heq' with _ hargs
    congr 1
  · exact False.elim (hpure j hj)

/-- **Example 2 (Part 1)** (`\label{ex:DP}`, `main.tex:368-375`): `DP(R_1) = {(1), (2)}`. -/
theorem dpSet_R1 : dpSet R1 = {dp1, dp2} := by
  ext dp
  rw [mem_dpSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ρ, hρ, hlhs, hcon, _, hsub⟩
    simp only [R1, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
    rcases hρ with rfl | rfl | rfl
    · left
      have hrhs : dp.rhs = dp1.rhs := by
        rw [MarkedTerm.unmark_eq] at hsub
        have heq := subterm_func_of_pure_args (g := SymR1.u1)
          (gargs := fun j : Fin 3 => match j.val with
            | 0 => .var 0 | 1 => Term.val (.bv 4) 0#4 | _ => Term.val (.bv 4) 0#4)
          (fun j => by
            fin_cases j
            · simpa only [Term.ofTheory_var] using not_subterm_func_ofTheory (.var 0)
            · simpa only [Term.ofTheory_val] using
                not_subterm_func_ofTheory (TheoryTerm.val (.bv 4) 0#4)
            · simpa only [Term.ofTheory_val] using
                not_subterm_func_ofTheory (TheoryTerm.val (.bv 4) 0#4))
          hsub
        rcases dp with ⟨dl, ⟨dr_sym, dr_args⟩, dc⟩
        exact heq
      rcases dp with ⟨dl, dr, dc⟩
      dsimp only at hlhs hrhs hcon
      subst hlhs; subst hrhs; subst hcon
      rfl
    · right
      have hrhs : dp.rhs = dp2.rhs := by
        rw [MarkedTerm.unmark_eq] at hsub
        have heq := subterm_func_of_pure_args (g := SymR1.u1)
          (gargs := fun j : Fin 3 => match j.val with
            | 0 => .var 0 | 1 => Term.ofTheory r1IncI | _ => Term.ofTheory r1IncZ)
          (fun j => by
            fin_cases j
            · simpa only [Term.ofTheory_var] using not_subterm_func_ofTheory (.var 0)
            · exact not_subterm_func_ofTheory r1IncI
            · exact not_subterm_func_ofTheory r1IncZ)
          hsub
        rw [dp2, SingletonRule.toDP_eq]
        rcases dp with ⟨dl, ⟨dr_sym, dr_args⟩, dc⟩
        exact heq
      rw [dp2, SingletonRule.toDP_eq] at hrhs ⊢
      rcases dp with ⟨dl, dr, dc⟩
      dsimp only at hlhs hrhs hcon
      subst hlhs; subst hrhs; subst hcon
      congr 1
      dsimp only [ruleR1_loop]
      congr 1; funext j; fin_cases j <;> rfl
    · exfalso
      rw [MarkedTerm.unmark_eq] at hsub
      dsimp only [ruleR1_exit] at hsub
      have hnot := not_subterm_func_ofTheory (f := dp.rhs.sym) (args := dp.rhs.args)
        (TheoryTerm.var (s := .bv 4) 2)
      rw [Term.ofTheory_var] at hnot
      exact hnot hsub
  · rintro (rfl | rfl)
    · refine ⟨ruleR1_cnt, by simp [R1], rfl, rfl,
        (isDefined_iff R1 SymR1.u1).mpr ⟨ruleR1_loop, by simp [R1], rfl⟩, ?_⟩
      rw [dp1, MarkedTerm.unmark_mk]
      exact Term.Subterm.refl _
    · refine ⟨ruleR1_loop, by simp [R1], ?_, ?_, ?_, ?_⟩
      · rw [dp2, SingletonRule.toDP_eq]
        dsimp only [ruleR1_loop]
        congr 1; funext j; fin_cases j <;> rfl
      · rw [dp2, SingletonRule.toDP_eq]; rfl
      · rw [dp2, SingletonRule.toDP_eq]
        exact (isDefined_iff R1 SymR1.u1).mpr ⟨ruleR1_loop, by simp [R1], rfl⟩
      · rw [dp2, SingletonRule.toDP_eq, MarkedTerm.unmark_mk]
        exact Term.Subterm.refl _

private theorem dp1_respects_val (vx : BitVec 4) :
    dp1.Respects (valSubstR1 (valR1 vx 0#4 0#4)) := by
  rw [DP.respects_iff, Subst.satisfies_iff]
  refine ⟨⟨valR1 vx 0#4 0#4, fun _ _ h => by simp [dp1] at h, by simp [dp1]⟩, ?_⟩
  intro p hp hnot
  simp only [dp1, MarkedTerm.vars_mk, Set.mem_iUnion, exists_fin3, Fin.val_zero, Fin.val_one,
    Term.vars_var, Term.vars_val, Set.mem_empty_iff_false, or_false, Set.mem_singleton_iff]
    at hp hnot
  subst hp
  exact absurd ⟨0, rfl⟩ hnot

private theorem dp2_respects_val (vx vi vz : BitVec 4) (hlt : BitVec.slt vi vx = true) :
    dp2.Respects (valSubstR1 (valR1 vx vi vz)) := by
  rw [DP.respects_iff, Subst.satisfies_iff]
  refine ⟨⟨valR1 vx vi vz, fun _ _ _ => rfl, ?_⟩, ?_⟩
  · rw [dp2, SingletonRule.toDP_eq]
    simpa [r1GuardLoop, valR1] using hlt
  · intro p hp hnot
    rw [dp2, SingletonRule.toDP_eq] at hp hnot
    simp only [MarkedTerm.vars_mk, Set.mem_iUnion, exists_fin3, Fin.val_zero, Fin.val_one,
      Term.vars_var, Term.vars_ofTheory, vars_r1IncI, vars_r1IncZ, Set.mem_image,
      Set.mem_singleton_iff] at hp hnot
    rcases hp with rfl | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact absurd (Or.inl rfl) hnot
    · exact absurd (Or.inr (Or.inl rfl)) hnot
    · exact absurd (Or.inr (Or.inr rfl)) hnot

private theorem chainStep_dp1_dp2 : ChainStep R1 dp1 dp2 := by
  rw [chainStep_iff]
  refine ⟨valSubstR1 (valR1 1#4 0#4 0#4), valSubstR1 (valR1 1#4 0#4 0#4),
    dp1_respects_val 1#4, dp2_respects_val 1#4 0#4 0#4 rfl, ?_⟩
  rw [dp2, SingletonRule.toDP_eq]
  simp only [dp1, MarkedTerm.subst_mk]
  rw [reflTransGen_markedStep_iff]
  intro j
  fin_cases j <;> simp only [Term.subst_var, Term.subst_val] <;> exact .refl

private theorem chainStep_dp2_dp2 : ChainStep R1 dp2 dp2 := by
  rw [chainStep_iff]
  refine ⟨valSubstR1 (valR1 2#4 0#4 0#4), valSubstR1 (valR1 2#4 1#4 1#4),
    dp2_respects_val 2#4 0#4 0#4 rfl, dp2_respects_val 2#4 1#4 1#4 rfl, ?_⟩
  rw [dp2, SingletonRule.toDP_eq]
  simp only [MarkedTerm.subst_mk]
  rw [reflTransGen_markedStep_iff]
  intro j
  fin_cases j
  · simp only [Term.subst_var]; exact .refl
  · simp only [r1IncI, Term.ofTheory_app, Term.subst_theory, Term.subst_var]
    have hs := step_add4_calc 0#4 1#4
    have heq : (Term.theory (Sig := sigR1) (Var := R1Var) (.bvAdd 4) fun k =>
        (Term.ofTheory (match k.val with
          | 0 => TheoryTerm.var 1 | _ => TheoryTerm.val (.bv 4) 1#4)).subst
          (valSubstR1 (valR1 2#4 0#4 0#4))) =
        termAdd4 (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 1#4) := by
      unfold termAdd4
      congr 1; funext k; fin_cases k <;> simp [valSubstR1, valR1]
    rw [heq]
    simpa [valSubstR1, valR1] using Relation.ReflTransGen.single hs
  · simp only [r1IncZ, Term.ofTheory_app, Term.subst_theory, Term.subst_var]
    have hs := step_add4_calc 0#4 1#4
    have heq : (Term.theory (Sig := sigR1) (Var := R1Var) (.bvAdd 4) fun k =>
        (Term.ofTheory (match k.val with
          | 0 => TheoryTerm.var 2 | _ => TheoryTerm.val (.bv 4) 1#4)).subst
          (valSubstR1 (valR1 2#4 0#4 0#4))) =
        termAdd4 (Term.val (.bv 4) 0#4) (Term.val (.bv 4) 1#4) := by
      unfold termAdd4
      congr 1; funext k; fin_cases k <;> simp [valSubstR1, valR1]
    rw [heq]
    simpa [valSubstR1, valR1] using Relation.ReflTransGen.single hs

private theorem not_chainStep_to_dp1 (dp : DP sigR1 R1Var) (hsym : dp.rhs.sym = SymR1.u1) :
    ¬ ChainStep R1 dp dp1 := by
  rw [chainStep_iff]
  rintro ⟨γ₁, γ₂, _, _, hsteps⟩
  have h := reflTransGen_markedStep_sym hsteps
  simp only [MarkedTerm.subst_sym, hsym, dp1] at h
  cases h

/-- **Example 2 (Part 2)** (`\label{ex:DP}`, `main.tex:394`): the exact edge set of
`DG(DP(R_1))` is `{((1),(2)), ((2),(2))}`. -/
theorem depGraph_R1_edges (u v : dpSet R1) :
    (depGraph R1 (dpSet R1)).Adj u v ↔ v.1 = dp2 := by
  rw [depGraph_adj_iff]
  have hmem_pair : ∀ x : DP sigR1 R1Var, x ∈ dpSet R1 → x = dp1 ∨ x = dp2 := by
    intro x hx
    rw [dpSet_R1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    exact hx
  have hu : u.1 = dp1 ∨ u.1 = dp2 := hmem_pair u.1 u.2
  have hv : v.1 = dp1 ∨ v.1 = dp2 := hmem_pair v.1 v.2
  constructor
  · intro hstep
    rcases hv with hv1 | hv2
    · exfalso
      rw [hv1] at hstep
      rcases hu with hu1 | hu2
      · rw [hu1] at hstep
        exact not_chainStep_to_dp1 dp1 rfl hstep
      · rw [hu2] at hstep
        exact not_chainStep_to_dp1 dp2 (by rw [dp2, SingletonRule.toDP_eq]) hstep
    · exact hv2
  · intro hv2
    rw [hv2]
    rcases hu with hu1 | hu2
    · rw [hu1]; exact chainStep_dp1_dp2
    · rw [hu2]; exact chainStep_dp2_dp2

/-- **Example 2 (Part 3)** (`\label{ex:DP}`, `main.tex:396-403`):
`Proc_DG(DP(R_1)) = {P_1}` where `P_1 = {(2)}`. -/
theorem procDG_R1 : procDG (depGraph R1) (dpSet R1) = {P1} := by
  have hdp2_mem : dp2 ∈ dpSet R1 := by rw [dpSet_R1]; simp
  let v2 : dpSet R1 := ⟨dp2, hdp2_mem⟩
  have hv2_loop : (depGraph R1 (dpSet R1)).Adj v2 v2 :=
    (depGraph_R1_edges v2 v2).mpr rfl
  ext Q
  rw [mem_procDG_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, hSCC, rfl⟩
    rw [isCyclicSCC_iff] at hSCC
    obtain ⟨u, huu, rfl⟩ := hSCC
    have hu_eq : u = v2 := by
      cases huu with
      | single h => exact Subtype.ext ((depGraph_R1_edges u u).mp h)
      | tail _ h => exact Subtype.ext ((depGraph_R1_edges _ u).mp h)
    subst hu_eq
    ext dp
    simp only [Set.mem_image, Set.mem_ofPred_eq, P1, SingletonRule.toDPProblem_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨hw1, _⟩, rfl⟩
      cases hw1 with
      | refl => rfl
      | tail _ hstep => exact (depGraph_R1_edges _ w).mp hstep
    · rintro rfl
      exact ⟨v2, ⟨.refl, .refl⟩, rfl⟩
  · rintro rfl
    refine ⟨{v2}, ?_, ?_⟩
    · rw [isCyclicSCC_iff]
      refine ⟨v2, Relation.TransGen.single hv2_loop, ?_⟩
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; exact ⟨.refl, .refl⟩
      · rintro ⟨h1, _⟩
        cases h1 with
        | refl => rfl
        | tail _ hstep => exact Subtype.ext ((depGraph_R1_edges _ w).mp hstep)
    · ext dp
      simp [P1, SingletonRule.toDPProblem_eq, dp2, v2]

end Example2

/-! ### Figure 1: Acyclic 4-Bit Projection Graph and Chain-Freeness of `P_1` -/

section Figure1

/-- **Figure 1** (`\label{fig:graph}`, `main.tex:454-465`): the 16-vertex directed path
`#b1000 → #b1001 → ... → #b1111 → #b0000 → ... → #b0111` on `BitVec 4`. -/
def fig1Graph : Digraph (BitVec 4) where
  Adj a b := a ≠ 7#4 ∧ b = a + 1#4

/-- Signed-rank progress along edges of `fig1Graph`: `(a + 8#4).toNat` strictly increases. -/
private theorem fig1Graph_rank_lt {a b : BitVec 4} (h : fig1Graph.Adj a b) :
    (a + 8#4).toNat < (b + 8#4).toNat := by
  rcases h with ⟨hne, rfl⟩
  have hne15 : (a + 8#4).toNat ≠ 15 := by
    intro h15
    apply hne
    apply BitVec.eq_of_toNat_eq
    have h8 : (8#4 : BitVec 4).toNat = 8 := rfl
    have h7 : (7#4 : BitVec 4).toNat = 7 := rfl
    have ha := a.isLt
    rw [BitVec.toNat_add, h8] at h15
    omega
  have hlt15 : (a + 8#4).toNat < 15 := by
    have hlt := (a + 8#4).isLt
    omega
  have hassoc : a + 1#4 + 8#4 = (a + 8#4) + 1#4 := by abel
  conv_rhs => rw [hassoc, BitVec.toNat_add]
  have h1 : (1#4 : BitVec 4).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `fig1Graph` is acyclic (`Cslib`'s `Relation.Acyclic`, `main.tex:466`). -/
theorem fig1Graph_acyclic : Relation.Acyclic fig1Graph.Adj := by
  have htrans : ∀ {a b : BitVec 4}, Relation.TransGen fig1Graph.Adj a b →
      (a + 8#4).toNat < (b + 8#4).toNat := by
    intro a b h
    induction h with
    | single hstep => exact fig1Graph_rank_lt hstep
    | tail _ hstep ih => exact lt_trans ih (fig1Graph_rank_lt hstep)
  exact ⟨fun a h => Nat.lt_irrefl _ (htrans h)⟩

/-- Extract the 4-bit value from a value term (used for the second-argument projection `π_1`). -/
private noncomputable def extractBV4 (t : Term sigR1 R1Var (.theory (.bv 4))) : BitVec 4 :=
  let _ := Classical.dec
  if h : ∃ b : BitVec 4, t = Term.val (.bv 4) b then Classical.choose h else 0#4

private theorem extractBV4_val (b : BitVec 4) :
    extractBV4 (Term.val (.bv 4) b) = b := by
  unfold extractBV4
  have hex : ∃ b' : BitVec 4, Term.val (Sig := sigR1) (Var := R1Var) (.bv 4) b =
      Term.val (.bv 4) b' := ⟨b, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact (Term.val_inj (Classical.choose_spec hex)).symm

private theorem slt_seven_false (x : BitVec 4) : BitVec.slt 7#4 x = false := by
  rw [BitVec.slt_eq_decide]
  simp only [decide_eq_false_iff_not, not_lt]
  have h7 : (7#4 : BitVec 4).toInt = 7 := rfl
  have hx := x.toInt_lt
  omega

/-- **Figure 1 Application** (`main.tex:450-467`): projecting `P_1`-chains to the second argument
of `u_1#` yields paths in `fig1Graph`, proving `ChainFree R1 P1` via
`chainFree_of_acyclic_projection`. -/
theorem example_fig1_chainFree : ChainFree R1 P1 := by
  have : Finite (BitVec 4) :=
    Finite.of_injective BitVec.toFin (fun _ _ h => BitVec.eq_of_toFin_eq h)
  apply chainFree_of_acyclic_projection fig1Graph fig1Graph_acyclic R1 P1
    (fun _ γ => extractBV4 (γ (.theory (.bv 4)) 1))
  intro d₁ hd₁ d₂ hd₂ γ₁ γ₂ hresp₁ hresp₂ hstep
  rw [P1, SingletonRule.toDPProblem_eq, Set.mem_singleton_iff] at hd₁ hd₂
  subst hd₁; subst hd₂
  obtain ⟨h1, _⟩ := (DP.respects_iff dp2 γ₁).mp hresp₁
  obtain ⟨σ₁, hσ₁_val, hσ₁_ev⟩ := Subst.satisfies_iff.mp h1
  obtain ⟨h2, _⟩ := (DP.respects_iff dp2 γ₂).mp hresp₂
  obtain ⟨σ₂, hσ₂_val, _⟩ := Subst.satisfies_iff.mp h2
  have hcon_vars : dp2.constraint.vars = {⟨.bv 4, (1 : ℕ)⟩, ⟨.bv 4, (0 : ℕ)⟩} := by
    ext p
    rw [dp2, SingletonRule.toDP_eq]
    simp only [r1GuardLoop, TheoryTerm.vars_bvSlt, TheoryTerm.vars_var, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hγ₁_1 : γ₁ (.theory (.bv 4)) 1 = Term.val (.bv 4) (σ₁ (.bv 4) 1) :=
    hσ₁_val (.bv 4) 1 (by rw [hcon_vars]; simp)
  have hγ₂_1 : γ₂ (.theory (.bv 4)) 1 = Term.val (.bv 4) (σ₂ (.bv 4) 1) :=
    hσ₂_val (.bv 4) 1 (by rw [hcon_vars]; simp)
  rw [hγ₁_1, hγ₂_1, extractBV4_val, extractBV4_val]
  refine ⟨?_, ?_⟩
  · intro h7
    rw [dp2, SingletonRule.toDP_eq] at hσ₁_ev
    simp only [r1GuardLoop, TheoryTerm.eval_bvSlt, TheoryTerm.eval_var, h7, slt_seven_false,
      Bool.false_eq_true] at hσ₁_ev
  · rw [SingletonRule.toDP_eq] at hstep
    simp only [MarkedTerm.subst_mk] at hstep
    have harg1 := (reflTransGen_markedStep_iff (R := R1) SymR1.u1 _ _).mp hstep 1
    simp only [Fin.val_one, Term.subst_var, hγ₂_1] at harg1
    have hsubst : (Term.ofTheory (Sig := sigR1) r1IncI).subst γ₁ =
        Term.ofTheory (r1IncI.subst fun ts x => TheoryTerm.val ts (σ₁ ts x)) := by
      apply Term.ofTheory_subst_of_valuation
      intro ts x hx
      rw [vars_r1IncI, Set.mem_singleton_iff] at hx
      rcases hx with ⟨⟩
      exact hγ₁_1
    have hclosed : (r1IncI.subst fun ts x => TheoryTerm.val ts (σ₁ ts x)).vars = ∅ := by
      ext p
      simp only [r1IncI, TheoryTerm.val_eq_app, TheoryTerm.subst_app, TheoryTerm.vars_app,
        Set.mem_iUnion, Fin.exists_fin_two, Fin.val_zero, Fin.val_one, TheoryTerm.subst_var,
        IsEmpty.exists_iff, Set.mem_empty_iff_false, or_self]
    rw [hsubst] at harg1
    have heq := eval_eq_of_reflTransGen_val hclosed harg1 σ₁
    rw [TheoryTerm.eval_subst] at heq
    have hev : r1IncI.eval (fun s' x => (TheoryTerm.val (Ext := sigR1.ext) (TVar := TheoryVar R1Var)
        s' (σ₁ s' x)).eval σ₁) = σ₁ (.bv 4) 1 + 1#4 := by
      rw [eval_r1IncI]
      simp
    rw [hev] at heq
    exact heq.symm

end Figure1

/-! ### Examples 3 and 4, and End-to-End Termination of `R_1` -/

section Examples3And4

private theorem srP1_constraint_vars :
    r1GuardLoop.vars = {⟨.bv 4, (1 : ℕ)⟩, ⟨.bv 4, (0 : ℕ)⟩} := by
  ext p
  simp only [r1GuardLoop, TheoryTerm.vars_bvSlt, TheoryTerm.vars_var, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem srP1_extraVars_empty : srP1.extraConstraintVars = ∅ := by
  ext p
  rw [SingletonRule.mem_extraConstraintVars_iff]
  change (p ∈ r1GuardLoop.vars ∧ _) ↔ p ∈ (∅ : Set _)
  rw [srP1_constraint_vars]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
    not_and, not_forall, not_not]
  rintro (rfl | rfl)
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

private theorem srP1_rhsTheoryOnConstraint : srP1.RhsTheoryOnConstraint := by
  rw [SingletonRule.rhsTheoryOnConstraint_iff]
  intro j _
  fin_cases j
  · exact ⟨.bv 4, rfl, .var 0, by simp⟩
  · exact ⟨.bv 4, rfl, r1IncI, castTheoryTerm_rfl _⟩
  · exact ⟨.bv 4, rfl, r1IncZ, castTheoryTerm_rfl _⟩

private theorem srP1_rhsConstraintVarsClosed : srP1.RhsConstraintVarsClosed := by
  rw [SingletonRule.rhsConstraintVarsClosed_iff]
  intro j hj p hp
  rw [Set.mem_inter_iff] at hp
  rcases hp with ⟨h1, _⟩
  rw [SingletonRule.mem_constraintLiftedVars_iff] at hj ⊢
  fin_cases j
  · simp only [Term.vars_var, Set.mem_singleton_iff] at h1
    subst h1
    exact ⟨⟨.bv 4, 0⟩, by change _ ∈ r1GuardLoop.vars; rw [srP1_constraint_vars]; simp, rfl⟩
  · simp only [Term.vars_ofTheory, vars_r1IncI, Set.mem_image, Set.mem_singleton_iff] at h1
    rcases h1 with ⟨_, rfl, rfl⟩
    exact ⟨⟨.bv 4, 1⟩, by change _ ∈ r1GuardLoop.vars; rw [srP1_constraint_vars]; simp, rfl⟩
  · exfalso
    rcases hj with ⟨q, hq, heq⟩
    change q ∈ r1GuardLoop.vars at hq
    rw [srP1_constraint_vars] at hq
    rcases hq with rfl | rfl
    · have h12 : (1 : ℕ) = 2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; omega
    · have h02 : (0 : ℕ) = 2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; omega

private theorem srP1_preserves : srP1.PreservesConstraint {j | j ≠ 1} := by
  rw [SingletonRule.preservesConstraint_iff]
  refine ⟨?_, srP1_rhsTheoryOnConstraint, ?_⟩
  · intro k hk
    have hk1 : k = 1 := by fin_cases k <;> simp_all
    subst hk1
    rw [SingletonRule.mem_constraintLiftedVars_iff]
    exact ⟨⟨.bv 4, 1⟩, by change _ ∈ r1GuardLoop.vars; rw [srP1_constraint_vars]; simp, rfl⟩
  · intro σ
    have hex_iff : ∀ τ : Valuation (TheoryVar R1Var),
        srP1.existsExtra τ ↔ r1GuardLoop.eval τ = true := by
      intro τ
      rw [SingletonRule.existsExtra_iff]
      constructor
      · rintro ⟨τ', hτ'_out, hτ'_ev⟩
        rw [← hτ'_ev]
        apply TheoryTerm.eval_congr
        intro p _
        have hnot : p ∉ srP1.extraConstraintVars := by
          rw [srP1_extraVars_empty]; exact False.elim
        exact (hτ'_out p hnot).symm
      · intro h
        exact ⟨τ, fun _ _ => rfl, h⟩
    rw [hex_iff, hex_iff]
    have h0_mem : (⟨sigR1.argSort srP1.sym 0, srP1.lhsVars 0⟩ : Σ s, R1Var s) ∈
        srP1.constraintLiftedVars := by
      rw [SingletonRule.mem_constraintLiftedVars_iff]
      exact ⟨⟨.bv 4, 0⟩, by change _ ∈ r1GuardLoop.vars; rw [srP1_constraint_vars]; simp, rfl⟩
    have h0 : srP1.applyRhsVal srP1_rhsTheoryOnConstraint {j | j ≠ 1} σ (.bv 4) 0 =
        σ (.bv 4) 0 := by
      simpa only [castTheoryVar_rfl, Fin.val_zero, TheoryTerm.eval_var] using
        srP1.applyRhsVal_at_lhs (hTh := srP1_rhsTheoryOnConstraint) (S := {j | j ≠ 1}) (j := 0) σ
          (by decide) rfl h0_mem (tt := .var 0) (by simp)
    have h1 : srP1.applyRhsVal srP1_rhsTheoryOnConstraint {j | j ≠ 1} σ (.bv 4) 1 =
        σ (.bv 4) 1 := by
      apply srP1.applyRhsVal_of_not_mem
      intro j hj heq
      fin_cases j
      · have h01 : (0 : ℕ) = 1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; omega
      · exact hj rfl
      · have h21 : (2 : ℕ) = 1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; omega
    simp only [r1GuardLoop, TheoryTerm.eval_bvSlt, TheoryTerm.eval_var, h0, h1]

/-- **Example 3 literal-bound discrepancy** (`main.tex:588-595`): the paper's proposed terms
`u = x + #b1000` and `v = x + #b1001` fail condition `(6b)` of Theorem 3 at `x = #b0000`,
`i = #b1000` (where `#b1000 <_S #b0000` holds, yet `#b1000` lies in `[u, v) = [#b1000, #b1001)`),
and `(x + #b1001) - x = #b1001 ≠ #b0001` (`main.tex:590`). -/
theorem example3_literal_uv_fails :
    let uLit : TheoryTerm sigR1.ext (TheoryVar R1Var) (.bv 4) :=
      TheoryTerm.bvAdd (.var 0) (.bvConst 8#4)
    let vLit : TheoryTerm sigR1.ext (TheoryVar R1Var) (.bv 4) :=
      TheoryTerm.bvAdd (.var 0) (.bvConst 9#4)
    let σ₀ : Valuation (TheoryVar R1Var) := valR1 0#4 8#4 0#4
    (¬ ((∀ b : BitVec 4,
        let σ' := σ₀.update (s := .bv 4) (1 : TheoryVar R1Var (.bv 4)) b
        r1GuardLoop.eval σ' = true →
          (BitVec.ult b (uLit.eval σ') = true ∨ BitVec.ule (vLit.eval σ') b = true) ∧
          BitVec.ult (uLit.eval σ') (vLit.eval σ') = true) ∨
      (∀ b : BitVec 4,
        let σ' := σ₀.update (s := .bv 4) (1 : TheoryVar R1Var (.bv 4)) b
        r1GuardLoop.eval σ' = true →
          BitVec.ule (vLit.eval σ') b = true ∧ BitVec.ult b (uLit.eval σ') = true))) ∧
    (∀ x : BitVec 4, (x + 9#4) - x = 9#4 ∧ (x + 9#4) - x ≠ 1#4) := by
  refine ⟨?_, fun x => ⟨by abel, by
    have : (x + 9#4) - x = 9#4 := by abel
    rw [this]; decide⟩⟩
  have hupd0 : (valR1 0#4 8#4 0#4).update (s := .bv 4) (1 : TheoryVar R1Var (.bv 4)) 8#4
      (.bv 4) (0 : TheoryVar R1Var (.bv 4)) = 0#4 := by
    rw [Valuation.update_same_sort_ne (TVar := TheoryVar R1Var) (s := .bv 4)
      (valR1 0#4 8#4 0#4) (x := (1 : ℕ)) (y := (0 : ℕ)) (by decide)]
    rfl
  rintro (hleft | hright)
  · have h := hleft 8#4
    dsimp only at h
    have hcon : r1GuardLoop.eval
        ((valR1 0#4 8#4 0#4).update (s := .bv 4) (1 : TheoryVar R1Var (.bv 4)) 8#4) = true := by
      simp [r1GuardLoop, hupd0]
    have hres := (h hcon).1
    simp only [TheoryTerm.eval_bvAdd, TheoryTerm.eval_var, TheoryTerm.eval_bvConst, hupd0] at hres
    rcases hres with h1 | h2
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  · have h := hright 8#4
    dsimp only at h
    have hcon : r1GuardLoop.eval
        ((valR1 0#4 8#4 0#4).update (s := .bv 4) (1 : TheoryVar R1Var (.bv 4)) 8#4) = true := by
      simp [r1GuardLoop, hupd0]
    have hres := (h hcon).2
    simp only [TheoryTerm.eval_bvAdd, TheoryTerm.eval_var, TheoryTerm.eval_bvConst, hupd0] at hres
    exact absurd hres (by decide)

/-- **Repaired Example 3** (`main.tex:584-597`): with the repaired bounds `u = x`,
`v = x + #b0001` (`a = 0`, `c = #b000`), `P_1` satisfies `IsSingletonSelfLoop R1` and
`RepairedTeiri2Hyp 1 4 rfl`, yielding `procSSR P1 = {∅}` and `ChainFree R1 P1`. -/
theorem example3_repaired_teiri2 :
    srP1.IsSingletonSelfLoop R1 ∧
    srP1.RepairedTeiri2Hyp 1 4 rfl ∧
    procSSR (Sig := sigR1) (Var := R1Var) P1 = {∅} ∧
    ChainFree R1 P1 := by
  have hself : srP1.IsSingletonSelfLoop R1 := by
    rw [SingletonRule.isSingletonSelfLoop_iff, SingletonRule.formsSelfLoop_iff,
      SingletonRule.constraintSatisfiable_iff]
    exact ⟨chainStep_dp2_dp2, ⟨valR1 1#4 0#4 0#4, by simp [r1GuardLoop, valR1]⟩⟩
  have hstep1 : bvStepConst 4 0 (0#3) = 1#4 := by
    apply BitVec.eq_of_toNat_eq; rw [bvStepConst_toNat (by omega)]; rfl
  have hpow0 : bvPow2 4 0 = 1#4 := by
    apply BitVec.eq_of_toNat_eq; rw [bvPow2_toNat (by omega)]; rfl
  have hhyp : srP1.RepairedTeiri2Hyp 1 4 rfl := by
    rw [SingletonRule.repairedTeiri2Hyp_iff]
    refine ⟨srP1_preserves, srP1_rhsConstraintVarsClosed, 0, by omega, 0#3, r1IncI,
      castTheoryTerm_rfl _, ?_, srP1_rhsTheoryOnConstraint,
      .var (s := .bv 4) 0, TheoryTerm.bvAdd (.var 0) (.bvConst 1#4), ?_, ?_, ?_, ?_⟩
    · intro σ
      rw [eval_r1IncI]
      simp only [castTheoryVar_rfl, Fin.val_one, hstep1]
      abel
    · intro p hp
      simp only [TheoryTerm.vars_var, Set.mem_singleton_iff] at hp
      subst hp
      rw [SingletonRule.mem_lhsConstraintVars_iff]
      exact ⟨by change _ ∈ r1GuardLoop.vars; rw [srP1_constraint_vars]; simp, 0, rfl⟩
    · intro p hp
      simp only [TheoryTerm.vars_bvAdd, TheoryTerm.vars_var, TheoryTerm.vars_bvConst,
        Set.union_empty, Set.mem_singleton_iff] at hp
      subst hp
      rw [SingletonRule.mem_lhsConstraintVars_iff]
      exact ⟨by change _ ∈ r1GuardLoop.vars; rw [srP1_constraint_vars]; simp, 0, rfl⟩
    · intro σ _
      have h0_mem : (⟨sigR1.argSort srP1.sym 0, srP1.lhsVars 0⟩ : Σ s, R1Var s) ∈
          srP1.constraintLiftedVars := by
        rw [SingletonRule.mem_constraintLiftedVars_iff]
        exact ⟨⟨.bv 4, 0⟩, by change _ ∈ r1GuardLoop.vars; rw [srP1_constraint_vars]; simp, rfl⟩
      have h0 : srP1.applyRhsVal srP1_rhsTheoryOnConstraint Set.univ σ (.bv 4) 0 =
          σ (.bv 4) 0 := by
        simpa only [castTheoryVar_rfl, Fin.val_zero, TheoryTerm.eval_var] using
          srP1.applyRhsVal_at_lhs (hTh := srP1_rhsTheoryOnConstraint) (S := Set.univ) (j := 0) σ
            (Set.mem_univ 0) rfl h0_mem (tt := .var 0) (by simp)
      refine ⟨by simp [h0], by simp [h0], ?_⟩
      simp only [TheoryTerm.eval_bvAdd, TheoryTerm.eval_var, TheoryTerm.eval_bvConst, hpow0]
      have hsub : σ (.bv 4) 0 + 1#4 - σ (.bv 4) 0 = 1#4 := by abel
      rw [hsub]
      rfl
    · intro σ
      have hupd0 : ∀ b : BitVec 4,
          σ.update (s := .bv 4) (1 : TheoryVar R1Var (.bv 4)) b (.bv 4)
            (0 : TheoryVar R1Var (.bv 4)) = σ (.bv 4) 0 := fun b =>
        Valuation.update_same_sort_ne (TVar := TheoryVar R1Var) (s := .bv 4) σ
          (x := (1 : ℕ)) (y := (0 : ℕ)) (by decide) b
      by_cases hmax : (σ (.bv 4) 0).toNat < 15
      · left
        intro b
        dsimp only
        intro hcon
        simp only [r1GuardLoop, TheoryTerm.eval_bvSlt, TheoryTerm.eval_var, castTheoryVar_rfl,
          Fin.val_one, Valuation.update_self, hupd0, TheoryTerm.eval_bvAdd,
          TheoryTerm.eval_bvConst] at hcon ⊢
        have hne : b ≠ σ (.bv 4) 0 := by
          rintro rfl
          rw [BitVec.slt_eq_decide] at hcon
          simp at hcon
        have hne_nat : b.toNat ≠ (σ (.bv 4) 0).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
        have h1 : (1#4 : BitVec 4).toNat = 1 := rfl
        have hadd_nat : (σ (.bv 4) 0 + 1#4).toNat = (σ (.bv 4) 0).toNat + 1 := by
          rw [BitVec.toNat_add, h1]
          exact Nat.mod_eq_of_lt (by omega)
        rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide, BitVec.ult_eq_decide,
          decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, hadd_nat]
        omega
      · right
        intro b
        dsimp only
        intro hcon
        simp only [r1GuardLoop, TheoryTerm.eval_bvSlt, TheoryTerm.eval_var, castTheoryVar_rfl,
          Fin.val_one, Valuation.update_self, hupd0, TheoryTerm.eval_bvAdd,
          TheoryTerm.eval_bvConst] at hcon ⊢
        have hne : b ≠ σ (.bv 4) 0 := by
          rintro rfl
          rw [BitVec.slt_eq_decide] at hcon
          simp at hcon
        have hne_nat : b.toNat ≠ (σ (.bv 4) 0).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
        have h15 : (σ (.bv 4) 0).toNat = 15 := by
          have hlt := (σ (.bv 4) 0).isLt
          omega
        have hadd_nat : (σ (.bv 4) 0 + 1#4).toNat = 0 := by
          rw [BitVec.toNat_add, h15]
          rfl
        have hblt := b.isLt
        rw [BitVec.ule_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq, decide_eq_true_eq,
          hadd_nat, h15]
        omega
  exact ⟨hself, hhyp, procSSR_eq_empty_of_teiri2 hhyp,
    theorem_teiri2_repaired srP1 1 4 rfl hhyp⟩

/-- **Example 4** (`main.tex:710-714`): since `∀ i. i <_S x` is unsatisfiable (and `P_1` has zero
extra constraint variables, `RhsConstraintVarsClosed`, and `i ∉ Var(t_0) = {x}`), `P_1` satisfies
`RepairedTeiri3Hyp 1 4 rfl`, yielding `procSSR P1 = {∅}` and `ChainFree R1 P1`. -/
theorem example4_repaired_teiri3 :
    srP1.RepairedTeiri3Hyp 1 4 rfl ∧
    procSSR (Sig := sigR1) (Var := R1Var) P1 = {∅} ∧
    ChainFree R1 P1 := by
  have hstep1 : bvStepConst 4 0 (0#3) = 1#4 := by
    apply BitVec.eq_of_toNat_eq; rw [bvStepConst_toNat (by omega)]; rfl
  have hhyp : srP1.RepairedTeiri3Hyp 1 4 rfl := by
    rw [SingletonRule.repairedTeiri3Hyp_iff]
    refine ⟨by omega, srP1_preserves, srP1_rhsConstraintVarsClosed, ?_, 0#3, r1IncI,
      castTheoryTerm_rfl _, ?_, ?_⟩
    · intro j hjne hjmem hxi
      fin_cases j
      · simp only [Term.vars_var, Set.mem_singleton_iff] at hxi
        have h10 : (1 : ℕ) = 0 := eq_of_heq (Sigma.mk.inj_iff.mp hxi).2
        omega
      · exact hjne rfl
      · rw [SingletonRule.mem_constraintLiftedVars_iff] at hjmem
        rcases hjmem with ⟨q, hq, heq⟩
        change q ∈ r1GuardLoop.vars at hq
        rw [srP1_constraint_vars] at hq
        rcases hq with rfl | rfl
        · have h12 : (1 : ℕ) = 2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; omega
        · have h02 : (0 : ℕ) = 2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; omega
    · intro σ
      rw [eval_r1IncI]
      simp only [castTheoryVar_rfl, Fin.val_one, hstep1]
      abel
    · rintro ⟨σ, hσ⟩
      obtain ⟨σ', hσ'_out, hσ'_ev⟩ := (SingletonRule.existsExtra_iff srP1 _).mp (hσ (σ (.bv 4) 0))
      have hupd0 : σ.update (s := .bv 4) (1 : TheoryVar R1Var (.bv 4)) (σ (.bv 4) 0) (.bv 4)
          (0 : TheoryVar R1Var (.bv 4)) = σ (.bv 4) 0 :=
        Valuation.update_same_sort_ne (TVar := TheoryVar R1Var) (s := .bv 4) σ
          (x := (1 : ℕ)) (y := (0 : ℕ)) (by decide) _
      have hnot : ∀ p : Σ ts, TheoryVar R1Var ts, p ∉ srP1.extraConstraintVars := fun p => by
        rw [srP1_extraVars_empty]; exact False.elim
      have h1_eq : σ' (.bv 4) 1 = σ (.bv 4) 0 := by
        rw [hσ'_out ⟨.bv 4, 1⟩ (hnot _)]
        simp only [castTheoryVar_rfl, Fin.val_one, Valuation.update_self]
      have h0_eq : σ' (.bv 4) 0 = σ (.bv 4) 0 := by
        rw [hσ'_out ⟨.bv 4, 0⟩ (hnot _)]
        simpa only [castTheoryVar_rfl, Fin.val_one] using hupd0
      simp only [r1GuardLoop, TheoryTerm.eval_bvSlt, TheoryTerm.eval_var, h1_eq, h0_eq] at hσ'_ev
      rw [BitVec.slt_eq_decide] at hσ'_ev
      simp at hσ'_ev
  exact ⟨hhyp, procSSR_eq_empty_of_teiri3 hhyp,
    theorem_teiri3_repaired srP1 1 4 rfl hhyp⟩

/-- **End-to-End Termination of `R_1`** (`main.tex:596, 713`): combining Theorem 1
(`terminating_iff_dpSet_chainFree`), Theorem 2 (`procDG_isSound_finite` with `procDG_R1`), and
`procSSR_isSound` (with `example4_repaired_teiri3`), the 4-bit counting BV-LCTRS `R_1` is
terminating (`Cslib`'s `Relation.Terminating`). -/
theorem R1_terminating : R1.Terminating := by
  rw [terminating_iff_dpSet_chainFree]
  have hfin : (dpSet R1).Finite := by
    rw [dpSet_R1]
    exact Set.toFinite _
  apply procDG_isSound_finite R1 (depGraph R1)
    (fun P => (isDGApprox_iff R1 P (depGraph R1 P)).mpr
      fun _ _ h => (depGraph_adj_iff R1 P _ _).mpr h) hfin
  intro Q hQ
  rw [procDG_R1, Set.mem_singleton_iff] at hQ
  subst hQ
  exact chainFree_of_proc_empty R1 procSSR (procSSR_isSound R1) P1 example4_repaired_teiri3.2.1

end Examples3And4

end Papers.arxiv_2307_14094

end
