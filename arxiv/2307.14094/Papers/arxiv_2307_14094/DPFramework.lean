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

public import Papers.arxiv_2307_14094.Defs

import Cslib.Foundations.Relation.Termination
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Common

/-!
# The Dependency Pair Framework for BV-LCTRSs

This module proves the core dependency pair (DP) framework theorems stated in Sections 3 and 4 of
Ayuka Matsumi, Naoki Nishida, Misaki Kojima, and Donghoon Shin, *On Singleton Self-Loop Removal
for Termination of LCTRSs with Bit-Vector Arithmetic* (`arXiv:2307.14094`):

## Main results

- `terminating_iff_dpSet_chainFree` (Theorem 1, `main.tex:323-326`, citing
  Kop 2013): an LCTRS `R` is terminating iff `DP(R)` is chain-free.
- `isCyclicSCC_iff_maximal`: equivalence between the reachability-class definition of cyclic
  strongly connected components and maximal strongly connected subsets with nonempty paths.
- `procDG_isSound_finite` (Theorem 2, `main.tex:355-361`, cf. Kop 2013): the dependency graph
  processor `Proc_DG` induced by any DG approximation is sound on finite DP problems.
- `chainFree_of_acyclic_projection` (Section 4, `main.tex:435`): if a DP problem projects onto
  edges of an acyclic directed graph on a finite vertex type (such as `BitVec l`), then it is
  chain-free.
-/

public section

namespace Papers.arxiv_2307_14094

universe u v w

variable {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
  {Var : SortExpr UserSort → Type w}

/-! ### Helper Lemmas on Subterms, Context Lifting, and Minimal Non-Terminating Terms -/

section TermHelpers

variable {R : LCTRS Sig Var}

/-- Composing a reflexive-transitive path with a transitive path yields a transitive path. -/
private theorem reflTransGen_trans_transGen {α : Type*} {r : α → α → Prop} {a b c : α}
    (hab : Relation.ReflTransGen r a b) (hbc : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  induction hab with
  | refl => exact hbc
  | tail _ hstep ih => exact ih (.head hstep hbc)

/-- Composing a transitive path with a reflexive-transitive path yields a transitive path. -/
private theorem transGen_trans_reflTransGen {α : Type*} {r : α → α → Prop} {a b c : α}
    (hab : Relation.TransGen r a b) (hbc : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hstep ih => exact ih.tail hstep

/-- A single `Step R` on a subterm lifts to a single `Step R` on the enclosing term, preserving
the subterm relationship. -/
private theorem subterm_lift_step {s₁ s₂ : SortExpr UserSort}
    {u u' : Term Sig Var s₁} {t : Term Sig Var s₂}
    (hsub : Term.Subterm u t) (hstep : Step R u u') :
    ∃ t' : Term Sig Var s₂, Step R t t' ∧ Term.Subterm u' t' := by
  induction hsub with
  | refl _ => exact ⟨u', hstep, .refl u'⟩
  | theory f args j _ ih =>
    obtain ⟨a', hst, hsub'⟩ := ih hstep
    refine ⟨.theory f (Function.update args j a'), Step.congTheory f args j hst, ?_⟩
    exact Term.Subterm.theory f (Function.update args j a') j (by simpa using hsub')
  | func f args j _ ih =>
    obtain ⟨a', hst, hsub'⟩ := ih hstep
    refine ⟨.func f (Function.update args j a'), Step.congFunc f args j hst, ?_⟩
    exact Term.Subterm.func f (Function.update args j a') j (by simpa using hsub')

/-- A multi-step reduction `ReflTransGen (Step R)` on a subterm lifts to the enclosing term. -/
private theorem subterm_lift_reflTransGen {s₁ s₂ : SortExpr UserSort}
    {u u' : Term Sig Var s₁} {t : Term Sig Var s₂}
    (hsub : Term.Subterm u t) (hsteps : Relation.ReflTransGen (Step R) u u') :
    ∃ t' : Term Sig Var s₂, Relation.ReflTransGen (Step R) t t' ∧ Term.Subterm u' t' := by
  induction hsteps with
  | refl => exact ⟨t, .refl, hsub⟩
  | tail _ hstep ih =>
    obtain ⟨t₁, hrt, hsub₁⟩ := ih
    obtain ⟨t₂, hst, hsub₂⟩ := subterm_lift_step hsub₁ hstep
    exact ⟨t₂, hrt.tail hst, hsub₂⟩

/-- Every subterm of a strongly normalizing term is strongly normalizing. -/
private theorem sn_of_subterm {s₁ s₂ : SortExpr UserSort}
    {u : Term Sig Var s₁} {t : Term Sig Var s₂}
    (ht : Relation.SN (Step R) t) (hsub : Term.Subterm u t) :
    Relation.SN (Step R) u := by
  induction ht generalizing s₁ u with
  | intro t _ ih =>
    refine Relation.SN.intro fun u' hstep => ?_
    obtain ⟨t', hst, hsub'⟩ := subterm_lift_step hsub hstep
    exact ih t' hst hsub'

/-- Lifting `MarkedStep R` to `Step R` on the unmarked term. -/
private theorem markedStep_unmark {m₁ m₂ : MarkedTerm Sig Var} (h : MarkedStep R m₁ m₂) :
    ∃ hs : m₁.sym = m₂.sym, Step R m₁.unmark (congrArg Sig.retSort hs.symm ▸ m₂.unmark) := by
  cases h with
  | arg f args idx hstep =>
    refine ⟨rfl, ?_⟩
    simpa only [MarkedTerm.unmark_mk] using Step.congFunc f args idx hstep

/-- Lifting multi-step `MarkedStep R` to multi-step `Step R` on unmarked terms. -/
private theorem reflTransGen_markedStep_unmark {m₁ m₂ : MarkedTerm Sig Var}
    (h : Relation.ReflTransGen (MarkedStep R) m₁ m₂) :
    ∃ hs : m₁.sym = m₂.sym,
      Relation.ReflTransGen (Step R) m₁.unmark (congrArg Sig.retSort hs.symm ▸ m₂.unmark) := by
  induction h with
  | refl => exact ⟨rfl, .refl⟩
  | tail _ hstep ih =>
    rename_i m₂ m₃
    obtain ⟨hs₁, hrt⟩ := ih
    obtain ⟨hs₂, hst⟩ := markedStep_unmark hstep
    have hcomp : ∀ {f₁ f₂ f₃ : Sig.TermSym}
        {u₁ : Term Sig Var (Sig.retSort f₁)}
        {u₂ : Term Sig Var (Sig.retSort f₂)}
        {u₃ : Term Sig Var (Sig.retSort f₃)}
        (e₁ : f₁ = f₂) (e₂ : f₂ = f₃),
        Relation.ReflTransGen (Step R) u₁ (congrArg Sig.retSort e₁.symm ▸ u₂) →
        Step R u₂ (congrArg Sig.retSort e₂.symm ▸ u₃) →
        Relation.ReflTransGen (Step R) u₁ (congrArg Sig.retSort (e₁.trans e₂).symm ▸ u₃) := by
      rintro _ _ _ _ _ _ rfl rfl h1 h2
      exact h1.tail h2
    exact ⟨hs₁.trans hs₂, hcomp hs₁ hs₂ hrt hst⟩

/-- Componentwise single-argument step relation on dependent tuples `Fin n → α j`. -/
private def TupleStep {n : ℕ} {α : Fin n → Type*} (r : ∀ j, α j → α j → Prop)
    (a b : ∀ j, α j) : Prop :=
  ∃ (idx : Fin n) (u' : α idx), r idx (a idx) u' ∧ b = Function.update a idx u'

/-- Finite tuples of strongly normalizing elements are strongly normalizing under single-coordinate
steps. -/
private theorem tupleStep_sn :
    ∀ {n : ℕ} {α : Fin n → Type*} {r : ∀ j, α j → α j → Prop} {a : ∀ j, α j},
      (∀ j, Relation.SN (r j) (a j)) → Relation.SN (TupleStep r) a
  | 0, _, _, _, _ =>
    Relation.SN.intro fun _ ⟨idx, _, _, _⟩ => Fin.elim0 idx
  | n + 1, α, r, a, h => by
    have hcons : Fin.cons (a 0) (fun j : Fin n => a j.succ) = a := by
      funext j; exact Fin.cases rfl (fun _ => rfl) j
    rw [← hcons]
    have h0 : Relation.SN (r 0) (a 0) := h 0
    have htail : Relation.SN (TupleStep (fun j : Fin n => r j.succ)) (fun j => a j.succ) :=
      tupleStep_sn (fun j => h j.succ)
    generalize a 0 = x at h0
    generalize (fun j : Fin n => a j.succ) = xs at htail
    induction h0 generalizing xs with
    | intro x _ ihx =>
      induction htail with
      | intro xs hacc ihxs =>
        refine Relation.SN.intro fun b ⟨idx, u', hstep, hb⟩ => ?_
        subst hb
        refine Fin.cases (motive := fun idx =>
            ∀ u' : α idx, r idx (Fin.cons x xs idx) u' →
              Relation.SN (TupleStep r) (Function.update (Fin.cons x xs) idx u'))
          ?_ ?_ idx u' hstep
        · intro u' hstep0
          have hupd : Function.update (Fin.cons x xs) 0 u' = Fin.cons u' xs := by
            funext j
            refine Fin.cases (by simp) (fun j' => ?_) j
            simp
          rw [hupd]
          exact ihx u' hstep0 xs (Acc.intro xs hacc)
        · intro idx' u' hstep'
          have hupd : Function.update (Fin.cons x xs) idx'.succ u' =
              Fin.cons x (Function.update xs idx' u') := by
            funext j
            refine Fin.cases ?_ ?_ j
            · simp [Function.update_of_ne (Fin.succ_ne_zero idx').symm]
            · intro j'
              by_cases hj : j' = idx'
              · subst hj; simp
              · have hne : j'.succ ≠ idx'.succ := fun h => hj (Fin.succ_inj.mp h)
                simp [Function.update_of_ne hne, Function.update_of_ne hj]
          rw [hupd]
          exact ihxs (Function.update xs idx' u') ⟨idx', u', hstep', rfl⟩

/-- Every theory-headed term whose immediate arguments are all strongly normalizing is itself
strongly normalizing. -/
private theorem sn_theory_of_args_sn (f : TheorySym Sig.ext)
    {args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j))}
    (hargs : ∀ j, Relation.SN (Step R) (args j)) :
    Relation.SN (Step R) (.theory f args) := by
  have hts : Relation.SN (TupleStep (fun j => Step R (s := .theory (f.argSort j)))) args :=
    tupleStep_sn hargs
  clear hargs
  induction hts with
  | intro args _ ih =>
    refine Relation.SN.intro fun t' hstep => ?_
    rcases step_theory_inv hstep with ⟨_, vals, _, rfl⟩ | ⟨idx, u', harg, rfl⟩
    · exact Relation.SN.of_normal (normal_val f.retSort (f.eval vals))
    · exact ih (Function.update args idx u') ⟨idx, u', harg, rfl⟩

/-- Every constructor-headed term (root not in `D_R`) whose immediate arguments are all strongly
normalizing is itself strongly normalizing. -/
private theorem sn_func_of_not_defined {f : Sig.TermSym} (hundef : ¬ IsDefined R f)
    {args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)}
    (hargs : ∀ j, Relation.SN (Step R) (args j)) :
    Relation.SN (Step R) (.func f args) := by
  have hts : Relation.SN (TupleStep (fun j => Step R (s := Sig.argSort f j))) args :=
    tupleStep_sn hargs
  clear hargs
  induction hts with
  | intro args _ ih =>
    refine Relation.SN.intro fun t' hstep => ?_
    rcases step_func_inv hstep with ⟨ρ, hρ, hroot, _, _, _, _⟩ | ⟨idx, u', harg, rfl⟩
    · exact False.elim (hundef ((isDefined_iff R f).mpr ⟨ρ, hρ, hroot⟩))
    · exact ih (Function.update args idx u') ⟨idx, u', harg, rfl⟩

/-- A minimal non-terminating (MNT) term: not strongly normalizing, while every immediate
subterm is strongly normalizing. -/
private def IsMNT (R : LCTRS Sig Var) {s : SortExpr UserSort} (t : Term Sig Var s) : Prop :=
  ¬ Relation.SN (Step R) t ∧
    match t with
    | .var _ => True
    | .theory _ args => ∀ j, Relation.SN (Step R) (args j)
    | .func _ args => ∀ j, Relation.SN (Step R) (args j)

/-- Every non-strongly-normalizing term contains a minimal non-terminating subterm. -/
private theorem exists_mnt_of_not_sn {s : SortExpr UserSort} {t : Term Sig Var s}
    (hnsn : ¬ Relation.SN (Step R) t) :
    ∃ (s' : SortExpr UserSort) (u : Term Sig Var s'), Term.Subterm u t ∧ IsMNT R u := by
  induction t with
  | var x => exact False.elim (hnsn (Relation.SN.of_normal (normal_var x)))
  | theory f args ih =>
    by_cases hall : ∀ j, Relation.SN (Step R) (args j)
    · exact ⟨_, .theory f args, .refl _, hnsn, hall⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      obtain ⟨s', u, hsub, hmnt⟩ := ih j hj
      exact ⟨s', u, .theory f args j hsub, hmnt⟩
  | func f args ih =>
    by_cases hall : ∀ j, Relation.SN (Step R) (args j)
    · exact ⟨_, .func f args, .refl _, hnsn, hall⟩
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      obtain ⟨s', u, hsub, hmnt⟩ := ih j hj
      exact ⟨s', u, .func f args j hsub, hmnt⟩

/-- Any subterm of `t.subst γ` either lies inside `γ(x)` for some `x ∈ t.vars` or is `u.subst γ`
for a non-variable subterm `u` of `t`. -/
private theorem subterm_subst_cases {s₁ s₂ : SortExpr UserSort}
    {v : Term Sig Var s₁} {t : Term Sig Var s₂} {γ : Subst Sig Var}
    (hsub : Term.Subterm v (t.subst γ)) :
    (∃ p ∈ t.vars, Term.Subterm v (γ p.1 p.2)) ∨
    (∃ (u : Term Sig Var s₁), Term.Subterm u t ∧ (∀ x : Var s₁, u ≠ .var x) ∧ v = u.subst γ) := by
  induction t with
  | var x =>
    rw [Term.subst_var] at hsub
    exact Or.inl ⟨⟨_, x⟩, by simp, hsub⟩
  | theory f args ih =>
    rw [Term.subst_theory] at hsub
    rcases subterm_theory_inv hsub with ⟨hs, heq⟩ | ⟨j, hsub'⟩
    · subst hs
      refine Or.inr ⟨.theory f args, .refl _, fun x hx => ?_, ?_⟩
      · cases hx
      · rw [Term.subst_theory]; exact heq
    · rcases ih j hsub' with ⟨p, hp, hvp⟩ | ⟨u, hu, hnv, hv⟩
      · exact Or.inl ⟨p, by rw [Term.vars_theory]; exact Set.mem_iUnion.mpr ⟨j, hp⟩, hvp⟩
      · exact Or.inr ⟨u, .theory f args j hu, hnv, hv⟩
  | func f args ih =>
    rw [Term.subst_func] at hsub
    rcases subterm_func_inv hsub with ⟨hs, heq⟩ | ⟨j, hsub'⟩
    · subst hs
      refine Or.inr ⟨.func f args, .refl _, fun x hx => ?_, ?_⟩
      · cases hx
      · rw [Term.subst_func]; exact heq
    · rcases ih j hsub' with ⟨p, hp, hvp⟩ | ⟨u, hu, hnv, hv⟩
      · exact Or.inl ⟨p, by rw [Term.vars_func]; exact Set.mem_iUnion.mpr ⟨j, hp⟩, hvp⟩
      · exact Or.inr ⟨u, .func f args j hu, hnv, hv⟩

/-- Every MNT term is rooted by a defined symbol `f ∈ D_R`. -/
private theorem mnt_is_defined_func {s : SortExpr UserSort} {t : Term Sig Var s}
    (hmnt : IsMNT R t) :
    ∃ (f : Sig.TermSym) (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j))
      (hs : s = Sig.retSort f),
      IsDefined R f ∧ hs ▸ t = .func f args ∧ ∀ j, Relation.SN (Step R) (args j) := by
  cases t with
  | var x => exact False.elim (hmnt.1 (Relation.SN.of_normal (normal_var x)))
  | theory f args => exact False.elim (hmnt.1 (sn_theory_of_args_sn f hmnt.2))
  | func f args =>
    by_cases hdef : IsDefined R f
    · exact ⟨f, args, rfl, hdef, rfl, hmnt.2⟩
    · exact False.elim (hmnt.1 (sn_func_of_not_defined hdef hmnt.2))

/-- If `x ∈ t.vars`, then `γ(x)` is a subterm of `t.subst γ`. -/
private theorem subterm_of_mem_vars {s : SortExpr UserSort} {t : Term Sig Var s}
    {p : Σ s', Var s'} (hp : p ∈ t.vars) (γ : Subst Sig Var) :
    Term.Subterm (γ p.1 p.2) (t.subst γ) := by
  induction t with
  | var x =>
    rw [Term.vars_var] at hp
    have hpx : p = ⟨_, x⟩ := hp
    subst hpx
    rw [Term.subst_var]
    exact .refl _
  | theory f args ih =>
    rw [Term.vars_theory] at hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    rw [Term.subst_theory]
    exact .theory f (fun k => (args k).subst γ) j (ih j hj)
  | func f args ih =>
    rw [Term.vars_func] at hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    rw [Term.subst_func]
    exact .func f (fun k => (args k).subst γ) j (ih j hj)

/-- Core step of Arts–Giesl / Kop's DP soundness proof: any MNT marked-headed term reduces below
the root to an instance of a dependency pair `dp ∈ dpSet R` whose substituted RHS is again MNT. -/
private theorem mnt_step_to_dp {f : Sig.TermSym}
    {args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)}
    (hmnt : IsMNT R (.func f args)) :
    ∃ (dp : DP Sig Var) (γ : Subst Sig Var),
      dp ∈ dpSet R ∧ dp.Respects γ ∧
      Relation.ReflTransGen (MarkedStep R) ⟨f, args⟩ (dp.lhs.subst γ) ∧
      IsMNT R (dp.rhs.subst γ).unmark := by
  have hts : Relation.SN (TupleStep (fun j => Step R (s := Sig.argSort f j))) args :=
    tupleStep_sn hmnt.2
  induction hts with
  | intro args _ ih =>
    obtain ⟨hnsn, hargs_sn⟩ := hmnt
    have hex : ∃ t', Step R (.func f args) t' ∧ ¬ Relation.SN (Step R) t' := by
      by_contra hno
      push Not at hno
      exact hnsn (Relation.SN.intro hno)
    obtain ⟨t', hstep, hnsn'⟩ := hex
    rcases step_func_inv hstep with
      ⟨ρ, hρ, hroot, γ, hresp, hlhsEq, hrhsEq⟩ | ⟨idx, u', harg, rfl⟩
    · subst hroot
      have hargs_eq : (fun j => (ρ.lhsArgs j).subst γ) = args := by
        rw [Rule.lhs_eq, Term.subst_func] at hlhsEq
        injection hlhsEq
      have hnsn_rhs : ¬ Relation.SN (Step R) (ρ.rhs.subst γ) := by
        simpa only [hrhsEq] using hnsn'
      obtain ⟨s', v, hvsub, hvmnt⟩ := exists_mnt_of_not_sn hnsn_rhs
      rcases subterm_subst_cases hvsub with ⟨p, hp_rhs, hv_in_γ⟩ | ⟨u, hu_sub, hu_nv, hv_eq⟩
      · exfalso
        by_cases hp_lhs : p ∈ ρ.lhs.vars
        · rw [Rule.lhs_eq, Term.vars_func] at hp_lhs
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp_lhs
          have hsub_arg : Term.Subterm (γ p.1 p.2) (args j) := by
            rw [← hargs_eq]
            exact subterm_of_mem_vars hj γ
          have hsn_v : Relation.SN (Step R) v :=
            sn_of_subterm (hargs_sn j) (hv_in_γ.trans hsub_arg)
          exact hvmnt.1 hsn_v
        · have hresp' := (Rule.respects_iff ρ γ).mp hresp
          have hval : (γ p.1 p.2).IsValue := hresp'.2 p hp_rhs hp_lhs
          rcases p with ⟨sp, xp⟩
          generalize hγw : γ sp xp = w at hval hv_in_γ
          cases hval with
          | mk ts c =>
            have hsn_val : Relation.SN (Step R) (Term.val (Sig := Sig) (Var := Var) ts c) :=
              Relation.SN.of_normal (normal_val ts c)
            exact hvmnt.1 (sn_of_subterm hsn_val hv_in_γ)
      · obtain ⟨g, vargs, hs', hgdef, hv_func, _⟩ := mnt_is_defined_func hvmnt
        cases u with
        | var x => exact False.elim (hu_nv x rfl)
        | theory _ _ =>
          rw [hv_eq, Term.subst_theory] at hv_func
          have h := congrArg Term.headFunc? hv_func
          rw [Term.headFunc?_cast, Term.headFunc?_theory, Term.headFunc?_func] at h
          cases h
        | func g' uargs =>
          rw [hv_eq, Term.subst_func] at hv_func
          have h := congrArg Term.headFunc? hv_func
          rw [Term.headFunc?_cast, Term.headFunc?_func, Term.headFunc?_func] at h
          have hgg : g' = g := Option.some.inj h
          subst hgg
          let dp : DP Sig Var :=
            { lhs := ⟨ρ.lhsRoot, ρ.lhsArgs⟩
              rhs := ⟨g', uargs⟩
              constraint := ρ.constraint }
          have hresp' := (Rule.respects_iff ρ γ).mp hresp
          refine ⟨dp, γ, (mem_dpSet_iff R dp).mpr
            ⟨ρ, hρ, rfl, rfl, hgdef, by simpa only [dp, MarkedTerm.unmark_mk] using hu_sub⟩,
            ?_, ?_, ?_⟩
          · rw [DP.respects_iff]
            refine ⟨hresp'.1, fun p hp_rhs hp_lhs => ?_⟩
            have hp_func : p ∈ (Term.func g' uargs).vars := by
              rw [← MarkedTerm.unmark_mk, MarkedTerm.vars_unmark]
              exact hp_rhs
            have hp_in_r : p ∈ ρ.rhs.vars := hu_sub.vars_subset hp_func
            have hp_not_l : p ∉ ρ.lhs.vars := by
              rw [Rule.lhs_eq, Term.vars_func]
              simpa [dp, MarkedTerm.vars_mk] using hp_lhs
            exact hresp'.2 p hp_in_r hp_not_l
          · have hmlhs : dp.lhs.subst γ = ⟨ρ.lhsRoot, args⟩ := by
              simp only [dp, MarkedTerm.subst_mk, hargs_eq]
            rw [hmlhs]
          · have hmrhs : (dp.rhs.subst γ).unmark = v := by
              simp only [dp, MarkedTerm.unmark_subst, MarkedTerm.unmark_mk]
              exact hv_eq.symm
            rw [hmrhs]
            exact hvmnt
    · have hargs'_sn : ∀ j, Relation.SN (Step R) (Function.update args idx u' j) := by
        intro j
        by_cases hj : j = idx
        · subst hj
          simp only [Function.update_self]
          exact Relation.SN.of_rel (hargs_sn j) harg
        · simp only [Function.update_of_ne hj]
          exact hargs_sn j
      obtain ⟨dp, γ, hdp, hresp, hsteps, hmnt'⟩ :=
        ih (Function.update args idx u') ⟨idx, u', harg, rfl⟩ ⟨hnsn', hargs'_sn⟩
      exact ⟨dp, γ, hdp, hresp, .head (MarkedStep.arg f args idx harg) hsteps, hmnt'⟩

end TermHelpers

/-! ### Theorem 1: Termination iff Chain-Freeness of `DP(R)` -/

section MainDPTheorems

/-- **Theorem 1** (`\label{termination}`, `main.tex:323-326`, citing Kop 2013): An LCTRS `R` is
terminating if and only if the initial DP problem `DP(R)` is chain-free. -/
theorem terminating_iff_dpSet_chainFree (R : LCTRS Sig Var) :
    R.Terminating ↔ ChainFree R (dpSet R) := by
  constructor
  · -- Direction `→`: terminating `R` implies `DP(R)` is chain-free.
    intro hterm
    rw [chainFree_iff, hasInfiniteChain_iff]
    rintro ⟨ρ, γ, hmem, hresp, hsteps⟩
    have hstep_chain : ∀ k : ℕ, ∃ (r_k : Rule Sig Var),
        r_k ∈ R.rules ∧
        (ρ k).lhs = ⟨r_k.lhsRoot, r_k.lhsArgs⟩ ∧
        Term.Subterm (ρ k).rhs.unmark r_k.rhs ∧
        ∃ γ' : Subst Sig Var,
          r_k.Respects γ' ∧
          (ρ k).lhs.unmark.subst γ' = (ρ k).lhs.unmark.subst (γ k) ∧
          (ρ k).rhs.unmark.subst γ' = (ρ k).rhs.unmark.subst (γ k) := by
      intro k
      obtain ⟨r_k, hrk, hlhs, hcon, _, hsub⟩ := (mem_dpSet_iff R (ρ k)).mp (hmem k)
      have hrespk := (DP.respects_iff (ρ k) (γ k)).mp (hresp k)
      classical
      let γ' : Subst Sig Var := fun s x =>
        match s, x with
        | .user u, x => γ k (.user u) x
        | .theory ts, x =>
          if (⟨.theory ts, x⟩ : Σ s', Var s') ∈ (ρ k).lhs.vars ∨
              (⟨.theory ts, x⟩ : Σ s', Var s') ∈ (ρ k).rhs.vars ∨
              ⟨ts, x⟩ ∈ r_k.constraint.vars then
            γ k (.theory ts) x
          else
            .val ts (TheoryVal.default ts)
      have hγ'_lhs : (ρ k).lhs.unmark.subst γ' = (ρ k).lhs.unmark.subst (γ k) := by
        apply Term.subst_congr
        rintro ⟨s, x⟩ hp
        rw [MarkedTerm.vars_unmark] at hp
        cases s with
        | user _ => rfl
        | theory ts => simp only [γ', hp, true_or, ↓reduceIte]
      have hγ'_rhs : (ρ k).rhs.unmark.subst γ' = (ρ k).rhs.unmark.subst (γ k) := by
        apply Term.subst_congr
        rintro ⟨s, x⟩ hp
        rw [MarkedTerm.vars_unmark] at hp
        cases s with
        | user _ => rfl
        | theory ts => simp only [γ', hp, true_or, or_true, ↓reduceIte]
      have hγ'_resp : r_k.Respects γ' := by
        rw [Rule.respects_iff]
        refine ⟨?_, ?_⟩
        · rw [Subst.satisfies_iff]
          obtain ⟨σ, hσ, hev⟩ := (Subst.satisfies_iff).mp hrespk.1
          rw [hcon] at hσ hev
          refine ⟨σ, ?_, hev⟩
          intro ts x hx
          simp only [γ', hx, or_true, ↓reduceIte]
          exact hσ ts x hx
        · rintro ⟨s, x⟩ hp_rhs hp_not_lhs
          have hp_not_dplhs : (⟨s, x⟩ : Σ s', Var s') ∉ (ρ k).lhs.vars := by
            rw [Rule.lhs_eq, Term.vars_func] at hp_not_lhs
            rw [hlhs, MarkedTerm.vars_mk]
            exact hp_not_lhs
          have hp_not_f : (⟨s, x⟩ : Σ s', Var s') ∉ (Term.func r_k.lhsRoot r_k.lhsArgs).vars := by
            rw [← Rule.lhs_eq]; exact hp_not_lhs
          obtain ⟨ts, hts⟩ := r_k.rhs_extra_theory ⟨s, x⟩ hp_rhs hp_not_f
          dsimp only at hts
          subst hts
          by_cases hcase : (⟨.theory ts, x⟩ : Σ s', Var s') ∈ (ρ k).lhs.vars ∨
              (⟨.theory ts, x⟩ : Σ s', Var s') ∈ (ρ k).rhs.vars ∨
              ⟨ts, x⟩ ∈ r_k.constraint.vars
          · simp only [γ', hcase, ↓reduceIte]
            rcases hcase with h1 | h2 | h3
            · exact False.elim (hp_not_dplhs h1)
            · exact hrespk.2 ⟨.theory ts, x⟩ h2 hp_not_dplhs
            · obtain ⟨σ, hσ, _⟩ := (Subst.satisfies_iff).mp hrespk.1
              rw [hcon] at hσ
              rw [hσ ts x h3]
              exact .mk ts (σ ts x)
          · simp only [γ', hcase, ↓reduceIte]
            exact .mk ts (TheoryVal.default ts)
      exact ⟨r_k, hrk, hlhs, hsub, γ', hγ'_resp, hγ'_lhs, hγ'_rhs⟩
    -- Build an infinite `TransGen (Step R)` chain at sort `Sig.retSort (ρ 0).lhs.sym`.
    let s₀ : SortExpr UserSort := Sig.retSort (ρ 0).lhs.sym
    have hbuild_exists : ∀ (k : ℕ) (tk : Term Sig Var s₀),
        Term.Subterm ((ρ k).lhs.unmark.subst (γ k)) tk →
        ∃ t' : Term Sig Var s₀,
          Term.Subterm ((ρ (k + 1)).lhs.unmark.subst (γ (k + 1))) t' ∧
          Relation.TransGen (Step R) tk t' := by
      intro k tk hsubk
      obtain ⟨r_k, hrk, hlhs, hsub_r, γ', hγ'_resp, hγ'_lhs, hγ'_rhs⟩ := hstep_chain k
      have hrule_step :
          Step R ((ρ k).lhs.unmark.subst (γ k))
            (congrArg Sig.retSort (congrArg MarkedTerm.sym hlhs).symm ▸ r_k.rhs.subst γ') := by
        have hstep0 : Step R (r_k.lhs.subst γ') (r_k.rhs.subst γ') := Step.rule hrk γ' hγ'_resp
        have hstep_gen : ∀ (m : MarkedTerm Sig Var) (e : m = ⟨r_k.lhsRoot, r_k.lhsArgs⟩),
            m.unmark.subst γ' = m.unmark.subst (γ k) →
            Step R (m.unmark.subst (γ k))
              (congrArg Sig.retSort (congrArg MarkedTerm.sym e).symm ▸ r_k.rhs.subst γ') := by
          rintro _ rfl heq
          rw [← heq, MarkedTerm.unmark_mk, ← Rule.lhs_eq]
          exact hstep0
        exact hstep_gen (ρ k).lhs hlhs hγ'_lhs
      obtain ⟨t_mid, hst_mid, hsub_mid⟩ := subterm_lift_step hsubk hrule_step
      have hsub_dp_rhs :
          Term.Subterm ((ρ k).rhs.unmark.subst (γ k)) t_mid := by
        have hsub1 : Term.Subterm ((ρ k).rhs.unmark.subst γ') (r_k.rhs.subst γ') :=
          hsub_r.subst γ'
        rw [hγ'_rhs] at hsub1
        have hsub_gen : ∀ (m : MarkedTerm Sig Var) (e : m = ⟨r_k.lhsRoot, r_k.lhsArgs⟩),
            Term.Subterm ((ρ k).rhs.unmark.subst (γ k))
              (congrArg Sig.retSort (congrArg MarkedTerm.sym e).symm ▸ r_k.rhs.subst γ') := by
          rintro _ rfl; exact hsub1
        exact (hsub_gen (ρ k).lhs hlhs).trans hsub_mid
      obtain ⟨hsym, hrt_unmark⟩ := reflTransGen_markedStep_unmark (hsteps k)
      rw [← MarkedTerm.unmark_subst] at hsub_dp_rhs
      obtain ⟨t_next, hrt_next, hsub_next⟩ := subterm_lift_reflTransGen hsub_dp_rhs hrt_unmark
      have hsub_next' : Term.Subterm ((ρ (k + 1)).lhs.unmark.subst (γ (k + 1))) t_next := by
        have hsub_cast : ∀ {f₁ f₂ : Sig.TermSym}
            {a : Term Sig Var (Sig.retSort f₂)} {b : Term Sig Var s₀}
            (e : f₁ = f₂),
            Term.Subterm (congrArg Sig.retSort e.symm ▸ a) b → Term.Subterm a b := by
          rintro _ _ _ _ rfl h; exact h
        rw [← MarkedTerm.unmark_subst]
        exact hsub_cast hsym hsub_next
      exact ⟨t_next, hsub_next', Relation.TransGen.head' hst_mid hrt_next⟩
    let chain : (k : ℕ) →
        { t : Term Sig Var s₀ // Term.Subterm ((ρ k).lhs.unmark.subst (γ k)) t } :=
      Nat.rec ⟨(ρ 0).lhs.unmark.subst (γ 0), .refl _⟩
        fun k prev =>
          ⟨Classical.choose (hbuild_exists k prev.1 prev.2),
            (Classical.choose_spec (hbuild_exists k prev.1 prev.2)).1⟩
    have htrans : ∀ k : ℕ, Relation.TransGen (Step R) (chain k).1 (chain (k + 1)).1 :=
      fun k => (Classical.choose_spec (hbuild_exists k (chain k).1 (chain k).2)).2
    have hterm_trans : Relation.Terminating (Relation.TransGen (Step R (s := s₀))) :=
      ((LCTRS.terminating_iff R).mp hterm s₀).to_transGen
    have hempty := (Relation.Terminating.iff_isEmpty_chain
      (r := Relation.TransGen (Step R (s := s₀)))).mp hterm_trans
    exact hempty.false ⟨fun k => (chain k).1, htrans⟩
  · -- Direction `←`: chain-free `DP(R)` implies `R` is terminating.
    intro hcf
    rw [LCTRS.terminating_iff]
    intro s
    rw [Relation.Terminating.iff_forall_sn]
    intro t
    by_contra hnsn
    obtain ⟨s', u, _, hmnt0⟩ := exists_mnt_of_not_sn hnsn
    obtain ⟨f0, args0, hs0, _, huf0, _⟩ := mnt_is_defined_func hmnt0
    subst hs0
    have hmnt_f0 : IsMNT R (MarkedTerm.mk f0 args0).unmark := by
      rw [MarkedTerm.unmark_mk, ← huf0]
      exact hmnt0
    let State := { m : MarkedTerm Sig Var // IsMNT R m.unmark }
    let stepFn : State → DP Sig Var × Subst Sig Var × State := fun st =>
      have hm : IsMNT R (.func st.1.sym st.1.args) := by
        rw [← MarkedTerm.unmark_eq]; exact st.2
      have h := mnt_step_to_dp hm
      let dp := Classical.choose h
      let γ := Classical.choose (Classical.choose_spec h)
      have hspec := Classical.choose_spec (Classical.choose_spec h)
      (dp, γ, ⟨dp.rhs.subst γ, hspec.2.2.2⟩)
    let stSeq : ℕ → State :=
      Nat.rec ⟨⟨f0, args0⟩, hmnt_f0⟩ fun _ prev => (stepFn prev).2.2
    let ρ : ℕ → DP Sig Var := fun k => (stepFn (stSeq k)).1
    let γ : ℕ → Subst Sig Var := fun k => (stepFn (stSeq k)).2.1
    rw [chainFree_iff, hasInfiniteChain_iff] at hcf
    refine hcf ⟨ρ, γ, ?_, ?_, ?_⟩
    · intro k
      have hm : IsMNT R (.func (stSeq k).1.sym (stSeq k).1.args) := by
        rw [← MarkedTerm.unmark_eq]; exact (stSeq k).2
      exact (Classical.choose_spec (Classical.choose_spec (mnt_step_to_dp hm))).1
    · intro k
      have hm : IsMNT R (.func (stSeq k).1.sym (stSeq k).1.args) := by
        rw [← MarkedTerm.unmark_eq]; exact (stSeq k).2
      exact (Classical.choose_spec (Classical.choose_spec (mnt_step_to_dp hm))).2.1
    · intro k
      have hm : IsMNT R (.func (stSeq (k + 1)).1.sym (stSeq (k + 1)).1.args) := by
        rw [← MarkedTerm.unmark_eq]; exact (stSeq (k + 1)).2
      exact (Classical.choose_spec (Classical.choose_spec (mnt_step_to_dp hm))).2.2.1

/-! ### Theorem 2: Soundness of the Dependency Graph Processor `Proc_DG` -/

/-- Characterization of cyclic SCCs: `S` is a cyclic SCC of `G` iff `S` is nonempty, every pair
of vertices in `S` is connected by a nonempty directed path (`TransGen`), and `S` is maximal
with this property. -/
theorem isCyclicSCC_iff_maximal {V : Type*} (G : Digraph V) (S : Set V) :
    IsCyclicSCC G S ↔
      S.Nonempty ∧
      (∀ v ∈ S, ∀ w ∈ S, Relation.TransGen G.Adj v w) ∧
      (∀ T : Set V, S ⊆ T → (∀ v ∈ T, ∀ w ∈ T, Relation.TransGen G.Adj v w) → T ⊆ S) := by
  rw [isCyclicSCC_iff]
  constructor
  · rintro ⟨u, huu, rfl⟩
    refine ⟨⟨u, .refl, .refl⟩, ?_, ?_⟩
    · rintro v ⟨_, hvu⟩ w ⟨huw, _⟩
      exact transGen_trans_reflTransGen (reflTransGen_trans_transGen hvu huu) huw
    · intro T hST hT w hw
      have huT : u ∈ T := hST ⟨.refl, .refl⟩
      exact ⟨(hT u huT w hw).to_reflTransGen, (hT w hw u huT).to_reflTransGen⟩
  · rintro ⟨⟨u, huS⟩, hconn, hmax⟩
    have huu : Relation.TransGen G.Adj u u := hconn u huS u huS
    let C : Set V := {v | Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u}
    have hSC : S ⊆ C := fun v hv =>
      ⟨(hconn u huS v hv).to_reflTransGen, (hconn v hv u huS).to_reflTransGen⟩
    have hCS : C ⊆ S := hmax C hSC fun v hv w hw =>
      transGen_trans_reflTransGen (reflTransGen_trans_transGen hv.2 huu) hw.1
    exact ⟨u, huu, Set.Subset.antisymm hSC hCS⟩

/-- **Theorem 2** (`main.tex:355-361`, cf. Kop 2013): The dependency graph processor `Proc_DG`
using any DG approximation is sound on finite DP problems: if every cyclic SCC subproblem is
chain-free, then the DP problem `P` is chain-free. -/
theorem procDG_isSound_finite (R : LCTRS Sig Var)
    (approx : (P : Set (DP Sig Var)) → Digraph P)
    (happrox : ∀ P : Set (DP Sig Var), IsDGApprox R P (approx P))
    {P : Set (DP Sig Var)} (hfin : P.Finite)
    (hsub : ∀ Q ∈ procDG approx P, ChainFree R Q) :
    ChainFree R P := by
  rw [chainFree_iff, hasInfiniteChain_iff]
  rintro ⟨ρ, γ, hmem, hresp, hsteps⟩
  let v : ℕ → P := fun k => ⟨ρ k, hmem k⟩
  have hadj : ∀ k : ℕ, (approx P).Adj (v k) (v (k + 1)) := fun k =>
    (isDGApprox_iff R P (approx P)).mp (happrox P) (v k) (v (k + 1))
      ((chainStep_iff R _ _).mpr ⟨γ k, γ (k + 1), hresp k, hresp (k + 1), hsteps k⟩)
  have hreach : ∀ {a b : ℕ}, a ≤ b → Relation.ReflTransGen (approx P).Adj (v a) (v b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact .refl
    | succ d ih => exact (ih (Nat.le_add_right a d)).tail (hadj (a + d))
  have hreach_pos : ∀ {a b : ℕ}, a < b → Relation.TransGen (approx P).Adj (v a) (v b) := by
    intro a b hab
    have h1 := hreach (Nat.le_sub_one_of_lt hab)
    have h2 := Relation.TransGen.single (hadj (b - 1))
    have hb : b - 1 + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))
    rw [hb] at h2
    exact reflTransGen_trans_transGen h1 h2
  let infOften : Set P := { x | { k : ℕ | v k = x }.Infinite }
  have hfinP : Finite P := hfin.to_subtype
  have hfin_comp : (⋃ x ∈ infOftenᶜ, { k : ℕ | v k = x }).Finite := by
    refine Set.Finite.biUnion (Set.toFinite infOftenᶜ) fun x hx => ?_
    simpa [infOften, Set.not_infinite] using hx
  have hbdd : ∃ N : ℕ, ∀ k ≥ N, v k ∈ infOften := by
    obtain ⟨M, hM⟩ := hfin_comp.bddAbove
    refine ⟨M + 1, fun k hk => ?_⟩
    by_contra hnot
    have hk_in : k ∈ ⋃ x ∈ infOftenᶜ, { m : ℕ | v m = x } :=
      Set.mem_biUnion hnot rfl
    have hle : k ≤ M := hM hk_in
    omega
  obtain ⟨N, hN⟩ := hbdd
  let u : P := v N
  have hu_inf : u ∈ infOften := hN N (le_refl N)
  have hex_gt : ∀ n : ℕ, ∃ M : ℕ, n < M ∧ v M = u := by
    intro n
    by_contra hno
    push Not at hno
    have hsub_fin : { k : ℕ | v k = u } ⊆ (Finset.range (n + 1) : Set ℕ) := by
      intro k hk
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hlt
      exact hno k (by omega) hk
    exact hu_inf ((Finset.range (n + 1)).finite_toSet.subset hsub_fin)
  obtain ⟨M, hNM, hMu⟩ := hex_gt N
  have huu : Relation.TransGen (approx P).Adj u u := by
    have h := hreach_pos hNM
    rwa [hMu] at h
  let S : Set P := { w | Relation.ReflTransGen (approx P).Adj u w ∧
    Relation.ReflTransGen (approx P).Adj w u }
  have hSCC : IsCyclicSCC (approx P) S := (isCyclicSCC_iff (approx P) S).mpr ⟨u, huu, rfl⟩
  have hQmem : Subtype.val '' S ∈ procDG approx P :=
    (mem_procDG_iff approx P (Subtype.val '' S)).mpr ⟨S, hSCC, rfl⟩
  have htail_in_S : ∀ k : ℕ, v (N + k) ∈ S := by
    intro k
    have h1 : Relation.ReflTransGen (approx P).Adj u (v (N + k)) :=
      hreach (Nat.le_add_right N k)
    obtain ⟨M', hM'_gt, hM'_eq⟩ := hex_gt (N + k)
    have h2 : Relation.ReflTransGen (approx P).Adj (v (N + k)) u := by
      have h := hreach (Nat.le_of_lt hM'_gt)
      rwa [hM'_eq] at h
    exact ⟨h1, h2⟩
  have hcfQ := hsub (Subtype.val '' S) hQmem
  rw [chainFree_iff, hasInfiniteChain_iff] at hcfQ
  refine hcfQ ⟨fun k => ρ (N + k), fun k => γ (N + k), ?_, ?_, ?_⟩
  · intro k
    exact ⟨v (N + k), htail_in_S k, rfl⟩
  · intro k
    exact hresp (N + k)
  · intro k
    simpa only [Nat.add_assoc] using hsteps (N + k)

/-- If a sound DP processor reduces a DP problem `P` to `{∅}`, then `P` is chain-free. -/
theorem chainFree_of_proc_empty (R : LCTRS Sig Var) (Proc : DPProcessor Sig Var)
    (hsound : Proc.IsSound R) (P : Set (DP Sig Var)) (h : Proc P = {∅}) :
    ChainFree R P := by
  apply (DPProcessor.isSound_iff R Proc).mp hsound P
  intro Q hQ
  rw [h, Set.mem_singleton_iff] at hQ
  rw [hQ]
  exact chainFree_empty R

/-! ### Section 4: Acyclic Directed-Graph Projection Criterion -/

/-- Any acyclic binary relation on a finite type is terminating (`Cslib`'s `Relation.Terminating`).
-/
theorem terminating_of_finite_acyclic {V : Type*} [Finite V] {r : V → V → Prop}
    (hacyc : Relation.Acyclic r) : Relation.Terminating r := by
  rw [Relation.Terminating.iff_isEmpty_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hpath : ∀ {a b : ℕ}, a < b → Relation.TransGen r (f a) (f b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
    induction d with
    | zero => exact Relation.TransGen.single (hf a)
    | succ d ih =>
      have hprev := ih (by omega)
      have hidx : a.succ + d + 1 = a.succ + (d + 1) := by omega
      rw [← hidx]
      exact hprev.tail (hf (a.succ + d))
  obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hcyc := hpath hlt
    rw [hfeq] at hcyc
    exact hacyc.irrefl (f j) hcyc
  · have hcyc := hpath hgt
    rw [← hfeq] at hcyc
    exact hacyc.irrefl (f i) hcyc

/-- **Acyclic Graph Projection Principle** (Section 4, `main.tex:435`): If `G` is an acyclic
directed graph on a finite vertex type `V` (for instance `BitVec l`) and every consecutive step
of a `P`-chain projects via `π` to an edge in `G`, then `P` is chain-free. -/
theorem chainFree_of_acyclic_projection {V : Type*} [Finite V] (G : Digraph V)
    (hacyc : Relation.Acyclic G.Adj)
    (R : LCTRS Sig Var) (P : Set (DP Sig Var))
    (π : DP Sig Var → Subst Sig Var → V)
    (hproj : ∀ dp₁ ∈ P, ∀ dp₂ ∈ P, ∀ γ₁ γ₂ : Subst Sig Var,
      dp₁.Respects γ₁ → dp₂.Respects γ₂ →
      Relation.ReflTransGen (MarkedStep R) (dp₁.rhs.subst γ₁) (dp₂.lhs.subst γ₂) →
      G.Adj (π dp₁ γ₁) (π dp₂ γ₂)) :
    ChainFree R P := by
  rw [chainFree_iff, hasInfiniteChain_iff]
  rintro ⟨ρ, γ, hmem, hresp, hsteps⟩
  have hterm : Relation.Terminating G.Adj := terminating_of_finite_acyclic hacyc
  have hempty := (Relation.Terminating.iff_isEmpty_chain (r := G.Adj)).mp hterm
  refine hempty.false ⟨fun k => π (ρ k) (γ k), fun k => ?_⟩
  exact hproj (ρ k) (hmem k) (ρ (k + 1)) (hmem (k + 1)) (γ k) (γ (k + 1))
    (hresp k) (hresp (k + 1)) (hsteps k)

end MainDPTheorems

end Papers.arxiv_2307_14094

end
