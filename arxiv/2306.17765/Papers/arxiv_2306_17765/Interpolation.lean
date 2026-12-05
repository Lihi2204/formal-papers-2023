module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Govind V K, Isabel Garcia-Contreras,
   Sharon Shoham, Arie Gurfinkel, "Speculative SAT Modulo SAT", arXiv:2306.17765,
   https://arxiv.org/abs/2306.17765. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Papers.arxiv_2306_17765.ModDRUP
public import Papers.arxiv_2306_17765.Trimming

/-!
# Interpolation from Modular DRUP Proofs

This module formalizes Craig interpolation from modular DRUP proofs in Section 4.2 (`sec:itp`,
Algorithm 3 `alg:smsitp`, Lemmas 2–3 `lm:itpinv`/`lm:itpindinv`, and Theorem 5,
`main.tex:762-853`) of *Speculative SAT Modulo SAT* (`arXiv:2306.17765`), outputting genuine
propositional formulas in `Cslib.Logic.PL.Proposition` from `Cslib.Logics.Propositional.Defs`.

## Main definitions

* `propEval`, `propVars`: Boolean semantics and variable occurrences for
  `Cslib.Logic.PL.Proposition`.
* `IsInterpolant`: Craig interpolant specification for `⟨Φ_s, Φ_m⟩` over interface variables `I`
  (`vars ⊆ I`, `Φ_s ⇒ θ`, and `θ ∧ Φ_m ⊨ ⊥`).
* `backwardClauses` (`L_B(π)`), `forwardClauses` (`L_F(π)`), `firstForwardCopyIdx` (`#(cls)`).
* `implicationListToProp`: converts implication lists `⋀_i (C_i ⇒ cls_i)` into
  `Cslib.Logic.PL.Proposition`.
* `interpolateModDRUPClauses`, `interpolateModDRUP`: computable Algorithm 3 (`alg:smsitp`)
  computing `sup` via `chkRup` and extracting an interpolant in a single forward pass.

## Main results

* `itp_copy_invariant` (Lemma 2 `lm:itpinv`, `main.tex:824-827`): every forward copied clause is
  entailed by `L_B(π^i) ∧ Φ_s`, and every backward copied clause is entailed by `L_F(π^j) ∧ Φ_m`.
* `itp_inductive_invariant` (Lemma 3 `lm:itpindinv`, `main.tex:832-836`):
  `∀ cls ∈ L_F(π), (Φ_m ∧ L_F(π^{#(cls)})) ⇒ L_B(π^{#(cls)})`.
* `modDRUP_interpolant_of_support`, `unoptimized_modDRUP_interpolant`, and
  `interpolateModDRUP_isInterpolant` (Theorem 5, `main.tex:841-844`): general support-based
  interpolation theorem, unoptimized interpolant theorem, and algorithmic correctness of
  Algorithm 3 (plus composition with Algorithm 2 trimming for proofs with deletions).
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section PropositionalSemantics

variable {V : Type*}

/-- Classical Boolean evaluation of a `Cslib.Logic.PL.Proposition`. -/
@[expose] def propEval (σ : V → Bool) : Proposition V → Bool
  | .atom x => σ x
  | .falsum => false
  | .and a b => propEval σ a && propEval σ b
  | .or a b => propEval σ a || propEval σ b
  | .imp a b => !propEval σ a || propEval σ b

/-- Variables occurring in a `Cslib.Logic.PL.Proposition`. -/
@[expose] def propVars : Proposition V → List V
  | .atom x => [x]
  | .falsum => []
  | .and a b => propVars a ++ propVars b
  | .or a b => propVars a ++ propVars b
  | .imp a b => propVars a ++ propVars b

/-- Convert a CNF literal to a `Cslib.Logic.PL.Proposition`. -/
@[expose] def literalToProp (l : Literal V) : Proposition V :=
  if l.2 then .atom l.1 else .imp (.atom l.1) .falsum

/-- Convert a CNF clause to a disjunction in `Cslib.Logic.PL.Proposition`. -/
@[expose] def clauseToProp : Clause V → Proposition V
  | [] => .falsum
  | l :: c => .or (literalToProp l) (clauseToProp c)

/-- Convert a CNF formula to a conjunction in `Cslib.Logic.PL.Proposition`. -/
@[expose] def cnfToProp : CNF V → Proposition V
  | [] => .imp .falsum .falsum
  | c :: φ => .and (clauseToProp c) (cnfToProp φ)

/-- Convert a list of clause-implications `⋀_i (C_i ⇒ cls_i)` (`main.tex:235, 842`) into a
`Cslib.Logic.PL.Proposition`. -/
@[expose] def implicationListToProp : List (CNF V × Clause V) → Proposition V
  | [] => .imp .falsum .falsum
  | (sup, c) :: rest => .and (.imp (cnfToProp sup) (clauseToProp c)) (implicationListToProp rest)

@[simp] theorem propEval_literalToProp (σ : V → Bool) (l : Literal V) :
    propEval σ (literalToProp l) = Literal.eval σ l := by
  rcases l with ⟨v, b⟩
  cases b <;> cases h : σ v <;> simp [literalToProp, propEval, Literal.eval, h]

@[simp] theorem propEval_clauseToProp (σ : V → Bool) (c : Clause V) :
    propEval σ (clauseToProp c) = c.eval σ := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp [clauseToProp, propEval, ih]

@[simp] theorem propEval_cnfToProp (σ : V → Bool) (φ : CNF V) :
    propEval σ (cnfToProp φ) = φ.eval σ := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp [cnfToProp, propEval, ih]

theorem propEval_implicationListToProp_eq_true (σ : V → Bool) (L : List (CNF V × Clause V)) :
    propEval σ (implicationListToProp L) = true ↔
      ∀ p ∈ L, p.1.eval σ = true → p.2.eval σ = true := by
  induction L with
  | nil => simp [implicationListToProp, propEval]
  | cons p rest ih =>
    rcases p with ⟨sup, c⟩
    simp only [implicationListToProp, propEval, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', propEval_cnfToProp, propEval_clauseToProp, ih, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨hhead, htail⟩
      refine ⟨fun hsup => ?_, htail⟩
      rcases hhead with hfalse | htrue
      · rw [hsup] at hfalse; cases hfalse
      · exact htrue
    · rintro ⟨hhead, htail⟩
      refine ⟨?_, htail⟩
      cases hsup : sup.eval σ with
      | false => exact Or.inl rfl
      | true => exact Or.inr (hhead hsup)

theorem mem_propVars_literalToProp {l : Literal V} {v : V} :
    v ∈ propVars (literalToProp l) ↔ v = l.1 := by
  rcases l with ⟨u, b⟩
  cases b <;> simp [literalToProp, propVars]

theorem mem_propVars_clauseToProp {c : Clause V} {v : V} :
    v ∈ propVars (clauseToProp c) ↔ ∃ l ∈ c, v = l.1 := by
  induction c with
  | nil => simp [clauseToProp, propVars]
  | cons l c ih =>
    simp [clauseToProp, propVars, mem_propVars_literalToProp, ih]

theorem mem_propVars_cnfToProp {φ : CNF V} {v : V} :
    v ∈ propVars (cnfToProp φ) ↔ v ∈ φ.vars := by
  induction φ with
  | nil => simp [cnfToProp, propVars, CNF.vars]
  | cons c φ ih =>
    simp only [cnfToProp, propVars, List.mem_append, mem_propVars_clauseToProp, ih, CNF.mem_vars,
      List.mem_cons]
    constructor
    · rintro (⟨l, hl, rfl⟩ | ⟨c', hc', b, hb⟩)
      · exact ⟨c, Or.inl rfl, l.2, hl⟩
      · exact ⟨c', Or.inr hc', b, hb⟩
    · rintro ⟨c', rfl | hc', b, hb⟩
      · exact Or.inl ⟨(v, b), hb, rfl⟩
      · exact Or.inr ⟨c', hc', b, hb⟩

theorem mem_propVars_implicationListToProp {L : List (CNF V × Clause V)} {v : V} :
    v ∈ propVars (implicationListToProp L) ↔
      ∃ p ∈ L, v ∈ p.1.vars ∨ ∃ l ∈ p.2, v = l.1 := by
  induction L with
  | nil => simp [implicationListToProp, propVars]
  | cons p rest ih =>
    rcases p with ⟨sup, c⟩
    simp only [implicationListToProp, propVars, List.mem_append, mem_propVars_cnfToProp,
      mem_propVars_clauseToProp, ih, List.mem_cons]
    constructor
    · rintro ((h1 | h2) | ⟨q, hq, hqv⟩)
      · exact ⟨(sup, c), Or.inl rfl, Or.inl h1⟩
      · exact ⟨(sup, c), Or.inl rfl, Or.inr h2⟩
      · exact ⟨q, Or.inr hq, hqv⟩
    · rintro ⟨q, rfl | hq, hqv⟩
      · exact Or.inl hqv
      · exact Or.inr ⟨q, hq, hqv⟩

/-- `θ` is a Craig interpolant for `⟨Φ_s, Φ_m⟩` over interface variables `I`
(`main.tex:769, 842-847`):
1. every variable occurring in `θ` satisfies `I`;
2. `Φ_s ⇒ θ` under every truth assignment;
3. `θ ∧ Φ_m` is unsatisfiable. -/
structure IsInterpolant (I : V → Prop) (Φs Φm : CNF V) (θ : Proposition V) : Prop where
  /-- Every variable in `θ` is an interface variable. -/
  vars_interface : ∀ v ∈ propVars θ, I v
  /-- `Φ_s` semantically entails `θ`. -/
  left_entails : ∀ σ : V → Bool, Φs.eval σ = true → propEval σ θ = true
  /-- `θ ∧ Φ_m` is unsatisfiable. -/
  right_unsat : ∀ σ : V → Bool, propEval σ θ = true → Φm.eval σ = true → False

end PropositionalSemantics

section CopyInvariants

variable {V : Type*}

/-- Backward clauses `L_B(π)`: clauses copied from `m` to `s` (`main.tex:823`). -/
@[expose] def backwardClauses (π : List (ModDRUPStep V)) : CNF V :=
  π.filterMap fun s =>
    match s with
    | .cp .m .s c => some c
    | _ => none

/-- Forward clauses `L_F(π)`: clauses copied from `s` to `m` (`main.tex:823`). -/
@[expose] def forwardClauses (π : List (ModDRUPStep V)) : CNF V :=
  π.filterMap fun s =>
    match s with
    | .cp .s .m c => some c
    | _ => none

theorem mem_backwardClauses_iff {π : List (ModDRUPStep V)} {c : Clause V} :
    c ∈ backwardClauses π ↔ ModDRUPStep.cp .m .s c ∈ π := by
  simp only [backwardClauses, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hEq⟩
    cases s with
    | cp src dst d =>
      cases src <;> cases dst <;> simp only [Option.some.injEq, reduceCtorEq] at hEq
      subst hEq; exact hs
    | asserted _ _ => cases hEq
    | rup _ _ => cases hEq
    | del _ _ => cases hEq
  · intro h
    exact ⟨.cp .m .s c, h, rfl⟩

theorem mem_forwardClauses_iff {π : List (ModDRUPStep V)} {c : Clause V} :
    c ∈ forwardClauses π ↔ ModDRUPStep.cp .s .m c ∈ π := by
  simp only [forwardClauses, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, hEq⟩
    cases s with
    | cp src dst d =>
      cases src <;> cases dst <;> simp only [Option.some.injEq, reduceCtorEq] at hEq
      subst hEq; exact hs
    | asserted _ _ => cases hEq
    | rup _ _ => cases hEq
    | del _ _ => cases hEq
  · intro h
    exact ⟨.cp .s .m c, h, rfl⟩

/-- First position `#(cls)` of the forward copy command `(cp(s), m, cls)` in `π`
(`main.tex:829-830`). -/
@[expose] def firstForwardCopyIdx [DecidableEq V] (π : List (ModDRUPStep V)) (c : Clause V) : ℕ :=
  π.idxOf (.cp .s .m c)

private theorem modActiveClauses_entailed_by_copy_prefix [DecidableEq V]
    {Φs Φm : CNF V} {π : List (ModDRUPStep V)} (hproof : IsModDRUPProofOf Φs Φm π) :
    ∀ k ≤ π.length,
      (∀ σ, (backwardClauses (π.take k)).eval σ = true → Φs.eval σ = true →
        (modActiveClauses (π.take k) .s).eval σ = true) ∧
      (∀ σ, (forwardClauses (π.take k)).eval σ = true → Φm.eval σ = true →
        (modActiveClauses (π.take k) .m).eval σ = true) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro hk
    have hlt : k < π.length := Nat.lt_of_succ_le hk
    obtain ⟨ihs, ihm⟩ := ih (Nat.le_of_lt hlt)
    have hback_mono : ∀ σ, (backwardClauses (π.take (k + 1))).eval σ = true →
        (backwardClauses (π.take k)).eval σ = true := by
      intro σ hσ
      rw [CNF.eval_eq_true_iff] at hσ ⊢
      intro d hd
      apply hσ d
      rw [mem_backwardClauses_iff] at hd ⊢
      rw [List.take_succ_eq_append_getElem hlt]
      exact List.mem_append_left _ hd
    have hfwd_mono : ∀ σ, (forwardClauses (π.take (k + 1))).eval σ = true →
        (forwardClauses (π.take k)).eval σ = true := by
      intro σ hσ
      rw [CNF.eval_eq_true_iff] at hσ ⊢
      intro d hd
      apply hσ d
      rw [mem_forwardClauses_iff] at hd ⊢
      rw [List.take_succ_eq_append_getElem hlt]
      exact List.mem_append_left _ hd
    constructor
    · intro σ hB hΦs
      have hprev := ihs σ (hback_mono σ hB) hΦs
      rw [List.take_succ_eq_append_getElem hlt, modActiveClauses_append_singleton]
      cases hstep : π[k] with
      | asserted idx c =>
        cases idx with
        | m => exact hprev
        | s =>
          simp only [modActiveStep_asserted, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          refine ⟨(CNF.eval_eq_true_iff σ _).1 hΦs c ?_, hprev⟩
          exact hproof.asserted_s c (mem_modAsserted_iff.2 (hstep ▸ List.getElem_mem hlt))
      | rup idx c =>
        cases idx with
        | m => exact hprev
        | s =>
          simp only [modActiveStep_rup, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          exact ⟨eval_of_isRUP (hproof.valid.rup_valid k hlt .s c hstep) hprev, hprev⟩
      | cp src dst c =>
        cases dst with
        | m => exact hprev
        | s =>
          simp only [modActiveStep_cp, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          cases src with
          | m =>
            refine ⟨(CNF.eval_eq_true_iff σ _).1 hB c ?_, hprev⟩
            rw [mem_backwardClauses_iff, List.take_succ_eq_append_getElem hlt, hstep]
            exact List.mem_append_right _ List.mem_cons_self
          | s =>
            exact ⟨eval_of_isRUP (hproof.valid.cp_valid k hlt .s .s c hstep) hprev, hprev⟩
      | del idx c =>
        cases idx with
        | m => exact hprev
        | s =>
          simp only [modActiveStep_del, ↓reduceIte]
          rw [CNF.eval_eq_true_iff]
          intro d hd
          exact (CNF.eval_eq_true_iff σ _).1 hprev d (List.mem_filter.1 hd).1
    · intro σ hF hΦm
      have hprev := ihm σ (hfwd_mono σ hF) hΦm
      rw [List.take_succ_eq_append_getElem hlt, modActiveClauses_append_singleton]
      cases hstep : π[k] with
      | asserted idx c =>
        cases idx with
        | s => exact hprev
        | m =>
          simp only [modActiveStep_asserted, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          refine ⟨(CNF.eval_eq_true_iff σ _).1 hΦm c ?_, hprev⟩
          exact hproof.asserted_m c (mem_modAsserted_iff.2 (hstep ▸ List.getElem_mem hlt))
      | rup idx c =>
        cases idx with
        | s => exact hprev
        | m =>
          simp only [modActiveStep_rup, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          exact ⟨eval_of_isRUP (hproof.valid.rup_valid k hlt .m c hstep) hprev, hprev⟩
      | cp src dst c =>
        cases dst with
        | s => exact hprev
        | m =>
          simp only [modActiveStep_cp, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          cases src with
          | s =>
            refine ⟨(CNF.eval_eq_true_iff σ _).1 hF c ?_, hprev⟩
            rw [mem_forwardClauses_iff, List.take_succ_eq_append_getElem hlt, hstep]
            exact List.mem_append_right _ List.mem_cons_self
          | m =>
            exact ⟨eval_of_isRUP (hproof.valid.cp_valid k hlt .m .m c hstep) hprev, hprev⟩
      | del idx c =>
        cases idx with
        | s => exact hprev
        | m =>
          simp only [modActiveStep_del, ↓reduceIte]
          rw [CNF.eval_eq_true_iff]
          intro d hd
          exact (CNF.eval_eq_true_iff σ _).1 hprev d (List.mem_filter.1 hd).1

/-- **Lemma 2** (`lm:itpinv`, `main.tex:824-827`):
1. For any forward copy step `c_i = (cp(s), m, cls)` in `π`, `(L_B(π^i) ∧ Φ_s) ⇒ cls`.
2. For any backward copy step `c_j = (cp(m), s, cls)` in `π`, `(L_F(π^j) ∧ Φ_m) ⇒ cls`. -/
theorem itp_copy_invariant [DecidableEq V] {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (hproof : IsModDRUPProofOf Φs Φm π) :
    (∀ (i : ℕ) (hi : i < π.length) (c : Clause V), π[i] = .cp .s .m c →
      ∀ σ, (backwardClauses (π.take i)).eval σ = true → Φs.eval σ = true → c.eval σ = true) ∧
    (∀ (j : ℕ) (hj : j < π.length) (c : Clause V), π[j] = .cp .m .s c →
      ∀ σ, (forwardClauses (π.take j)).eval σ = true → Φm.eval σ = true → c.eval σ = true) := by
  constructor
  · intro i hi c hstep σ hB hΦs
    have hact := (modActiveClauses_entailed_by_copy_prefix hproof i (Nat.le_of_lt hi)).1 σ hB hΦs
    exact eval_of_isRUP (hproof.valid.cp_valid i hi .s .m c hstep) hact
  · intro j hj c hstep σ hF hΦm
    have hact := (modActiveClauses_entailed_by_copy_prefix hproof j (Nat.le_of_lt hj)).2 σ hF hΦm
    exact eval_of_isRUP (hproof.valid.cp_valid j hj .m .s c hstep) hact

/-- Prefix generalization of Lemma 3 (`lm:itpindinv`): for any prefix length `k ≤ π.length`,
`(Φ_m ∧ L_F(π^k)) ⇒ L_B(π^k)`. -/
theorem itp_prefix_inductive_invariant [DecidableEq V] {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (hproof : IsModDRUPProofOf Φs Φm π) (k : ℕ) (hk : k ≤ π.length) :
    ∀ σ, Φm.eval σ = true → (forwardClauses (π.take k)).eval σ = true →
      (backwardClauses (π.take k)).eval σ = true := by
  intro σ hΦm hFk
  rw [CNF.eval_eq_true_iff]
  intro b hb
  rw [mem_backwardClauses_iff] at hb
  obtain ⟨j, hj_take, hstep_take⟩ := List.mem_iff_getElem.1 hb
  have hj_lt_k : j < k := by
    have : (π.take k).length = k := List.length_take_of_le hk
    omega
  have hj_lt : j < π.length := Nat.lt_of_lt_of_le hj_lt_k hk
  have hstep : π[j] = .cp .m .s b := by
    rwa [List.getElem_take] at hstep_take
  have hFj : (forwardClauses (π.take j)).eval σ = true := by
    rw [CNF.eval_eq_true_iff]
    intro f hf
    apply (CNF.eval_eq_true_iff σ _).1 hFk f
    rw [mem_forwardClauses_iff] at hf ⊢
    obtain ⟨t, ht_take, ht_eq⟩ := List.mem_iff_getElem.1 hf
    have ht_lt_j : t < j := by
      have : (π.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj_lt)
      omega
    have ht_lt_k : t < (π.take k).length := by
      rw [List.length_take_of_le hk]; omega
    refine List.mem_iff_getElem.2 ⟨t, ht_lt_k, ?_⟩
    rw [List.getElem_take] at ht_eq ⊢
    exact ht_eq
  exact (itp_copy_invariant hproof).2 j hj_lt b hstep σ hFj hΦm

/-- **Lemma 3** (`lm:itpindinv`, `main.tex:832-836`):
`∀ cls ∈ L_F(π), (Φ_m ∧ L_F(π^{#(cls)})) ⇒ L_B(π^{#(cls)})`. -/
theorem itp_inductive_invariant [DecidableEq V] {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (hproof : IsModDRUPProofOf Φs Φm π) :
    ∀ c ∈ forwardClauses π,
      ∀ σ, Φm.eval σ = true →
        (forwardClauses (π.take (firstForwardCopyIdx π c))).eval σ = true →
        (backwardClauses (π.take (firstForwardCopyIdx π c))).eval σ = true := by
  intro c hc
  have hle : firstForwardCopyIdx π c ≤ π.length := List.idxOf_le_length
  exact itp_prefix_inductive_invariant hproof (firstForwardCopyIdx π c) hle

end CopyInvariants

section GeneralInterpolation

variable {V : Type*} [DecidableEq V]

/-- **General Theorem 5** (`main.tex:839-844`): Any implication list `L` whose conjuncts `(S, c)`
satisfy (1) interface vocabulary, (2) `(S ∧ Φ_s) ⇒ c`, and (3) every forward copy step `π[i] =
(cp(s), m, c)` is covered by some `(S, c) ∈ L` with `S ⊆ L_B(π^i)`, compiles to a Craig
interpolant for `⟨Φ_s, Φ_m⟩` over `I`. -/
theorem modDRUP_interpolant_of_support {I : V → Prop} {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (hproof : IsModDRUPProofOf Φs Φm π) (L : List (CNF V × Clause V))
    (hvars : ∀ p ∈ L, (∀ v ∈ p.1.vars, I v) ∧ (∀ l ∈ p.2, I l.1))
    (hsound : ∀ p ∈ L, ∀ σ, p.1.eval σ = true → Φs.eval σ = true → p.2.eval σ = true)
    (hcover : ∀ (i : ℕ) (hi : i < π.length) (c : Clause V), π[i] = .cp .s .m c →
      ∃ S : CNF V, (S, c) ∈ L ∧ ∀ b ∈ S, b ∈ backwardClauses (π.take i)) :
    IsInterpolant I Φs Φm (implicationListToProp L) where
  vars_interface v hv := by
    obtain ⟨p, hpL, hpv⟩ := mem_propVars_implicationListToProp.1 hv
    rcases hpv with h1 | ⟨l, hl, rfl⟩
    · exact (hvars p hpL).1 v h1
    · exact (hvars p hpL).2 l hl
  left_entails σ hΦs := by
    rw [propEval_implicationListToProp_eq_true]
    intro p hpL hS
    exact hsound p hpL σ hS hΦs
  right_unsat σ hitp hΦm := by
    rw [propEval_implicationListToProp_eq_true] at hitp
    have hfwd : ∀ k ≤ π.length, (forwardClauses (π.take k)).eval σ = true := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hlt : k < π.length := Nat.lt_of_succ_le hk
        have hprev := ih (Nat.le_of_lt hlt)
        rw [List.take_succ_eq_append_getElem hlt]
        cases hstep : π[k] with
        | asserted _ _ => simpa [forwardClauses] using hprev
        | rup _ _ => simpa [forwardClauses] using hprev
        | del _ _ => simpa [forwardClauses] using hprev
        | cp src dst c =>
          cases src with
          | m => simpa [forwardClauses] using hprev
          | s =>
            cases dst with
            | s => simpa [forwardClauses] using hprev
            | m =>
              have hB : (backwardClauses (π.take k)).eval σ = true :=
                itp_prefix_inductive_invariant hproof k (Nat.le_of_lt hlt) σ hΦm hprev
              obtain ⟨S, hSL, hSsub⟩ := hcover k hlt c hstep
              have hS : S.eval σ = true := by
                rw [CNF.eval_eq_true_iff]
                exact fun b hb => (CNF.eval_eq_true_iff σ _).1 hB b (hSsub b hb)
              have hc : c.eval σ = true := hitp (S, c) hSL hS
              rw [CNF.eval_eq_true_iff]
              intro d hd
              rw [mem_forwardClauses_iff, List.mem_append, List.mem_singleton] at hd
              rcases hd with h1 | h2
              · exact (CNF.eval_eq_true_iff σ _).1 hprev d (mem_forwardClauses_iff.2 h1)
              · cases h2; exact hc
    have hpos : 0 < π.length := List.length_pos_iff.2 hproof.valid.nonempty
    have hlast_idx : π.length - 1 < π.length := Nat.sub_lt hpos Nat.zero_lt_one
    have hlast_eq : π[π.length - 1] = π.getLast hproof.valid.nonempty :=
      (List.getLast_eq_getElem hproof.valid.nonempty).symm
    rcases hproof.valid.last_empty with hrup | hcp
    · have hFprev := hfwd (π.length - 1) (Nat.le_of_lt hlast_idx)
      have hact :=
        (modActiveClauses_entailed_by_copy_prefix hproof _ (Nat.le_of_lt hlast_idx)).2 σ hFprev hΦm
      have hbot := eval_of_isRUP
        (hproof.valid.rup_valid _ hlast_idx .m [] (hlast_eq.trans hrup)) hact
      simp at hbot
    · have hFall := hfwd π.length (Nat.le_refl _)
      rw [List.take_length] at hFall
      have hmem : [] ∈ forwardClauses π :=
        mem_forwardClauses_iff.2 (hcp ▸ List.getLast_mem hproof.valid.nonempty)
      have hbot := (CNF.eval_eq_true_iff σ _).1 hFall [] hmem
      simp at hbot

/-- Unoptimized interpolant `{ L_B(π^i) ⇒ cls | c_i = (cp(s), m, cls) ∈ π }` (`main.tex:839`). -/
@[expose] def unoptimizedInterpolantClauses (π : List (ModDRUPStep V)) :
    List (CNF V × Clause V) :=
  (List.range π.length).filterMap fun i =>
    match π[i]? with
    | some (ModDRUPStep.cp .s .m c) => some (backwardClauses (π.take i), c)
    | _ => none

/-- **Theorem 5 (unoptimized form, `main.tex:839-844`)**: For any valid modular DRUP proof `π`
of `Φ_s ∧ Φ_m` whose copy steps are over interface variables `I`,
`⋀_{c_i = (cp(s), m, c)} (L_B(π^i) ⇒ c)` is a Craig interpolant for `⟨Φ_s, Φ_m⟩`. -/
theorem unoptimized_modDRUP_interpolant {I : V → Prop} {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (hproof : IsModDRUPProofOf Φs Φm π) (hI : CopyOverInterface I π) :
    IsInterpolant I Φs Φm (implicationListToProp (unoptimizedInterpolantClauses π)) := by
  refine modDRUP_interpolant_of_support hproof (unoptimizedInterpolantClauses π) ?_ ?_ ?_
  · intro p hp
    simp only [unoptimizedInterpolantClauses, List.mem_filterMap, List.mem_range] at hp
    obtain ⟨i, hi, hEq⟩ := hp
    rw [List.getElem?_eq_getElem hi] at hEq
    cases hstep : π[i] with
    | cp src dst c =>
      cases src <;> cases dst <;> simp only [hstep, Option.some.injEq, reduceCtorEq] at hEq
      subst hEq
      refine ⟨fun v hv => ?_, fun l hl => hI .s .m c (hstep ▸ List.getElem_mem hi) l hl⟩
      obtain ⟨b, hb, pol, hlb⟩ := CNF.mem_vars.1 hv
      rw [mem_backwardClauses_iff] at hb
      exact hI .m .s b (List.mem_of_mem_take hb) (v, pol) hlb
    | asserted _ _ => simp [hstep] at hEq
    | rup _ _ => simp [hstep] at hEq
    | del _ _ => simp [hstep] at hEq
  · intro p hp σ hS hΦs
    simp only [unoptimizedInterpolantClauses, List.mem_filterMap, List.mem_range] at hp
    obtain ⟨i, hi, hEq⟩ := hp
    rw [List.getElem?_eq_getElem hi] at hEq
    cases hstep : π[i] with
    | cp src dst c =>
      cases src <;> cases dst <;> simp only [hstep, Option.some.injEq, reduceCtorEq] at hEq
      subst hEq
      exact (itp_copy_invariant hproof).1 i hi c hstep σ hS hΦs
    | asserted _ _ => simp [hstep] at hEq
    | rup _ _ => simp [hstep] at hEq
    | del _ _ => simp [hstep] at hEq
  · intro i hi c hstep
    refine ⟨backwardClauses (π.take i), ?_, fun _ h => h⟩
    simp only [unoptimizedInterpolantClauses, List.mem_filterMap, List.mem_range]
    exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, hstep]⟩

end GeneralInterpolation

section Algorithm3

variable {V : Type*} [DecidableEq V]

/-- State of Algorithm 3 (`alg:smsitp`, `main.tex:764-792`):
`dbS` tracks active clauses of module `s`, `sup` maps clauses in `s` to their backward-clause
supports, and `itp` accumulates `(sup(cls), cls)` implications on forward copy steps. -/
structure ItpState (V : Type*) where
  /-- Current active clauses in module `s`. -/
  dbS : CNF V
  /-- Support map assigning each clause in `s` its set of backward clauses. -/
  sup : Clause V → CNF V
  /-- Accumulated implication conjuncts `(sup(cls), cls)`. -/
  itp : List (CNF V × Clause V)

/-- Single forward step of Algorithm 3 (`alg:smsitp`, `main.tex:774-790`). -/
@[expose] def itpStep (st : ItpState V) (step : ModDRUPStep V) : ItpState V :=
  match step with
  | .asserted .s cls =>
    { st with dbS := cls :: st.dbS, sup := fun d => if d = cls then [] else st.sup d }
  | .cp .m .s cls =>
    { st with dbS := cls :: st.dbS, sup := fun d => if d = cls then [cls] else st.sup d }
  | .rup .s cls =>
    let core := (chkRup st.dbS cls).getD []
    let newSup := core.flatMap st.sup
    { st with dbS := cls :: st.dbS, sup := fun d => if d = cls then newSup else st.sup d }
  | .cp .s .m cls =>
    { st with itp := st.itp ++ [(st.sup cls, cls)] }
  | .cp .s .s cls =>
    { st with dbS := cls :: st.dbS }
  | .asserted .m _ | .rup .m _ | .cp .m .m _ | .del _ _ =>
    st

/-- Execute Algorithm 3 (`alg:smsitp`) forward over a modular DRUP proof `π`, returning the list
of `(sup(cls), cls)` implication conjuncts (`main.tex:764-792`). -/
@[expose] def interpolateModDRUPClauses (π : List (ModDRUPStep V)) : List (CNF V × Clause V) :=
  (π.foldl itpStep { dbS := [], sup := fun _ => [], itp := [] }).itp

/-- Execute Algorithm 3 (`alg:smsitp`) forward over a modular DRUP proof `π`, returning the
extracted Craig interpolant as a `Cslib.Logic.PL.Proposition` (`main.tex:764-792, 841-844`). -/
@[expose] def interpolateModDRUP (π : List (ModDRUPStep V)) : Proposition V :=
  implicationListToProp (interpolateModDRUPClauses π)

private structure ItpRunInv (I : V → Prop) (Φs : CNF V) (π : List (ModDRUPStep V)) (k : ℕ)
    (st : ItpState V) : Prop where
  dbS_eq : st.dbS = modActiveClauses (π.take k) .s
  sup_back : ∀ d ∈ st.dbS, ∀ b ∈ st.sup d, b ∈ backwardClauses (π.take k)
  sup_sound : ∀ d ∈ st.dbS, ∀ σ, (st.sup d).eval σ = true → Φs.eval σ = true → d.eval σ = true
  itp_vars : ∀ p ∈ st.itp, (∀ v ∈ p.1.vars, I v) ∧ (∀ l ∈ p.2, I l.1)
  itp_sound : ∀ p ∈ st.itp, ∀ σ, p.1.eval σ = true → Φs.eval σ = true → p.2.eval σ = true
  itp_cover : ∀ (i : ℕ), i < k → ∀ (hlt : i < π.length) (c : Clause V),
    π[i] = .cp .s .m c → ∃ S : CNF V, (S, c) ∈ st.itp ∧ ∀ b ∈ S, b ∈ backwardClauses (π.take i)

private theorem itpStep_inv {I : V → Prop} {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (hproof : IsStrictModDRUPProofOf Φs Φm π) (hnoDel : ∀ s ∈ π, s.isDel = false)
    (hI : CopyOverInterface I π) {k : ℕ} (hk : k < π.length) {st : ItpState V}
    (hinv : ItpRunInv I Φs π k st) :
    ItpRunInv I Φs π (k + 1) (itpStep st π[k]) := by
  have hback_ext : ∀ b, b ∈ backwardClauses (π.take k) →
      b ∈ backwardClauses (π.take (k + 1)) := by
    intro b hb
    rw [mem_backwardClauses_iff] at hb ⊢
    rw [List.take_succ_eq_append_getElem hk]
    exact List.mem_append_left _ hb
  cases hstep : π[k] with
  | del idx c =>
    exfalso
    have hnd := hnoDel _ (hstep ▸ List.getElem_mem hk)
    simp only [ModDRUPStep.isDel_del, Bool.true_eq_false] at hnd
  | asserted idx c =>
    cases idx with
    | m =>
      refine
        { dbS_eq := by
            rw [List.take_succ_eq_append_getElem hk, modActiveClauses_append_singleton, hstep]
            exact hinv.dbS_eq
          sup_back := fun d hd b hb => hback_ext b (hinv.sup_back d hd b hb)
          sup_sound := hinv.sup_sound
          itp_vars := hinv.itp_vars
          itp_sound := hinv.itp_sound
          itp_cover := fun i hi hlt c' hci => by
            by_cases hik : i < k
            · exact hinv.itp_cover i hik hlt c' hci
            · have hEq : i = k := by omega
              subst hEq; rw [hstep] at hci; cases hci }
    | s =>
      refine
        { dbS_eq := by
            rw [List.take_succ_eq_append_getElem hk, modActiveClauses_append_singleton, hstep]
            simp only [itpStep, modActiveStep_asserted, ↓reduceIte, hinv.dbS_eq]
          sup_back := fun d hd b hb => by
            simp only [itpStep, List.mem_cons] at hd hb
            by_cases hdc : d = c
            · simp [hdc] at hb
            · simp only [hdc, ↓reduceIte] at hb
              rcases hd with rfl | hd'
              · exact absurd rfl hdc
              · exact hback_ext b (hinv.sup_back d hd' b hb)
          sup_sound := fun d hd σ hsup hΦs => by
            simp only [itpStep, List.mem_cons] at hd hsup
            by_cases hdc : d = c
            · subst hdc
              exact (CNF.eval_eq_true_iff σ _).1 hΦs d
                (hproof.asserted_s d (mem_modAsserted_iff.2 (hstep ▸ List.getElem_mem hk)))
            · simp only [hdc, ↓reduceIte] at hsup
              rcases hd with rfl | hd'
              · exact absurd rfl hdc
              · exact hinv.sup_sound d hd' σ hsup hΦs
          itp_vars := hinv.itp_vars
          itp_sound := hinv.itp_sound
          itp_cover := fun i hi hlt c' hci => by
            by_cases hik : i < k
            · exact hinv.itp_cover i hik hlt c' hci
            · have hEq : i = k := by omega
              subst hEq; rw [hstep] at hci; cases hci }
  | rup idx c =>
    cases idx with
    | m =>
      refine
        { dbS_eq := by
            rw [List.take_succ_eq_append_getElem hk, modActiveClauses_append_singleton, hstep]
            exact hinv.dbS_eq
          sup_back := fun d hd b hb => hback_ext b (hinv.sup_back d hd b hb)
          sup_sound := hinv.sup_sound
          itp_vars := hinv.itp_vars
          itp_sound := hinv.itp_sound
          itp_cover := fun i hi hlt c' hci => by
            by_cases hik : i < k
            · exact hinv.itp_cover i hik hlt c' hci
            · have hEq : i = k := by omega
              subst hEq; rw [hstep] at hci; cases hci }
    | s =>
      have hrup : IsRUP st.dbS c := by
        rw [hinv.dbS_eq]
        exact hproof.valid.rup_valid k hk .s c hstep
      obtain ⟨K, hKval, hKsub, hKrup⟩ := chkRup_complete hrup
      refine
        { dbS_eq := by
            rw [List.take_succ_eq_append_getElem hk, modActiveClauses_append_singleton, hstep]
            simp only [itpStep, modActiveStep_rup, ↓reduceIte, hinv.dbS_eq]
          sup_back := fun d hd b hb => by
            simp only [itpStep, hKval, Option.getD_some, List.mem_cons] at hd hb
            by_cases hdc : d = c
            · simp only [hdc, ↓reduceIte, List.mem_flatMap] at hb
              obtain ⟨kcl, hkcl, hbk⟩ := hb
              exact hback_ext b (hinv.sup_back kcl (hKsub kcl hkcl) b hbk)
            · simp only [hdc, ↓reduceIte] at hb
              rcases hd with rfl | hd'
              · exact absurd rfl hdc
              · exact hback_ext b (hinv.sup_back d hd' b hb)
          sup_sound := fun d hd σ hsup hΦs => by
            simp only [itpStep, hKval, Option.getD_some, List.mem_cons] at hd hsup
            by_cases hdc : d = c
            · subst hdc
              simp only [↓reduceIte, CNF.eval_flatMap_eq_true_iff] at hsup
              have hKσ : K.eval σ = true := by
                rw [CNF.eval_eq_true_iff]
                intro kcl hkcl
                exact hinv.sup_sound kcl (hKsub kcl hkcl) σ (hsup kcl hkcl) hΦs
              exact eval_of_isRUP hKrup hKσ
            · simp only [hdc, ↓reduceIte] at hsup
              rcases hd with rfl | hd'
              · exact absurd rfl hdc
              · exact hinv.sup_sound d hd' σ hsup hΦs
          itp_vars := hinv.itp_vars
          itp_sound := hinv.itp_sound
          itp_cover := fun i hi hlt c' hci => by
            by_cases hik : i < k
            · exact hinv.itp_cover i hik hlt c' hci
            · have hEq : i = k := by omega
              subst hEq; rw [hstep] at hci; cases hci }
  | cp src dst c =>
    cases src with
    | m =>
      cases dst with
      | m =>
        refine
          { dbS_eq := by
              rw [List.take_succ_eq_append_getElem hk, modActiveClauses_append_singleton, hstep]
              exact hinv.dbS_eq
            sup_back := fun d hd b hb => hback_ext b (hinv.sup_back d hd b hb)
            sup_sound := hinv.sup_sound
            itp_vars := hinv.itp_vars
            itp_sound := hinv.itp_sound
            itp_cover := fun i hi hlt c' hci => by
              by_cases hik : i < k
              · exact hinv.itp_cover i hik hlt c' hci
              · have hEq : i = k := by omega
                subst hEq; rw [hstep] at hci; cases hci }
      | s =>
        refine
          { dbS_eq := by
              rw [List.take_succ_eq_append_getElem hk, modActiveClauses_append_singleton, hstep]
              simp only [itpStep, modActiveStep_cp, ↓reduceIte, hinv.dbS_eq]
            sup_back := fun d hd b hb => by
              simp only [itpStep, List.mem_cons] at hd hb
              by_cases hdc : d = c
              · simp only [hdc, ↓reduceIte, List.mem_singleton] at hb
                subst hb
                rw [mem_backwardClauses_iff, List.take_succ_eq_append_getElem hk, hstep]
                exact List.mem_append_right _ List.mem_cons_self
              · simp only [hdc, ↓reduceIte] at hb
                rcases hd with rfl | hd'
                · exact absurd rfl hdc
                · exact hback_ext b (hinv.sup_back d hd' b hb)
            sup_sound := fun d hd σ hsup _ => by
              simp only [itpStep, List.mem_cons] at hd hsup
              by_cases hdc : d = c
              · subst hdc
                simp only [↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true] at hsup
                exact hsup
              · simp only [hdc, ↓reduceIte] at hsup
                rcases hd with rfl | hd'
                · exact absurd rfl hdc
                · exact hinv.sup_sound d hd' σ hsup ‹_›
            itp_vars := hinv.itp_vars
            itp_sound := hinv.itp_sound
            itp_cover := fun i hi hlt c' hci => by
              by_cases hik : i < k
              · exact hinv.itp_cover i hik hlt c' hci
              · have hEq : i = k := by omega
                subst hEq; rw [hstep] at hci; cases hci }
    | s =>
      have hc_mem : c ∈ st.dbS := by
        rw [hinv.dbS_eq]
        exact hproof.valid.cp_mem k hk .s dst c hstep
      cases dst with
      | s =>
        refine
          { dbS_eq := by
              rw [List.take_succ_eq_append_getElem hk, modActiveClauses_append_singleton, hstep]
              simp only [itpStep, modActiveStep_cp, ↓reduceIte, hinv.dbS_eq]
            sup_back := fun d hd b hb => by
              simp only [itpStep, List.mem_cons] at hd
              rcases hd with rfl | hd'
              · exact hback_ext b (hinv.sup_back d hc_mem b hb)
              · exact hback_ext b (hinv.sup_back d hd' b hb)
            sup_sound := fun d hd σ hsup hΦs => by
              simp only [itpStep, List.mem_cons] at hd
              rcases hd with rfl | hd'
              · exact hinv.sup_sound d hc_mem σ hsup hΦs
              · exact hinv.sup_sound d hd' σ hsup hΦs
            itp_vars := hinv.itp_vars
            itp_sound := hinv.itp_sound
            itp_cover := fun i hi hlt c' hci => by
              by_cases hik : i < k
              · exact hinv.itp_cover i hik hlt c' hci
              · have hEq : i = k := by omega
                subst hEq; rw [hstep] at hci; cases hci }
      | m =>
        refine
          { dbS_eq := by
              rw [List.take_succ_eq_append_getElem hk, modActiveClauses_append_singleton, hstep]
              exact hinv.dbS_eq
            sup_back := fun d hd b hb => hback_ext b (hinv.sup_back d hd b hb)
            sup_sound := hinv.sup_sound
            itp_vars := fun p hp => by
              simp only [itpStep, List.mem_append, List.mem_singleton] at hp
              rcases hp with hp' | rfl
              · exact hinv.itp_vars p hp'
              · refine ⟨fun v hv => ?_, fun l hl => hI .s .m c (hstep ▸ List.getElem_mem hk) l hl⟩
                obtain ⟨b, hb, pol, hlb⟩ := CNF.mem_vars.1 hv
                have hbB := hinv.sup_back c hc_mem b hb
                rw [mem_backwardClauses_iff] at hbB
                exact hI .m .s b (List.mem_of_mem_take hbB) (v, pol) hlb
            itp_sound := fun p hp σ hS hΦs => by
              simp only [itpStep, List.mem_append, List.mem_singleton] at hp
              rcases hp with hp' | rfl
              · exact hinv.itp_sound p hp' σ hS hΦs
              · exact hinv.sup_sound c hc_mem σ hS hΦs
            itp_cover := fun i hi hlt c' hci => by
              by_cases hik : i < k
              · obtain ⟨S, hSmem, hSsub⟩ := hinv.itp_cover i hik hlt c' hci
                exact ⟨S, by simp [itpStep, hSmem], hSsub⟩
              · have hEq : i = k := by omega
                subst hEq
                rw [hstep] at hci
                cases hci
                exact ⟨st.sup c, by simp [itpStep], hinv.sup_back c hc_mem⟩ }

private theorem foldl_itpStep_inv {I : V → Prop} {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (hproof : IsStrictModDRUPProofOf Φs Φm π) (hnoDel : ∀ s ∈ π, s.isDel = false)
    (hI : CopyOverInterface I π) :
    ∀ k ≤ π.length,
      ItpRunInv I Φs π k ((π.take k).foldl itpStep { dbS := [], sup := fun _ => [], itp := [] }) :=
  by
  intro k
  induction k with
  | zero =>
    intro _
    exact
      { dbS_eq := rfl
        sup_back := fun _ h => by simp at h
        sup_sound := fun _ h => by simp at h
        itp_vars := fun _ h => by simp at h
        itp_sound := fun _ h => by simp at h
        itp_cover := fun _ hi => by omega }
  | succ k ih =>
    intro hk
    have hlt : k < π.length := Nat.lt_of_succ_le hk
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact itpStep_inv hproof hnoDel hI hlt (ih (Nat.le_of_lt hlt))

/-- **Theorem 5 (Algorithm 3 correctness, `main.tex:764-792, 841-844`)**: Given a deletion-free
strict valid modular DRUP proof `π` for `Φ_s ∧ Φ_m` whose copy steps use only interface variables
`I`, Algorithm 3 (`interpolateModDRUP π`) computes a Craig interpolant for `⟨Φ_s, Φ_m⟩` over `I`.
-/
theorem interpolateModDRUP_isInterpolant {I : V → Prop} {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (hproof : IsStrictModDRUPProofOf Φs Φm π) (hnoDel : ∀ s ∈ π, s.isDel = false)
    (hI : CopyOverInterface I π) :
    IsInterpolant I Φs Φm (interpolateModDRUP π) := by
  have hfin := foldl_itpStep_inv hproof hnoDel hI π.length (Nat.le_refl _)
  rw [List.take_length] at hfin
  exact modDRUP_interpolant_of_support hproof.toModDRUP (interpolateModDRUPClauses π)
    hfin.itp_vars hfin.itp_sound (fun i hi c hstep => hfin.itp_cover i hi hi c hstep)

/-- End-to-end trim-and-interpolate theorem combining Algorithm 2 (Theorem 4) and Algorithm 3
(Theorem 5): any strict valid modular DRUP proof `π` (possibly containing deletions) yields a
Craig interpolant via `interpolateModDRUP (trimModDRUP π)`. -/
theorem trim_then_interpolate_isInterpolant {I : V → Prop} {Φs Φm : CNF V}
    {π : List (ModDRUPStep V)} (hproof : IsStrictModDRUPProofOf Φs Φm π)
    (hI : CopyOverInterface I π) :
    IsInterpolant I Φs Φm (interpolateModDRUP (trimModDRUP π)) :=
  interpolateModDRUP_isInterpolant (trimModDRUP_valid hproof) (trimModDRUP_noDel hproof.valid)
    (trimModDRUP_copyOverInterface hproof.valid hI)

end Algorithm3

end Papers.arxiv_2306_17765
