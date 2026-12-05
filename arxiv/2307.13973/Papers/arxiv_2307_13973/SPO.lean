module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teppei Saito, Nao Hirokawa, "Generalizing
   Weighted Path Orders", arXiv:2307.13973, https://arxiv.org/abs/2307.13973. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2307_13973.Defs

import Cslib.Foundations.Relation.Termination
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Relation
import TauCeti.ModelTheory.Term.Substitution

/-!
# Semantic Path Orders and Monotonic Semantic Path Orders

This module develops the theory of term rewrite systems, lexicographic extensions on
bounded-length lists, semantic path orders (`SPO`), and monotonic semantic path orders (`MSPO`),
proving Theorem 7 (`thm:mspo` in `arXiv:2307.13973`): every monotonic semantic path order induced
from a reduction triple on a finite signature is a reduction order.

## Main results

- `terminating_iff_exists_reductionOrder`: a TRS is terminating iff it is contained in a reduction
  order (`main.tex:262-264`).
- `lexFin_iff_lexExt`: equivalence between index-based `LexFin` and list-based `LexExt`.
- `terminating_lexExt_bounded`: `LexExt` preserves termination on bounded-length lists.
- `SPO.trans`, `SPO.closedUnderSubst`, `SPO.terminating`, `SPO.terminating_of_boundedArity`.
- `mspo_isReductionOrder`: every monotonic semantic path order is a reduction order (`thm:mspo`).
-/

public section

namespace Papers.arxiv_2307_13973

open FirstOrder FirstOrder.Language

universe u v w

/-! ### TRS Termination Characterization -/

section TRS

variable {L : Language.{u, v}} {V : Type w}

/-- Single-step rewriting is closed under function contexts. -/
theorem RewriteStep.closedUnderContexts (R : L.Term V → L.Term V → Prop) :
    ClosedUnderContexts (RewriteStep R) :=
  fun f ss ts i hne hstep ↦ RewriteStep.context f ss ts i hne hstep

/-- Single-step rewriting is closed under substitutions. -/
theorem RewriteStep.closedUnderSubst (R : L.Term V → L.Term V → Prop) :
    ClosedUnderSubst (RewriteStep R) := by
  intro s t σ hst
  induction hst with
  | rule τ hrule =>
    rw [Term.subst_subst, Term.subst_subst]
    exact RewriteStep.rule (fun x ↦ (τ x).subst σ) hrule
  | context f ss ts i hne _ ih =>
    simp only [Term.subst]
    exact RewriteStep.context f (fun j ↦ (ss j).subst σ) (fun j ↦ (ts j).subst σ) i
      (fun j hj ↦ congrArg (fun u ↦ u.subst σ) (hne j hj)) ih

/-- Any context- and substitution-closed relation containing `R` contains `RewriteStep R`. -/
theorem RewriteStep.le_of_closed {R gt : L.Term V → L.Term V → Prop}
    (hctx : ClosedUnderContexts gt) (hsub : ClosedUnderSubst gt)
    (hR : ∀ s t, R s t → gt s t) :
    ∀ s t, RewriteStep R s t → gt s t := by
  intro s t hst
  induction hst with
  | rule σ hrule => exact hsub σ (hR _ _ hrule)
  | context f ss ts i hne _ ih => exact hctx f ss ts i hne ih

private theorem transGen_closedUnderContexts_aux {r : L.Term V → L.Term V → Prop}
    (hctx : ClosedUnderContexts r) {n : ℕ} (f : L.Functions n)
    (ss : Fin n → L.Term V) (i : Fin n) {a b : L.Term V} (hab : Relation.TransGen r a b) :
    Relation.TransGen r (Term.func f (Function.update ss i a))
      (Term.func f (Function.update ss i b)) := by
  induction hab with
  | single h =>
    refine Relation.TransGen.single (hctx f _ _ i ?_ ?_)
    · intro j hj
      simp [Function.update, hj]
    · simpa [Function.update] using h
  | tail _ hbc ih =>
    refine Relation.TransGen.tail ih (hctx f _ _ i ?_ ?_)
    · intro j hj
      simp [Function.update, hj]
    · simpa [Function.update] using hbc

/-- Transitive closure preserves closure under function contexts. -/
theorem transGen_closedUnderContexts {r : L.Term V → L.Term V → Prop}
    (hctx : ClosedUnderContexts r) :
    ClosedUnderContexts (Relation.TransGen r) := by
  intro n f ss ts i hne hstep
  have hss : ss = Function.update ss i (ss i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [Function.update]
    · simp [Function.update, hj]
  have hts : ts = Function.update ss i (ts i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [Function.update]
    · simp [Function.update, hj, hne j hj]
  rw [hss, hts]
  exact transGen_closedUnderContexts_aux hctx f ss i hstep

/-- Transitive closure preserves closure under substitutions. -/
theorem transGen_closedUnderSubst {r : L.Term V → L.Term V → Prop}
    (hsub : ClosedUnderSubst r) :
    ClosedUnderSubst (Relation.TransGen r) := by
  intro s t σ hst
  induction hst with
  | single h => exact Relation.TransGen.single (hsub σ h)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (hsub σ hbc)

/-- A term rewrite system `R` is terminating if and only if there exists a reduction order
containing `R` (`main.tex:262-264`). -/
theorem terminating_iff_exists_reductionOrder (R : L.Term V → L.Term V → Prop) :
    IsTerminatingTRS R ↔
      ∃ gt : L.Term V → L.Term V → Prop, IsReductionOrder gt ∧ ∀ s t, R s t → gt s t := by
  constructor
  · intro hterm
    refine ⟨Relation.TransGen (RewriteStep R), ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact { toIrrefl := hterm.to_acyclic, toIsTrans := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩ }
    · exact transGen_closedUnderContexts (RewriteStep.closedUnderContexts R)
    · exact transGen_closedUnderSubst (RewriteStep.closedUnderSubst R)
    · exact hterm.to_transGen
    · intro s t hst
      have hrule := RewriteStep.rule (R := R) Term.var hst
      rw [Term.subst_var, Term.subst_var] at hrule
      exact Relation.TransGen.single hrule
  · rintro ⟨gt, ⟨⟨_, hctx, hsub⟩, hwf⟩, hR⟩
    exact hwf.of_le (RewriteStep.le_of_closed hctx hsub hR)

end TRS

/-! ### Bounded Arity for Finite Signatures -/

private def finSum : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i ↦ f i.succ)

private theorem le_finSum : ∀ {n : ℕ} (f : Fin n → ℕ) (i : Fin n), f i ≤ finSum f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i =>
    Fin.cases (Nat.le_add_right _ _)
      (fun j ↦ Nat.le_trans (le_finSum (fun k ↦ f k.succ) j) (Nat.le_add_left _ _)) i

private def finMax : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => max (f 0) (finMax (fun i ↦ f i.succ))

private theorem le_finMax : ∀ {n : ℕ} (f : Fin n → ℕ) (i : Fin n), f i ≤ finMax f
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i =>
    Fin.cases (Nat.le_max_left _ _)
      (fun j ↦ Nat.le_trans (le_finMax (fun k ↦ f k.succ) j) (Nat.le_max_right _ _)) i

/-- Every finite signature has a uniform upper bound on the arities of its function symbols. -/
theorem exists_arity_bound (L : Language.{u, v}) [Finite (FuncSym L)] :
    ∃ M : ℕ, ∀ n : ℕ, Nonempty (L.Functions n) → n ≤ M := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (FuncSym L)
  refine ⟨finMax (fun i : Fin k ↦ (e.symm i).1), ?_⟩
  intro n ⟨f⟩
  have hle := le_finMax (fun i : Fin k ↦ (e.symm i).1) (e ⟨n, f⟩)
  simpa using hle

/-! ### Term Size -/

/-- Structural size of a first-order term, strictly larger than the size of every proper subterm. -/
def termSize {L : Language.{u, v}} {V : Type w} : L.Term V → ℕ
  | Term.var _ => 1
  | Term.func _ ts => 1 + finSum (fun i ↦ termSize (ts i))

theorem termSize_pos {L : Language.{u, v}} {V : Type w} (t : L.Term V) :
    1 ≤ termSize t := by
  cases t with
  | var _ => exact Nat.le_refl 1
  | func _ _ => exact Nat.le_add_right 1 _

theorem termSize_arg_lt {L : Language.{u, v}} {V : Type w} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n) :
    termSize (ts i) < termSize (Term.func f ts) := by
  simp only [termSize]
  have hle := le_finSum (fun j ↦ termSize (ts j)) i
  omega

/-! ### Lexicographic Extension Properties -/

section Lex

variable {α : Type u}

/-- `LexFin` coincides with the list-based lexicographic extension `LexExt` on `List.ofFn`. -/
theorem lexFin_iff_lexExt {r : α → α → Prop} :
    ∀ {m n : ℕ} (ss : Fin m → α) (ts : Fin n → α),
      LexFin r ss ts ↔ LexExt r (List.ofFn ss) (List.ofFn ts)
  | 0, n, ss, ts => by
    constructor
    · rintro (⟨k, hkm, _⟩ | ⟨hnm, _⟩)
      · exact False.elim (Nat.not_lt_zero k hkm)
      · exact False.elim (Nat.not_lt_zero n hnm)
    · intro h
      rw [List.ofFn_zero] at h
      exact False.elim (lexExt_nil_left _ h)
  | m + 1, 0, ss, ts => by
    constructor
    · intro _
      rw [List.ofFn_zero, List.ofFn_succ]
      exact lexExt_cons_nil _ _
    · intro _
      exact Or.inr ⟨Nat.zero_lt_succ m, fun j ↦ Fin.elim0 j⟩
  | m + 1, n + 1, ss, ts => by
    constructor
    · rintro (⟨k, hkm, hkn, heq, hrel⟩ | ⟨hnm, heq⟩)
      · cases k with
        | zero =>
          rw [List.ofFn_succ, List.ofFn_succ]
          exact lexExt_cons_rel _ _ hrel
        | succ k' =>
          have h0 : ss 0 = ts 0 := heq 0 (Nat.zero_lt_succ k')
          rw [List.ofFn_succ, List.ofFn_succ, h0]
          apply lexExt_cons_eq
          rw [← lexFin_iff_lexExt (fun i ↦ ss i.succ) (fun j ↦ ts j.succ)]
          refine Or.inl ⟨k', Nat.lt_of_succ_lt_succ hkm, Nat.lt_of_succ_lt_succ hkn, ?_, hrel⟩
          intro j hj
          exact heq (j + 1) (Nat.succ_lt_succ hj)
      · have h0 : ss 0 = ts 0 := heq 0
        rw [List.ofFn_succ, List.ofFn_succ, h0]
        apply lexExt_cons_eq
        rw [← lexFin_iff_lexExt (fun i ↦ ss i.succ) (fun j ↦ ts j.succ)]
        refine Or.inr ⟨Nat.lt_of_succ_lt_succ hnm, ?_⟩
        intro j
        exact heq j.succ
    · intro h
      rw [List.ofFn_succ, List.ofFn_succ, lexExt_cons_cons_iff] at h
      rcases h with hrel | ⟨h0, htail⟩
      · refine Or.inl ⟨0, Nat.zero_lt_succ m, Nat.zero_lt_succ n, ?_, hrel⟩
        intro j hj
        exact False.elim (Nat.not_lt_zero j hj)
      · have hrec := (lexFin_iff_lexExt (fun i ↦ ss i.succ) (fun j ↦ ts j.succ)).mpr htail
        rcases hrec with ⟨k', hkm', hkn', heq, hrel⟩ | ⟨hnm', heq⟩
        · refine Or.inl ⟨k' + 1, Nat.succ_lt_succ hkm', Nat.succ_lt_succ hkn', ?_, hrel⟩
          intro j hj
          cases j with
          | zero => exact h0
          | succ j' => exact heq j' (Nat.lt_of_succ_lt_succ hj)
        · refine Or.inr ⟨Nat.succ_lt_succ hnm', ?_⟩
          intro j
          refine Fin.cases h0 (fun j' ↦ heq j') j

/-- Monotonicity of `LexFin` in the underlying relation. -/
theorem lexFin_mono {r r' : α → α → Prop} {m n : ℕ} {ss : Fin m → α} {ts : Fin n → α}
    (himp : ∀ i j, r (ss i) (ts j) → r' (ss i) (ts j)) (h : LexFin r ss ts) :
    LexFin r' ss ts := by
  rcases h with ⟨k, hkm, hkn, heq, hrel⟩ | ⟨hnm, heq⟩
  · exact Or.inl ⟨k, hkm, hkn, heq, himp ⟨k, hkm⟩ ⟨k, hkn⟩ hrel⟩
  · exact Or.inr ⟨hnm, heq⟩

/-- Pointwise mapping preserves `LexFin`. -/
theorem lexFin_map {β : Type v} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β)
    {m n : ℕ} {ss : Fin m → α} {ts : Fin n → α}
    (hmap : ∀ i j, r (ss i) (ts j) → r' (f (ss i)) (f (ts j))) (h : LexFin r ss ts) :
    LexFin r' (fun i ↦ f (ss i)) (fun j ↦ f (ts j)) := by
  rcases h with ⟨k, hkm, hkn, heq, hrel⟩ | ⟨hnm, heq⟩
  · refine Or.inl ⟨k, hkm, hkn, ?_, hmap ⟨k, hkm⟩ ⟨k, hkn⟩ hrel⟩
    intro j hj
    exact congrArg f (heq j hj)
  · refine Or.inr ⟨hnm, ?_⟩
    intro j
    exact congrArg f (heq j)

/-- Local transitivity of `LexFin`. -/
theorem lexFin_trans {r : α → α → Prop} {m n l : ℕ}
    {ss : Fin m → α} {ts : Fin n → α} {us : Fin l → α}
    (htrans : ∀ i j p, r (ss i) (ts j) → r (ts j) (us p) → r (ss i) (us p))
    (hst : LexFin r ss ts) (htu : LexFin r ts us) :
    LexFin r ss us := by
  rcases hst with ⟨k₁, hk₁m, hk₁n, heq₁, hrel₁⟩ | ⟨hnm, heq₁⟩
  · rcases htu with ⟨k₂, hk₂n, hk₂l, heq₂, hrel₂⟩ | ⟨hln, heq₂⟩
    · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · refine Or.inl ⟨k₁, hk₁m, Nat.lt_trans hlt hk₂l, ?_, ?_⟩
        · intro j hj
          exact (heq₁ j hj).trans (heq₂ j (Nat.lt_trans hj hlt))
        · rw [← heq₂ k₁ hlt]
          exact hrel₁
      · refine Or.inl ⟨k₁, hk₁m, hk₂l, ?_, ?_⟩
        · intro j hj
          exact (heq₁ j hj).trans (heq₂ j hj)
        · exact htrans ⟨k₁, hk₁m⟩ ⟨k₁, hk₁n⟩ ⟨k₁, hk₂l⟩ hrel₁ hrel₂
      · refine Or.inl ⟨k₂, Nat.lt_trans hgt hk₁m, hk₂l, ?_, ?_⟩
        · intro j hj
          exact (heq₁ j (Nat.lt_trans hj hgt)).trans (heq₂ j hj)
        · rw [heq₁ k₂ hgt]
          exact hrel₂
    · by_cases hkl : k₁ < l
      · refine Or.inl ⟨k₁, hk₁m, hkl, ?_, ?_⟩
        · intro j hj
          exact (heq₁ j hj).trans (heq₂ ⟨j, Nat.lt_trans hj hkl⟩)
        · rw [← heq₂ ⟨k₁, hkl⟩]
          exact hrel₁
      · have hlm : l < m := Nat.lt_of_le_of_lt (Nat.le_of_not_lt hkl) hk₁m
        refine Or.inr ⟨hlm, ?_⟩
        intro j
        have hjlt : j.val < k₁ := Nat.lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hkl)
        exact (heq₁ j.val hjlt).trans (heq₂ j)
  · rcases htu with ⟨k₂, hk₂n, hk₂l, heq₂, hrel₂⟩ | ⟨hln, heq₂⟩
    · refine Or.inl ⟨k₂, Nat.lt_trans hk₂n hnm, hk₂l, ?_, ?_⟩
      · intro j hj
        exact (heq₁ ⟨j, Nat.lt_trans hj hk₂n⟩).trans (heq₂ j hj)
      · rw [heq₁ ⟨k₂, hk₂n⟩]
        exact hrel₂
    · refine Or.inr ⟨Nat.lt_trans hln hnm, ?_⟩
      intro j
      exact (heq₁ ⟨j.val, Nat.lt_trans j.isLt hln⟩).trans (heq₂ j)

/-- Replacing one coordinate by a strictly smaller element decreases a tuple in `LexFin`. -/
theorem lexFin_of_single_diff {r : α → α → Prop} {n : ℕ}
    {ss ts : Fin n → α} (i : Fin n) (hne : ∀ j, j ≠ i → ss j = ts j)
    (hrel : r (ss i) (ts i)) :
    LexFin r ss ts := by
  refine Or.inl ⟨i.val, i.isLt, i.isLt, ?_, hrel⟩
  intro j hj
  apply hne ⟨j, Nat.lt_trans hj i.isLt⟩
  intro hji
  exact Nat.ne_of_lt hj (congrArg Fin.val hji)

/-- `LexExt` preserves termination on lists of uniformly bounded length. -/
theorem terminating_lexExt_bounded {r : α → α → Prop} (hr : Relation.Terminating r) :
    ∀ M : ℕ, Relation.Terminating
      (fun xs ys : { l : List α // l.length ≤ M } ↦ LexExt r xs.val ys.val)
  | 0 => by
    refine WellFounded.intro fun ⟨l, hl⟩ ↦ Acc.intro _ fun ⟨l', _⟩ h ↦ ?_
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst hl0
    exact False.elim (lexExt_nil_left _ h)
  | M + 1 => by
    have ihM := terminating_lexExt_bounded hr M
    have hnil : Acc (fun ys xs : { l : List α // l.length ≤ M + 1 } ↦ LexExt r xs.val ys.val)
        ⟨[], Nat.zero_le _⟩ := by
      refine Acc.intro _ fun ⟨l', _⟩ h ↦ ?_
      exact False.elim (lexExt_nil_left _ h)
    refine WellFounded.intro fun ⟨l, hl⟩ ↦ ?_
    cases l with
    | nil => exact hnil
    | cons a as =>
      have has : as.length ≤ M := Nat.le_of_succ_le_succ hl
      refine hr.induction
        (C := fun a ↦ ∀ (as : List α) (has : as.length ≤ M),
          Acc (fun ys xs : { l : List α // l.length ≤ M + 1 } ↦ LexExt r xs.val ys.val)
            ⟨a :: as, Nat.succ_le_succ has⟩)
        a (fun a iha as has ↦ ?_) as has
      have hmain : ∀ p : { l : List α // l.length ≤ M },
          Acc (fun ys xs : { l : List α // l.length ≤ M + 1 } ↦ LexExt r xs.val ys.val)
            ⟨a :: p.val, Nat.succ_le_succ p.property⟩ := by
        intro p
        refine ihM.induction
          (C := fun p ↦
            Acc (fun ys xs : { l : List α // l.length ≤ M + 1 } ↦ LexExt r xs.val ys.val)
              ⟨a :: p.val, Nat.succ_le_succ p.property⟩)
          p fun ⟨bs, hbs⟩ ihbs ↦ Acc.intro _ fun ⟨l₂, hl₂⟩ hlex ↦ ?_
        cases l₂ with
        | nil => exact hnil
        | cons b cs =>
          have hcs : cs.length ≤ M := Nat.le_of_succ_le_succ hl₂
          rw [lexExt_cons_cons_iff] at hlex
          rcases hlex with hba | ⟨rfl, htail⟩
          · exact iha b hba cs hcs
          · exact ihbs ⟨cs, hcs⟩ htail
      exact hmain ⟨as, has⟩

end Lex

/-! ### Semantic Path Orders and Theorem `thm:mspo` -/

section SPOTheory

variable {L : Language.{u, v}} {V : Type w}

/-- No variable can strictly dominate any term under `SPO`. -/
theorem SPO.not_var (p : OrderPair (NonVarTerm L V)) (x : V) (t : L.Term V) :
    ¬ SPO p (Term.var x) t := by
  intro h
  cases h

/-- `SPO` has the subterm property: every term dominates all of its proper subterms. -/
theorem SPO.of_isProperSubterm (p : OrderPair (NonVarTerm L V)) {s t : L.Term V}
    (h : IsProperSubterm s t) : SPO p s t := by
  induction h with
  | arg f ss i => exact SPO.subterm_eq i
  | step f ss i _ ih => exact SPO.subterm_gt i ih

/-- Case-split helper for `SPO` combining the two subterm cases and two lexicographic cases. -/
theorem SPO.elim_cases {p : OrderPair (NonVarTerm L V)} {s t : L.Term V} (h : SPO p s t) :
    (∃ (m : ℕ) (f : L.Functions m) (ss : Fin m → L.Term V) (i : Fin m),
      s = Term.func f ss ∧ (ss i = t ∨ SPO p (ss i) t)) ∨
    (∃ (m n : ℕ) (f : L.Functions m) (ss : Fin m → L.Term V)
        (g : L.Functions n) (ts : Fin n → L.Term V),
      s = Term.func f ss ∧ t = Term.func g ts ∧
      (∀ j, SPO p (Term.func f ss) (ts j)) ∧
      (p.gt ⟨m, f, ss⟩ ⟨n, g, ts⟩ ∨
        (p.ge ⟨m, f, ss⟩ ⟨n, g, ts⟩ ∧ LexFin (SPO p) ss ts))) := by
  cases h with
  | @subterm_eq m f ss i => exact Or.inl ⟨m, f, ss, i, rfl, Or.inl rfl⟩
  | @subterm_gt m f ss _ i hi => exact Or.inl ⟨m, f, ss, i, rfl, Or.inr hi⟩
  | @gt m n f ss g ts hsub hgt =>
    exact Or.inr ⟨m, n, f, ss, g, ts, rfl, rfl, hsub, Or.inl hgt⟩
  | @ge_lex_lt m n f ss g ts k hkm hkn hsub hge heq hrel =>
    exact Or.inr ⟨m, n, f, ss, g, ts, rfl, rfl, hsub,
      Or.inr ⟨hge, Or.inl ⟨k, hkm, hkn, heq, hrel⟩⟩⟩
  | @ge_lex_prefix m n f ss g ts hnm hsub hge heq =>
    exact Or.inr ⟨m, n, f, ss, g, ts, rfl, rfl, hsub, Or.inr ⟨hge, Or.inr ⟨hnm, heq⟩⟩⟩

/-- `SPO` is transitive for every order pair `p`. -/
theorem SPO.trans (p : OrderPair (NonVarTerm L V)) {s t u : L.Term V}
    (hst : SPO p s t) (htu : SPO p t u) : SPO p s u := by
  suffices h : ∀ N : ℕ, ∀ s t u : L.Term V,
      termSize s + termSize t + termSize u ≤ N → SPO p s t → SPO p t u → SPO p s u from
    h (termSize s + termSize t + termSize u) s t u (Nat.le_refl _) hst htu
  intro N
  induction N with
  | zero =>
    intro s t u hN
    have hs := termSize_pos s
    omega
  | succ N ih =>
    intro s t u hN hst htu
    rcases hst.elim_cases with
      ⟨m, f, ss, i, rfl, hi⟩ | ⟨m, n, f, ss, g, ts, rfl, rfl, hsub₁, hcmp₁⟩
    · refine SPO.subterm i ?_
      rcases hi with rfl | his
      · exact Or.inr htu
      · have hlt : termSize (ss i) + termSize t + termSize u ≤ N := by
          have := termSize_arg_lt f ss i
          omega
        exact Or.inr (ih (ss i) t u hlt his htu)
    · rcases htu.elim_cases with
        ⟨n', g', ts', j, heqt, hj⟩ | ⟨n', l, g', ts', h, us, heqt, rfl, hsub₂, hcmp₂⟩
      · simp only [Term.func.injEq] at heqt
        rcases heqt with ⟨rfl, hg, hts⟩
        cases eq_of_heq hg
        cases eq_of_heq hts
        rcases hj with rfl | hju
        · exact hsub₁ j
        · have hlt : termSize (Term.func f ss) + termSize (ts j) + termSize u ≤ N := by
            have := termSize_arg_lt g ts j
            omega
          exact ih (Term.func f ss) (ts j) u hlt (hsub₁ j) hju
      · simp only [Term.func.injEq] at heqt
        rcases heqt with ⟨rfl, hg, hts⟩
        cases eq_of_heq hg
        cases eq_of_heq hts
        have hsub_su : ∀ p_idx, SPO p (Term.func f ss) (us p_idx) := by
          intro p_idx
          have hlt : termSize (Term.func f ss) + termSize (Term.func g ts) +
              termSize (us p_idx) ≤ N := by
            have := termSize_arg_lt h us p_idx
            omega
          exact ih _ _ _ hlt hst (hsub₂ p_idx)
        rcases hcmp₁ with hgt₁ | ⟨hge₁, hlex₁⟩
        · rcases hcmp₂ with hgt₂ | ⟨hge₂, _⟩
          · exact SPO.gt hsub_su (p.gt_trans hgt₁ hgt₂)
          · exact SPO.gt hsub_su (p.compat_right hgt₁ hge₂)
        · rcases hcmp₂ with hgt₂ | ⟨hge₂, hlex₂⟩
          · exact SPO.gt hsub_su (p.compat_left hge₁ hgt₂)
          · refine SPO.ge_lex hsub_su (p.ge_trans hge₁ hge₂) ?_
            refine lexFin_trans ?_ hlex₁ hlex₂
            intro i j p_idx hij hjp
            have hlt : termSize (ss i) + termSize (ts j) + termSize (us p_idx) ≤ N := by
              have h1 := termSize_arg_lt f ss i
              have h2 := termSize_arg_lt g ts j
              have h3 := termSize_arg_lt h us p_idx
              omega
            exact ih (ss i) (ts j) (us p_idx) hlt hij hjp

/-- `SPO` is closed under substitutions when the underlying order pair is stable. -/
theorem SPO.closedUnderSubst {p : OrderPair (NonVarTerm L V)} (hp : p.IsStable) :
    ClosedUnderSubst (SPO p) := by
  intro s t σ hst
  induction hst with
  | subterm_eq i => exact SPO.subterm_eq i
  | subterm_gt i _ ih => exact SPO.subterm_gt i ih
  | @gt m n f ss g ts _ hgt ih =>
    exact SPO.gt ih (hp.2 ⟨m, f, ss⟩ ⟨n, g, ts⟩ σ hgt)
  | @ge_lex_lt m n f ss g ts k hkm hkn _ hge heq _ ih_sub ih_k =>
    refine SPO.ge_lex_lt k hkm hkn ih_sub (hp.1 ⟨m, f, ss⟩ ⟨n, g, ts⟩ σ hge) ?_ ih_k
    intro j hj
    exact congrArg (fun u ↦ u.subst σ) (heq j hj)
  | @ge_lex_prefix m n f ss g ts hnm _ hge heq ih_sub =>
    refine SPO.ge_lex_prefix hnm ih_sub (hp.1 ⟨m, f, ss⟩ ⟨n, g, ts⟩ σ hge) ?_
    intro j
    exact congrArg (fun u ↦ u.subst σ) (heq j)

/-- `SPO` is terminating when `p.gt` is well-founded and function symbol arities are bounded. -/
theorem SPO.terminating_of_boundedArity {p : OrderPair (NonVarTerm L V)}
    (hwf : p.IsWellFounded) (M : ℕ) (hM : ∀ n : ℕ, Nonempty (L.Functions n) → n ≤ M) :
    Relation.Terminating (SPO p) := by
  let SNType := { x : L.Term V // Relation.SN (SPO p) x }
  let snRel : SNType → SNType → Prop := fun a b ↦ SPO p a.val b.val
  have hsn_wf : Relation.Terminating snRel := Relation.Terminating.subtype_sn (SPO p)
  have hlex_wf := terminating_lexExt_bounded hsn_wf M
  -- Main nested accessibility lemma: every non-variable term with SN arguments is SN.
  have hkey : ∀ s₀ : NonVarTerm L V, ∀ s : NonVarTerm L V, p.ge s₀ s →
      (∀ i, Relation.SN (SPO p) (s.args i)) → Relation.SN (SPO p) s.toTerm := by
    intro s₀
    refine hwf.induction
      (C := fun s₀ ↦ ∀ s : NonVarTerm L V, p.ge s₀ s →
        (∀ i, Relation.SN (SPO p) (s.args i)) → Relation.SN (SPO p) s.toTerm)
      s₀ fun s₀ ih_gt ↦ ?_
    have hinner : ∀ l : { l : List SNType // l.length ≤ M },
        ∀ s : NonVarTerm L V, p.ge s₀ s →
          (hargs : ∀ i, Relation.SN (SPO p) (s.args i)) →
          l.val = List.ofFn (fun i ↦ (⟨s.args i, hargs i⟩ : SNType)) →
          Relation.SN (SPO p) s.toTerm := by
      intro l
      refine hlex_wf.induction
        (C := fun l ↦ ∀ s : NonVarTerm L V, p.ge s₀ s →
          (hargs : ∀ i, Relation.SN (SPO p) (s.args i)) →
          l.val = List.ofFn (fun i ↦ (⟨s.args i, hargs i⟩ : SNType)) →
          Relation.SN (SPO p) s.toTerm)
        l fun l ih_lex s hs₀s hargs hl ↦ ?_
      refine Relation.SN.intro fun t hst ↦ ?_
      induction t with
      | var x =>
        rcases s with ⟨m, f, ss⟩
        rcases hst.elim_cases with ⟨m', f', ss', i, heq, hi⟩ | ⟨_, _, _, _, _, _, _, heq, _⟩
        · simp only [NonVarTerm.toTerm_mk, Term.func.injEq] at heq
          rcases heq with ⟨rfl, hf, hss⟩
          cases eq_of_heq hf
          cases eq_of_heq hss
          rcases hi with heqi | hgt
          · rw [← heqi]
            exact hargs i
          · exact (hargs i).of_rel hgt
        · cases heq
      | func g ts ih_t =>
        rcases s with ⟨m, f, ss⟩
        rcases hst.elim_cases with
          ⟨m', f', ss', i, heq, hi⟩ | ⟨m', n', f', ss', g', ts', heqs, heqt, hsub, hcmp⟩
        · simp only [NonVarTerm.toTerm_mk, Term.func.injEq] at heq
          rcases heq with ⟨rfl, hf, hss⟩
          cases eq_of_heq hf
          cases eq_of_heq hss
          rcases hi with heqi | hgt
          · rw [← heqi]
            exact hargs i
          · exact (hargs i).of_rel hgt
        · simp only [NonVarTerm.toTerm_mk, Term.func.injEq] at heqs heqt
          rcases heqs with ⟨rfl, hf, hss⟩
          cases eq_of_heq hf
          cases eq_of_heq hss
          rcases heqt with ⟨rfl, hg, hts⟩
          cases eq_of_heq hg
          cases eq_of_heq hts
          have hts_sn : ∀ j, Relation.SN (SPO p) (ts j) := fun j ↦ ih_t j (hsub j)
          rcases hcmp with hgt | ⟨hge, hlex⟩
          · exact ih_gt ⟨_, g, ts⟩ (p.compat_left hs₀s hgt) ⟨_, g, ts⟩
              (p.ge_refl ⟨_, g, ts⟩) hts_sn
          · let l' : { l : List SNType // l.length ≤ M } :=
              ⟨List.ofFn (fun j ↦ (⟨ts j, hts_sn j⟩ : SNType)), by
                simpa [List.length_ofFn] using hM _ ⟨g⟩⟩
            have hlex_sn : LexExt snRel l.val l'.val := by
              rw [hl]
              change LexExt snRel (List.ofFn (fun i ↦ (⟨ss i, hargs i⟩ : SNType)))
                (List.ofFn (fun j ↦ (⟨ts j, hts_sn j⟩ : SNType)))
              rw [← lexFin_iff_lexExt]
              rcases hlex with ⟨k, hkm, hkn, heq, hrel⟩ | ⟨hnm, heq⟩
              · refine Or.inl ⟨k, hkm, hkn, ?_, hrel⟩
                intro j hj
                exact Subtype.ext (heq j hj)
              · refine Or.inr ⟨hnm, ?_⟩
                intro j
                exact Subtype.ext (heq j)
            exact ih_lex l' hlex_sn ⟨_, g, ts⟩ (p.ge_trans hs₀s hge) hts_sn rfl
    intro s hs₀s hargs
    let l : { l : List SNType // l.length ≤ M } :=
      ⟨List.ofFn (fun i ↦ (⟨s.args i, hargs i⟩ : SNType)), by
        simpa [List.length_ofFn] using hM s.arity ⟨s.root⟩⟩
    exact hinner l s hs₀s hargs rfl
  -- Structural induction on all terms.
  refine Relation.Terminating.iff_forall_sn.mpr fun t ↦ ?_
  induction t with
  | var x =>
    exact Relation.SN.intro fun _ h ↦ False.elim (SPO.not_var p x _ h)
  | func f ts ih =>
    exact hkey ⟨_, f, ts⟩ ⟨_, f, ts⟩ (p.ge_refl ⟨_, f, ts⟩) ih

/-- `SPO` is terminating on any finite signature when `p.gt` is well-founded. -/
theorem SPO.terminating [Finite (FuncSym L)] {p : OrderPair (NonVarTerm L V)}
    (hwf : p.IsWellFounded) :
    Relation.Terminating (SPO p) := by
  obtain ⟨M, hM⟩ := exists_arity_bound L
  exact SPO.terminating_of_boundedArity hwf M hM

/-- `MSPO` is closed under function contexts when `le` is a rewrite preorder harmonious with `p`. -/
theorem MSPO.closedUnderContexts {le : L.Term V → L.Term V → Prop}
    {p : OrderPair (NonVarTerm L V)} (hctx : ClosedUnderContexts le)
    (hharm : HasHarmony le p) :
    ClosedUnderContexts (MSPO le p) := by
  intro n f ss ts i hne ⟨hle, hspo⟩
  refine ⟨hctx f ss ts i hne hle, ?_⟩
  refine SPO.ge_lex ?_ (hharm f ss ts i hne hle) (lexFin_of_single_diff i hne hspo)
  intro j
  by_cases hj : j = i
  · subst hj
    exact SPO.subterm_gt j hspo
  · rw [← hne j hj]
    exact SPO.subterm_eq j

/-- Every monotonic semantic path order induced from a reduction triple on a signature of
bounded arity is a reduction order. -/
theorem mspo_isReductionOrder_of_boundedArity {le : L.Term V → L.Term V → Prop}
    {p : OrderPair (NonVarTerm L V)} (htrip : IsReductionTriple le p)
    (M : ℕ) (hM : ∀ n : ℕ, Nonempty (L.Functions n) → n ≤ M) :
    IsReductionOrder (MSPO le p) := by
  rcases htrip with ⟨⟨hle_pre, hle_ctx, hle_sub⟩, hp_stab, hp_wf, hharm⟩
  have hspo_term : Relation.Terminating (SPO p) :=
    SPO.terminating_of_boundedArity hp_wf M hM
  have hmspo_term : Relation.Terminating (MSPO le p) :=
    hspo_term.of_le (fun _ _ h ↦ h.2)
  refine ⟨⟨?_, ?_, ?_⟩, hmspo_term⟩
  · exact
      { toIrrefl := ⟨fun x hx ↦ hmspo_term.irrefl.irrefl x hx⟩
        toIsTrans := ⟨fun _ _ _ h₁ h₂ ↦
          ⟨hle_pre.toIsTrans.trans _ _ _ h₁.1 h₂.1, SPO.trans p h₁.2 h₂.2⟩⟩ }
  · exact MSPO.closedUnderContexts hle_ctx hharm
  · intro s t σ ⟨hle, hspo⟩
    exact ⟨hle_sub σ hle, SPO.closedUnderSubst hp_stab σ hspo⟩

/-- **Theorem 7 (`thm:mspo` in `arXiv:2307.13973`)**: Every monotonic semantic path order induced
from a reduction triple on a finite signature is a reduction order. -/
theorem mspo_isReductionOrder [Finite (FuncSym L)] {le : L.Term V → L.Term V → Prop}
    {p : OrderPair (NonVarTerm L V)} (htrip : IsReductionTriple le p) :
    IsReductionOrder (MSPO le p) := by
  obtain ⟨M, hM⟩ := exists_arity_bound L
  exact mspo_isReductionOrder_of_boundedArity htrip M hM

end SPOTheory

end Papers.arxiv_2307_13973
