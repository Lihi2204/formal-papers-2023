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
public import Papers.arxiv_2307_13973.SPO

import Mathlib.Data.Fintype.Card
import Mathlib.Order.RelClasses

/-!
# Simulating Weighted Path Orders by Semantic Path Orders

This module formalizes Section 2 and Section 3 of Teppei Saito and Nao Hirokawa,
*Generalizing Weighted Path Orders* (`arXiv:2307.13973`), showing that weighted path orders
are simulated by monotonic semantic path orders via the order pair `(⊐∼, ⊐)` induced by an
ordered algebra and precedence.

## Main results

- `wpoOrderPair_isStable_and_wf`: the constructed pair `(⊐∼, ⊐)` is a stable order pair with
  well-founded strict component (`main.tex:386-390`).
- `wpo_isReductionTriple`: `(≥_A, ⊐∼, ⊐)` forms a reduction triple (`lem:quasi-reduction-triple`,
  `main.tex:392-396`).
- `wpo_eq_spo_eq_mspo`: `>_{wpo}`, `>_{spo}`, and `>_{mspo}` coincide whenever `A` is simple
  (`thm:WPO-MSPO`, `main.tex:419-424`).
- `wpo_isReductionOrder`: every WPO induced by a simple monotone well-founded algebra and
  precedence is a reduction order (`thm:wpo`, `main.tex:256-260`).
- `wpo_isSimplificationOrder`: every such WPO is a simplification order (`main.tex:301`).
-/

public section

namespace Papers.arxiv_2307_13973

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### Variable Occurrence and Algebra Term-Order Properties -/

section AlgebraProps

variable {L : Language.{u, v}} {M : Type w} {V : Type z}

/-- `HasVar x t` holds when variable `x` occurs in term `t`. -/
def HasVar (x : V) : L.Term V → Prop
  | Term.var y => x = y
  | Term.func _ ts => ∃ i, HasVar x (ts i)

theorem eval_congr_of_not_hasVar (A : OrderedAlgebra L M) {x : V} {t : L.Term V}
    (hx : ¬ HasVar x t) {α β : V → M} (hαβ : ∀ y, y ≠ x → α y = β y) :
    A.eval α t = A.eval β t := by
  induction t with
  | var y =>
    have hyx : y ≠ x := fun h ↦ hx h.symm
    exact hαβ y hyx
  | func f ts ih =>
    simp only [OrderedAlgebra.eval_func]
    congr 1
    funext i
    exact ih i (fun h ↦ hx ⟨i, h⟩)

theorem algGe_var_of_hasVar (A : OrderedAlgebra L M) (hsimp : A.IsSimple)
    {x : V} {t : L.Term V} (hx : HasVar x t) :
    A.algGe t (Term.var x) := by
  induction t with
  | var y =>
    have hxy : x = y := hx
    subst hxy
    exact A.algGe_refl (Term.var x)
  | func f ts ih =>
    rcases hx with ⟨i, hi⟩
    intro α
    exact A.ge_trans (hsimp f (fun j ↦ A.eval α (ts j)) i) (ih i hi α)

theorem isProperSubterm_var_of_hasVar {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term V}
    {x : V} (hx : HasVar x (Term.func f ts)) :
    IsProperSubterm (Term.func f ts) (Term.var x) := by
  have haux : ∀ u : L.Term V, HasVar x u → u = Term.var x ∨ IsProperSubterm u (Term.var x) := by
    intro u
    induction u with
    | var y =>
      intro hxy
      exact Or.inl (congrArg Term.var hxy.symm)
    | func g us ih =>
      rintro ⟨j, hj⟩
      rcases ih j hj with heq | hprop
      · rw [← heq]
        exact Or.inr (IsProperSubterm.arg g us j)
      · exact Or.inr (IsProperSubterm.step g us j hprop)
  rcases hx with ⟨i, hi⟩
  rcases haux (ts i) hi with heq | hprop
  · rw [← heq]
    exact IsProperSubterm.arg f ts i
  · exact IsProperSubterm.step f ts i hprop

/-- Under a simple algebra with nonempty carrier, no variable strictly dominates any term. -/
theorem not_algGt_var_left (A : OrderedAlgebra L M) [Nonempty M] (hsimp : A.IsSimple)
    (x : V) (t : L.Term V) :
    ¬ A.algGt (Term.var x) t := by
  classical
  intro hgt
  obtain ⟨m⟩ := ‹Nonempty M›
  by_cases hx : HasVar x t
  · have hge := algGe_var_of_hasVar A hsimp hx (fun _ ↦ m)
    exact A.gt_irrefl _ (A.gt_of_gt_of_ge (hgt (fun _ ↦ m)) hge)
  · let α₀ : V → M := fun _ ↦ m
    let α : V → M := Function.update α₀ x (A.eval α₀ t)
    have heq : A.eval α t = A.eval α₀ t :=
      eval_congr_of_not_hasVar A hx (fun y hy ↦ by simp [α, hy])
    have hlt := hgt α
    simp only [OrderedAlgebra.eval_var, heq, α, Function.update_self] at hlt
    exact A.gt_irrefl _ hlt

/-- If `s >_A y` over a nonempty carrier, then `y` must occur in `s`. -/
theorem hasVar_of_algGt_var_right (A : OrderedAlgebra L M) [Nonempty M]
    {s : L.Term V} {y : V} (hgt : A.algGt s (Term.var y)) :
    HasVar y s := by
  classical
  by_contra hy
  obtain ⟨m⟩ := ‹Nonempty M›
  let α₀ : V → M := fun _ ↦ m
  let α : V → M := Function.update α₀ y (A.eval α₀ s)
  have heq : A.eval α s = A.eval α₀ s :=
    eval_congr_of_not_hasVar A hy (fun z hz ↦ by simp [α, hz])
  have hlt := hgt α
  simp only [OrderedAlgebra.eval_var, heq, α, Function.update_self] at hlt
  exact A.gt_irrefl _ hlt

/-- `≥_A` is closed under substitutions. -/
theorem OrderedAlgebra.algGe_closedUnderSubst (A : OrderedAlgebra L M) :
    ClosedUnderSubst (A.algGe (V := V)) := by
  intro s t σ hst α
  rw [A.eval_subst, A.eval_subst]
  exact hst (fun x ↦ A.eval α (σ x))

/-- `>_A` is closed under substitutions. -/
theorem OrderedAlgebra.algGt_closedUnderSubst (A : OrderedAlgebra L M) :
    ClosedUnderSubst (A.algGt (V := V)) := by
  intro s t σ hst α
  rw [A.eval_subst, A.eval_subst]
  exact hst (fun x ↦ A.eval α (σ x))

/-- `≥_A` is closed under contexts when `A` is weakly monotone. -/
theorem OrderedAlgebra.algGe_closedUnderContexts (A : OrderedAlgebra L M)
    (hmono : A.IsWeaklyMonotone) :
    ClosedUnderContexts (A.algGe (V := V)) := by
  intro n f ss ts i hne hst α
  simp only [OrderedAlgebra.eval_func]
  rcases hst α with hgt | heq
  · exact hmono f (fun j ↦ A.eval α (ss j)) (fun j ↦ A.eval α (ts j)) i
      (fun j hj ↦ congrArg (A.eval α) (hne j hj)) hgt
  · refine Or.inr (congrArg (A.funInterp f) ?_)
    funext j
    by_cases hj : j = i
    · subst hj
      exact heq
    · exact congrArg (A.eval α) (hne j hj)

/-- `≥_A` is a rewrite preorder whenever `A` is weakly monotone. -/
theorem OrderedAlgebra.algGe_isRewritePreorder (A : OrderedAlgebra L M)
    (hmono : A.IsWeaklyMonotone) :
    IsRewritePreorder (A.algGe (V := V)) :=
  ⟨{ toRefl := ⟨A.algGe_refl⟩, toIsTrans := ⟨fun _ _ _ ↦ A.algGe_trans⟩ },
    A.algGe_closedUnderContexts hmono, A.algGe_closedUnderSubst⟩

/-- Strict part of any precedence on a finite signature is terminating. -/
theorem Precedence.terminating_gt [Finite (FuncSym L)] (prec : Precedence L) :
    Relation.Terminating prec.gt := by
  let r : FuncSym L → FuncSym L → Prop := fun a b ↦ prec.gt b a
  have htrans : IsTrans (FuncSym L) r := ⟨fun _ _ _ hab hbc ↦ prec.gt_trans hbc hab⟩
  have hirr : Std.Irrefl r := ⟨fun a ha ↦ prec.gt_irrefl a ha⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

end AlgebraProps

/-! ### Lemmas 8–9 and Theorem `thm:WPO-MSPO` -/

section WPOSimulation

variable {L : Language.{u, v}} {M : Type w} {V : Type z}

/-- The order pair `(⊐∼, ⊐)` constructed from `A` and `prec` is stable. -/
theorem wpoOrderPair_isStable (A : OrderedAlgebra L M) [Nonempty M] (prec : Precedence L) :
    (wpoOrderPair A prec (V := V)).IsStable := by
  constructor
  · intro s t σ hst
    rw [wpoOrderPair_ge, wpoPairGe_iff] at hst ⊢
    rcases hst with hgt | ⟨hge, hprec⟩
    · exact Or.inl (A.algGt_closedUnderSubst σ hgt)
    · exact Or.inr ⟨A.algGe_closedUnderSubst σ hge, hprec⟩
  · intro s t σ hst
    rw [wpoOrderPair_gt, wpoPairGt_iff] at hst ⊢
    rcases hst with hgt | ⟨hge, hprec⟩
    · exact Or.inl (A.algGt_closedUnderSubst σ hgt)
    · exact Or.inr ⟨A.algGe_closedUnderSubst σ hge, hprec⟩

/-- Well-foundedness of `⊐` when both `A` and `prec.gt` are well-founded. -/
theorem wpoOrderPair_isWellFounded_of_prec_wf (A : OrderedAlgebra L M) [Nonempty M]
    (hA : A.IsWellFounded) (prec : Precedence L) (hprec : Relation.Terminating prec.gt) :
    (wpoOrderPair A prec (V := V)).IsWellFounded := by
  obtain ⟨m⟩ := ‹Nonempty M›
  let α₀ : V → M := fun _ ↦ m
  let φ : NonVarTerm L V → M × FuncSym L := fun s ↦ (A.eval α₀ s.toTerm, s.rootSym)
  have hwf_lex : WellFounded
      (Prod.Lex (fun a b : M ↦ A.gt b a) (fun f g : FuncSym L ↦ prec.gt g f)) :=
    WellFounded.prod_lex hA hprec
  refine Subrelation.wf (r := InvImage (Prod.Lex (fun a b ↦ A.gt b a) (fun f g ↦ prec.gt g f)) φ)
    ?_ (InvImage.wf φ hwf_lex)
  intro t s hst
  rw [wpoOrderPair_gt, wpoPairGt_iff] at hst
  rcases hst with hgt | ⟨hge, hp⟩
  · exact Prod.Lex.left _ _ (hgt α₀)
  · rcases hge α₀ with hgt | heq
    · exact Prod.Lex.left _ _ hgt
    · change Prod.Lex _ _ (A.eval α₀ t.toTerm, t.rootSym) (A.eval α₀ s.toTerm, s.rootSym)
      rw [heq]
      exact Prod.Lex.right _ hp

/-- **Lemma 8 (`main.tex:386-390`)**: The pair `(⊐∼, ⊐)` is a stable order pair with
`⊐` well-founded. -/
theorem wpoOrderPair_isStable_and_wf [Finite (FuncSym L)] (A : OrderedAlgebra L M) [Nonempty M]
    (hA : A.IsWellFounded) (prec : Precedence L) :
    (wpoOrderPair A prec (V := V)).IsStable ∧ (wpoOrderPair A prec (V := V)).IsWellFounded :=
  ⟨wpoOrderPair_isStable A prec,
    wpoOrderPair_isWellFounded_of_prec_wf A hA prec prec.terminating_gt⟩

/-- Harmony between `≥_A` and `⊐∼` for a weakly monotone algebra `A`. -/
theorem wpo_hasHarmony (A : OrderedAlgebra L M) [Nonempty M] (hmono : A.IsWeaklyMonotone)
    (prec : Precedence L) :
    HasHarmony (A.algGe (V := V)) (wpoOrderPair A prec) := by
  intro n f ss ts i hne hge
  rw [wpoOrderPair_ge, wpoPairGe_iff]
  exact Or.inr ⟨A.algGe_closedUnderContexts hmono f ss ts i hne hge, prec.ge_refl ⟨n, f⟩⟩

/-- **Lemma 9 (`lem:quasi-reduction-triple`, `main.tex:392-396`)**: The triple
`(≥_A, ⊐∼, ⊐)` forms a (quasi-)reduction triple. -/
theorem wpo_isReductionTriple [Finite (FuncSym L)] (A : OrderedAlgebra L M) [Nonempty M]
    (hmono : A.IsWeaklyMonotone) (hA : A.IsWellFounded) (prec : Precedence L) :
    IsReductionTriple (A.algGe (V := V)) (wpoOrderPair A prec) :=
  ⟨A.algGe_isRewritePreorder hmono, wpoOrderPair_isStable A prec,
    wpoOrderPair_isWellFounded_of_prec_wf A hA prec prec.terminating_gt,
    wpo_hasHarmony A hmono prec⟩

/-- Every `WPO` step implies `≥_A`. -/
theorem WPO.algGe_of_wpo {A : OrderedAlgebra L M} {prec : Precedence L} {s t : L.Term V}
    (h : WPO A prec s t) : A.algGe s t := by
  cases h with
  | alg hgt => exact A.algGe_of_algGt hgt
  | subterm_eq _ hge => exact hge
  | subterm_gt _ hge _ => exact hge
  | prec_gt hge _ _ => exact hge
  | prec_ge_lex_lt _ _ _ hge _ _ _ _ => exact hge
  | prec_ge_lex_prefix _ hge _ _ _ => exact hge

/-- Under a simple algebra, every `SPO` step for `wpoOrderPair` implies `≥_A`. -/
theorem SPO.algGe_of_wpoOrderPair {A : OrderedAlgebra L M} [Nonempty M] (hsimp : A.IsSimple)
    {prec : Precedence L} {s t : L.Term V} (h : SPO (wpoOrderPair A prec) s t) :
    A.algGe s t := by
  induction h with
  | @subterm_eq m f ss i =>
    exact fun α ↦ hsimp f (fun j ↦ A.eval α (ss j)) i
  | @subterm_gt m f ss _ i _ ih =>
    exact A.algGe_trans (fun α ↦ hsimp f (fun j ↦ A.eval α (ss j)) i) ih
  | gt _ hgt =>
    rw [wpoOrderPair_gt, wpoPairGt_iff] at hgt
    rcases hgt with hgt | ⟨hge, _⟩
    · exact A.algGe_of_algGt hgt
    · exact hge
  | ge_lex_lt _ _ _ _ hge _ _ =>
    rw [wpoOrderPair_ge, wpoPairGe_iff] at hge
    rcases hge with hgt | ⟨hge, _⟩
    · exact A.algGe_of_algGt hgt
    · exact hge
  | ge_lex_prefix _ _ hge _ =>
    rw [wpoOrderPair_ge, wpoPairGe_iff] at hge
    rcases hge with hgt | ⟨hge, _⟩
    · exact A.algGe_of_algGt hgt
    · exact hge

/-- Under a simple algebra with nonempty carrier, `s >_A t` implies `s >_{spo} t`. -/
theorem spo_of_algGt {A : OrderedAlgebra L M} [Nonempty M] (hsimp : A.IsSimple)
    (prec : Precedence L) {s t : L.Term V} (hgt : A.algGt s t) :
    SPO (wpoOrderPair A prec) s t := by
  cases s with
  | var x => exact False.elim (not_algGt_var_left A hsimp x t hgt)
  | func f ss =>
    induction t with
    | var y =>
      have hy : HasVar y (Term.func f ss) := hasVar_of_algGt_var_right A hgt
      exact SPO.of_isProperSubterm (wpoOrderPair A prec) (isProperSubterm_var_of_hasVar hy)
    | func g ts ih =>
      refine SPO.gt (fun j ↦ ?_) ?_
      · have harg : A.algGe (Term.func g ts) (ts j) :=
          fun α ↦ hsimp g (fun k ↦ A.eval α (ts k)) j
        exact ih j (A.algGt_of_algGt_of_algGe hgt harg)
      · rw [wpoOrderPair_gt, wpoPairGt_iff]
        exact Or.inl hgt

/-- Pointwise equivalence `>_{wpo} ↔ >_{spo}` for a simple algebra with nonempty carrier. -/
theorem wpo_iff_spo (A : OrderedAlgebra L M) [Nonempty M] (hsimp : A.IsSimple)
    (prec : Precedence L) (s t : L.Term V) :
    WPO A prec s t ↔ SPO (wpoOrderPair A prec) s t := by
  constructor
  · intro hwpo
    induction hwpo with
    | alg hgt => exact spo_of_algGt hsimp prec hgt
    | subterm_eq i _ => exact SPO.subterm_eq i
    | subterm_gt i _ _ ih => exact SPO.subterm_gt i ih
    | prec_gt hge _ hpgt ih =>
      refine SPO.gt ih ?_
      rw [wpoOrderPair_gt, wpoPairGt_iff]
      exact Or.inr ⟨hge, hpgt⟩
    | prec_ge_lex_lt k hkm hkn hge _ hpge heq _ ih_sub ih_k =>
      refine SPO.ge_lex_lt k hkm hkn ih_sub ?_ heq ih_k
      rw [wpoOrderPair_ge, wpoPairGe_iff]
      exact Or.inr ⟨hge, hpge⟩
    | prec_ge_lex_prefix hnm hge _ hpge heq ih_sub =>
      refine SPO.ge_lex_prefix hnm ih_sub ?_ heq
      rw [wpoOrderPair_ge, wpoPairGe_iff]
      exact Or.inr ⟨hge, hpge⟩
  · intro hspo
    induction hspo with
    | @subterm_eq m f ss i =>
      exact WPO.subterm_eq i (fun α ↦ hsimp f (fun j ↦ A.eval α (ss j)) i)
    | @subterm_gt m f ss _ i hsub ih =>
      have hge := SPO.algGe_of_wpoOrderPair hsimp (SPO.subterm_gt (f := f) i hsub)
      exact WPO.subterm_gt i hge ih
    | gt _ hgt ih =>
      rw [wpoOrderPair_gt, wpoPairGt_iff] at hgt
      rcases hgt with halg | ⟨hge, hpgt⟩
      · exact WPO.alg halg
      · exact WPO.prec_gt hge ih hpgt
    | ge_lex_lt k hkm hkn _ hge heq _ ih_sub ih_k =>
      rw [wpoOrderPair_ge, wpoPairGe_iff] at hge
      rcases hge with halg | ⟨hge, hpge⟩
      · exact WPO.alg halg
      · exact WPO.prec_ge_lex_lt k hkm hkn hge ih_sub hpge heq ih_k
    | ge_lex_prefix hnm _ hge heq ih_sub =>
      rw [wpoOrderPair_ge, wpoPairGe_iff] at hge
      rcases hge with halg | ⟨hge, hpge⟩
      · exact WPO.alg halg
      · exact WPO.prec_ge_lex_prefix hnm hge ih_sub hpge heq

/-- Pointwise equivalence `>_{spo} ↔ >_{mspo}` for a simple algebra with nonempty carrier. -/
theorem spo_iff_mspo (A : OrderedAlgebra L M) [Nonempty M] (hsimp : A.IsSimple)
    (prec : Precedence L) (s t : L.Term V) :
    SPO (wpoOrderPair A prec) s t ↔ MSPO A.algGe (wpoOrderPair A prec) s t :=
  ⟨fun h ↦ ⟨SPO.algGe_of_wpoOrderPair hsimp h, h⟩, fun h ↦ h.2⟩

/-- **Theorem 11 (`thm:WPO-MSPO`, `main.tex:419-424`)**: The three orders
`>_{wpo}`, `>_{spo}`, and `>_{mspo}` coincide, provided that `A` is simple. -/
theorem wpo_eq_spo_eq_mspo (A : OrderedAlgebra L M) [Nonempty M] (hsimp : A.IsSimple)
    (prec : Precedence L) :
    WPO (V := V) A prec = SPO (wpoOrderPair A prec) ∧
    SPO (V := V) (wpoOrderPair A prec) = MSPO A.algGe (wpoOrderPair A prec) := by
  constructor
  · funext s t
    exact propext (wpo_iff_spo A hsimp prec s t)
  · funext s t
    exact propext (spo_iff_mspo A hsimp prec s t)

/-- **Theorem 2 (`thm:wpo`, `main.tex:256-260`)**: For every simple monotone well-founded
algebra and precedence on a finite signature, the induced relation `>_{wpo}` is a reduction
order. -/
theorem wpo_isReductionOrder [Finite (FuncSym L)] (A : OrderedAlgebra L M) [Nonempty M]
    (hsm : A.IsSimpleMonotone) (hA : A.IsWellFounded) (prec : Precedence L) :
    IsReductionOrder (WPO (V := V) A prec) := by
  have hcoinc := wpo_eq_spo_eq_mspo (V := V) A hsm.1 prec
  rw [hcoinc.1, hcoinc.2]
  exact mspo_isReductionOrder (wpo_isReductionTriple A hsm.2 hA prec)

/-- Every WPO induced by a simple monotone well-founded algebra and precedence on a finite
signature is a simplification order (`main.tex:301`). -/
theorem wpo_isSimplificationOrder [Finite (FuncSym L)] (A : OrderedAlgebra L M) [Nonempty M]
    (hsm : A.IsSimpleMonotone) (hA : A.IsWellFounded) (prec : Precedence L) :
    IsSimplificationOrder (WPO (V := V) A prec) := by
  refine ⟨(wpo_isReductionOrder A hsm hA prec).1, ?_⟩
  intro s t hsub
  rw [(wpo_eq_spo_eq_mspo (V := V) A hsm.1 prec).1]
  exact SPO.of_isProperSubterm (wpoOrderPair A prec) hsub

end WPOSimulation

end Papers.arxiv_2307_13973
