module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Maschio, "Implicative models of
   intuitionistic set theory", arXiv:2301.11740, https://arxiv.org/abs/2301.11740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11740.Semantics

/-!
# Soundness of $\mathbf{IL}^=$ and Bounded Quantifier Reduction (Lemmas 4.3–4.4, Corollary 4.5)

This module formalizes Lemma 4.3 (soundness of intuitionistic first-order logic with equality
$\mathbf{IL}^=$ in $\mathbf{W} = W_\kappa^{\mathbb{A}}$), Lemma 4.4 (reduction of bounded
quantifiers $\exists z \in y\,\varphi$ and $\forall z \in y\,\varphi$ to the domain $\partial_0$),
and Corollary 4.5 (reduction of $x \subseteq y$ to $\alpha \subseteq_{\mathbf{W}} \beta$) from
Section 4.1 of Samuele Maschio, *Implicative models of intuitionistic set theory*
(`arXiv:2301.11740v1`).

## Main declarations

- `Papers.«arxiv-2301.11740».intCtxVal`: context conjunction in $\mathbb{A}$.
- `Papers.«arxiv-2301.11740».IntILProvable` (scoped notation `Γ ⊢_{IL^=} φ`): intuitionistic natural
  deduction with equality over `IntFormula`.
- `Papers.«arxiv-2301.11740».intILProvable_sound_term`,
  `Papers.«arxiv-2301.11740».intILProvable_single_entails`: **Lemma 4.3** (`\label{sound_il}`).
- `Papers.«arxiv-2301.11740».exMem_eval_equiv`,
  `Papers.«arxiv-2301.11740».allMem_eval_equiv`: **Lemma 4.4** (`\label{rest}`).
- `Papers.«arxiv-2301.11740».subset_eval_equiv`: **Corollary 4.5** (`\label{sub}`).

## Source correspondence

Corresponds to `IMPLICATIVESETMODELversionesemplificata.tex`
(`arXiv:2301.11740v1`, Section 4.1, lines 263–298).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2301_11740

open CategoryTheory ImplicativeAlgebra

/-! ### 1. Lemma 4.3: Soundness of Intuitionistic First-Order Logic in `W` -/

section LemmaSoundness

/-- Context conjunction evaluated at `α : Fin n → WSet A κ`. -/
noncomputable def intCtxVal (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ} :
    List (IntFormula n) → (Fin n → WSet A κ) → A.carrier
  | [], _ => ⊤
  | φ :: Γ, α => A.prod (φ.eval A α) (intCtxVal A Γ α)

/-- Intuitionistic natural deduction calculus `Γ ⊢_{IL^=} φ` over positive set-theoretic
formulas `IntFormula` (Section 4.1, lines 263–265). Quantifier instantiation (`allE` and `exI`)
takes a context variable `i : Fin n` (free/inclusive at `n = 0`), ensuring Lemma 4.3 holds
unconditionally for every `A` and `κ` (while `WSet A κ` is inhabited whenever
`κ.IsInaccessible`). -/
inductive IntILProvable : ∀ {n : ℕ}, List (IntFormula n) → IntFormula n → Prop where
  | ax {n : ℕ} {Γ : List (IntFormula n)} {φ : IntFormula n} (h : φ ∈ Γ) : IntILProvable Γ φ
  | topI {n : ℕ} {Γ : List (IntFormula n)} : IntILProvable Γ .top
  | botE {n : ℕ} {Γ : List (IntFormula n)} {φ : IntFormula n}
      (h : IntILProvable Γ .falsum) : IntILProvable Γ φ
  | andI {n : ℕ} {Γ : List (IntFormula n)} {φ ψ : IntFormula n}
      (hφ : IntILProvable Γ φ) (hψ : IntILProvable Γ ψ) : IntILProvable Γ (.and φ ψ)
  | andE₁ {n : ℕ} {Γ : List (IntFormula n)} {φ ψ : IntFormula n}
      (h : IntILProvable Γ (.and φ ψ)) : IntILProvable Γ φ
  | andE₂ {n : ℕ} {Γ : List (IntFormula n)} {φ ψ : IntFormula n}
      (h : IntILProvable Γ (.and φ ψ)) : IntILProvable Γ ψ
  | orI₁ {n : ℕ} {Γ : List (IntFormula n)} {φ ψ : IntFormula n}
      (h : IntILProvable Γ φ) : IntILProvable Γ (.or φ ψ)
  | orI₂ {n : ℕ} {Γ : List (IntFormula n)} {φ ψ : IntFormula n}
      (h : IntILProvable Γ ψ) : IntILProvable Γ (.or φ ψ)
  | orE {n : ℕ} {Γ : List (IntFormula n)} {φ ψ χ : IntFormula n}
      (hor : IntILProvable Γ (.or φ ψ))
      (hφ : IntILProvable (φ :: Γ) χ) (hψ : IntILProvable (ψ :: Γ) χ) : IntILProvable Γ χ
  | impI {n : ℕ} {Γ : List (IntFormula n)} {φ ψ : IntFormula n}
      (h : IntILProvable (φ :: Γ) ψ) : IntILProvable Γ (.imp φ ψ)
  | impE {n : ℕ} {Γ : List (IntFormula n)} {φ ψ : IntFormula n}
      (himp : IntILProvable Γ (.imp φ ψ)) (hφ : IntILProvable Γ φ) : IntILProvable Γ ψ
  | allI {n : ℕ} {Γ : List (IntFormula n)} {φ : IntFormula (n + 1)}
      (h : IntILProvable (Γ.map IntFormula.weakenLast) φ) : IntILProvable Γ (.all φ)
  | allE {n : ℕ} {Γ : List (IntFormula n)} {φ : IntFormula (n + 1)} (i : Fin n)
      (h : IntILProvable Γ (.all φ)) :
      IntILProvable Γ (φ.mapVars (Fin.lastCases i id))
  | exI {n : ℕ} {Γ : List (IntFormula n)} {φ : IntFormula (n + 1)} (i : Fin n)
      (h : IntILProvable Γ (φ.mapVars (Fin.lastCases i id))) :
      IntILProvable Γ (.ex φ)
  | exE {n : ℕ} {Γ : List (IntFormula n)} {φ : IntFormula (n + 1)} {ψ : IntFormula n}
      (hex : IntILProvable Γ (.ex φ))
      (h : IntILProvable (φ :: Γ.map IntFormula.weakenLast) ψ.weakenLast) :
      IntILProvable Γ ψ
  | eqRefl {n : ℕ} {Γ : List (IntFormula n)} (i : Fin n) : IntILProvable Γ (.equal i i)
  | eqSubst {n : ℕ} {Γ : List (IntFormula n)} {i j : Fin n} (k : Fin n) (φ : IntFormula n)
      (heq : IntILProvable Γ (.equal i j))
      (hφ : IntILProvable Γ (φ.mapVars (fun m ↦ if m = k then i else m))) :
      IntILProvable Γ (φ.mapVars (fun m ↦ if m = k then j else m))

/-- Scoped sequent notation `Γ ⊢_{IL^=} φ` for `IntILProvable Γ φ`. -/
scoped infix:25 " ⊢_{IL^=} " => IntILProvable

private def ctxLookupTerm {α : Type u} {n : ℕ} :
    List (IntFormula n) → IntFormula n → LTerm α
  | [], _ => .lam (.var 0)
  | ψ :: Γ, φ =>
      if φ = ψ then .lam (.app LTerm.p1Lam (.var 0))
      else .lam (.app (ctxLookupTerm Γ φ) (.app LTerm.p2Lam (.var 0)))

private theorem isPure_ctxLookupTerm {α : Type u} {n : ℕ} :
    ∀ (Γ : List (IntFormula n)) (φ : IntFormula n),
      (ctxLookupTerm (α := α) Γ φ).IsPure
  | [], _ => trivial
  | ψ :: Γ, φ => by
      dsimp [ctxLookupTerm]
      split_ifs
      · simp
      · simp [isPure_ctxLookupTerm Γ φ]

private theorem ctxLookupTerm_eval_le (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ} :
    ∀ (Γ : List (IntFormula n)) (φ : IntFormula n), φ ∈ Γ →
      ∀ (env : ℕ → A.carrier) (α : Fin n → WSet A κ),
      (ctxLookupTerm Γ φ).eval A env ≤ A.imp (intCtxVal A Γ α) (φ.eval A α)
  | [], _, h, _, _ => by cases h
  | ψ :: Γ, φ, h, env, α => by
      dsimp [ctxLookupTerm, intCtxVal]
      split_ifs with heq
      · subst heq
        exact lam_rule fun _ hx ↦ fst_rule hx
      · have h' : φ ∈ Γ := (List.mem_cons.mp h).resolve_left heq
        refine lam_rule fun x hx ↦ ?_
        exact app_rule (ctxLookupTerm_eval_le A Γ φ h' _ α) (snd_rule hx)

private theorem intCtxVal_map_weakenLast (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} (Γ : List (IntFormula n)) (α : Fin n → WSet A κ) (β : WSet A κ) :
    intCtxVal A (Γ.map IntFormula.weakenLast) (Fin.snoc α β) = intCtxVal A Γ α := by
  induction Γ with
  | nil => rfl
  | cons ψ Γ ih => simp [intCtxVal, ih]

private def substBuildVec {α : Type u} (teq : LTerm α) (k : ℕ) : ℕ → LTerm α
  | 0 => .app (.lam (.var 0)) (.var 0)
  | m + 1 =>
      let head := if m = k then .app (teq.shift 0) (.var 0) else rhoTerm
      .app (.app LTerm.pLam (substBuildVec teq k m)) head

private theorem paramsIn_substBuildVec {α : Type u} {S : Set α} {teq : LTerm α}
    (hpeq : teq.ParamsIn S) (k : ℕ) : ∀ m : ℕ, (substBuildVec teq k m).ParamsIn S
  | 0 => ⟨trivial, trivial⟩
  | m + 1 => by
      dsimp [substBuildVec]
      split
      · simp [LTerm.pLam, paramsIn_substBuildVec hpeq k m, hpeq.shift 0]
      · simp [LTerm.pLam, paramsIn_substBuildVec hpeq k m, isPure_rhoTerm.paramsIn S]

private theorem eval_substBuildVec_le (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} {Γ : List (IntFormula n)} (k i j : Fin n) (teq : LTerm A.carrier)
    (h1 : ∀ (env : ℕ → A.carrier) (α : Fin n → WSet A κ),
      teq.eval A env ≤ A.imp (intCtxVal A Γ α) (eqVal (α i) (α j)))
    (env : ℕ → A.carrier) (α : Fin n → WSet A κ) (g : A.carrier)
    (hg : g ≤ intCtxVal A Γ α) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (substBuildVec teq k.1 m).eval A (fun r ↦ Nat.casesOn r g env) ≤
        vecEqVal A
          (fun idx : Fin m ↦
            α (if (⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ : Fin n) = k
              then i else ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩))
          (fun idx : Fin m ↦
            α (if (⟨idx.1, lt_of_lt_of_le idx.2 hm⟩ : Fin n) = k
              then j else ⟨idx.1, lt_of_lt_of_le idx.2 hm⟩))
  | 0, _ => le_top
  | m + 1, hm => by
      dsimp only [substBuildVec, vecEqVal_succ]
      have htail := eval_substBuildVec_le A k i j teq h1 env α g hg m (Nat.le_of_succ_le hm)
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun r ↦ Nat.casesOn r g env) ≤
          intCtxVal A Γ α := hg
      split
      · next hmk =>
        have hteq' : ((teq.shift 0).app (.var 0)).eval A (fun r ↦ Nat.casesOn r g env) ≤
            eqVal (α i) (α j) := by
          have hs : (teq.shift 0).eval A (fun r ↦ Nat.casesOn r g env) ≤
              A.imp (intCtxVal A Γ α) (eqVal (α i) (α j)) := by
            rw [LTerm.eval_shift]; exact h1 env α
          exact app_rule hs hg'
        have hlast : (⟨m, hm⟩ : Fin n) = k := Fin.ext hmk
        simp only [Fin.val_last, hlast, ↓reduceIte]
        exact pair_rule htail hteq'
      · next hmk =>
        have hlast : (⟨m, hm⟩ : Fin n) ≠ k := fun h ↦ hmk (congrArg Fin.val h)
        have hrho : (rhoTerm : LTerm A.carrier).eval A (fun r ↦ Nat.casesOn r g env) ≤
            eqVal
              (α (if (⟨↑(Fin.last m), hm⟩ : Fin n) = k then i else ⟨↑(Fin.last m), hm⟩))
              (α (if (⟨↑(Fin.last m), hm⟩ : Fin n) = k then j else ⟨↑(Fin.last m), hm⟩)) := by
          simp only [Fin.val_last, hlast, ↓reduceIte]
          exact (rhoComb_le_eqVal A κ).trans (iInf_le _ _)
        exact pair_rule htail hrho

/-- **Lemma 4.3 (Sequent soundness in `W`)**: every derivable intuitionistic sequent
`Γ ⊢_{IL^=} φ` is realized uniformly across `α : Fin n → WSet A κ` by a term with parameters in
`A.separator`. -/
theorem intILProvable_sound_term (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    ∀ {n : ℕ} {Γ : List (IntFormula n)} {φ : IntFormula n}, IntILProvable Γ φ →
      ∃ t : LTerm A.carrier, t.ParamsIn A.separator ∧
        ∀ (env : ℕ → A.carrier) (α : Fin n → WSet A κ),
          t.eval A env ≤ A.imp (intCtxVal A Γ α) (φ.eval A α)
  | _, Γ, φ, .ax h =>
      ⟨ctxLookupTerm Γ φ, (isPure_ctxLookupTerm Γ φ).paramsIn A.separator,
        ctxLookupTerm_eval_le A Γ φ h⟩
  | _, _, _, .topI =>
      ⟨.lam (.var 0), by simp, fun _ _ ↦ lam_rule fun _ _ ↦ le_top⟩
  | _, _, _, .botE h => by
      obtain ⟨t, hp, hle⟩ := intILProvable_sound_term A h
      refine ⟨t, hp, fun env α ↦ (hle env α).trans (A.imp_monotone_right bot_le)⟩
  | _, Γ, _, @IntILProvable.andI _ _ φ ψ hφ hψ => by
      obtain ⟨tφ, hpφ, h1⟩ := intILProvable_sound_term (κ := κ) A hφ
      obtain ⟨tψ, hpψ, h2⟩ := intILProvable_sound_term (κ := κ) A hψ
      refine ⟨.lam (.app (.app LTerm.pLam (.app (tφ.shift 0) (.var 0)))
        (.app (tψ.shift 0) (.var 0))), by simp [hpφ, hpψ],
        fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      rw [IntFormula.eval_and]
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h1' : (tφ.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (φ.eval A α) := by
        rw [LTerm.eval_shift]; exact h1 env α
      have h2' : (tψ.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (ψ.eval A α) := by
        rw [LTerm.eval_shift]; exact h2 env α
      exact pair_rule (app_rule h1' hg') (app_rule h2' hg')
  | _, Γ, φ, @IntILProvable.andE₁ _ _ _ ψ h => by
      obtain ⟨t, hp, hle⟩ := intILProvable_sound_term (κ := κ) A h
      refine ⟨.lam (.app LTerm.p1Lam (.app (t.shift 0) (.var 0))), by simp [hp],
        fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h' : (t.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (A.prod (φ.eval A α) (ψ.eval A α)) := by
        rw [LTerm.eval_shift]; exact hle env α
      exact fst_rule (app_rule h' hg')
  | _, Γ, ψ, @IntILProvable.andE₂ _ _ φ _ h => by
      obtain ⟨t, hp, hle⟩ := intILProvable_sound_term (κ := κ) A h
      refine ⟨.lam (.app LTerm.p2Lam (.app (t.shift 0) (.var 0))), by simp [hp],
        fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h' : (t.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (A.prod (φ.eval A α) (ψ.eval A α)) := by
        rw [LTerm.eval_shift]; exact hle env α
      exact snd_rule (app_rule h' hg')
  | _, Γ, _, @IntILProvable.orI₁ _ _ φ ψ h => by
      obtain ⟨t, hp, hle⟩ := intILProvable_sound_term (κ := κ) A h
      refine ⟨.lam (.app LTerm.j1Lam (.app (t.shift 0) (.var 0))), by simp [hp],
        fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      rw [IntFormula.eval_or]
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h' : (t.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (φ.eval A α) := by
        rw [LTerm.eval_shift]; exact hle env α
      exact inl_rule (app_rule h' hg')
  | _, Γ, _, @IntILProvable.orI₂ _ _ φ ψ h => by
      obtain ⟨t, hp, hle⟩ := intILProvable_sound_term (κ := κ) A h
      refine ⟨.lam (.app LTerm.j2Lam (.app (t.shift 0) (.var 0))), by simp [hp],
        fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      rw [IntFormula.eval_or]
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h' : (t.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (ψ.eval A α) := by
        rw [LTerm.eval_shift]; exact hle env α
      exact inr_rule (app_rule h' hg')
  | _, Γ, χ, @IntILProvable.orE _ _ φ ψ _ hor hφ hψ => by
      obtain ⟨tor, hpor, h1⟩ := intILProvable_sound_term (κ := κ) A hor
      obtain ⟨tφ, hpφ, h2⟩ := intILProvable_sound_term (κ := κ) A hφ
      obtain ⟨tψ, hpψ, h3⟩ := intILProvable_sound_term (κ := κ) A hψ
      let b1 : LTerm A.carrier :=
        .lam (.app ((tφ.shift 0).shift 0) (.app (.app LTerm.pLam (.var 0)) (.var 1)))
      let b2 : LTerm A.carrier :=
        .lam (.app ((tψ.shift 0).shift 0) (.app (.app LTerm.pLam (.var 0)) (.var 1)))
      refine ⟨.lam (.app (.app (.app LTerm.eLam (.app (tor.shift 0) (.var 0))) b1) b2),
        by simp [b1, b2, hpor, hpφ, hpψ], fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h1' : (tor.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (A.sum (φ.eval A α) (ψ.eval A α)) := by
        rw [LTerm.eval_shift]; exact h1 env α
      refine sumElim_rule (app_rule h1' hg') (lam_rule fun a ha ↦ ?_) (lam_rule fun b hb ↦ ?_)
      · let env1 : ℕ → A.carrier := fun m ↦ Nat.casesOn m a (fun k ↦ Nat.casesOn k g env)
        have ha' : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤ φ.eval A α := ha
        have hg1 : (LTerm.var 1 : LTerm A.carrier).eval A env1 ≤ intCtxVal A Γ α := hg
        have h2' : ((tφ.shift 0).shift 0).eval A env1 ≤
            A.imp (A.prod (φ.eval A α) (intCtxVal A Γ α)) (χ.eval A α) := by
          rw [LTerm.eval_shift, LTerm.eval_shift]; exact h2 env α
        exact app_rule h2' (pair_rule ha' hg1)
      · let env2 : ℕ → A.carrier := fun m ↦ Nat.casesOn m b (fun k ↦ Nat.casesOn k g env)
        have hb' : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ ψ.eval A α := hb
        have hg2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ intCtxVal A Γ α := hg
        have h3' : ((tψ.shift 0).shift 0).eval A env2 ≤
            A.imp (A.prod (ψ.eval A α) (intCtxVal A Γ α)) (χ.eval A α) := by
          rw [LTerm.eval_shift, LTerm.eval_shift]; exact h3 env α
        exact app_rule h3' (pair_rule hb' hg2)
  | _, Γ, _, @IntILProvable.impI _ _ φ ψ h => by
      obtain ⟨t, hp, hle⟩ := intILProvable_sound_term (κ := κ) A h
      refine ⟨.lam (.lam (.app ((t.shift 0).shift 0) (.app (.app LTerm.pLam (.var 0)) (.var 1)))),
        by simp [hp], fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      rw [IntFormula.eval_imp]
      refine lam_rule fun a ha ↦ ?_
      let env1 : ℕ → A.carrier := fun m ↦ Nat.casesOn m a (fun k ↦ Nat.casesOn k g env)
      have ha' : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤ φ.eval A α := ha
      have hg1 : (LTerm.var 1 : LTerm A.carrier).eval A env1 ≤ intCtxVal A Γ α := hg
      have h' : ((t.shift 0).shift 0).eval A env1 ≤
          A.imp (A.prod (φ.eval A α) (intCtxVal A Γ α)) (ψ.eval A α) := by
        rw [LTerm.eval_shift, LTerm.eval_shift]; exact hle env α
      exact app_rule h' (pair_rule ha' hg1)
  | _, Γ, ψ, @IntILProvable.impE _ _ φ _ himp hφ => by
      obtain ⟨tf, hpf, h1⟩ := intILProvable_sound_term (κ := κ) A himp
      obtain ⟨ta, hpa, h2⟩ := intILProvable_sound_term (κ := κ) A hφ
      refine ⟨.lam (.app (.app (tf.shift 0) (.var 0)) (.app (ta.shift 0) (.var 0))),
        by simp [hpf, hpa], fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h1' : (tf.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (A.imp (φ.eval A α) (ψ.eval A α)) := by
        rw [LTerm.eval_shift]; exact h1 env α
      have h2' : (ta.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (φ.eval A α) := by
        rw [LTerm.eval_shift]; exact h2 env α
      exact app_rule (app_rule h1' hg') (app_rule h2' hg')
  | _, Γ, _, @IntILProvable.allI _ _ φ h => by
      obtain ⟨t, hp, hle⟩ := intILProvable_sound_term (κ := κ) A h
      refine ⟨.lam (.app (t.shift 0) (.var 0)), by simp [hp],
        fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      rw [IntFormula.eval_all]
      refine forallIntro_rule fun β ↦ ?_
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h' : (t.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A (Γ.map IntFormula.weakenLast) (Fin.snoc α β))
            (φ.eval A (Fin.snoc α β)) := by
        rw [LTerm.eval_shift]; exact hle env (Fin.snoc α β)
      rw [intCtxVal_map_weakenLast] at h'
      exact app_rule h' hg'
  | _, Γ, _, @IntILProvable.allE _ _ φ i h => by
      obtain ⟨t, hp, hle⟩ := intILProvable_sound_term (κ := κ) A h
      refine ⟨.lam (.app (t.shift 0) (.var 0)), by simp [hp],
        fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h' : (t.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (A.iForall fun β ↦ φ.eval A (Fin.snoc α β)) := by
        rw [LTerm.eval_shift]; exact hle env α
      have h1 := forallElim_rule (app_rule h' hg') (α i)
      rw [IntFormula.eval_mapVars]
      have hvec : α ∘ Fin.lastCases i id = Fin.snoc α (α i) := by
        ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
      rwa [hvec]
  | _, Γ, _, @IntILProvable.exI _ _ φ i h => by
      obtain ⟨t, hp, hle⟩ := intILProvable_sound_term (κ := κ) A h
      refine ⟨.lam (.lam (.app (.var 0) (.app ((t.shift 0).shift 0) (.var 1)))),
        by simp [hp], fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      rw [IntFormula.eval_ex]
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h' : (t.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α)
            ((φ.mapVars (Fin.lastCases i id)).eval A α) := by
        rw [LTerm.eval_shift]; exact hle env α
      have h1 := app_rule h' hg'
      rw [IntFormula.eval_mapVars] at h1
      have hvec : α ∘ Fin.lastCases i id = Fin.snoc α (α i) := by
        ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
      rw [hvec] at h1
      exact existsIntro_rule (f := fun β : WSet A κ ↦ φ.eval A (Fin.snoc α β)) (α i) h1
  | _, Γ, ψ, @IntILProvable.exE _ _ φ _ hex h => by
      obtain ⟨tex, hpex, h1⟩ := intILProvable_sound_term (κ := κ) A hex
      obtain ⟨tb, hpb, h2⟩ := intILProvable_sound_term (κ := κ) A h
      refine ⟨.lam (.app (.app (tex.shift 0) (.var 0))
        (.lam (.app ((tb.shift 0).shift 0) (.app (.app LTerm.pLam (.var 0)) (.var 1))))),
        by simp [hpex, hpb], fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have h1' : (tex.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp (intCtxVal A Γ α) (A.iExists fun β ↦ φ.eval A (Fin.snoc α β)) := by
        rw [LTerm.eval_shift]; exact h1 env α
      refine existsElim_rule (app_rule h1' hg') fun β y hy ↦ ?_
      let env1 : ℕ → A.carrier := fun m ↦ Nat.casesOn m y (fun k ↦ Nat.casesOn k g env)
      have hy' : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤ φ.eval A (Fin.snoc α β) := hy
      have hg1 : (LTerm.var 1 : LTerm A.carrier).eval A env1 ≤ intCtxVal A Γ α := hg
      have h2' : ((tb.shift 0).shift 0).eval A env1 ≤
          A.imp (A.prod (φ.eval A (Fin.snoc α β)) (intCtxVal A Γ α)) (ψ.eval A α) := by
        rw [LTerm.eval_shift, LTerm.eval_shift]
        have h2raw := h2 env (Fin.snoc α β)
        simp only [intCtxVal, intCtxVal_map_weakenLast, IntFormula.eval_weakenLast] at h2raw
        exact h2raw
      exact app_rule h2' (pair_rule hy' hg1)
  | _, _, _, .eqRefl i => by
      refine ⟨.lam (.const (rhoComb A)), by simp [rhoComb_mem_separator A],
        fun _ α ↦ lam_rule fun _ _ ↦ (rhoComb_le_eqVal A κ).trans (iInf_le _ (α i))⟩
  | n, Γ, _, @IntILProvable.eqSubst _ _ i j k φ heq hφ => by
      obtain ⟨teq, hpeq, h1⟩ := intILProvable_sound_term (κ := κ) A heq
      obtain ⟨tφ, hpφ, h2⟩ := intILProvable_sound_term (κ := κ) A hφ
      obtain ⟨rsub, hpsub, h3⟩ := exists_subst_term_int (κ := κ) A φ
      let res : LTerm A.carrier := .lam (.app (rsub.shift 0)
        (.app (.app LTerm.pLam (substBuildVec teq k.1 n))
          (.app (tφ.shift 0) (.var 0))))
      refine ⟨res, by simp [res, hpsub, paramsIn_substBuildVec hpeq k.1 n, hpφ],
        fun env α ↦ lam_rule fun g hg ↦ ?_⟩
      have hg' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m g env) ≤
          intCtxVal A Γ α := hg
      have hsub' : (rsub.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
          A.imp
            (A.prod
              (vecEqVal A (fun m ↦ α (if m = k then i else m))
                (fun m ↦ α (if m = k then j else m)))
              (φ.eval A (fun m ↦ α (if m = k then i else m))))
            (φ.eval A (fun m ↦ α (if m = k then j else m))) := by
        rw [LTerm.eval_shift]
        exact h3 env (fun m ↦ α (if m = k then i else m)) (fun m ↦ α (if m = k then j else m))
      have htφ' : ((tφ.shift 0).app (.var 0)).eval A (fun m ↦ Nat.casesOn m g env) ≤
          (φ.mapVars (fun m ↦ if m = k then i else m)).eval A α := by
        have hs : (tφ.shift 0).eval A (fun m ↦ Nat.casesOn m g env) ≤
            A.imp (intCtxVal A Γ α) ((φ.mapVars (fun m ↦ if m = k then i else m)).eval A α) := by
          rw [LTerm.eval_shift]; exact h2 env α
        exact app_rule hs hg'
      rw [IntFormula.eval_mapVars] at htφ' ⊢
      exact app_rule hsub'
        (pair_rule (eval_substBuildVec_le A k i j teq h1 env α g hg n le_rfl) htφ')

/-- **Lemma 4.3 (`\label{sound_il}`, lines 263–265)**: if `φ ⊢^x_{IL^=} ψ`, then
`‖φ[x]‖ ⊢_{Σ[W^n]} ‖ψ[x]‖`. -/
theorem intILProvable_single_entails (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} {φ ψ : IntFormula n} (d : IntILProvable [φ] ψ) :
    A.entails (φ.eval (κ := κ) A) (ψ.eval (κ := κ) A) := by
  obtain ⟨t, hp, hle⟩ := intILProvable_sound_term (κ := κ) A d
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  let u : LTerm A.carrier := .lam (.app (t.shift 0) (.app (.app LTerm.pLam (.var 0)) (.const ⊤)))
  have hu : u.ParamsIn A.separator := by
    simp [u, hp, A.separator_upper A.iComb_mem_separator le_top]
  refine A.separator_upper (LTerm.eval_mem_separator hu fun _ ↦ A.iComb_mem_separator)
    (le_iInf fun α ↦ lam_rule fun a ha ↦ ?_)
  have ha' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m a env) ≤
      φ.eval A α := ha
  have ht' : (t.shift 0).eval A (fun m ↦ Nat.casesOn m a env) ≤
      A.imp (intCtxVal A [φ] α) (ψ.eval A α) := by
    rw [LTerm.eval_shift]; exact hle env α
  exact app_rule ht' (pair_rule ha' le_top)

end LemmaSoundness

/-! ### 2. Lemma 4.4 & Corollary 4.5: Bounded Quantifier and Subset Reduction -/

section LemmaRest

/-- **Lemma 4.4(1) (`\label{rest}`, lines 269, 274–290)**: bounded existential quantification
`‖∃ z ∈ y, φ[x, y]‖(α, β)` is uniformly equivalent (`≡_Σ`) to
`∃_{u ∈ ∂₀(β)} (β(u) × ‖φ[x, y, z]‖(α, β, u))`. -/
theorem exMem_eval_equiv (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) :
    A.equiv
      ((IntFormula.exMem y φ).eval A)
      (fun α : Fin n → WSet A κ ↦
        A.iExists (fun u : dom (α y) ↦ A.prod (val (α y) u) (φ.eval A (Fin.snoc α u.1)))) := by
  obtain ⟨rφ, hpr, hr⟩ := exists_subst_term_int (κ := κ) A φ
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  refine ⟨?_, ?_⟩
  · let rφ' := ((rφ.shift 0).shift 0).shift 0
    let refl := ((vecReflTerm (α := A.carrier) n).shift 0).shift 0
    let sig : LTerm A.carrier := .const (sigmaComb A)
    let eqVec : LTerm A.carrier := .app (.app LTerm.pLam (.app refl (.const ⊤)))
      (.app sig (.app LTerm.p2Lam (.var 0)))
    let substΦ : LTerm A.carrier :=
      .app rφ' (.app (.app LTerm.pLam eqVec) (.app LTerm.p2Lam (.var 1)))
    let innerBody : LTerm A.carrier :=
      .lam (.lam (.app (.var 0)
        (LTerm.shift 0 (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 0))) substΦ))))
    let fwd : LTerm A.carrier :=
      .lam (.app (.var 0) (.lam (.app (.app LTerm.p1Lam (.var 0)) innerBody)))
    have hpr3 : (((rφ.shift 0).shift 0).shift 0).ParamsIn A.separator :=
      ((hpr.shift 0).shift 0).shift 0
    have hrefl3 :
        (((vecReflTerm (α := A.carrier) n).shift 0).shift 0).shift 0 |>.ParamsIn A.separator :=
      ((isPure_vecReflTerm n).paramsIn A.separator |> fun h ↦ ((h.shift 0).shift 0).shift 0)
    have hpfwd : fwd.ParamsIn A.separator := by
      simp [fwd, innerBody, substΦ, eqVec, sig, refl, rφ', hpr3, hrefl3,
        A.separator_upper A.iComb_mem_separator le_top, sigmaComb_mem_separator A]
    refine A.separator_upper (LTerm.eval_mem_separator hpfwd fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun α ↦ lam_rule fun x hx ↦ ?_)
    simp only [IntFormula.exMem_def, IntFormula.eval_ex, IntFormula.eval_and, IntFormula.eval_mem,
      Fin.snoc_last, Fin.snoc_castSucc] at hx
    have hx' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m x env) ≤
        A.iExists (fun γ : WSet A κ ↦ A.prod (memVal γ (α y)) (φ.eval A (Fin.snoc α γ))) := hx
    refine existsElim_rule hx' fun γ y₁ hy₁ ↦ ?_
    have hmem : (LTerm.app LTerm.p1Lam (.var 0)).eval A
        (fun m ↦ Nat.casesOn m y₁ env) ≤ memVal γ (α y) := fst_rule hy₁
    rw [memVal_eq] at hmem
    refine existsElim_rule hmem fun u z hz ↦ ?_
    let env' : ℕ → A.carrier :=
      fun n ↦ Nat.casesOn n z (fun n ↦ Nat.casesOn n y₁ (fun n ↦ Nat.casesOn n x env))
    have hy₁' : (LTerm.var 1 : LTerm A.carrier).eval A env' ≤
        A.prod (memVal γ (α y)) (φ.eval A (Fin.snoc α γ)) := hy₁
    have hz' : (LTerm.var 0 : LTerm A.carrier).eval A env' ≤
        A.prod (val (α y) u) (eqVal u.1 γ) := hz
    have hsnd : (LTerm.app LTerm.p2Lam (.var 0)).eval A env' ≤ eqVal u.1 γ := snd_rule hz'
    have hsigTerm : (LTerm.const (sigmaComb A)).eval A env' ≤
        A.imp (eqVal u.1 γ) (eqVal γ u.1) :=
      (@sigmaComb_le_eqVal_symm A κ).trans ((iInf_le _ u.1).trans (iInf_le _ γ))
    have hsig := app_rule hsigTerm hsnd
    have hrefl : (((vecReflTerm (α := A.carrier) n).shift 0).shift 0).eval A env' ≤
        A.imp ⊤ (vecEqVal A α α) := by
      rw [LTerm.eval_shift, LTerm.eval_shift]; exact vecReflTerm_eval_le A _ α
    have heqVec : eqVec.eval A env' ≤ vecEqVal A (Fin.snoc α γ) (Fin.snoc α u.1) := by
      simp only [vecEqVal_succ, Fin.init_snoc, Fin.snoc_last]
      exact pair_rule (app_rule hrefl le_top) hsig
    have hrφ' : rφ'.eval A env' ≤
        A.imp (A.prod (vecEqVal A (Fin.snoc α γ) (Fin.snoc α u.1)) (φ.eval A (Fin.snoc α γ)))
          (φ.eval A (Fin.snoc α u.1)) := by
      dsimp [rφ']; rw [LTerm.eval_shift, LTerm.eval_shift, LTerm.eval_shift]
      exact hr _ (Fin.snoc α γ) (Fin.snoc α u.1)
    have hφu : substΦ.eval A env' ≤ φ.eval A (Fin.snoc α u.1) :=
      app_rule hrφ' (pair_rule heqVec (snd_rule hy₁'))
    exact existsIntro_rule
      (f := fun u : dom (α y) ↦ A.prod (val (α y) u) (φ.eval A (Fin.snoc α u.1)))
      u (pair_rule (fst_rule hz') hφu)
  · let memPair : LTerm A.carrier :=
      .app (.app LTerm.pLam (.app LTerm.p1Lam (.var 0))) (.const (rhoComb A))
    let memTerm : LTerm A.carrier := .lam (.app (.var 0) (memPair.shift 0))
    let bwd : LTerm A.carrier :=
      .lam (.app (.var 0) (.lam (.lam (.app (.var 0)
        (.app (.app LTerm.pLam (memTerm.shift 0)) (.app LTerm.p2Lam (.var 1)))))))
    have hpbwd : bwd.ParamsIn A.separator := by
      simp [bwd, memTerm, memPair, rhoComb_mem_separator A]
    refine A.separator_upper (LTerm.eval_mem_separator hpbwd fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun α ↦ lam_rule fun x hx ↦ ?_)
    have hx' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m x env) ≤
        A.iExists (fun u : dom (α y) ↦ A.prod (val (α y) u) (φ.eval A (Fin.snoc α u.1))) := hx
    refine existsElim_rule hx' fun u z hz ↦ ?_
    simp only [IntFormula.exMem_def, IntFormula.eval_ex, IntFormula.eval_and, IntFormula.eval_mem,
      Fin.snoc_last, Fin.snoc_castSucc]
    let env' : ℕ → A.carrier := fun m ↦ Nat.casesOn m z (fun k ↦ Nat.casesOn k x env)
    have hz' : (LTerm.var 0 : LTerm A.carrier).eval A env' ≤
        A.prod (val (α y) u) (φ.eval A (Fin.snoc α u.1)) := hz
    have hpair : memPair.eval A env' ≤ A.prod (val (α y) u) (eqVal u.1 u.1) :=
      pair_rule (fst_rule hz') ((rhoComb_le_eqVal A κ).trans (iInf_le _ u.1))
    have hmem : memTerm.eval A env' ≤ memVal u.1 (α y) := by
      rw [memVal_eq]
      exact existsIntro_rule u hpair
    exact existsIntro_rule
      (f := fun γ : WSet A κ ↦ A.prod (memVal γ (α y)) (φ.eval A (Fin.snoc α γ)))
      u.1 (pair_rule hmem (snd_rule hz'))

/-- **Lemma 4.4(2) (`\label{rest}`, line 270)**: bounded universal quantification
`‖∀ z ∈ y, φ[x, y]‖(α, β)` is uniformly equivalent (`≡_Σ`) to
`∀_{u ∈ ∂₀(β)} (β(u) → ‖φ[x, y, z]‖(α, β, u))`. -/
theorem allMem_eval_equiv (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) :
    A.equiv
      ((IntFormula.allMem y φ).eval A)
      (fun α : Fin n → WSet A κ ↦
        A.iForall (fun u : dom (α y) ↦ A.imp (val (α y) u) (φ.eval A (Fin.snoc α u.1)))) := by
  obtain ⟨rφ, hpr, hr⟩ := exists_subst_term_int (κ := κ) A φ
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  refine ⟨?_, ?_⟩
  · let memPair : LTerm A.carrier := .app (.app LTerm.pLam (.var 0)) (.const (rhoComb A))
    let memTerm : LTerm A.carrier := .lam (.app (.var 0) (memPair.shift 0))
    let fwd : LTerm A.carrier := .lam (.lam (.app (.var 1) memTerm))
    have hpfwd : fwd.ParamsIn A.separator := by
      simp [fwd, memTerm, memPair, rhoComb_mem_separator A]
    refine A.separator_upper (LTerm.eval_mem_separator hpfwd fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun α ↦ lam_rule fun x hx ↦ forallIntro_rule fun u ↦ lam_rule fun v hv ↦ ?_)
    simp only [IntFormula.allMem_def, IntFormula.eval_all, IntFormula.eval_imp, IntFormula.eval_mem,
      Fin.snoc_last, Fin.snoc_castSucc] at hx
    let env' : ℕ → A.carrier := fun m ↦ Nat.casesOn m v (fun k ↦ Nat.casesOn k x env)
    have hv' : (LTerm.var 0 : LTerm A.carrier).eval A env' ≤ val (α y) u := hv
    have hpair : memPair.eval A env' ≤ A.prod (val (α y) u) (eqVal u.1 u.1) :=
      pair_rule hv' ((rhoComb_le_eqVal A κ).trans (iInf_le _ u.1))
    have hmem : memTerm.eval A env' ≤ memVal u.1 (α y) := by
      rw [memVal_eq]
      exact existsIntro_rule u hpair
    have hx' : (LTerm.var 1 : LTerm A.carrier).eval A env' ≤
        A.iForall (fun γ : WSet A κ ↦ A.imp (memVal γ (α y)) (φ.eval A (Fin.snoc α γ))) := hx
    exact app_rule (forallElim_rule hx' u.1) hmem
  · let rφ' := ((rφ.shift 0).shift 0).shift 0
    let refl := ((vecReflTerm (α := A.carrier) n).shift 0).shift 0
    let eqVec : LTerm A.carrier :=
      .app (.app LTerm.pLam (.app refl (.const ⊤))) (.app LTerm.p2Lam (.var 0))
    let bwd : LTerm A.carrier :=
      .lam (.lam (.app (.var 0) (.lam (.app rφ' (.app (.app LTerm.pLam eqVec)
        (.app (.var 2) (.app LTerm.p1Lam (.var 0))))))))
    have hpr3 : ((rφ.shift 0).shift 0).shift 0 |>.ParamsIn A.separator :=
      ((hpr.shift 0).shift 0).shift 0
    have hrefl2 : ((vecReflTerm (α := A.carrier) n).shift 0).shift 0 |>.ParamsIn A.separator :=
      ((isPure_vecReflTerm n).paramsIn A.separator |> fun h ↦ (h.shift 0).shift 0)
    have hpbwd : bwd.ParamsIn A.separator := by
      simp [bwd, eqVec, refl, rφ', hpr3, hrefl2,
        A.separator_upper A.iComb_mem_separator le_top]
    refine A.separator_upper (LTerm.eval_mem_separator hpbwd fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun α ↦ lam_rule fun x hx ↦ forallIntro_rule fun γ ↦ lam_rule fun m hm ↦ ?_)
    simp only [IntFormula.eval_mem, Fin.snoc_last, Fin.snoc_castSucc] at hm ⊢
    rw [memVal_eq] at hm
    refine existsElim_rule hm fun u z hz ↦ ?_
    let env' : ℕ → A.carrier :=
      fun r ↦ Nat.casesOn r z (fun k ↦ Nat.casesOn k m (fun l ↦ Nat.casesOn l x env))
    have hrefl : (((vecReflTerm (α := A.carrier) n).shift 0).shift 0).eval A env' ≤
        A.imp ⊤ (vecEqVal A α α) := by
      rw [LTerm.eval_shift, LTerm.eval_shift]; exact vecReflTerm_eval_le A _ α
    have heqVec : eqVec.eval A env' ≤ vecEqVal A (Fin.snoc α u.1) (Fin.snoc α γ) := by
      simp only [vecEqVal_succ, Fin.init_snoc, Fin.snoc_last]
      exact pair_rule (app_rule hrefl le_top) (snd_rule hz)
    have hrφ' : rφ'.eval A env' ≤
        A.imp (A.prod (vecEqVal A (Fin.snoc α u.1) (Fin.snoc α γ)) (φ.eval A (Fin.snoc α u.1)))
          (φ.eval A (Fin.snoc α γ)) := by
      dsimp [rφ']; rw [LTerm.eval_shift, LTerm.eval_shift, LTerm.eval_shift]
      exact hr env (Fin.snoc α u.1) (Fin.snoc α γ)
    have hx' : (LTerm.var 2 : LTerm A.carrier).eval A env' ≤
        A.iForall (fun u : dom (α y) ↦ A.imp (val (α y) u) (φ.eval A (Fin.snoc α u.1))) := hx
    exact app_rule hrφ' (pair_rule heqVec (app_rule (forallElim_rule hx' u) (fst_rule hz)))

/-- **Corollary 4.5 (`\label{sub}`, line 293)**: `‖x ⊆ y [x, y]‖(α, β) ≡_Σ α ⊆_W β`. -/
theorem subset_eval_equiv (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    A.equiv
      ((IntFormula.subset (0 : Fin 2) 1).eval A)
      (fun p : Fin 2 → WSet A κ ↦ subsetVal (p 0) (p 1)) := by
  have heq : (fun p : Fin 2 → WSet A κ ↦ subsetVal (p 0) (p 1)) =
      (fun p : Fin 2 → WSet A κ ↦
        A.iForall (fun u : dom (p 0) ↦ A.imp (val (p 0) u)
          ((IntFormula.mem (Fin.last 2) 1).eval A (Fin.snoc p u.1)))) := by
    funext p
    rw [subsetVal_eq]
    rfl
  rw [heq]
  exact allMem_eval_equiv A 0 (.mem (Fin.last 2) 1)

end LemmaRest

end Papers.arxiv_2301_11740
