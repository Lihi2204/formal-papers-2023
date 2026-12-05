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

public import Papers.arxiv_2301_11740.Deduction

/-!
# Validity of Basic Set-Theoretic Axioms in $\mathbf{W}$ ($\mathbf{Emp}$, $\mathbf{Ext}$,
  $\mathbf{Pair}$, $\mathbf{Union}$, $\mathbf{Pow}$)

This module formalizes Section 4.2.1–4.2.5 of Samuele Maschio, *Implicative models of
intuitionistic set theory* (`arXiv:2301.11740v1`), establishing that the $\mathbb{A}$-valued
cumulative hierarchy $\mathbf{W} = W_\kappa^{\mathbb{A}}$ at a strongly inaccessible cardinal
$\kappa > |\mathbb{A}|$ validates Empty Set ($\mathbf{Emp}$), Extensionality ($\mathbf{Ext}$),
Pairing ($\mathbf{Pair}$), Union ($\mathbf{Union}$), and Powerset ($\mathbf{Pow}$).

## Main declarations

- `empIntSentence`, `validInW_empSentence`: $\mathbf{W} \vDash \mathbf{Emp}$ (Section 4.2.1).
- `extIntSentence`, `validInW_extSentence`: $\mathbf{W} \vDash \mathbf{Ext}$ (Section 4.2.2).
- `pairW`, `pairIntSentence`, `validInW_pairSentence`: $\eta_{\alpha,\beta} \in \mathbf{W}$ and
  $\mathbf{W} \vDash \mathbf{Pair}$ (Section 4.2.3).
- `unionW`, `unionIntSentence`, `validInW_unionSentence`: $\zeta_\alpha \in \mathbf{W}$ and
  $\mathbf{W} \vDash \mathbf{Union}$ (Section 4.2.4).
- `powW`, `restrictSetW`, `powIntSentence`, `validInW_powSentence`: $\pi_\alpha \in \mathbf{W}$
  and $\mathbf{W} \vDash \mathbf{Pow}$ (Section 4.2.5), together with `unionRestrictSetW` and
  `exists_unionRestrictSetW_not_mem_dom_powW`.

## Source correspondence

- Section 4.2.1 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 307–311):
  `empIntSentence`, `validInW_empSentence`.
- Section 4.2.2 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 312–315):
  `extIntSentence`, `validInW_extSentence`.
- Section 4.2.3 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 316–322):
  `pairW`, `pairIntSentence`, `validInW_pairSentence`.
- Section 4.2.4 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 324–335):
  `unionW`, `unionIntSentence`, `validInW_unionSentence`.
- Section 4.2.5 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 336–363):
  `powW`, `restrictSetW`, `powIntSentence`, `validInW_powSentence`, `unionRestrictSetW`,
  `exists_unionRestrictSetW_not_mem_dom_powW`.
-/

@[expose] public section

namespace Papers.arxiv_2301_11740

open CategoryTheory CategoryTheory.ImplicativeAlgebra
open scoped Cardinal

universe u

/-! ### 1. Empty Set (`Emp`) and Extensionality (`Ext`) (Sections 4.2.1–4.2.2) -/

section EmpExt

/-- Intuitionistic sentence $\mathbf{Emp} :\equiv \exists x\,\forall y \in x\,\bot$. -/
def empIntSentence : IntFormula 0 :=
  (IntFormula.allMem (0 : Fin 1) .falsum).ex

@[simp]
theorem toBoundedFormula_empIntSentence :
    empIntSentence.toBoundedFormula = empSentence :=
  rfl

/-- **Section 4.2.1 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 307–311)**:
$\mathbf{W} \vDash \mathbf{Emp}$. -/
theorem validInW_empSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    SentenceValidInW A κ empIntSentence := by
  change (IntFormula.ex (.allMem (0 : Fin 1) .falsum)).eval A ![] ∈ A.separator
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  let emptyBody : LTerm A.carrier := .lam (.app (.var 0) (.const ⊤))
  let witnessTerm : LTerm A.carrier := .lam (.app (.var 0) (emptyBody.shift 0))
  have hwt : witnessTerm.ParamsIn A.separator := by
    simp [witnessTerm, emptyBody, A.separator_upper A.iComb_mem_separator le_top]
  refine A.separator_upper (LTerm.eval_mem_separator hwt fun _ ↦ A.iComb_mem_separator) ?_
  rw [IntFormula.eval_ex]
  have hle : emptyBody.eval A env ≤
      (IntFormula.allMem (0 : Fin 1) .falsum).eval A (Fin.snoc ![] (WSet.empty hκ)) := by
    simp only [emptyBody, IntFormula.allMem_def, IntFormula.eval_all, IntFormula.eval_imp,
      IntFormula.eval_mem, Fin.snoc_last, Fin.snoc_castSucc]
    refine forallIntro_rule fun y ↦ lam_rule fun x hm ↦ ?_
    rw [memVal_eq] at hm
    have hm' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m x env) ≤
        A.iExists fun u : dom (WSet.empty hκ : WSet A κ) ↦
          A.prod (val (WSet.empty hκ) u) (eqVal u.1 y) := hm
    have hempty : IsEmpty (dom (WSet.empty hκ : WSet A κ)) := by
      rw [dom_empty]; exact Set.isEmpty_coe_sort.mpr rfl
    have htop : (⨅ u : dom (WSet.empty hκ : WSet A κ),
        A.imp (A.prod (val (WSet.empty hκ) u) (eqVal u.1 y)) ⊥) = ⊤ :=
      (iInf_of_isEmpty _).trans sInf_empty
    have hbot : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m x env) ≤
        A.imp ⊤ ⊥ := by
      simpa only [ImplicativeAlgebra.iExists_def, htop] using hm'.trans (iInf_le _ ⊥)
    exact app_rule hbot le_rfl
  exact existsIntro_rule
    (f := fun β : WSet A κ ↦ (IntFormula.allMem (0 : Fin 1) .falsum).eval A (Fin.snoc ![] β))
    (WSet.empty hκ) hle

/-- Intuitionistic sentence
$\mathbf{Ext} :\equiv \forall x\,\forall y\,(x \subseteq y \wedge y \subseteq x \to x = y)$. -/
def extIntSentence : IntFormula 0 :=
  IntFormula.alls
    (IntFormula.imp
      (IntFormula.and (IntFormula.subset (0 : Fin 2) 1) (IntFormula.subset 1 0))
      (IntFormula.equal (0 : Fin 2) 1))

@[simp]
theorem toBoundedFormula_extIntSentence :
    extIntSentence.toBoundedFormula = extSentence :=
  rfl

/-- **Section 4.2.2 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 312–315)**:
$\mathbf{W} \vDash \mathbf{Ext}$. -/
theorem validInW_extSentence (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    SentenceValidInW A κ extIntSentence := by
  change SentenceValidInW A κ (IntFormula.alls
    (IntFormula.imp
      (IntFormula.and (IntFormula.subset (0 : Fin 2) 1) (IntFormula.subset 1 0))
      (IntFormula.equal (0 : Fin 2) 1)))
  rw [sentenceValidInW_alls_iff]
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  obtain ⟨hfwd1, _⟩ := subset_eval_equiv A (κ := κ)
  obtain ⟨hfwd2, _⟩ :=
    allMem_eval_equiv A (κ := κ) (1 : Fin 2) (.mem (Fin.last 2) (0 : Fin 2).castSucc)
  let c1 : A.carrier := ⨅ p : Fin 2 → WSet A κ,
    A.imp ((IntFormula.subset (0 : Fin 2) 1).eval A p) (subsetVal (p 0) (p 1))
  let c2 : A.carrier := ⨅ p : Fin 2 → WSet A κ,
    A.imp ((IntFormula.subset (1 : Fin 2) 0).eval A p) (subsetVal (p 1) (p 0))
  have hc1 : c1 ∈ A.separator := hfwd1
  have hc2 : c2 ∈ A.separator := by
    have hsub10 : ∀ p : Fin 2 → WSet A κ, subsetVal (p 1) (p 0) =
        A.iForall fun u : dom (p 1) ↦ A.imp (val (p 1) u)
          ((IntFormula.mem (Fin.last 2) (0 : Fin 2).castSucc).eval A (Fin.snoc p u.1)) := by
      intro p; rw [subsetVal_eq]; rfl
    have hc2_eq : c2 = ⨅ p : Fin 2 → WSet A κ,
        A.imp ((IntFormula.subset (1 : Fin 2) 0).eval A p)
          (A.iForall fun u : dom (p 1) ↦ A.imp (val (p 1) u)
            ((IntFormula.mem (Fin.last 2) (0 : Fin 2).castSucc).eval A (Fin.snoc p u.1))) := by
      simp only [c2, hsub10]
    rw [hc2_eq]; exact hfwd2
  let t : LTerm A.carrier :=
    .lam (.app (.app LTerm.pLam
      (.app (.const c1) (.app LTerm.p1Lam (.var 0))))
      (.app (.const c2) (.app LTerm.p2Lam (.var 0))))
  have ht : t.ParamsIn A.separator := by
    simp [t, hc1, hc2, LTerm.isPure_pLam.paramsIn A.separator,
      LTerm.isPure_p1Lam.paramsIn A.separator, LTerm.isPure_p2Lam.paramsIn A.separator]
  refine A.separator_upper (LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator)
    (le_iInf fun α ↦ ?_)
  rw [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_equal]
  refine lam_rule fun x hx ↦ ?_
  rw [eqVal_eq]
  have hf1 : (LTerm.const c1).eval A (fun m ↦ Nat.casesOn m x env) ≤
      A.imp ((IntFormula.subset (0 : Fin 2) 1).eval A α) (subsetVal (α 0) (α 1)) :=
    iInf_le _ α
  have hf2 : (LTerm.const c2).eval A (fun m ↦ Nat.casesOn m x env) ≤
      A.imp ((IntFormula.subset (1 : Fin 2) 0).eval A α) (subsetVal (α 1) (α 0)) :=
    iInf_le _ α
  exact pair_rule (app_rule hf1 (fst_rule hx)) (app_rule hf2 (snd_rule hx))

end EmpExt

/-! ### 2. Pairing (`Pair`), Union (`Union`), and Powerset (`Pow`) (Sections 4.2.3–4.2.5) -/

section PairUnionPow

/-- Cardinality bound `#({α, β}) < lift κ`. -/
theorem mk_pair_lt_lift {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (α β : WSet A κ) :
    #(({α, β} : Set (WSet A κ))) < Cardinal.lift.{u + 1, u} κ := by
  have hle : #(({α, β} : Set (WSet A κ))) ≤ 2 := by
    calc #(({α, β} : Set (WSet A κ)))
        ≤ #({α} : Set (WSet A κ)) + #({β} : Set (WSet A κ)) := Cardinal.mk_union_le _ _
      _ = 1 + 1 := by simp
      _ = 2 := one_add_one_eq_two
  have hfin : (2 : Cardinal.{u + 1}) < Cardinal.lift.{u + 1, u} κ := by
    have h2 : (2 : Cardinal.{u}) < κ := (Cardinal.natCast_lt_aleph0.{u} (n := 2)).trans hκ.aleph0_lt
    have h2' : Cardinal.lift.{u + 1, u} (2 : Cardinal.{u}) < Cardinal.lift.{u + 1, u} κ :=
      Cardinal.lift_lt.mpr h2
    simpa using h2'
  exact hle.trans_lt hfin

/-- The unordered pair $\eta_{\alpha,\beta} \in \mathbf{W}$ with domain $\{\alpha, \beta\}$ and
constant value $\top$ (Section 4.2.3, line 318). -/
noncomputable def pairW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (α β : WSet A κ) : WSet A κ :=
  mkW hκ hA {α, β} (mk_pair_lt_lift hκ α β) (fun _ ↦ ⊤)

/-- Intuitionistic sentence
$\mathbf{Pair} :\equiv \forall x\,\forall y\,\exists z\,(x \in z \wedge y \in z)$. -/
def pairIntSentence : IntFormula 0 :=
  IntFormula.alls
    (IntFormula.ex
      (IntFormula.and (IntFormula.mem (0 : Fin 3) 2) (IntFormula.mem 1 2)))

@[simp]
theorem toBoundedFormula_pairIntSentence :
    pairIntSentence.toBoundedFormula = pairSentence :=
  rfl

/-- **Section 4.2.3 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 316–322)**:
$\mathbf{W} \vDash \mathbf{Pair}$. -/
theorem validInW_pairSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) :
    SentenceValidInW A κ pairIntSentence := by
  change SentenceValidInW A κ (IntFormula.alls
    (IntFormula.ex
      (IntFormula.and (IntFormula.mem (0 : Fin 3) 2) (IntFormula.mem 1 2))))
  rw [sentenceValidInW_alls_iff]
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  let cP : A.carrier := (LTerm.pLam : LTerm A.carrier).eval A env
  let qPair : LTerm A.carrier := .app (.app (.const cP) (.const ⊤)) (.const (rhoComb A))
  let qTerm : LTerm A.carrier := .lam (.app (.var 0) (qPair.shift 0))
  let body : LTerm A.carrier := .app (.app (.const cP) qTerm) qTerm
  let realizer : LTerm A.carrier := .lam (.app (.var 0) (body.shift 0))
  have hr : realizer.ParamsIn A.separator := by
    have hp : cP ∈ A.separator :=
      LTerm.isPure_pLam.eval_mem_separator fun _ ↦ A.iComb_mem_separator
    simp [realizer, body, qTerm, qPair, hp, A.separator_upper A.iComb_mem_separator le_top,
      rhoComb_mem_separator A]
  refine A.separator_upper (LTerm.eval_mem_separator hr fun _ ↦ A.iComb_mem_separator) ?_
  refine le_iInf fun α ↦ ?_
  rw [IntFormula.eval_ex]
  let η : WSet A κ := pairW hκ hA (α 0) (α 1)
  have hmem0 : (qTerm : LTerm A.carrier).eval A env ≤ memVal (α 0) η := by
    rw [memVal_eq]
    have hdom0 : α 0 ∈ dom η := by dsimp only [η, pairW]; rw [dom_mkW]; simp
    have hval0 : val η ⟨α 0, hdom0⟩ = ⊤ :=
      val_mkW hκ hA {α 0, α 1} (mk_pair_lt_lift hκ (α 0) (α 1)) (fun _ ↦ ⊤) (α 0) (by simp) hdom0
    have hp0 : ∀ e : ℕ → A.carrier, (qPair.shift 0).eval A e ≤
        A.prod (val η ⟨α 0, hdom0⟩) (eqVal (α 0) (α 0)) := by
      intro e
      rw [hval0]
      simpa only [qPair, cP, LTerm.shift_app, LTerm.shift_const, LTerm.eval_app,
        LTerm.eval_const] using
        pair_rule (t := .const ⊤) (s := .const (rhoComb A)) (env := env)
          (le_top : (LTerm.const (⊤ : A.carrier)).eval A env ≤ ⊤)
          ((rhoComb_le_eqVal A κ).trans (iInf_le _ (α 0)))
    exact existsIntro_rule ⟨α 0, hdom0⟩ (hp0 _)
  have hmem1 : (qTerm : LTerm A.carrier).eval A env ≤ memVal (α 1) η := by
    rw [memVal_eq]
    have hdom1 : α 1 ∈ dom η := by dsimp only [η, pairW]; rw [dom_mkW]; simp
    have hval1 : val η ⟨α 1, hdom1⟩ = ⊤ :=
      val_mkW hκ hA {α 0, α 1} (mk_pair_lt_lift hκ (α 0) (α 1)) (fun _ ↦ ⊤) (α 1) (by simp) hdom1
    have hp1 : ∀ e : ℕ → A.carrier, (qPair.shift 0).eval A e ≤
        A.prod (val η ⟨α 1, hdom1⟩) (eqVal (α 1) (α 1)) := by
      intro e
      rw [hval1]
      simpa only [qPair, cP, LTerm.shift_app, LTerm.shift_const, LTerm.eval_app,
        LTerm.eval_const] using
        pair_rule (t := .const ⊤) (s := .const (rhoComb A)) (env := env)
          (le_top : (LTerm.const (⊤ : A.carrier)).eval A env ≤ ⊤)
          ((rhoComb_le_eqVal A κ).trans (iInf_le _ (α 1)))
    exact existsIntro_rule ⟨α 1, hdom1⟩ (hp1 _)
  have hboth : body.eval A env ≤
      (IntFormula.and (IntFormula.mem (0 : Fin 3) 2) (IntFormula.mem 1 2)).eval A
        (Fin.snoc α η) := by
    simp only [IntFormula.eval_and, IntFormula.eval_mem]
    exact pair_rule hmem0 hmem1
  exact existsIntro_rule η hboth

/-- Cardinality bound `#(⋃ u : dom α, dom u.1) < lift κ`. -/
theorem mk_iUnion_dom_lt_lift {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (α : WSet A κ) :
    #(⋃ u : dom α, dom u.1) < Cardinal.lift.{u + 1, u} κ := by
  let f : (⋃ u : dom α, dom u.1) → wStage A α.1.rank := fun w ↦
    ⟨w.1.1, by
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp w.2
      have hw_rk : w.1.1.rank < u.1.1.rank := rank_lt_of_mem_dom hu
      have hu_rk : u.1.1.rank < α.1.rank := rank_lt_of_mem_dom u.2
      exact wStage_mono A (Order.add_one_le_iff.mpr (hw_rk.trans hu_rk))
        (w.1.mem_wStage_succ_rank hκ)⟩
  have hf : Function.Injective f := fun w₁ w₂ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : wStage A α.1.rank ↦ x.1) h))
  exact (Cardinal.mk_le_of_injective hf).trans_lt
    (mk_wStage_lt hκ hA (α.rank_lt_ord hκ hA))

/-- The union set $\zeta_\alpha \in \mathbf{W}$ with domain $\bigcup_{u \in \partial_0(\alpha)}
\partial_0(u)$ and constant value $\top$ (Section 4.2.4, line 327). -/
noncomputable def unionW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (α : WSet A κ) : WSet A κ :=
  mkW hκ hA (⋃ u : dom α, dom u.1) (mk_iUnion_dom_lt_lift hκ hA α) (fun _ ↦ ⊤)

/-- Intuitionistic sentence
$\mathbf{Union} :\equiv \forall x\,\exists u\,\forall y \in x\,\forall z \in y\,(z \in u)$. -/
def unionIntSentence : IntFormula 0 :=
  IntFormula.alls
    (IntFormula.ex
      (IntFormula.allMem (0 : Fin 2)
        (IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1))))

@[simp]
theorem toBoundedFormula_unionIntSentence :
    unionIntSentence.toBoundedFormula = unionSentence :=
  rfl

/-- **Section 4.2.4 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 324–335)**:
$\mathbf{W} \vDash \mathbf{Union}$. -/
theorem validInW_unionSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) :
    SentenceValidInW A κ unionIntSentence := by
  change SentenceValidInW A κ (IntFormula.alls
    (IntFormula.ex
      (IntFormula.allMem (0 : Fin 2)
        (IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1)))))
  rw [sentenceValidInW_alls_iff]
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  obtain ⟨_, hbwd1⟩ := allMem_eval_equiv A (κ := κ) (0 : Fin 2)
    (IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1))
  obtain ⟨_, hbwd2⟩ := allMem_eval_equiv A (κ := κ) (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1)
  let c1 : A.carrier := ⨅ β : Fin 2 → WSet A κ,
    A.imp (A.iForall fun u : dom (β 0) ↦
      A.imp (val (β 0) u) ((IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1)).eval A
        (Fin.snoc β u.1)))
      ((IntFormula.allMem (0 : Fin 2)
        (IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1))).eval A β)
  let c2 : A.carrier := ⨅ β : Fin 3 → WSet A κ,
    A.imp (A.iForall fun w : dom (β 2) ↦
      A.imp (val (β 2) w) ((IntFormula.mem (3 : Fin 4) 1).eval A (Fin.snoc β w.1)))
      ((IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1)).eval A β)
  have hc1 : c1 ∈ A.separator := hbwd1
  have hc2 : c2 ∈ A.separator := hbwd2
  let cP : A.carrier := (LTerm.pLam : LTerm A.carrier).eval A env
  let qPair : LTerm A.carrier := .app (.app (.const cP) (.const ⊤)) (.const (rhoComb A))
  let memTerm : LTerm A.carrier := .lam (.app (.var 0) (qPair.shift 0))
  let b2 : LTerm A.carrier := .const c2
  let b1 : LTerm A.carrier := .const c1
  let inner : LTerm A.carrier :=
    .app b1 (.lam (.app b2 (.lam memTerm)))
  let realizer : LTerm A.carrier := .lam (.app (.var 0) (inner.shift 0))
  have hr : realizer.ParamsIn A.separator := by
    have hp : cP ∈ A.separator :=
      LTerm.isPure_pLam.eval_mem_separator fun _ ↦ A.iComb_mem_separator
    simp [realizer, inner, b1, b2, memTerm, qPair, hc1, hc2, hp,
      A.separator_upper A.iComb_mem_separator le_top, rhoComb_mem_separator A]
  refine A.separator_upper (LTerm.eval_mem_separator hr fun _ ↦ A.iComb_mem_separator) ?_
  refine le_iInf fun α ↦ ?_
  rw [IntFormula.eval_ex]
  let ζ : WSet A κ := unionW hκ hA (α 0)
  have h1 : b1.eval A env ≤
      A.imp
        (A.iForall fun u : dom (α 0) ↦
          A.imp (val (α 0) u)
            ((IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1)).eval A
              (Fin.snoc (Fin.snoc α ζ) u.1)))
        ((IntFormula.allMem (0 : Fin 2)
          (IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1))).eval A
          (Fin.snoc α ζ)) :=
    iInf_le (fun β : Fin 2 → WSet A κ ↦
      A.imp (A.iForall fun u : dom (β 0) ↦
        A.imp (val (β 0) u) ((IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1)).eval A
          (Fin.snoc β u.1)))
        ((IntFormula.allMem (0 : Fin 2)
          (IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1))).eval A β))
      (Fin.snoc α ζ)
  refine existsIntro_rule ζ (app_rule h1 (forallIntro_rule fun u ↦ lam_rule fun _ _ ↦ ?_))
  have h2 : ∀ e : ℕ → A.carrier, b2.eval A e ≤
      A.imp
        (A.iForall fun w : dom u.1 ↦
          A.imp (val u.1 w)
            ((IntFormula.mem (3 : Fin 4) 1).eval A
              (Fin.snoc (Fin.snoc (Fin.snoc α ζ) u.1) w.1)))
        ((IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1)).eval A
          (Fin.snoc (Fin.snoc α ζ) u.1)) := fun _ ↦
    iInf_le (fun β : Fin 3 → WSet A κ ↦
      A.imp (A.iForall fun w : dom (β 2) ↦
        A.imp (val (β 2) w) ((IntFormula.mem (3 : Fin 4) 1).eval A (Fin.snoc β w.1)))
        ((IntFormula.allMem (2 : Fin 3) (IntFormula.mem (3 : Fin 4) 1)).eval A β))
      (Fin.snoc (Fin.snoc α ζ) u.1)
  refine app_rule (h2 _) (forallIntro_rule fun w ↦ lam_rule fun _ _ ↦ ?_)
  simp only [IntFormula.eval_mem]
  rw [memVal_eq]
  have hw_in : w.1 ∈ ⋃ u : dom (α 0), dom u.1 := Set.mem_iUnion.mpr ⟨u, w.2⟩
  have hw_dom : w.1 ∈ dom ζ := by dsimp only [ζ, unionW]; rw [dom_mkW]; exact hw_in
  have hw_val : val ζ ⟨w.1, hw_dom⟩ = ⊤ :=
    val_mkW hκ hA _ (mk_iUnion_dom_lt_lift hκ hA (α 0)) (fun _ ↦ ⊤) w.1 hw_in hw_dom
  have hp : ∀ e : ℕ → A.carrier,
      (qPair.shift 0).eval A e ≤ A.prod (val ζ ⟨w.1, hw_dom⟩) (eqVal w.1 w.1) := by
    intro e
    rw [hw_val]
    simpa only [qPair, cP, LTerm.shift_app, LTerm.shift_const, LTerm.eval_app,
      LTerm.eval_const] using
      pair_rule (t := .const ⊤) (s := .const (rhoComb A)) (env := env)
        (le_top : (LTerm.const (⊤ : A.carrier)).eval A env ≤ ⊤)
        ((rhoComb_le_eqVal A κ).trans (iInf_le _ w.1))
  exact existsIntro_rule ⟨w.1, hw_dom⟩ (hp _)

/-- Cardinality bound on the range of functions `dom α → A.carrier` below `lift κ`. -/
theorem mk_powSet_lt_lift {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (α : WSet A κ) :
    #(Set.range (fun f : dom α → A.carrier ↦ mkW hκ hA (dom α) (mk_dom_lt hκ hA α) f)) <
      Cardinal.lift.{u + 1, u} κ := by
  obtain ⟨μ, hμ_lt, hμ_eq⟩ := Cardinal.lt_lift_iff.mp (mk_dom_lt hκ hA α)
  have hfunc : #(dom α → A.carrier) = Cardinal.lift.{u + 1, u} ((#A) ^ μ) := by
    rw [Cardinal.mk_arrow, ← hμ_eq, Cardinal.lift_lift, ← Cardinal.lift_power]
  have hpow_lt : (#A) ^ μ < κ := by
    let ν := max #A μ
    have hν : ν < κ := max_lt hA hμ_lt
    have hle1 : (#A) ^ μ ≤ ((2 : Cardinal.{u}) ^ ν) ^ μ :=
      Cardinal.power_le_power_right ((le_max_left _ _).trans (Cardinal.cantor ν).le)
    have hle2 : ((2 : Cardinal.{u}) ^ ν) ^ μ ≤ ((2 : Cardinal.{u}) ^ ν) ^ ν :=
      Cardinal.power_le_power_left (Cardinal.power_pos _ zero_lt_two).ne' (le_max_right _ _)
    have hle3 : ((2 : Cardinal.{u}) ^ ν) ^ ν = (2 : Cardinal.{u}) ^ (ν * ν) :=
      (Cardinal.power_mul (a := 2) (b := ν) (c := ν)).symm
    have hνν : ν * ν < κ := Cardinal.mul_lt_of_lt hκ.aleph0_lt.le hν hν
    exact ((hle1.trans hle2).trans_eq hle3).trans_lt (hκ.isStrongLimit.2 hνν)
  calc #(Set.range (fun f : dom α → A.carrier ↦ mkW hκ hA (dom α) (mk_dom_lt hκ hA α) f))
      ≤ #(dom α → A.carrier) := Cardinal.mk_range_le
    _ = Cardinal.lift.{u + 1, u} ((#A) ^ μ) := hfunc
    _ < Cardinal.lift.{u + 1, u} κ := (Cardinal.lift_lt (a := (#A) ^ μ) (b := κ)).mpr hpow_lt

/-- The powerset $\pi_\alpha \in \mathbf{W}$ having domain $\{ \mathrm{mkW}(\partial_0(\alpha), f)
\mid f : \partial_0(\alpha) \to A \}$ and constant value $\top$ (Section 4.2.5, line 339). -/
noncomputable def powW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (α : WSet A κ) : WSet A κ :=
  mkW hκ hA
    (Set.range (fun f : dom α → A.carrier ↦ mkW hκ hA (dom α) (mk_dom_lt hκ hA α) f))
    (mk_powSet_lt_lift hκ hA α) (fun _ ↦ ⊤)

/-- The canonical restriction $\gamma_\alpha \in \mathbf{W}$ of $\gamma$ to $\partial_0(\alpha)$
defined by $\gamma_\alpha(u) := (u \in_{\mathbf{W}} \alpha) \times (u \in_{\mathbf{W}} \gamma)$
for $u \in \partial_0(\alpha)$ (Section 4.2.5, line 339). -/
noncomputable def restrictSetW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (α γ : WSet A κ) : WSet A κ :=
  mkW hκ hA (dom α) (mk_dom_lt hκ hA α) (fun u ↦ A.prod (memVal u.1 α) (memVal u.1 γ))

/-- Intuitionistic sentence
$\mathbf{Pow} :\equiv \forall x\,\exists z\,\forall y\,(y \subseteq x \to y \in z)$. -/
def powIntSentence : IntFormula 0 :=
  IntFormula.alls
    (IntFormula.ex
      (IntFormula.all
        (IntFormula.imp (IntFormula.subset (2 : Fin 3) 0)
          (IntFormula.mem (2 : Fin 3) 1))))

@[simp]
theorem toBoundedFormula_powIntSentence :
    powIntSentence.toBoundedFormula = powSentence :=
  rfl

private noncomputable def powSub1Term (A : ImplicativeAlgebra.{u}) (cSub : A.carrier) :
    LTerm A.carrier :=
  let ex1 : LTerm A.carrier :=
    .lam (.app (.var 0)
      ((.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 0)))
        (.const (rhoComb A)) : LTerm A.carrier).shift 0))
  let ex2 : LTerm A.carrier :=
    .lam (.app (.var 0)
      ((.app (.app LTerm.pLam (.var 1))
        (.app (.const (sigmaComb A)) (.app LTerm.p2Lam (.var 0))) : LTerm A.carrier).shift 0))
  let rTerm : LTerm A.carrier :=
    .app (.app LTerm.pLam (.app (.app LTerm.pLam ex1) ex2)) (.app LTerm.p2Lam (.var 0))
  .lam (.app (.app (.app (.const cSub) (.var 1)) (.var 0))
    (.lam (.lam (.app (.var 0) (rTerm.shift 0)))))

private noncomputable def powEqPairTerm (A : ImplicativeAlgebra.{u}) (cSub : A.carrier) :
    LTerm A.carrier :=
  let sub2 : LTerm A.carrier := .lam (.app LTerm.p2Lam (.var 0))
  .app (.app LTerm.pLam (.const ⊤))
    (.app (.app LTerm.pLam sub2) (powSub1Term A cSub))

private theorem powSub1Term_paramsIn (A : ImplicativeAlgebra.{u}) {cSub : A.carrier}
    (hcSub : cSub ∈ A.separator) :
    (powSub1Term A cSub).ParamsIn A.separator := by
  simp [powSub1Term, hcSub, rhoComb_mem_separator A, sigmaComb_mem_separator A]

private theorem powEqPairTerm_paramsIn (A : ImplicativeAlgebra.{u}) {cSub : A.carrier}
    (hcSub : cSub ∈ A.separator) :
    (powEqPairTerm A cSub).ParamsIn A.separator := by
  have htop : (⊤ : A.carrier) ∈ A.separator :=
    A.separator_upper A.iComb_mem_separator le_top
  have hp : (LTerm.pLam : LTerm A.carrier).IsPure := LTerm.isPure_pLam
  have hp2 : (LTerm.p2Lam : LTerm A.carrier).IsPure := LTerm.isPure_p2Lam
  simp [powEqPairTerm, hp.paramsIn, hp2.paramsIn, htop, powSub1Term_paramsIn A hcSub]

/-- **Section 4.2.5 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 336–363)**:
$\mathbf{W} \vDash \mathbf{Pow}$. -/
theorem validInW_powSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) :
    SentenceValidInW A κ powIntSentence := by
  change SentenceValidInW A κ (IntFormula.alls
    (IntFormula.ex
      (IntFormula.all
        (IntFormula.imp (IntFormula.subset (2 : Fin 3) 0)
          (IntFormula.mem (2 : Fin 3) 1)))))
  rw [sentenceValidInW_alls_iff]
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  obtain ⟨hfwdSub, _⟩ :=
    allMem_eval_equiv A (κ := κ) (2 : Fin 3) (.mem (Fin.last 3) (0 : Fin 3).castSucc)
  let subFam : (Fin 3 → WSet A κ) → A.carrier := fun β ↦
    A.imp ((IntFormula.subset (2 : Fin 3) 0).eval A β)
      (A.iForall fun u : dom (β 2) ↦
        A.imp (val (β 2) u) ((IntFormula.mem (Fin.last 3) (0 : Fin 3).castSucc).eval A
          (Fin.snoc β u.1)))
  let cSub : A.carrier := ⨅ β : Fin 3 → WSet A κ, subFam β
  have hcSub : cSub ∈ A.separator := hfwdSub
  let ex1 : LTerm A.carrier :=
    .lam (.app (.var 0)
      ((.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 0)))
        (.const (rhoComb A)) : LTerm A.carrier).shift 0))
  let ex2 : LTerm A.carrier :=
    .lam (.app (.var 0)
      ((.app (.app LTerm.pLam (.var 1))
        (.app (.const (sigmaComb A)) (.app LTerm.p2Lam (.var 0))) : LTerm A.carrier).shift 0))
  let rTerm : LTerm A.carrier :=
    .app (.app LTerm.pLam (.app (.app LTerm.pLam ex1) ex2)) (.app LTerm.p2Lam (.var 0))
  let sub2 : LTerm A.carrier := .lam (.app LTerm.p2Lam (.var 0))
  let inPow : LTerm A.carrier := .lam (.lam (.app (.var 0) ((powEqPairTerm A cSub).shift 0)))
  let realizer : LTerm A.carrier := .lam (.app (.var 0) (inPow.shift 0))
  have hr : realizer.ParamsIn A.separator := by
    have hv : (powEqPairTerm A cSub).ParamsIn A.separator := powEqPairTerm_paramsIn A hcSub
    have hv2 : ((powEqPairTerm A cSub).shift 0).ParamsIn A.separator := hv.shift 0
    have hv2' : (((powEqPairTerm A cSub).shift 0).shift 2).ParamsIn A.separator := hv2.shift 2
    simp [realizer, inPow, hv2']
  refine A.separator_upper (LTerm.eval_mem_separator hr fun _ ↦ A.iComb_mem_separator) ?_
  refine le_iInf fun α ↦ ?_
  rw [IntFormula.eval_ex]
  let π : WSet A κ := powW hκ hA (α 0)
  refine existsIntro_rule π ?_
  rw [IntFormula.eval_all]
  refine forallIntro_rule fun γ ↦ ?_
  change _ ≤ A.imp ((IntFormula.subset (2 : Fin 3) 0).eval A (Fin.snoc (Fin.snoc α π) γ))
    (memVal γ π)
  refine lam_rule fun x hx ↦ ?_
  let γα : WSet A κ := restrictSetW hκ hA (α 0) γ
  have hmem_γα : γα ∈ Set.range (fun f : dom (α 0) → A.carrier ↦
      mkW hκ hA (dom (α 0)) (mk_dom_lt hκ hA (α 0)) f) :=
    ⟨fun u ↦ A.prod (memVal u.1 (α 0)) (memVal u.1 γ), rfl⟩
  have hdom_γα : γα ∈ dom π := by
    dsimp only [π, powW]; rw [dom_mkW]; exact hmem_γα
  have hval_γα : val π ⟨γα, hdom_γα⟩ = ⊤ :=
    val_mkW hκ hA _ (mk_powSet_lt_lift hκ hA (α 0)) (fun _ ↦ ⊤) γα hmem_γα hdom_γα
  let env1 : ℕ → A.carrier := fun m ↦ Nat.casesOn m x env
  have hsub1 : (powSub1Term A cSub).eval A env1 ≤ subsetVal γ γα := by
    dsimp only [powSub1Term]
    rw [subsetVal_eq]
    refine forallIntro_rule fun u ↦ lam_rule fun y hy ↦ ?_
    let env2 : ℕ → A.carrier := fun m ↦ Nat.casesOn m y env1
    have hx2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤
        (IntFormula.subset (2 : Fin 3) 0).eval A (Fin.snoc (Fin.snoc α π) γ) := by
      rw [LTerm.eval_var]; exact hx
    have hy2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ val γ u := hy
    have hsub_u : ((LTerm.const cSub).app (.var 1)).eval A env2 ≤
        subsetVal γ (α 0) := by
      have hf : (LTerm.const cSub).eval A env2 ≤ subFam (Fin.snoc (Fin.snoc α π) γ) :=
        iInf_le subFam (Fin.snoc (Fin.snoc α π) γ)
      dsimp only [subFam] at hf
      simp only [IntFormula.eval_mem, Fin.snoc_last, Fin.snoc_castSucc] at hf
      rw [← subsetVal_eq] at hf
      exact app_rule (t := .const cSub) (s := .var 1) hf hx2
    rw [subsetVal_eq] at hsub_u
    have hmem_α : (((LTerm.const cSub).app (.var 1)).app (.var 0)).eval A env2 ≤
        memVal u.1 (α 0) :=
      app_rule (forallElim_rule hsub_u u) hy2
    rw [memVal_eq] at hmem_α ⊢
    change (((LTerm.const cSub).app (.var 1)).app (.var 0)).eval A env2 ≤ _ at hmem_α
    change ((((LTerm.const cSub).app (.var 1)).app (.var 0)).app
        (.lam (.lam (.app (.var 0) (rTerm.shift 0))))).eval A env2 ≤
      A.iExists fun w : dom γα ↦ A.prod (val γα w) (eqVal w.1 u.1)
    refine existsElim_rule (env := env2) hmem_α fun v z hz ↦ ?_
    let env3 : ℕ → A.carrier := fun m ↦ Nat.casesOn m z env2
    have hy3 : (LTerm.var 1 : LTerm A.carrier).eval A env3 ≤ val γ u := by
      rw [LTerm.eval_var]; exact hy
    have hz3 : (LTerm.var 0 : LTerm A.carrier).eval A env3 ≤
        A.prod (val (α 0) v) (eqVal v.1 u.1) := hz
    have hv_dom : v.1 ∈ dom γα := by dsimp only [γα, restrictSetW]; rw [dom_mkW]; exact v.2
    have hv_val : val γα ⟨v.1, hv_dom⟩ = A.prod (memVal v.1 (α 0)) (memVal v.1 γ) :=
      val_mkW hκ hA (dom (α 0)) (mk_dom_lt hκ hA (α 0)) _ v.1 v.2 hv_dom
    have hrho_v : (LTerm.const (rhoComb A) : LTerm A.carrier).eval A env3 ≤ eqVal v.1 v.1 :=
      (rhoComb_le_eqVal A κ).trans (iInf_le _ v.1)
    have hmem_vα : ex1.eval A env3 ≤ memVal v.1 (α 0) := by
      rw [memVal_eq]
      exact existsIntro_rule
        (f := fun w : dom (α 0) ↦ A.prod (val (α 0) w) (eqVal w.1 v.1)) v
        (pair_rule (fst_rule hz3) hrho_v)
    have hsig_uv : (LTerm.app (.const (sigmaComb A)) (.app LTerm.p2Lam (.var 0)) :
        LTerm A.carrier).eval A env3 ≤ eqVal u.1 v.1 :=
      app_rule ((sigmaComb_le_eqVal_symm A κ).trans ((iInf_le _ v.1).trans (iInf_le _ u.1)))
        (snd_rule hz3)
    have hmem_vγ : ex2.eval A env3 ≤ memVal v.1 γ := by
      rw [memVal_eq]
      exact existsIntro_rule
        (f := fun w : dom γ ↦ A.prod (val γ w) (eqVal w.1 v.1)) u
        (pair_rule hy3 hsig_uv)
    have hpair_v : rTerm.eval A env3 ≤
        A.prod (val γα ⟨v.1, hv_dom⟩) (eqVal v.1 u.1) := by
      rw [hv_val]
      exact pair_rule (pair_rule hmem_vα hmem_vγ) (snd_rule hz3)
    change LTerm.eval A env3 ((LTerm.var 0).app (LTerm.shift 0 rTerm)).lam ≤
      A.iExists fun w : dom γα ↦ A.prod (val γα w) (eqVal w.1 u.1)
    exact existsIntro_rule (t := rTerm) (env := env3)
      (f := fun w : dom γα ↦ A.prod (val γα w) (eqVal w.1 u.1)) ⟨v.1, hv_dom⟩ hpair_v
  have hsub2 : sub2.eval A env1 ≤ subsetVal γα γ := by
    rw [subsetVal_eq]
    refine forallIntro_rule fun v ↦ lam_rule fun z hz ↦ ?_
    have hv_dom : v.1 ∈ dom (α 0) := by
      have hv' : v.1 ∈ dom (restrictSetW hκ hA (α 0) γ) := v.2
      rwa [restrictSetW, dom_mkW] at hv'
    have hv_val : val γα v = A.prod (memVal v.1 (α 0)) (memVal v.1 γ) :=
      val_mkW hκ hA (dom (α 0)) (mk_dom_lt hκ hA (α 0)) _ v.1 hv_dom v.2
    have hz' : (LTerm.var 0 : LTerm A.carrier).eval A
        (fun m ↦ Nat.casesOn m z env1) ≤ A.prod (memVal v.1 (α 0)) (memVal v.1 γ) := by
      rw [← hv_val]; exact hz
    exact snd_rule hz'
  rw [memVal_eq]
  refine existsIntro_rule (t := powEqPairTerm A cSub) (env := env1)
    (f := fun u : dom π ↦ A.prod (val π u) (eqVal u.1 γ)) (⟨γα, hdom_γα⟩ : dom π) ?_
  rw [hval_γα]
  dsimp only [powEqPairTerm]
  rw [eqVal_eq]
  exact pair_rule le_top (pair_rule hsub2 hsub1)

/-- Cardinality bound `#(dom α ∪ dom γ) < lift κ`. -/
theorem mk_union_dom_lt_lift {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (α γ : WSet A κ) :
    #(dom α ∪ dom γ : Set (WSet A κ)) < Cardinal.lift.{u + 1, u} κ := by
  have hle : (ℵ₀ : Cardinal.{u + 1}) ≤ Cardinal.lift.{u + 1, u} κ := by
    rw [← Cardinal.lift_aleph0.{u + 1, u}]
    exact Cardinal.lift_le.mpr hκ.aleph0_lt.le
  exact (Cardinal.mk_union_le (dom α) (dom γ)).trans_lt
    (Cardinal.add_lt_of_lt hle (mk_dom_lt hκ hA α) (mk_dom_lt hκ hA γ))

/-- The unadjusted union-domain candidate from Section 4.2.5 (line 339 of `arXiv:2301.11740v1`)
having domain $\partial_0(\alpha) \cup \partial_0(\gamma)$ and values
$(u \in_{\mathbf{W}} \alpha) \times (u \in_{\mathbf{W}} \gamma)$. -/
noncomputable def unionRestrictSetW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (α γ : WSet A κ) : WSet A κ :=
  mkW hκ hA (dom α ∪ dom γ) (mk_union_dom_lt_lift hκ hA α γ)
    (fun u ↦ A.prod (memVal u.1 α) (memVal u.1 γ))

/-- **Counterexample to Section 4.2.5 line 339 (`arXiv:2301.11740v1`)**: for every implicative
algebra $\mathbb{A}$ and strongly inaccessible $\kappa > |\mathbb{A}|$, taking $\alpha =
\mathrm{empty}$ and $\gamma$ with domain $\{\alpha\}$ and constant value $\bot$ yields
$(\gamma \subseteq_{\mathbf{W}} \alpha) \in \Sigma$, yet
`unionRestrictSetW hκ hA α γ ∉ dom (powW hκ hA α)`. -/
theorem exists_unionRestrictSetW_not_mem_dom_powW {A : ImplicativeAlgebra.{u}}
    {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) (hA : #A < κ) :
    ∃ α γ : WSet A κ, subsetVal γ α ∈ A.separator ∧
      unionRestrictSetW hκ hA α γ ∉ dom (powW hκ hA α) := by
  let α : WSet A κ := WSet.empty hκ
  have h1 : #({α} : Set (WSet A κ)) < Cardinal.lift.{u + 1, u} κ := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_lift_iff.mpr ((Cardinal.natCast_lt_aleph0 (n := 1)).trans hκ.aleph0_lt)
  let γ : WSet A κ := mkW hκ hA {α} h1 (fun _ ↦ ⊥)
  refine ⟨α, γ, ?_, ?_⟩
  · refine A.separator_upper A.iComb_mem_separator ?_
    rw [subsetVal_eq, ImplicativeAlgebra.iForall_def]
    refine le_iInf fun u ↦ ?_
    have hu_mem : u.1 ∈ ({α} : Set (WSet A κ)) := by simpa [γ] using u.2
    have hvu : val γ u = ⊥ := val_mkW hκ hA {α} h1 (fun _ ↦ ⊥) u.1 hu_mem u.2
    rw [hvu]
    have hid : A.iComb ≤ A.imp (memVal u.1 α) (memVal u.1 α) :=
      (A.app_le_iff A.iComb _ _).mp (A.iComb_app_le _)
    exact hid.trans (A.imp_antitone_left bot_le)
  · intro hmem
    dsimp only [powW] at hmem
    rw [dom_mkW] at hmem
    rcases hmem with ⟨f, hf⟩
    have hdom := congrArg dom hf
    rw [dom_mkW, unionRestrictSetW, dom_mkW, dom_empty, Set.empty_union] at hdom
    have hα_in : α ∈ dom γ := by simp [γ]
    rw [← hdom] at hα_in
    cases hα_in

/-- Concrete specialization of `exists_unionRestrictSetW_not_mem_dom_powW` on the two-element
Boolean frame `ImplicativeAlgebra.ofFrame Bool`. -/
theorem exists_unionRestrictSetW_not_mem_dom_powW_ofFrame_bool {κ : Cardinal.{0}}
    (hκ : κ.IsInaccessible) :
    let A := ImplicativeAlgebra.ofFrame Bool
    ∃ (hA : #A < κ) (α γ : WSet A κ), subsetVal γ α ∈ A.separator ∧
      unionRestrictSetW hκ hA α γ ∉ dom (powW hκ hA α) := by
  have hA : #(ImplicativeAlgebra.ofFrame Bool) < κ := by
    change #Bool < κ
    have h2 : (2 : Cardinal.{0}) < κ := (Cardinal.natCast_lt_aleph0 (n := 2)).trans hκ.aleph0_lt
    simpa using h2
  obtain ⟨α, γ, hsub, hnot⟩ := exists_unionRestrictSetW_not_mem_dom_powW hκ hA
  exact ⟨hA, α, γ, hsub, hnot⟩

end PairUnionPow

end Papers.arxiv_2301_11740
