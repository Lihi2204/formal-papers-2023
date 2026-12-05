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

public import Papers.arxiv_2301_11740.AxiomsBasic
public import Papers.arxiv_2301_11740.AxiomsInfinity

/-!
# Separation, $\in$-Induction, Collection, and Classical $\mathbf{ZF}$ Equivalence

This module formalizes Sections 4.2.7–4.2.9 and the classicality criterion of Section 5 of
Samuele Maschio, *Implicative models of intuitionistic set theory* (`arXiv:2301.11740v1`):

- **Section 4.2.7 (Separation)**: `sepW` ($\alpha_\varphi^{\underline{\omega}}$),
  `sepIntSentence`, and `validInW_sepSentence` ($\mathbf{W} \vDash \mathbf{Sep}_\varphi$).
- **Section 4.2.8 ($\in$-Induction)**: `memIndIntSentence` and `validInW_memIndSentence`
  ($\mathbf{W} \vDash \mathbf{\in\textrm{-}Ind}_\varphi$) via the Turing fixpoint combinator
  $\mathbf{h} := \mathbf{y}(\lambda h.\lambda x.\,x(\lambda y.\,hx))$.
- **Section 4.2.9 (Collection)**: `colIntSentence` and `validInW_colSentence`
  ($\mathbf{W} \vDash \mathbf{Col}_\varphi$) via regularity of $\kappa$ over the ordinal
  hierarchy $W_\eta^{\mathbb{A}}$ (`wStage`).
- **Full $\mathbf{IZF}$ Soundness & Classical $\mathbf{ZF}$ Equivalence**: `IntIZFAxiom`,
  `intIZFTheory`, `validInW_intIZFTheory`, `ofBoundedFormula`, `validInW_dne`, `validInW_lem`,
  `validInW_dneSentence`, `lemIntSentence`, `validInW_lemIntSentence`, and
  `validInW_izfTheory_of_isClassical`.

## Source correspondence

Corresponds to `IMPLICATIVESETMODELversionesemplificata.tex`
(`arXiv:2301.11740v1`):

- **Section 4.2.7 (Separation, lines 384–395)**: `sepW`, `sepIntSentence`,
  `validInW_sepSentence`.
- **Section 4.2.8 ($\in$-Induction, lines 397–414)**: `memIndIntSentence`,
  `validInW_memIndSentence`.
- **Section 4.2.9 (Collection, lines 425–432)**: `colIntSentence`, `validInW_colSentence`.
- **Sections 4.2 & 5 (lines 307–446)**: `IntIZFAxiom`, `intIZFTheory`, `validInW_intIZFTheory`,
  `validInW_dne`, `validInW_lem`, `validInW_dneSentence`, `lemIntSentence`,
  `validInW_lemIntSentence`, `validInW_izfTheory_of_isClassical`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2301_11740

open CategoryTheory FirstOrder FirstOrder.Language
open scoped Cardinal

section Separation

open ImplicativeAlgebra

/-- The separated $\mathbb{A}$-valued set $\alpha_\varphi^{\underline{\omega}} \in \mathbf{W}$
with domain $\partial_0(\alpha)$ and values
$\alpha_\varphi^{\underline{\omega}}(u) := \alpha(u) \times \|\varphi[\underline{w},x,z]\|
(\underline{\omega}, \alpha, u)$ (Section 4.2.7, line 389). -/
noncomputable def sepW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {n : ℕ}
    (φ : IntFormula (n + 2)) (ω : Fin n → WSet A κ) (α : WSet A κ) : WSet A κ :=
  mkW hκ hA (dom α) (mk_dom_lt hκ hA α)
    (fun u ↦ A.prod (val α u) (φ.eval A (Fin.snoc (Fin.snoc ω α) u.1)))

private theorem dom_sepW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {n : ℕ}
    (φ : IntFormula (n + 2)) (ω : Fin n → WSet A κ) (α : WSet A κ) :
    dom (sepW hκ hA φ ω α) = dom α :=
  dom_mkW hκ hA (dom α) (mk_dom_lt hκ hA α) _

private theorem val_sepW {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {n : ℕ}
    (φ : IntFormula (n + 2)) (ω : Fin n → WSet A κ) (α : WSet A κ)
    (u : dom α) (hu : u.1 ∈ dom (sepW hκ hA φ ω α)) :
    val (sepW hκ hA φ ω α) ⟨u.1, hu⟩ =
      A.prod (val α u) (φ.eval A (Fin.snoc (Fin.snoc ω α) u.1)) :=
  val_mkW hκ hA (dom α) (mk_dom_lt hκ hA α) _ u.1 u.2 hu

/-- Intuitionistic Separation axiom $\mathbf{Sep}_\varphi$ for $\varphi[\underline{w}, x, z]$
(Section 4.2.7, lines 386–388). -/
def sepIntSentence {n : ℕ} (φ : IntFormula (n + 2)) : IntFormula 0 :=
  let φ' : IntFormula (n + 3) :=
    φ.mapVars (Fin.lastCases (Fin.last (n + 2)) (fun i ↦ i.castSucc.castSucc))
  let lhs := IntFormula.allMem (Fin.last (n + 1))
    ((IntFormula.mem (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).and φ')
  let rhs := IntFormula.allMem (Fin.last n).castSucc
    (φ'.imp (IntFormula.mem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc))
  IntFormula.alls (n := n + 1) (lhs.and rhs).ex

private theorem eval_sep_mapVars (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ : IntFormula (n + 2)) (ω : Fin n → WSet A κ) (α β z : WSet A κ) :
    (φ.mapVars (Fin.lastCases (Fin.last (n + 2)) (fun i ↦ i.castSucc.castSucc))).eval A
        (Fin.snoc (Fin.snoc (Fin.snoc ω α) β) z) =
      φ.eval A (Fin.snoc (Fin.snoc ω α) z) := by
  rw [IntFormula.eval_mapVars]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp

private theorem exists_exMem_realizer_s (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) :
    ∃ c ∈ A.separator, ∀ α : Fin n → WSet A κ,
      c ≤ A.imp (A.iExists fun u : dom (α y) ↦ A.prod (val (α y) u) (φ.eval A (Fin.snoc α u.1)))
        ((IntFormula.exMem y φ).eval A α) :=
  ⟨_, (exMem_eval_equiv A (κ := κ) y φ).2, fun α ↦ iInf_le _ α⟩

private theorem exists_allMem_realizer_s (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) :
    ∃ c ∈ A.separator, ∀ α : Fin n → WSet A κ,
      c ≤ A.imp (A.iForall fun u : dom (α y) ↦ A.imp (val (α y) u) (φ.eval A (Fin.snoc α u.1)))
        ((IntFormula.allMem y φ).eval A α) :=
  ⟨_, (allMem_eval_equiv A (κ := κ) y φ).2, fun α ↦ iInf_le _ α⟩

private theorem exists_allMem_realizer_e (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) :
    ∃ c ∈ A.separator, ∀ α : Fin n → WSet A κ,
      c ≤ A.imp ((IntFormula.allMem y φ).eval A α)
        (A.iForall fun u : dom (α y) ↦ A.imp (val (α y) u) (φ.eval A (Fin.snoc α u.1))) :=
  ⟨_, (allMem_eval_equiv A (κ := κ) y φ).1, fun α ↦ iInf_le _ α⟩

/-- **Section 4.2.7 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 384–395)**:
$\mathbf{W} \vDash \mathbf{Sep}_\varphi$ for every intuitionistic formula $\varphi$ in context. -/
theorem validInW_sepSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {n : ℕ} (φ : IntFormula (n + 2)) :
    SentenceValidInW A κ (sepIntSentence φ) := by
  dsimp only [sepIntSentence]
  rw [sentenceValidInW_alls_iff]
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  let φ' : IntFormula (n + 3) :=
    φ.mapVars (Fin.lastCases (Fin.last (n + 2)) (fun i ↦ i.castSucc.castSucc))
  let lhs := IntFormula.allMem (Fin.last (n + 1))
    ((IntFormula.mem (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).and φ')
  let rhs := IntFormula.allMem (Fin.last n).castSucc
    (φ'.imp (IntFormula.mem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc))
  obtain ⟨c_lhs, hcl, h_lhs⟩ := exists_allMem_realizer_s A (κ := κ) (Fin.last (n + 1))
    ((IntFormula.mem (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).and φ')
  obtain ⟨c_rhs, hcr, h_rhs⟩ := exists_allMem_realizer_s A (κ := κ) (Fin.last n).castSucc
    (φ'.imp (IntFormula.mem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc))
  let cJ : A.carrier := jComb A
  let cRho : A.carrier := rhoComb A
  let fwdBody : LTerm A.carrier :=
    .lam (.app (.app LTerm.pLam (.app (.const cJ) (.app LTerm.p1Lam (.var 0))))
      (.app LTerm.p2Lam (.var 0)))
  let bwdWitness : LTerm A.carrier :=
    .app (.app LTerm.pLam (.app (.app LTerm.pLam (.var 1)) (.var 0))) (.const cRho)
  let bwdBody : LTerm A.carrier :=
    .lam (.lam (.lam (.app (.var 0) (bwdWitness.shift 0))))
  let pairTerm : LTerm A.carrier :=
    .app (.app LTerm.pLam (.app (.const c_lhs) fwdBody)) (.app (.const c_rhs) bwdBody)
  let realizer : LTerm A.carrier := .lam (.app (.var 0) (pairTerm.shift 0))
  have hr : realizer.ParamsIn A.separator := by
    simp [realizer, pairTerm, fwdBody, bwdBody, bwdWitness, hcl, hcr, cJ, cRho,
      jComb_mem_separator A, rhoComb_mem_separator A]
  refine A.separator_upper (LTerm.eval_mem_separator hr fun _ ↦ A.iComb_mem_separator) ?_
  refine le_iInf fun γ ↦ ?_
  rw [← Fin.snoc_init_self γ]
  let ω : Fin n → WSet A κ := Fin.init γ
  let α : WSet A κ := γ (Fin.last n)
  change realizer.eval A env ≤ (lhs.and rhs).ex.eval A (Fin.snoc ω α)
  rw [IntFormula.eval_ex]
  let β : WSet A κ := sepW hκ hA φ ω α
  refine existsIntro_rule β ?_
  rw [IntFormula.eval_and]
  refine pair_rule ?_ ?_
  · -- Conjunct 1: `∀ z ∈ β, z ∈ α ∧ φ[ω, α, z]`
    refine app_rule (h_lhs (Fin.snoc (Fin.snoc ω α) β)) ?_
    rw [Fin.snoc_last]
    refine forallIntro_rule fun u : dom β ↦ lam_rule fun q hq ↦ ?_
    rw [IntFormula.eval_and, IntFormula.eval_mem]
    have hu_dom : u.1 ∈ dom α := (dom_sepW hκ hA φ ω α) ▸ u.2
    have hval_β : val β u =
        A.prod (val α ⟨u.1, hu_dom⟩) (φ.eval A (Fin.snoc (Fin.snoc ω α) u.1)) :=
      val_sepW hκ hA φ ω α ⟨u.1, hu_dom⟩ u.2
    have hq' : (LTerm.var 0 : LTerm A.carrier).eval A (fun r ↦ Nat.casesOn r q env) ≤
        A.prod (val α ⟨u.1, hu_dom⟩) (φ.eval A (Fin.snoc (Fin.snoc ω α) u.1)) := by
      rw [← hval_β]; exact hq
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rw [eval_sep_mapVars]
    refine pair_rule ?_ (snd_rule hq')
    let uα : dom α := ⟨u.1, hu_dom⟩
    exact app_rule ((jComb_le_val_imp_memVal A κ).trans ((iInf_le _ α).trans (iInf_le _ uα)))
      (fst_rule hq')
  · -- Conjunct 2: `∀ z ∈ α, φ[ω, α, z] → z ∈ β`
    refine app_rule (h_rhs (Fin.snoc (Fin.snoc ω α) β)) ?_
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    refine forallIntro_rule fun u' : dom α ↦ lam_rule fun q₁ hq₁ ↦ ?_
    rw [IntFormula.eval_imp, IntFormula.eval_mem]
    refine lam_rule fun q₂ hq₂ ↦ ?_
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hq₂ ⊢
    rw [eval_sep_mapVars] at hq₂
    have hu'_dom : u'.1 ∈ dom β := by
      dsimp only [β]; rw [dom_sepW]; exact u'.2
    have hval_β : val β ⟨u'.1, hu'_dom⟩ =
        A.prod (val α u') (φ.eval A (Fin.snoc (Fin.snoc ω α) u'.1)) :=
      val_sepW hκ hA φ ω α u' hu'_dom
    rw [memVal_eq]
    let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r q₂ (fun k ↦ Nat.casesOn k q₁ env)
    refine existsIntro_rule (t := bwdWitness) (env := env2)
      (f := fun w : dom β ↦ A.prod (val β w) (eqVal w.1 u'.1)) ⟨u'.1, hu'_dom⟩ ?_
    rw [hval_β]
    dsimp only [bwdWitness]
    exact pair_rule (pair_rule hq₁ hq₂) ((rhoComb_le_eqVal A κ).trans (iInf_le _ u'.1))

end Separation

section MemInduction

open ImplicativeAlgebra

/-- Intuitionistic $\in$-Induction axiom $\mathbf{\in\textrm{-}Ind}_\varphi$ for
$\varphi[\underline{w}, x]$ (Section 4.2.8, lines 397–414). -/
def memIndIntSentence {n : ℕ} (φ : IntFormula (n + 1)) : IntFormula 0 :=
  let φ' : IntFormula (n + 2) :=
    φ.mapVars (Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc))
  let indStep := ((IntFormula.allMem (Fin.last n) φ').imp φ).all
  IntFormula.alls (indStep.imp φ.all)

private theorem eval_memInd_mapVars (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ : IntFormula (n + 1)) (ω : Fin n → WSet A κ) (α u : WSet A κ) :
    (φ.mapVars (Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc))).eval A
        (Fin.snoc (Fin.snoc ω α) u) =
      φ.eval A (Fin.snoc ω u) := by
  rw [IntFormula.eval_mapVars]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp

/-- **Section 4.2.8 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 397–414)**:
$\mathbf{W} \vDash \mathbf{\in\textrm{-}Ind}_\varphi$ for every intuitionistic formula $\varphi$ in
context, realized by the Turing fixpoint combinator
$\mathbf{h} := \mathbf{y}(\lambda h.\lambda x.\,x(\lambda y.\,hx))$. -/
theorem validInW_memIndSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    {n : ℕ} (φ : IntFormula (n + 1)) :
    SentenceValidInW A κ (memIndIntSentence φ) := by
  dsimp only [memIndIntSentence]
  rw [sentenceValidInW_alls_iff]
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  let φ' : IntFormula (n + 2) :=
    φ.mapVars (Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc))
  let indStep := ((IntFormula.allMem (Fin.last n) φ').imp φ).all
  obtain ⟨c_allM, hcM, h_allM⟩ := exists_allMem_realizer_s A (κ := κ) (Fin.last n) φ'
  let hStep : LTerm A.carrier :=
    .lam (.app (.var 0) (.app (.const c_allM) (.lam (.app (.var 2) (.var 1)))))
  let hBody : LTerm A.carrier := .lam hStep
  let hTerm : LTerm A.carrier := .app LTerm.turingY hBody
  let hVal : A.carrier := hTerm.eval A env
  have hh_mem : hVal ∈ A.separator := by
    have hp : hTerm.ParamsIn A.separator := by
      simp [hTerm, hBody, hStep, hcM, LTerm.isPure_turingY.paramsIn]
    exact LTerm.eval_mem_separator hp fun _ ↦ A.iComb_mem_separator
  have hh_unfold : hVal ≤ hStep.eval A (fun r ↦ Nat.casesOn r hVal env) := by
    have hred1 : hVal ≤ (LTerm.app hBody hTerm).eval A env :=
      (LTerm.betaRed_turingY_app (α := A.carrier) hBody).eval_le env
    have hstep_beta : LTerm.BetaStep (.app hBody hTerm) (hStep.subst0 hTerm) := by
      simpa [hBody] using LTerm.BetaStep.beta hStep hTerm
    have hsub0 : (hStep.subst0 hTerm).eval A env =
        hStep.eval A (fun r ↦ Nat.casesOn r hVal env) :=
      LTerm.eval_subst0 hStep hTerm env
    exact hred1.trans ((hstep_beta.eval_le env).trans (le_of_eq hsub0))
  refine A.separator_upper hh_mem (le_iInf fun ω ↦ ?_)
  have h_ind : ∀ α : WSet A κ, hVal ≤ A.imp (indStep.eval A ω) (φ.eval A (Fin.snoc ω α)) := by
    intro α
    induction hRk : α.1.rank using WellFounded.induction
      (inferInstance : WellFoundedRelation Ordinal.{u}).wf generalizing α with
    | h r ih =>
      subst hRk
      refine hh_unfold.trans ?_
      dsimp only [hStep]
      refine lam_rule fun x hx ↦ ?_
      let env1 : ℕ → A.carrier := fun m ↦ Nat.casesOn m x (fun k ↦ Nat.casesOn k hVal env)
      have hx_all : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤
          A.imp ((IntFormula.allMem (Fin.last n) φ').eval A (Fin.snoc ω α))
            (φ.eval A (Fin.snoc ω α)) :=
        hx.trans (iInf_le _ α)
      refine app_rule hx_all (app_rule (h_allM (Fin.snoc ω α)) ?_)
      refine forallIntro_rule fun u ↦ lam_rule fun y hy ↦ ?_
      rw [eval_memInd_mapVars]
      have hu_α : u.1 ∈ dom α := by
        have hu' := u.2
        simpa using hu'
      let env2 : ℕ → A.carrier := fun m ↦ Nat.casesOn m y env1
      have hh2 : (LTerm.var 2 : LTerm A.carrier).eval A env2 ≤
          A.imp (indStep.eval A ω) (φ.eval A (Fin.snoc ω u.1)) :=
        ih u.1.1.rank (rank_lt_of_mem_dom hu_α) u.1 rfl
      have hx2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ indStep.eval A ω := hx
      exact app_rule hh2 hx2
  change hVal ≤ A.imp (indStep.eval A ω) (⨅ β : WSet A κ, φ.eval A (Fin.snoc ω β))
  rw [A.imp_iInf, le_iInf_iff]
  exact h_ind

end MemInduction

section Collection

open ImplicativeAlgebra

/-- Intuitionistic Collection axiom $\mathbf{Col}_\varphi$ for
$\varphi[\underline{w}, x, y, z]$ (Section 4.2.9, lines 425–432). -/
def colIntSentence {n : ℕ} (φ : IntFormula (n + 3)) : IntFormula 0 :=
  let ant := IntFormula.allMem (Fin.last n) (φ.mapVars (colAntMap n)).ex
  let cons := (IntFormula.allMem (Fin.last n).castSucc
    (IntFormula.exMem (Fin.last (n + 1)).castSucc (φ.mapVars (colConsMap n)))).ex
  IntFormula.alls (n := n + 1) (ant.imp cons)

private theorem eval_colAnt_mapVars (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ : IntFormula (n + 3)) (ω : Fin n → WSet A κ) (α x z : WSet A κ) :
    (φ.mapVars (colAntMap n)).eval A (Fin.snoc (Fin.snoc (Fin.snoc ω α) x) z) =
      φ.eval A (Fin.snoc (Fin.snoc (Fin.snoc ω x) α) z) := by
  rw [IntFormula.eval_mapVars]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun i₂ ↦ ?_) i
  · simp [colAntMap_apply]
  · refine Fin.lastCases ?_ (fun i₁ ↦ ?_) i₂
    · have h : colAntMap n (Fin.last (n + 1)).castSucc = (Fin.last n).castSucc.castSucc := by
        simp [colAntMap_apply]
      simp [h]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i₁
      · have h : colAntMap n (Fin.last n).castSucc.castSucc = (Fin.last (n + 1)).castSucc := by
          simp [colAntMap_apply]
        simp [h]
      · have h : colAntMap n j.castSucc.castSucc.castSucc = j.castSucc.castSucc.castSucc := by
          simp [colAntMap_apply, j.isLt]; rfl
        simp [h]

private theorem eval_colCons_mapVars (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ : IntFormula (n + 3)) (ω : Fin n → WSet A κ) (α β x z : WSet A κ) :
    (φ.mapVars (colConsMap n)).eval A (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ω α) β) x) z) =
      φ.eval A (Fin.snoc (Fin.snoc (Fin.snoc ω x) α) z) := by
  rw [IntFormula.eval_mapVars]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun i₂ ↦ ?_) i
  · simp [colConsMap_apply]
  · refine Fin.lastCases ?_ (fun i₁ ↦ ?_) i₂
    · have h : colConsMap n (Fin.last (n + 1)).castSucc =
          (Fin.last n).castSucc.castSucc.castSucc := by
        simp [colConsMap_apply]
      simp [h]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i₁
      · have h : colConsMap n (Fin.last n).castSucc.castSucc = (Fin.last (n + 2)).castSucc := by
          simp [colConsMap_apply]
        simp [h]
      · have h : colConsMap n j.castSucc.castSucc.castSucc =
            j.castSucc.castSucc.castSucc.castSucc := by
          simp [colConsMap_apply, j.isLt]; rfl
        simp [h]

private theorem exists_col_bounding_set {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {n : ℕ}
    (φ : IntFormula (n + 3)) (ω : Fin n → WSet A κ) (α : WSet A κ) :
    ∃ β : WSet A κ, ∀ (u : dom α) (γ : WSet A κ),
      ∃ w : dom β, val β w = ⊤ ∧
        φ.eval A (Fin.snoc (Fin.snoc (Fin.snoc ω u.1) α) w.1) =
          φ.eval A (Fin.snoc (Fin.snoc (Fin.snoc ω u.1) α) γ) := by
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  have hsmall : Small.{u} (dom α) := small_of_mk_lt_lift (mk_dom_lt hκ hA α)
  let _ := hsmall
  let f : dom α → WSet A κ → A.carrier := fun u γ ↦
    φ.eval A (Fin.snoc (Fin.snoc (Fin.snoc ω u.1) α) γ)
  let S : dom α → Set A.carrier := fun u ↦ Set.range (f u)
  let witness : ∀ (u : dom α) (a : S u), WSet A κ := fun _ a ↦ a.2.choose
  have hwitness_spec : ∀ (u : dom α) (a : S u), f u (witness u a) = a.1 :=
    fun _ a ↦ a.2.choose_spec
  let ηu : dom α → Ordinal.{u} := fun u ↦ ⨆ a : S u, Order.succ (witness u a).1.rank
  have hηu_lt : ∀ u : dom α, ηu u < κ.ord := by
    intro u
    have hcard_u : #(S u) < κ := (Cardinal.mk_set_le (S u)).trans_lt hA
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun a ↦ ?_
    · rwa [hκ.isRegular.cof_ord]
    · exact hlim.succ_lt ((witness u a).rank_lt_ord hκ hA)
  let ηBar : Ordinal.{u} :=
    ⨆ s : Shrink.{u} (dom α), ηu ((equivShrink.{u} (dom α)).symm s)
  have hηBar_lt : ηBar < κ.ord := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun s ↦ hηu_lt ((equivShrink.{u} (dom α)).symm s)
    have hlift : Cardinal.lift.{u + 1, u} #(Shrink.{u} (dom α)) < Cardinal.lift.{u + 1, u} κ :=
      (Cardinal.lift_mk_eq'.mpr ⟨(equivShrink.{u} (dom α)).symm⟩).trans_lt
        (by rw [Cardinal.lift_id'.{u, u + 1}]; exact mk_dom_lt hκ hA α)
    have hshrink_lt : #(Shrink.{u} (dom α)) < κ :=
      (Cardinal.lift_lt (a := #(Shrink.{u} (dom α))) (b := κ)).mp hlift
    rwa [hκ.isRegular.cof_ord]
  let Sβ : Set (WSet A κ) := {w : WSet A κ | w.1 ∈ wStage A ηBar}
  have hSβ_lt : #Sβ < Cardinal.lift.{u + 1, u} κ := by
    let g : Sβ → (wStage A ηBar : Set ZFSet.{u}) := fun w ↦ ⟨w.1.1, w.2⟩
    have hg : Function.Injective g := fun w₁ w₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x : (wStage A ηBar : Set ZFSet.{u}) ↦ x.1) h))
    exact (Cardinal.mk_le_of_injective hg).trans_lt (mk_wStage_lt hκ hA hηBar_lt)
  let β : WSet A κ := mkW hκ hA Sβ hSβ_lt (fun _ ↦ ⊤)
  refine ⟨β, fun u γ ↦ ?_⟩
  let a : S u := ⟨f u γ, ⟨γ, rfl⟩⟩
  let γ' : WSet A κ := witness u a
  have hrank_le : Order.succ γ'.1.rank ≤ ηBar := by
    have h1 : Order.succ γ'.1.rank ≤ ηu u :=
      Ordinal.le_iSup (fun b : S u ↦ Order.succ (witness u b).1.rank) a
    have h2 := Ordinal.le_iSup
      (fun s : Shrink.{u} (dom α) ↦ ηu ((equivShrink.{u} (dom α)).symm s))
      (equivShrink.{u} (dom α) u)
    rw [Equiv.symm_apply_apply] at h2
    exact h1.trans h2
  have hγ'_stage : γ'.1 ∈ wStage A ηBar :=
    wStage_mono A (by rwa [Order.succ_eq_add_one] at hrank_le) (γ'.mem_wStage_succ_rank hκ)
  have hdom_γ' : γ' ∈ dom β := by
    dsimp only [β]; rw [dom_mkW]; exact hγ'_stage
  refine ⟨⟨γ', hdom_γ'⟩, ?_, hwitness_spec u a⟩
  exact val_mkW hκ hA Sβ hSβ_lt _ γ' hγ'_stage hdom_γ'

/-- **Section 4.2.9 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 425–432)**:
$\mathbf{W} \vDash \mathbf{Col}_\varphi$ for every intuitionistic formula $\varphi$ in context. -/
theorem validInW_colSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {n : ℕ} (φ : IntFormula (n + 3)) :
    SentenceValidInW A κ (colIntSentence φ) := by
  dsimp only [colIntSentence]
  rw [sentenceValidInW_alls_iff]
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  let ant := IntFormula.allMem (Fin.last n) (φ.mapVars (colAntMap n)).ex
  let cons := (IntFormula.allMem (Fin.last n).castSucc
    (IntFormula.exMem (Fin.last (n + 1)).castSucc (φ.mapVars (colConsMap n)))).ex
  obtain ⟨c_allAnt, hca, h_allAnt⟩ :=
    exists_allMem_realizer_e A (κ := κ) (Fin.last n) (φ.mapVars (colAntMap n)).ex
  obtain ⟨c_allCons, hcc, h_allCons⟩ :=
    exists_allMem_realizer_s A (κ := κ) (Fin.last n).castSucc
      (IntFormula.exMem (Fin.last (n + 1)).castSucc (φ.mapVars (colConsMap n)))
  obtain ⟨c_exCons, hce, h_exCons⟩ :=
    exists_exMem_realizer_s A (κ := κ) (Fin.last (n + 1)).castSucc (φ.mapVars (colConsMap n))
  let witnessPair : LTerm A.carrier :=
    .app (.app LTerm.pLam (.const ⊤)) (.var 0)
  let exInner : LTerm A.carrier :=
    .app (.const c_exCons) (.lam (.app (.var 0) (witnessPair.shift 0)))
  let elimPair : LTerm A.carrier :=
    .lam exInner
  let bodyU : LTerm A.carrier :=
    .lam (.app (.app (.app (.const c_allAnt) (.var 1)) (.var 0)) elimPair)
  let allU : LTerm A.carrier :=
    .app (.const c_allCons) bodyU
  let realizer : LTerm A.carrier :=
    .lam (.lam (.app (.var 0) (allU.shift 0)))
  have hr : realizer.ParamsIn A.separator := by
    have htop : (⊤ : A.carrier) ∈ A.separator :=
      A.separator_upper A.iComb_mem_separator le_top
    simp [realizer, allU, bodyU, elimPair, exInner, witnessPair, hca, hcc, hce, htop]
  refine A.separator_upper (LTerm.eval_mem_separator hr fun _ ↦ A.iComb_mem_separator) ?_
  refine le_iInf fun γ ↦ ?_
  rw [← Fin.snoc_init_self γ]
  let ω : Fin n → WSet A κ := Fin.init γ
  let α : WSet A κ := γ (Fin.last n)
  change realizer.eval A env ≤ (ant.imp cons).eval A (Fin.snoc ω α)
  refine lam_rule fun f hf ↦ ?_
  obtain ⟨β, hβ⟩ := exists_col_bounding_set hκ hA φ ω α
  dsimp only [cons]
  rw [IntFormula.eval_ex]
  refine existsIntro_rule β ?_
  dsimp only [allU]
  refine app_rule (h_allCons (Fin.snoc (Fin.snoc ω α) β)) ?_
  rw [Fin.snoc_castSucc, Fin.snoc_last]
  refine forallIntro_rule fun u : dom α ↦ lam_rule fun x hx ↦ ?_
  let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r x (fun k ↦ Nat.casesOn k f env)
  have hf_all : ((LTerm.const c_allAnt).app (.var 1)).eval A env2 ≤
      A.iForall (fun v : dom α ↦ A.imp (val α v)
        ((φ.mapVars (colAntMap n)).ex.eval A (Fin.snoc (Fin.snoc ω α) v.1))) := by
    have hf1 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ ant.eval A (Fin.snoc ω α) := hf
    have h_allAnt' := h_allAnt (Fin.snoc ω α)
    rw [Fin.snoc_last] at h_allAnt'
    exact app_rule (t := .const c_allAnt) (env := env2) h_allAnt' hf1
  have hx2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ val α u := hx
  have hex_u : (((LTerm.const c_allAnt).app (.var 1)).app (.var 0)).eval A env2 ≤
      A.iExists (fun γ' : WSet A κ ↦
        (φ.mapVars (colAntMap n)).eval A (Fin.snoc (Fin.snoc (Fin.snoc ω α) u.1) γ')) :=
    app_rule (forallElim_rule hf_all u) hx2
  refine existsElim_rule (env := env2) hex_u fun γ' z hz ↦ ?_
  obtain ⟨w, hw_top, hw_eq⟩ := hβ u γ'
  let env3 : ℕ → A.carrier := fun r ↦ Nat.casesOn r z env2
  have h_exCons' := h_exCons (Fin.snoc (Fin.snoc (Fin.snoc ω α) β) u.1)
  rw [Fin.snoc_castSucc, Fin.snoc_last] at h_exCons'
  refine app_rule (t := .const c_exCons) (env := env3) h_exCons' ?_
  refine existsIntro_rule (t := witnessPair) (env := env3)
    (f := fun v : dom β ↦ A.prod (val β v)
      ((φ.mapVars (colConsMap n)).eval A (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ω α) β) u.1) v.1)))
    w ?_
  rw [hw_top, eval_colCons_mapVars, hw_eq]
  rw [eval_colAnt_mapVars] at hz
  dsimp only [witnessPair]
  exact pair_rule le_top hz

end Collection

section IZFAndClassicalZF

open ImplicativeAlgebra

/-- Index type of the nine intuitionistic axioms and axiom schemata of $\mathbf{IZF}$. -/
inductive IntIZFAxiom : Type where
  /-- Empty set ($\mathbf{Emp}$). -/
  | emp : IntIZFAxiom
  /-- Extensionality ($\mathbf{Ext}$). -/
  | ext : IntIZFAxiom
  /-- Pairing ($\mathbf{Pair}$). -/
  | pair : IntIZFAxiom
  /-- Union ($\mathbf{Union}$). -/
  | union : IntIZFAxiom
  /-- Powerset ($\mathbf{Pow}$). -/
  | pow : IntIZFAxiom
  /-- Infinity ($\mathbf{Inf}$). -/
  | inf : IntIZFAxiom
  /-- Separation schema ($\mathbf{Sep}_\varphi$). -/
  | sep {n : ℕ} (φ : IntFormula (n + 2)) : IntIZFAxiom
  /-- Collection schema ($\mathbf{Col}_\varphi$). -/
  | col {n : ℕ} (φ : IntFormula (n + 3)) : IntIZFAxiom
  /-- $\in$-Induction schema ($\mathbf{\in\textrm{-}Ind}_\varphi$). -/
  | memInd {n : ℕ} (φ : IntFormula (n + 1)) : IntIZFAxiom

/-- The closed `IntFormula 0` sentence corresponding to each `IntIZFAxiom` instance. -/
def IntIZFAxiom.toIntSentence : IntIZFAxiom → IntFormula 0
  | .emp => empIntSentence
  | .ext => extIntSentence
  | .pair => pairIntSentence
  | .union => unionIntSentence
  | .pow => powIntSentence
  | .inf => infIntSentence
  | .sep φ => sepIntSentence φ
  | .col φ => colIntSentence φ
  | .memInd φ => memIndIntSentence φ

/-- The intuitionistic set theory $\mathbf{IZF}$ formulated as a set of `IntFormula 0` sentences. -/
def intIZFTheory : Set (IntFormula 0) :=
  Set.range IntIZFAxiom.toIntSentence

/-- **Section 4.2 Summary**: Every axiom and schema instance of $\mathbf{IZF}$ is valid in
$\mathbf{W} = W_\kappa^{\mathbb{A}}$ whenever $\kappa$ is strongly inaccessible and
$|\mathbb{A}| < \kappa$. -/
theorem validInW_intIZFTheory {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) {ψ : IntFormula 0} (hψ : ψ ∈ intIZFTheory) :
    SentenceValidInW A κ ψ := by
  obtain ⟨ax, rfl⟩ := hψ
  cases ax with
  | emp => exact validInW_empSentence hκ
  | ext => exact validInW_extSentence A κ
  | pair => exact validInW_pairSentence hκ hA
  | union => exact validInW_unionSentence hκ hA
  | pow => exact validInW_powSentence hκ hA
  | inf => exact validInW_infSentence hκ hA
  | sep φ => exact validInW_sepSentence hκ hA φ
  | col φ => exact validInW_colSentence hκ hA φ
  | memInd φ => exact validInW_memIndSentence φ

/-- Translation of an arbitrary `FirstOrder.Language.setTheory.BoundedFormula Empty n` into
`IntFormula n` (interpreting classical `⊔` / `ex` via their primitive definitions in terms of
`⊥`, `→`, `∀`). -/
def ofBoundedFormula : ∀ {n : ℕ},
    FirstOrder.Language.setTheory.BoundedFormula Empty n → IntFormula n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
      match t₁, t₂ with
      | .var (.inl e), _ => isEmptyElim e
      | _, .var (.inl e) => isEmptyElim e
      | .func f _, _ => isEmptyElim f
      | _, .func f _ => isEmptyElim f
      | .var (.inr i), .var (.inr j) => .equal i j
  | _, .rel R ts =>
      match R with
      | .mem =>
          match ts 0, ts 1 with
          | .var (.inl e), _ => isEmptyElim e
          | _, .var (.inl e) => isEmptyElim e
          | .func f _, _ => isEmptyElim f
          | _, .func f _ => isEmptyElim f
          | .var (.inr i), .var (.inr j) => .mem i j
  | _, .imp φ ψ => .imp (ofBoundedFormula φ) (ofBoundedFormula ψ)
  | _, .all φ => .all (ofBoundedFormula φ)

/-- `boundedFormulaVal` agrees identically with `(ofBoundedFormula φ).eval`. -/
theorem boundedFormulaVal_eq_eval_ofBoundedFormula (A : ImplicativeAlgebra.{u})
    {κ : Cardinal.{u}} {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) (α : Fin n → WSet A κ) :
    boundedFormulaVal A φ α = (ofBoundedFormula φ).eval A α := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
      rcases t₁ with ⟨e | i⟩ | ⟨f, _⟩
      · exact isEmptyElim e
      · rcases t₂ with ⟨e | j⟩ | ⟨f, _⟩
        · exact isEmptyElim e
        · rfl
        · exact isEmptyElim f
      · exact isEmptyElim f
  | rel R ts =>
      cases R
      rcases h0 : ts 0 with ⟨e | i⟩ | ⟨f, _⟩
      · exact isEmptyElim e
      · rcases h1 : ts 1 with ⟨e | j⟩ | ⟨f, _⟩
        · exact isEmptyElim e
        · simp [ofBoundedFormula, h0, h1]
        · exact isEmptyElim f
      · exact isEmptyElim f
  | imp φ ψ ihφ ihψ =>
      simp [ofBoundedFormula, ihφ, ihψ]
  | all φ ih =>
      simp [ofBoundedFormula, ih]

/-- **Section 5 (Classicality — Double Negation Elimination)**: if $\mathbb{A}$ is classical
(`A.IsClassical`), then $\mathbf{W} \vDash \neg\neg\varphi \to \varphi$ for every formula
$\varphi \in \mathrm{IntFormula}(n)$. -/
theorem validInW_dne {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hcl : A.IsClassical) {n : ℕ} (φ : IntFormula n) :
    ValidInW (κ := κ) A (φ.not.not.imp φ) := by
  rw [ImplicativeAlgebra.isClassical_iff_dne] at hcl
  refine A.separator_upper hcl (le_iInf fun α ↦ ?_)
  exact iInf_le _ (φ.eval A α)

/-- **Section 5 (Classicality — Law of Excluded Middle)**: if $\mathbb{A}$ is classical
(`A.IsClassical`), then $\mathbf{W} \vDash \varphi \vee \neg\varphi$ for every formula
$\varphi \in \mathrm{IntFormula}(n)$. -/
theorem validInW_lem {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hcl : A.IsClassical) {n : ℕ} (φ : IntFormula n) :
    ValidInW (κ := κ) A (φ.or φ.not) := by
  have hdne : (⨅ a : A.carrier, A.imp (A.imp (A.imp a ⊥) ⊥) a) ∈ A.separator :=
    (ImplicativeAlgebra.isClassical_iff_dne A).mp hcl
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  let cDne := ⨅ a : A.carrier, A.imp (A.imp (A.imp a ⊥) ⊥) a
  let notNotLem : LTerm A.carrier :=
    .lam (.app (.var 0)
      (.app LTerm.j2Lam (.lam (.app (.var 1) (.app LTerm.j1Lam (.var 0))))))
  let realizer : LTerm A.carrier := .app (.const cDne) notNotLem
  have hr : realizer.ParamsIn A.separator := by
    simp [realizer, notNotLem, cDne, hdne]
  refine A.separator_upper (LTerm.eval_mem_separator hr fun _ ↦ A.iComb_mem_separator) ?_
  refine le_iInf fun α ↦ ?_
  let p : A.carrier := φ.eval A α
  change ((LTerm.const cDne).app notNotLem).eval A env ≤ A.sum p (A.imp p ⊥)
  refine app_rule (iInf_le _ (A.sum p (A.imp p ⊥))) ?_
  dsimp only [notNotLem]
  refine lam_rule fun k hk ↦ ?_
  let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r k env
  have hk1 : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤ A.imp (A.sum p (A.imp p ⊥)) ⊥ := hk
  refine app_rule hk1 (inr_rule (lam_rule fun x hx ↦ ?_))
  let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r x env1
  have hk2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ A.imp (A.sum p (A.imp p ⊥)) ⊥ := hk
  have hx2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ p := hx
  exact app_rule hk2 (inl_rule hx2)

/-- Validity of the first-order `dneSentence φ` in $\mathbf{W}$ when $\mathbb{A}$ is classical. -/
theorem validInW_dneSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hcl : A.IsClassical) {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    SentenceValidInW A κ (ofBoundedFormula (dneSentence φ)) := by
  have hall : ∀ {m : ℕ} (ψ : FirstOrder.Language.setTheory.BoundedFormula Empty m),
      ofBoundedFormula (allsFormula ψ) = (ofBoundedFormula ψ).alls := by
    intro m
    induction m with
    | zero => intro ψ; rfl
    | succ m ih => intro ψ; exact ih ψ.all
  rw [dneSentence_def, hall, sentenceValidInW_alls_iff]
  exact validInW_dne hcl (ofBoundedFormula φ)

/-- Disjunctive Law of Excluded Middle sentence
$\forall \underline{x}\,(\varphi \vee \neg \varphi)$ in `IntFormula` for classical $\mathbf{ZF}$. -/
def lemIntSentence {n : ℕ} (φ : IntFormula n) : IntFormula 0 :=
  IntFormula.alls (φ.or φ.not)

/-- Unfolding equation for `lemIntSentence`. -/
theorem lemIntSentence_def {n : ℕ} (φ : IntFormula n) :
    lemIntSentence φ = IntFormula.alls (φ.or φ.not) :=
  rfl

/-- Validity of the disjunctive Law of Excluded Middle sentence `lemIntSentence φ` in $\mathbf{W}$
when $\mathbb{A}$ is classical. -/
theorem validInW_lemIntSentence {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hcl : A.IsClassical) {n : ℕ} (φ : IntFormula n) :
    SentenceValidInW A κ (lemIntSentence φ) := by
  rw [lemIntSentence_def, sentenceValidInW_alls_iff]
  exact validInW_lem hcl φ

private theorem validInW_iff_ofBoundedFormula_toBoundedFormula
    {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hcl : A.IsClassical) {m : ℕ} (φ : IntFormula m) :
    (∃ c ∈ A.separator, ∀ α : Fin m → WSet A κ,
      c ≤ A.imp (φ.eval A α) ((ofBoundedFormula φ.toBoundedFormula).eval A α)) ∧
    (∃ c ∈ A.separator, ∀ α : Fin m → WSet A κ,
      c ≤ A.imp ((ofBoundedFormula φ.toBoundedFormula).eval A α) (φ.eval A α)) := by
  have hdne : (⨅ a : A.carrier, A.imp (A.imp (A.imp a ⊥) ⊥) a) ∈ A.separator :=
    (ImplicativeAlgebra.isClassical_iff_dne A).mp hcl
  let cDne := ⨅ a : A.carrier, A.imp (A.imp (A.imp a ⊥) ⊥) a
  have hcDne : cDne ∈ A.separator := hdne
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  have hid : ∀ x : A.carrier, A.iComb ≤ A.imp x x :=
    fun x ↦ (ImplicativeAlgebra.app_le_iff A.iComb x x).mp (ImplicativeAlgebra.iComb_app_le x)
  induction φ with
  | falsum =>
      refine ⟨⟨A.iComb, A.iComb_mem_separator, fun _ ↦ hid _⟩,
        ⟨A.iComb, A.iComb_mem_separator, fun _ ↦ hid _⟩⟩
  | top =>
      refine ⟨?_, ?_⟩
      · let tFwd : LTerm A.carrier := .lam (.lam (.var 0))
        have ht : tFwd.ParamsIn A.separator := by simp [tFwd]
        refine ⟨tFwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro _
        exact lam_rule fun _ _ ↦ lam_rule fun _ hx ↦ hx
      · let tBwd : LTerm A.carrier := .lam (.const ⊤)
        have htop : (⊤ : A.carrier) ∈ A.separator :=
          A.separator_upper A.iComb_mem_separator le_top
        have ht : tBwd.ParamsIn A.separator := by simp [tBwd, htop]
        refine ⟨tBwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro _
        exact lam_rule fun _ _ ↦ le_top
  | equal i j =>
      refine ⟨⟨A.iComb, A.iComb_mem_separator, fun _ ↦ hid _⟩,
        ⟨A.iComb, A.iComb_mem_separator, fun _ ↦ hid _⟩⟩
  | mem i j =>
      refine ⟨⟨A.iComb, A.iComb_mem_separator, fun _ ↦ hid _⟩,
        ⟨A.iComb, A.iComb_mem_separator, fun _ ↦ hid _⟩⟩
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨⟨cF₁, hcF₁, hF₁⟩, ⟨cB₁, hcB₁, hB₁⟩⟩ := ih₁
      obtain ⟨⟨cF₂, hcF₂, hF₂⟩, ⟨cB₂, hcB₂, hB₂⟩⟩ := ih₂
      refine ⟨?_, ?_⟩
      · let tFwd : LTerm A.carrier :=
          .lam (.lam (.app (.app (.var 0) (.app (.const cF₁) (.app LTerm.p1Lam (.var 1))))
            (.app (.const cF₂) (.app LTerm.p2Lam (.var 1)))))
        have ht : tFwd.ParamsIn A.separator := by
          simp [tFwd, hcF₁, hcF₂]
        refine ⟨tFwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun p hp ↦ lam_rule fun k hk ↦ ?_
        let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r p env
        let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r k env1
        have hp2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ _ := hp
        have hk2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ _ := hk
        have hF₁' : (LTerm.const cF₁ : LTerm A.carrier).eval A env2 ≤ _ := hF₁ α
        have hF₂' : (LTerm.const cF₂ : LTerm A.carrier).eval A env2 ≤ _ := hF₂ α
        exact app_rule (app_rule hk2 (app_rule hF₁' (fst_rule hp2)))
          (app_rule hF₂' (snd_rule hp2))
      · let projL : LTerm A.carrier :=
          .app (.const cDne)
            (.lam (.app (.var 1) (.lam (.lam (.app (.var 2) (.app (.const cB₁) (.var 1)))))))
        let projR : LTerm A.carrier :=
          .app (.const cDne)
            (.lam (.app (.var 1) (.lam (.lam (.app (.var 2) (.app (.const cB₂) (.var 0)))))))
        let tBwd : LTerm A.carrier := .lam (.app (.app LTerm.pLam projL) projR)
        have ht : tBwd.ParamsIn A.separator := by
          simp [tBwd, projL, projR, hcDne, hcB₁, hcB₂]
        refine ⟨tBwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun h hh ↦ ?_
        let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r h env
        have hh1 : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤ _ := hh
        refine pair_rule ?_ ?_
        · refine app_rule (iInf_le _ (φ.eval A α)) (lam_rule fun kA hkA ↦ ?_)
          let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r kA env1
          have hh2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ _ := hh1
          refine app_rule hh2 (lam_rule fun a' ha' ↦ lam_rule fun b' _ ↦ ?_)
          let env4 : ℕ → A.carrier :=
            fun r ↦ Nat.casesOn r b' (fun m ↦ Nat.casesOn m a' env2)
          have hkA4 : (LTerm.var 2 : LTerm A.carrier).eval A env4 ≤ A.imp (φ.eval A α) ⊥ := hkA
          have ha'4 : (LTerm.var 1 : LTerm A.carrier).eval A env4 ≤ _ := ha'
          have hB₁' : (LTerm.const cB₁ : LTerm A.carrier).eval A env4 ≤ _ := hB₁ α
          exact app_rule hkA4 (app_rule hB₁' ha'4)
        · refine app_rule (iInf_le _ (ψ.eval A α)) (lam_rule fun kB hkB ↦ ?_)
          let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r kB env1
          have hh2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ _ := hh1
          refine app_rule hh2 (lam_rule fun a' _ ↦ lam_rule fun b' hb' ↦ ?_)
          let env4 : ℕ → A.carrier :=
            fun r ↦ Nat.casesOn r b' (fun m ↦ Nat.casesOn m a' env2)
          have hkB4 : (LTerm.var 2 : LTerm A.carrier).eval A env4 ≤ A.imp (ψ.eval A α) ⊥ := hkB
          have hb'4 : (LTerm.var 0 : LTerm A.carrier).eval A env4 ≤ _ := hb'
          have hB₂' : (LTerm.const cB₂ : LTerm A.carrier).eval A env4 ≤ _ := hB₂ α
          exact app_rule hkB4 (app_rule hB₂' hb'4)
  | @or k φ ψ ih₁ ih₂ =>
      obtain ⟨⟨cF₁, hcF₁, hF₁⟩, ⟨cB₁, hcB₁, hB₁⟩⟩ := ih₁
      obtain ⟨⟨cF₂, hcF₂, hF₂⟩, ⟨cB₂, hcB₂, hB₂⟩⟩ := ih₂
      refine ⟨?_, ?_⟩
      · let tFwd : LTerm A.carrier :=
          .lam (.lam (.app (.app (.app LTerm.eLam (.var 1))
            (.lam (.app (.var 1) (.app (.const cF₁) (.var 0)))))
            (.lam (.app (.const cF₂) (.var 0)))))
        have ht : tFwd.ParamsIn A.separator := by
          simp [tFwd, hcF₁, hcF₂]
        refine ⟨tFwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun z hz ↦ lam_rule fun k hk ↦ ?_
        let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r z env
        let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r k env1
        have hz2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ _ := hz
        have hk2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ _ := hk
        refine sumElim_rule (env := env2) hz2 (lam_rule fun a ha ↦ ?_) (lam_rule fun b hb ↦ ?_)
        · let env3 : ℕ → A.carrier := fun r ↦ Nat.casesOn r a env2
          have hk3 : (LTerm.var 1 : LTerm A.carrier).eval A env3 ≤ _ := hk2
          have ha3 : (LTerm.var 0 : LTerm A.carrier).eval A env3 ≤ _ := ha
          have hF₁' : (LTerm.const cF₁ : LTerm A.carrier).eval A env3 ≤ _ := hF₁ α
          exact (app_rule hk3 (app_rule hF₁' ha3)).trans bot_le
        · let env3 : ℕ → A.carrier := fun r ↦ Nat.casesOn r b env2
          have hb3 : (LTerm.var 0 : LTerm A.carrier).eval A env3 ≤ _ := hb
          have hF₂' : (LTerm.const cF₂ : LTerm A.carrier).eval A env3 ≤ _ := hF₂ α
          exact app_rule hF₂' hb3
      · have hlemΦ : (⨅ β : Fin k → WSet A κ, (φ.or φ.not).eval A β) ∈ A.separator :=
          validInW_lem (κ := κ) hcl φ
        let cLemΦ := ⨅ β : Fin k → WSet A κ, (φ.or φ.not).eval A β
        have hcLemΦ : cLemΦ ∈ A.separator := hlemΦ
        let tBwd : LTerm A.carrier :=
          .lam (.app (.app (.app LTerm.eLam (.const cLemΦ))
            (.lam (.app LTerm.j1Lam (.var 0))))
            (.lam (.app LTerm.j2Lam
              (.app (.const cB₂)
                (.app (.var 1) (.lam (.app (.var 1) (.app (.const cB₁) (.var 0)))))))))
        have ht : tBwd.ParamsIn A.separator := by
          simp [tBwd, hcLemΦ, hcB₁, hcB₂]
        refine ⟨tBwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun h hh ↦ ?_
        let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r h env
        have hh1 : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤ _ := hh
        have hlemα : (LTerm.const cLemΦ : LTerm A.carrier).eval A env1 ≤
            A.sum (φ.eval A α) (A.imp (φ.eval A α) ⊥) :=
          iInf_le _ α
        refine sumElim_rule (env := env1) hlemα
          (lam_rule fun a ha ↦ inl_rule ha)
          (lam_rule fun na hna ↦ ?_)
        let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r na env1
        have hh2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ _ := hh1
        have hna2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ A.imp (φ.eval A α) ⊥ := hna
        have hB₂' : (LTerm.const cB₂ : LTerm A.carrier).eval A env2 ≤ _ := hB₂ α
        refine inr_rule (app_rule hB₂' (app_rule hh2 (lam_rule fun a' ha' ↦ ?_)))
        let env3 : ℕ → A.carrier := fun r ↦ Nat.casesOn r a' env2
        have hna3 : (LTerm.var 1 : LTerm A.carrier).eval A env3 ≤ A.imp (φ.eval A α) ⊥ := hna2
        have ha'3 : (LTerm.var 0 : LTerm A.carrier).eval A env3 ≤ _ := ha'
        have hB₁' : (LTerm.const cB₁ : LTerm A.carrier).eval A env3 ≤ _ := hB₁ α
        exact app_rule hna3 (app_rule hB₁' ha'3)
  | imp φ ψ ih₁ ih₂ =>
      obtain ⟨⟨cF₁, hcF₁, hF₁⟩, ⟨cB₁, hcB₁, hB₁⟩⟩ := ih₁
      obtain ⟨⟨cF₂, hcF₂, hF₂⟩, ⟨cB₂, hcB₂, hB₂⟩⟩ := ih₂
      refine ⟨?_, ?_⟩
      · let tFwd : LTerm A.carrier :=
          .lam (.lam (.app (.const cF₂) (.app (.var 1) (.app (.const cB₁) (.var 0)))))
        have ht : tFwd.ParamsIn A.separator := by simp [tFwd, hcF₂, hcB₁]
        refine ⟨tFwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun f hf ↦ lam_rule fun a' ha' ↦ ?_
        let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r a' (fun k ↦ Nat.casesOn k f env)
        have hf2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ _ := hf
        have ha'2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ _ := ha'
        have hF₂' : (LTerm.const cF₂ : LTerm A.carrier).eval A env2 ≤ _ := hF₂ α
        have hB₁' : (LTerm.const cB₁ : LTerm A.carrier).eval A env2 ≤ _ := hB₁ α
        exact app_rule hF₂' (app_rule hf2 (app_rule hB₁' ha'2))
      · let tBwd : LTerm A.carrier :=
          .lam (.lam (.app (.const cB₂) (.app (.var 1) (.app (.const cF₁) (.var 0)))))
        have ht : tBwd.ParamsIn A.separator := by simp [tBwd, hcB₂, hcF₁]
        refine ⟨tBwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun f' hf' ↦ lam_rule fun a ha ↦ ?_
        let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r a (fun k ↦ Nat.casesOn k f' env)
        have hf'2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ _ := hf'
        have ha2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ _ := ha
        have hB₂' : (LTerm.const cB₂ : LTerm A.carrier).eval A env2 ≤ _ := hB₂ α
        have hF₁' : (LTerm.const cF₁ : LTerm A.carrier).eval A env2 ≤ _ := hF₁ α
        exact app_rule hB₂' (app_rule hf'2 (app_rule hF₁' ha2))
  | all φ ih =>
      obtain ⟨⟨cF₁, hcF₁, hF₁⟩, ⟨cB₁, hcB₁, hB₁⟩⟩ := ih
      refine ⟨?_, ?_⟩
      · let tFwd : LTerm A.carrier := .lam (.app (.const cF₁) (.var 0))
        have ht : tFwd.ParamsIn A.separator := by simp [tFwd, hcF₁]
        refine ⟨tFwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun f hf ↦ le_iInf fun β ↦ ?_
        let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r f env
        have hF₁' : (LTerm.const cF₁ : LTerm A.carrier).eval A env1 ≤ _ := hF₁ (Fin.snoc α β)
        exact app_rule (env := env1) hF₁' (hf.trans (iInf_le _ β))
      · let tBwd : LTerm A.carrier := .lam (.app (.const cB₁) (.var 0))
        have ht : tBwd.ParamsIn A.separator := by simp [tBwd, hcB₁]
        refine ⟨tBwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun f' hf' ↦ le_iInf fun β ↦ ?_
        let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r f' env
        have hB₁' : (LTerm.const cB₁ : LTerm A.carrier).eval A env1 ≤ _ := hB₁ (Fin.snoc α β)
        exact app_rule (env := env1) hB₁' (hf'.trans (iInf_le _ β))
  | ex φ ih =>
      obtain ⟨⟨cF₁, hcF₁, hF₁⟩, ⟨cB₁, hcB₁, hB₁⟩⟩ := ih
      refine ⟨?_, ?_⟩
      · let tFwd : LTerm A.carrier :=
          .lam (.lam (.app (.var 1) (.lam (.app (.var 1) (.app (.const cF₁) (.var 0))))))
        have ht : tFwd.ParamsIn A.separator := by simp [tFwd, hcF₁]
        refine ⟨tFwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun p hp ↦ lam_rule fun k hk ↦ ?_
        let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r p env
        let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r k env1
        have hp2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ _ := hp
        have hk2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤ _ := hk
        refine existsElim_rule (env := env2) hp2 fun β x hx ↦ ?_
        let env3 : ℕ → A.carrier := fun r ↦ Nat.casesOn r x env2
        have hk3 : (LTerm.var 1 : LTerm A.carrier).eval A env3 ≤ _ := hk2
        have hx3 : (LTerm.var 0 : LTerm A.carrier).eval A env3 ≤ _ := hx
        have hF₁' : (LTerm.const cF₁ : LTerm A.carrier).eval A env3 ≤ _ := hF₁ (Fin.snoc α β)
        exact app_rule (forallElim_rule hk3 β) (app_rule hF₁' hx3)
      · let tBwd : LTerm A.carrier :=
          .lam (.app (.const cDne)
            (.lam (.app (.var 1)
              (.lam (.app (.var 1) (.lam (.app (.var 0) (.app (.const cB₁) (.var 1)))))))))
        have ht : tBwd.ParamsIn A.separator := by simp [tBwd, hcDne, hcB₁]
        refine ⟨tBwd.eval A env, LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator, ?_⟩
        intro α
        refine lam_rule fun h hh ↦ ?_
        let env1 : ℕ → A.carrier := fun r ↦ Nat.casesOn r h env
        have hh1 : (LTerm.var 0 : LTerm A.carrier).eval A env1 ≤ _ := hh
        refine app_rule (iInf_le _ ((IntFormula.ex φ).eval A α)) (lam_rule fun k hk ↦ ?_)
        let env2 : ℕ → A.carrier := fun r ↦ Nat.casesOn r k env1
        have hh2 : (LTerm.var 1 : LTerm A.carrier).eval A env2 ≤ _ := hh1
        have hk2 : (LTerm.var 0 : LTerm A.carrier).eval A env2 ≤
            A.imp ((IntFormula.ex φ).eval A α) ⊥ := hk
        refine app_rule hh2 (forallIntro_rule fun β ↦ lam_rule fun x' hx' ↦ ?_)
        let env3 : ℕ → A.carrier := fun r ↦ Nat.casesOn r x' env2
        have hk3 : (LTerm.var 1 : LTerm A.carrier).eval A env3 ≤
            A.imp (A.iExists fun γ ↦ φ.eval A (Fin.snoc α γ)) ⊥ := hk2
        have hx'3 : (LTerm.var 0 : LTerm A.carrier).eval A env3 ≤ _ := hx'
        have hB₁' : (LTerm.const cB₁ : LTerm A.carrier).eval A env3 ≤ _ := hB₁ (Fin.snoc α β)
        refine app_rule hk3 ?_
        let bodyLam : LTerm A.carrier :=
          .lam (.app (.var 0) (LTerm.shift 0 ((LTerm.const cB₁).app (.var 0))))
        change bodyLam.eval A env3 ≤ _
        exact existsIntro_rule β (app_rule hB₁' hx'3)

private theorem validInW_ofBoundedFormula_toBoundedFormula
    {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hcl : A.IsClassical) {m : ℕ} (φ : IntFormula m)
    (hv : ValidInW (κ := κ) A φ) :
    ValidInW (κ := κ) A (ofBoundedFormula φ.toBoundedFormula) := by
  obtain ⟨⟨cF, hcF, hF⟩, _⟩ :=
    validInW_iff_ofBoundedFormula_toBoundedFormula (κ := κ) hcl φ
  refine A.separator_upper (A.app_mem_separator hcF hv) (le_iInf fun α ↦ ?_)
  have h1 : A.app cF (⨅ β : Fin m → WSet A κ, φ.eval A β) ≤ A.app cF (φ.eval A α) :=
    app_mono_right (iInf_le _ α)
  exact h1.trans ((app_le_iff cF (φ.eval A α) _).mpr (hF α))

private theorem validInW_ofBoundedFormula_toBoundedFormula_sentence
    {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hcl : A.IsClassical) (φ : IntFormula 0) (hv : SentenceValidInW A κ φ) :
    SentenceValidInW A κ (ofBoundedFormula φ.toBoundedFormula) :=
  (validInW_zero_iff A κ _).mp
    (validInW_ofBoundedFormula_toBoundedFormula hcl φ ((validInW_zero_iff A κ φ).mpr hv))

private theorem termVal_subst_bound {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    {m k : ℕ} (σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k))
    (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin m))
    (xs : Fin k → WSet A κ) :
    termVal (t.subst (Sum.elim (FirstOrder.Language.Term.var ∘ Sum.inl) σ)) xs =
      termVal t (fun i ↦ termVal (σ i) xs) := by
  rcases t with ⟨e | i⟩ | ⟨f, _⟩
  · exact isEmptyElim e
  · rfl
  · exact isEmptyElim f

private theorem boundedFormulaVal_substAllBoundVars (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {m k : ℕ} (σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k))
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty m)
    (xs : Fin k → WSet A κ) :
    boundedFormulaVal A (substAllBoundVars σ φ) xs =
      boundedFormulaVal A φ (fun i ↦ termVal (σ i) xs) := by
  induction φ generalizing k with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp only [substAllBoundVars_equal, boundedFormulaVal_equal, termVal_subst_bound]
  | rel R ts =>
      rw [substAllBoundVars_rel]
      cases R
      change memVal _ _ = memVal _ _
      simp only [termVal_subst_bound]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [substAllBoundVars_imp, boundedFormulaVal_imp, ih₁, ih₂]
  | all φ ih =>
      simp only [substAllBoundVars_all, boundedFormulaVal_all]
      congr 2; funext a
      rw [ih]
      congr 1; ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Fin.lastCases_last, termVal_bvar, Fin.snoc_last]
      · simp only [Fin.lastCases_castSucc]
        rcases hσi : σ i with ⟨e | r⟩ | ⟨f, _⟩
        · exact isEmptyElim e
        · simp only [hσi, FirstOrder.Language.Term.relabel, Sum.map_inr, termVal_var_inr,
            Fin.snoc_castSucc]
        · exact isEmptyElim f

private theorem boundedFormulaVal_mapBoundVars (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {m k : ℕ} (f : Fin m → Fin k)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty m)
    (xs : Fin k → WSet A κ) :
    boundedFormulaVal A (mapBoundVars f φ) xs = boundedFormulaVal A φ (xs ∘ f) :=
  boundedFormulaVal_substAllBoundVars A _ φ xs

private theorem termVal_liftAt_one {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    {k m : ℕ} (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k))
    (xs : Fin (k + 1) → WSet A κ) :
    termVal (t.liftAt 1 m) xs =
      termVal t (fun i : Fin k ↦ xs (if (i : ℕ) < m then i.castSucc else i.succ)) := by
  rcases t with ⟨e | i⟩ | ⟨f, _⟩
  · exact isEmptyElim e
  · simp only [FirstOrder.Language.Term.liftAt, FirstOrder.Language.Term.relabel, Sum.map_inr,
      termVal_var_inr]
    split_ifs <;> rfl
  · exact isEmptyElim f

private theorem boundedFormulaVal_liftAt_one (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {k m : ℕ} (hm : m ≤ k)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty k)
    (xs : Fin (k + 1) → WSet A κ) :
    boundedFormulaVal A (φ.liftAt 1 m) xs =
      boundedFormulaVal A φ (fun i : Fin k ↦ xs (if (i : ℕ) < m then i.castSucc else i.succ)) := by
  rw [FirstOrder.Language.BoundedFormula.liftAt]
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, boundedFormulaVal_equal,
        termVal_liftAt_one]
  | rel R ts =>
      cases R
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel]
      change memVal _ _ = memVal _ _
      simp only [termVal_liftAt_one]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel, boundedFormulaVal_imp,
        ih₁ hm, ih₂ hm]
  | @all n φ ih =>
      simp only [FirstOrder.Language.BoundedFormula.mapTermRel,
        FirstOrder.Language.BoundedFormula.castLE_rfl, boundedFormulaVal_all]
      congr 2; funext a
      rw [ih (hm.trans n.le_succ)]
      congr 1; ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hnot : ¬(n < m) := Nat.not_lt.mpr hm
        simp [hnot]
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        have hsc : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        split_ifs <;> simp only [hsc, Fin.snoc_castSucc]

private theorem boundedFormulaVal_allsFormula (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {k : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty k) :
    boundedFormulaVal A (allsFormula φ) (![] : Fin 0 → WSet A κ) =
      ⨅ xs : Fin k → WSet A κ, boundedFormulaVal A φ xs := by
  induction k with
  | zero =>
      simp only [allsFormula_def, FirstOrder.Language.BoundedFormula.alls]
      refine le_antisymm (le_iInf fun xs ↦ ?_) (iInf_le _ (![] : Fin 0 → WSet A κ))
      rw [Subsingleton.elim xs (![] : Fin 0 → WSet A κ)]
  | succ k ih =>
      simp only [allsFormula_def, FirstOrder.Language.BoundedFormula.alls] at ih ⊢
      rw [ih]
      simp only [boundedFormulaVal_all, ImplicativeAlgebra.iForall_def]
      refine le_antisymm (le_iInf fun xs ↦ ?_) (le_iInf fun ys ↦ le_iInf fun a ↦ ?_)
      · rw [← Fin.snoc_init_self xs]
        exact (iInf_le _ (Fin.init xs)).trans (iInf_le _ (xs (Fin.last k)))
      · exact iInf_le _ (Fin.snoc (α := fun _ ↦ WSet A κ) ys a)

private theorem boundedFormulaVal_toBoundedFormula_ofBoundedFormula
    (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {k : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty k)
    (xs : Fin k → WSet A κ) :
    boundedFormulaVal A (ofBoundedFormula φ).toBoundedFormula xs = boundedFormulaVal A φ xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
      rcases t₁ with ⟨e | i⟩ | ⟨f, _⟩
      · exact isEmptyElim e
      · rcases t₂ with ⟨e | j⟩ | ⟨f, _⟩
        · exact isEmptyElim e
        · rfl
        · exact isEmptyElim f
      · exact isEmptyElim f
  | rel R ts =>
      cases R
      rcases h0 : ts 0 with ⟨e | i⟩ | ⟨f, _⟩
      · exact isEmptyElim e
      · rcases h1 : ts 1 with ⟨e | j⟩ | ⟨f, _⟩
        · exact isEmptyElim e
        · simp [ofBoundedFormula, h0, h1]
        · exact isEmptyElim f
      · exact isEmptyElim f
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [ofBoundedFormula, IntFormula.toBoundedFormula_imp, boundedFormulaVal_imp,
        ih₁, ih₂]
  | all φ ih =>
      simp only [ofBoundedFormula, IntFormula.toBoundedFormula_all, boundedFormulaVal_all]
      congr 2; funext a; exact ih _

private theorem boundedFormulaVal_toBoundedFormula_mapVars
    (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {k m : ℕ} (g : Fin k → Fin m) (ψ : IntFormula k) (xs : Fin m → WSet A κ) :
    boundedFormulaVal A (ψ.mapVars g).toBoundedFormula xs =
      boundedFormulaVal A ψ.toBoundedFormula (xs ∘ g) := by
  induction ψ generalizing m with
  | falsum => rfl
  | top => rfl
  | equal i j => rfl
  | mem i j => rfl
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [IntFormula.mapVars_and, IntFormula.toBoundedFormula_and, Min.min,
        FirstOrder.Language.BoundedFormula.not, boundedFormulaVal_imp, boundedFormulaVal_bot,
        ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [IntFormula.mapVars_or, IntFormula.toBoundedFormula_or, Max.max,
        FirstOrder.Language.BoundedFormula.not, boundedFormulaVal_imp, boundedFormulaVal_bot,
        ih₁, ih₂]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [IntFormula.mapVars_imp, IntFormula.toBoundedFormula_imp, boundedFormulaVal_imp,
        ih₁, ih₂]
  | all ψ ih =>
      simp only [IntFormula.mapVars_all, IntFormula.toBoundedFormula_all, boundedFormulaVal_all]
      congr 2; funext a; rw [ih]; congr 1; ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  | ex ψ ih =>
      simp only [IntFormula.mapVars_ex, IntFormula.toBoundedFormula_ex,
        FirstOrder.Language.BoundedFormula.ex, FirstOrder.Language.BoundedFormula.not,
        boundedFormulaVal_imp, boundedFormulaVal_bot, boundedFormulaVal_all]
      congr 2; funext a; congr 1; rw [ih]; congr 1; ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- **Section 5 (Theorem 5.1 — Classical $\mathbf{ZF}$ Model)**: whenever $\mathbb{A}$ is
classical (`A.IsClassical`), $\kappa$ is strongly inaccessible, and $|\mathbb{A}| < \kappa$,
every first-order axiom $\sigma \in \mathrm{izfTheory}$ (and hence every theorem of classical
$\mathbf{ZF}$) is valid in $\mathbf{W} = W_\kappa^{\mathbb{A}}$. -/
theorem validInW_izfTheory_of_isClassical {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (hcl : A.IsClassical)
    {σ : FirstOrder.Language.setTheory.Sentence} (hσ : σ ∈ izfTheory) :
    SentenceValidInW A κ (ofBoundedFormula σ) := by
  obtain ⟨ax, rfl⟩ := hσ
  have hvec0 : (fun i : Fin 0 ↦ i.elim0) = (![] : Fin 0 → WSet A κ) := Subsingleton.elim _ _
  cases ax with
  | emp =>
      rw [IZFAxiom.toSentence_emp, ← toBoundedFormula_empIntSentence]
      exact validInW_ofBoundedFormula_toBoundedFormula_sentence hcl _ (validInW_empSentence hκ)
  | ext =>
      rw [IZFAxiom.toSentence_ext, ← toBoundedFormula_extIntSentence]
      exact validInW_ofBoundedFormula_toBoundedFormula_sentence hcl _ (validInW_extSentence A κ)
  | pair =>
      rw [IZFAxiom.toSentence_pair, ← toBoundedFormula_pairIntSentence]
      exact validInW_ofBoundedFormula_toBoundedFormula_sentence hcl _ (validInW_pairSentence hκ hA)
  | union =>
      rw [IZFAxiom.toSentence_union, ← toBoundedFormula_unionIntSentence]
      exact validInW_ofBoundedFormula_toBoundedFormula_sentence hcl _ (validInW_unionSentence hκ hA)
  | pow =>
      rw [IZFAxiom.toSentence_pow, ← toBoundedFormula_powIntSentence]
      exact validInW_ofBoundedFormula_toBoundedFormula_sentence hcl _ (validInW_powSentence hκ hA)
  | inf =>
      rw [IZFAxiom.toSentence_inf, ← toBoundedFormula_infIntSentence]
      exact validInW_ofBoundedFormula_toBoundedFormula_sentence hcl _ (validInW_infSentence hκ hA)
  | sep φ =>
      rename_i n
      have hv := validInW_ofBoundedFormula_toBoundedFormula_sentence hcl
        (sepIntSentence (ofBoundedFormula φ))
        (validInW_sepSentence hκ hA (ofBoundedFormula φ))
      rw [sentenceValidInW_iff, ← boundedFormulaVal_eq_eval_ofBoundedFormula, hvec0] at hv
      rw [IZFAxiom.toSentence_sep, sentenceValidInW_iff,
        ← boundedFormulaVal_eq_eval_ofBoundedFormula, hvec0]
      have hlift_eq : ∀ (γ : Fin (n + 1) → WSet A κ) (y z : WSet A κ),
          boundedFormulaVal A (φ.liftAt 1 (n + 1)) (Fin.snoc (Fin.snoc γ y) z) =
            boundedFormulaVal A
              ((ofBoundedFormula φ).mapVars
                (Fin.lastCases (Fin.last (n + 2)) (fun i ↦ i.castSucc.castSucc))).toBoundedFormula
              (Fin.snoc (Fin.snoc γ y) z) := by
        intro γ y z
        rw [boundedFormulaVal_toBoundedFormula_mapVars,
          boundedFormulaVal_toBoundedFormula_ofBoundedFormula,
          boundedFormulaVal_liftAt_one A (Nat.le_succ (n + 1))]
        congr 1; ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp
        · simp [Nat.lt_succ_iff.mp j.isLt]
      have heq : boundedFormulaVal A (sepSentence φ) (![] : Fin 0 → WSet A κ) =
          boundedFormulaVal A (sepIntSentence (ofBoundedFormula φ)).toBoundedFormula
            (![] : Fin 0 → WSet A κ) := by
        simp only [sepSentence_def, sepIntSentence, IntFormula.toBoundedFormula_alls,
          boundedFormulaVal_allsFormula]
        congr 1; funext γ
        simp only [FirstOrder.Language.BoundedFormula.ex, Min.min,
          FirstOrder.Language.BoundedFormula.not, allMem_def, IntFormula.allMem_def,
          IntFormula.toBoundedFormula_ex, IntFormula.toBoundedFormula_and,
          IntFormula.toBoundedFormula_all, IntFormula.toBoundedFormula_imp,
          IntFormula.toBoundedFormula_mem, boundedFormulaVal_imp, boundedFormulaVal_bot,
          boundedFormulaVal_all, boundedFormulaVal_memFormula, termVal_bvar, hlift_eq]
      rw [heq]; exact hv
  | col φ =>
      rename_i n
      have hv := validInW_ofBoundedFormula_toBoundedFormula_sentence hcl
        (colIntSentence (ofBoundedFormula φ))
        (validInW_colSentence hκ hA (ofBoundedFormula φ))
      rw [sentenceValidInW_iff, ← boundedFormulaVal_eq_eval_ofBoundedFormula, hvec0] at hv
      rw [IZFAxiom.toSentence_col, sentenceValidInW_iff,
        ← boundedFormulaVal_eq_eval_ofBoundedFormula, hvec0]
      have hant_eq : ∀ (γ : Fin (n + 1) → WSet A κ) (x z : WSet A κ),
          boundedFormulaVal A (mapBoundVars (colAntMap n) φ) (Fin.snoc (Fin.snoc γ x) z) =
            boundedFormulaVal A ((ofBoundedFormula φ).mapVars (colAntMap n)).toBoundedFormula
              (Fin.snoc (Fin.snoc γ x) z) := by
        intro γ x z
        rw [boundedFormulaVal_toBoundedFormula_mapVars,
          boundedFormulaVal_toBoundedFormula_ofBoundedFormula, boundedFormulaVal_mapBoundVars]
      have hcons_eq : ∀ (γ : Fin (n + 1) → WSet A κ) (β x z : WSet A κ),
          boundedFormulaVal A (mapBoundVars (colConsMap n) φ)
              (Fin.snoc (Fin.snoc (Fin.snoc γ β) x) z) =
            boundedFormulaVal A ((ofBoundedFormula φ).mapVars (colConsMap n)).toBoundedFormula
              (Fin.snoc (Fin.snoc (Fin.snoc γ β) x) z) := by
        intro γ β x z
        rw [boundedFormulaVal_toBoundedFormula_mapVars,
          boundedFormulaVal_toBoundedFormula_ofBoundedFormula, boundedFormulaVal_mapBoundVars]
      have heq : boundedFormulaVal A (colSentence φ) (![] : Fin 0 → WSet A κ) =
          boundedFormulaVal A (colIntSentence (ofBoundedFormula φ)).toBoundedFormula
            (![] : Fin 0 → WSet A κ) := by
        simp only [colSentence_def, colIntSentence, IntFormula.toBoundedFormula_alls,
          boundedFormulaVal_allsFormula]
        congr 1; funext γ
        simp only [FirstOrder.Language.BoundedFormula.ex, Min.min,
          FirstOrder.Language.BoundedFormula.not, allMem_def, exMem_def, IntFormula.allMem_def,
          IntFormula.exMem_def, IntFormula.toBoundedFormula_imp, IntFormula.toBoundedFormula_ex,
          IntFormula.toBoundedFormula_all, IntFormula.toBoundedFormula_and,
          IntFormula.toBoundedFormula_mem, boundedFormulaVal_imp, boundedFormulaVal_bot,
          boundedFormulaVal_all, boundedFormulaVal_memFormula, termVal_bvar, hant_eq, hcons_eq]
      rw [heq]; exact hv
  | memInd φ =>
      rename_i n
      have hv := validInW_ofBoundedFormula_toBoundedFormula_sentence hcl
        (memIndIntSentence (ofBoundedFormula φ))
        (validInW_memIndSentence (κ := κ) (ofBoundedFormula φ))
      rw [sentenceValidInW_iff, ← boundedFormulaVal_eq_eval_ofBoundedFormula, hvec0] at hv
      rw [IZFAxiom.toSentence_memInd, sentenceValidInW_iff,
        ← boundedFormulaVal_eq_eval_ofBoundedFormula, hvec0]
      have hlift_eq : ∀ (ω : Fin n → WSet A κ) (x y : WSet A κ),
          boundedFormulaVal A (φ.liftAt 1 n) (Fin.snoc (Fin.snoc ω x) y) =
            boundedFormulaVal A
              ((ofBoundedFormula φ).mapVars
                (Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc))).toBoundedFormula
              (Fin.snoc (Fin.snoc ω x) y) := by
        intro ω x y
        rw [boundedFormulaVal_toBoundedFormula_mapVars,
          boundedFormulaVal_toBoundedFormula_ofBoundedFormula,
          boundedFormulaVal_liftAt_one A (Nat.le_succ n)]
        congr 1; ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp
        · simp [j.isLt]
      have heq : boundedFormulaVal A (memIndSentence φ) (![] : Fin 0 → WSet A κ) =
          boundedFormulaVal A (memIndIntSentence (ofBoundedFormula φ)).toBoundedFormula
            (![] : Fin 0 → WSet A κ) := by
        simp only [memIndSentence_def, memIndIntSentence, IntFormula.toBoundedFormula_alls,
          boundedFormulaVal_allsFormula]
        congr 1; funext ω
        simp only [allMem_def, IntFormula.allMem_def, IntFormula.toBoundedFormula_imp,
          IntFormula.toBoundedFormula_all, IntFormula.toBoundedFormula_mem,
          boundedFormulaVal_imp, boundedFormulaVal_all, boundedFormulaVal_memFormula,
          termVal_bvar, boundedFormulaVal_toBoundedFormula_ofBoundedFormula, hlift_eq]
      rw [heq]; exact hv

end IZFAndClassicalZF

end Papers.arxiv_2301_11740
