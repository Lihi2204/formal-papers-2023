module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling,
   "Quantifier-free induction for lists", arXiv:2305.08682, https://arxiv.org/abs/2305.08682,
   DOI: https://doi.org/10.1007/s00153-024-00923-8. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08682.BaseProvability

/-!
# List Concatenation Provability: Identities, Double Induction, and Right Cancellation

Formalizes the constructive Hilbert-calculus derivations for list concatenation over
$\mathcal{L}_1$ and general list extensions from Stefan Hetzl and Jannik Vierling,
*Quantifier-free induction for lists* (`arXiv:2305.08682`, Section 4):

- Right-identity ($X \frown \mathrm{nil} = X$) and associativity
  ($X \frown (Y \frown Z) = (X \frown Y) \frown Z$) from $T_1 + \mathrm{Open}(\mathcal{L}_1)$-IND.
- Single-element right cancellation from $T_1 + \mathrm{Open}(\mathcal{L}_1)$-DIND.
- Reduction of quantifier-free double induction to $\forall_1$-induction modulo $\mathrm{CA}$.
- General right cancellation from $T_1 + \forall_1(\mathcal{L}_1)$-IND.

## Main declarations

- **Append identities** (`Papers.arxiv_2305_08682`):
  `hilbertProves_appendNilRightSentence`, `hilbertProves_appendAssocSentence`.
- **Single-element right cancellation**: `hilbertProves_singleElemRightCancelSentence`.
- **Double induction reduction & general right cancellation**:
  `hilbertProves_doubleInduction_of_forallOne`, `hilbertProves_rightCancelSentence`.

## Source correspondence (`paper.tex`, `arXiv:2305.08682`)

- `\label{lem:8}`: `hilbertProves_appendNilRightSentence`, `hilbertProves_appendAssocSentence`.
- `\label{lem:9}`: `hilbertProves_singleElemRightCancelSentence`.
- `\label{lem:10}`: `hilbertProves_doubleInduction_of_forallOne`.
- `\label{lem:6}`: `hilbertProves_rightCancelSentence`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2305_08682

open FirstOrder MSLanguage HilbertCtx
open scoped FirstOrder.MSLanguage

/-! ### 1. Append Identities, Single-Element Right Cancellation, and Double Induction -/

private lemma mem_union_base1 {S' : listAppendLang.MSTheory} :
    lhomBaseAppend.onSentence listBaseAx1 ∈ theoryListAppend ∪ S' :=
  Set.mem_union_left _ (.inl ⟨listBaseAx1, .inl rfl, rfl⟩)
private lemma mem_union_base2 {S' : listAppendLang.MSTheory} :
    lhomBaseAppend.onSentence listBaseAx2 ∈ theoryListAppend ∪ S' :=
  Set.mem_union_left _ (.inl ⟨listBaseAx2, .inr (Set.mem_singleton _), rfl⟩)
private lemma mem_union_ax1 {S' : listAppendLang.MSTheory} :
    listAppendAx1 ∈ theoryListAppend ∪ S' := Set.mem_union_left _ (.inr (.inl rfl))
private lemma mem_union_ax2 {S' : listAppendLang.MSTheory} :
    listAppendAx2 ∈ theoryListAppend ∪ S' :=
  Set.mem_union_left _ (.inr (.inr (Set.mem_singleton _)))

/-- $T_1 + \mathrm{Open}(\mathcal{L}_1)\text{-}\mathrm{IND}$ proves the right-identity sentence
$\forall X\, (X \frown \mathrm{nil} = X)$. -/
theorem hilbertProves_appendNilRightSentence :
    (theoryListAppend ∪ listInductionSchema lhomBaseAppend
      (openFormulas listAppendLang)).HilbertProves appendNilRightSentence := by
  let T₁ := theoryListAppend ∪ listInductionSchema lhomBaseAppend (openFormulas listAppendLang)
  let φ : listAppendLang.MSBoundedFormula (fun _ ↦ Empty) [.list] :=
    appendTerm (.var (.inr .zero)) (nilTerm lhomBaseAppend) =' .var (.inr .zero)
  have hind : T₁.HilbertProves (listInductionAxiom lhomBaseAppend φ) := .ax (.inr ⟨[], φ, rfl, rfl⟩)
  have hbase : T₁.HilbertProves (φ.substHead (nilTerm lhomBaseAppend)) := by
    rw [show φ.substHead (nilTerm lhomBaseAppend) =
      (appendTerm (nilTerm lhomBaseAppend) (nilTerm lhomBaseAppend) =' nilTerm lhomBaseAppend) by
      rw [MSBoundedFormula.substHead_def]; dsimp only [φ]; simp]
    exact hilbertProves_append_nil_left mem_union_ax1 (nilTerm lhomBaseAppend)
  have hstep : T₁.HilbertProves (((φ.weakenHead .elem ⟹ φ.substBound
      (BVar.cons (M := listAppendLang.MSTerm _)
        (consTerm lhomBaseAppend (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))).all .elem).all .list) := by
    refine .gen ListSort.list (.gen ListSort.elem ?_)
    rw [show (φ.weakenHead .elem ⟹ φ.substBound (BVar.cons (M := listAppendLang.MSTerm _)
          (consTerm lhomBaseAppend (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
          fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))) =
        ((appendTerm (.var (.inr (.succ .zero))) (nilTerm lhomBaseAppend) ='
            .var (.inr (.succ .zero))) ⟹
          (appendTerm (consTerm lhomBaseAppend (.var (.inr .zero)) (.var (.inr (.succ .zero))))
            (nilTerm lhomBaseAppend) ='
            consTerm lhomBaseAppend (.var (.inr .zero)) (.var (.inr (.succ .zero))))) by
      rw [MSBoundedFormula.weakenHead_eq_substBound]; dsimp only [φ]; simp]
    exact ctx_eq_trans (ctx_const (hilbertProves_append_cons_left mem_union_ax2 _ _ _))
      (ctx_consTerm_congr lhomBaseAppend (ctx_eq_refl _) (.id _))
  exact .mp hind (.and_intro hbase hstep)

/-- $T_1 + \mathrm{Open}(\mathcal{L}_1)\text{-}\mathrm{IND}$ proves the associativity sentence
$\forall X\, \forall Y\, \forall Z\, (X \frown (Y \frown Z) = (X \frown Y) \frown Z)$. -/
theorem hilbertProves_appendAssocSentence :
    (theoryListAppend ∪ listInductionSchema lhomBaseAppend
      (openFormulas listAppendLang)).HilbertProves appendAssocSentence := by
  let T₁ := theoryListAppend ∪ listInductionSchema lhomBaseAppend (openFormulas listAppendLang)
  let v (u : BVar [ListSort.list, .list, .list] .list) :
      listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [ListSort.list, .list, .list] r) .list :=
    .var (.inr u)
  let φ : listAppendLang.MSBoundedFormula (fun _ ↦ Empty) [.list, .list, .list] :=
    appendTerm (v .zero) (appendTerm (v (.succ .zero)) (v (.succ (.succ .zero)))) ='
      appendTerm (appendTerm (v .zero) (v (.succ .zero))) (v (.succ (.succ .zero)))
  have hind : T₁.HilbertProves (listInductionAxiom lhomBaseAppend φ) :=
    (hilbertProves_closeAlls_iff _).mpr (.ax (.inr ⟨[.list, .list], φ, rfl, rfl⟩))
  have hbase : T₁.HilbertProves (φ.substHead (nilTerm lhomBaseAppend)) := by
    rw [show φ.substHead (nilTerm lhomBaseAppend) =
      (appendTerm (nilTerm lhomBaseAppend)
          (appendTerm (.var (.inr .zero)) (.var (.inr (.succ .zero)))) ='
        appendTerm (appendTerm (nilTerm lhomBaseAppend) (.var (.inr .zero)))
          (.var (.inr (.succ .zero)))) by
      rw [MSBoundedFormula.substHead_def]; dsimp only [φ, v]; simp]
    refine .mp (φ := ⊤) ?_ hilbertProves_top
    exact ctx_eq_trans (ctx_const (hilbertProves_append_nil_left mem_union_ax1 _))
      (ctx_eq_symm (ctx_appendTerm_congr
        (ctx_const (hilbertProves_append_nil_left mem_union_ax1 _)) (ctx_eq_refl _)))
  have hstep : T₁.HilbertProves (((φ.weakenHead .elem ⟹ φ.substBound
      (BVar.cons (M := listAppendLang.MSTerm _)
        (consTerm lhomBaseAppend (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ u ↦ .var (.inr u.succ.succ))).all .elem).all .list) := by
    refine .gen ListSort.list (.gen ListSort.elem ?_)
    let w (u : BVar [ListSort.elem, .list, .list, .list] .list) :
        listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [ListSort.elem, .list, .list, .list] r) .list :=
      .var (.inr u)
    let x : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [ListSort.elem, .list, .list, .list] r)
        .elem := .var (.inr .zero)
    let x1 := w (.succ .zero); let x2 := w (.succ (.succ .zero))
    let x3 := w (.succ (.succ (.succ .zero)))
    rw [show (φ.weakenHead .elem ⟹ φ.substBound (BVar.cons (M := listAppendLang.MSTerm _)
          (consTerm lhomBaseAppend x x1) fun ⦃_⦄ u ↦ .var (.inr u.succ.succ))) =
        ((appendTerm x1 (appendTerm x2 x3) =' appendTerm (appendTerm x1 x2) x3) ⟹
         (appendTerm (consTerm lhomBaseAppend x x1) (appendTerm x2 x3) ='
          appendTerm (appendTerm (consTerm lhomBaseAppend x x1) x2) x3)) by
      rw [MSBoundedFormula.weakenHead_eq_substBound]; dsimp only [φ, v, w, x, x1, x2, x3]; simp]
    have hax2 : listAppendAx2 ∈ T₁ := mem_union_ax2
    have hL : T₁.HilbertProves
        ((appendTerm x1 (appendTerm x2 x3) =' appendTerm (appendTerm x1 x2) x3) ⟹
          appendTerm (consTerm lhomBaseAppend x x1) (appendTerm x2 x3) ='
            consTerm lhomBaseAppend x (appendTerm (appendTerm x1 x2) x3)) :=
      ctx_eq_trans (ctx_const (hilbertProves_append_cons_left hax2 x x1 (appendTerm x2 x3)))
        (ctx_consTerm_congr lhomBaseAppend (ctx_eq_refl x) (.id _))
    have hR : T₁.HilbertProves
        ((appendTerm x1 (appendTerm x2 x3) =' appendTerm (appendTerm x1 x2) x3) ⟹
          appendTerm (appendTerm (consTerm lhomBaseAppend x x1) x2) x3 ='
            consTerm lhomBaseAppend x (appendTerm (appendTerm x1 x2) x3)) :=
      ctx_eq_trans
        (ctx_appendTerm_congr (ctx_const (hilbertProves_append_cons_left hax2 x x1 x2))
          (ctx_eq_refl x3))
        (ctx_const (hilbertProves_append_cons_left hax2 x (appendTerm x1 x2) x3))
    exact ctx_eq_trans hL (ctx_eq_symm hR)
  exact .gen ListSort.list (.gen ListSort.list (.mp hind (.and_intro hbase hstep)))

private lemma hilbertProves_append_nil_right {T₁ : listAppendLang.MSTheory}
    (h : T₁.HilbertProves appendNilRightSentence) {Γ : List ListSort}
    (t : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list) :
    T₁.HilbertProves (appendTerm t (nilTerm lhomBaseAppend) =' t) := by
  have h0 : T₁.HilbertProves (appendTerm (.var (.inr .zero)) (nilTerm lhomBaseAppend) ='
      .var (.inr .zero)) := .all_self h
  simpa only [substBound_bdEqual, subst_appendTerm, subst_nilTerm, term_subst_var_eq,
    liftBSubst_inr, BVar.cons_zero] using
    hilbertProves_substBound (BVar.cons (M := listAppendLang.MSTerm _) t BVar.elimNil) h0

private lemma hilbertProves_append_assoc {T₁ : listAppendLang.MSTheory}
    (h : T₁.HilbertProves appendAssocSentence) {Γ : List ListSort}
    (t₁ t₂ t₃ : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list) :
    T₁.HilbertProves (appendTerm t₁ (appendTerm t₂ t₃) =' appendTerm (appendTerm t₁ t₂) t₃) := by
  have h0 : T₁.HilbertProves (appendTerm (.var (.inr .zero))
      (appendTerm (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero))))) ='
      appendTerm (appendTerm (.var (.inr .zero)) (.var (.inr (.succ .zero))))
        (.var (.inr (.succ (.succ .zero))))) := .all_self (.all_self (.all_self h))
  simpa only [substBound_bdEqual, subst_appendTerm, term_subst_var_eq, liftBSubst_inr,
    BVar.cons_zero, BVar.cons_succ] using hilbertProves_substBound
    (BVar.cons (M := listAppendLang.MSTerm _) t₁ (BVar.cons (M := listAppendLang.MSTerm _) t₂
      (BVar.cons (M := listAppendLang.MSTerm _) t₃ BVar.elimNil))) h0

private lemma hilbertProves_caseAnalysis_append_open :
    (theoryListAppend ∪ listInductionSchema lhomBaseAppend
      (openFormulas listAppendLang)).HilbertProves (caseAnalysisSentence lhomBaseAppend) := by
  have h0 := hilbertProves_caseAnalysisSentence.onLHom lhomBaseAppend
  change (lhomBaseAppend.onTheory _).HilbertProves (lhomBaseAppend.onSentence _) at h0
  rw [onSentence_caseAnalysisSentence, LHom.comp_id] at h0
  refine h0.mono ?_; rintro _ ⟨σ, hσ | hσ, rfl⟩
  · exact .inl (.inl ⟨σ, hσ, rfl⟩)
  · have hm := onTheory_listInductionSchema_open_subset lhomBaseAppend (LHom.id listBaseLang)
      ⟨σ, hσ, rfl⟩
    rw [LHom.comp_id] at hm; exact .inr hm

private lemma hilbertProves_openInd_of_doubleInd {L : MSLanguage.{u, v, 0} ListSort}
    (ϕ : listBaseLang →ᴸ L) {T : L.MSTheory}
    (hax2 : ϕ.onSentence listBaseAx2 ∈ T) (hdind : listDoubleInductionSchema ϕ (openFormulas L) ⊆ T)
    {Δ : List ListSort} {φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)}
    (hφ : φ ∈ openFormulas L (.list :: Δ)) :
    T.HilbertProves (closeAlls (listInductionAxiom ϕ φ)) := by
  refine (hilbertProves_closeAlls_iff _).mp ?_
  let σ0 : ∀ ⦃s⦄, BVar (.list :: Δ) s →
      L.MSTerm (fun r ↦ Empty ⊕ BVar (.list :: .list :: Δ) r) s :=
    BVar.cons (.var (.inr .zero)) fun ⦃_⦄ v ↦ .var (.inr v.succ.succ)
  let ψ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: .list :: Δ) :=
    ((.var (.inr .zero) : L.MSTerm _ .list) =' .var (.inr (.succ .zero))) ⟹ φ.substBound σ0
  have hψQF : ψ ∈ openFormulas L (.list :: .list :: Δ) := by
    rw [mem_openFormulas_iff, MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_imp]
    exact Bool.and_eq_true_iff.mpr ⟨rfl, MSBoundedFormula.isQF_iff.mp (isQF_substBound hφ σ0)⟩
  have hd : T.HilbertProves (listDoubleInductionAxiom ϕ ψ) :=
    (hilbertProves_closeAlls_iff _).mpr (.ax (hdind ⟨Δ, ψ, hψQF, rfl⟩))
  let step1Body : L.MSBoundedFormula (fun _ ↦ Empty) (.elem :: .list :: Δ) :=
    φ.weakenHead .elem ⟹ φ.substBound (BVar.cons (M := L.MSTerm _)
      (consTerm ϕ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
      fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))
  let ctx : L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
    φ.substHead (nilTerm ϕ) ⊓ (step1Body.all .elem).all .list
  have hbase1 : T.HilbertProves (ctx ⟹ (ψ.substBound (BVar.cons (M := L.MSTerm _)
      (.var (.inr .zero)) (BVar.cons (M := L.MSTerm _) (nilTerm ϕ)
        fun ⦃_⦄ v ↦ .var (.inr v.succ)))).all .list) := by
    refine ctx_all_intro ?_
    rw [show ψ.substBound (BVar.cons (M := L.MSTerm _) (.var (.inr .zero))
          (BVar.cons (M := L.MSTerm _) (nilTerm ϕ) fun ⦃_⦄ v ↦ .var (.inr v.succ))) =
        (((.var (.inr .zero) : L.MSTerm _ .list) =' nilTerm ϕ) ⟹ φ) by
      dsimp only [ψ, σ0]
      rw [MSBoundedFormula.substBound_imp, MSBoundedFormula.substBound_substBound]
      refine congrArg₂ MSBoundedFormula.imp (by simp) ?_
      conv_rhs => rw [← MSBoundedFormula.substBound_id φ]
      exact congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ by cases u <;> simp)]
    refine curry (ctx_mp ?_ ((and_fst _ _).imp_trans (and_fst _ _)))
    have hcg := substBound_congr_imp (T := T) φ
      (ctx := ctx.weakenHead .list ⊓ (.var (.inr .zero) =' nilTerm ϕ))
      (σ₁ := fun ⦃_⦄ u ↦ ((BVar.cons (M := L.MSTerm _) (nilTerm ϕ)
        fun ⦃_⦄ v ↦ .var (.inr v)) u).subst (liftBSubst fun ⦃_⦄ v ↦ .var (.inr v.succ)))
      (σ₂ := fun ⦃_⦄ u ↦ .var (.inr u)) (fun ⦃_⦄ u ↦ by
        cases u with
        | zero => simpa using ctx_eq_symm (and_snd _ _)
        | succ _ => exact ctx_eq_refl _)
    rw [MSBoundedFormula.substBound_id] at hcg
    have heq_ant : (φ.substHead (nilTerm ϕ)).weakenHead .list =
        φ.substBound (fun ⦃_⦄ u ↦ ((BVar.cons (M := L.MSTerm _) (nilTerm ϕ)
          fun ⦃_⦄ v ↦ .var (.inr v)) u).subst (liftBSubst fun ⦃_⦄ v ↦ .var (.inr v.succ))) := by
      rw [MSBoundedFormula.substHead_def, MSBoundedFormula.weakenHead_eq_substBound,
        MSBoundedFormula.substBound_substBound]; rfl
    rw [← heq_ant] at hcg; exact hcg
  have hbase2 : T.HilbertProves (ctx ⟹ (ψ.substBound (BVar.cons (M := L.MSTerm _) (nilTerm ϕ)
      (BVar.cons (M := L.MSTerm _) (.var (.inr .zero))
        fun ⦃_⦄ v ↦ .var (.inr v.succ)))).all .list) := by
    refine ctx_all_intro ?_
    rw [show ψ.substBound (BVar.cons (M := L.MSTerm _) (nilTerm ϕ)
          (BVar.cons (M := L.MSTerm _) (.var (.inr .zero)) fun ⦃_⦄ v ↦ .var (.inr v.succ))) =
        ((nilTerm ϕ =' (.var (.inr .zero) : L.MSTerm _ .list)) ⟹
          (φ.substHead (nilTerm ϕ)).weakenHead .list) by
      dsimp only [ψ, σ0]
      rw [MSBoundedFormula.substHead_def, MSBoundedFormula.weakenHead_eq_substBound,
        MSBoundedFormula.substBound_substBound, MSBoundedFormula.substBound_imp,
        MSBoundedFormula.substBound_substBound]
      exact congrArg₂ MSBoundedFormula.imp (by simp)
        (congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ by cases u <;> simp))]
    exact (and_fst _ _).imp_trans (.logicAx (.propK _ _))
  have hstep : T.HilbertProves (ctx ⟹ (((((ψ.weakenHead .elem).weakenHead .elem ⟹
      ψ.substBound (BVar.cons (M := L.MSTerm _)
        (consTerm ϕ (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))))
        (BVar.cons (M := L.MSTerm _)
          (consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ (.succ (.succ .zero))))))
          fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ)))).all ListSort.elem).all
        ListSort.elem).all ListSort.list).all ListSort.list) := by
    refine ctx_alls_intro [ListSort.elem, ListSort.elem, ListSort.list, ListSort.list] (curry ?_)
    let Ξ4 : List ListSort := [.elem, .elem, .list, .list]
    let u4 {s} (w : BVar (Ξ4 ++ Δ) s) : L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ4 ++ Δ) r) s :=
      .var (.inr w)
    let y := u4 .zero; let x := u4 (.succ .zero)
    let X := u4 (.succ (.succ .zero)); let Y := u4 (.succ (.succ (.succ .zero)))
    have hψw : (ψ.weakenHead .elem).weakenHead .elem =
        ((X =' Y) ⟹ φ.substBound (BVar.cons X fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ))) := by
      dsimp only [ψ, σ0]
      rw [weakenHead2_eq_substBound, MSBoundedFormula.substBound_imp,
        MSBoundedFormula.substBound_substBound]
      exact congrArg₂ MSBoundedFormula.imp (by simp [X, Y, u4])
        (congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ by cases u <;> simp [X, u4]))
    have hψc : ψ.substBound (BVar.cons (M := L.MSTerm _) (consTerm ϕ x X)
        (BVar.cons (M := L.MSTerm _) (consTerm ϕ y Y)
          fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ))) =
        ((consTerm ϕ x X =' consTerm ϕ y Y) ⟹ φ.substBound (BVar.cons (consTerm ϕ x X)
          fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ))) := by
      dsimp only [ψ, σ0]
      rw [MSBoundedFormula.substBound_imp, MSBoundedFormula.substBound_substBound]
      exact congrArg₂ MSBoundedFormula.imp (by simp)
        (congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ by cases u <;> simp))
    rw [hψw, hψc]; refine curry ?_
    let gctx := (ctx.weakenAppend Ξ4 ⊓ ((X =' Y) ⟹
      φ.substBound (BVar.cons X fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ)))) ⊓
      (consTerm ϕ x X =' consTerm ϕ y Y)
    have hφX : T.HilbertProves (gctx ⟹
        φ.substBound (BVar.cons X fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ))) :=
      ctx_mp ((and_fst _ _).imp_trans (and_snd _ _))
        ((and_snd _ _).imp_trans
          ((hilbertProves_cons_inj ϕ hax2 x X y Y).imp_trans (and_snd _ _)))
    have hst1 := (hilbertProves_substBound_imp
        (fun ⦃_⦄ v ↦ (.var (.inr (BVar.inrAppend Ξ4 v)) :
          L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ4 ++ Δ) r) _))
        (and_snd _ _ : T.HilbertProves (ctx ⟹ step1Body.alls [.elem, .list]))).imp_trans
      (alls_subst_inst_imp [ListSort.elem, ListSort.list] step1Body _
        (BVar.cons (M := L.MSTerm _) x (BVar.cons (M := L.MSTerm _) X BVar.elimNil)))
    rw [← weakenAppend_eq_substBound] at hst1
    have hst2 : T.HilbertProves (gctx ⟹
        (φ.substBound (BVar.cons X fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ)) ⟹
         φ.substBound (BVar.cons (consTerm ϕ x X)
           fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ)))) := by
      refine cast_concl (((and_fst _ _).imp_trans (and_fst _ _)).imp_trans hst1) ?_
      dsimp only [step1Body]
      rw [MSBoundedFormula.substBound_imp, MSBoundedFormula.weakenHead_eq_substBound,
        MSBoundedFormula.substBound_substBound, MSBoundedFormula.substBound_substBound]
      refine congrArg₂ MSBoundedFormula.imp (congrArg φ.substBound ?_) (congrArg φ.substBound ?_)
      · funext _ u; cases u <;> simp [Ξ4, BVar.inrAppend_cons, BVar.inrAppend_nil, X, u4]
      · funext _ u; cases u <;> simp [Ξ4, BVar.inrAppend_cons, BVar.inrAppend_nil, x, X, u4]
    exact ctx_mp hst2 hφX
  have hall2 : T.HilbertProves (ctx ⟹ ψ.alls [ListSort.list, ListSort.list]) :=
    (ctx_and_intro (ctx_and_intro hbase1 hbase2) hstep).imp_trans hd
  refine ctx_all_intro ?_
  have hw2 : T.HilbertProves (ctx.weakenHead .list ⟹
      (ψ.alls [ListSort.list, ListSort.list]).substBound (fun ⦃_⦄ v ↦ .var (.inr v.succ))) := by
    rw [← MSBoundedFormula.weakenHead_eq_substBound]; exact .weaken ListSort.list hall2
  have hdiag := hw2.imp_trans (alls_subst_inst_imp [ListSort.list, ListSort.list] ψ _
    (BVar.cons (M := L.MSTerm _) (.var (.inr .zero))
      (BVar.cons (M := L.MSTerm _) (.var (.inr .zero)) BVar.elimNil)))
  have hdiag' : T.HilbertProves (ctx.weakenHead .list ⟹
      (((.var (.inr .zero) : L.MSTerm _ .list) =' .var (.inr .zero)) ⟹ φ)) := by
    refine cast_concl hdiag ?_; dsimp only [ψ, σ0]
    rw [MSBoundedFormula.substBound_imp, MSBoundedFormula.substBound_substBound]
    refine congrArg₂ MSBoundedFormula.imp (by simp) ?_
    conv_rhs => rw [← MSBoundedFormula.substBound_id φ]
    exact congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ by cases u <;> simp)
  exact ctx_mp hdiag' (ctx_eq_refl (.var (.inr .zero)))

private lemma hilbertProves_nil_ne_append_sng {T₁ : listAppendLang.MSTheory}
    (hbase1 : lhomBaseAppend.onSentence listBaseAx1 ∈ T₁)
    (hax1 : listAppendAx1 ∈ T₁) (hax2 : listAppendAx2 ∈ T₁)
    (hca : T₁.HilbertProves (caseAnalysisSentence lhomBaseAppend)) {Γ : List ListSort}
    (x : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem)
    (u : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list) :
    T₁.HilbertProves (∼(nilTerm lhomBaseAppend ='
      appendTerm u (consTerm lhomBaseAppend x (nilTerm lhomBaseAppend)))) := by
  let nilT {Ξ} : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Ξ r) .list := nilTerm lhomBaseAppend
  let sng := consTerm lhomBaseAppend x nilT
  let ctx := nilT =' appendTerm u sng
  let shift2 : ∀ ⦃r⦄, Empty ⊕ BVar Γ r → Empty ⊕ BVar (.elem :: .list :: Γ) r :=
    fun ⦃_⦄ ↦ Sum.map id fun v ↦ v.succ.succ
  refine ctx_or_elim (ctx_const (hilbertProves_caseAnalysis_inst lhomBaseAppend hca u)) ?_ ?_
  · have heq2 := ctx_eq_trans (ctx_eq_trans (and_fst (T := T₁) ctx (u =' nilT))
        (ctx_appendTerm_congr (and_snd ctx (u =' nilT)) (ctx_eq_refl sng)))
      (ctx_const (hilbertProves_append_nil_left hax1 sng))
    exact ctx_mp (ctx_const (hilbertProves_nil_ne_cons lhomBaseAppend hbase1 x nilT)) heq2
  · refine ctx_ex_elim (and_snd _ _) (ctx_ex_elim (and_snd _ _) ?_)
    let eqC := u.relabel shift2 =' consTerm lhomBaseAppend (.var (.inr .zero))
      (.var (.inr (.succ .zero)))
    have hc0 : T₁.HilbertProves (((((ctx ⊓ (eqC.ex ListSort.elem).ex ListSort.list).weakenHead
          ListSort.list ⊓ eqC.ex ListSort.elem).weakenHead ListSort.elem) ⊓ eqC) ⟹
        nilT =' appendTerm (u.relabel shift2)
          (consTerm lhomBaseAppend (x.relabel shift2) nilT)) := by
      refine cast_concl ((and_fst _ _).imp_trans ((and_fst _ _).imp_trans (and_fst _ _))) ?_
      change (ctx.weakenHead ListSort.list).weakenHead ListSort.elem = _
      rw [weakenHead2_eq_substBound]; dsimp only [ctx, sng, nilT]
      rw [substBound_bdEqual, subst_nilTerm, subst_appendTerm, subst_consTerm, subst_nilTerm,
        term_subst_shift2, term_subst_shift2]
    have heq2 :=
      ctx_eq_trans (ctx_eq_trans hc0 (ctx_appendTerm_congr (and_snd _ _) (ctx_eq_refl _)))
        (ctx_const (hilbertProves_append_cons_left hax2 _ _ _))
    exact ctx_mp (ctx_const (hilbertProves_nil_ne_cons lhomBaseAppend hbase1 _ _)) heq2

private lemma hilbertProves_sng_eq_append_sng {T₁ : listAppendLang.MSTheory}
    (hbase1 : lhomBaseAppend.onSentence listBaseAx1 ∈ T₁)
    (hbase2 : lhomBaseAppend.onSentence listBaseAx2 ∈ T₁)
    (hax1 : listAppendAx1 ∈ T₁) (hax2 : listAppendAx2 ∈ T₁)
    (hca : T₁.HilbertProves (caseAnalysisSentence lhomBaseAppend)) {Γ : List ListSort}
    (x : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .elem)
    (z : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) .list) :
    T₁.HilbertProves (consTerm lhomBaseAppend x (nilTerm lhomBaseAppend) ='
      appendTerm z (consTerm lhomBaseAppend x (nilTerm lhomBaseAppend)) ⟹
      z =' nilTerm lhomBaseAppend) := by
  let nilT {Ξ} : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Ξ r) .list := nilTerm lhomBaseAppend
  let sng := consTerm lhomBaseAppend x nilT
  let ctx := sng =' appendTerm z sng
  let shift2 : ∀ ⦃r⦄, Empty ⊕ BVar Γ r → Empty ⊕ BVar (.elem :: .list :: Γ) r :=
    fun ⦃_⦄ ↦ Sum.map id fun v ↦ v.succ.succ
  refine ctx_or_elim (ctx_const (hilbertProves_caseAnalysis_inst lhomBaseAppend hca z))
    (and_snd _ _) (ctx_ex_elim (and_snd _ _) (ctx_ex_elim (and_snd _ _) (ctx_efq ?_)))
  let eqC := z.relabel shift2 =' consTerm lhomBaseAppend (.var (.inr .zero))
    (.var (.inr (.succ .zero)))
  have hc0 : T₁.HilbertProves (((((ctx ⊓ (eqC.ex ListSort.elem).ex ListSort.list).weakenHead
        ListSort.list ⊓ eqC.ex ListSort.elem).weakenHead ListSort.elem) ⊓ eqC) ⟹
      consTerm lhomBaseAppend (x.relabel shift2) nilT ='
        appendTerm (z.relabel shift2) (consTerm lhomBaseAppend (x.relabel shift2) nilT)) := by
    refine cast_concl ((and_fst _ _).imp_trans ((and_fst _ _).imp_trans (and_fst _ _))) ?_
    change (ctx.weakenHead ListSort.list).weakenHead ListSort.elem = _
    rw [weakenHead2_eq_substBound]; dsimp only [ctx, sng, nilT]
    rw [substBound_bdEqual, subst_consTerm, subst_nilTerm, subst_appendTerm, subst_consTerm,
      subst_nilTerm, term_subst_shift2, term_subst_shift2]
  have heq2 := ctx_eq_trans (ctx_eq_trans hc0 (ctx_appendTerm_congr (and_snd _ _) (ctx_eq_refl _)))
    (ctx_const (hilbertProves_append_cons_left hax2 _ _ _))
  have hinj := heq2.imp_trans ((hilbertProves_cons_inj lhomBaseAppend hbase2 _ _ _ _).imp_trans
    (and_snd _ _))
  exact ctx_mp (ctx_const (hilbertProves_nil_ne_append_sng hbase1 hax1 hax2 hca
    (x.relabel shift2) (.var (.inr (.succ .zero))))) hinj

/-- $T_1 + \mathrm{Open}(\mathcal{L}_1)\text{-}\mathrm{DIND}$ proves single-element right
cancellation $\forall x\, \forall Y\, \forall Z\, (Y \frown \mathrm{cons}(x, \mathrm{nil}) =
Z \frown \mathrm{cons}(x, \mathrm{nil}) \to Y = Z)$. -/
theorem hilbertProves_singleElemRightCancelSentence :
    (theoryListAppend ∪ listDoubleInductionSchema lhomBaseAppend
      (openFormulas listAppendLang)).HilbertProves singleElemRightCancelSentence := by
  let Td := theoryListAppend ∪ listDoubleInductionSchema lhomBaseAppend
    (openFormulas listAppendLang)
  have hca : Td.HilbertProves (caseAnalysisSentence lhomBaseAppend) := by
    refine hilbertProves_of_forall_mem ?_ hilbertProves_caseAnalysis_append_open
    rintro σ (hσ | ⟨Δ, ψ, hψ, rfl⟩)
    · exact .ax (.inl hσ)
    · exact hilbertProves_openInd_of_doubleInd lhomBaseAppend mem_union_base2
        Set.subset_union_right hψ
  let nilT {Ξ} : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Ξ r) .list := nilTerm lhomBaseAppend
  let sng {Ξ} (x : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Ξ r) .elem) :=
    consTerm lhomBaseAppend x nilT
  let φ : listAppendLang.MSBoundedFormula (fun _ ↦ Empty) [.list, .list, .elem] :=
    (appendTerm (.var (.inr .zero)) (sng (.var (.inr (.succ (.succ .zero))))) ='
      appendTerm (.var (.inr (.succ .zero))) (sng (.var (.inr (.succ (.succ .zero)))))) ⟹
      (.var (.inr .zero) =' .var (.inr (.succ .zero)))
  have hd : Td.HilbertProves (listDoubleInductionAxiom lhomBaseAppend φ) :=
    (hilbertProves_closeAlls_iff _).mpr (.ax (.inr ⟨[.elem], φ, rfl, rfl⟩))
  have hb1 : Td.HilbertProves ((φ.substBound (BVar.cons (M := listAppendLang.MSTerm _)
      (.var (.inr .zero)) (BVar.cons (M := listAppendLang.MSTerm _) nilT
        fun ⦃_⦄ v ↦ .var (.inr v.succ)))).all .list) := by
    refine .gen ListSort.list ?_
    let s1 : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [ListSort.list, .elem] r) .list :=
      sng (.var (.inr (.succ .zero)))
    rw [show φ.substBound (BVar.cons (M := listAppendLang.MSTerm _) (.var (.inr .zero))
          (BVar.cons (M := listAppendLang.MSTerm _) nilT fun ⦃_⦄ v ↦ .var (.inr v.succ))) =
        ((appendTerm (.var (.inr .zero)) s1 =' appendTerm nilT s1) ⟹
          (.var (.inr .zero) =' nilT)) by dsimp only [φ, s1, sng, nilT]; simp]
    have heq : Td.HilbertProves
        ((appendTerm (.var (.inr .zero)) s1 =' appendTerm nilT s1) ⟹
          (appendTerm (.var (.inr .zero)) s1 =' s1)) :=
      ctx_eq_trans (.id _) (ctx_const (hilbertProves_append_nil_left mem_union_ax1 s1))
    exact (ctx_eq_symm heq).imp_trans (hilbertProves_sng_eq_append_sng mem_union_base1
      mem_union_base2 mem_union_ax1 mem_union_ax2 hca (.var (.inr (.succ .zero)))
      (.var (.inr .zero)))
  have hb2 : Td.HilbertProves ((φ.substBound (BVar.cons (M := listAppendLang.MSTerm _) nilT
      (BVar.cons (M := listAppendLang.MSTerm _) (.var (.inr .zero))
        fun ⦃_⦄ v ↦ .var (.inr v.succ)))).all .list) := by
    refine .gen ListSort.list ?_
    let s1 : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [ListSort.list, .elem] r) .list :=
      sng (.var (.inr (.succ .zero)))
    rw [show φ.substBound (BVar.cons (M := listAppendLang.MSTerm _) nilT
          (BVar.cons (M := listAppendLang.MSTerm _) (.var (.inr .zero))
            fun ⦃_⦄ v ↦ .var (.inr v.succ))) =
        ((appendTerm nilT s1 =' appendTerm (.var (.inr .zero)) s1) ⟹
          (nilT =' .var (.inr .zero))) by dsimp only [φ, s1, sng, nilT]; simp]
    have heq : Td.HilbertProves
        ((appendTerm nilT s1 =' appendTerm (.var (.inr .zero)) s1) ⟹
          (s1 =' appendTerm (.var (.inr .zero)) s1)) :=
      ctx_eq_trans (ctx_eq_symm (ctx_const (hilbertProves_append_nil_left mem_union_ax1 s1)))
        (.id _)
    exact ctx_eq_symm (heq.imp_trans (hilbertProves_sng_eq_append_sng mem_union_base1
      mem_union_base2 mem_union_ax1 mem_union_ax2 hca
      (.var (.inr (.succ .zero))) (.var (.inr .zero))))
  have hst : Td.HilbertProves ((((((φ.weakenHead .elem).weakenHead .elem ⟹ φ.substBound
      (BVar.cons (M := listAppendLang.MSTerm _)
        (consTerm lhomBaseAppend (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))))
        (BVar.cons (M := listAppendLang.MSTerm _)
          (consTerm lhomBaseAppend (.var (.inr .zero))
            (.var (.inr (.succ (.succ (.succ .zero))))))
          fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ)))).all ListSort.elem).all
        ListSort.elem).all ListSort.list).all ListSort.list) := by
    refine .gen ListSort.list (.gen ListSort.list (.gen ListSort.elem (.gen ListSort.elem ?_)))
    let u5 {s} (w : BVar [ListSort.elem, .elem, .list, .list, .elem] s) :
        listAppendLang.MSTerm
          (fun r ↦ Empty ⊕ BVar [ListSort.elem, .elem, .list, .list, .elem] r) s := .var (.inr w)
    let z := u5 .zero; let y := u5 (.succ .zero)
    let Y := u5 (.succ (.succ .zero)); let Z := u5 (.succ (.succ (.succ .zero)))
    let x := u5 (.succ (.succ (.succ (.succ .zero))))
    rw [show ((φ.weakenHead .elem).weakenHead .elem ⟹ φ.substBound
          (BVar.cons (M := listAppendLang.MSTerm _) (consTerm lhomBaseAppend y Y)
            (BVar.cons (M := listAppendLang.MSTerm _) (consTerm lhomBaseAppend z Z)
              fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ)))) =
        (((appendTerm Y (sng x) =' appendTerm Z (sng x)) ⟹ (Y =' Z)) ⟹
         ((appendTerm (consTerm lhomBaseAppend y Y) (sng x) ='
           appendTerm (consTerm lhomBaseAppend z Z) (sng x)) ⟹
          (consTerm lhomBaseAppend y Y =' consTerm lhomBaseAppend z Z))) by
      rw [weakenHead2_eq_substBound]; dsimp only [φ, sng, nilT, z, y, Y, Z, x, u5]; simp]
    refine curry ?_
    let gctx := ((appendTerm Y (sng x) =' appendTerm Z (sng x)) ⟹ (Y =' Z)) ⊓
      (appendTerm (consTerm lhomBaseAppend y Y) (sng x) ='
        appendTerm (consTerm lhomBaseAppend z Z) (sng x))
    have hc2 : Td.HilbertProves (gctx ⟹
        consTerm lhomBaseAppend y (appendTerm Y (sng x)) ='
          consTerm lhomBaseAppend z (appendTerm Z (sng x))) :=
      ctx_eq_trans (ctx_eq_trans (ctx_eq_symm (ctx_const (hilbertProves_append_cons_left
        mem_union_ax2 y Y (sng x)))) (and_snd _ _))
        (ctx_const (hilbertProves_append_cons_left mem_union_ax2 z Z (sng x)))
    have hinj := hc2.imp_trans (hilbertProves_cons_inj lhomBaseAppend mem_union_base2 _ _ _ _)
    exact ctx_consTerm_congr lhomBaseAppend (hinj.imp_trans (and_fst _ _))
      (ctx_mp (and_fst _ _) (hinj.imp_trans (and_snd _ _)))
  have hφ : Td.HilbertProves φ :=
    .all_self (.all_self (.mp hd (.and_intro (.and_intro hb1 hb2) hst)))
  have hperm := hilbertProves_substBound (Δ := [.elem, .list, .list])
    (BVar.cons (M := listAppendLang.MSTerm _) (.var (.inr (.succ .zero)))
      (BVar.cons (M := listAppendLang.MSTerm _) (.var (.inr (.succ (.succ .zero))))
        (BVar.cons (M := listAppendLang.MSTerm _) (.var (.inr .zero)) BVar.elimNil))) hφ
  change Td.HilbertProves (((((appendTerm (.var (.inr (.succ .zero)))
      (sng (.var (.inr .zero))) ='
    appendTerm (.var (.inr (.succ (.succ .zero)))) (sng (.var (.inr .zero)))) ⟹
    (.var (.inr (.succ .zero)) =' .var (.inr (.succ (.succ .zero))))).all .elem).all
      .list).all .list)
  refine .gen ListSort.list (.gen ListSort.list (.gen ListSort.elem ?_))
  exact cast_proves hperm (by dsimp only [φ, sng, nilT]; simp)

/-- Modulo the case-analysis sentence $\mathrm{CA}$, one-step list induction for strict prenex
universal $\forall_1(L)$-formulas proves simultaneous (double) list induction for quantifier-free
$L$-formulas. -/
theorem hilbertProves_doubleInduction_of_forallOne {L : MSLanguage.{u, v, 0} ListSort}
    (ϕ : listBaseLang →ᴸ L) {Δ : List ListSort}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: .list :: Δ)}
    (hφ : φ ∈ openFormulas L (.list :: .list :: Δ)) :
    (insert (caseAnalysisSentence ϕ)
      (listInductionSchema ϕ (forallOneFormulas L))).HilbertProves
      (closeAlls (listDoubleInductionAxiom ϕ φ)) := by
  refine (hilbertProves_closeAlls_iff _).mp ?_
  let T := insert (caseAnalysisSentence ϕ) (listInductionSchema ϕ (forallOneFormulas L))
  have hca : T.HilbertProves (caseAnalysisSentence ϕ) := .ax (.inl rfl)
  let ψ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ) := φ.all .list
  have hψP : ψ ∈ forallOneFormulas L (.list :: Δ) :=
    MSBoundedFormula.IsPrenexUniversal.all ListSort.list (.of_isQF (mem_openFormulas_iff.mp hφ))
  have hind : T.HilbertProves (listInductionAxiom ϕ ψ) :=
    (hilbertProves_closeAlls_iff _).mpr (.ax (.inr ⟨Δ, ψ, hψP, rfl⟩))
  let tail1 : ∀ ⦃s⦄, BVar Δ s → L.MSTerm (fun r ↦ Empty ⊕ BVar (.list :: Δ) r) s :=
    fun ⦃_⦄ v ↦ .var (.inr v.succ)
  let base1Body := φ.substBound (BVar.cons (M := L.MSTerm _) (.var (.inr .zero))
    (BVar.cons (M := L.MSTerm _) (nilTerm ϕ) tail1))
  let base2Body := φ.substBound (BVar.cons (M := L.MSTerm _) (nilTerm ϕ)
    (BVar.cons (M := L.MSTerm _) (.var (.inr .zero)) tail1))
  let tail2 : ∀ ⦃s⦄, BVar Δ s →
      L.MSTerm (fun r ↦ Empty ⊕ BVar (.elem :: .elem :: .list :: .list :: Δ) r) s :=
    fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ)
  let step2Body := (φ.weakenHead .elem).weakenHead .elem ⟹ φ.substBound
    (BVar.cons (M := L.MSTerm _)
      (consTerm ϕ (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))))
      (BVar.cons (M := L.MSTerm _)
        (consTerm ϕ (.var (.inr .zero)) (.var (.inr (.succ (.succ (.succ .zero)))))) tail2))
  let ctx : L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
    base1Body.all .list ⊓ base2Body.all .list ⊓
      (((step2Body.all .elem).all .elem).all .list).all .list
  have hbase : T.HilbertProves (ctx ⟹ ψ.substHead (nilTerm ϕ)) := by
    refine cast_concl ((and_fst _ _).imp_trans (and_fst _ _)) ?_
    symm; dsimp only [ψ, base1Body, tail1]
    rw [MSBoundedFormula.substHead_def, MSBoundedFormula.substBound_all]
    congr 1; congr 1; funext _ u; cases u with | zero => rfl | succ w => cases w <;> simp
  have hstep : T.HilbertProves (ctx ⟹ ((ψ.weakenHead .elem ⟹ ψ.substBound
      (BVar.cons (M := L.MSTerm _)
        (consTerm ϕ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))).all .elem).all .list) := by
    refine ctx_all_intro (ctx_all_intro (curry ?_))
    let σc : ∀ ⦃s⦄, BVar (.list :: Δ) s →
        L.MSTerm (fun r ↦ Empty ⊕ BVar (.elem :: .list :: Δ) r) s :=
      BVar.cons (consTerm ϕ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ)
    let σgoal : ∀ ⦃s⦄, BVar (.list :: .list :: Δ) s →
        L.MSTerm (fun r ↦ Empty ⊕ BVar (.list :: .elem :: .list :: Δ) r) s :=
      BVar.cons (.var (.inr .zero))
        (BVar.cons (consTerm ϕ (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))))
          fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ))
    have hψsub : ψ.substBound σc = (φ.substBound σgoal).all .list := by
      dsimp only [ψ, σc, σgoal]; rw [MSBoundedFormula.substBound_all]
      congr 1; congr 1; funext _ u; cases u with | zero => rfl | succ w => cases w <;> simp
    rw [hψsub]; refine ctx_all_intro ?_
    let C₁ := ((ctx.weakenHead .list).weakenHead .elem ⊓ ψ.weakenHead .elem).weakenHead .list
    refine ctx_or_elim
      (ctx_const (hilbertProves_caseAnalysis_inst ϕ hca (.var (.inr .zero)))) ?_ ?_
    · have hb2_ctx : C₁ =
          ((ctx.substBound (fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ))) ⊓
            (ψ.weakenHead .elem).weakenHead .list) := by
        dsimp only [C₁]; simp only [weakenHead_inf]; congr 1
        rw [weakenHead2_eq_substBound, MSBoundedFormula.weakenHead_eq_substBound,
          MSBoundedFormula.substBound_substBound]; rfl
      have hb2_1 := (cast_concl (and_fst (T := T) C₁ (.var (.inr .zero) =' nilTerm ϕ)) hb2_ctx)
        |>.imp_trans ((and_fst _ _).imp_trans (hilbertProves_substBound_imp _
          ((and_fst _ _).imp_trans (and_snd _ _) : T.HilbertProves (ctx ⟹ base2Body.alls [.list]))))
        |>.imp_trans (alls_subst_inst_imp [ListSort.list] base2Body _
          (BVar.cons (consTerm ϕ (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))))
            BVar.elimNil))
      have hb2_2 : T.HilbertProves (_ ⟹ φ.substBound (BVar.cons (nilTerm ϕ)
          (BVar.cons (consTerm ϕ (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))))
            fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ)))) :=
        cast_concl hb2_1 <| by
          dsimp only [base2Body, tail1]; rw [MSBoundedFormula.substBound_substBound]
          congr 1; funext _ u; cases u with | zero => simp | succ w => cases w <;> simp
      refine ctx_mp (substBound_congr_imp φ fun ⦃_⦄ u ↦ ?_) hb2_2
      cases u with | zero => exact ctx_eq_symm (and_snd _ _) | succ _ => exact ctx_eq_refl _
    · refine ctx_ex_elim (and_snd _ _) (ctx_ex_elim (and_snd _ _) ?_)
      let Γ₅ := ListSort.elem :: .list :: .list :: .elem :: .list :: Δ
      let u5 {s} (w : BVar Γ₅ s) : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ₅ r) s := .var (.inr w)
      let x' := u5 .zero; let X' := u5 (.succ .zero); let X := u5 (.succ (.succ .zero))
      let y := u5 (.succ (.succ (.succ .zero))); let Y := u5 (.succ (.succ (.succ (.succ .zero))))
      let eqCons : L.MSBoundedFormula (fun _ ↦ Empty) Γ₅ := X =' consTerm ϕ x' X'
      let C₃ := (((C₁.weakenHead ListSort.list).weakenHead ListSort.elem ⊓
        (((eqCons.ex ListSort.elem).ex ListSort.list).weakenHead ListSort.list).weakenHead
          ListSort.elem) ⊓ (eqCons.ex ListSort.elem).weakenHead ListSort.elem) ⊓ eqCons
      have hC1 : T.HilbertProves (C₃ ⟹ (C₁.weakenHead .list).weakenHead .elem) :=
        (and_fst _ _).imp_trans ((and_fst _ _).imp_trans (and_fst _ _))
      have hC1_eq : (C₁.weakenHead .list).weakenHead .elem =
          (ctx.substBound (fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ.succ)) ⊓
            (φ.alls [ListSort.list]).substBound (BVar.cons Y
              fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ.succ))) := by
        dsimp only [C₁, ψ]; simp only [weakenHead_inf]; congr 1
        · rw [weakenHead2_eq_substBound, weakenHead2_eq_substBound,
            MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.substBound_substBound,
            MSBoundedFormula.substBound_substBound]; rfl
        · rw [weakenHead2_eq_substBound, weakenHead2_eq_substBound,
            MSBoundedFormula.substBound_substBound]
          congr 1; funext _ u; cases u <;> simp [Y, u5]
      rw [hC1_eq] at hC1
      have hIH2 := (hC1.imp_trans (and_snd _ _)).imp_trans
        (alls_subst_inst_imp [ListSort.list] φ _ (BVar.cons X' BVar.elimNil))
      have hst2 := ((hC1.imp_trans (and_fst _ _)).imp_trans (hilbertProves_substBound_imp _
          (and_snd _ _ : T.HilbertProves (ctx ⟹ step2Body.alls [.elem, .elem, .list, .list]))))
        |>.imp_trans (alls_subst_inst_imp [ListSort.elem, ListSort.elem, ListSort.list,
          ListSort.list] step2Body _
          (BVar.cons (M := L.MSTerm _) y (BVar.cons (M := L.MSTerm _) x'
            (BVar.cons (M := L.MSTerm _) X' (BVar.cons (M := L.MSTerm _) Y BVar.elimNil)))))
      have hcons_goal : T.HilbertProves (C₃ ⟹ φ.substBound (BVar.cons (consTerm ϕ x' X')
          (BVar.cons (consTerm ϕ y Y) fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ.succ)))) := by
        refine ctx_mp (cast_concl hst2 ?_) hIH2
        dsimp only [step2Body, tail2]
        rw [MSBoundedFormula.substBound_imp, weakenHead2_eq_substBound,
          MSBoundedFormula.substBound_substBound, MSBoundedFormula.substBound_substBound]
        refine congrArg₂ MSBoundedFormula.imp (congrArg φ.substBound ?_)
          (congrArg φ.substBound ?_)
        · funext _ u; cases u with | zero => simp | succ w => cases w <;> simp
        · funext _ u; cases u with | zero => simp | succ w => cases w <;> simp
      refine cast_concl (ctx_mp (substBound_congr_imp φ
        (σ₂ := BVar.cons X (BVar.cons (consTerm ϕ y Y)
          fun ⦃_⦄ v ↦ .var (.inr v.succ.succ.succ.succ.succ))) fun ⦃_⦄ u ↦ ?_) hcons_goal) ?_
      · cases u with | zero => exact ctx_eq_symm (and_snd _ _) | succ _ => exact ctx_eq_refl _
      · symm; dsimp only [σgoal]
        rw [weakenHead2_eq_substBound, MSBoundedFormula.substBound_substBound]
        congr 1; funext _ u; cases u with
        | zero => simp [X, u5]
        | succ w => cases w <;> simp [y, Y, u5]
  exact (ctx_and_intro hbase hstep).imp_trans hind

/-- $T_1 + \forall_1(\mathcal{L}_1)\text{-}\mathrm{IND}$ proves general right cancellation of list
concatenation $\forall X\, \forall Y\, \forall Z\, (Y \frown X = Z \frown X \to Y = Z)$. -/
theorem hilbertProves_rightCancelSentence :
    (theoryListAppend ∪ listInductionSchema lhomBaseAppend
      (forallOneFormulas listAppendLang)).HilbertProves rightCancelSentence := by
  let Tall := theoryListAppend ∪ listInductionSchema lhomBaseAppend
    (forallOneFormulas listAppendLang)
  have hsub_open : theoryListAppend ∪ listInductionSchema lhomBaseAppend
      (openFormulas listAppendLang) ⊆ Tall := by
    rintro _ (hσ | ⟨Δ, θ, hθ, rfl⟩)
    · exact .inl hσ
    · exact .inr ⟨Δ, θ, .of_isQF (mem_openFormulas_iff.mp hθ), rfl⟩
  have hNilR := hilbertProves_appendNilRightSentence.mono hsub_open
  have hAssoc := hilbertProves_appendAssocSentence.mono hsub_open
  have hca := hilbertProves_caseAnalysis_append_open.mono hsub_open
  have hSingle : Tall.HilbertProves singleElemRightCancelSentence := by
    refine hilbertProves_of_forall_mem ?_ hilbertProves_singleElemRightCancelSentence
    rintro σ (hσ | ⟨Δ, θ, hθ, rfl⟩)
    · exact .ax (.inl hσ)
    · refine hilbertProves_of_forall_mem ?_
        (hilbertProves_doubleInduction_of_forallOne lhomBaseAppend hθ)
      rintro τ (rfl | hτ); exacts [hca, .ax (.inr hτ)]
  let nilT {Ξ} : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Ξ r) .list := nilTerm lhomBaseAppend
  let sng {Ξ} (x : listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar Ξ r) .elem) :=
    consTerm lhomBaseAppend x nilT
  let φ : listAppendLang.MSBoundedFormula (fun _ ↦ Empty) [.list, .list, .list] :=
    (appendTerm (.var (.inr (.succ .zero))) (.var (.inr (.succ (.succ .zero)))) ='
      appendTerm (.var (.inr .zero)) (.var (.inr (.succ (.succ .zero))))) ⟹
      (.var (.inr (.succ .zero)) =' .var (.inr .zero))
  let ψ : listAppendLang.MSBoundedFormula (fun _ ↦ Empty) [.list] := (φ.all .list).all .list
  have hψP : ψ ∈ forallOneFormulas listAppendLang [.list] :=
    MSBoundedFormula.IsPrenexUniversal.all ListSort.list
      (.all ListSort.list (.of_isQF (MSBoundedFormula.isQF_iff.mpr rfl)))
  have hind : Tall.HilbertProves (listInductionAxiom lhomBaseAppend ψ) :=
    .ax (.inr ⟨[], ψ, hψP, rfl⟩)
  have hbase : Tall.HilbertProves (ψ.substHead nilT) := by
    have hbase_eq : ψ.substHead nilT =
        (((appendTerm (.var (.inr (.succ .zero))) nilT =' appendTerm (.var (.inr .zero)) nilT) ⟹
          (.var (.inr (.succ .zero)) =' .var (.inr .zero))).all .list).all .list := by
      change (φ.alls [ListSort.list, ListSort.list]).substHead nilT = _
      rw [MSBoundedFormula.substHead_def, substBound_alls]; dsimp only [φ, nilT]
      rw [liftSubstAppend_def]; simp
    rw [hbase_eq]
    refine .gen ListSort.list (.gen ListSort.list ?_)
    exact ctx_eq_trans (ctx_eq_symm (ctx_const (hilbertProves_append_nil_right hNilR _)))
      (ctx_eq_trans (.id _) (ctx_const (hilbertProves_append_nil_right hNilR _)))
  have hstep : Tall.HilbertProves (((ψ.weakenHead .elem ⟹ ψ.substBound
      (BVar.cons (M := listAppendLang.MSTerm _)
        (consTerm lhomBaseAppend (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))).all .elem).all .list) := by
    refine .gen ListSort.list (.gen ListSort.elem ?_)
    let σc : ∀ ⦃s⦄, BVar [.list] s →
        listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [.elem, .list] r) s :=
      BVar.cons (consTerm lhomBaseAppend (.var (.inr .zero)) (.var (.inr (.succ .zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ)
    have hψsub : ψ.substBound σc =
        (((appendTerm (.var (.inr (.succ .zero)))
            (consTerm lhomBaseAppend (.var (.inr (.succ (.succ .zero))))
              (.var (.inr (.succ (.succ (.succ .zero)))))) ='
          appendTerm (.var (.inr .zero))
            (consTerm lhomBaseAppend (.var (.inr (.succ (.succ .zero))))
              (.var (.inr (.succ (.succ (.succ .zero))))))) ⟹
          (.var (.inr (.succ .zero)) =' .var (.inr .zero))).alls
            [ListSort.list, ListSort.list]) := by
      change (φ.alls [ListSort.list, ListSort.list]).substBound σc = _
      rw [substBound_alls]; dsimp only [φ, σc]
      rw [liftSubstAppend_def]; simp [BVar.inrAppend_cons, BVar.inrAppend_nil]
    rw [hψsub]; refine ctx_alls_intro [ListSort.list, ListSort.list] (curry ?_)
    let u4 {s} (w : BVar [.list, .list, .elem, .list] s) :
        listAppendLang.MSTerm (fun r ↦ Empty ⊕ BVar [.list, .list, .elem, .list] r) s :=
      .var (.inr w)
    let Z := u4 .zero; let Y := u4 (.succ .zero)
    let x := u4 (.succ (.succ .zero)); let X := u4 (.succ (.succ (.succ .zero)))
    have hax1 : listAppendAx1 ∈ Tall := mem_union_ax1
    have hax2 : listAppendAx2 ∈ Tall := mem_union_ax2
    have hshift : ∀ W : listAppendLang.MSTerm
        (fun r ↦ Empty ⊕ BVar [.list, .list, .elem, .list] r) .list,
        Tall.HilbertProves (appendTerm W (consTerm lhomBaseAppend x X) ='
          appendTerm (appendTerm W (sng x)) X) := fun W ↦ by
      refine .mp (φ := ⊤) ?_ hilbertProves_top
      have hsngX : Tall.HilbertProves (⊤ ⟹ appendTerm (sng x) X =' consTerm lhomBaseAppend x X) :=
        ctx_eq_trans (ctx_const (hilbertProves_append_cons_left hax2 x nilT X))
          (ctx_consTerm_congr lhomBaseAppend (ctx_eq_refl x)
            (ctx_const (hilbertProves_append_nil_left hax1 X)))
      exact ctx_eq_trans (ctx_appendTerm_congr (ctx_eq_refl W) (ctx_eq_symm hsngX))
        (ctx_const (hilbertProves_append_assoc hAssoc W (sng x) X))
    let gctx := (φ.alls [ListSort.list, ListSort.list]).substBound
        (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend [ListSort.list, ListSort.list] v.succ))) ⊓
      (appendTerm Y (consTerm lhomBaseAppend x X) =' appendTerm Z (consTerm lhomBaseAppend x X))
    have hIH1 : Tall.HilbertProves (gctx ⟹ (φ.alls [ListSort.list, ListSort.list]).substBound
        (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend [ListSort.list, ListSort.list] v.succ)))) :=
      and_fst _ _
    have heq_sng : Tall.HilbertProves
        (gctx ⟹ appendTerm (appendTerm Y (sng x)) X =' appendTerm (appendTerm Z (sng x)) X) :=
      ctx_eq_trans (ctx_eq_symm (ctx_const (hshift Y)))
        (ctx_eq_trans (and_snd _ _) (ctx_const (hshift Z)))
    have hIH2 := hIH1.imp_trans (alls_subst_inst_imp [ListSort.list, ListSort.list] φ _
      (BVar.cons (M := listAppendLang.MSTerm _) (appendTerm Z (sng x))
        (BVar.cons (M := listAppendLang.MSTerm _) (appendTerm Y (sng x)) BVar.elimNil)))
    have heq_YZsng : Tall.HilbertProves
        (gctx ⟹ (appendTerm Y (sng x) =' appendTerm Z (sng x))) := by
      refine ctx_mp (cast_concl hIH2 ?_) heq_sng
      dsimp only [φ]; simp [BVar.inrAppend_cons, BVar.inrAppend_nil, X, u4]
    have hS1 : Tall.HilbertProves
        (appendTerm Y (sng x) =' appendTerm Z (sng x) ⟹ (Y =' Z)) := by
      have h0 := hilbertProves_substBound (Δ := [.list, .list, .elem, .list])
        (BVar.cons (M := listAppendLang.MSTerm _) x (BVar.cons (M := listAppendLang.MSTerm _) Y
          (BVar.cons (M := listAppendLang.MSTerm _) Z BVar.elimNil)))
        (.all_self (.all_self (.all_self hSingle)))
      refine cast_proves h0 ?_
      change (appendTerm (.var (.inr (.succ .zero))) (sng (.var (.inr .zero))) ='
        appendTerm (.var (.inr (.succ (.succ .zero)))) (sng (.var (.inr .zero))) ⟹
          (.var (.inr (.succ .zero)) =' .var (.inr (.succ (.succ .zero))))).substBound _ = _
      dsimp only [sng, nilT]
      simp only [MSBoundedFormula.substBound_imp, substBound_bdEqual, subst_appendTerm,
        subst_consTerm, subst_nilTerm, term_subst_var_eq, liftBSubst_inr, BVar.cons_zero,
        BVar.cons_succ]
    refine cast_proves (heq_YZsng.imp_trans hS1) ?_
    refine congrArg (· ⟹ (Y =' Z)) (congrArg (· ⊓ _) ?_)
    have hwe : (ψ.weakenHead ListSort.elem).weakenAppend [ListSort.list, ListSort.list] =
        (φ.alls [ListSort.list, ListSort.list]).substBound
          (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend [ListSort.list, ListSort.list] v.succ))) := by
      rw [MSBoundedFormula.weakenHead_eq_substBound, weakenAppend_eq_substBound,
        MSBoundedFormula.substBound_substBound]; rfl
    exact hwe.symm
  have hφ : Tall.HilbertProves φ :=
    .all_self (.all_self (.all_self (.mp hind (.and_intro hbase hstep))))
  have hperm := hilbertProves_substBound (Δ := [.list, .list, .list])
    (BVar.cons (M := listAppendLang.MSTerm _) (.var (.inr (.succ (.succ .zero))))
      (BVar.cons (M := listAppendLang.MSTerm _) (.var (.inr (.succ .zero)))
        (BVar.cons (M := listAppendLang.MSTerm _) (.var (.inr .zero)) BVar.elimNil))) hφ
  change Tall.HilbertProves (((((appendTerm (.var (.inr (.succ .zero))) (.var (.inr .zero)) ='
      appendTerm (.var (.inr (.succ (.succ .zero)))) (.var (.inr .zero))) ⟹
    (.var (.inr (.succ .zero)) =' .var (.inr (.succ (.succ .zero))))).all .list).all .list).all
      .list)
  refine .gen ListSort.list (.gen ListSort.list (.gen ListSort.list ?_))
  exact cast_proves hperm (by dsimp only [φ]; simp)

end Papers.arxiv_2305_08682
