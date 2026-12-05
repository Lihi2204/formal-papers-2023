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

public import Papers.arxiv_2305_08682.ContextualProvability

/-!
# Base List Provability: Case Analysis, Acyclicity, and Big-Step Simulation (`arXiv:2305.08682`)

Formalizes the proof-theoretic derivations over the base list signature $\mathcal{L}_0$ and
general list extensions from Stefan Hetzl and Jannik Vierling, *Quantifier-free induction for
lists* (`arXiv:2305.08682`, Section 3):

- Case analysis $\mathrm{CA}$ and $n$-step acyclicity from
  $T_0 + \mathrm{Open}(\mathcal{L}_0)\text{-}\mathrm{IND}$.
- Constructive simulation of $m$-step induction by one-step induction on a conjunction of
  universally quantified shifted instances.
- Finite-element-domain reduction of $(m + 1)$-step quantifier-free induction to $m$-step
  quantifier-free induction without quantifier-complexity increase.

## Main declarations

- **Case analysis & acyclicity** (`Papers.arxiv_2305_08682`):
  `hilbertProves_caseAnalysisSentence`, `hilbertProves_acyclicitySentence`.
- **Big-step simulation**: `hilbertProves_imp_bigStepInductionAxiom`.
- **Finite element domain reduction**: `elemDomainSizeSentence`, `finElemConj`,
  `isQF_finElemConj`, `hilbertProves_bigStep_imp_oneStep`,
  `hilbertProves_succBigStep_of_bigStep_finiteElemDomain`.

## Source correspondence (`paper.tex`, `arXiv:2305.08682`)

- `\label{lem:11}` (i) & (ii): `hilbertProves_acyclicitySentence`,
  `hilbertProves_caseAnalysisSentence`.
- `\label{lem:12}`: `hilbertProves_imp_bigStepInductionAxiom`.
- `\label{rem:1}`: `elemDomainSizeSentence`, `finElemConj`, `isQF_finElemConj`,
  `hilbertProves_bigStep_imp_oneStep`, `hilbertProves_succBigStep_of_bigStep_finiteElemDomain`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2305_08682

open FirstOrder MSLanguage HilbertCtx
open scoped FirstOrder.MSLanguage

/-! ### 1. Case Analysis and Acyclicity in $T_0 + \mathrm{Open}(\mathcal{L}_0)$-IND -/

/-- The base list theory with quantifier-free one-step induction
$T_0 + \mathrm{Open}(\mathcal{L}_0)\text{-}\mathrm{IND}$ proves the case-analysis sentence
$\mathrm{CA}$. -/
theorem hilbertProves_caseAnalysisSentence :
    (theoryListBase ∪ listInductionSchema (LHom.id listBaseLang)
      (openFormulas listBaseLang)).HilbertProves
      (caseAnalysisSentence (LHom.id listBaseLang)) := by
  let ϕ₀ := LHom.id listBaseLang
  let T₀ := theoryListBase ∪ listInductionSchema ϕ₀ (openFormulas listBaseLang)
  let eqCons : listBaseLang.MSBoundedFormula (fun _ ↦ Empty) [.elem, .list, .list] :=
    (.var (.inr (.succ (.succ .zero))) : listBaseLang.MSTerm _ .list) ='
      consTerm ϕ₀ (.var (.inr .zero)) (.var (.inr (.succ .zero)))
  let caBody : listBaseLang.MSBoundedFormula (fun _ ↦ Empty) [.list] :=
    ((.var (.inr .zero) : listBaseLang.MSTerm _ .list) =' nilTerm ϕ₀) ⊔
      (eqCons.ex ListSort.elem).ex ListSort.list
  refine .gen ListSort.list (.by_contra ?_)
  let ctx : listBaseLang.MSBoundedFormula (fun _ ↦ Empty) [.list] := ∼caBody
  let φ : listBaseLang.MSBoundedFormula (fun _ ↦ Empty) [.list, .list] :=
    ∼((.var (.inr (.succ .zero)) : listBaseLang.MSTerm _ .list) =' .var (.inr .zero))
  have hind : T₀.HilbertProves (listInductionAxiom ϕ₀ φ) :=
    (hilbertProves_closeAlls_iff (listInductionAxiom ϕ₀ φ)).mpr (.ax (.inr ⟨[.list], φ, rfl, rfl⟩))
  have hbase : T₀.HilbertProves (ctx ⟹ φ.substHead (nilTerm ϕ₀)) :=
    cast_concl (ctx_or_inl (T := T₀) (.id _)).contrapose (by
      rw [MSBoundedFormula.substHead_def]; dsimp only [φ]; simp)
  have hstep : T₀.HilbertProves (ctx ⟹
      ((φ.weakenHead .elem ⟹ φ.substBound (BVar.cons (M := listBaseLang.MSTerm _)
        (consTerm ϕ₀ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))).all .elem).all .list) := by
    refine ctx_all_intro (ctx_all_intro ?_)
    have hw : T₀.HilbertProves ((eqCons.ex ListSort.elem).weakenHead ListSort.elem ⟹
        (((eqCons.ex ListSort.elem).ex ListSort.list).weakenHead ListSort.list).weakenHead
          ListSort.elem) := by
      simpa only [weakenHead_imp] using MSTheory.HilbertProves.weaken ListSort.elem
        (imp_ex_weakenHead (T := T₀) (eqCons.ex ListSort.elem))
    have hneq : T₀.HilbertProves ((ctx.weakenHead .list).weakenHead .elem ⟹ ∼eqCons) := by
      dsimp only [ctx, caBody]; simp only [weakenHead_not, weakenHead_sup]
      exact (ctx_or_inr (T := T₀) ((imp_ex_weakenHead (T := T₀) eqCons).imp_trans hw)).contrapose
    exact cast_concl (hneq.imp_trans (.logicAx (.propK _ (φ.weakenHead .elem))))
      (congrArg (φ.weakenHead .elem ⟹ ·) (by dsimp only [φ, eqCons]; simp))
  have hinst : T₀.HilbertProves (ctx ⟹ φ.substHead (.var (.inr .zero))) :=
    ((ctx_and_intro hbase hstep).imp_trans hind).imp_trans
      (.logicAx (.allInst φ (.var (.inr .zero))))
  rw [MSBoundedFormula.substHead_def] at hinst
  have hinst' : T₀.HilbertProves (ctx ⟹
      ∼((.var (.inr .zero) : listBaseLang.MSTerm _ .list) =' .var (.inr .zero))) :=
    cast_concl hinst (by dsimp only [φ]; simp)
  exact ctx_mp hinst' (ctx_eq_refl (.var (.inr .zero)))

/-- For every $k \in \mathbb{N}$, $T_0 + \mathrm{Open}(\mathcal{L}_0)\text{-}\mathrm{IND}$ proves
the $(k + 1)$-step acyclicity sentence. -/
theorem hilbertProves_acyclicitySentence (k : ℕ) :
    (theoryListBase ∪ listInductionSchema (LHom.id listBaseLang)
      (openFormulas listBaseLang)).HilbertProves
      (acyclicitySentence (LHom.id listBaseLang) (k + 1)) := by
  let ϕ₀ := LHom.id listBaseLang
  let T₀ := theoryListBase ∪ listInductionSchema ϕ₀ (openFormulas listBaseLang)
  let Δ := List.replicate (k + 1) ListSort.elem ++ [ListSort.list]
  let xs : Fin (k + 1) → listBaseLang.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) .elem :=
    fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i)))
  let X : listBaseLang.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) .list :=
    .var (.inr (BVar.inrAppend (List.replicate (k + 1) ListSort.elem) .zero))
  refine .gen ListSort.list (MSTheory.hilbertProves_alls_iff.mp ?_)
  let suf (j : ℕ) (hj : j ≤ k + 1) : listBaseLang.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) .list :=
    consMultTerm ϕ₀ (fun t : Fin (k + 1 - j) ↦ xs ⟨j + t.val, by omega⟩) X
  have hsuf0 : suf 0 (Nat.zero_le _) = consMultTerm ϕ₀ xs X :=
    congrArg₂ (consMultTerm ϕ₀) (funext fun t ↦ congrArg xs (Fin.ext (Nat.zero_add t.val))) rfl
  have hsufLast : suf (k + 1) le_rfl = X := by
    dsimp only [suf]; rw [consMultTerm_cast ϕ₀ (Nat.sub_self (k + 1))]; rfl
  have hsufStep : ∀ (j : ℕ) (hj : j ≤ k),
      suf j (by omega) = consTerm ϕ₀ (xs ⟨j, by omega⟩) (suf (j + 1) (by omega)) := fun j hj ↦ by
    dsimp only [suf]
    rw [consMultTerm_cast ϕ₀ (show k + 1 - j = (k - j) + 1 by omega), consMultTerm_cons,
      consMultTerm_cast ϕ₀ (show k + 1 - (j + 1) = k - j by omega)]
    refine congrArg₂ (consTerm ϕ₀) (congrArg xs (Fin.ext (Nat.add_zero j)))
      (congrArg₂ (consMultTerm ϕ₀) (funext fun t ↦ congrArg xs (Fin.ext ?_)) rfl)
    dsimp [Fin.tail]; omega
  let ctx : listBaseLang.MSBoundedFormula (fun _ ↦ Empty) Δ := X =' consMultTerm ϕ₀ xs X
  let ψi (i : Fin (k + 1)) : listBaseLang.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ) :=
    ∼((.var (.inr .zero) : listBaseLang.MSTerm _ .list) ='
      (suf (i.val + 1) (by omega)).relabel (fun ⦃_⦄ ↦ Sum.map id BVar.succ))
  let ψ : listBaseLang.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ) :=
    MSBoundedFormula.listInf (List.ofFn ψi)
  have hψQF : ψ ∈ openFormulas listBaseLang (.list :: Δ) :=
    MSBoundedFormula.IsQF.listInf fun _ hθ ↦ by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hθ; rfl
  have hind : T₀.HilbertProves (listInductionAxiom ϕ₀ ψ) :=
    (hilbertProves_closeAlls_iff (listInductionAxiom ϕ₀ ψ)).mpr (.ax (.inr ⟨Δ, ψ, hψQF, rfl⟩))
  have hax1 : ϕ₀.onSentence listBaseAx1 ∈ T₀ := by
    change ϕ₀.onBoundedFormula listBaseAx1 ∈ T₀
    rw [LHom.id_onBoundedFormula]; exact .inl (.inl rfl)
  have hax2 : ϕ₀.onSentence listBaseAx2 ∈ T₀ := by
    change ϕ₀.onBoundedFormula listBaseAx2 ∈ T₀; rw [LHom.id_onBoundedFormula]
    exact .inl (.inr (Set.mem_singleton _))
  have hbase : T₀.HilbertProves (ctx ⟹ ψ.substHead (nilTerm ϕ₀)) := by
    rw [MSBoundedFormula.substHead_def, substBound_listInf, List.map_ofFn]
    refine ctx_listInf_ofFn fun i ↦ ?_; dsimp only [Function.comp_apply]
    have heq_i : (ψi i).substBound (BVar.cons (nilTerm ϕ₀) fun ⦃_⦄ v ↦ .var (.inr v)) =
        ∼(nilTerm ϕ₀ =' suf (i.val + 1) (by omega)) := by
      dsimp only [ψi]; rw [MSBoundedFormula.substBound_not, substBound_bdEqual, term_relabel_subst]
      rw [show (fun ⦃r⦄ (a : Empty ⊕ BVar Δ r) ↦
        liftBSubst (BVar.cons (nilTerm ϕ₀) fun ⦃_⦄ v ↦ .var (.inr v)) (Sum.map id BVar.succ a)) =
        fun ⦃_⦄ a ↦ .var a from funext fun _ ↦ funext fun a ↦ by cases a <;> rfl,
        term_subst_var]; rfl
    rw [heq_i]
    by_cases hi : i.val < k
    · rw [hsufStep (i.val + 1) (by omega)]; exact ctx_const (hilbertProves_nil_ne_cons ϕ₀ hax1 _ _)
    · rw [show suf (i.val + 1) (by omega) = X by
          simpa only [show i.val + 1 = k + 1 by omega] using hsufLast]
      refine curry ?_
      have hX : T₀.HilbertProves ((ctx ⊓ (nilTerm ϕ₀ =' X)) ⟹
          X =' consTerm ϕ₀ (xs ⟨0, Nat.zero_lt_succ k⟩) (suf 1 (by omega))) := by
        rw [← hsufStep 0 (Nat.zero_le k), hsuf0]; exact and_fst _ _
      exact ctx_mp (ctx_const (hilbertProves_nil_ne_cons ϕ₀ hax1 _ _))
        (ctx_eq_trans (and_snd _ _) hX)
  have hstep : T₀.HilbertProves (ctx ⟹
      ((ψ.weakenHead .elem ⟹ ψ.substBound (BVar.cons (M := listBaseLang.MSTerm _)
        (consTerm ϕ₀ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))).all .elem).all .list) := by
    refine ctx_all_intro (ctx_all_intro (curry ?_))
    let σc : ∀ ⦃s⦄, BVar (.list :: Δ) s →
        listBaseLang.MSTerm (fun r ↦ Empty ⊕ BVar (.elem :: .list :: Δ) r) s :=
      BVar.cons (consTerm ϕ₀ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ)
    rw [substBound_listInf, List.map_ofFn]; refine ctx_listInf_ofFn fun i ↦ ?_
    dsimp only [Function.comp_apply]
    let shift2 : ∀ ⦃r⦄, Empty ⊕ BVar Δ r → Empty ⊕ BVar (.elem :: .list :: Δ) r :=
      fun ⦃_⦄ ↦ Sum.map id fun v ↦ v.succ.succ
    have heq_i : (ψi i).substBound σc =
        ∼(consTerm ϕ₀ (.var (.inr .zero)) (.var (.inr (.succ .zero))) ='
          (suf (i.val + 1) (by omega)).relabel shift2) := by
      dsimp only [ψi]; rw [MSBoundedFormula.substBound_not, substBound_bdEqual,
        term_relabel_subst, ← term_subst_shift2]
      exact congrArg (MSBoundedFormula.not ∘
        MSTerm.bdEqual (consTerm ϕ₀ (.var (.inr .zero)) (.var (.inr (.succ .zero)))))
        (congrArg (MSTerm.subst · _) (funext fun r ↦ funext fun a ↦ by cases a <;> rfl))
    rw [heq_i]
    have hIH_j : ∀ j : Fin (k + 1), T₀.HilbertProves
        (((ctx.weakenHead .list).weakenHead .elem ⊓ ψ.weakenHead .elem) ⟹
          ∼((.var (.inr (.succ .zero)) : listBaseLang.MSTerm _ .list) ='
            (suf (j.val + 1) (by omega)).relabel shift2)) := fun j ↦ by
      have hwj : (ψi j).weakenHead .elem =
          ∼((.var (.inr (.succ .zero)) : listBaseLang.MSTerm _ .list) ='
            (suf (j.val + 1) (by omega)).relabel shift2) := by
        rw [MSBoundedFormula.weakenHead_eq_substBound]; dsimp only [ψi]
        rw [MSBoundedFormula.substBound_not, substBound_bdEqual,
          term_relabel_subst, ← term_subst_shift2]
        exact congrArg (MSBoundedFormula.not ∘ MSTerm.bdEqual (.var (.inr (.succ .zero))))
          (congrArg (MSTerm.subst · _) (funext fun r ↦ funext fun a ↦ by cases a <;> rfl))
      rw [← hwj]; exact (and_snd _ _).imp_trans (.weaken ListSort.elem (listInf_ofFn_proj ψi j))
    by_cases hi : i.val < k
    · rw [hsufStep (i.val + 1) (by omega), relabel_consTerm]; refine curry ?_
      exact ctx_mp ((and_fst _ _).imp_trans (hIH_j ⟨i.val + 1, by omega⟩))
        ((and_snd _ _).imp_trans ((hilbertProves_cons_inj ϕ₀ hax2 _ _ _ _).imp_trans
          (and_snd _ _)))
    · rw [congrArg (MSTerm.relabel shift2)
          (show suf (i.val + 1) (by omega) = X by
            simpa only [show i.val + 1 = k + 1 by omega] using hsufLast)]
      refine curry ?_
      have hctx2 : T₀.HilbertProves
          ((ctx.weakenHead .list).weakenHead .elem ⟹
            X.relabel shift2 =' consTerm ϕ₀ ((xs ⟨0, Nat.zero_lt_succ k⟩).relabel shift2)
              ((suf 1 (by omega)).relabel shift2)) := by
        have hw0 : (ctx.weakenHead .list).weakenHead .elem =
            (X.relabel shift2 =' (consMultTerm ϕ₀ xs X).relabel shift2) := by
          dsimp only [ctx]
          rw [weakenHead2_eq_substBound, substBound_bdEqual, term_subst_shift2, term_subst_shift2]
        rw [hw0, ← hsuf0, hsufStep 0 (Nat.zero_le k), relabel_consTerm]; exact .id _
      let C_last := ((ctx.weakenHead .list).weakenHead .elem ⊓ ψ.weakenHead .elem) ⊓
        (consTerm ϕ₀ (.var (.inr .zero)) (.var (.inr (.succ .zero))) =' X.relabel shift2)
      have heq2 : T₀.HilbertProves (C_last ⟹
          consTerm ϕ₀ (.var (.inr .zero)) (.var (.inr (.succ .zero))) ='
            consTerm ϕ₀ ((xs ⟨0, Nat.zero_lt_succ k⟩).relabel shift2)
              ((suf 1 (by omega)).relabel shift2)) :=
        ctx_eq_trans (and_snd _ _) (((and_fst _ _).imp_trans (and_fst _ _)).imp_trans hctx2)
      exact ctx_mp ((and_fst _ _).imp_trans (hIH_j ⟨0, Nat.zero_lt_succ k⟩))
        (heq2.imp_trans ((hilbertProves_cons_inj ϕ₀ hax2 _ _ _ _).imp_trans (and_snd _ _)))
  have hinst : T₀.HilbertProves (ctx ⟹ ψ.substHead (consMultTerm ϕ₀ xs X)) :=
    ((ctx_and_intro hbase hstep).imp_trans hind).imp_trans
      (.logicAx (.allInst ψ (consMultTerm ϕ₀ xs X)))
  rw [MSBoundedFormula.substHead_def, substBound_listInf, List.map_ofFn] at hinst
  have hproj : T₀.HilbertProves (ctx ⟹ ∼(consMultTerm ϕ₀ xs X =' X)) := by
    refine cast_concl (hinst.imp_trans (listInf_ofFn_proj _ ⟨k, Nat.lt_succ_self k⟩)) ?_
    dsimp only [Function.comp_apply, ψi]
    rw [hsufLast, MSBoundedFormula.substBound_not, substBound_bdEqual, term_relabel_subst]
    rw [show (fun ⦃r⦄ (a : Empty ⊕ BVar Δ r) ↦
      liftBSubst (BVar.cons (consMultTerm ϕ₀ xs X) fun ⦃_⦄ v ↦ .var (.inr v))
        (Sum.map id BVar.succ a)) = fun ⦃_⦄ a ↦ .var a from
      funext fun _ ↦ funext fun a ↦ by cases a <;> rfl, term_subst_var]; rfl
  exact ctx_mp hproj (ctx_eq_symm (.id ctx))

/-! ### 2. Simulating $m$-Step Induction via One-Step Induction -/

/-- For $1 \le m$, pure multi-sorted first-order logic proves that single-step list induction on
$\bigwedge_{i=0}^{m-1} \forall x_1 \dots x_i\, \varphi(\mathrm{cons}(x_1,\dots,x_i; X), \vec{z})$
implies $m$-step list induction on $\varphi(X, \vec{z})$. -/
theorem hilbertProves_imp_bigStepInductionAxiom {L : MSLanguage.{u, v, 0} ListSort}
    (ϕ : listBaseLang →ᴸ L) {m : ℕ} (hm : 1 ≤ m) {Δ : List ListSort}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)) :
    let ψ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ) :=
      MSBoundedFormula.listInf (List.ofFn fun i : Fin m ↦
        (φ.substBound (BVar.cons (M := L.MSTerm _)
          (consMultTerm ϕ (fun j ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem j))))
            (.var (.inr (BVar.inrAppend (List.replicate i.val ListSort.elem) .zero))))
          (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend (List.replicate i.val ListSort.elem)
            v.succ))))).alls (List.replicate i.val .elem))
    (∅ : L.MSTheory).HilbertProves
      (closeAlls (listInductionAxiom ϕ ψ ⟹ listBigStepInductionAxiom ϕ m φ)) := by
  intro ψ; refine (hilbertProves_closeAlls_iff _).mp ?_
  let T₀ : L.MSTheory := ∅
  let θ (k : ℕ) : L.MSBoundedFormula (fun _ ↦ Empty)
      (List.replicate k .elem ++ (.list :: Δ)) :=
    φ.substBound (BVar.cons (M := L.MSTerm _)
      (consMultTerm ϕ (fun j ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem j))))
        (.var (.inr (BVar.inrAppend (List.replicate k ListSort.elem) .zero))))
      (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend (List.replicate k ListSort.elem) v.succ))))
  let ψi (i : Fin m) : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ) :=
    (θ i.val).alls (List.replicate i.val .elem)
  let baseCase (k : Fin m) : L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
    let tBase : L.MSTerm (fun r ↦ Empty ⊕ BVar (List.replicate k.val .elem ++ Δ) r) .list :=
      consMultTerm ϕ (fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i))))
        (nilTerm ϕ)
    (φ.substBound (BVar.cons (M := L.MSTerm _) tBase (fun ⦃_⦄ v ↦ .var (.inr
      (BVar.inrAppend (List.replicate k.val .elem) v))))).alls (List.replicate k.val .elem)
  let tStep : L.MSTerm (fun r ↦ Empty ⊕ BVar (List.replicate m .elem ++ (.list :: Δ)) r) .list :=
    consMultTerm ϕ (fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i))))
      (.var (.inr (BVar.inrAppend (List.replicate m ListSort.elem) .zero)))
  let bigStepBody : L.MSBoundedFormula (fun _ ↦ Empty)
      (List.replicate m .elem ++ (.list :: Δ)) :=
    φ.weakenAppend (List.replicate m .elem) ⟹ φ.substBound (BVar.cons (M := L.MSTerm _) tStep
      (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend (List.replicate m .elem) v.succ))))
  let ctx : L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
    listInductionAxiom ϕ ψ ⊓ (MSBoundedFormula.listInf (List.ofFn baseCase) ⊓
      (bigStepBody.alls (List.replicate m .elem)).all .list)
  refine curry ?_
  have hbase : T₀.HilbertProves (ctx ⟹ ψ.substHead (nilTerm ϕ)) := by
    refine cast_concl ((and_snd _ _).imp_trans (and_fst _ _)) ?_
    symm; change (MSBoundedFormula.listInf (List.ofFn ψi)).substHead (nilTerm ϕ) = _
    rw [MSBoundedFormula.substHead_def, substBound_listInf, List.map_ofFn]
    refine congrArg MSBoundedFormula.listInf (congrArg List.ofFn (funext fun i ↦ ?_))
    dsimp only [Function.comp_apply, ψi, θ, baseCase]
    rw [substBound_alls, liftSubstAppend_def, MSBoundedFormula.substBound_substBound]
    refine congrArg (MSBoundedFormula.alls _)
      (congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ ?_))
    cases u with
    | zero =>
      simp only [BVar.cons_zero, subst_consMultTerm]
      refine congrArg₂ (consMultTerm ϕ)
        (funext fun j ↦ BVar.appendEnv_inlAppend _ _ (finToBVarReplicate .elem j)) ?_
      change BVar.appendEnv _ _ (BVar.inrAppend _ .zero) = nilTerm ϕ
      rw [BVar.appendEnv_inrAppend]; exact relabel_nilTerm ϕ _
    | succ v =>
      change BVar.appendEnv _ _ (BVar.inrAppend _ v.succ) = _
      rw [BVar.appendEnv_inrAppend]; rfl
  have hstep : T₀.HilbertProves (ctx ⟹
      ((ψ.weakenHead .elem ⟹ ψ.substBound (BVar.cons (M := L.MSTerm _)
        (consTerm ϕ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))).all .elem).all .list) := by
    refine ctx_all_intro (ctx_all_intro (curry ?_))
    let σc : ∀ ⦃s⦄, BVar (.list :: Δ) s →
        L.MSTerm (fun r ↦ Empty ⊕ BVar (.elem :: .list :: Δ) r) s :=
      BVar.cons (consTerm ϕ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
        fun ⦃_⦄ v ↦ .var (.inr v.succ.succ)
    change T₀.HilbertProves (_ ⟹ (MSBoundedFormula.listInf (List.ofFn ψi)).substBound σc)
    rw [substBound_listInf, List.map_ofFn]; refine ctx_listInf_ofFn fun i ↦ ?_
    let Ξi := List.replicate i.val ListSort.elem
    have heq_i : (ψi i).substBound σc =
        (φ.substBound (BVar.cons (M := L.MSTerm _)
          (consMultTerm ϕ (fun j : Fin i.val ↦ .var (.inr (BVar.inlAppend
            (finToBVarReplicate .elem j))))
            (consTerm ϕ (.var (.inr (BVar.inrAppend Ξi .zero)))
              (.var (.inr (BVar.inrAppend Ξi (.succ .zero))))))
          (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξi v.succ.succ))))).alls Ξi := by
      dsimp only [ψi, θ]; rw [substBound_alls, MSBoundedFormula.substBound_substBound]
      refine congrArg (MSBoundedFormula.alls Ξi)
        (congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ ?_))
      cases u with
      | zero =>
        simp only [BVar.cons_zero, subst_consMultTerm]
        refine congrArg₂ (consMultTerm ϕ)
          (funext fun j ↦ BVar.appendEnv_inlAppend _ _ (finToBVarReplicate .elem j)) ?_
        change liftSubstAppend Ξi σc (BVar.inrAppend Ξi .zero) = _
        rw [liftSubstAppend_def, BVar.appendEnv_inrAppend]; simp [σc]
      | succ v =>
        change liftSubstAppend Ξi σc (BVar.inrAppend Ξi v.succ) = _
        rw [liftSubstAppend_def, BVar.appendEnv_inrAppend]; rfl
    dsimp only [Function.comp_apply]; rw [heq_i]; refine ctx_alls_intro Ξi ?_
    let ys : Fin (i.val + 1) →
        L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξi ++ (.elem :: .list :: Δ)) r) .elem :=
      Fin.snoc (fun j : Fin i.val ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem j))))
        (.var (.inr (BVar.inrAppend Ξi .zero)))
    have hcons_ys : consMultTerm ϕ (fun j : Fin i.val ↦
          .var (.inr (BVar.inlAppend (finToBVarReplicate .elem j))))
        (consTerm ϕ (.var (.inr (BVar.inrAppend Ξi .zero)))
          (.var (.inr (BVar.inrAppend Ξi (.succ .zero))))) =
        consMultTerm ϕ ys (.var (.inr (BVar.inrAppend Ξi (.succ .zero)))) := by
      rw [consMultTerm_succ]; dsimp only [ys]; rw [Fin.init_snoc, Fin.snoc_last]
    rw [hcons_ys]
    have hIH_proj : ∀ r : Fin m, T₀.HilbertProves
        ((((ctx.weakenHead .list).weakenHead .elem ⊓ ψ.weakenHead .elem).weakenAppend Ξi) ⟹
          (ψi r).substBound (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξi v.succ)))) := fun r ↦ by
      rw [weakenAppend_inf]; refine (and_snd _ _).imp_trans ?_
      have hp : T₀.HilbertProves (ψ.weakenHead .elem ⟹ (ψi r).weakenHead .elem) :=
        .weaken ListSort.elem (listInf_ofFn_proj (T := T₀) ψi r)
      rw [weakenAppend_eq_substBound, MSBoundedFormula.weakenHead_eq_substBound,
        MSBoundedFormula.substBound_substBound]
      have hp2 := hilbertProves_substBound_imp
        (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξi v))) hp
      rw [MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.weakenHead_eq_substBound,
        MSBoundedFormula.substBound_substBound, MSBoundedFormula.substBound_substBound] at hp2
      exact cast_concl (cast_proves hp2 (congrArg (· ⟹ _) (congrArg ψ.substBound
        (funext fun _ ↦ funext fun v ↦ rfl)))) (congrArg (ψi r).substBound
        (funext fun _ ↦ funext fun v ↦ rfl))
    by_cases hi : i.val + 1 < m
    · let i' : Fin m := ⟨i.val + 1, hi⟩
      let Ξ' := List.replicate (i.val + 1) ListSort.elem
      have h1 := (hIH_proj i').imp_trans (alls_subst_inst_imp Ξ' (θ (i.val + 1)) _
        (replicateBVarEnv ys))
      refine cast_concl h1 ?_; dsimp only [θ]; rw [MSBoundedFormula.substBound_substBound]
      refine congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ ?_); cases u with
      | zero =>
        simp only [BVar.cons_zero, subst_consMultTerm, term_subst_var_eq,
          Sum.elim_inr, BVar.appendEnv_inlAppend, replicateBVarEnv_finToBVarReplicate]
        exact congrArg (consMultTerm ϕ ys)
          (BVar.appendEnv_inrAppend (replicateBVarEnv ys) _ .zero)
      | succ v =>
        simp only [BVar.cons_succ, term_subst_var_eq, Sum.elim_inr]
        exact BVar.appendEnv_inrAppend (replicateBVarEnv ys) _ v.succ
    · have him : i.val + 1 = m := by omega
      let i₀ : Fin m := ⟨0, by omega⟩
      have h0 : T₀.HilbertProves (_ ⟹ φ.substBound (BVar.cons
          (.var (.inr (BVar.inrAppend Ξi (.succ .zero))))
          (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξi v.succ.succ))))) :=
        cast_concl (hIH_proj i₀) <| by
          dsimp only [ψi, i₀, θ]; change (φ.substBound _).substBound _ = _
          rw [MSBoundedFormula.substBound_substBound]; congr 1; funext _ u; cases u <;> rfl
      have hbig0 :
          T₀.HilbertProves (ctx ⟹ (bigStepBody.alls (List.replicate m .elem)).all .list) :=
        (and_snd _ _).imp_trans (and_snd _ _)
      have hctx_imp : T₀.HilbertProves
          ((((ctx.weakenHead .list).weakenHead .elem ⊓ ψ.weakenHead .elem).weakenAppend Ξi) ⟹
            ctx.substBound (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξi v.succ.succ)))) := by
        rw [weakenAppend_inf, weakenHead2_eq_substBound, weakenAppend_eq_substBound,
          MSBoundedFormula.substBound_substBound]; exact and_fst _ _
      let ysM : Fin m →
          L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξi ++ (.elem :: .list :: Δ)) r) .elem :=
        fun j ↦ ys (Fin.cast him.symm j)
      have hbig_all := hctx_imp.imp_trans (hilbertProves_substBound_imp
        (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξi v.succ.succ))) hbig0)
      rw [MSBoundedFormula.substBound_all] at hbig_all
      have hbig_inst := hbig_all.imp_trans (.logicAx (.allInst _
        (.var (.inr (BVar.inrAppend Ξi (.succ .zero))))))
      rw [MSBoundedFormula.substHead_def, MSBoundedFormula.substBound_substBound] at hbig_inst
      have hbig1 := hbig_inst.imp_trans (alls_subst_inst_imp (List.replicate m .elem)
        bigStepBody _ (replicateBVarEnv ysM))
      have hbig2 : T₀.HilbertProves
          ((((ctx.weakenHead .list).weakenHead .elem ⊓ ψ.weakenHead .elem).weakenAppend Ξi) ⟹
          (φ.substBound (BVar.cons (.var (.inr (BVar.inrAppend Ξi (.succ .zero))))
            (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξi v.succ.succ)))) ⟹
           φ.substBound (BVar.cons
            (consMultTerm ϕ ys (.var (.inr (BVar.inrAppend Ξi (.succ .zero)))))
            (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξi v.succ.succ)))))) := by
        refine cast_concl hbig1 ?_; dsimp only [bigStepBody, tStep]
        rw [MSBoundedFormula.substBound_imp, weakenAppend_eq_substBound,
          MSBoundedFormula.substBound_substBound, MSBoundedFormula.substBound_substBound]
        refine congrArg₂ MSBoundedFormula.imp (congrArg φ.substBound ?_) (congrArg φ.substBound ?_)
        · funext _ u; cases u with
          | zero =>
            simp only [term_subst_var_eq, Sum.elim_inr]
            exact BVar.appendEnv_inrAppend (replicateBVarEnv ysM) _ .zero
          | succ v =>
            simp only [term_subst_var_eq, Sum.elim_inr]
            rw [BVar.appendEnv_inrAppend]; simp
        · funext _ u; cases u with
          | zero =>
            simp only [BVar.cons_zero, subst_consMultTerm, term_subst_var_eq, Sum.elim_inr,
              BVar.appendEnv_inlAppend, replicateBVarEnv_finToBVarReplicate]
            exact Eq.trans (congrArg₂ (consMultTerm ϕ) (funext fun _ ↦ rfl)
              (BVar.appendEnv_inrAppend (replicateBVarEnv ysM) _ .zero))
              (consMultTerm_cast ϕ him ys _).symm
          | succ v =>
            simp only [BVar.cons_succ, term_subst_var_eq, Sum.elim_inr]
            rw [BVar.appendEnv_inrAppend]; simp
      exact ctx_mp hbig2 h0
  have hallψ : T₀.HilbertProves (ctx ⟹ ψ.all .list) :=
    ctx_mp (and_fst _ _) (ctx_and_intro hbase hstep)
  refine ctx_all_intro ?_; let i₀ : Fin m := ⟨0, by omega⟩
  refine cast_concl (((MSTheory.HilbertProves.weaken ListSort.list hallψ).imp_trans
    (all_weakenHead_self_imp ψ)).imp_trans (listInf_ofFn_proj ψi i₀)) ?_
  dsimp only [ψi, i₀, θ]; change φ.substBound _ = φ
  conv_rhs => rw [← MSBoundedFormula.substBound_id φ]
  congr 1; funext _ u; cases u <;> rfl

/-! ### 3. Finite Element Domain Reduction (`rem:1`) -/

/-- Closed sentence asserting that there exist $n$ elements covering the entire `.elem` sort:
$\exists x_0 \dots x_{n-1} : \mathsf{i},\, \forall y : \mathsf{i},\, \bigvee_{k < n} (y = x_k)$. -/
@[expose] def elemDomainSizeSentence (L : MSLanguage.{u, v, 0} ListSort) (n : ℕ) : L.MSSentence :=
  let body : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate n .elem ++ []) :=
    (MSBoundedFormula.listSup (List.ofFn fun k : Fin n ↦
      (.var (.inr .zero) : L.MSTerm
          (fun r ↦ Empty ⊕ BVar (.elem :: (List.replicate n .elem ++ [])) r) .elem) ='
        .var (.inr (BVar.inlAppend (Δ₂ := []) (finToBVarReplicate .elem k)).succ))).all .elem
  body.exs (List.replicate n .elem)

/-- Replaces a prefix of `i` universal `.elem` quantifiers by the iterated finite conjunction
over `n` element variables `c : Fin n → BVar Γ .elem` in context `Γ`. -/
@[expose] def finElemConj {L : MSLanguage.{u, v, 0} ListSort} {n : ℕ} :
    ∀ (i : ℕ) {Γ : List ListSort}, (Fin n → BVar Γ .elem) →
      L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate i .elem ++ Γ) →
      L.MSBoundedFormula (fun _ ↦ Empty) Γ
  | 0, _, _, θ => θ
  | i + 1, _, c, θ =>
    MSBoundedFormula.listInf (List.ofFn fun k : Fin n ↦
      finElemConj i c
        (θ.substHead (.var (.inr (BVar.inrAppend (List.replicate i .elem) (c k))))))

/-- `finElemConj` preserves quantifier-freeness. -/
theorem isQF_finElemConj {L : MSLanguage.{u, v, 0} ListSort} {n : ℕ} :
    ∀ (i : ℕ) {Γ : List ListSort} (c : Fin n → BVar Γ .elem)
      {θ : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate i .elem ++ Γ)},
      θ.IsQF → (finElemConj i c θ).IsQF
  | 0, _, _, _, hθ => hθ
  | i + 1, _, c, _, hθ =>
    MSBoundedFormula.IsQF.listInf fun _ hmem ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hmem
      exact isQF_finElemConj i c (isQF_substBound hθ _)

private lemma ctx_listSup_elim {S : Type*} {L : MSLanguage S} {T : L.MSTheory} {Γ : List S}
    {ctx ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} :
    ∀ {m : ℕ} {fs : Fin m → L.MSBoundedFormula (fun _ ↦ Empty) Γ},
      T.HilbertProves (ctx ⟹ MSBoundedFormula.listSup (List.ofFn fs)) →
      (∀ i, T.HilbertProves ((ctx ⊓ fs i) ⟹ ψ)) → T.HilbertProves (ctx ⟹ ψ)
  | 0, _, hsup, _ => ctx_efq (cast_concl hsup rfl)
  | _ + 1, fs, hsup, hbr => by
    rw [List.ofFn_succ, MSBoundedFormula.listSup] at hsup
    exact ctx_or_elim hsup (hbr 0)
      (ctx_listSup_elim (fs := fun i ↦ fs i.succ) (and_snd _ _) fun i ↦
        (ctx_and_intro ((and_fst _ _).imp_trans (and_fst _ _)) (and_snd _ _)).imp_trans
          (hbr i.succ))

private lemma ctx_exs_elim {S : Type*} {L : MSLanguage S} {T : L.MSTheory} :
    ∀ (Ξ : List S) {Γ : List S} (ctx ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ)
      {φ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ Γ)},
      T.HilbertProves (ctx ⟹ φ.exs Ξ) →
      T.HilbertProves ((ctx.weakenAppend Ξ ⊓ φ) ⟹ ψ.weakenAppend Ξ) →
      T.HilbertProves (ctx ⟹ ψ)
  | [], _, _, _, _, hex, hbody => by
    rw [weakenAppend_eq_substBound, weakenAppend_eq_substBound] at hbody
    simp only [BVar.inrAppend_nil, MSBoundedFormula.substBound_id] at hbody
    exact ctx_mp (curry hbody) hex
  | s :: Ξ, _, ctx, ψ, _, hex, hbody => by
    refine ctx_exs_elim Ξ ctx ψ hex (ctx_ex_elim (and_snd _ _) ?_)
    have hw : (ctx.weakenAppend Ξ).weakenHead s = ctx.weakenAppend (s :: Ξ) := by
      rw [MSBoundedFormula.weakenHead_eq_substBound, weakenAppend_eq_substBound,
        weakenAppend_eq_substBound, MSBoundedFormula.substBound_substBound]; rfl
    have hwψ : (ψ.weakenAppend Ξ).weakenHead s = ψ.weakenAppend (s :: Ξ) := by
      rw [MSBoundedFormula.weakenHead_eq_substBound, weakenAppend_eq_substBound,
        weakenAppend_eq_substBound, MSBoundedFormula.substBound_substBound]; rfl
    rw [weakenHead_inf, hw, hwψ]
    exact (ctx_and_intro ((and_fst _ _).imp_trans (and_fst _ _)) (and_snd _ _)).imp_trans hbody

private lemma bvar_split {S : Type*} {Γ : List S} :
    ∀ {Ξ : List S} {s : S} (z : BVar (Ξ ++ Γ) s),
      (∃ u : BVar Ξ s, z = BVar.inlAppend u) ∨ (∃ v : BVar Γ s, z = BVar.inrAppend Ξ v)
  | [], _, z => .inr ⟨z, rfl⟩
  | _ :: _, _, .zero => .inl ⟨.zero, rfl⟩
  | _ :: _, _, .succ w =>
    match bvar_split w with
    | .inl ⟨u, hu⟩ => .inl ⟨u.succ, hu ▸ (BVar.inlAppend_succ u).symm⟩
    | .inr ⟨v, hv⟩ => .inr ⟨v, hv ▸ (BVar.inrAppend_cons _ _ v).symm⟩

private lemma substBound_exs {S : Type*} {L : MSLanguage S} {Γ Δ : List S} :
    ∀ (Ξ : List S) (χ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ Γ))
      (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s),
      (χ.exs Ξ).substBound σ = (χ.substBound (liftSubstAppend Ξ σ)).exs Ξ
  | [], χ, σ => by
    change χ.substBound σ = χ.substBound (liftSubstAppend [] σ); congr 1; funext s v
    have hid : (fun ⦃r⦄ (x : Empty ⊕ BVar Δ r) ↦ Sum.map id (BVar.inrAppend []) x) =
        fun ⦃_⦄ x ↦ x := by funext r x; cases x <;> rfl
    exact (congrArg (MSTerm.relabel · (σ v)) hid |>.trans (MSTerm.relabel_id (σ v))).symm
  | s₀ :: Ξ, χ, σ => by
    change ((χ.ex s₀).exs Ξ).substBound σ =
      ((χ.substBound (liftSubstAppend (s₀ :: Ξ) σ)).ex s₀).exs Ξ
    rw [substBound_exs Ξ (χ.ex s₀) σ, substBound_ex]
    refine congrArg (MSBoundedFormula.exs Ξ) (congrArg (MSBoundedFormula.ex s₀)
      (congrArg χ.substBound (funext fun _ ↦ funext fun z ↦ ?_)))
    cases z with
    | zero => rfl
    | succ w =>
      change MSTerm.relabel (fun ⦃_⦄ ↦ Sum.map id BVar.succ) (liftSubstAppend Ξ σ w) =
        liftSubstAppend (s₀ :: Ξ) σ w.succ
      rw [liftSubstAppend_def, liftSubstAppend_def]
      have hre : ∀ {Ξ₀ : List S}
          (g₁ : ∀ ⦃s⦄, BVar Ξ₀ s → L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ ++ Δ) r) s)
          (g₂ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ ++ Δ) r) s)
          {r : S} (y : BVar (Ξ₀ ++ Γ) r),
          MSTerm.relabel (fun ⦃_⦄ ↦ Sum.map id (BVar.succ (s' := s₀))) (BVar.appendEnv g₁ g₂ y) =
            BVar.appendEnv (fun ⦃_⦄ u ↦ (g₁ u).relabel (fun ⦃_⦄ ↦ Sum.map id BVar.succ))
              (fun ⦃_⦄ v ↦ (g₂ v).relabel (fun ⦃_⦄ ↦ Sum.map id BVar.succ)) y := by
        intro Ξ₀; induction Ξ₀ with
        | nil => intro _ _ _ _; rfl
        | cons _ _ ih => intro _ _ _ y; cases y with | zero => rfl | succ _ => exact ih _ _ _
      rw [hre]
      rcases bvar_split w with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · rw [BVar.appendEnv_inlAppend, ← BVar.inlAppend_succ u, BVar.appendEnv_inlAppend]; rfl
      · rw [BVar.appendEnv_inrAppend, ← BVar.inrAppend_cons s₀ Ξ v, BVar.appendEnv_inrAppend]
        have htr : ∀ {r} (t : L.MSTerm (fun q ↦ Empty ⊕ BVar Δ q) r),
            (t.relabel (fun ⦃_⦄ ↦ Sum.map id (BVar.inrAppend Ξ))).relabel
              (fun ⦃_⦄ ↦ Sum.map id BVar.succ) =
            t.relabel (fun ⦃_⦄ ↦ Sum.map id (BVar.inrAppend (s₀ :: Ξ))) := by
          intro _ t; induction t with
          | var a => cases a with | inl e => exact e.elim | inr y => rfl
          | func _ _ ih => exact congrArg (MSTerm.func _) (funext ih)
        exact htr (σ v)

private lemma substBound_listSup {S : Type*} {L : MSLanguage S} {Γ Δ : List S}
    (l : List (L.MSBoundedFormula (fun _ ↦ Empty) Γ))
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r) s) :
    (MSBoundedFormula.listSup l).substBound σ =
      MSBoundedFormula.listSup (l.map fun φ ↦ φ.substBound σ) := by
  induction l with
  | nil => rfl
  | cons φ l ih =>
    change (φ ⊔ MSBoundedFormula.listSup l).substBound σ = _
    rw [substBound_sup, ih]; rfl

private lemma ctx_alls_imp_of_imp {S : Type*} {L : MSLanguage S} {T : L.MSTheory} :
    ∀ (Ξ : List S) {Γ : List S} (ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ)
      {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ Γ)},
      T.HilbertProves (ctx.weakenAppend Ξ ⟹ φ ⟹ ψ) →
      T.HilbertProves (ctx ⟹ φ.alls Ξ ⟹ ψ.alls Ξ)
  | [], _, _, _, _, h => by
    rw [weakenAppend_eq_substBound] at h
    simp only [BVar.inrAppend_nil, MSBoundedFormula.substBound_id] at h
    exact h
  | s₀ :: Ξ, _, ctx, _, _, h => by
    have hw : (ctx.weakenAppend Ξ).weakenHead s₀ = ctx.weakenAppend (s₀ :: Ξ) := by
      rw [MSBoundedFormula.weakenHead_eq_substBound, weakenAppend_eq_substBound,
        weakenAppend_eq_substBound, MSBoundedFormula.substBound_substBound]; rfl
    rw [← hw] at h
    exact ctx_alls_imp_of_imp Ξ ctx ((ctx_all_intro h).imp_trans (.logicAx (.allDist _ _)))

private lemma alls_imp_of_imp {S : Type*} {L : MSLanguage S} {T : L.MSTheory} :
    ∀ (Ξ : List S) {Γ : List S} {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ Γ)},
      T.HilbertProves (φ ⟹ ψ) → T.HilbertProves (φ.alls Ξ ⟹ ψ.alls Ξ)
  | [], _, _, _, h => h
  | s₀ :: Ξ, _, _, _, h =>
    alls_imp_of_imp Ξ (MSTheory.HilbertProves.mp (.logicAx (.allDist _ _)) (.gen s₀ h))

private lemma elem_all_iff_listInf {L : MSLanguage.{u, v, 0} ListSort} {T : L.MSTheory}
    {n : ℕ} {Γ : List ListSort} (c : Fin n → BVar Γ .elem)
    {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (hdom : T.HilbertProves (ctx ⟹ (MSBoundedFormula.listSup (List.ofFn fun k : Fin n ↦
      (.var (.inr .zero) : L.MSTerm _ .elem) =' .var (.inr (c k).succ))).all .elem))
    (θ : L.MSBoundedFormula (fun _ ↦ Empty) (.elem :: Γ)) :
    T.HilbertProves (ctx ⟹ (θ.all .elem ⟹ MSBoundedFormula.listInf (List.ofFn fun k : Fin n ↦
        θ.substHead (.var (.inr (c k)))))) ∧
      T.HilbertProves (ctx ⟹ (MSBoundedFormula.listInf (List.ofFn fun k : Fin n ↦
        θ.substHead (.var (.inr (c k)))) ⟹ θ.all .elem)) := by
  let fs : Fin n → L.MSBoundedFormula (fun _ ↦ Empty) Γ :=
    fun k ↦ θ.substHead (.var (.inr (c k)))
  refine ⟨ctx_const (ctx_listInf_ofFn fun k ↦ .logicAx (.allInst θ _)), curry (ctx_all_intro ?_)⟩
  have hw_dom : T.HilbertProves ((ctx ⊓ MSBoundedFormula.listInf (List.ofFn fs)).weakenHead .elem ⟹
      MSBoundedFormula.listSup (List.ofFn fun k : Fin n ↦
        (.var (.inr .zero) : L.MSTerm _ .elem) =' .var (.inr (c k).succ))) := by
    rw [weakenHead_inf]
    have hwe : T.HilbertProves ((ctx ⟹ (MSBoundedFormula.listSup (List.ofFn fun k : Fin n ↦
        (.var (.inr .zero) : L.MSTerm _ .elem) =' .var (.inr (c k).succ))).all .elem).weakenHead
        .elem) := MSTheory.HilbertProves.weaken .elem hdom
    rw [weakenHead_imp] at hwe
    exact (and_fst _ _).imp_trans (hwe.imp_trans (all_weakenHead_self_imp (T := T) _))
  refine ctx_listSup_elim hw_dom fun k ↦ ?_
  have hfk : T.HilbertProves
      ((((ctx ⊓ MSBoundedFormula.listInf (List.ofFn fs)).weakenHead .elem ⊓
        ((.var (.inr .zero) : L.MSTerm _ .elem) =' .var (.inr (c k).succ)))) ⟹
        (fs k).weakenHead .elem) := by
    rw [weakenHead_inf]
    exact ((and_fst _ _).imp_trans (and_snd _ _)).imp_trans
      (.weaken ListSort.elem (listInf_ofFn_proj fs k))
  have hcg := substBound_congr_imp (T := T) θ
    (ctx := (ctx ⊓ MSBoundedFormula.listInf (List.ofFn fs)).weakenHead .elem ⊓
      ((.var (.inr .zero) : L.MSTerm _ .elem) =' .var (.inr (c k).succ)))
    (σ₁ := fun ⦃_⦄ u ↦ ((BVar.cons (M := L.MSTerm _) (.var (.inr (c k)))
      fun ⦃_⦄ v ↦ .var (.inr v)) u).subst (liftBSubst fun ⦃_⦄ v ↦ .var (.inr v.succ)))
    (σ₂ := fun ⦃_⦄ u ↦ .var (.inr u)) fun ⦃_⦄ u ↦ by
      cases u with
      | zero =>
        simp only [BVar.cons_zero, term_subst_var_eq, liftBSubst_inr]
        exact ctx_eq_symm (and_snd _ _)
      | succ _ => simp only [BVar.cons_succ]; exact ctx_eq_refl _
  rw [MSBoundedFormula.substBound_id] at hcg
  have heq : (fs k).weakenHead .elem =
      θ.substBound (fun ⦃_⦄ u ↦ ((BVar.cons (M := L.MSTerm _) (.var (.inr (c k)))
        fun ⦃_⦄ v ↦ .var (.inr v)) u).subst (liftBSubst fun ⦃_⦄ v ↦ .var (.inr v.succ))) := by
    dsimp only [fs]
    rw [MSBoundedFormula.substHead_def, MSBoundedFormula.weakenHead_eq_substBound,
      MSBoundedFormula.substBound_substBound]; rfl
  rw [← heq] at hcg; exact ctx_mp hcg hfk

private lemma hilbertProves_alls_iff_finElemConj {L : MSLanguage.{u, v, 0} ListSort}
    {T : L.MSTheory} {n : ℕ} :
    ∀ (i : ℕ) {Γ : List ListSort} (c : Fin n → BVar Γ .elem)
      {ctx : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
      (_ : T.HilbertProves (ctx ⟹ (MSBoundedFormula.listSup (List.ofFn fun k : Fin n ↦
        (.var (.inr .zero) : L.MSTerm _ .elem) =' .var (.inr (c k).succ))).all .elem))
      (θ : L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate i .elem ++ Γ)),
      T.HilbertProves (ctx ⟹ (θ.alls (List.replicate i .elem) ⟹ finElemConj i c θ)) ∧
        T.HilbertProves (ctx ⟹ (finElemConj i c θ ⟹ θ.alls (List.replicate i .elem)))
  | 0, _, _, _, _, θ => ⟨ctx_const (.id θ), ctx_const (.id θ)⟩
  | i + 1, Γ, c, ctx, hdom, θ => by
    let Ξi := List.replicate i ListSort.elem
    let c' : Fin n → BVar (Ξi ++ Γ) .elem := fun k ↦ BVar.inrAppend Ξi (c k)
    have hdom_shift : T.HilbertProves (ctx.weakenAppend Ξi ⟹
        (MSBoundedFormula.listSup (List.ofFn fun k : Fin n ↦
          (.var (.inr .zero) : L.MSTerm _ .elem) =' .var (.inr (c' k).succ))).all .elem) := by
      rw [weakenAppend_eq_substBound]
      have hs := hilbertProves_substBound_imp
        (fun ⦃_⦄ v ↦ (.var (.inr (BVar.inrAppend Ξi v)) :
          L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξi ++ Γ) r) _)) hdom
      refine cast_concl hs ?_
      rw [MSBoundedFormula.substBound_all, substBound_listSup, List.map_ofFn]
      congr 1
    obtain ⟨h1, h2⟩ := elem_all_iff_listInf c' hdom_shift θ
    have ha1 := ctx_alls_imp_of_imp Ξi ctx h1
    have ha2 := ctx_alls_imp_of_imp Ξi ctx h2
    let f : Fin n → L.MSBoundedFormula (fun _ ↦ Empty) (Ξi ++ Γ) :=
      fun k ↦ θ.substHead (.var (.inr (c' k)))
    have hinf1 : T.HilbertProves ((MSBoundedFormula.listInf (List.ofFn f)).alls Ξi ⟹
        MSBoundedFormula.listInf (List.ofFn fun k ↦ (f k).alls Ξi)) :=
      ctx_listInf_ofFn fun k ↦ alls_imp_of_imp Ξi (listInf_ofFn_proj f k)
    have hinf2 : T.HilbertProves
        (MSBoundedFormula.listInf (List.ofFn fun k ↦ (f k).alls Ξi) ⟹
        (MSBoundedFormula.listInf (List.ofFn f)).alls Ξi) := by
      refine ctx_alls_intro Ξi (ctx_listInf_ofFn fun k ↦ ?_)
      have hp := listInf_ofFn_proj (T := T) (fun k ↦ (f k).alls Ξi) k
      have hw : T.HilbertProves
          ((MSBoundedFormula.listInf (List.ofFn fun k ↦ (f k).alls Ξi)).weakenAppend Ξi ⟹
            ((f k).alls Ξi).weakenAppend Ξi) := by
        rw [weakenAppend_eq_substBound, weakenAppend_eq_substBound]
        exact hilbertProves_substBound_imp _ hp
      refine hw.imp_trans ?_; rw [weakenAppend_eq_substBound]
      refine cast_concl (alls_subst_inst_imp Ξi (f k) _
        (fun ⦃_⦄ u ↦ .var (.inr (BVar.inlAppend u)))) ?_
      conv_rhs => rw [← MSBoundedFormula.substBound_id (f k)]
      refine congrArg (f k).substBound (funext fun _ ↦ funext fun z ↦ ?_)
      rcases bvar_split z with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · rw [BVar.appendEnv_inlAppend]
      · rw [BVar.appendEnv_inrAppend]
    have hconj1 : T.HilbertProves (ctx ⟹
        (MSBoundedFormula.listInf (List.ofFn fun k ↦ (f k).alls Ξi) ⟹ finElemConj (i + 1) c θ)) :=
      curry (ctx_listInf_ofFn fun k ↦ ctx_mp ((and_fst _ _).imp_trans
        (hilbertProves_alls_iff_finElemConj i c hdom (f k)).1)
        ((and_snd _ _).imp_trans (listInf_ofFn_proj (T := T) _ k)))
    have hconj2 : T.HilbertProves (ctx ⟹ (finElemConj (i + 1) c θ ⟹
        MSBoundedFormula.listInf (List.ofFn fun k ↦ (f k).alls Ξi))) :=
      curry (ctx_listInf_ofFn fun k ↦ ctx_mp ((and_fst _ _).imp_trans
        (hilbertProves_alls_iff_finElemConj i c hdom (f k)).2)
        ((and_snd _ _).imp_trans (listInf_ofFn_proj (T := T) _ k)))
    refine ⟨curry (ctx_mp ((and_fst _ _).imp_trans hconj1)
      (ctx_mp ((and_fst _ _).imp_trans (ctx_const hinf1))
        (ctx_mp ((and_fst _ _).imp_trans ha1) (and_snd _ _)))), ?_⟩
    exact curry (ctx_mp ((and_fst _ _).imp_trans ha2)
      (ctx_mp ((and_fst _ _).imp_trans (ctx_const hinf2))
        (ctx_mp ((and_fst _ _).imp_trans hconj2) (and_snd _ _))))

private lemma hilbertProves_inductionAxiom_congr {L : MSLanguage.{u, v, 0} ListSort}
    {T : L.MSTheory} (ϕ : listBaseLang →ᴸ L) {Δ : List ListSort}
    (ctx : L.MSBoundedFormula (fun _ ↦ Empty) Δ)
    {ψFin ψ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)}
    (h1 : T.HilbertProves (ctx.weakenHead .list ⟹ ψ ⟹ ψFin))
    (h2 : T.HilbertProves (ctx.weakenHead .list ⟹ ψFin ⟹ ψ)) :
    T.HilbertProves (ctx ⟹ listInductionAxiom ϕ ψFin ⟹ listInductionAxiom ϕ ψ) := by
  let σs : ∀ ⦃s⦄, BVar (.list :: Δ) s →
      L.MSTerm (fun r ↦ Empty ⊕ BVar (.elem :: .list :: Δ) r) s :=
    BVar.cons (consTerm ϕ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
      fun ⦃_⦄ v ↦ .var (.inr v.succ.succ)
  have hbase : T.HilbertProves (ctx ⟹ ψ.substHead (nilTerm ϕ) ⟹ ψFin.substHead (nilTerm ϕ)) := by
    have h1s := hilbertProves_substBound_imp
      (BVar.cons (M := L.MSTerm _) (nilTerm ϕ) fun ⦃_⦄ v ↦ .var (.inr v)) h1
    refine cast_proves h1s ?_
    rw [MSBoundedFormula.substHead_def, MSBoundedFormula.substHead_def,
      MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.substBound_substBound]
    congr 1; conv_rhs => rw [← MSBoundedFormula.substBound_id ctx]
    congr 1
  have hstep : T.HilbertProves (ctx ⟹
      (((ψ.weakenHead .elem ⟹ ψ.substBound σs).all .elem).all .list ⟹
       ((ψFin.weakenHead .elem ⟹ ψFin.substBound σs).all .elem).all .list)) := by
    refine ctx_alls_imp_of_imp [ListSort.elem, ListSort.list] ctx ?_
    have hw0 : ctx.weakenAppend [ListSort.elem, ListSort.list] =
        (ctx.weakenHead .list).weakenHead .elem := by
      rw [weakenHead2_eq_substBound, weakenAppend_eq_substBound]; rfl
    have hw2 : T.HilbertProves
        (ctx.weakenAppend [ListSort.elem, ListSort.list] ⟹
          ψFin.weakenHead ListSort.elem ⟹ ψ.weakenHead ListSort.elem) := by
      rw [hw0]
      simpa only [weakenHead_imp] using MSTheory.HilbertProves.weaken ListSort.elem h2
    have hsub1 : T.HilbertProves
        (ctx.weakenAppend [ListSort.elem, ListSort.list] ⟹
          ψ.substBound σs ⟹ ψFin.substBound σs) := by
      have h1s := hilbertProves_substBound_imp σs h1
      refine cast_proves h1s ?_; congr 1
      rw [weakenAppend_eq_substBound, MSBoundedFormula.weakenHead_eq_substBound,
        MSBoundedFormula.substBound_substBound]; rfl
    refine curry (curry (ctx_mp (((and_fst _ _).imp_trans (and_fst _ _)).imp_trans hsub1)
      (ctx_mp ((and_fst _ _).imp_trans (and_snd _ _))
        (ctx_mp (((and_fst _ _).imp_trans (and_fst _ _)).imp_trans hw2) (and_snd _ _)))))
  have hall : T.HilbertProves (ctx ⟹ ψFin.all .list ⟹ ψ.all .list) :=
    ctx_alls_imp_of_imp [ListSort.list] ctx (cast_proves h2 (by
      rw [weakenAppend_eq_substBound, MSBoundedFormula.weakenHead_eq_substBound]; rfl))
  rw [listInductionAxiom_def, listInductionAxiom_def]
  refine curry (curry (ctx_mp ((and_fst _ _).imp_trans ((and_fst _ _).imp_trans hall))
    (ctx_mp ((and_fst _ _).imp_trans (and_snd _ _)) (ctx_and_intro
      (ctx_mp ((and_fst _ _).imp_trans ((and_fst _ _).imp_trans hbase))
        ((and_snd _ _).imp_trans (and_fst _ _)))
      (ctx_mp ((and_fst _ _).imp_trans ((and_fst _ _).imp_trans hstep))
        ((and_snd _ _).imp_trans (and_snd _ _)))))))

/-- Any $k$-step induction axiom ($1 \le k$) on a formula $\psi$ proves the one-step induction
axiom on the same formula $\psi$ without changing quantifier complexity. -/
theorem hilbertProves_bigStep_imp_oneStep {L : MSLanguage.{u, v, 0} ListSort}
    (ϕ : listBaseLang →ᴸ L) {k : ℕ} (_hk : 1 ≤ k) {Δ : List ListSort}
    (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: Δ)) :
    (∅ : L.MSTheory).HilbertProves
      (closeAlls (listBigStepInductionAxiom ϕ k ψ ⟹ listInductionAxiom ϕ ψ)) := by
  refine (hilbertProves_closeAlls_iff _).mp ?_
  let T₀ : L.MSTheory := ∅
  let step1Body : L.MSBoundedFormula (fun _ ↦ Empty) (.elem :: .list :: Δ) :=
    ψ.weakenHead .elem ⟹ ψ.substBound (BVar.cons (M := L.MSTerm _)
      (consTerm ϕ (.var (.inr .zero)) (.var (.inr (BVar.succ BVar.zero))))
      fun ⦃_⦄ v ↦ .var (.inr v.succ.succ))
  let ctx : L.MSBoundedFormula (fun _ ↦ Empty) Δ :=
    listBigStepInductionAxiom ϕ k ψ ⊓ (ψ.substHead (nilTerm ϕ) ⊓ (step1Body.all .elem).all .list)
  let rec hstep_rec : ∀ (j : ℕ),
      T₀.HilbertProves (ctx ⟹ (ψ.substBound (BVar.cons (M := L.MSTerm _)
        (consMultTerm ϕ (fun p : Fin j ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem p))))
          (nilTerm ϕ))
        (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend (List.replicate j .elem) v))))).alls
          (List.replicate j .elem))
    | 0 => by
      refine cast_concl ((and_snd _ _).imp_trans (and_fst _ _)) ?_
      rw [MSBoundedFormula.substHead_def]; congr 1
    | j + 1 => by
      let Ξj := List.replicate j ListSort.elem
      let Ξ' := List.replicate (j + 1) ListSort.elem
      refine ctx_alls_intro Ξ' ?_
      let xs' : Fin (j + 1) → L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ' ++ Δ) r) .elem :=
        fun p ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem p)))
      let x0 := xs' 0
      let ys : Fin j → L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ' ++ Δ) r) .elem :=
        fun p ↦ xs' p.succ
      let tTail : L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ' ++ Δ) r) .list :=
        consMultTerm ϕ ys (nilTerm ϕ)
      have hih : T₀.HilbertProves (ctx.weakenAppend Ξ' ⟹
          ψ.substBound (BVar.cons tTail fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξ' v)))) := by
        rw [weakenAppend_eq_substBound]
        have h0 := (hilbertProves_substBound_imp
            (fun ⦃_⦄ v ↦ (.var (.inr (BVar.inrAppend Ξ' v)) :
              L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ' ++ Δ) r) _)) (hstep_rec j)).imp_trans
          (alls_subst_inst_imp Ξj _ _ (replicateBVarEnv ys))
        refine cast_concl h0 ?_; rw [MSBoundedFormula.substBound_substBound]
        refine congrArg ψ.substBound (funext fun _ ↦ funext fun u ↦ ?_)
        cases u with
        | zero =>
          simp only [BVar.cons_zero, subst_consMultTerm, subst_nilTerm, term_subst_var_eq,
            Sum.elim_inr, BVar.appendEnv_inlAppend, replicateBVarEnv_finToBVarReplicate]
          rfl
        | succ v =>
          simp only [BVar.cons_succ, term_subst_var_eq, Sum.elim_inr]
          exact BVar.appendEnv_inrAppend _ _ v
      have h1 := (hilbertProves_substBound_imp
          (fun ⦃_⦄ v ↦ (.var (.inr (BVar.inrAppend Ξ' v)) :
            L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξ' ++ Δ) r) _))
          (((and_snd _ _).imp_trans (and_snd _ _)) :
            T₀.HilbertProves (ctx ⟹ step1Body.alls [.elem, .list]))).imp_trans
        (alls_subst_inst_imp [ListSort.elem, ListSort.list] step1Body _
          (BVar.cons (M := L.MSTerm _) x0 (BVar.cons (M := L.MSTerm _) tTail BVar.elimNil)))
      rw [← weakenAppend_eq_substBound] at h1
      have h1' : T₀.HilbertProves (ctx.weakenAppend Ξ' ⟹
          (ψ.substBound (BVar.cons tTail fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξ' v))) ⟹
           ψ.substBound (BVar.cons (consTerm ϕ x0 tTail)
             fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξ' v))))) := by
        refine cast_concl h1 ?_
        dsimp only [step1Body]
        rw [MSBoundedFormula.substBound_imp, MSBoundedFormula.weakenHead_eq_substBound,
          MSBoundedFormula.substBound_substBound, MSBoundedFormula.substBound_substBound]
        refine congrArg₂ MSBoundedFormula.imp (congrArg ψ.substBound ?_) (congrArg ψ.substBound ?_)
        · funext _ u; cases u <;> simp
        · funext _ u; cases u <;> simp
      refine cast_concl (ctx_mp h1' hih) ?_
      · congr 1; funext _ u; cases u with
        | zero =>
          symm; rw [BVar.cons_zero, BVar.cons_zero, consMultTerm_cons]
          refine congrArg₂ (consTerm ϕ) rfl (congrArg₂ (consMultTerm ϕ) ?_ rfl)
          funext p; rfl
        | succ _ => rfl
  let Ξk := List.replicate k ListSort.elem
  have hstep_k : T₀.HilbertProves (ctx ⟹
      ((ψ.weakenAppend Ξk ⟹ ψ.substBound (BVar.cons (M := L.MSTerm _)
        (consMultTerm ϕ (fun i ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem i))))
          (.var (.inr (BVar.inrAppend Ξk .zero))))
        (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξk v.succ))))).alls Ξk).all .list) := by
    refine ctx_all_intro (ctx_alls_intro Ξk (curry ?_))
    have hacc : ∀ (j : ℕ) (hj : j ≤ k),
        T₀.HilbertProves
          (((ctx.weakenHead .list).weakenAppend Ξk ⊓ ψ.weakenAppend Ξk) ⟹
            ψ.substBound (BVar.cons (M := L.MSTerm _)
              (consMultTerm ϕ (fun i : Fin j ↦
                .var (Sum.inr (BVar.inlAppend (finToBVarReplicate .elem
                  ⟨k - j + i.val, by omega⟩))))
                (.var (Sum.inr (BVar.inrAppend Ξk .zero))))
              (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend Ξk v.succ))))) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine cast_concl (and_snd _ _) ?_
        rw [weakenAppend_eq_substBound]; congr 1; funext _ u; cases u <;> rfl
      | succ j ih =>
        intro hj
        have hih := ih (by omega)
        let xh : L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξk ++ (.list :: Δ)) r) .elem :=
          .var (.inr (BVar.inlAppend (finToBVarReplicate .elem ⟨k - (j + 1), by omega⟩)))
        let tTail : L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξk ++ (.list :: Δ)) r) .list :=
          consMultTerm ϕ (fun i : Fin j ↦
            .var (Sum.inr (BVar.inlAppend (finToBVarReplicate .elem ⟨k - j + i.val, by omega⟩))))
            (.var (Sum.inr (BVar.inrAppend Ξk .zero)))
        let σk : ∀ ⦃s⦄, BVar Δ s → L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξk ++ (.list :: Δ)) r) s :=
          fun ⦃_⦄ v ↦ .var (Sum.inr (BVar.inrAppend Ξk (BVar.succ (s' := .list) v)))
        have hcw : (ctx.weakenHead .list).weakenAppend Ξk = ctx.substBound σk := by
          rw [weakenAppend_eq_substBound, MSBoundedFormula.weakenHead_eq_substBound,
            MSBoundedFormula.substBound_substBound]; rfl
        have hc := (hilbertProves_substBound_imp σk (((and_snd _ _).imp_trans (and_snd _ _)) :
            T₀.HilbertProves (ctx ⟹ step1Body.alls [.elem, .list]))).imp_trans
          (alls_subst_inst_imp [ListSort.elem, ListSort.list] step1Body σk
            (BVar.cons (M := L.MSTerm _) xh (BVar.cons (M := L.MSTerm _) tTail BVar.elimNil)))
        rw [← hcw] at hc
        have hst : T₀.HilbertProves
            (((ctx.weakenHead .list).weakenAppend Ξk ⊓ ψ.weakenAppend Ξk) ⟹
              (ψ.substBound (BVar.cons tTail σk) ⟹
               ψ.substBound (BVar.cons (consTerm ϕ xh tTail) σk))) := by
          refine cast_concl ((and_fst _ _).imp_trans hc) ?_; dsimp only [step1Body]
          rw [MSBoundedFormula.substBound_imp, MSBoundedFormula.weakenHead_eq_substBound,
            MSBoundedFormula.substBound_substBound, MSBoundedFormula.substBound_substBound]
          refine congrArg₂ MSBoundedFormula.imp (congrArg ψ.substBound ?_)
            (congrArg ψ.substBound ?_)
          · funext _ u; cases u <;> simp [σk]
          · funext _ u; cases u <;> simp [σk]
        refine cast_concl (ctx_mp hst hih) ?_
        congr 1; funext _ u; cases u with
        | zero =>
          simp only [BVar.cons_zero]
          rw [consMultTerm_cons]; refine congrArg₂ (consTerm ϕ) rfl ?_
          dsimp only [tTail, Fin.tail]
          refine congrArg (consMultTerm ϕ · _) (funext fun p ↦ ?_)
          exact congrArg MSTerm.var (congrArg Sum.inr (congrArg BVar.inlAppend
            (congrArg (finToBVarReplicate .elem) (Fin.ext (by dsimp [Fin.succ]; omega)))))
        | succ _ => rfl
    refine cast_concl (hacc k le_rfl) ?_
    congr 1; funext _ u; cases u with
    | zero =>
      simp only [BVar.cons_zero, Nat.sub_self, zero_add]
    | succ _ => rfl
  have hbases : T₀.HilbertProves (ctx ⟹ MSBoundedFormula.listInf (List.ofFn fun i : Fin k ↦
      (ψ.substBound (BVar.cons (M := L.MSTerm _)
        (consMultTerm ϕ (fun j ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem j))))
          (nilTerm ϕ))
        (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend (List.replicate i.val .elem) v))))).alls
          (List.replicate i.val .elem))) :=
    ctx_listInf_ofFn fun i ↦ hstep_rec i.val
  have hax : T₀.HilbertProves (ctx ⟹ listBigStepInductionAxiom ϕ k ψ) := and_fst _ _
  rw [listBigStepInductionAxiom_def] at hax
  exact curry (ctx_mp hax (ctx_and_intro hbases hstep_k))

/-- Remark: when the `.elem` sort provably consists of $n$ elements
(`elemDomainSizeSentence L n`), $(m + 1)$-step quantifier-free list induction reduces to $m$-step
quantifier-free list induction ($1 \le m$) without increasing quantifier complexity. -/
theorem hilbertProves_succBigStep_of_bigStep_finiteElemDomain
    {L : MSLanguage.{u, v, 0} ListSort} {T : L.MSTheory} {n : ℕ}
    (hdom : T.HilbertProves (elemDomainSizeSentence L n))
    (ϕ : listBaseLang →ᴸ L) {m : ℕ} (hm : 1 ≤ m)
    (hindm : listBigStepInductionSchema ϕ m (openFormulas L) ⊆ T) :
    ∀ σ ∈ listBigStepInductionSchema ϕ (m + 1) (openFormulas L), T.HilbertProves σ := by
  rintro _ ⟨Δ, φ, hφ, rfl⟩
  refine (hilbertProves_closeAlls_iff _).mp ?_
  let Ξn := List.replicate n ListSort.elem
  let domBody : L.MSBoundedFormula (fun _ ↦ Empty) (Ξn ++ []) :=
    (MSBoundedFormula.listSup (List.ofFn fun k : Fin n ↦
      (.var (.inr .zero) : L.MSTerm (fun r ↦ Empty ⊕ BVar (.elem :: (Ξn ++ [])) r) .elem) ='
        .var (.inr (BVar.inlAppend (Δ₂ := []) (finToBVarReplicate .elem k)).succ))).all .elem
  let σw : ∀ ⦃s⦄, BVar (Ξn ++ []) s → L.MSTerm (fun r ↦ Empty ⊕ BVar (Ξn ++ Δ) r) s :=
    liftSubstAppend Ξn BVar.elimNil
  let domΔ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξn ++ Δ) := domBody.substBound σw
  have hdom_exs : T.HilbertProves (domΔ.exs Ξn) := by
    have hs := hilbertProves_substBound
      (BVar.elimNil (M := L.MSTerm (fun r ↦ Empty ⊕ BVar Δ r))) hdom
    refine cast_proves hs ?_
    change (domBody.exs Ξn).substBound BVar.elimNil = domΔ.exs Ξn
    rw [substBound_exs]
  let cList : Fin n → BVar (.list :: (Ξn ++ Δ)) .elem :=
    fun k ↦ (BVar.inlAppend (finToBVarReplicate .elem k)).succ
  have hdomList : T.HilbertProves (domΔ.weakenHead .list ⟹
      (MSBoundedFormula.listSup (List.ofFn fun k : Fin n ↦
        (.var (.inr .zero) : L.MSTerm _ .elem) =' .var (.inr (cList k).succ))).all .elem) := by
    have h0 : T.HilbertProves (domΔ.weakenHead .list ⟹ domΔ.weakenHead .list) := .id _
    refine cast_concl h0 ?_
    dsimp only [domΔ, domBody, σw]; rw [liftSubstAppend_def]
    rw [MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.substBound_substBound,
      MSBoundedFormula.substBound_all, substBound_listSup, List.map_ofFn]
    congr 1; congr 1; congr 1; funext k; dsimp only [Function.comp_apply]; rw [substBound_bdEqual]
    refine congrArg₂ MSTerm.bdEqual rfl ?_
    simp only [term_subst_var_eq, liftBSubst_inr, BVar.cons_succ, BVar.appendEnv_inlAppend,
      Sum.elim_inr, cList]
    rfl
  let φ' : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: (Ξn ++ Δ)) :=
    φ.substBound (BVar.cons (.var (.inr .zero)) fun ⦃_⦄ v ↦
      .var (.inr (BVar.inrAppend Ξn v).succ))
  let θ' (k : ℕ) :
      L.MSBoundedFormula (fun _ ↦ Empty) (List.replicate k .elem ++ (.list :: (Ξn ++ Δ))) :=
    φ'.substBound (BVar.cons (M := L.MSTerm _)
      (consMultTerm ϕ (fun j ↦ .var (.inr (BVar.inlAppend (finToBVarReplicate .elem j))))
        (.var (.inr (BVar.inrAppend (List.replicate k ListSort.elem) .zero))))
      (fun ⦃_⦄ v ↦ .var (.inr (BVar.inrAppend (List.replicate k ListSort.elem) v.succ))))
  let ψFin : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: (Ξn ++ Δ)) :=
    MSBoundedFormula.listInf (List.ofFn fun i : Fin (m + 1) ↦ finElemConj i.val cList (θ' i.val))
  have hψFinQF : ψFin ∈ openFormulas L (.list :: (Ξn ++ Δ)) :=
    MSBoundedFormula.IsQF.listInf fun _ hmem ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
      exact isQF_finElemConj i.val cList (isQF_substBound (isQF_substBound
        (mem_openFormulas_iff.mp hφ) _) _)
  have hind1 : T.HilbertProves (listInductionAxiom ϕ ψFin) := by
    have hm_ax : T.HilbertProves (listBigStepInductionAxiom ϕ m ψFin) :=
      (hilbertProves_closeAlls_iff _).mpr (.ax (hindm ⟨Ξn ++ Δ, ψFin, hψFinQF, rfl⟩))
    have hm1 := ((hilbertProves_closeAlls_iff _).mpr
      (hilbertProves_bigStep_imp_oneStep ϕ hm ψFin)).mono (Set.empty_subset T)
    exact .mp hm1 hm_ax
  let ψ : L.MSBoundedFormula (fun _ ↦ Empty) (.list :: (Ξn ++ Δ)) :=
    MSBoundedFormula.listInf (List.ofFn fun i : Fin m.succ ↦
      (θ' i.val).alls (List.replicate i.val .elem))
  have h1 : T.HilbertProves (domΔ.weakenHead .list ⟹ (ψ ⟹ ψFin)) :=
    curry (ctx_listInf_ofFn fun i ↦ ctx_mp ((and_fst _ _).imp_trans
      (hilbertProves_alls_iff_finElemConj i.val cList hdomList (θ' i.val)).1)
      ((and_snd _ _).imp_trans (listInf_ofFn_proj (T := T) _ i)))
  have h2 : T.HilbertProves (domΔ.weakenHead .list ⟹ (ψFin ⟹ ψ)) :=
    curry (ctx_listInf_ofFn fun i ↦ ctx_mp ((and_fst _ _).imp_trans
      (hilbertProves_alls_iff_finElemConj i.val cList hdomList (θ' i.val)).2)
      ((and_snd _ _).imp_trans (listInf_ofFn_proj (T := T) _ i)))
  have hindψ : T.HilbertProves (domΔ ⟹ listInductionAxiom ϕ ψ) :=
    ctx_mp (hilbertProves_inductionAxiom_congr ϕ domΔ h1 h2) (ctx_const hind1)
  have hsim := ((hilbertProves_closeAlls_iff _).mpr
    (hilbertProves_imp_bigStepInductionAxiom ϕ (Nat.le_add_left 1 m) φ')).mono (Set.empty_subset T)
  have hbig' : T.HilbertProves (domΔ ⟹ listBigStepInductionAxiom ϕ (m + 1) φ') :=
    hindψ.imp_trans hsim
  have hbigΔ :
      T.HilbertProves (domΔ ⟹ (listBigStepInductionAxiom ϕ (m + 1) φ).weakenAppend Ξn) := by
    refine cast_concl hbig' ?_
    rw [weakenAppend_eq_substBound, listBigStepInductionAxiom_def, listBigStepInductionAxiom_def]
    dsimp only [φ']
    rw [MSBoundedFormula.substBound_imp, substBound_inf, substBound_listInf, List.map_ofFn,
      MSBoundedFormula.substBound_all]
    refine congrArg₂ MSBoundedFormula.imp (congrArg₂ (· ⊓ ·) ?_ ?_) ?_
    · refine congrArg MSBoundedFormula.listInf (congrArg List.ofFn (funext fun i ↦ ?_))
      dsimp only [Function.comp_apply]
      rw [substBound_alls, MSBoundedFormula.substBound_substBound,
        MSBoundedFormula.substBound_substBound]
      refine congrArg (MSBoundedFormula.alls _)
        (congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ ?_))
      cases u with
      | zero =>
        simp only [BVar.cons_zero, subst_consMultTerm, subst_nilTerm, term_subst_var_eq,
          Sum.elim_inr]
        refine congrArg₂ (consMultTerm ϕ) (funext fun j ↦ ?_) rfl
        rw [liftSubstAppend_def, BVar.appendEnv_inlAppend]
      | succ v =>
        simp only [BVar.cons_succ, term_subst_var_eq, Sum.elim_inr]
        rw [liftSubstAppend_def, BVar.appendEnv_inrAppend]; rfl
    · refine congrArg (MSBoundedFormula.all ListSort.list) ?_
      rw [substBound_alls, MSBoundedFormula.substBound_imp]
      refine congrArg (MSBoundedFormula.alls _) (congrArg₂ MSBoundedFormula.imp ?_ ?_)
      · rw [weakenAppend_eq_substBound, weakenAppend_eq_substBound,
          MSBoundedFormula.substBound_substBound, MSBoundedFormula.substBound_substBound]
        refine congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ ?_)
        cases u with
        | zero =>
          simp only [term_subst_var_eq, Sum.elim_inr, BVar.cons_zero, liftSubstAppend_inrAppend]
          rfl
        | succ v =>
          rw [liftSubstAppend_def]; simp only [term_subst_var_eq, Sum.elim_inr]
          rw [BVar.appendEnv_inrAppend]; rfl
      · rw [MSBoundedFormula.substBound_substBound, MSBoundedFormula.substBound_substBound]
        refine congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ ?_)
        cases u with
        | zero =>
          simp only [BVar.cons_zero, subst_consMultTerm, term_subst_var_eq, Sum.elim_inr]
          rw [liftSubstAppend_def]
          refine congrArg₂ (consMultTerm ϕ) ?_ ?_
          · funext j; rw [BVar.appendEnv_inlAppend]
          · rw [BVar.appendEnv_inrAppend]; rfl
        | succ v =>
          simp only [BVar.cons_succ, term_subst_var_eq, Sum.elim_inr]
          rw [liftSubstAppend_def, BVar.appendEnv_inrAppend]; rfl
    · rw [MSBoundedFormula.substBound_all]
      refine congrArg (MSBoundedFormula.all ListSort.list)
        (congrArg φ.substBound (funext fun _ ↦ funext fun u ↦ ?_))
      cases u <;> rfl
  refine .mp (ctx_exs_elim Ξn ⊤ (listBigStepInductionAxiom ϕ (m + 1) φ) (ctx_const hdom_exs)
    ((and_snd _ _).imp_trans hbigΔ)) hilbertProves_top

end Papers.arxiv_2305_08682
