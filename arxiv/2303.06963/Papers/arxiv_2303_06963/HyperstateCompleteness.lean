module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.PartialStateEmbedding

/-!
# Section 2.3 (cont.): Standard Completeness, Hyperstate Completeness, and Variable Padding

Formalizes the completeness theorems of Section 2.3 of Flaminio and Ugolini (*Encoding de Finetti's
coherence within Łukasiewicz logic and MV-algebras*, `arXiv:2303.06963`):
- `thmCompl2`: finite-context completeness of `FP(Ł, Ł)` with respect to standard `[0, 1]`-states
  of `Free(|Var(Φ, Ψ)|)` (`thmCompl2_of_subset`, `thmCompl2_theorem`).
- `propHyper`: soundness and completeness of `FP(Ł, Ł)` with respect to `[0, 1]*`-valued
  hyperstates.
- `propNumVariables`: padding modal formulas to share atomic modal subformulas `P(γ)`.

## Main declarations

- `Papers.arxiv_2303_06963.thmCompl2`, `Papers.arxiv_2303_06963.thmCompl2_of_subset`,
  `Papers.arxiv_2303_06963.thmCompl2_theorem`
- `Papers.arxiv_2303_06963.realUnitToHyperUnit`, `Papers.arxiv_2303_06963.MVState.toHyperState`
- `Papers.arxiv_2303_06963.propHyper`
- `Papers.arxiv_2303_06963.padModalEvents`, `Papers.arxiv_2303_06963.propNumVariables`

## Source correspondence

- Proposition 2.15 (, `main.tex:332-334`): `propHyper`.
- Theorem 2.17 (, `main.tex:348-350`): `thmCompl2`, `thmCompl2_of_subset`,
  `thmCompl2_theorem`.
- Proposition 2.18 (, `main.tex:373-375`): `padModalEvents`,
  `propNumVariables`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section ChainAndCompleteness

private def AxFP : Set ModalForm :=
  {X : ModalForm | FP.IsAxiom X} ∪ {X : ModalForm | ∃ φ : EventForm,
    LukasiewiczLogic.IsTheorem φ ∧ X = P φ}

private lemma fp_derivable_iff_luk_derivable {Γ : Set ModalForm} {Φ : ModalForm} :
    FP.Derivable Γ Φ ↔ LukasiewiczLogic.Derivable (Γ ∪ AxFP) Φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | premise hm => exact .premise (Or.inl hm)
    | ax ha => exact .premise (Or.inr (Or.inl ha))
    | nec ht => exact .premise (Or.inr (Or.inr ⟨_, ht, rfl⟩))
    | mp _ _ i1 i2 => exact .mp i1 i2
  · induction h with
    | premise hm =>
      rcases hm with hΓ | (ha | ⟨φ, ht, rfl⟩)
      · exact .premise hΓ
      · exact .ax ha
      · exact .nec ht
    | ax ha => exact .ax (.luk ha)
    | mp _ _ i1 i2 => exact .mp i1 i2

private lemma eventTerm_eval_eq_freeOfEvent {vs : List ℕ} {φ : EventForm}
    (hφ : ∀ x ∈ eventVars φ, x ∈ vs) (w : ℕ → unitInterval) :
    φ.eval w = MVAlgebra.FreeMVAlgebra.evalCube (freeOfEvent vs φ) fun i ↦ w (vs.get i) := by
  induction φ with
  | var k =>
    have hk := hφ k (mem_eventVars_var k)
    have h1 : freeOfEvent vs (.var k) =
        MVAlgebra.FreeMVAlgebra.var ⟨vs.idxOf k, List.idxOf_lt_length_iff.mpr hk⟩ := by
      change dite (k ∈ vs)
        (fun h ↦ MVAlgebra.FreeMVAlgebra.var (⟨vs.idxOf k, List.idxOf_lt_length_iff.mpr h⟩ :
          Fin vs.length))
        (fun _ ↦ MVAlgebra.mvZero) = _
      split_ifs; rfl
    rw [MVTerm.eval_var, h1, MVAlgebra.FreeMVAlgebra.evalCube_var, List.get_eq_getElem,
      List.getElem_idxOf]
  | zero => rw [MVTerm.eval_zero, freeOfEvent_zero, MVAlgebra.FreeMVAlgebra.evalCube_mvZero]
  | neg _ ih =>
    simp only [eventVars_neg] at hφ
    simp only [MVTerm.eval_neg, freeOfEvent_neg, MVAlgebra.FreeMVAlgebra.evalCube_mvNeg, ih hφ]
  | add _ _ iha ihb =>
    simp only [eventVars_add, Finset.mem_union] at hφ
    simp only [MVTerm.eval_add, freeOfEvent_add, MVAlgebra.FreeMVAlgebra.evalCube_mvAdd,
      iha fun x hx ↦ hφ x (Or.inl hx), ihb fun x hx ↦ hφ x (Or.inr hx)]

private def modalSubterms : ModalForm → Finset ModalForm
  | .var φ => {.var φ}
  | .zero => {.zero}
  | .neg Φ => insert (.neg Φ) (modalSubterms Φ)
  | .add Φ Ψ => insert (.add Φ Ψ) (modalSubterms Φ ∪ modalSubterms Ψ)

private lemma mem_modalSubterms_self (Φ : ModalForm) : Φ ∈ modalSubterms Φ := by
  cases Φ <;> simp [modalSubterms]

private lemma modalSubterms_neg {Φ : ModalForm} : modalSubterms Φ ⊆ modalSubterms (.neg Φ) :=
  fun _ h ↦ Finset.mem_insert_of_mem h

private lemma modalSubterms_add_left {Φ Ψ : ModalForm} :
    modalSubterms Φ ⊆ modalSubterms (.add Φ Ψ) :=
  fun _ h ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

private lemma modalSubterms_add_right {Φ Ψ : ModalForm} :
    modalSubterms Ψ ⊆ modalSubterms (.add Φ Ψ) :=
  fun _ h ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ h)

private lemma eval_modal_eq_lam_of_isPartialMVEmbedding {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]
    {X : Set (Set.Icc (0 : G) u)} {lam : Set.Icc (0 : G) u → unitInterval}
    (hpart : IsPartialMVEmbedding X lam)
    (v₁ : EventForm → Set.Icc (0 : G) u) (v₂ : EventForm → unitInterval)
    (Φ : ModalForm) (hv : ∀ φ ∈ modalEvents Φ, v₂ φ = lam (v₁ φ))
    (hsub : ∀ Χ ∈ modalSubterms Φ, Χ.eval v₁ ∈ X) :
    Φ.eval v₂ = lam (Φ.eval v₁) := by
  induction Φ with
  | var φ =>
    exact hv φ (by rw [← P_def, modalEvents_p]; exact Finset.mem_singleton_self _)
  | zero =>
    rw [MVTerm.eval_zero, MVTerm.eval_zero]
    exact (hpart.2.1 (hsub .zero (mem_modalSubterms_self .zero))).symm
  | neg Φ ih =>
    have ih' := ih (fun φ hφ ↦ hv φ (by simpa [modalEvents_neg] using hφ))
      (fun Χ hΧ ↦ hsub Χ (modalSubterms_neg hΧ))
    rw [MVTerm.eval_neg, MVTerm.eval_neg, ih',
      ← hpart.2.2.2.1 _ (hsub Φ (modalSubterms_neg (mem_modalSubterms_self Φ)))
        (hsub (.neg Φ) (mem_modalSubterms_self _))]
  | add Φ₁ Φ₂ ih₁ ih₂ =>
    have ih₁' := ih₁ (fun φ hφ ↦ hv φ (by simp [modalEvents_add, hφ]))
      (fun Χ hΧ ↦ hsub Χ (modalSubterms_add_left hΧ))
    have ih₂' := ih₂ (fun φ hφ ↦ hv φ (by simp [modalEvents_add, hφ]))
      (fun Χ hΧ ↦ hsub Χ (modalSubterms_add_right hΧ))
    rw [MVTerm.eval_add, MVTerm.eval_add, ih₁', ih₂',
      ← hpart.2.2.2.2 _ (hsub Φ₁ (modalSubterms_add_left (mem_modalSubterms_self Φ₁)))
        _ (hsub Φ₂ (modalSubterms_add_right (mem_modalSubterms_self Φ₂)))
        (hsub (.add Φ₁ Φ₂) (mem_modalSubterms_self _))]

/-- Finite-context completeness of `FP(Ł, Ł)` with respect to standard `[0, 1]`-states of
`Free(n)` where `n = |Var(Φ, Ψ)|`. -/
theorem thmCompl2 (Φ Ψ : ModalForm) :
    let vs := sortedVars (modalVars Φ ∪ modalVars Ψ)
    FP.Derivable {Φ} Ψ ↔
      ∀ s : MVState (MVAlgebra.FreeMVAlgebra (Fin vs.length)),
        evalMVState vs s Φ = MVAlgebra.mvOne → evalMVState vs s Ψ = MVAlgebra.mvOne := by
  intro vs
  refine ⟨fun h s hs ↦ h.evalGroupState_eq_one_of_forall_eq_one vs s fun _ hm ↦
    (Set.mem_singleton_iff.mp hm) ▸ hs, fun hsem ↦ ?_⟩
  by_contra hnot
  rw [fp_derivable_iff_luk_derivable,
    show ({Φ} ∪ AxFP : Set ModalForm) = insert Φ AxFP from by ext; simp] at hnot
  let LAlg := LukasiewiczLogic.LindenbaumAlgebra (V := EventForm) AxFP
  let xΦ : LAlg := LukasiewiczLogic.LindenbaumAlgebra.mk AxFP Φ
  let xΨ : LAlg := LukasiewiczLogic.LindenbaumAlgebra.mk AxFP Ψ
  have hxΨ_not : xΨ ∉ MVAlgebra.Filter.principal xΦ := by
    intro hmem
    rw [MVAlgebra.Filter.mem_principal_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hk_imp : MVAlgebra.mvImp (MVAlgebra.mvPow xΦ k) xΨ = MVAlgebra.mvOne :=
      MVAlgebra.mvLe_iff_mvImp_eq_one.mp hk
    have hmk : LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (MVTerm.imp (Φ.pow k) Ψ) =
        MVAlgebra.mvOne := by
      simpa only [xΦ, xΨ, ← LukasiewiczLogic.eval_canonVal AxFP,
        MVTerm.eval_imp, MVTerm.eval_pow, MVHom.map_mvPow] using hk_imp
    rw [LukasiewiczLogic.LindenbaumAlgebra.mk_eq_one_iff] at hmk
    cases k with
    | zero =>
      rw [MVTerm.pow_zero] at hmk
      exact hnot ((LukasiewiczLogic.derivable_one_imp_iff Ψ).mp hmk |>.mono (Set.subset_insert _ _))
    | succ k' =>
      exact hnot ((LukasiewiczLogic.derivable_insert_iff_exists_pow_imp Φ Ψ).mpr
        ⟨k' + 1, Nat.succ_pos _, hmk⟩)
  obtain ⟨Q, hQ_prime, hFQ, hxΨ_nQ⟩ :=
    (MVAlgebra.Filter.principal xΦ).exists_isPrime_le_and_notMem hxΨ_not
  have hQ_chain : MVAlgebra.IsMVChain Q.Quotient :=
    Q.isMVChain_quotient_iff_isPrime.mpr hQ_prime
  obtain ⟨G, iA, iL, iO, u, hf, hu_pos, e, he0, heneg, headd⟩ :=
    MVAlgebra.exists_totalAddCommGroup_iccEquiv hQ_chain
  let _ := iA; let _ := iL; let _ := iO; let _ := hf
  let π : EventForm → Q.Quotient :=
    fun φ ↦ Q.quotientMk (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (P φ))
  have hπ_luk {φ ψ : EventForm} (h : LukasiewiczLogic.IsTheorem (MVTerm.equiv φ ψ)) :
      π φ = π ψ := by
    have hfp : FP.Provable (MVTerm.equiv (P φ) (P ψ)) := by
      have h1 := FP.isTheorem_equiv_bind_of_forall_luk_equiv (.var () : MVTerm Unit)
        (φ := fun _ ↦ φ) (φ' := fun _ ↦ ψ) fun _ ↦ h
      simpa only [MVTerm.bind_var] using h1
    have hluk := fp_derivable_iff_luk_derivable.mp hfp
    rw [Set.empty_union] at hluk
    have heq_alg : LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (P φ) =
        LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (P ψ) := by
      rw [LukasiewiczLogic.LindenbaumAlgebra.mk_eq_iff,
        LukasiewiczLogic.provablyEquiv_iff_derivable_equiv]
      exact hluk
    exact congrArg Q.quotientMk heq_alg
  let rep : MVAlgebra.FreeMVAlgebra (Fin vs.length) → EventForm := fun a ↦
    ((Classical.choose (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin vs.length) a)).map vs.get)
  have hrep_spec (a : MVAlgebra.FreeMVAlgebra (Fin vs.length)) :
      MVAlgebra.FreeMVAlgebra.mk
          (Classical.choose (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin vs.length) a)) = a :=
    Classical.choose_spec (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin vs.length) a)
  have hπ_rep_mk (t : MVTerm (Fin vs.length)) :
      π (rep (MVAlgebra.FreeMVAlgebra.mk t)) = π (t.map vs.get) := by
    apply hπ_luk
    have hmk : MVAlgebra.FreeMVAlgebra.mk
        (Classical.choose (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin vs.length)
          (MVAlgebra.FreeMVAlgebra.mk t))) = MVAlgebra.FreeMVAlgebra.mk t :=
      hrep_spec (MVAlgebra.FreeMVAlgebra.mk t)
    have hth : LukasiewiczLogic.IsTheorem (MVTerm.equiv
        (Classical.choose (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin vs.length)
          (MVAlgebra.FreeMVAlgebra.mk t))) t) := by
      rw [LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one]; intro v
      rw [MVTerm.eval_equiv_eq_one_iff, ← MVAlgebra.FreeMVAlgebra.evalCube_mk,
        ← MVAlgebra.FreeMVAlgebra.evalCube_mk, hmk]
    simpa only [MVTerm.map_equiv] using hth.map vs.get
  let eHom : MVEquiv Q.Quotient (Set.Icc (0 : G) u) :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_mvZero' := he0, map_mvNeg' := heneg, map_mvAdd' := headd }
  let sG : GroupState (MVAlgebra.FreeMVAlgebra (Fin vs.length)) G u :=
    { toFun := fun a ↦ eHom (π (rep a))
      map_mvOne' := by
        rw [← MVAlgebra.FreeMVAlgebra.mk_one, hπ_rep_mk, MVTerm.map_one]
        have hfp : FP.Provable (P (.one : EventForm)) := FP.isTheorem_p_one
        have hluk := fp_derivable_iff_luk_derivable.mp hfp
        rw [Set.empty_union, ← LukasiewiczLogic.LindenbaumAlgebra.mk_eq_one_iff] at hluk
        change eHom (Q.quotientMk (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (P .one))) =
          MVAlgebra.mvOne
        rw [hluk, Q.quotientMk_mvOne, eHom.map_mvOne]
      map_add_of_mul_eq_zero' := fun {a b} hab ↦ by
        obtain ⟨ta, rfl⟩ := MVAlgebra.FreeMVAlgebra.mk_surjective (Fin vs.length) a
        obtain ⟨tb, rfl⟩ := MVAlgebra.FreeMVAlgebra.mk_surjective (Fin vs.length) b
        have hdisj : LukasiewiczLogic.IsTheorem
            (MVTerm.neg (MVTerm.mul (ta.map vs.get) (tb.map vs.get))) := by
          rw [LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one]; intro v
          have hmv : MVAlgebra.FreeMVAlgebra.evalCube
              (MVAlgebra.mvMul (MVAlgebra.FreeMVAlgebra.mk ta) (MVAlgebra.FreeMVAlgebra.mk tb))
              (v ∘ vs.get) = MVAlgebra.mvZero := by
            rw [hab, MVAlgebra.FreeMVAlgebra.evalCube_mvZero]
          rw [MVAlgebra.FreeMVAlgebra.evalCube_mvMul, MVAlgebra.FreeMVAlgebra.evalCube_mk,
            MVAlgebra.FreeMVAlgebra.evalCube_mk] at hmv
          rw [MVTerm.eval_neg, MVTerm.eval_mul, MVTerm.eval_map, MVTerm.eval_map, hmv,
            ← MVAlgebra.mvOne_def]
        have hp_add := fp_derivable_iff_luk_derivable.mp (FP.isTheorem_p_add_of_neg_mul hdisj)
        have hp_mul := fp_derivable_iff_luk_derivable.mp (FP.isTheorem_neg_mul_p_of_neg_mul hdisj)
        rw [Set.empty_union] at hp_add hp_mul
        have hmul0 : MVAlgebra.mvMul (π (ta.map vs.get)) (π (tb.map vs.get)) =
            MVAlgebra.mvZero := by
          have h1 : LukasiewiczLogic.LindenbaumAlgebra.mk AxFP
              (MVTerm.neg (MVTerm.mul (P (ta.map vs.get)) (P (tb.map vs.get)))) =
              MVAlgebra.mvOne :=
            (LukasiewiczLogic.LindenbaumAlgebra.mk_eq_one_iff _).mpr hp_mul
          have h2 : MVAlgebra.mvNeg (MVAlgebra.mvMul
              (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (P (ta.map vs.get)))
              (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (P (tb.map vs.get)))) =
              MVAlgebra.mvOne := by
            simpa only [← LukasiewiczLogic.eval_canonVal AxFP, MVTerm.eval_neg,
              MVTerm.eval_mul] using h1
          have h3 := congrArg (Q.quotientMk ∘ MVAlgebra.mvNeg) h2
          simp only [Function.comp_apply, MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_one,
            Q.quotientMk_mvMul, Q.quotientMk_mvZero] at h3
          exact h3
        have hadd_eq : π ((MVTerm.add ta tb).map vs.get) =
            MVAlgebra.mvAdd (π (ta.map vs.get)) (π (tb.map vs.get)) := by
          have h1 : LukasiewiczLogic.LindenbaumAlgebra.mk AxFP
              (P ((MVTerm.add ta tb).map vs.get)) =
              MVAlgebra.mvAdd (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (P (ta.map vs.get)))
                (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (P (tb.map vs.get))) := by
            rw [MVTerm.map_add]
            simpa only [LukasiewiczLogic.LindenbaumAlgebra.mvAdd_mk,
              LukasiewiczLogic.LindenbaumAlgebra.mk_eq_iff,
              LukasiewiczLogic.provablyEquiv_iff_derivable_equiv] using hp_add
          exact congrArg Q.quotientMk h1
        have hmk_add : MVAlgebra.mvAdd (MVAlgebra.FreeMVAlgebra.mk ta)
            (MVAlgebra.FreeMVAlgebra.mk tb) = MVAlgebra.FreeMVAlgebra.mk (MVTerm.add ta tb) := rfl
        rw [hmk_add, hπ_rep_mk, hπ_rep_mk, hπ_rep_mk, hadd_eq, eHom.map_mvAdd]
        have hmul_icc : MVAlgebra.mvMul (eHom (π (ta.map vs.get))) (eHom (π (tb.map vs.get))) =
            MVAlgebra.mvZero := by
          rw [← eHom.map_mvMul, hmul0, eHom.map_mvZero]
        have hle_u : ((eHom (π (ta.map vs.get)) : Set.Icc (0 : G) u) : G) +
            ((eHom (π (tb.map vs.get)) : Set.Icc (0 : G) u) : G) ≤ u := by
          have hc := congrArg Subtype.val hmul_icc
          rw [coe_mvMul_icc, coe_mvZero_icc] at hc
          exact sub_nonpos.mp (sup_eq_right.mp hc)
        rw [coe_mvAdd_icc, inf_eq_left.mpr hle_u] }
  have hsG_free (φ : EventForm) (hφ : ∀ x ∈ eventVars φ, x ∈ vs) :
      sG (freeOfEvent vs φ) = eHom (π φ) := by
    change eHom (π (rep (freeOfEvent vs φ))) = eHom (π φ)
    congr 1; apply hπ_luk
    rw [LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one]; intro w
    rw [MVTerm.eval_equiv_eq_one_iff]
    have h1 := eventTerm_eval_eq_freeOfEvent hφ w
    have h2 : (rep (freeOfEvent vs φ)).eval w =
        MVAlgebra.FreeMVAlgebra.evalCube (freeOfEvent vs φ) (w ∘ vs.get) := by
      dsimp only [rep]; rw [MVTerm.eval_map, ← MVAlgebra.FreeMVAlgebra.evalCube_mk, hrep_spec]
    exact h2.trans h1.symm
  have hsG_modal (X : ModalForm) (hX : ∀ x ∈ modalVars X, x ∈ vs) :
      evalGroupState vs sG X =
        eHom (Q.quotientMk (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP X)) := by
    induction X with
    | var φ =>
      change sG (freeOfEvent vs φ) =
        eHom (Q.quotientMk (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (P φ)))
      exact hsG_free φ fun x hx ↦
        hX x (Finset.mem_biUnion.mpr
          ⟨φ, by rw [← P_def, modalEvents_p]; exact Finset.mem_singleton_self _, hx⟩)
    | zero =>
      change MVAlgebra.mvZero =
        eHom (Q.quotientMk (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP .zero))
      rw [← LukasiewiczLogic.LindenbaumAlgebra.mvZero_eq_mk, Q.quotientMk_mvZero, eHom.map_mvZero]
    | neg X ih =>
      change MVAlgebra.mvNeg (evalGroupState vs sG X) =
        eHom (Q.quotientMk (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP X.neg))
      rw [← LukasiewiczLogic.LindenbaumAlgebra.mvNeg_mk, Q.quotientMk_mvNeg, eHom.map_mvNeg]
      congr 1; exact ih fun x hx ↦ hX x (by
        rcases Finset.mem_biUnion.mp hx with ⟨φ, hφ, hxv⟩
        exact Finset.mem_biUnion.mpr ⟨φ, by simp [modalEvents_neg, hφ], hxv⟩)
    | add X Y ihX ihY =>
      change MVAlgebra.mvAdd (evalGroupState vs sG X) (evalGroupState vs sG Y) =
        eHom (Q.quotientMk (LukasiewiczLogic.LindenbaumAlgebra.mk AxFP (X.add Y)))
      rw [← LukasiewiczLogic.LindenbaumAlgebra.mvAdd_mk, Q.quotientMk_mvAdd, eHom.map_mvAdd]
      congr 1
      · exact ihX fun x hx ↦ hX x (by
          rcases Finset.mem_biUnion.mp hx with ⟨φ, hφ, hxv⟩
          exact Finset.mem_biUnion.mpr ⟨φ, by simp [modalEvents_add, hφ], hxv⟩)
      · exact ihY fun x hx ↦ hX x (by
          rcases Finset.mem_biUnion.mp hx with ⟨φ, hφ, hxv⟩
          exact Finset.mem_biUnion.mpr ⟨φ, by simp [modalEvents_add, hφ], hxv⟩)
  have heval_Φ : evalGroupState vs sG Φ = MVAlgebra.mvOne := by
    rw [hsG_modal Φ fun x hx ↦ mem_sortedVars.mpr (Finset.mem_union_left _ hx)]
    have hq1 : Q.quotientMk xΦ = MVAlgebra.mvOne :=
      Q.quotientMk_eq_one_iff.mpr (hFQ (MVAlgebra.Filter.mem_principal_self xΦ))
    rw [show LukasiewiczLogic.LindenbaumAlgebra.mk AxFP Φ = xΦ from rfl, hq1, eHom.map_mvOne]
  have heval_Ψ : evalGroupState vs sG Ψ ≠ MVAlgebra.mvOne := by
    rw [hsG_modal Ψ fun x hx ↦ mem_sortedVars.mpr (Finset.mem_union_right _ hx)]
    intro h1
    have hq1 : Q.quotientMk xΨ = MVAlgebra.mvOne :=
      eHom.injective (h1.trans eHom.map_mvOne.symm)
    exact hxΨ_nQ (Q.quotientMk_eq_one_iff.mp hq1)
  let evs := (modalEvents Φ ∪ modalEvents Ψ).toList
  let fTuple : Fin evs.length → MVAlgebra.FreeMVAlgebra (Fin vs.length) := fun j ↦
    freeOfEvent vs (evs.get j)
  let subs : Finset (Set.Icc (0 : G) u) :=
    (modalSubterms Φ ∪ modalSubterms Ψ).image (fun Χ ↦ Χ.eval fun φ ↦ sG (freeOfEvent vs φ))
  obtain ⟨Xset, lam, s, hXsub, _, hpart, hseq⟩ :=
    lemmaKey1_of_groupState hu_pos sG fTuple subs
  have hmatch (φ : EventForm) (hφ : φ ∈ modalEvents Φ ∪ modalEvents Ψ) :
      s (freeOfEvent vs φ) = lam (sG (freeOfEvent vs φ)) := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hφ)
    rw [← hj]; exact hseq j
  have hΦ_lam : evalMVState vs s Φ = lam (evalGroupState vs sG Φ) :=
    eval_modal_eq_lam_of_isPartialMVEmbedding hpart _ _ Φ
      (fun φ hφ ↦ hmatch φ (Finset.mem_union_left _ hφ))
      (fun Χ hΧ ↦ hXsub (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hΧ)))
  have hΨ_lam : evalMVState vs s Ψ = lam (evalGroupState vs sG Ψ) :=
    eval_modal_eq_lam_of_isPartialMVEmbedding hpart _ _ Ψ
      (fun φ hφ ↦ hmatch φ (Finset.mem_union_right _ hφ))
      (fun Χ hΧ ↦ hXsub (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hΧ)))
  have hΦ_mem : MVAlgebra.mvOne ∈ (Xset : Set (Set.Icc (0 : G) u)) := by
    have hm :=
      hXsub (Finset.mem_image_of_mem _ (Finset.mem_union_left _ (mem_modalSubterms_self Φ)))
    change evalGroupState vs sG Φ ∈ (Xset : Set (Set.Icc (0 : G) u)) at hm
    rwa [heval_Φ] at hm
  have hsΦ : evalMVState vs s Φ = MVAlgebra.mvOne := by
    rw [hΦ_lam, heval_Φ]; exact hpart.2.2.1 hΦ_mem
  have hsΨ : evalMVState vs s Ψ ≠ MVAlgebra.mvOne := by
    rw [hΨ_lam]
    intro heq
    have hΨ_mem : evalGroupState vs sG Ψ ∈ (Xset : Set (Set.Icc (0 : G) u)) :=
      hXsub (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (mem_modalSubterms_self Ψ)))
    exact heval_Ψ (hpart.1 hΨ_mem hΦ_mem (heq.trans (hpart.2.2.1 hΦ_mem).symm))
  exact hsΨ (hsem s hsΦ)

/-- Standard `[0, 1]`-state completeness of `FP(Ł, Ł)` over any variable list `ws` containing
`Var(Φ, Ψ)`. -/
theorem thmCompl2_of_subset (Φ Ψ : ModalForm) {ws : List ℕ}
    (hws : ∀ x ∈ modalVars Φ ∪ modalVars Ψ, x ∈ ws) :
    FP.Derivable {Φ} Ψ ↔
      ∀ s : MVState (MVAlgebra.FreeMVAlgebra (Fin ws.length)),
        evalMVState ws s Φ = MVAlgebra.mvOne → evalMVState ws s Ψ = MVAlgebra.mvOne :=
  (thmCompl2 Φ Ψ).trans (forall_evalGroupState_pair_iff_subset Φ Ψ hws)

/-- Standard `[0, 1]`-state completeness for `FP(Ł, Ł)` theoremhood `⊢_FP Ψ`: `FP.Provable Ψ`
holds if and only if every standard `[0, 1]`-state on `Free(|Var(Ψ)|)` satisfies `s ⊨ Ψ`. -/
theorem thmCompl2_theorem (Ψ : ModalForm) :
    let vs := sortedVars (modalVars Ψ)
    FP.Provable Ψ ↔
      ∀ s : MVState (MVAlgebra.FreeMVAlgebra (Fin vs.length)),
        evalMVState vs s Ψ = MVAlgebra.mvOne := by
  intro vs
  have hm1 : modalVars (.one : ModalForm) = ∅ := by
    change (modalEvents (.one : ModalForm)).biUnion eventVars = ∅
    rw [MVTerm.one_def, modalEvents_neg, modalEvents_zero, Finset.biUnion_empty]
  have hws : ∀ x ∈ modalVars (.one : ModalForm) ∪ modalVars Ψ, x ∈ vs := by
    intro x hx
    rw [hm1, Finset.empty_union] at hx
    exact mem_sortedVars.mpr hx
  have h1 := thmCompl2_of_subset .one Ψ hws
  have hder : FP.Derivable {(.one : ModalForm)} Ψ ↔ FP.Provable Ψ := by
    rw [FP.provable_def]
    exact ⟨fun h ↦ h.cut fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸
        FP.Provable.ofLuk LukasiewiczLogic.derivable_one,
      fun h ↦ h.mono (Set.empty_subset _)⟩
  rw [← hder, h1]
  have hev1 (s : MVState (MVAlgebra.FreeMVAlgebra (Fin vs.length))) :
      evalMVState vs s .one = MVAlgebra.mvOne := MVTerm.eval_one _
  simp_rw [hev1, true_implies]

/-- Canonical MV-algebra embedding `[0, 1] → [0, 1]*` via `Hyperreal.coe`. -/
noncomputable def realUnitToHyperUnit : MVHom unitInterval HyperUnitInterval where
  toFun x := ⟨(x.1 : ℝ*), Hyperreal.coe_nonneg.mpr x.2.1, Hyperreal.coe_le_coe.mpr x.2.2⟩
  map_mvZero' := Subtype.ext Hyperreal.coe_zero
  map_mvNeg' x := Subtype.ext (by
    let hx : HyperUnitInterval :=
      ⟨(x.1 : ℝ*), Hyperreal.coe_nonneg.mpr x.2.1, Hyperreal.coe_le_coe.mpr x.2.2⟩
    calc ((((MVAlgebra.mvNeg x : unitInterval) : ℝ) : ℝ*))
        = ((1 - (x : ℝ) : ℝ) : ℝ*) := by rw [coe_mvNeg_icc]
      _ = 1 - (x.1 : ℝ*) := by rw [Hyperreal.coe_sub, Hyperreal.coe_one]
      _ = ((MVAlgebra.mvNeg hx : HyperUnitInterval) : ℝ*) := (coe_mvNeg_icc hx).symm)
  map_mvAdd' x y := Subtype.ext (by
    let hx : HyperUnitInterval :=
      ⟨(x.1 : ℝ*), Hyperreal.coe_nonneg.mpr x.2.1, Hyperreal.coe_le_coe.mpr x.2.2⟩
    let hy : HyperUnitInterval :=
      ⟨(y.1 : ℝ*), Hyperreal.coe_nonneg.mpr y.2.1, Hyperreal.coe_le_coe.mpr y.2.2⟩
    calc ((((MVAlgebra.mvAdd x y : unitInterval) : ℝ) : ℝ*))
        = (((((x : ℝ) + (y : ℝ)) ⊓ 1 : ℝ) : ℝ*)) := by rw [coe_mvAdd_icc]
      _ = ((x.1 : ℝ*) + (y.1 : ℝ*)) ⊓ 1 := by
            rw [Hyperreal.coe_min, Hyperreal.coe_add, Hyperreal.coe_one]
      _ = ((MVAlgebra.mvAdd hx hy : HyperUnitInterval) : ℝ*) := (coe_mvAdd_icc hx hy).symm)

/-- Lift a standard `[0, 1]`-state on `A` to a hyperstate `[0, 1]*` on `A`. -/
noncomputable def MVState.toHyperState {A : Type*} [MVAlgebra A] (s : MVState A) :
    HyperState A where
  toFun a := realUnitToHyperUnit (s a)
  map_mvOne' := by rw [s.map_mvOne, realUnitToHyperUnit.map_mvOne]
  map_add_of_mul_eq_zero' {a b} hab := by
    have hs := s.map_add_of_mul_eq_zero hab
    change (((s (MVAlgebra.mvAdd a b) : unitInterval) : ℝ) : ℝ*) =
      (((s a : unitInterval) : ℝ) : ℝ*) + (((s b : unitInterval) : ℝ) : ℝ*)
    rw [hs, Hyperreal.coe_add]

/-- Soundness and completeness of `FP(Ł, Ł)` with respect to `[0, 1]*`-valued hyperstates of
`Free(|Var(Φ, Ψ)|)`. -/
theorem propHyper (Φ Ψ : ModalForm) :
    let vs := sortedVars (modalVars Φ ∪ modalVars Ψ)
    FP.Derivable {Φ} Ψ ↔
      ∀ sStar : HyperState (MVAlgebra.FreeMVAlgebra (Fin vs.length)),
        evalHyperState vs sStar Φ = MVAlgebra.mvOne →
          evalHyperState vs sStar Ψ = MVAlgebra.mvOne := by
  intro vs
  refine ⟨fun h sStar hs ↦ h.evalGroupState_eq_one_of_forall_eq_one vs sStar fun _ hm ↦
    (Set.mem_singleton_iff.mp hm) ▸ hs, fun hsem ↦ (thmCompl2 Φ Ψ).mpr fun s hsΦ ↦ ?_⟩
  have hcomp (X : ModalForm) :
      X.eval (fun φ ↦ realUnitToHyperUnit (s (freeOfEvent vs φ))) =
        realUnitToHyperUnit (X.eval fun φ ↦ s (freeOfEvent vs φ)) := by
    change X.eval (realUnitToHyperUnit ∘ fun φ ↦ s (freeOfEvent vs φ)) = _
    rw [MVHom.map_eval]
  have hs_hyp : evalHyperState vs (MVState.toHyperState s) Φ = MVAlgebra.mvOne := by
    change Φ.eval (fun φ ↦ realUnitToHyperUnit (s (freeOfEvent vs φ))) = MVAlgebra.mvOne
    rw [hcomp]
    change realUnitToHyperUnit (evalMVState vs s Φ) = MVAlgebra.mvOne
    rw [hsΦ, realUnitToHyperUnit.map_mvOne]
  have hsΨ_hyp := hsem (MVState.toHyperState s) hs_hyp
  change Ψ.eval (fun φ ↦ realUnitToHyperUnit (s (freeOfEvent vs φ))) = MVAlgebra.mvOne at hsΨ_hyp
  rw [hcomp] at hsΨ_hyp
  have hinj : Function.Injective realUnitToHyperUnit := fun x y hxy ↦
    Subtype.ext (Hyperreal.coe_eq_coe.mp (congrArg Subtype.val hxy))
  exact hinj (hsΨ_hyp.trans realUnitToHyperUnit.map_mvOne.symm)

/-- Pad a modal formula `Φ` with tautologies `P(γ) → P(γ)` for all `γ ∈ es` so it mentions all
atomic modal formulas `P(γ)`. -/
def padModalEvents (Φ : ModalForm) (es : List EventForm) : ModalForm :=
  MVTerm.inf Φ (MVTerm.conjList (es.map fun γ ↦ MVTerm.imp (P γ) (P γ)))

private lemma modalEvents_sup (Φ Ψ : ModalForm) :
    modalEvents (MVTerm.sup Φ Ψ) = modalEvents Φ ∪ modalEvents Ψ := by
  have hsup : MVTerm.sup Φ Ψ = .add (.neg (.add (.neg Φ) Ψ)) Ψ := rfl
  rw [hsup, modalEvents_add, modalEvents_neg, modalEvents_add, modalEvents_neg,
    Finset.union_assoc, Finset.union_self]

private lemma modalEvents_inf (Φ Ψ : ModalForm) :
    modalEvents (MVTerm.inf Φ Ψ) = modalEvents Φ ∪ modalEvents Ψ := by
  have hinf : MVTerm.inf Φ Ψ = .neg (MVTerm.sup (.neg Φ) (.neg Ψ)) := rfl
  rw [hinf, modalEvents_neg, modalEvents_sup, modalEvents_neg, modalEvents_neg]

private lemma modalEvents_one : modalEvents (MVTerm.one : ModalForm) = ∅ := by
  rw [MVTerm.one_def, modalEvents_neg, modalEvents_zero]

private lemma modalEvents_conjList_imp_self (es : List EventForm) :
    modalEvents (MVTerm.conjList (es.map fun γ ↦ MVTerm.imp (P γ) (P γ))) = es.toFinset := by
  induction es with
  | nil => simp [MVTerm.conjList_nil, modalEvents_one]
  | cons γ es ih =>
    rw [List.map_cons, MVTerm.conjList_cons, modalEvents_inf, ih, List.toFinset_cons]
    have himp : modalEvents (MVTerm.imp (P γ) (P γ)) = {γ} := by
      rw [MVTerm.imp_def, modalEvents_add, modalEvents_neg, modalEvents_p]
      exact Finset.union_self {γ}
    rw [himp, Finset.insert_eq]

/-- Atomic events occurring in `padModalEvents Φ es` are `modalEvents Φ ∪ es.toFinset`. -/
@[simp] theorem modalEvents_padModalEvents (Φ : ModalForm) (es : List EventForm) :
    modalEvents (padModalEvents Φ es) = modalEvents Φ ∪ es.toFinset := by
  rw [padModalEvents, modalEvents_inf, modalEvents_conjList_imp_self]

/-- Any two modal formulas `Φ, Ψ` can be equivalently rewritten in `FP(Ł, Ł)` as `Φ', Ψ'` sharing
the exact set `modalEvents Φ ∪ modalEvents Ψ` of atomic modal subformulas `P(γ)`. -/
theorem propNumVariables (Φ Ψ : ModalForm) :
    ∃ Φ' Ψ' : ModalForm,
      modalEvents Φ' = modalEvents Φ ∪ modalEvents Ψ ∧
      modalEvents Ψ' = modalEvents Φ ∪ modalEvents Ψ ∧
      FP.Provable (MVTerm.equiv Φ Φ') ∧
      FP.Provable (MVTerm.equiv Ψ Ψ') := by
  refine ⟨padModalEvents Φ (modalEventsList Ψ), padModalEvents Ψ (modalEventsList Φ),
    ?_, ?_, ?_, ?_⟩
  · have hml : (modalEventsList Ψ).toFinset = modalEvents Ψ := List.toFinset_dedup
    rw [modalEvents_padModalEvents, hml]
  · have hml : (modalEventsList Φ).toFinset = modalEvents Φ := List.toFinset_dedup
    rw [modalEvents_padModalEvents, hml, Finset.union_comm]
  · refine FP.Provable.ofLuk ((LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one _).mpr fun v ↦ ?_)
    rw [MVTerm.eval_equiv_eq_one_iff, padModalEvents, MVTerm.eval_inf]
    have h1 : (MVTerm.conjList ((modalEventsList Ψ).map fun γ ↦ MVTerm.imp (P γ) (P γ))).eval v =
        MVAlgebra.mvOne := by
      rw [MVTerm.eval_conjList]; intro Χ hΧ
      obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hΧ
      rw [MVTerm.eval_imp, MVAlgebra.mvImp_self]
    rw [h1, MVAlgebra.mvInf_eq_mvMul_mvImp, MVAlgebra.mvImp_one, MVAlgebra.mvMul_one]
  · refine FP.Provable.ofLuk ((LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one _).mpr fun v ↦ ?_)
    rw [MVTerm.eval_equiv_eq_one_iff, padModalEvents, MVTerm.eval_inf]
    have h1 : (MVTerm.conjList ((modalEventsList Φ).map fun γ ↦ MVTerm.imp (P γ) (P γ))).eval v =
        MVAlgebra.mvOne := by
      rw [MVTerm.eval_conjList]; intro Χ hΧ
      obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hΧ
      rw [MVTerm.eval_imp, MVAlgebra.mvImp_self]
    rw [h1, MVAlgebra.mvInf_eq_mvMul_mvImp, MVAlgebra.mvImp_one, MVAlgebra.mvMul_one]

end ChainAndCompleteness

end Papers.arxiv_2303_06963
