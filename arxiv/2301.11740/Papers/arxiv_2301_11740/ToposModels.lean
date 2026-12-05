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

public import PaperLib.CategoryTheory.Logic.ImplicativeCompleteness
public import PaperLib.CategoryTheory.Logic.TriposExponential
public import PaperLib.SetTheory.CumulativeHierarchy.InaccessibleAxiom
public import Papers.arxiv_2301_11740.InternalTransport
public import Papers.arxiv_2301_11740.TriposTupleBridge

/-!
# Models of $\mathbf{IZF}$ and $\mathbf{ZF}$ in Tripos-to-Topos Toposes (Section 5)

This module constructs Maschio's internal set-theoretic model $(\mathbf{W}, [=_{\mathbf{W}}])$
inside the elementary topos $\mathrm{TriposSet}(\mathcal{P}_{\mathbb{A}})$ and formalizes
Section 5 of Samuele Maschio, *Implicative models of intuitionistic set theory*
(`arXiv:2301.11740v1`, lines 437–446) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11740».wTriposObj`, `Papers.«arxiv-2301.11740».wMemPred`,
  `Papers.«arxiv-2301.11740».wMemObj`, `Papers.«arxiv-2301.11740».wMemHom`,
  `Papers.«arxiv-2301.11740».wInternalSetModel`: Maschio's internal $\mathcal{L}_\in$-model
  $(\mathbf{W}, [=_{\mathbf{W}}])$ with membership monomorphism in
  `TriposSet (SetTripos.implicativeTripos A)`.
- `Papers.«arxiv-2301.11740».subobjectToStrictPred_intSubobjectInterp`,
  `Papers.«arxiv-2301.11740».wInternalSetModel_satisfiesInt_iff`,
  `Papers.«arxiv-2301.11740».wInternalSetModel_satisfies_iff`: exact equivalence between internal
  categorical subobject semantics in `TriposSet (SetTripos.implicativeTripos A)` and
  implicative validity `SentenceValidInW`.
- `Papers.«arxiv-2301.11740».theorem_5_1_izf`, `Papers.«arxiv-2301.11740».theorem_5_1_zf`,
  `Papers.«arxiv-2301.11740».theorem_5_1_zf_dne`,
  `Papers.«arxiv-2301.11740».theorem_5_1_zf_lem`,
  `Papers.«arxiv-2301.11740».theorem_5_1_intIL_sound`: **Theorem 5.1** (models of $\mathbf{IZF}$
  in any implicative tripos topos with $|\mathbb{A}| < \kappa$, and models of classical
  $\mathbf{ZF}$ when $\mathbb{A}$ is classical).
- `Papers.«arxiv-2301.11740».corollary_5_2`,
  `Papers.«arxiv-2301.11740».corollary_5_2_boolean`: **Corollary 5.2** (assuming Tarski's
  inaccessible cardinal axiom `∀ κ', ∃ κ, κ' < κ ∧ κ.IsInaccessible`, every set-based tripos
  topos hosts an internal model of $\mathbf{IZF}$, and of $\mathbf{ZF}$ when Boolean).
- `Papers.«arxiv-2301.11740».exists_internalSetModel_bool_universe`,
  `Papers.«arxiv-2301.11740».exists_internalSetModel_heyting_nonclassical_universe`,
  `Papers.«arxiv-2301.11740».exists_internalSetModel_engeler_universe`: unconditional non-vacuous
  realizations in `Type 1` at `κ := Cardinal.univ.{0, 1}` (Boolean, non-classical Heyting, and
  non-commutative Engeler combinatory toposes).

## Source correspondence

Corresponds to `IMPLICATIVESETMODELversionesemplificata.tex`
(`arXiv:2301.11740v1`, Section 5, lines 437–446):

- **Theorem 5.1** (lines 438–443): `wTriposObj`, `wMemPred`, `wMemObj`, `wMemHom`,
  `wInternalSetModel`, `theorem_5_1_izf`, `theorem_5_1_zf`, `theorem_5_1_zf_dne`,
  `theorem_5_1_zf_lem`.
- **Corollary 5.2** (lines 444–446): `corollary_5_2`, `corollary_5_2_boolean`.
-/

public section

universe w u

namespace Papers.arxiv_2301_11740

open CategoryTheory CategoryTheory.Limits
open scoped Cardinal

attribute [local instance] InternalSetModel.mono_memHom
/-! ### 1. Implicative-Tripos Fiber and Subobject Pullback Helpers -/

section Helpers

private lemma implicativeTripos_mk_bot {A : ImplicativeAlgebra.{u}} (X : Type u) :
    _root_.Quotient.mk (A.equivSetoid X) (fun _ : X ↦ (⊥ : A.carrier)) =
      (⊥ : (SetTripos.implicativeTripos A).fiber X) := by
  refine le_antisymm ?_ bot_le
  change A.entails (fun _ : X ↦ (⊥ : A.carrier)) (fun _ : X ↦ ⨅ c : A.carrier, A.imp ⊤ c)
  exact A.entails_of_le (fun _ ↦ bot_le)

private lemma implicativeTripos_ex_init {A : ImplicativeAlgebra.{u}} {W : Type u} (n : ℕ)
    (ψ : (Fin (n + 1) → W) → A.carrier) :
    (SetTripos.implicativeTripos A).ex
        (Fin.init : (Fin (n + 1) → W) → Fin n → W)
        (_root_.Quotient.mk (A.equivSetoid (Fin (n + 1) → W)) ψ) =
      _root_.Quotient.mk (A.equivSetoid (Fin n → W))
        (fun α ↦ A.iExists (fun b : W ↦ ψ (Fin.snoc α b))) := by
  let PA := SetTripos.implicativeTripos A
  let q₁ : PA.fiber (Fin (n + 1) → W) := _root_.Quotient.mk (A.equivSetoid _) ψ
  let q₂ : PA.fiber (Fin n → W) :=
    _root_.Quotient.mk (A.equivSetoid _) (fun α ↦ A.iExists (fun b : W ↦ ψ (Fin.snoc α b)))
  change PA.ex Fin.init q₁ = q₂
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  refine le_antisymm ?_ ?_
  · rw [PA.ex_le_iff]
    change A.entails ψ (fun γ ↦ A.iExists (fun b : W ↦ ψ (Fin.snoc (Fin.init γ) b)))
    rw [A.entails_def]
    let t : LTerm A.carrier := .lam (.lam (.app (.var 0) (.var 1)))
    have ht : t.IsPure := by simp [t]
    refine A.separator_upper (ht.eval_mem_separator fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun γ ↦ ImplicativeAlgebra.lam_rule fun x hx ↦ ?_)
    have hx' : (LTerm.var 0 : LTerm A.carrier).eval A (fun r ↦ Nat.casesOn r x env) ≤
        ψ (Fin.snoc (Fin.init γ) (γ (Fin.last n))) := by
      rw [Fin.snoc_init_self]; exact hx
    exact ImplicativeAlgebra.existsIntro_rule (t := .var 0) (env := fun r ↦ Nat.casesOn r x env)
      (f := fun b : W ↦ ψ (Fin.snoc (Fin.init γ) b)) (γ (Fin.last n)) hx'
  · change A.entails (fun α ↦ A.iExists (fun b : W ↦ ψ (Fin.snoc α b)))
      (fun α ↦ A.iExists (fun p : {γ : Fin (n + 1) → W // Fin.init γ = α} ↦ ψ p.1))
    rw [A.entails_def]
    let t : LTerm A.carrier := .lam (.app (.var 0) (.lam (.lam (.app (.var 0) (.var 1)))))
    have ht : t.IsPure := by simp [t]
    refine A.separator_upper (ht.eval_mem_separator fun _ ↦ A.iComb_mem_separator)
      (le_iInf fun α ↦ ImplicativeAlgebra.lam_rule fun e he ↦ ?_)
    have he' : (LTerm.var 0 : LTerm A.carrier).eval A (fun r ↦ Nat.casesOn r e env) ≤
        A.iExists (fun b : W ↦ ψ (Fin.snoc α b)) := he
    refine ImplicativeAlgebra.existsElim_rule he' fun b y hy ↦ ?_
    have hy' : (LTerm.var 0 : LTerm A.carrier).eval A
        (fun r ↦ Nat.casesOn r y (fun k ↦ Nat.casesOn k e env)) ≤ ψ (Fin.snoc α b) := hy
    exact ImplicativeAlgebra.existsIntro_rule (t := .var 0)
      (f := fun p : {γ : Fin (n + 1) → W // Fin.init γ = α} ↦ ψ p.1)
      ⟨Fin.snoc α b, @Fin.init_snoc n (fun _ ↦ W) b α⟩ hy'

private lemma implicativeTripos_fa_init {A : ImplicativeAlgebra.{u}} {W : Type u} (n : ℕ)
    (ψ : (Fin (n + 1) → W) → A.carrier) :
    (SetTripos.implicativeTripos A).fa
        (Fin.init : (Fin (n + 1) → W) → Fin n → W)
        (_root_.Quotient.mk (A.equivSetoid (Fin (n + 1) → W)) ψ) =
      _root_.Quotient.mk (A.equivSetoid (Fin n → W))
        (fun α ↦ A.iForall (fun b : W ↦ ψ (Fin.snoc α b))) := by
  let PA := SetTripos.implicativeTripos A
  let q₁ : PA.fiber (Fin (n + 1) → W) := _root_.Quotient.mk (A.equivSetoid _) ψ
  let q₂ : PA.fiber (Fin n → W) :=
    _root_.Quotient.mk (A.equivSetoid _) (fun α ↦ A.iForall (fun b : W ↦ ψ (Fin.snoc α b)))
  change PA.fa Fin.init q₁ = q₂
  refine le_antisymm ?_ ?_
  · change A.entails
      (fun α ↦ A.iForall (fun p : {γ : Fin (n + 1) → W // Fin.init γ = α} ↦ ψ p.1))
      (fun α ↦ A.iForall (fun b : W ↦ ψ (Fin.snoc α b)))
    refine A.entails_of_le fun α ↦ le_iInf fun b ↦ ?_
    exact iInf_le (fun p : {γ : Fin (n + 1) → W // Fin.init γ = α} ↦ ψ p.1)
      ⟨Fin.snoc α b, @Fin.init_snoc n (fun _ ↦ W) b α⟩
  · rw [PA.le_fa_iff]
    change A.entails (fun γ ↦ A.iForall (fun b : W ↦ ψ (Fin.snoc (Fin.init γ) b))) ψ
    refine A.entails_of_le fun γ ↦ ?_
    refine (iInf_le (fun b : W ↦ ψ (Fin.snoc (Fin.init γ) b)) (γ (Fin.last n))).trans ?_
    rw [Fin.snoc_init_self]

private noncomputable def pullbackOrderIso {C : Type*} [Category C] [HasFiniteLimits C]
    {X Y : C} (e : X ≅ Y) : Subobject X ≃o Subobject Y where
  toFun := (Subobject.pullback e.inv).obj
  invFun := (Subobject.pullback e.hom).obj
  left_inv S := by
    change (Subobject.pullback e.hom).obj ((Subobject.pullback e.inv).obj S) = S
    rw [← Subobject.pullback_comp, Iso.hom_inv_id, Subobject.pullback_id]
  right_inv T := by
    change (Subobject.pullback e.inv).obj ((Subobject.pullback e.hom).obj T) = T
    rw [← Subobject.pullback_comp, Iso.inv_hom_id, Subobject.pullback_id]
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ (Subobject.pullback e.inv).monotone h⟩
    have h' := (Subobject.pullback e.hom).monotone h
    change (Subobject.pullback e.hom).obj ((Subobject.pullback e.inv).obj S₁) ≤
        (Subobject.pullback e.hom).obj ((Subobject.pullback e.inv).obj S₂) at h'
    simp only [← Subobject.pullback_comp, Iso.hom_inv_id, Subobject.pullback_id] at h'
    exact h'

private lemma pullback_iso_inf {C : Type*} [Category C] [HasFiniteLimits C]
    {X Y : C} (e : X ≅ Y) (S T : Subobject X) :
    (Subobject.pullback e.inv).obj (S ⊓ T) =
      (Subobject.pullback e.inv).obj S ⊓ (Subobject.pullback e.inv).obj T :=
  (pullbackOrderIso e).map_inf S T

private lemma pullback_iso_sup {C : Type*} [Category C] [IsElementaryTopos C]
    {X Y : C} (e : X ≅ Y) (S T : Subobject X) :
    (Subobject.pullback e.inv).obj (S ⊔ T) =
      (Subobject.pullback e.inv).obj S ⊔ (Subobject.pullback e.inv).obj T :=
  (pullbackOrderIso e).map_sup S T

private lemma pullback_iso_imp {C : Type*} [Category C] [IsElementaryTopos C]
    {X Y : C} (e : X ≅ Y) (S T : Subobject X) :
    (Subobject.pullback e.inv).obj (Subobject.imp S T) =
      Subobject.imp ((Subobject.pullback e.inv).obj S) ((Subobject.pullback e.inv).obj T) := by
  let F := pullbackOrderIso e
  change F (Subobject.imp S T) = Subobject.imp (F S) (F T)
  refine eq_of_forall_le_iff fun R ↦ ?_
  rw [Subobject.le_imp_iff, ← F.symm_apply_le, Subobject.le_imp_iff, ← F.le_iff_le,
    F.map_inf, F.apply_symm_apply]

end Helpers

/-! ### 2. Maschio's Internal Set Model `(W, [=W])` in `TriposSet (implicativeTripos A)` -/

section WInternalModel

/-- Object `wTriposObj A κ := (W, [=W])` in `TriposSet (SetTripos.implicativeTripos A)`,
representing the $\mathbb{A}$-valued cumulative hierarchy `WSet A κ` via its `u`-small shrink
`Shrink.{u} (WSet A κ)`. -/
@[expose, reducible]
noncomputable def wTriposObj (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    TriposSet (SetTripos.implicativeTripos A) where
  carrier := Shrink.{u} (WSet A κ)
  rel :=
    let dec := (equivShrink.{u} (WSet A κ)).symm
    _root_.Quotient.mk (A.equivSetoid _) (fun p ↦ eqVal (dec p.1) (dec p.2))
  symm := by
    let dec := (equivShrink.{u} (WSet A κ)).symm
    change A.entails (fun p : Shrink.{u} (WSet A κ) × Shrink.{u} (WSet A κ) ↦
        eqVal (dec p.2) (dec p.1))
      (fun p ↦ eqVal (dec p.1) (dec p.2))
    rw [A.entails_def]
    refine A.separator_upper (sigmaComb_mem_separator A) (le_iInf fun p ↦ ?_)
    exact (sigmaComb_le_eqVal_symm A κ).trans ((iInf_le _ (dec p.2)).trans (iInf_le _ (dec p.1)))
  trans := by
    let PA := SetTripos.implicativeTripos A
    let dec := (equivShrink.{u} (WSet A κ)).symm
    let W := Shrink.{u} (WSet A κ)
    rw [inf_comm]
    change A.entails (fun t : W × W × W ↦ A.prod (eqVal (dec t.2.1) (dec t.2.2))
        (eqVal (dec t.1) (dec t.2.1)))
      (fun t ↦ eqVal (dec t.1) (dec t.2.2))
    rw [A.entails_def]
    refine A.separator_upper (s3Comb_mem_separator A) (le_iInf fun t ↦ ?_)
    exact (s3Comb_le A κ).trans
      ((iInf_le _ (dec t.2.1)).trans ((iInf_le _ (dec t.2.2)).trans (iInf_le _ (dec t.1))))

theorem wTriposObj_carrier (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    (wTriposObj A κ).carrier = Shrink.{u} (WSet A κ) := rfl

theorem wTriposObj_rel (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    (wTriposObj A κ).rel =
      _root_.Quotient.mk (A.equivSetoid _)
        (fun p : Shrink.{u} (WSet A κ) × Shrink.{u} (WSet A κ) ↦
          eqVal ((equivShrink.{u} (WSet A κ)).symm p.1)
            ((equivShrink.{u} (WSet A κ)).symm p.2)) := rfl

/-- Strictness of `wTriposObj A κ`: its diagonal existence predicate `(wTriposObj A κ).eqDiag`
equals `⊤` by reflexivity `rhoComb_le_eqVal`. -/
theorem wTriposObj_eqDiag (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    (wTriposObj A κ).eqDiag = ⊤ := by
  rw [← top_le_iff, TriposSet.eqDiag_def]
  let dec := (equivShrink.{u} (WSet A κ)).symm
  change A.entails (fun _ : Shrink.{u} (WSet A κ) ↦ (⊤ : A.carrier))
    (fun x ↦ eqVal (dec x) (dec x))
  rw [A.entails_def]
  refine A.separator_upper (ImplicativeAlgebra.app_mem_separator A.kComb_mem_separator
      (rhoComb_mem_separator A)) (le_iInf fun x ↦ ?_)
  exact (ImplicativeAlgebra.app_le_iff _ _ _).mp
    ((ImplicativeAlgebra.kComb_app_app_le _ _).trans
      ((rhoComb_le_eqVal A κ).trans (iInf_le _ (dec x))))

/-- Tuple diagonal existence predicate `(tupleObj (wTriposObj A κ) n).eqDiag` equals `⊤`. -/
theorem tupleObj_wTriposObj_eqDiag (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) (n : ℕ) :
    (tupleObj (wTriposObj A κ) n).eqDiag = ⊤ := by
  rw [tupleObj_eqDiag, wTriposObj_eqDiag]
  have htop : (fun i : Fin n ↦
      (SetTripos.implicativeTripos A).subst (fun α : Fin n → (wTriposObj A κ).carrier ↦ α i)
        (⊤ : (SetTripos.implicativeTripos A).fiber (wTriposObj A κ).carrier)) =
      fun _ ↦ ⊤ := by
    funext _; exact (SetTripos.implicativeTripos A).subst_top _
  rw [htop, Finset.inf_top]

/-- Internal membership predicate `(x, y) ↦ x ∈_W y` on `(wTriposObj A κ).carrier ×
(wTriposObj A κ).carrier`. -/
@[expose]
noncomputable def wMemPred (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    (SetTripos.implicativeTripos A).fiber
      ((wTriposObj A κ).carrier × (wTriposObj A κ).carrier) :=
  let dec := (equivShrink.{u} (WSet A κ)).symm
  _root_.Quotient.mk (A.equivSetoid _) (fun p ↦ memVal (dec p.1) (dec p.2))

theorem wMemPred_def (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    wMemPred A κ =
      _root_.Quotient.mk (A.equivSetoid _)
        (fun p : (wTriposObj A κ).carrier × (wTriposObj A κ).carrier ↦
          memVal ((equivShrink.{u} (WSet A κ)).symm p.1)
            ((equivShrink.{u} (WSet A κ)).symm p.2)) := rfl

/-- Extensionality of `wMemPred A κ` with respect to `(TriposSet.prodObj (wTriposObj A κ)
(wTriposObj A κ)).rel` via Lemma 4.1(4)–(5) (`s2Comb` and `s1Comb`). -/
theorem wMemPred_ext (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) {Γ : Type u}
    (p₁ p₂ : Γ → (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ)).carrier) :
    (SetTripos.implicativeTripos A).subst p₁ (wMemPred A κ) ⊓
        (SetTripos.implicativeTripos A).subst (fun γ ↦ (p₁ γ, p₂ γ))
          (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ)).rel ≤
      (SetTripos.implicativeTripos A).subst p₂ (wMemPred A κ) := by
  let PA := SetTripos.implicativeTripos A
  let dec := (equivShrink.{u} (WSet A κ)).symm
  rw [TriposSet.prodObj_rel, PA.subst_inf, ← PA.subst_comp, ← PA.subst_comp]
  let M₁ : PA.fiber Γ := PA.subst p₁ (wMemPred A κ)
  let M₂ : PA.fiber Γ := _root_.Quotient.mk (A.equivSetoid Γ)
    (fun γ ↦ memVal (dec (p₂ γ).1) (dec (p₁ γ).2))
  let M₃ : PA.fiber Γ := PA.subst p₂ (wMemPred A κ)
  let E₁ : PA.fiber Γ := PA.subst (fun γ ↦ ((p₁ γ).1, (p₂ γ).1)) (wTriposObj A κ).rel
  let E₂ : PA.fiber Γ := PA.subst (fun γ ↦ ((p₁ γ).2, (p₂ γ).2)) (wTriposObj A κ).rel
  have hs2 : E₁ ⊓ M₁ ≤ M₂ := by
    change A.entails (fun γ ↦ A.prod (eqVal (dec (p₁ γ).1) (dec (p₂ γ).1))
        (memVal (dec (p₁ γ).1) (dec (p₁ γ).2)))
      (fun γ ↦ memVal (dec (p₂ γ).1) (dec (p₁ γ).2))
    rw [A.entails_def]
    refine A.separator_upper (s2Comb_mem_separator A) (le_iInf fun γ ↦ ?_)
    exact (s2Comb_le A κ).trans
      ((iInf_le _ (dec (p₁ γ).1)).trans
        ((iInf_le _ (dec (p₂ γ).1)).trans (iInf_le _ (dec (p₁ γ).2))))
  have hs1 : E₂ ⊓ M₂ ≤ M₃ := by
    change A.entails (fun γ ↦ A.prod (eqVal (dec (p₁ γ).2) (dec (p₂ γ).2))
        (memVal (dec (p₂ γ).1) (dec (p₁ γ).2)))
      (fun γ ↦ memVal (dec (p₂ γ).1) (dec (p₂ γ).2))
    rw [A.entails_def]
    refine A.separator_upper (s1Comb_mem_separator A) (le_iInf fun γ ↦ ?_)
    exact (s1Comb_le A κ).trans
      ((iInf_le _ (dec (p₁ γ).2)).trans
        ((iInf_le _ (dec (p₂ γ).2)).trans (iInf_le _ (dec (p₂ γ).1))))
  calc M₁ ⊓ (E₁ ⊓ E₂)
      = (E₁ ⊓ M₁) ⊓ E₂ := by rw [← inf_assoc, inf_comm M₁ E₁]
    _ ≤ M₂ ⊓ E₂ := inf_le_inf_right E₂ hs2
    _ = E₂ ⊓ M₂ := inf_comm M₂ E₂
    _ ≤ M₃ := hs1

/-- Strictness and extensionality of `wMemPred A κ` over
`TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ)`. -/
theorem wMemPred_isStrictExtPred (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    IsStrictExtPred (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ)) (wMemPred A κ) := by
  refine (isStrictExtPred_def _ _).mpr ⟨?_, wMemPred_ext A κ⟩
  rw [TriposSet.prodObj_eqDiag, wTriposObj_eqDiag,
    (SetTripos.implicativeTripos A).subst_top, (SetTripos.implicativeTripos A).subst_top,
    top_inf_eq]
  exact le_top

/-- Membership object `wMemObj A κ` in `TriposSet (SetTripos.implicativeTripos A)` given by
restricting `prodObj (wTriposObj A κ) (wTriposObj A κ)` to `wMemPred A κ`. -/
@[expose, reducible]
noncomputable def wMemObj (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    TriposSet (SetTripos.implicativeTripos A) :=
  TriposSet.restrictObj (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ))
    (wMemPred A κ) (wMemPred_ext A κ)

private theorem mono_wMemIncl (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    @Mono (TriposSet (SetTripos.implicativeTripos A)) _ (wMemObj A κ)
      (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ))
      (_root_.Quotient.mk
        (TriposSet.functionalRelSetoid (wMemObj A κ)
          (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ)))
        (TriposSet.restrictIncl (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ))
          (wMemPred A κ) (wMemPred_ext A κ))) :=
  mono_restrictIncl (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ))
    (wMemPred A κ) (wMemPred_ext A κ)

/-- Canonical membership monomorphism `wMemObj A κ ⟶ Limits.prod (wTriposObj A κ)
(wTriposObj A κ)` in `TriposSet (SetTripos.implicativeTripos A)`. -/
@[expose]
noncomputable def wMemHom (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    wMemObj A κ ⟶ Limits.prod (wTriposObj A κ) (wTriposObj A κ) :=
  _root_.Quotient.mk
      (TriposSet.functionalRelSetoid (wMemObj A κ)
        (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ)))
      (TriposSet.restrictIncl (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ))
        (wMemPred A κ) (wMemPred_ext A κ)) ≫
    (prodObjIso (wTriposObj A κ) (wTriposObj A κ)).inv

theorem wMemHom_def (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    wMemHom A κ =
      _root_.Quotient.mk
          (TriposSet.functionalRelSetoid (wMemObj A κ)
            (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ)))
          (TriposSet.restrictIncl (TriposSet.prodObj (wTriposObj A κ) (wTriposObj A κ))
            (wMemPred A κ) (wMemPred_ext A κ)) ≫
        (prodObjIso (wTriposObj A κ) (wTriposObj A κ)).inv := rfl

/-- Monicity of the membership morphism `wMemHom A κ`. -/
theorem mono_wMemHom (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    Mono (wMemHom A κ) := by
  let W := wTriposObj A κ
  let incl : wMemObj A κ ⟶ TriposSet.prodObj W W :=
    _root_.Quotient.mk
      (TriposSet.functionalRelSetoid (wMemObj A κ) (TriposSet.prodObj W W))
      (TriposSet.restrictIncl (TriposSet.prodObj W W) (wMemPred A κ) (wMemPred_ext A κ))
  have hincl : Mono incl := mono_wMemIncl A κ
  change Mono (incl ≫ (prodObjIso W W).inv)
  exact mono_comp incl (prodObjIso W W).inv

/-- Maschio's internal $\mathcal{L}_\in$-model `wInternalSetModel A κ` inside
`TriposSet (SetTripos.implicativeTripos A)`. -/
@[expose, reducible]
noncomputable def wInternalSetModel (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    InternalSetModel (TriposSet (SetTripos.implicativeTripos A)) where
  obj := wTriposObj A κ
  memObj := wMemObj A κ
  memHom := wMemHom A κ
  mono_memHom := mono_wMemHom A κ

@[simp] theorem wInternalSetModel_obj (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    (wInternalSetModel A κ).obj = wTriposObj A κ := rfl

@[simp] theorem wInternalSetModel_memObj (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    (wInternalSetModel A κ).memObj = wMemObj A κ := rfl

theorem wInternalSetModel_memHom (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    (wInternalSetModel A κ).memHom = wMemHom A κ := rfl

private lemma subobjectToStrictPred_pullback_wMemSubobject
    (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    subobjectToStrictPred
        ((Subobject.pullback (prodObjIso (wTriposObj A κ) (wTriposObj A κ)).inv).obj
          (memSubobject (wInternalSetModel A κ))) =
      wMemPred A κ := by
  let W := wTriposObj A κ
  let P := SetTripos.implicativeTripos A
  let e := prodObjIso W W
  let incl : wMemObj A κ ⟶ TriposSet.prodObj W W :=
    _root_.Quotient.mk (TriposSet.functionalRelSetoid (wMemObj A κ) (TriposSet.prodObj W W))
      (TriposSet.restrictIncl (TriposSet.prodObj W W) (wMemPred A κ) (wMemPred_ext A κ))
  have hincl : Mono incl := mono_wMemIncl A κ
  let m := wMemHom A κ
  have hm_mono : Mono m := mono_wMemHom A κ
  have hm_eq : m = incl ≫ e.inv := wMemHom_def A κ
  have hT_eq : memSubobject (wInternalSetModel A κ) =
      @Subobject.mk (TriposSet P) _ _ _ m hm_mono := memSubobject_def _
  rw [hT_eq]
  have hpb : (Subobject.pullback e.inv).obj (@Subobject.mk (TriposSet P) _ _ _ m hm_mono) =
      @Subobject.mk (TriposSet P) _ (TriposSet.prodObj W W) (wMemObj A κ) incl hincl := by
    refine le_antisymm ?_ ?_
    · have hcomm : ((Subobject.pullback e.inv).obj
            (@Subobject.mk (TriposSet P) _ _ _ m hm_mono)).arrow ≫ e.inv =
          (Subobject.pullbackπ e.inv (@Subobject.mk (TriposSet P) _ _ _ m hm_mono) ≫
            (@Subobject.underlyingIso (TriposSet P) _ _ _ m hm_mono).hom) ≫ m := by
        rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk m,
          (Subobject.isPullback e.inv _).w]
      have hcomm' : ((Subobject.pullback e.inv).obj
            (@Subobject.mk (TriposSet P) _ _ _ m hm_mono)).arrow =
          (Subobject.pullbackπ e.inv (@Subobject.mk (TriposSet P) _ _ _ m hm_mono) ≫
            (@Subobject.underlyingIso (TriposSet P) _ _ _ m hm_mono).hom) ≫ incl := by
        apply (cancel_mono e.inv).mp
        simpa only [Category.assoc, hm_eq] using hcomm
      exact Subobject.le_mk_of_comm _ hcomm'.symm
    · refine Subobject.le_pullback_of_comm e.inv
        ((@Subobject.underlyingIso (TriposSet P) _ _ _ incl hincl).hom ≫
          (@Subobject.underlyingIso (TriposSet P) _ _ _ m hm_mono).inv) ?_
      rw [Category.assoc, Subobject.underlyingIso_arrow, hm_eq, ← Category.assoc,
        Subobject.underlyingIso_hom_comp_eq_mk]
  rw [hpb, subobjectToStrictPred_mk (TriposSet.restrictIncl (TriposSet.prodObj W W)
      (wMemPred A κ) (wMemPred_ext A κ)), TriposSet.restrictIncl_rel]
  have hw := (isStrictExtPred_def _ _).mp (wMemPred_isStrictExtPred A κ)
  refine le_antisymm ?_ ?_
  · rw [P.ex_le_iff, inf_comm]
    have hid : (fun γ : (TriposSet.prodObj W W).carrier × (TriposSet.prodObj W W).carrier ↦
        (γ.1, γ.2)) = _root_.id := funext fun _ ↦ rfl
    have h2 := hw.2 _root_.Prod.fst _root_.Prod.snd
    rwa [hid, P.subst_id] at h2
  · conv_rhs => rw [← P.subst_id (P.ex _root_.Prod.snd _)]
    refine P.le_subst_ex_of_witness _root_.id _root_.Prod.snd
      (fun x : (TriposSet.prodObj W W).carrier ↦ (x, x)) rfl ?_
    rw [P.subst_inf, ← P.subst_comp, P.subst_id]
    exact le_inf (hw.1.trans (le_of_eq (TriposSet.eqDiag_def (TriposSet.prodObj W W)))) le_rfl

end WInternalModel

/-! ### 3. Soundness Correspondence Between Topos Semantics and `SentenceValidInW` -/

section CategoricalSoundness

/-- For any formula `φ : IntFormula n`, the internal categorical subobject interpretation
`intSubobjectInterp (wInternalSetModel A κ) n φ` pulls back across `powObjIsoTuple` to the
implicative predicate class `[fun α ↦ φ.eval A (dec ∘ α)]`. -/
theorem subobjectToStrictPred_intSubobjectInterp (A : ImplicativeAlgebra.{u})
    (κ : Cardinal.{u}) :
    ∀ {n : ℕ} (φ : IntFormula n),
      subobjectToStrictPred
          ((Subobject.pullback (powObjIsoTuple (wTriposObj A κ) n).inv).obj
            (intSubobjectInterp (wInternalSetModel A κ) n φ)) =
        _root_.Quotient.mk (A.equivSetoid (Fin n → Shrink.{u} (WSet A κ)))
          (fun α ↦ φ.eval A (fun i ↦ (equivShrink.{u} (WSet A κ)).symm (α i)))
  | n, .falsum => by
      rw [intSubobjectInterp_falsum]
      have hbot : (Subobject.pullback (powObjIsoTuple (wTriposObj A κ) n).inv).obj
          (⊥ : Subobject (powObj (wTriposObj A κ) n)) = ⊥ :=
        (pullbackOrderIso (powObjIsoTuple (wTriposObj A κ) n)).map_bot
      rw [hbot, subobjectToStrictPred_bot, ← implicativeTripos_mk_bot]; rfl
  | n, .top => by
      rw [intSubobjectInterp_top]
      have htop : (Subobject.pullback (powObjIsoTuple (wTriposObj A κ) n).inv).obj
          (⊤ : Subobject (powObj (wTriposObj A κ) n)) = ⊤ :=
        (pullbackOrderIso (powObjIsoTuple (wTriposObj A κ) n)).map_top
      rw [htop, subobjectToStrictPred_top, tupleObj_wTriposObj_eqDiag]; rfl
  | n, .equal i j => by
      rw [intSubobjectInterp_equal]
      refine (subobjectToStrictPred_pullback_powObjIsoTuple_diag (wTriposObj A κ) i j).trans ?_
      rw [tupleObj_wTriposObj_eqDiag, top_inf_eq]; rfl
  | n, .mem i j => by
      rw [intSubobjectInterp_mem]
      refine (subobjectToStrictPred_pullback_powObjIsoTuple_mem
          (wInternalSetModel A κ) i j).trans ?_
      rw [tupleObj_wTriposObj_eqDiag, top_inf_eq, subobjectToStrictPred_pullback_wMemSubobject]; rfl
  | n, .and φ ψ => by
      rw [intSubobjectInterp_and, pullback_iso_inf, subobjectToStrictPred_inf,
        subobjectToStrictPred_intSubobjectInterp A κ φ,
        subobjectToStrictPred_intSubobjectInterp A κ ψ]
      rfl
  | n, .or φ ψ => by
      rw [intSubobjectInterp_or, pullback_iso_sup, subobjectToStrictPred_sup,
        subobjectToStrictPred_intSubobjectInterp A κ φ,
        subobjectToStrictPred_intSubobjectInterp A κ ψ]
      rfl
  | n, .imp φ ψ => by
      rw [intSubobjectInterp_imp, pullback_iso_imp, subobjectToStrictPred_imp,
        tupleObj_wTriposObj_eqDiag, top_inf_eq,
        subobjectToStrictPred_intSubobjectInterp A κ φ,
        subobjectToStrictPred_intSubobjectInterp A κ ψ]
      rfl
  | n, .all φ => by
      rw [intSubobjectInterp_all]
      refine (subobjectToStrictPred_pullback_powObjIsoTuple_forall (wTriposObj A κ) n
          (intSubobjectInterp (wInternalSetModel A κ) (n + 1) φ)).trans ?_
      rw [tupleObj_wTriposObj_eqDiag, tupleObj_wTriposObj_eqDiag, top_inf_eq, top_himp,
        subobjectToStrictPred_intSubobjectInterp A κ φ, implicativeTripos_fa_init]
      congr 1; funext α
      simp only [IntFormula.eval_all, ImplicativeAlgebra.iForall_def]
      refine Eq.trans (iInf_congr fun b ↦ congrArg (φ.eval A) ?_)
        ((equivShrink.{u} (WSet A κ)).symm.iInf_comp
          (g := fun β : WSet A κ ↦
            φ.eval A (Fin.snoc (fun i ↦ (equivShrink.{u} (WSet A κ)).symm (α i)) β)))
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  | n, .ex φ => by
      rw [intSubobjectInterp_ex]
      refine (subobjectToStrictPred_pullback_powObjIsoTuple_exists (wTriposObj A κ) n
          (intSubobjectInterp (wInternalSetModel A κ) (n + 1) φ)).trans ?_
      rw [subobjectToStrictPred_intSubobjectInterp A κ φ, implicativeTripos_ex_init]
      congr 1; funext α
      simp only [IntFormula.eval_ex, ImplicativeAlgebra.iExists_def]
      congr 1; funext x; congr 1
      refine Eq.trans (iInf_congr fun b ↦ congrArg (fun g ↦ A.imp (φ.eval A g) x) ?_)
        ((equivShrink.{u} (WSet A κ)).symm.iInf_comp
          (g := fun β : WSet A κ ↦
            A.imp (φ.eval A (Fin.snoc (fun i ↦ (equivShrink.{u} (WSet A κ)).symm (α i)) β)) x))
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- Exact equivalence between categorical topos satisfaction
`(wInternalSetModel A κ).SatisfiesInt φ` and implicative validity `SentenceValidInW A κ φ` for
every closed sentence `φ : IntFormula 0`. -/
theorem wInternalSetModel_satisfiesInt_iff (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u})
    (φ : IntFormula 0) :
    (wInternalSetModel A κ).SatisfiesInt φ ↔ SentenceValidInW A κ φ := by
  let W := wTriposObj A κ
  let e0 := powObjIsoTuple W 0
  let F := pullbackOrderIso e0
  rw [InternalSetModel.satisfiesInt_iff]
  have h1 : intSubobjectInterp (wInternalSetModel A κ) 0 φ = ⊤ ↔
      F (intSubobjectInterp (wInternalSetModel A κ) 0 φ) = ⊤ := by
    rw [← F.map_top]; exact F.eq_iff_eq.symm
  have h2 : F (intSubobjectInterp (wInternalSetModel A κ) 0 φ) = ⊤ ↔
      subobjectToStrictPred (F (intSubobjectInterp (wInternalSetModel A κ) 0 φ)) = ⊤ := by
    rw [← top_le_iff, ← subobjectToStrictPred_le_iff, subobjectToStrictPred_top,
      tupleObj_wTriposObj_eqDiag, top_le_iff]
  have h3 := subobjectToStrictPred_intSubobjectInterp A κ φ
  change subobjectToStrictPred (F (intSubobjectInterp (wInternalSetModel A κ) 0 φ)) = _ at h3
  rw [h1, h2, h3]
  exact (validInW_iff_implicativeTripos_top A φ).trans (validInW_zero_iff A κ φ)

/-- Exact equivalence between categorical classical satisfaction
`(wInternalSetModel A κ).Satisfies σ` and `SentenceValidInW A κ (ofBoundedFormula σ)`. -/
theorem wInternalSetModel_satisfies_iff (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u})
    (σ : FirstOrder.Language.setTheory.Sentence) :
    (wInternalSetModel A κ).Satisfies σ ↔ SentenceValidInW A κ (ofBoundedFormula σ) := by
  rw [InternalSetModel.satisfies_iff_satisfiesInt_ofBoundedFormula,
    wInternalSetModel_satisfiesInt_iff]

end CategoricalSoundness

/-! ### 4. Theorem 5.1, Corollary 5.2, and Unconditional Non-Vacuous Realizations -/

section MainTheorems

/-- **Section 5, Theorem 5.1 (`arXiv:2301.11740v1`, lines 438–443 — Intuitionistic
$\mathbf{IZF}$)**: whenever $\mathbb{A}$ is an implicative algebra with $|\mathbb{A}| < \kappa$
for a strongly inaccessible cardinal $\kappa$, Maschio's internal model `wInternalSetModel A κ`
in the topos $\mathrm{TriposSet}(\mathcal{P}_{\mathbb{A}})$ satisfies every axiom and schema
instance of $\mathbf{IZF}$. -/
theorem theorem_5_1_izf {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) :
    ∀ φ ∈ intIZFTheory, (wInternalSetModel A κ).SatisfiesInt φ := fun φ hφ ↦
  (wInternalSetModel_satisfiesInt_iff A κ φ).mpr (validInW_intIZFTheory hκ hA hφ)

/-- Soundness of intuitionistic first-order deduction `IntILProvable` for closed sentences in
`wInternalSetModel A κ`: any closed sentence derivable from sentences satisfied by
`wInternalSetModel A κ` is also satisfied by `wInternalSetModel A κ`. -/
theorem theorem_5_1_intIL_sound (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u})
    {Γ : List (IntFormula 0)} {φ : IntFormula 0} (d : IntILProvable Γ φ)
    (hΓ : ∀ γ ∈ Γ, (wInternalSetModel A κ).SatisfiesInt γ) :
    (wInternalSetModel A κ).SatisfiesInt φ := by
  have hctx : ∀ (Δ : List (IntFormula 0)),
      (∀ γ ∈ Δ, (wInternalSetModel A κ).SatisfiesInt γ) →
        intCtxVal A Δ (fun i : Fin 0 ↦ (Fin.elim0 i : WSet A κ)) ∈ A.separator := by
    intro Δ hΔ
    induction Δ with
    | nil => exact A.top_mem_separator
    | cons γ Δ ih =>
        have hγ : γ.eval A (fun i : Fin 0 ↦ (Fin.elim0 i : WSet A κ)) ∈ A.separator :=
          (wInternalSetModel_satisfiesInt_iff A κ γ).mp
            (hΔ γ (List.mem_cons_self ..))
        have hrest := ih fun δ hδ ↦ hΔ δ (List.mem_cons_of_mem _ hδ)
        let pTerm : LTerm A.carrier :=
          .app (.app LTerm.pLam (.const (γ.eval A fun i ↦ (Fin.elim0 i : WSet A κ))))
            (.const (intCtxVal A Δ fun i ↦ (Fin.elim0 i : WSet A κ)))
        have hp : pTerm.ParamsIn A.separator := ⟨⟨by simp, hγ⟩, hrest⟩
        refine A.separator_upper (LTerm.eval_mem_separator hp fun _ ↦ A.iComb_mem_separator) ?_
        exact ImplicativeAlgebra.pair_rule (t := .const _) (s := .const _) le_rfl le_rfl
  obtain ⟨t, hpt, ht⟩ := intILProvable_sound_term (κ := κ) A d
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  have hsep : t.eval A env ∈ A.separator :=
    LTerm.eval_mem_separator hpt fun _ ↦ A.iComb_mem_separator
  have hvalid : SentenceValidInW A κ φ := A.separator_mp (hctx Γ hΓ)
    (A.separator_upper hsep (ht env (fun i : Fin 0 ↦ (Fin.elim0 i : WSet A κ))))
  exact (wInternalSetModel_satisfiesInt_iff A κ φ).mpr hvalid

/-- **Section 5, Theorem 5.1 (`arXiv:2301.11740v1`, lines 438–443 — Classical $\mathbf{ZF}$)**:
whenever $\mathbb{A}$ is a classical implicative algebra with $|\mathbb{A}| < \kappa$ for a
strongly inaccessible cardinal $\kappa$, `wInternalSetModel A κ` satisfies all first-order axioms
of $\mathbf{ZF}$. -/
theorem theorem_5_1_zf {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #A < κ) (hcl : A.IsClassical) :
    ∀ σ ∈ izfTheory, (wInternalSetModel A κ).Satisfies σ := fun σ hσ ↦
  (wInternalSetModel_satisfies_iff A κ σ).mpr (validInW_izfTheory_of_isClassical hκ hA hcl hσ)

/-- Double-negation elimination holds internally in `wInternalSetModel A κ` whenever `A` is
classical. -/
theorem theorem_5_1_zf_dne {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} (hcl : A.IsClassical)
    {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    (wInternalSetModel A κ).Satisfies (dneSentence φ) :=
  (wInternalSetModel_satisfies_iff A κ (dneSentence φ)).mpr (validInW_dneSentence hcl φ)

/-- Disjunctive law of excluded middle `lemIntSentence φ` holds internally in
`wInternalSetModel A κ` whenever `A` is classical. -/
theorem theorem_5_1_zf_lem {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} (hcl : A.IsClassical)
    {n : ℕ} (φ : IntFormula n) :
    (wInternalSetModel A κ).SatisfiesInt (lemIntSentence φ) :=
  (wInternalSetModel_satisfiesInt_iff A κ (lemIntSentence φ)).mpr (validInW_lemIntSentence hcl φ)

/-- **Section 5, Corollary 5.2 (`arXiv:2301.11740v1`, lines 444–446)**: assuming Tarski's
inaccessible cardinal axiom (`∀ κ' : Cardinal.{u}, ∃ κ : Cardinal.{u}, κ' < κ ∧ κ.IsInaccessible`),
every topos `TriposSet P` arising from a set-based tripos `P : SetTripos.{w, u}` hosts an
internal model of $\mathbf{IZF}$. -/
theorem corollary_5_2
    (hInacc : ∀ κ' : Cardinal.{u}, ∃ κ : Cardinal.{u}, κ' < κ ∧ κ.IsInaccessible)
    (P : SetTripos.{w, u}) :
    ∃ ℳ : InternalSetModel (TriposSet P), ∀ φ ∈ intIZFTheory, ℳ.SatisfiesInt φ := by
  obtain ⟨A, ⟨iso⟩⟩ := theorem_3_1_miquel P
  obtain ⟨κ, hA, hκ⟩ := hInacc #A
  let E : TriposSet (SetTripos.implicativeTripos A) ≌ TriposSet P := iso.symm.toEquivalence
  refine ⟨(wInternalSetModel A κ).mapEquivalence E, fun φ hφ ↦ ?_⟩
  exact (satisfiesInt_mapEquivalence_iff E (wInternalSetModel A κ) φ).mpr
    (theorem_5_1_izf hκ hA φ hφ)

/-- Boolean specialization of **Corollary 5.2**: under Tarski's inaccessible cardinal axiom
(`∀ κ' : Cardinal.{u}, ∃ κ : Cardinal.{u}, κ' < κ ∧ κ.IsInaccessible`), if every fiber of
`P : SetTripos.{w, u}` satisfies Peirce's law, then `TriposSet P` hosts an internal model of
classical $\mathbf{ZF}$ (satisfying `izfTheory`, `dneSentence`, and positive disjunctive excluded
middle `lemIntSentence`). -/
theorem corollary_5_2_boolean
    (hInacc : ∀ κ' : Cardinal.{u}, ∃ κ : Cardinal.{u}, κ' < κ ∧ κ.IsInaccessible)
    (P : SetTripos.{w, u})
    (hBool : ∀ (X : Type u) (φ ψ : P.fiber X), (φ ⇨ ψ) ⇨ φ ≤ φ) :
    ∃ ℳ : InternalSetModel (TriposSet P),
      (∀ σ ∈ izfTheory, ℳ.Satisfies σ) ∧
        (∀ {n : ℕ} (ψ : FirstOrder.Language.setTheory.BoundedFormula Empty n),
          ℳ.Satisfies (dneSentence ψ)) ∧
        (∀ {n : ℕ} (χ : IntFormula n),
          ℳ.SatisfiesInt (lemIntSentence χ)) := by
  let A := SetTripos.implicativeAlgebraOfTripos P
  let iso := SetTripos.triposIsoImplicativeAlgebra P
  have hcl : A.IsClassical :=
    (SetTripos.isClassical_implicativeAlgebraOfTripos_iff P).mpr hBool
  obtain ⟨κ, hA, hκ⟩ := hInacc #A
  let E : TriposSet (SetTripos.implicativeTripos A) ≌ TriposSet P := iso.symm.toEquivalence
  refine ⟨(wInternalSetModel A κ).mapEquivalence E, fun σ hσ ↦ ?_, fun ψ ↦ ?_, fun χ ↦ ?_⟩
  · exact (satisfies_mapEquivalence_iff E (wInternalSetModel A κ) σ).mpr
      (theorem_5_1_zf hκ hA hcl σ hσ)
  · exact (satisfies_mapEquivalence_iff E (wInternalSetModel A κ) (dneSentence ψ)).mpr
      (theorem_5_1_zf_dne hcl ψ)
  · exact (satisfiesInt_mapEquivalence_iff E (wInternalSetModel A κ) (lemIntSentence χ)).mpr
      (theorem_5_1_zf_lem hcl χ)

/-- **Unconditional Classical Boolean Forcing Realization**: in universe `1` with
`κ := Cardinal.univ.{0, 1}` (without assuming any extra cardinal axiom), the classical Boolean
forcing topos over `ImplicativeAlgebra.ofFrame (Set PUnit.{2})` hosts a nontrivial internal
model of classical $\mathbf{ZF}$. -/
theorem exists_internalSetModel_bool_universe :
    let A := ImplicativeAlgebra.ofFrame (Set PUnit.{2})
    A.IsClassical ∧
      ∃ ℳ : InternalSetModel (TriposSet (SetTripos.implicativeTripos A)),
        (∀ φ ∈ intIZFTheory, ℳ.SatisfiesInt φ) ∧
          (∀ σ ∈ izfTheory, ℳ.Satisfies σ) ∧
          (∀ {n : ℕ} (ψ : FirstOrder.Language.setTheory.BoundedFormula Empty n),
            ℳ.Satisfies (dneSentence ψ)) ∧
          (∀ {n : ℕ} (χ : IntFormula n),
            ℳ.SatisfiesInt (lemIntSentence χ)) := by
  let A := ImplicativeAlgebra.ofFrame (Set PUnit.{2})
  have hcl : A.IsClassical :=
    ImplicativeAlgebra.isClassical_ofFrame_of_completeBooleanAlgebra (Set PUnit.{2})
  have hcard : #A < Cardinal.univ.{0, 1} := by
    let eUnit : PUnit.{2} ≃ PUnit.{1} :=
      ⟨fun _ ↦ PUnit.unit, fun _ ↦ PUnit.unit, fun ⟨⟩ ↦ rfl, fun ⟨⟩ ↦ rfl⟩
    let e : Set PUnit.{2} ≃ ULift.{1, 0} (Set PUnit.{1}) :=
      (Equiv.setCongr eUnit).trans Equiv.ulift.symm
    rw [ImplicativeAlgebra.ofFrame_carrier, Cardinal.mk_congr e, Cardinal.mk_uLift]
    exact Cardinal.lift_lt_univ _
  have hκ : (Cardinal.univ.{0, 1}).IsInaccessible := Cardinal.IsInaccessible.univ
  refine ⟨hcl, wInternalSetModel A Cardinal.univ.{0, 1},
    theorem_5_1_izf hκ hcard, theorem_5_1_zf hκ hcard hcl,
    fun ψ ↦ theorem_5_1_zf_dne hcl ψ, fun χ ↦ theorem_5_1_zf_lem hcl χ⟩

/-- **Unconditional Non-Classical Heyting Forcing Realization**: in universe `1` with
`κ := Cardinal.univ.{0, 1}`, the intuitionistic Heyting forcing topos over the three-element
frame `LowerSet (ULift.{1, 0} Bool)` hosts an internal model of $\mathbf{IZF}$ whose underlying
implicative algebra is strictly non-classical, complementing the Boolean vs. non-Boolean topos
separation `TriposSet.not_nonempty_equivalence_bool_fin3`. -/
theorem exists_internalSetModel_heyting_nonclassical_universe :
    let A := ImplicativeAlgebra.ofFrame (LowerSet (ULift.{1, 0} Bool))
    ¬ A.IsClassical ∧
      ∃ ℳ : InternalSetModel (TriposSet (SetTripos.implicativeTripos A)),
        ∀ φ ∈ intIZFTheory, ℳ.SatisfiesInt φ := by
  let H := LowerSet (ULift.{1, 0} Bool)
  let A := ImplicativeAlgebra.ofFrame H
  have hnoncl : ¬ A.IsClassical := by
    rw [ImplicativeAlgebra.isClassical_iff_dne]
    change ¬ (⨅ a : H, ((a ⇨ ⊥) ⇨ ⊥) ⇨ a) = ⊤
    rw [iInf_eq_top]
    intro h
    let s : H := LowerSet.Iic (ULift.up false)
    have hbot : s ⇨ ⊥ = ⊥ := by
      refine eq_bot_iff.mpr ?_
      by_contra hne
      have hne' : (s ⇨ ⊥ : H).carrier ≠ ∅ := fun hemp ↦
        hne (le_of_eq (SetLike.coe_injective hemp))
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne'
      have hfalse : ULift.up false ∈ (s ⇨ ⊥ : H) :=
        (s ⇨ ⊥ : H).lower (Bool.false_le x.down) hx
      have hinf : ULift.up false ∈ (s ⇨ ⊥ : H) ⊓ s :=
        ⟨hfalse, (LowerSet.mem_Iic_iff).mpr (le_refl _)⟩
      have hle : (s ⇨ ⊥ : H) ⊓ s ≤ ⊥ := himp_inf_le
      exact hle hinf
    have hs := h s
    rw [hbot, bot_himp, top_himp] at hs
    have hmem : ULift.up true ∈ s := hs ▸ trivial
    have hle : true ≤ false := (LowerSet.mem_Iic_iff).mp hmem
    exact Bool.false_ne_true (le_antisymm (Bool.false_le _) hle)
  have hcard : #A < Cardinal.univ.{0, 1} := by
    have hinj : Function.Injective (fun s : H ↦ (s : Set (ULift.{1, 0} Bool))) :=
      SetLike.coe_injective
    let e : Set (ULift.{1, 0} Bool) ≃ ULift.{1, 0} (Set Bool) :=
      (Equiv.setCongr Equiv.ulift).trans Equiv.ulift.symm
    rw [ImplicativeAlgebra.ofFrame_carrier]
    calc #H ≤ #(Set (ULift.{1, 0} Bool)) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.lift.{1, 0} #(Set Bool) := by rw [Cardinal.mk_congr e, Cardinal.mk_uLift]
      _ < Cardinal.univ.{0, 1} := Cardinal.lift_lt_univ _
  exact ⟨hnoncl, wInternalSetModel A Cardinal.univ.{0, 1},
    theorem_5_1_izf Cardinal.IsInaccessible.univ hcard⟩

section EngelerUniverse

open scoped EngelerBasis

private def engelerToZero : EngelerBasis PUnit.{2} → EngelerBasis PUnit.{1}
  | .atom _ => .atom PUnit.unit
  | .arrow u b => .arrow (u.attach.map fun ⟨x, _⟩ ↦ engelerToZero x) (engelerToZero b)

private def engelerOfZero : EngelerBasis PUnit.{1} → EngelerBasis PUnit.{2}
  | .atom _ => .atom PUnit.unit
  | .arrow u b => .arrow (u.attach.map fun ⟨x, _⟩ ↦ engelerOfZero x) (engelerOfZero b)

private lemma engeler_left_inv : ∀ x : EngelerBasis PUnit.{2},
    engelerOfZero (engelerToZero x) = x
  | .atom ⟨⟩ => by simp [engelerToZero, engelerOfZero]
  | .arrow u b => by
      simp only [engelerToZero, engelerOfZero, List.attach_map_val, List.map_map,
        Function.comp_def]
      congr 1
      · exact (List.map_congr_left fun a ha ↦ by
          have := List.sizeOf_lt_of_mem ha
          exact engeler_left_inv a).trans (List.map_id u)
      · exact engeler_left_inv b

private lemma engeler_right_inv : ∀ x : EngelerBasis PUnit.{1},
    engelerToZero (engelerOfZero x) = x
  | .atom ⟨⟩ => by simp [engelerOfZero, engelerToZero]
  | .arrow u b => by
      simp only [engelerOfZero, engelerToZero, List.attach_map_val, List.map_map,
        Function.comp_def]
      congr 1
      · exact (List.map_congr_left fun a ha ↦ by
          have := List.sizeOf_lt_of_mem ha
          exact engeler_right_inv a).trans (List.map_id u)
      · exact engeler_right_inv b

/-- **Unconditional Non-Commutative Combinatory Realizability Realization**: in universe `1` with
`κ := Cardinal.univ.{0, 1}`, the realizability topos over Engeler's graph algebra
`Set (EngelerBasis PUnit.{2})` has distinct combinators `kComb ≠ sComb` and hosts an internal
model of $\mathbf{IZF}$. -/
theorem exists_internalSetModel_engeler_universe :
    let A := ImplicativeAlgebra.ofCombinatoryAlgebra (Set (EngelerBasis PUnit.{2}))
    A.kComb ≠ A.sComb ∧
      ∃ ℳ : InternalSetModel (TriposSet (SetTripos.implicativeTripos A)),
        ∀ φ ∈ intIZFTheory, ℳ.SatisfiesInt φ := by
  let A := ImplicativeAlgebra.ofCombinatoryAlgebra (Set (EngelerBasis PUnit.{2}))
  have hne : A.kComb ≠ A.sComb :=
    ImplicativeAlgebra.ofCombinatoryAlgebra_engeler_kComb_ne_sComb.2
  let eBasis : EngelerBasis PUnit.{2} ≃ EngelerBasis PUnit.{1} :=
    ⟨engelerToZero, engelerOfZero, engeler_left_inv, engeler_right_inv⟩
  have hcard : #A < Cardinal.univ.{0, 1} := by
    let eSet : Set (Set (EngelerBasis PUnit.{2})) ≃
        ULift.{1, 0} (Set (Set (EngelerBasis PUnit.{1}))) :=
      (Equiv.setCongr (Equiv.setCongr eBasis)).trans Equiv.ulift.symm
    rw [ImplicativeAlgebra.ofCombinatoryAlgebra_carrier, Cardinal.mk_congr eSet, Cardinal.mk_uLift]
    exact Cardinal.lift_lt_univ _
  exact ⟨hne, wInternalSetModel A Cardinal.univ.{0, 1},
    theorem_5_1_izf Cardinal.IsInaccessible.univ hcard⟩

end EngelerUniverse

end MainTheorems

end Papers.arxiv_2301_11740
