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

public import Papers.arxiv_2303_06963.ProbUnifProblems

/-!
# Section 6.2 (Part 1): Symbolic–Algebraic Unifier Translations

Formalizes the translations between symbolic and algebraic probabilistic unification problems and
their unifiers from Sections 6.1–6.2 of Flaminio and Ugolini (*Encoding de Finetti's coherence
within Łukasiewicz logic and MV-algebras*, `arXiv:2303.06963`):
- Problem translations `algOfSymb` and `symbOfAlg` together with the roundtrip identities
  `symbOfAlg_algOfSymb` and `algOfSymb_symbOfAlg`.
- Syntactic propositional term translation `ProbSubst.translateTerm` and Łukasiewicz derivability
  from `χ_{σ(ℰ)}` of translated unified equations (`eqUnifTranslated_of_vars`, `eqUnifTranslated`).
- Equivalence `fp_isTheorem_equiv_iff_quotientMk_eq` between `⊢_FP Φ ↔ Ψ` and equality in
  `Free(ℰ)/𝒞_ℰ`.
- Counterexample `exSigmaE_not_wellDefined` showing that the unquotiented map into `Free(σ(ℰ))` is
  not well-defined, and the direct coherent-quotient homomorphism `ProbSubst.quotientHom`,
  `hσBase`, and `algUnifOfSymb`.
- Reverse construction `symbUnifOfAlgWith` and `symbUnifOfAlg` via projectivity of coherent
  MV-algebras.

## Main declarations

- `Papers.arxiv_2303_06963.algOfSymb`, `Papers.arxiv_2303_06963.symbOfAlg`
- `Papers.arxiv_2303_06963.symbOfAlg_algOfSymb`, `Papers.arxiv_2303_06963.algOfSymb_symbOfAlg`
- `Papers.arxiv_2303_06963.ProbSubst.translateTerm`
- `Papers.arxiv_2303_06963.eqUnifTranslated_of_vars`, `Papers.arxiv_2303_06963.eqUnifTranslated`
- `Papers.arxiv_2303_06963.fp_isTheorem_equiv_iff_quotientMk_eq`
- `Papers.arxiv_2303_06963.exSigmaE_not_wellDefined`
- `Papers.arxiv_2303_06963.ProbSubst.quotientHom`, `Papers.arxiv_2303_06963.hσBase`,
  `Papers.arxiv_2303_06963.algUnifOfSymb`
- `Papers.arxiv_2303_06963.symbUnifOfAlgWith`, `Papers.arxiv_2303_06963.symbUnifOfAlg`

## Source correspondence

- Propositional translation of problems and unified identities (,
  , `main.tex:1078-1090`) — `ProbSubst.translateTerm`,
  `eqUnifTranslated_of_vars`, `eqUnifTranslated`
- Algebraic translation `{\sf A}(\mathcal{I})`, Notation 6.7, and `h_\sigma` (,
  , `main.tex:1128-1141`) — `algOfSymb`, `ProbSubst.liftFree`, `hσBase`
- Equivalence modulo `\mathscr{C}_{\mathcal{E}}` via Corollary 3.5 and
  Theorem 4.3 — `fp_isTheorem_equiv_iff_quotientMk_eq`
- Lemma 6.8 (, , `main.tex:1144-1177`) —
  `exSigmaE_not_wellDefined`, `ProbSubst.quotientHom`, `hσBase`, `algUnifOfSymb`
- Symbolic translation `{\sf S}({\bf F}(\mathcal{E}, \mathcal{P}))` and `\sigma_h`
  (, , `main.tex:1189-1203`) — `symbOfAlg`,
  `algSectionLift`, `symbUnifFun`, `symbUnifOfAlgSubst`
- Lemma 6.9 (, `main.tex:1204-1239`) — `symbUnifOfAlgWith`,
  `symbUnifOfAlg`
- Problem-level roundtrip identities in Lemma 6.10 (,
  `main.tex:1243-1249`) — `symbOfAlg_algOfSymb`, `algOfSymb_symbOfAlg`

## Formalization Notes

- Item 4 of `README.md#formalization-notes` (`main.tex:1148-1152`,  in the
  proof of Lemma 6.8 ): the intermediate map `\sigma_{\mathcal{E}}` from
  `\mathrm{Free}(\mathcal{E})/\mathscr{C}_{\mathcal{E}}` into the unquotiented free algebra
  `\mathrm{Free}(\sigma(\mathcal{E}))` is not well-defined, as witnessed for `\mathcal{E} = [\top]`
  and `\sigma(\varphi) = P(\varphi)` by `exSigmaE_not_wellDefined`. Lemma 6.8 itself holds
  unchanged by composing directly into the coherent quotient
  `\mathrm{Free}(\sigma(\mathcal{E}))/\mathscr{C}_{\sigma(\mathcal{E})}` (`ProbSubst.quotientHom`,
  `hσBase`, `algUnifOfSymb`).
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section Translations

/-- Translation of a symbolic probabilistic unification problem `I` to an algebraic probabilistic
unification problem over `I.events`. -/
def algOfSymb (I : SymbProbUnifProblem) : AlgProbUnifProblem where
  events := I.events
  nodup := I.nodup
  pres := I.eqs.map fun p ↦ (translateBulletFin I.events p.1, translateBulletFin I.events p.2)

@[simp] theorem algOfSymb_events (I : SymbProbUnifProblem) : (algOfSymb I).events = I.events := rfl

@[simp] theorem algOfSymb_pres (I : SymbProbUnifProblem) :
    (algOfSymb I).pres =
      I.eqs.map fun p ↦ (translateBulletFin I.events p.1, translateBulletFin I.events p.2) :=
  rfl

/-- Translation of an algebraic probabilistic unification problem `F` to a symbolic probabilistic
unification problem over `F.events`. -/
def symbOfAlg (F : AlgProbUnifProblem) : SymbProbUnifProblem where
  events := F.events
  nodup := F.nodup
  eqs := F.pres.map fun p ↦ (p.1.map F.events.get, p.2.map F.events.get)
  events_sub := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨modalEvents_map_get_subset F.events p.1, modalEvents_map_get_subset F.events p.2⟩

@[simp] theorem symbOfAlg_events (F : AlgProbUnifProblem) : (symbOfAlg F).events = F.events := rfl

@[simp] theorem symbOfAlg_eqs (F : AlgProbUnifProblem) :
    (symbOfAlg F).eqs = F.pres.map fun p ↦ (p.1.map F.events.get, p.2.map F.events.get) :=
  rfl

/-- Exact problem roundtrip `symbOfAlg (algOfSymb I) = I`. -/
theorem symbOfAlg_algOfSymb (I : SymbProbUnifProblem) : symbOfAlg (algOfSymb I) = I := by
  ext1
  · rfl
  · simp only [symbOfAlg_eqs, algOfSymb_pres, algOfSymb_events, List.map_map]
    refine (List.map_congr_left fun p hp ↦ ?_).trans (List.map_id I.eqs)
    have hsub := I.events_sub p hp
    exact Prod.ext
      ((map_get_translateBulletFin I.events p.1 hsub.1).trans (translateBullet_eq_self p.1))
      ((map_get_translateBulletFin I.events p.2 hsub.2).trans (translateBullet_eq_self p.2))

/-- Exact problem roundtrip `algOfSymb (symbOfAlg F) = F`. -/
theorem algOfSymb_symbOfAlg (F : AlgProbUnifProblem) : algOfSymb (symbOfAlg F) = F := by
  cases F with | mk es nd ps =>
  simp only [algOfSymb, symbOfAlg, List.map_map]
  congr 1
  exact List.map_id'' (fun p ↦ Prod.ext (translateBulletFin_map_get nd p.1)
    (translateBulletFin_map_get nd p.2)) ps

private lemma isTheorem_iff_derivable_one (Φ : ModalForm) :
    FP.Provable Φ ↔ FP.Derivable {(.one : ModalForm)} Φ :=
  ⟨fun h ↦ h.mono (Set.empty_subset _),
    fun h ↦ h.cut fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸
      FP.Provable.ofLuk LukasiewiczLogic.derivable_one⟩

/-- Syntactic propositional translation lifting a probabilistic substitution
`σ : ProbSubst src dst` to Łukasiewicz terms over `Fin src.length` by sending variable `i` to
`translateBulletFin dst (σ.toFun (src.get i))`. -/
def ProbSubst.translateTerm {src dst : List EventForm} (σ : ProbSubst src dst)
    (t : MVTerm (Fin src.length)) : MVTerm (Fin dst.length) :=
  t.bind fun i ↦ translateBulletFin dst (σ.toFun (src.get i))

/-- Definitional unfolding of `ProbSubst.translateTerm`. -/
theorem ProbSubst.translateTerm_def {src dst : List EventForm} (σ : ProbSubst src dst)
    (t : MVTerm (Fin src.length)) :
    σ.translateTerm t = t.bind fun i ↦ translateBulletFin dst (σ.toFun (src.get i)) := rfl

/-- Commutation of `ProbSubst.translateTerm` with `translateBulletFin` on modal formulas whose
occurring atomic events belong to `src`. -/
theorem ProbSubst.translateTerm_translateBulletFin {src dst : List EventForm}
    (σ : ProbSubst src dst) (Φ : ModalForm) (hΦ : ∀ φ ∈ modalEvents Φ, φ ∈ src) :
    σ.translateTerm (translateBulletFin src Φ) =
      translateBulletFin dst (outerSubst σ.toFun Φ) := by
  have hm : (translateBulletFin src Φ).map src.get = Φ :=
    (map_get_translateBulletFin src Φ hΦ).trans (translateBullet_eq_self Φ)
  conv_rhs =>
    rw [outerSubst_def, ← hm, MVTerm.map_eq_bind, mvTerm_bind_bind, translateBulletFin_bind]
  rfl

/-- For any symbolic probabilistic unifier `σ` of `I`, any equation `p ∈ I.eqs`, any variable
context `vs` covering `σ.target`, and any Łukasiewicz formula `χ` whose oneset is the coherent set
of `σ.target` over `vs`, Łukasiewicz logic derives from `χ` the equivalence of the `σ`-translated
sides of `p`. -/
theorem eqUnifTranslated_of_vars {I : SymbProbUnifProblem} (σ : SymbProbUnifier I)
    {p : ModalForm × ModalForm} (hp : p ∈ I.eqs) {vs : List ℕ}
    (hvs : ∀ φ ∈ σ.target, ∀ x ∈ eventVars φ, x ∈ vs)
    {χ : MVTerm (Fin σ.target.length)}
    (hχ : χ.oneset = coherentSetCube (fun i ↦ freeOfEvent vs (σ.target.get i))) :
    LukasiewiczLogic.Derivable {χ}
      (MVTerm.equiv
        (σ.subst.translateTerm (translateBulletFin I.events p.1))
        (σ.subst.translateTerm (translateBulletFin I.events p.2))) := by
  let Ψ : ModalForm := MVTerm.equiv (outerSubst σ.subst.toFun p.1) (outerSubst σ.subst.toFun p.2)
  have hsub := I.events_sub p hp
  have hm_out : ∀ X : ModalForm, (∀ φ ∈ modalEvents X, φ ∈ I.events) →
      ∀ ψ ∈ modalEvents (outerSubst σ.subst.toFun X), ψ ∈ σ.target := fun X hX ψ hψ ↦
    List.mem_toFinset.mp (modalEvents_outerSubst_subset
      (fun γ hγ χ' hχ' ↦ List.mem_toFinset.mpr
        (σ.subst.mapsTo γ (List.mem_toFinset.mp hγ) χ' hχ'))
      (fun γ hγ ↦ List.mem_toFinset.mpr (hX γ hγ)) hψ)
  have he1 : modalEvents (.one : ModalForm) = ∅ := by
    rw [MVTerm.one_def, modalEvents_neg, modalEvents_zero]
  have hmeq : modalEvents Ψ =
      modalEvents (outerSubst σ.subst.toFun p.1) ∪
        modalEvents (outerSubst σ.subst.toFun p.2) := by
    have hm : ∀ C D : ModalForm, modalEvents (MVTerm.mul C D) =
        modalEvents C ∪ modalEvents D := fun C D ↦ by
      change modalEvents (.neg (.add (.neg C) (.neg D))) = _
      rw [modalEvents_neg, modalEvents_add, modalEvents_neg, modalEvents_neg]
    have hi : ∀ C D : ModalForm, modalEvents (MVTerm.imp C D) =
        modalEvents C ∪ modalEvents D := fun C D ↦ by
      rw [MVTerm.imp_def, modalEvents_add, modalEvents_neg]
    change modalEvents (MVTerm.equiv _ _) = _
    rw [MVTerm.equiv_def, hm, hi, hi,
      Finset.union_comm (modalEvents (outerSubst σ.subst.toFun p.2)), Finset.union_self]
  have hes : ∀ ψ ∈ modalEvents (.one : ModalForm) ∪ modalEvents Ψ, ψ ∈ σ.target := by
    intro ψ hψ
    rw [he1, Finset.empty_union, hmeq, Finset.mem_union] at hψ
    exact hψ.elim (hm_out p.1 hsub.1 ψ) (hm_out p.2 hsub.2 ψ)
  have hvs_all : ∀ x ∈ modalVars (.one : ModalForm) ∪ modalVars Ψ, x ∈ vs := by
    intro x hx
    have hmv1 : modalVars (.one : ModalForm) = ∅ := by
      change (modalEvents (.one : ModalForm)).biUnion eventVars = ∅
      rw [he1, Finset.biUnion_empty]
    rw [hmv1, Finset.empty_union] at hx
    obtain ⟨ψ, hψ, hxψ⟩ := Finset.mem_biUnion.mp hx
    exact hvs ψ (hes ψ (Finset.mem_union_right _ hψ)) x hxψ
  have hfp : FP.Derivable {(.one : ModalForm)} Ψ :=
    (isTheorem_iff_derivable_one Ψ).mp (σ.unifies p hp)
  have hred := (thmRed1.{0} (.one : ModalForm) Ψ hvs_all hes hχ).1.mp hfp
  change LukasiewiczLogic.Derivable {χ, translateBulletFin σ.target .one}
    (translateBulletFin σ.target Ψ) at hred
  rw [translateBulletFin_one] at hred
  have hΨ_tr : translateBulletFin σ.target Ψ =
      MVTerm.equiv
        (σ.subst.translateTerm (translateBulletFin I.events p.1))
        (σ.subst.translateTerm (translateBulletFin I.events p.2)) := by
    change translateBulletFin σ.target (MVTerm.equiv _ _) = _
    rw [translateBulletFin_equiv,
      ← σ.subst.translateTerm_translateBulletFin p.1 hsub.1,
      ← σ.subst.translateTerm_translateBulletFin p.2 hsub.2]
  rw [hΨ_tr] at hred
  have hctx1 : ({χ, .one} : Set (MVTerm (Fin σ.target.length))) =
      ↑({χ, .one} : Finset (MVTerm (Fin σ.target.length))) := by
    simp [Finset.coe_insert, Finset.coe_singleton]
  have hctx2 : ({χ} : Set (MVTerm (Fin σ.target.length))) =
      ↑({χ} : Finset (MVTerm (Fin σ.target.length))) := by
    simp [Finset.coe_singleton]
  rw [hctx1, LukasiewiczLogic.derivable_finset_iff_forall_eval_eq_one] at hred
  rw [hctx2, LukasiewiczLogic.derivable_finset_iff_forall_eval_eq_one]
  intro v hv
  exact hred v fun φ hφ ↦ by
    rcases Finset.mem_insert.mp hφ with hφχ | hφ1
    · rw [hφχ]; exact hv χ (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.mp hφ1, MVTerm.eval_one]

/-- For any symbolic probabilistic unifier `σ` of `I`, any equation `p ∈ I.eqs`, and any
Łukasiewicz formula `χ` cutting out `eventsCoherentSetCube σ.target`, Łukasiewicz logic derives
from `χ` the equivalence of the `σ`-translated sides of `p`. -/
theorem eqUnifTranslated {I : SymbProbUnifProblem} (σ : SymbProbUnifier I)
    {p : ModalForm × ModalForm} (hp : p ∈ I.eqs)
    {χ : MVTerm (Fin σ.target.length)}
    (hχ : χ.oneset = eventsCoherentSetCube σ.target) :
    LukasiewiczLogic.Derivable {χ}
      (MVTerm.equiv
        (σ.subst.translateTerm (translateBulletFin I.events p.1))
        (σ.subst.translateTerm (translateBulletFin I.events p.2))) :=
  eqUnifTranslated_of_vars σ hp (fun φ hφ _ hx ↦ mem_eventsVars.mpr ⟨φ, hφ, hx⟩)
    (hχ.trans (eventsCoherentSetCube_def σ.target))

/-- Equivalence between `⊢_FP Φ ↔ Ψ` and equality `[mk Φ•]_{𝒞_ℰ} = [mk Ψ•]_{𝒞_ℰ}` in
`Free(ℰ)/𝒞_ℰ` for modal formulas `Φ, Ψ` over `es`. -/
theorem fp_isTheorem_equiv_iff_quotientMk_eq {es : List EventForm} {Φ Ψ : ModalForm}
    (hΦ : ∀ φ ∈ modalEvents Φ, φ ∈ es) (hΨ : ∀ φ ∈ modalEvents Ψ, φ ∈ es) :
    FP.Provable (MVTerm.equiv Φ Ψ) ↔
      (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin es Φ)) =
        (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin es Ψ)) := by
  rw [isTheorem_iff_derivable_one]
  have hmv1 : modalVars (.one : ModalForm) = ∅ := by
    change (modalEvents (.one : ModalForm)).biUnion eventVars = ∅
    have he1 : modalEvents (.one : ModalForm) = ∅ := by
      rw [MVTerm.one_def, modalEvents_neg, modalEvents_zero]
    rw [he1, Finset.biUnion_empty]
  have hmeq : ∀ A B : ModalForm, modalEvents (MVTerm.equiv A B) = modalEvents A ∪ modalEvents B :=
    fun A B ↦ by
      have hm : ∀ C D : ModalForm, modalEvents (MVTerm.mul C D) =
          modalEvents C ∪ modalEvents D := fun C D ↦ by
        change modalEvents (.neg (.add (.neg C) (.neg D))) = _
        rw [modalEvents_neg, modalEvents_add, modalEvents_neg, modalEvents_neg]
      have hi : ∀ C D : ModalForm, modalEvents (MVTerm.imp C D) =
          modalEvents C ∪ modalEvents D := fun C D ↦ by
        rw [MVTerm.imp_def, modalEvents_add, modalEvents_neg]
      rw [MVTerm.equiv_def, hm, hi, hi, Finset.union_comm (modalEvents B), Finset.union_self]
  have hvs : ∀ x ∈ modalVars (.one : ModalForm) ∪ modalVars (MVTerm.equiv Φ Ψ),
      x ∈ eventsVars es := by
    intro x hx
    rw [hmv1, Finset.empty_union] at hx
    obtain ⟨φ, hφ, hkx⟩ := Finset.mem_biUnion.mp hx
    rw [hmeq, Finset.mem_union] at hφ
    exact mem_eventsVars.mpr ⟨φ, hφ.elim (hΦ φ) (hΨ φ), hkx⟩
  have hes : ∀ φ ∈ modalEvents (.one : ModalForm) ∪ modalEvents (MVTerm.equiv Φ Ψ), φ ∈ es := by
    intro φ hφ
    have he1 : modalEvents (.one : ModalForm) = ∅ := by
      rw [MVTerm.one_def, modalEvents_neg, modalEvents_zero]
    rw [he1, Finset.empty_union, hmeq, Finset.mem_union] at hφ
    exact hφ.elim (hΦ φ) (hΨ φ)
  have hcb := corComplCoherBooks MVTerm.one (MVTerm.equiv Φ Ψ) hvs hes
  dsimp only at hcb
  rw [hcb]
  change (∀ β ∈ eventsCoherentSetCube es,
      bookEval es rfl β .one = MVAlgebra.mvOne →
        bookEval es rfl β (MVTerm.equiv Φ Ψ) = MVAlgebra.mvOne) ↔ _
  have h1 : ∀ β : Fin es.length → unitInterval, bookEval es rfl β .one = MVAlgebra.mvOne :=
    fun _ ↦ rfl
  have heqv (β : Fin es.length → unitInterval) :
      bookEval es rfl β (MVTerm.equiv Φ Ψ) = MVAlgebra.mvOne ↔
        (translateBulletFin es Φ).eval β = (translateBulletFin es Ψ).eval β := by
    have hev : bookEval es rfl β (MVTerm.equiv Φ Ψ) =
        (translateBulletFin es (MVTerm.equiv Φ Ψ)).eval β := by
      change (MVTerm.equiv Φ Ψ).eval _ = _
      rw [eval_translateBulletFin es β (MVTerm.equiv Φ Ψ)
        (fun φ hφ ↦ hes φ (Finset.mem_union_right _ hφ))]
    rw [hev, translateBulletFin_equiv, MVTerm.eval_equiv_eq_one_iff]
  rw [MVAlgebra.Filter.quotientMk_eq_iff, MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff,
    MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff]
  simp only [h1, true_implies, heqv]
  constructor
  · intro h
    refine ⟨fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩ <;>
    · rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, MVAlgebra.FreeMVAlgebra.evalCube_def,
        MVAlgebra.FreeMVAlgebra.eval_mvImp, MVAlgebra.FreeMVAlgebra.eval_mk,
        MVAlgebra.FreeMVAlgebra.eval_mk, h β hβ, MVAlgebra.mvImp_self]
  · rintro ⟨h12, h21⟩ β hβ
    have h12' := h12 hβ
    have h21' := h21 hβ
    rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, MVAlgebra.FreeMVAlgebra.evalCube_def,
      MVAlgebra.FreeMVAlgebra.eval_mvImp, MVAlgebra.FreeMVAlgebra.eval_mk,
      MVAlgebra.FreeMVAlgebra.eval_mk] at h12' h21'
    exact MVAlgebra.mvLe_antisymm
      (MVAlgebra.mvLe_iff_mvImp_eq_one.mpr h12')
      (MVAlgebra.mvLe_iff_mvImp_eq_one.mpr h21')

/-- For `es = [.one]` and the identity probabilistic substitution `σ = ProbSubst.id es`, the
variable `.var 0` and constant `.one` define equal classes in `Free(es)/𝒞_es` (since
`⊢_FP P(⊤) ↔ ⊤`), yet their syntactic `σ`-translations yield distinct elements of the unquotiented
free MV-algebra `Free(es)`. -/
theorem exSigmaE_not_wellDefined :
    ∃ (es : List EventForm) (hlen : es.length = 1) (σ : ProbSubst es es),
      es = [.one] ∧ σ.toFun = P ∧
      let t₁ : MVTerm (Fin es.length) := .var ⟨0, hlen ▸ Nat.zero_lt_one⟩
      let t₂ : MVTerm (Fin es.length) := .one
      (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk t₁) =
        (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk t₂) ∧
      MVAlgebra.FreeMVAlgebra.mk (MVTerm.bind (fun i ↦
          translateBulletFin es (σ.toFun (es.get i))) t₁) ≠
        MVAlgebra.FreeMVAlgebra.mk (MVTerm.bind (fun i ↦
          translateBulletFin es (σ.toFun (es.get i))) t₂) := by
  obtain ⟨es, hes⟩ : ∃ es : List EventForm, es = [.one] := ⟨[.one], rfl⟩
  have hlen : es.length = 1 := by rw [hes]; rfl
  let σ := ProbSubst.id es
  refine ⟨es, hlen, σ, hes, rfl, ?_⟩
  let z₀ : Fin es.length := ⟨0, hlen ▸ Nat.zero_lt_one⟩
  have hmem0 : (.one : EventForm) ∈ es := hes ▸ List.mem_singleton_self _
  have hm1 : ∀ φ ∈ modalEvents (P .one), φ ∈ es := fun φ hφ ↦ by
    rw [modalEvents_p, Finset.mem_singleton] at hφ; exact hφ ▸ hmem0
  have hm2 : ∀ φ ∈ modalEvents (.one : ModalForm), φ ∈ es := fun φ hφ ↦ by
    rw [MVTerm.one_def, modalEvents_neg, modalEvents_zero] at hφ
    exact False.elim (Finset.notMem_empty _ hφ)
  have heq := (fp_isTheorem_equiv_iff_quotientMk_eq hm1 hm2).mp FP.isTheorem_p_one_equiv_one
  have hidx0 : (⟨es.idxOf .one, List.idxOf_lt_length_iff.mpr hmem0⟩ : Fin es.length) = z₀ := by
    apply Fin.ext; dsimp only [z₀]; subst hes; rfl
  have ht1 : translateBulletFin es (P .one) = .var z₀ := by
    rw [translateBulletFin_p hmem0, hidx0]
  rw [ht1, translateBulletFin_one] at heq
  refine ⟨heq, fun hfree ↦ ?_⟩
  have hsub_id : (fun i : Fin es.length ↦ translateBulletFin es (σ.toFun (es.get i))) =
      fun i ↦ .var i := by
    funext i
    have hi : i = z₀ := Fin.ext (Nat.lt_one_iff.mp (hlen ▸ i.2))
    subst hi
    have hget0 : es.get z₀ = .one := by subst hes; rfl
    change translateBulletFin es (P (es.get z₀)) = .var z₀
    rw [hget0, ht1]
  have heval := congrArg (fun f ↦ MVAlgebra.FreeMVAlgebra.evalCube f (fun _ ↦ MVAlgebra.mvZero))
    hfree
  rw [hsub_id, mvTerm_bind_var_id, mvTerm_bind_var_id, MVAlgebra.FreeMVAlgebra.evalCube_mk,
    MVAlgebra.FreeMVAlgebra.evalCube_mk, MVTerm.eval_var, MVTerm.eval_one] at heval
  have hc := congrArg Subtype.val heval
  rw [coe_mvZero_icc, coe_mvOne_icc] at hc
  exact zero_ne_one hc

/-- Homomorphism `Free(src) → Free(dst)` lifting a probabilistic substitution `σ` (`σ•`). -/
noncomputable def ProbSubst.liftFree {src dst : List EventForm} (σ : ProbSubst src dst) :
    MVHom (MVAlgebra.FreeMVAlgebra (Fin src.length))
      (MVAlgebra.FreeMVAlgebra (Fin dst.length)) :=
  MVAlgebra.FreeMVAlgebra.lift fun i ↦
    MVAlgebra.FreeMVAlgebra.mk (translateBulletFin dst (σ.toFun (src.get i)))

@[simp] theorem ProbSubst.liftFree_var {src dst : List EventForm} (σ : ProbSubst src dst)
    (i : Fin src.length) :
    σ.liftFree (MVAlgebra.FreeMVAlgebra.var i) =
      MVAlgebra.FreeMVAlgebra.mk (translateBulletFin dst (σ.toFun (src.get i))) :=
  MVAlgebra.FreeMVAlgebra.lift_var _ i

/-- Evaluation of `ProbSubst.liftFree` on `FreeMVAlgebra.mk t`. -/
theorem ProbSubst.liftFree_mk_eq {src dst : List EventForm} (σ : ProbSubst src dst)
    (t : MVTerm (Fin src.length)) :
    σ.liftFree (MVAlgebra.FreeMVAlgebra.mk t) =
      MVAlgebra.FreeMVAlgebra.mk
        (translateBulletFin dst (outerSubst σ.toFun (t.map src.get))) := by
  have heq : (t.map src.get).bind σ.toFun = t.bind fun i ↦ σ.toFun (src.get i) := by
    rw [MVTerm.map_eq_bind, mvTerm_bind_bind]; rfl
  change (MVAlgebra.FreeMVAlgebra.lift _) (MVAlgebra.FreeMVAlgebra.mk t) = _
  rw [MVAlgebra.FreeMVAlgebra.lift_mk, outerSubst_def, heq, translateBulletFin_bind,
    freeMV_mk_bind]

/-- Well-defined MV-homomorphism `Free(src)/𝒞_src → Free(dst)/𝒞_dst` induced directly by a
probabilistic substitution `σ : ProbSubst src dst` (`src.Nodup`). -/
noncomputable def ProbSubst.quotientHom {src dst : List EventForm} (hnd : src.Nodup)
    (σ : ProbSubst src dst) :
    MVHom (freeQuotient src.length (eventsCoherentSetCube src))
      (freeQuotient dst.length (eventsCoherentSetCube dst)) :=
  (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube src)).quotientLift
    ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube dst)).quotientMkHom.comp
      σ.liftFree)
    (fun f hf ↦ by
      obtain ⟨t, rfl⟩ := MVAlgebra.FreeMVAlgebra.mk_surjective (Fin src.length) f
      have hf' : (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube src)).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk t) =
          (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube src)).quotientMk
            (MVAlgebra.FreeMVAlgebra.mk .one) :=
        ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube src)).quotientMk_eq_one_iff).mpr
          hf
      have ht_tr : translateBulletFin src (t.map src.get) = t := translateBulletFin_map_get hnd t
      have h1_tr : translateBulletFin src ((MVTerm.one : MVTerm (Fin src.length)).map src.get) =
          .one := by rw [MVTerm.map_one, translateBulletFin_one]
      rw [← ht_tr, ← h1_tr] at hf'
      have hm_t := modalEvents_map_get_subset src t
      have hm_1 := modalEvents_map_get_subset src .one
      have hfp := (fp_isTheorem_equiv_iff_quotientMk_eq hm_t hm_1).mpr hf'
      have hfp_out := σ.isProbSubst (t.map src.get) ((MVTerm.one : MVTerm _).map src.get)
        (fun φ hφ ↦ List.mem_toFinset.mpr (hm_t φ hφ))
        (fun φ hφ ↦ List.mem_toFinset.mpr (hm_1 φ hφ)) hfp
      have hmap_dst : ∀ X : ModalForm, (∀ φ ∈ modalEvents X, φ ∈ src) →
          ∀ ψ ∈ modalEvents (outerSubst σ.toFun X), ψ ∈ dst := fun X hX ψ hψ ↦
        List.mem_toFinset.mp (modalEvents_outerSubst_subset
          (fun γ hγ χ hχ ↦ List.mem_toFinset.mpr (σ.mapsTo γ (List.mem_toFinset.mp hγ) χ hχ))
          (fun γ hγ ↦ List.mem_toFinset.mpr (hX γ hγ)) hψ)
      have hq := (fp_isTheorem_equiv_iff_quotientMk_eq (hmap_dst _ hm_t) (hmap_dst _ hm_1)).mp
        hfp_out
      rw [MVTerm.map_one, outerSubst_one, translateBulletFin_one] at hq
      rw [MVAlgebra.Filter.mem_coker, MVHom.comp_apply,
        MVAlgebra.Filter.quotientMkHom_apply, ProbSubst.liftFree_mk_eq, hq,
        MVAlgebra.Filter.quotientMk_eq_one_iff]
      exact (MVAlgebra.FreeMVAlgebra.polyFilter _).mvOne_mem)

@[simp] theorem ProbSubst.quotientHom_quotientMk {src dst : List EventForm} (hnd : src.Nodup)
    (σ : ProbSubst src dst) (f : MVAlgebra.FreeMVAlgebra (Fin src.length)) :
    σ.quotientHom hnd
        ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube src)).quotientMk f) =
      (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube dst)).quotientMk
        (σ.liftFree f) := rfl

/-- Base MV-homomorphism `(algOfSymb I).algebra → Free(σ.target)/𝒞_{σ.target}` induced by a
symbolic probabilistic unifier `σ : SymbProbUnifier I`. -/
noncomputable def hσBase {I : SymbProbUnifProblem} (σ : SymbProbUnifier I) :
    MVHom (algOfSymb I).algebra
      (freeQuotient σ.target.length (eventsCoherentSetCube σ.target)) :=
  (MVAlgebra.FreeMVAlgebra.polyFilter (algOfSymb I).problemSet).quotientLift
    ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube σ.target)).quotientMkHom.comp
      σ.subst.liftFree)
    (by
      let presList : List (MVTerm (Fin I.events.length) × MVTerm (Fin I.events.length)) :=
        I.eqs.map fun p ↦ (translateBulletFin I.events p.1, translateBulletFin I.events p.2)
      let presT : MVTerm (Fin I.events.length) :=
        MVTerm.conjList (presList.map fun p ↦ MVTerm.equiv p.1 p.2)
      change MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube I.events ∩ presT.oneset) ≤
        MVAlgebra.Filter.coker
          ((MVAlgebra.FreeMVAlgebra.polyFilter
            (eventsCoherentSetCube σ.target)).quotientMkHom.comp σ.subst.liftFree)
      rw [← MVAlgebra.FreeMVAlgebra.polyFilter_sup_eq_inter
        (isRationalPolyhedronCube_eventsCoherentSetCube I.events)
        presT.isRationalPolyhedronCube_oneset, sup_le_iff]
      refine ⟨fun f hf ↦ ?_, ?_⟩
      · have hq := (MVAlgebra.FreeMVAlgebra.polyFilter
          (eventsCoherentSetCube I.events)).quotientMk_eq_one_iff.mpr hf
        have hqq := congrArg (σ.subst.quotientHom I.nodup) hq
        rw [ProbSubst.quotientHom_quotientMk, MVHom.map_mvOne] at hqq
        rw [MVAlgebra.Filter.mem_coker, MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply]
        exact hqq
      · rw [MVTerm.oneset_def,
          MVAlgebra.FreeMVAlgebra.polyFilter_principal_eq_of_oneset
            (f := MVAlgebra.FreeMVAlgebra.mk presT) rfl,
          MVAlgebra.Filter.principal_le_iff, MVAlgebra.Filter.mem_coker, MVHom.comp_apply,
          MVAlgebra.Filter.quotientMkHom_apply,
          (MVAlgebra.FreeMVAlgebra.polyFilter _).quotientMk_eq_one_iff]
        have hmk_inf (a b : MVTerm (Fin I.events.length)) :
            MVAlgebra.FreeMVAlgebra.mk (MVTerm.inf a b) =
              MVAlgebra.mvInf (MVAlgebra.FreeMVAlgebra.mk a) (MVAlgebra.FreeMVAlgebra.mk b) := rfl
        have hconj : MVAlgebra.FreeMVAlgebra.mk presT =
            (presList.map fun p ↦ MVAlgebra.FreeMVAlgebra.mk (MVTerm.equiv p.1 p.2)).foldr
              MVAlgebra.mvInf MVAlgebra.mvOne := by
          dsimp only [presT]
          induction presList with
          | nil => rfl
          | cons p ps ih =>
            simp only [List.map_cons, MVTerm.conjList_cons, List.foldr_cons]
            exact (hmk_inf _ _).trans (congrArg (MVAlgebra.mvInf _) ih)
        have hfold_one : ∀ (l : List (MVAlgebra.FreeMVAlgebra (Fin σ.target.length))),
            (∀ a ∈ l, (MVAlgebra.FreeMVAlgebra.polyFilter
                (eventsCoherentSetCube σ.target)).quotientMk a = MVAlgebra.mvOne) →
              (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube σ.target)).quotientMk
                (l.foldr MVAlgebra.mvInf MVAlgebra.mvOne) = MVAlgebra.mvOne := fun l hl ↦ by
          induction l with
          | nil => exact MVAlgebra.Filter.quotientMk_mvOne _
          | cons a l ih =>
            rw [List.foldr_cons, MVAlgebra.Filter.quotientMk_mvInf,
              hl a List.mem_cons_self, ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb),
              MVAlgebra.mvInf_eq_mvMul_mvImp, MVAlgebra.mvImp_one, MVAlgebra.mvMul_one]
        have hfold_map : ∀ l : List (MVAlgebra.FreeMVAlgebra (Fin I.events.length)),
            σ.subst.liftFree (l.foldr MVAlgebra.mvInf MVAlgebra.mvOne) =
              (l.map σ.subst.liftFree).foldr MVAlgebra.mvInf MVAlgebra.mvOne := fun l ↦ by
          induction l with
          | nil => exact σ.subst.liftFree.map_mvOne
          | cons a l ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons,
              σ.subst.liftFree.map_mvInf, ih]
        rw [← (MVAlgebra.FreeMVAlgebra.polyFilter _).quotientMk_eq_one_iff, hconj, hfold_map,
          List.map_map]
        refine hfold_one _ fun a ha ↦ ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have hsub := I.events_sub p hp
        have hm_out : ∀ X : ModalForm, (∀ φ ∈ modalEvents X, φ ∈ I.events) →
            ∀ ψ ∈ modalEvents (outerSubst σ.subst.toFun X), ψ ∈ σ.target := fun X hX ψ hψ ↦
          List.mem_toFinset.mp (modalEvents_outerSubst_subset
            (fun γ hγ χ hχ ↦ List.mem_toFinset.mpr
              (σ.subst.mapsTo γ (List.mem_toFinset.mp hγ) χ hχ))
            (fun γ hγ ↦ List.mem_toFinset.mpr (hX γ hγ)) hψ)
        have hqq := (fp_isTheorem_equiv_iff_quotientMk_eq (hm_out p.1 hsub.1)
          (hm_out p.2 hsub.2)).mp (σ.unifies p hp)
        have hm1 : (translateBulletFin I.events p.1).map I.events.get = p.1 :=
          (map_get_translateBulletFin I.events p.1 hsub.1).trans (translateBullet_eq_self p.1)
        have hm2 : (translateBulletFin I.events p.2).map I.events.get = p.2 :=
          (map_get_translateBulletFin I.events p.2 hsub.2).trans (translateBullet_eq_self p.2)
        have hmk1 : (MVAlgebra.FreeMVAlgebra.polyFilter
              (eventsCoherentSetCube σ.target)).quotientMk
            (σ.subst.liftFree (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin I.events p.1))) =
            (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube σ.target)).quotientMk
              (σ.subst.liftFree (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin I.events p.2))) :=
          by rw [ProbSubst.liftFree_mk_eq, ProbSubst.liftFree_mk_eq, hm1, hm2]; exact hqq
        dsimp only [Function.comp_apply]
        rw [show MVAlgebra.FreeMVAlgebra.mk (MVTerm.equiv (translateBulletFin I.events p.1)
              (translateBulletFin I.events p.2)) =
            MVAlgebra.mvMul
              (MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin I.events p.1))
                (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin I.events p.2)))
              (MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin I.events p.2))
                (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin I.events p.1))) from rfl,
          σ.subst.liftFree.map_mvMul, σ.subst.liftFree.map_mvImp, σ.subst.liftFree.map_mvImp,
          MVAlgebra.Filter.quotientMk_mvMul, MVAlgebra.Filter.quotientMk_mvImp,
          MVAlgebra.Filter.quotientMk_mvImp, hmk1, MVAlgebra.mvImp_self, MVAlgebra.mvMul_one])

@[simp] theorem hσBase_quotientMk {I : SymbProbUnifProblem} (σ : SymbProbUnifier I)
    (f : MVAlgebra.FreeMVAlgebra (Fin I.events.length)) :
    hσBase σ ((MVAlgebra.FreeMVAlgebra.polyFilter (algOfSymb I).problemSet).quotientMk f) =
      (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube σ.target)).quotientMk
        (σ.subst.liftFree f) := rfl

/-- Algebraic probabilistic unifier for `algOfSymb I` associated to a symbolic probabilistic
unifier `σ : SymbProbUnifier I`. -/
noncomputable def algUnifOfSymb.{u} {I : SymbProbUnifProblem} (σ : SymbProbUnifier I) :
    AlgProbUnifier.{u} (algOfSymb I) where
  codomain := ULift.{u} (freeQuotient σ.target.length (eventsCoherentSetCube σ.target))
  instMV := inferInstance
  coherent := (isCoherentMV_congr (mvEquivULift.{u} _)).mp
    (isCoherentMV_eventsQuotient σ.target)
  hom := (mvEquivULift.{u} _).toMVHom.comp (hσBase σ)

/-- Definitional unfolding of the codomain of `algUnifOfSymb`. -/
theorem algUnifOfSymb_codomain_def.{u} {I : SymbProbUnifProblem} (σ : SymbProbUnifier I) :
    (algUnifOfSymb.{u} σ).codomain =
      ULift.{u} (freeQuotient σ.target.length (eventsCoherentSetCube σ.target)) := rfl

/-- Evaluation of `(algUnifOfSymb σ).hom`. -/
theorem algUnifOfSymb_hom_apply.{u} {I : SymbProbUnifProblem} (σ : SymbProbUnifier I)
    (q : (algOfSymb I).algebra) :
    (algUnifOfSymb.{u} σ).hom q = ULift.up (hσBase σ q) := rfl

/-- Every `freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)` is projective in `MV`. -/
theorem isProjectiveMV_eventsQuotient (𝒯 : List EventForm) :
    MVAlgebra.IsProjectiveMV (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) :=
  (corProjProp (isCoherentMV_eventsQuotient 𝒯)).1

/-- Homomorphic section lift `Free(F.events) → Free(𝒯)` induced by an algebraic unifier
`h : AlgProbUnifier.{u} F` and an isomorphism `lam : h.codomain ≃_MV Free(𝒯)/𝒞_𝒯`. -/
noncomputable def algSectionLift.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F)
    (𝒯 : List EventForm)
    (lam : @MVEquiv h.codomain (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) h.instMV _) :
    MVHom (MVAlgebra.FreeMVAlgebra (Fin F.events.length))
      (MVAlgebra.FreeMVAlgebra (Fin 𝒯.length)) :=
  let _ := h.instMV
  let Q𝒯 := freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)
  let j := (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMkHom
  let hj := (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMkHom_surjective
  let iSec : MVHom Q𝒯 (MVAlgebra.FreeMVAlgebra (Fin 𝒯.length)) :=
    (Classical.indefiniteDescription _ (MVAlgebra.IsProjectiveMV.lift_univ
      (isProjectiveMV_eventsQuotient 𝒯) (MVHom.id Q𝒯) j hj)).1
  let μF := (MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMkHom
  iSec.comp (lam.toMVHom.comp (h.hom.comp μF))

private lemma quotientMk_algSectionLift.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F)
    (𝒯 : List EventForm)
    (lam : @MVEquiv h.codomain (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) h.instMV _)
    (f : MVAlgebra.FreeMVAlgebra (Fin F.events.length)) :
    let _ := h.instMV
    (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMk
        (algSectionLift F h 𝒯 lam f) =
      lam.toMVHom (h.hom ((MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk f)) := by
  let _ := h.instMV
  let Q𝒯 := freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)
  let j := (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMkHom
  let hj := (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMkHom_surjective
  have hji : j.comp (Classical.indefiniteDescription _ (MVAlgebra.IsProjectiveMV.lift_univ
      (isProjectiveMV_eventsQuotient 𝒯) (MVHom.id Q𝒯) j hj)).1 = MVHom.id Q𝒯 :=
    (Classical.indefiniteDescription _ (MVAlgebra.IsProjectiveMV.lift_univ
      (isProjectiveMV_eventsQuotient 𝒯) (MVHom.id Q𝒯) j hj)).2
  change (j.comp (Classical.indefiniteDescription _ _).1)
    (lam.toMVHom (h.hom ((MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk f))) = _
  rw [hji, MVHom.id_apply]

/-- Underlying event-substitution map `EventForm → ModalForm` associated to an algebraic unifier
`h` and an isomorphism `lam : h.codomain ≃_MV Free(𝒯)/𝒞_𝒯`. -/
noncomputable def symbUnifFun.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F)
    (𝒯 : List EventForm)
    (lam : @MVEquiv h.codomain (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) h.instMV _) :
    EventForm → ModalForm :=
  fun φ ↦
    if hmem : φ ∈ F.events then
      let k : Fin F.events.length := ⟨F.events.idxOf φ, List.idxOf_lt_length_iff.mpr hmem⟩
      (Classical.indefiniteDescription _ (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin 𝒯.length)
        (algSectionLift F h 𝒯 lam (MVAlgebra.FreeMVAlgebra.var k)))).1.map 𝒯.get
    else P φ

private lemma liftFree_symbUnifFun.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F)
    {𝒯 : List EventForm} (h𝒯 : 𝒯.Nodup)
    (lam : @MVEquiv h.codomain (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) h.instMV _) :
    MVAlgebra.FreeMVAlgebra.lift (fun k ↦ MVAlgebra.FreeMVAlgebra.mk
        (translateBulletFin 𝒯 (symbUnifFun F h 𝒯 lam (F.events.get k)))) =
      algSectionLift F h 𝒯 lam := by
  apply MVAlgebra.FreeMVAlgebra.ext_hom; intro k
  rw [MVAlgebra.FreeMVAlgebra.lift_var]
  have hmem : F.events.get k ∈ F.events := List.get_mem _ _
  have hidx : (⟨F.events.idxOf (F.events.get k),
      List.idxOf_lt_length_iff.mpr hmem⟩ : Fin F.events.length) = k := by
    refine Fin.ext ?_; dsimp only; rw [List.get_eq_getElem]; exact F.nodup.idxOf_getElem k.1 k.2
  have hfun : symbUnifFun F h 𝒯 lam (F.events.get k) =
      (Classical.indefiniteDescription _ (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin 𝒯.length)
        (algSectionLift F h 𝒯 lam (MVAlgebra.FreeMVAlgebra.var k)))).1.map 𝒯.get := by
    dsimp only [symbUnifFun]; simp only [hmem, ↓reduceDIte]
    exact congrArg (fun k' : Fin F.events.length ↦
      (Classical.indefiniteDescription _ (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin 𝒯.length)
        (algSectionLift F h 𝒯 lam (MVAlgebra.FreeMVAlgebra.var k')))).1.map 𝒯.get) hidx
  rw [hfun, translateBulletFin_map_get h𝒯]
  exact (Classical.indefiniteDescription _ (MVAlgebra.FreeMVAlgebra.mk_surjective (Fin 𝒯.length)
    (algSectionLift F h 𝒯 lam (MVAlgebra.FreeMVAlgebra.var k)))).2

/-- Probabilistic substitution `ProbSubst F.events 𝒯` extracted from an algebraic unifier
`h : AlgProbUnifier.{u} F` and an isomorphism `lam : h.codomain ≃_MV Free(𝒯)/𝒞_𝒯`. -/
noncomputable def symbUnifOfAlgSubst.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F)
    {𝒯 : List EventForm} (h𝒯 : 𝒯.Nodup)
    (lam : @MVEquiv h.codomain (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) h.instMV _) :
    ProbSubst F.events 𝒯 where
  toFun := symbUnifFun F h 𝒯 lam
  mapsTo φ hφ ψ hψ := by
    dsimp only [symbUnifFun] at hψ; simp only [hφ, ↓reduceDIte] at hψ
    exact modalEvents_map_get_subset 𝒯 _ ψ hψ
  isProbSubst Φ Ψ hΦ hΨ hfp := by
    let _ := h.instMV
    have hmΦ : ∀ φ ∈ modalEvents Φ, φ ∈ F.events := fun φ hφ ↦ List.mem_toFinset.mp (hΦ hφ)
    have hmΨ : ∀ φ ∈ modalEvents Ψ, φ ∈ F.events := fun φ hφ ↦ List.mem_toFinset.mp (hΨ hφ)
    have hqc := (fp_isTheorem_equiv_iff_quotientMk_eq hmΦ hmΨ).mp hfp
    have hqF : (MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin F.events Φ)) =
        (MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin F.events Ψ)) :=
      congrArg (MVAlgebra.FreeMVAlgebra.polyQuotientMapOfSubset Set.inter_subset_left) hqc
    have hq_lift (X : ModalForm) (hX : ∀ φ ∈ modalEvents X, φ ∈ F.events) :
        (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMk
            (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin 𝒯
              (outerSubst (symbUnifFun F h 𝒯 lam) X))) =
          lam.toMVHom (h.hom ((MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk
            (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin F.events X)))) := by
      have hm := map_get_translateBulletFin F.events X hX
      rw [translateBullet_eq_self] at hm
      have heq : (X.bind (symbUnifFun F h 𝒯 lam)) =
          (translateBulletFin F.events X).bind fun k ↦ symbUnifFun F h 𝒯 lam (F.events.get k) := by
        conv_lhs => rw [← hm, MVTerm.map_eq_bind, mvTerm_bind_bind]
        rfl
      rw [← quotientMk_algSectionLift F h 𝒯 lam, ← liftFree_symbUnifFun F h h𝒯 lam,
        MVAlgebra.FreeMVAlgebra.lift_mk, outerSubst_def, heq, translateBulletFin_bind,
        freeMV_mk_bind]
    have hq_eq : (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin 𝒯
            (outerSubst (symbUnifFun F h 𝒯 lam) Φ))) =
        (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin 𝒯
            (outerSubst (symbUnifFun F h 𝒯 lam) Ψ))) := by
      rw [hq_lift Φ hmΦ, hq_lift Ψ hmΨ, hqF]
    have hdst : ∀ X : ModalForm, (∀ φ ∈ modalEvents X, φ ∈ F.events) →
        ∀ ψ ∈ modalEvents (outerSubst (symbUnifFun F h 𝒯 lam) X), ψ ∈ 𝒯 := fun X hX ψ hψ ↦
      List.mem_toFinset.mp (modalEvents_outerSubst_subset
        (fun γ hγ χ hχ ↦ by
          dsimp only [symbUnifFun] at hχ
          simp only [List.mem_toFinset.mp hγ, ↓reduceDIte] at hχ
          exact List.mem_toFinset.mpr (modalEvents_map_get_subset 𝒯 _ χ hχ))
        (fun γ hγ ↦ List.mem_toFinset.mpr (hX γ hγ)) hψ)
    exact (fp_isTheorem_equiv_iff_quotientMk_eq (hdst Φ hmΦ) (hdst Ψ hmΨ)).mpr hq_eq

/-- Coherent-quotient class of `(symbUnifOfAlgSubst F h h𝒯 lam).liftFree f` equals
`lam (h.hom [f])`. -/
theorem quotientMk_liftFree_symbUnifOfAlgSubst.{u} (F : AlgProbUnifProblem)
    (h : AlgProbUnifier.{u} F) {𝒯 : List EventForm} (h𝒯 : 𝒯.Nodup)
    (lam : @MVEquiv h.codomain (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) h.instMV _)
    (f : MVAlgebra.FreeMVAlgebra (Fin F.events.length)) :
    let _ := h.instMV
    (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMk
        ((symbUnifOfAlgSubst F h h𝒯 lam).liftFree f) =
      lam.toMVHom (h.hom ((MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk f)) := by
  change (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMk
    (MVAlgebra.FreeMVAlgebra.lift (fun k ↦ MVAlgebra.FreeMVAlgebra.mk
      (translateBulletFin 𝒯 (symbUnifFun F h 𝒯 lam (F.events.get k)))) f) = _
  rw [liftFree_symbUnifFun F h h𝒯 lam, quotientMk_algSectionLift]

/-- Symbolic probabilistic unifier for `symbOfAlg F` built from an algebraic unifier
`h : AlgProbUnifier.{u} F` and an explicit realization `lam : h.codomain ≃_MV Free(𝒯)/𝒞_𝒯`. -/
noncomputable def symbUnifOfAlgWith.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F)
    (𝒯 : List EventForm) (h𝒯 : 𝒯.Nodup)
    (lam : @MVEquiv h.codomain (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) h.instMV _) :
    SymbProbUnifier (symbOfAlg F) where
  target := 𝒯
  targetNodup := h𝒯
  subst := symbUnifOfAlgSubst F h h𝒯 lam
  unifies q hq := by
    let _ := h.instMV
    rw [symbOfAlg_eqs] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    let δ := symbUnifOfAlgSubst F h h𝒯 lam
    have hμ_eq : (MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk p.1) =
        (MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk p.2) := by
      rw [MVAlgebra.Filter.quotientMk_eq_iff, MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff,
        MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff]
      have hmem_pres : ∀ β ∈ F.problemSet, p.1.eval β = p.2.eval β := fun β hβ ↦ by
        have hb2 : β ∈ F.presPolyhedron := hβ.2
        rw [AlgProbUnifProblem.presPolyhedron_def, MVTerm.mem_oneset_iff,
          AlgProbUnifProblem.presTerm_def, MVTerm.eval_conjList] at hb2
        exact (MVTerm.eval_equiv_eq_one_iff _ _ _).mp
          (hb2 (MVTerm.equiv p.1 p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩))
      refine ⟨fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩ <;>
      · rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, MVAlgebra.FreeMVAlgebra.evalCube_def,
          MVAlgebra.FreeMVAlgebra.eval_mvImp, MVAlgebra.FreeMVAlgebra.eval_mk,
          MVAlgebra.FreeMVAlgebra.eval_mk, hmem_pres β hβ, MVAlgebra.mvImp_self]
    have hj_eq : (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMk
          (δ.liftFree (MVAlgebra.FreeMVAlgebra.mk p.1)) =
        (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube 𝒯)).quotientMk
          (δ.liftFree (MVAlgebra.FreeMVAlgebra.mk p.2)) := by
      rw [quotientMk_liftFree_symbUnifOfAlgSubst, quotientMk_liftFree_symbUnifOfAlgSubst, hμ_eq]
    rw [ProbSubst.liftFree_mk_eq, ProbSubst.liftFree_mk_eq] at hj_eq
    have hdst : ∀ t : MVTerm (Fin F.events.length),
        ∀ ψ ∈ modalEvents (outerSubst δ.toFun (t.map F.events.get)), ψ ∈ 𝒯 := fun t ψ hψ ↦
      List.mem_toFinset.mp (modalEvents_outerSubst_subset
        (fun γ hγ χ hχ ↦ List.mem_toFinset.mpr (δ.mapsTo γ (List.mem_toFinset.mp hγ) χ hχ))
        (fun γ hγ ↦ List.mem_toFinset.mpr (modalEvents_map_get_subset F.events t γ hγ)) hψ)
    exact (fp_isTheorem_equiv_iff_quotientMk_eq (hdst p.1) (hdst p.2)).mpr hj_eq

@[simp] theorem symbUnifOfAlgWith_target.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F)
    (𝒯 : List EventForm) (h𝒯 : 𝒯.Nodup)
    (lam : @MVEquiv h.codomain (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) h.instMV _) :
    (symbUnifOfAlgWith F h 𝒯 h𝒯 lam).target = 𝒯 := rfl

@[simp] theorem symbUnifOfAlgWith_subst.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F)
    (𝒯 : List EventForm) (h𝒯 : 𝒯.Nodup)
    (lam : @MVEquiv h.codomain (freeQuotient 𝒯.length (eventsCoherentSetCube 𝒯)) h.instMV _) :
    (symbUnifOfAlgWith F h 𝒯 h𝒯 lam).subst = symbUnifOfAlgSubst F h h𝒯 lam := rfl

/-- Symbolic probabilistic unifier for `symbOfAlg F` associated to an algebraic probabilistic
unifier `h : AlgProbUnifier.{u} F`. -/
noncomputable def symbUnifOfAlg.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F) :
    SymbProbUnifier (symbOfAlg F) :=
  let hw := (@isCoherentMV_iff_exists_events h.codomain h.instMV).mp h.coherent
  let 𝒯 := hw.choose
  let h𝒯 : 𝒯.Nodup := hw.choose_spec.1
  let lam := Classical.choice hw.choose_spec.2
  symbUnifOfAlgWith F h 𝒯 h𝒯 lam

/-- Definitional unfolding of `symbUnifOfAlg`. -/
theorem symbUnifOfAlg_def.{u} (F : AlgProbUnifProblem) (h : AlgProbUnifier.{u} F) :
    symbUnifOfAlg F h =
      let hw := (@isCoherentMV_iff_exists_events h.codomain h.instMV).mp h.coherent
      symbUnifOfAlgWith F h hw.choose hw.choose_spec.1 (Classical.choice hw.choose_spec.2) :=
  rfl

end Translations

end Papers.arxiv_2303_06963
