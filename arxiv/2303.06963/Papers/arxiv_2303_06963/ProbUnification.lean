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

public import Papers.arxiv_2303_06963.ProbUnifTranslations

/-!
# Section 6.2 (Part 2): Probabilistic Ghilardi Theorem and Unification Types

Formalizes the remainder of Section 6.2 and the unification-type definitions of Section 6 of
Flaminio and Ugolini (*Encoding de Finetti's coherence within Łukasiewicz logic and MV-algebras*,
`arXiv:2303.06963`):
- Symbolic and algebraic roundtrip general-equivalence lemmas (`algUnifOfSymb_symbUnifOfAlg_equiv`,
  `algUnifOfSymb_symbUnifOfAlg_alg_equiv`, `algUnifOfSymb_symbUnifOfAlg_poset_eq`, and
  `symbUnifOfAlg_algOfSymb_equiv`).
- Order-preservation equivalence `algUnifOfSymb_le_iff`.
- Probabilistic Ghilardi order-isomorphism `thmProbUnifGhilardi`
  (`SymbUnifPoset I ≃o AlgUnifPoset (algOfSymb I)`) and equisolvability
  `nonempty_symbProbUnifier_iff_nonempty_algProbUnifier`.
- Unification types `UnificationType`, `IsCompleteMaxPoset`, `posetUnificationType`, invariance
  under order-isomorphism `posetUnificationType_of_orderIso`, `symbolicUnificationType`,
  `algebraicUnificationType`, and coincidence `thmUnificationType`.

## Main declarations

- `Papers.arxiv_2303_06963.unifForSymbOfAlgOfSymb`,
  `Papers.arxiv_2303_06963.algUnifForAlgOfSymbOfAlg`
- `Papers.arxiv_2303_06963.algUnifOfSymb_symbUnifOfAlg_equiv`
- `Papers.arxiv_2303_06963.algUnifOfSymb_symbUnifOfAlg_alg_equiv`
- `Papers.arxiv_2303_06963.symbUnifOfAlg_algOfSymb_equiv`
- `Papers.arxiv_2303_06963.algUnifOfSymb_le_iff`
- `Papers.arxiv_2303_06963.thmProbUnifGhilardi`
- `Papers.arxiv_2303_06963.nonempty_symbProbUnifier_iff_nonempty_algProbUnifier`
- `Papers.arxiv_2303_06963.UnificationType`, `Papers.arxiv_2303_06963.IsCompleteMaxPoset`,
  `Papers.arxiv_2303_06963.posetUnificationType`
- `Papers.arxiv_2303_06963.posetUnificationType_nat_eq_nullary`
- `Papers.arxiv_2303_06963.symbolicUnificationType`,
  `Papers.arxiv_2303_06963.algebraicUnificationType`
- `Papers.arxiv_2303_06963.thmUnificationType`

## Source correspondence

- Section 6 unification-type preliminaries (`main.tex:1000-1008, 1324`) — `UnificationType`,
  `IsCompleteMaxPoset`, `posetUnificationType`, `posetUnificationType_nat_eq_nullary`,
  `posetUnificationType_of_orderIso`, `worstUnificationType`, `symbolicUnificationType`,
  `algebraicUnificationType`
- Lemma 6.10 (, `main.tex:1243-1275`) — `unifForSymbOfAlgOfSymb`,
  `algUnifForAlgOfSymbOfAlg`, `algUnifOfSymb_symbUnifOfAlg_equiv`,
  `algUnifOfSymb_symbUnifOfAlg_alg_equiv`, `algUnifOfSymb_symbUnifOfAlg_poset_eq`,
  `symbUnifOfAlg_algOfSymb_equiv`
- Lemma 6.11 (, `main.tex:1278-1316`) — `algUnifOfSymb_le_iff`
- Theorem 6.12 (, `main.tex:1318-1323`) — `thmProbUnifGhilardi`,
  `nonempty_symbProbUnifier_iff_nonempty_algProbUnifier`
- Theorem 6.13 (, `main.tex:1325-1332`) — `thmUnificationType`

## Formalization Notes

- Item 3 of `README.md#formalization-notes` (`main.tex:1004`): the introductory prose
  classifies a unifier poset without requiring solvability (`Nonempty U`) or cofinality of maximal
  elements (`IsCompleteMaxPoset U`). Without maximal-element cofinality, any nonempty poset having
  no maximal elements — such as `(ℕ, ≤)` (`posetUnificationType_nat_eq_nullary`) or the border
  unification poset in `NullaryType.lean` — has `{m | IsMax m} = ∅`, which is finite, and would be
  classified as finitary rather than nullary; `posetUnificationType` incorporates solvability and
  `IsCompleteMaxPoset U` following Ghilardi (1997).
-/

public section

namespace Papers.arxiv_2303_06963

section GhilardiEquivalence

/-- Reindex a symbolic unifier of `symbOfAlg (algOfSymb I)` along `symbOfAlg (algOfSymb I) = I`. -/
@[expose] noncomputable def unifForSymbOfAlgOfSymb {I : SymbProbUnifProblem}
    (σ : SymbProbUnifier (symbOfAlg (algOfSymb I))) : SymbProbUnifier I where
  target := σ.target
  targetNodup := σ.targetNodup
  subst := σ.subst
  unifies p hp := by
    have hp' : p ∈ (symbOfAlg (algOfSymb I)).eqs := (symbOfAlg_algOfSymb I).symm ▸ hp
    exact σ.unifies p hp'

@[simp] theorem unifForSymbOfAlgOfSymb_target {I : SymbProbUnifProblem}
    (σ : SymbProbUnifier (symbOfAlg (algOfSymb I))) :
    (unifForSymbOfAlgOfSymb σ).target = σ.target := rfl

@[simp] theorem unifForSymbOfAlgOfSymb_subst {I : SymbProbUnifProblem}
    (σ : SymbProbUnifier (symbOfAlg (algOfSymb I))) :
    (unifForSymbOfAlgOfSymb σ).subst = σ.subst := rfl

/-- For any algebraic unifier `h` of `algOfSymb I`, `h` and
`algUnifOfSymb (unifForSymbOfAlgOfSymb (symbUnifOfAlg (algOfSymb I) h))` are equally general. -/
theorem algUnifOfSymb_symbUnifOfAlg_equiv.{u} {I : SymbProbUnifProblem}
    (h : AlgProbUnifier.{u} (algOfSymb I)) :
    let σ := unifForSymbOfAlgOfSymb (symbUnifOfAlg (algOfSymb I) h)
    h ≤ algUnifOfSymb.{u} σ ∧ algUnifOfSymb.{u} σ ≤ h := by
  intro σ
  let hw := (@isCoherentMV_iff_exists_events h.codomain h.instMV).mp h.coherent
  let 𝒯 := hw.choose
  let h𝒯 : 𝒯.Nodup := hw.choose_spec.1
  let lam := Classical.choice hw.choose_spec.2
  let _ := h.instMV
  let _ := (algUnifOfSymb.{u} σ).instMV
  have hcomp : ∀ f : MVAlgebra.FreeMVAlgebra (Fin I.events.length),
      hσBase σ ((MVAlgebra.FreeMVAlgebra.polyFilter (algOfSymb I).problemSet).quotientMk f) =
        lam.toMVHom (h.hom ((MVAlgebra.FreeMVAlgebra.polyFilter
          (algOfSymb I).problemSet).quotientMk f)) := fun f ↦ by
    rw [hσBase_quotientMk]
    exact quotientMk_liftFree_symbUnifOfAlgSubst (algOfSymb I) h h𝒯 lam f
  let E := lam.trans (mvEquivULift.{u} _)
  have hlam : E.toMVHom.comp h.hom = (algUnifOfSymb.{u} σ).hom := by
    refine DFunLike.ext _ _ fun q ↦ ?_
    induction q using MVAlgebra.Filter.quotient_induction_on with | _ f =>
    change ULift.up (lam (h.hom _)) = ULift.up (hσBase σ _)
    exact congrArg ULift.up (hcomp f).symm
  refine ⟨⟨E.symm.toMVHom, ?_⟩, ⟨E.toMVHom, hlam⟩⟩
  refine DFunLike.ext _ _ fun q ↦ ?_
  rw [← hlam]
  exact E.symm_apply_apply (h.hom q)

/-- Equality of problem sets `(algOfSymb (symbOfAlg F)).problemSet = F.problemSet` along the
problem-level roundtrip `algOfSymb_symbOfAlg`. -/
theorem algOfSymb_symbOfAlg_problemSet (F : AlgProbUnifProblem) :
    (algOfSymb (symbOfAlg F)).problemSet = F.problemSet := by
  have hpres : (algOfSymb (symbOfAlg F)).pres = F.pres := by
    simp only [algOfSymb_pres, symbOfAlg_eqs, symbOfAlg_events, List.map_map]
    exact List.map_id'' (fun p ↦ Prod.ext (translateBulletFin_map_get F.nodup p.1)
      (translateBulletFin_map_get F.nodup p.2)) F.pres
  have h1 : (algOfSymb (symbOfAlg F)).problemSet =
      eventsCoherentSetCube F.events ∩
        (MVTerm.conjList
          ((algOfSymb (symbOfAlg F)).pres.map fun p ↦ MVTerm.equiv p.1 p.2)).oneset :=
    ((algOfSymb (symbOfAlg F)).problemSet_def).trans
      (congrArg (eventsCoherentSetCube F.events ∩ ·)
        (((algOfSymb (symbOfAlg F)).presPolyhedron_def).trans
          (congrArg MVTerm.oneset (algOfSymb (symbOfAlg F)).presTerm_def)))
  have h2 : F.problemSet =
      eventsCoherentSetCube F.events ∩
        (MVTerm.conjList (F.pres.map fun p ↦ MVTerm.equiv p.1 p.2)).oneset :=
    F.problemSet_def.trans
      (congrArg (eventsCoherentSetCube F.events ∩ ·)
        (F.presPolyhedron_def.trans (congrArg MVTerm.oneset F.presTerm_def)))
  let setOf (ps : List (MVTerm (Fin F.events.length) × MVTerm (Fin F.events.length))) :=
    eventsCoherentSetCube F.events ∩ (MVTerm.conjList (ps.map fun p ↦ MVTerm.equiv p.1 p.2)).oneset
  exact h1.trans ((congrArg setOf hpres).trans h2.symm)

/-- Reindex an algebraic probabilistic unifier of `algOfSymb (symbOfAlg F)` along
`algOfSymb (symbOfAlg F) = F`. -/
@[expose] noncomputable def algUnifForAlgOfSymbOfAlg.{u} {F : AlgProbUnifProblem}
    (h : AlgProbUnifier.{u} (algOfSymb (symbOfAlg F))) : AlgProbUnifier.{u} F where
  codomain := h.codomain
  instMV := h.instMV
  coherent := h.coherent
  hom :=
    let _ := h.instMV
    h.hom.comp (MVAlgebra.FreeMVAlgebra.polyQuotientMapOfSubset
      (algOfSymb_symbOfAlg_problemSet F).le)

@[simp] theorem algUnifForAlgOfSymbOfAlg_codomain.{u} {F : AlgProbUnifProblem}
    (h : AlgProbUnifier.{u} (algOfSymb (symbOfAlg F))) :
    (algUnifForAlgOfSymbOfAlg.{u} h).codomain = h.codomain := rfl

@[simp] theorem algUnifForAlgOfSymbOfAlg_instMV.{u} {F : AlgProbUnifProblem}
    (h : AlgProbUnifier.{u} (algOfSymb (symbOfAlg F))) :
    (algUnifForAlgOfSymbOfAlg.{u} h).instMV = h.instMV := rfl

/-- For any algebraic probabilistic unification problem `F` and algebraic unifier `k` of `F`, `k`
and `algUnifForAlgOfSymbOfAlg (algUnifOfSymb (symbUnifOfAlg F k))` are equally general in the
preorder on `AlgProbUnifier F`. -/
theorem algUnifOfSymb_symbUnifOfAlg_alg_equiv.{u} {F : AlgProbUnifProblem}
    (k : AlgProbUnifier.{u} F) :
    let k' : AlgProbUnifier.{u} F :=
      algUnifForAlgOfSymbOfAlg.{u} (algUnifOfSymb.{u} (symbUnifOfAlg F k))
    k ≤ k' ∧ k' ≤ k := by
  intro k'
  let σ := symbUnifOfAlg F k
  let hw := (@isCoherentMV_iff_exists_events k.codomain k.instMV).mp k.coherent
  let 𝒯 := hw.choose
  let h𝒯 : 𝒯.Nodup := hw.choose_spec.1
  let lam := Classical.choice hw.choose_spec.2
  let _ := k.instMV
  let _ := k'.instMV
  have hcomp : ∀ f : MVAlgebra.FreeMVAlgebra (Fin F.events.length),
      hσBase σ ((MVAlgebra.FreeMVAlgebra.polyFilter
          (algOfSymb (symbOfAlg F)).problemSet).quotientMk f) =
        lam.toMVHom (k.hom ((MVAlgebra.FreeMVAlgebra.polyFilter F.problemSet).quotientMk f)) :=
    fun f ↦
      (hσBase_quotientMk σ f).trans (quotientMk_liftFree_symbUnifOfAlgSubst F k h𝒯 lam f)
  let E := lam.trans (mvEquivULift.{u} _)
  have hlam : E.toMVHom.comp k.hom = k'.hom := by
    refine DFunLike.ext _ _ fun q ↦ ?_
    induction q using MVAlgebra.Filter.quotient_induction_on with | _ f =>
    change ULift.up (lam (k.hom _)) = ULift.up (hσBase σ _)
    exact congrArg ULift.up (hcomp f).symm
  refine ⟨⟨E.symm.toMVHom, ?_⟩, ⟨E.toMVHom, hlam⟩⟩
  refine DFunLike.ext _ _ fun q ↦ ?_
  rw [← hlam]
  exact E.symm_apply_apply (k.hom q)

/-- For any algebraic probabilistic unification problem `F` and algebraic unifier `k` of `F`, `k`
and `algUnifForAlgOfSymbOfAlg (algUnifOfSymb (symbUnifOfAlg F k))` represent the same element of
`AlgUnifPoset F`. -/
theorem algUnifOfSymb_symbUnifOfAlg_poset_eq.{u} {F : AlgProbUnifProblem}
    (k : AlgProbUnifier.{u} F) :
    toAntisymmetrization (· ≤ ·)
        (algUnifForAlgOfSymbOfAlg.{u} (algUnifOfSymb.{u} (symbUnifOfAlg F k))) =
      toAntisymmetrization (· ≤ ·) k := by
  have heq := algUnifOfSymb_symbUnifOfAlg_alg_equiv.{u} k
  exact le_antisymm
    (toAntisymmetrization_le_toAntisymmetrization_iff.mpr heq.2)
    (toAntisymmetrization_le_toAntisymmetrization_iff.mpr heq.1)

private noncomputable def tautAlgProb (es : List EventForm) (hnd : es.Nodup) :
    AlgProbUnifProblem where
  events := es
  nodup := hnd
  pres := []

private theorem tautAlgProb_problemSet (es : List EventForm) (hnd : es.Nodup) :
    (tautAlgProb es hnd).problemSet = eventsCoherentSetCube es := by
  change eventsCoherentSetCube (tautAlgProb es hnd).events ∩
      (tautAlgProb es hnd).presPolyhedron = _
  have hp : (tautAlgProb es hnd).presPolyhedron = Set.univ := by
    rw [AlgProbUnifProblem.presPolyhedron_def, AlgProbUnifProblem.presTerm_def]
    change (MVTerm.conjList ([] : List _)).oneset = Set.univ
    rw [MVTerm.conjList_nil, MVTerm.oneset_def]
    exact MVAlgebra.FreeMVAlgebra.oneset_mvOne _
  rw [hp, Set.inter_univ]; rfl

/-- Order preservation of `algUnifOfSymb`: for symbolic unifiers `σ, ρ` of `I`, `σ ≤ ρ` if and
only if `algUnifOfSymb σ ≤ algUnifOfSymb ρ`. -/
theorem algUnifOfSymb_le_iff.{u} {I : SymbProbUnifProblem} {σ ρ : SymbProbUnifier I} :
    σ ≤ ρ ↔ algUnifOfSymb.{u} σ ≤ algUnifOfSymb.{u} ρ := by
  let _ := (algUnifOfSymb.{u} σ).instMV
  let _ := (algUnifOfSymb.{u} ρ).instMV
  constructor
  · rintro ⟨δ, hδ⟩
    let k := δ.quotientHom ρ.targetNodup
    let eσ := mvEquivULift.{u} (freeQuotient σ.target.length (eventsCoherentSetCube σ.target))
    let eρ := mvEquivULift.{u} (freeQuotient ρ.target.length (eventsCoherentSetCube ρ.target))
    let kLift : MVHom (algUnifOfSymb.{u} ρ).codomain (algUnifOfSymb.{u} σ).codomain :=
      eσ.toMVHom.comp (k.comp eρ.symm.toMVHom)
    have hkBase : k.comp (hσBase ρ) = hσBase σ := by
      let πI := (MVAlgebra.FreeMVAlgebra.polyFilter (algOfSymb I).problemSet).quotientMkHom
      have hcomp : (k.comp (hσBase ρ)).comp πI = (hσBase σ).comp πI :=
        MVAlgebra.FreeMVAlgebra.ext_hom fun i ↦ by
          let i' : Fin I.events.length := i
          have hi : I.events.get i' ∈ I.events := List.get_mem _ _
          have hm1 : ∀ ψ ∈ modalEvents (σ.subst.toFun (I.events.get i')), ψ ∈ σ.target :=
            σ.subst.mapsTo _ hi
          have hm2 : ∀ ψ ∈ modalEvents (outerSubst δ.toFun (ρ.subst.toFun (I.events.get i'))),
              ψ ∈ σ.target := fun ψ hψ ↦
            List.mem_toFinset.mp (modalEvents_outerSubst_subset
              (fun γ hγ χ hχ ↦ List.mem_toFinset.mpr
                (δ.mapsTo γ (List.mem_toFinset.mp hγ) χ hχ))
              (fun γ hγ ↦ List.mem_toFinset.mpr (ρ.subst.mapsTo _ hi γ hγ)) hψ)
          have hq := (fp_isTheorem_equiv_iff_quotientMk_eq hm1 hm2).mp (hδ (I.events.get i') hi)
          change (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube σ.target)).quotientMk
              (δ.liftFree (ρ.subst.liftFree (MVAlgebra.FreeMVAlgebra.var i'))) =
            (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube σ.target)).quotientMk
              (σ.subst.liftFree (MVAlgebra.FreeMVAlgebra.var i'))
          rw [ProbSubst.liftFree_var, ProbSubst.liftFree_var, ProbSubst.liftFree_mk_eq]
          have hmg :
              (translateBulletFin ρ.target (ρ.subst.toFun (I.events.get i'))).map ρ.target.get =
                ρ.subst.toFun (I.events.get i') :=
            (map_get_translateBulletFin ρ.target _ (ρ.subst.mapsTo _ hi)).trans
              (translateBullet_eq_self _)
          rw [hmg]; exact hq.symm
      ext q
      induction q using MVAlgebra.Filter.quotient_induction_on with | _ f =>
      exact DFunLike.congr_fun hcomp f
    exact ⟨kLift, DFunLike.ext _ _ fun q ↦ congrArg ULift.up (DFunLike.congr_fun hkBase q)⟩
  · rintro ⟨kLift, hk⟩
    let eσ := mvEquivULift.{u} (freeQuotient σ.target.length (eventsCoherentSetCube σ.target))
    let eρ := mvEquivULift.{u} (freeQuotient ρ.target.length (eventsCoherentSetCube ρ.target))
    let k : MVHom (freeQuotient ρ.target.length (eventsCoherentSetCube ρ.target))
        (freeQuotient σ.target.length (eventsCoherentSetCube σ.target)) :=
      eσ.symm.toMVHom.comp (kLift.comp eρ.toMVHom)
    have hkBase : k.comp (hσBase ρ) = hσBase σ := by
      ext q; have hq := DFunLike.congr_fun hk q
      rw [MVHom.comp_apply, algUnifOfSymb_hom_apply, algUnifOfSymb_hom_apply] at hq
      change eσ.symm (kLift (eρ (hσBase ρ q))) = hσBase σ q
      have hq' : kLift (eρ (hσBase ρ q)) = eσ (hσBase σ q) := hq
      rw [hq', eσ.symm_apply_apply]
    let Fρ := tautAlgProb ρ.target ρ.targetNodup
    let toFree : MVHom Fρ.algebra
        (freeQuotient ρ.target.length (eventsCoherentSetCube ρ.target)) :=
      MVAlgebra.FreeMVAlgebra.polyQuotientMapOfSubset
        (tautAlgProb_problemSet ρ.target ρ.targetNodup).ge
    let uK : AlgProbUnifier.{0} Fρ :=
      { codomain := freeQuotient σ.target.length (eventsCoherentSetCube σ.target)
        instMV := inferInstance
        coherent := isCoherentMV_eventsQuotient σ.target
        hom := k.comp toFree }
    let δ : ProbSubst ρ.target σ.target :=
      symbUnifOfAlgSubst Fρ uK σ.targetNodup (MVEquiv.refl _)
    refine ⟨δ, fun φ hφ ↦ ?_⟩
    have hδ_lift (g : MVAlgebra.FreeMVAlgebra (Fin ρ.target.length)) :
        (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube σ.target)).quotientMk
            (δ.liftFree g) =
          k ((MVAlgebra.FreeMVAlgebra.polyFilter
            (eventsCoherentSetCube ρ.target)).quotientMk g) :=
      quotientMk_liftFree_symbUnifOfAlgSubst Fρ uK σ.targetNodup (MVEquiv.refl _) g
    have hvar := hδ_lift (ρ.subst.liftFree (MVAlgebra.FreeMVAlgebra.var
      ⟨I.events.idxOf φ, List.idxOf_lt_length_iff.mpr hφ⟩))
    have hk_eq := DFunLike.congr_fun hkBase
      ((MVAlgebra.FreeMVAlgebra.polyFilter (algOfSymb I).problemSet).quotientMk
        (MVAlgebra.FreeMVAlgebra.var ⟨I.events.idxOf φ, List.idxOf_lt_length_iff.mpr hφ⟩))
    change k ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube ρ.target)).quotientMk
        (ρ.subst.liftFree (MVAlgebra.FreeMVAlgebra.var
          ⟨I.events.idxOf φ, List.idxOf_lt_length_iff.mpr hφ⟩))) =
      (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube σ.target)).quotientMk
        (σ.subst.liftFree (MVAlgebra.FreeMVAlgebra.var
          ⟨I.events.idxOf φ, List.idxOf_lt_length_iff.mpr hφ⟩)) at hk_eq
    rw [hk_eq] at hvar
    have hget : I.events.get ⟨I.events.idxOf φ, List.idxOf_lt_length_iff.mpr hφ⟩ = φ := by
      simp only [List.get_eq_getElem, List.getElem_idxOf]
    have hleft : δ.liftFree (ρ.subst.liftFree (MVAlgebra.FreeMVAlgebra.var
          ⟨I.events.idxOf φ, List.idxOf_lt_length_iff.mpr hφ⟩)) =
        MVAlgebra.FreeMVAlgebra.mk
          (translateBulletFin σ.target (outerSubst δ.toFun (ρ.subst.toFun φ))) := by
        have h1 : ρ.subst.liftFree (MVAlgebra.FreeMVAlgebra.var
              ⟨I.events.idxOf φ, List.idxOf_lt_length_iff.mpr hφ⟩) =
            MVAlgebra.FreeMVAlgebra.mk (translateBulletFin ρ.target (ρ.subst.toFun φ)) := by
          rw [ProbSubst.liftFree_var, hget]
        rw [h1, ProbSubst.liftFree_mk_eq]
        have hm : (translateBulletFin ρ.target (ρ.subst.toFun φ)).map ρ.target.get =
            ρ.subst.toFun φ :=
          (map_get_translateBulletFin ρ.target _ (ρ.subst.mapsTo φ hφ)).trans
            (translateBullet_eq_self _)
        rw [hm]
    have hright : σ.subst.liftFree (MVAlgebra.FreeMVAlgebra.var
          ⟨I.events.idxOf φ, List.idxOf_lt_length_iff.mpr hφ⟩) =
        MVAlgebra.FreeMVAlgebra.mk (translateBulletFin σ.target (σ.subst.toFun φ)) := by
      rw [ProbSubst.liftFree_var, hget]
    rw [hleft, hright] at hvar
    have hm1 : ∀ ψ ∈ modalEvents (σ.subst.toFun φ), ψ ∈ σ.target := σ.subst.mapsTo φ hφ
    have hm2 : ∀ ψ ∈ modalEvents (outerSubst δ.toFun (ρ.subst.toFun φ)), ψ ∈ σ.target :=
      fun ψ hψ ↦ List.mem_toFinset.mp (modalEvents_outerSubst_subset
        (fun γ hγ χ hχ ↦ List.mem_toFinset.mpr (δ.mapsTo γ (List.mem_toFinset.mp hγ) χ hχ))
        (fun γ hγ ↦ List.mem_toFinset.mpr (ρ.subst.mapsTo φ hφ γ hγ)) hψ)
    exact (fp_isTheorem_equiv_iff_quotientMk_eq hm1 hm2).mpr hvar.symm

/-- For any symbolic unifier `σ` for `I`, `σ` and
`unifForSymbOfAlgOfSymb (symbUnifOfAlg (algOfSymb I) (algUnifOfSymb σ))` are equally general. -/
theorem symbUnifOfAlg_algOfSymb_equiv.{u} {I : SymbProbUnifProblem} (σ : SymbProbUnifier I) :
    let σ' := unifForSymbOfAlgOfSymb (symbUnifOfAlg (algOfSymb I) (algUnifOfSymb.{u} σ))
    σ ≤ σ' ∧ σ' ≤ σ := by
  intro σ'
  have heq := algUnifOfSymb_symbUnifOfAlg_equiv (algUnifOfSymb.{u} σ)
  exact ⟨(algUnifOfSymb_le_iff.{u}).mpr heq.1, (algUnifOfSymb_le_iff.{u}).mpr heq.2⟩

/-- Order-isomorphism between the poset `SymbUnifPoset I` of symbolic probabilistic unifiers for
`I` and the poset `AlgUnifPoset.{u} (algOfSymb I)` of algebraic probabilistic unifiers for
`algOfSymb I`. -/
noncomputable def thmProbUnifGhilardi.{u} (I : SymbProbUnifProblem) :
    SymbUnifPoset I ≃o AlgUnifPoset.{u} (algOfSymb I) := by
  let f : SymbProbUnifier I →o AlgProbUnifier.{u} (algOfSymb I) :=
    ⟨algUnifOfSymb.{u}, fun _ _ h ↦ (algUnifOfSymb_le_iff.{u}).mp h⟩
  let toPos : SymbUnifPoset I →o AlgUnifPoset.{u} (algOfSymb I) := f.antisymmetrization
  refine
    { toEquiv := Equiv.ofBijective toPos ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
      map_rel_iff' := fun {x y} ↦ ?_ }
  · induction x using Quotient.inductionOn with | _ σ =>
    induction y using Quotient.inductionOn with | _ ρ =>
    have hle1 : toAntisymmetrization (· ≤ ·) (algUnifOfSymb.{u} σ) ≤
        toAntisymmetrization (· ≤ ·) (algUnifOfSymb.{u} ρ) := hxy.le
    have hle2 : toAntisymmetrization (· ≤ ·) (algUnifOfSymb.{u} ρ) ≤
        toAntisymmetrization (· ≤ ·) (algUnifOfSymb.{u} σ) := hxy.ge
    rw [toAntisymmetrization_le_toAntisymmetrization_iff, ← algUnifOfSymb_le_iff.{u}] at hle1 hle2
    exact Quotient.sound ⟨hle1, hle2⟩
  · induction z using Quotient.inductionOn with | _ h =>
    let σ := unifForSymbOfAlgOfSymb (symbUnifOfAlg (algOfSymb I) h)
    refine ⟨toAntisymmetrization (· ≤ ·) σ, ?_⟩
    have heq := algUnifOfSymb_symbUnifOfAlg_equiv h
    exact le_antisymm
      (toAntisymmetrization_le_toAntisymmetrization_iff.mpr heq.2)
      (toAntisymmetrization_le_toAntisymmetrization_iff.mpr heq.1)
  · induction x using Quotient.inductionOn with | _ σ =>
    induction y using Quotient.inductionOn with | _ ρ =>
    change toAntisymmetrization (· ≤ ·) (algUnifOfSymb.{u} σ) ≤
        toAntisymmetrization (· ≤ ·) (algUnifOfSymb.{u} ρ) ↔
      toAntisymmetrization (· ≤ ·) σ ≤ toAntisymmetrization (· ≤ ·) ρ
    simp only [toAntisymmetrization_le_toAntisymmetrization_iff, algUnifOfSymb_le_iff.{u}]

/-- Solvability of a symbolic probabilistic unification problem `I` is equivalent to solvability of
`algOfSymb I`. -/
theorem nonempty_symbProbUnifier_iff_nonempty_algProbUnifier.{u} (I : SymbProbUnifProblem) :
    Nonempty (SymbProbUnifier I) ↔ Nonempty (AlgProbUnifier.{u} (algOfSymb I)) :=
  ⟨fun ⟨σ⟩ ↦ ⟨algUnifOfSymb.{u} σ⟩,
    fun ⟨h⟩ ↦ ⟨unifForSymbOfAlgOfSymb (symbUnifOfAlg (algOfSymb I) h)⟩⟩

end GhilardiEquivalence

section UnificationTypes

/-- Unification type of a solvable unifier poset or logic. -/
inductive UnificationType : Type
  | unitary
  | finitary
  | infinitary
  | nullary
  deriving DecidableEq, Repr

/-- Completeness (cofinality) of maximal elements in a partial order: every element lies below
some maximal element. -/
def IsCompleteMaxPoset (U : Type*) [PartialOrder U] : Prop :=
  ∀ x : U, ∃ m : U, IsMax m ∧ x ≤ m

/-- Definitional unfolding of `IsCompleteMaxPoset`. -/
theorem isCompleteMaxPoset_def (U : Type*) [PartialOrder U] :
    IsCompleteMaxPoset U = ∀ x : U, ∃ m : U, IsMax m ∧ x ≤ m := by rfl

/-- Unification type of a unifier poset `(U, ≤)`: `none` when `U` is empty (unsolvable problem),
`some .unitary` if `U` has a maximum, `some .finitary` if `U` has no maximum and finitely many
maximal elements cofinal in `U`, `some .infinitary` if infinitely many maximal elements are cofinal
in `U`, and `some .nullary` otherwise. -/
noncomputable def posetUnificationType (U : Type*) [PartialOrder U] : Option UnificationType := by
  classical
  exact if Nonempty U then
    some (if ∃ m : U, ∀ x : U, x ≤ m then .unitary
      else if IsCompleteMaxPoset U then
        if Set.Finite {m : U | IsMax m} then .finitary else .infinitary
      else .nullary)
  else none

/-- An empty unifier poset (unsolvable problem) has unification type `none`. -/
@[simp] theorem posetUnificationType_of_isEmpty (U : Type*) [PartialOrder U] [IsEmpty U] :
    posetUnificationType U = none := by
  have hne : ¬ Nonempty U := not_nonempty_iff.mpr inferInstance
  unfold posetUnificationType
  simp only [hne, ↓reduceIte]

/-- Criterion for `posetUnificationType U = some .nullary`: a nonempty poset in which maximal
elements are not cofinal (`¬ IsCompleteMaxPoset U`) has nullary unification type. -/
theorem posetUnificationType_eq_nullary_of_not_isCompleteMaxPoset {U : Type*} [PartialOrder U]
    [hU : Nonempty U] (h : ¬ IsCompleteMaxPoset U) : posetUnificationType U = some .nullary := by
  have hnot_top : ¬ ∃ m : U, ∀ x : U, x ≤ m := fun ⟨m, hm⟩ ↦
    h fun x ↦ ⟨m, fun y _ ↦ hm y, hm x⟩
  unfold posetUnificationType
  simp only [hU, hnot_top, h, ↓reduceIte]

/-- In `(ℕ, ≤)`, `{m : ℕ | IsMax m} = ∅` is finite, yet `(ℕ, ≤)` has no cofinal maximal elements
and `posetUnificationType ℕ = some .nullary`. -/
theorem posetUnificationType_nat_eq_nullary :
    Set.Finite {m : ℕ | IsMax m} ∧ ¬ IsCompleteMaxPoset ℕ ∧
      posetUnificationType ℕ = some .nullary := by
  have hmax_empty : {m : ℕ | IsMax m} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hm
    exact Nat.not_succ_le_self m (hm (Nat.le_succ m))
  have hnot_comp : ¬ IsCompleteMaxPoset ℕ := by
    rintro h
    obtain ⟨m, hm, _⟩ := h 0
    exact Nat.not_succ_le_self m (hm (Nat.le_succ m))
  exact ⟨hmax_empty ▸ Set.finite_empty, hnot_comp,
    posetUnificationType_eq_nullary_of_not_isCompleteMaxPoset hnot_comp⟩

/-- Order-isomorphic posets have identical unification type. -/
theorem posetUnificationType_of_orderIso {U V : Type*} [PartialOrder U] [PartialOrder V]
    (e : U ≃o V) : posetUnificationType U = posetUnificationType V := by
  have hne : Nonempty U ↔ Nonempty V := e.toEquiv.nonempty_congr
  have htop : (∃ m : U, ∀ x : U, x ≤ m) ↔ (∃ m : V, ∀ y : V, y ≤ m) :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨e m, fun y ↦ by rw [← e.apply_symm_apply y, e.le_iff_le]; exact hm _⟩,
      fun ⟨m, hm⟩ ↦ ⟨e.symm m, fun x ↦ by
        rw [← e.symm_apply_apply x, e.symm.le_iff_le]; exact hm _⟩⟩
  have hmax (m : U) : IsMax m ↔ IsMax (e m) :=
    ⟨fun hm y hy ↦ by
      rw [← e.apply_symm_apply y, e.le_iff_le] at hy
      have h1 := hm hy
      rwa [← e.apply_symm_apply y, e.le_iff_le],
    fun hm x hx ↦ by
      have hx' : e m ≤ e x := e.le_iff_le.mpr hx
      exact e.le_iff_le.mp (hm hx')⟩
  have hcomp : IsCompleteMaxPoset U ↔ IsCompleteMaxPoset V :=
    ⟨fun h y ↦ let ⟨m, hm, hle⟩ := h (e.symm y); ⟨e m, (hmax m).mp hm, by
        rw [← e.apply_symm_apply y, e.le_iff_le]; exact hle⟩,
      fun h x ↦ let ⟨m, hm, hle⟩ := h (e x); ⟨e.symm m,
        (hmax (e.symm m)).mpr (by simpa using hm), by
          rw [← e.symm_apply_apply x, e.symm.le_iff_le]; exact hle⟩⟩
  have hfin : Set.Finite {m : U | IsMax m} ↔ Set.Finite {m : V | IsMax m} := by
    have himg : e '' {m : U | IsMax m} = {m : V | IsMax m} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨m, hm, he⟩ ↦ he ▸ (hmax m).mp hm,
        fun hy ↦ ⟨e.symm y, (hmax (e.symm y)).mpr (by simpa using hy), e.apply_symm_apply y⟩⟩
    rw [← himg]
    exact (Set.finite_image_iff e.injective.injOn).symm
  unfold posetUnificationType
  by_cases h0 : Nonempty U
  · have h0' := hne.mp h0
    by_cases h1 : ∃ m : U, ∀ x : U, x ≤ m
    · have h1' := htop.mp h1
      simp only [h0, h0', h1, h1', ↓reduceIte]
    · have h1' : ¬ ∃ m : V, ∀ y : V, y ≤ m := mt htop.mpr h1
      by_cases h2 : IsCompleteMaxPoset U
      · have h2' := hcomp.mp h2
        by_cases h3 : Set.Finite {m : U | IsMax m}
        · have h3' := hfin.mp h3
          simp only [h0, h0', h1, h1', h2, h2', h3, h3', ↓reduceIte]
        · have h3' : ¬ Set.Finite {m : V | IsMax m} := mt hfin.mpr h3
          simp only [h0, h0', h1, h1', h2, h2', h3, h3', ↓reduceIte]
      · have h2' : ¬ IsCompleteMaxPoset V := mt hcomp.mpr h2
        simp only [h0, h0', h1, h1', h2, h2', ↓reduceIte]
  · have h0' : ¬ Nonempty V := mt hne.mpr h0
    simp only [h0, h0', ↓reduceIte]

/-- Worst unification type occurring across an indexed family of solvable problems (`some t`). -/
noncomputable def worstUnificationType {ι : Sort*} (f : ι → Option UnificationType) :
    UnificationType := by
  classical
  exact if ∃ i, f i = some .nullary then .nullary
    else if ∃ i, f i = some .infinitary then .infinitary
    else if ∃ i, f i = some .finitary then .finitary
    else .unitary

/-- Symbolic unification type of `FP(Ł, Ł)` across solvable symbolic unification problems. -/
noncomputable def symbolicUnificationType : UnificationType :=
  worstUnificationType fun I : SymbProbUnifProblem ↦ posetUnificationType (SymbUnifPoset I)

/-- Algebraic unification type of `FP(Ł, Ł)` across solvable algebraic unification problems. -/
noncomputable def algebraicUnificationType.{u} : UnificationType :=
  worstUnificationType fun F : AlgProbUnifProblem ↦ posetUnificationType (AlgUnifPoset.{u} F)

/-- Definitional unfolding of `symbolicUnificationType`. -/
theorem symbolicUnificationType_def :
    symbolicUnificationType =
      worstUnificationType fun I : SymbProbUnifProblem ↦
        posetUnificationType (SymbUnifPoset I) := by rfl

/-- Definitional unfolding of `algebraicUnificationType`. -/
theorem algebraicUnificationType_def.{u} :
    algebraicUnificationType.{u} =
      worstUnificationType fun F : AlgProbUnifProblem ↦
        posetUnificationType (AlgUnifPoset.{u} F) := by rfl

/-- Criterion for `worstUnificationType f = .nullary` from a single solvable nullary witness. -/
theorem worstUnificationType_eq_nullary_of_exists {ι : Sort*} {f : ι → Option UnificationType}
    (h : ∃ i, f i = some .nullary) : worstUnificationType f = .nullary := by
  unfold worstUnificationType
  simp only [h, ↓reduceIte]

/-- Coincidence of the symbolic and algebraic probabilistic unification types for `FP(Ł, Ł)`. -/
theorem thmUnificationType.{u} : symbolicUnificationType = algebraicUnificationType.{u} := by
  let fS : SymbProbUnifProblem → Option UnificationType :=
    fun I ↦ posetUnificationType (SymbUnifPoset I)
  let fA : AlgProbUnifProblem → Option UnificationType :=
    fun F ↦ posetUnificationType (AlgUnifPoset.{u} F)
  have heq_t (t : Option UnificationType) : (∃ I, fS I = t) ↔ (∃ F, fA F = t) := by
    constructor
    · rintro ⟨I, ht⟩
      exact ⟨algOfSymb I, (posetUnificationType_of_orderIso (thmProbUnifGhilardi.{u} I)).symm.trans
        ht⟩
    · rintro ⟨F, ht⟩
      have hiso : AlgUnifPoset.{u} F ≃o SymbUnifPoset (symbOfAlg F) :=
        (algUnifPosetCongr (algOfSymb_symbOfAlg F).symm).trans
          (thmProbUnifGhilardi.{u} (symbOfAlg F)).symm
      exact ⟨symbOfAlg F, (posetUnificationType_of_orderIso hiso).symm.trans ht⟩
  change worstUnificationType fS = worstUnificationType fA
  unfold worstUnificationType
  by_cases hn : ∃ I, fS I = some .nullary
  · have hn' := (heq_t (some .nullary)).mp hn
    simp only [hn, hn', ↓reduceIte]
  · have hn' : ¬ ∃ F, fA F = some .nullary := mt (heq_t (some .nullary)).mpr hn
    by_cases hi : ∃ I, fS I = some .infinitary
    · have hi' := (heq_t (some .infinitary)).mp hi
      simp only [hn, hn', hi, hi', ↓reduceIte]
    · have hi' : ¬ ∃ F, fA F = some .infinitary := mt (heq_t (some .infinitary)).mpr hi
      by_cases hf : ∃ I, fS I = some .finitary
      · have hf' := (heq_t (some .finitary)).mp hf
        simp only [hn, hn', hi, hi', hf, hf', ↓reduceIte]
      · have hf' : ¬ ∃ F, fA F = some .finitary := mt (heq_t (some .finitary)).mpr hf
        simp only [hn, hn', hi, hi', hf, hf', ↓reduceIte]

end UnificationTypes

end Papers.arxiv_2303_06963
