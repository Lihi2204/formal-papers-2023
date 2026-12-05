module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.QHierarchicalLowerOMvExec

/-!
# Conditional Dynamic-Maintenance Lower Bounds for CQs over Semirings with Inequalities

Combines the inequality-free Boolean `OMv` lower bound (`theo_cqNotIneq_q_hierarchical_cde_lower`
in `QHierarchicalLowerOMvExec`) with the zero-sum-free semiring-to-Boolean reduction
(`prop_maintenance_of_bool_using_zsf_semiring`) and the constant-disjoint inequality-to-relational
reduction (`prop_ineq_maintain_implies_relational_maintain`) to establish:

- `thm_qh_cq_semiring_lower_bound`: under `OMvConjecture`, over any nontrivial commutative semiring
  `K` with a zero-sum-free prime subsemiring (`ops.extraBin = []`), any self-join-free
  constant-disjoint CQ `Q` that is `CQParamBoundedMaintainable` satisfies
  `Q.IsCoveredQHierarchical`.
- `theo_lower_bound_q_hierarchical`: unbounded `CQMaintainable` version (`Section 6.2`).
- `theo_lower_bound_q_hierarchical_strict`: implies full `Q.IsQHierarchical` when every free
  variable is covered by a relational atom.
-/

namespace Papers.arxiv_2310_04118

public section

section GeneralCQLower

private def qhOptArity {R : Type*} (arity : R → ℕ) (nRel : ℕ) : Option R → ℕ
  | some r => arity r
  | none => nRel

private def qhOptVoc {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    (Voc : Vocab arity C) (nRel : ℕ) : Vocab (qhOptArity arity nRel) C where
  rels := Voc.rels.image some
  consts := Voc.consts
  one_mem := Voc.one_mem

private def qhOptAtom {R C : Type*} {arity : R → ℕ} (nRel : ℕ) :
    CQAtom arity C → CQAtom (qhOptArity arity nRel) C
  | .rel r args => .rel (some r) args
  | .le x c => .le x c

private def qhOptFormula {R C : Type*} {arity : R → ℕ} (nRel : ℕ) :
    FOFormula arity C → FOFormula (qhOptArity arity nRel) C
  | .rel r args => .rel (some r) args
  | .le x c => .le x c
  | .and φ₁ φ₂ => .and (qhOptFormula nRel φ₁) (qhOptFormula nRel φ₂)
  | .or φ₁ φ₂ => .or (qhOptFormula nRel φ₁) (qhOptFormula nRel φ₂)
  | .ex x φ => .ex x (qhOptFormula nRel φ)

private def qhOptDb {K R C : Type*} [CommSemiring K] {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (nRel : ℕ) (db : Database K Voc) :
    Database K (qhOptVoc Voc nRel) where
  constVal c hc := db.constVal c hc
  constVal_one := db.constVal_one
  relVal
    | some r, hr => db.relVal r (by
        rcases Finset.mem_image.mp hr with ⟨r', hr', heq⟩; cases heq; exact hr')
    | none, hr => absurd hr (by simp [qhOptVoc])

private def qhOptLayout {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (L : VocLayout Voc) (nRel : ℕ) : VocLayout (qhOptVoc Voc nRel) where
  rels := L.rels.map some
  rels_nodup := L.rels_nodup.map (fun _ _ h => Option.some.inj h)
  rels_mem := fun r => by
    cases r with
    | none => simp [qhOptVoc]
    | some r => simp [qhOptVoc, L.rels_mem]
  consts := L.consts
  consts_nodup := L.consts_nodup
  consts_mem := L.consts_mem

private theorem qhOptFormula_freeVars {R C : Type*} {arity : R → ℕ} (nRel : ℕ) :
    ∀ φ : FOFormula arity C, (qhOptFormula nRel φ).freeVars = φ.freeVars
  | .rel _ _ => rfl
  | .le _ _ => rfl
  | .and φ₁ φ₂ => by
    simp [qhOptFormula, FOFormula.freeVars, qhOptFormula_freeVars nRel φ₁,
      qhOptFormula_freeVars nRel φ₂]
  | .or φ₁ φ₂ => by
    simp [qhOptFormula, FOFormula.freeVars, qhOptFormula_freeVars nRel φ₁,
      qhOptFormula_freeVars nRel φ₂]
  | .ex x φ => by simp [qhOptFormula, FOFormula.freeVars, qhOptFormula_freeVars nRel φ]

private theorem qhOptFormula_eval {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (nRel : ℕ) (db : Database K Voc) :
    ∀ (φ : FOFormula arity C) (ν : Var → ℕ+),
      (qhOptFormula nRel φ).eval (qhOptDb nRel db) ν = φ.eval db ν
  | .rel r args, ν => by
    have hmem : (some r ∈ (qhOptVoc Voc nRel).rels) ↔ r ∈ Voc.rels := by simp [qhOptVoc]
    change (if hr' : some r ∈ (qhOptVoc Voc nRel).rels then
        (qhOptDb nRel db).relVal (some r) hr' (ν ∘ args) else 0) =
      (if hr : r ∈ Voc.rels then db.relVal r hr (ν ∘ args) else 0)
    by_cases hr : r ∈ Voc.rels
    · simp [hr, hmem.mpr hr, qhOptDb]; rfl
    · simp [hr, mt hmem.mp hr]
  | .le x c, ν => by simp only [qhOptFormula, FOFormula.eval_le]; rfl
  | .and φ₁ φ₂, ν => by
    simp only [qhOptFormula, FOFormula.eval_and,
      qhOptFormula_eval nRel db φ₁,
      qhOptFormula_eval nRel db φ₂]
  | .or φ₁ φ₂, ν => by
    simp only [qhOptFormula,
      FOFormula.eval_or, qhOptFormula_eval nRel db φ₁,
      qhOptFormula_eval nRel db φ₂]
  | .ex x φ, ν => by
    simp only [qhOptFormula,
      FOFormula.eval_ex, qhOptFormula_freeVars]
    split_ifs
    · exact finsum_congr fun d => qhOptFormula_eval nRel db φ _
    · exact qhOptFormula_eval nRel db φ ν

private def qhOptCQ {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : CQ arity C Voc) (nRel : ℕ) :
    CQ (qhOptArity arity nRel) C (qhOptVoc Voc nRel) where
  head := some Q.head
  head_not_mem := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
    cases heq; exact Q.head_not_mem hr
  headVars := Q.headVars
  boundVars := Q.boundVars
  atoms := Q.atoms.map (qhOptAtom nRel)
  atoms_nonempty := by simp [Q.atoms_nonempty]
  atoms_overVoc := fun a ha => by
    rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    cases a₀ with
    | rel r args => exact Finset.mem_image.mpr ⟨r, Q.atoms_overVoc _ ha₀, rfl⟩
    | le x c => exact Q.atoms_overVoc _ ha₀
  headVars_eq_free := by
    have hbv : (Q.atoms.map (qhOptAtom nRel)).foldr (fun a s => a.vars ∪ s) ∅ = Q.bodyVars := by
      rw [CQ.bodyVars_eq]; induction Q.atoms with
      | nil => rfl
      | cons a rest ih =>
        have hv : (qhOptAtom nRel a).vars = a.vars := by cases a <;> rfl
        simp [hv, ih]
    change Finset.univ.image Q.headVars =
      (Q.atoms.map (qhOptAtom nRel)).foldr (fun a s => a.vars ∪ s) ∅ \ Q.boundVars.toFinset
    rw [hbv]; exact Q.headVars_eq_free

private theorem qhOptDb_size {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (nRel : ℕ) (db : Database K Voc) :
    (qhOptDb nRel db).size = db.size := by
  rw [Database.size_eq]
  congr 1
  refine (Finset.sum_nbij
    (fun s : {r // r ∈ Voc.rels} =>
      (⟨some s.1, Finset.mem_image.mpr ⟨s.1, s.2, rfl⟩⟩ : {r // r ∈ (qhOptVoc Voc nRel).rels}))
    ?_ ?_ ?_ ?_).symm
  · intro s _; exact Finset.mem_attach _ _
  · intro s₁ _ s₂ _ heq; exact Subtype.ext (Option.some.inj (congrArg Subtype.val heq))
  · intro t _
    rcases Finset.mem_image.mp t.2 with ⟨r, hr, hrt⟩
    exact ⟨⟨r, hr⟩, Finset.mem_attach _ _, Subtype.ext hrt⟩
  · intro s _; rfl

private theorem qhOptCQ_ansEnum_eq {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) (nRel : ℕ)
    (db : Database K Voc) :
    (qhOptCQ Q nRel).ansEnum (qhOptDb nRel db) = Q.ansEnum db := by
  have hatoms : ∀ as : List (CQAtom arity C),
      CQ.atomsFormula (as.map (qhOptAtom nRel)) = qhOptFormula nRel (CQ.atomsFormula as) := by
    intro as; induction as with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => cases a <;> rfl
      | cons b bs =>
        have ha : (qhOptAtom nRel a).toFormula = qhOptFormula nRel a.toFormula := by cases a <;> rfl
        simp only [List.map_cons,
          CQ.atomsFormula_cons_cons, qhOptFormula, ha]
        rw [← List.map_cons, ih]
  have hex : ∀ (ys : List Var) (φ : FOFormula arity C),
      FOFormula.exList ys (qhOptFormula nRel φ) = qhOptFormula nRel (FOFormula.exList ys φ) := by
    intro ys φ; induction ys with
    | nil => rfl
    | cons y rest ih => simp [qhOptFormula, ih]
  have hbody : (qhOptCQ Q nRel).bodyFormula = qhOptFormula nRel Q.bodyFormula := by
    simp only [CQ.bodyFormula_eq, qhOptCQ, hatoms, hex]
  ext ⟨d, v⟩
  have hhead :
      (qhOptCQ Q nRel).toFOQuery.evalHead (qhOptDb nRel db) d = Q.toFOQuery.evalHead db d := by
    have h1 := FOQuery.evalHead_apply (qhOptCQ Q nRel).toFOQuery (qhOptDb nRel db) d
    have h2 := FOQuery.evalHead_apply Q.toFOQuery db d
    rw [h1, h2]
    split_ifs with h₁ h₂ h₂
    · change (qhOptCQ Q nRel).bodyFormula.eval (qhOptDb nRel db) _ = _
      rw [hbody, qhOptFormula_eval]; rfl
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · rfl
  change (qhOptCQ Q nRel).toFOQuery.evalHead (qhOptDb nRel db) d = v ∧ v ≠ 0 ↔
    Q.toFOQuery.evalHead db d = v ∧ v ≠ 0
  rw [hhead]

private def unliftDb {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (nRel : ℕ)
    (db' : Database K (qhOptVoc Voc nRel)) : Database K Voc where
  constVal c hc := db'.constVal c hc
  constVal_one := db'.constVal_one
  relVal r hr := db'.relVal (some r) (Finset.mem_image.mpr ⟨r, hr, rfl⟩)

private def unliftUpd {K R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (nRel : ℕ) :
    Database.Update K (qhOptVoc Voc nRel) → Database.Update K Voc
  | .insert (some r) hr t k =>
    .insert r (by rcases Finset.mem_image.mp hr with ⟨r', hr', heq⟩; cases heq; exact hr') t k
  | .insert none hr _ _ => absurd hr (by simp [qhOptVoc])
  | .delete (some r) hr t =>
    .delete r (by rcases Finset.mem_image.mp hr with ⟨r', hr', heq⟩; cases heq; exact hr') t
  | .delete none hr _ => absurd hr (by simp [qhOptVoc])

private theorem unliftDb_applyUpdate {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (nRel : ℕ)
    (db' : Database K (qhOptVoc Voc nRel)) (u' : Database.Update K (qhOptVoc Voc nRel)) :
    unliftDb nRel (db'.applyUpdate u') = (unliftDb nRel db').applyUpdate (unliftUpd nRel u') := by
  cases u' with
  | insert r₀ hr₀ t k =>
    cases r₀ with
    | none => exact absurd hr₀ (by simp [qhOptVoc])
    | some r₀ =>
      apply Database.ext
      · rfl
      · funext s hs
        simp only [unliftDb, unliftUpd, Database.applyUpdate_eq]
        by_cases hs₀ : s = r₀
        · subst hs₀; simp only [↓reduceDIte]; rfl
        · have hne : (some s : Option R) ≠ some r₀ := fun h => hs₀ (Option.some.inj h)
          simp only [hs₀, hne, ↓reduceDIte]; rfl
  | delete r₀ hr₀ t =>
    cases r₀ with
    | none => exact absurd hr₀ (by simp [qhOptVoc])
    | some r₀ =>
      apply Database.ext
      · rfl
      · funext s hs
        simp only [unliftDb, unliftUpd, Database.applyUpdate_eq]
        by_cases hs₀ : s = r₀
        · subst hs₀; simp only [↓reduceDIte]; rfl
        · have hne : (some s : Option R) ≠ some r₀ := fun h => hs₀ (Option.some.inj h)
          simp only [hs₀, hne, ↓reduceDIte]; rfl

private lemma mem_foldr_vars_iff {R C : Type*} {arity : R → ℕ} (as : List (CQAtom arity C))
    (x : Var) : x ∈ as.foldr (fun a s => a.vars ∪ s) ∅ ↔ ∃ a ∈ as, x ∈ a.vars := by
  induction as with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- **Theorem (`thm:qh-cq-semiring-lower-bound`, Section 6.2 & Appendix C)**:
Let `K` be any nontrivial commutative semiring with a zero-sum-free prime subsemiring, let
`ops : URAMOps K` have `ops.extraBin = []`, and let `Q` be a self-join-free, constant-disjoint
CQ (with arbitrary inequalities). Under `OMvConjecture`, if `Q` is `CQParamBoundedMaintainable`
over `(K, ops)`, then `Q` satisfies `Q.IsCoveredQHierarchical`. -/
public theorem thm_qh_cq_semiring_lower_bound
    {K R C : Type} [CommSemiring K] [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (hextra : ops.extraBin = [])
    (L : VocLayout Voc) (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree) (hcd : Q.IsConstantDisjoint)
    (hOMv : OMvConjecture)
    (hQ : CQParamBoundedMaintainable ops L maxRelAr hmax Q) :
    Q.IsCoveredQHierarchical := by
  classical
  -- Step 1: reduce from `K` to `BoolSemiring`
  have hQB : CQParamBoundedMaintainable (URAMOps.standard BoolSemiring) L maxRelAr hmax Q :=
    prop_maintenance_of_bool_using_zsf_semiring hzsf ops hextra L maxRelAr hmax Q hQ
  -- Step 2: pure-inequality CQs are vacuously `IsCoveredQHierarchical`
  by_cases honly : Q.HasOnlyIneq
  · have hemp : ∀ x, Q.relAtomIndices x = ∅ := fun x => by
      ext i; simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro h
      have hfalse : Q.atoms[i].isRel = false := honly _ (List.getElem_mem i.isLt)
      rw [hfalse] at h; exact Bool.false_ne_true h.1
    exact ⟨fun x y => Or.inl (by simp [hemp]),
      fun x _ _ hne _ => by rw [hemp] at hne; exact absurd hne Finset.not_nonempty_empty⟩
  -- Step 3: lift to `Option R` so `none` is a fresh head symbol for `Qrel`
  let relFvs : List Var := ({x ∈ Q.freeVars | Q.IsCoveredVar x}).toList
  let nRel : ℕ := relFvs.length
  let Q' := qhOptCQ Q nRel
  let L' := qhOptLayout L nRel
  have hmax' : ∀ r ∈ (qhOptVoc Voc nRel).rels, qhOptArity arity nRel r ≤ maxRelAr := by
    intro r hr; rcases Finset.mem_image.mp hr with ⟨r₀, hr₀, rfl⟩; exact hmax r₀ hr₀
  have hQ'_maint :
      CQParamBoundedMaintainable (URAMOps.standard BoolSemiring) L' maxRelAr hmax' Q' := by
    rcases hQB with ⟨A, C_p, C_u, C_d, Inv, hA⟩
    refine ⟨A, C_p, C_u, C_d, fun M db' σ => Inv M (unliftDb nRel db') σ, fun M => ?_⟩
    rcases hA M with ⟨hp, hu, he, hpres⟩
    have hdb_eq : ∀ db' : Database BoolSemiring (qhOptVoc Voc nRel),
        db' = qhOptDb nRel (unliftDb nRel db') := fun db' => by
      cases db'; congr; funext r hr; cases r with
      | none => exact absurd hr (by simp [qhOptVoc])
      | some r => rfl
    have hB_unlift : ∀ db' : Database BoolSemiring (qhOptVoc Voc nRel),
        Database.ActiveDomainBounded M db' →
        Database.ActiveDomainBounded M (unliftDb nRel db') := fun db' hB r hr d hd =>
      hB (some r) (Finset.mem_image.mpr ⟨r, hr, rfl⟩) d hd
    refine ⟨fun db' σ_in hB' hEnc' => ?_, fun db' σ u' hB' hBu' hinv' => ?_,
      fun db' σ hB' hinv' => ?_, fun db' σ σ' t hB' hinv' hex =>
        hpres (unliftDb nRel db') σ σ' t (hB_unlift db' hB') hinv' hex⟩
    · -- Preprocessing
      have hEnc : ParamSparseEncodes L M (unliftDb nRel db') σ_in := by
        rcases hEnc' with ⟨h0, hne0, h1, h2, h3, h4, h5⟩
        refine ⟨h0, hne0, h1, h2, by simpa [L', qhOptLayout] using h3, h4, fun ri => ?_⟩
        let ri' : Fin L'.rels.length := ⟨ri.val, by simp [L', qhOptLayout]⟩
        have hri := h5 ri'
        have hget : L'.rels[ri'] = some L.rels[ri] := by
          dsimp only [L', qhOptLayout, ri']; exact List.getElem_map ..
        have htr : ∀ (r0 : Option R) (hr0 : r0 ∈ (qhOptVoc Voc nRel).rels),
            r0 = some L.rels[ri] →
            (∃ ts : List (Fin (qhOptArity arity nRel r0) → ℕ+),
              ts.Nodup ∧ (∀ d, d ∈ ts ↔ db'.relVal r0 hr0 d ≠ 0) ∧
              σ_in.nMem 2 ri.val = ts.length ∧
              ∀ t : Fin ts.length, σ_in.kMem (10 + ri.val) t.val = db'.relVal r0 hr0 ts[t] ∧
                ∀ j : Fin (qhOptArity arity nRel r0),
                  σ_in.nMem (10 + ri.val) (t.val * qhOptArity arity nRel r0 + j.val) =
                    (ts[t] j).val) →
            (∃ ts : List (Fin (arity L.rels[ri]) → ℕ+),
              ts.Nodup ∧ (∀ d, d ∈ ts ↔ (unliftDb nRel db').relVal L.rels[ri]
                ((L.rels_mem _).mp (List.getElem_mem _)) d ≠ 0) ∧
              σ_in.nMem 2 ri.val = ts.length ∧
              ∀ t : Fin ts.length,
                σ_in.kMem (10 + ri.val) t.val =
                  (unliftDb nRel db').relVal L.rels[ri]
                    ((L.rels_mem _).mp (List.getElem_mem _)) ts[t] ∧
                ∀ j : Fin (arity L.rels[ri]),
                  σ_in.nMem (10 + ri.val) (t.val * arity L.rels[ri] + j.val) = (ts[t] j).val) := by
          rintro _ hr0 rfl h; exact h
        exact htr _ _ hget hri
      rcases hp (unliftDb nRel db') σ_in (hB_unlift db' hB') hEnc with ⟨σ₀, t_p, hex, ht, hinv⟩
      have hsz : db'.size = (unliftDb nRel db').size := by
        conv_lhs => rw [hdb_eq db']
        exact qhOptDb_size nRel (unliftDb nRel db')
      exact ⟨σ₀, t_p, hex, by rw [hsz]; exact ht, hinv⟩
    · -- Update
      have hBu : (unliftUpd nRel u').Bounded M := by
        cases u' with
        | insert r₀ hr₀ t k =>
          cases r₀ with
          | none => exact absurd hr₀ (by simp [qhOptVoc])
          | some r₀ => exact hBu'
        | delete r₀ hr₀ t =>
          cases r₀ with
          | none => exact absurd hr₀ (by simp [qhOptVoc])
          | some r₀ => exact hBu'
      have hload : loadDbUpdate L' hmax' A.updKindReg A.updRelReg A.updArgRegs A.updKReg u' σ =
          loadDbUpdate L hmax A.updKindReg A.updRelReg A.updArgRegs A.updKReg
            (unliftUpd nRel u') σ := by
        have hidx : ∀ (l : List R) (r : R), (l.map some).idxOf (some r) = l.idxOf r := by
          intro l r; induction l with
          | nil => rfl
          | cons a rest ih =>
            simp only [List.map_cons, List.idxOf_cons]
            by_cases ha : a = r
            · subst ha; simp
            · simp [ha, ih]
        cases u' with
        | insert r₀ hr₀ t k =>
          cases r₀ with
          | none => exact absurd hr₀ (by simp [qhOptVoc])
          | some r₀ =>
            ext r
            · simp only [unliftUpd, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
                Function.update_apply]
              by_cases hr1 : r = A.updRelReg
              · simp only [hr1, ↓reduceIte]; convert hidx L.rels r₀; rfl
              · simp only [hr1, ↓reduceIte]
                by_cases hr2 : r = A.updKindReg
                · simp [hr2]
                · simp only [hr2, ↓reduceIte]; rfl
            · rfl
            · rfl
            · rfl
        | delete r₀ hr₀ t =>
          cases r₀ with
          | none => exact absurd hr₀ (by simp [qhOptVoc])
          | some r₀ =>
            ext r
            · simp only [unliftUpd, loadDbUpdate_eq, URAMState.setNReg_eq, URAMState.setKReg_eq,
                Function.update_apply]
              by_cases hr1 : r = A.updRelReg
              · simp only [hr1, ↓reduceIte]; convert hidx L.rels r₀; rfl
              · simp only [hr1, ↓reduceIte]
                by_cases hr2 : r = A.updKindReg
                · simp [hr2]
                · simp only [hr2, ↓reduceIte]; rfl
            · rfl
            · rfl
            · rfl
      rcases hu (unliftDb nRel db') σ (unliftUpd nRel u') (hB_unlift db' hB') hBu hinv' with
        ⟨σ', t_u, hex, ht, hinv_next⟩
      refine ⟨σ', t_u, hload.symm ▸ hex, ht, ?_⟩
      change Inv M (unliftDb nRel (db'.applyUpdate u')) σ'
      rw [unliftDb_applyUpdate]
      exact hinv_next
    · -- Enumeration
      rcases he (unliftDb nRel db') σ (hB_unlift db' hB') hinv' with
        ⟨σ_e, t_i, outs, hex, ht, htr, hnd, hmem⟩
      refine ⟨σ_e, t_i, outs, hex, ht, htr, hnd, fun p => ?_⟩
      exact (hmem p).trans (by
        have h := congrArg (p ∈ ·) (qhOptCQ_ansEnum_eq Q nRel (unliftDb nRel db'))
        rw [← hdb_eq db'] at h
        exact eq_iff_iff.mp h.symm)
  -- Step 4: construct `Qrel` with fresh head `none`
  have hrel_ne : (Q'.atoms.filter fun a => a.isRel) ≠ [] := by
    intro hemp
    apply honly; intro a ha
    have hmem' : qhOptAtom nRel a ∈ Q'.atoms := List.mem_map.mpr ⟨a, ha, rfl⟩
    by_contra hne
    have htrue : (qhOptAtom nRel a).isRel = true := by
      cases a with
      | rel _ _ => rfl
      | le _ _ => exact absurd rfl hne
    have := List.mem_filter.mpr ⟨hmem', htrue⟩
    rw [hemp] at this; exact List.not_mem_nil this
  let relAtoms := Q'.atoms.filter fun a => a.isRel
  let relBodyVars := relAtoms.foldr (fun a s => a.vars ∪ s) ∅
  have hcov_iff : ∀ x, Q'.IsCoveredVar x ↔ Q.IsCoveredVar x := fun x => by
    constructor
    · rintro ⟨a, ha, hrel, hx⟩
      rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      refine ⟨a₀, ha₀, ?_, ?_⟩
      · cases a₀ <;> exact hrel
      · cases a₀ <;> exact hx
    · rintro ⟨a₀, ha₀, hrel, hx⟩
      refine ⟨qhOptAtom nRel a₀, List.mem_map.mpr ⟨a₀, ha₀, rfl⟩, ?_, ?_⟩
      · cases a₀ <;> exact hrel
      · cases a₀ <;> exact hx
  have hfv_eq : Q'.freeVars = Q.freeVars := rfl
  have hrel_bv : ∀ x, x ∈ relBodyVars ↔ Q.IsCoveredVar x := fun x => by
    rw [mem_foldr_vars_iff]
    constructor
    · rintro ⟨a, ha, hxa⟩
      rcases List.mem_filter.mp ha with ⟨ha', hrel⟩
      exact (hcov_iff x).mp ⟨a, ha', hrel, hxa⟩
    · intro hx
      rcases (hcov_iff x).mpr hx with ⟨a, ha, hrel, hxa⟩
      exact ⟨a, List.mem_filter.mpr ⟨ha, hrel⟩, hxa⟩
  let Qrel : CQ (qhOptArity arity nRel) C (qhOptVoc Voc nRel) :=
    { head := none
      head_not_mem := by simp [qhOptVoc]
      headVars := fun i => relFvs[i]
      boundVars := (relBodyVars \ {x ∈ Q.freeVars | Q.IsCoveredVar x}).toList
      atoms := relAtoms
      atoms_nonempty := hrel_ne
      atoms_overVoc := fun a ha => Q'.atoms_overVoc a (List.mem_filter.mp ha).1
      headVars_eq_free := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, List.mem_toFinset,
          Finset.mem_toList, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          have hm := Finset.mem_toList.mp (List.getElem_mem i.isLt)
          rw [Finset.mem_filter] at hm
          exact ⟨(hrel_bv _).mpr hm.2, fun h => h.2 hm⟩
        · rintro ⟨hx, hnot⟩
          have hmem : x ∈ {y ∈ Q.freeVars | Q.IsCoveredVar y} := by
            by_contra hn; exact hnot ⟨hx, fun h => hn (Finset.mem_filter.mpr h)⟩
          rcases List.getElem_of_mem (Finset.mem_toList.mpr hmem) with ⟨k, hk, hkx⟩
          exact ⟨⟨k, hk⟩, hkx⟩ }
  have hrel_part : IsRelPart Q' Qrel := ⟨List.Perm.refl _, fun x => by
    change x ∈ Finset.univ.image (fun i : Fin nRel => relFvs[i]) ↔ _
    rw [Finset.mem_image, hfv_eq, hcov_iff]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact Finset.mem_filter.mp (Finset.mem_toList.mp (List.getElem_mem i.isLt))
    · rintro ⟨h1, h2⟩
      rcases List.getElem_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨h1, h2⟩))
        with ⟨k, hk, hkx⟩
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, hkx⟩⟩
  have hcd' : Q'.IsConstantDisjoint := by
    constructor
    · intro x c hx hcov
      rcases List.mem_map.mp hx with ⟨ax, hax, hax_eq⟩
      cases ax with
      | rel _ _ => simp [qhOptAtom] at hax_eq
      | le x' c' =>
        simp only [qhOptAtom, CQAtom.le.injEq] at hax_eq
        rcases hax_eq with ⟨rfl, rfl⟩
        exact hcd.1 x' c' hax ((hcov_iff x').mp hcov)
    · intro x c y d hx hcov hy huncov hcd_eq
      rcases List.mem_map.mp hx with ⟨ax, hax, hax_eq⟩
      rcases List.mem_map.mp hy with ⟨ay, hay, hay_eq⟩
      cases ax with
      | rel _ _ => simp [qhOptAtom] at hax_eq
      | le x' c' =>
        cases ay with
        | rel _ _ => simp [qhOptAtom] at hay_eq
        | le y' d' =>
          simp only [qhOptAtom, CQAtom.le.injEq] at hax_eq hay_eq
          rcases hax_eq with ⟨rfl, rfl⟩; rcases hay_eq with ⟨rfl, rfl⟩
          exact hcd.2 x' c' y' d' hax ((hcov_iff x').mp hcov) hay
            (fun h => huncov ((hcov_iff y').mpr h)) hcd_eq
  have hQrel_maint :
      CQParamBoundedMaintainable (URAMOps.standard BoolSemiring) L' maxRelAr hmax' Qrel :=
    prop_ineq_maintain_implies_relational_maintain L' maxRelAr hmax' Q' Qrel hrel_part hcd'
      hQ'_maint
  have hQrel_no : Qrel.HasNoIneq := fun a ha => (List.mem_filter.mp ha).2
  have hQrel_sjf : Qrel.IsSelfJoinFree := by
    have hsyms : ∀ as : List (CQAtom arity C),
        ((as.map (qhOptAtom nRel)).filter fun a => a.isRel).filterMap
          (fun a => match a with | .rel r _ => some r | .le _ _ => none) =
        (as.filterMap fun a => match a with | .rel r _ => some r | .le _ _ => none).map some := by
      intro as; induction as with
      | nil => rfl
      | cons a rest ih =>
        cases a with
        | rel r args =>
          simp only [List.map_cons, qhOptAtom, List.filter_cons, CQAtom.isRel_eq, ↓reduceIte,
            List.filterMap_cons]
          exact congrArg (some r :: ·) ih
        | le x c =>
          simp only [List.map_cons, qhOptAtom, List.filter_cons, CQAtom.isRel_eq,
            Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
          exact ih
    have hrel_eq : Qrel.relSymbols = Q.relSymbols.map some := by
      dsimp only [CQ.relSymbols_eq, Qrel, relAtoms, Q', qhOptCQ]
      convert hsyms Q.atoms using 1
      · congr 1; funext a; cases a <;> rfl
      · rfl
    change Qrel.relSymbols.Nodup
    rw [hrel_eq]
    exact hsjf.map (fun _ _ h => Option.some.inj h)
  have hQrel_qh : Qrel.IsQHierarchical :=
    theo_cqNotIneq_q_hierarchical_cde_lower L' hmax' Qrel hQrel_no hQrel_sjf hOMv hQrel_maint
  have hQ'_cov : Q'.IsCoveredQHierarchical :=
    (cor_query_with_ineq_covered_q_hierarchical_iff Q' Qrel hrel_part).mpr hQrel_qh
  -- Step 5: transport `IsCoveredQHierarchical` back from `Q'` to `Q`
  have hlen : Q'.atoms.length = Q.atoms.length := List.length_map ..
  let e : Fin Q'.atoms.length ≃ Fin Q.atoms.length := finCongr hlen
  have hidx_eq : ∀ x, Q.relAtomIndices x = (Q'.relAtomIndices x).map e.toEmbedding := by
    intro x; ext i
    simp only [CQ.relAtomIndices_eq, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · intro hi
      refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
      have hm : Q'.atoms[e.symm i] = qhOptAtom nRel Q.atoms[i] := by
        have h1 : Q'.atoms[e.symm i] = qhOptAtom nRel (Q.atoms[(e.symm i).val]'(by
            have := (e.symm i).isLt; omega)) := List.getElem_map ..
        have h2 : (e.symm i).val = i.val := rfl
        simpa [h2] using h1
      rw [hm]
      cases hq : Q.atoms[i] with
      | rel _ _ => rw [hq] at hi; exact hi
      | le _ _ => rw [hq] at hi; exact hi
    · rintro ⟨j, hj, rfl⟩
      have hm : Q'.atoms[j] = qhOptAtom nRel Q.atoms[e j] := by
        have h1 : Q'.atoms[j] = qhOptAtom nRel (Q.atoms[j.val]'(by have := j.isLt; omega)) :=
          List.getElem_map ..
        have h2 : (e j).val = j.val := rfl
        simpa [h2] using h1
      rw [hm] at hj
      cases hq : Q.atoms[e j] with
      | rel _ _ => rw [hq] at hj; exact hj
      | le _ _ => rw [hq] at hj; exact hj
  refine ⟨fun x y => ?_, fun x y hxf hne hssub => ?_⟩
  · rcases hQ'_cov.1 x y with h | h | h
    · left; rw [hidx_eq, hidx_eq]; exact Finset.map_subset_map.mpr h
    · right; left; rw [hidx_eq, hidx_eq]; exact Finset.map_subset_map.mpr h
    · right; right; rw [hidx_eq, hidx_eq]
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      rcases Finset.mem_map.mp ha with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨i₂, hi₂, heq⟩
      have : i₁ = i₂ := e.injective heq.symm
      subst this
      exact Finset.disjoint_left.mp h hi₁ hi₂
  · rw [hidx_eq x] at hne hssub
    rw [hidx_eq y] at hssub
    exact hQ'_cov.2 x y hxf (Finset.map_nonempty.mp hne) (Finset.map_ssubset_map.mp hssub)

/-- **Theorem (`theo:lower-bound-q-hierarchical`, Section 6.2)**: Under `OMvConjecture`, over any
nontrivial commutative semiring `K` with zero-sum-free prime subsemiring (`ops.extraBin = []`),
any constant-disjoint self-join-free CQ `Q` that is dynamically `CQMaintainable` satisfies
`Q.IsCoveredQHierarchical`. -/
public theorem theo_lower_bound_q_hierarchical
    {K R C : Type} [CommSemiring K] [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (hextra : ops.extraBin = [])
    (L : VocLayout Voc) (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree) (hcd : Q.IsConstantDisjoint)
    (hOMv : OMvConjecture)
    (hQ : CQMaintainable ops L maxRelAr hmax Q) :
    Q.IsCoveredQHierarchical :=
  thm_qh_cq_semiring_lower_bound hzsf ops hextra L maxRelAr hmax Q hsjf hcd hOMv hQ.toParamBounded

/-- **Strict Corollary**: When every free variable of `Q` is covered by a relational atom,
dynamic maintainability under `OMvConjecture` implies full `Q.IsQHierarchical`. -/
public theorem theo_lower_bound_q_hierarchical_strict
    {K R C : Type} [CommSemiring K] [Nontrivial K] (hzsf : HasZeroSumFreePrimeSubsemiring K)
    {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (ops : URAMOps K) (hextra : ops.extraBin = [])
    (L : VocLayout Voc) (maxRelAr : ℕ) (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (Q : CQ arity C Voc) (hsjf : Q.IsSelfJoinFree) (hcd : Q.IsConstantDisjoint)
    (hcov : ∀ x ∈ Q.freeVars, Q.IsCoveredVar x)
    (hOMv : OMvConjecture)
    (hQ : CQMaintainable ops L maxRelAr hmax Q) :
    Q.IsQHierarchical := by
  have h := theo_lower_bound_q_hierarchical hzsf ops hextra L maxRelAr hmax Q hsjf hcd hOMv hQ
  refine ⟨h.1, fun x y hxf hssub => h.2 x y hxf ?_ hssub⟩
  rcases hcov x hxf with ⟨a, ha, hrel, hxa⟩
  rcases List.getElem_of_mem ha with ⟨k, hk, hka⟩
  have hka' : Q.atoms[(⟨k, hk⟩ : Fin Q.atoms.length)] = a := hka
  exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hka']; exact ⟨hrel, hxa⟩⟩⟩

end GeneralCQLower

end

end Papers.arxiv_2310_04118
