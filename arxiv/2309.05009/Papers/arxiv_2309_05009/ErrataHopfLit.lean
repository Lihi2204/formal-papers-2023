module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Papers.arxiv_2309_05009.ErrataSection2

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancies in Section 2.3 (`arXiv:2309.05009v1`, Eq. (2.14) Helper & Eq. (2.15))

Formalizes the literal Equation (2.14) coproduct homomorphism `comulLitAlgHom` on `HAdj` (`K₂`,
`P₃` evaluations) and the standard-Lean-axioms-only counterexample for Equation (2.15) of Zhou Mai
(`arXiv:2309.05009v1`):

5a. **Literal Equation (2.14) setup** (`main.tex`:1669–1673, 1686–1688): `comulLitConnTerm`,
    `comulLitAlgHom`, `comul_classK2`, `comul_classP3` (used by `ErrataHopfP4.lean` to show
    non-coassociativity on `P₄`).
6.  **Equation (2.15)** (`main.tex`:1868–1870): literal `antipodeLit` double-counts `-x` at
    `n = 1`, giving `-2 • {K_2} ≠ -{K_2}` and `-2 • {0} ≠ {0}`, failing the Hopf antipode axioms
    (`erratum_eq_2_15_antipode_fails`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators TensorProduct

/-! ### Literal Equation (2.14) coproduct `comulLitAlgHom` and `K₂` / `P₃` evaluations -/

private def submatMapIso {V W : Type*}
    {M : SymMat V} {N : SymMat W} (e : MatrixIso M N) (B : Finset V) :
    MatrixIso (M.submat B) (N.submat (B.map e.toEquiv.toEmbedding)) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e.toEquiv x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.toEquiv.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
        change e.toEquiv x = y.1 at hxy; simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.toEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.toEquiv.apply_symm_apply y.1) }
  map_mat x y := e.map_mat x.1 y.1

private lemma mapEquiv_symm_self {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : V ≃ W) (P : PartialPartition (Finset.univ : Finset V)) :
    (P.mapEquiv e).mapEquiv e.symm = P := by
  ext B; simp only [PartialPartition.mapEquiv_parts, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨B', hB', rfl⟩, h⟩ ↦ by
      have hEq : (B'.map e.toEmbedding).map e.symm.toEmbedding = B' := by ext x; simp
      rwa [← h, hEq],
    fun hB ↦ ⟨B.map e.toEmbedding, ⟨B, hB, rfl⟩, by ext x; simp⟩⟩

private lemma mapEquiv_symm_cancel {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : V ≃ W) (Q : PartialPartition (Finset.univ : Finset W)) :
    (Q.mapEquiv e.symm).mapEquiv e = Q := by
  have h := mapEquiv_symm_self e.symm Q
  rwa [Equiv.symm_symm] at h

/-- Matrix-level literal Equation (2.14) connected-class sum (`main.tex`:1669–1673), keeping only
admissible partial partitions with `P.parts.Nonempty` and proper support `P.support ≠ univ`. -/
noncomputable def comulLitConnTerm {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (hM : M.NoIsolated) : HAdj ⊗[ℂ] HAdj :=
  let e : HAdj := HAdj.single (AdjClass.ofSymMat M hM) 1
  e ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] e +
    ∑ P ∈ M.admFinset.attach.filter
        (fun P ↦ P.1.parts.Nonempty ∧ P.1.support ≠ Finset.univ),
      HAdj.single (M.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) 1 ⊗ₜ[ℂ]
        HAdj.single (M.admQuotClass P.1) 1

lemma comulLitConnTerm_def {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (hM : M.NoIsolated) :
    comulLitConnTerm M hM =
      HAdj.single (AdjClass.ofSymMat M hM) 1 ⊗ₜ[ℂ] 1 +
        1 ⊗ₜ[ℂ] HAdj.single (AdjClass.ofSymMat M hM) 1 +
        ∑ P ∈ M.admFinset.attach.filter
            (fun P ↦ P.1.parts.Nonempty ∧ P.1.support ≠ Finset.univ),
          HAdj.single (M.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) 1 ⊗ₜ[ℂ]
            HAdj.single (M.admQuotClass P.1) 1 := by rfl

lemma admBlocksClass_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (I : Finset V) (hI : I.Nonempty)
    (hAdm : M.IsAdm (SymMat.singletonPartialPartition I hI)) :
    M.admBlocksClass (SymMat.singletonPartialPartition I hI) hAdm =
      AdjClass.ofSymMat (M.submat I)
        ((SymMat.isAdm_iff M _).mp hAdm I (by simp)).noIsolated := by
  let P := SymMat.singletonPartialPartition I hI
  let b₀ : P.parts := ⟨I, by simp [P]⟩
  rw [SymMat.admBlocksClass_def, Finset.prod_eq_single b₀
    (fun b _ hb ↦ (hb (Subtype.ext (by
      have hb' : b.1 ∈ (SymMat.singletonPartialPartition I hI).parts := b.2
      simp only [SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hb'
      exact hb'))).elim)
    (fun h ↦ (h (Finset.mem_univ b₀)).elim)]

lemma admBlocksClass_singleton_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (M : SymMat V) (I : Finset V) (hI : I.Nonempty)
    (hAdm : M.IsAdm (SymMat.singletonPartialPartition I hI))
    {N : SymMat W} (e : MatrixIso (M.submat I) N) :
    M.admBlocksClass (SymMat.singletonPartialPartition I hI) hAdm =
      AdjClass.ofSymMat N
        (e.isConn_iff.mp ((SymMat.isAdm_iff M _).mp hAdm I (by simp))).noIsolated := by
  rw [admBlocksClass_singleton]
  exact AdjClass.ofSymMat_eq_iff.mpr ⟨e⟩

private lemma MatrixIso.comulLitConnTerm_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {M : SymMat V} {N : SymMat W} (e : MatrixIso M N)
    (hM : M.NoIsolated) (hN : N.NoIsolated) :
    comulLitConnTerm M hM = comulLitConnTerm N hN := by
  let φ := e.toEquiv
  have hMN : AdjClass.ofSymMat M hM = AdjClass.ofSymMat N hN := AdjClass.ofSymMat_eq_iff.mpr ⟨e⟩
  have hadm : ∀ P : PartialPartition (Finset.univ : Finset V),
      M.IsAdm P ↔ N.IsAdm (P.mapEquiv φ) := fun P ↦ by
    rw [SymMat.isAdm_iff, SymMat.isAdm_iff, PartialPartition.mapEquiv_parts]
    exact ⟨fun h C hC ↦ by
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        exact (submatMapIso e B).isConn_iff.mp (h B hB),
      fun h B hB ↦ (submatMapIso e B).isConn_iff.mpr
        (h _ (Finset.mem_image.mpr ⟨B, hB, rfl⟩))⟩
  let eqAdm : M.admFinset ≃ N.admFinset :=
    { toFun := fun P ↦ ⟨P.1.mapEquiv φ,
        SymMat.mem_admFinset_iff.mpr ((hadm P.1).mp (SymMat.mem_admFinset_iff.mp P.2))⟩
      invFun := fun Q ↦ ⟨Q.1.mapEquiv φ.symm,
        SymMat.mem_admFinset_iff.mpr ((hadm _).mpr (by
          rw [mapEquiv_symm_cancel φ Q.1]; exact SymMat.mem_admFinset_iff.mp Q.2))⟩
      left_inv := fun P ↦ Subtype.ext (mapEquiv_symm_self φ P.1)
      right_inv := fun Q ↦ Subtype.ext (mapEquiv_symm_cancel φ Q.1) }
  have hsup : ∀ P : PartialPartition (Finset.univ : Finset V),
      (P.mapEquiv φ).support = Finset.univ ↔ P.support = Finset.univ := fun P ↦ by
    simp only [Finset.eq_univ_iff_forall]
    exact ⟨fun h v ↦ by simpa [φ] using (PartialPartition.mem_support_mapEquiv φ P).mp (h (φ v)),
      fun h w ↦ (PartialPartition.mem_support_mapEquiv φ P).mpr (h (φ.symm w))⟩
  have hfilt : ∀ P : M.admFinset,
      (P.1.parts.Nonempty ∧ P.1.support ≠ Finset.univ) ↔
        ((eqAdm P).1.parts.Nonempty ∧ (eqAdm P).1.support ≠ Finset.univ) := fun P ↦ by
    change _ ↔ ((P.1.mapEquiv φ).parts.Nonempty ∧ (P.1.mapEquiv φ).support ≠ Finset.univ)
    simp only [PartialPartition.mapEquiv_parts, Finset.image_nonempty, ne_eq, hsup]
  rw [comulLitConnTerm_def, comulLitConnTerm_def, hMN]; congr 1
  refine Finset.sum_bij (fun P _ ↦ eqAdm P) (fun P hP ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _, (hfilt P).mp (Finset.mem_filter.mp hP).2⟩)
    (fun _ _ _ _ h ↦ eqAdm.injective h)
    (fun Q hQ ↦ ⟨eqAdm.symm Q, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
      (hfilt (eqAdm.symm Q)).mpr (by simpa using (Finset.mem_filter.mp hQ).2)⟩, by simp⟩)
    (fun P _ ↦ ?_)
  congr 2
  · rw [SymMat.admBlocksClass_def, SymMat.admBlocksClass_def]
    let eqP : P.1.parts ≃ (P.1.mapEquiv φ).parts :=
      { toFun := fun B ↦ ⟨B.1.map φ.toEmbedding, by
          rw [PartialPartition.mapEquiv_parts]; exact Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩⟩
        invFun := fun C ↦ ⟨C.1.map φ.symm.toEmbedding, by
          have hC : C.1 ∈ P.1.parts.image (Finset.map φ.toEmbedding) := by
            simpa only [PartialPartition.mapEquiv_parts] using C.2
          obtain ⟨B, hB, hBC⟩ := Finset.mem_image.mp hC
          have hEq : C.1.map φ.symm.toEmbedding = B := by rw [← hBC]; ext x; simp
          rwa [hEq]⟩
        left_inv := fun B ↦ Subtype.ext (by ext x; simp)
        right_inv := fun C ↦ Subtype.ext (by ext y; simp) }
    exact Fintype.prod_equiv eqP _ _ fun B ↦ AdjClass.ofSymMat_eq_iff.mpr ⟨submatMapIso e B.1⟩
  · rw [SymMat.admQuotClass_def, SymMat.admQuotClass_def, AdjClass.ofSymMat_eq_iff]
    let he : ExtMatrixIso M.toZeroExt N.toZeroExt := { toMatrixIso := e, map_extVec := fun _ ↦ rfl }
    let mid := (ExtSymMat.contractAdmIsoOfBlocksIso (he.contractBlocksIso P.1)).toMatrixIso
    let mL : MatrixIso (M.contractAdm P.1)
        ((M.toZeroExt.contractBlocks P.1).submat (M.toZeroExt.mat.activeVerts P.1)).mat :=
      { toEquiv := Equiv.refl _, map_mat := fun z w ↦ by
          change (M.contractAdm P.1).mat z w = (M.toZeroExt.contractBlocks P.1).mat.mat z.1 w.1
          rw [ExtSymMat.contractBlocks_mat, M.contractAdm_mat] }
    let mR : MatrixIso ((N.toZeroExt.contractBlocks (P.1.mapEquiv φ)).submat
          (N.toZeroExt.mat.activeVerts (P.1.mapEquiv φ))).mat (N.contractAdm (P.1.mapEquiv φ)) :=
      { toEquiv := Equiv.refl _, map_mat := fun z w ↦ by
          change (N.toZeroExt.contractBlocks (P.1.mapEquiv φ)).mat.mat z.1 w.1 =
            (N.contractAdm (P.1.mapEquiv φ)).mat z w
          rw [ExtSymMat.contractBlocks_mat, N.contractAdm_mat] }
    exact ⟨mL.trans (mid.trans mR)⟩

private noncomputable def comulLitConnFn (c : ConnClass) : HAdj ⊗[ℂ] HAdj :=
  let h := AdjClass.exists_rep c.1
  comulLitConnTerm h.choose_spec.choose h.choose_spec.choose_spec.choose

private lemma comulLitConnFn_ofSymMat {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (hM : M.IsConn) :
    comulLitConnFn ⟨AdjClass.ofSymMat M hM.noIsolated,
        (AdjClass.isConn_ofSymMat M hM.noIsolated).mpr hM⟩ =
      comulLitConnTerm M hM.noIsolated := by
  let h := AdjClass.exists_rep (AdjClass.ofSymMat M hM.noIsolated)
  obtain ⟨e⟩ := AdjClass.ofSymMat_eq_iff.mp h.choose_spec.choose_spec.choose_spec.symm
  exact e.comulLitConnTerm_eq _ hM.noIsolated

private noncomputable def comulLitMonoidHom : AdjClass →* HAdj ⊗[ℂ] HAdj where
  toFun x := (Multiplicative.toAdd (AdjClass.decompMulEquiv x)).prod fun c n ↦
    comulLitConnFn c ^ n
  map_one' := by simp
  map_mul' x y := by
    classical
    simp only [map_mul, toAdd_mul]
    exact Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)

/-- Literal Equation (2.14) coproduct `ℂ`-algebra homomorphism `Δ_lit : HAdj →ₐ[ℂ] HAdj ⊗[ℂ] HAdj`
(`main.tex`:1669–1673, 1686–1688), summing over proper subsets `I ⊂ [m], I ≠ [m]` on connected
generators and extending multiplicatively on direct sums. -/
noncomputable def comulLitAlgHom : HAdj →ₐ[ℂ] HAdj ⊗[ℂ] HAdj :=
  HAdj.lift (HAdj ⊗[ℂ] HAdj) comulLitMonoidHom

lemma comulLitAlgHom_ofSymMat_isConn {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (hM : M.IsConn) :
    comulLitAlgHom (HAdj.single (AdjClass.ofSymMat M hM.noIsolated) 1) =
      comulLitConnTerm M hM.noIsolated := by
  let c : ConnClass :=
    ⟨AdjClass.ofSymMat M hM.noIsolated, (AdjClass.isConn_ofSymMat M hM.noIsolated).mpr hM⟩
  rw [comulLitAlgHom, HAdj.lift_single, one_smul]
  change (Multiplicative.toAdd (AdjClass.decompMulEquiv c.1)).prod
    (fun d n ↦ comulLitConnFn d ^ n) = _
  rw [c.2.decompMulEquiv_apply, toAdd_ofAdd]
  simp only [Finsupp.prod_single_index, pow_zero, pow_one]
  exact comulLitConnFn_ofSymMat M hM

/-- Isomorphism to `adjK2` for a `2`-vertex symmetric matrix with edge `1`. -/
def isoAdjK2_of_two {V : Type*} [DecidableEq V] (a b : V) (hab : a ≠ b)
    (hcard : ∀ x : V, x = a ∨ x = b) {M : SymMat V} (hab1 : M.mat a b = 1) :
    MatrixIso M adjK2 where
  toEquiv :=
    { toFun := fun x ↦ if x = a then 0 else 1
      invFun := fun i ↦ if i = 0 then a else b
      left_inv := fun x ↦ by rcases hcard x with rfl | rfl <;> simp [hab.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hab.symm] }
  map_mat x y := by
    rcases hcard x with rfl | rfl <;> rcases hcard y with rfl | rfl
    · simp
    · simp [hab.symm, hab1]
    · rw [M.mat_symm]; simp [hab.symm, hab1]
    · simp [hab.symm]

/-- Isomorphism to `adjP3` for a `3`-vertex symmetric matrix forming a path `a - b - c`. -/
def isoAdjP3_of_three {V : Type*} [DecidableEq V] (a b c : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hcard : ∀ x : V, x = a ∨ x = b ∨ x = c)
    {M : SymMat V} (hab1 : M.mat a b = 1) (hbc1 : M.mat b c = 1) (hac0 : M.mat a c = 0) :
    MatrixIso M adjP3 where
  toEquiv :=
    { toFun := fun x ↦ if x = a then 0 else if x = b then 1 else 2
      invFun := fun i ↦ if i = 0 then a else if i = 1 then b else c
      left_inv := fun x ↦ by
        rcases hcard x with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm] }
  map_mat x y := by
    rcases hcard x with rfl | rfl | rfl <;> rcases hcard y with rfl | rfl | rfl
    · simp
    · simp [hab.symm, hab1]
    · simp [hac.symm, hbc.symm, hac0]
    · rw [M.mat_symm]; simp [hab.symm, hab1]
    · simp [hab.symm]
    · simp [hab.symm, hac.symm, hbc.symm, hbc1]
    · rw [M.mat_symm]; simp [hac.symm, hbc.symm, hac0]
    · rw [M.mat_symm]; simp [hab.symm, hac.symm, hbc.symm, hbc1]
    · simp [hac.symm, hbc.symm]

private lemma adjK2_admFinset_parts (P : PartialPartition (Finset.univ : Finset (Fin 2)))
    (hP : adjK2.IsAdm P) : P.parts = ∅ ∨ P.parts = {Finset.univ} := by
  by_cases hne : P.parts = ∅
  · exact Or.inl hne
  · right
    obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hcard : 2 ≤ B.card := by
      rw [← Fintype.card_coe B]
      exact Fintype.one_lt_card_iff_nontrivial.mpr
        ((SymMat.isAdm_iff adjK2 P).mp hP B hB).nontrivial
    have hle : B.card ≤ 2 := (Finset.card_le_univ B).trans_eq (Fintype.card_fin 2)
    have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B (by
      rw [Fintype.card_fin]; exact le_antisymm hle hcard)
    subst hBuniv; ext C; rw [Finset.mem_singleton]
    refine ⟨fun hC ↦ ?_, fun hC ↦ hC ▸ hB⟩
    obtain ⟨x, hx⟩ := P.nonempty_of_mem C hC
    exact P.eq_of_subset_parts (Finset.singleton_nonempty x) hC hB
      (Finset.singleton_subset_iff.mpr hx) (Finset.subset_univ _)

lemma comul_classK2 :
    comulAdjAlgHom (HAdj.single classK2 1) =
      HAdj.single classK2 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] HAdj.single classK2 1 ∧
    comulLitAlgHom (HAdj.single classK2 1) =
      HAdj.single classK2 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] HAdj.single classK2 1 := by
  have h1 : (adjK2.admFinset.attach.filter
      (fun P ↦ P.1.parts.Nonempty ∧ P.1.parts ≠ {Finset.univ})) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro P _ ⟨hne, hnu⟩
    rcases adjK2_admFinset_parts P.1 (SymMat.mem_admFinset_iff.mp P.2) with h | h
    exacts [hne.ne_empty h, hnu h]
  have h2 : (adjK2.admFinset.attach.filter
      (fun P ↦ P.1.parts.Nonempty ∧ P.1.support ≠ Finset.univ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro P _ ⟨hne, hns⟩
    rcases adjK2_admFinset_parts P.1 (SymMat.mem_admFinset_iff.mp P.2) with h | h
    · exact hne.ne_empty h
    · apply hns; ext x; simp [PartialPartition.mem_support_iff, h]
  refine ⟨?_, ?_⟩
  · have hc := comulAdjAlgHom_ofSymMat_isConn adjK2 adjK2_isConn
    dsimp only at hc; rw [classK2_def, hc, h1, Finset.sum_empty, add_zero]
  · have hc := comulLitAlgHom_ofSymMat_isConn adjK2 adjK2_isConn
    rw [classK2_def, hc, comulLitConnTerm_def, h2, Finset.sum_empty, add_zero]

private lemma adjP3_noIsolated_mem {B : Finset (Fin 3)} (hBne : B.Nonempty)
    (hB : (adjP3.submat B).NoIsolated) :
    B ∈ ({({0, 1} : Finset (Fin 3)), {1, 2}, Finset.univ} : Finset (Finset (Fin 3))) := by
  have hno := (SymMat.noIsolated_iff (adjP3.submat B)).mp hB
  have h01 : (0 : Fin 3) ∈ B → (1 : Fin 3) ∈ B := fun h ↦ by
    obtain ⟨⟨v, hvB⟩, hv⟩ := hno ⟨0, h⟩
    have hv0 : 0 < adjP3.mat 0 v := hv
    rw [adjP3_mat] at hv0
    fin_cases v
    · exfalso; revert hv0; decide
    · exact hvB
    · exfalso; revert hv0; decide
  have h21 : (2 : Fin 3) ∈ B → (1 : Fin 3) ∈ B := fun h ↦ by
    obtain ⟨⟨v, hvB⟩, hv⟩ := hno ⟨2, h⟩
    have hv2 : 0 < adjP3.mat 2 v := hv
    rw [adjP3_mat] at hv2
    fin_cases v
    · exfalso; revert hv2; decide
    · exact hvB
    · exfalso; revert hv2; decide
  have h102 : (1 : Fin 3) ∈ B → (0 : Fin 3) ∈ B ∨ (2 : Fin 3) ∈ B := fun h ↦ by
    obtain ⟨⟨v, hvB⟩, hv⟩ := hno ⟨1, h⟩
    have hv1 : 0 < adjP3.mat 1 v := hv
    rw [adjP3_mat] at hv1
    fin_cases v
    · exact Or.inl hvB
    · exfalso; revert hv1; decide
    · exact Or.inr hvB
  by_cases h0 : (0 : Fin 3) ∈ B <;> by_cases h1 : (1 : Fin 3) ∈ B <;>
    by_cases h2 : (2 : Fin 3) ∈ B
  · simp [show B = Finset.univ by ext x; fin_cases x <;> simp [h0, h1, h2]]
  · simp [show B = {0, 1} by ext x; fin_cases x <;> simp [h0, h1, h2]]
  · exact absurd (h01 h0) h1
  · exact absurd (h01 h0) h1
  · simp [show B = {1, 2} by ext x; fin_cases x <;> simp [h0, h1, h2]]
  · rcases h102 h1 with h | h <;> contradiction
  · exact absurd (h21 h2) h1
  · obtain ⟨x, hx⟩ := hBne; fin_cases x <;> contradiction

private def p3P01 : PartialPartition (Finset.univ : Finset (Fin 3)) :=
  SymMat.singletonPartialPartition {0, 1} (by simp)
private def p3P12 : PartialPartition (Finset.univ : Finset (Fin 3)) :=
  SymMat.singletonPartialPartition {1, 2} (by simp)

private lemma p3_pair_isConn {a b : Fin 3} (hab : a ≠ b) (h1 : adjP3.mat a b = 1) :
    (adjP3.submat {a, b}).IsConn :=
  (isoAdjK2_of_two ⟨a, by simp⟩ ⟨b, by simp⟩ (fun h ↦ hab (congrArg Subtype.val h))
    (fun x ↦ by
      rcases x with ⟨x, hx⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp)
    h1).isConn_iff.mpr adjK2_isConn

private lemma adjP3_sing_block_quot {I : Finset (Fin 3)} (hI : I.Nonempty) (hI2 : I.card = 2)
    (hConn : (adjP3.submat I).IsConn) (a0 b0 : Fin 3) (ha0 : a0 ∈ I) (hb0 : b0 ∈ I)
    (hab0 : a0 ≠ b0) (h1 : adjP3.mat a0 b0 = 1) (u : Fin 3) (hu : u ∉ I)
    (hIu : ∑ x ∈ I, adjP3.mat x u = 1) :
    let P := SymMat.singletonPartialPartition I hI
    let hAdm : adjP3.IsAdm P := (SymMat.isAdm_iff adjP3 P).mpr fun B hB ↦ by
      rw [SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB; exact hB ▸ hConn
    adjP3.admBlocksClass P hAdm = classK2 ∧ adjP3.admQuotClass P = classK2 := by
  intro P hAdm
  have hIeq : I = {a0, b0} := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    (by rw [Finset.card_pair hab0, hI2]) |>.symm
  have hB : adjP3.admBlocksClass P hAdm = classK2 := by
    rw [classK2_def]
    exact admBlocksClass_singleton_iso adjP3 I hI hAdm
      (isoAdjK2_of_two ⟨a0, ha0⟩ ⟨b0, hb0⟩ (fun h ↦ hab0 (congrArg Subtype.val h))
        (fun x : I ↦ by
          rcases x with ⟨x, hx⟩; rw [hIeq] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp) (by simpa using h1))
  have hne : P.parts ≠ {Finset.univ} := fun h ↦ by
    rw [SymMat.singletonPartialPartition_parts] at h
    have hc := congrArg Finset.card (Finset.singleton_injective h); simp [hI2] at hc
  have hact := SymMat.activeVerts_eq_univ_of_isConn adjP3_isConn P hAdm hne
  have hsup : ∀ x : Fin 3, x ∈ P.support ↔ x ∈ I := fun x ↦ by
    simp [P, PartialPartition.mem_support_iff]
  let B₀ : P.parts := ⟨I, by simp [P]⟩
  let a : adjP3.activeVerts P := ⟨Sum.inl B₀, hact.symm ▸ Finset.mem_univ _⟩
  let b : adjP3.activeVerts P := ⟨Sum.inr ⟨u, (hsup u).not.mpr hu⟩, hact.symm ▸ Finset.mem_univ _⟩
  have hab : a ≠ b := fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h)
  have hcard : ∀ x : adjP3.activeVerts P, x = a ∨ x = b := fun ⟨z, _⟩ ↦ by
    cases z with
    | inl B =>
      left; apply Subtype.ext; apply congrArg Sum.inl; apply Subtype.ext
      exact Finset.mem_singleton.mp
        (by simpa only [P, SymMat.singletonPartialPartition_parts] using B.2)
    | inr w =>
      right; apply Subtype.ext; apply congrArg Sum.inr; apply Subtype.ext
      have hwI : w.1 ∉ I := (hsup w.1).not.mp w.2
      by_contra hwu
      have hsub : {u, w.1} ⊆ Iᶜ := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa [Finset.mem_compl]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hwu), Finset.card_compl, Fintype.card_fin, hI2] at hle; omega
  have hab1 : (adjP3.contractAdm P).mat a b = 1 := by
    rw [SymMat.contractAdm_mat, SymMat.contractBlocks_mat_ne _ _ Sum.inl_ne_inr]
    dsimp only [a, b, B₀]; rw [blockFiber_inl, blockFiber_inr]
    simp only [Finset.sum_singleton]; exact hIu
  exact ⟨hB, by
    rw [SymMat.admQuotClass_def, classK2_def, AdjClass.ofSymMat_eq_iff]
    exact ⟨isoAdjK2_of_two a b hab hcard hab1⟩⟩

private lemma adjP3_admFinset_nontrivial_mem {P : adjP3.admFinset}
    (hne : P.1.parts.Nonempty) (hnu : P.1.parts ≠ {Finset.univ}) :
    P.1 = p3P01 ∨ P.1 = p3P12 := by
  have hAdm := (SymMat.isAdm_iff adjP3 P.1).mp (SymMat.mem_admFinset_iff.mp P.2)
  have h1mem : ∀ B ∈ P.1.parts, (1 : Fin 3) ∈ B := fun B hB ↦ by
    have hm := adjP3_noIsolated_mem (P.1.nonempty_of_mem B hB) (hAdm B hB).noIsolated
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp
  obtain ⟨B₀, hB₀⟩ := hne
  have huniq : P.1.parts = {B₀} := by
    ext C; rw [Finset.mem_singleton]
    refine ⟨fun hC ↦ P.1.eq_of_subset_parts (Finset.singleton_nonempty 1) hC hB₀
      (Finset.singleton_subset_iff.mpr (h1mem C hC))
      (Finset.singleton_subset_iff.mpr (h1mem B₀ hB₀)), fun hC ↦ hC ▸ hB₀⟩
  have hm := adjP3_noIsolated_mem (P.1.nonempty_of_mem B₀ hB₀) (hAdm B₀ hB₀).noIsolated
  rcases Finset.mem_insert.mp hm with hEq | hm
  · left; ext B; rw [huniq, p3P01, SymMat.singletonPartialPartition_parts, hEq]
  · rcases Finset.mem_insert.mp hm with hEq | hEq
    · right; ext B; rw [huniq, p3P12, SymMat.singletonPartialPartition_parts, hEq]
    · exfalso; apply hnu; rw [huniq, Finset.mem_singleton.mp hEq]

lemma comul_classP3 :
    let eP3 := HAdj.single classP3 1
    let eK2 := HAdj.single classK2 1
    comulAdjAlgHom eP3 = eP3 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] eP3 + (2 : ℂ) • (eK2 ⊗ₜ[ℂ] eK2) ∧
    comulLitAlgHom eP3 = eP3 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] eP3 + (2 : ℂ) • (eK2 ⊗ₜ[ℂ] eK2) := by
  intro eP3 eK2
  have hc01 := p3_pair_isConn (by decide : (0 : Fin 3) ≠ 1) (by rw [adjP3_mat]; decide)
  have hc12 := p3_pair_isConn (by decide : (1 : Fin 3) ≠ 2) (by rw [adjP3_mat]; decide)
  have hAdm01 : adjP3.IsAdm p3P01 := (SymMat.isAdm_iff adjP3 p3P01).mpr fun B hB ↦ by
    rw [p3P01, SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB; exact hB ▸ hc01
  have hAdm12 : adjP3.IsAdm p3P12 := (SymMat.isAdm_iff adjP3 p3P12).mpr fun B hB ↦ by
    rw [p3P12, SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hB; exact hB ▸ hc12
  let P01 : adjP3.admFinset := ⟨p3P01, SymMat.mem_admFinset_iff.mpr hAdm01⟩
  let P12 : adjP3.admFinset := ⟨p3P12, SymMat.mem_admFinset_iff.mpr hAdm12⟩
  have hne0112 : P01 ≠ P12 := fun h ↦ by
    have hp := Finset.ext_iff.mp (congrArg (fun Q : adjP3.admFinset ↦ Q.1.parts) h) {1, 2}
    have hm1 : ({1, 2} : Finset (Fin 3)) ∈ P12.1.parts := by simp [P12, p3P12]
    have hm2 : ({1, 2} : Finset (Fin 3)) ∈ P01.1.parts := hp.mpr hm1
    simp only [P01, p3P01, SymMat.singletonPartialPartition_parts, Finset.mem_singleton] at hm2
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by rw [← hm2]; simp
    simp at h2
  have hns01 : p3P01.support ≠ Finset.univ := fun h ↦ by
    have h2 : (2 : Fin 3) ∈ p3P01.support := h.symm ▸ Finset.mem_univ 2
    simp [p3P01, PartialPartition.mem_support_iff] at h2
  have hns12 : p3P12.support ≠ Finset.univ := fun h ↦ by
    have h0 : (0 : Fin 3) ∈ p3P12.support := h.symm ▸ Finset.mem_univ 0
    simp [p3P12, PartialPartition.mem_support_iff] at h0
  have hf1 : adjP3.admFinset.attach.filter
      (fun P ↦ P.1.parts.Nonempty ∧ P.1.parts ≠ {Finset.univ}) = {P01, P12} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    refine ⟨fun ⟨hn, hnu⟩ ↦ adjP3_admFinset_nontrivial_mem hn hnu, fun h ↦ ?_⟩
    rcases h with h | h <;> rw [h]
    · exact ⟨by simp [P01, p3P01], fun hu ↦ hns01
        (by ext x; dsimp only [P01] at hu; rw [PartialPartition.mem_support_iff, hu]
            exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨Finset.univ, by simp, Finset.mem_univ _⟩⟩)⟩
    · exact ⟨by simp [P12, p3P12], fun hu ↦ hns12
        (by ext x; dsimp only [P12] at hu; rw [PartialPartition.mem_support_iff, hu]
            exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨Finset.univ, by simp, Finset.mem_univ _⟩⟩)⟩
  have hf2 : adjP3.admFinset.attach.filter
      (fun P ↦ P.1.parts.Nonempty ∧ P.1.support ≠ Finset.univ) = {P01, P12} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    refine ⟨fun ⟨hn, hns⟩ ↦ adjP3_admFinset_nontrivial_mem hn fun h ↦ hns (by
        ext x; simp [PartialPartition.mem_support_iff, h]),
      fun h ↦ by
        rcases h with h | h <;> rw [h]
        · exact ⟨by simp [P01, p3P01], hns01⟩
        · exact ⟨by simp [P12, p3P12], hns12⟩⟩
  have hbq01 := adjP3_sing_block_quot (by simp) (by decide) hc01 0 1 (by simp) (by simp) (by decide)
    (by rw [adjP3_mat]; decide) 2 (by simp) (by simp only [adjP3_mat]; decide)
  have hbq12 := adjP3_sing_block_quot (by simp) (by decide) hc12 1 2 (by simp) (by simp) (by decide)
    (by rw [adjP3_mat]; decide) 0 (by simp) (by simp only [adjP3_mat]; decide)
  have ht01 : HAdj.single (adjP3.admBlocksClass p3P01 hAdm01) 1 ⊗ₜ[ℂ]
      HAdj.single (adjP3.admQuotClass p3P01) 1 = eK2 ⊗ₜ[ℂ] eK2 := by
    dsimp only [p3P01] at hAdm01 ⊢
    rw [hbq01.1, hbq01.2]
  have ht12 : HAdj.single (adjP3.admBlocksClass p3P12 hAdm12) 1 ⊗ₜ[ℂ]
      HAdj.single (adjP3.admQuotClass p3P12) 1 = eK2 ⊗ₜ[ℂ] eK2 := by
    dsimp only [p3P12] at hAdm12 ⊢
    rw [hbq12.1, hbq12.2]
  refine ⟨?_, ?_⟩
  · have hc := comulAdjAlgHom_ofSymMat_isConn adjP3 adjP3_isConn
    dsimp only at hc; dsimp only [eP3]
    rw [classP3_def, hc, hf1, Finset.sum_pair hne0112]
    change HAdj.single (AdjClass.ofSymMat adjP3 _) 1 ⊗ₜ[ℂ] 1 +
      1 ⊗ₜ[ℂ] HAdj.single (AdjClass.ofSymMat adjP3 _) 1 + (_ + _) = _
    rw [ht01, ht12, two_smul]
  · have hc := comulLitAlgHom_ofSymMat_isConn adjP3 adjP3_isConn
    dsimp only [eP3]
    rw [classP3_def, hc, comulLitConnTerm_def, hf2, Finset.sum_pair hne0112]
    change HAdj.single (AdjClass.ofSymMat adjP3 _) 1 ⊗ₜ[ℂ] 1 +
      1 ⊗ₜ[ℂ] HAdj.single (AdjClass.ofSymMat adjP3 _) 1 + (_ + _) = _
    rw [ht01, ht12, two_smul]

/-! ### 6. Equation (2.15) (`main.tex`:1868–1870): literal antipode double-counts `-x` at `n = 1` -/

/-- Literal Equation (2.15) antipode formula (`main.tex`:1868–1870) truncated at `N ≥ 1`,
retaining the `n = 1` term `-x` inside the sum alongside the leading `-x`. -/
noncomputable def antipodeLit (N : ℕ) (x : HAdj) : HAdj :=
  -x + ∑ n ∈ Finset.Icc 1 N, (-1 : ℤ) ^ n • iterMulAdj (n - 1) (iterReducedComulAdj (n - 1) x)

private lemma iterReducedComulAdj_succ_one (k : ℕ) :
    iterReducedComulAdj (k + 1) (1 : HAdj) = 0 := by
  rw [iterReducedComulAdj_succ_apply, reducedComulAdj_one, map_zero]
  rfl

private lemma iterReducedComulAdj_succ_eK2 (k : ℕ) :
    iterReducedComulAdj (k + 1) (HAdj.single classK2 1) = 0 := by
  have h1 : iterReducedComulAdj 1 (HAdj.single classK2 1) = 0 := by
    have h := (reducedComul_iterated_eq_zero classK2_isConn).2
    rwa [classK2_degree] at h
  have hred : reducedComulAdj (HAdj.single classK2 1) = 0 := by rwa [← iterReducedComulAdj_one]
  rw [iterReducedComulAdj_succ_apply, hred, map_zero]
  rfl

private lemma antipodeLit_of_prim {x : HAdj} (hx : ∀ k : ℕ, iterReducedComulAdj (k + 1) x = 0)
    {N : ℕ} (hN : 1 ≤ N) : antipodeLit N x = (-2 : ℂ) • x := by
  rw [antipodeLit, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)]
  have hrest : ∑ n ∈ (Finset.Icc 1 N).erase 1,
      (-1 : ℤ) ^ n • iterMulAdj (n - 1) (iterReducedComulAdj (n - 1) x) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hn
    have hn1 := (Finset.mem_Icc.mp hm).1
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    rw [hk, hx k, map_zero, smul_zero]
  rw [hrest, add_zero]
  have h1 : (-1 : ℤ) ^ 1 • iterMulAdj (1 - 1) (iterReducedComulAdj (1 - 1) x) = -x := by
    rw [show (1 - 1 : ℕ) = 0 from rfl, iterReducedComulAdj_zero_apply]; change (-1 : ℤ) • x = -x
    simp
  rw [h1, ← neg_add, ← two_smul ℂ x, ← neg_smul]

/-- Erratum 6 (Equation (2.15), `main.tex`:1868–1870): for any truncation `N ≥ 1`, literal
`antipodeLit N` evaluates to `-2 • 1 ≠ 1` on `{0}` and `-2 • {K₂} ≠ -{K₂}` on primitive `{K₂}`,
violating the Hopf antipode axioms `(m ∘ (S ⊗ id) ∘ Δ) = u ∘ ε`. -/
theorem erratum_eq_2_15_antipode_fails {N : ℕ} (hN : 1 ≤ N) :
    let eK2 := HAdj.single classK2 1
    antipodeLit N 1 = (-2 : ℂ) • (1 : HAdj) ∧
      antipodeLit N 1 ≠ HopfAlgebra.antipode ℂ (1 : HAdj) ∧
      antipodeLit N 1 * 1 ≠ algebraMap ℂ HAdj (Coalgebra.counit (R := ℂ) (1 : HAdj)) ∧
      antipodeLit N eK2 = (-2 : ℂ) • eK2 ∧
      antipodeLit N eK2 ≠ HopfAlgebra.antipode ℂ eK2 ∧
      antipodeLit N eK2 * 1 + antipodeLit N 1 * eK2 = (-4 : ℂ) • eK2 ∧
      antipodeLit N eK2 * 1 + antipodeLit N 1 * eK2 ≠
        algebraMap ℂ HAdj (Coalgebra.counit (R := ℂ) eK2) ∧
      antipodeLit N eK2 * 1 + 1 * eK2 ≠
        algebraMap ℂ HAdj (Coalgebra.counit (R := ℂ) eK2) := by
  intro eK2
  have hS1 := antipodeLit_of_prim iterReducedComulAdj_succ_one hN
  have hSK2 := antipodeLit_of_prim iterReducedComulAdj_succ_eK2 hN
  have hTrue1 : HopfAlgebra.antipode ℂ (1 : HAdj) = 1 := HopfAlgebra.antipode_one
  have hTrueK2 : HopfAlgebra.antipode ℂ eK2 = -eK2 := by
    have ht := eq_2_15_antipode_takeuchi_of_isConn classK2_isConn
    dsimp only at ht
    rw [classK2_degree, show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty, add_zero] at ht
    exact ht
  have hconv : antipodeLit N eK2 * 1 + antipodeLit N 1 * eK2 = (-4 : ℂ) • eK2 := by
    rw [hSK2, hS1, mul_one, smul_mul_assoc, one_mul, ← add_smul]
    congr 1; norm_num
  have hEps1 : algebraMap ℂ HAdj (Coalgebra.counit (R := ℂ) (1 : HAdj)) = 1 := by
    rw [Bialgebra.counit_one, map_one]
  have hEpsK2 : algebraMap ℂ HAdj (Coalgebra.counit (R := ℂ) eK2) = 0 := by
    rw [hadj_counit_def, AlgHom.toLinearMap_apply, counitAdjAlgHom_single, one_mul,
      counitAdjMonoidHom_of_ne_one classK2_ne_one, map_zero]
  refine ⟨hS1, fun h ↦ ?_, fun h ↦ ?_, hSK2, fun h ↦ ?_, hconv, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hS1, hTrue1] at h
    have hc := congrArg (fun a : HAdj ↦ a.coeff 1) h
    rw [← HAdj.single_one_one] at hc
    simp only [HAdj.coeff_smul, HAdj.coeff_single, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
    norm_num at hc
  · rw [hS1, mul_one, hEps1] at h
    have hc := congrArg (fun a : HAdj ↦ a.coeff 1) h
    rw [← HAdj.single_one_one] at hc
    simp only [HAdj.coeff_smul, HAdj.coeff_single, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
    norm_num at hc
  · rw [hSK2, hTrueK2, ← neg_one_smul ℂ eK2] at h
    have hc := congrArg (fun a : HAdj ↦ a.coeff classK2) h
    simp only [eK2, HAdj.coeff_smul, HAdj.coeff_single, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
    norm_num at hc
  · rw [hconv, hEpsK2] at h
    have hc := congrArg (fun a : HAdj ↦ a.coeff classK2) h
    simp only [eK2, HAdj.coeff_smul, HAdj.coeff_single, HAdj.coeff_zero, Finsupp.coe_smul,
      Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at hc
    norm_num at hc
  · rw [hSK2, mul_one, one_mul, hEpsK2] at h
    have hc := congrArg (fun a : HAdj ↦ a.coeff classK2) h
    simp only [eK2, HAdj.coeff_add, HAdj.coeff_smul, HAdj.coeff_single, HAdj.coeff_zero,
      Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero,
      Pi.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
    norm_num at hc

end Papers.arxiv_2309_05009
