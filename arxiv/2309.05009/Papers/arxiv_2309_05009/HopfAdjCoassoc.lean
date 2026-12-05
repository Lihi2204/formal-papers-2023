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

public import Papers.arxiv_2309_05009.HopfAdjRefinement

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel

/-!
# Coassociativity of the Adjacency-Matrix Coproducts (Theorem 2.1)

Completes Definition 2.4 (connected-class coproduct expansion, Eq. (2.14)) and Theorem 2.1
(coassociativity of `Δ` on both `HAdjExt` and `HAdj`) in Section 2.3 of Zhou Mai
(`arXiv:2309.05009v1`).

## Main declarations

- `Papers.arxiv_2309_05009.comulAdjAlgHom_ofSymMat_isConn` and
  `Papers.arxiv_2309_05009.comulAdjExtAlgHom_ofExtSymMat_isConn`: connected-class coproduct
  expansion (repaired Eq. (2.14)).
- `Papers.arxiv_2309_05009.comulAdjExtAlgHom_coassoc` and
  `Papers.arxiv_2309_05009.thm_2_1_coassoc`: Theorem 2.1 for `HAdjExt` and `HAdj`.

## Source correspondence

Formalizes Definition 2.4 (Equation (2.14)) and Theorem 2.1 of Zhou Mai, *Dual of the Hopf
Algebra Consisting of the Adjacency Matrices*, `arXiv:2309.05009v1`
(`main.tex`, lines 1659–1795 and 1873–1885).

## Formalization Notes

1. Equation (2.14) (`main.tex`:1669–1673) and the proof of Theorem 2.1 (`main.tex`:1714–1790) sum
   over proper nonempty subsets `I ⊂ [m], I ≠ [m]` rather than over all admissible multi-block
   partitions `P ∈ Adm(M)`. On the `4`-vertex path `P_4`, the spanning two-block partition
   `{{0, 1}, {2, 3}} ∈ Adm(P_4)` covers `[4]` with `(P_4)_{[4]} = P_4` connected, so restricting
   to `I ≠ [4]` omits `{K_2 ⊕ K_2} ⊗ {K_2}` from `Δ(P_4)` and breaks coassociativity (`6 ≠ 4`
   on `K_2 ⊗ K_2 ⊗ K_2`). Formalized over `Adm(M)` in `HopfAdj.lean` and proved coassociative
   below (`P_4` counterexample in `ErrataHopfP4.lean`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators TensorProduct

/-! ### Monoid-algebra singletons and Eq. (2.14) connected-class expansion -/

private lemma hadjExt_single_prod {ι : Type*} (s : Finset ι) (f : ι → ExtAdjClass) :
    HAdjExt.single (∏ i ∈ s, f i) (1 : ℂ) = ∏ i ∈ s, HAdjExt.single (f i) (1 : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, HAdjExt.single_mul_single, one_mul]

/-- Connected-class coproduct expansion in `HAdjExt` (extended repaired Eq. (2.14)). -/
theorem comulAdjExtAlgHom_ofExtSymMat_isConn {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (hE : E.IsConn) :
    let hNoIso : E.mat.NoIsolated := ((ExtSymMat.isConn_iff E).mp hE).noIsolated
    let e : HAdjExt := HAdjExt.single (ExtAdjClass.ofExtSymMat E hNoIso) (1 : ℂ)
    comulAdjExtAlgHom e = e ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] e +
      ∑ P ∈ E.mat.admFinset.attach.filter
          (fun P ↦ P.1.parts.Nonempty ∧ P.1.parts ≠ {Finset.univ}),
        HAdjExt.single (E.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2))
            (1 : ℂ) ⊗ₜ[ℂ]
          HAdjExt.single (E.contractAdmClass P.1) (1 : ℂ) := by
  intro hNoIso e
  have hM : E.mat.IsConn := (ExtSymMat.isConn_iff E).mp hE
  have : Nonempty V := hM.nontrivial.to_nonempty
  let P₀ : E.mat.admFinset :=
    ⟨PartialPartition.empty Finset.univ, SymMat.mem_admFinset_iff.mpr (isAdm_empty E.mat)⟩
  let P₁ : E.mat.admFinset :=
    ⟨univPart V, SymMat.mem_admFinset_iff.mpr (isAdm_univPart hM)⟩
  have hne01 : P₀ ≠ P₁ := fun h ↦ by
    have hparts := congrArg (fun P : E.mat.admFinset ↦ P.1.parts) h
    have hmem : (Finset.univ : Finset V) ∈ (P₀.1).parts := by
      rw [hparts]; exact univPart_parts V ▸ Finset.mem_singleton_self _
    exact Finset.notMem_empty _ (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ hmem)
  have hmemP₁ : P₁ ∈ E.mat.admFinset.attach := Finset.mem_attach _ P₁
  have hmemP₀ : P₀ ∈ E.mat.admFinset.attach.erase P₁ :=
    Finset.mem_erase.mpr ⟨hne01, Finset.mem_attach _ P₀⟩
  have hfilt : (E.mat.admFinset.attach.erase P₁).erase P₀ =
      E.mat.admFinset.attach.filter (fun P ↦ P.1.parts.Nonempty ∧ P.1.parts ≠ {Finset.univ}) := by
    ext P
    simp only [Finset.mem_erase, Finset.mem_attach, and_true, Finset.mem_filter, true_and]
    constructor
    · rintro ⟨hneP₀, hneP₁⟩
      refine ⟨Finset.nonempty_iff_ne_empty.mpr fun he ↦ hneP₀ ?_, fun hu ↦ hneP₁ ?_⟩
      · apply Subtype.ext; ext B
        simp only [he, P₀, PartialPartition.empty_parts, Finset.notMem_empty]
      · apply Subtype.ext; ext B
        simp only [hu, P₁, univPart_parts]
    · rintro ⟨hne, hnu⟩
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hparts := congrArg (fun Q : E.mat.admFinset ↦ Q.1.parts) h
        change P.1.parts = (PartialPartition.empty Finset.univ).parts at hparts
        rw [PartialPartition.empty_parts] at hparts
        exact hne.ne_empty hparts
      · have hparts := congrArg (fun Q : E.mat.admFinset ↦ Q.1.parts) h
        change P.1.parts = (univPart V).parts at hparts
        rw [univPart_parts] at hparts
        exact hnu hparts
  rw [comulAdjExtAlgHom_single, one_smul, comulAdjExtMonoidHom_ofExtSymMat,
    ExtSymMat.comulSum_def, ← Finset.add_sum_erase _ _ hmemP₁, ← Finset.add_sum_erase _ _ hmemP₀,
    hfilt]
  have ht1 : HAdjExt.single (E.admBlocksClass P₁.1 (SymMat.mem_admFinset_iff.mp P₁.2))
      (1 : ℂ) ⊗ₜ[ℂ] HAdjExt.single (E.contractAdmClass P₁.1) (1 : ℂ) = e ⊗ₜ[ℂ] 1 := by
    dsimp only [P₁]
    rw [extAdmBlocksClass_univPart E hE, extContractAdmClass_univPart E,
      HAdjExt.single_one_one]
  have ht0 : HAdjExt.single (E.admBlocksClass P₀.1 (SymMat.mem_admFinset_iff.mp P₀.2))
      (1 : ℂ) ⊗ₜ[ℂ] HAdjExt.single (E.contractAdmClass P₀.1) (1 : ℂ) = 1 ⊗ₜ[ℂ] e := by
    dsimp only [P₀]
    rw [extAdmBlocksClass_empty E, extContractAdmClass_empty E hNoIso,
      HAdjExt.single_one_one]
  rw [ht1, ht0, add_assoc]

/-- Connected-class coproduct expansion in `HAdj` (`main.tex` Eq. (2.14), repaired over all
admissible nontrivial partial partitions `P ∈ Adm(M)` with `∅ ≠ P.parts ≠ {Finset.univ}`). -/
theorem comulAdjAlgHom_ofSymMat_isConn {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (hM : M.IsConn) :
    let e : HAdj := HAdj.single (AdjClass.ofSymMat M hM.noIsolated) (1 : ℂ)
    comulAdjAlgHom e = e ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] e +
      ∑ P ∈ M.admFinset.attach.filter
          (fun P ↦ P.1.parts.Nonempty ∧ P.1.parts ≠ {Finset.univ}),
        HAdj.single (M.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2))
            (1 : ℂ) ⊗ₜ[ℂ]
          HAdj.single (M.admQuotClass P.1) (1 : ℂ) := by
  intro e
  have hE : M.toZeroExt.IsConn := (ExtSymMat.isConn_iff _).mpr hM
  have hExt := congrArg (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom)
    (comulAdjExtAlgHom_ofExtSymMat_isConn M.toZeroExt hE)
  have hL : (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom)
      (comulAdjExtAlgHom (HAdjExt.single
        (ExtAdjClass.ofExtSymMat M.toZeroExt hM.noIsolated) (1 : ℂ))) = comulAdjAlgHom e := by
    have hcomp := AlgHom.congr_fun forgetExtAlgHom_intertwines_comul
      (HAdjExt.single (ExtAdjClass.ofExtSymMat M.toZeroExt hM.noIsolated) (1 : ℂ))
    simpa [e] using hcomp
  rw [hL, map_add, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    map_one, forgetExtAlgHom_single, ExtAdjClass.forgetExtMonoidHom_ofExtSymMat] at hExt
  rw [hExt, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Algebra.TensorProduct.map_tmul, forgetExtAlgHom_single, forgetExtAlgHom_single]
  congr 2
  · rw [ExtSymMat.admBlocksClass_def, SymMat.admBlocksClass_def, map_prod]
    exact Finset.prod_congr rfl fun B _ ↦ ExtAdjClass.forgetExtMonoidHom_ofExtSymMat _ _
  · rw [ExtSymMat.contractAdmClass_def, SymMat.admQuotClass_def,
      ExtAdjClass.forgetExtMonoidHom_ofExtSymMat, AdjClass.ofSymMat_eq_iff]
    exact ⟨{ toEquiv := Equiv.refl _
             map_mat := fun z w ↦ by
               change (M.toZeroExt.contractBlocks P.1).mat.mat z.1 w.1 =
                 (M.contractAdm P.1).mat z w
               rw [ExtSymMat.contractBlocks_mat, M.contractAdm_mat] }⟩

/-! ### Nested refinement bijections for Theorem 2.1 -/

private abbrev RefPair {V : Type*} [Fintype V] [DecidableEq V] (M : SymMat V) : Type _ :=
  {pq : PartialPartition (Finset.univ : Finset V) × PartialPartition (Finset.univ : Finset V) //
    M.IsAdm pq.1 ∧ M.IsAdm pq.2 ∧ pq.1.Refines pq.2}

private def submatMapIso {V : Type*} (M : SymMat V) (C : Finset V)
    (B₀ : Finset C) :
    MatrixIso ((M.submat C).submat B₀)
      (M.submat (B₀.map ⟨Subtype.val, Subtype.val_injective⟩)) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦
        let h := Finset.mem_map.mp y.2
        ⟨⟨y.1, h.choose_spec.2 ▸ h.choose.2⟩, by
          rw [show (⟨y.1, h.choose_spec.2 ▸ h.choose.2⟩ : C) = h.choose from
            Subtype.ext h.choose_spec.2.symm]
          exact h.choose_spec.1⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_mat _ _ := rfl

private lemma isAdm_restrictTo {V : Type*} [Fintype V] [DecidableEq V] {M : SymMat V}
    {P : PartialPartition (Finset.univ : Finset V)} (hP : M.IsAdm P) (C : Finset V) :
    (M.submat C).IsAdm (P.restrictTo C) := by
  rw [SymMat.isAdm_iff]
  intro c hc
  rw [PartialPartition.restrictTo_parts] at hc
  obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
  exact (SymMat.submatNestedIso hBC M).isConn_iff.mpr ((SymMat.isAdm_iff M P).mp hP B hBP)

private lemma restrictTo_eq_univPart_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {P : PartialPartition (Finset.univ : Finset V)} {C : Finset V} (hCP : C ∈ P.parts) :
    have : Nonempty C := (P.nonempty_of_mem C hCP).coe_sort
    P.restrictTo C = univPart C := by
  have : Nonempty C := (P.nonempty_of_mem C hCP).coe_sort
  ext c
  rw [PartialPartition.restrictTo_parts, univPart_parts, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨B, hB⟩, _, rfl⟩
    obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
    have hEq : B = C := P.eq_of_subset_parts (P.nonempty_of_mem B hBP) hBP hCP
      (Finset.Subset.refl B) hBC
    subst hEq
    ext x; simp
  · rintro rfl
    exact ⟨⟨C, Finset.mem_filter.mpr ⟨hCP, Finset.Subset.refl C⟩⟩, Finset.mem_attach _ _,
      by ext x; simp⟩

private lemma restrictTo_parts_ne_univ_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {P : PartialPartition (Finset.univ : Finset V)} {C : Finset V} (hCnP : C ∉ P.parts) :
    (P.restrictTo C).parts ≠ {Finset.univ} := by
  intro hEq
  have huniv : Finset.univ ∈ (P.restrictTo C).parts := hEq ▸ Finset.mem_singleton_self _
  rw [PartialPartition.restrictTo_parts, Finset.mem_image] at huniv
  obtain ⟨⟨B, hB⟩, _, hBc⟩ := huniv
  obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
  have hCB : C ⊆ B := fun v hvC ↦ by
    have hv : (⟨v, hvC⟩ : C) ∈ C.attach.filter fun x ↦ x.1 ∈ B := hBc ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp hv).2
  exact hCnP (le_antisymm hCB hBC ▸ hBP)

private noncomputable def rhsToRefPairEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) :
    (Σ P : M.admFinset,
      {R : PartialPartition (Finset.univ : Finset (BlockQuotVert P.1)) //
        (M.contractBlocks P.1).IsAdm R}) ≃ RefPair M where
  toFun pr :=
    ⟨(pr.1.1, pr.1.1.liftBlocks pr.2.1),
      SymMat.mem_admFinset_iff.mp pr.1.2,
      isAdm_liftBlocks (SymMat.mem_admFinset_iff.mp pr.1.2) pr.2.2,
      pr.1.1.refines_liftBlocks pr.2.1⟩
  invFun pq :=
    ⟨⟨pq.1.1, SymMat.mem_admFinset_iff.mpr pq.2.1⟩,
      ⟨pq.1.1.quotientBlocks pq.1.2 pq.2.2.2,
        isAdm_quotientBlocks pq.2.1 pq.2.2.1 pq.2.2.2⟩⟩
  left_inv pr := by
    rcases pr with ⟨⟨P, hP⟩, ⟨R, hR⟩⟩
    have hnoSing : ∀ J ∈ R.parts, ∀ B : P.parts, J ≠ {Sum.inl B} := fun J hJR B hEq ↦ by
      obtain ⟨a, b, hab⟩ := ((SymMat.isAdm_iff _ R).mp hR J hJR).nontrivial
      have ha : a.1 = Sum.inl B := Finset.mem_singleton.mp (hEq ▸ a.2)
      have hb : b.1 = Sum.inl B := Finset.mem_singleton.mp (hEq ▸ b.2)
      exact hab (Subtype.ext (ha.trans hb.symm))
    have hQR := (prop_2_8_refinement_converse M P R hnoSing).1
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hQR))
  right_inv pq := by
    rcases pq with ⟨⟨P, Q⟩, ⟨hP, hQ, hPQ⟩⟩
    exact Subtype.ext (Prod.ext rfl (liftBlocks_quotientBlocks hPQ))

private noncomputable def lhsAssemblePart {V : Type*} [Fintype V] [DecidableEq V]
    {M : SymMat V} (Q : M.admFinset)
    (f : ∀ C : Q.1.parts, (M.submat C.1).admFinset) :
    PartialPartition (Finset.univ : Finset V) where
  parts := Finset.univ.biUnion fun C : Q.1.parts ↦
    (f C).1.parts.image (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hB := by
    obtain ⟨C, _, hB'⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨x, hx⟩ := (f C).1.nonempty_of_mem B₀ hB₀
    exact ⟨x.1, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  pairwiseDisjoint _ h₁ _ h₂ hne := by
    obtain ⟨C₁, _, h₁'⟩ := Finset.mem_biUnion.mp h₁
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp h₁'
    obtain ⟨C₂, _, h₂'⟩ := Finset.mem_biUnion.mp h₂
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp h₂'
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hv₁
    obtain ⟨x₂, hx₂, hEq⟩ := Finset.mem_map.mp hv₂
    by_cases hC : C₁ = C₂
    · subst hC
      have hneB : B₁ ≠ B₂ := fun h ↦ hne (by subst h; rfl)
      have hxEq : x₂ = x₁ := Subtype.ext hEq
      exact Finset.disjoint_left.mp ((f C₁).1.pairwiseDisjoint hB₁ hB₂ hneB) hx₁ (hxEq ▸ hx₂)
    · have hneC : C₁.1 ≠ C₂.1 := fun h ↦ hC (Subtype.ext h)
      have hxEq : x₁.1 = x₂.1 := hEq.symm
      exact Finset.disjoint_left.mp (Q.1.pairwiseDisjoint C₁.2 C₂.2 hneC) x₁.2 (hxEq ▸ x₂.2)

private lemma lhsAssemblePart_parts {V : Type*} [Fintype V] [DecidableEq V]
    {M : SymMat V} (Q : M.admFinset) (f : ∀ C : Q.1.parts, (M.submat C.1).admFinset) :
    (lhsAssemblePart Q f).parts = Finset.univ.biUnion fun C : Q.1.parts ↦
      (f C).1.parts.image (Finset.map ⟨Subtype.val, Subtype.val_injective⟩) :=
  rfl

private lemma lhsAssemblePart_isAdm {V : Type*} [Fintype V] [DecidableEq V]
    {M : SymMat V} (Q : M.admFinset) (f : ∀ C : Q.1.parts, (M.submat C.1).admFinset) :
    M.IsAdm (lhsAssemblePart Q f) := by
  rw [SymMat.isAdm_iff]
  intro B hB
  rw [lhsAssemblePart_parts, Finset.mem_biUnion] at hB
  obtain ⟨C, _, hB'⟩ := hB
  obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB'
  exact (submatMapIso M C.1 B₀).isConn_iff.mp
    ((SymMat.isAdm_iff (M.submat C.1) _).mp (SymMat.mem_admFinset_iff.mp (f C).2) B₀ hB₀)

private lemma lhsAssemblePart_refines {V : Type*} [Fintype V] [DecidableEq V]
    {M : SymMat V} (Q : M.admFinset) (f : ∀ C : Q.1.parts, (M.submat C.1).admFinset) :
    (lhsAssemblePart Q f).Refines Q.1 := by
  rw [PartialPartition.refines_iff]
  intro B hB
  rw [lhsAssemblePart_parts, Finset.mem_biUnion] at hB
  obtain ⟨C, _, hB'⟩ := hB
  obtain ⟨B₀, _, rfl⟩ := Finset.mem_image.mp hB'
  exact ⟨C.1, C.2, fun v hv ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2⟩

private lemma restrictTo_lhsAssemblePart {V : Type*} [Fintype V] [DecidableEq V]
    {M : SymMat V} (Q : M.admFinset) (f : ∀ C : Q.1.parts, (M.submat C.1).admFinset)
    (C : Q.1.parts) :
    (lhsAssemblePart Q f).restrictTo C.1 = (f C).1 := by
  ext B₀
  rw [PartialPartition.restrictTo_parts, Finset.mem_image]
  constructor
  · rintro ⟨⟨B, hB⟩, _, rfl⟩
    obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
    rw [lhsAssemblePart_parts, Finset.mem_biUnion] at hBP
    obtain ⟨C', _, hB'⟩ := hBP
    obtain ⟨B₀', hB₀', rfl⟩ := Finset.mem_image.mp hB'
    obtain ⟨x, hx⟩ := (f C').1.nonempty_of_mem B₀' hB₀'
    have hxC : x.1 ∈ C.1 := hBC (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    have hCC' : C' = C := Subtype.ext (Q.1.eq_of_subset_parts (Finset.singleton_nonempty x.1)
      C'.2 C.2 (Finset.singleton_subset_iff.mpr x.2) (Finset.singleton_subset_iff.mpr hxC))
    subst hCC'
    have hEq : C'.1.attach.filter (fun y ↦
        y.1 ∈ B₀'.map ⟨Subtype.val, Subtype.val_injective⟩) = B₀' := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨z, hz, hyz⟩ ↦ Subtype.ext hyz ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
    rwa [hEq]
  · intro hB₀
    refine ⟨⟨B₀.map ⟨Subtype.val, Subtype.val_injective⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C,
          Finset.mem_image.mpr ⟨B₀, hB₀, rfl⟩⟩,
        fun v hv ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨z, hz, hyz⟩ ↦ Subtype.ext hyz ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩

private lemma lhsAssemblePart_restrictTo {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P Q : PartialPartition (Finset.univ : Finset V))
    (hP : M.IsAdm P) (hQ : M.IsAdm Q) (hPQ : P.Refines Q) :
    lhsAssemblePart ⟨Q, SymMat.mem_admFinset_iff.mpr hQ⟩
      (fun C ↦ ⟨P.restrictTo C.1, SymMat.mem_admFinset_iff.mpr (isAdm_restrictTo hP C.1)⟩) = P := by
  ext B
  rw [lhsAssemblePart_parts, Finset.mem_biUnion]
  constructor
  · rintro ⟨C, _, hB'⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB'
    rw [PartialPartition.restrictTo_parts] at hc
    obtain ⟨⟨B', hB'mem⟩, _, hcEq⟩ := Finset.mem_image.mp hc
    obtain ⟨hB'P, hB'C⟩ := Finset.mem_filter.mp hB'mem
    have hEq : (C.1.attach.filter fun x ↦ x.1 ∈ B').map
        ⟨Subtype.val, Subtype.val_injective⟩ = B' := by
      ext v
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, hB'C hv⟩, hv, rfl⟩⟩
    rwa [← hcEq, hEq]
  · intro hBP
    obtain ⟨C, hCQ, hBC⟩ := (PartialPartition.refines_iff P Q).mp hPQ B hBP
    refine ⟨⟨C, hCQ⟩, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨C.attach.filter fun x ↦ x.1 ∈ B,
        PartialPartition.restrictTo_parts P C ▸
          Finset.mem_image.mpr ⟨⟨B, Finset.mem_filter.mpr ⟨hBP, hBC⟩⟩,
            Finset.mem_attach _ _, rfl⟩,
        ?_⟩⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, hBC hv⟩, hv, rfl⟩⟩

private noncomputable def lhsToRefPairEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) :
    (Σ Q : M.admFinset, ∀ C : Q.1.parts, (M.submat C.1).admFinset) ≃ RefPair M where
  toFun qf :=
    ⟨(lhsAssemblePart qf.1 qf.2, qf.1.1),
      lhsAssemblePart_isAdm qf.1 qf.2,
      SymMat.mem_admFinset_iff.mp qf.1.2,
      lhsAssemblePart_refines qf.1 qf.2⟩
  invFun pq :=
    ⟨⟨pq.1.2, SymMat.mem_admFinset_iff.mpr pq.2.2.1⟩,
      fun C ↦ ⟨pq.1.1.restrictTo C.1, SymMat.mem_admFinset_iff.mpr
        (isAdm_restrictTo pq.2.1 C.1)⟩⟩
  left_inv qf := by
    rcases qf with ⟨Q, f⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun C ↦ Subtype.ext (restrictTo_lhsAssemblePart Q f C)))
  right_inv pq := by
    rcases pq with ⟨⟨P, Q⟩, ⟨hP, hQ, hPQ⟩⟩
    exact Subtype.ext (Prod.ext (lhsAssemblePart_restrictTo M P Q hP hQ hPQ) rfl)

private lemma extAdmBlocksClass_lift_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P Q : PartialPartition (Finset.univ : Finset V))
    (hP : E.mat.IsAdm P) (_hQ : E.mat.IsAdm Q) (hPQ : P.Refines Q) :
    E.admBlocksClass P hP =
      ∏ C : Q.parts,
        (E.submat C.1).admBlocksClass (P.restrictTo C.1) (isAdm_restrictTo hP C.1) := by
  have hPQ' := (PartialPartition.refines_iff P Q).mp hPQ
  let fib : Finset V → Finset (Finset V) := fun C ↦ P.parts.filter fun B ↦ B ⊆ C
  have hdisj : (Q.parts : Set (Finset V)).PairwiseDisjoint fib := by
    intro C₁ h₁ C₂ h₂ hne
    change Disjoint (fib C₁) (fib C₂)
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    obtain ⟨hBP, hBC₁⟩ := Finset.mem_filter.mp hB₁
    have hBC₂ := (Finset.mem_filter.mp hB₂).2
    exact hne (Q.eq_of_subset_parts (P.nonempty_of_mem B hBP) h₁ h₂ hBC₁ hBC₂)
  have hbiU : P.parts = Q.parts.biUnion fib := by
    ext B
    simp only [Finset.mem_biUnion, fib, Finset.mem_filter]
    exact ⟨fun hBP ↦ let ⟨C, hCQ, hBC⟩ := hPQ' B hBP; ⟨C, hCQ, hBP, hBC⟩,
      fun ⟨_, _, hBP, _⟩ ↦ hBP⟩
  let g : Finset V → ExtAdjClass := fun B ↦
    if hB : B ∈ P.parts then
      have hConn : (E.submat B).mat.IsConn := by
        change (E.mat.submat B).IsConn
        exact (SymMat.isAdm_iff E.mat P).mp hP B hB
      ExtAdjClass.ofExtSymMat (E.submat B) hConn.noIsolated
    else 1
  have hLHS_g : (∏ B : P.parts, ExtAdjClass.ofExtSymMat (E.submat B.1)
      ((SymMat.isAdm_iff E.mat P).mp hP B.1 B.2).noIsolated) = ∏ B : P.parts, g B.1 := by
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    simp only [g, B.2, ↓reduceDIte]
  have hSubAdm : ∀ C : Q.parts, (E.submat C.1).mat.IsAdm (P.restrictTo C.1) := fun C ↦ by
    change (E.mat.submat C.1).IsAdm (P.restrictTo C.1)
    exact isAdm_restrictTo hP C.1
  have hRHS_eq :
      (∏ C : Q.parts, (E.submat C.1).admBlocksClass (P.restrictTo C.1)
        (isAdm_restrictTo hP C.1)) =
      ∏ C : Q.parts, (E.submat C.1).admBlocksClass (P.restrictTo C.1) (hSubAdm C) := by
    refine Finset.prod_congr rfl fun C _ ↦ ?_
    rfl
  rw [hRHS_eq, ExtSymMat.admBlocksClass_def, hLHS_g]
  have hProdP : (∏ B : P.parts, g B.1) = ∏ B ∈ P.parts, g B := by
    convert Finset.prod_coe_sort P.parts g
  rw [hProdP, hbiU, Finset.prod_biUnion hdisj, ← Finset.prod_coe_sort Q.parts]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  let eC : fib C.1 ≃ (P.restrictTo C.1).parts :=
    { toFun := fun B ↦ ⟨C.1.attach.filter fun x ↦ x.1 ∈ B.1,
        PartialPartition.restrictTo_parts P C.1 ▸
          Finset.mem_image.mpr ⟨⟨B.1, B.2⟩, Finset.mem_attach _ _, rfl⟩⟩
      invFun := fun c ↦
        have hc : c.1 ∈ ((P.parts.filter fun B ↦ B ⊆ C.1).attach.image
            fun B ↦ C.1.attach.filter fun x ↦ x.1 ∈ B.1) := by
          simpa only [PartialPartition.restrictTo_parts] using c.2
        ⟨(Finset.mem_image.mp hc).choose.1, (Finset.mem_image.mp hc).choose.2⟩
      left_inv := fun B ↦ by
        apply Subtype.ext
        have hc : C.1.attach.filter (fun x ↦ x.1 ∈ B.1) ∈
            ((P.parts.filter fun D ↦ D ⊆ C.1).attach.image
              fun D ↦ C.1.attach.filter fun x ↦ x.1 ∈ D.1) :=
          Finset.mem_image.mpr ⟨⟨B.1, B.2⟩, Finset.mem_attach _ _, rfl⟩
        set D := (Finset.mem_image.mp hc).choose
        have hEq : C.1.attach.filter (fun x ↦ x.1 ∈ D.1) =
            C.1.attach.filter (fun x ↦ x.1 ∈ B.1) := (Finset.mem_image.mp hc).choose_spec.2
        have hDB := Finset.mem_filter.mp D.2
        have hBB := Finset.mem_filter.mp B.2
        ext v
        constructor
        · intro hv
          have hm : (⟨v, hDB.2 hv⟩ : C.1) ∈ C.1.attach.filter fun x ↦ x.1 ∈ D.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩
          rw [hEq] at hm
          exact (Finset.mem_filter.mp hm).2
        · intro hv
          have hm : (⟨v, hBB.2 hv⟩ : C.1) ∈ C.1.attach.filter fun x ↦ x.1 ∈ B.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩
          rw [← hEq] at hm
          exact (Finset.mem_filter.mp hm).2
      right_inv := fun c ↦ by
        apply Subtype.ext
        have hc : c.1 ∈ ((P.parts.filter fun B ↦ B ⊆ C.1).attach.image
            fun B ↦ C.1.attach.filter fun x ↦ x.1 ∈ B.1) := by
          simpa only [PartialPartition.restrictTo_parts] using c.2
        exact (Finset.mem_image.mp hc).choose_spec.2 }
  rw [ExtSymMat.admBlocksClass_def, ← Finset.prod_coe_sort (fib C.1) g]
  refine Fintype.prod_equiv eC _ _ fun B ↦ ?_
  obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp B.2
  simp only [g, hBP, ↓reduceDIte, eC, Equiv.coe_fn_mk]
  exact (ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨extSubmatNestedIso E hBC⟩).symm

private lemma extContractBlocks_admBlocksClass_quotientBlocks {V : Type*} [Fintype V]
    [DecidableEq V] (E : ExtSymMat V) (P Q : PartialPartition (Finset.univ : Finset V))
    (hP : E.mat.IsAdm P) (hQ : E.mat.IsAdm Q) (hPQ : P.Refines Q) :
    (E.contractBlocks P).admBlocksClass (P.quotientBlocks Q hPQ)
        (by rw [ExtSymMat.contractBlocks_mat]; exact isAdm_quotientBlocks hP hQ hPQ) =
      ∏ C : Q.parts,
        (E.submat C.1).contractAdmClass (P.restrictTo C.1) := by
  let R := P.quotientBlocks Q hPQ
  have hAdmR : (E.contractBlocks P).mat.IsAdm R := by
    rw [ExtSymMat.contractBlocks_mat]; exact isAdm_quotientBlocks hP hQ hPQ
  let subQ : Finset V → Finset (BlockQuotVert P) := fun C ↦
    Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C
  let f : Q.parts → ExtAdjClass := fun C ↦ (E.submat C.1).contractAdmClass (P.restrictTo C.1)
  have h1 : ∀ C : Q.parts, C.1 ∈ P.parts → f C = 1 := fun C hCP ↦ by
    dsimp only [f]
    have : Nonempty C.1 := (Q.nonempty_of_mem C.1 C.2).coe_sort
    rw [restrictTo_eq_univPart_of_mem hCP, extContractAdmClass_univPart]
  have h2 : ∀ (C : Q.parts) (hCnP : C.1 ∉ P.parts),
      f C = ExtAdjClass.ofExtSymMat ((E.contractBlocks P).submat (subQ C.1))
        ((SymMat.isAdm_iff _ R).mp hAdmR (subQ C.1)
          (PartialPartition.quotientBlocks_parts P Q hPQ ▸
            Finset.mem_image.mpr ⟨C.1, Finset.mem_filter.mpr ⟨C.2, hCnP⟩, rfl⟩)).noIsolated := by
    intro C hCnP
    dsimp only [f]
    have hconnC : (E.submat C.1).mat.IsConn := (SymMat.isAdm_iff E.mat Q).mp hQ C.1 C.2
    have hact : (E.submat C.1).mat.activeVerts (P.restrictTo C.1) = Finset.univ :=
      SymMat.activeVerts_eq_univ_of_isConn hconnC (P.restrictTo C.1)
        (isAdm_restrictTo hP C.1) (restrictTo_parts_ne_univ_of_notMem hCnP)
    rw [ExtSymMat.contractAdmClass_def]
    refine ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨?_⟩
    have eAct : ExtMatrixIso
        (((E.submat C.1).contractBlocks (P.restrictTo C.1)).submat
          ((E.submat C.1).mat.activeVerts (P.restrictTo C.1)))
        ((E.submat C.1).contractBlocks (P.restrictTo C.1)) :=
      { toMatrixIso :=
          { toEquiv :=
              { toFun := fun z ↦ z.1
                invFun := fun z ↦ ⟨z, hact.symm ▸ Finset.mem_univ z⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            map_mat := fun _ _ ↦ rfl }
        map_extVec := fun _ ↦ rfl }
    exact eAct.trans (extContractBlocksSubmatIso E P Q hPQ C.1 C.2).symm
  let eqRP : {C : Q.parts // C.1 ∉ P.parts} ≃ R.parts :=
    { toFun := fun C ↦ ⟨subQ C.1.1, PartialPartition.quotientBlocks_parts P Q hPQ ▸
        Finset.mem_image.mpr ⟨C.1.1, Finset.mem_filter.mpr ⟨C.1.2, C.2⟩, rfl⟩⟩
      invFun := fun J ↦
        have hJ : J.1 ∈ (Q.parts.filter fun C ↦ C ∉ P.parts).image subQ := by
          simpa only [R, PartialPartition.quotientBlocks_parts] using J.2
        let C := (Finset.mem_image.mp hJ).choose
        have hC := Finset.mem_filter.mp (Finset.mem_image.mp hJ).choose_spec.1
        ⟨⟨C, hC.1⟩, hC.2⟩
      left_inv := fun C ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hJ : subQ C.1.1 ∈ (Q.parts.filter fun D ↦ D ∉ P.parts).image subQ :=
          Finset.mem_image.mpr ⟨C.1.1, Finset.mem_filter.mpr ⟨C.1.2, C.2⟩, rfl⟩
        set D := (Finset.mem_image.mp hJ).choose
        have hD : D ∈ Q.parts := (Finset.mem_filter.mp (Finset.mem_image.mp hJ).choose_spec.1).1
        have hEq := (Finset.mem_image.mp hJ).choose_spec.2
        calc D = (subQ D).biUnion (blockFiber P) := (biUnion_filter_blockFiber_eq hPQ hD).symm
          _ = (subQ C.1.1).biUnion (blockFiber P) := by rw [hEq]
          _ = C.1.1 := biUnion_filter_blockFiber_eq hPQ C.1.2
      right_inv := fun J ↦ by
        apply Subtype.ext
        have hJ : J.1 ∈ (Q.parts.filter fun C ↦ C ∉ P.parts).image subQ := by
          simpa only [R, PartialPartition.quotientBlocks_parts] using J.2
        exact (Finset.mem_image.mp hJ).choose_spec.2 }
  rw [ExtSymMat.admBlocksClass_def]
  symm
  calc (∏ C : Q.parts, f C)
      _ = ∏ C ∈ Finset.univ.filter (fun C : Q.parts ↦ C.1 ∉ P.parts), f C := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun C : Q.parts ↦ C.1 ∉ P.parts)]
        have hOne : (∏ C ∈ Finset.univ.filter (fun C : Q.parts ↦ ¬ C.1 ∉ P.parts), f C) = 1 :=
          Finset.prod_eq_one fun C hC ↦ h1 C (not_not.mp (Finset.mem_filter.mp hC).2)
        rw [hOne, mul_one]
      _ = ∏ C : {C : Q.parts // C.1 ∉ P.parts}, f C.1 :=
        Finset.prod_subtype (Finset.univ.filter fun C : Q.parts ↦ C.1 ∉ P.parts)
          (fun C ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ C))) f
      _ = ∏ J : R.parts, ExtAdjClass.ofExtSymMat ((E.contractBlocks P).submat J.1)
          ((SymMat.isAdm_iff _ R).mp hAdmR J.1 J.2).noIsolated := by
        refine Fintype.prod_equiv eqRP _ _ fun C ↦ ?_
        dsimp only [eqRP, Equiv.coe_fn_mk]
        exact h2 C.1 C.2

private lemma extContractBlocks_admBlocksClass_congr {W : Type*} [Fintype W] [DecidableEq W]
    (E : ExtSymMat W) {R₁ R₂ : PartialPartition (Finset.univ : Finset W)} (hEq : R₁ = R₂)
    (h₁ : E.mat.IsAdm R₁) (h₂ : E.mat.IsAdm R₂) :
    E.admBlocksClass R₁ h₁ = E.admBlocksClass R₂ h₂ := by
  subst hEq; rfl

private lemma extContractBlocks_contractAdmClass_quotientBlocks {V : Type*} [Fintype V]
    [DecidableEq V] (E : ExtSymMat V) (P Q : PartialPartition (Finset.univ : Finset V))
    (hPQ : P.Refines Q) :
    (E.contractBlocks P).contractAdmClass (P.quotientBlocks Q hPQ) = E.contractAdmClass Q := by
  rw [ExtSymMat.contractAdmClass_def, ExtSymMat.contractAdmClass_def,
    ExtAdjClass.ofExtSymMat_eq_iff]
  exact ⟨ExtSymMat.contractAdmIsoOfBlocksIso (extContractBlocksRefinementIso E P Q hPQ)⟩

/-! ### Coassociativity on `HAdjExt` and `HAdj` (Theorem 2.1) -/

private lemma extSymMat_comulSum_coassoc {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjExt HAdjExt HAdjExt).toAlgHom
        ((Algebra.TensorProduct.map comulAdjExtAlgHom (.id ℂ HAdjExt)) E.comulSum) =
      (Algebra.TensorProduct.map (.id ℂ HAdjExt) comulAdjExtAlgHom) E.comulSum := by
  classical
  have hLHS : (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjExt HAdjExt HAdjExt).toAlgHom
      ((Algebra.TensorProduct.map comulAdjExtAlgHom (.id ℂ HAdjExt)) E.comulSum) =
      ∑ pq : RefPair E.mat,
        HAdjExt.single (E.admBlocksClass pq.1.1 pq.2.1) (1 : ℂ) ⊗ₜ[ℂ]
          (HAdjExt.single ((E.contractBlocks pq.1.1).admBlocksClass
            (pq.1.1.quotientBlocks pq.1.2 pq.2.2.2)
            (by rw [ExtSymMat.contractBlocks_mat]
                exact isAdm_quotientBlocks pq.2.1 pq.2.2.1 pq.2.2.2)) (1 : ℂ) ⊗ₜ[ℂ]
           HAdjExt.single (E.contractAdmClass pq.1.2) (1 : ℂ)) := by
    rw [ExtSymMat.comulSum_def, map_sum, map_sum, ← Finset.univ_eq_attach]
    simp_rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have hTerm : ∀ Q : E.mat.admFinset,
        (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjExt HAdjExt HAdjExt).toAlgHom
          (comulAdjExtAlgHom (HAdjExt.single
            (E.admBlocksClass Q.1 (SymMat.mem_admFinset_iff.mp Q.2)) (1 : ℂ)) ⊗ₜ[ℂ]
            HAdjExt.single (E.contractAdmClass Q.1) (1 : ℂ)) =
        ∑ f : (∀ C : Q.1.parts, (E.mat.submat C.1).admFinset),
          HAdjExt.single (∏ C : Q.1.parts,
            (E.submat C.1).admBlocksClass (f C).1 (SymMat.mem_admFinset_iff.mp (f C).2))
              (1 : ℂ) ⊗ₜ[ℂ]
            (HAdjExt.single (∏ C : Q.1.parts,
              (E.submat C.1).contractAdmClass (f C).1) (1 : ℂ) ⊗ₜ[ℂ]
             HAdjExt.single (E.contractAdmClass Q.1) (1 : ℂ)) := by
      intro Q
      rw [ExtSymMat.admBlocksClass_def, hadjExt_single_prod, map_prod]
      have hComulSub : ∀ C : Q.1.parts,
          comulAdjExtAlgHom (HAdjExt.single (ExtAdjClass.ofExtSymMat (E.submat C.1)
            ((SymMat.isAdm_iff E.mat Q.1).mp
              (SymMat.mem_admFinset_iff.mp Q.2) C.1 C.2).noIsolated) (1 : ℂ)) =
          ∑ P_C : (E.mat.submat C.1).admFinset,
            HAdjExt.single ((E.submat C.1).admBlocksClass P_C.1
              (SymMat.mem_admFinset_iff.mp P_C.2)) (1 : ℂ) ⊗ₜ[ℂ]
            HAdjExt.single ((E.submat C.1).contractAdmClass P_C.1) (1 : ℂ) := by
        intro C
        have hConnSub : (E.submat C.1).mat.IsConn := by
          change (E.mat.submat C.1).IsConn
          exact (SymMat.isAdm_iff E.mat Q.1).mp (SymMat.mem_admFinset_iff.mp Q.2) C.1 C.2
        have hEqClass :
            ExtAdjClass.ofExtSymMat (E.submat C.1)
              ((SymMat.isAdm_iff E.mat Q.1).mp
                (SymMat.mem_admFinset_iff.mp Q.2) C.1 C.2).noIsolated =
            ExtAdjClass.ofExtSymMat (E.submat C.1) hConnSub.noIsolated :=
          ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨ExtMatrixIso.refl _⟩
        rw [hEqClass, comulAdjExtAlgHom_single, one_smul, comulAdjExtMonoidHom_ofExtSymMat,
          ExtSymMat.comulSum_def, ← Finset.univ_eq_attach]
        rfl
      simp_rw [hComulSub, Finset.prod_univ_sum, TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      have hProd : (∏ C : Q.1.parts,
          (HAdjExt.single ((E.submat C.1).admBlocksClass (f C).1
            (SymMat.mem_admFinset_iff.mp (f C).2)) (1 : ℂ) ⊗ₜ[ℂ]
           HAdjExt.single ((E.submat C.1).contractAdmClass (f C).1) (1 : ℂ))) =
          HAdjExt.single (∏ C : Q.1.parts,
            (E.submat C.1).admBlocksClass (f C).1
              (SymMat.mem_admFinset_iff.mp (f C).2)) (1 : ℂ) ⊗ₜ[ℂ]
          HAdjExt.single (∏ C : Q.1.parts,
            (E.submat C.1).contractAdmClass (f C).1) (1 : ℂ) := by
        rw [hadjExt_single_prod, hadjExt_single_prod]
        clear hComulSub
        induction (Finset.univ : Finset Q.1.parts) using Finset.induction_on with
        | empty => simp [Algebra.TensorProduct.one_def]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Algebra.TensorProduct.tmul_mul_tmul]
      rw [hProd]
      rfl
    simp_rw [hTerm, ← Fintype.sum_sigma']
    refine Fintype.sum_equiv (lhsToRefPairEquiv E.mat) _ _ fun qf ↦ ?_
    dsimp only [lhsToRefPairEquiv, Equiv.coe_fn_mk]
    have hR : ∀ C : qf.1.1.parts,
        ((lhsAssemblePart qf.1 qf.2).restrictTo C.1) = (qf.2 C).1 := fun C ↦
      restrictTo_lhsAssemblePart qf.1 qf.2 C
    have hFst : (∏ C : qf.1.1.parts, (E.submat C.1).admBlocksClass (qf.2 C).1
        (SymMat.mem_admFinset_iff.mp (qf.2 C).2)) =
        E.admBlocksClass (lhsAssemblePart qf.1 qf.2) (lhsAssemblePart_isAdm qf.1 qf.2) := by
      rw [extAdmBlocksClass_lift_eq E _ qf.1.1 (lhsAssemblePart_isAdm qf.1 qf.2)
        (SymMat.mem_admFinset_iff.mp qf.1.2) (lhsAssemblePart_refines qf.1 qf.2)]
      refine Finset.prod_congr rfl fun C _ ↦ ?_
      exact extContractBlocks_admBlocksClass_congr (E.submat C.1) (hR C).symm _ _
    have hSnd : (∏ C : qf.1.1.parts, (E.submat C.1).contractAdmClass (qf.2 C).1) =
        (E.contractBlocks (lhsAssemblePart qf.1 qf.2)).admBlocksClass
          ((lhsAssemblePart qf.1 qf.2).quotientBlocks qf.1.1
            (lhsAssemblePart_refines qf.1 qf.2))
          (by rw [ExtSymMat.contractBlocks_mat]
              exact isAdm_quotientBlocks (lhsAssemblePart_isAdm qf.1 qf.2)
                (SymMat.mem_admFinset_iff.mp qf.1.2) (lhsAssemblePart_refines qf.1 qf.2)) := by
      rw [extContractBlocks_admBlocksClass_quotientBlocks E _ qf.1.1
        (lhsAssemblePart_isAdm qf.1 qf.2) (SymMat.mem_admFinset_iff.mp qf.1.2)
        (lhsAssemblePart_refines qf.1 qf.2)]
      refine Finset.prod_congr rfl fun C _ ↦ ?_
      rw [hR C]
    rw [hFst, hSnd]
  have hRHS : (Algebra.TensorProduct.map (.id ℂ HAdjExt) comulAdjExtAlgHom) E.comulSum =
      ∑ pq : RefPair E.mat,
        HAdjExt.single (E.admBlocksClass pq.1.1 pq.2.1) (1 : ℂ) ⊗ₜ[ℂ]
          (HAdjExt.single ((E.contractBlocks pq.1.1).admBlocksClass
            (pq.1.1.quotientBlocks pq.1.2 pq.2.2.2)
            (by rw [ExtSymMat.contractBlocks_mat]
                exact isAdm_quotientBlocks pq.2.1 pq.2.2.1 pq.2.2.2)) (1 : ℂ) ⊗ₜ[ℂ]
           HAdjExt.single (E.contractAdmClass pq.1.2) (1 : ℂ)) := by
    rw [ExtSymMat.comulSum_def, map_sum, ← Finset.univ_eq_attach]
    simp_rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have hTerm : ∀ P : E.mat.admFinset,
        comulAdjExtAlgHom (HAdjExt.single (E.contractAdmClass P.1) (1 : ℂ)) =
        ∑ R : {R : PartialPartition (Finset.univ : Finset (BlockQuotVert P.1)) //
            (E.mat.contractBlocks P.1).IsAdm R},
          HAdjExt.single ((E.contractBlocks P.1).admBlocksClass R.1
            (by rw [ExtSymMat.contractBlocks_mat]; exact R.2)) (1 : ℂ) ⊗ₜ[ℂ]
          HAdjExt.single ((E.contractBlocks P.1).contractAdmClass R.1) (1 : ℂ) := by
      intro P
      rw [comulAdjExtAlgHom_single, one_smul, ExtSymMat.contractAdmClass_def,
        comulAdjExtMonoidHom_ofExtSymMat, ← ExtSymMat.contractAdm_def, ExtSymMat.comulSum_def,
        ← Finset.univ_eq_attach]
      let eMat : (E.contractAdm P.1).mat.admFinset ≃ (E.mat.contractAdm P.1).admFinset :=
        { toFun := fun R₀ ↦ ⟨R₀.1, by simpa [ExtSymMat.contractAdm_mat] using R₀.2⟩
          invFun := fun R₀' ↦ ⟨R₀'.1, by simpa [ExtSymMat.contractAdm_mat] using R₀'.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      convert Fintype.sum_equiv (eMat.trans (admActiveEquiv E.mat P.1)) _ _ fun R₀ ↦ ?_ using 1
      congr 2
      · exact extContractAdm_admBlocksClass_eq E P.1 R₀
      · exact extContractAdm_contractAdmClass_eq E P.1 R₀
    simp_rw [hTerm, TensorProduct.tmul_sum, ← Fintype.sum_sigma']
    refine Fintype.sum_equiv (rhsToRefPairEquiv E.mat) _ _ fun pr ↦ ?_
    dsimp only [rhsToRefPairEquiv, Equiv.coe_fn_mk]
    have hnoSing : ∀ J ∈ pr.2.1.parts, ∀ B : pr.1.1.parts, J ≠ {Sum.inl B} := fun J hJR B hEq ↦ by
      obtain ⟨a, b, hab⟩ := ((SymMat.isAdm_iff _ pr.2.1).mp pr.2.2 J hJR).nontrivial
      have ha : a.1 = Sum.inl B := Finset.mem_singleton.mp (hEq ▸ a.2)
      have hb : b.1 = Sum.inl B := Finset.mem_singleton.mp (hEq ▸ b.2)
      exact hab (Subtype.ext (ha.trans hb.symm))
    have hQR := (prop_2_8_refinement_converse E.mat pr.1.1 pr.2.1 hnoSing).1
    have hRef : pr.1.1.Refines (pr.1.1.liftBlocks pr.2.1) := pr.1.1.refines_liftBlocks pr.2.1
    have hThird : (E.contractBlocks pr.1.1).contractAdmClass pr.2.1 =
        E.contractAdmClass (pr.1.1.liftBlocks pr.2.1) := by
      have h := extContractBlocks_contractAdmClass_quotientBlocks E pr.1.1
        (pr.1.1.liftBlocks pr.2.1) hRef
      rwa [hQR] at h
    rw [extContractBlocks_admBlocksClass_congr (E.contractBlocks pr.1.1) hQR _ _, hThird]
  exact hLHS.trans hRHS.symm

/-- Coassociativity of `comulAdjExtAlgHom` on `HAdjExt` (Theorem 2.1, extended case). -/
theorem comulAdjExtAlgHom_coassoc :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjExt HAdjExt HAdjExt).toAlgHom.comp
      ((Algebra.TensorProduct.map comulAdjExtAlgHom (.id ℂ HAdjExt)).comp comulAdjExtAlgHom) =
    (Algebra.TensorProduct.map (.id ℂ HAdjExt) comulAdjExtAlgHom).comp comulAdjExtAlgHom := by
  apply hadjExt_algHom_ext_of_isConn
  intro x _
  obtain ⟨_, E, _, rfl⟩ := ExtAdjClass.exists_rep x
  simp only [AlgHom.comp_apply, comulAdjExtAlgHom_single, one_smul,
    comulAdjExtMonoidHom_ofExtSymMat]
  exact extSymMat_comulSum_coassoc E

private lemma forgetExt_tensor_assoc (z : (HAdjExt ⊗[ℂ] HAdjExt) ⊗[ℂ] HAdjExt) :
    (Algebra.TensorProduct.map forgetExtAlgHom
      (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom))
        ((Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjExt HAdjExt HAdjExt).toAlgHom z) =
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdj HAdj HAdj).toAlgHom
      ((Algebra.TensorProduct.map
        (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom) forgetExtAlgHom) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul ab c =>
    induction ab using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add p q hp hq =>
      simp only [TensorProduct.add_tmul, map_add]
      rw [hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Theorem 2.1 (`main.tex` lines 1695–1795): coassociativity `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`
on `HAdj`. -/
theorem thm_2_1_coassoc :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdj HAdj HAdj).toAlgHom.comp
      ((Algebra.TensorProduct.map comulAdjAlgHom (.id ℂ HAdj)).comp comulAdjAlgHom) =
    (Algebra.TensorProduct.map (.id ℂ HAdj) comulAdjAlgHom).comp comulAdjAlgHom := by
  apply AlgHom.ext
  intro x
  have hExt := congrArg
    (Algebra.TensorProduct.map forgetExtAlgHom
      (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom))
    (AlgHom.congr_fun comulAdjExtAlgHom_coassoc (toExtAlgHom x))
  have hmapL :
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom)
        forgetExtAlgHom).comp (Algebra.TensorProduct.map comulAdjExtAlgHom (.id ℂ HAdjExt)) =
      (Algebra.TensorProduct.map comulAdjAlgHom (.id ℂ HAdj)).comp
        (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      forgetExtAlgHom_intertwines_comul, AlgHom.id_comp, AlgHom.comp_id]
  have hmapR :
      (Algebra.TensorProduct.map forgetExtAlgHom
        (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom)).comp
        (Algebra.TensorProduct.map (.id ℂ HAdjExt) comulAdjExtAlgHom) =
      (Algebra.TensorProduct.map (.id ℂ HAdj) comulAdjAlgHom).comp
        (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      forgetExtAlgHom_intertwines_comul, AlgHom.id_comp, AlgHom.comp_id]
  have hbase : (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom)
      (comulAdjExtAlgHom (toExtAlgHom x)) = comulAdjAlgHom x := by
    rw [← AlgHom.comp_apply, forgetExtAlgHom_intertwines_comul, AlgHom.comp_apply,
      ← AlgHom.comp_apply forgetExtAlgHom, forgetExtAlgHom_comp_toExtAlgHom, AlgHom.id_apply]
  have hL :
      (Algebra.TensorProduct.map forgetExtAlgHom
        (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom))
          ((Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjExt HAdjExt HAdjExt).toAlgHom
            ((Algebra.TensorProduct.map comulAdjExtAlgHom (.id ℂ HAdjExt))
              (comulAdjExtAlgHom (toExtAlgHom x)))) =
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdj HAdj HAdj).toAlgHom
        ((Algebra.TensorProduct.map comulAdjAlgHom (.id ℂ HAdj)) (comulAdjAlgHom x)) := by
    rw [forgetExt_tensor_assoc]
    congr 1
    rw [← AlgHom.comp_apply, hmapL, AlgHom.comp_apply, hbase]
  have hR :
      (Algebra.TensorProduct.map forgetExtAlgHom
        (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom))
          ((Algebra.TensorProduct.map (.id ℂ HAdjExt) comulAdjExtAlgHom)
            (comulAdjExtAlgHom (toExtAlgHom x))) =
      (Algebra.TensorProduct.map (.id ℂ HAdj) comulAdjAlgHom) (comulAdjAlgHom x) := by
    rw [← AlgHom.comp_apply, hmapR, AlgHom.comp_apply, hbase]
  simpa only [AlgHom.comp_apply] using hL.symm.trans (hExt.trans hR)

end Papers.arxiv_2309_05009
