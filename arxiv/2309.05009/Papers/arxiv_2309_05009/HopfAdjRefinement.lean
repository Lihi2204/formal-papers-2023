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

public import Papers.arxiv_2309_05009.HopfAdj

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Extended Contraction Refinements and Admissible Active-Vertex Equivalences

Provides the extended-matrix refinement isomorphisms, admissibility preservation under quotient and
lift operations on `PartialPartition`, and the equivalence `admActiveEquiv` identifying admissible
partitions of `M // P` (`contractAdm`) with admissible partitions of `M / P` (`contractBlocks`).

## Main declarations

- `Papers.arxiv_2309_05009.univPart`: full single-block partition `{Finset.univ}`.
- `Papers.arxiv_2309_05009.extContractBlocksEmptyIso`, `extContractBlocksSubmatIso`,
  `extContractBlocksRefinementIso`: extended analogues of Proposition 2.7 and empty contraction.
- `Papers.arxiv_2309_05009.isAdm_quotientBlocks`, `isAdm_liftBlocks`,
  `liftBlocks_quotientBlocks`: admissibility preservation and inverse identity.
- `Papers.arxiv_2309_05009.admActiveEquiv`: bijection between admissible partitions of
  `M.contractAdm P` and those of `M.contractBlocks P`, preserving block products and quotients.

## Source correspondence

Supports the proof of Theorem 2.1 (coassociativity of `Δ` on `HAdj` and `HAdjExt`) and Equation
(2.14) in Section 2.3 of Zhou Mai, *Dual of the Hopf Algebra Consisting of the Adjacency Matrices*,
`arXiv:2309.05009v1` (`main.tex`, lines 1659–1795 and 1873–1885).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### Full-set partition, nested submatrices, and empty/full coproduct terms -/

/-- Full single-block partial partition `{Finset.univ}` on a nonempty vertex type `V`. -/
def univPart (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    PartialPartition (Finset.univ : Finset V) where
  parts := {Finset.univ}
  subset_base _ h := (Finset.mem_singleton.mp h) ▸ Finset.Subset.refl _
  nonempty_of_mem _ h := (Finset.mem_singleton.mp h) ▸ Finset.univ_nonempty
  pairwiseDisjoint _ h₁ _ h₂ hne :=
    (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim

@[simp]
lemma univPart_parts (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    (univPart V).parts = {Finset.univ} := by rfl

lemma isAdm_univPart {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {M : SymMat V}
    (hM : M.IsConn) : M.IsAdm (univPart V) := by
  rw [SymMat.isAdm_iff]
  intro B hB
  rw [univPart_parts, Finset.mem_singleton] at hB
  subst hB
  exact ({ toEquiv := finsetUnivEquiv V, map_mat := fun _ _ ↦ rfl } :
    MatrixIso (M.submat Finset.univ) M).isConn_iff.mpr hM

lemma isAdm_empty {V : Type*} [Fintype V] [DecidableEq V] (M : SymMat V) :
    M.IsAdm (PartialPartition.empty (Finset.univ : Finset V)) := by
  rw [SymMat.isAdm_iff]
  intro B h
  rw [PartialPartition.empty_parts] at h
  exact (Finset.notMem_empty B h).elim

/-- Canonical extended isomorphism `(M, b)_{univ} ≃ (M, b)`. -/
def extSubmatUnivIso {V : Type*} [Fintype V] (E : ExtSymMat V) :
    ExtMatrixIso (E.submat (Finset.univ : Finset V)) E where
  toMatrixIso :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_mat := fun _ _ ↦ rfl }
  map_extVec _ := rfl

/-- Canonical extended isomorphism `((M, b)_K)_B ≃ (M, b)_B` for `B ⊆ K`. -/
def extSubmatNestedIso {V : Type*} [DecidableEq V] (E : ExtSymMat V)
    {B K : Finset V} (hBK : B ⊆ K) :
    ExtMatrixIso ((E.submat K).submat (K.attach.filter fun x ↦ x.1 ∈ B)) (E.submat B) where
  toMatrixIso :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun v ↦ ⟨⟨v.1, hBK v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, v.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_mat := fun _ _ ↦ rfl }
  map_extVec _ := rfl

/-- Canonical extended isomorphism `((M, b)_A)_{J₀} ≃ (M, b)_{J₀.map val}` for `J₀ : Finset A`. -/
def extSubmatSubmatMapIso {W : Type*} (E : ExtSymMat W) (A : Finset W)
    (J₀ : Finset A) :
    ExtMatrixIso ((E.submat A).submat J₀)
      (E.submat (J₀.map ⟨Subtype.val, Subtype.val_injective⟩)) where
  toMatrixIso :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦
            let h := Finset.mem_map.mp y.2
            ⟨⟨y.1, h.choose_spec.2 ▸ h.choose.2⟩, by
              rw [show (⟨y.1, h.choose_spec.2 ▸ h.choose.2⟩ : A) = h.choose from
                Subtype.ext h.choose_spec.2.symm]
              exact h.choose_spec.1⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      map_mat := fun _ _ ↦ rfl }
  map_extVec _ := rfl

/-- Canonical extended isomorphism `(E / ∅) ≃ E`. -/
def extContractBlocksEmptyIso {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V) :
    ExtMatrixIso (E.contractBlocks (PartialPartition.empty Finset.univ)) E := by
  have hnot : ∀ v : V, v ∉ (PartialPartition.empty Finset.univ).support := by simp
  refine
    { toMatrixIso :=
        { toEquiv :=
            { toFun := fun
                | Sum.inl B => (Finset.notMem_empty B.1
                    (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
                | Sum.inr x => x.1
              invFun := fun v ↦ Sum.inr ⟨v, hnot v⟩
              left_inv := fun
                | Sum.inl B => (Finset.notMem_empty B.1
                    (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
                | Sum.inr _ => rfl
              right_inv := fun _ ↦ rfl }
          map_mat := fun
            | Sum.inl B, _ => (Finset.notMem_empty B.1
                (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
            | Sum.inr _, Sum.inl B => (Finset.notMem_empty B.1
                (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
            | Sum.inr x, Sum.inr y =>
              (congrFun (congrFun (congrArg SymMat.mat (ExtSymMat.contractBlocks_mat E _))
                (Sum.inr x)) (Sum.inr y)).trans (SymMat.contractBlocks_mat_inr_inr E.mat _ x y) }
      map_extVec := fun
        | Sum.inl B => (Finset.notMem_empty B.1
            (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
        | Sum.inr x => by simp [ExtSymMat.contractBlocks_extVec] }

lemma extAdmBlocksClass_empty {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V) :
    E.admBlocksClass (PartialPartition.empty Finset.univ) (isAdm_empty E.mat) = 1 := by
  rw [ExtSymMat.admBlocksClass_def]
  have : IsEmpty (PartialPartition.empty (Finset.univ : Finset V)).parts :=
    ⟨fun B ↦ Finset.notMem_empty B.1
      (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)⟩
  simp

lemma extContractAdmClass_empty {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (hE : E.mat.NoIsolated) :
    E.contractAdmClass (PartialPartition.empty Finset.univ) = ExtAdjClass.ofExtSymMat E hE := by
  rw [ExtSymMat.contractAdmClass_def, ExtAdjClass.ofExtSymMat_eq_iff]
  have hnot : ∀ v : V, v ∉ (PartialPartition.empty Finset.univ).support := by simp
  have hact : ∀ v : V,
      Sum.inr ⟨v, hnot v⟩ ∈ E.mat.activeVerts (PartialPartition.empty Finset.univ) := fun v ↦ by
    obtain ⟨w, hw⟩ := (SymMat.noIsolated_iff E.mat).mp hE v
    refine (SymMat.mem_activeVerts_iff _ _ _).mpr ⟨Sum.inr ⟨w, hnot w⟩, ?_⟩
    rwa [SymMat.contractBlocks_mat_inr_inr]
  refine ⟨{ toMatrixIso :=
              { toEquiv :=
                  { toFun := fun z ↦ match z.1 with
                      | Sum.inl B => (Finset.notMem_empty B.1
                          (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
                      | Sum.inr x => x.1
                    invFun := fun v ↦ ⟨Sum.inr ⟨v, hnot v⟩, hact v⟩
                    left_inv := fun ⟨z, _⟩ ↦ match z with
                      | Sum.inl B => (Finset.notMem_empty B.1
                          (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
                      | Sum.inr _ => rfl
                    right_inv := fun _ ↦ rfl }
                map_mat := fun ⟨z₁, _⟩ ⟨z₂, _⟩ ↦ match z₁, z₂ with
                  | Sum.inl B, _ => (Finset.notMem_empty B.1
                      (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
                  | Sum.inr _, Sum.inl B => (Finset.notMem_empty B.1
                      (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
                  | Sum.inr x, Sum.inr y => by
                    change (E.contractBlocks _).mat.mat (Sum.inr x) (Sum.inr y) = E.mat.mat x.1 y.1
                    rw [ExtSymMat.contractBlocks_mat, SymMat.contractBlocks_mat_inr_inr] }
            map_extVec := fun ⟨z, _⟩ ↦ match z with
              | Sum.inl B => (Finset.notMem_empty B.1
                  (PartialPartition.empty_parts (Finset.univ : Finset V) ▸ B.2)).elim
              | Sum.inr x => by
                change (E.contractBlocks _).extVec (Sum.inr x) = E.extVec x.1
                rw [ExtSymMat.contractBlocks_extVec]
                simp }⟩

lemma extAdmBlocksClass_univPart {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (E : ExtSymMat V) (hE : E.IsConn) :
    E.admBlocksClass (univPart V) (isAdm_univPart ((ExtSymMat.isConn_iff E).mp hE)) =
      ExtAdjClass.ofExtSymMat E ((ExtSymMat.isConn_iff E).mp hE).noIsolated := by
  rw [ExtSymMat.admBlocksClass_def]
  let b₀ : (univPart V).parts := ⟨Finset.univ, Finset.mem_singleton_self _⟩
  rw [Finset.prod_eq_single b₀
    (fun b _ hb ↦ (hb (Subtype.ext (Finset.mem_singleton.mp b.2))).elim)
    (fun h ↦ (h (Finset.mem_univ b₀)).elim)]
  exact ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨extSubmatUnivIso E⟩

lemma extContractAdmClass_univPart {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    [Nonempty V] :
    E.contractAdmClass (univPart V) = 1 := by
  rw [ExtSymMat.contractAdmClass_def]
  have hact : E.mat.activeVerts (univPart V) = ∅ :=
    E.mat.activeVerts_eq_empty_of_parts_univ (univPart V) (univPart_parts V)
  have hem : IsEmpty (E.mat.activeVerts (univPart V)) :=
    ⟨fun z ↦ Finset.notMem_empty z.1 (hact ▸ z.2)⟩
  exact ExtAdjClass.ofExtSymMat_empty _ _

/-! ### Extended refinement isomorphisms (`main.tex` Prop. 2.7) -/

lemma biUnion_filter_blockFiber_eq {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : PartialPartition (Finset.univ : Finset V)} (hPQ : P.Refines Q)
    {C : Finset V} (hCQ : C ∈ Q.parts) :
    (Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C).biUnion (blockFiber P) =
      C := by
  have hPQ' := (PartialPartition.refines_iff P Q).mp hPQ
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hzC, hvz⟩ ↦ hzC hvz, fun hvC ↦
    ⟨blockProj P v, ?_, (mem_blockFiber_iff P v _).mpr rfl⟩⟩
  cases hz : blockProj P v with
  | inl B =>
    rw [blockFiber_inl]
    obtain ⟨C', hC'Q, hBC'⟩ := hPQ' B.1 B.2
    have hvB : v ∈ B.1 := by
      have h := (mem_blockFiber_iff P v (blockProj P v)).mpr rfl
      rwa [hz, blockFiber_inl] at h
    exact (Q.eq_of_subset_parts (Finset.singleton_nonempty v) hCQ hC'Q
      (Finset.singleton_subset_iff.mpr hvC) (Finset.singleton_subset_iff.mpr (hBC' hvB))) ▸ hBC'
  | inr x =>
    rw [blockFiber_inr]
    have hvx : v = x.1 := Finset.mem_singleton.mp (by
      have h := (mem_blockFiber_iff P v (blockProj P v)).mpr rfl
      rwa [hz, blockFiber_inr] at h)
    exact Finset.singleton_subset_iff.mpr (hvx ▸ hvC)

/-- Extended version of Proposition 2.7(1): for `P.Refines Q` and `C ∈ Q.parts`,
`(E / P)_J ≃ (E_C) / (P|_C)` where `J = {z | blockFiber P z ⊆ C}`. -/
noncomputable def extContractBlocksSubmatIso {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P Q : PartialPartition (Finset.univ : Finset V)) (hPQ : P.Refines Q)
    (C : Finset V) (hCQ : C ∈ Q.parts) :
    ExtMatrixIso ((E.contractBlocks P).submat
        (Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C))
      ((E.submat C).contractBlocks (P.restrictTo C)) := by
  have hPQ' := (PartialPartition.refines_iff P Q).mp hPQ
  let J := Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C
  have hBC_of_mem : ∀ {B : Finset V}, B ∈ P.parts → (∃ v ∈ B, v ∈ C) → B ⊆ C := by
    intro B hBP ⟨v, hvB, hvC⟩
    obtain ⟨C', hC'Q, hBC'⟩ := hPQ' B hBP
    have hCC' : C = C' := Q.eq_of_subset_parts (Finset.singleton_nonempty v) hCQ hC'Q
      (Finset.singleton_subset_iff.mpr hvC) (Finset.singleton_subset_iff.mpr (hBC' hvB))
    exact hCC' ▸ hBC'
  let mkPart : ∀ {B : Finset V}, B ∈ P.parts → B ⊆ C → (P.restrictTo C).parts := fun {B} hBP hBC ↦
    ⟨C.attach.filter fun x ↦ x.1 ∈ B,
      (PartialPartition.restrictTo_parts P C).symm ▸ Finset.mem_image.mpr
        ⟨⟨B, Finset.mem_filter.mpr ⟨hBP, hBC⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
  let toF : J → BlockQuotVert (P.restrictTo C) := fun z ↦
    match h : z.1 with
    | Sum.inl B =>
      have hBC : B.1 ⊆ C := by
        have hz := (Finset.mem_filter.mp z.2).2; rwa [h, blockFiber_inl] at hz
      Sum.inl (mkPart B.2 hBC)
    | Sum.inr x =>
      have hxC : x.1 ∈ C := by
        have hz := (Finset.mem_filter.mp z.2).2; rw [h, blockFiber_inr] at hz
        exact Finset.singleton_subset_iff.mp hz
      Sum.inr ⟨⟨x.1, hxC⟩, fun hm ↦ by
        obtain ⟨c, hcP, hxc⟩ := (P.restrictTo C).mem_support_iff.mp hm
        rw [PartialPartition.restrictTo_parts] at hcP
        obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hcP
        exact x.2 (P.mem_support_iff.mpr ⟨B, (Finset.mem_filter.mp hB).1,
          (Finset.mem_filter.mp hxc).2⟩)⟩
  let invF : BlockQuotVert (P.restrictTo C) → J := fun
    | Sum.inl c =>
      have hc : c.1 ∈ (P.parts.filter fun S ↦ S ⊆ C).attach.image
          fun B ↦ C.attach.filter fun x ↦ x.1 ∈ B.1 :=
        PartialPartition.restrictTo_parts P C ▸ c.2
      let B := (Finset.mem_image.mp hc).choose.1
      have hB : B ∈ P.parts.filter fun S ↦ S ⊆ C := (Finset.mem_image.mp hc).choose.2
      have hBC : B ⊆ C := (Finset.mem_filter.mp hB).2
      ⟨Sum.inl ⟨B, (Finset.mem_filter.mp hB).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [blockFiber_inl]; exact hBC⟩⟩
    | Sum.inr y =>
      have hyP : y.1.1 ∉ P.support := fun hm ↦ by
        obtain ⟨B, hBP, hyB⟩ := P.mem_support_iff.mp hm
        have hBC : B ⊆ C := hBC_of_mem hBP ⟨y.1.1, hyB, y.1.2⟩
        exact y.2 ((P.restrictTo C).mem_support_iff.mpr
          ⟨(mkPart hBP hBC).1, (mkPart hBP hBC).2,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hyB⟩⟩)
      ⟨Sum.inr ⟨y.1.1, hyP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [blockFiber_inr]; exact Finset.singleton_subset_iff.mpr y.1.2⟩⟩
  have hleft : Function.LeftInverse invF toF := fun z ↦ by
    rcases z with ⟨B | x, hz⟩
    · dsimp only [toF, invF]
      apply Subtype.ext; apply congrArg Sum.inl; apply Subtype.ext
      have hBC : B.1 ⊆ C := by
        have h := (Finset.mem_filter.mp hz).2
        rwa [blockFiber_inl] at h
      set c := mkPart B.2 hBC
      have hc : c.1 ∈ (P.parts.filter fun S ↦ S ⊆ C).attach.image
          fun B ↦ C.attach.filter fun x ↦ x.1 ∈ B.1 :=
        PartialPartition.restrictTo_parts P C ▸ c.2
      have hspec := (Finset.mem_image.mp hc).choose_spec
      set B' := (Finset.mem_image.mp hc).choose.1
      have hB'P : B' ∈ P.parts := (Finset.mem_filter.mp (Finset.mem_image.mp hc).choose.2).1
      obtain ⟨v, hvB'⟩ := P.nonempty_of_mem B' hB'P
      have hvC : v ∈ C := (Finset.mem_filter.mp (Finset.mem_image.mp hc).choose.2).2 hvB'
      have hvm : (⟨v, hvC⟩ : C) ∈ C.attach.filter fun x ↦ x.1 ∈ B' :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvB'⟩
      rw [hspec.2] at hvm
      exact P.eq_of_subset_parts ⟨v, Finset.mem_inter.mpr ⟨hvB', (Finset.mem_filter.mp hvm).2⟩⟩
        hB'P B.2 Finset.inter_subset_left Finset.inter_subset_right
    · rfl
  have hright : Function.RightInverse invF toF := fun
    | Sum.inl c => by
      dsimp only [invF, toF]
      have hc : c.1 ∈ (P.parts.filter fun S ↦ S ⊆ C).attach.image
          fun B ↦ C.attach.filter fun x ↦ x.1 ∈ B.1 :=
        PartialPartition.restrictTo_parts P C ▸ c.2
      exact congrArg Sum.inl (Subtype.ext (Finset.mem_image.mp hc).choose_spec.2)
    | Sum.inr _ => rfl
  let eqV : J ≃ BlockQuotVert (P.restrictTo C) := ⟨toF, invF, hleft, hright⟩
  have hfib : ∀ z : J,
      (blockFiber (P.restrictTo C) (toF z)).image Subtype.val = blockFiber P z.1 := fun z ↦ by
    rcases z with ⟨B | x, hz⟩
    · dsimp only [toF]
      have hBC : B.1 ⊆ C := by
        have h := (Finset.mem_filter.mp hz).2
        rwa [blockFiber_inl] at h
      conv_lhs => rw [blockFiber_inl]
      conv_rhs => rw [blockFiber_inl]
      ext v
      simp only [mkPart, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨fun ⟨u, huB, huv⟩ ↦ huv ▸ huB,
        fun hvB ↦ ⟨⟨v, hBC hvB⟩, hvB, rfl⟩⟩
    · dsimp only [toF]
      conv_lhs => rw [blockFiber_inr]
      conv_rhs => rw [blockFiber_inr]
      simp
  have hsum : ∀ (z : J) (f : V → ℕ),
      (∑ x ∈ blockFiber (P.restrictTo C) (toF z), f x.1) = ∑ u ∈ blockFiber P z.1, f u := by
    intro z f; rw [← hfib z, Finset.sum_image]
    intro a _ b _ hab; exact Subtype.ext hab
  refine
    { toMatrixIso :=
        { toEquiv := eqV
          map_mat := fun z₁ z₂ ↦ by
            change (E.contractBlocks P).mat.mat z₁.1 z₂.1 =
              ((E.submat C).contractBlocks (P.restrictTo C)).mat.mat (toF z₁) (toF z₂)
            rw [ExtSymMat.contractBlocks_mat, ExtSymMat.contractBlocks_mat]
            by_cases h : z₁ = z₂
            · subst h; simp
            · have h1 : z₁.1 ≠ z₂.1 := fun e ↦ h (Subtype.ext e)
              have h2 : toF z₁ ≠ toF z₂ := fun e ↦ h (eqV.injective e)
              rw [SymMat.contractBlocks_mat_ne _ _ h1, SymMat.contractBlocks_mat_ne _ _ h2]
              calc (∑ u ∈ blockFiber P z₁.1, ∑ v ∈ blockFiber P z₂.1, E.mat.mat u v)
                  _ = ∑ u ∈ blockFiber P z₁.1,
                        ∑ y ∈ blockFiber (P.restrictTo C) (toF z₂), E.mat.mat u y.1 :=
                    Finset.sum_congr rfl fun u _ ↦ (hsum z₂ (E.mat.mat u)).symm
                  _ = ∑ x ∈ blockFiber (P.restrictTo C) (toF z₁),
                        ∑ y ∈ blockFiber (P.restrictTo C) (toF z₂), E.mat.mat x.1 y.1 :=
                    (hsum z₁ fun u ↦ ∑ y ∈ blockFiber (P.restrictTo C) (toF z₂),
                      E.mat.mat u y.1).symm }
      map_extVec := fun z ↦ by
        change (E.contractBlocks P).extVec z.1 =
          ((E.submat C).contractBlocks (P.restrictTo C)).extVec (toF z)
        rw [ExtSymMat.contractBlocks_extVec, ExtSymMat.contractBlocks_extVec]
        exact (hsum z E.extVec).symm }

/-- Extended version of Proposition 2.7(2): `(E / P) / (Q / P) ≃ E / Q` whenever `P.Refines Q`. -/
noncomputable def extContractBlocksRefinementIso {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P Q : PartialPartition (Finset.univ : Finset V)) (hPQ : P.Refines Q) :
    ExtMatrixIso ((E.contractBlocks P).contractBlocks (P.quotientBlocks Q hPQ))
      (E.contractBlocks Q) := by
  let R := P.quotientBlocks Q hPQ
  have hPQ' := (PartialPartition.refines_iff P Q).mp hPQ
  let mkJ : Finset V → Finset (BlockQuotVert P) := fun C ↦
    Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C
  have hsupR : ∀ z : BlockQuotVert P,
      z ∈ R.support ↔ ∃ C ∈ Q.parts, C ∉ P.parts ∧ blockFiber P z ⊆ C := by
    intro z
    simp only [PartialPartition.mem_support_iff, R, PartialPartition.quotientBlocks_parts,
      Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨C, ⟨hCQ, hCnP⟩, rfl⟩, hz⟩ ↦ ⟨C, hCQ, hCnP, (Finset.mem_filter.mp hz).2⟩,
      fun ⟨C, hCQ, hCnP, hsub⟩ ↦
        ⟨mkJ C, ⟨C, ⟨hCQ, hCnP⟩, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩⟩⟩
  let toQ : BlockQuotVert R → BlockQuotVert Q := fun
    | Sum.inl J => Sum.inl ⟨J.1.biUnion (blockFiber P), by
        have hJ : J.1 ∈ (Q.parts.filter fun C ↦ C ∉ P.parts).image fun C ↦
            Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C := by
          simpa only [R, PartialPartition.quotientBlocks_parts] using J.2
        obtain ⟨C, hC, hCJ⟩ := Finset.mem_image.mp hJ
        have hCQ : C ∈ Q.parts := (Finset.mem_filter.mp hC).1
        rwa [← hCJ, biUnion_filter_blockFiber_eq hPQ hCQ]⟩
    | Sum.inr z => match hz : z.1 with
      | Sum.inl B => Sum.inl ⟨B.1, by
          obtain ⟨C, hCQ, hBC⟩ := hPQ' B.1 B.2
          by_cases hCP : C ∈ P.parts
          · exact (P.eq_of_subset_parts (P.nonempty_of_mem B.1 B.2) B.2 hCP
              (Finset.Subset.refl _) hBC) ▸ hCQ
          · exfalso
            exact z.2 ((hsupR z.1).mpr ⟨C, hCQ, hCP, by rw [hz, blockFiber_inl]; exact hBC⟩)⟩
      | Sum.inr x => Sum.inr ⟨x.1, fun hxQ ↦ by
          obtain ⟨C, hCQ, hxC⟩ := Q.mem_support_iff.mp hxQ
          by_cases hCP : C ∈ P.parts
          · exact x.2 (P.mem_support_iff.mpr ⟨C, hCP, hxC⟩)
          · exact z.2 ((hsupR z.1).mpr ⟨C, hCQ, hCP, by
              rw [hz, blockFiber_inr]; exact Finset.singleton_subset_iff.mpr hxC⟩)⟩
  let invQ : BlockQuotVert Q → BlockQuotVert R := fun
    | Sum.inl C =>
      if hCP : C.1 ∈ P.parts then
        Sum.inr ⟨Sum.inl ⟨C.1, hCP⟩, fun h ↦ by
          obtain ⟨C', hC'Q, hC'nP, hsub⟩ := (hsupR _).mp h
          rw [blockFiber_inl] at hsub
          exact hC'nP ((Q.eq_of_subset_parts (Q.nonempty_of_mem C.1 C.2) C.2 hC'Q
            (Finset.Subset.refl _) hsub) ▸ hCP)⟩
      else
        Sum.inl ⟨mkJ C.1, by
          rw [PartialPartition.quotientBlocks_parts]
          exact Finset.mem_image.mpr ⟨C.1, Finset.mem_filter.mpr ⟨C.2, hCP⟩, rfl⟩⟩
    | Sum.inr x =>
      have hxP : x.1 ∉ P.support := fun hm ↦ by
        obtain ⟨B, hBP, hxB⟩ := P.mem_support_iff.mp hm
        obtain ⟨C, hCQ, hBC⟩ := hPQ' B hBP
        exact x.2 (Q.mem_support_iff.mpr ⟨C, hCQ, hBC hxB⟩)
      Sum.inr ⟨Sum.inr ⟨x.1, hxP⟩, fun h ↦ by
        obtain ⟨C, hCQ, _, hsub⟩ := (hsupR _).mp h
        rw [blockFiber_inr] at hsub
        exact x.2 (Q.mem_support_iff.mpr ⟨C, hCQ, Finset.singleton_subset_iff.mp hsub⟩)⟩
  let eqQ : BlockQuotVert R ≃ BlockQuotVert Q :=
    { toFun := toQ, invFun := invQ
      left_inv := fun
        | Sum.inl J => by
          have hJ : J.1 ∈ (Q.parts.filter fun C ↦ C ∉ P.parts).image fun C ↦
              Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C := by
            simpa only [R, PartialPartition.quotientBlocks_parts] using J.2
          obtain ⟨C, hC, hCJ⟩ := Finset.mem_image.mp hJ
          obtain ⟨hCQ, hCnP⟩ := Finset.mem_filter.mp hC
          have hbiU : J.1.biUnion (blockFiber P) = C := by
            rw [← hCJ, biUnion_filter_blockFiber_eq hPQ hCQ]
          simp only [toQ, invQ, hbiU, hCnP, ↓reduceDIte]
          exact congrArg Sum.inl (Subtype.ext hCJ)
        | Sum.inr ⟨Sum.inl B, _⟩ => by simp [toQ, invQ, B.2]
        | Sum.inr ⟨Sum.inr _, _⟩ => rfl
      right_inv := fun
        | Sum.inl C => by
          dsimp only [invQ]
          by_cases hCP : C.1 ∈ P.parts
          · simp [hCP, toQ]
          · simp only [hCP, ↓reduceDIte, toQ]
            exact congrArg Sum.inl (Subtype.ext (biUnion_filter_blockFiber_eq hPQ C.2))
        | Sum.inr _ => rfl }
  have hfib_union : ∀ w : BlockQuotVert R,
      (blockFiber R w).biUnion (blockFiber P) = blockFiber Q (toQ w) := fun
    | Sum.inl _ => by simp [toQ, blockFiber_inl]
    | Sum.inr ⟨Sum.inl _, _⟩ => by simp [toQ, blockFiber_inl]
    | Sum.inr ⟨Sum.inr _, _⟩ => by simp [toQ, blockFiber_inr]
  have hsum_R : ∀ (w : BlockQuotVert R) (f : V → ℕ),
      (∑ z ∈ blockFiber R w, ∑ u ∈ blockFiber P z, f u) = ∑ u ∈ blockFiber Q (toQ w), f u := by
    intro w f; rw [← hfib_union w, Finset.sum_biUnion]
    intro z₁ _ z₂ _ hne; exact blockFiber_disjoint P hne
  refine
    { toMatrixIso :=
        { toEquiv := eqQ
          map_mat := fun w₁ w₂ ↦ by
            dsimp only [eqQ, Equiv.coe_fn_mk]
            have hm₁ := ExtSymMat.contractBlocks_mat (E.contractBlocks P) R
            have hm₂ := ExtSymMat.contractBlocks_mat E P
            have hm₃ := ExtSymMat.contractBlocks_mat E Q
            rw [hm₁, hm₂, hm₃]
            by_cases h : w₁ = w₂
            · subst h; simp
            · have h' : toQ w₁ ≠ toQ w₂ := fun e ↦ h (eqQ.injective e)
              rw [SymMat.contractBlocks_mat_ne _ _ h, SymMat.contractBlocks_mat_ne _ _ h']
              have hne_z : ∀ z₁ ∈ blockFiber R w₁, ∀ z₂ ∈ blockFiber R w₂, z₁ ≠ z₂ :=
                fun z₁ h₁ z₂ h₂ e ↦ Finset.disjoint_left.mp (blockFiber_disjoint R h) h₁ (e ▸ h₂)
              calc (∑ z₁ ∈ blockFiber R w₁, ∑ z₂ ∈ blockFiber R w₂,
                      (E.mat.contractBlocks P).mat z₁ z₂)
                  _ = ∑ z₁ ∈ blockFiber R w₁, ∑ z₂ ∈ blockFiber R w₂,
                        ∑ u ∈ blockFiber P z₁, ∑ v ∈ blockFiber P z₂, E.mat.mat u v :=
                    Finset.sum_congr rfl fun z₁ h₁ ↦ Finset.sum_congr rfl fun z₂ h₂ ↦
                      SymMat.contractBlocks_mat_ne E.mat P (hne_z z₁ h₁ z₂ h₂)
                  _ = ∑ z₁ ∈ blockFiber R w₁, ∑ u ∈ blockFiber P z₁,
                        ∑ z₂ ∈ blockFiber R w₂, ∑ v ∈ blockFiber P z₂, E.mat.mat u v :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                  _ = ∑ z₁ ∈ blockFiber R w₁, ∑ u ∈ blockFiber P z₁,
                        ∑ v ∈ blockFiber Q (toQ w₂), E.mat.mat u v :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun u _ ↦
                      hsum_R w₂ (E.mat.mat u)
                  _ = ∑ u ∈ blockFiber Q (toQ w₁), ∑ v ∈ blockFiber Q (toQ w₂), E.mat.mat u v :=
                    hsum_R w₁ fun u ↦ ∑ v ∈ blockFiber Q (toQ w₂), E.mat.mat u v }
      map_extVec := fun w ↦ by
        change ((E.contractBlocks P).contractBlocks R).extVec w =
          (E.contractBlocks Q).extVec (toQ w)
        rw [ExtSymMat.contractBlocks_extVec, ExtSymMat.contractBlocks_extVec]
        simpa [ExtSymMat.contractBlocks_extVec] using hsum_R w E.extVec }

/-! ### Admissibility preservation and inverse identity for `quotientBlocks` / `liftBlocks` -/

/-- If `P` and `Q` are admissible for `M` and `P` refines `Q`, then `P.quotientBlocks Q` is
admissible for `M.contractBlocks P`. -/
theorem isAdm_quotientBlocks {V : Type*} [Fintype V] [DecidableEq V] {M : SymMat V}
    {P Q : PartialPartition (Finset.univ : Finset V)}
    (hP : M.IsAdm P) (hQ : M.IsAdm Q) (hPQ : P.Refines Q) :
    (M.contractBlocks P).IsAdm (P.quotientBlocks Q hPQ) := by
  rw [SymMat.isAdm_iff]
  intro J hJR
  rw [PartialPartition.quotientBlocks_parts] at hJR
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hJR
  obtain ⟨hCQ, hCnP⟩ := Finset.mem_filter.mp hC
  have hMC : (M.submat C).IsConn := (SymMat.isAdm_iff M Q).mp hQ C hCQ
  have hL : MatrixIso
      ((M.contractBlocks P).submat
        (Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C))
      ((M.toZeroExt.contractBlocks P).submat
        (Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C)).mat :=
    { toEquiv := Equiv.refl _
      map_mat := fun a b ↦ by
        change (M.contractBlocks P).mat a.1 b.1 = (M.toZeroExt.contractBlocks P).mat.mat a.1 b.1
        exact (congrFun (congrFun (congrArg SymMat.mat
          (ExtSymMat.contractBlocks_mat M.toZeroExt P)) a.1) b.1).symm }
  have hR : MatrixIso ((M.toZeroExt.submat C).contractBlocks (P.restrictTo C)).mat
      ((M.submat C).contractBlocks (P.restrictTo C)) :=
    { toEquiv := Equiv.refl _
      map_mat := fun a b ↦ congrFun (congrFun (congrArg SymMat.mat
        (ExtSymMat.contractBlocks_mat (M.toZeroExt.submat C) (P.restrictTo C))) a) b }
  have he := (hL.trans (extContractBlocksSubmatIso M.toZeroExt P Q hPQ C hCQ).toMatrixIso).trans hR
  rw [he.isConn_iff]
  have hP_rest : ∀ c ∈ (P.restrictTo C).parts, ((M.submat C).submat c).IsConn := by
    intro c hc
    rw [PartialPartition.restrictTo_parts] at hc
    obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
    exact (SymMat.submatNestedIso hBC M).isConn_iff.mpr ((SymMat.isAdm_iff M P).mp hP B hBP)
  have hnt : Nontrivial (BlockQuotVert (P.restrictTo C)) := by
    by_contra hsub
    have hsub' : Subsingleton (BlockQuotVert (P.restrictTo C)) :=
      not_nontrivial_iff_subsingleton.mp hsub
    obtain ⟨u, _⟩ := hMC.nontrivial
    let z₀ := blockProj (P.restrictTo C) u
    have hall : ∀ x : C, x ∈ blockFiber (P.restrictTo C) z₀ := fun x ↦ by
      rw [mem_blockFiber_iff]; exact Subsingleton.elim _ _
    cases hz : z₀ with
    | inl c =>
      have hcMem : c.1 ∈ (P.parts.filter fun S ↦ S ⊆ C).attach.image
          fun B ↦ C.attach.filter fun x ↦ x.1 ∈ B.1 := by
        simpa only [PartialPartition.restrictTo_parts] using c.2
      obtain ⟨⟨B, hB⟩, _, hBc⟩ := Finset.mem_image.mp hcMem
      obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
      have hCB : C ⊆ B := fun v hvC ↦ by
        have hv' : (⟨v, hvC⟩ : C) ∈ c.1 := by
          have hv := hall ⟨v, hvC⟩; rwa [hz, blockFiber_inl] at hv
        rw [← hBc, Finset.mem_filter] at hv'
        exact hv'.2
      exact hCnP (le_antisymm hCB hBC ▸ hBP)
    | inr y =>
      obtain ⟨u₁, u₂, h12⟩ := hMC.nontrivial
      have h1 : u₁ = y.1 := Finset.mem_singleton.mp (by
        have hv := hall u₁; rwa [hz, blockFiber_inr] at hv)
      have h2 : u₂ = y.1 := Finset.mem_singleton.mp (by
        have hv := hall u₂; rwa [hz, blockFiber_inr] at hv)
      exact h12 (h1.trans h2.symm)
  exact (prop_2_5_contractBlocks_isConn_iff (M.submat C) (P.restrictTo C) hP_rest hnt).mpr hMC

/-- Lifting an admissible partition `R` of `M.contractBlocks P` produces an admissible partition
`P.liftBlocks R` of `M`. -/
theorem isAdm_liftBlocks {V : Type*} [Fintype V] [DecidableEq V] {M : SymMat V}
    {P : PartialPartition (Finset.univ : Finset V)}
    {R : PartialPartition (Finset.univ : Finset (BlockQuotVert P))}
    (hP : M.IsAdm P) (hR : (M.contractBlocks P).IsAdm R) :
    M.IsAdm (P.liftBlocks R) := by
  have hnoSing : ∀ J ∈ R.parts, ∀ B : P.parts, J ≠ {Sum.inl B} := fun J hJR B hEq ↦ by
    obtain ⟨a, b, hab⟩ := ((SymMat.isAdm_iff _ R).mp hR J hJR).nontrivial
    have ha : a.1 = Sum.inl B := Finset.mem_singleton.mp (hEq ▸ a.2)
    have hb : b.1 = Sum.inl B := Finset.mem_singleton.mp (hEq ▸ b.2)
    exact hab (Subtype.ext (ha.trans hb.symm))
  have h28 := prop_2_8_refinement_converse M P R hnoSing
  rw [SymMat.isAdm_iff]
  intro C hCQ
  rw [PartialPartition.liftBlocks_parts] at hCQ
  rcases Finset.mem_union.mp hCQ with h1 | h2
  · exact (SymMat.isAdm_iff M P).mp hP C (Finset.mem_filter.mp h1).1
  · obtain ⟨J, hJR, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨eJ⟩ := h28.2.1 J hJR
    have hconn_b : ((M.submat (J.biUnion (blockFiber P))).contractBlocks
        (P.restrictTo (J.biUnion (blockFiber P)))).IsConn :=
      eJ.isConn_iff.mp ((SymMat.isAdm_iff _ R).mp hR J hJR)
    have hP_rest : ∀ c ∈ (P.restrictTo (J.biUnion (blockFiber P))).parts,
        ((M.submat (J.biUnion (blockFiber P))).submat c).IsConn := by
      intro c hc
      rw [PartialPartition.restrictTo_parts] at hc
      obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
      exact (extSubmatNestedIso M.toZeroExt hBC).toMatrixIso.isConn_iff.mpr
        ((SymMat.isAdm_iff M P).mp hP B hBP)
    exact (prop_2_5_contractBlocks_isConn_iff _ _ hP_rest hconn_b.nontrivial).mp hconn_b

/-- Pulling back `P.quotientBlocks Q hPQ` along `P.liftBlocks` recovers `Q`. -/
theorem liftBlocks_quotientBlocks {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : PartialPartition (Finset.univ : Finset V)} (hPQ : P.Refines Q) :
    P.liftBlocks (P.quotientBlocks Q hPQ) = Q := by
  let R := P.quotientBlocks Q hPQ
  have hPQ' := (PartialPartition.refines_iff P Q).mp hPQ
  ext S
  simp only [PartialPartition.liftBlocks_parts, Finset.mem_union, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · rintro (⟨hSP, hnot⟩ | ⟨J, hJR, rfl⟩)
    · obtain ⟨C, hCQ, hSC⟩ := hPQ' S hSP
      by_cases hCP : C ∈ P.parts
      · exact (P.eq_of_subset_parts (P.nonempty_of_mem S hSP) hSP hCP
          (Finset.Subset.refl S) hSC) ▸ hCQ
      · exfalso
        apply hnot
        refine ⟨hSP, R.mem_support_iff.mpr ⟨Finset.univ.filter fun z ↦ blockFiber P z ⊆ C,
          PartialPartition.quotientBlocks_parts P Q hPQ ▸
            Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCQ, hCP⟩, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [blockFiber_inl]; exact hSC⟩⟩⟩
    · rw [PartialPartition.quotientBlocks_parts] at hJR
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hJR
      have hCQ : C ∈ Q.parts := (Finset.mem_filter.mp hC).1
      rwa [biUnion_filter_blockFiber_eq hPQ hCQ]
  · intro hSQ
    by_cases hSP : S ∈ P.parts
    · refine Or.inl ⟨hSP, fun ⟨_, hsup⟩ ↦ ?_⟩
      obtain ⟨J, hJR, hBJ⟩ := R.mem_support_iff.mp hsup
      rw [PartialPartition.quotientBlocks_parts] at hJR
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hJR
      obtain ⟨hCQ, hCnP⟩ := Finset.mem_filter.mp hC
      have hSC : S ⊆ C := by
        have hz := (Finset.mem_filter.mp hBJ).2; rwa [blockFiber_inl] at hz
      have hEq : S = C := Q.eq_of_subset_parts (Q.nonempty_of_mem S hSQ) hSQ hCQ
        (Finset.Subset.refl S) hSC
      exact hCnP (hEq ▸ hSP)
    · refine Or.inr ⟨Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ S,
        PartialPartition.quotientBlocks_parts P Q hPQ ▸
          Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSQ, hSP⟩, rfl⟩,
        biUnion_filter_blockFiber_eq hPQ hSQ⟩

/-! ### Active-vertex admissibility equivalence `admActiveEquiv` -/

lemma isConn_submat_contractBlocks_subset_activeVerts {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    {J : Finset (BlockQuotVert P)} (hJ : ((M.contractBlocks P).submat J).IsConn) :
    J ⊆ M.activeVerts P := by
  intro z hz
  obtain ⟨w, hw⟩ := (SymMat.noIsolated_iff _).mp hJ.noIsolated ⟨z, hz⟩
  exact (SymMat.mem_activeVerts_iff M P z).mpr ⟨w.1, hw⟩

/-- Push a partial partition of `M.activeVerts P` forward to `BlockQuotVert P`. -/
def admToBlocksPart {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R₀ : PartialPartition (Finset.univ : Finset (M.activeVerts P))) :
    PartialPartition (Finset.univ : Finset (BlockQuotVert P)) where
  parts := R₀.parts.image (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ h := by
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z, hz⟩ := R₀.nonempty_of_mem J₀ hJ₀
    exact ⟨z.1, Finset.mem_map.mpr ⟨z, hz, rfl⟩⟩
  pairwiseDisjoint _ h₁ _ h₂ hne := by
    obtain ⟨J₁, hJ₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨J₂, hJ₂, rfl⟩ := Finset.mem_image.mp h₂
    have hne₀ : J₁ ≠ J₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hz₁
    obtain ⟨a₂, ha₂, haeq⟩ := Finset.mem_map.mp hz₂
    have ha : a₂ = a₁ := Subtype.ext haeq
    exact Finset.disjoint_left.mp (R₀.pairwiseDisjoint hJ₁ hJ₂ hne₀) ha₁ (ha ▸ ha₂)

private noncomputable def blocksToAdmPart {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)))
    (hR : (M.contractBlocks P).IsAdm R) :
    PartialPartition (Finset.univ : Finset (M.activeVerts P)) where
  parts := R.parts.image fun J ↦ (M.activeVerts P).attach.filter fun x ↦ x.1 ∈ J
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hc := by
    obtain ⟨J, hJR, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨z, hzJ⟩ := R.nonempty_of_mem J hJR
    have hsub := isConn_submat_contractBlocks_subset_activeVerts M P
      ((SymMat.isAdm_iff _ R).mp hR J hJR)
    exact ⟨⟨z, hsub hzJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hzJ⟩⟩
  pairwiseDisjoint _ hc₁ _ hc₂ hne := by
    obtain ⟨J₁, hJ₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨J₂, hJ₂, rfl⟩ := Finset.mem_image.mp hc₂
    have hneJ : J₁ ≠ J₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Finset.disjoint_left.mp (R.pairwiseDisjoint hJ₁ hJ₂ hneJ)
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2

private lemma admToBlocksPart_parts {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R₀ : PartialPartition (Finset.univ : Finset (M.activeVerts P))) :
    (admToBlocksPart M P R₀).parts =
      R₀.parts.image (Finset.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rfl

private lemma blocksToAdmPart_parts {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)))
    (hR : (M.contractBlocks P).IsAdm R) :
    (blocksToAdmPart M P R hR).parts =
      R.parts.image fun J ↦ (M.activeVerts P).attach.filter fun x ↦ x.1 ∈ J := by
  rfl

private lemma blocksToAdmPart_isAdm {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)))
    (hR : (M.contractBlocks P).IsAdm R) :
    (M.contractAdm P).IsAdm (blocksToAdmPart M P R hR) := by
  rw [SymMat.isAdm_iff]
  intro J₀ hJ₀
  rw [blocksToAdmPart_parts] at hJ₀
  obtain ⟨J, hJR, hJeq⟩ := Finset.mem_image.mp hJ₀
  have hsub := isConn_submat_contractBlocks_subset_activeVerts M P
    ((SymMat.isAdm_iff _ R).mp hR J hJR)
  have hmem : ∀ z : M.activeVerts P, z ∈ J₀ ↔ z.1 ∈ J := fun z ↦ by
    rw [← hJeq, Finset.mem_filter]
    exact and_iff_right (Finset.mem_attach _ _)
  let e : MatrixIso ((M.contractAdm P).submat J₀) ((M.contractBlocks P).submat J) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1.1, (hmem x.1).mp x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hsub y.2⟩, (hmem _).mpr y.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl }
      map_mat := fun a b ↦ by
        change (M.contractAdm P).mat a.1 b.1 = (M.contractBlocks P).mat a.1.1 b.1.1
        exact M.contractAdm_mat P a.1 b.1 }
  exact e.isConn_iff.mpr ((SymMat.isAdm_iff _ R).mp hR J hJR)

private lemma admToBlocksPart_injective {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V)) :
    Function.Injective (admToBlocksPart M P) := by
  intro R₁ R₂ hEq
  have hinj : Function.Injective
      (Finset.map ⟨Subtype.val, Subtype.val_injective⟩ :
        Finset (M.activeVerts P) → Finset (BlockQuotVert P)) := fun s t h ↦ by
    ext x; simpa using Finset.ext_iff.mp h x.1
  ext J₀
  have hmem := Finset.ext_iff.mp (congrArg PartialPartition.parts hEq)
    (J₀.map ⟨Subtype.val, Subtype.val_injective⟩)
  simpa only [admToBlocksPart_parts, Finset.mem_image, hinj.eq_iff, exists_eq_right] using hmem

/-- Canonical bijection `(M // P).admFinset ≃ {R // (M / P).IsAdm R}` (`main.tex` Eq. (2.14)). -/
noncomputable def admActiveEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V)) :
    (M.contractAdm P).admFinset ≃
      {R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)) //
        (M.contractBlocks P).IsAdm R} where
  toFun R₀ := ⟨admToBlocksPart M P R₀.1, by
    rw [SymMat.isAdm_iff]
    intro J hJR
    rw [admToBlocksPart_parts] at hJR
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.mp hJR
    have hmem : ∀ z : M.activeVerts P,
        z ∈ J₀ ↔ z.1 ∈ J₀.map ⟨Subtype.val, Subtype.val_injective⟩ := fun z ↦ by
      simp
    let e : MatrixIso ((M.contractAdm P).submat J₀)
        ((M.contractBlocks P).submat (J₀.map ⟨Subtype.val, Subtype.val_injective⟩)) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x.1.1, (hmem x.1).mp x.2⟩
            invFun := fun y ↦
              let h := Finset.mem_map.mp y.2
              ⟨⟨y.1, h.choose_spec.2 ▸ h.choose.2⟩, by
                rw [show (⟨y.1, h.choose_spec.2 ▸ h.choose.2⟩ : M.activeVerts P) = h.choose from
                  Subtype.ext h.choose_spec.2.symm]
                exact h.choose_spec.1⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl }
        map_mat := fun a b ↦ by
          change (M.contractAdm P).mat a.1 b.1 = (M.contractBlocks P).mat a.1.1 b.1.1
          exact M.contractAdm_mat P a.1 b.1 }
    exact e.isConn_iff.mp
      ((SymMat.isAdm_iff _ R₀.1).mp (SymMat.mem_admFinset_iff.mp R₀.2) J₀ hJ₀)⟩
  invFun R := ⟨blocksToAdmPart M P R.1 R.2,
    SymMat.mem_admFinset_iff.mpr (blocksToAdmPart_isAdm M P R.1 R.2)⟩
  left_inv R₀ := by
    apply Subtype.ext; apply admToBlocksPart_injective M P
    ext J
    rw [admToBlocksPart_parts, blocksToAdmPart_parts, admToBlocksPart_parts]
    simp only [Finset.mem_image]
    have hfilter : ∀ (J₀ : Finset (M.activeVerts P)),
        ((M.activeVerts P).attach.filter fun x ↦
          x.1 ∈ J₀.map ⟨Subtype.val, Subtype.val_injective⟩) = J₀ := fun J₀ ↦ by
      ext x
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨b, hb, hbx⟩ ↦ Subtype.ext hbx ▸ hb, fun hx ↦ ⟨x, hx, rfl⟩⟩
    constructor
    · rintro ⟨_, ⟨_, ⟨J₀, hJ₀, rfl⟩, rfl⟩, rfl⟩
      exact ⟨J₀, hJ₀, by rw [hfilter J₀]⟩
    · rintro ⟨J₀, hJ₀, rfl⟩
      exact ⟨(M.activeVerts P).attach.filter fun x ↦
          x.1 ∈ J₀.map ⟨Subtype.val, Subtype.val_injective⟩,
        ⟨J₀.map ⟨Subtype.val, Subtype.val_injective⟩, ⟨J₀, hJ₀, rfl⟩, rfl⟩,
        by rw [hfilter J₀]⟩
  right_inv R := by
    apply Subtype.ext; ext J
    have hsub : ∀ K ∈ R.1.parts, K ⊆ M.activeVerts P := fun K hK ↦
      isConn_submat_contractBlocks_subset_activeVerts M P ((SymMat.isAdm_iff _ R.1).mp R.2 K hK)
    rw [admToBlocksPart_parts, blocksToAdmPart_parts]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨K, hKR, rfl⟩, rfl⟩
      have hEq : ((M.activeVerts P).attach.filter fun x ↦ x.1 ∈ K).map
          ⟨Subtype.val, Subtype.val_injective⟩ = K := by
        ext z
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨a, ha, haz⟩ ↦ haz ▸ ha, fun hz ↦ ⟨⟨z, hsub K hKR hz⟩, hz, rfl⟩⟩
      rwa [hEq]
    · intro hJR
      refine ⟨(M.activeVerts P).attach.filter fun x ↦ x.1 ∈ J, ⟨J, hJR, rfl⟩, ?_⟩
      ext z
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha, haz⟩ ↦ haz ▸ ha, fun hz ↦ ⟨⟨z, hsub J hJR hz⟩, hz, rfl⟩⟩

lemma admActiveEquiv_val {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R₀ : (M.contractAdm P).admFinset) :
    (admActiveEquiv M P R₀).1 = admToBlocksPart M P R₀.1 := by
  rfl

private lemma extContractAdm_extVec {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) (z : E.mat.activeVerts P) :
    (E.contractAdm P).extVec z = (E.contractBlocks P).extVec z.1 := by
  rw [ExtSymMat.contractAdm_def]; rfl

lemma extContractAdm_admBlocksClass_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R₀ : (E.contractAdm P).mat.admFinset) :
    let R₀' : (E.mat.contractAdm P).admFinset :=
      ⟨R₀.1, by simpa [ExtSymMat.contractAdm_mat] using R₀.2⟩
    (E.contractAdm P).admBlocksClass R₀.1 (SymMat.mem_admFinset_iff.mp R₀.2) =
      (E.contractBlocks P).admBlocksClass (admActiveEquiv E.mat P R₀').1
        (by simpa [ExtSymMat.contractBlocks_mat] using (admActiveEquiv E.mat P R₀').2) := by
  intro R₀'
  let R := (admActiveEquiv E.mat P R₀').1
  have hinj : Function.Injective
      (Finset.map ⟨Subtype.val, Subtype.val_injective⟩ :
        Finset (E.mat.activeVerts P) → Finset (BlockQuotVert P)) := fun s t h ↦ by
    ext x; simpa using Finset.ext_iff.mp h x.1
  let eqParts : R₀.1.parts ≃ R.parts :=
    { toFun := fun J₀ ↦ ⟨J₀.1.map ⟨Subtype.val, Subtype.val_injective⟩,
        Finset.mem_image.mpr ⟨J₀.1, J₀.2, rfl⟩⟩
      invFun := fun J ↦
        ⟨(Finset.mem_image.mp J.2).choose, (Finset.mem_image.mp J.2).choose_spec.1⟩
      left_inv := fun J₀ ↦ Subtype.ext (hinj (Finset.mem_image.mp
        (Finset.mem_image.mpr ⟨J₀.1, J₀.2, rfl⟩)).choose_spec.2)
      right_inv := fun J ↦ Subtype.ext (Finset.mem_image.mp J.2).choose_spec.2 }
  rw [ExtSymMat.admBlocksClass_def, ExtSymMat.admBlocksClass_def]
  refine Fintype.prod_equiv eqParts _ _ fun J₀ ↦ ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨?_⟩
  have he := extSubmatSubmatMapIso (E.contractBlocks P) (E.mat.activeVerts P) J₀.1
  have hcongr : ExtMatrixIso ((E.contractAdm P).submat J₀.1)
      (((E.contractBlocks P).submat (E.mat.activeVerts P)).submat J₀.1) :=
    { toMatrixIso :=
        { toEquiv := Equiv.refl _
          map_mat := fun a b ↦ by
            change (E.contractAdm P).mat.mat a.1 b.1 = (E.contractBlocks P).mat.mat a.1.1 b.1.1
            exact (congrFun (congrFun (congrArg SymMat.mat
                (ExtSymMat.contractAdm_mat E P)) a.1) b.1).trans
              ((E.mat.contractAdm_mat P a.1 b.1).trans
                (congrFun (congrFun (congrArg SymMat.mat
                  (ExtSymMat.contractBlocks_mat E P).symm) a.1.1) b.1.1)) }
      map_extVec := fun a ↦ by
        change (E.contractAdm P).extVec a.1 = (E.contractBlocks P).extVec a.1.1
        exact extContractAdm_extVec E P a.1 }
  exact hcongr.trans he

lemma extContractAdm_contractAdmClass_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R₀ : (E.contractAdm P).mat.admFinset) :
    let R₀' : (E.mat.contractAdm P).admFinset :=
      ⟨R₀.1, by simpa [ExtSymMat.contractAdm_mat] using R₀.2⟩
    (E.contractAdm P).contractAdmClass R₀.1 =
      (E.contractBlocks P).contractAdmClass (admActiveEquiv E.mat P R₀').1 := by
  intro R₀'
  let A := E.mat.activeVerts P
  let E' := E.contractBlocks P
  let E₀ := E.contractAdm P
  let R := (admActiveEquiv E.mat P R₀').1
  have hinj : Function.Injective
      (Finset.map ⟨Subtype.val, Subtype.val_injective⟩ :
        Finset A → Finset (BlockQuotVert P)) := fun s t h ↦ by
    ext x; simpa using Finset.ext_iff.mp h x.1
  let eParts : R₀.1.parts ≃ R.parts :=
    { toFun := fun J₀ ↦ ⟨J₀.1.map ⟨Subtype.val, Subtype.val_injective⟩,
        Finset.mem_image.mpr ⟨J₀.1, J₀.2, rfl⟩⟩
      invFun := fun J ↦
        ⟨(Finset.mem_image.mp J.2).choose, (Finset.mem_image.mp J.2).choose_spec.1⟩
      left_inv := fun J₀ ↦ Subtype.ext (hinj (Finset.mem_image.mp
        (Finset.mem_image.mpr ⟨J₀.1, J₀.2, rfl⟩)).choose_spec.2)
      right_inv := fun J ↦ Subtype.ext (Finset.mem_image.mp J.2).choose_spec.2 }
  have hsup : ∀ x : A, x ∈ R₀.1.support ↔ x.1 ∈ R.support := fun x ↦ by
    simp only [PartialPartition.mem_support_iff, R, admActiveEquiv_val, admToBlocksPart_parts,
      Finset.mem_image]
    exact ⟨fun ⟨J₀, hJ₀, hxJ₀⟩ ↦ ⟨_, ⟨J₀, hJ₀, rfl⟩, Finset.mem_map.mpr ⟨x, hxJ₀, rfl⟩⟩,
      fun ⟨_, ⟨J₀, hJ₀, rfl⟩, hx⟩ ↦ by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
        exact ⟨J₀, hJ₀, (Subtype.ext hyx : y = x) ▸ hy⟩⟩
  let toVert : BlockQuotVert R₀.1 → BlockQuotVert R
    | Sum.inl J₀ => Sum.inl (eParts J₀)
    | Sum.inr x₀ => Sum.inr ⟨x₀.1.1, fun h ↦ x₀.2 ((hsup x₀.1).mpr h)⟩
  have htoVert_inj : Function.Injective toVert := fun a b h ↦ by
    rcases a with J₁ | x₁ <;> rcases b with J₂ | x₂
    · exact congrArg Sum.inl (eParts.injective (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inl_ne_inr h.symm).elim
    · dsimp only [toVert] at h
      have hval := congrArg (Subtype.val : {z : BlockQuotVert P // z ∉ R.support} → BlockQuotVert P)
        (Sum.inr.inj h)
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext hval))
  have hfiber : ∀ w₀ : BlockQuotVert R₀.1,
      blockFiber R (toVert w₀) =
        (blockFiber R₀.1 w₀).map ⟨Subtype.val, Subtype.val_injective⟩ := fun
    | Sum.inl J₀ => by
      dsimp only [toVert, eParts]
      rw [blockFiber_inl, blockFiber_inl]
      rfl
    | Sum.inr x₀ => by
      dsimp only [toVert]
      rw [blockFiber_inr, blockFiber_inr]
      simp
  have hmat_vert : ∀ w₁ w₂ : BlockQuotVert R₀.1,
      (E₀.mat.contractBlocks R₀.1).mat w₁ w₂ =
        (E'.mat.contractBlocks R).mat (toVert w₁) (toVert w₂) := fun w₁ w₂ ↦ by
    by_cases h : w₁ = w₂
    · subst h; simp
    · have h' : toVert w₁ ≠ toVert w₂ := fun e ↦ h (htoVert_inj e)
      rw [SymMat.contractBlocks_mat_ne _ _ h, SymMat.contractBlocks_mat_ne _ _ h',
        hfiber w₁, hfiber w₂, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        change E₀.mat.mat u v = E'.mat.mat u.1 v.1
        rw [ExtSymMat.contractAdm_mat, SymMat.contractAdm_mat, ExtSymMat.contractBlocks_mat]
  have hext_vert : ∀ w₀ : BlockQuotVert R₀.1,
      (E₀.contractBlocks R₀.1).extVec w₀ = (E'.contractBlocks R).extVec (toVert w₀) := fun w₀ ↦ by
    rw [ExtSymMat.contractBlocks_extVec, ExtSymMat.contractBlocks_extVec, hfiber w₀, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ extContractAdm_extVec E P u
  have hrange : ∀ w : BlockQuotVert R, w ∈ E'.mat.activeVerts R →
      ∃ w₀ : BlockQuotVert R₀.1, toVert w₀ = w := fun w hw ↦ by
    cases w with
    | inl J => exact ⟨Sum.inl (eParts.symm J), by simp [toVert]⟩
    | inr z =>
      obtain ⟨w', hw'⟩ := (SymMat.mem_activeVerts_iff E'.mat R _).mp hw
      have hne : (Sum.inr z : BlockQuotVert R) ≠ w' := by
        rintro rfl; simp at hw'
      rw [SymMat.contractBlocks_mat_ne _ _ hne, blockFiber_inr, Finset.sum_singleton] at hw'
      obtain ⟨v, _, hpos⟩ := Finset.sum_pos_iff.mp hw'
      have hv_act : ∃ v : BlockQuotVert P, 0 < (E.mat.contractBlocks P).mat z.1 v :=
        ⟨v, by rwa [← ExtSymMat.contractBlocks_mat]⟩
      have hzA : z.1 ∈ A := (SymMat.mem_activeVerts_iff E.mat P z.1).mpr hv_act
      exact ⟨Sum.inr ⟨⟨z.1, hzA⟩, fun hm ↦ z.2 ((hsup ⟨z.1, hzA⟩).mp hm)⟩, rfl⟩
  have hact_iff : ∀ w₀ : BlockQuotVert R₀.1,
      w₀ ∈ E₀.mat.activeVerts R₀.1 ↔ toVert w₀ ∈ E'.mat.activeVerts R := fun w₀ ↦ by
    rw [SymMat.mem_activeVerts_iff, SymMat.mem_activeVerts_iff]
    constructor
    · rintro ⟨w₁, hw₁⟩
      exact ⟨toVert w₁, by rwa [← hmat_vert w₀ w₁]⟩
    · rintro ⟨w', hw'⟩
      have hw'_act : w' ∈ E'.mat.activeVerts R :=
        (SymMat.mem_activeVerts_iff E'.mat R w').mpr
          ⟨toVert w₀, by rwa [(E'.mat.contractBlocks R).mat_symm]⟩
      obtain ⟨w₁, rfl⟩ := hrange w' hw'_act
      exact ⟨w₁, by rwa [hmat_vert w₀ w₁]⟩
  rw [ExtSymMat.contractAdmClass_def, ExtSymMat.contractAdmClass_def]
  let mIso : MatrixIso
      ((E₀.contractBlocks R₀.1).submat (E₀.mat.activeVerts R₀.1)).mat
      ((E'.contractBlocks R).submat (E'.mat.activeVerts R)).mat :=
    { toEquiv :=
        { toFun := fun w₀ ↦ ⟨toVert w₀.1, (hact_iff w₀.1).mp w₀.2⟩
          invFun := fun w ↦
            ⟨(hrange w.1 w.2).choose,
              (hact_iff _).mpr ((hrange w.1 w.2).choose_spec.symm ▸ w.2)⟩
          left_inv := fun w₀ ↦ Subtype.ext
            (htoVert_inj (hrange (toVert w₀.1) ((hact_iff w₀.1).mp w₀.2)).choose_spec)
          right_inv := fun w ↦ Subtype.ext (hrange w.1 w.2).choose_spec }
      map_mat := fun w₁ w₂ ↦ by
        change (E₀.contractBlocks R₀.1).mat.mat w₁.1 w₂.1 =
          (E'.contractBlocks R).mat.mat (toVert w₁.1) (toVert w₂.1)
        exact (congrFun (congrFun (congrArg SymMat.mat
            (ExtSymMat.contractBlocks_mat E₀ R₀.1)) w₁.1) w₂.1).trans
          ((hmat_vert w₁.1 w₂.1).trans
            (congrFun (congrFun (congrArg SymMat.mat
              (ExtSymMat.contractBlocks_mat E' R).symm) (toVert w₁.1)) (toVert w₂.1))) }
  exact ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨⟨mIso, fun w₀ ↦ hext_vert w₀.1⟩⟩

end Papers.arxiv_2309_05009
