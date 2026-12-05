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

public import Papers.arxiv_2309_05009.HopfAdjBase

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Adjacency-Matrix Coproducts and Counits on `HAdj` and `HAdjExt`

Formalizes Section 2.3 of Zhou Mai (`arXiv:2309.05009v1`): isomorphism invariance and direct-sum
multiplicativity of `comulSum`, the admissible-block Connes–Kreimer-type coproducts
`comulAdjAlgHom` and `comulAdjExtAlgHom` (Definition 2.4, Eq. (2.14)), and the counits
`counitAdjAlgHom` and `counitAdjExtAlgHom` (Eq. (2.14b)) on `HAdj` and `HAdjExt`. Coassociativity
(Theorem 2.1), connected gradings, conilpotency (Proposition 2.9), and the Takeuchi `HopfAlgebra`
antipode (Eq. (2.15)) appear in `HopfAdjCoassoc.lean` and `HopfAdjAntipode.lean`.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators TensorProduct

/-! ### Isomorphism invariance of `comulSum` -/

private def PartialPartition.equivOfEquiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) :
    PartialPartition (Finset.univ : Finset V) ≃ PartialPartition (Finset.univ : Finset W) where
  toFun := PartialPartition.mapEquiv e
  invFun := PartialPartition.mapEquiv e.symm
  left_inv P := by
    ext B; simp only [PartialPartition.mapEquiv_parts, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨B', hB', rfl⟩, h⟩ ↦ by
        have hEq : (B'.map e.toEmbedding).map e.symm.toEmbedding = B' := by ext x; simp
        rwa [← h, hEq],
      fun hB ↦ ⟨B.map e.toEmbedding, ⟨B, hB, rfl⟩, by ext x; simp⟩⟩
  right_inv Q := by
    ext C; simp only [PartialPartition.mapEquiv_parts, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨C', hC', rfl⟩, h⟩ ↦ by
        have hEq : (C'.map e.symm.toEmbedding).map e.toEmbedding = C' := by ext y; simp
        rwa [← h, hEq],
      fun hC ↦ ⟨C.map e.symm.toEmbedding, ⟨C, hC, rfl⟩, by ext y; simp⟩⟩

private def ExtMatrixIso.submatMap {V W : Type*}
    {E₁ : ExtSymMat V} {E₂ : ExtSymMat W} (e : ExtMatrixIso E₁ E₂) (B : Finset V) :
    ExtMatrixIso (E₁.submat B) (E₂.submat (B.map e.toMatrixIso.toEquiv.toEmbedding)) where
  toMatrixIso :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨e.toMatrixIso.toEquiv x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨e.toMatrixIso.toEquiv.symm y.1, by
            obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
            change e.toMatrixIso.toEquiv x = y.1 at hxy; simpa [← hxy] using hx⟩
          left_inv := fun x ↦ Subtype.ext (e.toMatrixIso.toEquiv.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.toMatrixIso.toEquiv.apply_symm_apply y.1) }
      map_mat := fun x y ↦ e.toMatrixIso.map_mat x.1 y.1 }
  map_extVec x := e.map_extVec x.1

/-- Isomorphism invariance of extended multi-block contraction. -/
noncomputable def ExtMatrixIso.contractBlocksIso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {E₁ : ExtSymMat V} {E₂ : ExtSymMat W} (e : ExtMatrixIso E₁ E₂)
    (P : PartialPartition (Finset.univ : Finset V)) :
    ExtMatrixIso (E₁.contractBlocks P)
      (E₂.contractBlocks (P.mapEquiv e.toMatrixIso.toEquiv)) := by
  let φ := e.toMatrixIso.toEquiv
  let eqParts : P.parts ≃ (P.mapEquiv φ).parts :=
    { toFun := fun B ↦ ⟨B.1.map φ.toEmbedding, by
        rw [PartialPartition.mapEquiv_parts]; exact Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩⟩
      invFun := fun C ↦ ⟨C.1.map φ.symm.toEmbedding, by
        have hC : C.1 ∈ P.parts.image (Finset.map φ.toEmbedding) := by
          simpa only [PartialPartition.mapEquiv_parts] using C.2
        obtain ⟨B, hB, hBC⟩ := Finset.mem_image.mp hC
        have hEq : C.1.map φ.symm.toEmbedding = B := by rw [← hBC]; ext x; simp
        rwa [hEq]⟩
      left_inv := fun B ↦ Subtype.ext (by ext x; simp)
      right_inv := fun C ↦ Subtype.ext (by ext y; simp) }
  let eqRest : {v : V // v ∉ P.support} ≃ {w : W // w ∉ (P.mapEquiv φ).support} :=
    { toFun := fun x ↦ ⟨φ x.1, fun hm ↦
        x.2 (by simpa [φ] using (PartialPartition.mem_support_mapEquiv φ P).mp hm)⟩
      invFun := fun y ↦ ⟨φ.symm y.1, fun hm ↦
        y.2 ((PartialPartition.mem_support_mapEquiv φ P).mpr hm)⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  let eqVert : BlockQuotVert P ≃ BlockQuotVert (P.mapEquiv φ) := Equiv.sumCongr eqParts eqRest
  have hfiber : ∀ z : BlockQuotVert P,
      blockFiber (P.mapEquiv e.toMatrixIso.toEquiv) (eqVert z) =
        (blockFiber P z).map e.toMatrixIso.toEquiv.toEmbedding := fun z ↦ by
    cases z with
    | inl B =>
      change blockFiber (P.mapEquiv e.toMatrixIso.toEquiv) (Sum.inl (eqParts B)) =
        (blockFiber P (Sum.inl B)).map e.toMatrixIso.toEquiv.toEmbedding
      rw [blockFiber_inl, blockFiber_inl]; rfl
    | inr x =>
      dsimp only [eqVert, Equiv.sumCongr_apply, Sum.map_inr, eqRest]
      ext w; simp [blockFiber_inr, φ]
  refine { toMatrixIso := { toEquiv := eqVert, map_mat := fun z₁ z₂ ↦ ?_ }
           map_extVec := fun z ↦ ?_ }
  · rw [ExtSymMat.contractBlocks_mat, ExtSymMat.contractBlocks_mat]
    by_cases h : z₁ = z₂
    · subst h; simp
    · have h' : eqVert z₁ ≠ eqVert z₂ := fun he ↦ h (eqVert.injective he)
      rw [SymMat.contractBlocks_mat_ne _ _ h, SymMat.contractBlocks_mat_ne _ _ h',
        hfiber z₁, hfiber z₂, Finset.sum_map]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun v _ ↦ e.toMatrixIso.map_mat u v
  · rw [ExtSymMat.contractBlocks_extVec, ExtSymMat.contractBlocks_extVec, hfiber z,
      Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ e.map_extVec u

/-- Induced isomorphism on active-vertex extended contractions from `ExtMatrixIso` of
`contractBlocks`. -/
noncomputable def ExtSymMat.contractAdmIsoOfBlocksIso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {E₁ : ExtSymMat V} {E₂ : ExtSymMat W}
    {P : PartialPartition (Finset.univ : Finset V)}
    {Q : PartialPartition (Finset.univ : Finset W)}
    (e : ExtMatrixIso (E₁.contractBlocks P) (E₂.contractBlocks Q)) :
    ExtMatrixIso ((E₁.contractBlocks P).submat (E₁.mat.activeVerts P))
      ((E₂.contractBlocks Q).submat (E₂.mat.activeVerts Q)) := by
  let φ := e.toMatrixIso.toEquiv
  have hmap : ∀ z w, (E₁.mat.contractBlocks P).mat z w =
      (E₂.mat.contractBlocks Q).mat (φ z) (φ w) := fun z w ↦ by
    simpa only [ExtSymMat.contractBlocks_mat] using e.toMatrixIso.map_mat z w
  refine
    { toMatrixIso :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨φ z.1, by
                obtain ⟨w, hw⟩ := (SymMat.mem_activeVerts_iff E₁.mat P z.1).mp z.2
                exact (SymMat.mem_activeVerts_iff E₂.mat Q _).mpr ⟨φ w, by rwa [← hmap]⟩⟩
              invFun := fun z ↦ ⟨φ.symm z.1, by
                obtain ⟨w, hw⟩ := (SymMat.mem_activeVerts_iff E₂.mat Q z.1).mp z.2
                refine (SymMat.mem_activeVerts_iff E₁.mat P _).mpr ⟨φ.symm w, ?_⟩
                rwa [hmap, φ.apply_symm_apply, φ.apply_symm_apply]⟩
              left_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
              right_inv := fun z ↦ Subtype.ext (φ.apply_symm_apply z.1) }
          map_mat := fun z₁ z₂ ↦ e.toMatrixIso.map_mat z₁.1 z₂.1 }
      map_extVec := fun z ↦ e.map_extVec z.1 }

/-- Isomorphism invariance of `ExtSymMat.comulSum`. -/
theorem ExtMatrixIso.comulSum_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {E₁ : ExtSymMat V} {E₂ : ExtSymMat W}
    (e : ExtMatrixIso E₁ E₂) : E₁.comulSum = E₂.comulSum := by
  let φ := e.toMatrixIso.toEquiv
  have hadm : ∀ P : PartialPartition (Finset.univ : Finset V),
      E₁.mat.IsAdm P ↔ E₂.mat.IsAdm (P.mapEquiv φ) := fun P ↦ by
    rw [SymMat.isAdm_iff, SymMat.isAdm_iff, PartialPartition.mapEquiv_parts]
    exact ⟨fun h C hC ↦ by
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        exact (e.submatMap B).toMatrixIso.isConn_iff.mp (h B hB),
      fun h B hB ↦ (e.submatMap B).toMatrixIso.isConn_iff.mpr
        (h _ (Finset.mem_image.mpr ⟨B, hB, rfl⟩))⟩
  let eqAdm : E₁.mat.admFinset ≃ E₂.mat.admFinset :=
    { toFun := fun P ↦ ⟨P.1.mapEquiv φ,
        SymMat.mem_admFinset_iff.mpr ((hadm P.1).mp (SymMat.mem_admFinset_iff.mp P.2))⟩
      invFun := fun Q ↦ ⟨(PartialPartition.equivOfEquiv φ).symm Q.1,
        SymMat.mem_admFinset_iff.mpr ((hadm _).mpr (by
          change E₂.mat.IsAdm ((PartialPartition.equivOfEquiv φ) _)
          rw [(PartialPartition.equivOfEquiv φ).apply_symm_apply]
          exact SymMat.mem_admFinset_iff.mp Q.2))⟩
      left_inv := fun P ↦ Subtype.ext ((PartialPartition.equivOfEquiv φ).left_inv P.1)
      right_inv := fun Q ↦ Subtype.ext ((PartialPartition.equivOfEquiv φ).right_inv Q.1) }
  rw [ExtSymMat.comulSum_def, ExtSymMat.comulSum_def,
    ← Finset.univ_eq_attach, ← Finset.univ_eq_attach]
  refine Fintype.sum_equiv eqAdm _ _ fun P ↦ ?_
  congr 2
  · rw [ExtSymMat.admBlocksClass_def, ExtSymMat.admBlocksClass_def]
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
    exact Fintype.prod_equiv eqP _ _ fun B ↦
      ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨e.submatMap B.1⟩
  · rw [ExtSymMat.contractAdmClass_def, ExtSymMat.contractAdmClass_def]
    exact ExtAdjClass.ofExtSymMat_eq_iff.mpr
      ⟨ExtSymMat.contractAdmIsoOfBlocksIso (e.contractBlocksIso P.1)⟩

/-- Isomorphism invariance of `SymMat.comulSum`. -/
theorem MatrixIso.comulSum_eq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {M : SymMat V} {N : SymMat W} (e : MatrixIso M N) :
    M.comulSum = N.comulSum := by
  have hext : ExtMatrixIso M.toZeroExt N.toZeroExt :=
    { toMatrixIso := e, map_extVec := fun _ ↦ rfl }
  rw [← forgetExt_comulSum M.toZeroExt, ← forgetExt_comulSum N.toZeroExt, hext.comulSum_eq]

/-! ### Multiplicativity of `comulSum` over direct sums `sum` -/

private lemma adm_sum_block_dichotomy {V W : Type*} (M : SymMat V) (N : SymMat W)
    {S : Finset (V ⊕ W)} (hS : ((M.sum N).submat S).IsConn) :
    (∀ z ∈ S, ∃ v : V, z = Sum.inl v) ∨ (∀ z ∈ S, ∃ w : W, z = Sum.inr w) := by
  obtain ⟨⟨z₀, hz₀⟩⟩ := hS.nontrivial.to_nonempty
  have hconn := ((SymMat.isConn_iff _).mp hS).2
  cases z₀ with
  | inl v₀ =>
    refine Or.inl fun z hz ↦ ?_
    obtain ⟨p⟩ := hconn.preconnected ⟨Sum.inl v₀, hz₀⟩ ⟨z, hz⟩
    have hwalk : ∀ {a b : S}, ((M.sum N).submat S).supportGraph.Walk a b →
        (∃ v : V, a.1 = Sum.inl v) → ∃ v : V, b.1 = Sum.inl v := by
      intro a b q; induction q with
      | nil => exact id
      | @cons a c b hadj _ ih =>
        rintro ⟨v, hv⟩; cases hc : c.1 with
        | inl v' => exact ih ⟨v', hc⟩
        | inr w' =>
          rw [SymMat.supportGraph_adj] at hadj
          change 0 < (M.sum N).mat a.1 c.1 at hadj; rw [hv, hc] at hadj; simp at hadj
    exact hwalk p ⟨v₀, rfl⟩
  | inr w₀ =>
    refine Or.inr fun z hz ↦ ?_
    obtain ⟨p⟩ := hconn.preconnected ⟨Sum.inr w₀, hz₀⟩ ⟨z, hz⟩
    have hwalk : ∀ {a b : S}, ((M.sum N).submat S).supportGraph.Walk a b →
        (∃ w : W, a.1 = Sum.inr w) → ∃ w : W, b.1 = Sum.inr w := by
      intro a b q; induction q with
      | nil => exact id
      | @cons a c b hadj _ ih =>
        rintro ⟨w, hw⟩; cases hc : c.1 with
        | inr w' => exact ih ⟨w', hc⟩
        | inl v' =>
          rw [SymMat.supportGraph_adj] at hadj
          change 0 < (M.sum N).mat a.1 c.1 at hadj; rw [hw, hc] at hadj; simp at hadj
    exact hwalk p ⟨w₀, rfl⟩

private def fstSumPart {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (P : PartialPartition (Finset.univ : Finset (V ⊕ W))) :
    PartialPartition (Finset.univ : Finset V) where
  parts := (P.parts.filter fun S ↦ ∃ v : V, Sum.inl v ∈ S).image
    fun S ↦ Finset.univ.filter fun v : V ↦ Sum.inl v ∈ S
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hB := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hS).2
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  pairwiseDisjoint _ hB₁ _ hB₂ hne := by
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hB₂
    have hneS : S₁ ≠ S₂ := fun h ↦ hne (by subst h; rfl)
    exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Finset.disjoint_left.mp
      (P.pairwiseDisjoint (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hneS)
      (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2

private def sndSumPart {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (P : PartialPartition (Finset.univ : Finset (V ⊕ W))) :
    PartialPartition (Finset.univ : Finset W) where
  parts := (P.parts.filter fun S ↦ ∃ w : W, Sum.inr w ∈ S).image
    fun S ↦ Finset.univ.filter fun w : W ↦ Sum.inr w ∈ S
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hC := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hS).2
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  pairwiseDisjoint _ hC₁ _ hC₂ hne := by
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hC₂
    have hneS : S₁ ≠ S₂ := fun h ↦ hne (by subst h; rfl)
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ Finset.disjoint_left.mp
      (P.pairwiseDisjoint (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hneS)
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2

private def inlSubmatExtIso {V W : Type*}
    (E₁ : ExtSymMat V) (E₂ : ExtSymMat W) (B : Finset V) :
    ExtMatrixIso (E₁.submat B) ((E₁.sum E₂).submat (B.map ⟨Sum.inl, Sum.inl_injective⟩)) where
  toMatrixIso :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨Sum.inl x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ match hy : y.1 with
            | Sum.inl v => ⟨v, by
                obtain ⟨_, hv', heq⟩ := Finset.mem_map.mp y.2
                rw [hy] at heq; exact Sum.inl.inj heq ▸ hv'⟩
            | Sum.inr _ => by
                exfalso; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp y.2
                rw [hy] at heq; exact Sum.inl_ne_inr heq
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨y, hy⟩ ↦ by
            cases y with
            | inl _ => rfl
            | inr _ => exfalso; obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy; exact Sum.inl_ne_inr h }
      map_mat := fun _ _ ↦ rfl }
  map_extVec _ := rfl

private def inrSubmatExtIso {V W : Type*}
    (E₁ : ExtSymMat V) (E₂ : ExtSymMat W) (C : Finset W) :
    ExtMatrixIso (E₂.submat C) ((E₁.sum E₂).submat (C.map ⟨Sum.inr, Sum.inr_injective⟩)) where
  toMatrixIso :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨Sum.inr x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ match hy : y.1 with
            | Sum.inr w => ⟨w, by
                obtain ⟨_, hw', heq⟩ := Finset.mem_map.mp y.2
                rw [hy] at heq; exact Sum.inr.inj heq ▸ hw'⟩
            | Sum.inl _ => by
                exfalso; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp y.2
                rw [hy] at heq; exact Sum.inl_ne_inr heq.symm
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨y, hy⟩ ↦ by
            cases y with
            | inr _ => rfl
            | inl _ =>
              exfalso; obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy; exact Sum.inl_ne_inr h.symm }
      map_mat := fun _ _ ↦ rfl }
  map_extVec _ := rfl

/-- Extended analogue of Lemma 2.2: `((E₁ ⊕ E₂) / (P₁ ⊔ P₂)) ≃ (E₁ / P₁) ⊕ (E₂ / P₂)`. -/
noncomputable def ExtSymMat.sumContractBlocksIso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (E₁ : ExtSymMat V) (E₂ : ExtSymMat W)
    (P₁ : PartialPartition (Finset.univ : Finset V))
    (P₂ : PartialPartition (Finset.univ : Finset W)) :
    ExtMatrixIso ((E₁.sum E₂).contractBlocks (P₁.sum P₂))
      ((E₁.contractBlocks P₁).sum (E₂.contractBlocks P₂)) := by
  let inlS : Finset V → Finset (V ⊕ W) := Finset.map ⟨Sum.inl, Sum.inl_injective⟩
  let inrS : Finset W → Finset (V ⊕ W) := Finset.map ⟨Sum.inr, Sum.inr_injective⟩
  have hinl_inj : Function.Injective inlS := fun s t h ↦ by
    ext x; simpa [inlS] using Finset.ext_iff.mp h (Sum.inl x)
  have hinr_inj : Function.Injective inrS := fun s t h ↦ by
    ext y; simpa [inrS] using Finset.ext_iff.mp h (Sum.inr y)
  have hdisj : Disjoint (P₁.parts.image inlS) (P₂.parts.image inrS) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨C, _, hEq⟩ := Finset.mem_image.mp h2
    obtain ⟨v, hv⟩ := P₁.nonempty_of_mem B hB
    have hvC : Sum.inl v ∈ inrS C := hEq.symm ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
    obtain ⟨_, _, hw⟩ := Finset.mem_map.mp hvC
    exact Sum.inl_ne_inr hw.symm
  have hsup_inl : ∀ v : V, Sum.inl v ∈ (P₁.sum P₂).support ↔ v ∈ P₁.support := fun v ↦ by
    rw [PartialPartition.mem_support_iff, PartialPartition.mem_support_iff]
    simp only [PartialPartition.sum_parts, Finset.mem_union, Finset.mem_image]
    exact ⟨fun ⟨_, h, hv⟩ ↦ h.elim
        (fun ⟨B, hB, he⟩ ↦ by
          obtain ⟨u, hu, hEq⟩ := Finset.mem_map.mp (he ▸ hv); exact ⟨B, hB, Sum.inl.inj hEq ▸ hu⟩)
        (fun ⟨_, _, he⟩ ↦ by
          obtain ⟨_, _, hw⟩ := Finset.mem_map.mp (he ▸ hv); exact (Sum.inl_ne_inr hw.symm).elim),
      fun ⟨B, hB, hv⟩ ↦ ⟨inlS B, Or.inl ⟨B, hB, rfl⟩, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩⟩
  have hsup_inr : ∀ w : W, Sum.inr w ∈ (P₁.sum P₂).support ↔ w ∈ P₂.support := fun w ↦ by
    rw [PartialPartition.mem_support_iff, PartialPartition.mem_support_iff]
    simp only [PartialPartition.sum_parts, Finset.mem_union, Finset.mem_image]
    exact ⟨fun ⟨_, h, hw⟩ ↦ h.elim
        (fun ⟨_, _, he⟩ ↦ by
          obtain ⟨_, _, hv⟩ := Finset.mem_map.mp (he ▸ hw); exact (Sum.inl_ne_inr hv).elim)
        (fun ⟨C, hC, he⟩ ↦ by
          obtain ⟨u, hu, hEq⟩ := Finset.mem_map.mp (he ▸ hw); exact ⟨C, hC, Sum.inr.inj hEq ▸ hu⟩),
      fun ⟨C, hC, hw⟩ ↦ ⟨inrS C, Or.inr ⟨C, hC, rfl⟩, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩⟩
  let invF : BlockQuotVert P₁ ⊕ BlockQuotVert P₂ → BlockQuotVert (P₁.sum P₂)
    | Sum.inl (Sum.inl B) => Sum.inl ⟨inlS B.1,
        (PartialPartition.sum_parts P₁ P₂).symm ▸
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩)⟩
    | Sum.inl (Sum.inr x) => Sum.inr ⟨Sum.inl x.1, fun h ↦ x.2 ((hsup_inl x.1).mp h)⟩
    | Sum.inr (Sum.inl C) => Sum.inl ⟨inrS C.1,
        (PartialPartition.sum_parts P₁ P₂).symm ▸
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C.1, C.2, rfl⟩)⟩
    | Sum.inr (Sum.inr y) => Sum.inr ⟨Sum.inr y.1, fun h ↦ y.2 ((hsup_inr y.1).mp h)⟩
  let toF : BlockQuotVert (P₁.sum P₂) → BlockQuotVert P₁ ⊕ BlockQuotVert P₂
    | Sum.inl S =>
      if hL : S.1 ∈ P₁.parts.image inlS then
        Sum.inl (Sum.inl ⟨(Finset.mem_image.mp hL).choose, (Finset.mem_image.mp hL).choose_spec.1⟩)
      else
        have hR : S.1 ∈ P₂.parts.image inrS :=
          (Finset.mem_union.mp ((PartialPartition.sum_parts P₁ P₂) ▸ S.2)).resolve_left hL
        Sum.inr (Sum.inl ⟨(Finset.mem_image.mp hR).choose, (Finset.mem_image.mp hR).choose_spec.1⟩)
    | Sum.inr x =>
      match hx : x.1 with
      | Sum.inl v => Sum.inl (Sum.inr ⟨v, fun h ↦ x.2 (hx ▸ (hsup_inl v).mpr h)⟩)
      | Sum.inr w => Sum.inr (Sum.inr ⟨w, fun h ↦ x.2 (hx ▸ (hsup_inr w).mpr h)⟩)
  let eqV : BlockQuotVert (P₁.sum P₂) ≃ BlockQuotVert P₁ ⊕ BlockQuotVert P₂ :=
    { toFun := toF
      invFun := invF
      left_inv := fun z ↦ by
        cases z with
        | inl S =>
          dsimp only [toF]
          by_cases hL : S.1 ∈ P₁.parts.image inlS
          · simp only [hL, ↓reduceDIte, invF]
            exact congrArg Sum.inl (Subtype.ext (Finset.mem_image.mp hL).choose_spec.2)
          · have hR : S.1 ∈ P₂.parts.image inrS := by
              have hU : S.1 ∈ P₁.parts.image inlS ∪ P₂.parts.image inrS := by
                simpa only [PartialPartition.sum_parts] using S.2
              exact (Finset.mem_union.mp hU).resolve_left hL
            simp only [hL, ↓reduceDIte, invF]
            exact congrArg Sum.inl (Subtype.ext (Finset.mem_image.mp hR).choose_spec.2)
        | inr x => rcases x with ⟨v | w, _⟩ <;> rfl
      right_inv := fun z ↦ by
        rcases z with (B | x) | (C | y)
        · have hL : inlS B.1 ∈ P₁.parts.image inlS := Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩
          simp only [invF, toF, hL, ↓reduceDIte]
          exact congrArg (Sum.inl ∘ Sum.inl)
            (Subtype.ext (hinl_inj (Finset.mem_image.mp hL).choose_spec.2))
        · rfl
        · have hR : inrS C.1 ∈ P₂.parts.image inrS := Finset.mem_image.mpr ⟨C.1, C.2, rfl⟩
          have hL : inrS C.1 ∉ P₁.parts.image inlS := Finset.disjoint_right.mp hdisj hR
          simp only [invF, toF, hL, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inl)
            (Subtype.ext (hinr_inj (Finset.mem_image.mp hR).choose_spec.2))
        · rfl }
  have hfiberL : ∀ a : BlockQuotVert P₁, blockFiber (P₁.sum P₂) (invF (Sum.inl a)) =
      (blockFiber P₁ a).map ⟨Sum.inl, Sum.inl_injective⟩ := fun a ↦ by
    cases a <;> ext z <;> simp [invF, inlS, eq_comm]
  have hfiberR : ∀ b : BlockQuotVert P₂, blockFiber (P₁.sum P₂) (invF (Sum.inr b)) =
      (blockFiber P₂ b).map ⟨Sum.inr, Sum.inr_injective⟩ := fun b ↦ by
    cases b <;> ext z <;> simp [invF, inrS, eq_comm]
  refine ({ toMatrixIso := { toEquiv := eqV.symm, map_mat := fun z₁ z₂ ↦ ?_ }
            map_extVec := fun z ↦ ?_ } :
    ExtMatrixIso ((E₁.contractBlocks P₁).sum (E₂.contractBlocks P₂))
      ((E₁.sum E₂).contractBlocks (P₁.sum P₂))).symm
  · rcases z₁ with a₁ | b₁ <;> rcases z₂ with a₂ | b₂
    · simp only [ExtSymMat.sum_mat, SymMat.sum_mat_inl_inl, ExtSymMat.contractBlocks_mat]
      by_cases h : a₁ = a₂
      · subst h; simp
      · have h' : eqV.symm (Sum.inl a₁) ≠ eqV.symm (Sum.inl a₂) := fun e ↦
          h (Sum.inl.inj (eqV.symm.injective e))
        rw [SymMat.contractBlocks_mat_ne E₁.mat P₁ h,
          SymMat.contractBlocks_mat_ne (E₁.mat.sum E₂.mat) (P₁.sum P₂) h']
        change _ = ∑ u ∈ blockFiber (P₁.sum P₂) (invF (Sum.inl a₁)),
          ∑ v ∈ blockFiber (P₁.sum P₂) (invF (Sum.inl a₂)), (E₁.mat.sum E₂.mat).mat u v
        rw [hfiberL, hfiberL, Finset.sum_map]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_map]; rfl
    · simp only [ExtSymMat.sum_mat, SymMat.sum_mat_inl_inr, ExtSymMat.contractBlocks_mat]
      have h' : eqV.symm (Sum.inl a₁) ≠ eqV.symm (Sum.inr b₂) := fun e ↦
        Sum.inl_ne_inr (eqV.symm.injective e)
      rw [SymMat.contractBlocks_mat_ne (E₁.mat.sum E₂.mat) (P₁.sum P₂) h']
      change 0 = ∑ u ∈ blockFiber (P₁.sum P₂) (invF (Sum.inl a₁)),
        ∑ v ∈ blockFiber (P₁.sum P₂) (invF (Sum.inr b₂)), (E₁.mat.sum E₂.mat).mat u v
      rw [hfiberL, hfiberR, Finset.sum_map]
      symm
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [Finset.sum_map]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
    · simp only [ExtSymMat.sum_mat, SymMat.sum_mat_inr_inl, ExtSymMat.contractBlocks_mat]
      have h' : eqV.symm (Sum.inr b₁) ≠ eqV.symm (Sum.inl a₂) := fun e ↦
        Sum.inr_ne_inl (eqV.symm.injective e)
      rw [SymMat.contractBlocks_mat_ne (E₁.mat.sum E₂.mat) (P₁.sum P₂) h']
      change 0 = ∑ u ∈ blockFiber (P₁.sum P₂) (invF (Sum.inr b₁)),
        ∑ v ∈ blockFiber (P₁.sum P₂) (invF (Sum.inl a₂)), (E₁.mat.sum E₂.mat).mat u v
      rw [hfiberR, hfiberL, Finset.sum_map]
      symm
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [Finset.sum_map]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
    · simp only [ExtSymMat.sum_mat, SymMat.sum_mat_inr_inr, ExtSymMat.contractBlocks_mat]
      by_cases h : b₁ = b₂
      · subst h; simp
      · have h' : eqV.symm (Sum.inr b₁) ≠ eqV.symm (Sum.inr b₂) := fun e ↦
          h (Sum.inr.inj (eqV.symm.injective e))
        rw [SymMat.contractBlocks_mat_ne E₂.mat P₂ h,
          SymMat.contractBlocks_mat_ne (E₁.mat.sum E₂.mat) (P₁.sum P₂) h']
        change _ = ∑ u ∈ blockFiber (P₁.sum P₂) (invF (Sum.inr b₁)),
          ∑ v ∈ blockFiber (P₁.sum P₂) (invF (Sum.inr b₂)), (E₁.mat.sum E₂.mat).mat u v
        rw [hfiberR, hfiberR, Finset.sum_map]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_map]; rfl
  · rcases z with a | b
    · change (E₁.contractBlocks P₁).extVec a =
        ((E₁.sum E₂).contractBlocks (P₁.sum P₂)).extVec (invF (Sum.inl a))
      rw [ExtSymMat.contractBlocks_extVec, ExtSymMat.contractBlocks_extVec, hfiberL, Finset.sum_map]
      rfl
    · change (E₂.contractBlocks P₂).extVec b =
        ((E₁.sum E₂).contractBlocks (P₁.sum P₂)).extVec (invF (Sum.inr b))
      rw [ExtSymMat.contractBlocks_extVec, ExtSymMat.contractBlocks_extVec, hfiberR, Finset.sum_map]
      rfl

/-- Extended analogue of Corollary 2.5: `{(E₁ ⊕ E₂) // (P₁ ⊔ P₂)} = {E₁ // P₁} * {E₂ // P₂}`. -/
theorem ExtSymMat.sum_contractAdmClass {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (E₁ : ExtSymMat V) (E₂ : ExtSymMat W)
    (P₁ : PartialPartition (Finset.univ : Finset V))
    (P₂ : PartialPartition (Finset.univ : Finset W)) :
    (E₁.sum E₂).contractAdmClass (P₁.sum P₂) =
      E₁.contractAdmClass P₁ * E₂.contractAdmClass P₂ := by
  let e := E₁.sumContractBlocksIso E₂ P₁ P₂
  let φ := e.toMatrixIso.toEquiv
  have hmap : ∀ z w, ((E₁.sum E₂).mat.contractBlocks (P₁.sum P₂)).mat z w =
      ((E₁.mat.contractBlocks P₁).sum (E₂.mat.contractBlocks P₂)).mat (φ z) (φ w) := fun z w ↦ by
    simpa only [ExtSymMat.contractBlocks_mat, ExtSymMat.sum_mat] using e.toMatrixIso.map_mat z w
  have hmemL : ∀ a, φ.symm (Sum.inl a) ∈ (E₁.sum E₂).mat.activeVerts (P₁.sum P₂) ↔
      a ∈ E₁.mat.activeVerts P₁ := fun a ↦ by
    rw [SymMat.mem_activeVerts_iff, SymMat.mem_activeVerts_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ by
        rw [hmap, φ.apply_symm_apply] at hw
        cases hw' : φ w with
        | inl a' => rw [hw'] at hw; exact ⟨a', hw⟩
        | inr b' => rw [hw'] at hw; simp at hw,
      fun ⟨a', ha'⟩ ↦ ⟨φ.symm (Sum.inl a'), by
        rw [hmap, φ.apply_symm_apply, φ.apply_symm_apply]; exact ha'⟩⟩
  have hmemR : ∀ b, φ.symm (Sum.inr b) ∈ (E₁.sum E₂).mat.activeVerts (P₁.sum P₂) ↔
      b ∈ E₂.mat.activeVerts P₂ := fun b ↦ by
    rw [SymMat.mem_activeVerts_iff, SymMat.mem_activeVerts_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ by
        rw [hmap, φ.apply_symm_apply] at hw
        cases hw' : φ w with
        | inl a' => rw [hw'] at hw; simp at hw
        | inr b' => rw [hw'] at hw; exact ⟨b', hw⟩,
      fun ⟨b', hb'⟩ ↦ ⟨φ.symm (Sum.inr b'), by
        rw [hmap, φ.apply_symm_apply, φ.apply_symm_apply]; exact hb'⟩⟩
  let invF : E₁.mat.activeVerts P₁ ⊕ E₂.mat.activeVerts P₂ →
      (E₁.sum E₂).mat.activeVerts (P₁.sum P₂)
    | Sum.inl a => ⟨φ.symm (Sum.inl a.1), (hmemL a.1).mpr a.2⟩
    | Sum.inr b => ⟨φ.symm (Sum.inr b.1), (hmemR b.1).mpr b.2⟩
  let splitSum : ∀ x : BlockQuotVert P₁ ⊕ BlockQuotVert P₂,
      φ.symm x ∈ (E₁.sum E₂).mat.activeVerts (P₁.sum P₂) →
      E₁.mat.activeVerts P₁ ⊕ E₂.mat.activeVerts P₂
    | Sum.inl a, hx => Sum.inl ⟨a, (hmemL a).mp hx⟩
    | Sum.inr b, hx => Sum.inr ⟨b, (hmemR b).mp hx⟩
  let toF : (E₁.sum E₂).mat.activeVerts (P₁.sum P₂) →
      E₁.mat.activeVerts P₁ ⊕ E₂.mat.activeVerts P₂ := fun z ↦
    splitSum (φ z.1) (by rw [φ.symm_apply_apply]; exact z.2)
  have hleft : Function.LeftInverse invF toF := fun z ↦ by
    have hinv_split : ∀ (x : BlockQuotVert P₁ ⊕ BlockQuotVert P₂)
        (hx : φ.symm x ∈ (E₁.sum E₂).mat.activeVerts (P₁.sum P₂)),
        (invF (splitSum x hx)).1 = φ.symm x := fun x _ ↦ by cases x <;> rfl
    exact Subtype.ext ((hinv_split (φ z.1) _).trans (φ.symm_apply_apply z.1))
  have hright : Function.RightInverse invF toF := fun u ↦ by
    have hcongr : ∀ {x₁ x₂ : BlockQuotVert P₁ ⊕ BlockQuotVert P₂} (h : x₁ = x₂)
        (h₁ : φ.symm x₁ ∈ (E₁.sum E₂).mat.activeVerts (P₁.sum P₂))
        (h₂ : φ.symm x₂ ∈ (E₁.sum E₂).mat.activeVerts (P₁.sum P₂)),
        splitSum x₁ h₁ = splitSum x₂ h₂ := fun h _ _ ↦ by subst h; rfl
    cases u with
    | inl a => exact hcongr (φ.apply_symm_apply (Sum.inl a.1)) _ ((hmemL a.1).mpr a.2)
    | inr b => exact hcongr (φ.apply_symm_apply (Sum.inr b.1)) _ ((hmemR b.1).mpr b.2)
  let eSum : (E₁.sum E₂).mat.activeVerts (P₁.sum P₂) ≃
      E₁.mat.activeVerts P₁ ⊕ E₂.mat.activeVerts P₂ := ⟨toF, invF, hleft, hright⟩
  rw [ExtSymMat.contractAdmClass_def, ExtSymMat.contractAdmClass_def,
    ExtSymMat.contractAdmClass_def, ← ExtAdjClass.ofExtSymMat_sum, ExtAdjClass.ofExtSymMat_eq_iff]
  refine ⟨({ toMatrixIso := { toEquiv := eSum.symm, map_mat := fun u₁ u₂ ↦ ?_ }
             map_extVec := fun u ↦ ?_ } :
    ExtMatrixIso (((E₁.contractBlocks P₁).submat (E₁.mat.activeVerts P₁)).sum
        ((E₂.contractBlocks P₂).submat (E₂.mat.activeVerts P₂)))
      (((E₁.sum E₂).contractBlocks (P₁.sum P₂)).submat
        ((E₁.sum E₂).mat.activeVerts (P₁.sum P₂)))).symm⟩
  · change (((E₁.contractBlocks P₁).submat _).sum ((E₂.contractBlocks P₂).submat _)).mat.mat
        u₁ u₂ = ((E₁.sum E₂).contractBlocks (P₁.sum P₂)).mat.mat (invF u₁).1 (invF u₂).1
    rw [e.toMatrixIso.map_mat]
    cases u₁ with
    | inl a₁ => cases u₂ with
      | inl a₂ =>
        change (E₁.contractBlocks P₁).mat.mat a₁.1 a₂.1 =
          ((E₁.contractBlocks P₁).sum (E₂.contractBlocks P₂)).mat.mat
            (φ (φ.symm (Sum.inl a₁.1))) (φ (φ.symm (Sum.inl a₂.1)))
        simp [φ]
      | inr b₂ =>
        change 0 = ((E₁.contractBlocks P₁).sum (E₂.contractBlocks P₂)).mat.mat
          (φ (φ.symm (Sum.inl a₁.1))) (φ (φ.symm (Sum.inr b₂.1)))
        simp [φ]
    | inr b₁ => cases u₂ with
      | inl a₂ =>
        change 0 = ((E₁.contractBlocks P₁).sum (E₂.contractBlocks P₂)).mat.mat
          (φ (φ.symm (Sum.inr b₁.1))) (φ (φ.symm (Sum.inl a₂.1)))
        simp [φ]
      | inr b₂ =>
        change (E₂.contractBlocks P₂).mat.mat b₁.1 b₂.1 =
          ((E₁.contractBlocks P₁).sum (E₂.contractBlocks P₂)).mat.mat
            (φ (φ.symm (Sum.inr b₁.1))) (φ (φ.symm (Sum.inr b₂.1)))
        simp [φ]
  · change (((E₁.contractBlocks P₁).submat _).sum ((E₂.contractBlocks P₂).submat _)).extVec u =
        ((E₁.sum E₂).contractBlocks (P₁.sum P₂)).extVec (invF u).1
    rw [e.map_extVec]
    cases u with
    | inl a =>
      change (E₁.contractBlocks P₁).extVec a.1 =
        ((E₁.contractBlocks P₁).sum (E₂.contractBlocks P₂)).extVec (φ (φ.symm (Sum.inl a.1)))
      simp [φ]
    | inr b =>
      change (E₂.contractBlocks P₂).extVec b.1 =
        ((E₁.contractBlocks P₁).sum (E₂.contractBlocks P₂)).extVec (φ (φ.symm (Sum.inr b.1)))
      simp [φ]

/-- Multiplicativity of `ExtSymMat.comulSum` over extended direct sums `E₁.sum E₂`. -/
theorem ExtSymMat.comulSum_sum {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (E₁ : ExtSymMat V) (E₂ : ExtSymMat W) :
    (E₁.sum E₂).comulSum = E₁.comulSum * E₂.comulSum := by
  let inlS : Finset V → Finset (V ⊕ W) := Finset.map ⟨Sum.inl, Sum.inl_injective⟩
  let inrS : Finset W → Finset (V ⊕ W) := Finset.map ⟨Sum.inr, Sum.inr_injective⟩
  have hinl_inj : Function.Injective inlS := fun s t h ↦ by
    ext x; simpa [inlS] using Finset.ext_iff.mp h (Sum.inl x)
  have hinr_inj : Function.Injective inrS := fun s t h ↦ by
    ext y; simpa [inrS] using Finset.ext_iff.mp h (Sum.inr y)
  have hfst_sum : ∀ (P₁ : PartialPartition (Finset.univ : Finset V))
      (P₂ : PartialPartition (Finset.univ : Finset W)),
      fstSumPart (P₁.sum P₂) = P₁ := fun P₁ P₂ ↦ by
    ext B
    simp only [fstSumPart, PartialPartition.sum_parts, Finset.mem_image, Finset.mem_filter,
      Finset.mem_union]
    exact ⟨fun ⟨_, ⟨hU, ⟨v, hv⟩⟩, hB⟩ ↦ hU.elim
        (fun ⟨B', hB', hS⟩ ↦ by
          have hEq : (Finset.univ.filter fun u : V ↦ Sum.inl u ∈ inlS B') = B' := by
            ext u; simp [inlS]
          rwa [← hB, ← hS, hEq])
        (fun ⟨C', _, hS⟩ ↦ by
          obtain ⟨_, _, hw⟩ := Finset.mem_map.mp (hS ▸ hv); exact (Sum.inl_ne_inr hw.symm).elim),
      fun hB ↦ by
        obtain ⟨v, hv⟩ := P₁.nonempty_of_mem B hB
        exact ⟨inlS B, ⟨Or.inl ⟨B, hB, rfl⟩, ⟨v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩⟩,
          by ext u; simp [inlS]⟩⟩
  have hsnd_sum : ∀ (P₁ : PartialPartition (Finset.univ : Finset V))
      (P₂ : PartialPartition (Finset.univ : Finset W)),
      sndSumPart (P₁.sum P₂) = P₂ := fun P₁ P₂ ↦ by
    ext C
    simp only [sndSumPart, PartialPartition.sum_parts, Finset.mem_image, Finset.mem_filter,
      Finset.mem_union]
    exact ⟨fun ⟨_, ⟨hU, ⟨w, hw⟩⟩, hC⟩ ↦ hU.elim
        (fun ⟨B', _, hS⟩ ↦ by
          obtain ⟨_, _, hv⟩ := Finset.mem_map.mp (hS ▸ hw); exact (Sum.inl_ne_inr hv).elim)
        (fun ⟨C', hC', hS⟩ ↦ by
          have hEq : (Finset.univ.filter fun u : W ↦ Sum.inr u ∈ inrS C') = C' := by
            ext u; simp [inrS]
          rwa [← hC, ← hS, hEq]),
      fun hC ↦ by
        obtain ⟨w, hw⟩ := P₂.nonempty_of_mem C hC
        exact ⟨inrS C, ⟨Or.inr ⟨C, hC, rfl⟩, ⟨w, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩⟩,
          by ext u; simp [inrS]⟩⟩
  have hsum_adm : ∀ (P₁ : E₁.mat.admFinset) (P₂ : E₂.mat.admFinset),
      (E₁.sum E₂).mat.IsAdm (P₁.1.sum P₂.1) := fun P₁ P₂ ↦ by
    rw [SymMat.isAdm_iff, PartialPartition.sum_parts]
    intro S hS; rcases Finset.mem_union.mp hS with h1 | h2
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h1
      exact (inlSubmatExtIso E₁ E₂ B).toMatrixIso.isConn_iff.mp
        ((SymMat.isAdm_iff E₁.mat P₁.1).mp (SymMat.mem_admFinset_iff.mp P₁.2) B hB)
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h2
      exact (inrSubmatExtIso E₁ E₂ C).toMatrixIso.isConn_iff.mp
        ((SymMat.isAdm_iff E₂.mat P₂.1).mp (SymMat.mem_admFinset_iff.mp P₂.2) C hC)
  have hsplit_adm : ∀ P : (E₁.sum E₂).mat.admFinset,
      E₁.mat.IsAdm (fstSumPart P.1) ∧ E₂.mat.IsAdm (sndSumPart P.1) ∧
        (fstSumPart P.1).sum (sndSumPart P.1) = P.1 := fun P ↦ by
    have hP := (SymMat.isAdm_iff _ _).mp (SymMat.mem_admFinset_iff.mp P.2)
    have hL : ∀ S ∈ P.1.parts, (∃ v : V, Sum.inl v ∈ S) →
        Finset.map ⟨Sum.inl, Sum.inl_injective⟩
          (Finset.univ.filter fun v : V ↦ Sum.inl v ∈ S) = S := fun S hS ⟨v₀, hv₀⟩ ↦ by
      rcases adm_sum_block_dichotomy E₁.mat E₂.mat (hP S hS) with hallL | hallR
      · ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, hv, hz⟩ ↦ hz ▸ hv, fun hz ↦ by
          obtain ⟨v, rfl⟩ := hallL z hz; exact ⟨v, hz, rfl⟩⟩
      · obtain ⟨w, hw⟩ := hallR (Sum.inl v₀) hv₀; exact (Sum.inl_ne_inr hw).elim
    have hR : ∀ S ∈ P.1.parts, (∃ w : W, Sum.inr w ∈ S) →
        Finset.map ⟨Sum.inr, Sum.inr_injective⟩
          (Finset.univ.filter fun w : W ↦ Sum.inr w ∈ S) = S := fun S hS ⟨w₀, hw₀⟩ ↦ by
      rcases adm_sum_block_dichotomy E₁.mat E₂.mat (hP S hS) with hallL | hallR
      · obtain ⟨v, hv⟩ := hallL (Sum.inr w₀) hw₀; exact (Sum.inl_ne_inr hv.symm).elim
      · ext z; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨w, hw, hz⟩ ↦ hz ▸ hw, fun hz ↦ by
          obtain ⟨w, rfl⟩ := hallR z hz; exact ⟨w, hz, rfl⟩⟩
    refine ⟨(SymMat.isAdm_iff _ _).mpr fun B hB ↦ ?_,
      (SymMat.isAdm_iff _ _).mpr fun C hC ↦ ?_, ?_⟩
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hSP, hv⟩ := Finset.mem_filter.mp hS
      have hconnS := hP S hSP; rw [← hL S hSP hv] at hconnS
      exact (inlSubmatExtIso E₁ E₂ _).toMatrixIso.isConn_iff.mpr hconnS
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨hSP, hw⟩ := Finset.mem_filter.mp hS
      have hconnS := hP S hSP; rw [← hR S hSP hw] at hconnS
      exact (inrSubmatExtIso E₁ E₂ _).toMatrixIso.isConn_iff.mpr hconnS
    · ext S
      simp only [PartialPartition.sum_parts, fstSumPart, sndSumPart, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim
          (fun ⟨_, ⟨S', ⟨hS', hv⟩, rfl⟩, hEq⟩ ↦ hEq ▸ (hL S' hS' hv).symm ▸ hS')
          (fun ⟨_, ⟨S', ⟨hS', hw⟩, rfl⟩, hEq⟩ ↦ hEq ▸ (hR S' hS' hw).symm ▸ hS'),
        fun hSP ↦ by
          obtain ⟨z, hz⟩ := P.1.nonempty_of_mem S hSP
          cases z with
          | inl v => exact Or.inl ⟨_, ⟨S, ⟨hSP, ⟨v, hz⟩⟩, rfl⟩, hL S hSP ⟨v, hz⟩⟩
          | inr w => exact Or.inr ⟨_, ⟨S, ⟨hSP, ⟨w, hz⟩⟩, rfl⟩, hR S hSP ⟨w, hz⟩⟩⟩
  let eqProd : E₁.mat.admFinset × E₂.mat.admFinset ≃ (E₁.sum E₂).mat.admFinset :=
    { toFun := fun pq ↦ ⟨pq.1.1.sum pq.2.1, SymMat.mem_admFinset_iff.mpr (hsum_adm pq.1 pq.2)⟩
      invFun := fun P ↦
        ⟨⟨fstSumPart P.1, SymMat.mem_admFinset_iff.mpr (hsplit_adm P).1⟩,
          ⟨sndSumPart P.1, SymMat.mem_admFinset_iff.mpr (hsplit_adm P).2.1⟩⟩
      left_inv := fun ⟨P₁, P₂⟩ ↦ Prod.ext (Subtype.ext (hfst_sum P₁.1 P₂.1))
        (Subtype.ext (hsnd_sum P₁.1 P₂.1))
      right_inv := fun P ↦ Subtype.ext (hsplit_adm P).2.2 }
  have hblocks : ∀ (P₁ : E₁.mat.admFinset) (P₂ : E₂.mat.admFinset)
      (h12 : (E₁.sum E₂).mat.IsAdm (P₁.1.sum P₂.1)),
      (E₁.sum E₂).admBlocksClass (P₁.1.sum P₂.1) h12 =
        E₁.admBlocksClass P₁.1 (SymMat.mem_admFinset_iff.mp P₁.2) *
          E₂.admBlocksClass P₂.1 (SymMat.mem_admFinset_iff.mp P₂.2) := fun P₁ P₂ _ ↦ by
    have hdisj : Disjoint (P₁.1.parts.image inlS) (P₂.1.parts.image inrS) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨C, _, hEq⟩ := Finset.mem_image.mp h2
      obtain ⟨v, hv⟩ := P₁.1.nonempty_of_mem B hB
      have hvC : Sum.inl v ∈ inrS C := hEq.symm ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
      obtain ⟨_, _, hw⟩ := Finset.mem_map.mp hvC
      exact Sum.inl_ne_inr hw.symm
    let eqSumParts : P₁.1.parts ⊕ P₂.1.parts ≃ (P₁.1.sum P₂.1).parts :=
      { toFun := Sum.elim
          (fun B ↦ ⟨inlS B.1, (PartialPartition.sum_parts P₁.1 P₂.1).symm ▸
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩)⟩)
          (fun C ↦ ⟨inrS C.1, (PartialPartition.sum_parts P₁.1 P₂.1).symm ▸
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C.1, C.2, rfl⟩)⟩)
        invFun := fun S ↦
          if hL : S.1 ∈ P₁.1.parts.image inlS then
            Sum.inl ⟨(Finset.mem_image.mp hL).choose, (Finset.mem_image.mp hL).choose_spec.1⟩
          else
            have hR : S.1 ∈ P₂.1.parts.image inrS :=
              (Finset.mem_union.mp ((PartialPartition.sum_parts P₁.1 P₂.1) ▸ S.2)).resolve_left hL
            Sum.inr ⟨(Finset.mem_image.mp hR).choose, (Finset.mem_image.mp hR).choose_spec.1⟩
        left_inv := fun z ↦ by
          cases z with
          | inl B =>
            have hL : inlS B.1 ∈ P₁.1.parts.image inlS := Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩
            simp only [Sum.elim_inl, hL, ↓reduceDIte, Sum.inl.injEq]
            exact Subtype.ext (hinl_inj (Finset.mem_image.mp hL).choose_spec.2)
          | inr C =>
            have hR : inrS C.1 ∈ P₂.1.parts.image inrS := Finset.mem_image.mpr ⟨C.1, C.2, rfl⟩
            have hnotL : inrS C.1 ∉ P₁.1.parts.image inlS := Finset.disjoint_right.mp hdisj hR
            simp only [Sum.elim_inr, hnotL, ↓reduceDIte, Sum.inr.injEq]
            exact Subtype.ext (hinr_inj (Finset.mem_image.mp hR).choose_spec.2)
        right_inv := fun S ↦ by
          by_cases hL : S.1 ∈ P₁.1.parts.image inlS
          · simp only [hL, ↓reduceDIte, Sum.elim_inl]
            exact Subtype.ext (Finset.mem_image.mp hL).choose_spec.2
          · have hR : S.1 ∈ P₂.1.parts.image inrS := by
              have hU : S.1 ∈ P₁.1.parts.image inlS ∪ P₂.1.parts.image inrS := by
                simpa only [PartialPartition.sum_parts] using S.2
              exact (Finset.mem_union.mp hU).resolve_left hL
            simp only [hL, ↓reduceDIte, Sum.elim_inr]
            exact Subtype.ext (Finset.mem_image.mp hR).choose_spec.2 }
    rw [ExtSymMat.admBlocksClass_def, ExtSymMat.admBlocksClass_def, ExtSymMat.admBlocksClass_def,
      ← Fintype.prod_equiv eqSumParts _ _ (fun _ ↦ rfl), Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun B _ ↦
        (ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨inlSubmatExtIso E₁ E₂ B.1⟩).symm
    · exact Finset.prod_congr rfl fun C _ ↦
        (ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨inrSubmatExtIso E₁ E₂ C.1⟩).symm
  rw [ExtSymMat.comulSum_def, ExtSymMat.comulSum_def, ExtSymMat.comulSum_def,
    ← Finset.univ_eq_attach, ← Finset.univ_eq_attach, ← Finset.univ_eq_attach,
    ← Fintype.sum_equiv eqProd _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun P₁ _ ↦ Finset.sum_congr rfl fun P₂ _ ↦ ?_
  change HAdjExt.single ((E₁.sum E₂).admBlocksClass (P₁.1.sum P₂.1) _) 1 ⊗ₜ[ℂ]
      HAdjExt.single ((E₁.sum E₂).contractAdmClass (P₁.1.sum P₂.1)) 1 = _
  rw [hblocks P₁ P₂ _, E₁.sum_contractAdmClass E₂ P₁.1 P₂.1,
    Algebra.TensorProduct.tmul_mul_tmul, HAdjExt.single_mul_single,
    HAdjExt.single_mul_single, mul_one]

/-- Multiplicativity of `SymMat.comulSum` over direct sums `M.sum N` (`main.tex` Def. 2.4(3)). -/
theorem SymMat.comulSum_sum {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (M : SymMat V) (N : SymMat W) :
    (M.sum N).comulSum = M.comulSum * N.comulSum := by
  have hsum : (M.sum N).toZeroExt = M.toZeroExt.sum N.toZeroExt := by ext z <;> cases z <;> rfl
  rw [← forgetExt_comulSum (M.sum N).toZeroExt, hsum, ExtSymMat.comulSum_sum, map_mul,
    forgetExt_comulSum, forgetExt_comulSum]

private lemma extComulSum_empty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (E : ExtSymMat V) : E.comulSum = 1 := by
  have hEq : E.mat.admFinset = {PartialPartition.empty Finset.univ} := by
    ext P; simp only [SymMat.mem_admFinset_iff, Finset.mem_singleton]
    have hP : P = PartialPartition.empty Finset.univ := by
      ext B; simp only [PartialPartition.empty_parts, Finset.notMem_empty, iff_false]
      intro hB; obtain ⟨v, _⟩ := P.nonempty_of_mem B hB; exact isEmptyElim v
    subst hP
    exact ⟨fun _ ↦ rfl, fun _ ↦ (SymMat.isAdm_iff _ _).mpr fun B h ↦ by
      rw [PartialPartition.empty_parts] at h
      exact (Finset.notMem_empty B h).elim⟩
  rw [ExtSymMat.comulSum_def]
  have hcard : E.mat.admFinset.attach =
      {⟨PartialPartition.empty Finset.univ, hEq ▸ Finset.mem_singleton_self _⟩} := by
    ext P; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.ext_iff, true_iff]
    exact Finset.mem_singleton.mp (hEq ▸ P.2)
  rw [hcard, Finset.sum_singleton]
  have h1 : E.admBlocksClass (PartialPartition.empty Finset.univ)
      (SymMat.mem_admFinset_iff.mp
        (hEq ▸ Finset.mem_singleton_self (PartialPartition.empty Finset.univ))) = 1 := by
    rw [ExtSymMat.admBlocksClass_def]
    have : IsEmpty (PartialPartition.empty (Finset.univ : Finset V)).parts :=
      ⟨fun ⟨B, hB⟩ ↦ by rw [PartialPartition.empty_parts] at hB; exact Finset.notMem_empty B hB⟩
    simp
  have h2 : E.contractAdmClass (PartialPartition.empty Finset.univ) = 1 := by
    rw [ExtSymMat.contractAdmClass_def]
    have : IsEmpty (BlockQuotVert (PartialPartition.empty (Finset.univ : Finset V))) :=
      ⟨fun z ↦ match z with
        | Sum.inl ⟨B, hB⟩ => by
          rw [PartialPartition.empty_parts] at hB
          exact Finset.notMem_empty B hB
        | Sum.inr x => isEmptyElim x.1⟩
    have : IsEmpty (E.mat.activeVerts (PartialPartition.empty Finset.univ)) :=
      ⟨fun z ↦ isEmptyElim z.1⟩
    exact ExtAdjClass.ofExtSymMat_empty _ _
  rw [h1, h2, HAdjExt.single_one_one]; rfl

/-! ### Coproduct and counit homomorphisms on `HAdj` and `HAdjExt` -/

private noncomputable def comulAdjExtFn (x : ExtAdjClass) : HAdjExt ⊗[ℂ] HAdjExt :=
  let h := ExtAdjClass.exists_rep x
  h.choose_spec.choose.comulSum

private lemma comulAdjExtFn_ofExtSymMat {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (hE : E.mat.NoIsolated) :
    comulAdjExtFn (ExtAdjClass.ofExtSymMat E hE) = E.comulSum := by
  let h := ExtAdjClass.exists_rep (ExtAdjClass.ofExtSymMat E hE)
  obtain ⟨e⟩ := ExtAdjClass.ofExtSymMat_eq_iff.mp h.choose_spec.choose_spec.choose_spec.symm
  exact e.comulSum_eq

/-- Monoid homomorphism `ExtAdjClass →* HAdjExt ⊗[ℂ] HAdjExt` sending `{(M, b)}` to `comulSum`. -/
noncomputable def comulAdjExtMonoidHom : ExtAdjClass →* HAdjExt ⊗[ℂ] HAdjExt where
  toFun := comulAdjExtFn
  map_one' := by
    rw [ExtAdjClass.one_eq_ofExtSymMat_empty, comulAdjExtFn_ofExtSymMat]; exact extComulSum_empty _
  map_mul' x y := by
    obtain ⟨_, E₁, h₁, rfl⟩ := ExtAdjClass.exists_rep x
    obtain ⟨_, E₂, h₂, rfl⟩ := ExtAdjClass.exists_rep y
    rw [← ExtAdjClass.ofExtSymMat_sum, comulAdjExtFn_ofExtSymMat, comulAdjExtFn_ofExtSymMat,
      comulAdjExtFn_ofExtSymMat, ExtSymMat.comulSum_sum]

@[simp]
lemma comulAdjExtMonoidHom_ofExtSymMat {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (hE : E.mat.NoIsolated) :
    comulAdjExtMonoidHom (ExtAdjClass.ofExtSymMat E hE) = E.comulSum :=
  comulAdjExtFn_ofExtSymMat E hE

/-- Coproduct `ℂ`-algebra homomorphism `Δ : HAdjExt →ₐ[ℂ] HAdjExt ⊗[ℂ] HAdjExt`. -/
noncomputable def comulAdjExtAlgHom : HAdjExt →ₐ[ℂ] HAdjExt ⊗[ℂ] HAdjExt :=
  HAdjExt.lift (HAdjExt ⊗[ℂ] HAdjExt) comulAdjExtMonoidHom

@[simp]
lemma comulAdjExtAlgHom_single (x : ExtAdjClass) (c : ℂ) :
    comulAdjExtAlgHom (HAdjExt.single x c) = c • comulAdjExtMonoidHom x :=
  HAdjExt.lift_single comulAdjExtMonoidHom x c

private noncomputable def comulAdjFn (x : AdjClass) : HAdj ⊗[ℂ] HAdj :=
  let h := AdjClass.exists_rep x
  h.choose_spec.choose.comulSum

private lemma comulAdjFn_ofSymMat {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (hM : M.NoIsolated) :
    comulAdjFn (AdjClass.ofSymMat M hM) = M.comulSum := by
  let h := AdjClass.exists_rep (AdjClass.ofSymMat M hM)
  obtain ⟨e⟩ := AdjClass.ofSymMat_eq_iff.mp h.choose_spec.choose_spec.choose_spec.symm
  exact e.comulSum_eq

/-- Monoid homomorphism `AdjClass →* HAdj ⊗[ℂ] HAdj` sending `{M}` to `M.comulSum`
(`main.tex` Definition 2.4). -/
noncomputable def comulAdjMonoidHom : AdjClass →* HAdj ⊗[ℂ] HAdj where
  toFun := comulAdjFn
  map_one' := by
    rw [AdjClass.one_eq_ofSymMat_zero, comulAdjFn_ofSymMat,
      ← forgetExt_comulSum (0 : AdjMatrix 0).toZeroExt, extComulSum_empty, map_one]
  map_mul' x y := by
    obtain ⟨_, M₁, h₁, rfl⟩ := AdjClass.exists_rep x
    obtain ⟨_, M₂, h₂, rfl⟩ := AdjClass.exists_rep y
    rw [← AdjClass.ofSymMat_sum, comulAdjFn_ofSymMat, comulAdjFn_ofSymMat, comulAdjFn_ofSymMat,
      SymMat.comulSum_sum]

@[simp]
lemma comulAdjMonoidHom_ofSymMat {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (hM : M.NoIsolated) :
    comulAdjMonoidHom (AdjClass.ofSymMat M hM) = M.comulSum :=
  comulAdjFn_ofSymMat M hM

/-- Coproduct `ℂ`-algebra homomorphism `Δ : HAdj →ₐ[ℂ] HAdj ⊗[ℂ] HAdj` (`main.tex` Def. 2.4). -/
noncomputable def comulAdjAlgHom : HAdj →ₐ[ℂ] HAdj ⊗[ℂ] HAdj :=
  HAdj.lift (HAdj ⊗[ℂ] HAdj) comulAdjMonoidHom

@[simp]
lemma comulAdjAlgHom_single (x : AdjClass) (c : ℂ) :
    comulAdjAlgHom (HAdj.single x c) = c • comulAdjMonoidHom x :=
  HAdj.lift_single comulAdjMonoidHom x c

lemma forgetExtAlgHom_intertwines_comul :
    (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom).comp comulAdjExtAlgHom =
      comulAdjAlgHom.comp forgetExtAlgHom := by
  apply HAdjExt.algHom_ext
  intro x; obtain ⟨_, E, hE, rfl⟩ := ExtAdjClass.exists_rep x; simp [forgetExt_comulSum]

lemma toExtAlgHom_intertwines_comul :
    (Algebra.TensorProduct.map toExtAlgHom toExtAlgHom).comp comulAdjAlgHom =
      comulAdjExtAlgHom.comp toExtAlgHom := by
  apply HAdj.algHom_ext
  intro x; obtain ⟨_, M, hM, rfl⟩ := AdjClass.exists_rep x; simp [toExt_comulSum]

/-- Counit monoid homomorphism on `AdjClass`: sends `1` (`{0}`) to `1` and `x ≠ 1` to `0`
(`main.tex` Eq. (2.14b), line 1805). -/
def counitAdjMonoidHom : AdjClass →* ℂ where
  toFun x := if x.degree = 0 then 1 else 0
  map_one' := by simp
  map_mul' x y := by
    rw [AdjClass.degree_mul]
    by_cases hx : x.degree = 0 <;> by_cases hy : y.degree = 0 <;> simp [hx, hy]

@[simp]
lemma counitAdjMonoidHom_one : counitAdjMonoidHom 1 = 1 := by simp [counitAdjMonoidHom]

lemma counitAdjMonoidHom_of_ne_one {x : AdjClass} (hx : x ≠ 1) : counitAdjMonoidHom x = 0 := by
  simp [counitAdjMonoidHom, mt AdjClass.degree_eq_zero_iff.mp hx]

/-- Counit `ℂ`-algebra homomorphism `η : HAdj →ₐ[ℂ] ℂ` (`main.tex` Eq. (2.14b), line 1805). -/
noncomputable def counitAdjAlgHom : HAdj →ₐ[ℂ] ℂ :=
  HAdj.lift ℂ counitAdjMonoidHom

@[simp]
lemma counitAdjAlgHom_single (x : AdjClass) (c : ℂ) :
    counitAdjAlgHom (HAdj.single x c) = c * counitAdjMonoidHom x := by
  rw [counitAdjAlgHom, HAdj.lift_single, smul_eq_mul]

/-- Counit monoid homomorphism on `ExtAdjClass`: sends `1` to `1` and `x ≠ 1` to `0`. -/
def counitAdjExtMonoidHom : ExtAdjClass →* ℂ where
  toFun x := if x.degree = 0 then 1 else 0
  map_one' := by simp
  map_mul' x y := by
    rw [ExtAdjClass.degree_mul]
    by_cases hx : x.degree = 0 <;> by_cases hy : y.degree = 0 <;> simp [hx, hy]

@[simp]
lemma counitAdjExtMonoidHom_one : counitAdjExtMonoidHom 1 = 1 := by simp [counitAdjExtMonoidHom]

lemma counitAdjExtMonoidHom_of_ne_one {x : ExtAdjClass} (hx : x ≠ 1) :
    counitAdjExtMonoidHom x = 0 := by
  simp [counitAdjExtMonoidHom, mt ExtAdjClass.degree_eq_zero_iff.mp hx]

/-- Counit `ℂ`-algebra homomorphism `η_e : HAdjExt →ₐ[ℂ] ℂ`. -/
noncomputable def counitAdjExtAlgHom : HAdjExt →ₐ[ℂ] ℂ :=
  HAdjExt.lift ℂ counitAdjExtMonoidHom

@[simp]
lemma counitAdjExtAlgHom_single (x : ExtAdjClass) (c : ℂ) :
    counitAdjExtAlgHom (HAdjExt.single x c) = c * counitAdjExtMonoidHom x := by
  rw [counitAdjExtAlgHom, HAdjExt.lift_single, smul_eq_mul]

lemma counitAdjExtAlgHom_comp_toExtAlgHom :
    counitAdjExtAlgHom.comp toExtAlgHom = counitAdjAlgHom := by
  apply HAdj.algHom_ext
  intro x; obtain ⟨_, M, hM, rfl⟩ := AdjClass.exists_rep x
  simp [counitAdjMonoidHom, counitAdjExtMonoidHom]

lemma counitAdjAlgHom_comp_forgetExtAlgHom :
    counitAdjAlgHom.comp forgetExtAlgHom = counitAdjExtAlgHom := by
  apply HAdjExt.algHom_ext
  intro x; obtain ⟨_, E, hE, rfl⟩ := ExtAdjClass.exists_rep x
  simp [counitAdjMonoidHom, counitAdjExtMonoidHom]

end Papers.arxiv_2309_05009
