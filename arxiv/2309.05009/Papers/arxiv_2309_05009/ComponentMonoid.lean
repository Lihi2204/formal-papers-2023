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

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Papers.arxiv_2309_05009.Connectivity

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Free Commutative Monoid Structure of `AdjClass` on Connected Classes

Proves that `AdjClass` (`M_adj(+∞, ℕ)`) is isomorphic as a commutative monoid to
`Multiplicative (ConnClass →₀ ℕ)` via connected-component multiplicity counts, refining Corollary
2.2's generation theorem into unique factorization into connected components and providing the
component-count grading/filtration used in Section 4.2 (`Δ₁` and Cartier–Milnor–Moore).

## Main declarations

- `Papers.arxiv_2309_05009.SymMat.compFinsupp`: multiset (`ConnClass →₀ ℕ`) of connected
  component classes of a non-isolated `M : SymMat V`.
- `Papers.arxiv_2309_05009.AdjClass.decompMulEquiv`: canonical multiplicative equivalence
  `AdjClass ≃* Multiplicative (ConnClass →₀ ℕ)`.
- `Papers.arxiv_2309_05009.AdjClass.compCount`: total number of connected components of `{M}`.

## Source correspondence

Formalizes unique connected-component factorization underlying Proposition 2.2, Corollary 2.2
(`main.tex` lines 587–612), Definition 4.2 (`main.tex` lines 3992–4021), and polynomial generation
of `H_adj` (`main.tex` lines 4314–4326) of Zhou Mai, *Dual of the Hopf Algebra Consisting of the
Adjacency Matrices*, `arXiv:2309.05009v1`.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-- Multiset (`ConnClass →₀ ℕ`) of connected component classes of a non-isolated `M : SymMat V`. -/
noncomputable def SymMat.compFinsupp {V : Type*} [Fintype V] (M : SymMat V)
    (hM : M.NoIsolated) : ConnClass →₀ ℕ := by
  let _ : DecidableEq V := Classical.decEq V
  exact ∑ B : M.compFinpartition.parts,
    Finsupp.single ⟨AdjClass.ofSymMat (M.submat B.1)
        (M.compFinpartition_parts_isConn hM B.2).noIsolated,
      (AdjClass.isConn_ofSymMat _ _).mpr (M.compFinpartition_parts_isConn hM B.2)⟩ 1

/-- Any `Finpartition` of `Finset.univ` decomposing `M` into connected blocks computes
`M.compFinsupp`. -/
lemma SymMat.compFinsupp_eq_of_finpartition {V : Type*} [Fintype V] [inst : DecidableEq V]
    {M : SymMat V} (hM : M.NoIsolated) (P : Finpartition (Finset.univ : Finset V))
    (hPIso : Nonempty (MatrixIso M (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1)))
    (hPConn : ∀ B ∈ P.parts, (M.submat B).IsConn) :
    M.compFinsupp hM =
      ∑ B : P.parts, Finsupp.single ⟨AdjClass.ofSymMat (M.submat B.1) (hPConn B.1 B.2).noIsolated,
        (AdjClass.isConn_ofSymMat _ _).mpr (hPConn B.1 B.2)⟩ 1 := by
  cases Subsingleton.elim inst (Classical.decEq V)
  classical
  let uIso : MatrixIso (M.submat Finset.univ) M :=
    { toEquiv := finsetUnivEquiv V, map_mat := fun _ _ ↦ rfl }
  obtain ⟨eP⟩ := hPIso
  have hPQ : P = M.compFinpartition := finpartition_unique_of_isConn M ⟨uIso.trans eP⟩ hPConn
    ⟨uIso.trans M.compFinpartitionIso⟩ (fun B hB ↦ M.compFinpartition_parts_isConn hM hB)
  subst hPQ
  rfl

private lemma sigmaParts_ext {U : Type*} {I : Finset (Finset U)} {p q : Σ B : I, B.1}
    (hb : p.1 = q.1) (hx : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨b₁, x₁⟩
  rcases q with ⟨b₂, x₂⟩
  cases hb
  cases Subtype.ext hx
  rfl

lemma MatrixIso.compFinsupp_eq {V W : Type*} [Fintype V] [Fintype W]
    {M : SymMat V} {N : SymMat W} (e : MatrixIso M N)
    (hM : M.NoIsolated) (hN : N.NoIsolated) :
    M.compFinsupp hM = N.compFinsupp hN := by
  classical
  let eSet : Finset V ≃o Finset W :=
    { toFun := Finset.map e.toEquiv.toEmbedding
      invFun := Finset.map e.toEquiv.symm.toEmbedding
      left_inv := fun s ↦ by ext x; simp
      right_inv := fun t ↦ by ext y; simp
      map_rel_iff' := by
        intro s₁ s₂
        constructor <;> intro h x hx
        · have hx' : e.toEquiv x ∈ Finset.map e.toEquiv.toEmbedding s₂ :=
            h (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
          simpa using hx'
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_map.mpr ⟨a, h ha, rfl⟩ }
  let P0 := M.compFinpartition.map eSet
  have huniv : eSet Finset.univ = Finset.univ := by ext y; simp [eSet]
  let P : Finpartition (Finset.univ : Finset W) := P0.copy huniv
  have hmemP : ∀ C : Finset W, C ∈ P.parts ↔ ∃ B ∈ M.compFinpartition.parts, eSet B = C := by
    intro C
    simp only [P, P0, Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map]
    rfl
  let eqParts : M.compFinpartition.parts ≃ P.parts :=
    { toFun := fun B ↦ ⟨eSet B.1, (hmemP _).mpr ⟨B.1, B.2, rfl⟩⟩
      invFun := fun C ↦ ⟨eSet.symm C.1, by
        obtain ⟨B, hB, hBC⟩ := (hmemP C.1).mp C.2
        rw [← hBC]
        simpa using hB⟩
      left_inv := fun B ↦ Subtype.ext (eSet.left_inv B.1)
      right_inv := fun C ↦ Subtype.ext (eSet.right_inv C.1) }
  let blockIso : ∀ B : M.compFinpartition.parts,
      MatrixIso (M.submat B.1) (N.submat (eqParts B).1) := fun B ↦
    { toEquiv :=
        { toFun := fun x ↦ ⟨e.toEquiv x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨e.toEquiv.symm y.1, by
            obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
            change e.toEquiv x = y.1 at hxy
            simpa [← hxy] using hx⟩
          left_inv := fun x ↦ by ext; simp
          right_inv := fun y ↦ by ext; simp }
      map_mat := fun x y ↦ e.map_mat x.1 y.1 }
  have hPConn : ∀ C ∈ P.parts, (N.submat C).IsConn := by
    intro C hC
    have h1 := M.compFinpartition_parts_isConn hM (eqParts.symm ⟨C, hC⟩).2
    have hiso := blockIso (eqParts.symm ⟨C, hC⟩)
    have hEq : (eqParts (eqParts.symm ⟨C, hC⟩)).1 = C :=
      congrArg Subtype.val (eqParts.apply_symm_apply ⟨C, hC⟩)
    exact hEq ▸ hiso.isConn_iff.mp h1
  let sigmaEquiv : (Σ B : M.compFinpartition.parts, B.1) ≃ Σ C : P.parts, C.1 :=
    { toFun := fun ⟨B, x⟩ ↦ ⟨eqParts B, (blockIso B).toEquiv x⟩
      invFun := fun ⟨C, y⟩ ↦
        ⟨eqParts.symm C, (blockIso (eqParts.symm C)).toEquiv.symm
          ⟨y.1, (congrArg Subtype.val (eqParts.apply_symm_apply C)).symm ▸ y.2⟩⟩
      left_inv := fun ⟨B, x⟩ ↦
        sigmaParts_ext (eqParts.symm_apply_apply B) (e.toEquiv.symm_apply_apply x.1)
      right_inv := fun ⟨C, y⟩ ↦
        sigmaParts_ext (eqParts.apply_symm_apply C) (e.toEquiv.apply_symm_apply y.1) }
  have hPIso : Nonempty (MatrixIso N (SymMat.sigmaSum fun C : P.parts ↦ N.submat C.1)) := by
    refine ⟨e.symm.trans (M.compFinpartitionIso.trans
      { toEquiv := sigmaEquiv, map_mat := fun ⟨B₁, x₁⟩ ⟨B₂, x₂⟩ ↦ ?_ })⟩
    change (SymMat.sigmaSum fun B : M.compFinpartition.parts ↦ M.submat B.1).mat ⟨B₁, x₁⟩ ⟨B₂, x₂⟩ =
      (SymMat.sigmaSum fun C : P.parts ↦ N.submat C.1).mat
        ⟨eqParts B₁, (blockIso B₁).toEquiv x₁⟩ ⟨eqParts B₂, (blockIso B₂).toEquiv x₂⟩
    by_cases h : B₁ = B₂
    · subst h
      simp only [SymMat.sigmaSum_mat_same]
      exact (blockIso B₁).map_mat x₁ x₂
    · rw [SymMat.sigmaSum_mat_ne _ h,
          SymMat.sigmaSum_mat_ne _ (fun h' ↦ h (eqParts.injective h'))]
  rw [SymMat.compFinsupp_eq_of_finpartition hN P hPIso hPConn,
    SymMat.compFinsupp_eq_of_finpartition hM M.compFinpartition ⟨M.compFinpartitionIso⟩
      (fun B hB ↦ M.compFinpartition_parts_isConn hM hB)]
  refine Fintype.sum_equiv eqParts _ _ fun B ↦ ?_
  congr 1; ext1
  exact AdjClass.ofSymMat_eq_iff.mpr ⟨blockIso B⟩

lemma SymMat.IsConn.compFinsupp_eq_single {V : Type*} [Fintype V] {M : SymMat V}
    (hM : M.IsConn) :
    M.compFinsupp hM.noIsolated =
      Finsupp.single ⟨AdjClass.ofSymMat M hM.noIsolated,
        (AdjClass.isConn_ofSymMat M hM.noIsolated).mpr hM⟩ 1 := by
  classical
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr hM.nontrivial.to_nonempty
  let P : Finpartition (Finset.univ : Finset V) := Finpartition.indiscrete hne.ne_empty
  have hparts : P.parts = {Finset.univ} := rfl
  let uIso : MatrixIso (M.submat Finset.univ) M :=
    { toEquiv := finsetUnivEquiv V, map_mat := fun _ _ ↦ rfl }
  have hPConn : ∀ B ∈ P.parts, (M.submat B).IsConn := by
    intro B hB
    rw [hparts, Finset.mem_singleton] at hB
    subst hB
    exact uIso.isConn_iff.mpr hM
  let sEquiv : V ≃ Σ B : P.parts, B.1 :=
    { toFun := fun v ↦ ⟨⟨Finset.univ, Finset.mem_singleton_self _⟩, ⟨v, Finset.mem_univ v⟩⟩
      invFun := fun ⟨_, x⟩ ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨B, hB⟩, ⟨_, _⟩⟩ ↦ by
        have hBU : B = Finset.univ := Finset.mem_singleton.mp hB
        subst hBU; rfl }
  have hPIso : Nonempty (MatrixIso M (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1)) :=
    ⟨{ toEquiv := sEquiv, map_mat := fun u v ↦ by
         change M.mat u v =
           (SymMat.sigmaSum fun B : P.parts ↦ M.submat B.1).mat (sEquiv u) (sEquiv v)
         simp [sEquiv] }⟩
  rw [SymMat.compFinsupp_eq_of_finpartition hM.noIsolated P hPIso hPConn]
  let b₀ : P.parts := ⟨Finset.univ, Finset.mem_singleton_self _⟩
  rw [Finset.sum_eq_single b₀
    (fun b _ hb ↦ (hb (Subtype.ext (Finset.mem_singleton.mp b.2))).elim)
    (fun h ↦ (h (Finset.mem_univ b₀)).elim)]
  congr 1; ext1
  exact AdjClass.ofSymMat_eq_iff.mpr ⟨uIso⟩

lemma SymMat.compFinsupp_sum {V W : Type*} [Fintype V] [Fintype W]
    (M : SymMat V) (N : SymMat W) (hM : M.NoIsolated) (hN : N.NoIsolated) :
    (M.sum N).compFinsupp ((SymMat.noIsolated_sum_iff M N).mpr ⟨hM, hN⟩) =
      M.compFinsupp hM + N.compFinsupp hN := by
  classical
  let inlSet : Finset V ↪ Finset (V ⊕ W) :=
    ⟨Finset.map ⟨Sum.inl, Sum.inl_injective⟩, fun s t h ↦ by
      ext x; simpa using Finset.ext_iff.mp h (Sum.inl x)⟩
  let inrSet : Finset W ↪ Finset (V ⊕ W) :=
    ⟨Finset.map ⟨Sum.inr, Sum.inr_injective⟩, fun s t h ↦ by
      ext y; simpa using Finset.ext_iff.mp h (Sum.inr y)⟩
  let parts : Finset (Finset (V ⊕ W)) :=
    M.compFinpartition.parts.map inlSet ∪ N.compFinpartition.parts.map inrSet
  have hdisjSets : Disjoint (M.compFinpartition.parts.map inlSet)
      (N.compFinpartition.parts.map inrSet) := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hS₁
    obtain ⟨C, _, hEq⟩ := Finset.mem_map.mp hS₂
    obtain ⟨v, hv⟩ := M.compFinpartition.nonempty_of_mem_parts hB
    have hmem : Sum.inl v ∈ inrSet C := hEq ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hmem
    exact Sum.inl_ne_inr hw.symm
  let P : Finpartition (Finset.univ : Finset (V ⊕ W)) :=
    { parts := parts
      supIndep := by
        refine Set.PairwiseDisjoint.supIndep fun S₁ hS₁ S₂ hS₂ hne ↦ ?_
        change Disjoint S₁ S₂
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rcases Finset.mem_union.mp hS₁ with h1 | h1 <;>
          rcases Finset.mem_union.mp hS₂ with h2 | h2
        · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_map.mp h2
          obtain ⟨v, hv₁, rfl⟩ := Finset.mem_map.mp hz₁
          obtain ⟨v', hv₂, hvEq⟩ := Finset.mem_map.mp hz₂
          cases Sum.inl.inj hvEq
          exact hne (congrArg inlSet (M.compFinpartition.eq_of_mem_parts hB₁ hB₂ hv₁ hv₂))
        · obtain ⟨B₁, _, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨C₂, _, rfl⟩ := Finset.mem_map.mp h2
          obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hz₁
          obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hz₂
          exact Sum.inl_ne_inr hw.symm
        · obtain ⟨C₁, _, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨B₂, _, rfl⟩ := Finset.mem_map.mp h2
          obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz₁
          obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hz₂
          exact Sum.inl_ne_inr hv
        · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_map.mp h2
          obtain ⟨w, hw₁, rfl⟩ := Finset.mem_map.mp hz₁
          obtain ⟨w', hw₂, hwEq⟩ := Finset.mem_map.mp hz₂
          cases Sum.inr.inj hwEq
          exact hne (congrArg inrSet (N.compFinpartition.eq_of_mem_parts hC₁ hC₂ hw₁ hw₂))
      sup_parts := by
        rw [Finset.sup_eq_biUnion]
        ext z
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        cases z with
        | inl v =>
          obtain ⟨B, hB, hv⟩ := M.compFinpartition.exists_mem (Finset.mem_univ v)
          exact ⟨inlSet B, Finset.mem_union_left _ (Finset.mem_map_of_mem inlSet hB),
            Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
        | inr w =>
          obtain ⟨C, hC, hw⟩ := N.compFinpartition.exists_mem (Finset.mem_univ w)
          exact ⟨inrSet C, Finset.mem_union_right _ (Finset.mem_map_of_mem inrSet hC),
            Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
      bot_notMem := fun h0 ↦ by
        rcases Finset.mem_union.mp h0 with h1 | h1
        · obtain ⟨B, hB, hBeq⟩ := Finset.mem_map.mp h1
          obtain ⟨v, hv⟩ := M.compFinpartition.nonempty_of_mem_parts hB
          have hmem : Sum.inl v ∈ (⊥ : Finset (V ⊕ W)) :=
            hBeq ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
          simp at hmem
        · obtain ⟨C, hC, hCeq⟩ := Finset.mem_map.mp h1
          obtain ⟨w, hw⟩ := N.compFinpartition.nonempty_of_mem_parts hC
          have hmem : Sum.inr w ∈ (⊥ : Finset (V ⊕ W)) :=
            hCeq ▸ Finset.mem_map.mpr ⟨w, hw, rfl⟩
          simp at hmem }
  let inlIso : ∀ B : Finset V, MatrixIso (M.submat B) ((M.sum N).submat (inlSet B)) := fun B ↦
    { toEquiv :=
        { toFun := fun x ↦ ⟨Sum.inl x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦
            match hy : y.1 with
            | Sum.inl v => ⟨v, by
                obtain ⟨v', hv', heq⟩ := Finset.mem_map.mp y.2
                rw [hy] at heq; exact Sum.inl.inj heq ▸ hv'⟩
            | Sum.inr w => by
                exfalso
                obtain ⟨v', _, heq⟩ := Finset.mem_map.mp y.2
                rw [hy] at heq; exact Sum.inl_ne_inr heq
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨y, hy⟩ ↦ by
            cases y with
            | inl _ => rfl
            | inr _ =>
              exfalso
              obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy
              exact Sum.inl_ne_inr h }
      map_mat := fun _ _ ↦ rfl }
  let inrIso : ∀ C : Finset W, MatrixIso (N.submat C) ((M.sum N).submat (inrSet C)) := fun C ↦
    { toEquiv :=
        { toFun := fun x ↦ ⟨Sum.inr x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦
            match hy : y.1 with
            | Sum.inr w => ⟨w, by
                obtain ⟨w', hw', heq⟩ := Finset.mem_map.mp y.2
                rw [hy] at heq; exact Sum.inr.inj heq ▸ hw'⟩
            | Sum.inl v => by
                exfalso
                obtain ⟨w', _, heq⟩ := Finset.mem_map.mp y.2
                rw [hy] at heq; exact Sum.inl_ne_inr heq.symm
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨y, hy⟩ ↦ by
            cases y with
            | inr _ => rfl
            | inl _ =>
              exfalso
              obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy
              exact Sum.inl_ne_inr h.symm }
      map_mat := fun _ _ ↦ rfl }
  have hPConn : ∀ S ∈ P.parts, ((M.sum N).submat S).IsConn := by
    intro S hS
    rcases Finset.mem_union.mp hS with h1 | h1
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp h1
      exact (inlIso B).isConn_iff.mp (M.compFinpartition_parts_isConn hM hB)
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp h1
      exact (inrIso C).isConn_iff.mp (N.compFinpartition_parts_isConn hN hC)
  have hPIso : Nonempty (MatrixIso (M.sum N)
      (SymMat.sigmaSum fun S : P.parts ↦ (M.sum N).submat S.1)) := by
    let uIso : MatrixIso (M.sum N) ((M.sum N).submat Finset.univ) :=
      { toEquiv := (finsetUnivEquiv (V ⊕ W)).symm, map_mat := fun _ _ ↦ rfl }
    refine ⟨uIso.trans { toEquiv := P.equivSigmaParts, map_mat := fun x y ↦ ?_ }⟩
    let e := P.equivSigmaParts
    change (M.sum N).mat x.1 y.1 =
      (SymMat.sigmaSum fun S : P.parts ↦ (M.sum N).submat S.1).mat (e x) (e y)
    by_cases h : (e x).1 = (e y).1
    · rw [SymMat.sigmaSum_mat_eq_of_fst_eq _ h]
      have hcast : ∀ {s₁ s₂ : P.parts} (hs : s₁ = s₂) (z : s₂.1), (hs ▸ z : s₁.1).1 = z.1 := by
        intro s₁ s₂ hs z; subst hs; rfl
      exact congrArg ((M.sum N).mat x.1) (hcast h (e y).2).symm
    · rw [SymMat.sigmaSum_mat_ne _ h]
      by_contra hpos
      have hxP : (e x).1.1 ∈ P.parts := (e x).1.2
      have hxx : x.1 ∈ (e x).1.1 := P.mem_part x.2
      rcases Finset.mem_union.mp hxP with h1 | h1
      · obtain ⟨B, hB, hBeq⟩ := Finset.mem_map.mp h1
        obtain ⟨v, hvB, hvx⟩ := Finset.mem_map.mp (hBeq ▸ hxx)
        cases hy : y.1 with
        | inr w => rw [← hvx, hy] at hpos; simp at hpos
        | inl v' =>
          rw [← hvx, hy] at hpos
          have hadj : M.supportGraph.Adj v v' :=
            (SymMat.supportGraph_adj M v v').mpr (Nat.pos_of_ne_zero hpos)
          have hv'B : v' ∈ B := by
            rw [(M.compFinpartition.part_eq_of_mem hB hvB).symm]
            exact M.mem_part_compFinpartition_iff.mpr hadj.reachable
          have hy_mem : y.1 ∈ (e x).1.1 := by
            rw [hy, ← hBeq]; exact Finset.mem_map.mpr ⟨v', hv'B, rfl⟩
          exact h (Subtype.ext (P.part_eq_of_mem hxP hy_mem).symm)
      · obtain ⟨C, hC, hCeq⟩ := Finset.mem_map.mp h1
        obtain ⟨w, hwC, hwx⟩ := Finset.mem_map.mp (hCeq ▸ hxx)
        cases hy : y.1 with
        | inl v => rw [← hwx, hy] at hpos; simp at hpos
        | inr w' =>
          rw [← hwx, hy] at hpos
          have hadj : N.supportGraph.Adj w w' :=
            (SymMat.supportGraph_adj N w w').mpr (Nat.pos_of_ne_zero hpos)
          have hw'C : w' ∈ C := by
            rw [(N.compFinpartition.part_eq_of_mem hC hwC).symm]
            exact N.mem_part_compFinpartition_iff.mpr hadj.reachable
          have hy_mem : y.1 ∈ (e x).1.1 := by
            rw [hy, ← hCeq]; exact Finset.mem_map.mpr ⟨w', hw'C, rfl⟩
          exact h (Subtype.ext (P.part_eq_of_mem hxP hy_mem).symm)
  rw [SymMat.compFinsupp_eq_of_finpartition _ P hPIso hPConn,
    SymMat.compFinsupp_eq_of_finpartition hM M.compFinpartition ⟨M.compFinpartitionIso⟩
      (fun B hB ↦ M.compFinpartition_parts_isConn hM hB),
    SymMat.compFinsupp_eq_of_finpartition hN N.compFinpartition ⟨N.compFinpartitionIso⟩
      (fun C hC ↦ N.compFinpartition_parts_isConn hN hC)]
  let eqSum : M.compFinpartition.parts ⊕ N.compFinpartition.parts ≃ P.parts :=
    { toFun := Sum.elim
        (fun B ↦ ⟨inlSet B.1, Finset.mem_union_left _ (Finset.mem_map_of_mem inlSet B.2)⟩)
        (fun C ↦ ⟨inrSet C.1, Finset.mem_union_right _ (Finset.mem_map_of_mem inrSet C.2)⟩)
      invFun := fun S ↦
        if hL : S.1 ∈ M.compFinpartition.parts.map inlSet then
          Sum.inl ⟨(Finset.mem_map.mp hL).choose, (Finset.mem_map.mp hL).choose_spec.1⟩
        else
          have hR : S.1 ∈ N.compFinpartition.parts.map inrSet :=
            (Finset.mem_union.mp S.2).resolve_left hL
          Sum.inr ⟨(Finset.mem_map.mp hR).choose, (Finset.mem_map.mp hR).choose_spec.1⟩
      left_inv := fun z ↦ by
        cases z with
        | inl B =>
          have hL : inlSet B.1 ∈ M.compFinpartition.parts.map inlSet :=
            Finset.mem_map_of_mem inlSet B.2
          simp only [Sum.elim_inl, hL, ↓reduceDIte, Sum.inl.injEq]
          exact Subtype.ext (inlSet.injective (Finset.mem_map.mp hL).choose_spec.2)
        | inr C =>
          have hR : inrSet C.1 ∈ N.compFinpartition.parts.map inrSet :=
            Finset.mem_map_of_mem inrSet C.2
          have hnotL : inrSet C.1 ∉ M.compFinpartition.parts.map inlSet :=
            Finset.disjoint_right.mp hdisjSets hR
          simp only [Sum.elim_inr, hnotL, ↓reduceDIte, Sum.inr.injEq]
          exact Subtype.ext (inrSet.injective (Finset.mem_map.mp hR).choose_spec.2)
      right_inv := fun S ↦ by
        by_cases hL : S.1 ∈ M.compFinpartition.parts.map inlSet
        · simp only [hL, ↓reduceDIte, Sum.elim_inl]
          exact Subtype.ext (Finset.mem_map.mp hL).choose_spec.2
        · have hR : S.1 ∈ N.compFinpartition.parts.map inrSet :=
            (Finset.mem_union.mp S.2).resolve_left hL
          simp only [hL, ↓reduceDIte, Sum.elim_inr]
          exact Subtype.ext (Finset.mem_map.mp hR).choose_spec.2 }
  rw [← Fintype.sum_equiv eqSum _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun B _ ↦ ?_
    congr 1; ext1; symm
    exact AdjClass.ofSymMat_eq_iff.mpr ⟨inlIso B.1⟩
  · refine Finset.sum_congr rfl fun C _ ↦ ?_
    congr 1; ext1; symm
    exact AdjClass.ofSymMat_eq_iff.mpr ⟨inrIso C.1⟩

private noncomputable def toConnFinsuppFn (x : AdjClass) : ConnClass →₀ ℕ :=
  let h := AdjClass.exists_rep x
  h.choose_spec.choose.compFinsupp h.choose_spec.choose_spec.choose

private lemma toConnFinsuppFn_ofSymMat {V : Type*} [Fintype V] (M : SymMat V)
    (hM : M.NoIsolated) :
    toConnFinsuppFn (AdjClass.ofSymMat M hM) = M.compFinsupp hM := by
  let h := AdjClass.exists_rep (AdjClass.ofSymMat M hM)
  have heq : AdjClass.ofSymMat M hM =
      AdjClass.ofSymMat h.choose_spec.choose h.choose_spec.choose_spec.choose :=
    h.choose_spec.choose_spec.choose_spec
  obtain ⟨e⟩ := AdjClass.ofSymMat_eq_iff.mp heq.symm
  exact e.compFinsupp_eq h.choose_spec.choose_spec.choose hM

private noncomputable def fromConnFinsuppHom :
    Multiplicative (ConnClass →₀ ℕ) →* AdjClass where
  toFun f := (Multiplicative.toAdd f).prod fun c k ↦ c.1 ^ k
  map_one' := by simp
  map_mul' _ _ := Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

private lemma fromConnFinsuppHom_single_one (c : ConnClass) :
    fromConnFinsuppHom (Multiplicative.ofAdd (Finsupp.single c 1)) = c.1 := by
  change (Finsupp.single c 1).prod (fun (d : ConnClass) (n : ℕ) ↦ d.1 ^ n) = c.1
  rw [Finsupp.prod_single_index (h := fun (d : ConnClass) (n : ℕ) ↦ d.1 ^ n) (pow_zero c.1),
    pow_one]

private lemma ofAdd_single_eq_pow (c : ConnClass) (k : ℕ) :
    Multiplicative.ofAdd (Finsupp.single c k) =
      (Multiplicative.ofAdd (Finsupp.single c 1)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← ih, ← ofAdd_add, ← Finsupp.single_add]

/-- Unique factorization of `AdjClass` (`M_adj(+∞, ℕ)`) as the free commutative monoid on
connected classes `ConnClass`. -/
noncomputable def AdjClass.decompMulEquiv :
    AdjClass ≃* Multiplicative (ConnClass →₀ ℕ) := by
  let toF : AdjClass →* Multiplicative (ConnClass →₀ ℕ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (toConnFinsuppFn x)
      map_one' := by
        rw [AdjClass.one_eq_ofSymMat_zero, toConnFinsuppFn_ofSymMat, ← ofAdd_zero]
        congr 1
        rw [SymMat.compFinsupp_eq_of_finpartition AdjClass.emptyNoIso
          (0 : AdjMatrix 0).compFinpartition ⟨(0 : AdjMatrix 0).compFinpartitionIso⟩
          (fun B hB ↦ (0 : AdjMatrix 0).compFinpartition_parts_isConn AdjClass.emptyNoIso hB)]
        have : IsEmpty ((0 : AdjMatrix 0).compFinpartition.parts) :=
          ⟨fun B ↦ by
            obtain ⟨i, _⟩ := (0 : AdjMatrix 0).compFinpartition.nonempty_of_mem_parts B.2
            exact Fin.elim0 i⟩
        exact (Finset.eq_empty_of_isEmpty
          (Finset.univ : Finset (0 : AdjMatrix 0).compFinpartition.parts)) ▸ Finset.sum_empty
      map_mul' := fun x y ↦ by
        obtain ⟨_, M₁, h₁, rfl⟩ := AdjClass.exists_rep x
        obtain ⟨_, M₂, h₂, rfl⟩ := AdjClass.exists_rep y
        rw [← AdjClass.ofSymMat_sum, toConnFinsuppFn_ofSymMat, toConnFinsuppFn_ofSymMat,
          toConnFinsuppFn_ofSymMat, ← ofAdd_add, SymMat.compFinsupp_sum] }
  refine MulEquiv.mk (Equiv.mk toF fromConnFinsuppHom ?_ ?_) toF.map_mul'
  · intro x
    obtain ⟨_, M, hM, rfl⟩ := AdjClass.exists_rep x
    change fromConnFinsuppHom (Multiplicative.ofAdd (toConnFinsuppFn (AdjClass.ofSymMat M hM))) =
      AdjClass.ofSymMat M hM
    rw [toConnFinsuppFn_ofSymMat,
      SymMat.compFinsupp_eq_of_finpartition hM M.compFinpartition ⟨M.compFinpartitionIso⟩
        (fun B hB ↦ M.compFinpartition_parts_isConn hM hB),
      ofAdd_sum, map_prod]
    have hNoIso : ∀ B : M.compFinpartition.parts, (M.submat B.1).NoIsolated := fun B ↦
      (M.compFinpartition_parts_isConn hM B.2).noIsolated
    have hprod : (∏ B : M.compFinpartition.parts,
        fromConnFinsuppHom (Multiplicative.ofAdd (Finsupp.single
          ⟨AdjClass.ofSymMat (M.submat B.1) (hNoIso B),
            (AdjClass.isConn_ofSymMat _ _).mpr (M.compFinpartition_parts_isConn hM B.2)⟩ 1))) =
        ∏ B : M.compFinpartition.parts, AdjClass.ofSymMat (M.submat B.1) (hNoIso B) :=
      Finset.prod_congr rfl fun B _ ↦ fromConnFinsuppHom_single_one _
    rw [hprod, ← AdjClass.ofSymMat_sigmaSum _ hNoIso]
    exact AdjClass.ofSymMat_eq_iff.mpr ⟨M.compFinpartitionIso.symm⟩
  · intro f
    suffices ∀ g : ConnClass →₀ ℕ,
        toF (fromConnFinsuppHom (Multiplicative.ofAdd g)) = Multiplicative.ofAdd g by
      simpa using this (Multiplicative.toAdd f)
    intro g
    classical
    induction g using Finsupp.induction with
    | zero => simp
    | @single_add c k g _ _ ih =>
      rw [ofAdd_add, map_mul, map_mul, ih]
      congr 1
      rw [ofAdd_single_eq_pow, map_pow, map_pow, fromConnFinsuppHom_single_one]
      congr 1
      obtain ⟨_, M, hM, hc_eq⟩ := AdjClass.exists_rep c.1
      have hconnM : M.IsConn := (AdjClass.isConn_ofSymMat M hM).mp (hc_eq ▸ c.2)
      change Multiplicative.ofAdd (toConnFinsuppFn c.1) = _
      rw [hc_eq, toConnFinsuppFn_ofSymMat, hconnM.compFinsupp_eq_single]
      congr 2
      exact Subtype.ext hc_eq.symm

/-- Total number of connected components of `{M} ∈ AdjClass` (`0` for `{0}`, `1` for connected). -/
noncomputable def AdjClass.compCount (x : AdjClass) : ℕ :=
  (Multiplicative.toAdd (AdjClass.decompMulEquiv x)).sum fun _ k ↦ k

@[simp]
lemma AdjClass.compCount_one : (1 : AdjClass).compCount = 0 := by
  simp [AdjClass.compCount]

lemma AdjClass.compCount_mul (x y : AdjClass) :
    (x * y).compCount = x.compCount + y.compCount := by
  simp only [AdjClass.compCount, map_mul, toAdd_mul]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

lemma AdjClass.IsConn.decompMulEquiv_apply {x : AdjClass} (hx : x.IsConn) :
    AdjClass.decompMulEquiv x = Multiplicative.ofAdd (Finsupp.single ⟨x, hx⟩ 1) := by
  symm
  apply AdjClass.decompMulEquiv.symm.injective
  rw [AdjClass.decompMulEquiv.symm_apply_apply]
  change fromConnFinsuppHom (Multiplicative.ofAdd (Finsupp.single ⟨x, hx⟩ 1)) = x
  exact fromConnFinsuppHom_single_one ⟨x, hx⟩

lemma AdjClass.IsConn.compCount_eq_one {x : AdjClass} (hx : x.IsConn) :
    x.compCount = 1 := by
  simp [AdjClass.compCount, hx.decompMulEquiv_apply]

end Papers.arxiv_2309_05009
