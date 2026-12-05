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

public import Papers.arxiv_2309_05009.Quotient

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Quotient Direct-Sum Decompositions and Nested Submatrix Quotients

Formalizes componentwise quotient decomposition (Proposition 2.4), compatibility of multi-block
contractions with direct sums (Lemma 2.2), and nested submatrix contractions (Proposition 2.6) in
Section 2.2 of Zhou Mai (`arXiv:2309.05009v1`).

## Main declarations

- `Papers.arxiv_2309_05009.PartialPartition.restrictTo`, `PartialPartition.sum`: restriction and
  disjoint-sum operations on partial partitions.
- `Papers.arxiv_2309_05009.prop_2_4_quotient_decomp`: Proposition 2.4 (Equations (2.8)–(2.10)).
- `Papers.arxiv_2309_05009.lemma_2_2_sum_contractBlocks`: Lemma 2.2.
- `Papers.arxiv_2309_05009.prop_2_6_contractBlocks_submat_and_quot`,
  `Papers.arxiv_2309_05009.prop_2_6_contractBlocks_submat_isConn_iff_of_parts_ne`:
  Proposition 2.6.

## Source correspondence

Formalizes Section 2.2 (Equations (2.8)–(2.10), Proposition 2.4, Lemma 2.2, and Proposition 2.6)
of Zhou Mai, *Dual of the Hopf Algebra Consisting of the Adjacency Matrices*, `arXiv:2309.05009v1`
(`main.tex`, lines 1034–1131 and 1162–1321).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-- Restrict a `PartialPartition` of `V` to a subset `S : Finset V` containing a sub-collection of
its blocks. -/
def PartialPartition.restrictTo {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) (S : Finset V) :
    PartialPartition (Finset.univ : Finset S) where
  parts := (P.parts.filter fun B ↦ B ⊆ S).attach.image fun B ↦ S.attach.filter fun x ↦ x.1 ∈ B.1
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hC := by
    obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hBP, hBS⟩ := Finset.mem_filter.mp hB
    obtain ⟨v, hv⟩ := P.nonempty_of_mem B hBP
    exact ⟨⟨v, hBS hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩⟩
  pairwiseDisjoint := fun C₁ hC₁ C₂ hC₂ hne ↦ by
    obtain ⟨⟨B₁, hB₁⟩, _, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨⟨B₂, hB₂⟩, _, rfl⟩ := Finset.mem_image.mp hC₂
    have hneB : B₁ ≠ B₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Finset.disjoint_left.mp
      (P.pairwiseDisjoint (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hneB)
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2

@[simp]
lemma PartialPartition.restrictTo_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V)) (S : Finset V) :
    (P.restrictTo S).parts =
      (P.parts.filter fun B ↦ B ⊆ S).attach.image fun B ↦ S.attach.filter fun x ↦ x.1 ∈ B.1 := by
  rfl

/-- Proposition 2.4 (`main.tex` lines 1069–1131): if `M` decomposes over `C ∈ Part(V)` into
connected blocks and every block of `P ∈ part(V)` is connected, then every block of `P` lies in a
unique component `I ∈ C`, and `M / (M_B)` decomposes as `⨁_{I ∈ C} (M_I / (M_B)_{B ⊆ I})`. -/
theorem prop_2_4_quotient_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (C : Finpartition (Finset.univ : Finset V))
    (hCIso : Nonempty (MatrixIso M (SymMat.sigmaSum fun I : C.parts ↦ M.submat I.1)))
    (P : PartialPartition (Finset.univ : Finset V))
    (hPConn : ∀ B ∈ P.parts, (M.submat B).IsConn) :
    (∀ B ∈ P.parts, ∃ I ∈ C.parts, B ⊆ I) ∧
    Nonempty (MatrixIso (M.contractBlocks P)
      (SymMat.sigmaSum fun I : C.parts ↦ (M.submat I.1).contractBlocks (P.restrictTo I.1))) := by
  have hSubIso : Nonempty (MatrixIso (M.submat Finset.univ)
      (SymMat.sigmaSum fun I : C.parts ↦ M.submat I.1)) := by
    obtain ⟨e⟩ := hCIso
    exact ⟨({ toEquiv := finsetUnivEquiv V, map_mat := fun _ _ ↦ rfl } :
      MatrixIso (M.submat Finset.univ) M).trans e⟩
  have hRef : ∀ B ∈ P.parts, ∃ I ∈ C.parts, B ⊆ I := by
    intro B hB
    obtain ⟨u, huB⟩ := P.nonempty_of_mem B hB
    obtain ⟨I, hIC, huI⟩ := C.exists_mem (Finset.mem_univ u)
    refine ⟨I, hIC, fun v hvB ↦ ?_⟩
    obtain ⟨w⟩ := ((SymMat.isConn_iff _).mp (hPConn B hB)).2.preconnected ⟨u, huB⟩ ⟨v, hvB⟩
    have hwalk : ∀ {x y : B}, (M.submat B).supportGraph.Walk x y → x.1 ∈ I → y.1 ∈ I := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x z y hadj _ ih =>
        intro hxI
        obtain ⟨I', hI'C, hzI'⟩ := C.exists_mem (Finset.mem_univ z.1)
        by_cases hII' : I = I'
        · subst hII'; exact ih hzI'
        · exfalso
          have h0 := eq_zero_cross_of_iso_sigmaSum hSubIso hIC hI'C hII' hxI hzI'
          rw [SymMat.supportGraph_adj] at hadj
          change 0 < M.mat x.1 z.1 at hadj
          omega
    exact hwalk w huI
  refine ⟨hRef, ?_⟩
  let liftB : ∀ I : C.parts, (P.restrictTo I.1).parts → P.parts := fun I c ↦
    ⟨(Finset.mem_image.mp c.2).choose.1,
      (Finset.mem_filter.mp (Finset.mem_image.mp c.2).choose.2).1⟩
  have hliftB_eq : ∀ (I : C.parts) (c : (P.restrictTo I.1).parts),
      I.1.attach.filter (fun x ↦ x.1 ∈ (liftB I c).1) = c.1 := fun I c ↦
    (Finset.mem_image.mp c.2).choose_spec.2
  have hliftB_sub : ∀ (I : C.parts) (c : (P.restrictTo I.1).parts), (liftB I c).1 ⊆ I.1 :=
    fun I c ↦ (Finset.mem_filter.mp (Finset.mem_image.mp c.2).choose.2).2
  have hsup_restrict : ∀ (I : C.parts) (x : I.1),
      x ∈ (P.restrictTo I.1).support ↔ x.1 ∈ P.support := by
    intro I x
    rw [PartialPartition.mem_support_iff, PartialPartition.mem_support_iff]
    constructor
    · rintro ⟨c, hc, hxc⟩
      refine ⟨(liftB I ⟨c, hc⟩).1, (liftB I ⟨c, hc⟩).2, ?_⟩
      have hxc' : x ∈ I.1.attach.filter (fun y ↦ y.1 ∈ (liftB I ⟨c, hc⟩).1) :=
        (hliftB_eq I ⟨c, hc⟩).symm ▸ hxc
      exact (Finset.mem_filter.mp hxc').2
    · rintro ⟨B, hBP, hxB⟩
      obtain ⟨I', hI'C, hBI'⟩ := hRef B hBP
      have hII' : I.1 = I' := C.eq_of_mem_parts I.2 hI'C x.2 (hBI' hxB)
      have hBI : B ⊆ I.1 := hII' ▸ hBI'
      refine ⟨I.1.attach.filter (fun y ↦ y.1 ∈ B), ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxB⟩⟩
      exact Finset.mem_image.mpr
        ⟨⟨B, Finset.mem_filter.mpr ⟨hBP, hBI⟩⟩, Finset.mem_attach _ _, rfl⟩
  let toF : BlockQuotVert P → Σ I : C.parts, BlockQuotVert (P.restrictTo I.1) := fun z ↦
    match z with
    | Sum.inl B =>
      let I : C.parts := ⟨(hRef B.1 B.2).choose, (hRef B.1 B.2).choose_spec.1⟩
      let hBI : B.1 ⊆ I.1 := (hRef B.1 B.2).choose_spec.2
      ⟨I, Sum.inl ⟨I.1.attach.filter (fun x ↦ x.1 ∈ B.1),
        Finset.mem_image.mpr
          ⟨⟨B.1, Finset.mem_filter.mpr ⟨B.2, hBI⟩⟩, Finset.mem_attach _ _, rfl⟩⟩⟩
    | Sum.inr x =>
      let I : C.parts := ⟨C.part x.1, C.part_mem.mpr (Finset.mem_univ x.1)⟩
      let hxI : x.1 ∈ I.1 := C.mem_part (Finset.mem_univ x.1)
      ⟨I, Sum.inr ⟨⟨x.1, hxI⟩, fun h ↦ x.2 ((hsup_restrict I ⟨x.1, hxI⟩).mp h)⟩⟩
  let invF : (Σ I : C.parts, BlockQuotVert (P.restrictTo I.1)) → BlockQuotVert P := fun p ↦
    match p.2 with
    | Sum.inl c => Sum.inl (liftB p.1 c)
    | Sum.inr x => Sum.inr ⟨x.1.1, fun h ↦ x.2 ((hsup_restrict p.1 x.1).mpr h)⟩
  have hleft : Function.LeftInverse invF toF := by
    intro z
    cases z with
    | inl B =>
      dsimp only [toF, invF]
      congr 1
      let I : C.parts := ⟨(hRef B.1 B.2).choose, (hRef B.1 B.2).choose_spec.1⟩
      let hBI : B.1 ⊆ I.1 := (hRef B.1 B.2).choose_spec.2
      let c : (P.restrictTo I.1).parts := ⟨I.1.attach.filter (fun x ↦ x.1 ∈ B.1),
        Finset.mem_image.mpr
          ⟨⟨B.1, Finset.mem_filter.mpr ⟨B.2, hBI⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
      obtain ⟨v, hvB⟩ := P.nonempty_of_mem B.1 B.2
      have hvc : (⟨v, hBI hvB⟩ : I.1) ∈ c.1 := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvB⟩
      rw [← hliftB_eq I c, Finset.mem_filter] at hvc
      exact Subtype.ext (P.eq_of_subset_parts (Finset.singleton_nonempty v) (liftB I c).2 B.2
        (Finset.singleton_subset_iff.mpr hvc.2) (Finset.singleton_subset_iff.mpr hvB))
    | inr x => rfl
  have hright : Function.RightInverse invF toF := by
    have hheq : ∀ {I₁ I₂ : C.parts} (hI : I₁ = I₂) (w₁ : BlockQuotVert (P.restrictTo I₁.1))
        (w₂ : BlockQuotVert (P.restrictTo I₂.1)),
        (hI ▸ w₁ : BlockQuotVert (P.restrictTo I₂.1)) = w₂ →
        (⟨I₁, w₁⟩ : Σ I : C.parts, BlockQuotVert (P.restrictTo I.1)) = ⟨I₂, w₂⟩ := by
      intro I₁ I₂ hI w₁ w₂ hw; subst hI; subst hw; rfl
    rintro ⟨I, w⟩
    cases w with
    | inl c =>
      dsimp only [invF, toF]
      have hBI' : (liftB I c).1 ⊆ (hRef (liftB I c).1 (liftB I c).2).choose :=
        (hRef (liftB I c).1 (liftB I c).2).choose_spec.2
      obtain ⟨v, hvB⟩ := P.nonempty_of_mem (liftB I c).1 (liftB I c).2
      have hII' : (⟨(hRef (liftB I c).1 (liftB I c).2).choose,
          (hRef (liftB I c).1 (liftB I c).2).choose_spec.1⟩ : C.parts) = I :=
        Subtype.ext (C.eq_of_mem_parts (hRef (liftB I c).1 (liftB I c).2).choose_spec.1 I.2
          (hBI' hvB) (hliftB_sub I c hvB))
      refine hheq hII' _ _ ?_
      have hcast_inl : ∀ {I₁ I₂ : C.parts} (hI : I₁ = I₂) (d : (P.restrictTo I₁.1).parts),
          (hI ▸ (Sum.inl d : BlockQuotVert (P.restrictTo I₁.1)) :
            BlockQuotVert (P.restrictTo I₂.1)) =
          Sum.inl ⟨(hI ▸ d.1 : Finset I₂.1), by subst hI; exact d.2⟩ := by
        intro I₁ I₂ hI d; subst hI; rfl
      have hcast_set : ∀ {I₁ I₂ : C.parts} (hI : I₁ = I₂) (S : Finset V),
          (hI ▸ (I₁.1.attach.filter fun x ↦ x.1 ∈ S) : Finset I₂.1) =
            I₂.1.attach.filter fun x ↦ x.1 ∈ S := by
        intro I₁ I₂ hI S; subst hI; rfl
      rw [hcast_inl]
      apply congrArg Sum.inl; apply Subtype.ext
      exact (hcast_set hII' (liftB I c).1).trans (hliftB_eq I c)
    | inr x =>
      dsimp only [invF, toF]
      have hI : (⟨C.part x.1.1, C.part_mem.mpr (Finset.mem_univ x.1.1)⟩ : C.parts) = I :=
        Subtype.ext (C.part_eq_of_mem I.2 x.1.2)
      refine hheq hI _ _ ?_
      have hcast_inr : ∀ {I₁ I₂ : C.parts} (h : I₁ = I₂)
          (y : {u : I₁.1 // u ∉ (P.restrictTo I₁.1).support}),
          (h ▸ (Sum.inr y : BlockQuotVert (P.restrictTo I₁.1)) :
            BlockQuotVert (P.restrictTo I₂.1)) =
          Sum.inr ⟨⟨y.1.1, h ▸ y.1.2⟩, by subst h; exact y.2⟩ := by
        intro I₁ I₂ h y; subst h; rfl
      exact hcast_inr hI _
  let eqV : BlockQuotVert P ≃ Σ I : C.parts, BlockQuotVert (P.restrictTo I.1) :=
    ⟨toF, invF, hleft, hright⟩
  have hfiber_mem : ∀ (p : Σ I : C.parts, BlockQuotVert (P.restrictTo I.1)) (u : V),
      u ∈ blockFiber P (invF p) ↔
        ∃ hu : u ∈ p.1.1, (⟨u, hu⟩ : p.1.1) ∈ blockFiber (P.restrictTo p.1.1) p.2 := by
    rintro ⟨I, w⟩ u
    cases w with
    | inl c =>
      simp only [invF, blockFiber_inl, ← hliftB_eq I c, Finset.mem_filter, Finset.mem_attach,
        true_and]
      exact ⟨fun hu ↦ ⟨hliftB_sub I c hu, hu⟩, fun ⟨_, hu⟩ ↦ hu⟩
    | inr x =>
      simp only [invF, blockFiber_inr, Finset.mem_singleton]
      exact ⟨fun h ↦ h ▸ ⟨x.1.2, rfl⟩, fun ⟨_, h⟩ ↦ congrArg Subtype.val h⟩
  refine ⟨({ toEquiv := eqV.symm, map_mat := fun p₁ p₂ ↦ ?_ } :
    MatrixIso (SymMat.sigmaSum fun I : C.parts ↦
        (M.submat I.1).contractBlocks (P.restrictTo I.1))
      (M.contractBlocks P)).symm⟩
  rcases p₁ with ⟨I₁, w₁⟩
  rcases p₂ with ⟨I₂, w₂⟩
  change (SymMat.sigmaSum fun I : C.parts ↦
      (M.submat I.1).contractBlocks (P.restrictTo I.1)).mat ⟨I₁, w₁⟩ ⟨I₂, w₂⟩ =
    (M.contractBlocks P).mat (invF ⟨I₁, w₁⟩) (invF ⟨I₂, w₂⟩)
  by_cases hI : I₁ = I₂
  · subst hI
    rw [SymMat.sigmaSum_mat_same]
    by_cases hw : w₁ = w₂
    · subst hw; simp
    · have hz : invF ⟨I₁, w₁⟩ ≠ invF ⟨I₁, w₂⟩ := fun e ↦
        hw (eq_of_heq (Sigma.mk.inj_iff.mp (eqV.symm.injective e)).2)
      rw [SymMat.contractBlocks_mat_ne _ _ hw, SymMat.contractBlocks_mat_ne M P hz]
      refine Finset.sum_nbij Subtype.val
        (fun u hu ↦ (hfiber_mem ⟨I₁, w₁⟩ u.1).mpr ⟨u.2, hu⟩)
        (fun _ _ _ _ e ↦ Subtype.ext e)
        (fun u hu ↦ by
          obtain ⟨huI, huw⟩ := (hfiber_mem ⟨I₁, w₁⟩ u).mp hu
          exact ⟨⟨u, huI⟩, huw, rfl⟩)
        (fun u _ ↦ ?_)
      refine Finset.sum_nbij Subtype.val
        (fun v hv ↦ (hfiber_mem ⟨I₁, w₂⟩ v.1).mpr ⟨v.2, hv⟩)
        (fun _ _ _ _ e ↦ Subtype.ext e)
        (fun v hv ↦ by
          obtain ⟨hvI, hvw⟩ := (hfiber_mem ⟨I₁, w₂⟩ v).mp hv
          exact ⟨⟨v, hvI⟩, hvw, rfl⟩)
        (fun _ _ ↦ rfl)
  · rw [SymMat.sigmaSum_mat_ne _ hI]
    have hz : invF ⟨I₁, w₁⟩ ≠ invF ⟨I₂, w₂⟩ := fun e ↦
      hI (congrArg Sigma.fst (eqV.symm.injective e))
    rw [SymMat.contractBlocks_mat_ne M P hz]
    symm
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    have huI : u ∈ I₁.1 := ((hfiber_mem ⟨I₁, w₁⟩ u).mp hu).1
    have hvI : v ∈ I₂.1 := ((hfiber_mem ⟨I₂, w₂⟩ v).mp hv).1
    have hneI : I₁.1 ≠ I₂.1 := fun e ↦ hI (Subtype.ext e)
    exact eq_zero_cross_of_iso_sigmaSum hSubIso I₁.2 I₂.2 hneI huI hvI

/-- Lemma 2.2 (`main.tex` lines 1225–1238): compatibility of multi-block contraction with direct
sum `M ⊕ N`. If `P₁ ∈ part(V)` and `P₂ ∈ part(W)`, contracting `P₁ ⊔ P₂` in `M.sum N` is
isomorphic to `(M / P₁).sum (N / P₂)`. -/
def PartialPartition.sum {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (P₁ : PartialPartition (Finset.univ : Finset V))
    (P₂ : PartialPartition (Finset.univ : Finset W)) :
    PartialPartition (Finset.univ : Finset (V ⊕ W)) where
  parts :=
    P₁.parts.image (Finset.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
    P₂.parts.image (Finset.map ⟨Sum.inr, Sum.inr_injective⟩)
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hS := by
    rcases Finset.mem_union.mp hS with h1 | h2
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v, hv⟩ := P₁.nonempty_of_mem B hB
      exact ⟨Sum.inl v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨w, hw⟩ := P₂.nonempty_of_mem C hC
      exact ⟨Sum.inr w, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
  pairwiseDisjoint := fun S₁ hS₁ S₂ hS₂ hne ↦ by
    change Disjoint S₁ S₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_union.mp hS₁ with h1 | h1 <;> rcases Finset.mem_union.mp hS₂ with h2 | h2
    · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_map.mp hz₂
      cases Sum.inl.inj hEq
      have hneB : B₁ ≠ B₂ := fun h ↦ hne (by subst h; rfl)
      exact Finset.disjoint_left.mp (P₁.pairwiseDisjoint hB₁ hB₂ hneB) hu₁ hu₂
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hz₂
      exact Sum.inl_ne_inr hEq.symm
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hz₂
      exact Sum.inl_ne_inr hEq
    · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨w₂, hw₂, hEq⟩ := Finset.mem_map.mp hz₂
      cases Sum.inr.inj hEq
      have hneC : C₁ ≠ C₂ := fun h ↦ hne (by subst h; rfl)
      exact Finset.disjoint_left.mp (P₂.pairwiseDisjoint hC₁ hC₂ hneC) hw₁ hw₂

@[simp]
lemma PartialPartition.sum_parts {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (P₁ : PartialPartition (Finset.univ : Finset V))
    (P₂ : PartialPartition (Finset.univ : Finset W)) :
    (P₁.sum P₂).parts =
      P₁.parts.image (Finset.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
      P₂.parts.image (Finset.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rfl

theorem lemma_2_2_sum_contractBlocks {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (M : SymMat V) (N : SymMat W)
    (P₁ : PartialPartition (Finset.univ : Finset V))
    (P₂ : PartialPartition (Finset.univ : Finset W)) :
    Nonempty (MatrixIso ((M.sum N).contractBlocks (P₁.sum P₂))
      ((M.contractBlocks P₁).sum (N.contractBlocks P₂))) := by
  let inlS : Finset V → Finset (V ⊕ W) := Finset.map ⟨Sum.inl, Sum.inl_injective⟩
  let inrS : Finset W → Finset (V ⊕ W) := Finset.map ⟨Sum.inr, Sum.inr_injective⟩
  have hinl_inj : Function.Injective inlS := fun s t h ↦ by
    ext x; simpa [inlS] using Finset.ext_iff.mp h (Sum.inl x)
  have hinr_inj : Function.Injective inrS := fun s t h ↦ by
    ext y; simpa [inrS] using Finset.ext_iff.mp h (Sum.inr y)
  have hdisj : Disjoint (P₁.parts.image inlS) (P₂.parts.image inrS) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨C, _, hEq⟩ := Finset.mem_image.mp h2
    obtain ⟨v, hv⟩ := P₁.nonempty_of_mem B hB
    have hm : Sum.inl v ∈ inrS C := hEq ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
    obtain ⟨_, _, hw⟩ := Finset.mem_map.mp hm
    exact Sum.inl_ne_inr hw.symm
  have hsup_inl : ∀ v : V, Sum.inl v ∈ (P₁.sum P₂).support ↔ v ∈ P₁.support := by
    intro v
    rw [PartialPartition.mem_support_iff, PartialPartition.mem_support_iff]
    simp only [PartialPartition.sum_parts, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨_, (⟨B, hB, rfl⟩ | ⟨C, _, rfl⟩), hv⟩
      · obtain ⟨u, hu, huEq⟩ := Finset.mem_map.mp hv
        exact ⟨B, hB, Sum.inl.inj huEq ▸ hu⟩
      · obtain ⟨_, _, hw⟩ := Finset.mem_map.mp hv
        exact (Sum.inl_ne_inr hw.symm).elim
    · rintro ⟨B, hB, hv⟩
      exact ⟨inlS B, Or.inl ⟨B, hB, rfl⟩, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
  have hsup_inr : ∀ w : W, Sum.inr w ∈ (P₁.sum P₂).support ↔ w ∈ P₂.support := by
    intro w
    rw [PartialPartition.mem_support_iff, PartialPartition.mem_support_iff]
    simp only [PartialPartition.sum_parts, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨_, (⟨B, _, rfl⟩ | ⟨C, hC, rfl⟩), hw⟩
      · obtain ⟨_, _, hv⟩ := Finset.mem_map.mp hw
        exact (Sum.inl_ne_inr hv).elim
      · obtain ⟨u, hu, huEq⟩ := Finset.mem_map.mp hw
        exact ⟨C, hC, Sum.inr.inj huEq ▸ hu⟩
    · rintro ⟨C, hC, hw⟩
      exact ⟨inrS C, Or.inr ⟨C, hC, rfl⟩, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
  let invF : BlockQuotVert P₁ ⊕ BlockQuotVert P₂ → BlockQuotVert (P₁.sum P₂) := fun z ↦
    match z with
    | Sum.inl (Sum.inl B) =>
      Sum.inl ⟨inlS B.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩)⟩
    | Sum.inl (Sum.inr x) =>
      Sum.inr ⟨Sum.inl x.1, fun h ↦ x.2 ((hsup_inl x.1).mp h)⟩
    | Sum.inr (Sum.inl C) =>
      Sum.inl ⟨inrS C.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨C.1, C.2, rfl⟩)⟩
    | Sum.inr (Sum.inr y) =>
      Sum.inr ⟨Sum.inr y.1, fun h ↦ y.2 ((hsup_inr y.1).mp h)⟩
  let toF : BlockQuotVert (P₁.sum P₂) → BlockQuotVert P₁ ⊕ BlockQuotVert P₂ := fun z ↦
    match z with
    | Sum.inl S =>
      if hL : S.1 ∈ P₁.parts.image inlS then
        Sum.inl (Sum.inl ⟨(Finset.mem_image.mp hL).choose, (Finset.mem_image.mp hL).choose_spec.1⟩)
      else
        have hR : S.1 ∈ P₂.parts.image inrS := (Finset.mem_union.mp S.2).resolve_left hL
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
          · have hR : S.1 ∈ P₂.parts.image inrS := (Finset.mem_union.mp S.2).resolve_left hL
            simp only [hL, ↓reduceDIte, invF]
            exact congrArg Sum.inl (Subtype.ext (Finset.mem_image.mp hR).choose_spec.2)
        | inr x =>
          rcases x with ⟨v | w, hx⟩ <;> rfl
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
  refine ⟨({ toEquiv := eqV.symm, map_mat := fun z₁ z₂ ↦ ?_ } :
    MatrixIso ((M.contractBlocks P₁).sum (N.contractBlocks P₂))
      ((M.sum N).contractBlocks (P₁.sum P₂))).symm⟩
  have hfiberL : ∀ a : BlockQuotVert P₁,
      blockFiber (P₁.sum P₂) (invF (Sum.inl a)) =
        (blockFiber P₁ a).map ⟨Sum.inl, Sum.inl_injective⟩ := fun a ↦ by
    cases a <;> ext z <;> simp [invF, inlS, eq_comm]
  have hfiberR : ∀ b : BlockQuotVert P₂,
      blockFiber (P₁.sum P₂) (invF (Sum.inr b)) =
        (blockFiber P₂ b).map ⟨Sum.inr, Sum.inr_injective⟩ := fun b ↦ by
    cases b <;> ext z <;> simp [invF, inrS, eq_comm]
  cases z₁ with
  | inl a₁ =>
    cases z₂ with
    | inl a₂ =>
      change (M.contractBlocks P₁).mat a₁ a₂ =
        ((M.sum N).contractBlocks (P₁.sum P₂)).mat (invF (Sum.inl a₁)) (invF (Sum.inl a₂))
      by_cases h : a₁ = a₂
      · subst h; simp
      · have h' : invF (Sum.inl a₁) ≠ invF (Sum.inl a₂) := fun e ↦
          h (Sum.inl.inj (eqV.symm.injective e))
        rw [SymMat.contractBlocks_mat_ne M P₁ h,
          SymMat.contractBlocks_mat_ne (M.sum N) (P₁.sum P₂) h', hfiberL, hfiberL, Finset.sum_map]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_map]; rfl
    | inr b₂ =>
      change 0 = ((M.sum N).contractBlocks (P₁.sum P₂)).mat (invF (Sum.inl a₁)) (invF (Sum.inr b₂))
      have h' : invF (Sum.inl a₁) ≠ invF (Sum.inr b₂) := fun e ↦
        Sum.inl_ne_inr (eqV.symm.injective e)
      rw [SymMat.contractBlocks_mat_ne (M.sum N) (P₁.sum P₂) h', hfiberL, hfiberR, Finset.sum_map]
      symm
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Finset.sum_map]; exact Finset.sum_eq_zero fun _ _ ↦ rfl
  | inr b₁ =>
    cases z₂ with
    | inl a₂ =>
      change 0 = ((M.sum N).contractBlocks (P₁.sum P₂)).mat (invF (Sum.inr b₁)) (invF (Sum.inl a₂))
      have h' : invF (Sum.inr b₁) ≠ invF (Sum.inl a₂) := fun e ↦
        Sum.inr_ne_inl (eqV.symm.injective e)
      rw [SymMat.contractBlocks_mat_ne (M.sum N) (P₁.sum P₂) h', hfiberR, hfiberL, Finset.sum_map]
      symm
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Finset.sum_map]; exact Finset.sum_eq_zero fun _ _ ↦ rfl
    | inr b₂ =>
      change (N.contractBlocks P₂).mat b₁ b₂ =
        ((M.sum N).contractBlocks (P₁.sum P₂)).mat (invF (Sum.inr b₁)) (invF (Sum.inr b₂))
      by_cases h : b₁ = b₂
      · subst h; simp
      · have h' : invF (Sum.inr b₁) ≠ invF (Sum.inr b₂) := fun e ↦
          h (Sum.inr.inj (eqV.symm.injective e))
        rw [SymMat.contractBlocks_mat_ne N P₂ h,
          SymMat.contractBlocks_mat_ne (M.sum N) (P₁.sum P₂) h', hfiberR, hfiberR, Finset.sum_map]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_map]; rfl

/-! ### Propositions 2.6, 2.7, 2.8 and Corollaries 2.6, 2.7 (Iterated Contractions) -/

/-- Proposition 2.6 (`main.tex` lines 1260–1321): if `P ∈ part(V)` has `P.support ⊆ K`, letting
`J = {B* | B ∈ P} ∪ (K \ P.support)` in `BlockQuotVert P`, then:
1. `(M / (M_B))_J ≃ M_K / (M_B)`,
2. `(M / (M_B)) / (M / (M_B))_J ≃ M / M_K`, and
3. if every `M_B` (`B ∈ P.parts`) is connected and `J` is nontrivial, then `(M / (M_B))_J` is
   connected iff `M_K` is connected. -/
theorem prop_2_6_contractBlocks_submat_and_quot {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    {K : Finset V} (hPK : P.support ⊆ K) :
    let J : Finset (BlockQuotVert P) :=
      Finset.univ.filter fun z ↦ blockFiber P z ⊆ K
    Nonempty (MatrixIso ((M.contractBlocks P).submat J)
        ((M.submat K).contractBlocks (P.restrictTo K))) ∧
    Nonempty (MatrixIso ((M.contractBlocks P).contractSingle J) (M.contractSingle K)) ∧
    ((∀ B ∈ P.parts, (M.submat B).IsConn) → Nontrivial J →
      (((M.contractBlocks P).submat J).IsConn ↔ (M.submat K).IsConn)) := by
  intro J
  have hBsub : ∀ B ∈ P.parts, B ⊆ K := fun B hB x hx ↦
    hPK (P.mem_support_iff.mpr ⟨B, hB, hx⟩)
  let liftB : (P.restrictTo K).parts → P.parts := fun c ↦
    ⟨(Finset.mem_image.mp c.2).choose.1,
      (Finset.mem_filter.mp (Finset.mem_image.mp c.2).choose.2).1⟩
  have hliftB_eq : ∀ c : (P.restrictTo K).parts,
      K.attach.filter (fun x ↦ x.1 ∈ (liftB c).1) = c.1 := fun c ↦
    (Finset.mem_image.mp c.2).choose_spec.2
  have hsupK : ∀ x : K, x ∈ (P.restrictTo K).support ↔ x.1 ∈ P.support := by
    intro x
    rw [PartialPartition.mem_support_iff, PartialPartition.mem_support_iff]
    constructor
    · rintro ⟨c, hc, hxc⟩
      refine ⟨(liftB ⟨c, hc⟩).1, (liftB ⟨c, hc⟩).2, ?_⟩
      have hxc' : x ∈ K.attach.filter (fun y ↦ y.1 ∈ (liftB ⟨c, hc⟩).1) :=
        (hliftB_eq ⟨c, hc⟩).symm ▸ hxc
      exact (Finset.mem_filter.mp hxc').2
    · rintro ⟨B, hBP, hxB⟩
      refine ⟨K.attach.filter (fun y ↦ y.1 ∈ B), ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxB⟩⟩
      exact Finset.mem_image.mpr
        ⟨⟨B, Finset.mem_filter.mpr ⟨hBP, hBsub B hBP⟩⟩, Finset.mem_attach _ _, rfl⟩
  let toF : J → BlockQuotVert (P.restrictTo K) := fun z ↦
    match h : z.1 with
    | Sum.inl B =>
      Sum.inl ⟨K.attach.filter (fun x ↦ x.1 ∈ B.1),
        Finset.mem_image.mpr
          ⟨⟨B.1, Finset.mem_filter.mpr ⟨B.2, hBsub B.1 B.2⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
    | Sum.inr x =>
      have hxK : x.1 ∈ K := by
        have hsub := (Finset.mem_filter.mp z.2).2
        rw [h, blockFiber_inr] at hsub
        exact Finset.singleton_subset_iff.mp hsub
      Sum.inr ⟨⟨x.1, hxK⟩, fun hm ↦ x.2 ((hsupK ⟨x.1, hxK⟩).mp hm)⟩
  let invF : BlockQuotVert (P.restrictTo K) → J := fun w ↦
    match w with
    | Sum.inl c =>
      ⟨Sum.inl (liftB c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [blockFiber_inl]; exact hBsub _ (liftB c).2⟩⟩
    | Sum.inr x =>
      ⟨Sum.inr ⟨x.1.1, fun hm ↦ x.2 ((hsupK x.1).mpr hm)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [blockFiber_inr]; exact Finset.singleton_subset_iff.mpr x.1.2⟩⟩
  let e1 : J ≃ BlockQuotVert (P.restrictTo K) :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨z, hz⟩ ↦ by
        cases z with
        | inl B =>
          dsimp only [toF, invF]
          apply Subtype.ext; apply congrArg Sum.inl
          let c : (P.restrictTo K).parts := ⟨K.attach.filter (fun x ↦ x.1 ∈ B.1),
            Finset.mem_image.mpr
              ⟨⟨B.1, Finset.mem_filter.mpr ⟨B.2, hBsub B.1 B.2⟩⟩, Finset.mem_attach _ _, rfl⟩⟩
          obtain ⟨v, hvB⟩ := P.nonempty_of_mem B.1 B.2
          have hvc : (⟨v, hBsub B.1 B.2 hvB⟩ : K) ∈ c.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvB⟩
          rw [← hliftB_eq c, Finset.mem_filter] at hvc
          exact Subtype.ext (P.eq_of_subset_parts (Finset.singleton_nonempty v) (liftB c).2 B.2
            (Finset.singleton_subset_iff.mpr hvc.2) (Finset.singleton_subset_iff.mpr hvB))
        | inr x => rfl
      right_inv := fun w ↦ by
        cases w with
        | inl c =>
          dsimp only [invF, toF]
          exact congrArg Sum.inl (Subtype.ext (hliftB_eq c))
        | inr x => rfl }
  have hmem_J : ∀ z : BlockQuotVert P, z ∈ J ↔ blockFiber P z ⊆ K := fun z ↦ by
    simp [J]
  have hfiber1 : ∀ (w : BlockQuotVert (P.restrictTo K)) (u : V),
      u ∈ blockFiber P (invF w).1 ↔
        ∃ hu : u ∈ K, (⟨u, hu⟩ : K) ∈ blockFiber (P.restrictTo K) w := by
    intro w u
    cases w with
    | inl c =>
      simp only [invF, blockFiber_inl, ← hliftB_eq c, Finset.mem_filter, Finset.mem_attach,
        true_and]
      exact ⟨fun hu ↦ ⟨hBsub _ (liftB c).2 hu, hu⟩, fun ⟨_, hu⟩ ↦ hu⟩
    | inr x =>
      simp only [invF, blockFiber_inr, Finset.mem_singleton]
      exact ⟨fun h ↦ h ▸ ⟨x.1.2, rfl⟩, fun ⟨_, h⟩ ↦ congrArg Subtype.val h⟩
  have hIso1 : Nonempty (MatrixIso ((M.contractBlocks P).submat J)
      ((M.submat K).contractBlocks (P.restrictTo K))) := by
    refine ⟨({ toEquiv := e1.symm, map_mat := fun w₁ w₂ ↦ ?_ } :
      MatrixIso ((M.submat K).contractBlocks (P.restrictTo K))
        ((M.contractBlocks P).submat J)).symm⟩
    change ((M.submat K).contractBlocks (P.restrictTo K)).mat w₁ w₂ =
      (M.contractBlocks P).mat (invF w₁).1 (invF w₂).1
    by_cases h : w₁ = w₂
    · subst h; simp
    · have h' : (invF w₁).1 ≠ (invF w₂).1 := fun e ↦ h (e1.symm.injective (Subtype.ext e))
      rw [SymMat.contractBlocks_mat_ne _ _ h, SymMat.contractBlocks_mat_ne _ _ h']
      refine Finset.sum_nbij Subtype.val
        (fun u hu ↦ (hfiber1 w₁ u.1).mpr ⟨u.2, hu⟩)
        (fun _ _ _ _ e ↦ Subtype.ext e)
        (fun u hu ↦ by
          obtain ⟨huK, huw⟩ := (hfiber1 w₁ u).mp hu
          exact ⟨⟨u, huK⟩, huw, rfl⟩)
        (fun u _ ↦ ?_)
      refine Finset.sum_nbij Subtype.val
        (fun v hv ↦ (hfiber1 w₂ v.1).mpr ⟨v.2, hv⟩)
        (fun _ _ _ _ e ↦ Subtype.ext e)
        (fun v hv ↦ by
          obtain ⟨hvK, hvw⟩ := (hfiber1 w₂ v).mp hv
          exact ⟨⟨v, hvK⟩, hvw, rfl⟩)
        (fun _ _ ↦ rfl)
  refine ⟨hIso1, ?_, ?_⟩
  · have hnotJ : ∀ z : BlockQuotVert P, z ∉ J ↔ ∃ (x : {v : V // v ∉ K}),
        z = Sum.inr ⟨x.1, fun hm ↦ x.2 (hPK hm)⟩ := by
      intro z
      rw [hmem_J]
      cases z with
      | inl B =>
        simp only [blockFiber_inl, hBsub B.1 B.2, not_true_eq_false, false_iff, not_exists]
        intro x; exact Sum.inl_ne_inr
      | inr x =>
        simp only [blockFiber_inr, Finset.singleton_subset_iff]
        constructor
        · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
        · rintro ⟨y, hy⟩; cases Sum.inr.inj hy; exact y.2
    let e2 : SingleQuotVert J ≃ SingleQuotVert K :=
      Equiv.sumCongr (Equiv.refl Unit)
        { toFun := fun z ↦
            ⟨(hnotJ z.1).mp z.2 |>.choose.1, (hnotJ z.1).mp z.2 |>.choose.2⟩
          invFun := fun x ↦
            ⟨Sum.inr ⟨x.1, fun hm ↦ x.2 (hPK hm)⟩,
              (hnotJ _).mpr ⟨x, rfl⟩⟩
          left_inv := fun z ↦ Subtype.ext ((hnotJ z.1).mp z.2 |>.choose_spec).symm
          right_inv := fun x ↦ by
            apply Subtype.ext
            have hs := ((hnotJ (Sum.inr ⟨x.1, fun hm ↦ x.2 (hPK hm)⟩)).mp
              ((hnotJ _).mpr ⟨x, rfl⟩)).choose_spec
            exact (congrArg Subtype.val (Sum.inr.inj hs)).symm }
    have hsumJ : ∀ y : {v : V // v ∉ K},
        (∑ z ∈ J, (M.contractBlocks P).mat z (Sum.inr ⟨y.1, fun hm ↦ y.2 (hPK hm)⟩)) =
          ∑ u ∈ K, M.mat u y.1 := by
      intro y
      let y' : {v : V // v ∉ P.support} := ⟨y.1, fun hm ↦ y.2 (hPK hm)⟩
      have hne : ∀ z ∈ J, z ≠ Sum.inr y' := by
        intro z hz hEq
        subst hEq
        have hsub := (hmem_J (Sum.inr y')).mp hz
        rw [blockFiber_inr] at hsub
        exact y.2 (Finset.singleton_subset_iff.mp hsub)
      calc (∑ z ∈ J, (M.contractBlocks P).mat z (Sum.inr y'))
          _ = ∑ z ∈ J, ∑ u ∈ blockFiber P z, M.mat u y.1 := by
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            rw [SymMat.contractBlocks_mat_ne M P (hne z hz)]
            simp [y']
          _ = ∑ z : BlockQuotVert P, ∑ u ∈ blockFiber P z, if u ∈ K then M.mat u y.1 else 0 := by
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            · refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun u hu ↦ ?_
              have huK : u ∈ K := ((hmem_J z).mp hz) hu
              simp [huK]
            · intro z _ hzJ
              refine Finset.sum_eq_zero fun u hu ↦ ?_
              obtain ⟨x, rfl⟩ := (hnotJ z).mp hzJ
              rw [blockFiber_inr] at hu
              have hux : u = x.1 := Finset.mem_singleton.mp hu
              subst hux; simp [x.2]
          _ = ∑ u : V, if u ∈ K then M.mat u y.1 else 0 := sum_blockFiber P _
          _ = ∑ u ∈ K, M.mat u y.1 := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
    refine ⟨({ toEquiv := e2.symm, map_mat := fun w₁ w₂ ↦ ?_ } :
      MatrixIso (M.contractSingle K) ((M.contractBlocks P).contractSingle J)).symm⟩
    rcases w₁ with u₁ | x <;> rcases w₂ with u₂ | y
    · rw [Subsingleton.elim u₁ (), Subsingleton.elim u₂ ()]
      simp [e2]
    · rw [Subsingleton.elim u₁ ()]
      simp only [e2, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
        Equiv.refl_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk,
        SymMat.contractSingle_mat_inl_inr]
      exact (hsumJ y).symm
    · rw [Subsingleton.elim u₂ ()]
      simp only [e2, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
        Equiv.refl_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_fn_symm_mk,
        SymMat.contractSingle_mat_inr_inl]
      calc (∑ u ∈ K, M.mat x.1 u)
          _ = ∑ u ∈ K, M.mat u x.1 := Finset.sum_congr rfl fun u _ ↦ M.mat_symm u x.1
          _ = ∑ z ∈ J, (M.contractBlocks P).mat z (Sum.inr ⟨x.1, fun hm ↦ x.2 (hPK hm)⟩) :=
            (hsumJ x).symm
          _ = ∑ z ∈ J, (M.contractBlocks P).mat (Sum.inr ⟨x.1, fun hm ↦ x.2 (hPK hm)⟩) z :=
            Finset.sum_congr rfl fun z _ ↦ (M.contractBlocks P).mat_symm _ z
    · simp only [e2, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.coe_fn_symm_mk,
        SymMat.contractSingle_mat_inr_inr, SymMat.contractBlocks_mat_inr_inr]
  · intro hPConn hntJ
    obtain ⟨eIso1⟩ := hIso1
    have hntQ : Nontrivial (BlockQuotVert (P.restrictTo K)) :=
      eIso1.toEquiv.nontrivial_congr.mp hntJ
    have hPrest : ∀ c ∈ (P.restrictTo K).parts, ((M.submat K).submat c).IsConn := by
      intro c hc
      have hce : K.attach.filter (fun x ↦ x.1 ∈ (liftB ⟨c, hc⟩).1) = c := hliftB_eq ⟨c, hc⟩
      rw [← hce]
      exact (SymMat.submatNestedIso (hBsub _ (liftB ⟨c, hc⟩).2) M).isConn_iff.mpr
        (hPConn _ (liftB ⟨c, hc⟩).2)
    exact eIso1.isConn_iff.trans
      (prop_2_5_contractBlocks_isConn_iff (M.submat K) (P.restrictTo K) hPrest hntQ)

/-- Companion connectivity biconditional for Proposition 2.6 (`main.tex` lines 1288–1291) when
`P.parts ≠ {K}`: if every `M_B` (`B ∈ P.parts`) is connected and `P.parts ≠ {K}`, then
`(M / (M_B))_J` is connected iff `M_K` is connected. -/
theorem prop_2_6_contractBlocks_submat_isConn_iff_of_parts_ne {V : Type*} [Fintype V]
    [DecidableEq V] (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    {K : Finset V} (hPK : P.support ⊆ K)
    (hPConn : ∀ B ∈ P.parts, (M.submat B).IsConn) (hPne : P.parts ≠ {K}) :
    let J : Finset (BlockQuotVert P) :=
      Finset.univ.filter fun z ↦ blockFiber P z ⊆ K
    ((M.contractBlocks P).submat J).IsConn ↔ (M.submat K).IsConn := by
  intro J
  have hBsub : ∀ B ∈ P.parts, B ⊆ K := fun B hB x hx ↦
    hPK (P.mem_support_iff.mpr ⟨B, hB, hx⟩)
  by_cases hntK : Nontrivial K
  · have h26 := prop_2_6_contractBlocks_submat_and_quot M P hPK
    obtain ⟨eIso1⟩ := h26.1
    have hntQ : Nontrivial (BlockQuotVert (P.restrictTo K)) := by
      by_contra hnot
      have : Subsingleton (BlockQuotVert (P.restrictTo K)) :=
        not_nontrivial_iff_subsingleton.mp hnot
      have hmemSup : ∀ x : K, x ∈ (P.restrictTo K).support := by
        intro x
        by_contra hx
        obtain ⟨y, hyx⟩ := @exists_ne _ hntK x
        by_cases hy : y ∈ (P.restrictTo K).support
        · obtain ⟨c, hc, _⟩ := (P.restrictTo K).mem_support_iff.mp hy
          exact Sum.inl_ne_inr (Subsingleton.elim (Sum.inl ⟨c, hc⟩)
            (Sum.inr ⟨x, hx⟩ : BlockQuotVert (P.restrictTo K)))
        · exact hyx (congrArg Subtype.val (Sum.inr.inj
            (Subsingleton.elim (Sum.inr ⟨y, hy⟩ : BlockQuotVert (P.restrictTo K))
              (Sum.inr ⟨x, hx⟩))))
      obtain ⟨k₀⟩ := hntK.to_nonempty
      obtain ⟨c₀, hc₀, _⟩ := (P.restrictTo K).mem_support_iff.mp (hmemSup k₀)
      obtain ⟨⟨B₀, hB₀⟩, _, hB₀_eq⟩ := Finset.mem_image.mp hc₀
      obtain ⟨hB₀P, hB₀K⟩ := Finset.mem_filter.mp hB₀
      have hB₀_eq_K : B₀ = K := by
        refine Finset.Subset.antisymm hB₀K fun v hv ↦ ?_
        obtain ⟨c, hc, hvc⟩ := (P.restrictTo K).mem_support_iff.mp (hmemSup ⟨v, hv⟩)
        have hcc₀ : c = c₀ := congrArg Subtype.val (Sum.inl.inj
          (Subsingleton.elim (Sum.inl ⟨c, hc⟩ : BlockQuotVert (P.restrictTo K))
            (Sum.inl ⟨c₀, hc₀⟩)))
        have hv_filt : (⟨v, hv⟩ : K) ∈ K.attach.filter fun x ↦ x.1 ∈ B₀ := by
          rwa [hB₀_eq, ← hcc₀]
        exact (Finset.mem_filter.mp hv_filt).2
      have hKP : K ∈ P.parts := by rwa [← hB₀_eq_K]
      apply hPne
      ext B
      rw [Finset.mem_singleton]
      constructor
      · intro hBP
        obtain ⟨v, hvB⟩ := P.nonempty_of_mem B hBP
        exact P.eq_of_subset_parts (Finset.singleton_nonempty v) hBP hKP
          (Finset.singleton_subset_iff.mpr hvB)
          (Finset.singleton_subset_iff.mpr (hBsub B hBP hvB))
      · rintro rfl
        exact hKP
    exact h26.2.2 hPConn (eIso1.toEquiv.nontrivial_congr.mpr hntQ)
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hntK
    have hPempty : P.parts = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro B hB
      obtain ⟨a, b, hab⟩ := (hPConn B hB).nontrivial
      exact hntK ⟨⟨⟨a.1, hBsub B hB a.2⟩, ⟨b.1, hBsub B hB b.2⟩,
        fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : K → V) h))⟩⟩
    have hSubJ : Subsingleton J := by
      refine ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ?_⟩
      apply Subtype.ext
      cases z₁ with
      | inl B => exact (Finset.notMem_empty B.1 (hPempty ▸ B.2)).elim
      | inr x₁ =>
        cases z₂ with
        | inl B => exact (Finset.notMem_empty B.1 (hPempty ▸ B.2)).elim
        | inr x₂ =>
          have hx₁ : x₁.1 ∈ K := by
            have hsub := (Finset.mem_filter.mp hz₁).2
            rw [blockFiber_inr] at hsub
            exact Finset.singleton_subset_iff.mp hsub
          have hx₂ : x₂.1 ∈ K := by
            have hsub := (Finset.mem_filter.mp hz₂).2
            rw [blockFiber_inr] at hsub
            exact Finset.singleton_subset_iff.mp hsub
          have hEq : (⟨x₁.1, hx₁⟩ : K) = ⟨x₂.1, hx₂⟩ := Subsingleton.elim _ _
          exact congrArg Sum.inr (Subtype.ext (congrArg (Subtype.val : K → V) hEq))
    exact ⟨fun h ↦ (not_nontrivial_iff_subsingleton.mpr hSubJ h.nontrivial).elim,
      fun h ↦ (hntK h.nontrivial).elim⟩


end Papers.arxiv_2309_05009
