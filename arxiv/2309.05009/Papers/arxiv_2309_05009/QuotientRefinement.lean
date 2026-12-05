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

public import Papers.arxiv_2309_05009.QuotientDecomp

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Iterated Contraction Refinements and Admissible Quotients

Formalizes the iterated multi-block contraction refinement correspondence (Propositions 2.7 and
2.8), admissible families of connected blocks (`SymMat.IsAdm`, `SymMat.contractAdm`, Corollary
2.5), and Corollaries 2.6 and 2.7 in Section 2.2 of Zhou Mai (`arXiv:2309.05009v1`).

## Main declarations

- `Papers.arxiv_2309_05009.PartialPartition.quotientBlocks`, `PartialPartition.liftBlocks`:
  pushforward and pullback between refinements `P ⪯ Q` and partial partitions on `BlockQuotVert P`.
- `Papers.arxiv_2309_05009.prop_2_7_refinement_forward` and `prop_2_8_refinement_converse`:
  Propositions 2.7 and 2.8.
- `Papers.arxiv_2309_05009.SymMat.IsAdm`, `SymMat.contractAdm`, `SymMat.contractAdmClass`,
  `SymMat.cor_2_5_sum_contractAdm`, `ExtSymMat.contractAdm`: admissible contractions and
  Corollary 2.5.
- `Papers.arxiv_2309_05009.cor_2_6_nested_subset_forward` and `cor_2_7_nested_subset_converse`:
  Corollaries 2.6 and 2.7.

## Source correspondence

Formalizes Section 2.2 (Corollary 2.5, Propositions 2.7–2.8, Corollaries 2.6–2.7, and Equations
(2.11)–(2.12)) of Zhou Mai, *Dual of the Hopf Algebra Consisting of the Adjacency Matrices*,
`arXiv:2309.05009v1` (`main.tex`, lines 1242–1255 and 1323–1621).

## Formalization Notes

1. Proposition 2.8 (`main.tex`:1438) writes `I_i ∩ J' = ∅` instead of `i* ∉ ⋃_j J_j`; since
   `I_i ⊆ I` and `J' ⊆ [m] \ I`, `I_i ∩ J' = ∅` holds for every `i`, contradicting the partition
   condition. Formalized with `B* ∉ R.support` in `PartialPartition.liftBlocks` (counterexample in
   `ErrataQuotient.lean`).
2. Corollary 2.7 (`main.tex`:1566–1573) writes `K = I ∪ (J ∩ [m])` and takes connected components
   of `M_K`, which merges `I_i` and `J_j` whenever an edge connects `I_i` (`i* ∉ J`) to `J_j'`;
   proved under the sharp no-cross-edges hypothesis in `cor_2_7_nested_subset_converse`
   (counterexample in `ErrataQuotient.lean`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-- Given `P, Q ∈ part(V)` with `P.Refines Q`, push `Q` forward to a partial partition `Q / P` of
`BlockQuotVert P`: each block `C ∈ Q.parts` with `C ∉ P.parts` (or every `C ∈ Q.parts` if
`includeUnchanged = true`) becomes `{z : BlockQuotVert P | blockFiber P z ⊆ C}`. -/
def PartialPartition.quotientBlocks {V : Type*} [Fintype V] [DecidableEq V]
    (P Q : PartialPartition (Finset.univ : Finset V)) (hPQ : P.Refines Q) :
    PartialPartition (Finset.univ : Finset (BlockQuotVert P)) where
  parts := (Q.parts.filter fun C ↦ C ∉ P.parts).image fun C ↦
    Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hJ := by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hCQ, _⟩ := Finset.mem_filter.mp hC
    obtain ⟨v, hvC⟩ := Q.nonempty_of_mem C hCQ
    refine ⟨blockProj P v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    by_cases hv : v ∈ P.support
    · rw [blockProj_of_mem_support P hv, blockFiber_inl]
      set B := (P.mem_support_iff.mp hv).choose
      have hBP : B ∈ P.parts := (P.mem_support_iff.mp hv).choose_spec.1
      have hvB : v ∈ B := (P.mem_support_iff.mp hv).choose_spec.2
      obtain ⟨C', hC'Q, hBC'⟩ := (PartialPartition.refines_iff P Q).mp hPQ B hBP
      have hCC' : C = C' := Q.eq_of_subset_parts (Finset.singleton_nonempty v) hCQ hC'Q
        (Finset.singleton_subset_iff.mpr hvC) (Finset.singleton_subset_iff.mpr (hBC' hvB))
      exact hCC' ▸ hBC'
    · rw [blockProj_of_notMem_support P hv, blockFiber_inr]; simp [hvC]
  pairwiseDisjoint := fun J₁ hJ₁ J₂ hJ₂ hne ↦ by
    obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hJ₁
    obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hJ₂
    have hneC : C₁ ≠ C₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨v, hv⟩ := blockFiber_nonempty P z
    exact Finset.disjoint_left.mp
      (Q.pairwiseDisjoint (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hneC)
      ((Finset.mem_filter.mp hz₁).2 hv) ((Finset.mem_filter.mp hz₂).2 hv)

@[simp]
lemma PartialPartition.quotientBlocks_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P Q : PartialPartition (Finset.univ : Finset V)) (hPQ : P.Refines Q) :
    (P.quotientBlocks Q hPQ).parts =
      (Q.parts.filter fun C ↦ C ∉ P.parts).image fun C ↦
        Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C := by
  rfl

/-- Pull back a partial partition `R ∈ part(BlockQuotVert P)` to a coarser partial partition
`P.liftBlocks R ∈ part(V)` refining `P`: keeps untouched `B ∈ P.parts` (`Sum.inl B ∉ R.support`)
and replaces each `J ∈ R.parts` by `⋃_{z ∈ J} blockFiber P z` (`main.tex` Prop. 2.8, repaired with
`B* ∉ R.support`). -/
def PartialPartition.liftBlocks {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P))) :
    PartialPartition (Finset.univ : Finset V) where
  parts :=
    (P.parts.filter fun B ↦ ¬ ∃ hB : B ∈ P.parts, Sum.inl ⟨B, hB⟩ ∈ R.support) ∪
    (R.parts.image fun J ↦ J.biUnion (blockFiber P))
  subset_base _ _ := Finset.subset_univ _
  nonempty_of_mem _ hC := by
    rcases Finset.mem_union.mp hC with h1 | h2
    · exact P.nonempty_of_mem _ (Finset.mem_filter.mp h1).1
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨z, hzJ⟩ := R.nonempty_of_mem J hJ
      obtain ⟨v, hv⟩ := blockFiber_nonempty P z
      exact ⟨v, Finset.mem_biUnion.mpr ⟨z, hzJ, hv⟩⟩
  pairwiseDisjoint := fun C₁ hC₁ C₂ hC₂ hne ↦ by
    change Disjoint C₁ C₂
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_union.mp hC₁ with h1 | h1 <;> rcases Finset.mem_union.mp hC₂ with h2 | h2
    · exact Finset.disjoint_left.mp
        (P.pairwiseDisjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne) hv₁ hv₂
    · obtain ⟨hBP, hnot⟩ := Finset.mem_filter.mp h1
      obtain ⟨J, hJR, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨z, hzJ, hvz⟩ := Finset.mem_biUnion.mp hv₂
      have hzEq : z = Sum.inl ⟨C₁, hBP⟩ := by
        rw [← (mem_blockFiber_iff P v z).mp hvz,
          (mem_blockFiber_iff P v (Sum.inl ⟨C₁, hBP⟩)).mp (by rwa [blockFiber_inl])]
      subst hzEq
      exact hnot ⟨hBP, R.mem_support_iff.mpr ⟨J, hJR, hzJ⟩⟩
    · obtain ⟨J, hJR, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨hBP, hnot⟩ := Finset.mem_filter.mp h2
      obtain ⟨z, hzJ, hvz⟩ := Finset.mem_biUnion.mp hv₁
      have hzEq : z = Sum.inl ⟨C₂, hBP⟩ := by
        rw [← (mem_blockFiber_iff P v z).mp hvz,
          (mem_blockFiber_iff P v (Sum.inl ⟨C₂, hBP⟩)).mp (by rwa [blockFiber_inl])]
      subst hzEq
      exact hnot ⟨hBP, R.mem_support_iff.mpr ⟨J, hJR, hzJ⟩⟩
    · obtain ⟨J₁, hJ₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨J₂, hJ₂, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨z₁, hz₁, hv₁'⟩ := Finset.mem_biUnion.mp hv₁
      obtain ⟨z₂, hz₂, hv₂'⟩ := Finset.mem_biUnion.mp hv₂
      have hzEq : z₁ = z₂ := by
        rw [← (mem_blockFiber_iff P v z₁).mp hv₁', (mem_blockFiber_iff P v z₂).mp hv₂']
      subst hzEq
      have hneJ : J₁ ≠ J₂ := fun h ↦ hne (by subst h; rfl)
      exact Finset.disjoint_left.mp (R.pairwiseDisjoint hJ₁ hJ₂ hneJ) hz₁ hz₂

@[simp]
lemma PartialPartition.liftBlocks_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P))) :
    (P.liftBlocks R).parts =
      (P.parts.filter fun B ↦ ¬ ∃ hB : B ∈ P.parts, Sum.inl ⟨B, hB⟩ ∈ R.support) ∪
      (R.parts.image fun J ↦ J.biUnion (blockFiber P)) := by
  rfl

lemma PartialPartition.refines_liftBlocks {V : Type*} [Fintype V] [DecidableEq V]
    (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P))) :
    P.Refines (P.liftBlocks R) := by
  rw [PartialPartition.refines_iff]
  intro B hB
  by_cases hsup : Sum.inl ⟨B, hB⟩ ∈ R.support
  · obtain ⟨J, hJR, hBJ⟩ := R.mem_support_iff.mp hsup
    refine ⟨J.biUnion (blockFiber P),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨J, hJR, rfl⟩), ?_⟩
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨Sum.inl ⟨B, hB⟩, hBJ, by rwa [blockFiber_inl]⟩
  · refine ⟨B, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, fun ⟨_, h⟩ ↦ hsup h⟩),
      Finset.Subset.refl B⟩

/-- Proposition 2.7 (`main.tex` lines 1326–1421): for `P, Q ∈ part(V)` with `P.Refines Q` and
`R = P.quotientBlocks Q hPQ`,
1. each block `J = {z | blockFiber P z ⊆ C}` (`C ∈ Q \ P`) satisfies
   `(M / P)_J ≃ M_C / (M_B)_{B ⊆ C}`, and
2. iterated multi-block contraction satisfies `(M / P) / R ≃ M / Q`. -/
theorem prop_2_7_refinement_forward {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P Q : PartialPartition (Finset.univ : Finset V)) (hPQ : P.Refines Q) :
    let R := P.quotientBlocks Q hPQ
    (∀ C ∈ Q.parts, C ∉ P.parts →
      let J : Finset (BlockQuotVert P) := Finset.univ.filter fun z ↦ blockFiber P z ⊆ C
      Nonempty (MatrixIso ((M.contractBlocks P).submat J)
        ((M.submat C).contractBlocks (P.restrictTo C)))) ∧
    Nonempty (MatrixIso ((M.contractBlocks P).contractBlocks R) (M.contractBlocks Q)) := by
  intro R
  have hPQ' := (PartialPartition.refines_iff P Q).mp hPQ
  have hfiber_sub_or_disj : ∀ (z : BlockQuotVert P) (C : Finset V), C ∈ Q.parts →
      blockFiber P z ⊆ C ∨ Disjoint (blockFiber P z) C := by
    intro z C hCQ
    cases z with
    | inl B =>
      rw [blockFiber_inl]
      obtain ⟨C', hC'Q, hBC'⟩ := hPQ' B.1 B.2
      by_cases hCC' : C = C'
      · exact Or.inl (hCC'.symm ▸ hBC')
      · exact Or.inr ((Q.pairwiseDisjoint hC'Q hCQ (Ne.symm hCC')).mono_left hBC')
    | inr x =>
      rw [blockFiber_inr]
      by_cases hx : x.1 ∈ C
      · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
      · exact Or.inr (Finset.disjoint_singleton_left.mpr hx)
  have hbiUnion_J : ∀ C ∈ Q.parts,
      (Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C).biUnion (blockFiber P) =
        C := by
    intro C hCQ
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hzC, hvz⟩; exact hzC hvz
    · intro hvC
      refine ⟨blockProj P v, ?_, (mem_blockFiber_iff P v _).mpr rfl⟩
      rcases hfiber_sub_or_disj (blockProj P v) C hCQ with hsub | hdisj
      · exact hsub
      · exfalso
        exact Finset.disjoint_left.mp hdisj ((mem_blockFiber_iff P v _).mpr rfl) hvC
  constructor
  · intro C hCQ _hCnotP
    let P_C : PartialPartition (Finset.univ : Finset V) :=
      { parts := P.parts.filter fun B ↦ B ⊆ C
        subset_base := fun _ _ ↦ Finset.subset_univ _
        nonempty_of_mem := fun B hB ↦ P.nonempty_of_mem B (Finset.mem_filter.mp hB).1
        pairwiseDisjoint := fun B₁ hB₁ B₂ hB₂ hne ↦
          P.pairwiseDisjoint (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne }
    have hPC_sup : P_C.support ⊆ C := by
      intro x hx
      obtain ⟨B, hB, hxB⟩ := P_C.mem_support_iff.mp hx
      exact (Finset.mem_filter.mp hB).2 hxB
    have hrest_eq : P_C.restrictTo C = P.restrictTo C := by
      ext S
      simp only [PartialPartition.restrictTo_parts, P_C, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_filter]
      exact ⟨fun ⟨B, ⟨⟨hBP, hBC⟩, _⟩, hS⟩ ↦ ⟨B, ⟨hBP, hBC⟩, hS⟩,
        fun ⟨B, ⟨hBP, hBC⟩, hS⟩ ↦ ⟨B, ⟨⟨hBP, hBC⟩, hBC⟩, hS⟩⟩
    have h26 := (prop_2_6_contractBlocks_submat_and_quot M P_C hPC_sup).1
    rw [hrest_eq] at h26
    obtain ⟨e26⟩ := h26
    let J_P : Finset (BlockQuotVert P) := Finset.univ.filter fun z ↦ blockFiber P z ⊆ C
    let J_C : Finset (BlockQuotVert P_C) := Finset.univ.filter fun z ↦ blockFiber P_C z ⊆ C
    have hsup_on_C : ∀ v ∈ C, v ∈ P.support ↔ v ∈ P_C.support := by
      intro v hvC
      rw [P.mem_support_iff, P_C.mem_support_iff]
      constructor
      · rintro ⟨B, hBP, hvB⟩
        obtain ⟨C', hC'Q, hBC'⟩ := hPQ' B hBP
        have hCC' : C = C' := Q.eq_of_subset_parts (Finset.singleton_nonempty v) hCQ hC'Q
          (Finset.singleton_subset_iff.mpr hvC) (Finset.singleton_subset_iff.mpr (hBC' hvB))
        exact ⟨B, Finset.mem_filter.mpr ⟨hBP, hCC' ▸ hBC'⟩, hvB⟩
      · rintro ⟨B, hB, hvB⟩; exact ⟨B, (Finset.mem_filter.mp hB).1, hvB⟩
    let eJ : J_P ≃ J_C :=
      { toFun := fun z ↦
          match h : z.1 with
          | Sum.inl B =>
            have hBC : B.1 ⊆ C := by
              have hsub := (Finset.mem_filter.mp z.2).2
              rw [h, blockFiber_inl] at hsub; exact hsub
            ⟨Sum.inl ⟨B.1, Finset.mem_filter.mpr ⟨B.2, hBC⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [blockFiber_inl]; exact hBC⟩⟩
          | Sum.inr x =>
            have hxC : x.1 ∈ C := by
              have hsub := (Finset.mem_filter.mp z.2).2
              rw [h, blockFiber_inr] at hsub
              exact Finset.singleton_subset_iff.mp hsub
            ⟨Sum.inr ⟨x.1, fun hm ↦ x.2 ((hsup_on_C x.1 hxC).mpr hm)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [blockFiber_inr]; exact Finset.singleton_subset_iff.mpr hxC⟩⟩
        invFun := fun z ↦
          match h : z.1 with
          | Sum.inl B =>
            ⟨Sum.inl ⟨B.1, (Finset.mem_filter.mp B.2).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [blockFiber_inl]; exact (Finset.mem_filter.mp B.2).2⟩⟩
          | Sum.inr x =>
            have hxC : x.1 ∈ C := by
              have hsub := (Finset.mem_filter.mp z.2).2
              rw [h, blockFiber_inr] at hsub
              exact Finset.singleton_subset_iff.mp hsub
            ⟨Sum.inr ⟨x.1, fun hm ↦ x.2 ((hsup_on_C x.1 hxC).mp hm)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [blockFiber_inr]; exact Finset.singleton_subset_iff.mpr hxC⟩⟩
        left_inv := fun ⟨z, hz⟩ ↦ by cases z <;> rfl
        right_inv := fun ⟨z, hz⟩ ↦ by cases z <;> rfl }
    have hfib_eJ : ∀ z : J_P, blockFiber P_C (eJ z).1 = blockFiber P z.1 := fun ⟨z, hz⟩ ↦ by
      cases z <;> simp [eJ]
    refine ⟨({ toEquiv := eJ, map_mat := fun z₁ z₂ ↦ ?_ } :
      MatrixIso ((M.contractBlocks P).submat J_P) ((M.contractBlocks P_C).submat J_C)).trans e26⟩
    change (M.contractBlocks P).mat z₁.1 z₂.1 = (M.contractBlocks P_C).mat (eJ z₁).1 (eJ z₂).1
    by_cases h : z₁ = z₂
    · subst h; simp
    · have h1 : z₁.1 ≠ z₂.1 := fun e ↦ h (Subtype.ext e)
      have h2 : (eJ z₁).1 ≠ (eJ z₂).1 := fun e ↦ h (eJ.injective (Subtype.ext e))
      rw [SymMat.contractBlocks_mat_ne _ _ h1, SymMat.contractBlocks_mat_ne _ _ h2,
        hfib_eJ, hfib_eJ]
  · let mkJ : Finset V → Finset (BlockQuotVert P) := fun C ↦
      Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C
    have hsupR : ∀ z : BlockQuotVert P,
        z ∈ R.support ↔ ∃ C ∈ Q.parts, C ∉ P.parts ∧ blockFiber P z ⊆ C := by
      intro z
      simp only [PartialPartition.mem_support_iff, R, PartialPartition.quotientBlocks,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨C, ⟨hCQ, hCnP⟩, rfl⟩, hz⟩
        exact ⟨C, hCQ, hCnP, (Finset.mem_filter.mp hz).2⟩
      · rintro ⟨C, hCQ, hCnP, hsub⟩
        exact ⟨mkJ C, ⟨C, ⟨hCQ, hCnP⟩, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩⟩
    let toQ : BlockQuotVert R → BlockQuotVert Q := fun w ↦
      match w with
      | Sum.inl J =>
        Sum.inl ⟨J.1.biUnion (blockFiber P), by
          obtain ⟨C, hC, hCJ⟩ := Finset.mem_image.mp J.2
          have hCQ : C ∈ Q.parts := (Finset.mem_filter.mp hC).1
          rw [← hCJ, hbiUnion_J C hCQ]
          exact hCQ⟩
      | Sum.inr z =>
        match hz : z.1 with
        | Sum.inl B =>
          Sum.inl ⟨B.1, by
            obtain ⟨C, hCQ, hBC⟩ := hPQ' B.1 B.2
            by_cases hCP : C ∈ P.parts
            · have hEq : B.1 = C := P.eq_of_subset_parts (P.nonempty_of_mem B.1 B.2) B.2 hCP
                (Finset.Subset.refl _) hBC
              exact hEq ▸ hCQ
            · exfalso
              exact z.2 ((hsupR z.1).mpr ⟨C, hCQ, hCP, by rw [hz, blockFiber_inl]; exact hBC⟩)⟩
        | Sum.inr x =>
          Sum.inr ⟨x.1, fun hxQ ↦ by
            obtain ⟨C, hCQ, hxC⟩ := Q.mem_support_iff.mp hxQ
            by_cases hCP : C ∈ P.parts
            · exact x.2 (P.mem_support_iff.mpr ⟨C, hCP, hxC⟩)
            · exact z.2 ((hsupR z.1).mpr ⟨C, hCQ, hCP, by
                rw [hz, blockFiber_inr]; exact Finset.singleton_subset_iff.mpr hxC⟩)⟩
    let invQ : BlockQuotVert Q → BlockQuotVert R := fun y ↦
      match y with
      | Sum.inl C =>
        if hCP : C.1 ∈ P.parts then
          Sum.inr ⟨Sum.inl ⟨C.1, hCP⟩, fun h ↦ by
            obtain ⟨C', hC'Q, hC'nP, hsub⟩ := (hsupR _).mp h
            rw [blockFiber_inl] at hsub
            have hEq : C.1 = C' := Q.eq_of_subset_parts (Q.nonempty_of_mem C.1 C.2) C.2 hC'Q
              (Finset.Subset.refl _) hsub
            exact hC'nP (hEq ▸ hCP)⟩
        else
          Sum.inl ⟨mkJ C.1, Finset.mem_image.mpr ⟨C.1, Finset.mem_filter.mpr ⟨C.2, hCP⟩, rfl⟩⟩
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
      { toFun := toQ
        invFun := invQ
        left_inv := fun w ↦ by
          cases w with
          | inl J =>
            obtain ⟨C, hC, hCJ⟩ := Finset.mem_image.mp J.2
            obtain ⟨hCQ, hCnP⟩ := Finset.mem_filter.mp hC
            have hbiU : J.1.biUnion (blockFiber P) = C := by rw [← hCJ, hbiUnion_J C hCQ]
            simp only [toQ, invQ, hbiU, hCnP, ↓reduceDIte]
            exact congrArg Sum.inl (Subtype.ext hCJ)
          | inr z =>
            rcases z with ⟨B | x, hz⟩
            · simp only [toQ, invQ, B.2, ↓reduceDIte]
            · simp only [toQ, invQ]
        right_inv := fun y ↦ by
          cases y with
          | inl C =>
            dsimp only [invQ]
            by_cases hCP : C.1 ∈ P.parts
            · simp only [hCP, ↓reduceDIte, toQ]
            · simp only [hCP, ↓reduceDIte, toQ]
              exact congrArg Sum.inl (Subtype.ext (hbiUnion_J C.1 C.2))
          | inr x => rfl }
    have hfib_union : ∀ w : BlockQuotVert R,
        (blockFiber R w).biUnion (blockFiber P) = blockFiber Q (toQ w) := by
      intro w
      cases w with
      | inl J => simp [toQ]
      | inr z =>
        rcases z with ⟨B | x, hz⟩ <;> simp [toQ]
    have hsum_R : ∀ (w : BlockQuotVert R) (f : V → ℕ),
        (∑ z ∈ blockFiber R w, ∑ u ∈ blockFiber P z, f u) =
          ∑ u ∈ blockFiber Q (toQ w), f u := by
      intro w f
      rw [← hfib_union w, Finset.sum_biUnion]
      intro z₁ _ z₂ _ hne
      exact blockFiber_disjoint P hne
    refine ⟨{ toEquiv := eqQ, map_mat := fun w₁ w₂ ↦ ?_ }⟩
    change ((M.contractBlocks P).contractBlocks R).mat w₁ w₂ =
      (M.contractBlocks Q).mat (toQ w₁) (toQ w₂)
    by_cases h : w₁ = w₂
    · subst h; simp
    · have h' : toQ w₁ ≠ toQ w₂ := fun e ↦ h (eqQ.injective e)
      rw [SymMat.contractBlocks_mat_ne _ _ h, SymMat.contractBlocks_mat_ne _ _ h']
      have hne_z : ∀ z₁ ∈ blockFiber R w₁, ∀ z₂ ∈ blockFiber R w₂, z₁ ≠ z₂ := fun z₁ h₁ z₂ h₂ e ↦
        Finset.disjoint_left.mp (blockFiber_disjoint R h) h₁ (e ▸ h₂)
      calc (∑ z₁ ∈ blockFiber R w₁, ∑ z₂ ∈ blockFiber R w₂, (M.contractBlocks P).mat z₁ z₂)
          _ = ∑ z₁ ∈ blockFiber R w₁, ∑ z₂ ∈ blockFiber R w₂,
                ∑ u ∈ blockFiber P z₁, ∑ v ∈ blockFiber P z₂, M.mat u v :=
            Finset.sum_congr rfl fun z₁ h₁ ↦ Finset.sum_congr rfl fun z₂ h₂ ↦
              SymMat.contractBlocks_mat_ne M P (hne_z z₁ h₁ z₂ h₂)
          _ = ∑ z₁ ∈ blockFiber R w₁, ∑ u ∈ blockFiber P z₁,
                ∑ z₂ ∈ blockFiber R w₂, ∑ v ∈ blockFiber P z₂, M.mat u v :=
            Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_comm
          _ = ∑ z₁ ∈ blockFiber R w₁, ∑ u ∈ blockFiber P z₁,
                ∑ v ∈ blockFiber Q (toQ w₂), M.mat u v :=
            Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun u _ ↦
              hsum_R w₂ (M.mat u)
          _ = ∑ u ∈ blockFiber Q (toQ w₁), ∑ v ∈ blockFiber Q (toQ w₂), M.mat u v :=
            hsum_R w₁ fun u ↦ ∑ v ∈ blockFiber Q (toQ w₂), M.mat u v

/-- Proposition 2.8 (`main.tex` lines 1425–1509, repaired with `B* ∉ R.support` for kept blocks):
for `P ∈ part(V)` and `R ∈ part(BlockQuotVert P)` whose blocks are non-singletons (i.e., no block
`J ∈ R` is `{Sum.inl B}` for a single `B ∈ P.parts`), letting `Q = P.liftBlocks R`, we have
`P.quotientBlocks Q = R`, every `J ∈ R.parts` satisfies `(M / P)_J ≃ M_C / (M_B)_{B ⊆ C}`
(where `C = ⋃_{z ∈ J} blockFiber P z`), and `(M / P) / R ≃ M / Q`. -/
theorem prop_2_8_refinement_converse {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)))
    (hnoSing : ∀ J ∈ R.parts, ∀ B : P.parts, J ≠ {Sum.inl B}) :
    let Q := P.liftBlocks R
    P.quotientBlocks Q (P.refines_liftBlocks R) = R ∧
    (∀ J ∈ R.parts,
      let C := J.biUnion (blockFiber P)
      Nonempty (MatrixIso ((M.contractBlocks P).submat J)
        ((M.submat C).contractBlocks (P.restrictTo C)))) ∧
    Nonempty (MatrixIso ((M.contractBlocks P).contractBlocks R) (M.contractBlocks Q)) := by
  intro Q
  have hmem_biU : ∀ J ∈ R.parts, ∀ z : BlockQuotVert P,
      blockFiber P z ⊆ J.biUnion (blockFiber P) ↔ z ∈ J := by
    intro J hJR z
    constructor
    · intro hsub
      obtain ⟨v, hv⟩ := blockFiber_nonempty P z
      obtain ⟨z', hz'J, hvz'⟩ := Finset.mem_biUnion.mp (hsub hv)
      have hEq : z = z' := by
        rw [← (mem_blockFiber_iff P v z).mp hv, (mem_blockFiber_iff P v z').mp hvz']
      exact hEq ▸ hz'J
    · intro hzJ v hv; exact Finset.mem_biUnion.mpr ⟨z, hzJ, hv⟩
  have hC_not_P : ∀ J ∈ R.parts, J.biUnion (blockFiber P) ∉ P.parts := by
    intro J hJR hmemP
    have hBJ : Sum.inl ⟨J.biUnion (blockFiber P), hmemP⟩ ∈ J :=
      (hmem_biU J hJR (Sum.inl ⟨J.biUnion (blockFiber P), hmemP⟩)).mp
        (by rw [blockFiber_inl])
    apply hnoSing J hJR ⟨J.biUnion (blockFiber P), hmemP⟩
    ext z
    simp only [Finset.mem_singleton]
    constructor
    · intro hzJ
      obtain ⟨v, hv⟩ := blockFiber_nonempty P z
      have hvB : v ∈ blockFiber P (Sum.inl ⟨J.biUnion (blockFiber P), hmemP⟩) := by
        rw [blockFiber_inl]
        exact Finset.mem_biUnion.mpr ⟨z, hzJ, hv⟩
      rw [← (mem_blockFiber_iff P v z).mp hv, (mem_blockFiber_iff P v _).mp hvB]
    · rintro rfl; exact hBJ
  have hQR : P.quotientBlocks Q (P.refines_liftBlocks R) = R := by
    ext J
    simp only [PartialPartition.quotientBlocks, Q, PartialPartition.liftBlocks, Finset.mem_image,
      Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨C, ⟨⟨hCP, _⟩ | ⟨J', hJ'R, rfl⟩, hCnP⟩, rfl⟩
      · exact (hCnP hCP).elim
      · have hEq : (Finset.univ.filter fun z : BlockQuotVert P ↦
            blockFiber P z ⊆ J'.biUnion (blockFiber P)) = J' := by
          ext z; simp [hmem_biU J' hJ'R z]
        rwa [hEq]
    · intro hJR
      refine ⟨J.biUnion (blockFiber P), ⟨Or.inr ⟨J, hJR, rfl⟩, hC_not_P J hJR⟩, ?_⟩
      ext z; simp [hmem_biU J hJR z]
  have h27 := prop_2_7_refinement_forward M P Q (P.refines_liftBlocks R)
  refine ⟨hQR, ?_, ?_⟩
  · intro J hJR
    have hCQ : J.biUnion (blockFiber P) ∈ Q.parts :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨J, hJR, rfl⟩)
    have hEqJ : (Finset.univ.filter fun z : BlockQuotVert P ↦
        blockFiber P z ⊆ J.biUnion (blockFiber P)) = J := by
      ext z; simp [hmem_biU J hJR z]
    have h1 := h27.1 (J.biUnion (blockFiber P)) hCQ (hC_not_P J hJR)
    dsimp only at h1
    rwa [hEqJ] at h1
  · rw [← hQR]; exact h27.2

/-! ### Admissible families `IsAdm` and `NoIsolated`-preserving contraction `contractAdm` -/

namespace SymMat

variable {V : Type*}

/-- An admissible partial partition `P ∈ Adm(M)` (`main.tex` Def. 2.4): a partial partition of `V`
whose blocks `B ∈ P.parts` are all connected (`M_B.IsConn`) and pairwise disjoint. In the special
case `M` connected, `P.parts = {Finset.univ}` represents `{M} ⊗ {0}` and `P.parts = ∅` represents
`{0} ⊗ {M}`. -/
def IsAdm [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) : Prop :=
  ∀ B ∈ P.parts, (M.submat B).IsConn

lemma isAdm_iff [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    M.IsAdm P ↔ ∀ B ∈ P.parts, (M.submat B).IsConn := Iff.rfl

/-- Active vertices of `M.contractBlocks P`: those `z : BlockQuotVert P` that have at least one
incident edge in `M.contractBlocks P`. Deleting isolated vertices corresponds to the convention
`M / M = 0` (`main.tex` line 715) on any component wholly collapsed into a single block. -/
noncomputable def activeVerts [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) : Finset (BlockQuotVert P) := by
  classical
  exact Finset.univ.filter fun z ↦ ∃ w : BlockQuotVert P, 0 < (M.contractBlocks P).mat z w

@[simp]
lemma mem_activeVerts_iff [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) (z : BlockQuotVert P) :
    z ∈ M.activeVerts P ↔ ∃ w : BlockQuotVert P, 0 < (M.contractBlocks P).mat z w := by
  classical
  simp [activeVerts]

/-- `NoIsolated`-preserving contraction `M // P` obtained from `M.contractBlocks P` by restricting
to `activeVerts M P`. When `M` is connected and `P.parts ≠ {Finset.univ}`, every vertex is active
so `M // P ≃ M.contractBlocks P`; when `P.parts = {Finset.univ}`, `M // P` is empty (`{0}`). -/
noncomputable def contractAdm [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) : SymMat (activeVerts M P) :=
  (M.contractBlocks P).submat (activeVerts M P)

@[simp]
lemma contractAdm_mat [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) (z w : activeVerts M P) :
    (M.contractAdm P).mat z w = (M.contractBlocks P).mat z.1 w.1 := by rfl

lemma contractAdm_noIsolated [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    (M.contractAdm P).NoIsolated := by
  rw [SymMat.noIsolated_iff]
  intro z
  obtain ⟨w, hw⟩ := (mem_activeVerts_iff M P z.1).mp z.2
  have hwA : w ∈ activeVerts M P := (mem_activeVerts_iff M P w).mpr
    ⟨z.1, by rwa [(M.contractBlocks P).mat_symm]⟩
  exact ⟨⟨w, hwA⟩, hw⟩

lemma degree_contractAdm [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    (M.contractAdm P).degree = (M.contractBlocks P).degree := by
  have h1 := two_mul_degree (M.contractAdm P)
  simp only [contractAdm_mat] at h1
  have h2 := two_mul_degree (M.contractBlocks P)
  have hsum : (∑ z : activeVerts M P, ∑ w : activeVerts M P, (M.contractBlocks P).mat z.1 w.1) =
      ∑ z : BlockQuotVert P, ∑ w : BlockQuotVert P, (M.contractBlocks P).mat z w := by
    calc (∑ z : activeVerts M P, ∑ w : activeVerts M P, (M.contractBlocks P).mat z.1 w.1)
        _ = ∑ z ∈ activeVerts M P, ∑ w ∈ activeVerts M P, (M.contractBlocks P).mat z w := by
          rw [← Finset.sum_coe_sort (activeVerts M P)]
          exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_coe_sort (activeVerts M P) _
        _ = ∑ z ∈ activeVerts M P, ∑ w : BlockQuotVert P, (M.contractBlocks P).mat z w := by
          refine Finset.sum_congr rfl fun z _ ↦
            Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
          by_contra hne
          exact hw ((mem_activeVerts_iff M P w).mpr
            ⟨z, by rw [(M.contractBlocks P).mat_symm]; exact Nat.pos_of_ne_zero hne⟩)
        _ = ∑ z : BlockQuotVert P, ∑ w : BlockQuotVert P, (M.contractBlocks P).mat z w := by
          refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦
            Finset.sum_eq_zero fun w _ ↦ ?_
          by_contra hne
          exact hz ((mem_activeVerts_iff M P z).mpr ⟨w, Nat.pos_of_ne_zero hne⟩)
  omega

/-- Remark 2.4(2) for `contractAdm`: `deg (M // P) + ∑_{B ∈ P} deg M_B = deg M`. -/
theorem degree_contractAdm_add [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    (M.contractAdm P).degree + ∑ B : P.parts, (M.submat B.1).degree = M.degree := by
  rw [degree_contractAdm]
  exact degree_contractBlocks_add M P

/-- When `M` is connected and `P ∈ Adm(M)` does not collapse all of `V` into one block, every
vertex of `M.contractBlocks P` is active, so `M // P ≃ M.contractBlocks P` and `M // P` is
connected. -/
theorem activeVerts_eq_univ_of_isConn [Fintype V] [DecidableEq V] {M : SymMat V}
    (hM : M.IsConn) (P : PartialPartition (Finset.univ : Finset V)) (hP : M.IsAdm P)
    (hne : P.parts ≠ {Finset.univ}) :
    activeVerts M P = Finset.univ := by
  have hntQ : Nontrivial (BlockQuotVert P) := by
    by_contra hsub
    have hsub' : Subsingleton (BlockQuotVert P) := not_nontrivial_iff_subsingleton.mp hsub
    have hneV : Nonempty V := hM.nontrivial.to_nonempty
    obtain ⟨v₀⟩ := hneV
    let z₀ : BlockQuotVert P := blockProj P v₀
    have hall : ∀ v : V, v ∈ blockFiber P z₀ := fun v ↦ by
      rw [mem_blockFiber_iff]
      exact Subsingleton.elim _ _
    cases hz : z₀ with
    | inl B =>
      apply hne
      have hBU : B.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
        have hv := hall v; rwa [hz, blockFiber_inl] at hv
      ext C
      simp only [Finset.mem_singleton]
      constructor
      · intro hCP
        obtain ⟨v, hvC⟩ := P.nonempty_of_mem C hCP
        have hvB : v ∈ B.1 := hBU.symm ▸ Finset.mem_univ v
        exact (P.eq_of_subset_parts (Finset.singleton_nonempty v) hCP B.2
          (Finset.singleton_subset_iff.mpr hvC)
          (Finset.singleton_subset_iff.mpr hvB)).trans hBU
      · rintro rfl
        have hBP := B.2; rwa [hBU] at hBP
    | inr x =>
      obtain ⟨v₁, v₂, h12⟩ := hM.nontrivial
      have h1 : v₁ = x.1 := Finset.mem_singleton.mp (by
        have hv := hall v₁; rwa [hz, blockFiber_inr] at hv)
      have h2 : v₂ = x.1 := Finset.mem_singleton.mp (by
        have hv := hall v₂; rwa [hz, blockFiber_inr] at hv)
      exact h12 (h1.trans h2.symm)
  have hQconn : (M.contractBlocks P).IsConn :=
    (prop_2_5_contractBlocks_isConn_iff M P hP hntQ).mpr hM
  ext z
  simp only [mem_activeVerts_iff, Finset.mem_univ, iff_true]
  exact (SymMat.noIsolated_iff _).mp hQconn.noIsolated z

/-- When `M` is connected and `P.parts = {Finset.univ}`, `activeVerts M P = ∅` so `M // P` is
empty (`{0}`). -/
lemma activeVerts_eq_empty_of_parts_univ [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) (hP : P.parts = {Finset.univ}) :
    activeVerts M P = ∅ := by
  ext z
  simp only [mem_activeVerts_iff, Finset.notMem_empty, iff_false, not_exists, not_lt, Nat.le_zero]
  intro w
  have hsup : ∀ v : V, v ∈ P.support := fun v ↦
    P.mem_support_iff.mpr ⟨Finset.univ, hP ▸ Finset.mem_singleton_self _, Finset.mem_univ v⟩
  cases z with
  | inl B₁ =>
    cases w with
    | inl B₂ =>
      have h1 : B₁.1 = Finset.univ := Finset.mem_singleton.mp (hP ▸ B₁.2)
      have h2 : B₂.1 = Finset.univ := Finset.mem_singleton.mp (hP ▸ B₂.2)
      have hEq : B₁ = B₂ := Subtype.ext (h1.trans h2.symm)
      subst hEq; simp
    | inr y => exact (y.2 (hsup y.1)).elim
  | inr x => exact (x.2 (hsup x.1)).elim

/-- Induced isomorphism on `contractAdm` from any `MatrixIso` between `contractBlocks`. -/
noncomputable def contractAdmIsoOfBlocksIso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {M : SymMat V} {N : SymMat W}
    {P : PartialPartition (Finset.univ : Finset V)}
    {Q : PartialPartition (Finset.univ : Finset W)}
    (e : MatrixIso (M.contractBlocks P) (N.contractBlocks Q)) :
    MatrixIso (M.contractAdm P) (N.contractAdm Q) where
  toEquiv :=
    { toFun := fun z ↦ ⟨e.toEquiv z.1, by
        obtain ⟨w, hw⟩ := (mem_activeVerts_iff M P z.1).mp z.2
        exact (mem_activeVerts_iff N Q _).mpr
          ⟨e.toEquiv w, by rw [← e.map_mat]; exact hw⟩⟩
      invFun := fun z ↦ ⟨e.toEquiv.symm z.1, by
        obtain ⟨w, hw⟩ := (mem_activeVerts_iff N Q z.1).mp z.2
        refine (mem_activeVerts_iff M P _).mpr ⟨e.toEquiv.symm w, ?_⟩
        rw [e.map_mat, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
        exact hw⟩
      left_inv := fun z ↦ Subtype.ext (e.toEquiv.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (e.toEquiv.apply_symm_apply z.1) }
  map_mat z₁ z₂ := e.map_mat z₁.1 z₂.1

/-- Class of `M // P` in `AdjClass`. -/
noncomputable def contractAdmClass [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) : AdjClass :=
  AdjClass.ofSymMat (M.contractAdm P) (M.contractAdm_noIsolated P)

/-- Product of block classes `∏_{B ∈ P} {M_B}` in `AdjClass` for `P ∈ Adm(M)`. -/
noncomputable def blocksProdClass [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) (hP : M.IsAdm P) : AdjClass :=
  ∏ B : P.parts, AdjClass.ofSymMat (M.submat B.1) (hP B.1 B.2).noIsolated

/-- Corollary 2.5 (`main.tex` lines 1242–1255): in `AdjClass`, `contractAdm` distributes over
direct sums: `{(M ⊕ N) // (P₁ ⊔ P₂)} = {M // P₁} * {N // P₂}`. -/
theorem cor_2_5_sum_contractAdm {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (M : SymMat V) (N : SymMat W)
    (P₁ : PartialPartition (Finset.univ : Finset V))
    (P₂ : PartialPartition (Finset.univ : Finset W)) :
    (M.sum N).contractAdmClass (P₁.sum P₂) = M.contractAdmClass P₁ * N.contractAdmClass P₂ := by
  obtain ⟨e⟩ := lemma_2_2_sum_contractBlocks M N P₁ P₂
  rw [contractAdmClass, contractAdmClass, contractAdmClass, ← AdjClass.ofSymMat_sum,
    AdjClass.ofSymMat_eq_iff]
  have hmemL : ∀ a : BlockQuotVert P₁,
      e.toEquiv.symm (Sum.inl a) ∈ activeVerts (M.sum N) (P₁.sum P₂) ↔ a ∈ activeVerts M P₁ := by
    intro a
    rw [mem_activeVerts_iff, mem_activeVerts_iff]
    constructor
    · rintro ⟨w, hw⟩
      rw [e.map_mat, e.toEquiv.apply_symm_apply] at hw
      cases hw' : e.toEquiv w with
      | inl a' => rw [hw'] at hw; exact ⟨a', hw⟩
      | inr b' => rw [hw'] at hw; simp at hw
    · rintro ⟨a', ha'⟩
      refine ⟨e.toEquiv.symm (Sum.inl a'), ?_⟩
      rw [e.map_mat, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
      exact ha'
  have hmemR : ∀ b : BlockQuotVert P₂,
      e.toEquiv.symm (Sum.inr b) ∈ activeVerts (M.sum N) (P₁.sum P₂) ↔ b ∈ activeVerts N P₂ := by
    intro b
    rw [mem_activeVerts_iff, mem_activeVerts_iff]
    constructor
    · rintro ⟨w, hw⟩
      rw [e.map_mat, e.toEquiv.apply_symm_apply] at hw
      cases hw' : e.toEquiv w with
      | inl a' => rw [hw'] at hw; simp at hw
      | inr b' => rw [hw'] at hw; exact ⟨b', hw⟩
    · rintro ⟨b', hb'⟩
      refine ⟨e.toEquiv.symm (Sum.inr b'), ?_⟩
      rw [e.map_mat, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
      exact hb'
  let invF : activeVerts M P₁ ⊕ activeVerts N P₂ → activeVerts (M.sum N) (P₁.sum P₂) := fun u ↦
    match u with
    | Sum.inl a => ⟨e.toEquiv.symm (Sum.inl a.1), (hmemL a.1).mpr a.2⟩
    | Sum.inr b => ⟨e.toEquiv.symm (Sum.inr b.1), (hmemR b.1).mpr b.2⟩
  let splitSum : ∀ x : BlockQuotVert P₁ ⊕ BlockQuotVert P₂,
      e.toEquiv.symm x ∈ activeVerts (M.sum N) (P₁.sum P₂) →
      activeVerts M P₁ ⊕ activeVerts N P₂
    | Sum.inl a, hx => Sum.inl ⟨a, (hmemL a).mp hx⟩
    | Sum.inr b, hx => Sum.inr ⟨b, (hmemR b).mp hx⟩
  let toF : activeVerts (M.sum N) (P₁.sum P₂) → activeVerts M P₁ ⊕ activeVerts N P₂ := fun z ↦
    splitSum (e.toEquiv z.1) (by rw [e.toEquiv.symm_apply_apply]; exact z.2)
  have hleft : Function.LeftInverse invF toF := fun z ↦ by
    have hinv_split : ∀ (x : BlockQuotVert P₁ ⊕ BlockQuotVert P₂)
        (hx : e.toEquiv.symm x ∈ activeVerts (M.sum N) (P₁.sum P₂)),
        (invF (splitSum x hx)).1 = e.toEquiv.symm x := by
      intro x hx; cases x <;> rfl
    exact Subtype.ext ((hinv_split (e.toEquiv z.1) _).trans (e.toEquiv.symm_apply_apply z.1))
  have hright : Function.RightInverse invF toF := fun u ↦ by
    have hcongr : ∀ {x₁ x₂ : BlockQuotVert P₁ ⊕ BlockQuotVert P₂} (h : x₁ = x₂)
        (h₁ : e.toEquiv.symm x₁ ∈ activeVerts (M.sum N) (P₁.sum P₂))
        (h₂ : e.toEquiv.symm x₂ ∈ activeVerts (M.sum N) (P₁.sum P₂)),
        splitSum x₁ h₁ = splitSum x₂ h₂ := by
      intro x₁ x₂ h h₁ h₂; subst h; rfl
    cases u with
    | inl a => exact hcongr (e.toEquiv.apply_symm_apply (Sum.inl a.1)) _ ((hmemL a.1).mpr a.2)
    | inr b => exact hcongr (e.toEquiv.apply_symm_apply (Sum.inr b.1)) _ ((hmemR b.1).mpr b.2)
  let eSum : activeVerts (M.sum N) (P₁.sum P₂) ≃ activeVerts M P₁ ⊕ activeVerts N P₂ :=
    ⟨toF, invF, hleft, hright⟩
  refine ⟨({ toEquiv := eSum.symm, map_mat := fun u₁ u₂ ↦ ?_ } :
    MatrixIso ((M.contractAdm P₁).sum (N.contractAdm P₂))
      ((M.sum N).contractAdm (P₁.sum P₂))).symm⟩
  change ((M.contractAdm P₁).sum (N.contractAdm P₂)).mat u₁ u₂ =
    ((M.sum N).contractBlocks (P₁.sum P₂)).mat (invF u₁).1 (invF u₂).1
  rw [e.map_mat]
  cases u₁ <;> cases u₂ <;> simp [invF]

end SymMat

/-- Extended `NoIsolated`-preserving contraction `(M, b) // P`. -/
noncomputable def ExtSymMat.contractAdm {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) : ExtSymMat (E.mat.activeVerts P) :=
  (E.contractBlocks P).submat (E.mat.activeVerts P)

lemma ExtSymMat.contractAdm_def {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    E.contractAdm P = (E.contractBlocks P).submat (E.mat.activeVerts P) := by
  rfl

@[simp]
lemma ExtSymMat.contractAdm_mat {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    (E.contractAdm P).mat = E.mat.contractAdm P := by
  ext z w
  change (E.contractBlocks P).mat.mat z.1 w.1 = (E.mat.contractBlocks P).mat z.1 w.1
  rw [ExtSymMat.contractBlocks_mat]

lemma ExtSymMat.contractAdm_noIsolated {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    (E.contractAdm P).mat.NoIsolated := by
  change ((E.contractBlocks P).mat.submat (E.mat.activeVerts P)).NoIsolated
  rw [ExtSymMat.contractBlocks_mat]
  exact E.mat.contractAdm_noIsolated P

/-! ### Corollaries 2.6 and 2.7 (`main.tex` lines 1511–1620) -/

/-- Corollary 2.6 (`main.tex` lines 1511–1548): for `M` and nested subsets `I ⊆ K` whose
induced submatrices decompose into connected components `P₀ ∈ Part(I)` and `Q₀ ∈ Part(K)`,
`P` refines `Q`, with `J_all = (K \ I) ∪ {B* | B ∈ P}` we have `(M / P)_{J_all} ≃ M_K / P`,
and for `R = P.quotientBlocks Q` we have `R.support ⊆ J_all`, each block `(M / P)_J` (`J ∈ R`)
is connected, `(M / P)_{R.support} ≃ ⨁_{J ∈ R} (M / P)_J`, and `(M / P) / R ≃ M / Q`. -/
theorem cor_2_6_nested_subset_forward {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) {I K : Finset V} (hIK : I ⊆ K)
    (P₀ : Finpartition I) (Q₀ : Finpartition K)
    (hPIso : Nonempty (MatrixIso (M.submat I) (SymMat.sigmaSum fun B : P₀.parts ↦ M.submat B.1)))
    (hPConn : ∀ B ∈ P₀.parts, (M.submat B).IsConn)
    (hQIso : Nonempty (MatrixIso (M.submat K) (SymMat.sigmaSum fun C : Q₀.parts ↦ M.submat C.1)))
    (hQConn : ∀ C ∈ Q₀.parts, (M.submat C).IsConn) :
    let P : PartialPartition (Finset.univ : Finset V) :=
      PartialPartition.ofFinpartition P₀ (Finset.subset_univ I)
    let Q : PartialPartition (Finset.univ : Finset V) :=
      PartialPartition.ofFinpartition Q₀ (Finset.subset_univ K)
    let J_all : Finset (BlockQuotVert P) :=
      Finset.univ.filter fun z ↦ blockFiber P z ⊆ K
    P.Refines Q ∧
    Nonempty (MatrixIso ((M.contractBlocks P).submat J_all)
      ((M.submat K).contractBlocks (P.restrictTo K))) ∧
    ∀ (hPQ : P.Refines Q),
      let R := P.quotientBlocks Q hPQ
      R.support ⊆ J_all ∧
      (∀ J ∈ R.parts, ((M.contractBlocks P).submat J).IsConn) ∧
      Nonempty (MatrixIso ((M.contractBlocks P).submat R.support)
        (SymMat.sigmaSum fun J : R.parts ↦ (M.contractBlocks P).submat J.1)) ∧
      Nonempty (MatrixIso ((M.contractBlocks P).contractBlocks R) (M.contractBlocks Q)) := by
  intro P Q J_all
  have hRef : P.Refines Q := (PartialPartition.refines_iff P Q).mpr fun B hB ↦ by
    have hB' : B ∈ P₀.parts := by simpa [P] using hB
    simpa [Q] using cor_2_3_refines_of_subset M hIK Q₀ P₀ hQIso hPIso hPConn B hB'
  have hPK : P.support ⊆ K := by
    intro v hv
    obtain ⟨B, hBP, hvB⟩ := P.mem_support_iff.mp hv
    have hBP₀ : B ∈ P₀.parts := by simpa [P] using hBP
    exact hIK (P₀.le hBP₀ hvB)
  refine ⟨hRef, (prop_2_6_contractBlocks_submat_and_quot M P hPK).1, fun hPQ ↦ ?_⟩
  intro R
  have h27 := prop_2_7_refinement_forward M P Q hPQ
  have hRsub : R.support ⊆ J_all := by
    intro z hz
    obtain ⟨J, hJR, hzJ⟩ := R.mem_support_iff.mp hz
    change J ∈ (P.quotientBlocks Q hPQ).parts at hJR
    rw [PartialPartition.quotientBlocks_parts] at hJR
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hJR
    have hCQ₀ : C ∈ Q₀.parts := by simpa [Q] using (Finset.mem_filter.mp hC).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp hzJ).2).trans (Q₀.le hCQ₀)⟩
  have hRiso : Nonempty (MatrixIso ((M.contractBlocks P).submat R.support)
      (SymMat.sigmaSum fun J : R.parts ↦ (M.contractBlocks P).submat J.1)) := by
    let Rfp := R.toFinpartition
    let eParts : (Σ J : Rfp.parts, J.1) ≃ Σ J : R.parts, J.1 :=
      { toFun := fun ⟨⟨J, hJ⟩, u⟩ ↦
          ⟨⟨J, by rwa [PartialPartition.toFinpartition_parts] at hJ⟩, u⟩
        invFun := fun ⟨⟨J, hJ⟩, u⟩ ↦
          ⟨⟨J, by rw [PartialPartition.toFinpartition_parts]; exact hJ⟩, u⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eqV := Rfp.equivSigmaParts.trans eParts
    refine ⟨{ toEquiv := eqV, map_mat := fun x y ↦ ?_ }⟩
    change (M.contractBlocks P).mat x.1 y.1 =
      (SymMat.sigmaSum fun J : R.parts ↦ (M.contractBlocks P).submat J.1).mat (eqV x) (eqV y)
    by_cases h : (eqV x).1 = (eqV y).1
    · rw [SymMat.sigmaSum_mat_eq_of_fst_eq _ h]
      have hcast : ∀ {b₁ b₂ : R.parts} (hb : b₁ = b₂) (z : b₂.1),
          (hb ▸ z : b₁.1).1 = z.1 := by
        intro b₁ b₂ hb z; subst hb; rfl
      exact congrArg ((M.contractBlocks P).mat x.1) (hcast h (eqV y).2).symm
    · rw [SymMat.sigmaSum_mat_ne _ h]
      have hneJ : (eqV x).1.1 ≠ (eqV y).1.1 := fun e ↦ h (Subtype.ext e)
      have hxJ : x.1 ∈ (eqV x).1.1 := (eqV x).2.2
      have hyJ : y.1 ∈ (eqV y).1.1 := (eqV y).2.2
      have hxy : x.1 ≠ y.1 := fun e ↦
        Finset.disjoint_left.mp
          (R.pairwiseDisjoint (eqV x).1.2 (eqV y).1.2 hneJ) hxJ (e ▸ hyJ)
      rw [SymMat.contractBlocks_mat_ne M P hxy]
      set s₁ : Finset (BlockQuotVert P) := (eqV x).1.1
      set s₂ : Finset (BlockQuotVert P) := (eqV y).1.1
      have hJ₁ : s₁ ∈ (P.quotientBlocks Q hPQ).parts := (eqV x).1.2
      have hJ₂ : s₂ ∈ (P.quotientBlocks Q hPQ).parts := (eqV y).1.2
      rw [PartialPartition.quotientBlocks_parts] at hJ₁ hJ₂
      obtain ⟨C₁, hC₁, hJ₁Eq⟩ := Finset.mem_image.mp hJ₁
      obtain ⟨C₂, hC₂, hJ₂Eq⟩ := Finset.mem_image.mp hJ₂
      have hneC : C₁ ≠ C₂ := fun e ↦ hneJ (hJ₁Eq.symm.trans (e ▸ hJ₂Eq))
      have hC₁Q₀ : C₁ ∈ Q₀.parts := by simpa [Q] using (Finset.mem_filter.mp hC₁).1
      have hC₂Q₀ : C₂ ∈ Q₀.parts := by simpa [Q] using (Finset.mem_filter.mp hC₂).1
      have hxF₁ : x.1 ∈ Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C₁ := by
        rwa [hJ₁Eq]
      have hyF₂ : y.1 ∈ Finset.univ.filter fun z : BlockQuotVert P ↦ blockFiber P z ⊆ C₂ := by
        rwa [hJ₂Eq]
      have hxC₁ : blockFiber P x.1 ⊆ C₁ := (Finset.mem_filter.mp hxF₁).2
      have hyC₂ : blockFiber P y.1 ⊆ C₂ := (Finset.mem_filter.mp hyF₂).2
      refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
      exact eq_zero_cross_of_iso_sigmaSum hQIso hC₁Q₀ hC₂Q₀ hneC (hxC₁ hu) (hyC₂ hv)
  refine ⟨hRsub, fun J hJR ↦ ?_, hRiso, h27.2⟩
  change J ∈ (P.quotientBlocks Q hPQ).parts at hJR
  rw [PartialPartition.quotientBlocks_parts] at hJR
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hJR
  obtain ⟨hCQ, hCnP⟩ := Finset.mem_filter.mp hC
  obtain ⟨eJ⟩ := h27.1 C hCQ hCnP
  rw [eJ.isConn_iff]
  have hCQ₀ : C ∈ Q₀.parts := by simpa [Q] using hCQ
  have hntJ : Nontrivial (BlockQuotVert (P.restrictTo C)) := by
    by_contra hsub
    have hsub' : Subsingleton (BlockQuotVert (P.restrictTo C)) :=
      not_nontrivial_iff_subsingleton.mp hsub
    obtain ⟨v₀, hv₀C⟩ := Q₀.nonempty_of_mem_parts hCQ₀
    let z₀ := blockProj (P.restrictTo C) ⟨v₀, hv₀C⟩
    have hall : ∀ x : C, x ∈ blockFiber (P.restrictTo C) z₀ := fun x ↦ by
      rw [mem_blockFiber_iff]; exact Subsingleton.elim _ _
    cases hz : z₀ with
    | inl c =>
      rcases c with ⟨cVal, hcMem⟩
      rw [PartialPartition.restrictTo_parts] at hcMem
      obtain ⟨⟨B, hB⟩, _, hBc⟩ := Finset.mem_image.mp hcMem
      obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
      have hCB : C ⊆ B := fun v hvC ↦ by
        have hv' : (⟨v, hvC⟩ : C) ∈ cVal := by
          have hv := hall ⟨v, hvC⟩; rwa [hz, blockFiber_inl] at hv
        rw [← hBc, Finset.mem_filter] at hv'
        exact hv'.2
      exact hCnP (le_antisymm hCB hBC ▸ hBP)
    | inr x =>
      obtain ⟨u₁, u₂, h12⟩ := (hQConn C hCQ₀).nontrivial
      have h1 : u₁ = x.1 := Finset.mem_singleton.mp (by
        have hv := hall u₁; rwa [hz, blockFiber_inr] at hv)
      have h2 : u₂ = x.1 := Finset.mem_singleton.mp (by
        have hv := hall u₂; rwa [hz, blockFiber_inr] at hv)
      exact h12 (h1.trans h2.symm)
  have hP_rest_conn : ∀ c ∈ (P.restrictTo C).parts, ((M.submat C).submat c).IsConn := by
    intro c hc
    rw [PartialPartition.restrictTo_parts] at hc
    obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
    have hBP₀ : B ∈ P₀.parts := by simpa [P] using hBP
    exact (M.submatNestedIso hBC).isConn_iff.mpr (hPConn B hBP₀)
  exact (prop_2_5_contractBlocks_isConn_iff (M.submat C) (P.restrictTo C) hP_rest_conn hntJ).mpr
    (hQConn C hCQ₀)

/-- Corollary 2.7 (`main.tex` lines 1552–1620, repaired under the no-cross-edges condition between
untouched blocks `B ∈ P` (`B* ∉ J`) and `J ∩ [m]`): if `J ⊆ BlockQuotVert P` has connected
components `R ∈ Part(J)` with no singleton `{B*}` blocks and no edges in `M` between untouched
`B ∈ P` and `K' = ⋃_{z ∈ J} blockFiber P z`, then `Q = P.liftBlocks R` decomposes `M_{I ∪ (J ∩ V)}`
into connected components and `(M / P) / R ≃ M / Q`. -/
theorem cor_2_7_nested_subset_converse {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V))
    (hPConn : ∀ B ∈ P.parts, (M.submat B).IsConn)
    (R : PartialPartition (Finset.univ : Finset (BlockQuotVert P)))
    (hRConn : ∀ J ∈ R.parts, ((M.contractBlocks P).submat J).IsConn)
    (hnoCross : ∀ B₁ ∈ (P.liftBlocks R).parts, ∀ B₂ ∈ (P.liftBlocks R).parts, B₁ ≠ B₂ →
      ∀ u ∈ B₁, ∀ v ∈ B₂, M.mat u v = 0) :
    let Q := P.liftBlocks R
    (∀ C ∈ Q.parts, (M.submat C).IsConn) ∧
    Nonempty (MatrixIso (M.submat Q.support) (SymMat.sigmaSum fun C : Q.parts ↦ M.submat C.1)) ∧
    Nonempty (MatrixIso ((M.contractBlocks P).contractBlocks R) (M.contractBlocks Q)) := by
  intro Q
  have hnoSing : ∀ J ∈ R.parts, ∀ B : P.parts, J ≠ {Sum.inl B} := fun J hJR B hEq ↦ by
    have hnt := (hRConn J hJR).nontrivial
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a.1 = Sum.inl B := Finset.mem_singleton.mp (hEq ▸ a.2)
    have hb : b.1 = Sum.inl B := Finset.mem_singleton.mp (hEq ▸ b.2)
    exact hab (Subtype.ext (ha.trans hb.symm))
  have h28 := prop_2_8_refinement_converse M P R hnoSing
  have hQConn : ∀ C ∈ Q.parts, (M.submat C).IsConn := by
    intro C hCQ
    rcases Finset.mem_union.mp hCQ with h1 | h2
    · exact hPConn C (Finset.mem_filter.mp h1).1
    · obtain ⟨J, hJR, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨eJ⟩ := h28.2.1 J hJR
      have hconn_b : ((M.submat (J.biUnion (blockFiber P))).contractBlocks
          (P.restrictTo (J.biUnion (blockFiber P)))).IsConn :=
        eJ.isConn_iff.mp (hRConn J hJR)
      have hP_rest_conn : ∀ c ∈ (P.restrictTo (J.biUnion (blockFiber P))).parts,
          ((M.submat (J.biUnion (blockFiber P))).submat c).IsConn := by
        intro c hc
        rw [PartialPartition.restrictTo_parts] at hc
        obtain ⟨⟨B, hB⟩, _, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨hBP, hBC⟩ := Finset.mem_filter.mp hB
        exact (M.submatNestedIso hBC).isConn_iff.mpr (hPConn B hBP)
      exact (prop_2_5_contractBlocks_isConn_iff _ _ hP_rest_conn hconn_b.nontrivial).mp hconn_b
  refine ⟨hQConn, ?_, h28.2.2⟩
  let Qfp := Q.toFinpartition
  let eParts : (Σ C : Qfp.parts, C.1) ≃ Σ C : Q.parts, C.1 :=
    { toFun := fun ⟨⟨C, hC⟩, u⟩ ↦
        ⟨⟨C, by rwa [PartialPartition.toFinpartition_parts] at hC⟩, u⟩
      invFun := fun ⟨⟨C, hC⟩, u⟩ ↦
        ⟨⟨C, by rw [PartialPartition.toFinpartition_parts]; exact hC⟩, u⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eqV := Qfp.equivSigmaParts.trans eParts
  refine ⟨{ toEquiv := eqV, map_mat := fun x y ↦ ?_ }⟩
  change M.mat x.1 y.1 =
    (SymMat.sigmaSum fun C : Q.parts ↦ M.submat C.1).mat (eqV x) (eqV y)
  by_cases h : (eqV x).1 = (eqV y).1
  · rw [SymMat.sigmaSum_mat_eq_of_fst_eq _ h]
    have hcast : ∀ {b₁ b₂ : Q.parts} (hb : b₁ = b₂) (z : b₂.1), (hb ▸ z : b₁.1).1 = z.1 := by
      intro b₁ b₂ hb z; subst hb; rfl
    exact congrArg (M.mat x.1) (hcast h (eqV y).2).symm
  · rw [SymMat.sigmaSum_mat_ne _ h]
    have hneC : (eqV x).1.1 ≠ (eqV y).1.1 := fun e ↦ h (Subtype.ext e)
    exact hnoCross _ (eqV x).1.2 _ (eqV y).1.2 hneC x.1 (eqV x).2.2 y.1 (eqV y).2.2

end Papers.arxiv_2309_05009
