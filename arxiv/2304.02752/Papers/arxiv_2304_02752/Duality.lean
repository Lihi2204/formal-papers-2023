module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Dense clusters in
   hypergraphs", arXiv:2304.02752, https://arxiv.org/abs/2304.02752. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02752.SpectralDecomposition
public import Papers.arxiv_2304_02752.WeightedHypergraph
public import Papers.arxiv_2304_02752.Witnesses

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02752.MinimaxLP

/-!
# Spectral Duality for Weighted and Unweighted Hypergraphs

This module formalizes Section 5 (`\label{dualty}`, lines 491–539) and the unweighted dual spectral
decomposition theorem from Section 1 (lines 115–121) of Yuly Billig's *"Dense clusters in
hypergraphs"* (`arXiv:2304.02752`), establishing recovery of the spectral decomposition from an
ordered block-partition optimal support matrix, construction of the dual optimal support matrix `B`,
duality of the spectral decomposition under `H ↦ H^*` with inverted densities, and concrete
weighted and unweighted multi-level duality witnesses.

## Main declarations

- `WeightedHypergraph.ofMultiHypergraph_dual`: exact compatibility of dualization with the
  unweighted unit-weight embedding `ofMultiHypergraph`.
- `WeightedHypergraph.isSpectralDecomposition_of_partition_colSum`,
  `WeightedHypergraph.eq_spectralDecomposition_of_partition_colSum`: Proposition `\label{recover}`
  characterizing `H.spectralDecomposition` via an ordered prefix-subhypergraph partition and a
  support matrix whose column sums match the block densities.
- `WeightedHypergraph.dualSupportMatrix`,
  `WeightedHypergraph.isSupportMatrix_dualSupportMatrix`,
  `WeightedHypergraph.colSum_dualSupportMatrix`,
  `WeightedHypergraph.colSum_dualSupportMatrix_eq_pairAlpha`: construction of the dual optimal
  support matrix `b_{ji} = s_j(A)^{-1} u_i^{-1} a_{ij} w_j` and verification of its support-matrix
  axioms and inverted column sums `\alpha_r^{-1}` on each dual factor.
- `WeightedHypergraph.spectralDecomposition_dual`,
  `WeightedHypergraph.spectralDecomposition_dual_densities`,
  `WeightedHypergraph.spectralDecomposition_dual_ofMultiHypergraph`,
  `WeightedHypergraph.spectralDecomposition_dual_densities_ofMultiHypergraph`: Theorem
  `\label{dual}` and its unweighted Section 1 specialization, proving
  `H.dual.spectralDecomposition = H.spectralDecomposition.reverse.map Prod.swap` with strictly
  decreasing positive inverted densities `\alpha_k^{-1} > \dots > \alpha_1^{-1} > 0`.
- `WeightedHypergraph.twoLevelWeightedWitness_dual_spec`,
  `WeightedHypergraph.threeLevelUnweightedWitness_dual_spec`: non-vacuous weighted (`2`-level) and
  unweighted (`3`-level) duality witnesses computing the primal and dual spectral decompositions,
  densities, and dual support matrices.

## Source correspondence

- `main.tex`:
  - Section 5 Theorem `\label{dual}` (lines 497–501):
    `WeightedHypergraph.spectralDecomposition_dual`,
    `WeightedHypergraph.spectralDecomposition_dual_densities`.
  - Section 5 Proposition `\label{recover}` (lines 505–518):
    `WeightedHypergraph.isSpectralDecomposition_of_partition_colSum`,
    `WeightedHypergraph.eq_spectralDecomposition_of_partition_colSum`.
  - Section 5 Dual optimal support matrix construction (lines 525–535):
    `WeightedHypergraph.dualSupportMatrix`,
    `WeightedHypergraph.isSupportMatrix_dualSupportMatrix`,
    `WeightedHypergraph.colSum_dualSupportMatrix`.
  - Section 1 Unweighted dual spectral decomposition theorem (lines 115–121):
    `WeightedHypergraph.ofMultiHypergraph_dual`,
    `WeightedHypergraph.spectralDecomposition_dual_ofMultiHypergraph`,
    `WeightedHypergraph.spectralDecomposition_dual_densities_ofMultiHypergraph`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2304_02752

namespace WeightedHypergraph

/-! ### Private summation, list-partition, and restriction helpers -/

section PrivateHelpers

variable {V E : Type*}

private lemma sum_filter_of_eq_zero {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (f : ι → ℝ) (hzero : ∀ x, ¬ P x → f x = 0) :
    ∑ x : ι, f x = ∑ x ∈ Finset.univ.filter P, f x := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> [rfl; exact hzero x ‹_›]

private lemma sum_restrict_verts_pred (H : WeightedHypergraph V E) (V₁ : Finset V) (E₁ : Finset E)
    (P : V → Prop) [DecidablePred P] (hP : ∀ v ∈ H.verts, v ∈ V₁ ↔ P v) (f : H.verts → ℝ) :
    ∑ j : (H.restrict V₁ E₁).verts, f ⟨j.1, (mem_restrict_verts_iff.mp j.2).1⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : H.verts ↦ P j.1), f j :=
  Finset.sum_bij (fun j _ ↦ ⟨j.1, (mem_restrict_verts_iff.mp j.2).1⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hP j.1 (mem_restrict_verts_iff.mp j.2).1).mp (mem_restrict_verts_iff.mp j.2).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H.verts → V) h)) (fun j hj ↦ ⟨⟨j.1,
      mem_restrict_verts_iff.mpr ⟨j.2, (hP j.1 j.2).mpr (Finset.mem_filter.mp hj).2⟩⟩,
      Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma sum_restrict_edges_pred (H : WeightedHypergraph V E) (V₁ : Finset V) (E₁ : Finset E)
    (P : E → Prop) [DecidablePred P] (hP : ∀ e ∈ H.edges, e ∈ E₁ ↔ P e) (f : H.edges → ℝ) :
    ∑ i : (H.restrict V₁ E₁).edges, f ⟨i.1, (mem_restrict_edges_iff.mp i.2).1⟩ =
      ∑ i ∈ Finset.univ.filter (fun i : H.edges ↦ P i.1), f i :=
  Finset.sum_bij (fun i _ ↦ ⟨i.1, (mem_restrict_edges_iff.mp i.2).1⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hP i.1 (mem_restrict_edges_iff.mp i.2).1).mp (mem_restrict_edges_iff.mp i.2).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H.edges → E) h)) (fun i hi ↦ ⟨⟨i.1,
      mem_restrict_edges_iff.mpr ⟨i.2, (hP i.1 i.2).mpr (Finset.mem_filter.mp hi).2⟩⟩,
      Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma pairAlpha_restrict (H : WeightedHypergraph V E) (V' : Finset V) (E' : Finset E)
    (A : Finset V) (B : Finset E) : (H.restrict V' E').pairAlpha A B = H.pairAlpha A B := by
  rw [pairAlpha_def, pairAlpha_def, wtE_def, wtE_def, wtV_def, wtV_def, restrict_eWeight,
    restrict_vWeight]

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] (L : List (Finset α)) (x : α) :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, x ∈ s := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma foldr_union_reverse {α : Type*} [DecidableEq α] (L : List (Finset α)) :
    L.reverse.foldr (· ∪ ·) ∅ = L.foldr (· ∪ ·) ∅ := by
  ext x
  rw [mem_foldr_union_iff, mem_foldr_union_iff]
  simp

private lemma foldr_union_drop_eq_sdiff {α : Type*} [DecidableEq α] {M : List (Finset α)}
    (hdisj : M.Pairwise Disjoint) {T : Finset α} (hT : M.foldr (· ∪ ·) ∅ = T) (k : ℕ) :
    (M.drop k).foldr (· ∪ ·) ∅ = T \ (M.take k).foldr (· ∪ ·) ∅ := by
  have hsplit : M.take k ++ M.drop k = M := List.take_append_drop k M
  have hdisj' : (M.take k ++ M.drop k).Pairwise Disjoint := by rw [hsplit]; exact hdisj
  have hcross := (List.pairwise_append.mp hdisj').2.2
  ext x
  simp only [Finset.mem_sdiff, mem_foldr_union_iff]
  constructor
  · rintro ⟨s, hs, hxs⟩
    refine ⟨?_, ?_⟩
    · rw [← hT, mem_foldr_union_iff]
      exact ⟨s, hsplit ▸ List.mem_append_right _ hs, hxs⟩
    · rintro ⟨t, ht, hxt⟩
      exact Finset.disjoint_left.mp (hcross t ht s hs) hxt hxs
  · rintro ⟨hxT, hnot⟩
    rw [← hT, mem_foldr_union_iff] at hxT
    obtain ⟨s, hs, hxs⟩ := hxT
    rw [← hsplit, List.mem_append] at hs
    rcases hs with hs_take | hs_drop
    · exact False.elim (hnot ⟨s, hs_take, hxs⟩)
    · exact ⟨s, hs_drop, hxs⟩

private lemma isSupportMatrix_restrict_sdiff [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V₁ : Finset V} {E₁ : Finset E}
    (hblock₁ : ∀ (i : H.edges) (j : H.verts), (i : E) ∉ E₁ → (j : V) ∈ V₁ → A i j = 0) :
    (H.restrict (H.verts \ V₁) (H.edges \ E₁)).IsSupportMatrix
      (Matrix.of fun (iQ : (H.restrict (H.verts \ V₁) (H.edges \ E₁)).edges)
          (jQ : (H.restrict (H.verts \ V₁) (H.edges \ E₁)).verts) ↦
        A ⟨iQ.1, (mem_restrict_edges_iff.mp iQ.2).1⟩
          ⟨jQ.1, (mem_restrict_verts_iff.mp jQ.2).1⟩) := by
  classical
  let Q := H.restrict (H.verts \ V₁) (H.edges \ E₁)
  let AQ : Matrix Q.edges Q.verts ℝ := Matrix.of fun iQ jQ ↦
    A ⟨iQ.1, (mem_restrict_edges_iff.mp iQ.2).1⟩ ⟨jQ.1, (mem_restrict_verts_iff.mp jQ.2).1⟩
  refine ⟨fun iQ jQ ↦ hA.nonneg _ _, fun iQ jQ hj_not ↦
    hA.eq_zero_of_notMem _ _ fun hinc ↦ hj_not (mem_restrict_inc_iff.mpr
      ⟨(mem_restrict_edges_iff.mp iQ.2).1, (mem_restrict_edges_iff.mp iQ.2).2, hinc,
        (mem_restrict_verts_iff.mp jQ.2).2⟩), fun iQ ↦ ?_⟩
  have hiQ_not := (Finset.mem_sdiff.mp (mem_restrict_edges_iff.mp iQ.2).2).2
  let iH : H.edges := ⟨iQ.1, (mem_restrict_edges_iff.mp iQ.2).1⟩
  rw [show (∑ jQ : Q.verts, Q.vWeight jQ * AQ iQ jQ) =
      ∑ jH : H.verts, H.vWeight jH * A iH jH from by
    rw [sum_filter_of_eq_zero (fun jH : H.verts ↦ (jH : V) ∉ V₁) _ fun jH hjH ↦ by
        rw [not_not] at hjH; rw [hblock₁ iH jH hiQ_not hjH, mul_zero],
      ← sum_restrict_verts_pred H (H.verts \ V₁) (H.edges \ E₁) (· ∉ V₁)
        (fun v hv ↦ by simp [hv])]
    rfl, hA.weighted_row_sum iH, restrict_eWeight]

private lemma colSum_restrict_sdiff [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} {A : Matrix H.edges H.verts ℝ}
    {V₁ : Finset V} {E₁ : Finset E}
    (hblock₂ : ∀ (i : H.edges) (j : H.verts), (i : E) ∈ E₁ → (j : V) ∉ V₁ → A i j = 0)
    (jQ : (H.restrict (H.verts \ V₁) (H.edges \ E₁)).verts) :
    colSum (H := H.restrict (H.verts \ V₁) (H.edges \ E₁))
        (Matrix.of fun iQ jQ' ↦
          A ⟨iQ.1, (mem_restrict_edges_iff.mp iQ.2).1⟩
            ⟨jQ'.1, (mem_restrict_verts_iff.mp jQ'.2).1⟩) jQ =
      colSum A ⟨jQ.1, (mem_restrict_verts_iff.mp jQ.2).1⟩ := by
  classical
  have hjQ_not := (Finset.mem_sdiff.mp (mem_restrict_verts_iff.mp jQ.2).2).2
  let jH : H.verts := ⟨jQ.1, (mem_restrict_verts_iff.mp jQ.2).1⟩
  rw [colSum_def, colSum_def, sum_filter_of_eq_zero (fun iH : H.edges ↦ (iH : E) ∉ E₁) _
      fun iH hiH ↦ by rw [not_not] at hiH; exact hblock₂ iH jH hiH hjQ_not,
    ← sum_restrict_edges_pred H (H.verts \ V₁) (H.edges \ E₁) (· ∉ E₁) (fun e he ↦ by simp [he])]
  rfl

end PrivateHelpers

/-! ### Unweighted dual compatibility -/

section UnweightedDual

variable {V E : Type*}

/-- Dualizing an unweighted hypergraph `ofMultiHypergraph base` coincides identically with
`ofMultiHypergraph base.dual`. -/
@[simp, grind =] lemma ofMultiHypergraph_dual (base : MultiHypergraph V E) :
    (ofMultiHypergraph base).dual = ofMultiHypergraph base.dual := rfl

end UnweightedDual

/-! ### Proposition `\label{recover}`: recovering the spectral decomposition -/

section Recover

variable {V E : Type*}

/-- **Recovery of the spectral decomposition from an optimal partition and support matrix.**
Given an ordered partition `factors` of `H.verts` and `H.edges` with nonempty vertex blocks,
prefix subhypergraph closures, strictly decreasing block densities, and a support matrix `A` whose
column sums equal `H.pairAlpha p.1 p.2` on each block `p ∈ factors`, `factors` satisfies
`IsSpectralDecomposition H factors`. -/
theorem isSpectralDecomposition_of_partition_colSum [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {factors : List (Finset V × Finset E)}
    (hne : ∀ p ∈ factors, p.1.Nonempty)
    (hdisjV : (factors.map Prod.fst).Pairwise Disjoint)
    (hcovV : ∀ v : V, v ∈ H.verts ↔ ∃ p ∈ factors, v ∈ p.1)
    (hdisjE : (factors.map Prod.snd).Pairwise Disjoint)
    (hcovE : ∀ e : E, e ∈ H.edges ↔ ∃ p ∈ factors, e ∈ p.2)
    (hsub_prefix : ∀ t : ℕ, H.IsSubhypergraphPair
      (((factors.take t).map Prod.fst).foldr (· ∪ ·) ∅)
      (((factors.take t).map Prod.snd).foldr (· ∪ ·) ∅))
    (hgt : (factors.map (fun p ↦ H.pairAlpha p.1 p.2)).Pairwise (· > ·))
    (hA_exists : ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧
      ∀ p ∈ factors, ∀ j : H.verts, (j : V) ∈ p.1 → colSum A j = H.pairAlpha p.1 p.2) :
    IsSpectralDecomposition H factors := by
  induction factors generalizing H with
  | nil =>
    rw [isSpectralDecomposition_nil_iff]
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_,
        Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_⟩
    · obtain ⟨p, hp, _⟩ := (hcovV v).mp hv; simp at hp
    · obtain ⟨p, hp, _⟩ := (hcovE e).mp he; simp at hp
  | cons p rest ih =>
    let V₁ := p.1; let E₁ := p.2
    have hp_mem : p ∈ p :: rest := List.mem_cons_self
    have hV₁ : V₁.Nonempty := hne p hp_mem
    have hsub₁ : H.IsSubhypergraphPair V₁ E₁ := by
      simpa using hsub_prefix 1
    have hV : H.verts.Nonempty := ⟨hV₁.choose, hsub₁.1 hV₁.choose_spec⟩
    obtain ⟨A, hA, hcol⟩ := hA_exists
    have hgt_rest : ∀ q ∈ rest, H.pairAlpha q.1 q.2 < H.pairAlpha V₁ E₁ := fun q hq ↦
      (List.pairwise_cons.mp hgt).1 (H.pairAlpha q.1 q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hsMax_le : sMax A ≤ H.pairAlpha V₁ E₁ := by
      have hne_verts : Nonempty H.verts := ⟨⟨hV.choose, hV.choose_spec⟩⟩
      refine (sMax_le_iff A).mpr fun j ↦ ?_
      obtain ⟨q, hq_mem, hjq⟩ := (hcovV j.1).mp j.2
      rcases List.mem_cons.mp hq_mem with hqp | hq_rest
      · rw [hqp] at hjq
        exact (hcol p hp_mem j hjq).le
      · exact (hcol q (List.mem_cons_of_mem p hq_rest) j hjq).le.trans (hgt_rest q hq_rest).le
    have hα₁_eq : H.pairAlpha V₁ E₁ = H.maxSubhypergraphAlpha :=
      le_antisymm (pairAlpha_le_maxSubhypergraphAlpha hsub₁ hV₁)
        ((maxSubhypergraphAlpha_le_sMax hpos hA).trans hsMax_le)
    let Q := H.restrict (H.verts \ V₁) (H.edges \ E₁)
    have hblock := hA.block_decomposition_of_colSum_eq hpos hsub₁ rfl (hcol p hp_mem)
    let AQ : Matrix Q.edges Q.verts ℝ := Matrix.of fun iQ jQ ↦
      A ⟨iQ.1, (mem_restrict_edges_iff.mp iQ.2).1⟩ ⟨jQ.1, (mem_restrict_verts_iff.mp jQ.2).1⟩
    have hAQ : Q.IsSupportMatrix AQ := isSupportMatrix_restrict_sdiff hA hblock.1
    have hcolAQ : ∀ jQ : Q.verts,
        colSum AQ jQ = colSum A ⟨jQ.1, (mem_restrict_verts_iff.mp jQ.2).1⟩ :=
      colSum_restrict_sdiff hblock.2
    have hQverts : Q.verts = H.verts \ V₁ := restrict_verts_eq Finset.sdiff_subset
    have hQedges : Q.edges = H.edges \ E₁ := restrict_edges_eq Finset.sdiff_subset
    have hdrop : (H.verts \ V₁).Nonempty → Q.maxSubhypergraphAlpha < H.maxSubhypergraphAlpha := by
      intro hQne
      obtain ⟨jQ₀, hjQ₀⟩ := exists_colSum_eq_sMax AQ (hQverts ▸ hQne)
      have hjQ₀_sdiff : jQ₀.1 ∈ H.verts \ V₁ := hQverts ▸ jQ₀.2
      obtain ⟨hjQ₀_H, hjQ₀_not⟩ := Finset.mem_sdiff.mp hjQ₀_sdiff
      obtain ⟨q, hq_mem, hjQ₀_q⟩ := (hcovV jQ₀.1).mp hjQ₀_H
      have hq_rest : q ∈ rest := (List.mem_cons.mp hq_mem).elim
        (fun h ↦ False.elim (hjQ₀_not (by rwa [h] at hjQ₀_q))) id
      have hcol_q : sMax AQ = H.pairAlpha q.1 q.2 := by
        rw [← hjQ₀, hcolAQ jQ₀]
        exact hcol q (List.mem_cons_of_mem p hq_rest) ⟨jQ₀.1, hjQ₀_H⟩ hjQ₀_q
      have hQ_le := maxSubhypergraphAlpha_le_sMax (hasPosWeights_restrict hpos _ _) hAQ
      linarith [hgt_rest q hq_rest]
    obtain ⟨hV₁_max, hE₁_max⟩ := eq_maxDensest_of_quotient_lt hpos
      (fun _ he ↦ hs.inc_nonempty he) hsub₁ hV₁ hα₁_eq hdrop
    have hQstand : Q.IsStanding := by
      have hst := isStanding_restrict_sdiff_maxDensest hpos hs hV
      rwa [← hV₁_max, ← hE₁_max] at hst
    have hdisjV_pair := List.pairwise_cons.mp hdisjV
    have hdisjE_pair := List.pairwise_cons.mp hdisjE
    have hcovV_Q : ∀ v : V, v ∈ Q.verts ↔ ∃ q ∈ rest, v ∈ q.1 := fun v ↦ by
      rw [hQverts, Finset.mem_sdiff, hcovV]
      refine ⟨fun ⟨⟨q, hq_mem, hvq⟩, hv_not⟩ ↦ ?_, fun ⟨q, hq_rest, hvq⟩ ↦ ?_⟩
      · exact ⟨q, (List.mem_cons.mp hq_mem).elim
          (fun h ↦ False.elim (hv_not (by rwa [h] at hvq))) id, hvq⟩
      · refine ⟨⟨q, List.mem_cons_of_mem p hq_rest, hvq⟩, fun hv₁ ↦ ?_⟩
        exact Finset.disjoint_left.mp
          (hdisjV_pair.1 q.1 (List.mem_map.mpr ⟨q, hq_rest, rfl⟩)) hv₁ hvq
    have hcovE_Q : ∀ e : E, e ∈ Q.edges ↔ ∃ q ∈ rest, e ∈ q.2 := fun e ↦ by
      rw [hQedges, Finset.mem_sdiff, hcovE]
      refine ⟨fun ⟨⟨q, hq_mem, heq⟩, he_not⟩ ↦ ?_, fun ⟨q, hq_rest, heq⟩ ↦ ?_⟩
      · exact ⟨q, (List.mem_cons.mp hq_mem).elim
          (fun h ↦ False.elim (he_not (by rwa [h] at heq))) id, heq⟩
      · refine ⟨⟨q, List.mem_cons_of_mem p hq_rest, heq⟩, fun he₁ ↦ ?_⟩
        exact Finset.disjoint_left.mp
          (hdisjE_pair.1 q.2 (List.mem_map.mpr ⟨q, hq_rest, rfl⟩)) he₁ heq
    have hsub_Q : ∀ t : ℕ, Q.IsSubhypergraphPair
        (((rest.take t).map Prod.fst).foldr (· ∪ ·) ∅)
        (((rest.take t).map Prod.snd).foldr (· ∪ ·) ∅) := by
      intro t
      let Ut := ((rest.take t).map Prod.fst).foldr (· ∪ ·) ∅
      let Ft := ((rest.take t).map Prod.snd).foldr (· ∪ ·) ∅
      have hH_sub : H.IsSubhypergraphPair (V₁ ∪ Ut) (E₁ ∪ Ft) := by
        simpa only [List.take_succ_cons, List.map_cons, List.foldr_cons] using hsub_prefix (t + 1)
      have hUt_sub : Ut ⊆ Q.verts := fun v hv ↦ by
        rw [mem_foldr_union_iff] at hv
        obtain ⟨S', hS', hvS'⟩ := hv
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hS'
        exact (hcovV_Q v).mpr ⟨q, List.mem_of_mem_take hq, hvS'⟩
      have hFt_sub : Ft ⊆ Q.edges := fun e he ↦ by
        rw [mem_foldr_union_iff] at he
        obtain ⟨S', hS', heS'⟩ := he
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hS'
        exact (hcovE_Q e).mpr ⟨q, List.mem_of_mem_take hq, heS'⟩
      refine ⟨hUt_sub, hFt_sub, fun e he v hv ↦ ?_⟩
      rcases mem_restrict_inc_iff.mp hv with ⟨_, _, hv_inc, hv_sdiff⟩
      have hv_not := (Finset.mem_sdiff.mp hv_sdiff).2
      rcases Finset.mem_union.mp
          (hH_sub.2.2 e (Finset.mem_union_right E₁ he) hv_inc) with hv₁ | hvU
      · exact False.elim (hv_not hv₁)
      · exact hvU
    have hgt_Q : (rest.map (fun q ↦ Q.pairAlpha q.1 q.2)).Pairwise (· > ·) := by
      rw [show rest.map (fun q ↦ Q.pairAlpha q.1 q.2) =
          rest.map (fun q ↦ H.pairAlpha q.1 q.2) from
        List.map_congr_left fun q _ ↦ pairAlpha_restrict H _ _ q.1 q.2]
      exact (List.pairwise_cons.mp hgt).2
    have hAQ_col : ∀ q ∈ rest, ∀ jQ : Q.verts,
        (jQ : V) ∈ q.1 → colSum AQ jQ = Q.pairAlpha q.1 q.2 := by
      intro q hq jQ hjQ
      rw [hcolAQ jQ, pairAlpha_restrict]
      exact hcol q (List.mem_cons_of_mem p hq) ⟨jQ.1, (mem_restrict_verts_iff.mp jQ.2).1⟩ hjQ
    rw [isSpectralDecomposition_cons_iff]
    refine ⟨hV, Prod.ext hV₁_max hE₁_max, ih (hasPosWeights_restrict hpos _ _) hQstand
      (fun q hq ↦ hne q (List.mem_cons_of_mem p hq)) hdisjV_pair.2 hcovV_Q
      hdisjE_pair.2 hcovE_Q hsub_Q hgt_Q ⟨AQ, hAQ, hAQ_col⟩⟩

/-- Equality form of `isSpectralDecomposition_of_partition_colSum`: any ordered partition
satisfying the partition, prefix-subhypergraph, density-descent, and column-sum hypotheses equals
`H.spectralDecomposition`. -/
theorem eq_spectralDecomposition_of_partition_colSum [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {factors : List (Finset V × Finset E)}
    (hne : ∀ p ∈ factors, p.1.Nonempty)
    (hdisjV : (factors.map Prod.fst).Pairwise Disjoint)
    (hcovV : ∀ v : V, v ∈ H.verts ↔ ∃ p ∈ factors, v ∈ p.1)
    (hdisjE : (factors.map Prod.snd).Pairwise Disjoint)
    (hcovE : ∀ e : E, e ∈ H.edges ↔ ∃ p ∈ factors, e ∈ p.2)
    (hsub_prefix : ∀ t : ℕ, H.IsSubhypergraphPair
      (((factors.take t).map Prod.fst).foldr (· ∪ ·) ∅)
      (((factors.take t).map Prod.snd).foldr (· ∪ ·) ∅))
    (hgt : (factors.map (fun p ↦ H.pairAlpha p.1 p.2)).Pairwise (· > ·))
    (hA_exists : ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧
      ∀ p ∈ factors, ∀ j : H.verts, (j : V) ∈ p.1 → colSum A j = H.pairAlpha p.1 p.2) :
    factors = H.spectralDecomposition :=
  eq_spectralDecomposition_of_isSpectralDecomposition
    (isSpectralDecomposition_of_partition_colSum hpos hs hne hdisjV hcovV hdisjE hcovE
      hsub_prefix hgt hA_exists)

end Recover

/-! ### Dual optimal support matrix -/

section DualSupportMatrix

variable {V E : Type*}

/-- Constructs the dual matrix `B : Matrix H.dual.edges H.dual.verts ℝ` associated with a support
matrix `A` of `H`, with entries `b_{ji} = s_j(A)^{-1} u_i^{-1} a_{ij} w_j`. -/
noncomputable def dualSupportMatrix (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) : Matrix H.dual.edges H.dual.verts ℝ :=
  Matrix.of fun j i ↦ (colSum A j)⁻¹ * (H.eWeight (i : E))⁻¹ * A i j * H.vWeight (j : V)

/-- Definitional unfolding of `dualSupportMatrix H A`. -/
lemma dualSupportMatrix_def (H : WeightedHypergraph V E) (A : Matrix H.edges H.verts ℝ) :
    dualSupportMatrix H A =
      Matrix.of fun (j : H.dual.edges) (i : H.dual.verts) ↦
        (colSum A j)⁻¹ * (H.eWeight (i : E))⁻¹ * A i j * H.vWeight (j : V) :=
  rfl

/-- Entry evaluation of `dualSupportMatrix H A`. -/
@[simp, grind =] lemma dualSupportMatrix_apply (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (j : H.dual.edges) (i : H.dual.verts) :
    dualSupportMatrix H A j i =
      (colSum A j)⁻¹ * (H.eWeight (i : E))⁻¹ * A i j * H.vWeight (j : V) :=
  rfl

/-- When `A` is a support matrix of `H` whose column sums match the spectral factor densities on
every factor `p ∈ H.spectralDecomposition`, `dualSupportMatrix H A` is a valid support matrix for
`H.dual`. -/
theorem isSupportMatrix_dualSupportMatrix [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (hcol : ∀ p ∈ H.spectralDecomposition, ∀ j : H.verts, (j : V) ∈ p.1 →
      colSum A j = H.pairAlpha p.1 p.2) :
    H.dual.IsSupportMatrix (dualSupportMatrix H A) := by
  refine ⟨fun j i ↦ ?_, fun j i hi_not ↦ ?_, fun j ↦ ?_⟩
  · rw [dualSupportMatrix_apply]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (colSum_nonneg_of_isSupportMatrix hA j))
      (inv_nonneg.mpr (hpos.eWeight_nonneg i.2))) (hA.nonneg i j)) (hpos.vWeight_nonneg j.2)
  · rw [dualSupportMatrix_apply]
    have hj_not : (j : V) ∉ H.inc (i : E) := fun hinc ↦
      hi_not (by rw [dual_inc, mem_incEdges_iff]; exact ⟨i.2, hinc⟩)
    rw [hA.eq_zero_of_notMem i j hj_not, mul_zero, zero_mul]
  · obtain ⟨p, hp, hj_p⟩ := (mem_verts_iff_exists_mem_spectralDecomposition hpos hs j.1).mp j.2
    have hcol_ne : colSum A j ≠ 0 := by
      rw [hcol p hp j hj_p]
      exact (spectralDecomposition_pairAlpha_pos hpos hs hp).ne'
    have hterm : ∀ i : H.dual.verts, H.dual.vWeight i * dualSupportMatrix H A j i =
        ((colSum A j)⁻¹ * H.vWeight j) * A i j := fun i ↦ by
      rw [dual_vWeight, dualSupportMatrix_apply]
      have hue_ne : H.eWeight i.1 ≠ 0 := hpos.eWeight_ne_zero i.2
      field_simp
    calc
      ∑ i : H.dual.verts, H.dual.vWeight i * dualSupportMatrix H A j i
        = ∑ i : H.edges, ((colSum A j)⁻¹ * H.vWeight j) * A i j :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = ((colSum A j)⁻¹ * H.vWeight j) * colSum A j := by
          rw [← Finset.mul_sum]; rfl
      _ = H.dual.eWeight j := by
          rw [dual_eWeight]
          field_simp

/-- On every factor `p ∈ H.spectralDecomposition` and every dual vertex `i : H.dual.verts` with
`(i : E) ∈ p.2`, the column sum of `dualSupportMatrix H A` equals `(H.pairAlpha p.1 p.2)⁻¹`. -/
theorem colSum_dualSupportMatrix [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (hcol : ∀ p ∈ H.spectralDecomposition, ∀ j : H.verts, (j : V) ∈ p.1 →
      colSum A j = H.pairAlpha p.1 p.2)
    {p : Finset V × Finset E} (hp : p ∈ H.spectralDecomposition)
    (i : H.dual.verts) (hi : (i : E) ∈ p.2) :
    colSum (dualSupportMatrix H A) i = (H.pairAlpha p.1 p.2)⁻¹ := by
  have hblock := hA.block_decomposition_of_spectral_colSum hpos hs hcol p hp
  have hterm : ∀ j : H.dual.edges, dualSupportMatrix H A j i =
      (H.pairAlpha p.1 p.2)⁻¹ * (H.eWeight i)⁻¹ * (H.vWeight j * A i j) := fun j ↦ by
    rw [dualSupportMatrix_apply]
    by_cases hj : (j : V) ∈ p.1
    · rw [hcol p hp j hj]; ring
    · rw [(hblock i j).1 hi hj]; ring
  calc
    colSum (dualSupportMatrix H A) i
      = ∑ j : H.dual.edges, dualSupportMatrix H A j i := colSum_def _ _
    _ = ∑ j : H.verts, (H.pairAlpha p.1 p.2)⁻¹ * (H.eWeight i)⁻¹ * (H.vWeight j * A i j) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (H.pairAlpha p.1 p.2)⁻¹ * (H.eWeight i)⁻¹ * ∑ j : H.verts, H.vWeight j * A i j := by
        rw [← Finset.mul_sum]
    _ = (H.pairAlpha p.1 p.2)⁻¹ * (H.eWeight i)⁻¹ * H.eWeight i := by
        rw [hA.weighted_row_sum i]
    _ = (H.pairAlpha p.1 p.2)⁻¹ := by
        have hue_ne : H.eWeight i.1 ≠ 0 := hpos.eWeight_ne_zero i.2
        field_simp

/-- Dual-density form of `colSum_dualSupportMatrix`: on each factor `p ∈ H.spectralDecomposition`
and dual vertex `i : H.dual.verts` with `(i : E) ∈ p.2`, `colSum (dualSupportMatrix H A) i` equals
`H.dual.pairAlpha p.2 p.1`. -/
theorem colSum_dualSupportMatrix_eq_pairAlpha [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (hcol : ∀ p ∈ H.spectralDecomposition, ∀ j : H.verts, (j : V) ∈ p.1 →
      colSum A j = H.pairAlpha p.1 p.2)
    {p : Finset V × Finset E} (hp : p ∈ H.spectralDecomposition)
    (i : H.dual.verts) (hi : (i : E) ∈ p.2) :
    colSum (dualSupportMatrix H A) i = H.dual.pairAlpha p.2 p.1 := by
  rw [colSum_dualSupportMatrix hpos hs hA hcol hp i hi, pairAlpha_dual]

end DualSupportMatrix

/-! ### Theorem `\label{dual}` and Section 1 unweighted dual theorem -/

section SpectralDuality

variable {V E : Type*}

/-- **Spectral decomposition duality.** Under positive weights and the standing assumptions, the
spectral decomposition of the dual hypergraph `H.dual` is the reverse of `H.spectralDecomposition`
with each factor `(V_r, E_r)` swapped to `(E_r, V_r)`. -/
theorem spectralDecomposition_dual [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    H.dual.spectralDecomposition = H.spectralDecomposition.reverse.map Prod.swap := by
  let S := H.spectralDecomposition
  let L := S.reverse.map Prod.swap
  have hL_ne : ∀ q ∈ L, q.1.Nonempty := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (mem_spectralDecomposition_nonempty hpos hs (List.mem_reverse.mp hp)).2
  have hL_disjV : (L.map Prod.fst).Pairwise Disjoint := by
    rw [show L.map Prod.fst = (S.map Prod.snd).reverse by
      simp [L, List.map_reverse, List.map_map, Function.comp_def]]
    exact List.pairwise_reverse.mpr
      ((spectralDecomposition_edges_pairwise_disjoint hpos hs).imp fun h ↦ h.symm)
  have hL_covV : ∀ e : E, e ∈ H.dual.verts ↔ ∃ q ∈ L, e ∈ q.1 := fun e ↦ by
    rw [dual_verts, mem_edges_iff_exists_mem_spectralDecomposition hpos hs e]
    constructor
    · rintro ⟨p, hp, hep⟩
      exact ⟨p.swap, List.mem_map.mpr ⟨p, List.mem_reverse.mpr hp, rfl⟩, hep⟩
    · rintro ⟨q, hq, heq⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨p, List.mem_reverse.mp hp, heq⟩
  have hL_disjE : (L.map Prod.snd).Pairwise Disjoint := by
    rw [show L.map Prod.snd = (S.map Prod.fst).reverse by
      simp [L, List.map_reverse, List.map_map, Function.comp_def]]
    exact List.pairwise_reverse.mpr
      ((spectralDecomposition_verts_pairwise_disjoint hpos hs).imp fun h ↦ h.symm)
  have hL_covE : ∀ v : V, v ∈ H.dual.edges ↔ ∃ q ∈ L, v ∈ q.2 := fun v ↦ by
    rw [dual_edges, mem_verts_iff_exists_mem_spectralDecomposition hpos hs v]
    constructor
    · rintro ⟨p, hp, hvp⟩
      exact ⟨p.swap, List.mem_map.mpr ⟨p, List.mem_reverse.mpr hp, rfl⟩, hvp⟩
    · rintro ⟨q, hq, hvq⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨p, List.mem_reverse.mp hp, hvq⟩
  have hL_sub : ∀ t : ℕ, H.dual.IsSubhypergraphPair
      (((L.take t).map Prod.fst).foldr (· ∪ ·) ∅)
      (((L.take t).map Prod.snd).foldr (· ∪ ·) ∅) := by
    intro t
    let k := S.length - t
    have hfst_eq : ((L.take t).map Prod.fst).foldr (· ∪ ·) ∅ =
        H.edges \ (((S.take k).map Prod.snd).foldr (· ∪ ·) ∅) := by
      have hmap : (L.take t).map Prod.fst = ((S.drop k).map Prod.snd).reverse := by
        simp [L, List.take_reverse, List.map_reverse, List.map_map, Function.comp_def, k]
      rw [hmap, foldr_union_reverse, List.map_drop, List.map_take]
      exact foldr_union_drop_eq_sdiff (spectralDecomposition_edges_pairwise_disjoint hpos hs)
        (foldr_union_spectralDecomposition_edges hpos hs) k
    have hsnd_eq : ((L.take t).map Prod.snd).foldr (· ∪ ·) ∅ =
        H.verts \ (((S.take k).map Prod.fst).foldr (· ∪ ·) ∅) := by
      have hmap : (L.take t).map Prod.snd = ((S.drop k).map Prod.fst).reverse := by
        simp [L, List.take_reverse, List.map_reverse, List.map_map, Function.comp_def, k]
      rw [hmap, foldr_union_reverse, List.map_drop, List.map_take]
      exact foldr_union_drop_eq_sdiff (spectralDecomposition_verts_pairwise_disjoint hpos hs)
        (foldr_union_spectralDecomposition_verts hpos hs) k
    rw [hfst_eq, hsnd_eq]
    have hsub_k := isSubhypergraphPair_take_spectralDecomposition hpos hs k
    exact isQuotientPair_iff_dual_isSubhypergraphPair.mp
      ((isSubhypergraphPair_iff_isQuotientPair_sdiff hsub_k.1 hsub_k.2.1).mp hsub_k)
  have hL_gt : (L.map (fun q ↦ H.dual.pairAlpha q.1 q.2)).Pairwise (· > ·) := by
    have hmap : L.map (fun q ↦ H.dual.pairAlpha q.1 q.2) =
        (S.map (fun p ↦ (H.pairAlpha p.1 p.2)⁻¹)).reverse := by
      simp [L, List.map_reverse, List.map_map, Function.comp_def]
    rw [hmap, List.pairwise_reverse, List.pairwise_map]
    exact ((List.pairwise_map.mp (spectralDecomposition_pairAlpha_pairwise_gt hpos hs)).imp_of_mem)
      fun {p₁ p₂} _ hp₂ hgt ↦ inv_strictAnti₀
        (spectralDecomposition_pairAlpha_pos hpos hs hp₂) hgt
  obtain ⟨A, hA, hcol, _⟩ := exists_isSupportMatrix_spectral_colSum hpos hs
  have hB_exists : ∃ B : Matrix H.dual.edges H.dual.verts ℝ,
      H.dual.IsSupportMatrix B ∧
        ∀ q ∈ L, ∀ i : H.dual.verts, (i : E) ∈ q.1 → colSum B i = H.dual.pairAlpha q.1 q.2 := by
    refine ⟨dualSupportMatrix H A, isSupportMatrix_dualSupportMatrix hpos hs hA hcol, ?_⟩
    intro q hq i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact colSum_dualSupportMatrix_eq_pairAlpha hpos hs hA hcol (List.mem_reverse.mp hp) i hi
  exact (eq_spectralDecomposition_of_partition_colSum ((hasPosWeights_dual_iff H).mpr hpos)
    ((isStanding_dual_iff H).mpr hs) hL_ne hL_disjV hL_covV hL_disjE hL_covE hL_sub hL_gt
    hB_exists).symm

/-- Density-list equality for the dual spectral decomposition. -/
theorem spectralDecomposition_dual_map_pairAlpha [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    H.dual.spectralDecomposition.map (fun p ↦ H.dual.pairAlpha p.1 p.2) =
      (H.spectralDecomposition.map (fun p ↦ (H.pairAlpha p.1 p.2)⁻¹)).reverse := by
  rw [spectralDecomposition_dual H hpos hs]
  simp [List.map_reverse, List.map_map, Function.comp_def]

/-- **Inverted densities of the dual spectral decomposition.** The factor densities of `H.dual`
are `(α_k⁻¹, ..., α_1⁻¹)` in reverse order, strictly decreasing and strictly positive. -/
theorem spectralDecomposition_dual_densities [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    H.dual.spectralDecomposition.map (fun p ↦ H.dual.pairAlpha p.1 p.2) =
        (H.spectralDecomposition.map (fun p ↦ (H.pairAlpha p.1 p.2)⁻¹)).reverse ∧
      (H.dual.spectralDecomposition.map (fun p ↦ H.dual.pairAlpha p.1 p.2)).Pairwise (· > ·) ∧
      ∀ p ∈ H.dual.spectralDecomposition, 0 < H.dual.pairAlpha p.1 p.2 :=
  ⟨spectralDecomposition_dual_map_pairAlpha H hpos hs,
   spectralDecomposition_pairAlpha_pairwise_gt ((hasPosWeights_dual_iff H).mpr hpos)
     ((isStanding_dual_iff H).mpr hs),
   fun _ hp ↦ spectralDecomposition_pairAlpha_pos ((hasPosWeights_dual_iff H).mpr hpos)
     ((isStanding_dual_iff H).mpr hs) hp⟩

/-- **Unweighted dual spectral decomposition theorem.** For an unweighted hypergraph
`ofMultiHypergraph base` satisfying the standing assumption, the spectral decomposition of
`ofMultiHypergraph base.dual` is the reversed factor-swapped list of
`(ofMultiHypergraph base).spectralDecomposition`. -/
theorem spectralDecomposition_dual_ofMultiHypergraph [DecidableEq V] [DecidableEq E]
    (base : MultiHypergraph V E) (hs : (ofMultiHypergraph base).IsStanding) :
    (ofMultiHypergraph base.dual).spectralDecomposition =
      (ofMultiHypergraph base).spectralDecomposition.reverse.map Prod.swap := by
  rw [← ofMultiHypergraph_dual]
  exact spectralDecomposition_dual (ofMultiHypergraph base)
    (ofMultiHypergraph_hasPosWeights base) hs

/-- **Inverted densities of the unweighted dual spectral decomposition.** For an unweighted
standing hypergraph `ofMultiHypergraph base`, the factor densities of `ofMultiHypergraph base.dual`
are the reversed reciprocals of those of `ofMultiHypergraph base`, strictly decreasing and strictly
positive. -/
theorem spectralDecomposition_dual_densities_ofMultiHypergraph [DecidableEq V] [DecidableEq E]
    (base : MultiHypergraph V E) (hs : (ofMultiHypergraph base).IsStanding) :
    (ofMultiHypergraph base.dual).spectralDecomposition.map
          (fun p ↦ (ofMultiHypergraph base.dual).pairAlpha p.1 p.2) =
        ((ofMultiHypergraph base).spectralDecomposition.map
          (fun p ↦ ((ofMultiHypergraph base).pairAlpha p.1 p.2)⁻¹)).reverse ∧
      ((ofMultiHypergraph base.dual).spectralDecomposition.map
        (fun p ↦ (ofMultiHypergraph base.dual).pairAlpha p.1 p.2)).Pairwise (· > ·) ∧
      ∀ p ∈ (ofMultiHypergraph base.dual).spectralDecomposition,
        0 < (ofMultiHypergraph base.dual).pairAlpha p.1 p.2 := by
  rw [← ofMultiHypergraph_dual]
  exact spectralDecomposition_dual_densities (ofMultiHypergraph base)
    (ofMultiHypergraph_hasPosWeights base) hs

end SpectralDuality

/-! ### Non-vacuity duality witnesses (weighted 2-level & unweighted 3-level) -/

section Witnesses

/-- **Weighted 2-level duality witness.** Computes
`twoLevelWeightedHypergraph.spectralDecomposition` and
`twoLevelWeightedHypergraph.dual.spectralDecomposition` via
`eq_spectralDecomposition_of_partition_colSum` and `spectralDecomposition_dual`, verifying the
inverted dual densities `4 / 5 > 1 / 2 > 0` and support-matrix validity of
`dualSupportMatrix twoLevelWeightedHypergraph twoLevelWeightedA`. -/
theorem twoLevelWeightedWitness_dual_spec :
    twoLevelWeightedHypergraph.spectralDecomposition =
        [(({0, 1} : Finset (Fin 4)), ({0} : Finset (Fin 4))),
         (({2, 3} : Finset (Fin 4)), ({1, 2, 3} : Finset (Fin 4)))] ∧
      twoLevelWeightedHypergraph.dual.spectralDecomposition =
        [(({1, 2, 3} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))),
         (({0} : Finset (Fin 4)), ({0, 1} : Finset (Fin 4)))] ∧
      twoLevelWeightedHypergraph.dual.spectralDecomposition.map
          (fun p ↦ twoLevelWeightedHypergraph.dual.pairAlpha p.1 p.2) = [4 / 5, 1 / 2] ∧
      ((4 : ℝ) / 5 > 1 / 2 ∧ (1 : ℝ) / 2 > 0) ∧
      twoLevelWeightedHypergraph.dual.IsSupportMatrix
        (dualSupportMatrix twoLevelWeightedHypergraph twoLevelWeightedA) ∧
      ∀ j : twoLevelWeightedHypergraph.dual.verts,
        colSum (dualSupportMatrix twoLevelWeightedHypergraph twoLevelWeightedA) j =
          if j.1 ∈ ({1, 2, 3} : Finset (Fin 4)) then 4 / 5 else 1 / 2 := by
  have hspec := twoLevelWeightedWitness_spec
  have hpos := hspec.1
  have hstand := hspec.2.1
  have hsub1 := hspec.2.2.2.1
  have hp1 := hspec.2.2.2.2.1
  have hA := hspec.2.2.2.2.2.2.2.2.2.1
  have hcolA := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hdual_alpha := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hp2 : twoLevelWeightedHypergraph.pairAlpha
      ({2, 3} : Finset (Fin 4)) ({1, 2, 3} : Finset (Fin 4)) = 5 / 4 := by
    have hinv : (twoLevelWeightedHypergraph.dual.pairAlpha
        ({1, 2, 3} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4)))⁻¹ = (4 / 5)⁻¹ :=
      congrArg Inv.inv hdual_alpha
    rw [pairAlpha_dual, inv_inv] at hinv
    linarith
  let factors : List (Finset (Fin 4) × Finset (Fin 4)) :=
    [(({0, 1} : Finset (Fin 4)), ({0} : Finset (Fin 4))),
     (({2, 3} : Finset (Fin 4)), ({1, 2, 3} : Finset (Fin 4)))]
  have hcol_factors : ∀ p ∈ factors, ∀ j : twoLevelWeightedHypergraph.verts,
      (j : Fin 4) ∈ p.1 →
        colSum twoLevelWeightedA j = twoLevelWeightedHypergraph.pairAlpha p.1 p.2 := by
    intro p hp j hj
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hp1, hcolA j, ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)]
    · obtain rfl := List.mem_singleton.mp hp'
      rw [hp2, hcolA j, ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.disjoint_left.mp
        (by decide : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3}) h hj)]
  have hsd : twoLevelWeightedHypergraph.spectralDecomposition = factors := by
    symm
    refine eq_spectralDecomposition_of_partition_colSum hpos hstand ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ⟨twoLevelWeightedA, hA, hcol_factors⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨0, by decide⟩
      · rw [List.mem_singleton.mp hp']; exact ⟨2, by decide⟩
    · decide
    · intro v
      have hv : v ∈ twoLevelWeightedHypergraph.verts := Finset.mem_univ v
      refine iff_of_true hv ?_
      fin_cases v
      · exact ⟨({0, 1}, {0}), by decide, by decide⟩
      · exact ⟨({0, 1}, {0}), by decide, by decide⟩
      · exact ⟨({2, 3}, {1, 2, 3}), by decide, by decide⟩
      · exact ⟨({2, 3}, {1, 2, 3}), by decide, by decide⟩
    · decide
    · intro e
      have he : e ∈ twoLevelWeightedHypergraph.edges := Finset.mem_univ e
      refine iff_of_true he ?_
      fin_cases e
      · exact ⟨({0, 1}, {0}), by decide, by decide⟩
      · exact ⟨({2, 3}, {1, 2, 3}), by decide, by decide⟩
      · exact ⟨({2, 3}, {1, 2, 3}), by decide, by decide⟩
      · exact ⟨({2, 3}, {1, 2, 3}), by decide, by decide⟩
    · intro t
      rcases t with _ | _ | t
      · simpa [factors] using isSubhypergraphPair_empty twoLevelWeightedHypergraph
      · simpa [factors] using hsub1
      · have htake : factors.take (t + 2) = factors := List.take_of_length_le (by simp [factors])
        rw [htake]
        have hfull : (factors.map Prod.fst).foldr (· ∪ ·) ∅ = twoLevelWeightedHypergraph.verts ∧
            (factors.map Prod.snd).foldr (· ∪ ·) ∅ = twoLevelWeightedHypergraph.edges := by
          change ({0, 1} ∪ ({2, 3} ∪ ∅) : Finset (Fin 4)) = Finset.univ ∧
            ({0} ∪ ({1, 2, 3} ∪ ∅) : Finset (Fin 4)) = Finset.univ
          constructor <;> decide
        rw [hfull.1, hfull.2]
        exact isSubhypergraphPair_self twoLevelWeightedHypergraph
    · simp only [factors, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq, hp1, hp2, List.Pairwise.nil, and_true]
      norm_num
  have hcol_sd : ∀ p ∈ twoLevelWeightedHypergraph.spectralDecomposition,
      ∀ j : twoLevelWeightedHypergraph.verts, (j : Fin 4) ∈ p.1 →
        colSum twoLevelWeightedA j = twoLevelWeightedHypergraph.pairAlpha p.1 p.2 := by
    rw [hsd]; exact hcol_factors
  have hdual_sd : twoLevelWeightedHypergraph.dual.spectralDecomposition =
      [(({1, 2, 3} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))),
       (({0} : Finset (Fin 4)), ({0, 1} : Finset (Fin 4)))] := by
    rw [spectralDecomposition_dual twoLevelWeightedHypergraph hpos hstand, hsd]
    rfl
  have hdual_map : twoLevelWeightedHypergraph.dual.spectralDecomposition.map
      (fun p ↦ twoLevelWeightedHypergraph.dual.pairAlpha p.1 p.2) = [4 / 5, 1 / 2] := by
    rw [hdual_sd, List.map_cons, List.map_cons, List.map_nil, pairAlpha_dual, pairAlpha_dual,
      hp2, hp1]
    norm_num
  have hB : twoLevelWeightedHypergraph.dual.IsSupportMatrix
      (dualSupportMatrix twoLevelWeightedHypergraph twoLevelWeightedA) :=
    isSupportMatrix_dualSupportMatrix hpos hstand hA hcol_sd
  have hB_col : ∀ j : twoLevelWeightedHypergraph.dual.verts,
      colSum (dualSupportMatrix twoLevelWeightedHypergraph twoLevelWeightedA) j =
        if j.1 ∈ ({1, 2, 3} : Finset (Fin 4)) then 4 / 5 else 1 / 2 := by
    intro j
    by_cases hj : j.1 ∈ ({1, 2, 3} : Finset (Fin 4))
    · have hp : (({2, 3} : Finset (Fin 4)), ({1, 2, 3} : Finset (Fin 4))) ∈
          twoLevelWeightedHypergraph.spectralDecomposition := by rw [hsd]; decide
      rw [colSum_dualSupportMatrix hpos hstand hA hcol_sd hp j hj, hp2,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)]
      norm_num
    · have hj0 : j.1 ∈ ({0} : Finset (Fin 4)) := by
        rcases j with ⟨j, _⟩
        dsimp only at hj ⊢
        fin_cases j <;> first
          | exact Finset.mem_singleton_self _
          | exact False.elim (hj (by decide))
      have hp : (({0, 1} : Finset (Fin 4)), ({0} : Finset (Fin 4))) ∈
          twoLevelWeightedHypergraph.spectralDecomposition := by rw [hsd]; decide
      rw [colSum_dualSupportMatrix hpos hstand hA hcol_sd hp j hj0, hp1,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]
      norm_num
  exact ⟨hsd, hdual_sd, hdual_map, ⟨by norm_num, by norm_num⟩, hB, hB_col⟩

/-- **Unweighted 3-level duality witness.** Computes
`threeLevelUnweightedHypergraph.spectralDecomposition` and
`(ofMultiHypergraph threeLevelUnweightedBase.dual).spectralDecomposition` via
`eq_spectralDecomposition_of_partition_colSum` and `spectralDecomposition_dual_ofMultiHypergraph`,
verifying the inverted dual densities `2 > 1 > 2 / 3 > 0` and support-matrix validity of
`dualSupportMatrix threeLevelUnweightedHypergraph threeLevelUnweightedA`. -/
theorem threeLevelUnweightedWitness_dual_spec :
    threeLevelUnweightedHypergraph.spectralDecomposition =
        [(({0, 1} : Finset (Fin 5)), ({0, 1, 2} : Finset (Fin 5))),
         (({2} : Finset (Fin 5)), ({3} : Finset (Fin 5))),
         (({3, 4} : Finset (Fin 5)), ({4} : Finset (Fin 5)))] ∧
      threeLevelUnweightedHypergraph.dual.spectralDecomposition =
        [(({4} : Finset (Fin 5)), ({3, 4} : Finset (Fin 5))),
         (({3} : Finset (Fin 5)), ({2} : Finset (Fin 5))),
         (({0, 1, 2} : Finset (Fin 5)), ({0, 1} : Finset (Fin 5)))] ∧
      (ofMultiHypergraph threeLevelUnweightedBase.dual).spectralDecomposition =
        [(({4} : Finset (Fin 5)), ({3, 4} : Finset (Fin 5))),
         (({3} : Finset (Fin 5)), ({2} : Finset (Fin 5))),
         (({0, 1, 2} : Finset (Fin 5)), ({0, 1} : Finset (Fin 5)))] ∧
      threeLevelUnweightedHypergraph.dual.spectralDecomposition.map
          (fun p ↦ threeLevelUnweightedHypergraph.dual.pairAlpha p.1 p.2) = [2, 1, 2 / 3] ∧
      ((2 : ℝ) > 1 ∧ (1 : ℝ) > 2 / 3 ∧ (2 : ℝ) / 3 > 0) ∧
      threeLevelUnweightedHypergraph.dual.IsSupportMatrix
        (dualSupportMatrix threeLevelUnweightedHypergraph threeLevelUnweightedA) := by
  have hspec := threeLevelUnweightedWitness_spec
  have hpos := hspec.1
  have hstand := hspec.2.1
  have hsub1 := hspec.2.2.2.2.1
  have hp1 := hspec.2.2.2.2.2.1
  have hsub2 := hspec.2.2.2.2.2.2.1
  have hp2 := hspec.2.2.2.2.2.2.2.1
  have hp3 := hspec.2.2.2.2.2.2.2.2.1
  have hA := hspec.2.2.2.2.2.2.2.2.2.1
  have hcolA := hspec.2.2.2.2.2.2.2.2.2.2.1
  let factors : List (Finset (Fin 5) × Finset (Fin 5)) :=
    [(({0, 1} : Finset (Fin 5)), ({0, 1, 2} : Finset (Fin 5))),
     (({2} : Finset (Fin 5)), ({3} : Finset (Fin 5))),
     (({3, 4} : Finset (Fin 5)), ({4} : Finset (Fin 5)))]
  have hcol_factors : ∀ p ∈ factors, ∀ j : threeLevelUnweightedHypergraph.verts,
      (j : Fin 5) ∈ p.1 →
        colSum threeLevelUnweightedA j = threeLevelUnweightedHypergraph.pairAlpha p.1 p.2 := by
    intro p hp j hj
    rcases j with ⟨j, hjV⟩
    dsimp only at hj
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hp1, hcolA ⟨j, hjV⟩]
      fin_cases j
      · norm_num
      · norm_num
      · exact False.elim ((by decide : (2 : Fin 5) ∉ ({0, 1} : Finset (Fin 5))) hj)
      · exact False.elim ((by decide : (3 : Fin 5) ∉ ({0, 1} : Finset (Fin 5))) hj)
      · exact False.elim ((by decide : (4 : Fin 5) ∉ ({0, 1} : Finset (Fin 5))) hj)
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · rw [hp2, hcolA ⟨j, hjV⟩]
        fin_cases j
        · exact False.elim ((by decide : (0 : Fin 5) ∉ ({2} : Finset (Fin 5))) hj)
        · exact False.elim ((by decide : (1 : Fin 5) ∉ ({2} : Finset (Fin 5))) hj)
        · norm_num
        · exact False.elim ((by decide : (3 : Fin 5) ∉ ({2} : Finset (Fin 5))) hj)
        · exact False.elim ((by decide : (4 : Fin 5) ∉ ({2} : Finset (Fin 5))) hj)
      · obtain rfl := List.mem_singleton.mp hp''
        rw [hp3, hcolA ⟨j, hjV⟩]
        fin_cases j
        · exact False.elim ((by decide : (0 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) hj)
        · exact False.elim ((by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) hj)
        · exact False.elim ((by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))) hj)
        · norm_num
        · norm_num
  have hsd : threeLevelUnweightedHypergraph.spectralDecomposition = factors := by
    symm
    refine eq_spectralDecomposition_of_partition_colSum hpos hstand ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ⟨threeLevelUnweightedA, hA, hcol_factors⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨0, by decide⟩
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · exact ⟨2, by decide⟩
        · rw [List.mem_singleton.mp hp'']; exact ⟨3, by decide⟩
    · decide
    · intro v
      have hv : v ∈ threeLevelUnweightedHypergraph.verts := Finset.mem_univ v
      refine iff_of_true hv ?_
      fin_cases v
      · exact ⟨({0, 1}, {0, 1, 2}), by decide, by decide⟩
      · exact ⟨({0, 1}, {0, 1, 2}), by decide, by decide⟩
      · exact ⟨({2}, {3}), by decide, by decide⟩
      · exact ⟨({3, 4}, {4}), by decide, by decide⟩
      · exact ⟨({3, 4}, {4}), by decide, by decide⟩
    · decide
    · intro e
      have he : e ∈ threeLevelUnweightedHypergraph.edges := Finset.mem_univ e
      refine iff_of_true he ?_
      fin_cases e
      · exact ⟨({0, 1}, {0, 1, 2}), by decide, by decide⟩
      · exact ⟨({0, 1}, {0, 1, 2}), by decide, by decide⟩
      · exact ⟨({0, 1}, {0, 1, 2}), by decide, by decide⟩
      · exact ⟨({2}, {3}), by decide, by decide⟩
      · exact ⟨({3, 4}, {4}), by decide, by decide⟩
    · intro t
      rcases t with _ | _ | _ | t
      · simpa [factors] using isSubhypergraphPair_empty threeLevelUnweightedHypergraph
      · simpa [factors] using hsub1
      · simpa only [factors, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
          List.foldr_cons, List.foldr_nil, Finset.union_empty,
          show ({0, 1} : Finset (Fin 5)) ∪ {2} = {0, 1, 2} from by decide,
          show ({0, 1, 2} : Finset (Fin 5)) ∪ {3} = {0, 1, 2, 3} from by decide] using hsub2
      · have htake : factors.take (t + 3) = factors := List.take_of_length_le (by simp [factors])
        rw [htake]
        have hfull : (factors.map Prod.fst).foldr (· ∪ ·) ∅ =
              threeLevelUnweightedHypergraph.verts ∧
            (factors.map Prod.snd).foldr (· ∪ ·) ∅ =
              threeLevelUnweightedHypergraph.edges := by
          change ({0, 1} ∪ ({2} ∪ ({3, 4} ∪ ∅)) : Finset (Fin 5)) = Finset.univ ∧
            ({0, 1, 2} ∪ ({3} ∪ ({4} ∪ ∅)) : Finset (Fin 5)) = Finset.univ
          constructor <;> decide
        rw [hfull.1, hfull.2]
        exact isSubhypergraphPair_self threeLevelUnweightedHypergraph
    · simp only [factors, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hp1, hp2, hp3,
        List.Pairwise.nil, and_true]
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hcol_sd : ∀ p ∈ threeLevelUnweightedHypergraph.spectralDecomposition,
      ∀ j : threeLevelUnweightedHypergraph.verts, (j : Fin 5) ∈ p.1 →
        colSum threeLevelUnweightedA j = threeLevelUnweightedHypergraph.pairAlpha p.1 p.2 := by
    rw [hsd]; exact hcol_factors
  have hdual_sd : threeLevelUnweightedHypergraph.dual.spectralDecomposition =
      [(({4} : Finset (Fin 5)), ({3, 4} : Finset (Fin 5))),
       (({3} : Finset (Fin 5)), ({2} : Finset (Fin 5))),
       (({0, 1, 2} : Finset (Fin 5)), ({0, 1} : Finset (Fin 5)))] := by
    rw [spectralDecomposition_dual threeLevelUnweightedHypergraph hpos hstand, hsd]
    rfl
  have hbase_sd : (ofMultiHypergraph threeLevelUnweightedBase.dual).spectralDecomposition =
      [(({4} : Finset (Fin 5)), ({3, 4} : Finset (Fin 5))),
       (({3} : Finset (Fin 5)), ({2} : Finset (Fin 5))),
       (({0, 1, 2} : Finset (Fin 5)), ({0, 1} : Finset (Fin 5)))] := by
    rw [← ofMultiHypergraph_dual, ← threeLevelUnweightedHypergraph_def]
    exact hdual_sd
  have hdual_map : threeLevelUnweightedHypergraph.dual.spectralDecomposition.map
      (fun p ↦ threeLevelUnweightedHypergraph.dual.pairAlpha p.1 p.2) = [2, 1, 2 / 3] := by
    rw [hdual_sd, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      pairAlpha_dual, pairAlpha_dual, pairAlpha_dual, hp3, hp2, hp1]
    norm_num
  exact ⟨hsd, hdual_sd, hbase_sd, hdual_map, ⟨by norm_num, by norm_num, by norm_num⟩,
    isSupportMatrix_dualSupportMatrix hpos hstand hA hcol_sd⟩

end Witnesses

end WeightedHypergraph

end Papers.arxiv_2304_02752
