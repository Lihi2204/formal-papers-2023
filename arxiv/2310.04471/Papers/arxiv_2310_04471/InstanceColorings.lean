/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v2), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.ColoredBinPacking

import Papers.arxiv_2310_04471.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 8 Instance Colorings and Optimal BPP-to-CBPP Reductions

Formalization of the benchmark instance coloring constructions and optimality-preserving BPP
reductions in Section 8 of da Silva, Borges, and Schouery,
*Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`):

1. **BPP packing bridge and recoloring (`sn-article.tex:559-562, 618`)**: `IsBppPacking`,
   `CBPPPacking.toIsBppPacking`, `bppPackingToCBPP`, and `withColor`.
2. **Uniform tight-avoiding coloring (`sn-article.tex:559`)**: `tightAvoidingSeqColor`,
   `tightAvoidingPrefixSeqColor`, `exists_tightAvoidingColor_of_two_colors` (covering `Q = 2`,
   `Q = 5`, `Q = 20`), and concrete witnesses for `Fin 2`, `Fin 5`, and `Fin 20`.
3. **Q2H heavy-light coloring (`sn-article.tex:561`)**: `q2hBinSplit`, `q2hColor`, exact heavy
   and light counts and weight separation (`q2hColor_counts`), feasibility
   (`q2hColor_hasNonAdjColorPerm`), tight heavy color on odd bins (`q2hColor_odd_tightColor`),
   and preservation of BPP optimality (`q2hColor_preserves_opt`).
4. **QN distinct-color reduction (`sn-article.tex:618`)**: `qn_hasNonAdjColorPerm_of_injective`,
   `qn_isPattern_iff_bpp`, and exact bin-list-preserving bijection `qnCbppEquivBpp`.
5. **Exact 3-partition optimality (`FalkenauerT` / `Random25to50`, `sn-article.tex:549, 555`)**:
   achieving `bins.length = m = inst.l1Bound` under `Q2H`, `Uniform`, and `QN` colorings, with
   parametric non-vacuity witnesses for `W = 1000` (`FalkenauerT`) and `W = 1001`
   (`Random25to50`).

## Main declarations

- `Papers.arxiv_2310_04471.IsBppPacking`,
  `Papers.arxiv_2310_04471.CBPPPacking.toIsBppPacking`,
  `Papers.arxiv_2310_04471.bppPackingToCBPP`, `Papers.arxiv_2310_04471.withColor`.
- `Papers.arxiv_2310_04471.tightAvoidingSeqColor`,
  `Papers.arxiv_2310_04471.exists_tightAvoidingColor_of_two_colors`,
  `Papers.arxiv_2310_04471.uniformColoring_q2_q5_q20_witness`.
- `Papers.arxiv_2310_04471.q2hBinSplit`, `Papers.arxiv_2310_04471.q2hColor`,
  `Papers.arxiv_2310_04471.q2hColor_counts`,
  `Papers.arxiv_2310_04471.q2hColor_hasNonAdjColorPerm`,
  `Papers.arxiv_2310_04471.q2hColor_odd_tightColor`,
  `Papers.arxiv_2310_04471.q2hColor_preserves_opt`.
- `Papers.arxiv_2310_04471.qn_hasNonAdjColorPerm_of_injective`,
  `Papers.arxiv_2310_04471.qn_isPattern_iff_bpp`,
  `Papers.arxiv_2310_04471.qnCbppEquivBpp`.
- `Papers.arxiv_2310_04471.threePartition_cbpp_optimal`,
  `Papers.arxiv_2310_04471.threePartition_q2h_optimal`,
  `Papers.arxiv_2310_04471.threePartition_uniform_optimal`,
  `Papers.arxiv_2310_04471.threePartition_qn_optimal`.

## Source correspondence

- `sn-article.tex:549, 555` (Section 8.1): `threePartition_cbpp_optimal`,
  `falkenauerT_3partition_witness`, `random25to50_3partition_witness`.
- `sn-article.tex:559` (Section 8.1, Uniform Coloring): `tightAvoidingSeqColor`,
  `exists_tightAvoidingColor_of_two_colors`, `uniformColoring_q2_q5_q20_witness`.
- `sn-article.tex:561` (Section 8.1, Q2H Coloring): `q2hBinSplit`, `q2hColor`,
  `q2hColor_counts`, `q2hColor_hasNonAdjColorPerm`, `q2hColor_odd_tightColor`,
  `q2hColor_preserves_opt`.
- `sn-article.tex:618` (Section 8.3, QN Coloring): `qn_hasNonAdjColorPerm_of_injective`,
  `qn_isPattern_iff_bpp`, `qnCbppEquivBpp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section FoldrHelpers

private lemma mem_foldr_union_iff' {ι : Type*} [DecidableEq ι] (x : ι) :
    ∀ L : List (Finset ι), x ∈ L.foldr (fun A B : Finset ι ↦ A ∪ B) ∅ ↔ ∃ B ∈ L, x ∈ B
  | [] => by simp
  | B :: L' => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
      mem_foldr_union_iff' x L']

private lemma disjoint_foldr_union' {ι : Type*} [DecidableEq ι] {B : Finset ι}
    {L : List (Finset ι)} (h : ∀ C ∈ L, Disjoint B C) :
    Disjoint B (L.foldr (fun A C : Finset ι ↦ A ∪ C) ∅) := by
  rw [Finset.disjoint_left]
  intro x hxB hxU
  rw [mem_foldr_union_iff'] at hxU
  rcases hxU with ⟨C, hC, hxC⟩
  exact Finset.disjoint_left.mp (h C hC) hxB hxC

private lemma sum_weights_foldr_union' {ι : Type*} [DecidableEq ι] (w : ι → ℝ) :
    ∀ L : List (Finset ι), L.Pairwise Disjoint →
      (L.map fun B ↦ ∑ i ∈ B, w i).sum =
        ∑ i ∈ L.foldr (fun A B : Finset ι ↦ A ∪ B) ∅, w i
  | [], _ => by simp
  | B :: L', hpair => by
    rw [List.pairwise_cons] at hpair
    have hdisj := disjoint_foldr_union' hpair.1
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [sum_weights_foldr_union' w L' hpair.2, Finset.sum_union hdisj]

private lemma sum_card_foldr_union' {ι : Type*} [DecidableEq ι] :
    ∀ L : List (Finset ι), L.Pairwise Disjoint →
      (L.map Finset.card).sum = (L.foldr (fun A B : Finset ι ↦ A ∪ B) ∅).card
  | [], _ => by simp
  | B :: L', hpair => by
    rw [List.pairwise_cons] at hpair
    have hdisj := disjoint_foldr_union' hpair.1
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [sum_card_foldr_union' L' hpair.2, Finset.card_union_of_disjoint hdisj]

private lemma list_sum_weights_le' {ι : Type*} (w : ι → ℝ) (W : ℝ) :
    ∀ L : List (Finset ι), (∀ B ∈ L, ∑ i ∈ B, w i ≤ W) →
      (L.map fun B ↦ ∑ i ∈ B, w i).sum ≤ (L.map fun _ ↦ W).sum
  | [], _ => by simp
  | B :: L', hL => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hL B List.mem_cons_self)
      (list_sum_weights_le' w W L' fun C hC ↦ hL C (List.mem_cons_of_mem B hC))

end FoldrHelpers

section BppBridge

/-- Feasibility predicate for a classical Bin Packing Problem (BPP) solution: a list of nonempty
pairwise disjoint bins covering every item `i : ι` and respecting bin capacity `W`. -/
def IsBppPacking {ι : Type*} (W : ℝ) (w : ι → ℝ) (bins : List (Finset ι)) : Prop :=
  (∀ B ∈ bins, B.Nonempty) ∧
    bins.Pairwise Disjoint ∧
    (∀ i : ι, ∃ B ∈ bins, i ∈ B) ∧
    (∀ B ∈ bins, ∑ i ∈ B, w i ≤ W)

/-- Definitional formula for `IsBppPacking`. -/
theorem isBppPacking_def {ι : Type*} (W : ℝ) (w : ι → ℝ) (bins : List (Finset ι)) :
    IsBppPacking W w bins =
      ((∀ B ∈ bins, B.Nonempty) ∧ bins.Pairwise Disjoint ∧
        (∀ i : ι, ∃ B ∈ bins, i ∈ B) ∧ ∀ B ∈ bins, ∑ i ∈ B, w i ≤ W) := by
  unfold IsBppPacking; rfl

/-- Characterization of `IsBppPacking`. -/
theorem isBppPacking_iff {ι : Type*} (W : ℝ) (w : ι → ℝ) (bins : List (Finset ι)) :
    IsBppPacking W w bins ↔
      (∀ B ∈ bins, B.Nonempty) ∧ bins.Pairwise Disjoint ∧
        (∀ i : ι, ∃ B ∈ bins, i ∈ B) ∧ ∀ B ∈ bins, ∑ i ∈ B, w i ≤ W := by
  unfold IsBppPacking; exact Iff.rfl

/-- Every bin in a feasible BPP packing is nonempty. -/
theorem IsBppPacking.nonempty {ι : Type*} {W : ℝ} {w : ι → ℝ} {bins : List (Finset ι)}
    (h : IsBppPacking W w bins) : ∀ B ∈ bins, B.Nonempty :=
  h.1

/-- The bins of a feasible BPP packing are pairwise disjoint. -/
theorem IsBppPacking.pairwiseDisjoint {ι : Type*} {W : ℝ} {w : ι → ℝ} {bins : List (Finset ι)}
    (h : IsBppPacking W w bins) : bins.Pairwise Disjoint :=
  h.2.1

/-- Every item belongs to at least one bin of a feasible BPP packing. -/
theorem IsBppPacking.cover {ι : Type*} {W : ℝ} {w : ι → ℝ} {bins : List (Finset ι)}
    (h : IsBppPacking W w bins) : ∀ i : ι, ∃ B ∈ bins, i ∈ B :=
  h.2.2.1

/-- Every bin of a feasible BPP packing satisfies the capacity bound `∑ i ∈ B, w i ≤ W`. -/
theorem IsBppPacking.weight_le {ι : Type*} {W : ℝ} {w : ι → ℝ} {bins : List (Finset ι)}
    (h : IsBppPacking W w bins) : ∀ B ∈ bins, ∑ i ∈ B, w i ≤ W :=
  h.2.2.2

/-- Because BPP bins are nonempty and pairwise disjoint, no bin appears twice in `bins`. -/
theorem IsBppPacking.nodup {ι : Type*} {W : ℝ} {w : ι → ℝ} {bins : List (Finset ι)}
    (h : IsBppPacking W w bins) : bins.Nodup := by
  refine List.pairwise_iff_forall_sublist.mpr ?_
  intro a b hab heq
  have hdisj : Disjoint a b := List.pairwise_iff_forall_sublist.mp h.pairwiseDisjoint hab
  obtain ⟨x, hx⟩ := h.nonempty a (hab.mem (by simp))
  exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)

/-- Every item belongs to a unique bin of a feasible BPP packing. -/
theorem IsBppPacking.eq_of_mem_bins {ι : Type*} {W : ℝ} {w : ι → ℝ} {bins : List (Finset ι)}
    (h : IsBppPacking W w bins) {B₁ B₂ : Finset ι} {i : ι}
    (hB₁ : B₁ ∈ bins) (hB₂ : B₂ ∈ bins) (hi₁ : i ∈ B₁) (hi₂ : i ∈ B₂) : B₁ = B₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (h.pairwiseDisjoint.forall hB₁ hB₂ hne) hi₁ hi₂

private lemma bpp_foldr_union_eq_univ {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℝ} {w : ι → ℝ}
    {bins : List (Finset ι)} (h : IsBppPacking W w bins) :
    bins.foldr (fun A B : Finset ι ↦ A ∪ B) ∅ = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  rw [mem_foldr_union_iff']
  exact h.cover i

/-- Total item weight across all bins of a feasible BPP packing equals `∑ i : ι, w i`. -/
theorem IsBppPacking.sum_weights_eq {ι : Type*} [Fintype ι] {W : ℝ} {w : ι → ℝ}
    {bins : List (Finset ι)} (h : IsBppPacking W w bins) :
    (bins.map fun B ↦ ∑ i ∈ B, w i).sum = ∑ i : ι, w i := by
  classical
  rw [sum_weights_foldr_union' w bins h.pairwiseDisjoint, bpp_foldr_union_eq_univ h]

/-- Total bin cardinality across all bins of a feasible BPP packing equals `Fintype.card ι`. -/
theorem IsBppPacking.sum_card_eq {ι : Type*} [Fintype ι] {W : ℝ} {w : ι → ℝ}
    {bins : List (Finset ι)} (h : IsBppPacking W w bins) :
    (bins.map Finset.card).sum = Fintype.card ι := by
  classical
  rw [sum_card_foldr_union' bins h.pairwiseDisjoint, bpp_foldr_union_eq_univ h, Finset.card_univ]

/-- The continuous `L₁` lower bound holds for every feasible BPP packing (`W > 0`). -/
theorem IsBppPacking.l1Bound_le_length {ι : Type*} [Fintype ι] {W : ℝ} (hW : 0 < W)
    {w : ι → ℝ} {bins : List (Finset ι)} (h : IsBppPacking W w bins) :
    Nat.ceil ((∑ i : ι, w i) / W) ≤ bins.length := by
  rw [Nat.ceil_le, div_le_iff₀ hW, ← h.sum_weights_eq]
  have hlen : (bins.length : ℝ) * W = (bins.map fun _ ↦ W).sum := by simp
  rw [hlen]
  exact list_sum_weights_le' w W bins h.weight_le

/-- Every feasible CBPP packing induces a feasible BPP packing on the same bin list
(`OPT_BPP ≤ OPT_CBPP`). -/
theorem CBPPPacking.toIsBppPacking {ι κ : Type*} [Fintype ι] {inst : CBPPInstance ι κ}
    (S : CBPPPacking inst) : IsBppPacking inst.capacity inst.weight S.bins :=
  (isBppPacking_iff _ _ _).mpr
    ⟨S.nonempty, S.pairwiseDisjoint, S.cover, fun B hB ↦ (S.valid B hB).1⟩

/-- Lift a feasible BPP packing whose bins admit non-adjacent color permutations into a feasible
CBPP packing preserving the exact bin list `bins`. -/
def bppPackingToCBPP {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} (hbins : IsBppPacking inst.capacity inst.weight bins)
    (hcol : ∀ B ∈ bins, B.HasNonAdjColorPerm inst.color) : CBPPPacking inst :=
  { bins := bins
    nonempty := hbins.nonempty
    pairwiseDisjoint := hbins.pairwiseDisjoint
    cover := hbins.cover
    valid := fun B hB ↦ (inst.isPattern_iff B).mpr ⟨hbins.weight_le B hB, hcol B hB⟩ }

/-- Definitional formula for `bppPackingToCBPP`. -/
theorem bppPackingToCBPP_def {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} (hbins : IsBppPacking inst.capacity inst.weight bins)
    (hcol : ∀ B ∈ bins, B.HasNonAdjColorPerm inst.color) :
    bppPackingToCBPP inst hbins hcol =
      { bins := bins
        nonempty := hbins.nonempty
        pairwiseDisjoint := hbins.pairwiseDisjoint
        cover := hbins.cover
        valid := fun B hB ↦ (inst.isPattern_iff B).mpr ⟨hbins.weight_le B hB, hcol B hB⟩ } := by
  unfold bppPackingToCBPP; rfl

/-- `bppPackingToCBPP` preserves the underlying bin list. -/
@[simp]
theorem bppPackingToCBPP_bins {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} (hbins : IsBppPacking inst.capacity inst.weight bins)
    (hcol : ∀ B ∈ bins, B.HasNonAdjColorPerm inst.color) :
    (bppPackingToCBPP inst hbins hcol).bins = bins := by
  unfold bppPackingToCBPP; rfl

/-- Replace the coloring function of a CBPP instance while preserving capacity and weights. -/
def withColor {ι κ κ' : Type*} [Fintype ι] (inst : CBPPInstance ι κ) (c' : ι → κ') :
    CBPPInstance ι κ' :=
  { capacity := inst.capacity
    hcap := inst.hcap
    weight := inst.weight
    hweight_pos := inst.hweight_pos
    hweight_le := inst.hweight_le
    color := c' }

/-- Definitional formula for `withColor`. -/
theorem withColor_def {ι κ κ' : Type*} [Fintype ι] (inst : CBPPInstance ι κ) (c' : ι → κ') :
    withColor inst c' =
      { capacity := inst.capacity
        hcap := inst.hcap
        weight := inst.weight
        hweight_pos := inst.hweight_pos
        hweight_le := inst.hweight_le
        color := c' } := by
  unfold withColor; rfl

/-- `withColor` preserves bin capacity. -/
@[simp]
theorem withColor_capacity {ι κ κ' : Type*} [Fintype ι] (inst : CBPPInstance ι κ) (c' : ι → κ') :
    (withColor inst c').capacity = inst.capacity := by
  unfold withColor; rfl

/-- `withColor` preserves item weights. -/
@[simp]
theorem withColor_weight {ι κ κ' : Type*} [Fintype ι] (inst : CBPPInstance ι κ) (c' : ι → κ') :
    (withColor inst c').weight = inst.weight := by
  unfold withColor; rfl

/-- `withColor` sets the coloring to `c'`. -/
@[simp]
theorem withColor_color {ι κ κ' : Type*} [Fintype ι] (inst : CBPPInstance ι κ) (c' : ι → κ') :
    (withColor inst c').color = c' := by
  unfold withColor; rfl

/-- `withColor` preserves the continuous lower bound `l1Bound`. -/
@[simp]
theorem withColor_l1Bound {ι κ κ' : Type*} [Fintype ι] (inst : CBPPInstance ι κ) (c' : ι → κ') :
    (withColor inst c').l1Bound = inst.l1Bound := by
  rw [CBPPInstance.l1Bound_def, CBPPInstance.l1Bound_def, withColor_weight, withColor_capacity]

end BppBridge

section UniformColoring

private lemma tightColor_congr {ι κ : Type*} {P : Finset ι} {c₁ c₂ : ι → κ}
    (h : ∀ x ∈ P, c₁ x = c₂ x) : P.tightColor c₁ = P.tightColor c₂ := by
  classical
  have hfilt : ∀ g : κ, P.filter (fun i ↦ c₁ i = g) = P.filter (fun i ↦ c₂ i = g) := by
    intro g
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hcx⟩ ↦ ⟨hx, (h x hx).symm.trans hcx⟩,
      fun ⟨hx, hcx⟩ ↦ ⟨hx, (h x hx).trans hcx⟩⟩
  cases htc : P.tightColor c₁ with
  | none =>
    rw [Finset.tightColor_eq_none_iff] at htc
    symm
    rw [Finset.tightColor_eq_none_iff]
    intro g
    rw [← hfilt g]
    exact htc g
  | some g =>
    rw [Finset.tightColor_eq_some_iff] at htc
    symm
    rw [Finset.tightColor_eq_some_iff]
    rw [← hfilt g]
    exact htc

private lemma hasNonAdjColorPerm_congr {ι κ : Type*} {B : Finset ι} {c₁ c₂ : ι → κ}
    (h : ∀ x ∈ B, c₁ x = c₂ x) : B.HasNonAdjColorPerm c₁ ↔ B.HasNonAdjColorPerm c₂ := by
  classical
  rw [Finset.hasNonAdjColorPerm_iff, Finset.hasNonAdjColorPerm_iff]
  refine forall_congr' fun g ↦ ?_
  have hfilt : B.filter (fun i ↦ c₁ i = g) = B.filter (fun i ↦ c₂ i = g) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hcx⟩ ↦ ⟨hx, (h x hx).symm.trans hcx⟩,
      fun ⟨hx, hcx⟩ ↦ ⟨hx, (h x hx).trans hcx⟩⟩
  rw [hfilt]

/-- **Sequential tight-avoiding coloring (`sn-article.tex:559`)**: if `L : List ι` is
duplicate-free and at every suffix `a :: pref` of `L` the color assigned to `a` avoids the tight
color of `pref.toFinset`, then `L.toFinset` admits a non-adjacent color permutation. -/
theorem tightAvoidingSeqColor {ι κ : Type*} [DecidableEq ι] {L : List ι} {c : ι → κ}
    (hnodup : L.Nodup)
    (havoid : ∀ a pref, (a :: pref) <:+ L → pref.toFinset.tightColor c ≠ some (c a)) :
    L.toFinset.HasNonAdjColorPerm c := by
  induction L with
  | nil => simp
  | cons a pref ih =>
    have ha_not : a ∉ pref := (List.nodup_cons.mp hnodup).1
    have hpref_nodup : pref.Nodup := (List.nodup_cons.mp hnodup).2
    have hpref_avoid : ∀ b p, (b :: p) <:+ pref → p.toFinset.tightColor c ≠ some (c b) :=
      fun b p hbp ↦ havoid b p (hbp.trans (List.suffix_cons a pref))
    have hperm_pref : pref.toFinset.HasNonAdjColorPerm c := ih hpref_nodup hpref_avoid
    have ha_fin : a ∉ pref.toFinset := by simpa [List.mem_toFinset] using ha_not
    have htop : pref.toFinset.tightColor c ≠ some (c a) := havoid a pref (List.suffix_refl _)
    rw [List.toFinset_cons]
    exact (Finset.hasNonAdjColorPerm_insert_iff hperm_pref ha_fin).mpr htop

/-- Prefix formulation of sequential tight-avoiding coloring along `L` (`pref ++ [a] <+: L`). -/
theorem tightAvoidingPrefixSeqColor {ι κ : Type*} [DecidableEq ι] {L : List ι} {c : ι → κ}
    (hnodup : L.Nodup)
    (havoid : ∀ pref a, (pref ++ [a]) <+: L → pref.toFinset.tightColor c ≠ some (c a)) :
    L.toFinset.HasNonAdjColorPerm c := by
  have hrev_nodup : L.reverse.Nodup := List.nodup_reverse.mpr hnodup
  have hrev_avoid :
      ∀ a pref, (a :: pref) <:+ L.reverse → pref.toFinset.tightColor c ≠ some (c a) := by
    intro a pref hsuf
    have hpfx : (pref.reverse ++ [a]) <+: L := by
      rcases hsuf with ⟨r, hr⟩
      refine ⟨r.reverse, ?_⟩
      have hr' := congrArg List.reverse hr
      simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using hr'
    have hfin : pref.reverse.toFinset = pref.toFinset := by
      ext x
      simp [List.mem_toFinset]
    simpa [hfin] using havoid pref.reverse a hpfx
  have hperm := tightAvoidingSeqColor hrev_nodup hrev_avoid
  have hset : L.reverse.toFinset = L.toFinset := by
    ext x
    simp [List.mem_toFinset]
  exact hset ▸ hperm

private lemma exists_tightAvoiding_on_list {ι κ : Type*} [DecidableEq ι] {k₀ k₁ : κ}
    (hne : k₀ ≠ k₁) :
    ∀ L : List ι, L.Nodup →
      ∃ c : ι → κ, ∀ a pref, (a :: pref) <:+ L → pref.toFinset.tightColor c ≠ some (c a)
  | [], _ => ⟨fun _ ↦ k₀, fun a pref h ↦ by cases List.IsSuffix.length_le h⟩
  | a :: t, hnodup => by
    classical
    have ha_not : a ∉ t := (List.nodup_cons.mp hnodup).1
    have ht_nodup : t.Nodup := (List.nodup_cons.mp hnodup).2
    obtain ⟨c₀, hc₀⟩ := exists_tightAvoiding_on_list hne t ht_nodup
    let col : κ := if t.toFinset.tightColor c₀ = some k₀ then k₁ else k₀
    have hcol : t.toFinset.tightColor c₀ ≠ some col := by
      dsimp [col]
      split_ifs with h
      · rw [h]
        exact fun heq ↦ hne (Option.some.inj heq)
      · exact h
    let c : ι → κ := fun x ↦ if x = a then col else c₀ x
    refine ⟨c, fun b pref hbp ↦ ?_⟩
    have hsub_t : pref.Sublist t := by
      rcases hbp with ⟨r, hr⟩
      cases r with
      | nil =>
        have hcons := List.cons.inj hr
        rw [hcons.2]
      | cons r₀ rs =>
        have htail := (List.cons.inj hr).2
        have hp_suf : pref <:+ t := ⟨rs ++ [b], by simpa [List.append_assoc] using htail⟩
        exact hp_suf.sublist
    have hagree : ∀ x ∈ pref.toFinset, c x = c₀ x := by
      intro x hx
      rw [List.mem_toFinset] at hx
      have hxt : x ∈ t := hsub_t.mem hx
      have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hxt)
      simp [c, hxa]
    rw [tightColor_congr hagree]
    rcases hbp with ⟨r, hr⟩
    cases r with
    | nil =>
      have hcons := List.cons.inj hr
      rw [hcons.1, hcons.2]
      simpa [c] using hcol
    | cons r₀ rs =>
      have htail := (List.cons.inj hr).2
      have hbp_t : (b :: pref) <:+ t := ⟨rs, htail⟩
      have hb_mem : b ∈ t := hbp_t.subset List.mem_cons_self
      have hba : b ≠ a := fun h ↦ ha_not (h ▸ hb_mem)
      simpa [c, hba] using hc₀ b pref hbp_t

private lemma exists_tightAvoiding_on_finset {ι κ : Type*} {k₀ k₁ : κ} (hne : k₀ ≠ k₁)
    (B : Finset ι) : ∃ c : ι → κ, B.HasNonAdjColorPerm c := by
  classical
  obtain ⟨c, hc⟩ := exists_tightAvoiding_on_list hne B.toList B.nodup_toList
  have hperm : B.toList.toFinset.HasNonAdjColorPerm c :=
    tightAvoidingSeqColor B.nodup_toList hc
  have hset : B.toList.toFinset = B := by ext x; simp
  exact ⟨c, hset ▸ hperm⟩

/-- **Uniform tight-avoiding coloring theorem (`sn-article.tex:559`)**: whenever at least two
colors exist (`2 ≤ |κ|`, covering `Fin Q` for `Q ∈ {2, 5, 20}`) and `bins` is a feasible BPP
packing, there exists a tight-avoiding coloring `c : ι → κ` making every bin of `bins` a valid
CBPP pattern. -/
theorem exists_tightAvoidingColor_of_two_colors {ι κ : Type*} [Fintype κ]
    (hcard : 2 ≤ (Finset.univ : Finset κ).card)
    {W : ℝ} {w : ι → ℝ} {bins : List (Finset ι)} (hbins : IsBppPacking W w bins) :
    ∃ c : ι → κ, ∀ B ∈ bins, B.HasNonAdjColorPerm c := by
  classical
  have h1lt : 1 < (Finset.univ : Finset κ).card := by omega
  obtain ⟨k₀, _, k₁, _, hne⟩ := Finset.one_lt_card.mp h1lt
  let cBin (B : Finset ι) : ι → κ := Classical.choose (exists_tightAvoiding_on_finset hne B)
  have hcBin : ∀ B : Finset ι, B.HasNonAdjColorPerm (cBin B) :=
    fun B ↦ Classical.choose_spec (exists_tightAvoiding_on_finset hne B)
  let c : ι → κ := fun i ↦
    if h : ∃ B ∈ bins, i ∈ B then cBin (Classical.choose h) i else k₀
  refine ⟨c, fun B hB ↦ ?_⟩
  rw [← hasNonAdjColorPerm_congr (c₁ := cBin B) (c₂ := c)]
  · exact hcBin B
  · intro i hi
    have hex : ∃ B' ∈ bins, i ∈ B' := ⟨B, hB, hi⟩
    have hchoose := Classical.choose_spec hex
    have heq : Classical.choose hex = B := hbins.eq_of_mem_bins hchoose.1 hB hchoose.2 hi
    simp only [c, hex, ↓reduceDIte, heq]

/-- Every BPP packing lifts to a same-length CBPP packing over any color type with `|κ'| ≥ 2`. -/
theorem exists_tightAvoidingPacking_of_two_colors {ι κ κ' : Type*} [Fintype ι] [Fintype κ']
    (hcard : 2 ≤ (Finset.univ : Finset κ').card)
    (inst : CBPPInstance ι κ) {bins : List (Finset ι)}
    (hbins : IsBppPacking inst.capacity inst.weight bins) :
    ∃ c' : ι → κ', ∃ S : CBPPPacking (withColor inst c'), S.bins = bins := by
  obtain ⟨c', hc'⟩ := exists_tightAvoidingColor_of_two_colors hcard hbins
  exact ⟨c', bppPackingToCBPP (withColor inst c') hbins hc', rfl⟩

/-- Uniform coloring lift specialized to `Fin Q` for `Q ∈ {2, 5, 20}` (and any `Q ≥ 2`). -/
theorem exists_tightAvoidingPacking_fin {ι κ : Type*} [Fintype ι] {Q : ℕ} (hQ : 2 ≤ Q)
    (inst : CBPPInstance ι κ) {bins : List (Finset ι)}
    (hbins : IsBppPacking inst.capacity inst.weight bins) :
    ∃ c' : ι → Fin Q, ∃ S : CBPPPacking (withColor inst c'), S.bins = bins :=
  exists_tightAvoidingPacking_of_two_colors (κ' := Fin Q) (by simpa using hQ) inst hbins

/-- Concrete non-vacuity witness for Uniform Coloring on `Q ∈ {2, 5, 20}` (`Fin 2`, `Fin 5`,
`Fin 20`): a 3-item unit-weight bin `[0, 1, 2]` with sequential tight-avoiding coloring
`(0, 1, 0)` achieves `S.bins.length = 1 = inst.l1Bound` for each `Q ∈ {2, 5, 20}`. -/
theorem uniformColoring_q2_q5_q20_witness :
    ∀ Q ∈ ([2, 5, 20] : List ℕ),
      ∃ inst : CBPPInstance (Fin 3) (Fin Q),
        (∃ S : CBPPPacking inst, S.bins = [Finset.univ] ∧ S.bins.length = inst.l1Bound) ∧
        ∀ a pref, (a :: pref) <:+ [(0 : Fin 3), 1, 2] →
          pref.toFinset.tightColor inst.color ≠ some (inst.color a) := by
  intro Q hQ
  have hQ2 : 2 ≤ Q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl <;> omega
  have : NeZero Q := ⟨by omega⟩
  let col : Fin 3 → Fin Q := fun i ↦ if i = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let inst : CBPPInstance (Fin 3) (Fin Q) :=
    { capacity := 3
      hcap := by norm_num
      weight := fun _ ↦ 1
      hweight_pos := fun _ ↦ by norm_num
      hweight_le := fun _ ↦ by norm_num
      color := col }
  have havoid : ∀ a pref, (a :: pref) <:+ [(0 : Fin 3), 1, 2] →
      pref.toFinset.tightColor inst.color ≠ some (inst.color a) := by
    intro a pref hsuf
    rcases hsuf with ⟨r, hr⟩
    match r with
    | [] =>
      cases hr
      have hset : ([1, 2] : List (Fin 3)).toFinset = ({1, 2} : Finset (Fin 3)) := by decide
      have hcard2 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
      rw [hset, ne_eq, Finset.tightColor_eq_some_iff, hcard2]
      omega
    | [x] =>
      cases hr
      have hset : ([2] : List (Fin 3)).toFinset = {2} := by decide
      rw [hset, Finset.tightColor_singleton]
      intro heq
      have hval := congrArg Fin.val (Option.some.inj heq)
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp [inst, col, h21] at hval
    | [x, y] =>
      cases hr
      simp
    | x :: y :: z :: t =>
      exfalso
      have hlen := congrArg List.length hr
      simp at hlen
  have hperm : (Finset.univ : Finset (Fin 3)).HasNonAdjColorPerm inst.color := by
    have hset : ([(0 : Fin 3), 1, 2]).toFinset = Finset.univ := by decide
    rw [← hset]
    exact tightAvoidingSeqColor (by decide) havoid
  have hbpp : IsBppPacking inst.capacity inst.weight [Finset.univ] := by
    refine (isBppPacking_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro B hB; rw [List.mem_singleton.mp hB]; exact Finset.univ_nonempty
    · exact List.pairwise_singleton _ _
    · intro i; exact ⟨Finset.univ, List.mem_singleton.mpr rfl, Finset.mem_univ i⟩
    · intro B hB; rw [List.mem_singleton.mp hB]; norm_num [inst]
  let S : CBPPPacking inst := bppPackingToCBPP inst hbpp (fun B hB ↦ by
    rw [List.mem_singleton.mp hB]; exact hperm)
  have hl1 : inst.l1Bound = 1 := by
    rw [CBPPInstance.l1Bound_def]
    have hsum : (∑ i : Fin 3, inst.weight i) / inst.capacity = 1 := by norm_num [inst]
    rw [hsum]
    norm_num
  exact ⟨inst, ⟨S, rfl, by simp [S, hl1]⟩, havoid⟩

end UniformColoring

section Q2HColoring

private noncomputable def q2hSortedList {ι : Type*} (w : ι → ℝ) (B : Finset ι) : List ι :=
  B.toList.mergeSort (fun a b ↦ by classical exact decide (w b ≤ w a))

private noncomputable def q2hHeavyList {ι : Type*} (w : ι → ℝ) (B : Finset ι) : List ι :=
  (q2hSortedList w B).take ((B.card + 1) / 2)

private noncomputable def q2hLightList {ι : Type*} (w : ι → ℝ) (B : Finset ι) : List ι :=
  (q2hSortedList w B).drop ((B.card + 1) / 2)

private lemma q2hSortedList_perm {ι : Type*} (w : ι → ℝ) (B : Finset ι) :
    (q2hSortedList w B).Perm B.toList :=
  List.mergeSort_perm _ _

private lemma q2hSortedList_nodup {ι : Type*} (w : ι → ℝ) (B : Finset ι) :
    (q2hSortedList w B).Nodup :=
  (q2hSortedList_perm w B).nodup_iff.mpr B.nodup_toList

private lemma q2hSortedList_length {ι : Type*} (w : ι → ℝ) (B : Finset ι) :
    (q2hSortedList w B).length = B.card :=
  (q2hSortedList_perm w B).length_eq.trans B.length_toList

private lemma q2hSortedList_pairwise {ι : Type*} (w : ι → ℝ) (B : Finset ι) :
    (q2hSortedList w B).Pairwise (fun a b ↦ w b ≤ w a) := by
  classical
  have hp := List.pairwise_mergeSort
    (le := fun a b : ι ↦ decide (w b ≤ w a))
    (fun _ _ _ hab hbc ↦
      decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b ↦ by
      rcases le_total (w b) (w a) with h | h <;> simp [h])
    B.toList
  simpa [q2hSortedList, decide_eq_true_eq] using hp

private lemma q2hHeavy_append_light {ι : Type*} (w : ι → ℝ) (B : Finset ι) :
    q2hHeavyList w B ++ q2hLightList w B = q2hSortedList w B :=
  List.take_append_drop _ _

private lemma q2hHeavyList_nodup {ι : Type*} (w : ι → ℝ) (B : Finset ι) :
    (q2hHeavyList w B).Nodup := by
  have hnd := q2hSortedList_nodup w B
  rw [← q2hHeavy_append_light w B, List.nodup_append] at hnd
  exact hnd.1

private lemma q2hHeavyList_length {ι : Type*} (w : ι → ℝ) (B : Finset ι) :
    (q2hHeavyList w B).length = (B.card + 1) / 2 := by
  rw [q2hHeavyList, List.length_take, q2hSortedList_length]
  omega

private lemma q2hHeavy_subset_bin {ι : Type*} {w : ι → ℝ} {B : Finset ι} {i : ι}
    (hi : i ∈ q2hHeavyList w B) : i ∈ B := by
  rw [← Finset.mem_toList, ← (q2hSortedList_perm w B).mem_iff, ← q2hHeavy_append_light w B]
  exact List.mem_append_left _ hi

/-- **Q2H bin split (`sn-article.tex:561`)**: sorts `B.toList` in non-increasing weight order and
assigns color `1 : Fin 2` (heavy) to the heaviest `⌈|B| / 2⌉ = (B.card + 1) / 2` items and color
`0 : Fin 2` (light) to the remaining `B.card / 2` items. -/
noncomputable def q2hBinSplit {ι : Type*} (w : ι → ℝ) (B : Finset ι) : ι → Fin 2 :=
  fun i ↦ by classical exact if i ∈ q2hHeavyList w B then 1 else 0

/-- Definitional formula for `q2hBinSplit`. -/
theorem q2hBinSplit_def {ι : Type*} (w : ι → ℝ) (B : Finset ι) :
    q2hBinSplit w B = fun i ↦ by
      classical
      exact if i ∈ (B.toList.mergeSort (fun a b ↦ decide (w b ≤ w a))).take ((B.card + 1) / 2)
        then 1 else 0 := by
  unfold q2hBinSplit q2hHeavyList q2hSortedList
  rfl

/-- **Q2H instance coloring (`sn-article.tex:561`)**: colors each item `i` according to
`q2hBinSplit w B` in its bin `B ∈ bins` (and `0` if `i` lies in no bin of `bins`). -/
noncomputable def q2hColor {ι : Type*} (w : ι → ℝ) (bins : List (Finset ι)) : ι → Fin 2 :=
  fun i ↦ by
    classical
    exact if h : ∃ B ∈ bins, i ∈ B then q2hBinSplit w (Classical.choose h) i else 0

/-- Definitional formula for `q2hColor`. -/
theorem q2hColor_def {ι : Type*} (w : ι → ℝ) (bins : List (Finset ι)) :
    q2hColor w bins = fun i ↦ by
      classical
      exact if h : ∃ B ∈ bins, i ∈ B then q2hBinSplit w (Classical.choose h) i else 0 := by
  unfold q2hColor; rfl

/-- On any pairwise disjoint list of bins, `q2hColor w bins` agrees on each `B ∈ bins` with
`q2hBinSplit w B`. -/
theorem q2hColor_eq_of_mem {ι : Type*} (w : ι → ℝ) {bins : List (Finset ι)}
    (hdisj : bins.Pairwise Disjoint) {B : Finset ι} (hB : B ∈ bins) {i : ι} (hi : i ∈ B) :
    q2hColor w bins i = q2hBinSplit w B i := by
  classical
  have hex : ∃ B' ∈ bins, i ∈ B' := ⟨B, hB, hi⟩
  rw [q2hColor_def]
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = B := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj.forall hspec.1 hB hne) hspec.2 hi
  rw [heq]

private lemma q2hBinSplit_apply {ι : Type*} (w : ι → ℝ) (B : Finset ι) (i : ι) :
    q2hBinSplit w B i = by classical exact if i ∈ q2hHeavyList w B then 1 else 0 := by
  unfold q2hBinSplit; rfl

private lemma fin2_cases (g : Fin 2) : g = 0 ∨ g = 1 := by
  fin_cases g <;> simp

private lemma q2hBinSplit_counts {ι : Type*} (w : ι → ℝ) (B : Finset ι) :
    (B.filter fun i ↦ q2hBinSplit w B i = 1).card = (B.card + 1) / 2 ∧
    (B.filter fun i ↦ q2hBinSplit w B i = 0).card = B.card / 2 ∧
    ∀ i ∈ B, ∀ j ∈ B, q2hBinSplit w B i = 1 → q2hBinSplit w B j = 0 → w j ≤ w i := by
  classical
  have h1_mem : ∀ i : ι, i ∈ B ∧ q2hBinSplit w B i = 1 ↔ i ∈ q2hHeavyList w B := by
    intro i
    rw [q2hBinSplit_apply]
    constructor
    · rintro ⟨_, hi⟩
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hi
      exact absurd hi (by decide)
    · intro hi
      exact ⟨q2hHeavy_subset_bin hi, by simp [hi]⟩
  have hperm : (B.filter fun i ↦ q2hBinSplit w B i = 1).toList.Perm (q2hHeavyList w B) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
      (q2hHeavyList_nodup w B) ?_
    ext i
    simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_filter]
    exact h1_mem i
  have hcard1 : (B.filter fun i ↦ q2hBinSplit w B i = 1).card = (B.card + 1) / 2 := by
    rw [← Finset.length_toList, hperm.length_eq, q2hHeavyList_length]
  have hpart : (B.filter fun i ↦ q2hBinSplit w B i = 1).card +
      (B.filter fun i ↦ q2hBinSplit w B i = 0).card = B.card := by
    have heq0 : (B.filter fun i ↦ q2hBinSplit w B i ≠ 1) =
        B.filter fun i ↦ q2hBinSplit w B i = 0 := by
      ext i
      simp only [Finset.mem_filter]
      rcases fin2_cases (q2hBinSplit w B i) with h | h <;> simp [h]
    rw [← heq0]
    exact Finset.card_filter_add_card_filter_not (fun i ↦ q2hBinSplit w B i = 1)
  have hcard0 : (B.filter fun i ↦ q2hBinSplit w B i = 0).card = B.card / 2 := by omega
  refine ⟨hcard1, hcard0, fun i hi j hj hci hcj ↦ ?_⟩
  have hi_heavy : i ∈ q2hHeavyList w B := (h1_mem i).mp ⟨hi, hci⟩
  have hj_not : j ∉ q2hHeavyList w B := by
    intro hjh
    have h1 := ((h1_mem j).mpr hjh).2
    rw [h1] at hcj
    exact absurd hcj (by decide)
  have hj_sorted : j ∈ q2hHeavyList w B ++ q2hLightList w B := by
    rw [q2hHeavy_append_light, (q2hSortedList_perm w B).mem_iff, Finset.mem_toList]
    exact hj
  have hj_light : j ∈ q2hLightList w B := by
    rcases List.mem_append.mp hj_sorted with h | h
    · exact absurd h hj_not
    · exact h
  have hpw := q2hSortedList_pairwise w B
  rw [← q2hHeavy_append_light w B, List.pairwise_append] at hpw
  exact hpw.2.2 i hi_heavy j hj_light

/-- **Q2H counts and weight separation (`sn-article.tex:561`)**: in every bin `B ∈ bins` of a
pairwise disjoint bin list, `q2hColor w bins` colors exactly `(B.card + 1) / 2` items `1` (heavy),
exactly `B.card / 2` items `0` (light), and every heavy item has weight at least every light item
in `B`. -/
theorem q2hColor_counts {ι : Type*} (w : ι → ℝ) {bins : List (Finset ι)}
    (hdisj : bins.Pairwise Disjoint) {B : Finset ι} (hB : B ∈ bins) :
    (B.filter fun i ↦ q2hColor w bins i = 1).card = (B.card + 1) / 2 ∧
    (B.filter fun i ↦ q2hColor w bins i = 0).card = B.card / 2 ∧
    ∀ i ∈ B, ∀ j ∈ B, q2hColor w bins i = 1 → q2hColor w bins j = 0 → w j ≤ w i := by
  have hraw := q2hBinSplit_counts w B
  have hf1 : (B.filter fun i ↦ q2hColor w bins i = 1) =
      B.filter fun i ↦ q2hBinSplit w B i = 1 := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hi, hc⟩ ↦ ⟨hi, (q2hColor_eq_of_mem w hdisj hB hi).symm.trans hc⟩,
      fun ⟨hi, hc⟩ ↦ ⟨hi, (q2hColor_eq_of_mem w hdisj hB hi).trans hc⟩⟩
  have hf0 : (B.filter fun i ↦ q2hColor w bins i = 0) =
      B.filter fun i ↦ q2hBinSplit w B i = 0 := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hi, hc⟩ ↦ ⟨hi, (q2hColor_eq_of_mem w hdisj hB hi).symm.trans hc⟩,
      fun ⟨hi, hc⟩ ↦ ⟨hi, (q2hColor_eq_of_mem w hdisj hB hi).trans hc⟩⟩
  refine ⟨hf1 ▸ hraw.1, hf0 ▸ hraw.2.1, fun i hi j hj hci hcj ↦ ?_⟩
  rw [q2hColor_eq_of_mem w hdisj hB hi] at hci
  rw [q2hColor_eq_of_mem w hdisj hB hj] at hcj
  exact hraw.2.2 i hi j hj hci hcj

/-- **Q2H feasibility (`sn-article.tex:561`)**: every bin `B ∈ bins` of a pairwise disjoint bin
list admits a non-adjacent color permutation under `q2hColor w bins`. -/
theorem q2hColor_hasNonAdjColorPerm {ι : Type*} (w : ι → ℝ) {bins : List (Finset ι)}
    (hdisj : bins.Pairwise Disjoint) {B : Finset ι} (hB : B ∈ bins) :
    B.HasNonAdjColorPerm (q2hColor w bins) := by
  have hcnt := q2hColor_counts w hdisj hB
  rw [Finset.hasNonAdjColorPerm_iff]
  intro g
  rcases fin2_cases g with rfl | rfl
  · rw [hcnt.2.1]; omega
  · rw [hcnt.1]; omega

/-- **Q2H tight heavy color on odd bins**: whenever `B ∈ bins` has odd cardinality, the heavy
color `1 : Fin 2` is the unique tight color of `B` under `q2hColor w bins`. -/
theorem q2hColor_odd_tightColor {ι : Type*} (w : ι → ℝ) {bins : List (Finset ι)}
    (hdisj : bins.Pairwise Disjoint) {B : Finset ι} (hB : B ∈ bins) (hodd : B.card % 2 = 1) :
    B.tightColor (q2hColor w bins) = some 1 := by
  have hcnt := q2hColor_counts w hdisj hB
  rw [Finset.tightColor_eq_some_iff, hcnt.1]
  omega

/-- Lift a feasible BPP packing into a feasible CBPP packing under the `Q2H` coloring. -/
noncomputable def q2hColorCbppPacking {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} (hbins : IsBppPacking inst.capacity inst.weight bins) :
    CBPPPacking (withColor inst (q2hColor inst.weight bins)) :=
  { bins := bins
    nonempty := hbins.nonempty
    pairwiseDisjoint := hbins.pairwiseDisjoint
    cover := hbins.cover
    valid := fun B hB ↦ by
      rw [CBPPInstance.isPattern_iff, withColor_weight, withColor_capacity, withColor_color]
      exact ⟨hbins.weight_le B hB,
        q2hColor_hasNonAdjColorPerm inst.weight hbins.pairwiseDisjoint hB⟩ }

/-- Definitional formula for `q2hColorCbppPacking`. -/
theorem q2hColor_cbppPacking_def {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} (hbins : IsBppPacking inst.capacity inst.weight bins) :
    q2hColorCbppPacking inst hbins =
      { bins := bins
        nonempty := hbins.nonempty
        pairwiseDisjoint := hbins.pairwiseDisjoint
        cover := hbins.cover
        valid := fun B hB ↦ by
          rw [CBPPInstance.isPattern_iff, withColor_weight, withColor_capacity, withColor_color]
          exact ⟨hbins.weight_le B hB,
            q2hColor_hasNonAdjColorPerm inst.weight hbins.pairwiseDisjoint hB⟩ } := by
  unfold q2hColorCbppPacking; rfl

/-- `q2hColorCbppPacking` preserves the exact bin list `bins`. -/
@[simp]
theorem q2hColor_cbppPacking_bins {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} (hbins : IsBppPacking inst.capacity inst.weight bins) :
    (q2hColorCbppPacking inst hbins).bins = bins := by
  unfold q2hColorCbppPacking; rfl

/-- **Q2H preserves BPP optimality (`sn-article.tex:561`)**: any BPP-optimal packing `bins` lifts
to a CBPP-optimal packing under `q2hColor` with the exact same bin list `bins`. -/
theorem q2hColor_preserves_opt {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} (hbins : IsBppPacking inst.capacity inst.weight bins)
    (hopt : ∀ bins' : List (Finset ι),
      IsBppPacking inst.capacity inst.weight bins' → bins.length ≤ bins'.length) :
    ∃ S : CBPPPacking (withColor inst (q2hColor inst.weight bins)),
      S.bins = bins ∧
      ∀ S' : CBPPPacking (withColor inst (q2hColor inst.weight bins)),
        S.bins.length ≤ S'.bins.length := by
  refine ⟨q2hColorCbppPacking inst hbins, rfl, fun S' ↦ ?_⟩
  rw [q2hColor_cbppPacking_bins]
  exact hopt S'.bins (CBPPPacking.toIsBppPacking S')

end Q2HColoring

section QNColoring

/-- **QN distinct-color property (`sn-article.tex:618`)**: if `c : ι → κ` is injective (all items
have pairwise distinct colors), then every finite subset `B : Finset ι` admits a non-adjacent
color permutation. -/
theorem qn_hasNonAdjColorPerm_of_injective {ι κ : Type*} {c : ι → κ}
    (hc : Function.Injective c) (B : Finset ι) : B.HasNonAdjColorPerm c := by
  classical
  rw [Finset.hasNonAdjColorPerm_iff]
  intro g
  by_cases h0 : (B.filter fun i ↦ c i = g).card = 0
  · rw [h0]; omega
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
    have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, hxB⟩
    have hle1 : (B.filter fun i ↦ c i = g).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact hc (ha.2.trans hb.2.symm)
    omega

/-- **QN pattern reduction (`sn-article.tex:618`)**: when `inst.color` is injective, the CBPP
pattern condition reduces to the classical BPP capacity constraint. -/
theorem qn_isPattern_iff_bpp {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (hc : Function.Injective inst.color) (B : Finset ι) :
    inst.IsPattern B ↔ ∑ i ∈ B, inst.weight i ≤ inst.capacity := by
  rw [inst.isPattern_iff]
  exact ⟨And.left, fun h ↦ ⟨h, qn_hasNonAdjColorPerm_of_injective hc B⟩⟩

/-- **QN exact CBPP/BPP equivalence (`sn-article.tex:618`)**: when `inst.color` is injective,
`CBPPPacking inst` is in exact bin-list-preserving bijection with feasible BPP packings. -/
def qnCbppEquivBpp {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (hc : Function.Injective inst.color) :
    CBPPPacking inst ≃
      { bins : List (Finset ι) // IsBppPacking inst.capacity inst.weight bins } :=
  { toFun := fun S ↦ ⟨S.bins, CBPPPacking.toIsBppPacking S⟩
    invFun := fun b ↦
      bppPackingToCBPP inst b.2 (fun B _ ↦ qn_hasNonAdjColorPerm_of_injective hc B)
    left_inv := fun _ ↦ CBPPPacking.ext (bppPackingToCBPP_bins inst _ _)
    right_inv := fun b ↦ Subtype.ext
      (bppPackingToCBPP_bins inst b.2 (fun B _ ↦ qn_hasNonAdjColorPerm_of_injective hc B)) }

/-- Definitional formula for `qnCbppEquivBpp`. -/
theorem qn_cbpp_equiv_bpp_def {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (hc : Function.Injective inst.color) :
    qnCbppEquivBpp inst hc =
      { toFun := fun S ↦ ⟨S.bins, CBPPPacking.toIsBppPacking S⟩
        invFun := fun b ↦
          bppPackingToCBPP inst b.2 (fun B _ ↦ qn_hasNonAdjColorPerm_of_injective hc B)
        left_inv := fun _ ↦ CBPPPacking.ext (bppPackingToCBPP_bins inst _ _)
        right_inv := fun b ↦ Subtype.ext
          (bppPackingToCBPP_bins inst b.2
            (fun B _ ↦ qn_hasNonAdjColorPerm_of_injective hc B)) } := by
  unfold qnCbppEquivBpp; rfl

/-- `qnCbppEquivBpp` preserves the bin list in the forward direction. -/
@[simp]
theorem qn_cbpp_equiv_bpp_apply {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (hc : Function.Injective inst.color) (S : CBPPPacking inst) :
    (qnCbppEquivBpp inst hc S).1 = S.bins := by
  unfold qnCbppEquivBpp; rfl

/-- `qnCbppEquivBpp` preserves the bin list in the backward direction. -/
@[simp]
theorem qn_cbpp_equiv_bpp_symm_bins {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (hc : Function.Injective inst.color)
    (b : { bins : List (Finset ι) // IsBppPacking inst.capacity inst.weight bins }) :
    ((qnCbppEquivBpp inst hc).symm b).bins = b.1 := by
  unfold qnCbppEquivBpp; rfl

/-- Existence of a CBPP packing realizing a given bin list under `QN` coincides with BPP
feasibility. -/
theorem qn_cbpp_exists_iff_bpp {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (hc : Function.Injective inst.color) (bins : List (Finset ι)) :
    (∃ S : CBPPPacking inst, S.bins = bins) ↔ IsBppPacking inst.capacity inst.weight bins := by
  constructor
  · rintro ⟨S, rfl⟩
    exact CBPPPacking.toIsBppPacking S
  · intro hb
    exact ⟨(qnCbppEquivBpp inst hc).symm ⟨bins, hb⟩, qn_cbpp_equiv_bpp_symm_bins _ _ _⟩

end QNColoring

section ThreePartitionOptimality

/-- Under an exact 3-partition of `3 * m` items into 3-element bins each summing to
`inst.capacity`, the bin count and the continuous lower bound `inst.l1Bound` both equal `m`. -/
theorem threePartition_l1Bound_eq {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {m : ℕ} (hcard_univ : Fintype.card ι = 3 * m) {bins : List (Finset ι)}
    (hbins : IsBppPacking inst.capacity inst.weight bins)
    (hcard3 : ∀ B ∈ bins, B.card = 3)
    (hfull : ∀ B ∈ bins, ∑ i ∈ B, inst.weight i = inst.capacity) :
    bins.length = m ∧ inst.l1Bound = m := by
  have hsum_card : (bins.map Finset.card).sum = bins.length * 3 := by
    have hmap : bins.map Finset.card = bins.map fun _ ↦ 3 := List.map_congr_left hcard3
    rw [hmap]
    simp [List.sum_replicate]
  have hlen : bins.length = m := by
    have htot := hbins.sum_card_eq
    rw [hsum_card, hcard_univ] at htot
    omega
  have hsum_w : (bins.map fun B ↦ ∑ i ∈ B, inst.weight i).sum =
      (bins.length : ℝ) * inst.capacity := by
    have hmap : (bins.map fun B ↦ ∑ i ∈ B, inst.weight i) = bins.map fun _ ↦ inst.capacity :=
      List.map_congr_left hfull
    rw [hmap]
    simp [List.sum_replicate]
  have hl1 : inst.l1Bound = m := by
    rw [CBPPInstance.l1Bound_def, ← hbins.sum_weights_eq, hsum_w,
      mul_div_cancel_right₀ _ inst.hcap.ne', hlen]
    exact Nat.ceil_natCast m
  exact ⟨hlen, hl1⟩

/-- **Exact 3-partition CBPP optimality (`FalkenauerT` / `Random25to50`)**: an exact
3-partition into non-adjacently colored 3-item full bins yields an optimal CBPP packing achieving
`S.bins.length = m = inst.l1Bound` (`sn-article.tex:549, 555`). -/
theorem threePartition_cbpp_optimal {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {m : ℕ} (hcard_univ : Fintype.card ι = 3 * m) {bins : List (Finset ι)}
    (hbins : IsBppPacking inst.capacity inst.weight bins)
    (hcard3 : ∀ B ∈ bins, B.card = 3)
    (hfull : ∀ B ∈ bins, ∑ i ∈ B, inst.weight i = inst.capacity)
    (hcol : ∀ B ∈ bins, B.HasNonAdjColorPerm inst.color) :
    ∃ S : CBPPPacking inst,
      S.bins = bins ∧ S.bins.length = m ∧ inst.l1Bound = m ∧
      ∀ S' : CBPPPacking inst, S.bins.length ≤ S'.bins.length := by
  obtain ⟨hlen, hl1⟩ := threePartition_l1Bound_eq inst hcard_univ hbins hcard3 hfull
  let S := bppPackingToCBPP inst hbins hcol
  refine ⟨S, rfl, hlen, hl1, fun S' ↦ ?_⟩
  rw [bppPackingToCBPP_bins, hlen, ← hl1]
  exact CBPPInstance.l1Bound_le_length S'

/-- **Exact 3-partition under Q2H (`sn-article.tex:549, 555, 561`)**: every 3-item bin receives 2
heavy items of color `1` and 1 light item of color `0` with `tightColor = some 1`, and the
resulting CBPP packing achieves `S.bins.length = m = l1Bound`. -/
theorem threePartition_q2h_optimal {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {m : ℕ} (hcard_univ : Fintype.card ι = 3 * m) {bins : List (Finset ι)}
    (hbins : IsBppPacking inst.capacity inst.weight bins)
    (hcard3 : ∀ B ∈ bins, B.card = 3)
    (hfull : ∀ B ∈ bins, ∑ i ∈ B, inst.weight i = inst.capacity) :
    let inst' := withColor inst (q2hColor inst.weight bins)
    (∀ B ∈ bins,
      (B.filter fun i ↦ q2hColor inst.weight bins i = 1).card = 2 ∧
      (B.filter fun i ↦ q2hColor inst.weight bins i = 0).card = 1 ∧
      B.tightColor (q2hColor inst.weight bins) = some 1) ∧
    ∃ S : CBPPPacking inst',
      S.bins = bins ∧ S.bins.length = m ∧ inst'.l1Bound = m ∧
      ∀ S' : CBPPPacking inst', S.bins.length ≤ S'.bins.length := by
  dsimp only
  refine ⟨fun B hB ↦ ?_, ?_⟩
  · have hcnt := q2hColor_counts inst.weight hbins.pairwiseDisjoint hB
    have h3 := hcard3 B hB
    have hodd : B.card % 2 = 1 := by omega
    refine ⟨?_, ?_, q2hColor_odd_tightColor inst.weight hbins.pairwiseDisjoint hB hodd⟩
    · rw [hcnt.1, h3]
    · rw [hcnt.2.1, h3]
  · exact threePartition_cbpp_optimal (withColor inst (q2hColor inst.weight bins))
      hcard_univ hbins hcard3 hfull
      (fun B hB ↦ q2hColor_hasNonAdjColorPerm inst.weight hbins.pairwiseDisjoint hB)

/-- **Exact 3-partition under Uniform tight-avoiding coloring (`sn-article.tex:549, 555, 559`)**:
for any `κ'` with `2 ≤ |κ'|` (covering `Fin Q` for `Q ∈ {2, 5, 20}`), there exists a coloring
achieving `S.bins.length = m = inst'.l1Bound`. -/
theorem threePartition_uniform_optimal {ι κ κ' : Type*} [Fintype ι] [Fintype κ']
    (hcard : 2 ≤ (Finset.univ : Finset κ').card) (inst : CBPPInstance ι κ)
    {m : ℕ} (hcard_univ : Fintype.card ι = 3 * m) {bins : List (Finset ι)}
    (hbins : IsBppPacking inst.capacity inst.weight bins)
    (hcard3 : ∀ B ∈ bins, B.card = 3)
    (hfull : ∀ B ∈ bins, ∑ i ∈ B, inst.weight i = inst.capacity) :
    ∃ c' : ι → κ', ∃ S : CBPPPacking (withColor inst c'),
      S.bins = bins ∧ S.bins.length = m ∧ (withColor inst c').l1Bound = m ∧
      ∀ S' : CBPPPacking (withColor inst c'), S.bins.length ≤ S'.bins.length := by
  obtain ⟨c', hc'⟩ := exists_tightAvoidingColor_of_two_colors hcard hbins
  exact ⟨c', threePartition_cbpp_optimal (withColor inst c') hcard_univ hbins hcard3 hfull hc'⟩

/-- **Exact 3-partition under QN distinct coloring (`sn-article.tex:549, 555, 618`)**: any
injective coloring `c' : ι → κ'` preserves the optimal `m`-bin 3-partition achieving `l1Bound`. -/
theorem threePartition_qn_optimal {ι κ κ' : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    {c' : ι → κ'} (hc' : Function.Injective c')
    {m : ℕ} (hcard_univ : Fintype.card ι = 3 * m) {bins : List (Finset ι)}
    (hbins : IsBppPacking inst.capacity inst.weight bins)
    (hcard3 : ∀ B ∈ bins, B.card = 3)
    (hfull : ∀ B ∈ bins, ∑ i ∈ B, inst.weight i = inst.capacity) :
    ∃ S : CBPPPacking (withColor inst c'),
      S.bins = bins ∧ S.bins.length = m ∧ (withColor inst c').l1Bound = m ∧
      ∀ S' : CBPPPacking (withColor inst c'), S.bins.length ≤ S'.bins.length :=
  threePartition_cbpp_optimal (withColor inst c') hcard_univ hbins hcard3 hfull
    (fun B _ ↦ qn_hasNonAdjColorPerm_of_injective hc' B)

private def tripleBin (m : ℕ) (k : Fin m) : Finset (Fin (3 * m)) :=
  {⟨3 * k.1, by omega⟩, ⟨3 * k.1 + 1, by omega⟩, ⟨3 * k.1 + 2, by omega⟩}

private lemma tripleBin_ne01 (m : ℕ) (k : Fin m) :
    (⟨3 * k.1, by omega⟩ : Fin (3 * m)) ≠ ⟨3 * k.1 + 1, by omega⟩ := by
  simp [Fin.ext_iff]

private lemma tripleBin_ne02 (m : ℕ) (k : Fin m) :
    (⟨3 * k.1, by omega⟩ : Fin (3 * m)) ≠ ⟨3 * k.1 + 2, by omega⟩ := by
  simp [Fin.ext_iff]

private lemma tripleBin_ne12 (m : ℕ) (k : Fin m) :
    (⟨3 * k.1 + 1, by omega⟩ : Fin (3 * m)) ≠ ⟨3 * k.1 + 2, by omega⟩ := by
  simp [Fin.ext_iff]

private lemma tripleBin_card (m : ℕ) (k : Fin m) : (tripleBin m k).card = 3 := by
  rw [tripleBin, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [tripleBin_ne12 m k]
  · simp [tripleBin_ne01 m k, tripleBin_ne02 m k]

private lemma tripleBin_sum {m : ℕ} (w : Fin (3 * m) → ℝ) (k : Fin m) :
    ∑ i ∈ tripleBin m k, w i =
      w ⟨3 * k.1, by omega⟩ + w ⟨3 * k.1 + 1, by omega⟩ + w ⟨3 * k.1 + 2, by omega⟩ := by
  rw [tripleBin, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simp [tripleBin_ne12 m k]
  · simp [tripleBin_ne01 m k, tripleBin_ne02 m k]

private lemma tripleBin_disjoint {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    Disjoint (tripleBin m a) (tripleBin m b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have hneq : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
  simp only [tripleBin, Finset.mem_insert, Finset.mem_singleton] at hxa hxb
  rcases hxa with rfl | rfl | rfl <;> rcases hxb with hb | hb | hb <;>
    have hval := congrArg Fin.val hb <;> dsimp at hval <;> omega

private lemma tripleBins_bppPacking {m : ℕ} (W : ℝ) (w : Fin (3 * m) → ℝ)
    (hsum : ∀ k : Fin m, ∑ i ∈ tripleBin m k, w i = W) :
    IsBppPacking W w (List.ofFn (tripleBin m)) := by
  refine (isBppPacking_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    rw [List.mem_ofFn] at hB
    rcases hB with ⟨k, rfl⟩
    exact ⟨⟨3 * k.1, by omega⟩, by simp [tripleBin]⟩
  · rw [List.pairwise_ofFn]
    intro a b hab
    exact tripleBin_disjoint hab.ne
  · intro i
    refine ⟨tripleBin m ⟨i.1 / 3, by omega⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
    simp only [tripleBin, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  · intro B hB
    rw [List.mem_ofFn] at hB
    rcases hB with ⟨k, rfl⟩
    exact (hsum k).le

private lemma tripleBins_witness_core (m : ℕ) (W : ℝ) (hW : 0 < W) (w : Fin (3 * m) → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_le : ∀ i, w i ≤ W)
    (hsum : ∀ k : Fin m, ∑ i ∈ tripleBin m k, w i = W) :
    ∃ inst : CBPPInstance (Fin (3 * m)) ℕ,
      inst.capacity = W ∧
      inst.weight = w ∧
      ∃ bins : List (Finset (Fin (3 * m))),
        IsBppPacking inst.capacity inst.weight bins ∧
        bins.length = m ∧
        (∀ B ∈ bins, B.card = 3 ∧ ∑ i ∈ B, inst.weight i = inst.capacity) ∧
        (∃ S : CBPPPacking (withColor inst (q2hColor inst.weight bins)),
          S.bins = bins ∧ S.bins.length = m ∧
          (withColor inst (q2hColor inst.weight bins)).l1Bound = m) := by
  let inst : CBPPInstance (Fin (3 * m)) ℕ :=
    { capacity := W
      hcap := hW
      weight := w
      hweight_pos := hw_pos
      hweight_le := hw_le
      color := fun i ↦ i.1 }
  let bins := List.ofFn (tripleBin m)
  have hbpp := tripleBins_bppPacking W inst.weight hsum
  have hcard3 : ∀ B ∈ bins, B.card = 3 := fun B hB ↦ by
    rcases List.mem_ofFn.mp hB with ⟨k, rfl⟩
    exact tripleBin_card m k
  have hfull : ∀ B ∈ bins, ∑ i ∈ B, inst.weight i = inst.capacity := fun B hB ↦ by
    rcases List.mem_ofFn.mp hB with ⟨k, rfl⟩
    exact hsum k
  obtain ⟨_, S, hSbins, hSlen, hSl1, _⟩ :=
    threePartition_q2h_optimal inst (Fintype.card_fin (3 * m)) hbpp hcard3 hfull
  exact ⟨inst, rfl, rfl, bins, hbpp, List.length_ofFn,
    fun B hB ↦ ⟨hcard3 B hB, hfull B hB⟩, S, hSbins, hSlen, hSl1⟩

/-- Parametric non-vacuity witness for `FalkenauerT` (`W = 1000`, `n = 3 * m`, e.g., `m = 20`
gives `n = 60`): integer weights `(400, 350, 250)` per triple sum to `1000` and satisfy
`threePartition_q2h_optimal`. -/
theorem falkenauerT_3partition_witness (m : ℕ) :
    let w : Fin (3 * m) → ℝ := fun i ↦
      if i.1 % 3 = 0 then 400 else if i.1 % 3 = 1 then 350 else 250
    ∃ inst : CBPPInstance (Fin (3 * m)) ℕ,
      inst.capacity = 1000 ∧
      inst.weight = w ∧
      ∃ bins : List (Finset (Fin (3 * m))),
        IsBppPacking inst.capacity inst.weight bins ∧
        bins.length = m ∧
        (∀ B ∈ bins, B.card = 3 ∧ ∑ i ∈ B, inst.weight i = inst.capacity) ∧
        (∃ S : CBPPPacking (withColor inst (q2hColor inst.weight bins)),
          S.bins = bins ∧ S.bins.length = m ∧
          (withColor inst (q2hColor inst.weight bins)).l1Bound = m) := by
  dsimp only
  let w : Fin (3 * m) → ℝ := fun i ↦
    if i.1 % 3 = 0 then 400 else if i.1 % 3 = 1 then 350 else 250
  refine tripleBins_witness_core m 1000 (by norm_num) w
    (fun i ↦ by dsimp [w]; split_ifs <;> norm_num)
    (fun i ↦ by dsimp [w]; split_ifs <;> norm_num)
    (fun k ↦ by rw [tripleBin_sum]; dsimp [w]; split_ifs <;> first | omega | norm_num)

/-- Parametric non-vacuity witness for `Random25to50` (any `W > 0`, e.g., `W = 10^3 + 1` or
`W = 10^6 + 1`, and `n = 3 * m`): weights in `[W / 4, W / 2]` per triple sum to `W` and satisfy
`threePartition_q2h_optimal`. -/
theorem random25to50_3partition_witness (m : ℕ) (W : ℝ) (hW : 0 < W) :
    let w : Fin (3 * m) → ℝ := fun i ↦
      if i.1 % 3 = 0 then 3 * W / 8 else if i.1 % 3 = 1 then 3 * W / 8 else W / 4
    ∃ inst : CBPPInstance (Fin (3 * m)) ℕ,
      inst.capacity = W ∧
      inst.weight = w ∧
      (∀ i, W / 4 ≤ inst.weight i ∧ inst.weight i ≤ W / 2) ∧
      ∃ bins : List (Finset (Fin (3 * m))),
        IsBppPacking inst.capacity inst.weight bins ∧
        bins.length = m ∧
        (∀ B ∈ bins, B.card = 3 ∧ ∑ i ∈ B, inst.weight i = inst.capacity) ∧
        (∃ S : CBPPPacking (withColor inst (q2hColor inst.weight bins)),
          S.bins = bins ∧ S.bins.length = m ∧
          (withColor inst (q2hColor inst.weight bins)).l1Bound = m) := by
  dsimp only
  let w : Fin (3 * m) → ℝ := fun i ↦
    if i.1 % 3 = 0 then 3 * W / 8 else if i.1 % 3 = 1 then 3 * W / 8 else W / 4
  obtain ⟨inst, hcap, hw, bins, hbpp, hlen, h3, S, hSb, hSl, hSl1⟩ :=
    tripleBins_witness_core m W hW w
      (fun i ↦ by dsimp [w]; split_ifs <;> linarith)
      (fun i ↦ by dsimp [w]; split_ifs <;> linarith)
      (fun k ↦ by rw [tripleBin_sum]; dsimp [w]; split_ifs <;> first | omega | linarith)
  refine ⟨inst, hcap, hw, fun i ↦ ?_, bins, hbpp, hlen, h3, S, hSb, hSl, hSl1⟩
  rw [hw]
  dsimp [w]
  split_ifs <;> constructor <;> linarith

end ThreePartitionOptimality

end Papers.arxiv_2310_04471
