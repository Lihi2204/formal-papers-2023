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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2304_02752.WeightedHypergraph

import PaperLib.Optimization.IntegerProgramming.Farkas
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximum Subhypergraph Density, Hu–Wu–Chan LP Duality, and the Minimax Theorem

This module formalizes Theorem `\label{main}` (Section 2, lines 274–278) and Section 3 (lines
280–383) of Yuly Billig's *"Dense clusters in hypergraphs"* (`arXiv:2304.02752`), establishing the
minimax identity between maximum subhypergraph density and the minimum of `sMax` over all support
matrices, together with the Hu–Wu–Chan linear-programming characterization and block-decomposition
properties of optimal support matrices.

## Main declarations

- `WeightedHypergraph.subhypergraphPairs`, `WeightedHypergraph.maxSubhypergraphAlpha`: the finite
  collection of nonempty-vertex subhypergraph pairs `(V', E')` of `H` and the maximum
  subhypergraph density `\max_{H' \subset H} \alpha(H')`.
- `WeightedHypergraph.sum_eWeight_mul_le_of_le_inc`, `WeightedHypergraph.IsLPFeasible`,
  `WeightedHypergraph.isGreatest_lpObjective_maxSubhypergraphAlpha`: Corollary
  `\label{constraints}` via finite threshold-peeling induction, and the Hu–Wu–Chan linear
  programming characterization of `maxSubhypergraphAlpha`.
- `WeightedHypergraph.exists_isSupportMatrix_colSum_eq`,
  `WeightedHypergraph.exists_isSupportMatrix_colSum_le`,
  `WeightedHypergraph.exists_isSupportMatrix_colSum_le_of_inc`: Proposition `\label{existence}`
  parts (a) and (b), proved via nonnegative Farkas alternatives from
  `PaperLib.Optimization.IntegerProgramming.Farkas`.
- `WeightedHypergraph.exists_isSupportMatrix_sMax_eq_maxSubhypergraphAlpha`,
  `WeightedHypergraph.isLeast_sMax_maxSubhypergraphAlpha`,
  `WeightedHypergraph.sInf_sMax_eq_maxSubhypergraphAlpha`,
  `WeightedHypergraph.sInf_sMax_eq_sSup_lpObjective`: Theorem `\label{main}`, proving attainment
  and exact equality of the minimax problem.
- `WeightedHypergraph.IsSupportMatrix.block_decomposition_of_colSum_eq`,
  `WeightedHypergraph.IsSupportMatrix.colSum_eq_of_pairAlpha_eq_sMax`,
  `WeightedHypergraph.IsSupportMatrix.block_decomposition_of_pairAlpha_eq_sMax`: Remark
  `\label{block}` showing block-diagonal decoupling of support matrices achieving density `\alpha`
  on a subhypergraph.
- `WeightedHypergraph.nonuniformWitnessOptimalMatrix`,
  `WeightedHypergraph.nonuniformWeightedWitness_minimax_spec`: non-degenerate witness on
  `nonuniformWeightedWitness` attaining `maxSubhypergraphAlpha = 7 / 4` and exhibiting nontrivial
  block decomposition.

## Source correspondence

- `main.tex`, Section 2 & Section 3:
  - Section 2, Theorem `\label{main}` (lines 274–278):
    `WeightedHypergraph.exists_isSupportMatrix_sMax_eq_maxSubhypergraphAlpha`,
    `WeightedHypergraph.isLeast_sMax_maxSubhypergraphAlpha`,
    `WeightedHypergraph.sInf_sMax_eq_maxSubhypergraphAlpha`.
  - Section 3, Proposition `\label{existence}` (lines 287–297):
    - part (a): `WeightedHypergraph.exists_isSupportMatrix_colSum_eq`;
    - part (b): `WeightedHypergraph.exists_isSupportMatrix_colSum_le`,
      `WeightedHypergraph.exists_isSupportMatrix_colSum_le_of_inc`.
  - Section 3, Hu–Wu–Chan LP Lemma (lines 305–312):
    `WeightedHypergraph.IsLPFeasible`,
    `WeightedHypergraph.sum_eWeight_mul_le_maxSubhypergraphAlpha_of_isLPFeasible`,
    `WeightedHypergraph.exists_isLPFeasible_sum_eq_maxSubhypergraphAlpha`,
    `WeightedHypergraph.isGreatest_lpObjective_maxSubhypergraphAlpha`,
    `WeightedHypergraph.sSup_lpObjective_eq_maxSubhypergraphAlpha`.
  - Section 3, Corollary `\label{constraints}` (lines 314–320):
    `WeightedHypergraph.sum_eWeight_mul_le_of_le_inc`.
  - Section 3, Remark `\label{block}` (lines 380–383):
    `WeightedHypergraph.IsSupportMatrix.block_decomposition_of_colSum_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2304_02752

namespace WeightedHypergraph

/-! ### Maximum subhypergraph density -/

section MaxSubhypergraphAlpha

variable {V E : Type*}

/-- The finite set of all nonempty-vertex subhypergraph pairs `(V', E')` of `H`. -/
noncomputable def subhypergraphPairs (H : WeightedHypergraph V E) :
    Finset (Finset V × Finset E) :=
  @Finset.filter (Finset V × Finset E)
    (fun p ↦ H.IsSubhypergraphPair p.1 p.2 ∧ p.1.Nonempty) (Classical.decPred _)
    (H.verts.powerset ×ˢ H.edges.powerset)

/-- Definitional unfolding of `H.subhypergraphPairs`. -/
lemma subhypergraphPairs_def (H : WeightedHypergraph V E) :
    H.subhypergraphPairs =
      @Finset.filter (Finset V × Finset E)
        (fun p ↦ H.IsSubhypergraphPair p.1 p.2 ∧ p.1.Nonempty) (Classical.decPred _)
        (H.verts.powerset ×ˢ H.edges.powerset) :=
  rfl

/-- Membership characterization of `H.subhypergraphPairs`. -/
@[simp, grind =] lemma mem_subhypergraphPairs_iff {H : WeightedHypergraph V E}
    {p : Finset V × Finset E} :
    p ∈ H.subhypergraphPairs ↔ H.IsSubhypergraphPair p.1 p.2 ∧ p.1.Nonempty := by
  rw [subhypergraphPairs_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product,
    Finset.mem_powerset, Finset.mem_powerset]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hsub, hne⟩ ↦ ⟨⟨hsub.1, hsub.2.1⟩, hsub, hne⟩⟩

/-- When `H.verts` is nonempty, `H.subhypergraphPairs` is nonempty (containing
`(H.verts, H.edges)`). -/
lemma subhypergraphPairs_nonempty {H : WeightedHypergraph V E} (hV : H.verts.Nonempty) :
    H.subhypergraphPairs.Nonempty :=
  ⟨(H.verts, H.edges), mem_subhypergraphPairs_iff.mpr ⟨isSubhypergraphPair_self H, hV⟩⟩

/-- Every pair in `H.subhypergraphPairs` induces `H.verts.Nonempty`. -/
lemma verts_nonempty_of_mem_subhypergraphPairs {H : WeightedHypergraph V E}
    {p : Finset V × Finset E} (hp : p ∈ H.subhypergraphPairs) : H.verts.Nonempty := by
  rcases mem_subhypergraphPairs_iff.mp hp with ⟨hsub, ⟨v, hv⟩⟩
  exact ⟨v, hsub.1 hv⟩

/-- The *maximum subhypergraph density* `\max_{H' \subset H} \alpha(H')` over all
nonempty-vertex subhypergraph pairs `(V', E')` of `H`, totalized to `0` when `H.verts` is
empty. -/
noncomputable def maxSubhypergraphAlpha (H : WeightedHypergraph V E) : ℝ :=
  @dite ℝ H.verts.Nonempty (Classical.dec _)
    (fun hV ↦ H.subhypergraphPairs.sup' (H.subhypergraphPairs_nonempty hV)
      (fun p ↦ H.pairAlpha p.1 p.2))
    (fun _ ↦ 0)

/-- Definitional unfolding of `H.maxSubhypergraphAlpha`. -/
lemma maxSubhypergraphAlpha_def (H : WeightedHypergraph V E) :
    H.maxSubhypergraphAlpha =
      @dite ℝ H.verts.Nonempty (Classical.dec _)
        (fun hV ↦ H.subhypergraphPairs.sup' (H.subhypergraphPairs_nonempty hV)
          (fun p ↦ H.pairAlpha p.1 p.2))
        (fun _ ↦ 0) :=
  rfl

/-- When `H.verts` is empty, `H.maxSubhypergraphAlpha = 0`. -/
lemma maxSubhypergraphAlpha_of_not_nonempty {H : WeightedHypergraph V E}
    (hV : ¬ H.verts.Nonempty) : H.maxSubhypergraphAlpha = 0 := by
  rw [maxSubhypergraphAlpha_def]
  split_ifs
  rfl

/-- When `H.verts = ∅`, `H.maxSubhypergraphAlpha = 0`. -/
@[simp] lemma maxSubhypergraphAlpha_eq_empty {H : WeightedHypergraph V E}
    (hV : H.verts = ∅) : H.maxSubhypergraphAlpha = 0 :=
  maxSubhypergraphAlpha_of_not_nonempty (by rw [hV]; exact Finset.not_nonempty_empty)

/-- When `H.verts` is nonempty, `H.maxSubhypergraphAlpha` equals the `Finset.sup'` of
`H.pairAlpha` over `H.subhypergraphPairs`. -/
lemma maxSubhypergraphAlpha_eq_sup' {H : WeightedHypergraph V E} (hV : H.verts.Nonempty) :
    H.maxSubhypergraphAlpha =
      H.subhypergraphPairs.sup' (H.subhypergraphPairs_nonempty hV)
        (fun p ↦ H.pairAlpha p.1 p.2) := by
  rw [maxSubhypergraphAlpha_def]
  split_ifs
  rfl

/-- Every nonempty-vertex subhypergraph `(V', E')` of `H` has density at most
`H.maxSubhypergraphAlpha`. -/
theorem pairAlpha_le_maxSubhypergraphAlpha {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    (hV' : V'.Nonempty) : H.pairAlpha V' E' ≤ H.maxSubhypergraphAlpha := by
  have hV : H.verts.Nonempty := ⟨hV'.choose, hsub.1 hV'.choose_spec⟩
  rw [maxSubhypergraphAlpha_eq_sup' hV]
  exact Finset.le_sup' (fun p : Finset V × Finset E ↦ H.pairAlpha p.1 p.2)
    (mem_subhypergraphPairs_iff (p := (V', E')).mpr ⟨hsub, hV'⟩)

/-- Restriction-carrier version of `pairAlpha_le_maxSubhypergraphAlpha`. -/
theorem restrict_alpha_le_maxSubhypergraphAlpha {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    (hV' : V'.Nonempty) : (H.restrict V' E').alpha ≤ H.maxSubhypergraphAlpha := by
  rw [restrict_alpha_eq_pairAlpha hsub.1 hsub.2.1]
  exact pairAlpha_le_maxSubhypergraphAlpha hsub hV'

/-- When `H.verts` is nonempty, `H.maxSubhypergraphAlpha` is attained by some nonempty-vertex
subhypergraph pair `(V', E')` of `H`. -/
theorem exists_subhypergraphPair_alpha_eq_maxSubhypergraphAlpha
    {H : WeightedHypergraph V E} (hV : H.verts.Nonempty) :
    ∃ V' E', H.IsSubhypergraphPair V' E' ∧ V'.Nonempty ∧
      H.pairAlpha V' E' = H.maxSubhypergraphAlpha := by
  rw [maxSubhypergraphAlpha_eq_sup' hV]
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' (H.subhypergraphPairs_nonempty hV)
    (fun p : Finset V × Finset E ↦ H.pairAlpha p.1 p.2)
  rcases mem_subhypergraphPairs_iff.mp hp with ⟨hsub, hV'⟩
  exact ⟨p.1, p.2, hsub, hV', hmax.symm⟩

/-- Upper-bound characterization of `H.maxSubhypergraphAlpha` when `H.verts` is nonempty. -/
theorem maxSubhypergraphAlpha_le_iff {H : WeightedHypergraph V E} (hV : H.verts.Nonempty)
    {α : ℝ} :
    H.maxSubhypergraphAlpha ≤ α ↔
      ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ α := by
  rw [maxSubhypergraphAlpha_eq_sup' hV, Finset.sup'_le_iff]
  constructor
  · intro h V' E' hsub hV'
    exact h (V', E') (mem_subhypergraphPairs_iff.mpr ⟨hsub, hV'⟩)
  · intro h p hp
    rcases mem_subhypergraphPairs_iff.mp hp with ⟨hsub, hV'⟩
    exact h p.1 p.2 hsub hV'

/-- The global density `H.alpha` is bounded above by `H.maxSubhypergraphAlpha` when `H.verts`
is nonempty. -/
theorem alpha_le_maxSubhypergraphAlpha {H : WeightedHypergraph V E} (hV : H.verts.Nonempty) :
    H.alpha ≤ H.maxSubhypergraphAlpha := by
  rw [← pairAlpha_self H]
  exact pairAlpha_le_maxSubhypergraphAlpha (isSubhypergraphPair_self H) hV

/-- Nonnegativity of `H.maxSubhypergraphAlpha` when `H.HasPosWeights`. -/
lemma maxSubhypergraphAlpha_nonneg {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) :
    0 ≤ H.maxSubhypergraphAlpha := by
  by_cases hV : H.verts.Nonempty
  · exact (alpha_nonneg hpos).trans (alpha_le_maxSubhypergraphAlpha hV)
  · rw [maxSubhypergraphAlpha_of_not_nonempty hV]

/-- Positivity of `H.maxSubhypergraphAlpha` when `H` has positive weights and nonempty vertices
and hyperedges. -/
lemma maxSubhypergraphAlpha_pos_of_edges_nonempty {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) :
    0 < H.maxSubhypergraphAlpha :=
  (alpha_pos hpos hV hE).trans_le (alpha_le_maxSubhypergraphAlpha hV)

/-- Positivity of `H.maxSubhypergraphAlpha` under positive weights, the standing assumptions,
and nonempty vertex set. -/
lemma maxSubhypergraphAlpha_pos {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hs : H.IsStanding) (hV : H.verts.Nonempty) : 0 < H.maxSubhypergraphAlpha :=
  maxSubhypergraphAlpha_pos_of_edges_nonempty hpos hV (hs.edges_nonempty_of_verts_nonempty hV)

/-- Upper bound `H.maxSubhypergraphAlpha ≤ sMax A` for any support matrix `A` of `H`. -/
theorem maxSubhypergraphAlpha_le_sMax {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) :
    H.maxSubhypergraphAlpha ≤ sMax A := by
  by_cases hV : H.verts.Nonempty
  · exact (maxSubhypergraphAlpha_le_iff hV).mpr fun V' E' hsub hV' ↦
      pairAlpha_le_sMax_of_isSupportMatrix hpos hA hsub hV'
  · rw [maxSubhypergraphAlpha_of_not_nonempty hV]
    exact sMax_nonneg_of_isSupportMatrix hA

/-- If `H` has positive weights, every active hyperedge has nonempty support, and
`H.maxSubhypergraphAlpha ≤ H.alpha`, then `H.dual.maxSubhypergraphAlpha ≤ (H.alpha)⁻¹` when
`H.edges` is nonempty. -/
lemma dual_maxSubhypergraphAlpha_le_inv {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) (hE : H.edges.Nonempty)
    (hmax : H.maxSubhypergraphAlpha ≤ H.alpha) :
    H.dual.maxSubhypergraphAlpha ≤ (H.alpha)⁻¹ := by
  have hV : H.verts.Nonempty := by
    obtain ⟨e, he⟩ := hE
    obtain ⟨v, hv⟩ := hinc e he
    exact ⟨v, H.inc_subset_verts he hv⟩
  have hmax' : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ H.alpha :=
    (maxSubhypergraphAlpha_le_iff hV).mp hmax
  refine (maxSubhypergraphAlpha_le_iff ?_).mpr fun E' V' hsub hE' ↦ ?_
  · simpa [dual_verts] using hE
  · exact dual_pairAlpha_le_inv_of_forall_le hpos hinc hmax' hsub hE'

end MaxSubhypergraphAlpha

/-! ### Corollary `\label{constraints}` and the Hu–Wu–Chan LP Lemma -/

section LinearProgramming

variable {V E : Type*}

/-- **Weighted incidence-inequality bound.** If `H` has positive weights, every hyperedge
`e ∈ H.edges` has nonempty support, and every nonempty-vertex subhypergraph `(V', E')` of `H`
has density at most `α`, then any nonnegative vectors `p : H.edges → ℝ` and `q : H.verts → ℝ`
satisfying `p i ≤ q j` whenever `(j : V) ∈ H.inc (i : E)` obey
`\sum_i u_i p_i ≤ α \sum_j w_j q_j`. -/
theorem sum_eWeight_mul_le_of_le_inc {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {α : ℝ}
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ α)
    {p : H.edges → ℝ} {q : H.verts → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hpq : ∀ (i : H.edges) (j : H.verts), (j : V) ∈ H.inc (i : E) → p i ≤ q j) :
    ∑ i : H.edges, H.eWeight i * p i ≤ α * ∑ j : H.verts, H.vWeight j * q j := by
  classical
  have hind : ∀ (n : ℕ) (p : H.edges → ℝ) (q : H.verts → ℝ),
      (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
      (∀ (i : H.edges) (j : H.verts), (j : V) ∈ H.inc (i : E) → p i ≤ q j) →
      #(Finset.univ.filter fun i : H.edges ↦ 0 < p i) +
          #(Finset.univ.filter fun j : H.verts ↦ 0 < q j) ≤ n →
      ∑ i : H.edges, H.eWeight i * p i ≤ α * ∑ j : H.verts, H.vWeight j * q j := by
    intro n
    induction n with
    | zero =>
      intro p q hp hq _ hcard
      have hp0 : ∀ i : H.edges, p i = 0 := fun i ↦ by
        by_contra hne
        have hpos_p : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hne)
        have hmem : i ∈ Finset.univ.filter fun i : H.edges ↦ 0 < p i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos_p⟩
        have hpos_card : 0 < #(Finset.univ.filter fun i : H.edges ↦ 0 < p i) :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hq0 : ∀ j : H.verts, q j = 0 := fun j ↦ by
        by_contra hne
        have hpos_q : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm hne)
        have hmem : j ∈ Finset.univ.filter fun j : H.verts ↦ 0 < q j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos_q⟩
        have hpos_card : 0 < #(Finset.univ.filter fun j : H.verts ↦ 0 < q j) :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      simp [hp0, hq0]
    | succ n ih =>
      intro p q hp hq hpq hcard
      let SE : Finset H.edges := Finset.univ.filter fun i ↦ 0 < p i
      let SV : Finset H.verts := Finset.univ.filter fun j ↦ 0 < q j
      by_cases hSV : SV.Nonempty
      · let vals : Finset ℝ := SV.image q ∪ SE.image p
        have hvals : vals.Nonempty := Finset.Nonempty.inl (hSV.image q)
        let t : ℝ := vals.min' hvals
        have ht_mem : t ∈ vals := Finset.min'_mem vals hvals
        have ht_pos : 0 < t := by
          rcases Finset.mem_union.mp ht_mem with h | h
          · obtain ⟨j, hj, hqj⟩ := Finset.mem_image.mp h
            rw [← hqj]
            exact (Finset.mem_filter.mp hj).2
          · obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp h
            rw [← hpi]
            exact (Finset.mem_filter.mp hi).2
        have ht_le_q : ∀ j ∈ SV, t ≤ q j := fun j hj ↦
          Finset.min'_le vals (q j) (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem q hj)))
        have ht_le_p : ∀ i ∈ SE, t ≤ p i := fun i hi ↦
          Finset.min'_le vals (p i) (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem p hi)))
        let Vt : Finset V := SV.image Subtype.val
        let Et : Finset E := SE.image Subtype.val
        have hVt_sub : Vt ⊆ H.verts := by
          intro v hv
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact j.2
        have hEt_sub : Et ⊆ H.edges := by
          intro e he
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
          exact i.2
        have hsub : H.IsSubhypergraphPair Vt Et := by
          refine ⟨hVt_sub, hEt_sub, fun e he v hv ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
          have hvH : v ∈ H.verts := H.inc_subset_verts i.2 hv
          have hp_pos : 0 < p i := (Finset.mem_filter.mp hi).2
          have hq_pos : 0 < q ⟨v, hvH⟩ := hp_pos.trans_le (hpq i ⟨v, hvH⟩ hv)
          exact Finset.mem_image.mpr ⟨⟨v, hvH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_pos⟩,
            rfl⟩
        have hVt_ne : Vt.Nonempty := hSV.image Subtype.val
        have halpha : H.pairAlpha Vt Et ≤ α := hmax Vt Et hsub hVt_ne
        have hwtVt_pos : 0 < H.wtV Vt := wtV_pos hpos hVt_sub hVt_ne
        have hwt_le : H.wtE Et ≤ α * H.wtV Vt := by
          rw [pairAlpha_def, div_le_iff₀ hwtVt_pos] at halpha
          exact halpha
        have hwtVt_eq : H.wtV Vt = ∑ j ∈ SV, H.vWeight j.1 := by
          rw [wtV_def, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        have hwtEt_eq : H.wtE Et = ∑ i ∈ SE, H.eWeight i.1 := by
          rw [wtE_def, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        rw [hwtVt_eq, hwtEt_eq] at hwt_le
        let p' : H.edges → ℝ := fun i ↦ if i ∈ SE then p i - t else 0
        let q' : H.verts → ℝ := fun j ↦ if j ∈ SV then q j - t else 0
        have hp' : ∀ i, 0 ≤ p' i := fun i ↦ by
          dsimp [p']
          split_ifs with hi
          · linarith [ht_le_p i hi]
          · exact le_rfl
        have hq' : ∀ j, 0 ≤ q' j := fun j ↦ by
          dsimp [q']
          split_ifs with hj
          · linarith [ht_le_q j hj]
          · exact le_rfl
        have hpq' : ∀ (i : H.edges) (j : H.verts), (j : V) ∈ H.inc (i : E) → p' i ≤ q' j := by
          intro i j hij
          dsimp [p', q']
          by_cases hi : i ∈ SE <;> by_cases hj : j ∈ SV
          · simp only [hi, hj, ↓reduceIte]
            linarith [hpq i j hij]
          · exfalso
            have hp_pos : 0 < p i := (Finset.mem_filter.mp hi).2
            have hq_pos : 0 < q j := hp_pos.trans_le (hpq i j hij)
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hq_pos⟩)
          · simp only [hi, hj, ↓reduceIte]
            linarith [ht_le_q j hj]
          · simp only [hi, hj, ↓reduceIte, le_rfl]
        let SE' : Finset H.edges := Finset.univ.filter fun i ↦ 0 < p' i
        let SV' : Finset H.verts := Finset.univ.filter fun j ↦ 0 < q' j
        have hSE'_sub : SE' ⊆ SE := by
          intro i hi
          have hpos' : 0 < p' i := (Finset.mem_filter.mp hi).2
          dsimp [p'] at hpos'
          split_ifs at hpos' with h
          · exact h
          · exact False.elim (lt_irrefl 0 hpos')
        have hSV'_sub : SV' ⊆ SV := by
          intro j hj
          have hpos' : 0 < q' j := (Finset.mem_filter.mp hj).2
          dsimp [q'] at hpos'
          split_ifs at hpos' with h
          · exact h
          · exact False.elim (lt_irrefl 0 hpos')
        have hcard' : #SE' + #SV' < #SE + #SV := by
          rcases Finset.mem_union.mp ht_mem with h | h
          · obtain ⟨j₀, hj₀, hqj₀⟩ := Finset.mem_image.mp h
            have hj₀_not : j₀ ∉ SV' := by
              intro hmem
              have hpos' : 0 < q' j₀ := (Finset.mem_filter.mp hmem).2
              dsimp [q'] at hpos'
              rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hj₀), hqj₀, sub_self] at hpos'
              exact lt_irrefl 0 hpos'
            have hSV'_ssub : SV' ⊂ SV := Finset.ssubset_iff_subset_ne.mpr
              ⟨hSV'_sub, fun heq ↦ hj₀_not (heq ▸ hj₀)⟩
            exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card hSE'_sub)
              (Finset.card_lt_card hSV'_ssub)
          · obtain ⟨i₀, hi₀, hpi₀⟩ := Finset.mem_image.mp h
            have hi₀_not : i₀ ∉ SE' := by
              intro hmem
              have hpos' : 0 < p' i₀ := (Finset.mem_filter.mp hmem).2
              dsimp [p'] at hpos'
              rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hi₀), hpi₀, sub_self] at hpos'
              exact lt_irrefl 0 hpos'
            have hSE'_ssub : SE' ⊂ SE := Finset.ssubset_iff_subset_ne.mpr
              ⟨hSE'_sub, fun heq ↦ hi₀_not (heq ▸ hi₀)⟩
            exact Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card hSE'_ssub)
              (Finset.card_le_card hSV'_sub)
        have hcard_le : #SE' + #SV' ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le hcard' hcard)
        have hih := ih p' q' hp' hq' hpq' hcard_le
        have hsum_p : ∑ i : H.edges, H.eWeight i * p i =
            t * (∑ i ∈ SE, H.eWeight i.1) + ∑ i : H.edges, H.eWeight i * p' i := by
          have hpt : ∀ i : H.edges,
              H.eWeight i * p i =
                (if i ∈ SE then H.eWeight i.1 * t else 0) + H.eWeight i * p' i := by
            intro i
            dsimp [p']
            split_ifs with hi
            · ring
            · have hp_zero : p i = 0 := by
                by_contra hne
                exact hi (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ i, lt_of_le_of_ne (hp i) (Ne.symm hne)⟩)
              simp [hp_zero]
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul, mul_comm _ t]
        have hsum_q : ∑ j : H.verts, H.vWeight j * q j =
            t * (∑ j ∈ SV, H.vWeight j.1) + ∑ j : H.verts, H.vWeight j * q' j := by
          have hpt : ∀ j : H.verts,
              H.vWeight j * q j =
                (if j ∈ SV then H.vWeight j.1 * t else 0) + H.vWeight j * q' j := by
            intro j
            dsimp [q']
            split_ifs with hj
            · ring
            · have hq_zero : q j = 0 := by
                by_contra hne
                exact hj (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ j, lt_of_le_of_ne (hq j) (Ne.symm hne)⟩)
              simp [hq_zero]
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul, mul_comm _ t]
        have ht_mul : t * (∑ i ∈ SE, H.eWeight i.1) ≤ t * (α * ∑ j ∈ SV, H.vWeight j.1) :=
          mul_le_mul_of_nonneg_left hwt_le ht_pos.le
        rw [hsum_p, hsum_q]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hSV
        have hq0 : ∀ j : H.verts, q j = 0 := fun j ↦ by
          by_contra hne
          have hmem : j ∈ SV :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne (hq j) (Ne.symm hne)⟩
          rw [hSV] at hmem
          exact Finset.notMem_empty j hmem
        have hp0 : ∀ i : H.edges, p i = 0 := fun i ↦ by
          obtain ⟨v, hv⟩ := hinc i.1 i.2
          have hvH : v ∈ H.verts := H.inc_subset_verts i.2 hv
          have hle := hpq i ⟨v, hvH⟩ hv
          rw [hq0 ⟨v, hvH⟩] at hle
          exact le_antisymm hle (hp i)
        simp [hp0, hq0]
  exact hind _ p q hp hq hpq le_rfl

/-- Specialization of `sum_eWeight_mul_le_of_le_inc` with `α = H.maxSubhypergraphAlpha`. -/
theorem sum_eWeight_mul_le_maxSubhypergraphAlpha {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {p : H.edges → ℝ} {q : H.verts → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hpq : ∀ (i : H.edges) (j : H.verts), (j : V) ∈ H.inc (i : E) → p i ≤ q j) :
    ∑ i : H.edges, H.eWeight i * p i ≤
      H.maxSubhypergraphAlpha * ∑ j : H.verts, H.vWeight j * q j :=
  sum_eWeight_mul_le_of_le_inc hpos hinc
    (fun _ _ hsub hV' ↦ pairAlpha_le_maxSubhypergraphAlpha hsub hV') hp hq hpq

/-- Feasibility predicate for the Hu–Wu–Chan linear program on `(p, q)`: nonnegativity
`0 ≤ p`, `0 ≤ q`, incidence constraints `p i ≤ q j` whenever `(j : V) ∈ H.inc (i : E)`, and
normalization `\sum_j w_j q_j = 1`. -/
def IsLPFeasible (H : WeightedHypergraph V E) (p : H.edges → ℝ) (q : H.verts → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧
  (∀ j, 0 ≤ q j) ∧
  (∀ (i : H.edges) (j : H.verts), (j : V) ∈ H.inc (i : E) → p i ≤ q j) ∧
  ∑ j : H.verts, H.vWeight j * q j = 1

/-- Characterization of `H.IsLPFeasible p q`. -/
@[grind =] lemma isLPFeasible_iff {H : WeightedHypergraph V E}
    {p : H.edges → ℝ} {q : H.verts → ℝ} :
    H.IsLPFeasible p q ↔
      (∀ i, 0 ≤ p i) ∧
      (∀ j, 0 ≤ q j) ∧
      (∀ (i : H.edges) (j : H.verts), (j : V) ∈ H.inc (i : E) → p i ≤ q j) ∧
      ∑ j : H.verts, H.vWeight j * q j = 1 :=
  Iff.rfl

/-- Nonnegativity of `p` from `H.IsLPFeasible p q`. -/
lemma IsLPFeasible.p_nonneg {H : WeightedHypergraph V E} {p : H.edges → ℝ} {q : H.verts → ℝ}
    (hlp : H.IsLPFeasible p q) : ∀ i, 0 ≤ p i :=
  hlp.1

/-- Nonnegativity of `q` from `H.IsLPFeasible p q`. -/
lemma IsLPFeasible.q_nonneg {H : WeightedHypergraph V E} {p : H.edges → ℝ} {q : H.verts → ℝ}
    (hlp : H.IsLPFeasible p q) : ∀ j, 0 ≤ q j :=
  hlp.2.1

/-- Incidence constraint `p i ≤ q j` from `H.IsLPFeasible p q`. -/
lemma IsLPFeasible.le_of_mem_inc {H : WeightedHypergraph V E} {p : H.edges → ℝ}
    {q : H.verts → ℝ} (hlp : H.IsLPFeasible p q) {i : H.edges} {j : H.verts}
    (hij : (j : V) ∈ H.inc (i : E)) : p i ≤ q j :=
  hlp.2.2.1 i j hij

/-- Normalization `\sum_j w_j q_j = 1` from `H.IsLPFeasible p q`. -/
lemma IsLPFeasible.sum_vWeight_mul_eq_one {H : WeightedHypergraph V E} {p : H.edges → ℝ}
    {q : H.verts → ℝ} (hlp : H.IsLPFeasible p q) :
    ∑ j : H.verts, H.vWeight j * q j = 1 :=
  hlp.2.2.2

/-- Upper bound `\sum_i u_i p_i ≤ H.maxSubhypergraphAlpha` for every feasible pair `(p, q)` of
the Hu–Wu–Chan linear program. -/
theorem sum_eWeight_mul_le_maxSubhypergraphAlpha_of_isLPFeasible
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {p : H.edges → ℝ} {q : H.verts → ℝ}
    (hlp : H.IsLPFeasible p q) :
    ∑ i : H.edges, H.eWeight i * p i ≤ H.maxSubhypergraphAlpha := by
  have hle := sum_eWeight_mul_le_maxSubhypergraphAlpha hpos hinc hlp.p_nonneg hlp.q_nonneg
    fun i j hij ↦ hlp.le_of_mem_inc hij
  rw [hlp.sum_vWeight_mul_eq_one, mul_one] at hle
  exact hle

/-- Attainment of `H.maxSubhypergraphAlpha` by a feasible pair `(p, q)` of the Hu–Wu–Chan
linear program when `H.verts` is nonempty. -/
theorem exists_isLPFeasible_sum_eq_maxSubhypergraphAlpha
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hV : H.verts.Nonempty) :
    ∃ (p : H.edges → ℝ) (q : H.verts → ℝ),
      H.IsLPFeasible p q ∧ ∑ i : H.edges, H.eWeight i * p i = H.maxSubhypergraphAlpha := by
  classical
  obtain ⟨V', E', hsub, hV', halpha⟩ :=
    exists_subhypergraphPair_alpha_eq_maxSubhypergraphAlpha hV
  have hwt_pos : 0 < H.wtV V' := wtV_pos hpos hsub.1 hV'
  let p : H.edges → ℝ := fun i ↦ if (i : E) ∈ E' then 1 / H.wtV V' else 0
  let q : H.verts → ℝ := fun j ↦ if (j : V) ∈ V' then 1 / H.wtV V' else 0
  have hq_sum : ∑ j : H.verts, H.vWeight j * q j = 1 := by
    have hrewrite : ∑ j : H.verts, H.vWeight j * q j =
        ∑ j ∈ Finset.univ.filter (fun j : H.verts ↦ (j : V) ∈ V'),
          H.vWeight j.1 * (1 / H.wtV V') := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [q]
      split_ifs <;> simp
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : H.verts ↦ (j : V) ∈ V'),
          H.vWeight j.1 * (1 / H.wtV V') =
        ∑ v ∈ V', H.vWeight v * (1 / H.wtV V') := by
      refine Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, hsub.1 hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hrewrite, hbij, ← Finset.sum_mul, ← wtV_def, mul_one_div_cancel hwt_pos.ne']
  have hp_sum : ∑ i : H.edges, H.eWeight i * p i = H.maxSubhypergraphAlpha := by
    have hrewrite : ∑ i : H.edges, H.eWeight i * p i =
        ∑ i ∈ Finset.univ.filter (fun i : H.edges ↦ (i : E) ∈ E'),
          H.eWeight i.1 * (1 / H.wtV V') := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [p]
      split_ifs <;> simp
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : H.edges ↦ (i : E) ∈ E'),
          H.eWeight i.1 * (1 / H.wtV V') =
        ∑ e ∈ E', H.eWeight e * (1 / H.wtV V') := by
      refine Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, hsub.2.1 he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hrewrite, hbij, ← Finset.sum_mul, ← wtE_def, mul_one_div, ← pairAlpha_def, halpha]
  refine ⟨p, q, ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_, hq_sum⟩, hp_sum⟩
  · dsimp [p]
    split_ifs
    · exact div_nonneg zero_le_one hwt_pos.le
    · exact le_rfl
  · dsimp [q]
    split_ifs
    · exact div_nonneg zero_le_one hwt_pos.le
    · exact le_rfl
  · dsimp [p, q]
    split_ifs with hi hj
    · exact le_rfl
    · exact False.elim (hj (hsub.2.2 i.1 hi hij))
    · exact div_nonneg zero_le_one hwt_pos.le
    · exact le_rfl

/-- **Hu–Wu–Chan LP Lemma.** When `H` has positive weights, nonempty hyperedge supports, and
nonempty vertex set, `H.maxSubhypergraphAlpha` is the greatest objective value
`\sum_i u_i p_i` over all feasible pairs `(p, q)` of the Hu–Wu–Chan linear program. -/
theorem isGreatest_lpObjective_maxSubhypergraphAlpha {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hV : H.verts.Nonempty) :
    IsGreatest
      {v : ℝ | ∃ (p : H.edges → ℝ) (q : H.verts → ℝ),
        H.IsLPFeasible p q ∧ v = ∑ i : H.edges, H.eWeight i * p i}
      H.maxSubhypergraphAlpha := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, q, hlp, hsum⟩ := exists_isLPFeasible_sum_eq_maxSubhypergraphAlpha hpos hV
    exact ⟨p, q, hlp, hsum.symm⟩
  · rintro _ ⟨p, q, hlp, rfl⟩
    exact sum_eWeight_mul_le_maxSubhypergraphAlpha_of_isLPFeasible hpos hinc hlp

/-- Supremum form of the Hu–Wu–Chan LP Lemma. -/
theorem sSup_lpObjective_eq_maxSubhypergraphAlpha {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hV : H.verts.Nonempty) :
    sSup {v : ℝ | ∃ (p : H.edges → ℝ) (q : H.verts → ℝ),
        H.IsLPFeasible p q ∧ v = ∑ i : H.edges, H.eWeight i * p i} =
      H.maxSubhypergraphAlpha :=
  (isGreatest_lpObjective_maxSubhypergraphAlpha hpos hinc hV).csSup_eq

end LinearProgramming

/-! ### Proposition `\label{existence}` via Farkas duality -/

section Existence

variable {V E : Type*}

private noncomputable def flagsSet (H : WeightedHypergraph V E) :
    Finset (H.edges × H.verts) :=
  @Finset.filter (H.edges × H.verts) (fun p ↦ (p.2 : V) ∈ H.inc (p.1 : E))
    (Classical.decPred _) Finset.univ

private lemma mem_flagsSet_iff {H : WeightedHypergraph V E} {p : H.edges × H.verts} :
    p ∈ flagsSet H ↔ (p.2 : V) ∈ H.inc (p.1 : E) := by
  classical
  rw [flagsSet, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ p, h⟩⟩

private noncomputable def supportMatrixOfFlags (H : WeightedHypergraph V E)
    (x : flagsSet H → ℝ) : Matrix H.edges H.verts ℝ :=
  Matrix.of fun i j ↦
    @dite ℝ ((i, j) ∈ flagsSet H) (Classical.dec _) (fun h ↦ x ⟨(i, j), h⟩) (fun _ ↦ 0)

private lemma supportMatrixOfFlags_nonneg {H : WeightedHypergraph V E} {x : flagsSet H → ℝ}
    (hx : 0 ≤ x) (i : H.edges) (j : H.verts) :
    0 ≤ supportMatrixOfFlags H x i j := by
  classical
  dsimp [supportMatrixOfFlags]
  rw [Subsingleton.elim (Classical.dec ((i, j) ∈ flagsSet H)) inferInstance]
  split_ifs with h
  · exact hx ⟨(i, j), h⟩
  · exact le_rfl

private lemma supportMatrixOfFlags_eq_zero_of_notMem {H : WeightedHypergraph V E}
    (x : flagsSet H → ℝ) (i : H.edges) (j : H.verts) (hj : (j : V) ∉ H.inc (i : E)) :
    supportMatrixOfFlags H x i j = 0 := by
  classical
  dsimp [supportMatrixOfFlags]
  rw [Subsingleton.elim (Classical.dec ((i, j) ∈ flagsSet H)) inferInstance, dite_eq_right_iff]
  intro h
  exact False.elim (hj (mem_flagsSet_iff.mp h))

private lemma sum_vWeight_mul_supportMatrixOfFlags {H : WeightedHypergraph V E}
    (x : flagsSet H → ℝ) (i : H.edges) :
    ∑ j : H.verts, H.vWeight j * supportMatrixOfFlags H x i j =
      ∑ c : flagsSet H,
        @ite ℝ (i = c.1.1) (Classical.dec _) (H.vWeight c.1.2) 0 * x c := by
  classical
  have h1 :
      ∑ j : H.verts, H.vWeight j * supportMatrixOfFlags H x i j =
        ∑ j ∈ Finset.univ.filter (fun j : H.verts ↦ (i, j) ∈ flagsSet H),
          H.vWeight j.1 * supportMatrixOfFlags H x i j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · rw [supportMatrixOfFlags_eq_zero_of_notMem x i j (fun hinc ↦ hj (mem_flagsSet_iff.mpr hinc)),
        mul_zero]
  have h2 :
      ∑ c : flagsSet H, @ite ℝ (i = c.1.1) (Classical.dec _) (H.vWeight c.1.2) 0 * x c =
        ∑ c ∈ Finset.univ.filter (fun c : flagsSet H ↦ i = c.1.1),
          H.vWeight c.1.2 * x c := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Subsingleton.elim (Classical.dec (i = c.1.1)) inferInstance]
    split_ifs <;> simp
  rw [h1, h2]
  refine (Finset.sum_bij (fun c _ ↦ c.1.2) ?_ ?_ ?_ ?_).symm
  · intro c hc
    have hci : i = c.1.1 := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc2 : (c.1.1, c.1.2) ∈ flagsSet H := c.2
    rw [← hci] at hc2
    exact hc2
  · intro c₁ hc₁ c₂ hc₂ hEq
    have hi₁ : i = c₁.1.1 := (Finset.mem_filter.mp hc₁).2
    have hi₂ : i = c₂.1.1 := (Finset.mem_filter.mp hc₂).2
    exact Subtype.ext (Prod.ext (hi₁.symm.trans hi₂) hEq)
  · intro j hj
    have hjf : (i, j) ∈ flagsSet H := (Finset.mem_filter.mp hj).2
    exact ⟨⟨(i, j), hjf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro c hc
    have hci : i = c.1.1 := (Finset.mem_filter.mp hc).2
    dsimp [supportMatrixOfFlags]
    rw [Subsingleton.elim (Classical.dec ((i, c.1.2) ∈ flagsSet H)) inferInstance]
    split_ifs with h
    · congr 2
      exact Subtype.ext (Prod.ext hci.symm rfl)
    · have hc2 : (c.1.1, c.1.2) ∈ flagsSet H := c.2
      rw [← hci] at hc2
      exact False.elim (h hc2)

private lemma colSum_supportMatrixOfFlags {H : WeightedHypergraph V E} (x : flagsSet H → ℝ)
    (j : H.verts) :
    colSum (supportMatrixOfFlags H x) j =
      ∑ c : flagsSet H, @ite ℝ (j = c.1.2) (Classical.dec _) 1 0 * x c := by
  classical
  rw [colSum_def]
  have h1 :
      ∑ i : H.edges, supportMatrixOfFlags H x i j =
        ∑ i ∈ Finset.univ.filter (fun i : H.edges ↦ (i, j) ∈ flagsSet H),
          supportMatrixOfFlags H x i j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hij
    · rfl
    · exact supportMatrixOfFlags_eq_zero_of_notMem x i j
        (fun hinc ↦ hij (mem_flagsSet_iff.mpr hinc))
  have h2 :
      ∑ c : flagsSet H, @ite ℝ (j = c.1.2) (Classical.dec _) 1 0 * x c =
        ∑ c ∈ Finset.univ.filter (fun c : flagsSet H ↦ j = c.1.2), x c := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Subsingleton.elim (Classical.dec (j = c.1.2)) inferInstance]
    split_ifs <;> simp
  rw [h1, h2]
  refine (Finset.sum_bij (fun c _ ↦ c.1.1) ?_ ?_ ?_ ?_).symm
  · intro c hc
    have hcj : j = c.1.2 := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hc2 : (c.1.1, c.1.2) ∈ flagsSet H := c.2
    rw [← hcj] at hc2
    exact hc2
  · intro c₁ hc₁ c₂ hc₂ hEq
    have hj₁ : j = c₁.1.2 := (Finset.mem_filter.mp hc₁).2
    have hj₂ : j = c₂.1.2 := (Finset.mem_filter.mp hc₂).2
    exact Subtype.ext (Prod.ext hEq (hj₁.symm.trans hj₂))
  · intro i hi
    have hij : (i, j) ∈ flagsSet H := (Finset.mem_filter.mp hi).2
    exact ⟨⟨(i, j), hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro c hc
    have hcj : j = c.1.2 := (Finset.mem_filter.mp hc).2
    dsimp [supportMatrixOfFlags]
    rw [Subsingleton.elim (Classical.dec ((c.1.1, j) ∈ flagsSet H)) inferInstance]
    split_ifs with h
    · exact congrArg x (Subtype.ext (Prod.ext rfl hcj.symm))
    · have hc2 : (c.1.1, c.1.2) ∈ flagsSet H := c.2
      rw [← hcj] at hc2
      exact False.elim (h hc2)

/-- **Equal-column-sum support matrix existence.** Under positive weights and the standing
assumptions, if no nonempty-vertex subhypergraph of `H` has density exceeding `H.alpha`, then
`H` admits a support matrix `A` whose column sums all equal `H.alpha`. -/
theorem exists_isSupportMatrix_colSum_eq {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hs : H.IsStanding)
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ H.alpha) :
    ∃ A : Matrix H.edges H.verts ℝ,
      H.IsSupportMatrix A ∧ ∀ j : H.verts, colSum A j = H.alpha := by
  classical
  by_cases hV : H.verts.Nonempty
  · have hE : H.edges.Nonempty := hs.edges_nonempty_of_verts_nonempty hV
    have hα_pos : 0 < H.alpha := alpha_pos hpos hV hE
    let M : Matrix (H.edges ⊕ H.verts) (flagsSet H) ℝ := Matrix.of fun r c ↦
      match r with
      | Sum.inl i => @ite ℝ (i = c.1.1) (Classical.dec _) (H.vWeight c.1.2) 0
      | Sum.inr j => @ite ℝ (j = c.1.2) (Classical.dec _) 1 0
    let rhs : H.edges ⊕ H.verts → ℝ := Sum.elim (fun i : H.edges ↦ H.eWeight i) (fun _ ↦ H.alpha)
    have hfeas : ∃ x : flagsSet H → ℝ, 0 ≤ x ∧ M *ᵥ x = rhs := by
      rw [M.exists_nonneg_mulVec_eq_iff rhs]
      intro y hy
      let f : H.edges → ℝ := fun i ↦ y (Sum.inl i)
      let g : H.verts → ℝ := fun j ↦ y (Sum.inr j)
      have hflag : ∀ (i : H.edges) (j : H.verts),
          (j : V) ∈ H.inc (i : E) → 0 ≤ H.vWeight j * f i + g j := by
        intro i j hij
        have hrow := hy ⟨(i, j), mem_flagsSet_iff.mpr hij⟩
        have hcomp : (Mᵀ *ᵥ y) ⟨(i, j), mem_flagsSet_iff.mpr hij⟩ =
            H.vWeight j * f i + g j := by
          dsimp [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [Fintype.sum_sum_type]
          have hs1 :
              ∑ i' : H.edges,
                  @ite ℝ (i' = i) (Classical.dec _) (H.vWeight j.1) 0 * y (Sum.inl i') =
                H.vWeight j * f i := by
            have hcongr :
                ∑ i' : H.edges,
                    @ite ℝ (i' = i) (Classical.dec _) (H.vWeight j.1) 0 * y (Sum.inl i') =
                  ∑ i' : H.edges, if i' = i then H.vWeight j.1 * y (Sum.inl i') else 0 := by
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              rw [Subsingleton.elim (Classical.dec (i' = i)) inferInstance]
              split_ifs <;> simp
            rw [hcongr, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ i))]
          have hs2 :
              ∑ j' : H.verts, @ite ℝ (j' = j) (Classical.dec _) 1 0 * y (Sum.inr j') = g j := by
            have hcongr :
                ∑ j' : H.verts, @ite ℝ (j' = j) (Classical.dec _) 1 0 * y (Sum.inr j') =
                  ∑ j' : H.verts, if j' = j then y (Sum.inr j') else 0 := by
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              rw [Subsingleton.elim (Classical.dec (j' = j)) inferInstance]
              split_ifs <;> simp
            rw [hcongr, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ j))]
          rw [hs1, hs2]
        rwa [hcomp] at hrow
      let p1 : H.edges → ℝ := fun i ↦ if f i < 0 then -f i else 0
      let q1 : H.verts → ℝ := fun j ↦ if 0 ≤ g j then g j / H.vWeight j else 0
      have hp1 : ∀ i, 0 ≤ p1 i := fun i ↦ by
        dsimp [p1]
        split_ifs <;> linarith
      have hq1 : ∀ j, 0 ≤ q1 j := fun j ↦ by
        dsimp [q1]
        split_ifs with hg
        · exact div_nonneg hg (hpos.vWeight_nonneg j.2)
        · exact le_rfl
      have hpq1 : ∀ (i : H.edges) (j : H.verts), (j : V) ∈ H.inc (i : E) → p1 i ≤ q1 j := by
        intro i j hij
        have hfg := hflag i j hij
        have hwj : 0 < H.vWeight j := hpos.vWeight_pos j.2
        dsimp [p1, q1]
        by_cases hf : f i < 0 <;> by_cases hg : 0 ≤ g j
        · simp only [hf, hg, ↓reduceIte, le_div_iff₀ hwj]
          linarith
        · have hneg : H.vWeight j * f i < 0 := mul_neg_of_pos_of_neg hwj hf
          exact False.elim (hg (by linarith))
        · simp only [hf, hg, ↓reduceIte]
          exact div_nonneg hg hwj.le
        · simp only [hf, hg, ↓reduceIte, le_rfl]
      have hbound1 : ∑ i : H.edges, H.eWeight i * p1 i ≤
          H.alpha * ∑ j : H.verts, H.vWeight j * q1 j :=
        sum_eWeight_mul_le_of_le_inc hpos (fun _ he ↦ hs.inc_nonempty he) hmax hp1 hq1 hpq1
      let p2 : H.dual.edges → ℝ := fun j ↦ if g j < 0 then -g j / H.vWeight j else 0
      let q2 : H.dual.verts → ℝ := fun i ↦ if 0 ≤ f i then f i else 0
      have hp2 : ∀ j : H.dual.edges, 0 ≤ p2 j := fun j ↦ by
        dsimp [p2]
        split_ifs with hg
        · exact div_nonneg (by linarith) (hpos.vWeight_nonneg j.2)
        · exact le_rfl
      have hq2 : ∀ i : H.dual.verts, 0 ≤ q2 i := fun i ↦ by
        dsimp [q2]
        split_ifs <;> linarith
      have hpq2 : ∀ (j : H.dual.edges) (i : H.dual.verts),
          (i : E) ∈ H.dual.inc (j : V) → p2 j ≤ q2 i := by
        intro j i hij
        rw [dual_inc, mem_incEdges_iff] at hij
        have hfg := hflag i j hij.2
        have hwj : 0 < H.vWeight j := hpos.vWeight_pos j.2
        dsimp [p2, q2]
        by_cases hg : g j < 0 <;> by_cases hf : 0 ≤ f i
        · simp only [hg, hf, ↓reduceIte, div_le_iff₀ hwj]
          linarith
        · have hpos_prod : 0 < H.vWeight j * f i := by linarith
          have hfi : 0 < f i := (pos_iff_pos_of_mul_pos hpos_prod).mp hwj
          exact False.elim (hf hfi.le)
        · simp only [hg, hf, ↓reduceIte]
        · simp only [hg, hf, ↓reduceIte, le_rfl]
      have hdual_pos : H.dual.HasPosWeights := (hasPosWeights_dual_iff H).mpr hpos
      have hdual_inc : ∀ v ∈ H.dual.edges, (H.dual.inc v).Nonempty := fun v hv ↦ by
        rw [dual_edges] at hv
        rw [dual_inc]
        exact hs.incEdges_nonempty hv
      have hdual_max : ∀ E' V',
          H.dual.IsSubhypergraphPair E' V' → E'.Nonempty → H.dual.pairAlpha E' V' ≤ (H.alpha)⁻¹ :=
        fun E' V' hsub hE' ↦
          dual_pairAlpha_le_inv_of_forall_le hpos (fun _ he ↦ hs.inc_nonempty he) hmax hsub hE'
      have hbound2 : ∑ j : H.dual.edges, H.dual.eWeight j * p2 j ≤
          (H.alpha)⁻¹ * ∑ i : H.dual.verts, H.dual.vWeight i * q2 i :=
        sum_eWeight_mul_le_of_le_inc hdual_pos hdual_inc hdual_max hp2 hq2 hpq2
      have hbound2' : H.alpha * ∑ j : H.verts, (if g j < 0 then -g j else 0) ≤
          ∑ i : H.edges, H.eWeight i * q2 i := by
        have hrewrite_lhs : ∑ j : H.dual.edges, H.dual.eWeight j * p2 j =
            ∑ j : H.verts, (if g j < 0 then -g j else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dual_eWeight]
          dsimp [p2]
          split_ifs
          · exact mul_div_cancel₀ (-g j) (hpos.vWeight_ne_zero j.2)
          · exact mul_zero _
        have hrewrite_rhs : ∑ i : H.dual.verts, H.dual.vWeight i * q2 i =
            ∑ i : H.edges, H.eWeight i * q2 i := rfl
        rw [hrewrite_lhs, hrewrite_rhs] at hbound2
        have hmul := mul_le_mul_of_nonneg_left hbound2 hα_pos.le
        rwa [mul_inv_cancel_left₀ hα_pos.ne'] at hmul
      have hq1_simp : ∑ j : H.verts, H.vWeight j * q1 j =
          ∑ j : H.verts, (if 0 ≤ g j then g j else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [q1]
        split_ifs
        · exact mul_div_cancel₀ (g j) (hpos.vWeight_ne_zero j.2)
        · exact mul_zero _
      rw [hq1_simp] at hbound1
      have hf_split : ∑ i : H.edges, H.eWeight i * f i =
          (∑ i : H.edges, H.eWeight i * q2 i) - ∑ i : H.edges, H.eWeight i * p1 i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [q2, p1]
        by_cases hfi : 0 ≤ f i
        · have hnot : ¬ f i < 0 := not_lt.mpr hfi
          simp [hfi, hnot]
        · have hlt : f i < 0 := lt_of_not_ge hfi
          simp [hfi, hlt]
      have hg_split : ∑ j : H.verts, g j =
          (∑ j : H.verts, if 0 ≤ g j then g j else 0) -
            ∑ j : H.verts, if g j < 0 then -g j else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hgj : 0 ≤ g j
        · have hnot : ¬ g j < 0 := not_lt.mpr hgj
          simp [hgj, hnot]
        · have hlt : g j < 0 := lt_of_not_ge hgj
          simp [hgj, hlt]
      have hdot : rhs ⬝ᵥ y = (∑ i : H.edges, H.eWeight i * f i) + H.alpha * ∑ j : H.verts, g j := by
        simp [rhs, dotProduct, Fintype.sum_sum_type, Finset.mul_sum, f, g]
      rw [hdot, hf_split, hg_split]
      linarith
    obtain ⟨x, hx, hMx⟩ := hfeas
    refine ⟨supportMatrixOfFlags H x, ⟨supportMatrixOfFlags_nonneg hx,
      supportMatrixOfFlags_eq_zero_of_notMem x, fun i ↦ ?_⟩, fun j ↦ ?_⟩
    · rw [sum_vWeight_mul_supportMatrixOfFlags]
      have hi := congrFun hMx (Sum.inl i)
      simpa [M, Matrix.mulVec, dotProduct, rhs] using hi
    · rw [colSum_supportMatrixOfFlags]
      have hj := congrFun hMx (Sum.inr j)
      simpa [M, Matrix.mulVec, dotProduct, rhs] using hj
  · refine ⟨uniformSupportMatrix H,
      isSupportMatrix_uniformSupportMatrix hpos (fun _ he ↦ hs.inc_nonempty he), fun j ↦ ?_⟩
    exact False.elim (hV ⟨j.1, j.2⟩)

/-- **Bounded-column-sum support matrix existence (hyperedge-support form).** If `H` has
positive weights, every hyperedge `e ∈ H.edges` has nonempty support, and no nonempty-vertex
subhypergraph of `H` has density exceeding `α`, then `H` admits a support matrix `A` whose
column sums are all at most `α`. -/
theorem exists_isSupportMatrix_colSum_le_of_inc {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {α : ℝ}
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ α) :
    ∃ A : Matrix H.edges H.verts ℝ,
      H.IsSupportMatrix A ∧ ∀ j : H.verts, colSum A j ≤ α := by
  classical
  let A_ineq : Matrix H.verts (flagsSet H) ℝ :=
    Matrix.of fun j c ↦ @ite ℝ (j = c.1.2) (Classical.dec _) 1 0
  let b_ineq : H.verts → ℝ := fun _ ↦ α
  let E_eq : Matrix H.edges (flagsSet H) ℝ :=
    Matrix.of fun i c ↦ @ite ℝ (i = c.1.1) (Classical.dec _) (H.vWeight c.1.2) 0
  let d_eq : H.edges → ℝ := fun i ↦ H.eWeight i
  have hfeas : ∃ x : flagsSet H → ℝ, 0 ≤ x ∧ A_ineq *ᵥ x ≤ b_ineq ∧ E_eq *ᵥ x = d_eq := by
    rw [A_ineq.exists_nonneg_mulVec_le_and_eq_iff b_ineq E_eq d_eq]
    intro g f hg0 hdual
    have hflag : ∀ (i : H.edges) (j : H.verts),
        (j : V) ∈ H.inc (i : E) → 0 ≤ H.vWeight j * f i + g j := by
      intro i j hij
      have hrow := hdual ⟨(i, j), mem_flagsSet_iff.mpr hij⟩
      have hcomp :
          (A_ineqᵀ *ᵥ g + E_eqᵀ *ᵥ f) ⟨(i, j), mem_flagsSet_iff.mpr hij⟩ =
            g j + H.vWeight j * f i := by
        dsimp [A_ineq, E_eq, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        have hs1 :
            ∑ j' : H.verts, @ite ℝ (j' = j) (Classical.dec _) 1 0 * g j' = g j := by
          have hcongr :
              ∑ j' : H.verts, @ite ℝ (j' = j) (Classical.dec _) 1 0 * g j' =
                ∑ j' : H.verts, if j' = j then g j' else 0 := by
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [Subsingleton.elim (Classical.dec (j' = j)) inferInstance]
            split_ifs <;> simp
          rw [hcongr, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ j))]
        have hs2 :
            ∑ i' : H.edges, @ite ℝ (i' = i) (Classical.dec _) (H.vWeight j.1) 0 * f i' =
              H.vWeight j * f i := by
          have hcongr :
              ∑ i' : H.edges, @ite ℝ (i' = i) (Classical.dec _) (H.vWeight j.1) 0 * f i' =
                ∑ i' : H.edges, if i' = i then H.vWeight j.1 * f i' else 0 := by
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [Subsingleton.elim (Classical.dec (i' = i)) inferInstance]
            split_ifs <;> simp
          rw [hcongr, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ i))]
        simp_rw [← Finset.univ_eq_attach]
        rw [hs1, hs2]
      rw [hcomp] at hrow
      change 0 ≤ g j + H.vWeight j * f i at hrow
      linarith
    let p1 : H.edges → ℝ := fun i ↦ if f i < 0 then -f i else 0
    let q1 : H.verts → ℝ := fun j ↦ g j / H.vWeight j
    have hp1 : ∀ i, 0 ≤ p1 i := fun i ↦ by
      dsimp [p1]
      split_ifs <;> linarith
    have hq1 : ∀ j, 0 ≤ q1 j := fun j ↦ div_nonneg (hg0 j) (hpos.vWeight_nonneg j.2)
    have hpq1 : ∀ (i : H.edges) (j : H.verts), (j : V) ∈ H.inc (i : E) → p1 i ≤ q1 j := by
      intro i j hij
      have hfg := hflag i j hij
      have hwj : 0 < H.vWeight j := hpos.vWeight_pos j.2
      dsimp [p1, q1]
      split_ifs with hf
      · rw [le_div_iff₀ hwj]
        linarith
      · exact div_nonneg (hg0 j) hwj.le
    have hbound : ∑ i : H.edges, H.eWeight i * p1 i ≤ α * ∑ j : H.verts, H.vWeight j * q1 j :=
      sum_eWeight_mul_le_of_le_inc hpos hinc hmax hp1 hq1 hpq1
    have hq1_simp : ∑ j : H.verts, H.vWeight j * q1 j = ∑ j : H.verts, g j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [q1]
      exact mul_div_cancel₀ (g j) (hpos.vWeight_ne_zero j.2)
    rw [hq1_simp] at hbound
    have hf_ge : -∑ i : H.edges, H.eWeight i * p1 i ≤ ∑ i : H.edges, H.eWeight i * f i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hue : 0 ≤ H.eWeight i := hpos.eWeight_nonneg i.2
      dsimp [p1]
      split_ifs with hf
      · linarith
      · have hfi : 0 ≤ f i := not_lt.mp hf
        rw [mul_zero, neg_zero]
        exact mul_nonneg hue hfi
    have hdot : b_ineq ⬝ᵥ g + d_eq ⬝ᵥ f =
        α * ∑ j : H.verts, g j + ∑ i : H.edges, H.eWeight i * f i := by
      simp [b_ineq, d_eq, dotProduct, Finset.mul_sum]
    rw [hdot]
    linarith
  obtain ⟨x, hx, hAx, hEx⟩ := hfeas
  refine ⟨supportMatrixOfFlags H x, ⟨supportMatrixOfFlags_nonneg hx,
    supportMatrixOfFlags_eq_zero_of_notMem x, fun i ↦ ?_⟩, fun j ↦ ?_⟩
  · rw [sum_vWeight_mul_supportMatrixOfFlags]
    have hi := congrFun hEx i
    simpa [E_eq, d_eq, Matrix.mulVec, dotProduct] using hi
  · rw [colSum_supportMatrixOfFlags]
    have hj := hAx j
    simpa [A_ineq, b_ineq, Matrix.mulVec, dotProduct] using hj

/-- **Bounded-column-sum support matrix existence.** Under positive weights and the standing
assumptions, if no nonempty-vertex subhypergraph of `H` has density exceeding `α`, then `H`
admits a support matrix `A` whose column sums are all at most `α`. -/
theorem exists_isSupportMatrix_colSum_le {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hs : H.IsStanding) {α : ℝ}
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ α) :
    ∃ A : Matrix H.edges H.verts ℝ,
      H.IsSupportMatrix A ∧ ∀ j : H.verts, colSum A j ≤ α :=
  exists_isSupportMatrix_colSum_le_of_inc hpos (fun _ he ↦ hs.inc_nonempty he) hmax

end Existence

/-! ### Main Minimax Theorem `\label{main}` -/

section MainTheorem

variable {V E : Type*}

/-- **Minimax density-support attainment (hyperedge-support form).** When `H` has positive
weights and every active hyperedge has nonempty support, there exists a support matrix `A` of `H`
attaining `sMax A = H.maxSubhypergraphAlpha`. -/
theorem exists_isSupportMatrix_sMax_eq_maxSubhypergraphAlpha_of_inc
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    ∃ A : Matrix H.edges H.verts ℝ,
      H.IsSupportMatrix A ∧ sMax A = H.maxSubhypergraphAlpha := by
  obtain ⟨A, hA, hcol⟩ := exists_isSupportMatrix_colSum_le_of_inc hpos hinc
    (fun _ _ hsub hV' ↦ pairAlpha_le_maxSubhypergraphAlpha hsub hV')
  refine ⟨A, hA, le_antisymm ?_ (maxSubhypergraphAlpha_le_sMax hpos hA)⟩
  by_cases hV : H.verts.Nonempty
  · have hne : Nonempty H.verts := ⟨⟨hV.choose, hV.choose_spec⟩⟩
    exact (sMax_le_iff A).mpr hcol
  · have hempty : IsEmpty H.verts := ⟨fun j ↦ hV ⟨j.1, j.2⟩⟩
    rw [sMax_of_isEmpty A, maxSubhypergraphAlpha_of_not_nonempty hV]

/-- **Minimax density-support attainment.** Under positive weights and the standing assumptions,
there exists a support matrix `A` of `H` attaining `sMax A = H.maxSubhypergraphAlpha`. -/
theorem exists_isSupportMatrix_sMax_eq_maxSubhypergraphAlpha
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    ∃ A : Matrix H.edges H.verts ℝ,
      H.IsSupportMatrix A ∧ sMax A = H.maxSubhypergraphAlpha :=
  exists_isSupportMatrix_sMax_eq_maxSubhypergraphAlpha_of_inc hpos (fun _ he ↦ hs.inc_nonempty he)

/-- **Minimax density-support theorem (`IsLeast` form, hyperedge-support version).** When `H`
has positive weights and nonempty hyperedge supports, `H.maxSubhypergraphAlpha` is the least
value of `sMax A` over all support matrices `A` of `H`. -/
theorem isLeast_sMax_maxSubhypergraphAlpha_of_inc {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    IsLeast
      {s : ℝ | ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧ sMax A = s}
      H.maxSubhypergraphAlpha := by
  refine ⟨exists_isSupportMatrix_sMax_eq_maxSubhypergraphAlpha_of_inc hpos hinc, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact maxSubhypergraphAlpha_le_sMax hpos hA

/-- **Minimax density-support theorem (`IsLeast` form).** Under positive weights and the standing
assumptions, `H.maxSubhypergraphAlpha` is the least value of `sMax A` over all support matrices
`A` of `H`. -/
theorem isLeast_sMax_maxSubhypergraphAlpha {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    IsLeast
      {s : ℝ | ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧ sMax A = s}
      H.maxSubhypergraphAlpha :=
  isLeast_sMax_maxSubhypergraphAlpha_of_inc hpos (fun _ he ↦ hs.inc_nonempty he)

/-- **Minimax density-support theorem (`sInf` form).** Under positive weights and the standing
assumptions, `\inf_{A \in \mathcal{S}(H)} s_{\max}(A) = \max_{H' \subset H} \alpha(H')`. -/
theorem sInf_sMax_eq_maxSubhypergraphAlpha {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    sInf {s : ℝ | ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧ sMax A = s} =
      H.maxSubhypergraphAlpha :=
  (isLeast_sMax_maxSubhypergraphAlpha hpos hs).csInf_eq

/-- Direct equality between the Hu–Wu–Chan LP supremum and the minimax `sMax` infimum over
support matrices when `H.verts` is nonempty. -/
theorem sInf_sMax_eq_sSup_lpObjective {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hs : H.IsStanding) (hV : H.verts.Nonempty) :
    sInf {s : ℝ | ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧ sMax A = s} =
      sSup {v : ℝ | ∃ (p : H.edges → ℝ) (q : H.verts → ℝ),
        H.IsLPFeasible p q ∧ v = ∑ i : H.edges, H.eWeight i * p i} := by
  rw [sInf_sMax_eq_maxSubhypergraphAlpha hpos hs,
    sSup_lpObjective_eq_maxSubhypergraphAlpha hpos (fun _ he ↦ hs.inc_nonempty he) hV]

end MainTheorem

/-! ### Block Decomposition Remark `\label{block}` -/

section BlockDecomposition

variable {V E : Type*}

/-- Upper-right zero block: for any subhypergraph pair `(V', E')` of `H` and any support matrix
`A` of `H`, every entry `A i j` with `(i : E) ∈ E'` and `(j : V) ∉ V'` vanishes. -/
theorem IsSupportMatrix.eq_zero_of_mem_of_notMem {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    {i : H.edges} {j : H.verts} (hi : (i : E) ∈ E') (hj : (j : V) ∉ V') :
    A i j = 0 :=
  hA.eq_zero_of_notMem i j fun hjinc ↦ hj (hsub.2.2 i.1 hi hjinc)

/-- Lower-left zero block: if `(V', E')` is a subhypergraph pair of `H` with density `α` and `A`
is a support matrix of `H` whose column sums on `V'` all equal `α`, then every entry `A i j`
with `(i : E) ∉ E'` and `(j : V) ∈ V'` vanishes. -/
theorem IsSupportMatrix.eq_zero_of_notMem_of_mem {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E') {α : ℝ}
    (halpha : H.pairAlpha V' E' = α) (hcol : ∀ j : H.verts, (j : V) ∈ V' → colSum A j = α)
    {i : H.edges} {j : H.verts} (hi : (i : E) ∉ E') (hj : (j : V) ∈ V') :
    A i j = 0 := by
  classical
  have hV' : V'.Nonempty := ⟨j.1, hj⟩
  have hwt_pos : 0 < H.wtV V' := wtV_pos hpos hsub.1 hV'
  have hwtE_eq : H.wtE E' = α * H.wtV V' := by
    rw [← halpha, pairAlpha_def, div_mul_cancel₀ _ hwt_pos.ne']
  have hid := sum_vWeight_mul_colSum_attach_eq hA hsub
  have hlhs : ∑ v ∈ V'.attach, H.vWeight v.1 * colSum A ⟨v.1, hsub.1 v.2⟩ = H.wtE E' := by
    calc
      ∑ v ∈ V'.attach, H.vWeight v.1 * colSum A ⟨v.1, hsub.1 v.2⟩
        = ∑ v ∈ V'.attach, H.vWeight v.1 * α :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hcol ⟨v.1, hsub.1 v.2⟩ v.2]
      _ = (∑ v ∈ V'.attach, H.vWeight v.1) * α := (Finset.sum_mul _ _ _).symm
      _ = H.wtV V' * α := by rw [wtV_def, Finset.sum_attach (s := V') (f := H.vWeight)]
      _ = H.wtE E' := by rw [mul_comm, hwtE_eq]
  rw [hlhs] at hid
  have hsum_zero :
      ∑ v ∈ V'.attach, ∑ e ∈ (H.edges \ E').attach,
        H.vWeight v.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hsub.1 v.2⟩ = 0 := by
    linarith
  have hnonneg_outer : ∀ v ∈ V'.attach,
      0 ≤ ∑ e ∈ (H.edges \ E').attach,
        H.vWeight v.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hsub.1 v.2⟩ := fun v _ ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (hpos.vWeight_nonneg (hsub.1 v.2)) (hA.nonneg _ _)
  have hrow_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_outer).mp hsum_zero
    ⟨j.1, hj⟩ (Finset.mem_attach V' ⟨j.1, hj⟩)
  have hnonneg_inner : ∀ e ∈ (H.edges \ E').attach,
      0 ≤ H.vWeight j.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨j.1, hsub.1 hj⟩ := fun e _ ↦
    mul_nonneg (hpos.vWeight_nonneg j.2) (hA.nonneg _ _)
  have he_mem : i.1 ∈ H.edges \ E' := Finset.mem_sdiff.mpr ⟨i.2, hi⟩
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_inner).mp hrow_zero
    ⟨i.1, he_mem⟩ (Finset.mem_attach (H.edges \ E') ⟨i.1, he_mem⟩)
  have hwj_pos : 0 < H.vWeight j.1 := hpos.vWeight_pos j.2
  rcases mul_eq_zero.mp hterm_zero with h0 | h0
  · exact False.elim (hwj_pos.ne' h0)
  · simpa using h0

/-- **Block decomposition across `(V', E')`.** Let `(V', E')` be a subhypergraph pair of `H` with
density `α`, and let `A` be a support matrix of `H` satisfying `colSum A j = α` for all
`(j : V) ∈ V'`. Then `A` decomposes into diagonal blocks `(V', E')` and
`(V \ V', E \ E')`: `A i j = 0` whenever `(i : E) ∉ E'` and `(j : V) ∈ V'`, and whenever
`(i : E) ∈ E'` and `(j : V) ∉ V'`. -/
theorem IsSupportMatrix.block_decomposition_of_colSum_eq
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E') {α : ℝ}
    (halpha : H.pairAlpha V' E' = α) (hcol : ∀ j : H.verts, (j : V) ∈ V' → colSum A j = α) :
    (∀ (i : H.edges) (j : H.verts), (i : E) ∉ E' → (j : V) ∈ V' → A i j = 0) ∧
      (∀ (i : H.edges) (j : H.verts), (i : E) ∈ E' → (j : V) ∉ V' → A i j = 0) :=
  ⟨fun _ _ hi hj ↦ hA.eq_zero_of_notMem_of_mem hpos hsub halpha hcol hi hj,
   fun _ _ hi hj ↦ hA.eq_zero_of_mem_of_notMem hsub hi hj⟩

/-- If a subhypergraph `(V', E')` attains `H.pairAlpha V' E' = sMax A` for a support matrix `A`,
then every vertex in `V'` has column sum `colSum A j = sMax A`. -/
theorem IsSupportMatrix.colSum_eq_of_pairAlpha_eq_sMax {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    (hV' : V'.Nonempty) (halpha : H.pairAlpha V' E' = sMax A) :
    ∀ j : H.verts, (j : V) ∈ V' → colSum A j = sMax A := by
  classical
  have hwt_pos : 0 < H.wtV V' := wtV_pos hpos hsub.1 hV'
  have hwtE_eq : H.wtE E' = sMax A * H.wtV V' := by
    rw [← halpha, pairAlpha_def, div_mul_cancel₀ _ hwt_pos.ne']
  have hlower := wtE_le_sum_vWeight_mul_colSum_attach hpos hA hsub
  have hdiff_nonpos :
      ∑ v ∈ V'.attach, H.vWeight v.1 * (sMax A - colSum A ⟨v.1, hsub.1 v.2⟩) ≤ 0 := by
    have hsum_eq :
        ∑ v ∈ V'.attach, H.vWeight v.1 * (sMax A - colSum A ⟨v.1, hsub.1 v.2⟩) =
          sMax A * H.wtV V' - ∑ v ∈ V'.attach, H.vWeight v.1 * colSum A ⟨v.1, hsub.1 v.2⟩ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        wtV_def, Finset.sum_attach (s := V') (f := H.vWeight), mul_comm _ (sMax A)]
    rw [hsum_eq, ← hwtE_eq]
    linarith
  have hnonneg : ∀ v ∈ V'.attach,
      0 ≤ H.vWeight v.1 * (sMax A - colSum A ⟨v.1, hsub.1 v.2⟩) := fun v _ ↦
    mul_nonneg (hpos.vWeight_nonneg (hsub.1 v.2)) (sub_nonneg.mpr (colSum_le_sMax A _))
  have hsum_eq_zero :
      ∑ v ∈ V'.attach, H.vWeight v.1 * (sMax A - colSum A ⟨v.1, hsub.1 v.2⟩) = 0 :=
    le_antisymm hdiff_nonpos (Finset.sum_nonneg hnonneg)
  intro j hj
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq_zero
    ⟨j.1, hj⟩ (Finset.mem_attach V' ⟨j.1, hj⟩)
  have hwj_pos : 0 < H.vWeight j.1 := hpos.vWeight_pos j.2
  rcases mul_eq_zero.mp hterm with h0 | h0
  · exact False.elim (hwj_pos.ne' h0)
  · have hsub0 : sMax A - colSum A j = 0 := by simpa using h0
    linarith

/-- Any subhypergraph `(V', E')` attaining `H.pairAlpha V' E' = sMax A` forces block
decomposition of `A` across `(V', E')` and `(V \ V', E \ E')`. -/
theorem IsSupportMatrix.block_decomposition_of_pairAlpha_eq_sMax
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    (hV' : V'.Nonempty) (halpha : H.pairAlpha V' E' = sMax A) :
    (∀ (i : H.edges) (j : H.verts), (i : E) ∉ E' → (j : V) ∈ V' → A i j = 0) ∧
      (∀ (i : H.edges) (j : H.verts), (i : E) ∈ E' → (j : V) ∉ V' → A i j = 0) :=
  hA.block_decomposition_of_colSum_eq hpos hsub halpha
    (hA.colSum_eq_of_pairAlpha_eq_sMax hpos hsub hV' halpha)

end BlockDecomposition

/-! ### Non-degenerate minimax and block-decomposition witness -/

section Witness

/-- Explicit optimal support matrix for `nonuniformWeightedWitness`, attaining `sMax = 7 / 4`
with column sums `7 / 4` on `{0, 1, 2}` and `1 / 3` on `{3}`, and exhibiting block decomposition
across the densest subhypergraph `({0, 1, 2}, {0, 1})`. -/
noncomputable def nonuniformWitnessOptimalMatrix :
    Matrix nonuniformWeightedWitness.edges nonuniformWeightedWitness.verts ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 1 => 4 / 3
    | 1, 0 | 1, 1 => 5 / 12
    | 1, 2 => 7 / 4
    | 2, 3 => 1 / 3
    | _, _ => 0

/-- Definitional entry characterization of `nonuniformWitnessOptimalMatrix`. -/
lemma nonuniformWitnessOptimalMatrix_apply
    (i : nonuniformWeightedWitness.edges) (j : nonuniformWeightedWitness.verts) :
    nonuniformWitnessOptimalMatrix i j =
      match i.1, j.1 with
      | 0, 0 | 0, 1 => 4 / 3
      | 1, 0 | 1, 1 => 5 / 12
      | 1, 2 => 7 / 4
      | 2, 3 => 1 / 3
      | _, _ => 0 :=
  rfl

/-- Non-degenerate minimax, LP attainment, and block-decomposition witness on
`nonuniformWeightedWitness`: `({0, 1, 2}, {0, 1})` attains `maxSubhypergraphAlpha = 7 / 4`,
matching both the Hu–Wu–Chan LP optimum and `sMax nonuniformWitnessOptimalMatrix`, and
`nonuniformWitnessOptimalMatrix` vanishes outside the diagonal blocks `({0, 1, 2}, {0, 1})`
and `({3}, {2})`. -/
theorem nonuniformWeightedWitness_minimax_spec :
    nonuniformWeightedWitness.IsSubhypergraphPair
        ({0, 1, 2} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) ∧
      nonuniformWeightedWitness.pairAlpha
          ({0, 1, 2} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) = 7 / 4 ∧
      nonuniformWeightedWitness.maxSubhypergraphAlpha = 7 / 4 ∧
      (∃ (p : nonuniformWeightedWitness.edges → ℝ) (q : nonuniformWeightedWitness.verts → ℝ),
        nonuniformWeightedWitness.IsLPFeasible p q ∧
          ∑ i : nonuniformWeightedWitness.edges, nonuniformWeightedWitness.eWeight i * p i =
            7 / 4) ∧
      nonuniformWeightedWitness.IsSupportMatrix nonuniformWitnessOptimalMatrix ∧
      sMax nonuniformWitnessOptimalMatrix = 7 / 4 ∧
      (∀ (i : nonuniformWeightedWitness.edges) (j : nonuniformWeightedWitness.verts),
        (i : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) →
          (j : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) →
          nonuniformWitnessOptimalMatrix i j = 0) ∧
      (∀ (i : nonuniformWeightedWitness.edges) (j : nonuniformWeightedWitness.verts),
        (i : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) →
          (j : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) →
          nonuniformWitnessOptimalMatrix i j = 0) := by
  have ⟨hw_base, hw0, hw1, hw2, hw3, he0, he1, he2⟩ := nonuniformWeightedWitness_def
  have hpos : nonuniformWeightedWitness.HasPosWeights :=
    nonuniformWeightedWitness_spec.1
  have hsub : nonuniformWeightedWitness.IsSubhypergraphPair
      ({0, 1, 2} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) := by
    refine ⟨Finset.subset_univ _, Finset.subset_univ _, fun e he ↦ ?_⟩
    rcases Finset.mem_insert.mp he with rfl | he'
    · decide
    · rw [Finset.mem_singleton.mp he']
      decide
  have hpalpha : nonuniformWeightedWitness.pairAlpha
      ({0, 1, 2} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) = 7 / 4 := by
    rw [pairAlpha_def, wtE_def, wtV_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    norm_num [hw0, hw1, hw2, he0, he1]
  have hE : nonuniformWeightedWitness.edges = Finset.univ := by decide
  have hV : nonuniformWeightedWitness.verts = Finset.univ := by decide
  have hA : nonuniformWeightedWitness.IsSupportMatrix nonuniformWitnessOptimalMatrix := by
    refine ⟨fun i j ↦ ?_, fun i j hj ↦ ?_, fun i ↦ ?_⟩
    · rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;> norm_num [nonuniformWitnessOptimalMatrix_apply]
    · rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj'⟩
      fin_cases i <;> fin_cases j <;> dsimp [nonuniformWitnessOptimalMatrix_apply]
      all_goals
        first
        | rfl
        | exact False.elim (hj (by
            dsimp
            rw [inc_def, hw_base]
            decide))
    · rcases i with ⟨i, hi⟩
      have hsumV : ∑ j : nonuniformWeightedWitness.verts,
          nonuniformWeightedWitness.vWeight j * nonuniformWitnessOptimalMatrix ⟨i, hi⟩ j =
          ∑ j : Fin 4,
            nonuniformWeightedWitness.vWeight j *
              nonuniformWitnessOptimalMatrix ⟨i, hi⟩ ⟨j, hV ▸ Finset.mem_univ j⟩ := by
        refine Finset.sum_bij (fun j _ ↦ j.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j _ ↦ ⟨⟨j, hV ▸ Finset.mem_univ j⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsumV, Fin.sum_univ_four]
      fin_cases i <;>
        norm_num [nonuniformWitnessOptimalMatrix_apply, hw0, hw1, hw2, hw3, he0, he1, he2]
  have hsMax : sMax nonuniformWitnessOptimalMatrix = 7 / 4 := by
    have hne : Nonempty nonuniformWeightedWitness.verts := ⟨⟨0, by decide⟩⟩
    refine le_antisymm ((sMax_le_iff nonuniformWitnessOptimalMatrix).mpr fun j ↦ ?_) ?_
    · rcases j with ⟨j, hj⟩
      have hsumE : colSum nonuniformWitnessOptimalMatrix ⟨j, hj⟩ =
          ∑ i : Fin 3,
            nonuniformWitnessOptimalMatrix ⟨i, hE ▸ Finset.mem_univ i⟩ ⟨j, hj⟩ := by
        rw [colSum_def]
        refine Finset.sum_bij (fun i _ ↦ i.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i _ ↦ ⟨⟨i, hE ▸ Finset.mem_univ i⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsumE, Fin.sum_univ_three]
      fin_cases j <;> norm_num [nonuniformWitnessOptimalMatrix_apply]
    · rw [← hpalpha]
      exact pairAlpha_le_sMax_of_isSupportMatrix hpos hA hsub ⟨0, by decide⟩
  have hmax : nonuniformWeightedWitness.maxSubhypergraphAlpha = 7 / 4 := by
    refine le_antisymm ?_ ?_
    · exact (maxSubhypergraphAlpha_le_sMax hpos hA).trans_eq hsMax
    · rw [← hpalpha]
      exact pairAlpha_le_maxSubhypergraphAlpha hsub ⟨0, by decide⟩
  obtain ⟨p, q, hlp, hsum⟩ :=
    exists_isLPFeasible_sum_eq_maxSubhypergraphAlpha hpos ⟨0, by decide⟩
  have hblock := hA.block_decomposition_of_pairAlpha_eq_sMax hpos hsub ⟨0, by decide⟩
    (hpalpha.trans hsMax.symm)
  exact ⟨hsub, hpalpha, hmax, ⟨p, q, hlp, hsum.trans hmax⟩, hA, hsMax, hblock.1, hblock.2⟩

end Witness

end WeightedHypergraph

end Papers.arxiv_2304_02752
