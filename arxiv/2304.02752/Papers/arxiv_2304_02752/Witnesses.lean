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

public import Papers.arxiv_2304_02752.WeightedHypergraph
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses, Worked Numerical Example, and Erratum Counterexamples

This module verifies concrete intended-domain witnesses, the six-column numerical example of the
Row Equalization Operation from Section 7, hypothesis-sharpness benchmarks, and formal
counterexamples to the extraction remark in Section 3 of Yuly Billig's *"Dense clusters in
hypergraphs"* (`arXiv:2304.02752`).

## Main declarations

- `WeightedHypergraph.maxColSumVerts`, `WeightedHypergraph.incidentNonzeroEdges`,
  `WeightedHypergraph.maxColSumVerts_subhypergraph_of_subset`,
  `WeightedHypergraph.pairAlpha_eq_sMax_of_closed_block`: the Section 3 candidate extraction sets
  `(V', E')`, the sharp sufficient condition under which `(V', E')` recovers a maximum-density
  subhypergraph, and the alternating-closure soundness theorem behind Step 3.
- `WeightedHypergraph.workedExampleHypergraph`, `WeightedHypergraph.workedExampleA`,
  `WeightedHypergraph.workedExampleA'`, `WeightedHypergraph.workedExample_spec`: formal
  verification of every entry `(a_j, s_j, b_j, a'_j, s'_j)` in the Section 7 worked example of
  the Row Equalization Operation, its threshold `\tilde{s} = 6/5`, and its `sMax` reduction from
  `9/5` to `3/2`.
- `WeightedHypergraph.remarkCounterexampleWeighted`,
  `WeightedHypergraph.remarkCounterexampleWeighted_spec`,
  `WeightedHypergraph.remarkCounterexampleUnweighted`,
  `WeightedHypergraph.remarkCounterexampleUnweighted_spec`: connected, `IsStanding`- and
  `HasPosWeights`-compliant weighted and unweighted simple-support counterexamples to the Section 3
  remark on optimal support matrices `A`, showing both `¬ IsSubhypergraphPair V' E'` and
  `sMax A < pairAlpha V' E'`.
- `WeightedHypergraph.step1NonStrictHypergraph`,
  `WeightedHypergraph.step1_non_strict_decrease_spec`: sharpness witness showing that a Step 1 row
  equalization (or full sequential sweep) on a non-optimal support matrix can change the matrix
  while keeping `sMax` constant (`≤` rather than strict `<`).
- `WeightedHypergraph.emptySupportSharpnessHypergraph`,
  `WeightedHypergraph.emptySupport_dual_sharpness_spec`: sharpness witness demonstrating why
  nonempty hyperedge supports are required for the dual density bound.
- `WeightedHypergraph.twoLevelWeightedHypergraph`,
  `WeightedHypergraph.twoLevelWeightedWitness_spec`,
  `WeightedHypergraph.threeLevelUnweightedHypergraph`,
  `WeightedHypergraph.threeLevelUnweightedWitness_spec`: non-vacuous weighted (`α₁ = 2 > α₂ = 5/4`)
  and unweighted (`α₁ = 3/2 > α₂ = 1 > α₃ = 1/2`) multi-level hypergraph witnesses with explicit
  block-decomposed optimal support matrices and quotient density certificates.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{density}` part (c)) and standing assumption:
    `WeightedHypergraph.emptySupport_dual_sharpness_spec`.
  - Section 3 Remark (lines 299–302): `WeightedHypergraph.maxColSumVerts`,
    `WeightedHypergraph.incidentNonzeroEdges`,
    `WeightedHypergraph.remarkCounterexampleWeighted_spec`,
    `WeightedHypergraph.remarkCounterexampleUnweighted_spec`, and repaired theorem
    `WeightedHypergraph.maxColSumVerts_subhypergraph_of_subset`.
  - Section 4 & Section 6:
    `WeightedHypergraph.twoLevelWeightedWitness_spec`,
    `WeightedHypergraph.threeLevelUnweightedWitness_spec`.
  - Section 7:
    - Row Equalization numerical example (lines 820–833): `WeightedHypergraph.workedExample_spec`.
    - Non-strict `sMax` decrease sharpness (lines 604, 857):
      `WeightedHypergraph.step1_non_strict_decrease_spec`.
    - Step 3 closure density identity (lines 838–853):
      `WeightedHypergraph.pairAlpha_eq_sMax_of_closed_block`.

## Formalization Notes

- Section 3 Remark (`main.tex`, lines 299–302) states that for any
  optimal support matrix `A` minimizing `sMax A`, taking `V' = \{v_j \mid s_j = s_{\max}(A)\}`
  and `E' = \{e_i \mid \exists v_j \in V', a_{ij} \ne 0\}` yields a subhypergraph `(V', E')` of
  maximum density. Both `remarkCounterexampleWeighted_spec` and
  `remarkCounterexampleUnweighted_spec` refute this under all standing assumptions (`HasPosWeights`,
  `IsStanding`, connected, pairwise distinct hyperedge supports): `(V', E')` fails
  `IsSubhypergraphPair` and its weight ratio `pairAlpha V' E'` strictly exceeds `sMax A`. The
  repaired theorem `maxColSumVerts_subhypergraph_of_subset` holds when no vertex outside the
  maximum-density subhypergraph attains `sMax A` (such as for the block-decomposed optimal support
  matrix), and `pairAlpha_eq_sMax_of_closed_block` validates the alternating-closure extraction of
  Section 7 Step 3 from a vertex in a densest subhypergraph.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2304_02752

namespace WeightedHypergraph

/-! ### Candidate extraction sets and repaired Section 3 / Step 3 theorems -/

section RemarkRepair

variable {V E : Type*}

/-- The candidate vertex set `V' = \{v \in H.\mathrm{verts} \mid s_v(A) = s_{\max}(A)\}` obtained
by collecting vertices whose column sums in `A` equal `sMax A`. -/
noncomputable def maxColSumVerts (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ hv : v ∈ H.verts, colSum A ⟨v, hv⟩ = sMax A)
    (Classical.decPred _) H.verts

/-- Definitional unfolding of `maxColSumVerts H A`. -/
lemma maxColSumVerts_def (H : WeightedHypergraph V E) (A : Matrix H.edges H.verts ℝ) :
    maxColSumVerts H A =
      @Finset.filter V (fun v ↦ ∃ hv : v ∈ H.verts, colSum A ⟨v, hv⟩ = sMax A)
        (Classical.decPred _) H.verts := rfl

/-- Membership characterization of `maxColSumVerts H A`. -/
@[simp, grind =] lemma mem_maxColSumVerts_iff {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} {v : V} :
    v ∈ maxColSumVerts H A ↔ ∃ hv : v ∈ H.verts, colSum A ⟨v, hv⟩ = sMax A := by
  rw [maxColSumVerts_def, @Finset.mem_filter V _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every element of `maxColSumVerts H A` belongs to `H.verts`. -/
lemma maxColSumVerts_subset_verts (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) : maxColSumVerts H A ⊆ H.verts :=
  fun _ hv ↦ (mem_maxColSumVerts_iff.mp hv).1

/-- The candidate hyperedge set
`E' = \{e \in H.\mathrm{edges} \mid \exists v \in V', a_{ev} \ne 0\}` of edges having a nonzero
entry in `A` on some column in `V'`. -/
noncomputable def incidentNonzeroEdges (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (V' : Finset V) : Finset E :=
  @Finset.filter E
    (fun e ↦ ∃ he : e ∈ H.edges, ∃ v ∈ V', ∃ hv : v ∈ H.verts, A ⟨e, he⟩ ⟨v, hv⟩ ≠ 0)
    (Classical.decPred _) H.edges

/-- Definitional unfolding of `incidentNonzeroEdges H A V'`. -/
lemma incidentNonzeroEdges_def (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (V' : Finset V) :
    incidentNonzeroEdges H A V' =
      @Finset.filter E
        (fun e ↦ ∃ he : e ∈ H.edges, ∃ v ∈ V', ∃ hv : v ∈ H.verts, A ⟨e, he⟩ ⟨v, hv⟩ ≠ 0)
        (Classical.decPred _) H.edges := rfl

/-- Membership characterization of `incidentNonzeroEdges H A V'`. -/
@[simp, grind =] lemma mem_incidentNonzeroEdges_iff {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} {V' : Finset V} {e : E} :
    e ∈ incidentNonzeroEdges H A V' ↔
      ∃ he : e ∈ H.edges, ∃ v ∈ V', ∃ hv : v ∈ H.verts, A ⟨e, he⟩ ⟨v, hv⟩ ≠ 0 := by
  rw [incidentNonzeroEdges_def, @Finset.mem_filter E _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every element of `incidentNonzeroEdges H A V'` belongs to `H.edges`. -/
lemma incidentNonzeroEdges_subset_edges (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (V' : Finset V) : incidentNonzeroEdges H A V' ⊆ H.edges :=
  fun _ he ↦ (mem_incidentNonzeroEdges_iff.mp he).1

/-- **Repaired Section 3 extraction theorem.** Let `(V*, E*)` be a nonempty-vertex subhypergraph
of `H` attaining density `sMax A` for a support matrix `A`. Whenever no vertex outside `V*` attains
`sMax A` (in particular, for any block-decomposed optimal support matrix), the pair
`(maxColSumVerts H A, incidentNonzeroEdges H A (maxColSumVerts H A))` coincides identically with
`(V*, E*)`, and is therefore a subhypergraph of `H` of density `sMax A`. -/
theorem maxColSumVerts_subhypergraph_of_subset {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {Vstar : Finset V} {Estar : Finset E} (hsub : H.IsSubhypergraphPair Vstar Estar)
    (hVstar : Vstar.Nonempty) (hopt : H.pairAlpha Vstar Estar = sMax A)
    (hmax_sub : maxColSumVerts H A ⊆ Vstar) :
    maxColSumVerts H A = Vstar ∧
      incidentNonzeroEdges H A (maxColSumVerts H A) = Estar ∧
      H.IsSubhypergraphPair (maxColSumVerts H A)
        (incidentNonzeroEdges H A (maxColSumVerts H A)) ∧
      H.pairAlpha (maxColSumVerts H A)
        (incidentNonzeroEdges H A (maxColSumVerts H A)) = sMax A := by
  classical
  have hwVstar : 0 < H.wtV Vstar := wtV_pos hpos hsub.1 hVstar
  have hwtE_eq : H.wtE Estar = H.wtV Vstar * sMax A := by
    rw [← hopt, pairAlpha_def, mul_div_cancel₀ _ hwVstar.ne']
  have hsum_sMax :
      ∑ v ∈ Vstar.attach, H.vWeight v.1 * sMax A = H.wtV Vstar * sMax A := by
    rw [← Finset.sum_mul, wtV_def, Finset.sum_attach (s := Vstar) (f := H.vWeight)]
  have hcol_le :
      ∑ v ∈ Vstar.attach, H.vWeight v.1 * colSum A ⟨v.1, hsub.1 v.2⟩ ≤
        ∑ v ∈ Vstar.attach, H.vWeight v.1 * sMax A :=
    Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left (colSum_le_sMax A _) (hpos.vWeight_nonneg (hsub.1 v.2))
  have hblock := sum_vWeight_mul_colSum_attach_eq hA hsub
  have hoff_nonneg :
      0 ≤ ∑ v ∈ Vstar.attach, ∑ e ∈ (H.edges \ Estar).attach,
        H.vWeight v.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hsub.1 v.2⟩ :=
    Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      mul_nonneg (hpos.vWeight_nonneg (hsub.1 v.2)) (hA.nonneg _ _)
  have hsum_eq :
      ∑ v ∈ Vstar.attach, H.vWeight v.1 * colSum A ⟨v.1, hsub.1 v.2⟩ =
        ∑ v ∈ Vstar.attach, H.vWeight v.1 * sMax A := by linarith
  have hoff_zero :
      ∑ v ∈ Vstar.attach, ∑ e ∈ (H.edges \ Estar).attach,
        H.vWeight v.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hsub.1 v.2⟩ = 0 := by linarith
  have hcol_eq : ∀ v : Vstar, colSum A ⟨v.1, hsub.1 v.2⟩ = sMax A := by
    intro v
    have hdiff_zero :
        ∑ u ∈ Vstar.attach, H.vWeight u.1 * (sMax A - colSum A ⟨u.1, hsub.1 u.2⟩) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      mul_nonneg (hpos.vWeight_nonneg (hsub.1 u.2))
        (sub_nonneg.mpr (colSum_le_sMax A _))).mp hdiff_zero v (Finset.mem_attach _ _)
    rcases mul_eq_zero.mp hterm with hw0 | hs0
    · exact False.elim ((hpos.vWeight_ne_zero (hsub.1 v.2)) hw0)
    · linarith
  have hV_eq : maxColSumVerts H A = Vstar :=
    Finset.Subset.antisymm hmax_sub fun v hv ↦
      mem_maxColSumVerts_iff.mpr ⟨hsub.1 hv, hcol_eq ⟨v, hv⟩⟩
  have hoff_entry : ∀ (v : V) (hv : v ∈ Vstar) (e : E) (he : e ∈ H.edges \ Estar),
      A ⟨e, (Finset.mem_sdiff.mp he).1⟩ ⟨v, hsub.1 hv⟩ = 0 := by
    intro v hv e he
    have houter :
        ∑ e' ∈ (H.edges \ Estar).attach,
          H.vWeight v * A ⟨e'.1, (Finset.mem_sdiff.mp e'.2).1⟩ ⟨v, hsub.1 hv⟩ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ Finset.sum_nonneg fun e' _ ↦
        mul_nonneg (hpos.vWeight_nonneg (hsub.1 u.2)) (hA.nonneg _ _)).mp hoff_zero
          ⟨v, hv⟩ (Finset.mem_attach _ _)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
      mul_nonneg (hpos.vWeight_nonneg (hsub.1 hv)) (hA.nonneg _ _)).mp houter
        ⟨e, he⟩ (Finset.mem_attach _ _)
    rcases mul_eq_zero.mp hinner with hw0 | hA0
    · exact False.elim ((hpos.vWeight_ne_zero (hsub.1 hv)) hw0)
    · exact hA0
  have hE_eq : incidentNonzeroEdges H A (maxColSumVerts H A) = Estar := by
    rw [hV_eq]; ext e; rw [mem_incidentNonzeroEdges_iff]
    constructor
    · rintro ⟨heH, v, hv, _, hne⟩
      by_contra he_not
      exact hne (by simpa using hoff_entry v hv e (Finset.mem_sdiff.mpr ⟨heH, he_not⟩))
    · intro he
      have heH : e ∈ H.edges := hsub.2.1 he
      have hrow : ∑ j : H.verts, H.vWeight j * A ⟨e, heH⟩ j = H.eWeight e :=
        hA.weighted_row_sum ⟨e, heH⟩
      have hex : ∃ j : H.verts, H.vWeight j * A ⟨e, heH⟩ j ≠ 0 := by
        by_contra hall; push Not at hall
        rw [Finset.sum_eq_zero fun j _ ↦ hall j] at hrow
        exact (hpos.eWeight_pos heH).ne hrow
      obtain ⟨j, hj⟩ := hex
      have hAj : A ⟨e, heH⟩ j ≠ 0 := right_ne_zero_of_mul hj
      have hj_inc : (j : V) ∈ H.inc e := by
        by_contra hj_not; exact hAj (hA.eq_zero_of_notMem ⟨e, heH⟩ j hj_not)
      exact ⟨heH, j.1, hsub.2.2 e he hj_inc, j.2, hAj⟩
  refine ⟨hV_eq, hE_eq, ?_, ?_⟩
  · rw [hE_eq, hV_eq]; exact hsub
  · rw [hE_eq, hV_eq]; exact hopt

/-- **Soundness of Step 3 alternating closure.** Any nonempty pair `(V₀, E₀)` with `V₀ ⊆ H.verts`
and `E₀ ⊆ H.edges` that is closed under hyperedge supports (`e ∈ E₀ → H.inc e ⊆ V₀`), closed
under nonzero support-matrix entries (`v ∈ V₀ → e ∉ E₀ → A e v = 0`), and satisfies
`colSum A v = sMax A` on every `v ∈ V₀` is a subhypergraph of `H` of density `sMax A`. -/
theorem pairAlpha_eq_sMax_of_closed_block {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V₀ : Finset V} {E₀ : Finset E} (hV₀ : V₀ ⊆ H.verts) (hE₀ : E₀ ⊆ H.edges)
    (hne : V₀.Nonempty) (hclosed_inc : ∀ e ∈ E₀, H.inc e ⊆ V₀)
    (hclosed_mat : ∀ v ∈ V₀, ∀ hv : v ∈ H.verts,
      ∀ e ∈ H.edges, ∀ he : e ∈ H.edges, e ∉ E₀ → A ⟨e, he⟩ ⟨v, hv⟩ = 0)
    (hmax : ∀ v ∈ V₀, ∀ hv : v ∈ H.verts, colSum A ⟨v, hv⟩ = sMax A) :
    H.IsSubhypergraphPair V₀ E₀ ∧ H.pairAlpha V₀ E₀ = sMax A := by
  classical
  have hsub : H.IsSubhypergraphPair V₀ E₀ := ⟨hV₀, hE₀, hclosed_inc⟩
  have hblock := sum_vWeight_mul_colSum_attach_eq hA hsub
  have hoff_zero :
      ∑ v ∈ V₀.attach, ∑ e ∈ (H.edges \ E₀).attach,
        H.vWeight v.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hV₀ v.2⟩ = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    have he_diff := Finset.mem_sdiff.mp e.2
    rw [hclosed_mat v.1 v.2 (hV₀ v.2) e.1 he_diff.1 he_diff.1 he_diff.2, mul_zero]
  have hsum_eq :
      ∑ v ∈ V₀.attach, H.vWeight v.1 * colSum A ⟨v.1, hV₀ v.2⟩ = H.wtV V₀ * sMax A := by
    calc
      ∑ v ∈ V₀.attach, H.vWeight v.1 * colSum A ⟨v.1, hV₀ v.2⟩
        = ∑ v ∈ V₀.attach, H.vWeight v.1 * sMax A :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hmax v.1 v.2 (hV₀ v.2)]
      _ = H.wtV V₀ * sMax A := by
          rw [← Finset.sum_mul, wtV_def, Finset.sum_attach (s := V₀) (f := H.vWeight)]
  have hwtE_eq : H.wtE E₀ = H.wtV V₀ * sMax A := by linarith
  have hwV₀ : 0 < H.wtV V₀ := wtV_pos hpos hV₀ hne
  refine ⟨hsub, ?_⟩
  rw [pairAlpha_def, hwtE_eq, mul_div_cancel_left₀ _ hwV₀.ne']

end RemarkRepair

/-! ### Private `Fin` matrix, restriction, and summation helpers -/

section FinHelpers

private def coeVertEquiv {n : ℕ} {E : Type*} {H : WeightedHypergraph (Fin n) E}
    (hV : H.verts = Finset.univ) : Fin n ≃ H.verts where
  toFun j := ⟨j, hV ▸ Finset.mem_univ j⟩
  invFun j := j.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private lemma sum_verts_eq_fin_sum {n : ℕ} {E : Type*} {H : WeightedHypergraph (Fin n) E}
    (hV : H.verts = Finset.univ) (g : Fin n → ℝ) :
    (∑ j : H.verts, g j.1) = ∑ j : Fin n, g j :=
  (Fintype.sum_equiv (coeVertEquiv hV) g (fun j ↦ g j.1) fun _ ↦ rfl).symm

private def coeEdgeEquiv {m : ℕ} {V : Type*} {H : WeightedHypergraph V (Fin m)}
    (hE : H.edges = Finset.univ) : Fin m ≃ H.edges where
  toFun i := ⟨i, hE ▸ Finset.mem_univ i⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private lemma sum_edges_eq_fin_sum {m : ℕ} {V : Type*} {H : WeightedHypergraph V (Fin m)}
    (hE : H.edges = Finset.univ) (g : Fin m → ℝ) :
    (∑ i : H.edges, g i.1) = ∑ i : Fin m, g i :=
  (Fintype.sum_equiv (coeEdgeEquiv hE) g (fun i ↦ g i.1) fun _ ↦ rfl).symm

private lemma isStanding_fin {m n : ℕ} {H : WeightedHypergraph (Fin n) (Fin m)}
    (hE : H.edges = Finset.univ)
    (hv : ∀ v : Fin n, ∃ e : Fin m, v ∈ H.inc e)
    (he : ∀ e : Fin m, ∃ v : Fin n, v ∈ H.inc e) : H.IsStanding :=
  ⟨fun v _ ↦ let ⟨e, h⟩ := hv v; ⟨e, hE ▸ Finset.mem_univ e, h⟩,
   fun e _ ↦ he e⟩

private lemma isSupportMatrix_of_entry {m n : ℕ} {H : WeightedHypergraph (Fin n) (Fin m)}
    (hV : H.verts = Finset.univ) {f : Fin m → Fin n → ℝ}
    (hnonneg : ∀ i j, 0 ≤ f i j)
    (hsupp : ∀ (i : Fin m) (j : Fin n), j ∉ H.inc i → f i j = 0)
    (hrow : ∀ i : Fin m, ∑ j : Fin n, H.vWeight j * f i j = H.eWeight i) :
    H.IsSupportMatrix (Matrix.of fun i j ↦ f i.1 j.1) := by
  refine ⟨fun i j ↦ hnonneg i.1 j.1, fun i j hj ↦ hsupp i.1 j.1 hj, fun i ↦ ?_⟩
  simpa only [Matrix.of_apply] using
    (sum_verts_eq_fin_sum hV (fun j ↦ H.vWeight j * f i.1 j)).trans (hrow i.1)

private lemma isSupportMatrix_ofMulti_entry {m n : ℕ} {base : MultiHypergraph (Fin n) (Fin m)}
    (hV : base.verts = Finset.univ) {f : Fin m → Fin n → ℝ}
    (hnonneg : ∀ i j, 0 ≤ f i j)
    (hsupp : ∀ (i : Fin m) (j : Fin n), j ∉ base.inc i → f i j = 0)
    (hrow : ∀ i : Fin m, ∑ j : Fin n, f i j = 1) :
    (ofMultiHypergraph base).IsSupportMatrix (Matrix.of fun i j ↦ f i.1 j.1) := by
  refine isSupportMatrix_of_entry ((ofMultiHypergraph_verts base).trans hV) hnonneg hsupp fun i ↦ ?_
  simpa only [ofMultiHypergraph_vWeight, ofMultiHypergraph_eWeight, one_mul] using hrow i

private lemma colSum_of_entry {m n : ℕ} {H : WeightedHypergraph (Fin n) (Fin m)}
    (hE : H.edges = Finset.univ) (f : Fin m → Fin n → ℝ) (j : H.verts) :
    colSum (Matrix.of fun i c ↦ f i.1 c.1) j = ∑ i : Fin m, f i j.1 := by
  rw [colSum_def]
  exact sum_edges_eq_fin_sum hE (fun i ↦ f i j.1)

private lemma sMax_of_entry_eq {m n : ℕ} {H : WeightedHypergraph (Fin n) (Fin m)}
    (hV : H.verts = Finset.univ) (hE : H.edges = Finset.univ)
    (f : Fin m → Fin n → ℝ) {c : ℝ} {j₀ : Fin n}
    (hle : ∀ j : Fin n, ∑ i : Fin m, f i j ≤ c)
    (heq : ∑ i : Fin m, f i j₀ = c) :
    sMax (H := H) (Matrix.of fun i j ↦ f i.1 j.1) = c := by
  have hne : Nonempty H.verts := ⟨coeVertEquiv hV j₀⟩
  refine le_antisymm ((sMax_le_iff _).mpr fun j ↦ ?_) ?_
  · rw [colSum_of_entry hE]; exact hle j.1
  · have h := colSum_le_sMax (H := H) (Matrix.of fun i j ↦ f i.1 j.1) (coeVertEquiv hV j₀)
    rwa [colSum_of_entry hE, coeVertEquiv, Equiv.coe_fn_mk, heq] at h

private lemma isSupportMatrix_restrict_of_off_eq_zero {m n : ℕ}
    {H : WeightedHypergraph (Fin n) (Fin m)} (hV : H.verts = Finset.univ)
    {f : Fin m → Fin n → ℝ} (hA : H.IsSupportMatrix (Matrix.of fun i j ↦ f i.1 j.1))
    {V' : Finset (Fin n)} {E' : Finset (Fin m)} (hV' : V' ⊆ H.verts)
    (hoff : ∀ e ∈ E', ∀ v : Fin n, v ∉ V' → f e v = 0) :
    (H.restrict V' E').IsSupportMatrix
      (Matrix.of fun (i : (H.restrict V' E').edges) (j : (H.restrict V' E').verts) ↦
        f i.1 j.1) := by
  classical
  let Q := H.restrict V' E'
  refine ⟨fun i j ↦ hA.nonneg ⟨i.1, (mem_restrict_edges_iff.mp i.2).1⟩
    ⟨j.1, (mem_restrict_verts_iff.mp j.2).1⟩, fun i j hj ↦ ?_, fun i ↦ ?_⟩
  · have hi := mem_restrict_edges_iff.mp i.2
    have hj' := mem_restrict_verts_iff.mp j.2
    exact hA.eq_zero_of_notMem ⟨i.1, hi.1⟩ ⟨j.1, hj'.1⟩ fun hinc ↦
      hj (mem_restrict_inc_iff.mpr ⟨hi.1, hi.2, hinc, hj'.2⟩)
  · have hi := mem_restrict_edges_iff.mp i.2
    have hsub_sum :
        ∑ j : Q.verts, Q.vWeight j * f i.1 j.1 = ∑ v ∈ V', H.vWeight v * f i.1 v := by
      rw [Finset.univ_eq_attach]
      refine Finset.sum_bij (fun j _ ↦ j.1)
        (fun j _ ↦ (mem_restrict_verts_iff.mp j.2).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, mem_restrict_verts_iff.mpr ⟨hV' hv, hv⟩⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hfull_sum :
        ∑ v ∈ V', H.vWeight v * f i.1 v = ∑ v : Fin n, H.vWeight v * f i.1 v := by
      rw [← Finset.sum_subset (Finset.subset_univ V') fun v _ hv ↦ by rw [hoff i.1 hi.2 v hv,
        mul_zero]]
    have hrow : ∑ v : Fin n, H.vWeight v * f i.1 v = H.eWeight i.1 := by
      rw [← sum_verts_eq_fin_sum hV (fun v ↦ H.vWeight v * f i.1 v)]
      simpa only [Matrix.of_apply] using hA.weighted_row_sum ⟨i.1, hi.1⟩
    exact hsub_sum.trans (hfull_sum.trans hrow)

private lemma sMax_restrict_le_of_entry {m n : ℕ} {H : WeightedHypergraph (Fin n) (Fin m)}
    (f : Fin m → Fin n → ℝ) {V' : Finset (Fin n)} {E' : Finset (Fin m)}
    (hE' : E' ⊆ H.edges) (c : ℝ) (hne : Nonempty (H.restrict V' E').verts)
    (hle : ∀ j ∈ V', ∑ e ∈ E', f e j ≤ c) :
    sMax (H := H.restrict V' E')
      (Matrix.of fun (i : (H.restrict V' E').edges) (j : (H.restrict V' E').verts) ↦
        f i.1 j.1) ≤ c := by
  refine (sMax_le_iff _).mpr fun j ↦ ?_
  have hcol : colSum (H := H.restrict V' E') (Matrix.of fun i c' ↦ f i.1 c'.1) j =
      ∑ e ∈ E', f e j.1 := by
    rw [colSum_def, Finset.univ_eq_attach]
    refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ (mem_restrict_edges_iff.mp i.2).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, mem_restrict_edges_iff.mpr ⟨hE' he, he⟩⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hcol]; exact hle j.1 (mem_restrict_verts_iff.mp j.2).2

end FinHelpers

/-! ### Section 7 worked numerical example (`main.tex` L820–833) -/

section WorkedExample

/-- Underlying unweighted multi-hypergraph on `Fin 7` vertices and `Fin 8` hyperedges for the
Section 7 Row Equalization worked numerical example (`inc 0 = {0, 1, 2, 3, 4, 5}` gives the
six-column active row). -/
def workedExampleBase : MultiHypergraph (Fin 7) (Fin 8) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | 0 => {0, 1, 2, 3, 4, 5} | 1 => {0}       | 2 => {1}       | 3 => {2}
    | 4 => {5}                | 5 => {0, 1, 5} | 6 => {3, 4}    | 7 => {4, 5, 6}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Unweighted hypergraph (`w_j = 1`, `u_i = 1`) realizing the Section 7 worked example. -/
def workedExampleHypergraph : WeightedHypergraph (Fin 7) (Fin 8) :=
  ofMultiHypergraph workedExampleBase

/-- Definitional unfolding of `workedExampleHypergraph`. -/
lemma workedExampleHypergraph_def :
    workedExampleHypergraph = ofMultiHypergraph workedExampleBase := rfl

/-- Entry function for the initial support matrix `workedExampleA`. -/
noncomputable def workedExampleEntry : Fin 8 → Fin 7 → ℝ
  | 0 => ![3 / 10, 1 / 10, 3 / 10, 3 / 20, 1 / 10, 1 / 20, 0]
  | 1 => ![1, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 1, 0, 0, 0, 0, 0]
  | 3 => ![0, 0, 1, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 0, 1, 0]
  | 5 => ![1 / 2, 2 / 5, 0, 0, 0, 1 / 10, 0]
  | 6 => ![0, 0, 0, 3 / 4, 1 / 4, 0, 0]
  | 7 => ![0, 0, 0, 0, 13 / 20, 1 / 20, 3 / 10]

/-- Initial support matrix `A` from the Section 7 worked numerical example (`a_j` in row `0`,
producing column sums `s = [1.8, 1.5, 1.3, 0.9, 1.0, 1.2]` on `inc 0` and residual sums
`b = [1.5, 1.4, 1.0, 0.75, 0.9, 1.15]`). -/
noncomputable def workedExampleA :
    Matrix workedExampleHypergraph.edges workedExampleHypergraph.verts ℝ :=
  Matrix.of fun i j ↦ workedExampleEntry i.1 j.1

/-- Entry evaluation of `workedExampleA`. -/
lemma workedExampleA_apply (i : workedExampleHypergraph.edges)
    (j : workedExampleHypergraph.verts) :
    workedExampleA i j = workedExampleEntry i.1 j.1 := rfl

/-- Entry function for the updated support matrix `workedExampleA'` after row `0` equalization. -/
noncomputable def workedExampleEntry' : Fin 8 → Fin 7 → ℝ
  | 0 => ![0, 0, 1 / 5, 9 / 20, 3 / 10, 1 / 20, 0]
  | 1 => ![1, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 1, 0, 0, 0, 0, 0]
  | 3 => ![0, 0, 1, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 0, 0, 1, 0]
  | 5 => ![1 / 2, 2 / 5, 0, 0, 0, 1 / 10, 0]
  | 6 => ![0, 0, 0, 3 / 4, 1 / 4, 0, 0]
  | 7 => ![0, 0, 0, 0, 13 / 20, 1 / 20, 3 / 10]

/-- Updated support matrix `A'` after applying the Row Equalization Operation to row `0`, giving
`a' = [0, 0, 0.2, 0.45, 0.3, 0.05]` and `s' = [1.5, 1.4, 1.2, 1.2, 1.2, 1.2]` on `inc 0`. -/
noncomputable def workedExampleA' :
    Matrix workedExampleHypergraph.edges workedExampleHypergraph.verts ℝ :=
  Matrix.of fun i j ↦ workedExampleEntry' i.1 j.1

/-- Entry evaluation of `workedExampleA'`. -/
lemma workedExampleA'_apply (i : workedExampleHypergraph.edges)
    (j : workedExampleHypergraph.verts) :
    workedExampleA' i j = workedExampleEntry' i.1 j.1 := rfl

/-- Exact verification of the Section 7 six-column Row Equalization numerical example:
`HasPosWeights`, `IsStanding`, support-matrix validity of `workedExampleA` and `workedExampleA'`,
every entry `(a_j, s_j, b_j, a'_j, s'_j)` for `j = 0..5`, the water-filling properties (1)–(2) with
level `\tilde{s} = 6/5`, and the `sMax` drop from `9/5` (`1.8`) to `3/2` (`1.5`). -/
theorem workedExample_spec :
    workedExampleHypergraph.HasPosWeights ∧
      workedExampleHypergraph.IsStanding ∧
      workedExampleHypergraph.IsSupportMatrix workedExampleA ∧
      workedExampleHypergraph.IsSupportMatrix workedExampleA' ∧
      (∀ i : workedExampleHypergraph.edges, i.1 ≠ 0 →
        ∀ j : workedExampleHypergraph.verts, workedExampleA' i j = workedExampleA i j) ∧
      colSum workedExampleA ⟨0, Finset.mem_univ _⟩ = 9 / 5 ∧
      colSum workedExampleA ⟨1, Finset.mem_univ _⟩ = 3 / 2 ∧
      colSum workedExampleA ⟨2, Finset.mem_univ _⟩ = 13 / 10 ∧
      colSum workedExampleA ⟨3, Finset.mem_univ _⟩ = 9 / 10 ∧
      colSum workedExampleA ⟨4, Finset.mem_univ _⟩ = 1 ∧
      colSum workedExampleA ⟨5, Finset.mem_univ _⟩ = 6 / 5 ∧
      colSum workedExampleA ⟨0, Finset.mem_univ _⟩ -
        workedExampleA ⟨0, Finset.mem_univ _⟩ ⟨0, Finset.mem_univ _⟩ = 3 / 2 ∧
      colSum workedExampleA ⟨1, Finset.mem_univ _⟩ -
        workedExampleA ⟨0, Finset.mem_univ _⟩ ⟨1, Finset.mem_univ _⟩ = 7 / 5 ∧
      colSum workedExampleA ⟨2, Finset.mem_univ _⟩ -
        workedExampleA ⟨0, Finset.mem_univ _⟩ ⟨2, Finset.mem_univ _⟩ = 1 ∧
      colSum workedExampleA ⟨3, Finset.mem_univ _⟩ -
        workedExampleA ⟨0, Finset.mem_univ _⟩ ⟨3, Finset.mem_univ _⟩ = 3 / 4 ∧
      colSum workedExampleA ⟨4, Finset.mem_univ _⟩ -
        workedExampleA ⟨0, Finset.mem_univ _⟩ ⟨4, Finset.mem_univ _⟩ = 9 / 10 ∧
      colSum workedExampleA ⟨5, Finset.mem_univ _⟩ -
        workedExampleA ⟨0, Finset.mem_univ _⟩ ⟨5, Finset.mem_univ _⟩ = 23 / 20 ∧
      colSum workedExampleA' ⟨0, Finset.mem_univ _⟩ = 3 / 2 ∧
      colSum workedExampleA' ⟨1, Finset.mem_univ _⟩ = 7 / 5 ∧
      colSum workedExampleA' ⟨2, Finset.mem_univ _⟩ = 6 / 5 ∧
      colSum workedExampleA' ⟨3, Finset.mem_univ _⟩ = 6 / 5 ∧
      colSum workedExampleA' ⟨4, Finset.mem_univ _⟩ = 6 / 5 ∧
      colSum workedExampleA' ⟨5, Finset.mem_univ _⟩ = 6 / 5 ∧
      (∀ j : workedExampleHypergraph.verts,
        (j : Fin 7) ∈ workedExampleHypergraph.inc 0 →
          (workedExampleA' ⟨0, Finset.mem_univ _⟩ j ≠ 0 → colSum workedExampleA' j = 6 / 5) ∧
          (workedExampleA' ⟨0, Finset.mem_univ _⟩ j = 0 → 6 / 5 ≤ colSum workedExampleA' j) ∧
          workedExampleA' ⟨0, Finset.mem_univ _⟩ j =
            max ((6 : ℝ) / 5 - (colSum workedExampleA j -
              workedExampleA ⟨0, Finset.mem_univ _⟩ j)) 0) ∧
      sMax workedExampleA = 9 / 5 ∧
      sMax workedExampleA' = 3 / 2 ∧
      sMax workedExampleA' < sMax workedExampleA := by
  have hV : workedExampleHypergraph.verts = Finset.univ := rfl
  have hE : workedExampleHypergraph.edges = Finset.univ := rfl
  have hpos : workedExampleHypergraph.HasPosWeights :=
    ofMultiHypergraph_hasPosWeights workedExampleBase
  have hstand : workedExampleHypergraph.IsStanding :=
    isStanding_fin hE (by decide) (by decide)
  have hA : workedExampleHypergraph.IsSupportMatrix workedExampleA := by
    refine isSupportMatrix_ofMulti_entry rfl (fun i j ↦ ?_) (fun i j hj ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [workedExampleEntry] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hj (by decide)) | rfl
    · rw [Fin.sum_univ_seven]; fin_cases i <;> dsimp only [workedExampleEntry] <;> norm_num
  have hA' : workedExampleHypergraph.IsSupportMatrix workedExampleA' := by
    refine isSupportMatrix_ofMulti_entry rfl (fun i j ↦ ?_) (fun i j hj ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [workedExampleEntry'] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hj (by decide)) | rfl
    · rw [Fin.sum_univ_seven]; fin_cases i <;> dsimp only [workedExampleEntry'] <;> norm_num
  have hcolA_fin : ∀ k : Fin 7, (∑ i : Fin 8, workedExampleEntry i k) = match k with
      | 0 => 9 / 5 | 1 => 3 / 2 | 2 => 13 / 10 | 3 => 9 / 10
      | 4 => 1     | 5 => 6 / 5 | 6 => 3 / 10 := fun k ↦ by
    rw [Fin.sum_univ_eight]; fin_cases k <;> dsimp only [workedExampleEntry] <;> norm_num
  have hcolA'_fin : ∀ k : Fin 7, (∑ i : Fin 8, workedExampleEntry' i k) = match k with
      | 0 => 3 / 2 | 1 => 7 / 5 | 2 => 6 / 5 | 3 => 6 / 5
      | 4 => 6 / 5 | 5 => 6 / 5 | 6 => 3 / 10 := fun k ↦ by
    rw [Fin.sum_univ_eight]; fin_cases k <;> dsimp only [workedExampleEntry'] <;> norm_num
  have hcolA : ∀ j : workedExampleHypergraph.verts, colSum workedExampleA j = match j.1 with
      | 0 => 9 / 5 | 1 => 3 / 2 | 2 => 13 / 10 | 3 => 9 / 10
      | 4 => 1     | 5 => 6 / 5 | 6 => 3 / 10 := fun j ↦
    (colSum_of_entry hE workedExampleEntry j).trans (hcolA_fin j.1)
  have hcolA' : ∀ j : workedExampleHypergraph.verts, colSum workedExampleA' j = match j.1 with
      | 0 => 3 / 2 | 1 => 7 / 5 | 2 => 6 / 5 | 3 => 6 / 5
      | 4 => 6 / 5 | 5 => 6 / 5 | 6 => 3 / 10 := fun j ↦
    (colSum_of_entry hE workedExampleEntry' j).trans (hcolA'_fin j.1)
  have hsMaxA : sMax workedExampleA = 9 / 5 :=
    sMax_of_entry_eq hV hE workedExampleEntry (j₀ := 0)
      (fun j ↦ by rw [hcolA_fin j]; fin_cases j <;> norm_num) (hcolA_fin 0)
  have hsMaxA' : sMax workedExampleA' = 3 / 2 :=
    sMax_of_entry_eq hV hE workedExampleEntry' (j₀ := 0)
      (fun j ↦ by rw [hcolA'_fin j]; fin_cases j <;> norm_num) (hcolA'_fin 0)
  refine ⟨hpos, hstand, hA, hA', fun i hi j ↦ ?_, hcolA ⟨0, Finset.mem_univ _⟩,
    hcolA ⟨1, Finset.mem_univ _⟩, hcolA ⟨2, Finset.mem_univ _⟩, hcolA ⟨3, Finset.mem_univ _⟩,
    hcolA ⟨4, Finset.mem_univ _⟩, hcolA ⟨5, Finset.mem_univ _⟩,
    by rw [hcolA ⟨0, Finset.mem_univ _⟩, workedExampleA_apply]; norm_num [workedExampleEntry],
    by rw [hcolA ⟨1, Finset.mem_univ _⟩, workedExampleA_apply]; norm_num [workedExampleEntry],
    by rw [hcolA ⟨2, Finset.mem_univ _⟩, workedExampleA_apply]; norm_num [workedExampleEntry],
    by rw [hcolA ⟨3, Finset.mem_univ _⟩, workedExampleA_apply]; norm_num [workedExampleEntry],
    by rw [hcolA ⟨4, Finset.mem_univ _⟩, workedExampleA_apply]; norm_num [workedExampleEntry],
    by rw [hcolA ⟨5, Finset.mem_univ _⟩, workedExampleA_apply]; norm_num [workedExampleEntry],
    hcolA' ⟨0, Finset.mem_univ _⟩, hcolA' ⟨1, Finset.mem_univ _⟩, hcolA' ⟨2, Finset.mem_univ _⟩,
    hcolA' ⟨3, Finset.mem_univ _⟩, hcolA' ⟨4, Finset.mem_univ _⟩, hcolA' ⟨5, Finset.mem_univ _⟩,
    fun j hj ↦ ?_, hsMaxA, hsMaxA', by norm_num [hsMaxA, hsMaxA']⟩
  · rcases i with ⟨i, _⟩; fin_cases i
    · exact False.elim (hi rfl)
    all_goals rfl
  · rw [hcolA j, hcolA' j, workedExampleA_apply, workedExampleA'_apply]
    rcases j with ⟨j, _⟩
    have hj' : j ∈ workedExampleBase.inc 0 := hj
    fin_cases j
    · exact ⟨fun h ↦ False.elim (h (by dsimp only [workedExampleEntry']; norm_num)),
        fun _ ↦ by norm_num, by dsimp only [workedExampleEntry, workedExampleEntry']; norm_num⟩
    · exact ⟨fun h ↦ False.elim (h (by dsimp only [workedExampleEntry']; norm_num)),
        fun _ ↦ by norm_num, by dsimp only [workedExampleEntry, workedExampleEntry']; norm_num⟩
    all_goals first
      | exact False.elim ((by decide : (6 : Fin 7) ∉ workedExampleBase.inc 0) hj')
      | exact ⟨fun _ ↦ by norm_num,
          fun h ↦ False.elim (by dsimp only [workedExampleEntry'] at h; norm_num at h),
          by dsimp only [workedExampleEntry, workedExampleEntry']; norm_num⟩

end WorkedExample

/-! ### Counterexamples to the Section 3 extraction remark (`main.tex` L299–302) -/

section RemarkCounterexamples

/-- Underlying connected, simple-support multi-hypergraph on `Fin 3` vertices and `Fin 2`
hyperedges (`inc 0 = {0}`, `inc 1 = {0, 1, 2}`). -/
def remarkCounterexampleWeightedBase : MultiHypergraph (Fin 3) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0} | 1 => {0, 1, 2}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Connected `IsStanding`, `HasPosWeights` weighted hypergraph (`w = [1, 1, 1]`, `u = [2, 3]`)
refuting the Section 3 extraction remark (`main.tex` lines 299–302). -/
def remarkCounterexampleWeighted : WeightedHypergraph (Fin 3) (Fin 2) where
  base := remarkCounterexampleWeightedBase
  vWeight := fun _ ↦ 1
  eWeight | 0 => 2 | 1 => 3

/-- Entry function for `remarkCounterexampleWeightedA`. -/
noncomputable def remarkWeightedEntry : Fin 2 → Fin 3 → ℝ
  | 0 => ![2, 0, 0]
  | 1 => ![0, 2, 1]

/-- Optimal support matrix `[[2, 0, 0], [0, 2, 1]]` for `remarkCounterexampleWeighted`, attaining
`sMax = 2` while column `1` (outside the unique densest subhypergraph `{0}`) also attains `2`. -/
noncomputable def remarkCounterexampleWeightedA :
    Matrix remarkCounterexampleWeighted.edges remarkCounterexampleWeighted.verts ℝ :=
  Matrix.of fun i j ↦ remarkWeightedEntry i.1 j.1

/-- **Weighted counterexample to Section 3 Remark (`main.tex` L299–302).**
`remarkCounterexampleWeighted` satisfies `HasPosWeights` and `IsStanding`, has distinct hyperedge
supports, and admits an optimal support matrix `A` (`sMax A = 2 ≤ sMax B` for every `B`), yet
`V' = {0, 1}` and `E' = {0, 1}` fail `IsSubhypergraphPair` and have `pairAlpha V' E' = 5 / 2 > 2`.
-/
theorem remarkCounterexampleWeighted_spec :
    remarkCounterexampleWeighted.HasPosWeights ∧
      remarkCounterexampleWeighted.IsStanding ∧
      (∀ i₁ i₂, remarkCounterexampleWeighted.inc i₁ = remarkCounterexampleWeighted.inc i₂ →
        i₁ = i₂) ∧
      remarkCounterexampleWeighted.IsSupportMatrix remarkCounterexampleWeightedA ∧
      sMax remarkCounterexampleWeightedA = 2 ∧
      (∀ B, remarkCounterexampleWeighted.IsSupportMatrix B →
        sMax remarkCounterexampleWeightedA ≤ sMax B) ∧
      maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA = {0, 1} ∧
      incidentNonzeroEdges remarkCounterexampleWeighted remarkCounterexampleWeightedA
        (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA) = {0, 1} ∧
      ¬ remarkCounterexampleWeighted.IsSubhypergraphPair
        (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA)
        (incidentNonzeroEdges remarkCounterexampleWeighted remarkCounterexampleWeightedA
          (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA)) ∧
      remarkCounterexampleWeighted.pairAlpha
        (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA)
        (incidentNonzeroEdges remarkCounterexampleWeighted remarkCounterexampleWeightedA
          (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA)) = 5 / 2 := by
  have hV : remarkCounterexampleWeighted.verts = Finset.univ := rfl
  have hE : remarkCounterexampleWeighted.edges = Finset.univ := rfl
  have hpos : remarkCounterexampleWeighted.HasPosWeights :=
    ⟨fun _ _ ↦ by norm_num [remarkCounterexampleWeighted],
     fun e _ ↦ by fin_cases e <;> norm_num [remarkCounterexampleWeighted]⟩
  have hstand : remarkCounterexampleWeighted.IsStanding :=
    isStanding_fin hE (by decide) (by decide)
  have hA : remarkCounterexampleWeighted.IsSupportMatrix remarkCounterexampleWeightedA := by
    refine isSupportMatrix_of_entry hV (fun i j ↦ ?_) (fun i j hj ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [remarkWeightedEntry] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hj (by decide)) | rfl
    · rw [Fin.sum_univ_three]
      fin_cases i <;> dsimp only [remarkWeightedEntry] <;> norm_num [remarkCounterexampleWeighted]
  have hcol_fin : ∀ k : Fin 3, (∑ i : Fin 2, remarkWeightedEntry i k) = match k with
      | 0 => 2 | 1 => 2 | 2 => 1 := fun k ↦ by
    rw [Fin.sum_univ_two]; fin_cases k <;> dsimp only [remarkWeightedEntry] <;> norm_num
  have hcol : ∀ j : remarkCounterexampleWeighted.verts,
      colSum remarkCounterexampleWeightedA j = match j.1 with | 0 => 2 | 1 => 2 | 2 => 1 :=
    fun j ↦ (colSum_of_entry hE remarkWeightedEntry j).trans (hcol_fin j.1)
  have hsMax : sMax remarkCounterexampleWeightedA = 2 :=
    sMax_of_entry_eq hV hE remarkWeightedEntry (j₀ := 0)
      (fun j ↦ by rw [hcol_fin j]; fin_cases j <;> norm_num) (hcol_fin 0)
  have hsub0 : remarkCounterexampleWeighted.IsSubhypergraphPair
      ({0} : Finset (Fin 3)) ({0} : Finset (Fin 2)) :=
    ⟨Finset.subset_univ _, Finset.subset_univ _,
     fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide⟩
  have hpalpha0 : remarkCounterexampleWeighted.pairAlpha
      ({0} : Finset (Fin 3)) ({0} : Finset (Fin 2)) = 2 := by
    rw [pairAlpha_def, wtE_def, wtV_def, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [remarkCounterexampleWeighted]
  have hopt : ∀ B, remarkCounterexampleWeighted.IsSupportMatrix B →
      sMax remarkCounterexampleWeightedA ≤ sMax B := fun B hB ↦ by
    rw [hsMax, ← hpalpha0]
    exact pairAlpha_le_sMax_of_isSupportMatrix hpos hB hsub0 ⟨0, Finset.mem_singleton_self _⟩
  have hV' : maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA =
      ({0, 1} : Finset (Fin 3)) := by
    ext v; rw [mem_maxColSumVerts_iff, hsMax]
    refine ⟨fun ⟨hv, hcv⟩ ↦ ?_, fun hv ↦ ⟨Finset.mem_univ v, ?_⟩⟩
    · rw [hcol ⟨v, hv⟩] at hcv
      fin_cases v <;> first | decide | norm_num at hcv
    · rw [hcol ⟨v, Finset.mem_univ v⟩]
      fin_cases v <;>
        first | exact False.elim ((by decide : _ ∉ ({0, 1} : Finset (Fin 3))) hv) | norm_num
  have hE' : incidentNonzeroEdges remarkCounterexampleWeighted remarkCounterexampleWeightedA
      (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA) =
      ({0, 1} : Finset (Fin 2)) := by
    rw [hV']; ext e; rw [mem_incidentNonzeroEdges_iff]
    refine ⟨fun _ ↦ by fin_cases e <;> decide, fun _ ↦ ?_⟩
    fin_cases e
    · exact ⟨Finset.mem_univ _, 0, by decide, Finset.mem_univ _, by
        dsimp only [remarkCounterexampleWeightedA, Matrix.of_apply, remarkWeightedEntry]; norm_num⟩
    · exact ⟨Finset.mem_univ _, 1, by decide, Finset.mem_univ _, by
        dsimp only [remarkCounterexampleWeightedA, Matrix.of_apply, remarkWeightedEntry]; norm_num⟩
  have hnot_sub : ¬ remarkCounterexampleWeighted.IsSubhypergraphPair
      (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA)
      (incidentNonzeroEdges remarkCounterexampleWeighted remarkCounterexampleWeightedA
        (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA)) := by
    rw [hE', hV']; intro hsub
    have h2 := hsub.2.2 1 (by decide) (by decide : (2 : Fin 3) ∈ remarkCounterexampleWeighted.inc 1)
    revert h2; decide
  have hpalpha' : remarkCounterexampleWeighted.pairAlpha
      (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA)
      (incidentNonzeroEdges remarkCounterexampleWeighted remarkCounterexampleWeightedA
        (maxColSumVerts remarkCounterexampleWeighted remarkCounterexampleWeightedA)) = 5 / 2 := by
    rw [hE', hV', pairAlpha_def, wtE_def, wtV_def,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [remarkCounterexampleWeighted]
  refine ⟨hpos, hstand, fun i₁ i₂ hinc ↦ ?_, hA, hsMax, hopt, hV', hE', hnot_sub, hpalpha'⟩
  fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact False.elim ((by decide : _ ≠ _) hinc)

/-- Underlying connected, simple-support multi-hypergraph on `Fin 4` vertices and `Fin 5`
hyperedges (`{0,1}`, `{0}`, `{1}`, `{0,2,3}`, `{1,2,3}`). -/
def remarkCounterexampleUnweightedBase : MultiHypergraph (Fin 4) (Fin 5) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {0} | 2 => {1} | 3 => {0, 2, 3} | 4 => {1, 2, 3}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Unweighted connected simple-support hypergraph (`w_j = 1`, `u_i = 1`) refuting the Section 3
extraction remark (`main.tex` lines 299–302). -/
def remarkCounterexampleUnweighted : WeightedHypergraph (Fin 4) (Fin 5) :=
  ofMultiHypergraph remarkCounterexampleUnweightedBase

/-- Definitional unfolding of `remarkCounterexampleUnweighted`. -/
lemma remarkCounterexampleUnweighted_def :
    remarkCounterexampleUnweighted = ofMultiHypergraph remarkCounterexampleUnweightedBase := rfl

/-- Entry function for `remarkCounterexampleUnweightedA`. -/
noncomputable def remarkUnweightedEntry : Fin 5 → Fin 4 → ℝ
  | 0 => ![1 / 2, 1 / 2, 0, 0]
  | 1 => ![1, 0, 0, 0]
  | 2 => ![0, 1, 0, 0]
  | 3 => ![0, 0, 1, 0]
  | 4 => ![0, 0, 1 / 2, 1 / 2]

/-- Optimal support matrix for `remarkCounterexampleUnweighted` with column sums
`[3/2, 3/2, 3/2, 1/2]` (`sMax = 3/2`), where vertex `2` outside `V_{α₁} = {0, 1}` also attains
`3/2`. -/
noncomputable def remarkCounterexampleUnweightedA :
    Matrix remarkCounterexampleUnweighted.edges remarkCounterexampleUnweighted.verts ℝ :=
  Matrix.of fun i j ↦ remarkUnweightedEntry i.1 j.1

/-- **Unweighted connected simple-support counterexample to Section 3 Remark
(`main.tex` L299–302).** `remarkCounterexampleUnweighted` has unit weights `w = 1`, `u = 1`,
satisfies `HasPosWeights` and `IsStanding`, has pairwise distinct hyperedge supports, and admits an
optimal support matrix `A` with `sMax A = 3 / 2`, yet `V' = {0, 1, 2}` and `E' = Finset.univ` fail
`IsSubhypergraphPair` and yield `pairAlpha V' E' = 5 / 3 > 3 / 2`. -/
theorem remarkCounterexampleUnweighted_spec :
    remarkCounterexampleUnweighted.HasPosWeights ∧
      remarkCounterexampleUnweighted.IsStanding ∧
      (∀ i₁ i₂, remarkCounterexampleUnweighted.inc i₁ = remarkCounterexampleUnweighted.inc i₂ →
        i₁ = i₂) ∧
      remarkCounterexampleUnweighted.IsSupportMatrix remarkCounterexampleUnweightedA ∧
      sMax remarkCounterexampleUnweightedA = 3 / 2 ∧
      (∀ B, remarkCounterexampleUnweighted.IsSupportMatrix B →
        sMax remarkCounterexampleUnweightedA ≤ sMax B) ∧
      maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA = {0, 1, 2} ∧
      incidentNonzeroEdges remarkCounterexampleUnweighted remarkCounterexampleUnweightedA
        (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA) =
        Finset.univ ∧
      ¬ remarkCounterexampleUnweighted.IsSubhypergraphPair
        (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA)
        (incidentNonzeroEdges remarkCounterexampleUnweighted remarkCounterexampleUnweightedA
          (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA)) ∧
      remarkCounterexampleUnweighted.pairAlpha
        (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA)
        (incidentNonzeroEdges remarkCounterexampleUnweighted remarkCounterexampleUnweightedA
          (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA)) =
        5 / 3 := by
  have hV : remarkCounterexampleUnweighted.verts = Finset.univ := rfl
  have hE : remarkCounterexampleUnweighted.edges = Finset.univ := rfl
  have hpos : remarkCounterexampleUnweighted.HasPosWeights :=
    ofMultiHypergraph_hasPosWeights remarkCounterexampleUnweightedBase
  have hstand : remarkCounterexampleUnweighted.IsStanding :=
    isStanding_fin hE (by decide) (by decide)
  have hA : remarkCounterexampleUnweighted.IsSupportMatrix remarkCounterexampleUnweightedA := by
    refine isSupportMatrix_ofMulti_entry rfl (fun i j ↦ ?_) (fun i j hj ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [remarkUnweightedEntry] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hj (by decide)) | rfl
    · rw [Fin.sum_univ_four]; fin_cases i <;> dsimp only [remarkUnweightedEntry] <;> norm_num
  have hcol_fin : ∀ k : Fin 4, (∑ i : Fin 5, remarkUnweightedEntry i k) = match k with
      | 0 => 3 / 2 | 1 => 3 / 2 | 2 => 3 / 2 | 3 => 1 / 2 := fun k ↦ by
    rw [Fin.sum_univ_five]; fin_cases k <;> dsimp only [remarkUnweightedEntry] <;> norm_num
  have hcol : ∀ j : remarkCounterexampleUnweighted.verts,
      colSum remarkCounterexampleUnweightedA j = match j.1 with
        | 0 => 3 / 2 | 1 => 3 / 2 | 2 => 3 / 2 | 3 => 1 / 2 :=
    fun j ↦ (colSum_of_entry hE remarkUnweightedEntry j).trans (hcol_fin j.1)
  have hsMax : sMax remarkCounterexampleUnweightedA = 3 / 2 :=
    sMax_of_entry_eq hV hE remarkUnweightedEntry (j₀ := 0)
      (fun j ↦ by rw [hcol_fin j]; fin_cases j <;> norm_num) (hcol_fin 0)
  have hsub0 : remarkCounterexampleUnweighted.IsSubhypergraphPair
      ({0, 1} : Finset (Fin 4)) ({0, 1, 2} : Finset (Fin 5)) :=
    ⟨Finset.subset_univ _, Finset.subset_univ _,
     fun e he ↦ by fin_cases e <;> first | exact False.elim ((by decide : _ ∉ _) he) | decide⟩
  have hpalpha0 : remarkCounterexampleUnweighted.pairAlpha
      ({0, 1} : Finset (Fin 4)) ({0, 1, 2} : Finset (Fin 5)) = 3 / 2 := by
    rw [remarkCounterexampleUnweighted_def, ofMultiHypergraph_pairAlpha,
      show #({0, 1, 2} : Finset (Fin 5)) = 3 from by decide,
      show #({0, 1} : Finset (Fin 4)) = 2 from by decide]
    norm_num
  have hopt : ∀ B, remarkCounterexampleUnweighted.IsSupportMatrix B →
      sMax remarkCounterexampleUnweightedA ≤ sMax B := fun B hB ↦ by
    rw [hsMax, ← hpalpha0]
    exact pairAlpha_le_sMax_of_isSupportMatrix hpos hB hsub0 ⟨0, by decide⟩
  have hV' : maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA =
      ({0, 1, 2} : Finset (Fin 4)) := by
    ext v; rw [mem_maxColSumVerts_iff, hsMax]
    refine ⟨fun ⟨hv, hcv⟩ ↦ ?_, fun hv ↦ ⟨Finset.mem_univ v, ?_⟩⟩
    · rw [hcol ⟨v, hv⟩] at hcv
      fin_cases v <;> first | decide | norm_num at hcv
    · rw [hcol ⟨v, Finset.mem_univ v⟩]
      fin_cases v <;>
        first | exact False.elim ((by decide : _ ∉ ({0, 1, 2} : Finset (Fin 4))) hv) | norm_num
  have hE' : incidentNonzeroEdges remarkCounterexampleUnweighted remarkCounterexampleUnweightedA
      (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA) =
      (Finset.univ : Finset (Fin 5)) := by
    rw [hV']; ext e; rw [mem_incidentNonzeroEdges_iff]
    refine ⟨fun _ ↦ Finset.mem_univ e, fun _ ↦ ?_⟩
    fin_cases e <;> first
      | (refine ⟨Finset.mem_univ _, 0, by decide, Finset.mem_univ _, ?_⟩
         dsimp only [remarkCounterexampleUnweightedA, Matrix.of_apply, remarkUnweightedEntry]
         norm_num; done)
      | (refine ⟨Finset.mem_univ _, 1, by decide, Finset.mem_univ _, ?_⟩
         dsimp only [remarkCounterexampleUnweightedA, Matrix.of_apply, remarkUnweightedEntry]
         norm_num; done)
      | (refine ⟨Finset.mem_univ _, 2, by decide, Finset.mem_univ _, ?_⟩
         dsimp only [remarkCounterexampleUnweightedA, Matrix.of_apply, remarkUnweightedEntry]
         norm_num)
  have hnot_sub : ¬ remarkCounterexampleUnweighted.IsSubhypergraphPair
      (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA)
      (incidentNonzeroEdges remarkCounterexampleUnweighted remarkCounterexampleUnweightedA
        (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA)) := by
    rw [hE', hV']; intro hsub
    have h3 := hsub.2.2 3 (Finset.mem_univ _)
      (by decide : (3 : Fin 4) ∈ remarkCounterexampleUnweighted.inc 3)
    revert h3; decide
  have hpalpha' : remarkCounterexampleUnweighted.pairAlpha
      (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA)
      (incidentNonzeroEdges remarkCounterexampleUnweighted remarkCounterexampleUnweightedA
        (maxColSumVerts remarkCounterexampleUnweighted remarkCounterexampleUnweightedA)) =
      5 / 3 := by
    rw [hE', hV', remarkCounterexampleUnweighted_def, ofMultiHypergraph_pairAlpha,
      show #(Finset.univ : Finset (Fin 5)) = 5 from by decide,
      show #({0, 1, 2} : Finset (Fin 4)) = 3 from by decide]
    norm_num
  refine ⟨hpos, hstand, fun i₁ i₂ hinc ↦ ?_, hA, hsMax, hopt, hV', hE', hnot_sub, hpalpha'⟩
  fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact False.elim ((by decide : _ ≠ _) hinc)

end RemarkCounterexamples

/-! ### Sharpness benchmarks for Step 1 (`sMax` monotonicity) and Lemma `\label{density}`(c) -/

section Sharpness

/-- Three-edge unweighted path multi-hypergraph `{0, 1}`, `{1, 2}`, `{2, 3}` on `Fin 4` vertices.
-/
def step1NonStrictBase : MultiHypergraph (Fin 4) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {1, 2} | 2 => {2, 3}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Unweighted hypergraph on `step1NonStrictBase` illustrating non-strict `sMax` decrease under
Step 1 row equalization. -/
def step1NonStrictHypergraph : WeightedHypergraph (Fin 4) (Fin 3) :=
  ofMultiHypergraph step1NonStrictBase

/-- Entry function for `step1NonStrictA0`. -/
noncomputable def step1A0Entry : Fin 3 → Fin 4 → ℝ
  | 0 => ![1, 0, 0, 0] | 1 => ![0, 1, 0, 0] | 2 => ![0, 0, 1, 0]

/-- Non-optimal support matrix `[[1,0,0,0],[0,1,0,0],[0,0,1,0]]` with `sMax = 1` where rows `0`
and `1` are already equalized. -/
noncomputable def step1NonStrictA0 :
    Matrix step1NonStrictHypergraph.edges step1NonStrictHypergraph.verts ℝ :=
  Matrix.of fun i j ↦ step1A0Entry i.1 j.1

/-- Entry function for `step1NonStrictA1`. -/
noncomputable def step1A1Entry : Fin 3 → Fin 4 → ℝ
  | 0 => ![1, 0, 0, 0] | 1 => ![0, 1, 0, 0] | 2 => ![0, 0, 1 / 2, 1 / 2]

/-- Result of equalizing row `2` of `step1NonStrictA0` (after sweeping already-equalized rows `0`
and `1`): `[[1,0,0,0],[0,1,0,0],[0,0,1/2,1/2]]`, which still has `sMax = 1`. -/
noncomputable def step1NonStrictA1 :
    Matrix step1NonStrictHypergraph.edges step1NonStrictHypergraph.verts ℝ :=
  Matrix.of fun i j ↦ step1A1Entry i.1 j.1

/-- Entry function for `step1NonStrictOptA`. -/
noncomputable def step1OptEntry : Fin 3 → Fin 4 → ℝ
  | 0 => ![3 / 4, 1 / 4, 0, 0]
  | 1 => ![0, 1 / 2, 1 / 2, 0]
  | 2 => ![0, 0, 1 / 4, 3 / 4]

/-- Optimal support matrix `[[3/4,1/4,0,0],[0,1/2,1/2,0],[0,0,1/4,3/4]]` with `sMax = 3/4`. -/
noncomputable def step1NonStrictOptA :
    Matrix step1NonStrictHypergraph.edges step1NonStrictHypergraph.verts ℝ :=
  Matrix.of fun i j ↦ step1OptEntry i.1 j.1

/-- **Sharpness of `sMax` decrease in Step 1 (`main.tex` L604, L857).**
On `step1NonStrictHypergraph`, `step1NonStrictA0` is strictly non-optimal (`sMax OptA = 3/4 < 1`),
rows `0` and `1` already satisfy the Row Equalization conditions (with `\tilde{s} = 1`), and
equalizing row `2` yields a strictly different support matrix `step1NonStrictA1 ≠ step1NonStrictA0`
satisfying row equalization on row `2` (with `\tilde{s} = 1/2`), yet `sMax A1 = sMax A0 = 1`. -/
theorem step1_non_strict_decrease_spec :
    step1NonStrictHypergraph.HasPosWeights ∧
      step1NonStrictHypergraph.IsStanding ∧
      step1NonStrictHypergraph.IsSupportMatrix step1NonStrictA0 ∧
      step1NonStrictHypergraph.IsSupportMatrix step1NonStrictA1 ∧
      step1NonStrictHypergraph.IsSupportMatrix step1NonStrictOptA ∧
      step1NonStrictA1 ≠ step1NonStrictA0 ∧
      (∀ j : step1NonStrictHypergraph.verts,
        (j : Fin 4) ∈ step1NonStrictHypergraph.inc 0 →
          (step1NonStrictA0 ⟨0, Finset.mem_univ _⟩ j ≠ 0 → colSum step1NonStrictA0 j = 1) ∧
          (step1NonStrictA0 ⟨0, Finset.mem_univ _⟩ j = 0 → 1 ≤ colSum step1NonStrictA0 j)) ∧
      (∀ j : step1NonStrictHypergraph.verts,
        (j : Fin 4) ∈ step1NonStrictHypergraph.inc 1 →
          (step1NonStrictA0 ⟨1, Finset.mem_univ _⟩ j ≠ 0 → colSum step1NonStrictA0 j = 1) ∧
          (step1NonStrictA0 ⟨1, Finset.mem_univ _⟩ j = 0 → 1 ≤ colSum step1NonStrictA0 j)) ∧
      (∀ j : step1NonStrictHypergraph.verts,
        (j : Fin 4) ∈ step1NonStrictHypergraph.inc 2 →
          (step1NonStrictA1 ⟨2, Finset.mem_univ _⟩ j ≠ 0 → colSum step1NonStrictA1 j = 1 / 2) ∧
          (step1NonStrictA1 ⟨2, Finset.mem_univ _⟩ j = 0 → 1 / 2 ≤ colSum step1NonStrictA1 j)) ∧
      sMax step1NonStrictOptA = 3 / 4 ∧
      sMax step1NonStrictA0 = 1 ∧
      sMax step1NonStrictA1 = 1 ∧
      sMax step1NonStrictOptA < sMax step1NonStrictA0 ∧
      sMax step1NonStrictA1 = sMax step1NonStrictA0 := by
  have hV : step1NonStrictHypergraph.verts = Finset.univ := rfl
  have hE : step1NonStrictHypergraph.edges = Finset.univ := rfl
  have hpos : step1NonStrictHypergraph.HasPosWeights :=
    ofMultiHypergraph_hasPosWeights step1NonStrictBase
  have hstand : step1NonStrictHypergraph.IsStanding :=
    isStanding_fin hE (by decide) (by decide)
  have hA0 : step1NonStrictHypergraph.IsSupportMatrix step1NonStrictA0 := by
    refine isSupportMatrix_ofMulti_entry rfl (fun i j ↦ ?_) (fun i j hj ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [step1A0Entry] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hj (by decide)) | rfl
    · rw [Fin.sum_univ_four]; fin_cases i <;> dsimp only [step1A0Entry] <;> norm_num
  have hA1 : step1NonStrictHypergraph.IsSupportMatrix step1NonStrictA1 := by
    refine isSupportMatrix_ofMulti_entry rfl (fun i j ↦ ?_) (fun i j hj ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [step1A1Entry] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hj (by decide)) | rfl
    · rw [Fin.sum_univ_four]; fin_cases i <;> dsimp only [step1A1Entry] <;> norm_num
  have hOpt : step1NonStrictHypergraph.IsSupportMatrix step1NonStrictOptA := by
    refine isSupportMatrix_ofMulti_entry rfl (fun i j ↦ ?_) (fun i j hj ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [step1OptEntry] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hj (by decide)) | rfl
    · rw [Fin.sum_univ_four]; fin_cases i <;> dsimp only [step1OptEntry] <;> norm_num
  have hcol0_fin : ∀ k : Fin 4, (∑ i : Fin 3, step1A0Entry i k) = match k with
      | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 := fun k ↦ by
    rw [Fin.sum_univ_three]; fin_cases k <;> dsimp only [step1A0Entry] <;> norm_num
  have hcol1_fin : ∀ k : Fin 4, (∑ i : Fin 3, step1A1Entry i k) = match k with
      | 0 => 1 | 1 => 1 | 2 => 1 / 2 | 3 => 1 / 2 := fun k ↦ by
    rw [Fin.sum_univ_three]; fin_cases k <;> dsimp only [step1A1Entry] <;> norm_num
  have hcolOpt_fin : ∀ k : Fin 4, (∑ i : Fin 3, step1OptEntry i k) = 3 / 4 := fun k ↦ by
    rw [Fin.sum_univ_three]; fin_cases k <;> dsimp only [step1OptEntry] <;> norm_num
  have hcol0 : ∀ j : step1NonStrictHypergraph.verts, colSum step1NonStrictA0 j = match j.1 with
      | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 :=
    fun j ↦ (colSum_of_entry hE step1A0Entry j).trans (hcol0_fin j.1)
  have hcol1 : ∀ j : step1NonStrictHypergraph.verts, colSum step1NonStrictA1 j = match j.1 with
      | 0 => 1 | 1 => 1 | 2 => 1 / 2 | 3 => 1 / 2 :=
    fun j ↦ (colSum_of_entry hE step1A1Entry j).trans (hcol1_fin j.1)
  have hs0 : sMax step1NonStrictA0 = 1 :=
    sMax_of_entry_eq hV hE step1A0Entry (j₀ := 0)
      (fun j ↦ by rw [hcol0_fin j]; fin_cases j <;> norm_num) (hcol0_fin 0)
  have hs1 : sMax step1NonStrictA1 = 1 :=
    sMax_of_entry_eq hV hE step1A1Entry (j₀ := 0)
      (fun j ↦ by rw [hcol1_fin j]; fin_cases j <;> norm_num) (hcol1_fin 0)
  have hsOpt : sMax step1NonStrictOptA = 3 / 4 :=
    sMax_of_entry_eq hV hE step1OptEntry (j₀ := 0)
      (fun j ↦ (hcolOpt_fin j).le) (hcolOpt_fin 0)
  have hne_mat : step1NonStrictA1 ≠ step1NonStrictA0 := fun h ↦ by
    have he := congrFun (congrFun h ⟨2, Finset.mem_univ _⟩) ⟨2, Finset.mem_univ _⟩
    dsimp only [step1NonStrictA1, step1NonStrictA0, Matrix.of_apply, step1A1Entry, step1A0Entry]
      at he
    norm_num at he
  refine ⟨hpos, hstand, hA0, hA1, hOpt, hne_mat, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
    hsOpt, hs0, hs1, by linarith, by rw [hs1, hs0]⟩
  · rcases j with ⟨j, _⟩; rw [hcol0 ⟨j, _⟩]
    fin_cases j
    · exact ⟨fun _ ↦ rfl, fun h ↦ by
        dsimp only [step1NonStrictA0, Matrix.of_apply, step1A0Entry] at h; norm_num at h⟩
    · exact ⟨fun h ↦ by
        dsimp only [step1NonStrictA0, Matrix.of_apply, step1A0Entry] at h; norm_num at h,
        fun _ ↦ le_rfl⟩
    · exact False.elim ((by decide : (2 : Fin 4) ∉ step1NonStrictBase.inc 0) hj)
    · exact False.elim ((by decide : (3 : Fin 4) ∉ step1NonStrictBase.inc 0) hj)
  · rcases j with ⟨j, _⟩; rw [hcol0 ⟨j, _⟩]
    fin_cases j
    · exact False.elim ((by decide : (0 : Fin 4) ∉ step1NonStrictBase.inc 1) hj)
    · exact ⟨fun _ ↦ rfl, fun h ↦ by
        dsimp only [step1NonStrictA0, Matrix.of_apply, step1A0Entry] at h; norm_num at h⟩
    · exact ⟨fun h ↦ by
        dsimp only [step1NonStrictA0, Matrix.of_apply, step1A0Entry] at h; norm_num at h,
        fun _ ↦ le_rfl⟩
    · exact False.elim ((by decide : (3 : Fin 4) ∉ step1NonStrictBase.inc 1) hj)
  · rcases j with ⟨j, _⟩; rw [hcol1 ⟨j, _⟩]
    fin_cases j
    · exact False.elim ((by decide : (0 : Fin 4) ∉ step1NonStrictBase.inc 2) hj)
    · exact False.elim ((by decide : (1 : Fin 4) ∉ step1NonStrictBase.inc 2) hj)
    · exact ⟨fun _ ↦ rfl, fun h ↦ by
        dsimp only [step1NonStrictA1, Matrix.of_apply, step1A1Entry] at h; norm_num at h⟩
    · exact ⟨fun _ ↦ rfl, fun h ↦ by
        dsimp only [step1NonStrictA1, Matrix.of_apply, step1A1Entry] at h; norm_num at h⟩

/-- Multi-hypergraph on `Fin 1` vertex and `Fin 2` edges (`inc 0 = {0}`, `inc 1 = ∅`), violating
the standing nonempty-support assumption. -/
def emptySupportSharpnessBase : MultiHypergraph (Fin 1) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0} | 1 => ∅
  inc_subset_verts e _ := match e with
    | 0 => Finset.subset_univ _
    | 1 => Finset.empty_subset _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Unweighted hypergraph on `emptySupportSharpnessBase` witnessing sharpness of the nonempty
hyperedge support hypothesis in `dual_pairAlpha_le_inv_of_forall_le`. -/
def emptySupportSharpnessHypergraph : WeightedHypergraph (Fin 1) (Fin 2) :=
  ofMultiHypergraph emptySupportSharpnessBase

/-- Definitional unfolding of `emptySupportSharpnessHypergraph`. -/
lemma emptySupportSharpnessHypergraph_def :
    emptySupportSharpnessHypergraph = ofMultiHypergraph emptySupportSharpnessBase := rfl

/-- **Sharpness of nonempty hyperedge supports in Lemma `\label{density}`(c).**
`emptySupportSharpnessHypergraph` satisfies `HasPosWeights` and has no subhypergraph exceeding
`H.alpha = 2`, yet omits `IsStanding` (`inc 1 = ∅`) and admits the dual subhypergraph `({0}, {0})`
of density `1 > 1/2 = (H.alpha)⁻¹`. -/
theorem emptySupport_dual_sharpness_spec :
    emptySupportSharpnessHypergraph.HasPosWeights ∧
      ¬ emptySupportSharpnessHypergraph.IsStanding ∧
      emptySupportSharpnessHypergraph.alpha = 2 ∧
      (∀ V' E', emptySupportSharpnessHypergraph.IsSubhypergraphPair V' E' → V'.Nonempty →
        emptySupportSharpnessHypergraph.pairAlpha V' E' ≤ emptySupportSharpnessHypergraph.alpha) ∧
      emptySupportSharpnessHypergraph.dual.IsSubhypergraphPair
        ({0} : Finset (Fin 2)) ({0} : Finset (Fin 1)) ∧
      ({0} : Finset (Fin 2)).Nonempty ∧
      (emptySupportSharpnessHypergraph.alpha)⁻¹ <
        emptySupportSharpnessHypergraph.dual.pairAlpha
          ({0} : Finset (Fin 2)) ({0} : Finset (Fin 1)) := by
  have hpos : emptySupportSharpnessHypergraph.HasPosWeights :=
    ofMultiHypergraph_hasPosWeights emptySupportSharpnessBase
  have hnot_stand : ¬ emptySupportSharpnessHypergraph.IsStanding := fun hs ↦ by
    obtain ⟨v, hv⟩ := hs.inc_nonempty (Finset.mem_univ (1 : Fin 2))
    exact Finset.notMem_empty v hv
  have halpha : emptySupportSharpnessHypergraph.alpha = 2 := by
    rw [emptySupportSharpnessHypergraph_def, ofMultiHypergraph_alpha,
      show #emptySupportSharpnessBase.edges = 2 from by decide,
      show #emptySupportSharpnessBase.verts = 1 from by decide]
    norm_num
  have hmax : ∀ V' E', emptySupportSharpnessHypergraph.IsSubhypergraphPair V' E' → V'.Nonempty →
      emptySupportSharpnessHypergraph.pairAlpha V' E' ≤ emptySupportSharpnessHypergraph.alpha := by
    intro V' E' _ hne
    have hV' : V' = Finset.univ := by
      ext x; rw [Subsingleton.elim x 0]
      refine iff_of_true ?_ (Finset.mem_univ _)
      obtain ⟨y, hy⟩ := hne; rwa [Subsingleton.elim y 0] at hy
    have hcardE : #E' ≤ 2 := (Finset.card_le_univ E').trans_eq (by decide)
    rw [halpha, emptySupportSharpnessHypergraph_def, ofMultiHypergraph_pairAlpha, hV',
      show #(Finset.univ : Finset (Fin 1)) = 1 from by decide]
    have hle : (#E' : ℝ) ≤ 2 := by exact_mod_cast hcardE
    linarith
  have hdual_sub : emptySupportSharpnessHypergraph.dual.IsSubhypergraphPair
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 1)) := by
    refine ⟨Finset.subset_univ _, Finset.subset_univ _, fun v hv ↦ ?_⟩
    rw [Finset.mem_singleton.mp hv, dual_inc]
    intro e he; rw [mem_incEdges_iff] at he
    fin_cases e
    · exact Finset.mem_singleton_self _
    · exact False.elim ((by decide : (0 : Fin 1) ∉ emptySupportSharpnessBase.inc 1) he.2)
  have hdual_alpha : emptySupportSharpnessHypergraph.dual.pairAlpha
      ({0} : Finset (Fin 2)) ({0} : Finset (Fin 1)) = 1 := by
    rw [pairAlpha_dual, emptySupportSharpnessHypergraph_def, ofMultiHypergraph_pairAlpha,
      show #({0} : Finset (Fin 2)) = 1 from by decide,
      show #({0} : Finset (Fin 1)) = 1 from by decide]
    norm_num
  refine ⟨hpos, hnot_stand, halpha, hmax, hdual_sub, ⟨0, Finset.mem_singleton_self _⟩, ?_⟩
  rw [halpha, hdual_alpha]; norm_num

end Sharpness

/-! ### Intended-domain non-vacuity witnesses (weighted 2-level & unweighted 3-level) -/

section SpectralWitnesses

/-- Underlying non-uniform multi-hypergraph on `Fin 4` vertices and `Fin 4` edges with distinct
hyperedge supports `{0,1}`, `{0,1,2}`, `{2,3}`, and `{1,2,3}`. -/
def twoLevelWeightedBase : MultiHypergraph (Fin 4) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {0, 1, 2} | 2 => {2, 3} | 3 => {1, 2, 3}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Weighted hypergraph on `twoLevelWeightedBase` (`w = [1, 2, 1, 3]`, `u = [6, 1, 3, 1]`) with
two spectral factors `({0, 1}, {0})` (`α₁ = 2`) and `({2, 3}, {1, 2, 3})` (`α₂ = 5/4`). -/
def twoLevelWeightedHypergraph : WeightedHypergraph (Fin 4) (Fin 4) where
  base := twoLevelWeightedBase
  vWeight | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 3
  eWeight | 0 => 6 | 1 => 1 | 2 => 3 | 3 => 1

/-- Entry function for `twoLevelWeightedA`. -/
noncomputable def twoLevelWeightedEntry : Fin 4 → Fin 4 → ℝ
  | 0 => ![2, 2, 0, 0]
  | 1 => ![0, 0, 1, 0]
  | 2 => ![0, 0, 0, 1]
  | 3 => ![0, 0, 1 / 4, 1 / 4]

/-- Block-decomposed optimal support matrix for `twoLevelWeightedHypergraph` with column sums
`[2, 2, 5/4, 5/4]`. -/
noncomputable def twoLevelWeightedA :
    Matrix twoLevelWeightedHypergraph.edges twoLevelWeightedHypergraph.verts ℝ :=
  Matrix.of fun i j ↦ twoLevelWeightedEntry i.1 j.1

/-- Support matrix on the quotient restriction
`twoLevelWeightedHypergraph.restrict {2, 3} {1, 2, 3}` with all column sums equal to `α₂ = 5 / 4`.
-/
noncomputable def twoLevelWeightedQuotA :
    Matrix (twoLevelWeightedHypergraph.restrict ({2, 3} : Finset (Fin 4))
      ({1, 2, 3} : Finset (Fin 4))).edges
      (twoLevelWeightedHypergraph.restrict ({2, 3} : Finset (Fin 4))
        ({1, 2, 3} : Finset (Fin 4))).verts ℝ :=
  Matrix.of fun i j ↦ twoLevelWeightedEntry i.1 j.1

/-- **Weighted 2-level spectral witness specification.** Verifies `HasPosWeights`, `IsStanding`,
total density `11 / 7`, subhypergraph factor `({0, 1}, {0})` of maximum density `α₁ = 2`, quotient
factor `({2, 3}, {1, 2, 3})` whose restriction satisfies `HasPosWeights` and `IsStanding` and has
maximum density `α₂ = 5 / 4 < 2`, optimal block-decomposed support matrix `twoLevelWeightedA`, and
dual densities `4 / 5 > 1 / 2 > 0`. -/
theorem twoLevelWeightedWitness_spec :
    twoLevelWeightedHypergraph.HasPosWeights ∧
      twoLevelWeightedHypergraph.IsStanding ∧
      twoLevelWeightedHypergraph.alpha = 11 / 7 ∧
      twoLevelWeightedHypergraph.IsSubhypergraphPair ({0, 1} : Finset (Fin 4)) {0} ∧
      twoLevelWeightedHypergraph.pairAlpha ({0, 1} : Finset (Fin 4)) {0} = 2 ∧
      twoLevelWeightedHypergraph.IsQuotientPair ({2, 3} : Finset (Fin 4)) {1, 2, 3} ∧
      (twoLevelWeightedHypergraph.restrict ({2, 3} : Finset (Fin 4)) {1, 2, 3}).HasPosWeights ∧
      (twoLevelWeightedHypergraph.restrict ({2, 3} : Finset (Fin 4)) {1, 2, 3}).IsStanding ∧
      (twoLevelWeightedHypergraph.restrict ({2, 3} : Finset (Fin 4)) {1, 2, 3}).alpha = 5 / 4 ∧
      twoLevelWeightedHypergraph.IsSupportMatrix twoLevelWeightedA ∧
      (∀ j : twoLevelWeightedHypergraph.verts,
        colSum twoLevelWeightedA j = if j.1 ∈ ({0, 1} : Finset (Fin 4)) then 2 else 5 / 4) ∧
      sMax twoLevelWeightedA = 2 ∧
      (∀ V' E', twoLevelWeightedHypergraph.IsSubhypergraphPair V' E' → V'.Nonempty →
        twoLevelWeightedHypergraph.pairAlpha V' E' ≤ 2) ∧
      (twoLevelWeightedHypergraph.restrict ({2, 3} : Finset (Fin 4)) {1, 2, 3}).IsSupportMatrix
        twoLevelWeightedQuotA ∧
      (∀ V' E', (twoLevelWeightedHypergraph.restrict ({2, 3} : Finset (Fin 4))
        {1, 2, 3}).IsSubhypergraphPair V' E' → V'.Nonempty →
        (twoLevelWeightedHypergraph.restrict ({2, 3} : Finset (Fin 4)) {1, 2, 3}).pairAlpha
          V' E' ≤ 5 / 4) ∧
      twoLevelWeightedHypergraph.dual.IsSubhypergraphPair ({1, 2, 3} : Finset (Fin 4)) {2, 3} ∧
      twoLevelWeightedHypergraph.dual.pairAlpha ({1, 2, 3} : Finset (Fin 4)) {2, 3} = 4 / 5 := by
  have hV : twoLevelWeightedHypergraph.verts = Finset.univ := rfl
  have hE : twoLevelWeightedHypergraph.edges = Finset.univ := rfl
  have hstand : twoLevelWeightedHypergraph.IsStanding :=
    isStanding_fin hE (by decide) (by decide)
  have hcolA_fin : ∀ k : Fin 4, (∑ i : Fin 4, twoLevelWeightedEntry i k) =
      if k ∈ ({0, 1} : Finset (Fin 4)) then 2 else 5 / 4
    | 0 => by
        rw [Fin.sum_univ_four, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by decide))]
        dsimp only [twoLevelWeightedEntry]; norm_num
    | 1 => by
        rw [Fin.sum_univ_four, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by decide))]
        dsimp only [twoLevelWeightedEntry]; norm_num
    | 2 => by
        rw [Fin.sum_univ_four, ite_eq_right_iff.mpr fun h ↦
          False.elim ((by decide : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) h)]
        dsimp only [twoLevelWeightedEntry]; norm_num
    | 3 => by
        rw [Fin.sum_univ_four, ite_eq_right_iff.mpr fun h ↦
          False.elim ((by decide : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) h)]
        dsimp only [twoLevelWeightedEntry]; norm_num
  classical
  have hpos : twoLevelWeightedHypergraph.HasPosWeights :=
    ⟨fun v _ ↦ by fin_cases v <;> norm_num [twoLevelWeightedHypergraph],
     fun e _ ↦ by fin_cases e <;> norm_num [twoLevelWeightedHypergraph]⟩
  have halpha : twoLevelWeightedHypergraph.alpha = 11 / 7 := by
    rw [alpha_def, wtE_def, wtV_def,
      show twoLevelWeightedHypergraph.edges = {0, 1, 2, 3} from by decide,
      show twoLevelWeightedHypergraph.verts = {0, 1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [twoLevelWeightedHypergraph]
  have hsub1 : twoLevelWeightedHypergraph.IsSubhypergraphPair ({0, 1} : Finset (Fin 4)) {0} :=
    ⟨Finset.subset_univ _, Finset.subset_univ _,
     fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide⟩
  have hp1 : twoLevelWeightedHypergraph.pairAlpha ({0, 1} : Finset (Fin 4)) {0} = 2 := by
    rw [pairAlpha_def, wtE_def, wtV_def, Finset.sum_singleton,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    norm_num [twoLevelWeightedHypergraph]
  have hquot2 :
      twoLevelWeightedHypergraph.IsQuotientPair ({2, 3} : Finset (Fin 4)) {1, 2, 3} := by
    refine ⟨Finset.subset_univ _, Finset.subset_univ _, fun v hv e _ hve ↦ ?_⟩
    fin_cases v <;> fin_cases e <;> first
      | exact False.elim ((by decide : _ ∉ ({2, 3} : Finset (Fin 4))) hv)
      | exact False.elim ((by decide : _ ∉ twoLevelWeightedBase.inc _) hve)
      | decide
  let Q := twoLevelWeightedHypergraph.restrict ({2, 3} : Finset (Fin 4)) {1, 2, 3}
  have hQpos : Q.HasPosWeights := hasPosWeights_restrict hpos _ _
  have hQstand : Q.IsStanding := by
    refine ⟨fun v hv ↦ hquot2.exists_edge_mem_restrict hstand hv, fun e he ↦ ?_⟩
    rcases mem_restrict_edges_iff.mp he with ⟨heH, he2⟩
    fin_cases e
    · exact False.elim ((by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))) he2)
    all_goals exact ⟨2, mem_restrict_inc_iff.mpr ⟨heH, he2, by decide, by decide⟩⟩
  have hQalpha : Q.alpha = 5 / 4 := by
    rw [restrict_alpha_eq_pairAlpha (Finset.subset_univ _) (Finset.subset_univ _),
      pairAlpha_def, wtE_def, wtV_def, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    norm_num [twoLevelWeightedHypergraph]
  have hA : twoLevelWeightedHypergraph.IsSupportMatrix twoLevelWeightedA := by
    refine isSupportMatrix_of_entry hV (fun i j ↦ ?_) (fun i j hj ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [twoLevelWeightedEntry] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hj (by decide)) | rfl
    · rw [Fin.sum_univ_four]
      fin_cases i <;> dsimp only [twoLevelWeightedEntry] <;> norm_num [twoLevelWeightedHypergraph]
  have hcolA : ∀ j : twoLevelWeightedHypergraph.verts,
      colSum twoLevelWeightedA j = if j.1 ∈ ({0, 1} : Finset (Fin 4)) then 2 else 5 / 4 :=
    fun j ↦ (colSum_of_entry hE twoLevelWeightedEntry j).trans (hcolA_fin j.1)
  have hsMaxA : sMax twoLevelWeightedA = 2 := by
    refine sMax_of_entry_eq hV hE twoLevelWeightedEntry (j₀ := 0) (fun j ↦ ?_) ?_
    · rw [hcolA_fin j]; split_ifs <;> norm_num
    · rw [hcolA_fin 0, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by decide))]
  have hQA : Q.IsSupportMatrix twoLevelWeightedQuotA := by
    refine isSupportMatrix_restrict_of_off_eq_zero hV hA (Finset.subset_univ _)
      fun e he v hv ↦ ?_
    fin_cases e <;> fin_cases v <;> first
      | exact False.elim ((by decide : _ ∉ ({1, 2, 3} : Finset (Fin 4))) he)
      | exact False.elim (hv (by decide))
      | rfl
  have hQsMax : sMax twoLevelWeightedQuotA ≤ 5 / 4 := by
    refine sMax_restrict_le_of_entry twoLevelWeightedEntry (Finset.subset_univ _) (5 / 4)
      ⟨⟨2, mem_restrict_verts_iff.mpr ⟨Finset.mem_univ _, by decide⟩⟩⟩ fun j hj ↦ ?_
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    fin_cases j <;> first
      | exact False.elim (by revert hj; decide)
      | (dsimp only [twoLevelWeightedEntry]; norm_num)
  have hdual_sub :
      twoLevelWeightedHypergraph.dual.IsSubhypergraphPair ({1, 2, 3} : Finset (Fin 4)) {2, 3} :=
    dual_isSubhypergraphPair_iff.mpr hquot2
  have hdual_alpha :
      twoLevelWeightedHypergraph.dual.pairAlpha ({1, 2, 3} : Finset (Fin 4)) {2, 3} = 4 / 5 := by
    rw [pairAlpha_dual, pairAlpha_def, wtE_def, wtV_def, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    norm_num [twoLevelWeightedHypergraph]
  refine ⟨hpos, hstand, halpha, hsub1, hp1, hquot2, hQpos, hQstand, hQalpha, hA, hcolA, hsMaxA,
    fun V' E' hsub hne' ↦ (pairAlpha_le_sMax_of_isSupportMatrix hpos hA hsub hne').trans_eq hsMaxA,
    hQA,
    fun V' E' hsub hne' ↦ (pairAlpha_le_sMax_of_isSupportMatrix hQpos hQA hsub hne').trans hQsMax,
    hdual_sub, hdual_alpha⟩

/-- Underlying non-uniform multi-hypergraph on `Fin 5` vertices and `Fin 5` edges with distinct
supports `{0}`, `{1}`, `{0, 1}`, `{0, 2}`, and `{2, 3, 4}`. -/
def threeLevelUnweightedBase : MultiHypergraph (Fin 5) (Fin 5) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0} | 1 => {1} | 2 => {0, 1} | 3 => {0, 2} | 4 => {2, 3, 4}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Unweighted non-uniform hypergraph (`w_j = 1`, `u_i = 1`) with three nontrivial spectral levels
`3/2 > 1 > 1/2 > 0` matching the three Dulmage–Mendelsohn regimes (`α > 1`, `α = 1`, `α < 1`). -/
def threeLevelUnweightedHypergraph : WeightedHypergraph (Fin 5) (Fin 5) :=
  ofMultiHypergraph threeLevelUnweightedBase

/-- Definitional unfolding of `threeLevelUnweightedHypergraph`. -/
lemma threeLevelUnweightedHypergraph_def :
    threeLevelUnweightedHypergraph = ofMultiHypergraph threeLevelUnweightedBase := rfl

/-- Entry function for `threeLevelUnweightedA`. -/
noncomputable def threeLevelEntry : Fin 5 → Fin 5 → ℝ
  | 0 => ![1, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 0]
  | 2 => ![1 / 2, 1 / 2, 0, 0, 0]
  | 3 => ![0, 0, 1, 0, 0]
  | 4 => ![0, 0, 0, 1 / 2, 1 / 2]

/-- Optimal block-decomposed support matrix for `threeLevelUnweightedHypergraph` with column sums
`[3/2, 3/2, 1, 1/2, 1/2]`. -/
noncomputable def threeLevelUnweightedA :
    Matrix threeLevelUnweightedHypergraph.edges threeLevelUnweightedHypergraph.verts ℝ :=
  Matrix.of fun i j ↦ threeLevelEntry i.1 j.1

/-- Restricted support matrix on the first quotient `{2, 3, 4}, {3, 4}` of
`threeLevelUnweightedHypergraph`, attaining column sums `[1, 1/2, 1/2]` and `sMax = 1`. -/
noncomputable def threeLevelQuot1A :
    Matrix (threeLevelUnweightedHypergraph.restrict ({2, 3, 4} : Finset (Fin 5))
      ({3, 4} : Finset (Fin 5))).edges
      (threeLevelUnweightedHypergraph.restrict ({2, 3, 4} : Finset (Fin 5))
        ({3, 4} : Finset (Fin 5))).verts ℝ :=
  Matrix.of fun i j ↦ threeLevelEntry i.1 j.1

/-- Restricted support matrix on the second quotient `{3, 4}, {4}` of
`threeLevelUnweightedHypergraph`, attaining column sums `[1/2, 1/2]` and `sMax = 1/2`. -/
noncomputable def threeLevelQuot2A :
    Matrix (threeLevelUnweightedHypergraph.restrict ({3, 4} : Finset (Fin 5))
      ({4} : Finset (Fin 5))).edges
      (threeLevelUnweightedHypergraph.restrict ({3, 4} : Finset (Fin 5))
        ({4} : Finset (Fin 5))).verts ℝ :=
  Matrix.of fun i j ↦ threeLevelEntry i.1 j.1

/-- **Unweighted 3-level spectral and Dulmage–Mendelsohn witness specification.** Verifies
`HasPosWeights`, `IsStanding`, non-uniformity, pairwise distinct hyperedge supports, the nested
subhypergraph chain `({0,1}, {0,1,2}) ⊂ ({0,1,2}, {0,1,2,3})`, factor densities
`3/2 > 1 > 1/2 > 0`, quotient upper-bound certificates via `threeLevelQuot1A` and
`threeLevelQuot2A`, and the two minimal exterior covers `({0, 1}, {3, 4})` and
`({0, 1, 2}, {4})`. -/
theorem threeLevelUnweightedWitness_spec :
    threeLevelUnweightedHypergraph.HasPosWeights ∧
      threeLevelUnweightedHypergraph.IsStanding ∧
      ¬ threeLevelUnweightedBase.IsUniform 2 ∧
      (∀ i₁ i₂, threeLevelUnweightedHypergraph.inc i₁ = threeLevelUnweightedHypergraph.inc i₂ →
        i₁ = i₂) ∧
      threeLevelUnweightedHypergraph.IsSubhypergraphPair
        ({0, 1} : Finset (Fin 5)) {0, 1, 2} ∧
      threeLevelUnweightedHypergraph.pairAlpha ({0, 1} : Finset (Fin 5)) {0, 1, 2} = 3 / 2 ∧
      threeLevelUnweightedHypergraph.IsSubhypergraphPair
        ({0, 1, 2} : Finset (Fin 5)) {0, 1, 2, 3} ∧
      threeLevelUnweightedHypergraph.pairAlpha ({2} : Finset (Fin 5)) {3} = 1 ∧
      threeLevelUnweightedHypergraph.pairAlpha ({3, 4} : Finset (Fin 5)) {4} = 1 / 2 ∧
      threeLevelUnweightedHypergraph.IsSupportMatrix threeLevelUnweightedA ∧
      (∀ j : threeLevelUnweightedHypergraph.verts,
        colSum threeLevelUnweightedA j = match j.1 with
          | 0 => 3 / 2 | 1 => 3 / 2 | 2 => 1 | 3 => 1 / 2 | 4 => 1 / 2) ∧
      (∀ V' E', threeLevelUnweightedHypergraph.IsSubhypergraphPair V' E' → V'.Nonempty →
        threeLevelUnweightedHypergraph.pairAlpha V' E' ≤ 3 / 2) ∧
      (∀ V' E', (threeLevelUnweightedHypergraph.restrict ({2, 3, 4} : Finset (Fin 5))
        {3, 4}).IsSubhypergraphPair V' E' → V'.Nonempty →
        (threeLevelUnweightedHypergraph.restrict ({2, 3, 4} : Finset (Fin 5)) {3, 4}).pairAlpha
          V' E' ≤ 1) ∧
      (∀ V' E', (threeLevelUnweightedHypergraph.restrict ({3, 4} : Finset (Fin 5))
        {4}).IsSubhypergraphPair V' E' → V'.Nonempty →
        (threeLevelUnweightedHypergraph.restrict ({3, 4} : Finset (Fin 5)) {4}).pairAlpha V' E' ≤
          1 / 2) ∧
      (∀ e ∈ threeLevelUnweightedHypergraph.edges,
        ∀ v ∈ threeLevelUnweightedHypergraph.inc e,
          v ∈ ({0, 1} : Finset (Fin 5)) ∨ e ∈ ({3, 4} : Finset (Fin 5))) ∧
      (∀ e ∈ threeLevelUnweightedHypergraph.edges,
        ∀ v ∈ threeLevelUnweightedHypergraph.inc e,
          v ∈ ({0, 1, 2} : Finset (Fin 5)) ∨ e ∈ ({4} : Finset (Fin 5))) := by
  have hV : threeLevelUnweightedHypergraph.verts = Finset.univ := rfl
  have hE : threeLevelUnweightedHypergraph.edges = Finset.univ := rfl
  have hstand : threeLevelUnweightedHypergraph.IsStanding :=
    isStanding_fin hE (by decide) (by decide)
  classical
  have hpos : threeLevelUnweightedHypergraph.HasPosWeights :=
    ofMultiHypergraph_hasPosWeights threeLevelUnweightedBase
  have hnot_unif : ¬ threeLevelUnweightedBase.IsUniform 2 := fun hu ↦ by
    have h0 := hu 0 (Finset.mem_univ _)
    have hc : #(threeLevelUnweightedBase.inc 0) = 1 := by decide
    omega
  have hsub1 : threeLevelUnweightedHypergraph.IsSubhypergraphPair
      ({0, 1} : Finset (Fin 5)) {0, 1, 2} :=
    ⟨Finset.subset_univ _, Finset.subset_univ _,
     fun e he ↦ by fin_cases e <;> first | exact False.elim ((by decide : _ ∉ _) he) | decide⟩
  have hsub2 : threeLevelUnweightedHypergraph.IsSubhypergraphPair
      ({0, 1, 2} : Finset (Fin 5)) {0, 1, 2, 3} :=
    ⟨Finset.subset_univ _, Finset.subset_univ _,
     fun e he ↦ by fin_cases e <;> first | exact False.elim ((by decide : _ ∉ _) he) | decide⟩
  have hp1 : threeLevelUnweightedHypergraph.pairAlpha ({0, 1} : Finset (Fin 5)) {0, 1, 2} =
      3 / 2 := by
    rw [threeLevelUnweightedHypergraph_def, ofMultiHypergraph_pairAlpha,
      show #({0, 1, 2} : Finset (Fin 5)) = 3 from by decide,
      show #({0, 1} : Finset (Fin 5)) = 2 from by decide]
    norm_num
  have hp2 : threeLevelUnweightedHypergraph.pairAlpha ({2} : Finset (Fin 5)) {3} = 1 := by
    rw [threeLevelUnweightedHypergraph_def, ofMultiHypergraph_pairAlpha,
      show #({3} : Finset (Fin 5)) = 1 from by decide,
      show #({2} : Finset (Fin 5)) = 1 from by decide]
    norm_num
  have hp3 : threeLevelUnweightedHypergraph.pairAlpha ({3, 4} : Finset (Fin 5)) {4} = 1 / 2 := by
    rw [threeLevelUnweightedHypergraph_def, ofMultiHypergraph_pairAlpha,
      show #({4} : Finset (Fin 5)) = 1 from by decide,
      show #({3, 4} : Finset (Fin 5)) = 2 from by decide]
    norm_num
  have hA : threeLevelUnweightedHypergraph.IsSupportMatrix threeLevelUnweightedA := by
    refine isSupportMatrix_ofMulti_entry rfl (fun i j ↦ ?_) (fun i j hj ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [threeLevelEntry] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first | exact False.elim (hj (by decide)) | rfl
    · rw [Fin.sum_univ_five]; fin_cases i <;> dsimp only [threeLevelEntry] <;> norm_num
  have hcolA_fin : ∀ k : Fin 5, (∑ i : Fin 5, threeLevelEntry i k) = match k with
      | 0 => 3 / 2 | 1 => 3 / 2 | 2 => 1 | 3 => 1 / 2 | 4 => 1 / 2 := fun k ↦ by
    rw [Fin.sum_univ_five]; fin_cases k <;> dsimp only [threeLevelEntry] <;> norm_num
  have hcolA : ∀ j : threeLevelUnweightedHypergraph.verts,
      colSum threeLevelUnweightedA j = match j.1 with
        | 0 => 3 / 2 | 1 => 3 / 2 | 2 => 1 | 3 => 1 / 2 | 4 => 1 / 2 :=
    fun j ↦ (colSum_of_entry hE threeLevelEntry j).trans (hcolA_fin j.1)
  have hsMaxA : sMax threeLevelUnweightedA = 3 / 2 :=
    sMax_of_entry_eq hV hE threeLevelEntry (j₀ := 0)
      (fun j ↦ by rw [hcolA_fin j]; fin_cases j <;> norm_num) (hcolA_fin 0)
  let Q₁ := threeLevelUnweightedHypergraph.restrict ({2, 3, 4} : Finset (Fin 5)) {3, 4}
  have hQ₁pos : Q₁.HasPosWeights := hasPosWeights_restrict hpos _ _
  have hQ₁A : Q₁.IsSupportMatrix threeLevelQuot1A := by
    refine isSupportMatrix_restrict_of_off_eq_zero hV hA (Finset.subset_univ _)
      fun e he v hv ↦ ?_
    fin_cases e <;> fin_cases v <;> first
      | exact False.elim ((by decide : _ ∉ ({3, 4} : Finset (Fin 5))) he)
      | exact False.elim (hv (by decide))
      | rfl
  have hQ₁sMax : sMax threeLevelQuot1A ≤ 1 := by
    refine sMax_restrict_le_of_entry threeLevelEntry (Finset.subset_univ _) 1
      ⟨⟨2, mem_restrict_verts_iff.mpr ⟨Finset.mem_univ _, by decide⟩⟩⟩ fun j hj ↦ ?_
    rw [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
    fin_cases j <;> first
      | exact False.elim (by revert hj; decide)
      | (dsimp only [threeLevelEntry]; norm_num)
  let Q₂ := threeLevelUnweightedHypergraph.restrict ({3, 4} : Finset (Fin 5)) {4}
  have hQ₂pos : Q₂.HasPosWeights := hasPosWeights_restrict hpos _ _
  have hQ₂A : Q₂.IsSupportMatrix threeLevelQuot2A := by
    refine isSupportMatrix_restrict_of_off_eq_zero hV hA (Finset.subset_univ _)
      fun e he v hv ↦ ?_
    fin_cases e <;> fin_cases v <;> first
      | exact False.elim ((by decide : _ ∉ ({4} : Finset (Fin 5))) he)
      | exact False.elim (hv (by decide))
      | rfl
  have hQ₂sMax : sMax threeLevelQuot2A ≤ 1 / 2 := by
    refine sMax_restrict_le_of_entry threeLevelEntry (Finset.subset_univ _) (1 / 2)
      ⟨⟨3, mem_restrict_verts_iff.mpr ⟨Finset.mem_univ _, by decide⟩⟩⟩ fun j hj ↦ ?_
    rw [Finset.sum_singleton]
    fin_cases j <;> first
      | exact False.elim (by revert hj; decide)
      | (dsimp only [threeLevelEntry]; norm_num)
  refine ⟨hpos, hstand, hnot_unif, fun i₁ i₂ hinc ↦ ?_, hsub1, hp1, hsub2, hp2, hp3, hA, hcolA,
    fun V' E' hsub hne' ↦ (pairAlpha_le_sMax_of_isSupportMatrix hpos hA hsub hne').trans_eq hsMaxA,
    fun V' E' hsub hne' ↦ (pairAlpha_le_sMax_of_isSupportMatrix hQ₁pos hQ₁A hsub hne').trans
      hQ₁sMax,
    fun V' E' hsub hne' ↦ (pairAlpha_le_sMax_of_isSupportMatrix hQ₂pos hQ₂A hsub hne').trans
      hQ₂sMax,
    fun e _ v hv ↦ ?_, fun e _ v hv ↦ ?_⟩
  · fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact False.elim ((by decide : _ ≠ _) hinc)
  · fin_cases e <;> fin_cases v <;>
      first | exact False.elim ((by decide : _ ∉ threeLevelUnweightedBase.inc _) hv) | decide
  · fin_cases e <;> fin_cases v <;>
      first | exact False.elim ((by decide : _ ∉ threeLevelUnweightedBase.inc _) hv) | decide

end SpectralWitnesses

end WeightedHypergraph

end Papers.arxiv_2304_02752
