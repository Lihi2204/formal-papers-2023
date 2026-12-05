module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko,
   "On σ-compact Hattori spaces", arXiv:2309.11990 (v1),
   https://arxiv.org/abs/2309.11990v1. Original paper copyright (c) 2023 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2309_11990.BaireAndCantor
public import Papers.arxiv_2309_11990.Subspaces

import Mathlib.Topology.Baire.LocallyCompactRegular
import Papers.arxiv_2309_11990.Characterizations

/-!
# Cantor-Endpoint Hattori Spaces $H(A_1)$ and $H(A_2)$ and Counterexamples

This module constructs and analyzes the two Cantor-endpoint Hattori spaces $H(A_1)$ and $H(A_2)$
associated with the left-endpoint set $B_1$ (`cantorLeftEndpoints`) and right-endpoint set $B_2$
(`cantorRightEndpoints`) of the ternary Cantor set $\mathbb{C}$ (`cantorSet`), establishing all
positive and negative counterexamples in Section 2 and Section 3 of Vitalij A. Chatyrko,
*On $\sigma$-compact Hattori spaces* (`arXiv:2309.11990v1`):

1. **Endpoint complements $A_1$ and $A_2$**: `hattoriLeftSet` ($A_1 = \mathbb{R} \setminus B_1$)
   and `hattoriRightSet` ($A_2 = \mathbb{R} \setminus B_2$), with membership and set-difference
   simplification lemmas.
2. **The $\sigma$-compact Hattori space $H(A_1)$**: canonical homeomorphism between the subspace
   `ofReal '' cantorSet` of $H(A_1)$ and Euclidean `cantorSet`, identification of the Hattori
   closure $\mathrm{Cl}_{H(A_1)}(B_1)$ with `ofReal '' cantorSet`, nowhere-denseness and rational
   homeomorphism $B_1 \simeq_t \mathbb{Q}$ in $H(A_1)$, Cantor and irrational homeomorphisms for
   $\mathrm{Cl}_{H(A_1)}(B_1)$ and $\mathrm{Cl}_{H(A_1)}(B_1) \setminus B_1$, $\sigma$-compactness
   of $H(A_1)$, and non-invertibility of the scatteredness and $G_\delta$ sufficient conditions.
3. **The non-$\sigma$-compact Hattori space $H(A_2)$**: nowhere-denseness, discreteness, and
   homeomorphism $B_2 \simeq_t \mathbb{N}$ in $H(A_2)$, identification of
   $\mathrm{Cl}_{H(A_2)}(B_2)$ with `ofReal '' cantorSet`, Baire-category proof that no subset of
   $H(A_2)$ containing a Cantor word cylinder or a level-$n$ Cantor interval $[a, b] \in
   \mathcal{C}_n$ is $\sigma$-compact, irrational homeomorphism for
   $\mathrm{Cl}_{H(A_2)}(B_2) \setminus B_2$, non-$\sigma$-compactness of $H(A_2)$ and of the
   Euclidean-compact closure $\mathrm{Cl}_{\mathbb{R}}(B_2)$, non-invertibility of the countable
   nowhere-dense necessary condition, and refutation of the claim that countable Hattori-scattered
   $\mathbb{R} \setminus A$ implies $\sigma$-compactness of $H(A)$.

## Main declarations

- `Papers.arxiv_2309_11990.HattoriSpace.hattoriLeftSet`,
  `Papers.arxiv_2309_11990.HattoriSpace.hattoriLeftSet_def`,
  `Papers.arxiv_2309_11990.HattoriSpace.mem_hattoriLeftSet_iff`,
  `Papers.arxiv_2309_11990.HattoriSpace.diff_hattoriLeftSet`,
  `Papers.arxiv_2309_11990.HattoriSpace.hattoriRightSet`,
  `Papers.arxiv_2309_11990.HattoriSpace.hattoriRightSet_def`,
  `Papers.arxiv_2309_11990.HattoriSpace.mem_hattoriRightSet_iff`,
  `Papers.arxiv_2309_11990.HattoriSpace.diff_hattoriRightSet`:
  the sets $A_1 = \mathbb{R} \setminus B_1$ and $A_2 = \mathbb{R} \setminus B_2$.
- `Papers.arxiv_2309_11990.HattoriSpace.homeomorphOfRealCantorSetLeft`,
  `Papers.arxiv_2309_11990.HattoriSpace.closure_ofReal_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.HattoriSpace.isNowhereDense_ofReal_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.HattoriSpace.nonempty_homeomorph_ofReal_cantorLeftEndpoints_rat`,
  `Papers.arxiv_2309_11990.HattoriSpace.`
    `nonempty_homeomorph_closure_cantorLeftEndpoints_cantorSet`,
  `Papers.arxiv_2309_11990.HattoriSpace.`
    `nonempty_homeomorph_closure_diff_cantorLeftEndpoints_irrational`,
  `Papers.arxiv_2309_11990.HattoriSpace.sigmaCompactSpace_hattoriLeftSet`,
  `Papers.arxiv_2309_11990.HattoriSpace.instSigmaCompactSpaceHattoriLeftSet`:
  subspace structure and $\sigma$-compactness of $H(A_1)$.
- `Papers.arxiv_2309_11990.HattoriSpace.not_isScatteredSpace_ofReal_cantorLeftEndpoints`,
  `Papers.arxiv_2309_11990.HattoriSpace.exists_sigmaCompactSpace_and_not_isScatteredSpace_compl`,
  `Papers.arxiv_2309_11990.HattoriSpace.not_forall_isScatteredSpace_of_sigmaCompactSpace`,
  `Papers.arxiv_2309_11990.HattoriSpace.exists_sigmaCompactSpace_and_not_isGδ_compl`,
  `Papers.arxiv_2309_11990.HattoriSpace.not_forall_isGδ_of_sigmaCompactSpace`:
  counterexamples to conversing the scatteredness and $G_\delta$ sufficient conditions.
- `Papers.arxiv_2309_11990.HattoriSpace.isNowhereDense_ofReal_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.HattoriSpace.discreteTopology_ofReal_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.HattoriSpace.nonempty_homeomorph_ofReal_cantorRightEndpoints_nat`,
  `Papers.arxiv_2309_11990.HattoriSpace.closure_ofReal_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.HattoriSpace.not_isSigmaCompact_of_cantorWordCylinder_subset`,
  `Papers.arxiv_2309_11990.HattoriSpace.not_isSigmaCompact_closure_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.HattoriSpace.not_isSigmaCompact_of_cantorIntervalFamily_subset`,
  `Papers.arxiv_2309_11990.HattoriSpace.`
    `nonempty_homeomorph_closure_diff_cantorRightEndpoints_irrational`,
  `Papers.arxiv_2309_11990.HattoriSpace.not_sigmaCompactSpace_hattoriRightSet`:
  subspace structure and non-$\sigma$-compactness of $H(A_2)$ and Cantor-interval supersets.
- `Papers.arxiv_2309_11990.HattoriSpace.not_isSigmaCompact_ofReal_closure_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.HattoriSpace.`
    `exists_isCompact_closure_and_not_isSigmaCompact_ofReal_closure`,
  `Papers.arxiv_2309_11990.HattoriSpace.`
    `exists_countable_isNowhereDense_and_not_sigmaCompactSpace`,
  `Papers.arxiv_2309_11990.HattoriSpace.not_forall_sigmaCompactSpace_of_countable_isNowhereDense`,
  `Papers.arxiv_2309_11990.HattoriSpace.isScatteredSpace_ofReal_cantorRightEndpoints`,
  `Papers.arxiv_2309_11990.HattoriSpace.`
    `exists_countable_isScatteredSpace_and_not_sigmaCompactSpace`,
  `Papers.arxiv_2309_11990.HattoriSpace.`
    `not_forall_sigmaCompactSpace_of_countable_isScatteredSpace_hattori`:
  non-$\sigma$-compact Euclidean-compact closure witness, non-invertibility of Proposition 1.1, and
  refutation of Proposition 1.2.

## Source correspondence

- Source file: `main.tex` (`arXiv:2309.11990v1`).
- Section 2, definitions of $A_1 = \mathbb{R} \setminus B_1$ and $A_2 = \mathbb{R} \setminus B_2$
  (line 204):
  `HattoriSpace.hattoriLeftSet`, `HattoriSpace.hattoriLeftSet_def`,
  `HattoriSpace.mem_hattoriLeftSet_iff`, `HattoriSpace.diff_hattoriLeftSet`,
  `HattoriSpace.hattoriRightSet`, `HattoriSpace.hattoriRightSet_def`,
  `HattoriSpace.mem_hattoriRightSet_iff`, `HattoriSpace.diff_hattoriRightSet`.
- Remark 2.5 (lines 194–195):
  `HattoriSpace.not_isSigmaCompact_ofReal_closure_cantorRightEndpoints`,
  `HattoriSpace.exists_isCompact_closure_and_not_isSigmaCompact_ofReal_closure`.
- Proposition 2.8 (lines 214–222):
  `HattoriSpace.homeomorphOfRealCantorSetLeft`,
  `HattoriSpace.homeomorphOfRealCantorSetLeft_coe_apply`,
  `HattoriSpace.homeomorphOfRealCantorSetLeft_symm_coe_apply`,
  `HattoriSpace.closure_ofReal_cantorLeftEndpoints`,
  `HattoriSpace.isNowhereDense_ofReal_cantorLeftEndpoints`,
  `HattoriSpace.nonempty_homeomorph_ofReal_cantorLeftEndpoints_rat`,
  `HattoriSpace.nonempty_homeomorph_closure_cantorLeftEndpoints_cantorSet`,
  `HattoriSpace.nonempty_homeomorph_closure_diff_cantorLeftEndpoints_irrational`,
  `HattoriSpace.sigmaCompactSpace_hattoriLeftSet`,
  `HattoriSpace.instSigmaCompactSpaceHattoriLeftSet`.
- Corollary 2.9 (lines 224–227, Proposition 1.2 is not invertible):
  `HattoriSpace.not_isScatteredSpace_ofReal_cantorLeftEndpoints`,
  `HattoriSpace.exists_sigmaCompactSpace_and_not_isScatteredSpace_compl`,
  `HattoriSpace.not_forall_isScatteredSpace_of_sigmaCompactSpace`.
- Corollary 2.10 (lines 229–232, Proposition 2.2 is not invertible):
  `HattoriSpace.exists_sigmaCompactSpace_and_not_isGδ_compl`,
  `HattoriSpace.not_forall_isGδ_of_sigmaCompactSpace`.
- Proposition 2.11 (`\label{my_prop_2}`, lines 234–249):
  `HattoriSpace.isNowhereDense_ofReal_cantorRightEndpoints`,
  `HattoriSpace.discreteTopology_ofReal_cantorRightEndpoints`,
  `HattoriSpace.nonempty_homeomorph_ofReal_cantorRightEndpoints_nat`,
  `HattoriSpace.closure_ofReal_cantorRightEndpoints`,
  `HattoriSpace.not_isSigmaCompact_of_cantorWordCylinder_subset`,
  `HattoriSpace.not_isSigmaCompact_closure_cantorRightEndpoints`,
  `HattoriSpace.nonempty_homeomorph_closure_diff_cantorRightEndpoints_irrational`,
  `HattoriSpace.not_sigmaCompactSpace_hattoriRightSet`.
- Corollary 2.12 (lines 251–256, Proposition 1.1 is not invertible):
  `HattoriSpace.exists_countable_isNowhereDense_and_not_sigmaCompactSpace`,
  `HattoriSpace.not_forall_sigmaCompactSpace_of_countable_isNowhereDense`.
- Corollary 2.13 & Section 1 refutation of Proposition 1.2 (`\label{prop_2}`, lines 130–136 and
  259–264):
  `HattoriSpace.isScatteredSpace_ofReal_cantorRightEndpoints`,
  `HattoriSpace.exists_countable_isScatteredSpace_and_not_sigmaCompactSpace`,
  `HattoriSpace.not_forall_sigmaCompactSpace_of_countable_isScatteredSpace_hattori`.
- Section 3, non-$\sigma$-compactness of subsets of $H(A_2)$ containing $[a, b] \in \mathcal{C}_n$
  (lines 302–303):
  `HattoriSpace.not_isSigmaCompact_of_cantorIntervalFamily_subset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter Function Set Topology

namespace HattoriSpace

/-! ### Endpoint complement sets `hattoriLeftSet` ($A_1$) and `hattoriRightSet` ($A_2$) -/

/-- The subset $A_1 = \mathbb{R} \setminus B_1$ of real numbers outside the left endpoints
`cantorLeftEndpoints` of ternary Cantor intervals. -/
noncomputable def hattoriLeftSet : Set ℝ :=
  Set.univ \ cantorLeftEndpoints

/-- Definitional expansion of `HattoriSpace.hattoriLeftSet`. -/
theorem hattoriLeftSet_def : hattoriLeftSet = Set.univ \ cantorLeftEndpoints :=
  rfl

/-- A real number belongs to `hattoriLeftSet` if and only if it is not a left Cantor endpoint. -/
@[simp, grind =]
theorem mem_hattoriLeftSet_iff {x : ℝ} : x ∈ hattoriLeftSet ↔ x ∉ cantorLeftEndpoints := by
  simp [hattoriLeftSet]

/-- The set difference `Set.univ \ hattoriLeftSet` recovers `cantorLeftEndpoints`. -/
@[simp]
theorem diff_hattoriLeftSet : Set.univ \ hattoriLeftSet = cantorLeftEndpoints := by
  ext x
  simp

/-- The subset $A_2 = \mathbb{R} \setminus B_2$ of real numbers outside the right endpoints
`cantorRightEndpoints` of ternary Cantor intervals. -/
noncomputable def hattoriRightSet : Set ℝ :=
  Set.univ \ cantorRightEndpoints

/-- Definitional expansion of `HattoriSpace.hattoriRightSet`. -/
theorem hattoriRightSet_def : hattoriRightSet = Set.univ \ cantorRightEndpoints :=
  rfl

/-- A real number belongs to `hattoriRightSet` if and only if it is not a right Cantor endpoint. -/
@[simp, grind =]
theorem mem_hattoriRightSet_iff {x : ℝ} : x ∈ hattoriRightSet ↔ x ∉ cantorRightEndpoints := by
  simp [hattoriRightSet]

/-- The set difference `Set.univ \ hattoriRightSet` recovers `cantorRightEndpoints`. -/
@[simp]
theorem diff_hattoriRightSet : Set.univ \ hattoriRightSet = cantorRightEndpoints := by
  ext x
  simp

private lemma isClosed_ofReal_cantorSet (A : Set ℝ) :
    IsClosed (ofReal (A := A) '' cantorSet) := by
  have heq : ofReal (A := A) '' cantorSet = toReal ⁻¹' cantorSet := by
    ext x
    exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ⟨x.toReal, hx, ofReal_toReal x⟩⟩
  rw [heq]
  exact isClosed_cantorSet.preimage continuous_toReal

/-! ### Space $H(A_1)$: Cantor homeomorphisms, $\sigma$-compactness, and non-invertibility -/

/-- The subspace `ofReal '' cantorSet` of `HattoriSpace hattoriLeftSet` is canonically homeomorphic
to the Euclidean ternary Cantor set `cantorSet`. -/
noncomputable def homeomorphOfRealCantorSetLeft :
    ↥(ofReal (A := hattoriLeftSet) '' cantorSet) ≃ₜ cantorSet where
  toFun x := ⟨x.1.toReal, x.2.elim fun _ hr ↦ hr.2 ▸ hr.1⟩
  invFun y := ⟨ofReal (A := hattoriLeftSet) y.1, y.1, y.2, rfl⟩
  left_inv x := Subtype.ext (ofReal_toReal x.1)
  right_inv y := Subtype.ext (toReal_ofReal (A := hattoriLeftSet) y.1)
  continuous_toFun := (continuous_toReal.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun y ↦ ?_) _
    by_cases hy : y.1 ∈ hattoriLeftSet
    · have hy' : (ofReal (A := hattoriLeftSet) y.1).toReal ∈ hattoriLeftSet := hy
      rw [ContinuousAt, (hasBasis_nhds_of_mem hy').tendsto_right_iff]
      intro ε hε
      have hIoo : Set.Ioo (y.1 - ε) (y.1 + ε) ∈ 𝓝 y.1 :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [continuous_subtype_val.continuousAt hIoo] with z hz
      exact ⟨ofReal_lt_ofReal.mpr hz.1, ofReal_lt_ofReal.mpr hz.2⟩
    · have hy' : (ofReal (A := hattoriLeftSet) y.1).toReal ∉ hattoriLeftSet := hy
      have hy_left : y.1 ∈ cantorLeftEndpoints := by
        simpa only [mem_hattoriLeftSet_iff, not_not] using hy
      obtain ⟨a, hay, hdisj⟩ := exists_left_gap_of_mem_cantorLeftEndpoints hy_left
      rw [ContinuousAt, (hasBasis_nhds_of_notMem hy').tendsto_right_iff]
      intro ε hε
      have hIoo : Set.Ioo a (y.1 + ε) ∈ 𝓝 y.1 := Ioo_mem_nhds hay (by linarith)
      filter_upwards [continuous_subtype_val.continuousAt hIoo] with z hz
      refine ⟨ofReal_le_ofReal.mpr ?_, ofReal_lt_ofReal.mpr hz.2⟩
      by_contra hlt
      push Not at hlt
      exact Set.disjoint_left.mp hdisj ⟨hz.1, hlt⟩ z.2

@[simp]
lemma homeomorphOfRealCantorSetLeft_coe_apply
    (x : ↥(ofReal (A := hattoriLeftSet) '' cantorSet)) :
    (homeomorphOfRealCantorSetLeft x : ℝ) = x.1.toReal :=
  rfl

@[simp]
lemma homeomorphOfRealCantorSetLeft_symm_coe_apply (y : cantorSet) :
    (homeomorphOfRealCantorSetLeft.symm y : HattoriSpace hattoriLeftSet) = ofReal y.1 :=
  rfl

private noncomputable def subspaceHomeomorphOfSubsetCantorSetLeft {S : Set ℝ}
    (hS : S ⊆ cantorSet) :
    ↥(ofReal (A := hattoriLeftSet) '' S) ≃ₜ ↥S where
  toFun x := ⟨x.1.toReal, x.2.elim fun _ hr ↦ hr.2 ▸ hr.1⟩
  invFun y := ⟨ofReal (A := hattoriLeftSet) y.1, y.1, y.2, rfl⟩
  left_inv x := Subtype.ext (ofReal_toReal x.1)
  right_inv y := Subtype.ext (toReal_ofReal (A := hattoriLeftSet) y.1)
  continuous_toFun := (continuous_toReal.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    let incl : ↥S → cantorSet := fun y ↦ ⟨y.1, hS y.2⟩
    have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
    have hcomp : Continuous (fun y : ↥S ↦ ofReal (A := hattoriLeftSet) y.1) :=
      continuous_subtype_val.comp (homeomorphOfRealCantorSetLeft.symm.continuous.comp hincl)
    exact hcomp.subtype_mk _

/-- In `HattoriSpace hattoriLeftSet`, the closure of `ofReal '' cantorLeftEndpoints` equals
`ofReal '' cantorSet`. -/
theorem closure_ofReal_cantorLeftEndpoints :
    closure (ofReal (A := hattoriLeftSet) '' cantorLeftEndpoints) =
      ofReal (A := hattoriLeftSet) '' cantorSet := by
  refine subset_antisymm
    (closure_minimal (Set.image_mono cantorLeftEndpoints_subset_cantorSet)
      (isClosed_ofReal_cantorSet hattoriLeftSet)) ?_
  rintro _ ⟨y, hy, rfl⟩
  let g : cantorSet → HattoriSpace hattoriLeftSet :=
    Subtype.val ∘ homeomorphOfRealCantorSetLeft.symm
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp homeomorphOfRealCantorSetLeft.symm.continuous
  have hy_cl : (⟨y, hy⟩ : cantorSet) ∈
      closure (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet) :=
    dense_preimage_cantorLeftEndpoints ⟨y, hy⟩
  have hg_mem : g ⟨y, hy⟩ ∈
      closure (g '' (Subtype.val ⁻¹' cantorLeftEndpoints : Set cantorSet)) :=
    image_closure_subset_closure_image hg_cont ⟨⟨y, hy⟩, hy_cl, rfl⟩
  refine closure_mono ?_ hg_mem
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t.1, ht, rfl⟩

/-- The left-endpoint set `ofReal '' cantorLeftEndpoints` is nowhere dense in
`HattoriSpace hattoriLeftSet`. -/
theorem isNowhereDense_ofReal_cantorLeftEndpoints :
    IsNowhereDense (ofReal (A := hattoriLeftSet) '' cantorLeftEndpoints) :=
  isNowhereDense_ofReal_image_iff.mpr isNowhereDense_cantorLeftEndpoints

/-- The subspace `ofReal '' cantorLeftEndpoints` of `HattoriSpace hattoriLeftSet` is homeomorphic
to the rational numbers $\mathbb{Q}$. -/
theorem nonempty_homeomorph_ofReal_cantorLeftEndpoints_rat :
    Nonempty (↥(ofReal (A := hattoriLeftSet) '' cantorLeftEndpoints) ≃ₜ ℚ) :=
  let ⟨e⟩ := nonempty_homeomorph_cantorLeftEndpoints_rat
  ⟨(subspaceHomeomorphOfSubsetCantorSetLeft cantorLeftEndpoints_subset_cantorSet).trans e⟩

/-- The closure `closure (ofReal '' cantorLeftEndpoints)` in `HattoriSpace hattoriLeftSet` is
homeomorphic to the Euclidean ternary Cantor set `cantorSet`. -/
theorem nonempty_homeomorph_closure_cantorLeftEndpoints_cantorSet :
    Nonempty
      (↥(closure (ofReal (A := hattoriLeftSet) '' cantorLeftEndpoints)) ≃ₜ cantorSet) :=
  ⟨(Homeomorph.setCongr closure_ofReal_cantorLeftEndpoints).trans homeomorphOfRealCantorSetLeft⟩

/-- The remainder `closure (ofReal '' cantorLeftEndpoints) \ ofReal '' cantorLeftEndpoints` in
`HattoriSpace hattoriLeftSet` is homeomorphic to the irrational numbers
`{x : ℝ // Irrational x}`. -/
theorem nonempty_homeomorph_closure_diff_cantorLeftEndpoints_irrational :
    Nonempty
      (↥(closure (ofReal (A := hattoriLeftSet) '' cantorLeftEndpoints) \
          ofReal (A := hattoriLeftSet) '' cantorLeftEndpoints) ≃ₜ
        {x : ℝ // Irrational x}) := by
  obtain ⟨eIrr⟩ := nonempty_homeomorph_cantorSet_diff_leftEndpoints_irrational
  have heq :
      closure (ofReal (A := hattoriLeftSet) '' cantorLeftEndpoints) \
          ofReal (A := hattoriLeftSet) '' cantorLeftEndpoints =
        ofReal (A := hattoriLeftSet) '' (cantorSet \ cantorLeftEndpoints) := by
    rw [closure_ofReal_cantorLeftEndpoints, ← Set.image_sdiff ofReal_injective]
  exact ⟨((Homeomorph.setCongr heq).trans
    (subspaceHomeomorphOfSubsetCantorSetLeft Set.sdiff_subset)).trans eIrr⟩

/-- The Hattori space `HattoriSpace hattoriLeftSet` ($H(A_1)$) is $\sigma$-compact. -/
theorem sigmaCompactSpace_hattoriLeftSet : SigmaCompactSpace (HattoriSpace hattoriLeftSet) := by
  rw [sigmaCompactSpace_iff_isSigmaCompact_closure, diff_hattoriLeftSet,
    closure_ofReal_cantorLeftEndpoints]
  have hcpt : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have himg_cpt : IsCompact (ofReal (A := hattoriLeftSet) '' cantorSet) := by
    have heq : ofReal (A := hattoriLeftSet) '' cantorSet =
        Set.range (Subtype.val ∘ homeomorphOfRealCantorSetLeft.symm) := by
      ext x
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩,
        by rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩⟩
    rw [heq]
    exact isCompact_range
      (continuous_subtype_val.comp homeomorphOfRealCantorSetLeft.symm.continuous)
  exact ⟨fun _ ↦ ofReal (A := hattoriLeftSet) '' cantorSet, fun _ ↦ himg_cpt,
    Set.iUnion_const _⟩

/-- Typeclass instance witnessing that `HattoriSpace hattoriLeftSet` ($H(A_1)$) is
$\sigma$-compact. -/
instance instSigmaCompactSpaceHattoriLeftSet : SigmaCompactSpace (HattoriSpace hattoriLeftSet) :=
  sigmaCompactSpace_hattoriLeftSet

/-- The subspace `ofReal '' cantorLeftEndpoints` of `HattoriSpace hattoriLeftSet` is not
scattered. -/
theorem not_isScatteredSpace_ofReal_cantorLeftEndpoints :
    ¬ TopologicalSpace.IsScatteredSpace
        ↥(ofReal (A := hattoriLeftSet) '' cantorLeftEndpoints) := by
  obtain ⟨e⟩ := nonempty_homeomorph_ofReal_cantorLeftEndpoints_rat
  rw [e.isScatteredSpace_iff]
  refine TopologicalSpace.not_isScatteredSpace_of_perfect_nonempty fun q hq ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hq q rfl
  obtain ⟨r, hqr, hrε⟩ := exists_rat_btwn (lt_add_of_pos_right (q : ℝ) hε)
  have hr_mem : r ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, Rat.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hreq : r = q := hball hr_mem
  exact (Rat.cast_lt.mp hqr).ne' hreq

/-- There exists $A \subseteq \mathbb{R}$ such that `HattoriSpace A` is $\sigma$-compact while the
complement subspace `ofReal '' (Set.univ \ A)` is not scattered in `HattoriSpace A`. -/
theorem exists_sigmaCompactSpace_and_not_isScatteredSpace_compl :
    ∃ A : Set ℝ,
      SigmaCompactSpace (HattoriSpace A) ∧
        ¬ TopologicalSpace.IsScatteredSpace ↥(ofReal (A := A) '' (Set.univ \ A)) :=
  ⟨hattoriLeftSet, sigmaCompactSpace_hattoriLeftSet, by
    rw [diff_hattoriLeftSet]
    exact not_isScatteredSpace_ofReal_cantorLeftEndpoints⟩

/-- It is not true that for every $A \subseteq \mathbb{R}$, $\sigma$-compactness of
`HattoriSpace A` implies scatteredness of `ofReal '' (Set.univ \ A)` in `HattoriSpace A`. -/
theorem not_forall_isScatteredSpace_of_sigmaCompactSpace :
    ¬ ∀ A : Set ℝ,
        SigmaCompactSpace (HattoriSpace A) →
          TopologicalSpace.IsScatteredSpace ↥(ofReal (A := A) '' (Set.univ \ A)) := by
  intro h
  obtain ⟨A, hσ, hns⟩ := exists_sigmaCompactSpace_and_not_isScatteredSpace_compl
  exact hns (h A hσ)

/-- There exists $A \subseteq \mathbb{R}$ such that `HattoriSpace A` is $\sigma$-compact while
$\mathbb{R} \setminus A$ is not a $G_\delta$-subset of the Euclidean real line $\mathbb{R}$. -/
theorem exists_sigmaCompactSpace_and_not_isGδ_compl :
    ∃ A : Set ℝ, SigmaCompactSpace (HattoriSpace A) ∧ ¬ IsGδ (Set.univ \ A) :=
  ⟨hattoriLeftSet, sigmaCompactSpace_hattoriLeftSet, by
    simpa only [diff_hattoriLeftSet] using not_isGδ_cantorLeftEndpoints⟩

/-- It is not true that for every $A \subseteq \mathbb{R}$, $\sigma$-compactness of
`HattoriSpace A` implies that $\mathbb{R} \setminus A$ is a $G_\delta$-subset of $\mathbb{R}$. -/
theorem not_forall_isGδ_of_sigmaCompactSpace :
    ¬ ∀ A : Set ℝ, SigmaCompactSpace (HattoriSpace A) → IsGδ (Set.univ \ A) := by
  intro h
  obtain ⟨A, hσ, hng⟩ := exists_sigmaCompactSpace_and_not_isGδ_compl
  exact hng (h A hσ)

/-! ### Space $H(A_2)$: Discreteness, non-$\sigma$-compactness, and counterexamples -/

/-- The right-endpoint set `ofReal '' cantorRightEndpoints` is nowhere dense in
`HattoriSpace hattoriRightSet`. -/
theorem isNowhereDense_ofReal_cantorRightEndpoints :
    IsNowhereDense (ofReal (A := hattoriRightSet) '' cantorRightEndpoints) :=
  isNowhereDense_ofReal_image_iff.mpr isNowhereDense_cantorRightEndpoints

/-- The subspace `ofReal '' cantorRightEndpoints` of `HattoriSpace hattoriRightSet` carries the
discrete topology. -/
theorem discreteTopology_ofReal_cantorRightEndpoints :
    DiscreteTopology ↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro z
  obtain ⟨x, hx, hxeq⟩ := z.2
  obtain ⟨b, hxb, hdisj⟩ := exists_right_gap_of_mem_cantorRightEndpoints hx
  have hxA : x ∉ hattoriRightSet := by simp [hx]
  have hopen : IsOpen
      ((Subtype.val : ↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints) →
          HattoriSpace hattoriRightSet) ⁻¹'
        Set.Ico (ofReal x) (ofReal b)) :=
    (isOpen_Ico_of_notMem hxA).preimage continuous_subtype_val
  suffices hsing :
      ({z} : Set ↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints)) =
        Subtype.val ⁻¹' Set.Ico (ofReal x) (ofReal b) by
    rwa [hsing]
  ext w
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Ico]
  constructor
  · rintro rfl
    rw [← hxeq]
    exact ⟨le_rfl, ofReal_lt_ofReal.mpr hxb⟩
  · rintro ⟨hxw, hwb⟩
    obtain ⟨y, hy, hyeq⟩ := w.2
    rw [← hyeq] at hxw hwb
    have hxy : x ≤ y := ofReal_le_ofReal.mp hxw
    have hyb : y < b := ofReal_lt_ofReal.mp hwb
    have hy_eq : y = x := by
      rcases hxy.eq_or_lt with rfl | hlt
      · rfl
      · exact False.elim
          (Set.disjoint_left.mp hdisj ⟨hlt, hyb⟩ (cantorRightEndpoints_subset_cantorSet hy))
    exact Subtype.ext (hyeq.symm.trans (hy_eq ▸ hxeq))

/-- The subspace `ofReal '' cantorRightEndpoints` of `HattoriSpace hattoriRightSet` is homeomorphic
to the discrete space $\mathbb{N}$ of natural numbers. -/
theorem nonempty_homeomorph_ofReal_cantorRightEndpoints_nat :
    Nonempty (↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints) ≃ₜ ℕ) := by
  have hdisc : DiscreteTopology ↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints) :=
    discreteTopology_ofReal_cantorRightEndpoints
  have hcnt : Countable ↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints) :=
    (countable_cantorRightEndpoints.image _).to_subtype
  have hinf : Infinite ↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints) :=
    (cantorRightEndpoints_infinite.image ofReal_injective.injOn).to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable
    (α := ↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints)) (β := ℕ)
  exact ⟨{ e with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }⟩

/-- In `HattoriSpace hattoriRightSet`, the closure of `ofReal '' cantorRightEndpoints` equals
`ofReal '' cantorSet`. -/
theorem closure_ofReal_cantorRightEndpoints :
    closure (ofReal (A := hattoriRightSet) '' cantorRightEndpoints) =
      ofReal (A := hattoriRightSet) '' cantorSet := by
  refine subset_antisymm
    (closure_minimal (Set.image_mono cantorRightEndpoints_subset_cantorSet)
      (isClosed_ofReal_cantorSet hattoriRightSet)) ?_
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxR : x ∈ cantorRightEndpoints
  · exact subset_closure ⟨x, hxR, rfl⟩
  · have hxA : (ofReal (A := hattoriRightSet) x).toReal ∈ hattoriRightSet :=
      mem_hattoriRightSet_iff.mpr hxR
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := (hasBasis_nhds_of_mem hxA).mem_iff.mp hU
    have hx_cl : x ∈ closure cantorRightEndpoints := by
      rwa [closure_cantorRightEndpoints]
    obtain ⟨y, hy_Ioo, hyR⟩ :=
      mem_closure_iff.mp hx_cl (Set.Ioo (x - ε) (x + ε)) _root_.isOpen_Ioo
        ⟨by linarith, by linarith⟩
    exact ⟨ofReal y, hsub ⟨ofReal_lt_ofReal.mpr hy_Ioo.1, ofReal_lt_ofReal.mpr hy_Ioo.2⟩,
      y, hyR, rfl⟩

/-- In `HattoriSpace hattoriRightSet`, no subset containing the image of a ternary Cantor word
cylinder `cantorWordCylinder w` is $\sigma$-compact. -/
theorem not_isSigmaCompact_of_cantorWordCylinder_subset (w : List Bool)
    {S : Set (HattoriSpace hattoriRightSet)}
    (hS : ofReal (A := hattoriRightSet) '' (Subtype.val '' cantorWordCylinder w) ⊆ S) :
    ¬ IsSigmaCompact S := by
  rintro ⟨K, hK, rfl⟩
  let Y : Set cantorSet := cantorWordCylinder w
  have hcpt_C : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hcpt_Y : CompactSpace ↥Y :=
    isCompact_iff_compactSpace.mp (isClopen_cantorWordCylinder w).isClosed.isCompact
  have hne_Y : Nonempty ↥Y := (cantorWordCylinder_nonempty w).to_subtype
  let F : ℕ → Set ↥Y := fun i ↦ {y : ↥Y | ofReal (A := hattoriRightSet) (y.1 : ℝ) ∈ K i}
  have hF_closed : ∀ i, IsClosed (F i) := by
    intro i
    have heq : F i = (fun y : ↥Y ↦ (y.1 : ℝ)) ⁻¹' (toReal '' K i) := by
      ext y
      simp only [F, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy ↦ ⟨ofReal (y.1 : ℝ), hy, rfl⟩,
        by rintro ⟨z, hz, hzeq⟩; simpa only [← hzeq, ofReal_toReal] using hz⟩
    rw [heq]
    exact ((hK i).image continuous_toReal).isClosed.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  have hF_cov : (⋃ i, F i) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (hS ⟨(y.1 : ℝ), ⟨y.1, y.2, rfl⟩, rfl⟩) with ⟨i, hi⟩
    exact ⟨i, hi⟩
  obtain ⟨i, y₀, hy₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cov
  let W : Set cantorSet := (Subtype.val : ↥Y → cantorSet) '' interior (F i)
  have hW_open : IsOpen W :=
    (isClopen_cantorWordCylinder w).isOpen.isOpenMap_subtype_val _ isOpen_interior
  let W' : Set (ℕ → Bool) := cantorSetHomeomorphNatToBool.symm ⁻¹' W
  have hW'_open : IsOpen W' := hW_open.preimage cantorSetHomeomorphNatToBool.symm.continuous
  let s₀ : ℕ → Bool := cantorSetHomeomorphNatToBool y₀.1
  have hs₀ : s₀ ∈ W' := by
    change cantorSetHomeomorphNatToBool.symm (cantorSetHomeomorphNatToBool y₀.1) ∈ W
    rw [cantorSetHomeomorphNatToBool.symm_apply_apply]
    exact ⟨y₀, hy₀, rfl⟩
  obtain ⟨I, V, hV, hIV⟩ := isOpen_pi_iff.mp hW'_open s₀ hs₀
  let m : ℕ := I.sup id + 1
  let u : List Bool := (PiNat.res s₀ m).reverse
  have hu_sub : ∀ t ∈ cantorWordCylinder u,
      ofReal (A := hattoriRightSet) (t : ℝ) ∈ K i := by
    intro t ht
    have hcyl : cantorSetHomeomorphNatToBool t ∈ PiNat.cylinder s₀ m := by
      rw [← PiNat.wordCylinder_reverse_res]
      exact mem_cantorWordCylinder_iff.mp ht
    have htW' : cantorSetHomeomorphNatToBool t ∈ W' :=
      hIV fun j hj ↦ by
        rw [PiNat.mem_cylinder_iff.mp hcyl j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))]
        exact (hV j hj).2
    have htW : t ∈ W := by
      simpa only [W', Set.mem_preimage, cantorSetHomeomorphNatToBool.symm_apply_apply] using htW'
    rcases htW with ⟨y, hy_int, rfl⟩
    have hyF : y ∈ F i := interior_subset hy_int
    exact hyF
  let b₀ : cantorSet := cantorWordRightEndpoint u
  have hb₀_K : ofReal (A := hattoriRightSet) (b₀ : ℝ) ∈ K i :=
    hu_sub b₀ (cantorWordRightEndpoint_mem_cantorWordCylinder u)
  have hb₀_right : (b₀ : ℝ) ∈ cantorRightEndpoints := by
    rw [cantorRightEndpoints_eq_range]
    exact ⟨u, rfl⟩
  have hb₀_notMem : (ofReal (A := hattoriRightSet) (b₀ : ℝ)).toReal ∉ hattoriRightSet := by
    simp [hb₀_right]
  obtain ⟨δ, hδ, hdisj⟩ :=
    exists_Ioo_left_disjoint_of_isCompact_of_notMem (hK i) hb₀_K hb₀_notMem
  have hev : ∀ᶠ k : ℕ in atTop,
      (b₀ : ℝ) - δ <
        (cantorWordRightEndpoint (u ++ List.replicate k true ++ [false]) : ℝ) :=
    (tendsto_cantorWordRightEndpoint_append_replicate_true_false u).eventually
      (Ioi_mem_nhds (by linarith))
  obtain ⟨k, hk_gt⟩ := hev.exists
  let rk : cantorSet := cantorWordRightEndpoint (u ++ List.replicate k true ++ [false])
  have hrk_u : rk ∈ cantorWordCylinder u := by
    have hpref : u <+: u ++ List.replicate k true ++ [false] :=
      ⟨List.replicate k true ++ [false], (List.append_assoc _ _ _).symm⟩
    exact mem_cantorWordCylinder_iff.mpr
      (hpref.wordCylinder_subset (mem_cantorWordCylinder_iff.mp
        (cantorWordRightEndpoint_mem_cantorWordCylinder _)))
  have hrk_K : ofReal (A := hattoriRightSet) (rk : ℝ) ∈ K i := hu_sub rk hrk_u
  have hrk_lt : (rk : ℝ) < (b₀ : ℝ) :=
    cantorWordRightEndpoint_append_replicate_true_false_lt u k
  have hrk_Ioo : ofReal (A := hattoriRightSet) (rk : ℝ) ∈
      Set.Ioo (ofReal ((b₀ : ℝ) - δ)) (ofReal (b₀ : ℝ)) :=
    ⟨ofReal_lt_ofReal.mpr hk_gt, ofReal_lt_ofReal.mpr hrk_lt⟩
  exact Set.disjoint_left.mp hdisj hrk_K hrk_Ioo

/-- In `HattoriSpace hattoriRightSet`, the closure `closure (ofReal '' cantorRightEndpoints)` is
not $\sigma$-compact. -/
theorem not_isSigmaCompact_closure_cantorRightEndpoints :
    ¬ IsSigmaCompact (closure (ofReal (A := hattoriRightSet) '' cantorRightEndpoints)) := by
  refine not_isSigmaCompact_of_cantorWordCylinder_subset [] ?_
  rw [closure_ofReal_cantorRightEndpoints]
  refine Set.image_mono ?_
  rintro _ ⟨t, -, rfl⟩
  exact t.2

/-- In `HattoriSpace hattoriRightSet`, no subset containing the image of an interval
$I \in \mathcal{C}_n$ from `cantorIntervalFamily n` is $\sigma$-compact. -/
theorem not_isSigmaCompact_of_cantorIntervalFamily_subset {n : ℕ} {I : Set ℝ}
    (hI : I ∈ cantorIntervalFamily n) {S : Set (HattoriSpace hattoriRightSet)}
    (hS : ofReal (A := hattoriRightSet) '' I ⊆ S) :
    ¬ IsSigmaCompact S := by
  obtain ⟨w, -, rfl⟩ := mem_cantorIntervalFamily_iff_exists_word.mp hI
  refine not_isSigmaCompact_of_cantorWordCylinder_subset w (Set.Subset.trans ?_ hS)
  refine Set.image_mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact coe_mem_Icc_endpoints_of_mem_cantorWordCylinder ht

/-- The remainder `closure (ofReal '' cantorRightEndpoints) \ ofReal '' cantorRightEndpoints` in
`HattoriSpace hattoriRightSet` is homeomorphic to the irrational numbers
`{x : ℝ // Irrational x}`. -/
theorem nonempty_homeomorph_closure_diff_cantorRightEndpoints_irrational :
    Nonempty
      (↥(closure (ofReal (A := hattoriRightSet) '' cantorRightEndpoints) \
          ofReal (A := hattoriRightSet) '' cantorRightEndpoints) ≃ₜ
        {x : ℝ // Irrational x}) := by
  obtain ⟨eIrr⟩ := nonempty_homeomorph_cantorSet_diff_rightEndpoints_irrational
  have heq :
      closure (ofReal (A := hattoriRightSet) '' cantorRightEndpoints) \
          ofReal (A := hattoriRightSet) '' cantorRightEndpoints =
        ofReal (A := hattoriRightSet) '' (cantorSet \ cantorRightEndpoints) := by
    rw [closure_ofReal_cantorRightEndpoints, ← Set.image_sdiff ofReal_injective]
  have hsub : cantorSet \ cantorRightEndpoints ⊆ hattoriRightSet :=
    fun _ hx ↦ mem_hattoriRightSet_iff.mpr hx.2
  exact ⟨((Homeomorph.setCongr heq).trans (subspaceHomeomorphRealOfSubset hsub)).trans eIrr⟩

/-- The Hattori space `HattoriSpace hattoriRightSet` ($H(A_2)$) is not $\sigma$-compact. -/
theorem not_sigmaCompactSpace_hattoriRightSet :
    ¬ SigmaCompactSpace (HattoriSpace hattoriRightSet) := by
  intro h
  exact not_isSigmaCompact_closure_cantorRightEndpoints
    (by simpa only [diff_hattoriRightSet] using sigmaCompactSpace_iff_isSigmaCompact_closure.mp h)

/-- For $A_2 = \mathrm{hattoriRightSet}$, the Euclidean closure of $\mathbb{R} \setminus A_2$ is
compact in $\mathbb{R}$ and closed in $H(A_2)$, yet not $\sigma$-compact in $H(A_2)$. -/
theorem not_isSigmaCompact_ofReal_closure_cantorRightEndpoints :
    IsCompact (closure (Set.univ \ hattoriRightSet)) ∧
      IsClosed (ofReal (A := hattoriRightSet) '' closure (Set.univ \ hattoriRightSet)) ∧
      ¬ IsSigmaCompact
          (ofReal (A := hattoriRightSet) '' closure (Set.univ \ hattoriRightSet)) := by
  rw [diff_hattoriRightSet, closure_cantorRightEndpoints]
  refine ⟨isCompact_cantorSet, isClosed_ofReal_cantorSet hattoriRightSet, ?_⟩
  rw [← closure_ofReal_cantorRightEndpoints]
  exact not_isSigmaCompact_closure_cantorRightEndpoints

/-- There exists $A \subseteq \mathbb{R}$ such that the Euclidean closure
$\mathrm{Cl}_{\mathbb{R}}(\mathbb{R} \setminus A)$ is compact in $\mathbb{R}$ and closed in
`HattoriSpace A`, yet its image in `HattoriSpace A` is not $\sigma$-compact. -/
theorem exists_isCompact_closure_and_not_isSigmaCompact_ofReal_closure :
    ∃ A : Set ℝ,
      IsCompact (closure (Set.univ \ A)) ∧
        IsClosed (ofReal (A := A) '' closure (Set.univ \ A)) ∧
        ¬ IsSigmaCompact (ofReal (A := A) '' closure (Set.univ \ A)) :=
  ⟨hattoriRightSet, not_isSigmaCompact_ofReal_closure_cantorRightEndpoints⟩

/-- There exists $A \subseteq \mathbb{R}$ such that $\mathbb{R} \setminus A$ is countable and
nowhere dense in `HattoriSpace A`, yet `HattoriSpace A` is not $\sigma$-compact. -/
theorem exists_countable_isNowhereDense_and_not_sigmaCompactSpace :
    ∃ A : Set ℝ,
      (Set.univ \ A).Countable ∧
        IsNowhereDense (ofReal (A := A) '' (Set.univ \ A)) ∧
        ¬ SigmaCompactSpace (HattoriSpace A) :=
  ⟨hattoriRightSet,
    by simpa only [diff_hattoriRightSet] using countable_cantorRightEndpoints,
    by simpa only [diff_hattoriRightSet] using isNowhereDense_ofReal_cantorRightEndpoints,
    not_sigmaCompactSpace_hattoriRightSet⟩

/-- It is not true that for every $A \subseteq \mathbb{R}$, countability and nowhere-denseness of
$\mathbb{R} \setminus A$ in `HattoriSpace A` imply $\sigma$-compactness of `HattoriSpace A`. -/
theorem not_forall_sigmaCompactSpace_of_countable_isNowhereDense :
    ¬ ∀ A : Set ℝ,
        (Set.univ \ A).Countable →
          IsNowhereDense (ofReal (A := A) '' (Set.univ \ A)) →
            SigmaCompactSpace (HattoriSpace A) := by
  intro h
  obtain ⟨A, hcnt, hnd, hnσ⟩ := exists_countable_isNowhereDense_and_not_sigmaCompactSpace
  exact hnσ (h A hcnt hnd)

/-- The subspace `ofReal '' cantorRightEndpoints` of `HattoriSpace hattoriRightSet` is scattered. -/
theorem isScatteredSpace_ofReal_cantorRightEndpoints :
    TopologicalSpace.IsScatteredSpace
      ↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints) := by
  have hdisc : DiscreteTopology ↥(ofReal (A := hattoriRightSet) '' cantorRightEndpoints) :=
    discreteTopology_ofReal_cantorRightEndpoints
  exact TopologicalSpace.IsScatteredSpace.of_discreteTopology _

/-- There exists $A \subseteq \mathbb{R}$ such that $\mathbb{R} \setminus A$ is countable and its
image in `HattoriSpace A` is scattered, yet `HattoriSpace A` is not $\sigma$-compact. -/
theorem exists_countable_isScatteredSpace_and_not_sigmaCompactSpace :
    ∃ A : Set ℝ,
      (Set.univ \ A).Countable ∧
        TopologicalSpace.IsScatteredSpace ↥(ofReal (A := A) '' (Set.univ \ A)) ∧
        ¬ SigmaCompactSpace (HattoriSpace A) :=
  ⟨hattoriRightSet,
    by simpa only [diff_hattoriRightSet] using countable_cantorRightEndpoints,
    by rw [diff_hattoriRightSet]; exact isScatteredSpace_ofReal_cantorRightEndpoints,
    not_sigmaCompactSpace_hattoriRightSet⟩

/-- It is not true that for every $A \subseteq \mathbb{R}$, countability of
$\mathbb{R} \setminus A$ together with scatteredness of `ofReal '' (Set.univ \ A)` in
`HattoriSpace A` implies $\sigma$-compactness of `HattoriSpace A`. -/
theorem not_forall_sigmaCompactSpace_of_countable_isScatteredSpace_hattori :
    ¬ ∀ A : Set ℝ,
        (Set.univ \ A).Countable →
          TopologicalSpace.IsScatteredSpace ↥(ofReal (A := A) '' (Set.univ \ A)) →
            SigmaCompactSpace (HattoriSpace A) := by
  intro h
  obtain ⟨A, hcnt, hsc, hnσ⟩ := exists_countable_isScatteredSpace_and_not_sigmaCompactSpace
  exact hnσ (h A hcnt hsc)

end HattoriSpace

end Papers.arxiv_2309_11990
