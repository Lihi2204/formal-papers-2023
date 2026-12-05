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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm for Finding a Maximum Density Subhypergraph

This module formalizes Section 7 of Yuly Billig's *"Dense clusters in hypergraphs"*
(`arXiv:2304.02752`), covering initialization of a support matrix, the Row Equalization Operation
(including the champagne-glass model and iterative pivot algorithm), row-sweep iteration, closure
extraction of a subhypergraph, and the unweighted optimality gap certificate.

## Main declarations

- `WeightedHypergraph.step0Raw`, `WeightedHypergraph.step0ColNorm`,
  `WeightedHypergraph.rowWeightedSum`, `WeightedHypergraph.initSupportMatrix`,
  `WeightedHypergraph.isSupportMatrix_initSupportMatrix`: Step 0 incidence matrix initialization,
  column normalization by vertex degree, row normalization, and support-matrix verification under
  `HasPosWeights` and `IsStanding`.
- `WeightedHypergraph.rowRestSum`, `WeightedHypergraph.pouredVolume`,
  `WeightedHypergraph.equalizeLoop`, `WeightedHypergraph.equalizeLevelWith`,
  `WeightedHypergraph.equalizeLevel`, `WeightedHypergraph.rowEqualizeWith`,
  `WeightedHypergraph.rowEqualize`: the off-row column remainder `b_j`, champagne poured-volume
  function, arbitrary-pivot loop for row equalization, and row-equalization matrix update.
- `WeightedHypergraph.isSupportMatrix_rowEqualize`,
  `WeightedHypergraph.colSum_rowEqualize_eq_of_ne_zero`,
  `WeightedHypergraph.equalizeLevel_le_colSum_rowEqualize_of_eq_zero`,
  `WeightedHypergraph.rowEqualize_eq_zero_iff`,
  `WeightedHypergraph.equalizeLevelWith_eq_of_pivots`,
  `WeightedHypergraph.rowEqualizeWith_eq_rowEqualize`,
  `WeightedHypergraph.sMax_rowEqualize_le`,
  `WeightedHypergraph.equalizeLevel_eq_sMax_iff`: support-matrix preservation, Properties (1) and
  (2), pivot-invariance, non-increase of `s_{\max}`, and fixed-level characterization.
- `WeightedHypergraph.sweepRows`, `WeightedHypergraph.sweepIter`,
  `WeightedHypergraph.isSupportMatrix_sweepRows`, `WeightedHypergraph.sMax_sweepRows_le`: Step 2
  iterative sweeps over rows of a support matrix.
- `WeightedHypergraph.extractEdgesStep`, `WeightedHypergraph.extractVertsStep`,
  `WeightedHypergraph.extractVerts`, `WeightedHypergraph.extractEdges`,
  `WeightedHypergraph.isSubhypergraphPair_extract`,
  `WeightedHypergraph.wtE_extractEdges_eq_sum_colSum`: Step 3 closure extraction starting from a
  maximum-column-sum vertex and its exact average-column-sum density formula.
- `WeightedHypergraph.unweighted_optimality_certificate`,
  `WeightedHypergraph.unweighted_optimality_certificate_card`,
  `WeightedHypergraph.unweighted_optimality_certificate_extract`: optimality certificate for
  unweighted hypergraphs when `s_{\max}(A) - \alpha(H') < 1 / (d |V|)`.
- `WeightedHypergraph.section7Example_spec`: verification of the worked six-column numerical
  example from Section 7.

## Source correspondence

- `main.tex`, Section 7:
  - Step 0 (Steps 0.1--0.3): `WeightedHypergraph.step0Raw`,
    `WeightedHypergraph.step0ColNorm`, `WeightedHypergraph.initSupportMatrix`,
    `WeightedHypergraph.isSupportMatrix_initSupportMatrix`.
  - Step 1 and champagne-glass model (Steps 1.0--1.6, Properties (1)--(2)):
    `WeightedHypergraph.rowRestSum`, `WeightedHypergraph.pouredVolume`,
    `WeightedHypergraph.equalizeLoop`, `WeightedHypergraph.equalizeLevel`,
    `WeightedHypergraph.rowEqualize`, `WeightedHypergraph.isSupportMatrix_rowEqualize`,
    `WeightedHypergraph.colSum_rowEqualize_eq_of_ne_zero`,
    `WeightedHypergraph.equalizeLevel_le_colSum_rowEqualize_of_eq_zero`,
    `WeightedHypergraph.sMax_rowEqualize_le`.
  - Six-column numerical example: `WeightedHypergraph.section7Example_spec`.
  - Step 2 (row iteration): `WeightedHypergraph.sweepRows`, `WeightedHypergraph.sweepIter`.
  - Step 3 (Steps 3.0--3.2 and unweighted gap certificate):
    `WeightedHypergraph.extractVerts`, `WeightedHypergraph.extractEdges`,
    `WeightedHypergraph.isSubhypergraphPair_extract`,
    `WeightedHypergraph.unweighted_optimality_certificate`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2304_02752

namespace WeightedHypergraph

private lemma cite_pos {P : Prop} {a b : ℝ} (h : P) :
    @ite ℝ P (Classical.dec _) a b = a :=
  (@ite_eq_left_iff ℝ P (Classical.dec P) a b).mpr fun hn ↦ False.elim (hn h)

private lemma cite_neg {P : Prop} {a b : ℝ} (h : ¬P) :
    @ite ℝ P (Classical.dec _) a b = b :=
  (@ite_eq_right_iff ℝ P (Classical.dec P) a b).mpr fun hp ↦ False.elim (h hp)

private lemma mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p (Classical.decPred _) s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (Classical.decPred _) s x

private lemma cfilter_subset {α : Type*} {p : α → Prop} {s : Finset α} :
    @Finset.filter α p (Classical.decPred _) s ⊆ s :=
  @Finset.filter_subset α p (Classical.decPred _) s

private lemma card_cfilter_lt {α : Type*} (p : α → Prop) {s : Finset α}
    {x : α} (hx : x ∈ s) (hnp : ¬p x) :
    #(@Finset.filter α p (Classical.decPred _) s) < #s :=
  Finset.card_lt_card ⟨@Finset.filter_subset α p (Classical.decPred _) s, fun hsub ↦
    hnp ((@Finset.mem_filter α p (Classical.decPred _) s x).mp (hsub hx)).2⟩

/-! ### Step 0: Support matrix initialization -/

section Step0

variable {V E : Type*}

/-- Raw incidence matrix `A_0` with entry `1` if `(j : V) \in H.\mathrm{inc} (i : E)` and `0`
otherwise. -/
noncomputable def step0Raw (H : WeightedHypergraph V E) : Matrix H.edges H.verts ℝ :=
  Matrix.of fun i j ↦ @ite ℝ ((j : V) ∈ H.inc (i : E)) (Classical.dec _) 1 0

/-- Entry evaluation of `step0Raw H`. -/
@[simp, grind =] lemma step0Raw_apply (H : WeightedHypergraph V E)
    (i : H.edges) (j : H.verts) :
    step0Raw H i j = @ite ℝ ((j : V) ∈ H.inc (i : E)) (Classical.dec _) 1 0 := rfl

/-- The `j`-th column sum of `step0Raw H` equals the degree `H.degree (j : V)`. -/
lemma colSum_step0Raw (H : WeightedHypergraph V E) (j : H.verts) :
    colSum (step0Raw H) j = (H.degree (j : V) : ℝ) := by
  classical
  rw [colSum_def, degree_def, MultiHypergraph.degree_def, ← incEdges_def]
  have hrewrite : ∀ i : H.edges,
      step0Raw H i j = if i.1 ∈ H.incEdges (j : V) then (1 : ℝ) else 0 := by
    intro i
    rw [step0Raw_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (mem_incEdges_iff.mpr ⟨i.2, h1⟩))
    · exact False.elim (h1 (mem_incEdges_iff.mp h2).2)
    · rfl
  simp_rw [hrewrite, Finset.univ_eq_attach, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 1
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, (mem_incEdges_iff.mp he).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he⟩, rfl⟩)

/-- Column-normalized matrix obtained by dividing each column `j` of `step0Raw H` by its
column sum `d_j`. -/
noncomputable def step0ColNorm (H : WeightedHypergraph V E) : Matrix H.edges H.verts ℝ :=
  Matrix.of fun i j ↦ step0Raw H i j / colSum (step0Raw H) j

/-- Entry evaluation of `step0ColNorm H`. -/
@[simp, grind =] lemma step0ColNorm_apply (H : WeightedHypergraph V E)
    (i : H.edges) (j : H.verts) :
    step0ColNorm H i j = step0Raw H i j / colSum (step0Raw H) j := rfl

/-- The vertex-weighted row sum `v_i = \sum_j w_j a_{ij}` of row `i` in matrix `A`. -/
def rowWeightedSum (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) : ℝ :=
  ∑ j : H.verts, H.vWeight j * A i j

/-- Definitional unfolding of `rowWeightedSum H A i`. -/
lemma rowWeightedSum_def (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) :
    rowWeightedSum H A i = ∑ j : H.verts, H.vWeight j * A i j := rfl

/-- Initial support matrix rescaling each row `i` of `step0ColNorm H` by `u_i / v_i`. -/
noncomputable def initSupportMatrix (H : WeightedHypergraph V E) : Matrix H.edges H.verts ℝ :=
  Matrix.of fun i j ↦
    (H.eWeight (i : E) / rowWeightedSum H (step0ColNorm H) i) * step0ColNorm H i j

/-- Entry evaluation of `initSupportMatrix H`. -/
@[simp, grind =] lemma initSupportMatrix_apply (H : WeightedHypergraph V E)
    (i : H.edges) (j : H.verts) :
    initSupportMatrix H i j =
      (H.eWeight (i : E) / rowWeightedSum H (step0ColNorm H) i) * step0ColNorm H i j := rfl

/-- Under `H.HasPosWeights` and `H.IsStanding`, every active row of `step0ColNorm H` has strictly
positive weighted row sum `v_i`. -/
lemma rowWeightedSum_step0ColNorm_pos {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hs : H.IsStanding) (i : H.edges) :
    0 < rowWeightedSum H (step0ColNorm H) i := by
  have hcol_pos : ∀ j : H.verts, 0 < colSum (step0Raw H) j := by
    intro j
    rw [colSum_step0Raw, degree_def, MultiHypergraph.degree_def, ← incEdges_def]
    exact Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hs.incEdges_nonempty j.2))
  have hnonneg : ∀ j : H.verts, 0 ≤ H.vWeight j * step0ColNorm H i j := fun j ↦ by
    refine mul_nonneg (hpos.vWeight_nonneg j.2) (div_nonneg ?_ (hcol_pos j).le)
    by_cases hj : (j : V) ∈ H.inc (i : E)
    · rw [step0Raw_apply, cite_pos hj]; exact zero_le_one
    · rw [step0Raw_apply, cite_neg hj]
  obtain ⟨v, hv⟩ := hs.inc_nonempty i.2
  let j₀ : H.verts := ⟨v, H.inc_subset_verts i.2 hv⟩
  have hj₀_pos : 0 < H.vWeight j₀ * step0ColNorm H i j₀ := by
    refine mul_pos (hpos.vWeight_pos j₀.2) (div_pos ?_ (hcol_pos j₀))
    rw [step0Raw_apply, cite_pos hv]; exact zero_lt_one
  rw [rowWeightedSum_def]
  exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩

/-- Under `H.HasPosWeights` and `H.IsStanding`, `initSupportMatrix H` is a valid support matrix
for `H`. -/
theorem isSupportMatrix_initSupportMatrix {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    H.IsSupportMatrix (initSupportMatrix H) := by
  rw [isSupportMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i j hj ↦ ?_, fun i ↦ ?_⟩
  · rw [initSupportMatrix_apply]
    have hv_pos := rowWeightedSum_step0ColNorm_pos hpos hs i
    have hcol_nn : 0 ≤ colSum (step0Raw H) j := by
      rw [colSum_step0Raw]; exact Nat.cast_nonneg _
    have hraw_nn : 0 ≤ step0Raw H i j := by
      by_cases h : (j : V) ∈ H.inc (i : E)
      · rw [step0Raw_apply, cite_pos h]; exact zero_le_one
      · rw [step0Raw_apply, cite_neg h]
    exact mul_nonneg (div_nonneg (hpos.eWeight_nonneg i.2) hv_pos.le) (div_nonneg hraw_nn hcol_nn)
  · rw [initSupportMatrix_apply, step0ColNorm_apply, step0Raw_apply, cite_neg hj, zero_div,
      mul_zero]
  · have hv_ne := (rowWeightedSum_step0ColNorm_pos hpos hs i).ne'
    have hcalc : ∀ j : H.verts,
        H.vWeight j * initSupportMatrix H i j =
          (H.eWeight (i : E) / rowWeightedSum H (step0ColNorm H) i) *
            (H.vWeight j * step0ColNorm H i j) := fun j ↦ by
      rw [initSupportMatrix_apply]; ring
    simp_rw [hcalc, ← Finset.mul_sum, ← rowWeightedSum_def]
    exact div_mul_cancel₀ (H.eWeight (i : E)) hv_ne

end Step0

/-! ### Step 1: Row Equalization Operation and the champagne-glass model -/

section Step1

variable {V E : Type*}

/-- The off-row column sum `b_j = s_j - a_{ij} = \sum_{r \neq i} a_{rj}`. -/
def rowRestSum {H : WeightedHypergraph V E}
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) (j : H.verts) : ℝ :=
  colSum A j - A i j

/-- Definitional unfolding of `rowRestSum A i j`. -/
lemma rowRestSum_def {H : WeightedHypergraph V E}
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) (j : H.verts) :
    rowRestSum A i j = colSum A j - A i j := rfl

/-- Fundamental splitting identity `b_j + a_{ij} = s_j`. -/
@[simp, grind =] lemma rowRestSum_add_apply {H : WeightedHypergraph V E}
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) (j : H.verts) :
    rowRestSum A i j + A i j = colSum A j :=
  sub_add_cancel (colSum A j) (A i j)

/-- `rowRestSum A i j` equals the sum of column `j` over all rows `r \neq i`. -/
lemma rowRestSum_eq_sum_erase [DecidableEq E] {H : WeightedHypergraph V E}
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) (j : H.verts) :
    rowRestSum A i j = ∑ r ∈ Finset.univ.erase i, A r j := by
  rw [rowRestSum_def, colSum_def, sub_eq_iff_eq_add]
  exact (Finset.sum_erase_add Finset.univ (fun r ↦ A r j) (Finset.mem_univ i)).symm

/-- When all matrix entries in column `j` are nonnegative, `rowRestSum A i j \ge 0`. -/
lemma rowRestSum_nonneg {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (i : H.edges) (j : H.verts)
    (hnn : ∀ r : H.edges, 0 ≤ A r j) :
    0 ≤ rowRestSum A i j := by
  classical
  rw [rowRestSum_eq_sum_erase]
  exact Finset.sum_nonneg fun r _ ↦ hnn r

/-- The finset of vertex indices in `H.verts` belonging to hyperedge `(i : E)`. -/
noncomputable def supportVerts (H : WeightedHypergraph V E) (i : H.edges) : Finset H.verts :=
  @Finset.filter H.verts (fun j ↦ (j : V) ∈ H.inc (i : E)) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `supportVerts H i`. -/
lemma supportVerts_def (H : WeightedHypergraph V E) (i : H.edges) :
    supportVerts H i =
      @Finset.filter H.verts (fun j ↦ (j : V) ∈ H.inc (i : E)) (Classical.decPred _)
        Finset.univ := rfl

/-- Membership characterization of `supportVerts H i`. -/
@[simp, grind =] lemma mem_supportVerts_iff {H : WeightedHypergraph V E}
    {i : H.edges} {j : H.verts} :
    j ∈ supportVerts H i ↔ (j : V) ∈ H.inc (i : E) := by
  rw [supportVerts_def, mem_cfilter]
  simp

/-- If `H.inc (i : E)` is nonempty, then `supportVerts H i` is nonempty. -/
lemma supportVerts_nonempty {H : WeightedHypergraph V E} {i : H.edges}
    (hinc : (H.inc (i : E)).Nonempty) : (supportVerts H i).Nonempty := by
  obtain ⟨v, hv⟩ := hinc
  exact ⟨⟨v, H.inc_subset_verts i.2 hv⟩, mem_supportVerts_iff.mpr hv⟩

/-- Total champagne volume poured up to height `t` across glasses indexed by vertices in
hyperedge `(i : E)`, with stem heights `bVals` and cross-section areas `H.vWeight`. -/
noncomputable def pouredVolume (H : WeightedHypergraph V E) (i : H.edges)
    (bVals : H.verts → ℝ) (t : ℝ) : ℝ :=
  ∑ j : H.verts,
    @ite ℝ ((j : V) ∈ H.inc (i : E)) (Classical.dec _) (H.vWeight j * max (t - bVals j) 0) 0

/-- Definitional unfolding of `pouredVolume H i bVals t`. -/
lemma pouredVolume_def (H : WeightedHypergraph V E) (i : H.edges)
    (bVals : H.verts → ℝ) (t : ℝ) :
    pouredVolume H i bVals t =
      ∑ j : H.verts,
        @ite ℝ ((j : V) ∈ H.inc (i : E)) (Classical.dec _)
          (H.vWeight j * max (t - bVals j) 0) 0 := rfl

/-- Rewriting `pouredVolume H i bVals t` as a sum over `supportVerts H i`. -/
lemma pouredVolume_eq_sum_supportVerts (H : WeightedHypergraph V E) (i : H.edges)
    (bVals : H.verts → ℝ) (t : ℝ) :
    pouredVolume H i bVals t =
      ∑ j ∈ supportVerts H i, H.vWeight j * max (t - bVals j) 0 := by
  classical
  rw [pouredVolume_def, supportVerts_def, Finset.sum_filter]

/-- `pouredVolume` vanishes at any level `t` below or equal to all stem heights in `H.inc i`. -/
lemma pouredVolume_eq_zero_of_le {H : WeightedHypergraph V E} {i : H.edges}
    {bVals : H.verts → ℝ} {t : ℝ} (ht : ∀ j : H.verts, (j : V) ∈ H.inc (i : E) → t ≤ bVals j) :
    pouredVolume H i bVals t = 0 := by
  rw [pouredVolume_eq_sum_supportVerts]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [max_eq_right (sub_nonpos.mpr (ht j (mem_supportVerts_iff.mp hj))), mul_zero]

/-- `pouredVolume` is monotone nondecreasing in `t` when vertex weights are positive. -/
lemma pouredVolume_mono {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (i : H.edges) (bVals : H.verts → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    pouredVolume H i bVals t₁ ≤ pouredVolume H i bVals t₂ := by
  rw [pouredVolume_eq_sum_supportVerts, pouredVolume_eq_sum_supportVerts]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right ht _) le_rfl)
    (hpos.vWeight_nonneg j.2)

/-- `pouredVolume` is strictly increasing whenever `0 < pouredVolume H i bVals t₁`. -/
lemma pouredVolume_strictMono_of_pos {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} {bVals : H.verts → ℝ} {t₁ t₂ : ℝ}
    (hp : 0 < pouredVolume H i bVals t₁) (ht : t₁ < t₂) :
    pouredVolume H i bVals t₁ < pouredVolume H i bVals t₂ := by
  rw [pouredVolume_eq_sum_supportVerts] at hp
  rw [pouredVolume_eq_sum_supportVerts, pouredVolume_eq_sum_supportVerts]
  have hex : ∃ j ∈ supportVerts H i, 0 < H.vWeight j * max (t₁ - bVals j) 0 := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos hall]
  obtain ⟨j₀, hj₀, hj₀_pos⟩ := hex
  have hw_pos := hpos.vWeight_pos j₀.2
  have hlt_j₀ : bVals j₀ < t₁ := by
    by_contra hge
    have : max (t₁ - bVals j₀) 0 = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hge))
    rw [this, mul_zero] at hj₀_pos
    exact lt_irrefl 0 hj₀_pos
  have hstrict : H.vWeight j₀ * max (t₁ - bVals j₀) 0 <
      H.vWeight j₀ * max (t₂ - bVals j₀) 0 := by
    rw [max_eq_left (sub_nonneg.mpr hlt_j₀.le), max_eq_left (sub_nonneg.mpr (hlt_j₀.trans ht).le)]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right ht _) hw_pos
  exact Finset.sum_lt_sum
    (fun j _ ↦ mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right ht.le _) le_rfl)
      (hpos.vWeight_nonneg j.2))
    ⟨j₀, hj₀, hstrict⟩

/-- Uniqueness of the champagne level `t` achieving volume `H.eWeight (i : E) > 0`. -/
lemma pouredVolume_unique {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} {bVals : H.verts → ℝ} {t₁ t₂ : ℝ}
    (ht₁ : pouredVolume H i bVals t₁ = H.eWeight (i : E))
    (ht₂ : pouredVolume H i bVals t₂ = H.eWeight (i : E)) : t₁ = t₂ := by
  have he_pos := hpos.eWeight_pos i.2
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · linarith [pouredVolume_strictMono_of_pos hpos (ht₁ ▸ he_pos) h]
  · rfl
  · linarith [pouredVolume_strictMono_of_pos hpos (ht₂ ▸ he_pos) h]

/-- Iterative pivot loop for the Row Equalization Procedure for arbitrary pivot selector
`pick : (B : Finset H.verts) → B.Nonempty → B`. Returns `(b, u, w)`. -/
noncomputable def equalizeLoop (H : WeightedHypergraph V E) (i : H.edges)
    (bVals : H.verts → ℝ) (pick : (B : Finset H.verts) → B.Nonempty → B)
    (b u w : ℝ) (B : Finset H.verts) : ℝ × ℝ × ℝ :=
  if hB : B.Nonempty then
    let j := pick B hB
    let u' := u + w * (bVals j.1 - b) +
      ∑ k ∈ B, @ite ℝ (bVals k ≤ bVals j.1) (Classical.dec _)
        (H.vWeight k * (bVals j.1 - bVals k)) 0
    if u' ≤ H.eWeight (i : E) then
      let w' := w + ∑ k ∈ B, @ite ℝ (bVals k ≤ bVals j.1) (Classical.dec _) (H.vWeight k) 0
      let B' := @Finset.filter H.verts (fun k ↦ ¬(bVals k ≤ bVals j.1)) (Classical.decPred _) B
      equalizeLoop H i bVals pick (bVals j.1) u' w' B'
    else
      let B' := @Finset.filter H.verts (fun k ↦ ¬(bVals j.1 ≤ bVals k)) (Classical.decPred _) B
      equalizeLoop H i bVals pick b u w B'
  else
    (b, u, w)
termination_by B.card
decreasing_by
  · convert card_cfilter_lt (fun k ↦ ¬(bVals k ≤ bVals (pick B hB).1))
      (pick B hB).2 (not_not_intro le_rfl)
  · convert card_cfilter_lt (fun k ↦ ¬(bVals (pick B hB).1 ≤ bVals k))
      (pick B hB).2 (not_not_intro le_rfl)

private lemma sum_subset_ite {α : Type*} {S B : Finset α} (hBS : B ⊆ S) (p : α → Prop)
    (f : α → ℝ) :
    ∑ k ∈ B, @ite ℝ (p k) (Classical.dec _) (f k) 0 =
      ∑ k ∈ S, @ite ℝ (k ∈ B ∧ p k) (Classical.dec _) (f k) 0 := by
  classical
  have hfilt : S.filter (· ∈ B) = B := by
    ext k; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hk ↦ hBS hk
  calc
    ∑ k ∈ B, @ite ℝ (p k) (Classical.dec _) (f k) 0
      = ∑ k ∈ S.filter (· ∈ B), if k ∈ B ∧ p k then f k else 0 := by
        rw [hfilt]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp_all
    _ = ∑ k ∈ S, if k ∈ B then (if k ∈ B ∧ p k then f k else 0) else 0 := Finset.sum_filter _ _
    _ = ∑ k ∈ S, @ite ℝ (k ∈ B ∧ p k) (Classical.dec _) (f k) 0 :=
        Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp_all

private def LoopInv {V E : Type*} (H : WeightedHypergraph V E) (i : H.edges)
    (bVals : H.verts → ℝ) (b u w : ℝ) (B : Finset H.verts) : Prop :=
  B ⊆ supportVerts H i ∧
  0 ≤ b ∧
  u = pouredVolume H i bVals b ∧
  u ≤ H.eWeight (i : E) ∧
  w = ∑ k ∈ supportVerts H i,
    @ite ℝ (k ∉ B ∧ bVals k ≤ b) (Classical.dec _) (H.vWeight k) 0 ∧
  (∀ k ∈ B, b ≤ bVals k) ∧
  (∀ k ∈ supportVerts H i, k ∉ B → b < bVals k →
    (∀ m ∈ B, bVals m < bVals k) ∧ H.eWeight (i : E) < pouredVolume H i bVals (bVals k))

private lemma loopInv_init {V E : Type*} (H : WeightedHypergraph V E)
    (hpos : H.HasPosWeights) (i : H.edges) (bVals : H.verts → ℝ)
    (hb_nn : ∀ k : H.verts, (k : V) ∈ H.inc (i : E) → 0 ≤ bVals k) :
    LoopInv H i bVals 0 0 0 (supportVerts H i) := by
  refine ⟨Finset.Subset.refl _, le_rfl, (pouredVolume_eq_zero_of_le hb_nn).symm,
    hpos.eWeight_nonneg i.2, ?_, fun k hk ↦ hb_nn k (mem_supportVerts_iff.mp hk),
    fun k hk hk_not _ ↦ False.elim (hk_not hk)⟩
  exact (Finset.sum_eq_zero fun k hk ↦ cite_neg (fun h ↦ h.1 hk)).symm

private lemma uPrime_eq_pouredVolume {V E : Type*} {H : WeightedHypergraph V E}
    {i : H.edges} {bVals : H.verts → ℝ} {b u w : ℝ} {B : Finset H.verts}
    (hinv : LoopInv H i bVals b u w B) {j : H.verts} (hj : j ∈ B) :
    u + w * (bVals j - b) +
        ∑ k ∈ B, @ite ℝ (bVals k ≤ bVals j) (Classical.dec _)
          (H.vWeight k * (bVals j - bVals k)) 0 =
      pouredVolume H i bVals (bVals j) := by
  rcases hinv with ⟨hBsub, _, hu, _, hw, hle_B, hgt_notB⟩
  have hBsum := sum_subset_ite hBsub (fun k ↦ bVals k ≤ bVals j)
    (fun k ↦ H.vWeight k * (bVals j - bVals k))
  have hwmul :
      w * (bVals j - b) =
        ∑ k ∈ supportVerts H i,
          @ite ℝ (k ∉ B ∧ bVals k ≤ b) (Classical.dec _) (H.vWeight k * (bVals j - b)) 0 := by
    rw [hw, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∉ B ∧ bVals k ≤ b
    · rw [cite_pos hk, cite_pos hk]
    · rw [cite_neg hk, cite_neg hk, zero_mul]
  rw [hu, pouredVolume_eq_sum_supportVerts, pouredVolume_eq_sum_supportVerts, hwmul, hBsum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hbj : b ≤ bVals j := hle_B j hj
  by_cases hkB : k ∈ B
  · have hbk : b ≤ bVals k := hle_B k hkB
    rw [max_eq_right (sub_nonpos.mpr hbk), mul_zero, cite_neg (fun h ↦ h.1 hkB), zero_add]
    by_cases hkj : bVals k ≤ bVals j
    · rw [cite_pos ⟨hkB, hkj⟩, max_eq_left (sub_nonneg.mpr hkj), zero_add]
    · rw [cite_neg (fun h ↦ hkj h.2), max_eq_right (sub_nonpos.mpr (lt_of_not_ge hkj).le),
        mul_zero, zero_add]
  · by_cases hkb : bVals k ≤ b
    · have hkj := hkb.trans hbj
      rw [cite_pos ⟨hkB, hkb⟩, cite_neg (fun h ↦ hkB h.1), add_zero,
        max_eq_left (sub_nonneg.mpr hkb), max_eq_left (sub_nonneg.mpr hkj)]
      ring
    · have hlt := lt_of_not_ge hkb
      have hjk := (hgt_notB k hk hkB hlt).1 j hj
      rw [cite_neg (fun h ↦ hkb h.2), cite_neg (fun h ↦ hkB h.1),
        max_eq_right (sub_nonpos.mpr hlt.le), max_eq_right (sub_nonpos.mpr hjk.le)]
      ring

private lemma equalizeLoop_inv {V E : Type*} (H : WeightedHypergraph V E)
    (hpos : H.HasPosWeights) (i : H.edges) (bVals : H.verts → ℝ)
    (pick : (B : Finset H.verts) → B.Nonempty → B)
    (b u w : ℝ) (B : Finset H.verts) (hinv : LoopInv H i bVals b u w B) :
    LoopInv H i bVals
      (equalizeLoop H i bVals pick b u w B).1
      (equalizeLoop H i bVals pick b u w B).2.1
      (equalizeLoop H i bVals pick b u w B).2.2
      ∅ := by
  by_cases hB : B.Nonempty
  · rw [equalizeLoop, dite_eq_left_of_eq_true (eq_true hB)]
    dsimp only
    set j := pick B hB
    set u' := u + w * (bVals j.1 - b) +
      ∑ k ∈ B, @ite ℝ (bVals k ≤ bVals j.1) (Classical.dec _)
        (H.vWeight k * (bVals j.1 - bVals k)) 0
    have hu' : u' = pouredVolume H i bVals (bVals j.1) := uPrime_eq_pouredVolume hinv j.2
    rcases hinv with ⟨hBsub, hb_nn, hu, hu_le, hw, hle_B, hgt_notB⟩
    have hbj := hle_B j.1 j.2
    by_cases hcond : u' ≤ H.eWeight (i : E)
    · have hcond_raw :
          u + w * (bVals (pick B hB).1 - b) +
            ∑ k ∈ B, @ite ℝ (bVals k ≤ bVals (pick B hB).1) (Classical.dec _)
              (H.vWeight k * (bVals (pick B hB).1 - bVals k)) 0 ≤ H.eWeight (i : E) := hcond
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_raw)]
      set B' := @Finset.filter H.verts (fun k ↦ ¬(bVals k ≤ bVals j.1)) (Classical.decPred _) B
      have hB'_sub : B' ⊆ supportVerts H i := fun _ hk ↦ hBsub (mem_cfilter.mp hk).1
      have hB_w := sum_subset_ite hBsub (fun k ↦ bVals k ≤ bVals j.1) (fun k ↦ H.vWeight k)
      have hw' :
          w + ∑ k ∈ B, @ite ℝ (bVals k ≤ bVals j.1) (Classical.dec _) (H.vWeight k) 0 =
            ∑ k ∈ supportVerts H i,
              @ite ℝ (k ∉ B' ∧ bVals k ≤ bVals j.1) (Classical.dec _) (H.vWeight k) 0 := by
        rw [hw, hB_w, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        by_cases hkB : k ∈ B
        · rw [cite_neg (fun h ↦ h.1 hkB), zero_add]
          by_cases hkj : bVals k ≤ bVals j.1
          · rw [cite_pos ⟨hkB, hkj⟩, cite_pos ⟨fun h ↦ (mem_cfilter.mp h).2 hkj, hkj⟩]
          · rw [cite_neg (fun h ↦ hkj h.2),
              cite_neg (fun h ↦ h.1 (mem_cfilter.mpr ⟨hkB, hkj⟩))]
        · have hnotB' : k ∉ B' := fun h ↦ hkB (mem_cfilter.mp h).1
          rw [cite_neg (P := k ∈ B ∧ bVals k ≤ bVals j.1) (fun h ↦ hkB h.1), add_zero]
          by_cases hkb : bVals k ≤ b
          · rw [cite_pos ⟨hkB, hkb⟩, cite_pos ⟨hnotB', hkb.trans hbj⟩]
          · have hjk := (hgt_notB k hk hkB (lt_of_not_ge hkb)).1 j.1 j.2
            rw [cite_neg (fun h ↦ hkb h.2), cite_neg (fun h ↦ not_le_of_gt hjk h.2)]
      have hle_B' : ∀ k ∈ B', bVals j.1 ≤ bVals k := fun k hk ↦
        (lt_of_not_ge (mem_cfilter.mp hk).2).le
      have hgt_notB' : ∀ k ∈ supportVerts H i, k ∉ B' → bVals j.1 < bVals k →
          (∀ m ∈ B', bVals m < bVals k) ∧ H.eWeight (i : E) < pouredVolume H i bVals (bVals k) := by
        intro k hk hk_notB' hjk
        have hk_notB : k ∉ B := fun hkB ↦
          hk_notB' (mem_cfilter.mpr ⟨hkB, not_le_of_gt hjk⟩)
        obtain ⟨hm, hp⟩ := hgt_notB k hk hk_notB (lt_of_le_of_lt hbj hjk)
        exact ⟨fun m hm' ↦ hm m (mem_cfilter.mp hm').1, hp⟩
      exact equalizeLoop_inv H hpos i bVals pick (bVals j.1) u' _ B'
        ⟨hB'_sub, hb_nn.trans hbj, hu', hcond, hw', hle_B', hgt_notB'⟩
    · have hcond_raw :
          ¬(u + w * (bVals (pick B hB).1 - b) +
            ∑ k ∈ B, @ite ℝ (bVals k ≤ bVals (pick B hB).1) (Classical.dec _)
              (H.vWeight k * (bVals (pick B hB).1 - bVals k)) 0 ≤ H.eWeight (i : E)) := hcond
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_raw)]
      have hlt_u' : H.eWeight (i : E) < u' := lt_of_not_ge hcond
      have hbj_strict : b < bVals j.1 := by
        rcases eq_or_lt_of_le hbj with heq | hlt
        · rw [← heq, ← hu] at hu'; linarith
        · exact hlt
      set B' := @Finset.filter H.verts (fun k ↦ ¬(bVals j.1 ≤ bVals k)) (Classical.decPred _) B
      have hB'_sub : B' ⊆ supportVerts H i := fun _ hk ↦ hBsub (mem_cfilter.mp hk).1
      have hw_eq : w = ∑ k ∈ supportVerts H i,
          @ite ℝ (k ∉ B' ∧ bVals k ≤ b) (Classical.dec _) (H.vWeight k) 0 := by
        rw [hw]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkb : bVals k ≤ b
        · have hlt_kj : ¬(bVals j.1 ≤ bVals k) := not_le_of_gt (lt_of_le_of_lt hkb hbj_strict)
          by_cases hkB : k ∈ B
          · rw [cite_neg (fun h ↦ h.1 hkB),
              cite_neg (fun h ↦ h.1 (mem_cfilter.mpr ⟨hkB, hlt_kj⟩))]
          · rw [cite_pos ⟨hkB, hkb⟩, cite_pos ⟨fun h ↦ hkB (mem_cfilter.mp h).1, hkb⟩]
        · rw [cite_neg (fun h ↦ hkb h.2), cite_neg (fun h ↦ hkb h.2)]
      have hle_B' : ∀ k ∈ B', b ≤ bVals k := fun k hk ↦ hle_B k (mem_cfilter.mp hk).1
      have hgt_notB' : ∀ k ∈ supportVerts H i, k ∉ B' → b < bVals k →
          (∀ m ∈ B', bVals m < bVals k) ∧ H.eWeight (i : E) < pouredVolume H i bVals (bVals k) := by
        intro k hk hk_notB' hkb
        by_cases hkB : k ∈ B
        · have hjk : bVals j.1 ≤ bVals k := by
            by_contra hnot
            exact hk_notB' (mem_cfilter.mpr ⟨hkB, hnot⟩)
          exact ⟨fun m hm ↦ lt_of_lt_of_le (lt_of_not_ge (mem_cfilter.mp hm).2) hjk,
            hlt_u'.trans_le (hu' ▸ pouredVolume_mono hpos i bVals hjk)⟩
        · obtain ⟨hm, hp⟩ := hgt_notB k hk hkB hkb
          exact ⟨fun m hm' ↦ hm m (mem_cfilter.mp hm').1, hp⟩
      exact equalizeLoop_inv H hpos i bVals pick b u w B'
        ⟨hB'_sub, hb_nn, hu, hu_le, hw_eq, hle_B', hgt_notB'⟩
  · rw [equalizeLoop, dite_eq_right_of_eq_false (eq_false hB)]
    rw [Finset.not_nonempty_iff_eq_empty.mp hB] at hinv
    exact hinv
termination_by B.card
decreasing_by
  · convert card_cfilter_lt (fun k ↦ ¬(bVals k ≤ bVals (pick B hB).1))
      (pick B hB).2 (not_not_intro le_rfl)
  · convert card_cfilter_lt (fun k ↦ ¬(bVals (pick B hB).1 ≤ bVals k))
      (pick B hB).2 (not_not_intro le_rfl)

/-- Champagne level `\tilde{s}` computed with pivot selector `pick`. -/
noncomputable def equalizeLevelWith (H : WeightedHypergraph V E) (i : H.edges)
    (bVals : H.verts → ℝ) (pick : (B : Finset H.verts) → B.Nonempty → B) : ℝ :=
  let res := equalizeLoop H i bVals pick 0 0 0 (supportVerts H i)
  res.1 + (H.eWeight (i : E) - res.2.1) / res.2.2

/-- Definitional unfolding of `equalizeLevelWith`. -/
lemma equalizeLevelWith_def (H : WeightedHypergraph V E) (i : H.edges)
    (bVals : H.verts → ℝ) (pick : (B : Finset H.verts) → B.Nonempty → B) :
    equalizeLevelWith H i bVals pick =
      let res := equalizeLoop H i bVals pick 0 0 0 (supportVerts H i)
      res.1 + (H.eWeight (i : E) - res.2.1) / res.2.2 := rfl

/-- Canonical champagne level `\tilde{s}` computed using an arbitrary nonempty-set choice. -/
noncomputable def equalizeLevel (H : WeightedHypergraph V E) (i : H.edges)
    (bVals : H.verts → ℝ) : ℝ :=
  equalizeLevelWith H i bVals fun _ hB ↦ ⟨hB.choose, hB.choose_spec⟩

/-- Definitional unfolding of `equalizeLevel`. -/
lemma equalizeLevel_def (H : WeightedHypergraph V E) (i : H.edges)
    (bVals : H.verts → ℝ) :
    equalizeLevel H i bVals =
      equalizeLevelWith H i bVals fun _ hB ↦ ⟨hB.choose, hB.choose_spec⟩ := rfl

private lemma equalizeLoop_pos_w_and_level {V E : Type*} {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {i : H.edges} (hinc : (H.inc (i : E)).Nonempty)
    {bVals : H.verts → ℝ} (hb_nn : ∀ k : H.verts, (k : V) ∈ H.inc (i : E) → 0 ≤ bVals k)
    (pick : (B : Finset H.verts) → B.Nonempty → B) :
    let res := equalizeLoop H i bVals pick 0 0 0 (supportVerts H i)
    0 ≤ res.1 ∧
    res.1 ≤ equalizeLevelWith H i bVals pick ∧
    0 < res.2.2 ∧
    (∀ k : H.verts, (k : V) ∈ H.inc (i : E) →
      (bVals k ≤ res.1 → bVals k ≤ equalizeLevelWith H i bVals pick) ∧
      (res.1 < bVals k → equalizeLevelWith H i bVals pick < bVals k)) ∧
    pouredVolume H i bVals (equalizeLevelWith H i bVals pick) = H.eWeight (i : E) := by
  have hinv := equalizeLoop_inv H hpos i bVals pick 0 0 0 (supportVerts H i)
    (loopInv_init H hpos i bVals hb_nn)
  set res := equalizeLoop H i bVals pick 0 0 0 (supportVerts H i)
  rcases hinv with ⟨_, hb_nn', hu, hu_le, hw, _, hgt⟩
  have hS_ne := supportVerts_nonempty hinc
  have hw_pos : 0 < res.2.2 := by
    obtain ⟨k₀, hk₀, hk₀_min⟩ := Finset.exists_min_image (supportVerts H i) bVals hS_ne
    have hk₀_le : bVals k₀ ≤ res.1 := by
      by_contra hgt_k₀
      have hp_zero : pouredVolume H i bVals (bVals k₀) = 0 :=
        pouredVolume_eq_zero_of_le fun j hj ↦ hk₀_min j (mem_supportVerts_iff.mpr hj)
      have hp_gt := (hgt k₀ hk₀ (Finset.notMem_empty k₀) (lt_of_not_ge hgt_k₀)).2
      linarith [hpos.eWeight_pos i.2]
    rw [hw]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, hk₀, ?_⟩
    · by_cases hk : k ∉ (∅ : Finset H.verts) ∧ bVals k ≤ res.1
      · rw [cite_pos hk]; exact hpos.vWeight_nonneg k.2
      · rw [cite_neg hk]
    · rw [cite_pos ⟨Finset.notMem_empty k₀, hk₀_le⟩]; exact hpos.vWeight_pos k₀.2
  set sTilde := equalizeLevelWith H i bVals pick
  have hsTilde_eq : sTilde = res.1 + (H.eWeight (i : E) - res.2.1) / res.2.2 := rfl
  have hb_le_sTilde : res.1 ≤ sTilde := by
    rw [hsTilde_eq]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hu_le) hw_pos.le)
  have poured_linear : ∀ t : ℝ, res.1 ≤ t →
      (∀ m ∈ supportVerts H i, res.1 < bVals m → t ≤ bVals m) →
      pouredVolume H i bVals t = res.2.1 + res.2.2 * (t - res.1) := by
    intro t hbt hup
    rw [hu, pouredVolume_eq_sum_supportVerts, pouredVolume_eq_sum_supportVerts, hw,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    by_cases hmb : bVals m ≤ res.1
    · rw [cite_pos ⟨Finset.notMem_empty m, hmb⟩,
        max_eq_left (sub_nonneg.mpr hmb), max_eq_left (sub_nonneg.mpr (hmb.trans hbt))]
      ring
    · have hmlt := lt_of_not_ge hmb
      rw [cite_neg (fun h ↦ hmb h.2), zero_mul, add_zero,
        max_eq_right (sub_nonpos.mpr hmlt.le), max_eq_right (sub_nonpos.mpr (hup m hm hmlt))]
  have hgt_sTilde :
      ∀ k : H.verts, (k : V) ∈ H.inc (i : E) → res.1 < bVals k → sTilde < bVals k := by
    intro k hk_inc hlt_k
    by_contra hnot
    classical
    let high := (supportVerts H i).filter (fun m ↦ res.1 < bVals m)
    have hk_high : k ∈ high := Finset.mem_filter.mpr ⟨mem_supportVerts_iff.mpr hk_inc, hlt_k⟩
    obtain ⟨m₀, hm₀, hm₀_min⟩ := Finset.exists_min_image high bVals ⟨k, hk_high⟩
    have hm₀_mem := Finset.mem_filter.mp hm₀
    have hm₀_le_sTilde := (hm₀_min k hk_high).trans (le_of_not_gt hnot)
    have hp_m₀ := poured_linear (bVals m₀) hm₀_mem.2.le
      (fun m hm hmlt ↦ hm₀_min m (Finset.mem_filter.mpr ⟨hm, hmlt⟩))
    have hcancel : res.2.2 * (sTilde - res.1) = H.eWeight (i : E) - res.2.1 := by
      rw [hsTilde_eq, add_sub_cancel_left]; exact mul_div_cancel₀ _ hw_pos.ne'
    have hmul : res.2.2 * (bVals m₀ - res.1) ≤ res.2.2 * (sTilde - res.1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hm₀_le_sTilde _) hw_pos.le
    have hp_gt := (hgt m₀ hm₀_mem.1 (Finset.notMem_empty m₀) hm₀_mem.2).2
    linarith
  have hp_sTilde : pouredVolume H i bVals sTilde = H.eWeight (i : E) := by
    rw [poured_linear sTilde hb_le_sTilde
      (fun m hm hmlt ↦ (hgt_sTilde m (mem_supportVerts_iff.mp hm) hmlt).le),
      hsTilde_eq, add_sub_cancel_left, mul_div_cancel₀ _ hw_pos.ne', add_sub_cancel]
  exact ⟨hb_nn', hb_le_sTilde, hw_pos,
    fun k hk ↦ ⟨fun hle ↦ hle.trans hb_le_sTilde, hgt_sTilde k hk⟩, hp_sTilde⟩

/-- The champagne level `equalizeLevelWith` solves `pouredVolume H i bVals t = H.eWeight (i : E)`
for any valid pivot selector `pick`. -/
theorem pouredVolume_equalizeLevelWith {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {bVals : H.verts → ℝ}
    (hb_nn : ∀ k : H.verts, (k : V) ∈ H.inc (i : E) → 0 ≤ bVals k)
    (pick : (B : Finset H.verts) → B.Nonempty → B) :
    pouredVolume H i bVals (equalizeLevelWith H i bVals pick) = H.eWeight (i : E) :=
  (equalizeLoop_pos_w_and_level hpos hinc hb_nn pick).2.2.2.2

/-- Pivot-invariance of the champagne level `equalizeLevelWith`. -/
theorem equalizeLevelWith_eq_of_pivots {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {bVals : H.verts → ℝ}
    (hb_nn : ∀ k : H.verts, (k : V) ∈ H.inc (i : E) → 0 ≤ bVals k)
    (pick₁ pick₂ : (B : Finset H.verts) → B.Nonempty → B) :
    equalizeLevelWith H i bVals pick₁ = equalizeLevelWith H i bVals pick₂ :=
  pouredVolume_unique hpos
    (pouredVolume_equalizeLevelWith hpos hinc hb_nn pick₁)
    (pouredVolume_equalizeLevelWith hpos hinc hb_nn pick₂)

/-- Matrix update produced by the Row Equalization Operation on hyperedge row `i` using pivot
selector `pick`. -/
noncomputable def rowEqualizeWith (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (i : H.edges)
    (pick : (B : Finset H.verts) → B.Nonempty → B) : Matrix H.edges H.verts ℝ :=
  Matrix.of fun r j ↦
    @ite ℝ (r = i) (Classical.dec _)
      (let res := equalizeLoop H i (rowRestSum A i) pick 0 0 0 (supportVerts H i)
       let sTilde := res.1 + (H.eWeight (i : E) - res.2.1) / res.2.2
       @ite ℝ ((j : V) ∈ H.inc (i : E) ∧ rowRestSum A i j ≤ res.1) (Classical.dec _)
         (sTilde - rowRestSum A i j) 0)
      (A r j)

/-- Canonical matrix update produced by the Row Equalization Operation on row `i`. -/
noncomputable def rowEqualize (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) : Matrix H.edges H.verts ℝ :=
  rowEqualizeWith H A i fun _ hB ↦ ⟨hB.choose, hB.choose_spec⟩

/-- Definitional unfolding of `rowEqualize`. -/
lemma rowEqualize_def (H : WeightedHypergraph V E) (A : Matrix H.edges H.verts ℝ)
    (i : H.edges) :
    rowEqualize H A i = rowEqualizeWith H A i fun _ hB ↦ ⟨hB.choose, hB.choose_spec⟩ := rfl

/-- Outside row `i`, `rowEqualizeWith H A i pick` leaves entries unchanged. -/
@[simp, grind =] lemma rowEqualizeWith_apply_ne (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) {i r : H.edges} (hri : r ≠ i) (j : H.verts)
    (pick : (B : Finset H.verts) → B.Nonempty → B) :
    rowEqualizeWith H A i pick r j = A r j := by
  change @ite ℝ (r = i) (Classical.dec _) _ (A r j) = A r j; exact cite_neg hri

/-- On row `i`, `rowEqualizeWith H A i pick` evaluates the capped level difference. -/
lemma rowEqualizeWith_apply_self (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) (j : H.verts)
    (pick : (B : Finset H.verts) → B.Nonempty → B) :
    rowEqualizeWith H A i pick i j =
      let res := equalizeLoop H i (rowRestSum A i) pick 0 0 0 (supportVerts H i)
      @ite ℝ ((j : V) ∈ H.inc (i : E) ∧ rowRestSum A i j ≤ res.1) (Classical.dec _)
        (equalizeLevelWith H i (rowRestSum A i) pick - rowRestSum A i j) 0 := by
  change @ite ℝ (i = i) (Classical.dec _) _ (A i j) = _; rw [cite_pos (rfl : i = i)]; rfl

/-- Outside row `i`, `rowEqualize H A i` leaves entries unchanged. -/
@[simp, grind =] lemma rowEqualize_apply_ne (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) {i r : H.edges} (hri : r ≠ i) (j : H.verts) :
    rowEqualize H A i r j = A r j := rowEqualizeWith_apply_ne H A hri j _

/-- On row `i`, `rowEqualizeWith H A i pick` agrees with `max (\tilde{s} - b_j) 0` on
`(j : V) \in H.\mathrm{inc} (i : E)` and `0` elsewhere. -/
lemma rowEqualizeWith_apply_eq_max {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hnn : ∀ r j, 0 ≤ A r j) (j : H.verts) (pick : (B : Finset H.verts) → B.Nonempty → B) :
    rowEqualizeWith H A i pick i j =
      @ite ℝ ((j : V) ∈ H.inc (i : E)) (Classical.dec _)
        (max (equalizeLevelWith H i (rowRestSum A i) pick - rowRestSum A i j) 0) 0 := by
  have hb_nn : ∀ k : H.verts, (k : V) ∈ H.inc (i : E) → 0 ≤ rowRestSum A i k :=
    fun k _ ↦ rowRestSum_nonneg i k fun r ↦ hnn r k
  have hspec := equalizeLoop_pos_w_and_level hpos hinc hb_nn pick
  rw [rowEqualizeWith_apply_self]; dsimp only
  set res := equalizeLoop H i (rowRestSum A i) pick 0 0 0 (supportVerts H i)
  by_cases hj : (j : V) ∈ H.inc (i : E)
  · rw [cite_pos hj]
    by_cases hjb : rowRestSum A i j ≤ res.1
    · rw [cite_pos ⟨hj, hjb⟩, max_eq_left (sub_nonneg.mpr ((hspec.2.2.2.1 j hj).1 hjb))]
    · rw [cite_neg (fun h ↦ hjb h.2),
        max_eq_right (sub_nonpos.mpr ((hspec.2.2.2.1 j hj).2 (lt_of_not_ge hjb)).le)]
  · rw [cite_neg hj, cite_neg (fun h ↦ hj h.1)]

/-- Pivot-invariance of `rowEqualizeWith`: any valid pivot rule produces the exact same matrix
`rowEqualize H A i`. -/
theorem rowEqualizeWith_eq_rowEqualize {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hnn : ∀ r j, 0 ≤ A r j) (pick : (B : Finset H.verts) → B.Nonempty → B) :
    rowEqualizeWith H A i pick = rowEqualize H A i := by
  ext r j
  by_cases hri : r = i
  · subst hri
    rw [rowEqualizeWith_apply_eq_max hpos hinc hnn j pick, rowEqualize_def,
      rowEqualizeWith_apply_eq_max hpos hinc hnn j _, equalizeLevelWith_eq_of_pivots hpos hinc
        (fun k _ ↦ rowRestSum_nonneg r k fun s ↦ hnn s k) pick _]
  · rw [rowEqualizeWith_apply_ne H A hri j pick, rowEqualize_apply_ne H A hri j]

/-- On row `i`, `rowEqualize H A i` evaluates via `max (\tilde{s} - b_j) 0` on `H.inc i`. -/
lemma rowEqualize_apply_eq_max {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hnn : ∀ r j, 0 ≤ A r j) (j : H.verts) :
    rowEqualize H A i i j =
      @ite ℝ ((j : V) ∈ H.inc (i : E)) (Classical.dec _)
        (max (equalizeLevel H i (rowRestSum A i) - rowRestSum A i j) 0) 0 :=
  rowEqualizeWith_apply_eq_max hpos hinc hnn j _

/-- Off-row remainder `rowRestSum` is invariant under `rowEqualize H A i`. -/
@[simp, grind =] lemma rowRestSum_rowEqualize {H : WeightedHypergraph V E}
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) (j : H.verts) :
    rowRestSum (rowEqualize H A i) i j = rowRestSum A i j := by
  classical
  rw [rowRestSum_eq_sum_erase, rowRestSum_eq_sum_erase]
  exact Finset.sum_congr rfl fun r hr ↦ rowEqualize_apply_ne H A (Finset.ne_of_mem_erase hr) j

/-- Column sum identity after `rowEqualize`: `s'_j = b_j + a'_{ij}`. -/
lemma colSum_rowEqualize_eq_add {H : WeightedHypergraph V E}
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) (j : H.verts) :
    colSum (rowEqualize H A i) j = rowRestSum A i j + rowEqualize H A i i j := by
  rw [← rowRestSum_rowEqualize A i j, rowRestSum_add_apply]

/-- Row Equalization preserves the support-matrix conditions, including row weight conservation
`\sum_j w_j a'_{ij} = u_i`. -/
theorem isSupportMatrix_rowEqualize {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hA : H.IsSupportMatrix A) : H.IsSupportMatrix (rowEqualize H A i) := by
  rw [isSupportMatrix_iff]
  refine ⟨fun r j ↦ ?_, fun r j hj ↦ ?_, fun r ↦ ?_⟩
  · by_cases hri : r = i
    · subst hri; rw [rowEqualize_apply_eq_max hpos hinc hA.nonneg j]
      by_cases hj : (j : V) ∈ H.inc (r : E)
      · rw [cite_pos hj]; exact le_max_right _ _
      · rw [cite_neg hj]
    · rw [rowEqualize_apply_ne H A hri j]; exact hA.nonneg r j
  · by_cases hri : r = i
    · subst hri; rw [rowEqualize_apply_eq_max hpos hinc hA.nonneg j, cite_neg hj]
    · rw [rowEqualize_apply_ne H A hri j]; exact hA.eq_zero_of_notMem r j hj
  · by_cases hri : r = i
    · subst hri
      have hterm : ∀ j : H.verts, H.vWeight j * rowEqualize H A r r j =
          @ite ℝ ((j : V) ∈ H.inc (r : E)) (Classical.dec _)
            (H.vWeight j * max (equalizeLevel H r (rowRestSum A r) - rowRestSum A r j) 0) 0 := by
        intro j; rw [rowEqualize_apply_eq_max hpos hinc hA.nonneg j]
        by_cases hj : (j : V) ∈ H.inc (r : E)
        · rw [cite_pos hj, cite_pos hj]
        · rw [cite_neg hj, cite_neg hj, mul_zero]
      simp_rw [hterm]; rw [← pouredVolume_def, equalizeLevel_def]
      exact pouredVolume_equalizeLevelWith hpos hinc
        (fun k _ ↦ rowRestSum_nonneg r k fun s ↦ hA.nonneg s k) _
    · simp_rw [rowEqualize_apply_ne H A hri _]; exact hA.weighted_row_sum r

/-- Characterization of when `rowEqualize H A i i j = 0` for `(j : V) \in H.\mathrm{inc} (i : E)`:
precisely when `equalizeLevel H i (rowRestSum A i) \le rowRestSum A i j`. -/
lemma rowEqualize_eq_zero_iff {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hA : H.IsSupportMatrix A) {j : H.verts} (hj : (j : V) ∈ H.inc (i : E)) :
    rowEqualize H A i i j = 0 ↔ equalizeLevel H i (rowRestSum A i) ≤ rowRestSum A i j := by
  rw [rowEqualize_apply_eq_max hpos hinc hA.nonneg j, cite_pos hj, max_eq_right_iff, sub_nonpos]

/-- Property (1) of Row Equalization: every nonzero entry in the equalized row has column sum
equal to `\tilde{s}`. -/
theorem colSum_rowEqualize_eq_of_ne_zero {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hA : H.IsSupportMatrix A) {j : H.verts} (hne : rowEqualize H A i i j ≠ 0) :
    colSum (rowEqualize H A i) j = equalizeLevel H i (rowRestSum A i) := by
  have hj : (j : V) ∈ H.inc (i : E) := by
    by_contra hnot
    exact hne ((isSupportMatrix_rowEqualize hpos hinc hA).eq_zero_of_notMem i j hnot)
  have hlt : rowRestSum A i j < equalizeLevel H i (rowRestSum A i) := by
    by_contra hle
    exact hne ((rowEqualize_eq_zero_iff hpos hinc hA hj).mpr (not_lt.mp hle))
  rw [colSum_rowEqualize_eq_add, rowEqualize_apply_eq_max hpos hinc hA.nonneg j,
    cite_pos hj, max_eq_left (sub_nonneg.mpr hlt.le)]
  ring

/-- Property (2) of Row Equalization: every zero entry on `H.\mathrm{inc} (i : E)` in the equalized
row has column sum at least `\tilde{s}`. -/
theorem equalizeLevel_le_colSum_rowEqualize_of_eq_zero {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {i : H.edges} (hinc : (H.inc (i : E)).Nonempty)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {j : H.verts} (hj : (j : V) ∈ H.inc (i : E)) (hzero : rowEqualize H A i i j = 0) :
    equalizeLevel H i (rowRestSum A i) ≤ colSum (rowEqualize H A i) j := by
  rw [colSum_rowEqualize_eq_add, hzero, add_zero]
  exact (rowEqualize_eq_zero_iff hpos hinc hA hj).mp hzero

/-- Column sums outside `H.\mathrm{inc} (i : E)` are unchanged by `rowEqualize H A i`. -/
lemma colSum_rowEqualize_eq_of_notMem {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hA : H.IsSupportMatrix A) {j : H.verts} (hj : (j : V) ∉ H.inc (i : E)) :
    colSum (rowEqualize H A i) j = colSum A j := by
  rw [colSum_rowEqualize_eq_add,
    (isSupportMatrix_rowEqualize hpos hinc hA).eq_zero_of_notMem i j hj,
    add_zero, rowRestSum_def, hA.eq_zero_of_notMem i j hj, sub_zero]

/-- The equalized level `\tilde{s}` never exceeds `s_{\max}(A)`. -/
theorem equalizeLevel_le_sMax {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hA : H.IsSupportMatrix A) :
    equalizeLevel H i (rowRestSum A i) ≤ sMax A := by
  by_contra hlt
  push Not at hlt
  have hlt_entry : ∀ j : H.verts, (j : V) ∈ H.inc (i : E) → A i j < rowEqualize H A i i j := by
    intro j hj
    have hbj : rowRestSum A i j < equalizeLevel H i (rowRestSum A i) := by
      linarith [rowRestSum_add_apply A i j, colSum_le_sMax A j, hA.nonneg i j]
    have hne : rowEqualize H A i i j ≠ 0 := fun hz ↦ by
      linarith [(rowEqualize_eq_zero_iff hpos hinc hA hj).mp hz]
    have hs := colSum_rowEqualize_eq_of_ne_zero hpos hinc hA hne
    rw [colSum_rowEqualize_eq_add] at hs; linarith [rowRestSum_add_apply A i j, colSum_le_sMax A j]
  obtain ⟨j₀, hj₀⟩ := supportVerts_nonempty hinc
  have hweighted_lt :
      ∑ j : H.verts, H.vWeight j * A i j <
        ∑ j : H.verts, H.vWeight j * rowEqualize H A i i j := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀,
      mul_lt_mul_of_pos_left (hlt_entry j₀ (mem_supportVerts_iff.mp hj₀))
        (hpos.vWeight_pos j₀.2)⟩
    by_cases hj : (j : V) ∈ H.inc (i : E)
    · exact mul_le_mul_of_nonneg_left (hlt_entry j hj).le (hpos.vWeight_nonneg j.2)
    · rw [hA.eq_zero_of_notMem i j hj,
        (isSupportMatrix_rowEqualize hpos hinc hA).eq_zero_of_notMem i j hj]
  linarith [hA.weighted_row_sum i, (isSupportMatrix_rowEqualize hpos hinc hA).weighted_row_sum i]

/-- Non-increase of `s_{\max}` under Row Equalization: `s_{\max}(A') \le s_{\max}(A)`. -/
theorem sMax_rowEqualize_le {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hA : H.IsSupportMatrix A) : sMax (rowEqualize H A i) ≤ sMax A := by
  have hne : Nonempty H.verts := by
    obtain ⟨v, hv⟩ := hinc; exact ⟨⟨v, H.inc_subset_verts i.2 hv⟩⟩
  rw [sMax_le_iff]; intro j
  by_cases hzero : rowEqualize H A i i j = 0
  · rw [colSum_rowEqualize_eq_add, hzero, add_zero]
    linarith [rowRestSum_add_apply A i j, colSum_le_sMax A j, hA.nonneg i j]
  · rw [colSum_rowEqualize_eq_of_ne_zero hpos hinc hA hzero]
    exact equalizeLevel_le_sMax hpos hinc hA

/-- Characterization of when `\tilde{s} = s_{\max}(A)`: precisely when every vertex in
`H.\mathrm{inc} (i : E)` already attains `colSum A j = sMax A`. -/
theorem equalizeLevel_eq_sMax_iff {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {i : H.edges} (hinc : (H.inc (i : E)).Nonempty) {A : Matrix H.edges H.verts ℝ}
    (hA : H.IsSupportMatrix A) :
    equalizeLevel H i (rowRestSum A i) = sMax A ↔
      ∀ j : H.verts, (j : V) ∈ H.inc (i : E) → colSum A j = sMax A := by
  constructor
  · intro heq
    set A' := rowEqualize H A i
    have hA' := isSupportMatrix_rowEqualize hpos hinc hA
    have hle_entry : ∀ j : H.verts, A i j ≤ A' i j := fun j ↦ by
      by_cases hj : (j : V) ∈ H.inc (i : E)
      · by_cases hzero : A' i j = 0
        · have hb_ge := heq ▸ (rowEqualize_eq_zero_iff hpos hinc hA hj).mp hzero
          linarith [rowRestSum_add_apply A i j, colSum_le_sMax A j, hA.nonneg i j]
        · have hs := colSum_rowEqualize_eq_of_ne_zero hpos hinc hA hzero
          rw [colSum_rowEqualize_eq_add, heq] at hs
          linarith [rowRestSum_add_apply A i j, colSum_le_sMax A j]
      · rw [hA.eq_zero_of_notMem i j hj]; exact hA'.nonneg i j
    have heq_entry : ∀ j : H.verts, (j : V) ∈ H.inc (i : E) → A i j = A' i j := fun j _ ↦ by
      by_contra hne
      have hweighted_lt :
          ∑ k : H.verts, H.vWeight k * A i k < ∑ k : H.verts, H.vWeight k * A' i k :=
        Finset.sum_lt_sum
          (fun k _ ↦ mul_le_mul_of_nonneg_left (hle_entry k) (hpos.vWeight_nonneg k.2))
          ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left
            (lt_of_le_of_ne (hle_entry j) hne) (hpos.vWeight_pos j.2)⟩
      linarith [hA.weighted_row_sum i, hA'.weighted_row_sum i]
    intro j hj
    by_cases hzero : A' i j = 0
    · have hb_ge := heq ▸ (rowEqualize_eq_zero_iff hpos hinc hA hj).mp hzero
      linarith [rowRestSum_add_apply A i j, colSum_le_sMax A j, (heq_entry j hj).trans hzero]
    · have hs := colSum_rowEqualize_eq_of_ne_zero hpos hinc hA hzero
      dsimp only [A'] at heq_entry
      rw [colSum_rowEqualize_eq_add, ← heq_entry j hj, rowRestSum_add_apply, heq] at hs; exact hs
  · intro hall
    have hb_nn : ∀ k : H.verts, (k : V) ∈ H.inc (i : E) → 0 ≤ rowRestSum A i k :=
      fun k _ ↦ rowRestSum_nonneg i k fun r ↦ hA.nonneg r k
    have hp_sMax : pouredVolume H i (rowRestSum A i) (sMax A) = H.eWeight (i : E) := by
      rw [pouredVolume_def]
      have hterm : ∀ j : H.verts, @ite ℝ ((j : V) ∈ H.inc (i : E)) (Classical.dec _)
          (H.vWeight j * max (sMax A - rowRestSum A i j) 0) 0 = H.vWeight j * A i j := fun j ↦ by
        by_cases hj : (j : V) ∈ H.inc (i : E)
        · have hdiff : sMax A - rowRestSum A i j = A i j := by
            linarith [hall j hj, rowRestSum_add_apply A i j]
          rw [cite_pos hj, hdiff, max_eq_left (hA.nonneg i j)]
        · rw [cite_neg hj, hA.eq_zero_of_notMem i j hj, mul_zero]
      simp_rw [hterm]; exact hA.weighted_row_sum i
    rw [equalizeLevel_def]
    exact pouredVolume_unique hpos (pouredVolume_equalizeLevelWith hpos hinc hb_nn _) hp_sMax

/-- Strict local improvement on row `i`: if some vertex of `H.\mathrm{inc} (i : E)` has
column sum strictly below `s_{\max}(A)`, then every nonzero entry in the equalized row has
column sum strictly below `s_{\max}(A)`. -/
theorem colSum_rowEqualize_lt_sMax_of_exists_lt {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {i : H.edges} (hinc : (H.inc (i : E)).Nonempty)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (hlt : ∃ k : H.verts, (k : V) ∈ H.inc (i : E) ∧ colSum A k < sMax A) :
    equalizeLevel H i (rowRestSum A i) < sMax A ∧
      ∀ j : H.verts, rowEqualize H A i i j ≠ 0 → colSum (rowEqualize H A i) j < sMax A := by
  have hle := equalizeLevel_le_sMax hpos hinc hA
  have hne : equalizeLevel H i (rowRestSum A i) ≠ sMax A := fun heq ↦ by
    obtain ⟨k, hk, _⟩ := hlt; linarith [(equalizeLevel_eq_sMax_iff hpos hinc hA).mp heq k hk]
  have hlt_lvl := lt_of_le_of_ne hle hne
  refine ⟨hlt_lvl, fun j hj ↦ ?_⟩
  rw [colSum_rowEqualize_eq_of_ne_zero hpos hinc hA hj]; exact hlt_lvl

end Step1

/-! ### Step 2: Row-sweep iteration -/

section Step2

variable {V E : Type*}

/-- Applies `rowEqualize` sequentially across a list `L` of active hyperedges. -/
noncomputable def sweepRows (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) : List H.edges → Matrix H.edges H.verts ℝ
  | [] => A
  | i :: L => sweepRows H (rowEqualize H A i) L

/-- Base case of `sweepRows`. -/
@[simp, grind =] lemma sweepRows_nil (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) : sweepRows H A [] = A := rfl

/-- Recursive step of `sweepRows`. -/
@[simp, grind =] lemma sweepRows_cons (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) (L : List H.edges) :
    sweepRows H A (i :: L) = sweepRows H (rowEqualize H A i) L := rfl

/-- Sweeping across any list of rows preserves `IsSupportMatrix`. -/
theorem isSupportMatrix_sweepRows {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hs : H.IsStanding) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) :
    ∀ L : List H.edges, H.IsSupportMatrix (sweepRows H A L)
  | [] => hA
  | i :: L => isSupportMatrix_sweepRows hpos hs
      (isSupportMatrix_rowEqualize hpos (hs.inc_nonempty i.2) hA) L

/-- Sweeping across any list of rows does not increase `s_{\max}`. -/
theorem sMax_sweepRows_le {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hs : H.IsStanding) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) :
    ∀ L : List H.edges, sMax (sweepRows H A L) ≤ sMax A
  | [] => le_rfl
  | i :: L =>
    (sMax_sweepRows_le hpos hs (isSupportMatrix_rowEqualize hpos (hs.inc_nonempty i.2) hA) L).trans
      (sMax_rowEqualize_le hpos (hs.inc_nonempty i.2) hA)

/-- Iterates `sweepRows H · L` for `n` full sweeps starting from support matrix `A`. -/
noncomputable def sweepIter (H : WeightedHypergraph V E) (L : List H.edges) (n : ℕ)
    (A : Matrix H.edges H.verts ℝ) : Matrix H.edges H.verts ℝ :=
  (fun M ↦ sweepRows H M L)^[n] A

/-- Definitional unfolding of `sweepIter`. -/
lemma sweepIter_def (H : WeightedHypergraph V E) (L : List H.edges) (n : ℕ)
    (A : Matrix H.edges H.verts ℝ) :
    sweepIter H L n A = (fun M ↦ sweepRows H M L)^[n] A := rfl

/-- Zero iterations of `sweepIter` return `A`. -/
@[simp, grind =] lemma sweepIter_zero (H : WeightedHypergraph V E) (L : List H.edges)
    (A : Matrix H.edges H.verts ℝ) : sweepIter H L 0 A = A := rfl

/-- Successor identity for `sweepIter`. -/
lemma sweepIter_succ (H : WeightedHypergraph V E) (L : List H.edges) (n : ℕ)
    (A : Matrix H.edges H.verts ℝ) :
    sweepIter H L (n + 1) A = sweepRows H (sweepIter H L n A) L :=
  Function.iterate_succ_apply' (fun M ↦ sweepRows H M L) n A

/-- Iterated row sweeps preserve `IsSupportMatrix`. -/
theorem isSupportMatrix_sweepIter {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hs : H.IsStanding) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (L : List H.edges) : ∀ n : ℕ, H.IsSupportMatrix (sweepIter H L n A)
  | 0 => hA
  | n + 1 => by
    rw [sweepIter_succ]; exact isSupportMatrix_sweepRows hpos hs
      (isSupportMatrix_sweepIter hpos hs hA L n) L

/-- Iterated row sweeps do not increase `s_{\max}`. -/
theorem sMax_sweepIter_le {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hs : H.IsStanding) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (L : List H.edges) : ∀ n : ℕ, sMax (sweepIter H L n A) ≤ sMax A
  | 0 => le_rfl
  | n + 1 => by
    rw [sweepIter_succ]
    exact (sMax_sweepRows_le hpos hs (isSupportMatrix_sweepIter hpos hs hA L n) L).trans
      (sMax_sweepIter_le hpos hs hA L n)

end Step2

/-! ### Step 3: Closure subgraph extraction and unweighted optimality gap certificate -/

section Step3

variable {V E : Type*}

/-- Selects a vertex in `H.verts` attaining the maximum column sum `s_{\max}(A)`. -/
noncomputable def maxColVertex (H : WeightedHypergraph V E) (A : Matrix H.edges H.verts ℝ)
    (hV : H.verts.Nonempty) : H.verts :=
  (exists_colSum_eq_sMax A hV).choose

/-- `maxColVertex H A hV` attains `sMax A`. -/
@[simp, grind =] lemma colSum_maxColVertex (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty) :
    colSum A (maxColVertex H A hV) = sMax A :=
  (exists_colSum_eq_sMax A hV).choose_spec

/-- Hyperedges `e \in H.\mathrm{edges}` with at least one nonzero entry `A i j \neq 0` in a
column `j` with `(j : V) \in V'`. -/
noncomputable def extractEdgesStep (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (V' : Finset V) : Finset E :=
  @Finset.filter E
    (fun e ↦ ∃ (i : H.edges) (j : H.verts), (i : E) = e ∧ (j : V) ∈ V' ∧ A i j ≠ 0)
    (Classical.decPred _) H.edges

/-- Membership characterization of `extractEdgesStep H A V'`. -/
@[simp, grind =] lemma mem_extractEdgesStep_iff {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} {V' : Finset V} {e : E} :
    e ∈ extractEdgesStep H A V' ↔
      ∃ (i : H.edges) (j : H.verts), (i : E) = e ∧ (j : V) ∈ V' ∧ A i j ≠ 0 := by
  rw [extractEdgesStep, mem_cfilter]
  exact ⟨fun h ↦ h.2, fun ⟨i, j, hi, hj, hne⟩ ↦ ⟨hi ▸ i.2, i, j, hi, hj, hne⟩⟩

/-- Every hyperedge in `extractEdgesStep H A V'` belongs to `H.edges`. -/
lemma extractEdgesStep_subset_edges (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (V' : Finset V) :
    extractEdgesStep H A V' ⊆ H.edges := cfilter_subset

/-- Extends vertex set `V'` by adjoining `H.\mathrm{inc} e` for every hyperedge
`e \in \mathrm{extractEdgesStep} H A V'`. -/
noncomputable def extractVertsStep (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (V' : Finset V) : Finset V :=
  let _ := Classical.decEq V
  V' ∪ (extractEdgesStep H A V').biUnion H.inc

/-- Membership characterization of `extractVertsStep H A V'`. -/
@[simp, grind =] lemma mem_extractVertsStep_iff {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} {V' : Finset V} {v : V} :
    v ∈ extractVertsStep H A V' ↔ v ∈ V' ∨ ∃ e ∈ extractEdgesStep H A V', v ∈ H.inc e := by
  classical
  unfold extractVertsStep
  simp only [Finset.mem_union, Finset.mem_biUnion]

/-- `V'` is always contained in `extractVertsStep H A V'`. -/
lemma subset_extractVertsStep (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (V' : Finset V) : V' ⊆ extractVertsStep H A V' :=
  fun _ hv ↦ mem_extractVertsStep_iff.mpr (Or.inl hv)

/-- If `V' \subseteq H.\mathrm{verts}`, then
`extractVertsStep H A V' \subseteq H.\mathrm{verts}`. -/
lemma extractVertsStep_subset_verts {H : WeightedHypergraph V E}
    (A : Matrix H.edges H.verts ℝ) {V' : Finset V} (hV' : V' ⊆ H.verts) :
    extractVertsStep H A V' ⊆ H.verts := by
  intro v hv
  rcases mem_extractVertsStep_iff.mp hv with hv' | ⟨e, he, hve⟩
  · exact hV' hv'
  · exact H.inc_subset_verts (extractEdgesStep_subset_edges H A V' he) hve

private lemma iterate_extractVertsStep_subset_verts {H : WeightedHypergraph V E}
    (A : Matrix H.edges H.verts ℝ) {V₀ : Finset V} (hV₀ : V₀ ⊆ H.verts) :
    ∀ t : ℕ, (extractVertsStep H A)^[t] V₀ ⊆ H.verts
  | 0 => hV₀
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact extractVertsStep_subset_verts A (iterate_extractVertsStep_subset_verts A hV₀ t)

private lemma iterate_extractVertsStep_eq_of_eq (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (V₀ : Finset V) {t₀ : ℕ}
    (hfix : extractVertsStep H A ((extractVertsStep H A)^[t₀] V₀) =
      (extractVertsStep H A)^[t₀] V₀) :
    ∀ d : ℕ, (extractVertsStep H A)^[t₀ + d] V₀ = (extractVertsStep H A)^[t₀] V₀
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply',
      iterate_extractVertsStep_eq_of_eq H A V₀ hfix d, hfix]

private lemma extractVertsStep_fixpoint_at_card {H : WeightedHypergraph V E}
    (A : Matrix H.edges H.verts ℝ) {V₀ : Finset V} (hV₀ : V₀ ⊆ H.verts) :
    extractVertsStep H A ((extractVertsStep H A)^[#H.verts] V₀) =
      (extractVertsStep H A)^[#H.verts] V₀ := by
  by_contra hnot
  have hchain : ∀ t ≤ #H.verts, t ≤ #((extractVertsStep H A)^[t] V₀) := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hne_t : extractVertsStep H A ((extractVertsStep H A)^[t] V₀) ≠
          (extractVertsStep H A)^[t] V₀ := fun hfix ↦ by
        have heq := iterate_extractVertsStep_eq_of_eq H A V₀ hfix (#H.verts - t)
        rw [Nat.add_sub_of_le (Nat.le_of_succ_le ht)] at heq; exact hnot (by rw [heq, hfix])
      have hlt : #((extractVertsStep H A)^[t] V₀) < #((extractVertsStep H A)^[t + 1] V₀) := by
        rw [Function.iterate_succ_apply']
        exact Finset.card_lt_card ⟨subset_extractVertsStep H A _, fun hsub ↦
          hne_t (Finset.Subset.antisymm hsub (subset_extractVertsStep H A _))⟩
      have iht := ih (Nat.le_of_succ_le ht); omega
  have hcard_top := hchain #H.verts le_rfl
  have hlt_top : #((extractVertsStep H A)^[#H.verts] V₀) <
      #(extractVertsStep H A ((extractVertsStep H A)^[#H.verts] V₀)) :=
    Finset.card_lt_card ⟨subset_extractVertsStep H A _, fun hsub ↦
      hnot (Finset.Subset.antisymm hsub (subset_extractVertsStep H A _))⟩
  have hsub_verts : #(extractVertsStep H A ((extractVertsStep H A)^[#H.verts] V₀)) ≤ #H.verts :=
    Finset.card_le_card
      (extractVertsStep_subset_verts A (iterate_extractVertsStep_subset_verts A hV₀ #H.verts))
  omega

/-- Vertex set `V_\alpha` extracted by iterating `extractVertsStep H A` `#H.\mathrm{verts}` times
starting from `{maxColVertex H A hV}`. -/
noncomputable def extractVerts (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty) : Finset V :=
  (extractVertsStep H A)^[#H.verts] {(maxColVertex H A hV : V)}

/-- Hyperedge set `E_\alpha` extracted from `extractVerts H A hV`. -/
noncomputable def extractEdges (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty) : Finset E :=
  extractEdgesStep H A (extractVerts H A hV)

/-- Definitional unfolding of `extractVerts`. -/
lemma extractVerts_def (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty) :
    extractVerts H A hV = (extractVertsStep H A)^[#H.verts] {(maxColVertex H A hV : V)} := rfl

/-- Definitional unfolding of `extractEdges`. -/
lemma extractEdges_def (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty) :
    extractEdges H A hV = extractEdgesStep H A (extractVerts H A hV) := rfl

private lemma subset_iterate_extractVertsStep (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (V₀ : Finset V) :
    ∀ t : ℕ, V₀ ⊆ (extractVertsStep H A)^[t] V₀
  | 0 => Finset.Subset.refl _
  | t + 1 => (subset_iterate_extractVertsStep H A V₀ t).trans (by
      rw [Function.iterate_succ_apply']; exact subset_extractVertsStep H A _)

/-- The initial maximum-column-sum vertex belongs to `extractVerts H A hV`. -/
lemma maxColVertex_mem_extractVerts (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty) :
    (maxColVertex H A hV : V) ∈ extractVerts H A hV :=
  subset_iterate_extractVertsStep H A _ #H.verts (Finset.mem_singleton_self _)

/-- `extractVerts H A hV` is nonempty. -/
lemma extractVerts_nonempty (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty) : (extractVerts H A hV).Nonempty :=
  ⟨(maxColVertex H A hV : V), maxColVertex_mem_extractVerts H A hV⟩

/-- `extractVerts H A hV` is a fixed point of `extractVertsStep H A`. -/
theorem extractVertsStep_extractVerts (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty) :
    extractVertsStep H A (extractVerts H A hV) = extractVerts H A hV :=
  extractVertsStep_fixpoint_at_card A (Finset.singleton_subset_iff.mpr (maxColVertex H A hV).2)

/-- Closure of `extractEdges H A hV` with respect to nonzero entries of `A` in `extractVerts`. -/
theorem extract_closed_edges {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} {hV : H.verts.Nonempty}
    {i : H.edges} {j : H.verts} (hj : (j : V) ∈ extractVerts H A hV) (hne : A i j ≠ 0) :
    (i : E) ∈ extractEdges H A hV := by
  rw [extractEdges_def, mem_extractEdgesStep_iff]; exact ⟨i, j, rfl, hj, hne⟩

/-- Closure of `extractVerts H A hV` under hyperedge supports in `extractEdges H A hV`. -/
theorem extract_closed_verts (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty)
    {e : E} (he : e ∈ extractEdges H A hV) : H.inc e ⊆ extractVerts H A hV := fun _ hv ↦ by
  rw [← extractVertsStep_extractVerts H A hV, mem_extractVertsStep_iff]; exact Or.inr ⟨e, he, hv⟩

/-- `(extractVerts H A hV, extractEdges H A hV)` is a valid subhypergraph pair of `H`. -/
theorem isSubhypergraphPair_extract (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (hV : H.verts.Nonempty) :
    H.IsSubhypergraphPair (extractVerts H A hV) (extractEdges H A hV) := by
  rw [isSubhypergraphPair_iff]
  exact ⟨iterate_extractVertsStep_subset_verts A
      (Finset.singleton_subset_iff.mpr (maxColVertex H A hV).2) #H.verts,
    extractEdgesStep_subset_edges H A _, fun e he ↦ extract_closed_verts H A hV he⟩

/-- Because all off-block entries on `extractVerts \times (H.edges \ extractEdges)` vanish,
`\mathrm{wt}(E_\alpha)` equals the vertex-weighted sum of column sums over `V_\alpha`. -/
theorem wtE_extractEdges_eq_sum_colSum {H : WeightedHypergraph V E}
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) (hV : H.verts.Nonempty) :
    H.wtE (extractEdges H A hV) =
      ∑ v ∈ (extractVerts H A hV).attach,
        H.vWeight v.1 * colSum A ⟨v.1, (isSubhypergraphPair_extract H A hV).1 v.2⟩ := by
  classical
  have hsub := isSubhypergraphPair_extract H A hV
  rw [sum_vWeight_mul_colSum_attach_eq hA hsub]
  have hzero :
      ∑ v ∈ (extractVerts H A hV).attach,
        ∑ e ∈ (H.edges \ extractEdges H A hV).attach,
          H.vWeight v.1 * A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hsub.1 v.2⟩ = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    have ha_zero : A ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ ⟨v.1, hsub.1 v.2⟩ = 0 := by
      by_contra hne
      exact (Finset.mem_sdiff.mp e.2).2 (extract_closed_edges v.2 hne)
    rw [ha_zero, mul_zero]
  rw [hzero, add_zero]

/-- **Unweighted optimality gap certificate.** For an unweighted hypergraph `H` and any pair
`(V', E')` whose density `\alpha(V', E')` is a rational `n / d` (`0 < d`), if a support matrix
`A` satisfies `s_{\max}(A) - \alpha(V', E') < 1 / (d |V|)`, then no nonempty-vertex
subhypergraph of `H` has density exceeding `\alpha(V', E')`. -/
theorem unweighted_optimality_certificate {base : MultiHypergraph V E}
    {V' : Finset V} {E' : Finset E} {d : ℕ} (hd : 0 < d)
    (hrat : ∃ n : ℤ, (ofMultiHypergraph base).pairAlpha V' E' = (n : ℝ) / d)
    {A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ}
    (hA : (ofMultiHypergraph base).IsSupportMatrix A)
    (hgap : sMax A - (ofMultiHypergraph base).pairAlpha V' E' <
      1 / ((d : ℝ) * (#(ofMultiHypergraph base).verts : ℝ))) :
    ∀ V'' E'', (ofMultiHypergraph base).IsSubhypergraphPair V'' E'' → V''.Nonempty →
      (ofMultiHypergraph base).pairAlpha V'' E'' ≤ (ofMultiHypergraph base).pairAlpha V' E' := by
  intro V'' E'' hsub'' hV''
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := hrat
  have hle_sMax := pairAlpha_le_sMax_of_isSupportMatrix
    (ofMultiHypergraph_hasPosWeights base) hA hsub'' hV''
  have hV''_pos : (0 : ℝ) < (#V'' : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hV'')
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hV''_le : (#V'' : ℝ) ≤ (#(ofMultiHypergraph base).verts : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub''.1
  have hden_pos : (0 : ℝ) < (d : ℝ) * (#V'' : ℝ) := mul_pos hd_pos hV''_pos
  have hlt_rat : (n : ℝ) / (d : ℝ) < (#E'' : ℝ) / (#V'' : ℝ) := by
    rwa [← hn, ← ofMultiHypergraph_pairAlpha base V'' E'']
  have hlt_mul : (n : ℝ) * (#V'' : ℝ) < (#E'' : ℝ) * (d : ℝ) := by
    rw [div_lt_div_iff₀ hd_pos hV''_pos] at hlt_rat; linarith
  have hone_int : (1 : ℤ) ≤ (#E'' : ℤ) * (d : ℤ) - n * (#V'' : ℤ) := by
    have : n * (#V'' : ℤ) < (#E'' : ℤ) * (d : ℤ) := by exact_mod_cast hlt_mul
    omega
  have hone_real : (1 : ℝ) ≤ (#E'' : ℝ) * (d : ℝ) - (n : ℝ) * (#V'' : ℝ) := by
    exact_mod_cast hone_int
  have hdiff_ge : 1 / ((d : ℝ) * (#V'' : ℝ)) ≤
      (ofMultiHypergraph base).pairAlpha V'' E'' - (ofMultiHypergraph base).pairAlpha V' E' := by
    rw [hn, ofMultiHypergraph_pairAlpha, div_le_iff₀ hden_pos]
    have hEq : ((#E'' : ℝ) / (#V'' : ℝ) - (n : ℝ) / (d : ℝ)) * ((d : ℝ) * (#V'' : ℝ)) =
        (#E'' : ℝ) * (d : ℝ) - (n : ℝ) * (#V'' : ℝ) := by field_simp
    linarith
  have hinv_le : 1 / ((d : ℝ) * (#(ofMultiHypergraph base).verts : ℝ)) ≤
      1 / ((d : ℝ) * (#V'' : ℝ)) :=
    one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left hV''_le hd_pos.le)
  linarith

/-- Specialization of `unweighted_optimality_certificate` taking denominator `d = #V'`. -/
theorem unweighted_optimality_certificate_card {base : MultiHypergraph V E}
    {V' : Finset V} {E' : Finset E} (hV' : V'.Nonempty)
    {A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ}
    (hA : (ofMultiHypergraph base).IsSupportMatrix A)
    (hgap : sMax A - (ofMultiHypergraph base).pairAlpha V' E' <
      1 / ((#V' : ℝ) * (#(ofMultiHypergraph base).verts : ℝ))) :
    ∀ V'' E'', (ofMultiHypergraph base).IsSubhypergraphPair V'' E'' → V''.Nonempty →
      (ofMultiHypergraph base).pairAlpha V'' E'' ≤ (ofMultiHypergraph base).pairAlpha V' E' :=
  unweighted_optimality_certificate (Finset.Nonempty.card_pos hV')
    ⟨(#E' : ℤ), by rw [ofMultiHypergraph_pairAlpha]; simp⟩ hA hgap

/-- Optimality of the extracted closure pair `(extractVerts, extractEdges)` on an unweighted
hypergraph under the gap bound `s_{\max}(A) - \alpha(H') < 1 / (d |V|)`. -/
theorem unweighted_optimality_certificate_extract {base : MultiHypergraph V E}
    (hV : (ofMultiHypergraph base).verts.Nonempty)
    {A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ}
    (hA : (ofMultiHypergraph base).IsSupportMatrix A) {d : ℕ} (hd : 0 < d)
    (hrat : ∃ n : ℤ, (ofMultiHypergraph base).pairAlpha
        (extractVerts (ofMultiHypergraph base) A hV)
        (extractEdges (ofMultiHypergraph base) A hV) = (n : ℝ) / d)
    (hgap : sMax A - (ofMultiHypergraph base).pairAlpha
        (extractVerts (ofMultiHypergraph base) A hV)
        (extractEdges (ofMultiHypergraph base) A hV) <
      1 / ((d : ℝ) * (#(ofMultiHypergraph base).verts : ℝ))) :
    (ofMultiHypergraph base).IsSubhypergraphPair
        (extractVerts (ofMultiHypergraph base) A hV)
        (extractEdges (ofMultiHypergraph base) A hV) ∧
      (extractVerts (ofMultiHypergraph base) A hV).Nonempty ∧
      ∀ V'' E'', (ofMultiHypergraph base).IsSubhypergraphPair V'' E'' → V''.Nonempty →
        (ofMultiHypergraph base).pairAlpha V'' E'' ≤ (ofMultiHypergraph base).pairAlpha
          (extractVerts (ofMultiHypergraph base) A hV)
          (extractEdges (ofMultiHypergraph base) A hV) :=
  ⟨isSubhypergraphPair_extract _ A hV, extractVerts_nonempty _ A hV,
    unweighted_optimality_certificate hd hrat hA hgap⟩

end Step3

/-! ### Worked six-column numerical example from Section 7 -/

section WorkedExample

/-- Two-edge weighted hypergraph realizing the six-column Row Equalization example (`w_j = 1`,
`u_0 = 1`, `u_1 = 6.7`). -/
noncomputable def section7ExampleH : WeightedHypergraph (Fin 6) (Fin 2) where
  base := ⟨Finset.univ, Finset.univ, fun _ ↦ Finset.univ, fun _ _ ↦ Finset.Subset.refl _,
    fun _ h ↦ False.elim (h (Finset.mem_univ _))⟩
  vWeight _ := 1
  eWeight | 0 => 1 | 1 => 67 / 10

/-- Initial row `0` values `a_j` in the Section 7 worked example. -/
noncomputable def section7ExRow0 : Fin 6 → ℝ
  | 0 => 3 / 10 | 1 => 1 / 10 | 2 => 3 / 10 | 3 => 15 / 100 | 4 => 1 / 10 | 5 => 5 / 100

/-- Initial row `1` values `b_j` in the Section 7 worked example. -/
noncomputable def section7ExRow1 : Fin 6 → ℝ
  | 0 => 15 / 10 | 1 => 14 / 10 | 2 => 1 | 3 => 75 / 100 | 4 => 9 / 10 | 5 => 115 / 100

/-- Initial support matrix `A` for the Section 7 worked example. -/
noncomputable def section7ExampleA : Matrix section7ExampleH.edges section7ExampleH.verts ℝ :=
  Matrix.of fun i j ↦ match i.1 with | 0 => section7ExRow0 j.1 | 1 => section7ExRow1 j.1

/-- Equalized row `0` values `a'_j` in the Section 7 worked example. -/
noncomputable def section7ExRow0After : Fin 6 → ℝ
  | 0 => 0 | 1 => 0 | 2 => 2 / 10 | 3 => 45 / 100 | 4 => 3 / 10 | 5 => 5 / 100

/-- Equalized column sums `s'_j` in the Section 7 worked example. -/
noncomputable def section7ExColAfter : Fin 6 → ℝ
  | 0 => 15 / 10 | 1 => 14 / 10 | 2 => 12 / 10 | 3 => 12 / 10 | 4 => 12 / 10 | 5 => 12 / 10

/-- Verification of the Section 7 six-column numerical example: `section7ExampleA` is a valid
support matrix with `s_{\max}(A) = 1.8`, Row Equalization on row `0` produces level
`\tilde{s} = 1.2`, new row `(0, 0, 0.2, 0.45, 0.3, 0.05)`, and new column sums
`(1.5, 1.4, 1.2, 1.2, 1.2, 1.2)`. -/
theorem section7Example_spec :
    section7ExampleH.HasPosWeights ∧ section7ExampleH.IsStanding ∧
      section7ExampleH.IsSupportMatrix section7ExampleA ∧ sMax section7ExampleA = 18 / 10 ∧
      equalizeLevel section7ExampleH ⟨(0 : Fin 2), Finset.mem_univ _⟩
        (rowRestSum section7ExampleA ⟨(0 : Fin 2), Finset.mem_univ _⟩) = 12 / 10 ∧
      (∀ j : section7ExampleH.verts,
        rowEqualize section7ExampleH section7ExampleA ⟨(0 : Fin 2), Finset.mem_univ _⟩
          ⟨(0 : Fin 2), Finset.mem_univ _⟩ j = section7ExRow0After j.1) ∧
      (∀ j : section7ExampleH.verts,
        colSum (rowEqualize section7ExampleH section7ExampleA
          ⟨(0 : Fin 2), Finset.mem_univ _⟩) j = section7ExColAfter j.1) ∧
      sMax (rowEqualize section7ExampleH section7ExampleA ⟨(0 : Fin 2), Finset.mem_univ _⟩) =
        15 / 10 := by
  have hneV : Nonempty section7ExampleH.verts := ⟨⟨(0 : Fin 6), Finset.mem_univ _⟩⟩
  have hpos : section7ExampleH.HasPosWeights :=
    ⟨fun _ _ ↦ by norm_num [section7ExampleH],
      fun e _ ↦ by fin_cases e <;> norm_num [section7ExampleH]⟩
  have hs : section7ExampleH.IsStanding :=
    ⟨fun _ _ ↦ ⟨(0 : Fin 2), Finset.mem_univ _, Finset.mem_univ _⟩,
      fun _ _ ↦ ⟨(0 : Fin 6), Finset.mem_univ _⟩⟩
  have hsum_v : ∀ f : section7ExampleH.verts → ℝ,
      ∑ j : section7ExampleH.verts, f j = ∑ k : Fin 6, f ⟨k, Finset.mem_univ k⟩ := fun f ↦
    Finset.sum_bij (fun j _ ↦ j.1) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k _ ↦ ⟨⟨k, Finset.mem_univ k⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hsum_e : ∀ f : section7ExampleH.edges → ℝ,
      ∑ i : section7ExampleH.edges, f i = ∑ k : Fin 2, f ⟨k, Finset.mem_univ k⟩ := fun f ↦
    Finset.sum_bij (fun i _ ↦ i.1) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k _ ↦ ⟨⟨k, Finset.mem_univ k⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hA : section7ExampleH.IsSupportMatrix section7ExampleA := by
    rw [isSupportMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun _ _ hj ↦ False.elim (hj (Finset.mem_univ _)), fun i ↦ ?_⟩
    · rcases i with ⟨i, _⟩; rcases j with ⟨j, _⟩
      fin_cases i <;> fin_cases j <;> norm_num [section7ExampleA, section7ExRow0, section7ExRow1]
    · rcases i with ⟨i, _⟩; rw [hsum_v, Fin.sum_univ_six]
      fin_cases i <;> norm_num [section7ExampleH, section7ExampleA, section7ExRow0, section7ExRow1]
  let i0 : section7ExampleH.edges := ⟨(0 : Fin 2), Finset.mem_univ _⟩
  have hb_eq : ∀ j : section7ExampleH.verts,
      rowRestSum section7ExampleA i0 j = section7ExRow1 j.1 := fun j ↦ by
    rw [rowRestSum_def, colSum_def, hsum_e, Fin.sum_univ_two]
    rcases j with ⟨j, _⟩
    fin_cases j <;> norm_num [section7ExampleA, i0, section7ExRow0, section7ExRow1]
  have hcol_before : ∀ j : section7ExampleH.verts,
      colSum section7ExampleA j = section7ExRow0 j.1 + section7ExRow1 j.1 := fun j ↦ by
    rw [colSum_def, hsum_e, Fin.sum_univ_two]; rfl
  have hsMax_before : sMax section7ExampleA = 18 / 10 := le_antisymm
    (by rw [sMax_le_iff]; intro j; rw [hcol_before]; rcases j with ⟨j, _⟩
        fin_cases j <;> norm_num [section7ExRow0, section7ExRow1])
    ((by rw [hcol_before]; norm_num [section7ExRow0, section7ExRow1] :
        colSum section7ExampleA ⟨(0 : Fin 6), Finset.mem_univ _⟩ = 18 / 10) ▸
      colSum_le_sMax section7ExampleA ⟨(0 : Fin 6), Finset.mem_univ _⟩)
  have hpoured : pouredVolume section7ExampleH i0 (rowRestSum section7ExampleA i0) (12 / 10) =
      section7ExampleH.eWeight (i0 : Fin 2) := by
    rw [pouredVolume_def, hsum_v]
    calc
      ∑ k : Fin 6, @ite ℝ (k ∈ section7ExampleH.inc (i0 : Fin 2)) (Classical.dec _)
          (section7ExampleH.vWeight k *
            max (12 / 10 - rowRestSum section7ExampleA i0 ⟨k, Finset.mem_univ k⟩) 0) 0
        = ∑ k : Fin 6, max (12 / 10 - section7ExRow1 k) 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hk : k ∈ section7ExampleH.inc (i0 : Fin 2) := Finset.mem_univ _
            rw [cite_pos hk, hb_eq ⟨k, Finset.mem_univ k⟩]; change (1 : ℝ) * _ = _; ring
      _ = section7ExampleH.eWeight (i0 : Fin 2) := by
        rw [Fin.sum_univ_six]; norm_num [section7ExampleH, i0, section7ExRow1]
  have hlvl : equalizeLevel section7ExampleH i0 (rowRestSum section7ExampleA i0) = 12 / 10 := by
    rw [equalizeLevel_def]
    exact pouredVolume_unique hpos (pouredVolume_equalizeLevelWith hpos (hs.inc_nonempty i0.2)
      (fun k _ ↦ rowRestSum_nonneg i0 k fun r ↦ hA.nonneg r k) _) hpoured
  have hrow_after : ∀ j : section7ExampleH.verts,
      rowEqualize section7ExampleH section7ExampleA i0 i0 j = section7ExRow0After j.1 := fun j ↦ by
    have hj_inc : (j : Fin 6) ∈ section7ExampleH.inc (i0 : Fin 2) := Finset.mem_univ _
    rw [rowEqualize_apply_eq_max hpos (hs.inc_nonempty i0.2) hA.nonneg j, hlvl, hb_eq j,
      cite_pos hj_inc]
    rcases j with ⟨j, _⟩; fin_cases j <;> norm_num [section7ExRow1, section7ExRow0After]
  have hcol_after : ∀ j : section7ExampleH.verts,
      colSum (rowEqualize section7ExampleH section7ExampleA i0) j = section7ExColAfter j.1 :=
    fun j ↦ by
      rw [colSum_rowEqualize_eq_add, hb_eq j, hrow_after j]
      rcases j with ⟨j, _⟩
      fin_cases j <;> norm_num [section7ExRow1, section7ExRow0After, section7ExColAfter]
  have hsMax_after : sMax (rowEqualize section7ExampleH section7ExampleA i0) = 15 / 10 :=
    le_antisymm
      (by rw [sMax_le_iff]; intro j; rw [hcol_after j]; rcases j with ⟨j, _⟩
          fin_cases j <;> norm_num [section7ExColAfter])
      ((by rw [hcol_after]; norm_num [section7ExColAfter] :
          colSum (rowEqualize section7ExampleH section7ExampleA i0)
            ⟨(0 : Fin 6), Finset.mem_univ _⟩ = 15 / 10) ▸
        colSum_le_sMax _ ⟨(0 : Fin 6), Finset.mem_univ _⟩)
  exact ⟨hpos, hs, hA, hsMax_before, hlvl, hrow_after, hcol_after, hsMax_after⟩

end WorkedExample

end WeightedHypergraph

end Papers.arxiv_2304_02752
