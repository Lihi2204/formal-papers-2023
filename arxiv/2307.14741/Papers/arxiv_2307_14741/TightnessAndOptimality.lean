module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Optimality of Split Covariance Intersection
   Fusion", arXiv:2307.14741, https://arxiv.org/abs/2307.14741. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14741.BarShalom
public import Papers.arxiv_2307_14741.Model
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Papers.arxiv_2307_14741.MatrixCalculus
import Papers.arxiv_2307_14741.MinimalVolume
import Papers.arxiv_2307_14741.SCICalculus
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Matrix.Order

/-!
# Tightness of SCI Ellipsoids and Optimality for Problem 1

This module formalizes tight circumscription around the minimal volume `V^*`, the characterization
of tight ellipsoids as Split Covariance Intersection (SCI) bounds, the pointwise contact
criterion for tightness of an SCI bound, and the main optimality theorem for Problem 1
(`arXiv:2307.14741`, Sections 3.2, 5, 6, and Appendix A.4).

## Main declarations

* `Papers.arxiv_2307_14741.TightlyCircumscribes`: tightness predicate for an ellipsoid
  containing `minimalVolume P_A Q_A P_B Q_B`, with `_def` and `_iff` lemmas.
* `Papers.arxiv_2307_14741.exists_tightlyCircumscribes_le`: every positive-definite ellipsoid
  containing `minimalVolume` contains a tightly circumscribing ellipsoid.
* `Papers.arxiv_2307_14741.mulVec_sciPrecision_sub_inv_eq_zero`,
  `Papers.arxiv_2307_14741.mainTightnessLemma_of_eq`,
  `Papers.arxiv_2307_14741.mainTightnessLemma_of_isLittleO`,
  `Papers.arxiv_2307_14741.mainTightnessLemma`: directional second-order tightness criteria.
* `Papers.arxiv_2307_14741.exists_eq_sciBound_of_tightlyCircumscribes`: every tightly
  circumscribing ellipsoid equals `sciBound P_A Q_A P_B Q_B ω₁` for some `ω₁ ∈ [0, 1]`.
* `Papers.arxiv_2307_14741.sciBound_tightlyCircumscribes_iff`: on nonempty index types, an SCI
  bound is tight iff its precision quadratic form touches `minQuadForm` at some nonzero vector.
* `Papers.arxiv_2307_14741.exists_sciBound_le_of_isConservativeFusion`,
  `Papers.arxiv_2307_14741.isProblem1Solution_iff_sci`,
  `Papers.arxiv_2307_14741.sci_isProblem1Solution_of_isMinOn`,
  `Papers.arxiv_2307_14741.exists_sci_isProblem1Solution`: optimality of SCI bounds and gains
  for Problem 1 with respect to every Loewner-increasing cost function `J`.

## Source correspondence

* Section 3.2 (`\label{the: Main result}` = Theorem 2, Corollary 3) and Section 6:
  `exists_sciBound_le_of_isConservativeFusion`, `isProblem1Solution_iff_sci`,
  `sci_isProblem1Solution_of_isMinOn`, `exists_sci_isProblem1Solution`.
* Section 5 (`\label{the: Tight inclusion}` = Theorem 9): `TightlyCircumscribes`,
  `exists_tightlyCircumscribes_le`, `exists_eq_sciBound_of_tightlyCircumscribes`.
* Section 5 (`\label{lem: (Pr) Main lemma}` = Lemma 10) and Appendix A.4:
  `mulVec_sciPrecision_sub_inv_eq_zero`, `mainTightnessLemma_of_eq`,
  `mainTightnessLemma_of_isLittleO`, `mainTightnessLemma`.
* Section 5 (`\label{the: Condition for tightness}` = Theorem 11):
  `sciBound_tightlyCircumscribes_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14741

open Asymptotics Filter Matrix Topology
open scoped MatrixOrder

noncomputable section

private lemma continuous_finset_sum_local {X β : Type*} [TopologicalSpace X] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {κ : Type*} (s : Finset κ) {f : κ → X → β}
    (hf : ∀ k ∈ s, Continuous (f k)) : Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma continuousAt_finset_sum_local {X β : Type*} [TopologicalSpace X] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {κ : Type*} (s : Finset κ) {f : κ → X → β} {x : X}
    (hf : ∀ k ∈ s, ContinuousAt (f k) x) : ContinuousAt (fun y ↦ ∑ k ∈ s, f k y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma continuousOn_finset_sum_local {X β : Type*} [TopologicalSpace X] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {κ : Type*} (s : Finset κ) {f : κ → X → β}
    {t : Set X} (hf : ∀ k ∈ s, ContinuousOn (f k) t) :
    ContinuousOn (fun x ↦ ∑ k ∈ s, f k x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

section TightnessDefinitionAndExistence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An ellipsoid `ellipsoid P` tightly circumscribes `minimalVolume P_A Q_A P_B Q_B` when `P` is
positive definite, `minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid P`, and no smaller positive-definite
ellipsoid contains `minimalVolume P_A Q_A P_B Q_B`. -/
def TightlyCircumscribes (P_A Q_A P_B Q_B P : Matrix ι ι ℝ) : Prop :=
  P.PosDef ∧ minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid P ∧
    ∀ Q : Matrix ι ι ℝ, Q.PosDef → minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid Q →
      ellipsoid Q ⊆ ellipsoid P → P = Q

theorem tightlyCircumscribes_def (P_A Q_A P_B Q_B P : Matrix ι ι ℝ) :
    TightlyCircumscribes P_A Q_A P_B Q_B P ↔
      P.PosDef ∧ minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid P ∧
        ∀ Q : Matrix ι ι ℝ, Q.PosDef → minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid Q →
          ellipsoid Q ⊆ ellipsoid P → P = Q := Iff.rfl

theorem tightlyCircumscribes_iff (P_A Q_A P_B Q_B P : Matrix ι ι ℝ) :
    TightlyCircumscribes P_A Q_A P_B Q_B P ↔
      P.PosDef ∧ minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid P ∧
        ∀ Q : Matrix ι ι ℝ, Q.PosDef → minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid Q →
          ellipsoid Q ⊆ ellipsoid P → P = Q := Iff.rfl

private lemma minimalVolume_subset_ellipsoid_iff_forall_le {P_A Q_A P_B Q_B Q : Matrix ι ι ℝ}
    (hQA : Q_A.PosDef) (hQB : Q_B.PosDef) (hQ : Q.PosDef) :
    minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid Q ↔
      ∀ P_AB ∈ admissibleSplit P_A P_B, barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB ≤ Q := by
  rw [minimalVolume_def, Set.iUnion₂_subset_iff]
  exact ⟨fun h P_AB hP ↦
      (ellipsoid_subset_ellipsoid_iff (barShalomMSE_posDef_of_split hQA hQB hP) hQ).mp (h P_AB hP),
    fun h P_AB hP ↦
      (ellipsoid_subset_ellipsoid_iff (barShalomMSE_posDef_of_split hQA hQB hP) hQ).mpr (h P_AB hP)⟩

/-- Every positive-definite ellipsoid containing `minimalVolume P_A Q_A P_B Q_B` contains a tightly
circumscribing ellipsoid `P ≤ B`. -/
theorem exists_tightlyCircumscribes_le {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosSemidef) (hPB : P_B.PosSemidef) (hQA : Q_A.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) (hVB : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B) :
    ∃ P, TightlyCircumscribes P_A Q_A P_B Q_B P ∧ ellipsoid P ⊆ ellipsoid B ∧ P ≤ B := by
  let L : Matrix ι ι ℝ := barShalomMSE (P_A + Q_A) (P_B + Q_B) 0
  have h0 : (0 : Matrix ι ι ℝ) ∈ admissibleSplit P_A P_B := zero_mem_admissibleSplit hPA hPB
  have hL : L.PosDef := barShalomMSE_posDef_of_split hQA hQB h0
  have hLB_all : ∀ {Q : Matrix ι ι ℝ}, Q.PosDef →
      minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid Q → L ≤ Q := fun hQ hVQ ↦
    (minimalVolume_subset_ellipsoid_iff_forall_le hQA hQB hQ).mp hVQ 0 h0
  let S : Set (Matrix ι ι ℝ) :=
    Set.Icc L B ∩ ⋂ P_AB ∈ admissibleSplit P_A P_B,
      Set.Ici (barShalomMSE (P_A + Q_A) (P_B + Q_B) P_AB)
  have hS_compact : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_biInter fun _ _ ↦ isClosed_Ici)
  have hS_ne : S.Nonempty := ⟨B, ⟨hLB_all hB hVB, le_rfl⟩,
    Set.mem_iInter₂.mpr fun P_AB hPAB ↦
      (minimalVolume_subset_ellipsoid_iff_forall_le hQA hQB hB).mp hVB P_AB hPAB⟩
  have htr_cont : Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) :=
    continuous_finset_sum_local _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  obtain ⟨t, ht, hleast⟩ :=
    (hS_compact.image htr_cont).exists_isLeast (hS_ne.image Matrix.trace)
  rcases ht with ⟨P, hPS, rfl⟩
  have hPLB : P ∈ Set.Icc L B := hPS.1
  have hP : P.PosDef := posDef_of_posDef_le hL hPLB.1
  have hVP : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid P :=
    (minimalVolume_subset_ellipsoid_iff_forall_le hQA hQB hP).mpr (Set.mem_iInter₂.mp hPS.2)
  refine ⟨P, ⟨hP, hVP, fun Q hQ hVQ hQP ↦ ?_⟩,
    (ellipsoid_subset_ellipsoid_iff hP hB).mpr hPLB.2, hPLB.2⟩
  have hQP_le : Q ≤ P := (ellipsoid_subset_ellipsoid_iff hQ hP).mp hQP
  have hQS : Q ∈ S := ⟨⟨hLB_all hQ hVQ, hQP_le.trans hPLB.2⟩,
    Set.mem_iInter₂.mpr fun P_AB hPAB ↦
      (minimalVolume_subset_ellipsoid_iff_forall_le hQA hQB hQ).mp hVQ P_AB hPAB⟩
  have htr_le : P.trace ≤ Q.trace := hleast ⟨Q, hQS, rfl⟩
  have hsub_psd : (P - Q).PosSemidef := Matrix.le_iff.mp hQP_le
  have htr_zero : (P - Q).trace = 0 := by
    refine le_antisymm ?_ hsub_psd.trace_nonneg
    rw [Matrix.trace_sub, sub_nonpos]
    exact htr_le
  exact sub_eq_zero.mp (hsub_psd.trace_eq_zero_iff.mp htr_zero)

end TightnessDefinitionAndExistence

section MainTightnessLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_le_barShalomInfo_of_subset {P_A Q_A P_B Q_B B P_AB : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) (hV : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B)
    (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    B⁻¹ ≤ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB := by
  have hBinv : B⁻¹.IsSymm := hB.inv.isHermitian.isSymm
  have hM : (barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB).IsSymm :=
    (barShalomInfo_posDef_of_split hQA hQB hPAB).isHermitian.isSymm
  rw [le_iff_dotProduct_mulVec_of_isSymm hBinv hM]
  intro x
  have h1 := (minimalVolume_subset_ellipsoid_iff_le_minQuadForm
    hPA.posSemidef hPB.posSemidef hQA hQB hB).mp hV x
  exact h1.trans (minQuadForm_le hQA hQB hPAB x)

private lemma sciPrecision_le_barShalomInfo {P_A Q_A P_B Q_B P_AB : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1) (hPAB : P_AB ∈ admissibleSplit P_A P_B) :
    sciPrecision P_A Q_A P_B Q_B ω₀ ≤ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB := by
  have hHs : (sciPrecision P_A Q_A P_B Q_B ω₀).IsSymm :=
    sciPrecision_isSymm hPA.isHermitian.isSymm hQA.isHermitian.isSymm
      hPB.isHermitian.isSymm hQB.isHermitian.isSymm ω₀
  have hM : (barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB).IsSymm :=
    (barShalomInfo_posDef_of_split hQA hQB hPAB).isHermitian.isSymm
  rw [le_iff_dotProduct_mulVec_of_isSymm hHs hM]
  intro x
  exact (dotProduct_sciPrecision_le_minQuadForm hPA hQA hPB hQB hω₀ x).trans
    (minQuadForm_le hQA hQB hPAB x)

/-- At a contact point `z` where `zᵀ B⁻¹ z = minQuadForm z = zᵀ H_SCI(ω₀) z`, the precision
difference `sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹` annihilates `z`. -/
theorem mulVec_sciPrecision_sub_inv_eq_zero {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) (hV : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B)
    {z : ι → ℝ} (hz_eq : z ⬝ᵥ B⁻¹ *ᵥ z = minQuadForm P_A Q_A P_B Q_B z)
    {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1)
    (hz_sci : minQuadForm P_A Q_A P_B Q_B z = z ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ z) :
    (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ z = 0 := by
  obtain ⟨P_AB, hPAB, hmin_eq⟩ :=
    exists_mem_admissibleSplit_minQuadForm_eq hPA.posSemidef hPB.posSemidef hQA hQB z
  have hB_le := inv_le_barShalomInfo_of_subset hPA hQA hPB hQB hB hV hPAB
  have hH_le := sciPrecision_le_barShalomInfo hPA hQA hPB hQB hω₀ hPAB
  have hB_mul : B⁻¹ *ᵥ z = barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ z :=
    mulVec_eq_of_le_of_dotProduct_eq hB_le (hz_eq.trans hmin_eq)
  have hH_mul :
      sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ z = barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ z :=
    mulVec_eq_of_le_of_dotProduct_eq hH_le (hz_sci.symm.trans hmin_eq)
  rw [Matrix.sub_mulVec, hH_mul, hB_mul, sub_self]

omit [DecidableEq ι] in
private lemma dotProduct_mulVec_smul_add_smul_of_mulVec_eq_zero {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {z : ι → ℝ} (hz : M *ᵥ z = 0) (η lam : ℝ) (y : ι → ℝ) :
    (η • z + lam • y) ⬝ᵥ M *ᵥ (η • z + lam • y) = lam ^ 2 * (y ⬝ᵥ M *ᵥ y) := by
  rw [dotProduct_mulVec_smul_add_smul hM η lam z y, hz, dotProduct_zero, dotProduct_zero]
  ring

private lemma sciPrecision_sub_inv_isSymm {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) (ω₀ : ℝ) :
    (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹).IsSymm :=
  (sciPrecision_isSymm hPA.isHermitian.isSymm hQA.isHermitian.isSymm
    hPB.isHermitian.isSymm hQB.isHermitian.isSymm ω₀).sub hB.inv.isHermitian.isSymm

/-- First branch of the directional tightness lemma: exact coincidence at some `lam ≠ 0` along
`lam ↦ η • z + lam • y` implies `0 ≤ y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y`. -/
theorem mainTightnessLemma_of_eq {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) (hV : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B)
    {z : ι → ℝ} (hz_eq : z ⬝ᵥ B⁻¹ *ᵥ z = minQuadForm P_A Q_A P_B Q_B z)
    {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1)
    (hz_sci : minQuadForm P_A Q_A P_B Q_B z = z ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ z)
    {y : ι → ℝ} {η : ℝ}
    (h : ∃ lam : ℝ, lam ≠ 0 ∧
      minQuadForm P_A Q_A P_B Q_B (η • z + lam • y) =
        (η • z + lam • y) ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ (η • z + lam • y)) :
    0 ≤ y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y := by
  obtain ⟨lam, hlam, heq⟩ := h
  have hz0 := mulVec_sciPrecision_sub_inv_eq_zero hPA hQA hPB hQB hB hV hz_eq hω₀ hz_sci
  have hDs := sciPrecision_sub_inv_isSymm hPA hQA hPB hQB hB ω₀
  have hle : (η • z + lam • y) ⬝ᵥ B⁻¹ *ᵥ (η • z + lam • y) ≤
      (η • z + lam • y) ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ (η • z + lam • y) := by
    rw [← heq]
    exact (minimalVolume_subset_ellipsoid_iff_le_minQuadForm
      hPA.posSemidef hPB.posSemidef hQA hQB hB).mp hV (η • z + lam • y)
  have hnonneg : 0 ≤ (η • z + lam • y) ⬝ᵥ
      (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ (η • z + lam • y) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    exact hle
  rw [dotProduct_mulVec_smul_add_smul_of_mulVec_eq_zero hDs hz0 η lam y] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_ne_zero hlam)

/-- Second branch of the directional tightness lemma: second-order asymptotic agreement
`minQuadForm (η • z + lam • y) = (η • z + lam • y)ᵀ H_SCI(ω₀) (η • z + lam • y) + o(lam²)`
implies `0 ≤ y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y`. -/
theorem mainTightnessLemma_of_isLittleO {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) (hV : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B)
    {z : ι → ℝ} (hz_eq : z ⬝ᵥ B⁻¹ *ᵥ z = minQuadForm P_A Q_A P_B Q_B z)
    {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1)
    (hz_sci : minQuadForm P_A Q_A P_B Q_B z = z ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ z)
    {y : ι → ℝ} {η : ℝ}
    (h_o : (fun lam : ℝ ↦
        minQuadForm P_A Q_A P_B Q_B (η • z + lam • y) -
          (η • z + lam • y) ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ (η • z + lam • y)) =o[𝓝 0]
      (fun lam : ℝ ↦ lam ^ 2)) :
    0 ≤ y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y := by
  have hz0 := mulVec_sciPrecision_sub_inv_eq_zero hPA hQA hPB hQB hB hV hz_eq hω₀ hz_sci
  have hDs := sciPrecision_sub_inv_isSymm hPA hQA hPB hQB hB ω₀
  by_contra hlt
  rw [not_le] at hlt
  let d : ℝ := y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y
  have hbound := h_o.def (show 0 < -d / 2 by linarith)
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδ, hball⟩ := hbound
  let lam : ℝ := δ / 2
  have hlam_mem : dist lam 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hnorm := hball hlam_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg lam)] at hnorm
  have hrem_le : minQuadForm P_A Q_A P_B Q_B (η • z + lam • y) -
      (η • z + lam • y) ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ (η • z + lam • y) ≤
      (-d / 2) * lam ^ 2 :=
    (le_abs_self _).trans hnorm
  have hcons := (minimalVolume_subset_ellipsoid_iff_le_minQuadForm
    hPA.posSemidef hPB.posSemidef hQA hQB hB).mp hV (η • z + lam • y)
  have hsplit : 0 ≤ (minQuadForm P_A Q_A P_B Q_B (η • z + lam • y) -
      (η • z + lam • y) ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ (η • z + lam • y)) +
      lam ^ 2 * d := by
    have hdiff := dotProduct_mulVec_smul_add_smul_of_mulVec_eq_zero hDs hz0 η lam y
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
    linarith
  have hneg : (-d / 2) * lam ^ 2 + lam ^ 2 * d < 0 := by
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero (half_pos hδ).ne'
    nlinarith
  linarith

/-- Combined directional tightness criterion: either exact coincidence at some `lam ≠ 0` or
second-order `o(lam²)` contact along `lam ↦ η • z + lam • y` implies
`0 ≤ y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y`. -/
theorem mainTightnessLemma {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) (hV : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B)
    {z : ι → ℝ} (hz_eq : z ⬝ᵥ B⁻¹ *ᵥ z = minQuadForm P_A Q_A P_B Q_B z)
    {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1)
    (hz_sci : minQuadForm P_A Q_A P_B Q_B z = z ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ z)
    {y : ι → ℝ} {η : ℝ}
    (h : (∃ lam : ℝ, lam ≠ 0 ∧
        minQuadForm P_A Q_A P_B Q_B (η • z + lam • y) =
          (η • z + lam • y) ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ (η • z + lam • y)) ∨
      ((fun lam : ℝ ↦
        minQuadForm P_A Q_A P_B Q_B (η • z + lam • y) -
          (η • z + lam • y) ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ (η • z + lam • y)) =o[𝓝 0]
        (fun lam : ℝ ↦ lam ^ 2))) :
    0 ≤ y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y :=
  h.elim
    (mainTightnessLemma_of_eq hPA hQA hPB hQB hB hV hz_eq hω₀ hz_sci)
    (mainTightnessLemma_of_isLittleO hPA hQA hPB hQB hB hV hz_eq hω₀ hz_sci)

end MainTightnessLemma

section TightInclusionAndCondition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_smul_matrix {c : ℝ} (hc : c ≠ 0) {B : Matrix ι ι ℝ} (hB : IsUnit B) :
    (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
  let : Invertible B := hB.invertible
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_inv_of_invertible]

private lemma exists_nonzero_dotProduct_inv_eq_minQuadForm_of_tightlyCircumscribes
    [Nonempty ι] {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hTight : TightlyCircumscribes P_A Q_A P_B Q_B B) :
    ∃ z : ι → ℝ, z ≠ 0 ∧ z ⬝ᵥ B⁻¹ *ᵥ z = minQuadForm P_A Q_A P_B Q_B z := by
  have hB : B.PosDef := hTight.1
  have hV : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B := hTight.2.1
  let S_E : Set (ι → ℝ) := {x : ι → ℝ | x ⬝ᵥ B⁻¹ *ᵥ x = 1}
  have hcont_quad : Continuous (fun x : ι → ℝ ↦ x ⬝ᵥ B⁻¹ *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finset_sum_local _ fun i _ ↦ (continuous_apply i).mul ?_
    exact continuous_finset_sum_local _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have hSE_closed : IsClosed S_E := isClosed_singleton.preimage hcont_quad
  obtain ⟨c, hc, hc_le⟩ := exists_pos_smul_one_le_of_posDef hB.inv
  have hSE_bdd : Bornology.IsBounded S_E := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)]
    refine ⟨Real.sqrt (c⁻¹), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hx_eq : x ⬝ᵥ B⁻¹ *ᵥ x = 1 := hx
    have hle_quad : c * (x ⬝ᵥ x) ≤ 1 := by
      have hsym1 : (c • (1 : Matrix ι ι ℝ)).IsSymm := Matrix.isSymm_one.smul c
      have hq := (le_iff_dotProduct_mulVec_of_isSymm hsym1 hB.inv.isHermitian.isSymm).mp hc_le x
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hx_eq] at hq
      exact hq
    have hxi_sq : x i ^ 2 ≤ c⁻¹ := by
      have hsingle : x i ^ 2 ≤ x ⬝ᵥ x := by
        rw [sq]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      calc x i ^ 2 ≤ x ⬝ᵥ x := hsingle
        _ = c⁻¹ * (c * (x ⬝ᵥ x)) := (inv_mul_cancel_left₀ hc.ne' _).symm
        _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hle_quad (inv_nonneg.mpr hc.le)
        _ = c⁻¹ := mul_one _
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hxi_sq
  have hSE_compact : IsCompact S_E := Metric.isCompact_of_isClosed_isBounded hSE_closed hSE_bdd
  have hSE_ne : S_E.Nonempty := by
    let e : ι → ℝ := Pi.single (Classical.arbitrary ι) 1
    have he_ne : e ≠ 0 := fun h ↦ by
      have h0 := congrFun h (Classical.arbitrary ι)
      simp [e] at h0
    have hr : 0 < e ⬝ᵥ B⁻¹ *ᵥ e := by
      simpa only [star_trivial] using hB.inv.dotProduct_mulVec_pos he_ne
    let t : ℝ := (Real.sqrt (e ⬝ᵥ B⁻¹ *ᵥ e))⁻¹
    refine ⟨t • e, ?_⟩
    change (t • e) ⬝ᵥ B⁻¹ *ᵥ (t • e) = 1
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have ht2 : t * t = (e ⬝ᵥ B⁻¹ *ᵥ e)⁻¹ := by
      simp only [t, ← mul_inv, Real.mul_self_sqrt hr.le]
    rw [ht2, inv_mul_cancel₀ hr.ne']
  let K : Set ((ι → ℝ) × Matrix ι ι ℝ) := S_E ×ˢ admissibleSplit P_A P_B
  have hK_compact : IsCompact K := hSE_compact.prod (isCompact_admissibleSplit P_A P_B)
  have hK_ne : K.Nonempty := hSE_ne.prod (nonempty_admissibleSplit hPA.posSemidef hPB.posSemidef)
  let obj : (ι → ℝ) × Matrix ι ι ℝ → ℝ :=
    fun p ↦ p.1 ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) p.2 *ᵥ p.1
  have hobj_cont : ContinuousOn obj K := by
    have hinfo_cont : ContinuousOn
        (fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ barShalomInfo (P_A + Q_A) (P_B + Q_B) p.2) K :=
      (continuousOn_barShalomInfo hQA hQB).comp continuousOn_snd fun _ hp ↦ hp.2
    simp only [obj, dotProduct, Matrix.mulVec]
    refine continuousOn_finset_sum_local (Finset.univ : Finset ι) fun i _ ↦ ?_
    refine ((continuous_apply i).comp_continuousOn continuousOn_fst).mul
      (continuousOn_finset_sum_local (Finset.univ : Finset ι) fun j _ ↦ ?_)
    exact ((continuousOn_pi.mp (continuousOn_pi.mp hinfo_cont i)) j).mul
      ((continuous_apply j).comp_continuousOn continuousOn_fst)
  obtain ⟨m, hm, hleast⟩ :=
    (hK_compact.image_of_continuousOn hobj_cont).exists_isLeast (hK_ne.image obj)
  rcases hm with ⟨⟨z, P_AB_opt⟩, ⟨hz_SE, hPAB_opt⟩, rfl⟩
  let φ : ℝ := z ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB_opt *ᵥ z
  have hz_eq1 : z ⬝ᵥ B⁻¹ *ᵥ z = 1 := hz_SE
  have hz_ne : z ≠ 0 := fun hz ↦ by simp [hz] at hz_eq1
  have hφ_min : φ = minQuadForm P_A Q_A P_B Q_B z := by
    refine le_antisymm ?_ (minQuadForm_le hQA hQB hPAB_opt z)
    rw [le_minQuadForm_iff hPA.posSemidef hPB.posSemidef hQA hQB]
    intro P_AB hPAB
    exact hleast ⟨(z, P_AB), ⟨hz_SE, hPAB⟩, rfl⟩
  have hφ_bound : ∀ x : ι → ℝ, φ * (x ⬝ᵥ B⁻¹ *ᵥ x) ≤ minQuadForm P_A Q_A P_B Q_B x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hr : 0 < x ⬝ᵥ B⁻¹ *ᵥ x := by
        simpa only [star_trivial] using hB.inv.dotProduct_mulVec_pos hx
      let t : ℝ := (Real.sqrt (x ⬝ᵥ B⁻¹ *ᵥ x))⁻¹
      have ht2 : t * t = (x ⬝ᵥ B⁻¹ *ᵥ x)⁻¹ := by
        simp only [t, ← mul_inv, Real.mul_self_sqrt hr.le]
      have htx_SE : t • x ∈ S_E := by
        change (t • x) ⬝ᵥ B⁻¹ *ᵥ (t • x) = 1
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, ht2, inv_mul_cancel₀ hr.ne']
      rw [le_minQuadForm_iff hPA.posSemidef hPB.posSemidef hQA hQB]
      intro P_AB hPAB
      have hle := hleast ⟨(t • x, P_AB), ⟨htx_SE, hPAB⟩, rfl⟩
      change φ ≤ (t • x) ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ (t • x) at hle
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ht2] at hle
      calc φ * (x ⬝ᵥ B⁻¹ *ᵥ x)
          ≤ (x ⬝ᵥ B⁻¹ *ᵥ x)⁻¹ * (x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x) *
              (x ⬝ᵥ B⁻¹ *ᵥ x) := mul_le_mul_of_nonneg_right hle hr.le
        _ = x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x := by
            field_simp [hr.ne']
  have h1_le_φ : 1 ≤ φ := by
    have hle := (minimalVolume_subset_ellipsoid_iff_le_minQuadForm
      hPA.posSemidef hPB.posSemidef hQA hQB hB).mp hV z
    rwa [hz_eq1, ← hφ_min] at hle
  have hφ_eq1 : φ = 1 := by
    by_contra hne
    have h1_lt_φ : 1 < φ := lt_of_le_of_ne h1_le_φ (Ne.symm hne)
    have hφ_pos : 0 < φ := zero_lt_one.trans h1_lt_φ
    let B' : Matrix ι ι ℝ := φ⁻¹ • B
    have hB' : B'.PosDef := hB.smul (inv_pos.mpr hφ_pos)
    have hB'inv : B'⁻¹ = φ • B⁻¹ := by
      rw [show B' = φ⁻¹ • B from rfl, inv_smul_matrix (inv_pos.mpr hφ_pos).ne' hB.isUnit, inv_inv]
    have hVB' : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B' := by
      rw [minimalVolume_subset_ellipsoid_iff_le_minQuadForm
        hPA.posSemidef hPB.posSemidef hQA hQB hB']
      intro x
      rw [hB'inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact hφ_bound x
    have hB'B : ellipsoid B' ⊆ ellipsoid B := by
      rw [ellipsoid_subset_ellipsoid_iff hB' hB, Matrix.le_iff]
      have hsub : B - B' = (1 - φ⁻¹) • B := by rw [sub_smul, one_smul]
      rw [hsub]
      exact hB.posSemidef.smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1_le_φ))
    have hEq := hTight.2.2 B' hB' hVB' hB'B
    have hzero : (1 - φ⁻¹) • B = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.mpr hEq
    have hcoeff : (1 - φ⁻¹) ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ h1_lt_φ).ne'
    have hB0 : B = 0 := (smul_eq_zero.mp hzero).resolve_left hcoeff
    let e : ι → ℝ := Pi.single (Classical.arbitrary ι) 1
    have he_ne : e ≠ 0 := fun h ↦ by
      have h0 := congrFun h (Classical.arbitrary ι)
      simp [e] at h0
    have hpos : 0 < e ⬝ᵥ B *ᵥ e := by simpa only [star_trivial] using hB.dotProduct_mulVec_pos he_ne
    rw [hB0, Matrix.zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨z, hz_ne, by rw [hz_eq1, ← hφ_min, hφ_eq1]⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma hasDerivAt_const_add_smul_vec {z y : ι → ℝ} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ z + s • y) y t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  simpa using ((hasDerivAt_id t).mul_const (y i)).const_add (z i)

private lemma tight_case3_nonzero {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) (hV : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B)
    {z : ι → ℝ} (hz_eq : z ⬝ᵥ B⁻¹ *ᵥ z = minQuadForm P_A Q_A P_B Q_B z)
    {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1)
    (hz_sci : minQuadForm P_A Q_A P_B Q_B z = z ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ z)
    (hz_deriv : z ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ z = 0)
    (hH'z : sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ z ≠ 0) :
    ∀ y : ι → ℝ, 0 ≤ y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y := by
  let H' : Matrix ι ι ℝ := sciPrecisionDeriv P_A Q_A P_B Q_B ω₀
  let D : Matrix ι ι ℝ := sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹
  have hH's : H'.IsSymm :=
    sciPrecisionDeriv_isSymm hPA.isHermitian.isSymm hQA.isHermitian.isSymm
      hPB.isHermitian.isSymm hQB.isHermitian.isSymm ω₀
  have hopen_case : ∀ y : ι → ℝ, y ⬝ᵥ H' *ᵥ z ≠ 0 → 0 ≤ y ⬝ᵥ D *ᵥ y := by
    intro y hy_orth
    let η : ℝ := -(1 / 2 : ℝ) * (y ⬝ᵥ H' *ᵥ y) / (y ⬝ᵥ H' *ᵥ z)
    have hx_deriv : (η • z + (1 : ℝ) • y) ⬝ᵥ H' *ᵥ (η • z + (1 : ℝ) • y) = 0 := by
      rw [dotProduct_mulVec_smul_add_smul hH's η 1 z y, hz_deriv]
      dsimp only [η]
      field_simp [hy_orth]
      ring
    have hx_ne : η • z + (1 : ℝ) • y ≠ 0 := by
      intro hx0
      have hy_eq : y = (-η) • z := by
        ext i
        have h := congrFun hx0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply] at h ⊢
        linarith
      rw [hy_eq, smul_dotProduct, smul_eq_mul, hz_deriv, mul_zero] at hy_orth
      exact hy_orth rfl
    have hmin_eq := minQuadForm_eq_sciPrecision_of_deriv_eq_zero
      hPA hQA hPB hQB hx_ne hω₀ hx_deriv
    exact mainTightnessLemma_of_eq hPA hQA hPB hQB hB hV hz_eq hω₀ hz_sci
      ⟨1, one_ne_zero, hmin_eq⟩
  intro y
  by_cases hy_orth : y ⬝ᵥ H' *ᵥ z ≠ 0
  · exact hopen_case y hy_orth
  · push Not at hy_orth
    let v : ι → ℝ := H' *ᵥ z
    have hvv : 0 < v ⬝ᵥ v := by
      have hpos := (Matrix.PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hH'z
      simpa only [star_trivial, Matrix.one_mulVec] using hpos
    let yn : ℕ → ι → ℝ := fun n ↦ y + (1 / ((n : ℝ) + 1)) • v
    have hyn_nonneg : ∀ n : ℕ, 0 ≤ yn n ⬝ᵥ D *ᵥ yn n := by
      intro n
      refine hopen_case (yn n) ?_
      have hdot : yn n ⬝ᵥ v = (1 / ((n : ℝ) + 1)) * (v ⬝ᵥ v) := by
        dsimp only [yn]
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul, show y ⬝ᵥ v = 0 from hy_orth, zero_add]
      rw [show yn n ⬝ᵥ H' *ᵥ z = yn n ⬝ᵥ v from rfl, hdot]
      exact mul_ne_zero (one_div_ne_zero (by positivity)) hvv.ne'
    have htend_y : Tendsto yn atTop (𝓝 y) := by
      have ht0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsmul : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 (0 : ι → ℝ)) := by
        simpa only [zero_smul] using ht0.smul_const v
      simpa only [yn, add_zero] using tendsto_const_nhds.add hsmul
    have hcont_D : Continuous (fun u : ι → ℝ ↦ u ⬝ᵥ D *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_finset_sum_local _ fun i _ ↦ (continuous_apply i).mul ?_
      exact continuous_finset_sum_local _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact ge_of_tendsto (hcont_D.continuousAt.tendsto.comp htend_y)
      (Eventually.of_forall hyn_nonneg)

private lemma tight_case3_zero {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hB : B.PosDef) (hV : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B)
    {z : ι → ℝ} (hz_ne : z ≠ 0) (hz_eq : z ⬝ᵥ B⁻¹ *ᵥ z = minQuadForm P_A Q_A P_B Q_B z)
    {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1)
    (hz_sci : minQuadForm P_A Q_A P_B Q_B z = z ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ z)
    (hz_deriv : z ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ z = 0)
    (hH'z : sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ z = 0) :
    ∀ y : ι → ℝ, 0 ≤ y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y := by
  let H := sciPrecision P_A Q_A P_B Q_B
  let H' := sciPrecisionDeriv P_A Q_A P_B Q_B
  let H'' := sciPrecisionSecondDeriv P_A Q_A P_B Q_B
  have hPAs := hPA.isHermitian.isSymm
  have hQAs := hQA.isHermitian.isSymm
  have hPBs := hPB.isHermitian.isSymm
  have hQBs := hQB.isHermitian.isSymm
  obtain ⟨ε, hε, hpos_calc, hcd_H, hcd_H'⟩ :=
    exists_pos_Ioo_sciPrecision_contDiffOn hPA hQA hPB hQB
  have hH_deriv : ∀ w ∈ Set.Ioo (-ε) (1 + ε), HasDerivAt H (H' w) w := fun w hw ↦
    hasDerivAt_sciPrecision_of_det_ne_zero (hpos_calc w hw).1.det_pos.ne'
      (hpos_calc w hw).2.1.det_pos.ne'
  have hH'_deriv : ∀ w ∈ Set.Ioo (-ε) (1 + ε), HasDerivAt H' (H'' w) w := fun w hw ↦
    hasDerivAt_sciPrecisionDeriv_of_det_ne_zero (hpos_calc w hw).1.det_pos.ne'
      (hpos_calc w hw).2.1.det_pos.ne'
  intro y
  let x : ℝ → ι → ℝ := fun t ↦ z + t • y
  let ξ : ℝ × ℝ → ℝ := fun p ↦ (z + p.1 • y) ⬝ᵥ H' p.2 *ᵥ (z + p.1 • y)
  let s : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-ε) (1 + ε)
  have hs : IsOpen s := isOpen_univ.prod isOpen_Ioo
  have hu : ((0 : ℝ), ω₀) ∈ s := ⟨trivial, ⟨by linarith [hω₀.1], by linarith [hω₀.2]⟩⟩
  have hξ_cd : ContDiffOn ℝ ⊤ ξ s := by
    open scoped ContDiff Matrix.Norms.Elementwise in
    have hcoord : ∀ i : ι, ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ z i + p.1 * y i) s := fun i ↦
      contDiffOn_const.add (contDiffOn_fst.mul contDiffOn_const)
    have hmat : ∀ i j : ι, ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ H' p.2 i j) s := by
      intro i j
      let p₁ : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.proj i
      let p₂ : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      exact (p₂.comp p₁).contDiff.comp_contDiffOn
        (hcd_H'.comp contDiffOn_snd fun (p : ℝ × ℝ) (hp : p ∈ s) ↦ hp.2)
    change ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ ↦ ∑ i : ι, (z i + p.1 * y i) * ∑ j : ι, H' p.2 i j * (z j + p.1 * y j)) s
    refine ContDiffOn.sum fun i _ ↦ (hcoord i).mul (ContDiffOn.sum fun j _ ↦ ?_)
    exact (hmat i j).mul (hcoord j)
  have hc_lt : z ⬝ᵥ H'' ω₀ *ᵥ z < 0 := by
    have hneg := (hpos_calc ω₀ hu.2).2.2.2
    have hpos : 0 < z ⬝ᵥ (-H'' ω₀) *ᵥ z := by
      simpa only [star_trivial] using hneg.dotProduct_mulVec_pos hz_ne
    rwa [Matrix.neg_mulVec, dotProduct_neg, neg_pos] at hpos
  let c : ℝ := z ⬝ᵥ H'' ω₀ *ᵥ z
  have hc_ne : c ≠ 0 := hc_lt.ne
  have hderiv_inr : (fderiv ℝ ξ (0, ω₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = c := by
    have hf1 : HasFDerivAt ξ (fderiv ℝ ξ (0, ω₀)) (0, ω₀) :=
      ((hξ_cd.contDiffAt (hs.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    have hf2 : HasFDerivAt (fun w : ℝ ↦ ((0 : ℝ), w))
        (ContinuousLinearMap.inr ℝ ℝ ℝ) ω₀ :=
      (hasFDerivAt_const (0 : ℝ) ω₀).prodMk (hasFDerivAt_id ω₀)
    have hd1 : HasDerivAt (fun w : ℝ ↦ ξ (0, w))
        ((fderiv ℝ ξ (0, ω₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) ω₀ :=
      (hf1.comp ω₀ hf2).hasDerivAt
    have hξ0 : (fun w : ℝ ↦ ξ (0, w)) = fun w : ℝ ↦ z ⬝ᵥ H' w *ᵥ z := by
      funext w
      simp [ξ]
    have hd2 : HasDerivAt (fun w : ℝ ↦ ξ (0, w)) c ω₀ := by
      rw [hξ0]
      exact hasDerivAt_const_dotProduct_mulVec z (hH'_deriv ω₀ hu.2)
    exact hd1.unique hd2
  have hi : (fderiv ℝ ξ (0, ω₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun t ↦ c * t
        invFun := fun t ↦ c⁻¹ * t
        left_inv := fun t ↦ by simp [hc_ne]
        right_inv := fun t ↦ by simp [hc_ne]
        map_add' := fun a b ↦ mul_add c a b
        map_smul' := fun r a ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    refine ⟨e, ?_⟩
    ext1
    simp [e, hderiv_inr]
  have himpl : ∃ (U : Set ℝ) (χ : ℝ → ℝ), IsOpen U ∧ (0 : ℝ) ∈ U ∧
      ContDiffOn ℝ ⊤ χ U ∧ χ 0 = ω₀ ∧ ∀ᶠ t in 𝓝 0, ξ (t, χ t) = 0 := by
    obtain ⟨U, hU, h0U, hχ_cd⟩ :=
      hξ_cd.exists_isOpen_contDiffOn_implicitFunction hs hu (by simp) hi
    refine ⟨U, _, hU, h0U, hχ_cd, ?_, ?_⟩
    · exact (hξ_cd.contDiffAt (hs.mem_nhds hu)).implicitFunction_apply_self (by simp) hi
    · have h := (hξ_cd.contDiffAt (hs.mem_nhds hu)).eventually_apply_implicitFunction (by simp) hi
      have hξ_base : ξ (0, ω₀) = 0 := by simpa [ξ] using hz_deriv
      simpa [hξ_base] using h
  obtain ⟨U, χ, hU, h0U, hχ_cd, hχ0, hev_impl⟩ := himpl
  have hχ_cont0 : ContinuousAt χ 0 :=
    (hχ_cd.continuousOn.continuousWithinAt h0U).continuousAt (hU.mem_nhds h0U)
  have hev_Ioo : ∀ᶠ t in 𝓝 0, χ t ∈ Set.Ioo (-ε) (1 + ε) :=
    hχ_cont0.eventually (isOpen_Ioo.mem_nhds (by rw [hχ0]; exact hu.2))
  have hx_cont0 : ContinuousAt x 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hev_xne : ∀ᶠ t in 𝓝 0, x t ≠ 0 :=
    hx_cont0.eventually_ne (by simpa [x] using hz_ne)
  have hev_U : ∀ᶠ t in 𝓝 0, t ∈ U := hU.mem_nhds h0U
  have hev_all := (hev_U.and (hev_Ioo.and (hev_impl.and hev_xne)))
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r, hr_pos, hball⟩ := hev_all
  have hball_U : ∀ t ∈ Metric.ball (0 : ℝ) r, t ∈ U := fun t ht ↦ (hball (by simpa using ht)).1
  have hball_Ioo : ∀ t ∈ Metric.ball (0 : ℝ) r, χ t ∈ Set.Ioo (-ε) (1 + ε) :=
    fun t ht ↦ (hball (by simpa using ht)).2.1
  have hball_ξ : ∀ t ∈ Metric.ball (0 : ℝ) r, ξ (t, χ t) = 0 :=
    fun t ht ↦ (hball (by simpa using ht)).2.2.1
  have hball_ne : ∀ t ∈ Metric.ball (0 : ℝ) r, x t ≠ 0 :=
    fun t ht ↦ (hball (by simpa using ht)).2.2.2
  by_cases hstay : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ t ∈ Metric.ball (0 : ℝ) r₁, χ t ∈ Set.Icc 0 1
  · obtain ⟨r₁, hr₁_pos, hr₁_le, hIcc⟩ := hstay
    let gy : ℝ → ℝ := fun t ↦ x t ⬝ᵥ H (χ t) *ᵥ x t
    let gy' : ℝ → ℝ := fun t ↦ 2 * (x t ⬝ᵥ H (χ t) *ᵥ y)
    have hχ_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt χ (deriv χ t) t := by
      intro t ht
      have htU := hball_U t ht
      exact ((hχ_cd.differentiableOn (by simp) t htU).differentiableAt
        (hU.mem_nhds htU)).hasDerivAt
    have hHχ_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r,
        HasDerivAt (fun s ↦ H (χ s)) (deriv χ t • H' (χ t)) t := by
      intro t ht
      have hH_at := hH_deriv (χ t) (hball_Ioo t ht)
      refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      have hcomp := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hH_at i) j).scomp t (hχ_deriv t ht)
      rw [Matrix.smul_apply, smul_eq_mul]
      convert hcomp; rfl
    have hgy_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r₁, HasDerivAt gy (gy' t) t := by
      intro t ht
      have htr : t ∈ Metric.ball (0 : ℝ) r := Metric.ball_subset_ball hr₁_le ht
      have hHs : (H (χ t)).IsSymm := sciPrecision_isSymm hPAs hQAs hPBs hQBs (χ t)
      have h1 := hasDerivAt_dotProduct_mulVec_of_isSymm
        (hHχ_deriv t htr) (hasDerivAt_const_add_smul_vec (z := z) (y := y) t) hHs
      have hkill : x t ⬝ᵥ (deriv χ t • H' (χ t)) *ᵥ x t = 0 := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          show x t ⬝ᵥ H' (χ t) *ᵥ x t = 0 from hball_ξ t htr, mul_zero]
      refine h1.congr_deriv ?_
      dsimp only [gy']
      rw [hkill, add_zero]
    have hgy'_deriv : HasDerivAt gy' (2 * (y ⬝ᵥ H ω₀ *ᵥ y)) 0 := by
      have h0r : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr_pos
      have hHχ0 := hHχ_deriv 0 h0r
      rw [hχ0] at hHχ0
      have hx0 := hasDerivAt_const_add_smul_vec (z := z) (y := y) 0
      have hxi : ∀ i : ι, HasDerivAt (fun s ↦ x s i) (y i) 0 := fun i ↦ hasDerivAt_pi.mp hx0 i
      have hHij : ∀ i j : ι, HasDerivAt (fun s ↦ H (χ s) i j) (deriv χ 0 * H' ω₀ i j) 0 :=
        fun i j ↦ by simpa [smul_eq_mul] using hasDerivAt_pi.mp (hasDerivAt_pi.mp hHχ0 i) j
      have hquad := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hxi i).fun_mul
          (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hHij i j).mul_const (y j))
      have heq_deriv : (∑ i ∈ Finset.univ,
          (y i * ∑ j ∈ Finset.univ, H (χ 0) i j * y j +
            x 0 i * ∑ j ∈ Finset.univ, (deriv χ 0 * H' ω₀ i j) * y j)) =
          y ⬝ᵥ H ω₀ *ᵥ y := by
        have hH's : (H' ω₀).IsSymm := sciPrecisionDeriv_isSymm hPAs hQAs hPBs hQBs ω₀
        have hzero : z ⬝ᵥ H' ω₀ *ᵥ y = 0 := by
          rw [hH's.dotProduct_mulVec_comm, hH'z, dotProduct_zero]
        have hx0_eq : ∀ i, x 0 i = z i := fun i ↦ by simp [x]
        simp_rw [hχ0, hx0_eq, Finset.sum_add_distrib]
        have hsum2 : ∑ i : ι, z i * ∑ j : ι, (deriv χ 0 * H' ω₀ i j) * y j =
            deriv χ 0 * (z ⬝ᵥ H' ω₀ *ᵥ y) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum2, hzero, mul_zero, add_zero]
        rfl
      have hconst := (hquad.congr_deriv heq_deriv).const_mul 2
      simpa only [gy', dotProduct, Matrix.mulVec] using hconst
    have htay := tendsto_sub_taylor2_div_sq_zero hr₁_pos hgy_deriv hgy'_deriv
    have hev_eq : (fun t : ℝ ↦
        (minQuadForm P_A Q_A P_B Q_B ((1 : ℝ) • z + t • y) -
          ((1 : ℝ) • z + t • y) ⬝ᵥ H ω₀ *ᵥ ((1 : ℝ) • z + t • y)) / t ^ 2) =ᶠ[𝓝 0]
        fun t : ℝ ↦ (gy t - (gy 0 + t * gy' 0 + t ^ 2 / 2 * (2 * (y ⬝ᵥ H ω₀ *ᵥ y)))) / t ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds 0 hr₁_pos] with t ht
      have htr : t ∈ Metric.ball (0 : ℝ) r := Metric.ball_subset_ball hr₁_le ht
      have hmin : minQuadForm P_A Q_A P_B Q_B ((1 : ℝ) • z + t • y) = gy t := by
        rw [one_smul]
        exact minQuadForm_eq_sciPrecision_of_deriv_eq_zero hPA hQA hPB hQB
          (hball_ne t htr) (hIcc t ht) (hball_ξ t htr)
      have hHs : (H ω₀).IsSymm := sciPrecision_isSymm hPAs hQAs hPBs hQBs ω₀
      have hquad_exp : ((1 : ℝ) • z + t • y) ⬝ᵥ H ω₀ *ᵥ ((1 : ℝ) • z + t • y) =
          gy 0 + t * gy' 0 + t ^ 2 / 2 * (2 * (y ⬝ᵥ H ω₀ *ᵥ y)) := by
        rw [dotProduct_mulVec_smul_add_smul hHs (1 : ℝ) t z y]
        have hgy0 : gy 0 = z ⬝ᵥ H ω₀ *ᵥ z := by simp [gy, x, hχ0]
        have hgy'0 : gy' 0 = 2 * (y ⬝ᵥ H ω₀ *ᵥ z) := by
          simp only [gy', x, zero_smul, add_zero, hχ0, hHs.dotProduct_mulVec_comm]
        rw [hgy0, hgy'0]
        ring
      rw [hmin, hquad_exp]
    have htend0 := htay.congr' hev_eq.symm
    have h_o : (fun lam : ℝ ↦
        minQuadForm P_A Q_A P_B Q_B ((1 : ℝ) • z + lam • y) -
          ((1 : ℝ) • z + lam • y) ⬝ᵥ H ω₀ *ᵥ ((1 : ℝ) • z + lam • y)) =o[𝓝 0]
        fun lam : ℝ ↦ lam ^ 2 := by
      rw [Asymptotics.isLittleO_iff]
      intro δ hδ
      have hev_lt := (Metric.tendsto_nhds.mp htend0) δ hδ
      filter_upwards [hev_lt] with lam hlam
      rw [Real.dist_eq, sub_zero] at hlam
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg lam)]
      rcases eq_or_ne lam 0 with rfl | hne
      · have h0 : minQuadForm P_A Q_A P_B Q_B ((1 : ℝ) • z + (0 : ℝ) • y) -
            ((1 : ℝ) • z + (0 : ℝ) • y) ⬝ᵥ H ω₀ *ᵥ ((1 : ℝ) • z + (0 : ℝ) • y) = 0 := by
          simp [H, one_smul, hz_sci]
        rw [h0]
        simp
      · have hmul := mul_le_mul_of_nonneg_right hlam.le (sq_nonneg lam)
        rwa [abs_div, abs_of_nonneg (sq_nonneg lam), div_mul_cancel₀ _ (sq_pos_of_ne_zero hne).ne']
          at hmul
    exact mainTightnessLemma_of_isLittleO (y := y) (η := 1)
      hPA hQA hPB hQB hB hV hz_eq hω₀ hz_sci h_o
  · push Not at hstay
    have hω₀_bd : ω₀ = 0 ∨ ω₀ = 1 := by
      by_contra hnot
      push Not at hnot
      have hmem_oo : ω₀ ∈ Set.Ioo 0 1 :=
        ⟨lt_of_le_of_ne hω₀.1 (Ne.symm hnot.1), lt_of_le_of_ne hω₀.2 hnot.2⟩
      have hev_oo : ∀ᶠ t in 𝓝 0, χ t ∈ Set.Ioo (0 : ℝ) 1 :=
        hχ_cont0.eventually (isOpen_Ioo.mem_nhds (by rwa [hχ0]))
      rw [Metric.eventually_nhds_iff] at hev_oo
      obtain ⟨δ, hδ, hδ_ball⟩ := hev_oo
      obtain ⟨t, ht_ball, ht_not⟩ := hstay (min δ r) (lt_min hδ hr_pos) (min_le_right δ r)
      have htδ : dist t 0 < δ := (Metric.mem_ball.mp ht_ball).trans_le (min_le_left δ r)
      have hmem := hδ_ball htδ
      exact ht_not ⟨hmem.1.le, hmem.2.le⟩
    rcases hω₀_bd with rfl | rfl
    · have hev_lt1 : ∀ᶠ t in 𝓝 0, χ t < 1 :=
        hχ_cont0.eventually (isOpen_Iio.mem_nhds (by rw [hχ0]; exact zero_lt_one))
      rw [Metric.eventually_nhds_iff] at hev_lt1
      obtain ⟨δ, hδ, hδ_ball⟩ := hev_lt1
      obtain ⟨t, ht_ball, ht_not⟩ := hstay (min δ r) (lt_min hδ hr_pos) (min_le_right δ r)
      have htr : t ∈ Metric.ball (0 : ℝ) r :=
        Metric.ball_subset_ball (min_le_right δ r) ht_ball
      have ht_lt1 : χ t < 1 := hδ_ball ((Metric.mem_ball.mp ht_ball).trans_le (min_le_left δ r))
      have hχt_neg : χ t < 0 := by
        by_contra hge
        exact ht_not ⟨not_lt.mp hge, ht_lt1.le⟩
      have ht_ne : t ≠ 0 := fun ht0 ↦ by
        rw [ht0, hχ0] at hχt_neg
        exact lt_irrefl 0 hχt_neg
      have hxt_ne := hball_ne t htr
      have hanti : StrictAntiOn (fun s ↦ x t ⬝ᵥ H' s *ᵥ x t) (Set.Ioo (-ε) (1 + ε)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo (-ε) (1 + ε)) ?_ fun s hs ↦ ?_
        · intro w hw
          exact (hasDerivAt_const_dotProduct_mulVec (x t)
            (hH'_deriv w hw)).continuousAt.continuousWithinAt
        · rw [interior_Ioo] at hs
          rw [(hasDerivAt_const_dotProduct_mulVec (x t) (hH'_deriv s hs)).deriv]
          have hpos : 0 < x t ⬝ᵥ (-H'' s) *ᵥ x t := by
            simpa only [star_trivial] using (hpos_calc s hs).2.2.2.dotProduct_mulVec_pos hxt_ne
          rwa [Matrix.neg_mulVec, dotProduct_neg, neg_pos] at hpos
      have hχt_Ioo : χ t ∈ Set.Ioo (-ε) (1 + ε) := hball_Ioo t htr
      have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-ε) (1 + ε) := ⟨by linarith, by linarith⟩
      have hderiv_neg : x t ⬝ᵥ H' 0 *ᵥ x t < 0 := by
        have hlt := hanti hχt_Ioo h0_Ioo hχt_neg
        dsimp only at hlt
        rwa [show x t ⬝ᵥ H' (χ t) *ᵥ x t = 0 from hball_ξ t htr] at hlt
      have hmin_eq := minQuadForm_eq_sciPrecision_zero_of_deriv_neg
        hPA hQA hPB hQB hxt_ne hderiv_neg
      exact mainTightnessLemma_of_eq (y := y) (η := 1) hPA hQA hPB hQB hB hV hz_eq hω₀ hz_sci
        ⟨t, ht_ne, by simpa only [one_smul] using hmin_eq⟩
    · have hev_pos : ∀ᶠ t in 𝓝 0, 0 < χ t :=
        hχ_cont0.eventually (isOpen_Ioi.mem_nhds (by rw [hχ0]; exact zero_lt_one))
      rw [Metric.eventually_nhds_iff] at hev_pos
      obtain ⟨δ, hδ, hδ_ball⟩ := hev_pos
      obtain ⟨t, ht_ball, ht_not⟩ := hstay (min δ r) (lt_min hδ hr_pos) (min_le_right δ r)
      have htr : t ∈ Metric.ball (0 : ℝ) r :=
        Metric.ball_subset_ball (min_le_right δ r) ht_ball
      have ht_pos : 0 < χ t := hδ_ball ((Metric.mem_ball.mp ht_ball).trans_le (min_le_left δ r))
      have hχt_gt1 : 1 < χ t := by
        by_contra hle
        exact ht_not ⟨ht_pos.le, not_lt.mp hle⟩
      have ht_ne : t ≠ 0 := fun ht0 ↦ by
        rw [ht0, hχ0] at hχt_gt1
        exact lt_irrefl 1 hχt_gt1
      have hxt_ne := hball_ne t htr
      have hanti : StrictAntiOn (fun s ↦ x t ⬝ᵥ H' s *ᵥ x t) (Set.Ioo (-ε) (1 + ε)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo (-ε) (1 + ε)) ?_ fun s hs ↦ ?_
        · intro w hw
          exact (hasDerivAt_const_dotProduct_mulVec (x t)
            (hH'_deriv w hw)).continuousAt.continuousWithinAt
        · rw [interior_Ioo] at hs
          rw [(hasDerivAt_const_dotProduct_mulVec (x t) (hH'_deriv s hs)).deriv]
          have hpos : 0 < x t ⬝ᵥ (-H'' s) *ᵥ x t := by
            simpa only [star_trivial] using (hpos_calc s hs).2.2.2.dotProduct_mulVec_pos hxt_ne
          rwa [Matrix.neg_mulVec, dotProduct_neg, neg_pos] at hpos
      have hχt_Ioo : χ t ∈ Set.Ioo (-ε) (1 + ε) := hball_Ioo t htr
      have h1_Ioo : (1 : ℝ) ∈ Set.Ioo (-ε) (1 + ε) := ⟨by linarith, by linarith⟩
      have hderiv_pos : 0 < x t ⬝ᵥ H' 1 *ᵥ x t := by
        have hlt := hanti h1_Ioo hχt_Ioo hχt_gt1
        dsimp only at hlt
        rwa [show x t ⬝ᵥ H' (χ t) *ᵥ x t = 0 from hball_ξ t htr] at hlt
      have hmin_eq := minQuadForm_eq_sciPrecision_one_of_deriv_pos
        hPA hQA hPB hQB hxt_ne hderiv_pos
      exact mainTightnessLemma_of_eq (y := y) (η := 1) hPA hQA hPB hQB hB hV hz_eq hω₀ hz_sci
        ⟨t, ht_ne, by simpa only [one_smul] using hmin_eq⟩

/-- Every ellipsoid that tightly circumscribes `minimalVolume P_A Q_A P_B Q_B` equals
`sciBound P_A Q_A P_B Q_B ω₁` for some `ω₁ ∈ [0, 1]`. -/
theorem exists_eq_sciBound_of_tightlyCircumscribes
    {P_A Q_A P_B Q_B B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hTight : TightlyCircumscribes P_A Q_A P_B Q_B B) :
    ∃ ω₁ ∈ Set.Icc 0 1, B = sciBound P_A Q_A P_B Q_B ω₁ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Subsingleton.elim B _⟩
  · have hB : B.PosDef := hTight.1
    have hV : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid B := hTight.2.1
    obtain ⟨z, hz_ne, hz_eq⟩ :=
      exists_nonzero_dotProduct_inv_eq_minQuadForm_of_tightlyCircumscribes
        hPA hQA hPB hQB hTight
    obtain ⟨hexh, _, _, _, hcase1, hcase2, hcase3⟩ :=
      expression_of_minQuadForm hPA hQA hPB hQB hz_ne
    have hexists : ∃ ω₀ ∈ Set.Icc 0 1,
        ∀ y : ι → ℝ, 0 ≤ y ⬝ᵥ (sciPrecision P_A Q_A P_B Q_B ω₀ - B⁻¹) *ᵥ y := by
      rcases hexh with hz0 | hz1 | ⟨ω₀, ⟨hω₀, hz_deriv⟩, _⟩
      · have hz_sci := hcase1 hz0
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun y ↦ ?_⟩
        have hcont : ContinuousAt
            (fun lam : ℝ ↦ (z + lam • y) ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ (z + lam • y))
            0 := by
          simp only [dotProduct, Matrix.mulVec]
          refine continuousAt_finset_sum_local _ fun i _ ↦ ?_
          refine (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).mul ?_
          refine continuousAt_finset_sum_local _ fun j _ ↦ ?_
          exact continuousAt_const.mul
            (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        have hev : ∀ᶠ lam in 𝓝 (0 : ℝ),
            (z + lam • y) ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ (z + lam • y) < 0 :=
          hcont.eventually (isOpen_Iio.mem_nhds (by simpa using hz0))
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        let lam : ℝ := δ / 2
        have hlam_pos : 0 < lam := half_pos hδ
        have hlam_deriv :
            (z + lam • y) ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ (z + lam • y) < 0 :=
          hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]; exact half_lt_self hδ)
        have hx_ne : z + lam • y ≠ 0 := fun hx0 ↦ by
          rw [hx0, Matrix.mulVec_zero, dotProduct_zero] at hlam_deriv
          exact lt_irrefl 0 hlam_deriv
        have hmin_eq :=
          minQuadForm_eq_sciPrecision_zero_of_deriv_neg hPA hQA hPB hQB hx_ne hlam_deriv
        exact mainTightnessLemma_of_eq (y := y) (η := 1)
          hPA hQA hPB hQB hB hV hz_eq ⟨le_rfl, zero_le_one⟩ hz_sci
          ⟨lam, hlam_pos.ne', by simpa only [one_smul] using hmin_eq⟩
      · have hz_sci := hcase2 hz1
        refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun y ↦ ?_⟩
        have hcont : ContinuousAt
            (fun lam : ℝ ↦ (z + lam • y) ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ (z + lam • y))
            0 := by
          simp only [dotProduct, Matrix.mulVec]
          refine continuousAt_finset_sum_local _ fun i _ ↦ ?_
          refine (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).mul ?_
          refine continuousAt_finset_sum_local _ fun j _ ↦ ?_
          exact continuousAt_const.mul
            (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        have hev : ∀ᶠ lam in 𝓝 (0 : ℝ),
            0 < (z + lam • y) ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ (z + lam • y) :=
          hcont.eventually (isOpen_Ioi.mem_nhds (by simpa using hz1))
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        let lam : ℝ := δ / 2
        have hlam_pos : 0 < lam := half_pos hδ
        have hlam_deriv :
            0 < (z + lam • y) ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ (z + lam • y) :=
          hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]; exact half_lt_self hδ)
        have hx_ne : z + lam • y ≠ 0 := fun hx0 ↦ by
          rw [hx0, Matrix.mulVec_zero, dotProduct_zero] at hlam_deriv
          exact lt_irrefl 0 hlam_deriv
        have hmin_eq :=
          minQuadForm_eq_sciPrecision_one_of_deriv_pos hPA hQA hPB hQB hx_ne hlam_deriv
        exact mainTightnessLemma_of_eq (y := y) (η := 1)
          hPA hQA hPB hQB hB hV hz_eq ⟨zero_le_one, le_rfl⟩ hz_sci
          ⟨lam, hlam_pos.ne', by simpa only [one_smul] using hmin_eq⟩
      · have hz_sci := (hcase3 ω₀ hω₀ hz_deriv).2
        refine ⟨ω₀, hω₀, ?_⟩
        by_cases hH'z : sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ z = 0
        · exact tight_case3_zero hPA hQA hPB hQB hB hV hz_ne hz_eq hω₀ hz_sci hz_deriv hH'z
        · exact tight_case3_nonzero hPA hQA hPB hQB hB hV hz_eq hω₀ hz_sci hz_deriv hH'z
    obtain ⟨ω₀, hω₀, hquad⟩ := hexists
    have hBinv_le : B⁻¹ ≤ sciPrecision P_A Q_A P_B Q_B ω₀ := by
      have hHs := sciPrecision_isSymm hPA.isHermitian.isSymm hQA.isHermitian.isSymm
        hPB.isHermitian.isSymm hQB.isHermitian.isSymm ω₀
      rw [le_iff_dotProduct_mulVec_of_isSymm hB.inv.isHermitian.isSymm hHs]
      intro y
      have hy := hquad y
      rwa [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hy
    have hSCI_pos : (sciBound P_A Q_A P_B Q_B ω₀).PosDef :=
      sciBound_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω₀
    have hSCI_inv : (sciBound P_A Q_A P_B Q_B ω₀)⁻¹ = sciPrecision P_A Q_A P_B Q_B ω₀ := by
      let : Invertible (sciPrecision P_A Q_A P_B Q_B ω₀) :=
        (sciPrecision_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω₀).isUnit.invertible
      rw [sciBound_def, Matrix.inv_inv_of_invertible]
    have hSCI_le_B : sciBound P_A Q_A P_B Q_B ω₀ ≤ B :=
      (posDef_inv_le_inv_iff hSCI_pos hB).mp (by rwa [hSCI_inv])
    have hV_SCI : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid (sciBound P_A Q_A P_B Q_B ω₀) :=
      minimalVolume_subset_ellipsoid hPA.posSemidef hPB.posSemidef hQA hQB
        (isConservativeFusion_sci hPA hQA.posSemidef hPB hQB.posSemidef hω₀)
    have hE_SCI : ellipsoid (sciBound P_A Q_A P_B Q_B ω₀) ⊆ ellipsoid B :=
      (ellipsoid_subset_ellipsoid_iff hSCI_pos hB).mpr hSCI_le_B
    exact ⟨ω₀, hω₀, hTight.2.2 (sciBound P_A Q_A P_B Q_B ω₀) hSCI_pos hV_SCI hE_SCI⟩

/-- On nonempty index types, an SCI ellipsoid `ellipsoid (sciBound P_A Q_A P_B Q_B ω₁)` tightly
circumscribes `minimalVolume P_A Q_A P_B Q_B` iff its precision quadratic form touches `minQuadForm`
at some nonzero vector. -/
theorem sciBound_tightlyCircumscribes_iff [Nonempty ι]
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {ω₁ : ℝ} (hω₁ : ω₁ ∈ Set.Icc 0 1) :
    TightlyCircumscribes P_A Q_A P_B Q_B (sciBound P_A Q_A P_B Q_B ω₁) ↔
      ∃ x : ι → ℝ, x ≠ 0 ∧
        minQuadForm P_A Q_A P_B Q_B x = x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₁ *ᵥ x := by
  have hSCI_inv : (sciBound P_A Q_A P_B Q_B ω₁)⁻¹ = sciPrecision P_A Q_A P_B Q_B ω₁ := by
    let : Invertible (sciPrecision P_A Q_A P_B Q_B ω₁) :=
      (sciPrecision_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω₁).isUnit.invertible
    rw [sciBound_def, Matrix.inv_inv_of_invertible]
  constructor
  · intro hTight
    obtain ⟨z, hz_ne, hz_eq⟩ :=
      exists_nonzero_dotProduct_inv_eq_minQuadForm_of_tightlyCircumscribes
        hPA hQA hPB hQB hTight
    rw [hSCI_inv] at hz_eq
    exact ⟨z, hz_ne, hz_eq.symm⟩
  · rintro ⟨x, hx_ne, hx_eq⟩
    have hB₁ : (sciBound P_A Q_A P_B Q_B ω₁).PosDef :=
      sciBound_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω₁
    have hV₁ : minimalVolume P_A Q_A P_B Q_B ⊆ ellipsoid (sciBound P_A Q_A P_B Q_B ω₁) :=
      minimalVolume_subset_ellipsoid hPA.posSemidef hPB.posSemidef hQA hQB
        (isConservativeFusion_sci hPA hQA.posSemidef hPB hQB.posSemidef hω₁)
    refine ⟨hB₁, hV₁, fun Q hQ hVQ hQE ↦ ?_⟩
    obtain ⟨P, hTightP, hPQ_ell, hPQ⟩ :=
      exists_tightlyCircumscribes_le hPA.posSemidef hPB.posSemidef hQA hQB hQ hVQ
    obtain ⟨ω₂, hω₂, rfl⟩ :=
      exists_eq_sciBound_of_tightlyCircumscribes hPA hQA hPB hQB hTightP
    have hP_le : sciBound P_A Q_A P_B Q_B ω₂ ≤ sciBound P_A Q_A P_B Q_B ω₁ :=
      hPQ.trans ((ellipsoid_subset_ellipsoid_iff hQ hB₁).mp hQE)
    have hB₂ : (sciBound P_A Q_A P_B Q_B ω₂).PosDef :=
      sciBound_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω₂
    have hSCI_inv₂ : (sciBound P_A Q_A P_B Q_B ω₂)⁻¹ = sciPrecision P_A Q_A P_B Q_B ω₂ := by
      let : Invertible (sciPrecision P_A Q_A P_B Q_B ω₂) :=
        (sciPrecision_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω₂).isUnit.invertible
      rw [sciBound_def, Matrix.inv_inv_of_invertible]
    have hprec_le : sciPrecision P_A Q_A P_B Q_B ω₁ ≤ sciPrecision P_A Q_A P_B Q_B ω₂ := by
      rw [← hSCI_inv, ← hSCI_inv₂]
      exact (posDef_inv_le_inv_iff hB₂ hB₁).mpr hP_le
    have hx_le : x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₁ *ᵥ x ≤
        x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₂ *ᵥ x :=
      (le_iff_dotProduct_mulVec_of_isSymm
        (sciPrecision_isSymm hPA.isHermitian.isSymm hQA.isHermitian.isSymm
          hPB.isHermitian.isSymm hQB.isHermitian.isSymm ω₁)
        (sciPrecision_isSymm hPA.isHermitian.isSymm hQA.isHermitian.isSymm
          hPB.isHermitian.isSymm hQB.isHermitian.isSymm ω₂)).mp hprec_le x
    have hx_ge : x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₂ *ᵥ x ≤ minQuadForm P_A Q_A P_B Q_B x :=
      dotProduct_sciPrecision_le_minQuadForm hPA hQA hPB hQB hω₂ x
    have hx_eq₂ : minQuadForm P_A Q_A P_B Q_B x = x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₂ *ᵥ x :=
      le_antisymm (hx_eq.symm ▸ hx_le) hx_ge
    obtain ⟨_, _, huniq⟩ := existsUnique_mem_Icc_minQuadForm_eq_sciPrecision hPA hQA hPB hQB hx_ne
    have hω_eq : ω₂ = ω₁ :=
      (huniq ω₂ ⟨hω₂, hx_eq₂⟩).trans (huniq ω₁ ⟨hω₁, hx_eq⟩).symm
    subst hω_eq
    exact le_antisymm hPQ ((ellipsoid_subset_ellipsoid_iff hQ hB₁).mp hQE)

end TightInclusionAndCondition

section Problem1Optimality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every conservative bound `B_F` dominates some SCI bound `sciBound P_A Q_A P_B Q_B ω₁` with
`ω₁ ∈ [0, 1]` in the Loewner order. -/
theorem exists_sciBound_le_of_isConservativeFusion
    {P_A Q_A P_B Q_B K_A K_B B_F : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hCons : IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F) :
    ∃ ω₁ ∈ Set.Icc 0 1, sciBound P_A Q_A P_B Q_B ω₁ ≤ B_F := by
  have hV := minimalVolume_subset_ellipsoid hPA.posSemidef hPB.posSemidef hQA hQB hCons
  obtain ⟨P, hTight, _, hP_le⟩ :=
    exists_tightlyCircumscribes_le hPA.posSemidef hPB.posSemidef hQA hQB hCons.2.1 hV
  obtain ⟨ω₁, hω₁, rfl⟩ := exists_eq_sciBound_of_tightlyCircumscribes hPA hQA hPB hQB hTight
  exact ⟨ω₁, hω₁, hP_le⟩

/-- Characterization of Problem 1 optimality: a conservative fusion `(K_A, K_B, B_F)` solves
Problem 1 for a Loewner-increasing cost `J` iff `B_F = sciBound P_A Q_A P_B Q_B ωstar` for some
minimizer `ωstar ∈ [0, 1]` of `ω ↦ J (sciBound P_A Q_A P_B Q_B ω)`. -/
theorem isProblem1Solution_iff_sci
    {P_A Q_A P_B Q_B K_A K_B B_F : Matrix ι ι ℝ} {J : Matrix ι ι ℝ → ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hJ : LoewnerIncreasing J)
    (hCons : IsConservativeFusion P_A Q_A P_B Q_B K_A K_B B_F) :
    IsProblem1Solution P_A Q_A P_B Q_B J K_A K_B B_F ↔
      ∃ ωstar ∈ Set.Icc 0 1,
        IsMinOn (fun ω ↦ J (sciBound P_A Q_A P_B Q_B ω)) (Set.Icc 0 1) ωstar ∧
        B_F = sciBound P_A Q_A P_B Q_B ωstar := by
  constructor
  · intro hSol
    obtain ⟨ωstar, hωstar, hle⟩ :=
      exists_sciBound_le_of_isConservativeFusion hPA hQA hPB hQB hCons
    have hSCI_pos : (sciBound P_A Q_A P_B Q_B ωstar).PosDef :=
      sciBound_posDef hPA hQA.posSemidef hPB hQB.posSemidef hωstar
    have hJ_ge : J B_F ≤ J (sciBound P_A Q_A P_B Q_B ωstar) :=
      hSol.le_of_isConservativeFusion
        (isConservativeFusion_sci hPA hQA.posSemidef hPB hQB.posSemidef hωstar)
    have hEq : B_F = sciBound P_A Q_A P_B Q_B ωstar := by
      by_contra hne
      have hlt := hJ.lt_of_le_of_ne hSCI_pos hCons.2.1 hle (Ne.symm hne)
      linarith
    refine ⟨ωstar, hωstar, fun ω hω ↦ ?_, hEq⟩
    change J (sciBound P_A Q_A P_B Q_B ωstar) ≤ J (sciBound P_A Q_A P_B Q_B ω)
    rw [← hEq]
    exact hSol.le_of_isConservativeFusion
      (isConservativeFusion_sci hPA hQA.posSemidef hPB hQB.posSemidef hω)
  · rintro ⟨ωstar, hωstar, hMin, rfl⟩
    refine ⟨hCons, fun K_A' K_B' B_F' hCons' ↦ ?_⟩
    obtain ⟨ω₁, hω₁, hle⟩ :=
      exists_sciBound_le_of_isConservativeFusion hPA hQA hPB hQB hCons'
    have hSCI_pos : (sciBound P_A Q_A P_B Q_B ω₁).PosDef :=
      sciBound_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω₁
    exact (hMin hω₁).trans (hJ.le_of_le hSCI_pos hCons'.2.1 hle)

/-- Any minimizer `ωstar ∈ [0, 1]` of `ω ↦ J (sciBound P_A Q_A P_B Q_B ω)` yields an SCI solution
`(sciGainA, sciGainB, sciBound)` of Problem 1. -/
theorem sci_isProblem1Solution_of_isMinOn
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {J : Matrix ι ι ℝ → ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hJ : LoewnerIncreasing J) {ωstar : ℝ} (hωstar : ωstar ∈ Set.Icc 0 1)
    (hMin : IsMinOn (fun ω ↦ J (sciBound P_A Q_A P_B Q_B ω)) (Set.Icc 0 1) ωstar) :
    IsProblem1Solution P_A Q_A P_B Q_B J
      (sciGainA P_A Q_A P_B Q_B ωstar) (sciGainB P_A Q_A P_B Q_B ωstar)
      (sciBound P_A Q_A P_B Q_B ωstar) := by
  have hCons := isConservativeFusion_sci hPA hQA.posSemidef hPB hQB.posSemidef hωstar
  exact (isProblem1Solution_iff_sci hPA hQA hPB hQB hJ hCons).mpr
    ⟨ωstar, hωstar, hMin, rfl⟩

/-- Continuity of `sciBound` on `[0, 1]` for positive-definite split covariances. -/
private lemma continuousOn_sciBound {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef) :
    ContinuousOn (sciBound P_A Q_A P_B Q_B) (Set.Icc 0 1) := by
  have hcd_bound : ContinuousOn (sciBound P_A Q_A P_B Q_B) (Set.Icc 0 1) := by
    open scoped ContDiff Matrix.Norms.Elementwise in
    have hcd_prec : ContDiffOn ℝ ⊤ (sciPrecision P_A Q_A P_B Q_B) (Set.Icc 0 1) :=
      contDiffOn_sciPrecision_of_posDef
        (fun w hw ↦ hPA.add_posSemidef (hQA.posSemidef.smul hw.1))
        (fun w hw ↦ hPB.add_posSemidef (hQB.posSemidef.smul (sub_nonneg.mpr hw.2)))
    have hdet : ∀ w ∈ Set.Icc (0 : ℝ) 1, (sciPrecision P_A Q_A P_B Q_B w).det ≠ 0 := fun w hw ↦
      (sciPrecision_posDef hPA hQA.posSemidef hPB hQB.posSemidef hw).det_pos.ne'
    have hfun : sciBound P_A Q_A P_B Q_B = fun w ↦ (sciPrecision P_A Q_A P_B Q_B w)⁻¹ := by
      funext w
      rw [sciBound_def]
    have hcont_elem := (hfun ▸ contDiffOn_matrix_inv hcd_prec hdet).continuousOn
    exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hcont_elem)
  exact hcd_bound

/-- Existence of an SCI solution to Problem 1 when `J` is continuous on the positive-definite
cone and Loewner-increasing. -/
theorem exists_sci_isProblem1Solution
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ} {J : Matrix ι ι ℝ → ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (hJ : LoewnerIncreasing J)
    (hJcont : ContinuousOn J {P : Matrix ι ι ℝ | P.PosDef}) :
    ∃ ωstar ∈ Set.Icc 0 1,
      IsProblem1Solution P_A Q_A P_B Q_B J
        (sciGainA P_A Q_A P_B Q_B ωstar) (sciGainB P_A Q_A P_B Q_B ωstar)
        (sciBound P_A Q_A P_B Q_B ωstar) := by
  have hcont_comp : ContinuousOn (fun ω ↦ J (sciBound P_A Q_A P_B Q_B ω)) (Set.Icc 0 1) :=
    hJcont.comp (continuousOn_sciBound hPA hQA hPB hQB)
      fun ω hω ↦ sciBound_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨ωstar, hωstar, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont_comp
  exact ⟨ωstar, hωstar, sci_isProblem1Solution_of_isMinOn hPA hQA hPB hQB hJ hωstar hmin⟩

end Problem1Optimality

end

end Papers.arxiv_2307_14741
