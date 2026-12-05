module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Masullo, Fabio Zanolin, Josep
   Bonet Avalos, "Folding Domain Functions (FDF): a Random Variable Transformation technique for
   the non-invertible case, with applications to RDEs", arXiv:2308.03455,
   https://arxiv.org/abs/2308.03455, DOI: https://doi.org/10.1016/j.cnsns.2024.107948. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03455.Fibers
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf

/-!
# Folding Domain Functions: Random Variable Transformation Theorem

Formalization of Section 2.2 of `arXiv:2308.03455` (standard Lean axioms):

- Branch derivative and Jacobian identities: `hasDerivAt_fdfLayerCoord`,
  `abs_deriv_fdfLayerCoord`, `hasDerivAt_fdfBranchInv`,
  `deriv_invFDF_mul_abs_deriv_fdfLayerCoord`, `abs_deriv_fdfBranchInv_eq_inv_abs_deriv`,
  `deriv_invFDF_eq_inv_abs_deriv_branch`, `fdfOutputDensity_eq_classical_rvt`.
- Nullity of finite node and critical-value sets, nonnegativity, piecewise continuity, and
  measurability of `fdfOutputDensity`.
- FDF pushforward density theorem (`map_withDensity_eq_withDensity_fdfOutputDensity`), local
  interval probability identity (`map_measureReal_Ioo_eq_sum_fdfBranchInv`), `HasPDF` and `pdf`
  identifications, integrability, and pointwise CDF differentiation (`hasDerivAt_cdf_map_fdf`).
-/

public section

namespace Papers.arxiv_2308_03455

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

section BranchJacobian

variable {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}

/-- Derivative of the affine layer coordinate `u_j(y)` with respect to `y`. -/
theorem hasDerivAt_fdfLayerCoord (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ)
    (j : Fin k) (y : ℝ) :
    HasDerivAt (fdfLayerCoord g nodes j) (Real.sign (fdfDelta g nodes j)) y := by
  have h := (((hasDerivAt_id y).sub_const (g (nodes j.castSucc))).mul_const
    (Real.sign (fdfDelta g nodes j))).const_add (fdfCumVar g nodes j.castSucc)
  convert h using 1
  · ext z
    simp [fdfLayerCoord_apply]
  · simp

/-- Absolute derivative of the layer coordinate `u_j(y)` equals `1`. -/
theorem abs_deriv_fdfLayerCoord (hg : IsFoldingDomainFunction g a b nodes)
    (j : Fin k) (y : ℝ) :
    |deriv (fdfLayerCoord g nodes j) y| = 1 := by
  rw [(hasDerivAt_fdfLayerCoord g nodes j y).deriv]
  exact hg.abs_sign_fdfDelta j

/-- Derivative of the branch inverse `x_j(y) = η(u_j(y))` for regular values `y ∉ B`. -/
theorem hasDerivAt_fdfBranchInv (hg : IsFoldingDomainFunction g a b nodes) {y : ℝ}
    (hy : y ∉ (critValFinset g nodes : Set ℝ)) {j : Fin k}
    (hj : j ∈ fdfIndexSet g nodes y) :
    HasDerivAt (fdfBranchInv g nodes j)
      (Real.sign (fdfDelta g nodes j) *
        deriv (invFDF g nodes) (fdfLayerCoord g nodes j y)) y := by
  have hu := hg.fdfLayerCoord_mem_Ioo_cumVar hy hj
  have hinv := hasDerivAt_invFDF hg hu
  rw [← deriv_invFDF hg hu] at hinv
  have hcomp := hinv.comp y (hasDerivAt_fdfLayerCoord g nodes j y)
  rw [mul_comm] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ rfl)

/-- Jacobian identity connecting `η'(u_j(y)) * |u_j'(y)|` and `|x_j'(y)|`. -/
theorem deriv_invFDF_mul_abs_deriv_fdfLayerCoord (hg : IsFoldingDomainFunction g a b nodes)
    {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ)) {j : Fin k}
    (hj : j ∈ fdfIndexSet g nodes y) :
    deriv (invFDF g nodes) (fdfLayerCoord g nodes j y) *
        |deriv (fdfLayerCoord g nodes j) y| =
      |deriv (fdfBranchInv g nodes j) y| := by
  have hu := hg.fdfLayerCoord_mem_Ioo_cumVar hy hj
  rw [abs_deriv_fdfLayerCoord hg j y, mul_one, (hasDerivAt_fdfBranchInv hg hy hj).deriv,
    abs_mul, hg.abs_sign_fdfDelta j, one_mul, abs_of_pos (deriv_invFDF_pos hg hu)]

/-- Inverse derivative formula `|x_j'(y)| = |g'(x_j(y))|⁻¹` on regular layers. -/
theorem abs_deriv_fdfBranchInv_eq_inv_abs_deriv (hg : IsFoldingDomainFunction g a b nodes)
    {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ)) {j : Fin k}
    (hj : j ∈ fdfIndexSet g nodes y) :
    |deriv (fdfBranchInv g nodes j) y| = (|deriv g (fdfBranchInv g nodes j y)|)⁻¹ := by
  rw [← deriv_invFDF_mul_abs_deriv_fdfLayerCoord hg hy hj, abs_deriv_fdfLayerCoord hg j y,
    mul_one, deriv_invFDF hg (hg.fdfLayerCoord_mem_Ioo_cumVar hy hj), fdfBranchInv_apply]

/-- Unfolded inverse derivative formula `η'(u_j(y)) = |g'(x_j(y))|⁻¹` on regular layers. -/
theorem deriv_invFDF_eq_inv_abs_deriv_branch (hg : IsFoldingDomainFunction g a b nodes)
    {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ)) {j : Fin k}
    (hj : j ∈ fdfIndexSet g nodes y) :
    deriv (invFDF g nodes) (fdfLayerCoord g nodes j y) =
      (|deriv g (fdfBranchInv g nodes j y)|)⁻¹ := by
  rw [deriv_invFDF hg (hg.fdfLayerCoord_mem_Ioo_cumVar hy hj), fdfBranchInv_apply]

/-- Active layer index set `I(y)` is empty outside `[critValMin, critValMax]`. -/
theorem fdfIndexSet_eq_empty_of_notMem_Icc (hg : IsFoldingDomainFunction g a b nodes) {y : ℝ}
    (hy : y ∉ Icc (critValMin g nodes) (critValMax g nodes)) :
    fdfIndexSet g nodes y = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_fdfIndexSet_iff_exists.mp hj
  have hsub := hg.isStrictIntervalSubdivision.isIntervalSubdivision
  have hxab : x ∈ Icc a b :=
    Icc_subset_Icc (hsub.mem_Icc j.castSucc).1 (hsub.mem_Icc j.succ).2
      (fdfCell_subset_Icc j hx)
  exact hy (hg.image_Icc_eq_Icc_critVal ▸ mem_image_of_mem g hxab)

/-- Equivalence of `fdfOutputDensity` with the classical RVT branch sum on `[g_min, g_max] \ B`. -/
theorem fdfOutputDensity_eq_classical_rvt (hg : IsFoldingDomainFunction g a b nodes)
    (μX : ℝ → ℝ) {y : ℝ}
    (hy : y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)) :
    fdfOutputDensity g nodes μX y = ∑ j ∈ fdfIndexSet g nodes y,
      μX (fdfBranchInv g nodes j y) * |deriv (fdfBranchInv g nodes j) y| := by
  rw [fdfOutputDensity_of_mem hy]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [deriv_invFDF_eq_inv_abs_deriv_branch hg hy.2 hj,
    ← abs_deriv_fdfBranchInv_eq_inv_abs_deriv hg hy.2 hj]

/-- Equivalence of `fdfOutputDensity` with the classical RVT branch sum for all `y ∉ B`. -/
theorem fdfOutputDensity_eq_classical_rvt_of_notMem (hg : IsFoldingDomainFunction g a b nodes)
    (μX : ℝ → ℝ) {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ)) :
    fdfOutputDensity g nodes μX y = ∑ j ∈ fdfIndexSet g nodes y,
      μX (fdfBranchInv g nodes j y) * |deriv (fdfBranchInv g nodes j) y| := by
  by_cases hyI : y ∈ Icc (critValMin g nodes) (critValMax g nodes)
  · exact fdfOutputDensity_eq_classical_rvt hg μX ⟨hyI, hy⟩
  · rw [fdfOutputDensity_of_notMem fun h ↦ hyI h.1, fdfIndexSet_eq_empty_of_notMem_Icc hg hyI,
      Finset.sum_empty]

end BranchJacobian

section Regularity

variable {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}

/-- The finite critical-value set `B` has Lebesgue measure zero. -/
theorem volume_critValFinset_eq_zero (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    (volume : Measure ℝ) (critValFinset g nodes : Set ℝ) = 0 :=
  (critValFinset g nodes).finite_toSet.measure_zero volume

/-- The image of the subdivision nodes has Lebesgue measure zero. -/
theorem volume_image_nodes_eq_zero (g : ℝ → ℝ) {k : ℕ} (nodes : Fin (k + 1) → ℝ) :
    (volume : Measure ℝ) (g '' Set.range nodes) = 0 :=
  ((Set.finite_range nodes).image g).measure_zero volume

private lemma sub_Icc_mem' (hg : IsFoldingDomainFunction g a b nodes) (j : Fin k) :
    Icc (nodes j.castSucc) (nodes j.succ) ⊆ Icc a b :=
  Icc_subset_Icc (hg.isStrictIntervalSubdivision.isIntervalSubdivision.mem_Icc j.castSucc).1
    (hg.isStrictIntervalSubdivision.isIntervalSubdivision.mem_Icc j.succ).2

private lemma sub_Ioo_mem' (hg : IsFoldingDomainFunction g a b nodes) (j : Fin k) :
    Ioo (nodes j.castSucc) (nodes j.succ) ⊆ Ioo a b :=
  Ioo_subset_Ioo (hg.isStrictIntervalSubdivision.isIntervalSubdivision.mem_Icc j.castSucc).1
    (hg.isStrictIntervalSubdivision.isIntervalSubdivision.mem_Icc j.succ).2

/-- Two input densities agreeing on `[a, b]` produce the same `fdfOutputDensity`. -/
theorem fdfOutputDensity_congr_Icc (hg : IsFoldingDomainFunction g a b nodes) {μ₁ μ₂ : ℝ → ℝ}
    (hμ : ∀ x ∈ Icc a b, μ₁ x = μ₂ x) :
    fdfOutputDensity g nodes μ₁ = fdfOutputDensity g nodes μ₂ := by
  ext y
  by_cases hy :
      y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)
  · simp only [fdfOutputDensity_of_mem hy]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hμ _ (sub_Icc_mem' hg j (hg.fdfBranchInv_mem_Icc_cell hj))]
  · simp only [fdfOutputDensity_of_notMem hy]

/-- Nonnegativity of `fdfOutputDensity` from nonnegativity of `μX` on `[a, b]`. -/
theorem fdfOutputDensity_nonneg (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x) (y : ℝ) :
    0 ≤ fdfOutputDensity g nodes μX y := by
  by_cases hy :
      y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)
  · rw [fdfOutputDensity_of_mem hy]
    refine Finset.sum_nonneg fun j hj ↦ mul_nonneg ?_ ?_
    · exact hμ_nn _ (sub_Icc_mem' hg j (hg.fdfBranchInv_mem_Icc_cell hj))
    · exact (deriv_invFDF_pos hg (hg.fdfLayerCoord_mem_Ioo_cumVar hy.2 hj)).le
  · rw [fdfOutputDensity_of_notMem hy]

/-- Continuity of `fdfOutputDensity` on each open critical-value interval `(b_i, b_{i+1})`. -/
theorem continuousOn_fdfOutputDensity_Ioo (hg : IsFoldingDomainFunction g a b nodes)
    {μX : ℝ → ℝ} (hμ_cont : ContinuousOn μX (Icc a b)) (i : Fin (critValCount g nodes)) :
    ContinuousOn (fdfOutputDensity g nodes μX)
      (Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) := by
  let Ii : Set ℝ := Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)
  let Iset := fdfIndexSet g nodes (critValMid g nodes i)
  have hcongr : EqOn (fdfOutputDensity g nodes μX) (fun y ↦ ∑ j ∈ Iset,
      μX (fdfBranchInv g nodes j y) * deriv (invFDF g nodes) (fdfLayerCoord g nodes j y)) Ii := by
    intro y hy
    rw [fdfOutputDensity_of_mem (Ioo_critValSeq_subset_Icc_diff g nodes i hy),
      hg.fdfIndexSet_eq_of_mem_Ioo hy]
  have hterm : ∀ j ∈ Iset, ContinuousOn (fun y ↦ μX (fdfBranchInv g nodes j y) *
      deriv (invFDF g nodes) (fdfLayerCoord g nodes j y)) Ii := fun j hj ↦ by
    have hcoord_cont : Continuous (fdfLayerCoord g nodes j) :=
      continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
    have hmaps : MapsTo (fdfLayerCoord g nodes j) Ii
        (Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)) := fun y hy ↦
      hg.fdfLayerCoord_mem_Ioo_cumVar (notMem_critValFinset_of_mem_Ioo_critValSeq hy)
        ((hg.fdfIndexSet_eq_of_mem_Ioo hy).symm ▸ hj)
    have hinv_cont : ContinuousOn (invFDF g nodes)
        (Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)) :=
      (contDiffOn_invFDF_Ioo hg j).continuousOn
    have hbranch_maps : MapsTo (fdfBranchInv g nodes j) Ii (Icc a b) := fun y hy ↦
      sub_Icc_mem' hg j (hg.fdfBranchInv_mem_Icc_cell
        ((hg.fdfIndexSet_eq_of_mem_Ioo hy).symm ▸ hj))
    have hμ_comp := hμ_cont.comp (hinv_cont.comp hcoord_cont.continuousOn hmaps) hbranch_maps
    have hd_cont : ContinuousOn (deriv (invFDF g nodes))
        (Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)) :=
      (contDiffOn_invFDF_Ioo hg j).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    exact hμ_comp.mul (hd_cont.comp hcoord_cont.continuousOn hmaps)
  have hsum : ∀ s : Finset (Fin k), s ⊆ Iset → ContinuousOn (fun y ↦ ∑ j ∈ s,
      μX (fdfBranchInv g nodes j y) * deriv (invFDF g nodes) (fdfLayerCoord g nodes j y)) Ii := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [continuousOn_const]
    | @insert j s hj ih =>
      intro hsub
      simp only [Finset.sum_insert hj]
      exact (hterm j (hsub (Finset.mem_insert_self j s))).add
        (ih fun r hr ↦ hsub (Finset.mem_insert_of_mem hr))
  exact (hsum Iset Finset.Subset.rfl).congr hcongr

/-- Measurability of `fdfOutputDensity` when `μX` is Borel measurable. -/
theorem measurable_fdfOutputDensity (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_meas : Measurable μX) :
    Measurable (fdfOutputDensity g nodes μX) := by
  classical
  let Ii : Fin (critValCount g nodes) → Set ℝ :=
    fun i ↦ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)
  let ψ : Fin k → ℝ → ℝ := fun j ↦
    (Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)).piecewise (invFDF g nodes) 0
  have hψ_meas : ∀ j : Fin k, Measurable (ψ j) := fun j ↦
    ContinuousOn.measurable_piecewise (contDiffOn_invFDF_Ioo hg j).continuousOn
      continuousOn_const measurableSet_Ioo
  let fi : Fin (critValCount g nodes) → ℝ → ℝ := fun i y ↦
    ∑ j ∈ fdfIndexSet g nodes (critValMid g nodes i),
      μX (ψ j (fdfLayerCoord g nodes j y)) * deriv (invFDF g nodes) (fdfLayerCoord g nodes j y)
  have hfi_meas : ∀ i : Fin (critValCount g nodes), Measurable (fi i) := fun i ↦ by
    refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_
    · have hc : Continuous (fdfLayerCoord g nodes j) :=
        continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
      exact hμ_meas.comp ((hψ_meas j).comp hc.measurable)
    · have hc : Continuous (fdfLayerCoord g nodes j) :=
        continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
      exact (measurable_deriv (invFDF g nodes)).comp hc.measurable
  have hsum_meas : Measurable fun y ↦ ∑ i : Fin (critValCount g nodes), (Ii i).indicator (fi i) y :=
    Finset.measurable_sum _ fun i _ ↦ (hfi_meas i).indicator measurableSet_Ioo
  have h_eq : fdfOutputDensity g nodes μX =
      fun y ↦ ∑ i : Fin (critValCount g nodes), (Ii i).indicator (fi i) y := by
    ext y
    by_cases hy :
        y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ)
    · obtain ⟨i, hi, hu⟩ := existsUnique_Ioo_critValSeq_of_mem_Icc_diff hy
      have hind : ∑ r : Fin (critValCount g nodes), (Ii r).indicator (fi r) y = fi i y := by
        rw [Finset.sum_eq_single i]
        · exact indicator_of_mem hi (fi i)
        · intro r _ hri
          exact indicator_of_notMem (fun hr ↦ hri (hu r hr)) (fi r)
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hind, fdfOutputDensity_of_mem hy, hg.fdfIndexSet_eq_of_mem_Ioo hi]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjy : j ∈ fdfIndexSet g nodes y := (hg.fdfIndexSet_eq_of_mem_Ioo hi).symm ▸ hj
      have hcoord := hg.fdfLayerCoord_mem_Ioo_cumVar hy.2 hjy
      simp only [ψ, piecewise_eq_of_mem _ _ _ hcoord, fdfBranchInv_apply]
    · rw [fdfOutputDensity_of_notMem hy, Finset.sum_eq_zero]
      intro i _
      exact indicator_of_notMem (fun hi ↦ hy (Ioo_critValSeq_subset_Icc_diff g nodes i hi)) (fi i)
  exact h_eq ▸ hsum_meas

/-- Measurability of `fdfOutputDensity` when `μX` is continuous on `[a, b]`. -/
theorem measurable_fdfOutputDensity_of_continuousOn (hg : IsFoldingDomainFunction g a b nodes)
    {μX : ℝ → ℝ} (hμ_cont : ContinuousOn μX (Icc a b)) :
    Measurable (fdfOutputDensity g nodes μX) := by
  classical
  let μX' : ℝ → ℝ := (Icc a b).piecewise μX 0
  have hmeas' : Measurable μX' :=
    ContinuousOn.measurable_piecewise hμ_cont continuousOn_const measurableSet_Icc
  have hcongr : fdfOutputDensity g nodes μX = fdfOutputDensity g nodes μX' :=
    fdfOutputDensity_congr_Icc hg fun x hx ↦ (piecewise_eq_of_mem (Icc a b) μX 0 hx).symm
  rw [hcongr]
  exact measurable_fdfOutputDensity hg hmeas'

end Regularity

section Pushforward

variable {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}

/-- A folding domain function `g` is `AEMeasurable` with respect to any measure concentrated on
`[a, b]`. -/
theorem aemeasurable_of_isFoldingDomainFunction (hg : IsFoldingDomainFunction g a b nodes)
    {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    AEMeasurable g μ := by
  classical
  let g' : ℝ → ℝ := (Icc a b).piecewise g 0
  have hg'_meas : Measurable g' :=
    ContinuousOn.measurable_piecewise hg.contDiffOn.continuousOn continuousOn_const
      measurableSet_Icc
  refine ⟨g', hg'_meas, ?_⟩
  filter_upwards [hμ] with x hx
  exact (piecewise_eq_of_mem (Icc a b) g 0 hx).symm

private lemma aemeasurable_withDensity_Icc (hg : IsFoldingDomainFunction g a b nodes)
    (w : ℝ → ℝ≥0∞) :
    AEMeasurable g ((volume.restrict (Icc a b)).withDensity w) := by
  refine aemeasurable_of_isFoldingDomainFunction hg ?_
  rw [ae_iff]
  refine withDensity_absolutelyContinuous _ _ ?_
  change (volume.restrict (Icc a b)) (Icc a b)ᶜ = 0
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

private lemma ae_eq_Icc_iUnion_Ioo (hg : IsFoldingDomainFunction g a b nodes) :
    (⋃ j : Fin k, Ioo (nodes j.castSucc) (nodes j.succ)) =ᵐ[volume] Icc a b := by
  let S := ⋃ j : Fin k, Ioo (nodes j.castSucc) (nodes j.succ)
  have hsub := hg.isStrictIntervalSubdivision.isIntervalSubdivision
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hS : S ⊆ Icc a b := iUnion_subset fun j ↦
      Ioo_subset_Icc_self.trans (sub_Icc_mem' hg j)
    rw [Set.sdiff_eq_empty.mpr hS, measure_empty]
  · have hdiff : Icc a b \ S ⊆ Set.range nodes := by
      rintro x ⟨hxab, hxS⟩
      obtain ⟨j, hj, -⟩ := existsUnique_mem_fdfCell hsub hg.one_le hxab
      have hxI := fdfCell_subset_Icc j hj
      have hnot : x ∉ Ioo (nodes j.castSucc) (nodes j.succ) := fun hx' ↦
        hxS (mem_iUnion.mpr ⟨j, hx'⟩)
      rcases eq_or_lt_of_le hxI.1 with rfl | h1
      · exact ⟨j.castSucc, rfl⟩
      · have h2 : x = nodes j.succ := le_antisymm hxI.2 (not_lt.mp fun hlt ↦ hnot ⟨h1, hlt⟩)
        exact ⟨j.succ, h2.symm⟩
    exact measure_mono_null hdiff ((Set.finite_range nodes).measure_zero volume)

private lemma pairwise_disjoint_Ioo_cells (hg : IsFoldingDomainFunction g a b nodes) :
    Pairwise fun i j : Fin k ↦
      Disjoint (Ioo (nodes i.castSucc) (nodes i.succ)) (Ioo (nodes j.castSucc) (nodes j.succ)) := by
  intro i j hij
  exact (pairwiseDisjoint_fdfCell hg.isStrictIntervalSubdivision.isIntervalSubdivision.monotone
    trivial trivial hij).mono (Ioo_subset_fdfCell nodes i) (Ioo_subset_fdfCell nodes j)

private lemma image_Ioo_cell_eq_Ioo (hg : IsFoldingDomainFunction g a b nodes) (j : Fin k) :
    g '' Ioo (nodes j.castSucc) (nodes j.succ) =
      Ioo (min (g (nodes j.castSucc)) (g (nodes j.succ)))
        (max (g (nodes j.castSucc)) (g (nodes j.succ))) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxI := Ioo_subset_Icc_self hx
    have hlt := (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j).le
    exact (hg.strictMonoOn_or_strictAntiOn_cell j).elim
      (fun hm ↦ ⟨min_lt_of_left_lt (hm ⟨le_rfl, hlt⟩ hxI hx.1),
        lt_max_of_lt_right (hm hxI ⟨hlt, le_rfl⟩ hx.2)⟩)
      (fun ha ↦ ⟨min_lt_of_right_lt (ha hxI ⟨hlt, le_rfl⟩ hx.2),
        lt_max_of_lt_left (ha ⟨le_rfl, hlt⟩ hxI hx.1)⟩)
  · rintro ⟨hlo, hhi⟩
    have hlt := (hg.isStrictIntervalSubdivision.apply_castSucc_lt_succ j).le
    have hy : y ∈ uIcc (g (nodes j.castSucc)) (g (nodes j.succ)) := by
      rcases le_total (g (nodes j.castSucc)) (g (nodes j.succ)) with h | h
      · exact Icc_subset_uIcc ⟨(min_eq_left h ▸ hlo).le, (max_eq_right h ▸ hhi).le⟩
      · exact Icc_subset_uIcc' ⟨(min_eq_right h ▸ hlo).le, (max_eq_left h ▸ hhi).le⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc
      ((uIcc_of_le hlt).symm ▸ hg.contDiffOn.continuousOn.mono (sub_Icc_mem' hg j)) hy
    rw [uIcc_of_le hlt] at hx
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ ?_, lt_of_le_of_ne hx.2 fun h ↦ ?_⟩, rfl⟩ <;>
      rcases le_total (g (nodes j.castSucc)) (g (nodes j.succ)) with hle | hle <;>
      first | linarith [min_eq_left hle, congrArg g h]
            | linarith [max_eq_left hle, congrArg g h]
            | linarith [max_eq_right hle, congrArg g h]
            | linarith [min_eq_right hle, congrArg g h]

/-- FDF pushforward density theorem: pushing forward a density supported on `[a, b]` along a
folding domain function `g` yields Lebesgue measure with density `fdfOutputDensity`. -/
theorem map_withDensity_eq_withDensity_fdfOutputDensity
    (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ} (hμ_meas : Measurable μX)
    (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x) :
    Measure.map g
      ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y) := by
  classical
  let s : Fin k → Set ℝ := fun j ↦ Ioo (nodes j.castSucc) (nodes j.succ)
  let ψ : Fin k → ℝ → ℝ := fun j ↦
    (Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ)).piecewise (invFDF g nodes) 0
  have hψ_meas : ∀ j : Fin k, Measurable (ψ j) := fun j ↦
    ContinuousOn.measurable_piecewise (contDiffOn_invFDF_Ioo hg j).continuousOn
      continuousOn_const measurableSet_Ioo
  let wj : Fin k → ℝ → ℝ≥0∞ := fun j y ↦
    ENNReal.ofReal (μX (ψ j (fdfLayerCoord g nodes j y)) *
      deriv (invFDF g nodes) (fdfLayerCoord g nodes j y))
  have hwj_meas : ∀ j : Fin k, Measurable (wj j) := fun j ↦ by
    have hc : Continuous (fdfLayerCoord g nodes j) :=
      continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
    exact ENNReal.measurable_ofReal.comp
      ((hμ_meas.comp ((hψ_meas j).comp hc.measurable)).mul
        ((measurable_deriv (invFDF g nodes)).comp hc.measurable))
  have h_branch : ∀ j : Fin k,
      ((volume.restrict (s j)).withDensity fun x ↦ ENNReal.ofReal (μX x)).map g =
        volume.withDensity ((g '' s j).indicator (wj j)) := fun j ↦ by
    have hcongr : (fun x ↦ ENNReal.ofReal (μX x)) =ᵐ[volume.restrict (s j)]
        fun x ↦ ENNReal.ofReal |deriv g x| * wj j (g x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have huniq := hg.fdfBranchInv_eq_inv_unique hx rfl
      have hcoord : fdfLayerCoord g nodes j (g x) ∈
          Ioo (fdfCumVar g nodes j.castSucc) (fdfCumVar g nodes j.succ) := by
        rw [← huniq.2]
        exact image_unfoldFDF_Ioo_cell hg j ▸ mem_image_of_mem _ hx
      have hψ_eq : ψ j (fdfLayerCoord g nodes j (g x)) = x := by
        dsimp only [ψ]
        rw [piecewise_eq_of_mem _ _ _ hcoord, ← fdfBranchInv_apply, ← huniq.1]
      have hd_eq : deriv (invFDF g nodes) (fdfLayerCoord g nodes j (g x)) = (|deriv g x|)⁻¹ := by
        rw [deriv_invFDF hg hcoord, ← fdfBranchInv_apply, ← huniq.1]
      have hne : |deriv g x| ≠ 0 := abs_ne_zero.mpr (hg.deriv_ne_zero j hx)
      dsimp only [wj]
      rw [← ENNReal.ofReal_mul (abs_nonneg _), hψ_eq, hd_eq]
      congr 1
      field_simp
    have hderiv : ∀ x ∈ s j, HasDerivWithinAt g (deriv g x) (s j) x := fun x hx ↦
      (hg.contDiffOn.differentiableOn_one.differentiableAt
        (Icc_mem_nhds (sub_Ioo_mem' hg j hx).1
          (sub_Ioo_mem' hg j hx).2)).hasDerivAt.hasDerivWithinAt
    have hinj : InjOn g (s j) :=
      (hg.strictMonoOn_or_strictAntiOn_cell j).elim
        (fun hm ↦ hm.injOn.mono Ioo_subset_Icc_self)
        (fun ha ↦ ha.injOn.mono Ioo_subset_Icc_self)
    rw [withDensity_congr_ae hcongr,
      TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioo hderiv hinj,
      image_Ioo_cell_eq_Ioo hg j, withDensity_indicator measurableSet_Ioo,
      ← image_Ioo_cell_eq_Ioo hg j]
  have h_sum_meas : (volume.restrict (Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (μX x)) =
      Measure.sum fun j : Fin k ↦
        (volume.restrict (s j)).withDensity fun x ↦ ENNReal.ofReal (μX x) := by
    rw [← Measure.restrict_congr_set (ae_eq_Icc_iUnion_Ioo hg),
      Measure.restrict_iUnion (pairwise_disjoint_Ioo_cells hg) (fun _ ↦ measurableSet_Ioo),
      withDensity_sum]
  have hae_g : AEMeasurable g
      (Measure.sum fun j : Fin k ↦
        (volume.restrict (s j)).withDensity fun x ↦ ENNReal.ofReal (μX x)) := by
    rw [← h_sum_meas]
    exact aemeasurable_withDensity_Icc hg _
  have h_map : Measure.map g
      ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)) =
      volume.withDensity (∑ j : Fin k, (g '' s j).indicator (wj j)) := by
    rw [h_sum_meas, Measure.map_sum hae_g]
    simp_rw [h_branch, Measure.sum_fintype]
    have h_ind_meas : ∀ j : Fin k, Measurable ((g '' s j).indicator (wj j)) := fun j ↦ by
      rw [image_Ioo_cell_eq_Ioo hg j]
      exact (hwj_meas j).indicator measurableSet_Ioo
    clear h_sum_meas hae_g h_branch
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, ih, ← withDensity_add_left (h_ind_meas a), Finset.sum_insert hat]
  rw [h_map]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (volume_critValFinset_eq_zero g nodes)] with y hyB
  change y ∉ (critValFinset g nodes : Set ℝ) at hyB
  have hy_mem_iff : ∀ j : Fin k, y ∈ g '' s j ↔ j ∈ fdfIndexSet g nodes y := fun j ↦ by
    rw [image_Ioo_cell_eq_Ioo hg j, hg.mem_fdfIndexSet_iff_mem_Ioo_endpoints hyB]
    rfl
  have hsum_eq : (∑ j : Fin k, (g '' s j).indicator (wj j)) y =
      ∑ j ∈ fdfIndexSet g nodes y, wj j y := by
    rw [Finset.sum_apply]
    simp_rw [Set.indicator_apply, hy_mem_iff]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  rw [hsum_eq]
  by_cases hyI : y ∈ Icc (critValMin g nodes) (critValMax g nodes)
  · rw [fdfOutputDensity_of_mem ⟨hyI, hyB⟩, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hcoord := hg.fdfLayerCoord_mem_Ioo_cumVar hyB hj
      dsimp only [wj, ψ]
      rw [piecewise_eq_of_mem _ _ _ hcoord, fdfBranchInv_apply]
    · intro j hj
      exact mul_nonneg (hμ_nn _ (sub_Icc_mem' hg j (hg.fdfBranchInv_mem_Icc_cell hj)))
        (deriv_invFDF_pos hg (hg.fdfLayerCoord_mem_Ioo_cumVar hyB hj)).le
  · rw [fdfOutputDensity_of_notMem fun h ↦ hyI h.1, fdfIndexSet_eq_empty_of_notMem_Icc hg hyI,
      Finset.sum_empty, ENNReal.ofReal_zero]

/-- FDF pushforward density theorem for input densities continuous on `[a, b]`. -/
theorem map_withDensity_eq_withDensity_fdfOutputDensity_of_continuousOn
    (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ} (hμ_cont : ContinuousOn μX (Icc a b))
    (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x) :
    Measure.map g
      ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y) := by
  classical
  let μX' : ℝ → ℝ := (Icc a b).piecewise μX 0
  have hmeas' : Measurable μX' :=
    ContinuousOn.measurable_piecewise hμ_cont continuousOn_const measurableSet_Icc
  have hnn' : ∀ x ∈ Icc a b, 0 ≤ μX' x := fun x hx ↦ by
    dsimp only [μX']
    rw [piecewise_eq_of_mem _ _ _ hx]; exact hμ_nn x hx
  have h_lhs : ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)) =
      ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX' x)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    dsimp only [μX']
    rw [piecewise_eq_of_mem _ _ _ hx]
  have h_rhs : fdfOutputDensity g nodes μX = fdfOutputDensity g nodes μX' :=
    fdfOutputDensity_congr_Icc hg fun x hx ↦ (piecewise_eq_of_mem (Icc a b) μX 0 hx).symm
  rw [h_lhs, h_rhs]
  exact map_withDensity_eq_withDensity_fdfOutputDensity hg hmeas' hnn'

/-- FDF pushforward density theorem for input densities supported inside `[a, b]` (vanishing
outside `[a, b]`). -/
theorem map_withDensity_eq_withDensity_fdfOutputDensity_of_eq_zero
    (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ} (hμ_meas : Measurable μX)
    (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x) (hμ_zero : ∀ x ∉ Icc a b, μX x = 0) :
    Measure.map g (volume.withDensity fun x ↦ ENNReal.ofReal (μX x)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y) := by
  have hind : (fun x ↦ ENNReal.ofReal (μX x)) =
      (Icc a b).indicator fun x ↦ ENNReal.ofReal (μX x) := by
    ext x
    by_cases hx : x ∈ Icc a b
    · simp [hx]
    · simp [hx, hμ_zero x hx]
  rw [hind, withDensity_indicator measurableSet_Icc]
  exact map_withDensity_eq_withDensity_fdfOutputDensity hg hμ_meas hμ_nn

private lemma preimage_subinterval_eq_biUnion_branchInv (hg : IsFoldingDomainFunction g a b nodes)
    {i : Fin (critValCount g nodes)} {y_t ε : ℝ}
    (hsub : Ioo (y_t - ε) (y_t + ε) ⊆
      Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ))
    (hy_t : y_t ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) :
    g ⁻¹' Ioo (y_t - ε) (y_t + ε) ∩ Icc a b =
      ⋃ j ∈ fdfIndexSet g nodes y_t, fdfBranchInv g nodes j '' Ioo (y_t - ε) (y_t + ε) := by
  let J := Ioo (y_t - ε) (y_t + ε)
  have hpre : g ⁻¹' J ∩ Icc a b =
      ⋃ j ∈ fdfIndexSet g nodes (critValMid g nodes i),
        (Ioo (nodes j.castSucc) (nodes j.succ) ∩ g ⁻¹' J) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxJ, hxab⟩
      have hxI : x ∈ g ⁻¹' Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ) ∩
          Icc a b := ⟨hsub hxJ, hxab⟩
      rw [hg.preimage_Ioo_critValSeq_eq_biUnion i] at hxI
      simp only [mem_iUnion, mem_inter_iff, mem_preimage, exists_prop] at hxI
      obtain ⟨j, hj, hxj, _⟩ := hxI
      exact ⟨j, hj, hxj, hxJ⟩
    · rintro ⟨j, _, hxj, hxJ⟩
      exact ⟨hxJ, sub_Icc_mem' hg j (Ioo_subset_Icc_self hxj)⟩
  rw [hpre, hg.fdfIndexSet_eq_of_mem_Ioo hy_t]
  refine iUnion₂_congr fun j hj ↦ ?_
  have hj_mid : j ∈ fdfIndexSet g nodes (critValMid g nodes i) :=
    (hg.fdfIndexSet_eq_of_mem_Ioo hy_t).symm ▸ hj
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hxj, hgx⟩
    exact ⟨g x, hgx, (hg.fdfBranchInv_eq_inv_unique hxj rfl).1.symm⟩
  · rintro ⟨y, hyJ, rfl⟩
    have hyI : y ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ) := hsub hyJ
    have hyB : y ∉ (critValFinset g nodes : Set ℝ) :=
      notMem_critValFinset_of_mem_Ioo_critValSeq hyI
    have hjy : j ∈ fdfIndexSet g nodes y := (hg.fdfIndexSet_eq_of_mem_Ioo hyI).symm ▸ hj_mid
    exact ⟨hg.unfoldFDF_mem_Ioo_of_fdfBranchInv hyB hjy, (hg.apply_fdfBranchInv_eq hjy).symm ▸ hyJ⟩

/-- Local interval probability identity: on a non-critical interval `Ioo (y_t - ε) (y_t + ε)`
inside `(b_i, b_{i+1})`, `(μ.map g).real (Ioo (y_t - ε) (y_t + ε))` equals both the branch sum
`∑ j ∈ I(y_t), μ.real (x_j '' Ioo (y_t - ε) (y_t + ε))` and the integral of `fdfOutputDensity`. -/
theorem map_measureReal_Ioo_eq_sum_fdfBranchInv (hg : IsFoldingDomainFunction g a b nodes)
    {μX : ℝ → ℝ} (hμ_meas : Measurable μX) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x)
    [IsFiniteMeasure ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x))]
    {i : Fin (critValCount g nodes)} {y_t ε : ℝ}
    (hy_t : y_t ∈ Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ))
    (hε : 0 < ε) (hsub : Ioo (y_t - ε) (y_t + ε) ⊆
      Ioo (critValSeq g nodes i.castSucc) (critValSeq g nodes i.succ)) :
    let μ := (volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)
    (μ.map g).real (Ioo (y_t - ε) (y_t + ε)) =
      ∑ j ∈ fdfIndexSet g nodes y_t, μ.real (fdfBranchInv g nodes j '' Ioo (y_t - ε) (y_t + ε)) ∧
      (μ.map g).real (Ioo (y_t - ε) (y_t + ε)) =
        ∫ y in (y_t - ε)..(y_t + ε), fdfOutputDensity g nodes μX y := by
  classical
  intro μ
  let J := Ioo (y_t - ε) (y_t + ε)
  have hae : AEMeasurable g μ := aemeasurable_withDensity_Icc hg _
  have hμ_Icc : ∀ s : Set ℝ, μ s = μ (s ∩ Icc a b) := fun s ↦ by
    have hcompl : μ (Icc a b)ᶜ = 0 :=
      withDensity_absolutelyContinuous _ _ (by simp [measurableSet_Icc])
    have hs : s =ᵐ[μ] s ∩ Icc a b := ae_eq_set.mpr
      ⟨measure_mono_null (show s \ (s ∩ Icc a b) ⊆ (Icc a b)ᶜ from fun x hx hmem ↦
        hx.2 ⟨hx.1, hmem⟩) hcompl,
        by rw [Set.sdiff_eq_empty.mpr inter_subset_left, measure_empty]⟩
    exact measure_congr hs
  have h1 : (μ.map g).real J =
      ∑ j ∈ fdfIndexSet g nodes y_t, μ.real (fdfBranchInv g nodes j '' J) := by
    rw [map_measureReal_apply_of_aemeasurable hae measurableSet_Ioo, Measure.real,
      hμ_Icc (g ⁻¹' J), ← Measure.real, preimage_subinterval_eq_biUnion_branchInv hg hsub hy_t]
    have hdisj : (fdfIndexSet g nodes y_t : Set (Fin k)).PairwiseDisjoint
        (fun j ↦ fdfBranchInv g nodes j '' J) := by
      intro j₁ hj₁ j₂ hj₂ hne
      refine (pairwiseDisjoint_fdfCell
        hg.isStrictIntervalSubdivision.isIntervalSubdivision.monotone
        trivial trivial hne).mono ?_ ?_
      · rintro _ ⟨y, hyJ, rfl⟩
        have hyI := hsub hyJ
        have hj₁y : j₁ ∈ fdfIndexSet g nodes y :=
          (hg.fdfIndexSet_eq_of_mem_Ioo hyI).symm ▸ (hg.fdfIndexSet_eq_of_mem_Ioo hy_t ▸ hj₁)
        exact Ioo_subset_fdfCell nodes j₁
          (hg.unfoldFDF_mem_Ioo_of_fdfBranchInv (notMem_critValFinset_of_mem_Ioo_critValSeq hyI)
            hj₁y)
      · rintro _ ⟨y, hyJ, rfl⟩
        have hyI := hsub hyJ
        have hj₂y : j₂ ∈ fdfIndexSet g nodes y :=
          (hg.fdfIndexSet_eq_of_mem_Ioo hyI).symm ▸ (hg.fdfIndexSet_eq_of_mem_Ioo hy_t ▸ hj₂)
        exact Ioo_subset_fdfCell nodes j₂
          (hg.unfoldFDF_mem_Ioo_of_fdfBranchInv (notMem_critValFinset_of_mem_Ioo_critValSeq hyI)
            hj₂y)
    have hmeas : ∀ j ∈ fdfIndexSet g nodes y_t,
        MeasurableSet (fdfBranchInv g nodes j '' J) := fun j hj ↦ by
      let g' : ℝ → ℝ := (Icc a b).piecewise g 0
      have hg'_meas : Measurable g' :=
        ContinuousOn.measurable_piecewise hg.contDiffOn.continuousOn continuousOn_const
          measurableSet_Icc
      have heq : fdfBranchInv g nodes j '' J =
          Ioo (nodes j.castSucc) (nodes j.succ) ∩ g' ⁻¹' J := by
        ext x
        simp only [mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨y, hyJ, rfl⟩
          have hyI := hsub hyJ
          have hjy : j ∈ fdfIndexSet g nodes y :=
            (hg.fdfIndexSet_eq_of_mem_Ioo hyI).symm ▸ (hg.fdfIndexSet_eq_of_mem_Ioo hy_t ▸ hj)
          have hxo := hg.unfoldFDF_mem_Ioo_of_fdfBranchInv
            (notMem_critValFinset_of_mem_Ioo_critValSeq hyI) hjy
          refine ⟨hxo, ?_⟩
          dsimp only [g']
          rw [piecewise_eq_of_mem _ _ _ (sub_Icc_mem' hg j (Ioo_subset_Icc_self hxo)),
            hg.apply_fdfBranchInv_eq hjy]
          exact hyJ
        · rintro ⟨hxo, hgx⟩
          dsimp only [g'] at hgx
          rw [piecewise_eq_of_mem _ _ _ (sub_Icc_mem' hg j (Ioo_subset_Icc_self hxo))] at hgx
          exact ⟨g x, hgx, (hg.fdfBranchInv_eq_inv_unique hxo rfl).1.symm⟩
      rw [heq]
      exact measurableSet_Ioo.inter (hg'_meas measurableSet_Ioo)
    exact measureReal_biUnion_finset hdisj hmeas
  refine ⟨h1, ?_⟩
  rw [Measure.real, map_withDensity_eq_withDensity_fdfOutputDensity hg hμ_meas hμ_nn,
    withDensity_apply _ measurableSet_Ioo]
  have hfin : ∫⁻ y, ENNReal.ofReal (fdfOutputDensity g nodes μX y) ≠ ∞ := by
    have hmap_eq : (μ.map g) univ =
        ∫⁻ y, ENNReal.ofReal (fdfOutputDensity g nodes μX y) := by
      rw [map_withDensity_eq_withDensity_fdfOutputDensity hg hμ_meas hμ_nn,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← hmap_eq]
    exact measure_ne_top _ _
  have hint_all : Integrable (fdfOutputDensity g nodes μX) volume := by
    refine ⟨(measurable_fdfOutputDensity hg hμ_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h_enorm : (fun y ↦ ‖fdfOutputDensity g nodes μX y‖ₑ) =
        fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y) := funext fun y ↦
      Real.eNorm_eq_ofReal (fdfOutputDensity_nonneg hg hμ_nn y)
    rw [h_enorm]
    exact hfin.lt_top
  have h_nn_ae : 0 ≤ᵐ[volume.restrict J] fdfOutputDensity g nodes μX :=
    ae_of_all _ fun y ↦ fdfOutputDensity_nonneg hg hμ_nn y
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn h_nn_ae
  rw [← h_ofReal,
    ENNReal.toReal_ofReal (integral_nonneg fun y ↦ fdfOutputDensity_nonneg hg hμ_nn y)]
  dsimp only [J]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

end Pushforward

section PDFAndCDF

variable {g : ℝ → ℝ} {k : ℕ} {a b : ℝ} {nodes : Fin (k + 1) → ℝ}

/-- The transformed random variable `g` has a PDF with respect to Lebesgue measure. -/
theorem hasPDF_map_fdfOutputDensity (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_meas : Measurable μX) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x) :
    HasPDF g ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)) volume :=
  hasPDF_of_map_eq_withDensity (aemeasurable_withDensity_Icc hg _)
    (fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y))
    (ENNReal.measurable_ofReal.comp (measurable_fdfOutputDensity hg hμ_meas)).aemeasurable
    (map_withDensity_eq_withDensity_fdfOutputDensity hg hμ_meas hμ_nn)

/-- The identity map on the pushforward law `(μ.map g)` has a PDF with respect to Lebesgue
measure. -/
theorem hasPDF_id_map_fdfOutputDensity (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_meas : Measurable μX) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x) :
    HasPDF id
      (Measure.map g ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)))
      volume :=
  hasPDF_of_map_eq_withDensity measurable_id.aemeasurable
    (fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y))
    (ENNReal.measurable_ofReal.comp (measurable_fdfOutputDensity hg hμ_meas)).aemeasurable
    (by simp [map_withDensity_eq_withDensity_fdfOutputDensity hg hμ_meas hμ_nn])

/-- The Radon–Nikodym PDF of `g` equals `ENNReal.ofReal ∘ fdfOutputDensity` almost everywhere. -/
theorem pdf_map_eq_fdfOutputDensity (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_meas : Measurable μX) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x) :
    pdf g ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)) volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y) := by
  have := hasPDF_map_fdfOutputDensity hg hμ_meas hμ_nn
  exact (pdf.eq_of_map_eq_withDensity'
    (fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y))
    (ENNReal.measurable_ofReal.comp (measurable_fdfOutputDensity hg hμ_meas)).aemeasurable).mp
    (map_withDensity_eq_withDensity_fdfOutputDensity hg hμ_meas hμ_nn)

/-- For input densities vanishing outside `[a, b]`, `g` has a PDF with respect to Lebesgue
measure. -/
theorem hasPDF_map_fdfOutputDensity_of_eq_zero (hg : IsFoldingDomainFunction g a b nodes)
    {μX : ℝ → ℝ} (hμ_meas : Measurable μX) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x)
    (hμ_zero : ∀ x ∉ Icc a b, μX x = 0) :
    HasPDF g (volume.withDensity fun x ↦ ENNReal.ofReal (μX x)) volume := by
  refine hasPDF_of_map_eq_withDensity ?_
    (fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y))
    (ENNReal.measurable_ofReal.comp (measurable_fdfOutputDensity hg hμ_meas)).aemeasurable
    (map_withDensity_eq_withDensity_fdfOutputDensity_of_eq_zero hg hμ_meas hμ_nn hμ_zero)
  refine aemeasurable_of_isFoldingDomainFunction hg ?_
  have hm : Measurable fun x ↦ ENNReal.ofReal (μX x) := ENNReal.measurable_ofReal.comp hμ_meas
  rw [ae_iff, withDensity_apply_eq_zero hm]
  have hempty : {x | ENNReal.ofReal (μX x) ≠ 0} ∩ {x | x ∉ Icc a b} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hne hx
    simp [hμ_zero x hx] at hne
  rw [hempty, measure_empty]

/-- For input densities vanishing outside `[a, b]`, `pdf g` equals `ENNReal.ofReal ∘
fdfOutputDensity` almost everywhere. -/
theorem pdf_map_eq_fdfOutputDensity_of_eq_zero (hg : IsFoldingDomainFunction g a b nodes)
    {μX : ℝ → ℝ} (hμ_meas : Measurable μX) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x)
    (hμ_zero : ∀ x ∉ Icc a b, μX x = 0) :
    pdf g (volume.withDensity fun x ↦ ENNReal.ofReal (μX x)) volume =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y) := by
  have := hasPDF_map_fdfOutputDensity_of_eq_zero hg hμ_meas hμ_nn hμ_zero
  exact (pdf.eq_of_map_eq_withDensity'
    (fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y))
    (ENNReal.measurable_ofReal.comp (measurable_fdfOutputDensity hg hμ_meas)).aemeasurable).mp
    (map_withDensity_eq_withDensity_fdfOutputDensity_of_eq_zero hg hμ_meas hμ_nn hμ_zero)

/-- Global Lebesgue integrability of `fdfOutputDensity` when the input weighted measure is finite.
-/
theorem integrable_fdfOutputDensity (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_meas : Measurable μX) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x)
    [IsFiniteMeasure ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x))] :
    Integrable (fdfOutputDensity g nodes μX) volume := by
  let μ := (volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)
  refine ⟨(measurable_fdfOutputDensity hg hμ_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h_enorm : (fun y ↦ ‖fdfOutputDensity g nodes μX y‖ₑ) =
      fun y ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX y) := funext fun y ↦
    Real.eNorm_eq_ofReal (fdfOutputDensity_nonneg hg hμ_nn y)
  rw [h_enorm]
  have hmap_eq : (μ.map g) univ = ∫⁻ y, ENNReal.ofReal (fdfOutputDensity g nodes μX y) := by
    rw [map_withDensity_eq_withDensity_fdfOutputDensity hg hμ_meas hμ_nn,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← hmap_eq]
  exact measure_lt_top _ _

/-- Global Lebesgue integrability of `fdfOutputDensity` for continuous input densities on `[a, b]`.
-/
theorem integrable_fdfOutputDensity_of_continuousOn (hg : IsFoldingDomainFunction g a b nodes)
    {μX : ℝ → ℝ} (hμ_cont : ContinuousOn μX (Icc a b)) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x) :
    Integrable (fdfOutputDensity g nodes μX) volume := by
  classical
  let μX' : ℝ → ℝ := (Icc a b).piecewise μX 0
  have hmeas' : Measurable μX' :=
    ContinuousOn.measurable_piecewise hμ_cont continuousOn_const measurableSet_Icc
  have hnn' : ∀ x ∈ Icc a b, 0 ≤ μX' x := fun x hx ↦ by
    dsimp only [μX']
    rw [piecewise_eq_of_mem _ _ _ hx]; exact hμ_nn x hx
  have hint : IntegrableOn μX' (Icc a b) volume :=
    hμ_cont.integrableOn_Icc.congr_fun (fun x hx ↦ (piecewise_eq_of_mem (Icc a b) μX 0 hx).symm)
      measurableSet_Icc
  have hfin : IsFiniteMeasure
      ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX' x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Icc hnn')]
    exact ENNReal.ofReal_lt_top
  have hcongr : fdfOutputDensity g nodes μX = fdfOutputDensity g nodes μX' :=
    fdfOutputDensity_congr_Icc hg fun x hx ↦ (piecewise_eq_of_mem (Icc a b) μX 0 hx).symm
  rw [hcongr]
  exact integrable_fdfOutputDensity hg hmeas' hnn'

/-- Conservation of total mass: `∫ y, fdfOutputDensity g nodes μX y = ∫ x in a..b, μX x`. -/
theorem integral_fdfOutputDensity_eq (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_meas : Measurable μX) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x)
    [IsFiniteMeasure ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x))] :
    (∫ y, fdfOutputDensity g nodes μX y) = ∫ x in a..b, μX x := by
  let μ := (volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)
  have hint_Y := integrable_fdfOutputDensity hg hμ_meas hμ_nn
  have hμ_univ : μ univ = ∫⁻ x in Icc a b, ENNReal.ofReal (μX x) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_X : IntegrableOn μX (Icc a b) volume := by
    refine ⟨hμ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h_enorm : (fun x ↦ ‖μX x‖ₑ) =ᵐ[volume.restrict (Icc a b)]
        fun x ↦ ENNReal.ofReal (μX x) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact Real.eNorm_eq_ofReal (hμ_nn x hx)
    rw [lintegral_congr_ae h_enorm, ← hμ_univ]
    exact measure_lt_top μ univ
  have hmap_univ : (μ.map g) univ = ∫⁻ y, ENNReal.ofReal (fdfOutputDensity g nodes μX y) := by
    rw [map_withDensity_eq_withDensity_fdfOutputDensity hg hμ_meas hμ_nn,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_lin : ∫⁻ y, ENNReal.ofReal (fdfOutputDensity g nodes μX y) =
      ∫⁻ x in Icc a b, ENNReal.ofReal (μX x) := by
    rw [← hmap_univ, ← hμ_univ,
      Measure.map_apply_of_aemeasurable (aemeasurable_withDensity_Icc hg _) MeasurableSet.univ,
      preimage_univ]
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_Y
    (ae_of_all _ fun y ↦ fdfOutputDensity_nonneg hg hμ_nn y)
  have h2 := ofReal_integral_eq_lintegral_ofReal hint_X
    (ae_restrict_of_forall_mem measurableSet_Icc hμ_nn)
  rw [h_lin, ← h2, ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun y ↦ fdfOutputDensity_nonneg hg hμ_nn y)
    (setIntegral_nonneg measurableSet_Icc hμ_nn)] at h1
  rw [h1, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hg.lt.le]

/-- Normalization of `fdfOutputDensity` to `1` for probability input measures. -/
theorem integral_fdfOutputDensity_eq_one (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_meas : Measurable μX) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x)
    [IsProbabilityMeasure
      ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x))] :
    (∫ y, fdfOutputDensity g nodes μX y) = 1 := by
  let μ := (volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)
  have hint_Y := integrable_fdfOutputDensity hg hμ_meas hμ_nn
  have hmap_univ : (μ.map g) univ = ∫⁻ y, ENNReal.ofReal (fdfOutputDensity g nodes μX y) := by
    rw [map_withDensity_eq_withDensity_fdfOutputDensity hg hμ_meas hμ_nn,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_lin : ∫⁻ y, ENNReal.ofReal (fdfOutputDensity g nodes μX y) = 1 := by
    rw [← hmap_univ,
      Measure.map_apply_of_aemeasurable (aemeasurable_withDensity_Icc hg _) MeasurableSet.univ,
      preimage_univ]
    exact measure_univ
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_Y
    (ae_of_all _ fun y ↦ fdfOutputDensity_nonneg hg hμ_nn y)
  rw [h_lin, ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun y ↦ fdfOutputDensity_nonneg hg hμ_nn y) zero_le_one] at h1
  exact h1

/-- Integral representation of the pushforward CDF on `[critValMin, ∞)`. -/
theorem cdf_map_fdf_eq_integral (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_cont : ContinuousOn μX (Icc a b)) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x)
    [IsProbabilityMeasure
      ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x))]
    {z : ℝ} (hz : critValMin g nodes ≤ z) :
    cdf (Measure.map g ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x))) z =
      ∫ t in critValMin g nodes..z, fdfOutputDensity g nodes μX t := by
  let μ := (volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)
  have hmap : μ.map g =
      volume.withDensity fun t ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX t) :=
    map_withDensity_eq_withDensity_fdfOutputDensity_of_continuousOn hg hμ_cont hμ_nn
  have hae : AEMeasurable g μ := aemeasurable_withDensity_Icc hg _
  have hprob : IsProbabilityMeasure (μ.map g) :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ]
      exact measure_univ⟩
  have hint : Integrable (fdfOutputDensity g nodes μX) volume :=
    integrable_fdfOutputDensity_of_continuousOn hg hμ_cont hμ_nn
  rw [cdf_eq_real (μ.map g) z, Measure.real, hmap, withDensity_apply _ measurableSet_Iic]
  have hind : (Iic z).indicator (fun t ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX t)) =
      (Icc (critValMin g nodes) z).indicator
        (fun t ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX t)) := by
    ext t
    by_cases htz : t ≤ z
    · by_cases htm : critValMin g nodes ≤ t
      · simp [htz, htm]
      · rw [indicator_of_mem (mem_Iic.mpr htz),
          indicator_of_notMem (fun (h : t ∈ Icc (critValMin g nodes) z) ↦ htm h.1),
          fdfOutputDensity_of_notMem fun h ↦ htm h.1.1, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem (mt mem_Iic.mp htz),
        indicator_of_notMem (fun (h : t ∈ Icc (critValMin g nodes) z) ↦ htz h.2)]
  have h_lin : ∫⁻ t in Iic z, ENNReal.ofReal (fdfOutputDensity g nodes μX t) =
      ∫⁻ t in Ioc (critValMin g nodes) z, ENNReal.ofReal (fdfOutputDensity g nodes μX t) := by
    rw [← lintegral_indicator measurableSet_Iic, hind, lintegral_indicator measurableSet_Icc,
      setLIntegral_congr Ioc_ae_eq_Icc.symm]
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal
    (hint.integrableOn (s := Ioc (critValMin g nodes) z))
    (ae_of_all _ fun t ↦ fdfOutputDensity_nonneg hg hμ_nn t)
  rw [h_lin, ← h_ofReal,
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ fdfOutputDensity_nonneg hg hμ_nn t),
    ← intervalIntegral.integral_of_le hz]

/-- Main FDF CDF differentiation theorem: for every non-critical `y ∉ B`, the CDF of the
pushforward measure `μ.map g` is differentiable at `y` with derivative `fdfOutputDensity g nodes μX
y`. -/
theorem hasDerivAt_cdf_map_fdf (hg : IsFoldingDomainFunction g a b nodes) {μX : ℝ → ℝ}
    (hμ_cont : ContinuousOn μX (Icc a b)) (hμ_nn : ∀ x ∈ Icc a b, 0 ≤ μX x)
    [IsProbabilityMeasure
      ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x))]
    {y : ℝ} (hy : y ∉ (critValFinset g nodes : Set ℝ)) :
    HasDerivAt
      (cdf (Measure.map g
        ((volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x))))
      (fdfOutputDensity g nodes μX y) y := by
  let μ := (volume.restrict (Icc a b)).withDensity fun x ↦ ENNReal.ofReal (μX x)
  have hmap : μ.map g =
      volume.withDensity fun t ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX t) :=
    map_withDensity_eq_withDensity_fdfOutputDensity_of_continuousOn hg hμ_cont hμ_nn
  have hae : AEMeasurable g μ := aemeasurable_withDensity_Icc hg _
  have hprob : IsProbabilityMeasure (μ.map g) :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ]
      exact measure_univ⟩
  by_cases hlt : y < critValMin g nodes
  · have hzero : fdfOutputDensity g nodes μX y = 0 :=
      fdfOutputDensity_of_notMem fun h ↦ not_le_of_gt hlt h.1.1
    rw [hzero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    refine Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt) fun z hz ↦ ?_
    rw [cdf_eq_real (μ.map g) z, Measure.real, hmap, withDensity_apply _ measurableSet_Iic]
    have h_eq0 : ∫⁻ t in Iic z, ENNReal.ofReal (fdfOutputDensity g nodes μX t) = 0 := by
      rw [← lintegral_indicator measurableSet_Iic]
      refine lintegral_eq_zero_iff ?_ |>.mpr (ae_of_all _ fun t ↦ ?_)
      · exact (ENNReal.measurable_ofReal.comp
          (measurable_fdfOutputDensity_of_continuousOn hg hμ_cont)).indicator measurableSet_Iic
      · simp only [Pi.zero_apply]
        by_cases htz : t ≤ z
        · rw [indicator_of_mem htz,
            fdfOutputDensity_of_notMem fun h ↦ not_lt_of_ge (h.1.1.trans htz) hz,
            ENNReal.ofReal_zero]
        · exact indicator_of_notMem htz _
    rw [h_eq0, ENNReal.toReal_zero]
  · by_cases hgt : critValMax g nodes < y
    · have hzero : fdfOutputDensity g nodes μX y = 0 :=
        fdfOutputDensity_of_notMem fun h ↦ not_le_of_gt hgt h.1.2
      rw [hzero]
      refine (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq ?_
      refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt) fun z hz ↦ ?_
      rw [cdf_eq_real (μ.map g) z, Measure.real, hmap, withDensity_apply _ measurableSet_Iic]
      have hind : (Iic z).indicator (fun t ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX t)) =
          fun t ↦ ENNReal.ofReal (fdfOutputDensity g nodes μX t) := by
        ext t
        by_cases htz : t ≤ z
        · exact indicator_of_mem htz _
        · rw [indicator_of_notMem htz,
            fdfOutputDensity_of_notMem fun h ↦ htz (h.1.2.trans hz.le), ENNReal.ofReal_zero]
      have h_one : ∫⁻ t in Iic z, ENNReal.ofReal (fdfOutputDensity g nodes μX t) = 1 := by
        rw [← lintegral_indicator measurableSet_Iic, hind,
          ← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ, ← hmap]
        exact measure_univ
      rw [h_one, ENNReal.toReal_one]
    · have hy_mem :
          y ∈ Icc (critValMin g nodes) (critValMax g nodes) \ (critValFinset g nodes : Set ℝ) :=
        ⟨⟨not_lt.mp hlt, not_lt.mp hgt⟩, hy⟩
      have hy_gt : critValMin g nodes < y := lt_of_le_of_ne hy_mem.1.1 fun heq ↦
        hy (Finset.mem_coe.mpr (heq ▸ critValMin_def g nodes ▸ Finset.min'_mem _ _))
      obtain ⟨i, hyI, -⟩ := existsUnique_Ioo_critValSeq_of_mem_Icc_diff hy_mem
      have hcont : ContinuousAt (fdfOutputDensity g nodes μX) y :=
        (continuousOn_fdfOutputDensity_Ioo hg hμ_cont i).continuousAt (isOpen_Ioo.mem_nhds hyI)
      have hint : Integrable (fdfOutputDensity g nodes μX) volume :=
        integrable_fdfOutputDensity_of_continuousOn hg hμ_cont hμ_nn
      have hmeas : StronglyMeasurableAtFilter (fdfOutputDensity g nodes μX) (nhds y) volume :=
        (measurable_fdfOutputDensity_of_continuousOn hg hμ_cont).stronglyMeasurable
          |>.stronglyMeasurableAtFilter
      have hderiv := intervalIntegral.integral_hasDerivAt_right
        (a := critValMin g nodes) (b := y) hint.intervalIntegrable hmeas hcont
      refine hderiv.congr_of_eventuallyEq ?_
      refine Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy_gt) fun z hz ↦ ?_
      exact cdf_map_fdf_eq_integral hg hμ_cont hμ_nn hz.le

end PDFAndCDF

end Papers.arxiv_2308_03455
