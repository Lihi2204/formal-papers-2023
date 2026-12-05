module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2312_09363.PartitionOfUnity

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Papers.arxiv_2312_09363.CellPartition

/-!
# Discretization Isometry and Strong Projection Limits

This module formalizes Section 4 (Part 1) of V. Manuilov, *A continuous field of Roe algebras*,
`arXiv:2312.09363` (2025-03-05 revision): canonical Delone parameters and partitions of unity, the
synthesis operator `V_D`, the Gram-normalized isometry `U_D : ℓ²(D, ℂ) →ₗᵢ[ℂ] L²(X, μ)`, the
orthonormal system `ψ^D_u = U_D(δ_u)`, the orthogonal projection `P_D = U_D U_D^*` onto `H^D`,
strong operator convergence `P_{D_n} → 1` on `L²(X, μ)` as `R(D_n) → 0` (Lemma 4.1), and uniform
operator-norm convergence `‖(1 - P_{D_n}) P_{D_0}‖ → 0` on fixed Delone subspaces.

## Main declarations

* `IsDeloneSet.isRDense_deloneCovRad`, `canonicalSepRad`,
  `IsDeloneSet.isDeloneWith_canonical`, `canonicalDelonePou`,
  `canonicalDelonePou_spec`: exact `R(D)`-density over proper metric spaces, guarded
  positive separation radius, and canonical Delone partitions of unity.
* `synthesisCLM`, `discretizationBasisVec`,
  `discretizationIsometry`, `discretizationOrthonormal`,
  `discretizationProj`, `canonicalDiscretizationIsometry`,
  `canonicalDiscretizationProj`: synthesis operator, `(G^D)^{1/2} δ_u` basis vectors,
  discretization isometry `U_D`, orthonormal family `ψ^D_u`, and orthogonal projection `P_D`.
* `tendsto_discretizationProj_strong`,
  `tendsto_canonicalDiscretizationProj_strong`,
  `tendsto_norm_sub_discretizationProj_comp`: strong convergence `P_{D_n} → 1` on
  `L²(X, μ)` and uniform Lipschitz-subspace operator-norm approximation.

## Source correspondence

* `\label{S4}` isometry and projection construction (lines 372–384) —
  `synthesisCLM`, `discretizationBasisVec`,
  `discretizationIsometry`, `discretizationOrthonormal`,
  `discretizationProj`, `canonicalDiscretizationIsometry`,
  `canonicalDiscretizationProj`.
* `\label{stronglimit}` (lines 385–401) — `tendsto_discretizationProj_strong`,
  `tendsto_canonicalDiscretizationProj_strong`,
  `tendsto_norm_sub_discretizationProj_comp`.

## Formalization Notes

* None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology
open PaperLib (ell2Basis inner_ell2Basis_left inner_ell2Basis_of_ne ell2Basis_apply_self
  ell2Basis_apply_of_ne norm_ell2Basis)

open Metric
namespace Papers.arxiv_2312_09363

/-! ### Canonical Delone Parameters -/

section CanonicalDelone

variable {X : Type*} [MetricSpace X]

/-- Over a proper metric space, every Delone set `D` achieves its covering radius `deloneCovRad D`.
-/
theorem IsDeloneSet.isRDense_deloneCovRad [ProperSpace X] {D : Set X} (hD : IsDeloneSet D) :
    IsRDense (deloneCovRad D) D := fun x ↦ by
  choose y hyD hydist using fun k : ℕ ↦
    hD.isRDense_deloneCovRad_add (ε := 1 / ((k : ℝ) + 1)) (by positivity) x
  have hy_cb : ∀ k : ℕ, y k ∈ closedBall x (deloneCovRad D + 1) := fun k ↦ by
    rw [mem_closedBall']
    linarith [hydist k, div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1) (by positivity)]
  obtain ⟨z, -, φ, hφ, hz_lim⟩ :=
    (isCompact_closedBall x (deloneCovRad D + 1)).tendsto_subseq hy_cb
  have hzD : z ∈ D := hD.isClosed.mem_of_tendsto hz_lim (Eventually.of_forall fun k ↦ hyD (φ k))
  have h_rhs : Tendsto (fun k : ℕ ↦ deloneCovRad D + 1 / ((φ k : ℝ) + 1)) atTop
      (𝓝 (deloneCovRad D)) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact (one_div_lt (by positivity) hε).mpr <|
      hK.trans_le (by exact_mod_cast Nat.le_succ_of_le (hk.trans (hφ.id_le k)))
  exact ⟨z, hzD, le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hz_lim) h_rhs
    (Eventually.of_forall fun k ↦ hydist (φ k))⟩

/-- Guarded positive separation radius `(min 1 (deloneSep D)).toReal` of a subset `D ⊆ X`, which
remains strictly positive and finite even when `D` is a singleton (`deloneSep D = ⊤`). -/
noncomputable def canonicalSepRad (D : Set X) : ℝ := (min 1 (deloneSep D)).toReal

lemma canonicalSepRad_def (D : Set X) : canonicalSepRad D = (min 1 (deloneSep D)).toReal := rfl

private lemma min_one_deloneSep_ne_top (D : Set X) : min (1 : ℝ≥0∞) (deloneSep D) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left (1 : ℝ≥0∞) (deloneSep D))

/-- `canonicalSepRad D` is always bounded above by `1`. -/
theorem canonicalSepRad_le_one (D : Set X) : canonicalSepRad D ≤ 1 := by
  rw [canonicalSepRad_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left (1 : ℝ≥0∞) (deloneSep D))

/-- `canonicalSepRad D` is strictly positive for every Delone set `D`. -/
theorem IsDeloneSet.canonicalSepRad_pos {D : Set X} (hD : IsDeloneSet D) :
    0 < canonicalSepRad D :=
  ENNReal.toReal_pos (lt_min (zero_lt_one' ℝ≥0∞) hD.deloneSep_pos).ne' (min_one_deloneSep_ne_top D)

/-- Every subset `D ⊆ X` is `canonicalSepRad D`-discrete. -/
theorem isRDiscrete_canonicalSepRad (D : Set X) : IsRDiscrete (canonicalSepRad D) D := by
  rw [← ofReal_le_deloneSep_iff, canonicalSepRad_def,
    ENNReal.ofReal_toReal (min_one_deloneSep_ne_top D)]
  exact min_le_right (1 : ℝ≥0∞) (deloneSep D)

/-- Over a nonempty proper metric space without isolated points, every Delone set `D` is an
`(canonicalSepRad D, deloneCovRad D)`-Delone set. -/
theorem IsDeloneSet.isDeloneWith_canonical [ProperSpace X] [Nonempty X] [PerfectSpace X]
    {D : Set X} (hD : IsDeloneSet D) : IsDeloneWith (canonicalSepRad D) (deloneCovRad D) D :=
  ⟨hD.canonicalSepRad_pos, hD.deloneCovRad_pos, isRDiscrete_canonicalSepRad D,
    hD.isRDense_deloneCovRad⟩

end CanonicalDelone



/-! ### Canonical Delone Partition of Unity -/

section CanonicalPou

variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X] [PerfectSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Canonical Lipschitz partition of unity subordinated to a Delone set `D` with parameters
`(canonicalSepRad D, deloneCovRad D)`. -/
noncomputable def canonicalDelonePou {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {D : Set X} (hD : IsDeloneSet D) : D → X → ℝ :=
  (exists_isDelonePartitionOfUnity hμ hD.isDeloneWith_canonical).choose

lemma canonicalDelonePou_def {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {D : Set X} (hD : IsDeloneSet D) :
    canonicalDelonePou hμ hD =
      (exists_isDelonePartitionOfUnity hμ hD.isDeloneWith_canonical).choose := rfl

/-- Specification of `canonicalDelonePou` as an
`(canonicalSepRad D, deloneCovRad D)`-Delone partition of unity. -/
theorem canonicalDelonePou_spec {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {D : Set X} (hD : IsDeloneSet D) :
    IsDelonePartitionOfUnity (canonicalSepRad D) (deloneCovRad D) D
      (canonicalDelonePou hμ hD) :=
  (exists_isDelonePartitionOfUnity hμ hD.isDeloneWith_canonical).choose_spec

end CanonicalPou

/-! ### Synthesis Operator, Isometry, Orthonormal System, and Projection -/

section DiscretizationOperators

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def pointwiseSynthesis {D : Set X} (φ : D → X → ℝ) (ξ : D → ℂ) (x : X) : ℂ :=
  ∑' u : D, ξ u * (φ u x : ℂ)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma finset_sum_pou_eq_one {r R : ℝ} {D : Set X} {φ : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (x : X) :
    ∑ u ∈ (hφ.finite_support_eval x).toFinset, φ u x = 1 := by
  rw [← hφ.tsum_eq_one x]
  exact (tsum_eq_sum fun u hu ↦ by
    by_contra hne; exact hu ((hφ.finite_support_eval x).mem_toFinset.mpr hne)).symm

omit [MeasurableSpace X] [BorelSpace X] in
private lemma pointwiseSynthesis_eq_sum_support {r R : ℝ} {D : Set X} {φ : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (ξ : D → ℂ) (x : X) :
    pointwiseSynthesis φ ξ x =
      ∑ u ∈ (hφ.finite_support_eval x).toFinset, ξ u * (φ u x : ℂ) :=
  tsum_eq_sum fun u hu ↦ by
    have h0 : φ u x = 0 := by
      by_contra hne; exact hu ((hφ.finite_support_eval x).mem_toFinset.mpr hne)
    simp [h0]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma norm_sq_pointwiseSynthesis_le {r R : ℝ} {D : Set X} {φ : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (ξ : D → ℂ) (x : X) :
    ‖pointwiseSynthesis φ ξ x‖ ^ 2 ≤ ∑' u : D, ‖ξ u‖ ^ 2 * φ u x := by
  let S : Finset D := (hφ.finite_support_eval x).toFinset
  have hnorm_le : ‖pointwiseSynthesis φ ξ x‖ ≤ ∑ u ∈ S, ‖ξ u‖ * φ u x := by
    rw [pointwiseSynthesis_eq_sum_support hφ]
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ.nonneg u x)]
  have hcs : (∑ u ∈ S, ‖ξ u‖ * φ u x) ^ 2 ≤ ∑ u ∈ S, ‖ξ u‖ ^ 2 * φ u x := by
    have hrew : (∑ u ∈ S, ‖ξ u‖ * φ u x) =
        ∑ u ∈ S, (‖ξ u‖ * Real.sqrt (φ u x)) * Real.sqrt (φ u x) :=
      Finset.sum_congr rfl fun u _ ↦ by rw [mul_assoc, Real.mul_self_sqrt (hφ.nonneg u x)]
    rw [hrew]; refine (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans_eq ?_
    have h1 : (∑ u ∈ S, (‖ξ u‖ * Real.sqrt (φ u x)) ^ 2) = ∑ u ∈ S, ‖ξ u‖ ^ 2 * φ u x :=
      Finset.sum_congr rfl fun u _ ↦ by rw [mul_pow, Real.sq_sqrt (hφ.nonneg u x)]
    have h2 : (∑ u ∈ S, Real.sqrt (φ u x) ^ 2) = 1 := by
      rw [← finset_sum_pou_eq_one hφ x]
      exact Finset.sum_congr rfl fun u _ ↦ Real.sq_sqrt (hφ.nonneg u x)
    rw [h1, h2, mul_one]
  have htsum : (∑ u ∈ S, ‖ξ u‖ ^ 2 * φ u x) = ∑' u : D, ‖ξ u‖ ^ 2 * φ u x :=
    (tsum_eq_sum fun u hu ↦ by
      have h0 : φ u x = 0 := by
        by_contra hne; exact hu ((hφ.finite_support_eval x).mem_toFinset.mpr hne)
      simp [h0]).symm
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (hcs.trans_eq htsum)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma norm_sq_pointwiseSynthesis_le_indicator {r R : ℝ} {D : Set X} {φ : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (ξ : lp (fun _ : D ↦ ℂ) 2) (x : X) :
    ‖pointwiseSynthesis φ ξ x‖ ^ 2 ≤
      ∑' u : D, (Metric.ball u.1 (2 * R)).indicator (fun _ : X ↦ ‖ξ u‖ ^ 2) x := by
  have hxi : Summable (fun u : D ↦ ‖ξ u‖ ^ 2) := by simpa using (lp.memℓp ξ).summable two_pos
  refine (norm_sq_pointwiseSynthesis_le hφ ξ x).trans <|
    (hxi.of_nonneg_of_le (fun u ↦ mul_nonneg (sq_nonneg _) (hφ.nonneg u x))
      (fun u ↦ mul_le_of_le_one_right (sq_nonneg _) (hφ.le_one u x))).tsum_le_tsum (fun u ↦ ?_)
      (hxi.of_nonneg_of_le (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
        (fun u ↦ Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) x))
  by_cases hx : x ∈ Metric.ball u.1 (2 * R)
  · rw [Set.indicator_of_mem hx]; exact mul_le_of_le_one_right (sq_nonneg _) (hφ.le_one u x)
  · rw [Set.indicator_of_notMem hx, hφ.apply_eq_zero_of_notMem_ball hx, mul_zero]

private lemma continuous_pointwiseSynthesis {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) {φ : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (ξ : D → ℂ) :
    Continuous (pointwiseSynthesis φ ξ) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨N, hN⟩ :=
    hμ.exists_inter_ball_ncard_le hD.1 hD.2.2.1 (2 * R + 1) (by linarith [hD.2.1])
  have himg : (Subtype.val : D → X) '' {u : D | u.1 ∈ Metric.ball x₀ (2 * R + 1)} ⊆
      D ∩ Metric.ball x₀ (2 * R + 1) := by rintro _ ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
  have hS₀_fin := ((hN x₀).1.subset himg).of_finite_image Subtype.val_injective.injOn
  let K₀ : Finset D := hS₀_fin.toFinset
  have hloc : pointwiseSynthesis φ ξ =ᶠ[𝓝 x₀] fun y ↦ ∑ u ∈ K₀, ξ u * (φ u y : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with y hy
    refine tsum_eq_sum fun u hu ↦ ?_
    have hu_not : u.1 ∉ Metric.ball x₀ (2 * R + 1) := fun hm ↦ hu (hS₀_fin.mem_toFinset.mpr hm)
    have hy_not : y ∉ Metric.ball u.1 (2 * R) := fun hyu ↦ hu_not <| Metric.mem_ball.mpr <| by
      have htri := dist_triangle u.1 y x₀; rw [dist_comm u.1 y] at htri
      linarith [Metric.mem_ball.mp hy, Metric.mem_ball.mp hyu]
    simp [hφ.apply_eq_zero_of_notMem_ball hy_not]
  have hcont_sum : Continuous (fun y : X ↦ ∑ u ∈ K₀, ξ u * (φ u y : ℂ)) := by
    have : ∀ u : D, Continuous (fun y : X ↦ (φ u y : ℂ)) :=
      fun u ↦ Complex.continuous_ofReal.comp (hφ.continuous u)
    fun_prop
  exact hcont_sum.continuousAt.congr hloc.symm

private lemma lintegral_tsum_ball_indicator_le {μ : Measure X} {D : Set X} {S C : ℝ}
    (hC : ∀ x : X, μ (Metric.ball x S) ≤ ENNReal.ofReal C) (ξ : lp (fun _ : D ↦ ℂ) 2) :
    (∫⁻ x, ENNReal.ofReal
      (∑' u : D, (Metric.ball u.1 S).indicator (fun _ : X ↦ ‖ξ u‖ ^ 2) x) ∂μ) ≤
        ENNReal.ofReal (C * ‖ξ‖ ^ 2) := by
  have hsum_sq : Summable (fun u : D ↦ ‖ξ u‖ ^ 2) := by simpa using (lp.memℓp ξ).summable two_pos
  have htsum_eq : (∑' u : D, ‖ξ u‖ ^ 2) = ‖ξ‖ ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) two_pos ξ; norm_num at hnorm; exact hnorm.symm
  let f_nn : D → ℝ≥0 := fun u ↦ ⟨‖ξ u‖ ^ 2, sq_nonneg _⟩
  let S_supp : Set D := {u : D | ξ u ≠ 0}
  have hsum_I : Summable (fun i : S_supp ↦ ‖ξ i.1‖ ^ 2) := hsum_sq.subtype _
  have : Countable S_supp := by
    have hsup : (Function.support f_nn).Countable :=
      Summable.countable_support_nnreal f_nn (NNReal.summable_coe.mp hsum_sq)
    have hsub : S_supp ⊆ Function.support f_nn := fun u hu hzero ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hu) (congrArg Subtype.val hzero)
    exact (hsup.mono hsub).to_subtype
  have hpt : ∀ x : X,
      ENNReal.ofReal (∑' u : D, (Metric.ball u.1 S).indicator (fun _ : X ↦ ‖ξ u‖ ^ 2) x) ≤
        ∑' i : S_supp, ENNReal.ofReal (‖ξ i.1‖ ^ 2) *
          (Metric.ball i.1.1 S).indicator (fun _ : X ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    have hsum_x : Summable (fun u : D ↦
        (Metric.ball u.1 S).indicator (fun _ : X ↦ ‖ξ u‖ ^ 2) x) :=
      hsum_sq.of_nonneg_of_le
        (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
        (fun u ↦ Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) x)
    have hsub_eq : (∑' u : D, (Metric.ball u.1 S).indicator (fun _ : X ↦ ‖ξ u‖ ^ 2) x) =
        ∑' i : S_supp, (Metric.ball i.1.1 S).indicator (fun _ : X ↦ ‖ξ i.1‖ ^ 2) x :=
      (tsum_subtype_eq_of_support_subset (f := fun u : D ↦
        (Metric.ball u.1 S).indicator (fun _ : X ↦ ‖ξ u‖ ^ 2) x) (s := S_supp) fun u hu ↦ by
          by_contra h0; have hξ0 : ξ u = 0 := by simpa [S_supp] using h0
          exact hu (by simp [hξ0])).symm
    rw [hsub_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x) (hsum_x.subtype _)]
    exact tsum_le_tsum fun i ↦ by by_cases hx : x ∈ Metric.ball i.1.1 S <;> simp [hx]
  have hmeas_ind : ∀ i : S_supp, AEMeasurable
      ((Metric.ball i.1.1 S).indicator (fun _ : X ↦ (1 : ℝ≥0∞))) μ :=
    fun _ ↦ aemeasurable_const.indicator Metric.isOpen_ball.measurableSet
  calc (∫⁻ x, ENNReal.ofReal
        (∑' u : D, (Metric.ball u.1 S).indicator (fun _ : X ↦ ‖ξ u‖ ^ 2) x) ∂μ)
    _ ≤ ∑' i : S_supp, ∫⁻ x, ENNReal.ofReal (‖ξ i.1‖ ^ 2) *
          (Metric.ball i.1.1 S).indicator (fun _ : X ↦ (1 : ℝ≥0∞)) x ∂μ :=
        (lintegral_mono hpt).trans_eq (lintegral_tsum fun i ↦ (hmeas_ind i).const_mul _)
    _ = ∑' i : S_supp, ENNReal.ofReal (‖ξ i.1‖ ^ 2) * μ (Metric.ball i.1.1 S) :=
        tsum_congr fun i ↦ by
          rw [lintegral_const_mul'' _ (hmeas_ind i),
            lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_const, one_mul,
            Measure.restrict_apply_univ]
    _ ≤ ∑' i : S_supp, ENNReal.ofReal (‖ξ i.1‖ ^ 2) * ENNReal.ofReal C :=
        tsum_le_tsum fun i ↦ by gcongr; exact hC i.1.1
    _ = ENNReal.ofReal (∑' i : S_supp, ‖ξ i.1‖ ^ 2) * ENNReal.ofReal C := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_I]
    _ ≤ ENNReal.ofReal (∑' u : D, ‖ξ u‖ ^ 2) * ENNReal.ofReal C := by
        gcongr
        exact hsum_I.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hsum_sq
    _ = ENNReal.ofReal (C * ‖ξ‖ ^ 2) := by
        rw [htsum_eq, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

private lemma eLpNorm_two_le_of_norm_sq_le_tsum_indicator {μ : Measure X} {D : Set X} {S B C : ℝ}
    {h : X → ℂ} (hh_meas : AEStronglyMeasurable h μ) (hB : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hC : ∀ x : X, μ (Metric.ball x S) ≤ ENNReal.ofReal C) (ξ : lp (fun _ : D ↦ ℂ) 2)
    (hpt : ∀ x : X, ‖h x‖ ^ 2 ≤ B ^ 2 *
      ∑' u : D, (Metric.ball u.1 S).indicator (fun _ : X ↦ ‖ξ u‖ ^ 2) x) :
    MemLp h 2 μ ∧ eLpNorm h 2 μ ≤ ENNReal.ofReal (B * Real.sqrt C * ‖ξ‖) := by
  have hpt_e : ∀ x : X, ‖h x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal
      (∑' u : D, (Metric.ball u.1 S).indicator (fun _ : X ↦ ‖ξ u‖ ^ 2) x) := fun x ↦ by
    have h1 : ‖h x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖h x‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h1, ← ENNReal.ofReal_mul (sq_nonneg B)]; exact ENNReal.ofReal_le_ofReal (hpt x)
  have hlint : (∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (B ^ 2 * (C * ‖ξ‖ ^ 2)) :=
    ((lintegral_mono hpt_e).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans <|
      (mul_le_mul_right (lintegral_tsum_ball_indicator_le hC ξ) _).trans_eq
        (ENNReal.ofReal_mul (sq_nonneg B)).symm
  have heLp : eLpNorm h 2 μ ≤ ENNReal.ofReal (B * Real.sqrt C * ‖ξ‖) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh_meas,
      ENNReal.toReal_ofNat]
    have hhalf : (0 : ℝ) ≤ 1 / (2 : ℝ) := by positivity
    refine ((ENNReal.rpow_le_rpow hlint hhalf).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg (by positivity) hhalf)).trans_eq ?_
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB,
      Real.sqrt_mul hC₀, Real.sqrt_sq (norm_nonneg ξ), ← mul_assoc]
  exact ⟨heLp.trans_lt ENNReal.ofReal_lt_top, heLp⟩

private lemma memLp_pointwiseSynthesis_and_eLpNorm_le {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R C : ℝ} {D : Set X}
    (hD : IsDeloneWith r R D) {φ : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (hC₀ : 0 ≤ C)
    (hC : ∀ x : X, μ (Metric.ball x (2 * R)) ≤ ENNReal.ofReal C) (ξ : lp (fun _ : D ↦ ℂ) 2) :
    MemLp (pointwiseSynthesis φ ξ) 2 μ ∧
      eLpNorm (pointwiseSynthesis φ ξ) 2 μ ≤ ENNReal.ofReal (Real.sqrt C * ‖ξ‖) := by
  simpa only [one_mul] using eLpNorm_two_le_of_norm_sq_le_tsum_indicator
    (continuous_pointwiseSynthesis hμ hD hφ ξ).aestronglyMeasurable zero_le_one hC₀ hC ξ
    fun x ↦ by simpa only [one_pow, one_mul] using norm_sq_pointwiseSynthesis_le_indicator hφ ξ x

/-- Existence of the bounded synthesis operator `V_D : ℓ²(D, ℂ) →L[ℂ] L²(X, μ)` mapping `ξ` to the
`L²` class of `x ↦ ∑' u : D, ξ u * φ u x`. -/
theorem exists_synthesisCLM {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    ∃ V : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 μ,
      (∀ ξ : lp (fun _ : D ↦ ℂ) 2,
        (V ξ : X → ℂ) =ᵐ[μ] fun x ↦ ∑' u : D, ξ u * (φ u x : ℂ)) ∧
      (∀ u : D, V (ell2Basis D u) = delonePouL2 hμ hφ u) := by
  obtain ⟨_, _, C, hC, hC_bounds⟩ := hμ (2 * R) (by linarith [hD.2.1])
  have hmem : ∀ ξ : lp (fun _ : D ↦ ℂ) 2, MemLp (pointwiseSynthesis φ ξ) 2 μ :=
    fun ξ ↦ (memLp_pointwiseSynthesis_and_eLpNorm_le hμ hD hφ hC.le (fun x ↦ (hC_bounds x).2) ξ).1
  let V : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 μ := LinearMap.mkContinuous
    { toFun := fun ξ ↦ (hmem ξ).toLp (pointwiseSynthesis φ ξ)
      map_add' := fun ξ η ↦ Lp.ext <| by
        filter_upwards [(hmem (ξ + η)).coeFn_toLp,
          Lp.coeFn_add ((hmem ξ).toLp (pointwiseSynthesis φ ξ))
            ((hmem η).toLp (pointwiseSynthesis φ η)),
          (hmem ξ).coeFn_toLp, (hmem η).coeFn_toLp] with x hx1 hadd hx2 hx3
        rw [hx1, hadd, Pi.add_apply, hx2, hx3, pointwiseSynthesis_eq_sum_support hφ,
          pointwiseSynthesis_eq_sum_support hφ, pointwiseSynthesis_eq_sum_support hφ,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [add_mul]
      map_smul' := fun c ξ ↦ Lp.ext <| by
        filter_upwards [(hmem (c • ξ)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem ξ).toLp (pointwiseSynthesis φ ξ)),
          (hmem ξ).coeFn_toLp] with x hx1 hsmul hx2
        rw [hx1, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx2,
          pointwiseSynthesis_eq_sum_support hφ, pointwiseSynthesis_eq_sum_support hφ,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [mul_assoc] }
    (Real.sqrt C) fun ξ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (memLp_pointwiseSynthesis_and_eLpNorm_le hμ hD hφ hC.le
          (fun x ↦ (hC_bounds x).2) ξ).2).trans_eq (ENNReal.toReal_ofReal (by positivity))
  refine ⟨V, fun ξ ↦ (hmem ξ).coeFn_toLp, fun u ↦ Lp.ext ?_⟩
  have hVu : (V (ell2Basis D u) : X → ℂ) =ᵐ[μ] pointwiseSynthesis φ (ell2Basis D u) :=
    (hmem (ell2Basis D u)).coeFn_toLp
  filter_upwards [hVu, coeFn_delonePouL2 hμ hφ u] with x hsyn hphi
  rw [hsyn, hphi, pointwiseSynthesis, tsum_eq_single u]
  · simp
  · intro v hvu; simp [ell2Basis_apply_of_ne hvu]

/-- Bounded synthesis operator `V_D : ℓ²(D, ℂ) →L[ℂ] L²(X, μ)` mapping `ξ` to
`x ↦ ∑' u : D, ξ u * φ u x` and sending `δ_u` to `delonePouL2 hμ hφ u`. -/
noncomputable def synthesisCLM {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    lp (fun _ : D ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 μ := (exists_synthesisCLM hμ hD hφ).choose

lemma synthesisCLM_def {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    synthesisCLM hμ hD hφ = (exists_synthesisCLM hμ hD hφ).choose := rfl

/-- Almost-everywhere evaluation of `synthesisCLM` as `x ↦ ∑' u : D, ξ u * φ u x`. -/
theorem coeFn_synthesisCLM {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (ξ : lp (fun _ : D ↦ ℂ) 2) :
    (synthesisCLM hμ hD hφ ξ : X → ℂ) =ᵐ[μ] fun x ↦ ∑' u : D, ξ u * (φ u x : ℂ) :=
  (exists_synthesisCLM hμ hD hφ).choose_spec.1 ξ

/-- `synthesisCLM` maps `ell2Basis D u` to `delonePouL2 hμ hφ u`. -/
@[simp, grind =]
theorem synthesisCLM_ell2Basis {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    synthesisCLM hμ hD hφ (ell2Basis D u) = delonePouL2 hμ hφ u :=
  (exists_synthesisCLM hμ hD hφ).choose_spec.2 u

/-- Coordinate evaluation `(synthesisCLM hμ hD hφ).adjoint f u = ⟪delonePouL2 hμ hφ u, f⟫_ℂ`. -/
@[simp, grind =]
theorem synthesisCLM_adjoint_apply {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (f : Lp ℂ 2 μ) (u : D) :
    (synthesisCLM hμ hD hφ).adjoint f u = ⟪delonePouL2 hμ hφ u, f⟫_ℂ := by
  rw [← inner_ell2Basis_left, ContinuousLinearMap.adjoint_inner_right, synthesisCLM_ell2Basis]

/-- Operator factorization `V_D^* V_D = G^D`. -/
@[simp]
theorem adjoint_comp_synthesisCLM_eq_gramOperator {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    (synthesisCLM hμ hD hφ).adjoint.comp (synthesisCLM hμ hD hφ) = gramOperator hμ hD hφ :=
  ContinuousLinearMap.ext_ell2Basis fun u v ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      synthesisCLM_ell2Basis, synthesisCLM_ell2Basis, ← gramEntry_def, inner_ell2Basis_gramOperator]

/-- Continuous linear equivalence on `ℓ²(D, ℂ)` induced by `gramOperatorSqrt` and
`gramOperatorInvSqrt`. -/
noncomputable def gramOperatorSqrtCLE {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    lp (fun _ : D ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : D ↦ ℂ) 2 :=
  ContinuousLinearEquiv.equivOfInverse (gramOperatorSqrt hμ hD hφ) (gramOperatorInvSqrt hμ hD hφ)
    (fun ξ ↦ DFunLike.congr_fun (gramOperatorSqrt_and_inv_spec hμ hD hφ).2.2.2.2.2.2.2.2 ξ)
    (fun ξ ↦ DFunLike.congr_fun (gramOperatorSqrt_and_inv_spec hμ hD hφ).2.2.2.2.2.2.2.1 ξ)

@[simp]
lemma gramOperatorSqrtCLE_apply {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (ξ : lp (fun _ : D ↦ ℂ) 2) :
    gramOperatorSqrtCLE hμ hD hφ ξ = gramOperatorSqrt hμ hD hφ ξ := rfl

@[simp]
lemma gramOperatorSqrtCLE_symm_apply {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (ξ : lp (fun _ : D ↦ ℂ) 2) :
    (gramOperatorSqrtCLE hμ hD hφ).symm ξ = gramOperatorInvSqrt hμ hD hφ ξ := rfl

/-- Transformed basis vector `ξ_u = (G^D)^{1/2} δ_u` in `ℓ²(D, ℂ)` whose image under `U_D` is
`φ^D_u`. -/
noncomputable def discretizationBasisVec {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    lp (fun _ : D ↦ ℂ) 2 := gramOperatorSqrt hμ hD hφ (ell2Basis D u)

lemma discretizationBasisVec_def {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    discretizationBasisVec hμ hD hφ u = gramOperatorSqrt hμ hD hφ (ell2Basis D u) := rfl

/-- Inner-product Gram identity `⟪ξ_u, ξ_v⟫ = g^D_{uv}` for `discretizationBasisVec`.
-/
@[simp, grind =]
theorem inner_discretizationBasisVec {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u v : D) :
    ⟪discretizationBasisVec hμ hD hφ u, discretizationBasisVec hμ hD hφ v⟫_ℂ =
      gramEntry hμ hφ u v := by
  have hspec := gramOperatorSqrt_and_inv_spec hμ hD hφ
  have hsa : (gramOperatorSqrt hμ hD hφ).adjoint = gramOperatorSqrt hμ hD hφ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hspec.2.2.1
  rw [discretizationBasisVec_def, discretizationBasisVec_def,
    ← ContinuousLinearMap.adjoint_inner_right, hsa, ← ContinuousLinearMap.comp_apply,
    hspec.2.2.2.2.2.2.1, inner_ell2Basis_gramOperator]

private lemma orthonormal_ell2Basis_local (Y : Type*) : Orthonormal ℂ (ell2Basis Y) := by
  refine ⟨fun y ↦ norm_ell2Basis y, ?_⟩; intro i j hne; exact inner_ell2Basis_of_ne hne.symm

/-- Linear independence of `discretizationBasisVec hμ hD hφ` over `ℂ`. -/
theorem linearIndependent_discretizationBasisVec {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    LinearIndependent ℂ (discretizationBasisVec hμ hD hφ) :=
  (orthonormal_ell2Basis_local D).linearIndependent.map'
    (gramOperatorSqrtCLE hμ hD hφ).toLinearEquiv.toLinearMap (LinearEquiv.ker _)

/-- Norm density of the linear span of `discretizationBasisVec hμ hD hφ` in `ℓ²(D, ℂ)`. -/
theorem topologicalClosure_span_discretizationBasisVec {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    (Submodule.span ℂ (Set.range (discretizationBasisVec hμ hD hφ))).topologicalClosure = ⊤ := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro η hη
  have hspec := gramOperatorSqrt_and_inv_spec hμ hD hφ
  have hsa : (gramOperatorSqrt hμ hD hφ).adjoint = gramOperatorSqrt hμ hD hφ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hspec.2.2.1
  have hSη : gramOperatorSqrt hμ hD hφ η = 0 := by
    ext u
    rw [lp.coeFn_zero, Pi.zero_apply, ← inner_ell2Basis_left, ← hsa,
      ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ η).mp hη (discretizationBasisVec hμ hD hφ u)
      (Submodule.subset_span ⟨u, rfl⟩)
  calc η = (gramOperatorInvSqrt hμ hD hφ).comp (gramOperatorSqrt hμ hD hφ) η :=
        (DFunLike.congr_fun hspec.2.2.2.2.2.2.2.2 η).symm
    _ = 0 := by
        change gramOperatorInvSqrt hμ hD hφ (gramOperatorSqrt hμ hD hφ η) = 0
        rw [hSη, map_zero]

private lemma adjoint_comp_synthesis_invSqrt {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    ((synthesisCLM hμ hD hφ).comp (gramOperatorInvSqrt hμ hD hφ)).adjoint.comp
        ((synthesisCLM hμ hD hφ).comp (gramOperatorInvSqrt hμ hD hφ)) =
      ContinuousLinearMap.id ℂ (lp (fun _ : D ↦ ℂ) 2) := by
  have hspec := gramOperatorSqrt_and_inv_spec hμ hD hφ
  have hsa_inv : (gramOperatorInvSqrt hμ hD hφ).adjoint = gramOperatorInvSqrt hμ hD hφ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hspec.2.2.2.1
  calc ((synthesisCLM hμ hD hφ).comp (gramOperatorInvSqrt hμ hD hφ)).adjoint.comp
        ((synthesisCLM hμ hD hφ).comp (gramOperatorInvSqrt hμ hD hφ))
    _ = (gramOperatorInvSqrt hμ hD hφ).adjoint.comp
          (((synthesisCLM hμ hD hφ).adjoint.comp (synthesisCLM hμ hD hφ)).comp
            (gramOperatorInvSqrt hμ hD hφ)) := by rw [ContinuousLinearMap.adjoint_comp]; ext; rfl
    _ = ((gramOperatorInvSqrt hμ hD hφ).comp (gramOperatorSqrt hμ hD hφ)).comp
          ((gramOperatorSqrt hμ hD hφ).comp (gramOperatorInvSqrt hμ hD hφ)) := by
        rw [hsa_inv, adjoint_comp_synthesisCLM_eq_gramOperator, ← hspec.2.2.2.2.2.2.1]; ext; rfl
    _ = ContinuousLinearMap.id ℂ (lp (fun _ : D ↦ ℂ) 2) := by
        rw [hspec.2.2.2.2.2.2.2.2, hspec.2.2.2.2.2.2.2.1]; rfl

/-- The linear isometry `U_D = V_D ∘ (G^D)^{-1/2} : ℓ²(D, ℂ) →ₗᵢ[ℂ] L²(X, μ)` sending `ξ_u` to
`φ^D_u`. -/
noncomputable def discretizationIsometry {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    lp (fun _ : D ↦ ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap := ((synthesisCLM hμ hD hφ).comp (gramOperatorInvSqrt hμ hD hφ)).toLinearMap
  norm_map' ξ := by
    let U := (synthesisCLM hμ hD hφ).comp (gramOperatorInvSqrt hμ hD hφ)
    have hinner : ⟪U ξ, U ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left U ξ (U ξ)).symm.trans <| by
        change ⟪(U.adjoint.comp U) ξ, ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ
        rw [adjoint_comp_synthesis_invSqrt, ContinuousLinearMap.id_apply]
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

/-- Continuous-linear-map representation of `discretizationIsometry` as
`synthesisCLM ∘ gramOperatorInvSqrt`. -/
theorem toContinuousLinearMap_discretizationIsometry {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    (discretizationIsometry hμ hD hφ).toContinuousLinearMap =
      (synthesisCLM hμ hD hφ).comp (gramOperatorInvSqrt hμ hD hφ) := rfl

/-- Left-inverse identity `U_D^* U_D = id` on `ℓ²(D, ℂ)`. -/
theorem adjoint_comp_discretizationIsometry {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    (discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint.comp
        (discretizationIsometry hμ hD hφ).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (lp (fun _ : D ↦ ℂ) 2) := adjoint_comp_synthesis_invSqrt hμ hD hφ

/-- Factorization `U_D ∘ (G^D)^{1/2} = V_D`. -/
@[simp]
theorem discretizationIsometry_comp_gramOperatorSqrt {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    (discretizationIsometry hμ hD hφ).toContinuousLinearMap.comp (gramOperatorSqrt hμ hD hφ) =
      synthesisCLM hμ hD hφ := by
  rw [toContinuousLinearMap_discretizationIsometry, ContinuousLinearMap.comp_assoc,
    (gramOperatorSqrt_and_inv_spec hμ hD hφ).2.2.2.2.2.2.2.2]
  exact ContinuousLinearMap.comp_id _

/-- Defining action `U_D(ξ_u) = φ^D_u` of `discretizationIsometry` on
`discretizationBasisVec`. -/
@[simp, grind =]
theorem discretizationIsometry_basisVec {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    discretizationIsometry hμ hD hφ (discretizationBasisVec hμ hD hφ u) =
      delonePouL2 hμ hφ u := by
  change ((discretizationIsometry hμ hD hφ).toContinuousLinearMap.comp
    (gramOperatorSqrt hμ hD hφ)) (ell2Basis D u) = delonePouL2 hμ hφ u
  rw [discretizationIsometry_comp_gramOperatorSqrt, synthesisCLM_ell2Basis]

/-- Orthonormal family `ψ^D_u = U_D(δ_u)` in `L²(X, μ)`. -/
noncomputable def discretizationOrthonormal {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    Lp ℂ 2 μ := discretizationIsometry hμ hD hφ (ell2Basis D u)

lemma discretizationOrthonormal_def {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    discretizationOrthonormal hμ hD hφ u = discretizationIsometry hμ hD hφ (ell2Basis D u) := rfl

/-- `discretizationOrthonormal` is an orthonormal family in `L²(X, μ)`. -/
theorem orthonormal_discretizationOrthonormal {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    Orthonormal ℂ (discretizationOrthonormal hμ hD hφ) := by
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [discretizationOrthonormal_def, LinearIsometry.norm_map, norm_ell2Basis]
  · intro i j hne
    change ⟪discretizationOrthonormal hμ hD hφ i, discretizationOrthonormal hμ hD hφ j⟫_ℂ = 0
    rw [discretizationOrthonormal_def, discretizationOrthonormal_def,
      LinearIsometry.inner_map_map, inner_ell2Basis_of_ne hne.symm]

/-- Orthogonal projection `P_D = U_D U_D^* : L²(X, μ) →L[ℂ] L²(X, μ)` onto `H^D`. -/
noncomputable def discretizationProj {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (discretizationIsometry hμ hD hφ).toContinuousLinearMap.comp
    (discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint

lemma discretizationProj_def {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    discretizationProj hμ hD hφ =
      (discretizationIsometry hμ hD hφ).toContinuousLinearMap.comp
        (discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint := rfl

/-- `discretizationProj` is self-adjoint on `L²(X, μ)`. -/
theorem isSelfAdjoint_discretizationProj {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    IsSelfAdjoint (discretizationProj hμ hD hφ) := by
  change star (discretizationProj hμ hD hφ) = discretizationProj hμ hD hφ
  rw [discretizationProj_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- `discretizationProj` is idempotent: `P_D ∘ P_D = P_D`. -/
@[simp]
theorem discretizationProj_comp_self {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    (discretizationProj hμ hD hφ).comp (discretizationProj hμ hD hφ) =
      discretizationProj hμ hD hφ := by
  let U := (discretizationIsometry hμ hD hφ).toContinuousLinearMap
  calc (U.comp U.adjoint).comp (U.comp U.adjoint)
    _ = U.comp ((U.adjoint.comp U).comp U.adjoint) := by ext; rfl
    _ = U.comp U.adjoint := by rw [adjoint_comp_discretizationIsometry, ContinuousLinearMap.id_comp]

/-- `discretizationProj` fixes every vector in the range of
`discretizationIsometry`. -/
@[simp]
theorem discretizationProj_discretizationIsometry {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (ξ : lp (fun _ : D ↦ ℂ) 2) :
    discretizationProj hμ hD hφ (discretizationIsometry hμ hD hφ ξ) =
      discretizationIsometry hμ hD hφ ξ := by
  change ((discretizationIsometry hμ hD hφ).toContinuousLinearMap.comp
    ((discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint.comp
      (discretizationIsometry hμ hD hφ).toContinuousLinearMap)) ξ = _
  rw [adjoint_comp_discretizationIsometry, ContinuousLinearMap.comp_id]; rfl

/-- `discretizationProj` fixes every vector in the range of
`synthesisCLM`. -/
@[simp]
theorem discretizationProj_synthesisCLM {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (ξ : lp (fun _ : D ↦ ℂ) 2) :
    discretizationProj hμ hD hφ (synthesisCLM hμ hD hφ ξ) = synthesisCLM hμ hD hφ ξ := by
  rw [← discretizationIsometry_comp_gramOperatorSqrt hμ hD hφ]
  exact discretizationProj_discretizationIsometry hμ hD hφ (gramOperatorSqrt hμ hD hφ ξ)

/-- `discretizationProj` fixes each `delonePouL2 hμ hφ u`. -/
@[simp, grind =]
theorem discretizationProj_delonePouL2 {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    discretizationProj hμ hD hφ (delonePouL2 hμ hφ u) = delonePouL2 hμ hφ u := by
  rw [← synthesisCLM_ell2Basis hμ hD hφ u, discretizationProj_synthesisCLM]

/-- `discretizationProj` fixes each `discretizationOrthonormal hμ hD hφ u`. -/
@[simp, grind =]
theorem discretizationProj_discretizationOrthonormal {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    discretizationProj hμ hD hφ (discretizationOrthonormal hμ hD hφ u) =
      discretizationOrthonormal hμ hD hφ u :=
  discretizationProj_discretizationIsometry hμ hD hφ (ell2Basis D u)

private lemma norm_proj_le_of_sa_idem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {Q : E →L[ℂ] E} (hsa : Q.adjoint = Q) (hidem : Q.comp Q = Q) (w : E) :
    ‖Q w‖ ≤ ‖w‖ := by
  have hsq : ‖Q w‖ ^ 2 ≤ ‖Q w‖ * ‖w‖ := calc
    ‖Q w‖ ^ 2 = RCLike.re ⟪Q w, Q w⟫_ℂ := (inner_self_eq_norm_sq (Q w)).symm
    _ = RCLike.re ⟪(Q.adjoint.comp Q) w, w⟫_ℂ := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    _ = RCLike.re ⟪Q w, w⟫_ℂ := by rw [hsa, hidem]
    _ ≤ ‖Q w‖ * ‖w‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (Q w)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg w
  · nlinarith

/-- Contractive norm bound `‖P_D f‖ ≤ ‖f‖` for `discretizationProj`. -/
theorem norm_discretizationProj_apply_le {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (f : Lp ℂ 2 μ) :
    ‖discretizationProj hμ hD hφ f‖ ≤ ‖f‖ :=
  norm_proj_le_of_sa_idem
    (by rw [← ContinuousLinearMap.star_eq_adjoint]; exact isSelfAdjoint_discretizationProj hμ hD hφ)
    (discretizationProj_comp_self hμ hD hφ) f

/-- The operator range of `discretizationProj` coincides with the ranges of
`synthesisCLM` and `discretizationIsometry`. -/
theorem range_discretizationProj_eq_range_synthesisCLM {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    LinearMap.range (discretizationProj hμ hD hφ).toLinearMap =
      LinearMap.range (synthesisCLM hμ hD hφ).toLinearMap ∧
    LinearMap.range (discretizationProj hμ hD hφ).toLinearMap =
      LinearMap.range (discretizationIsometry hμ hD hφ).toLinearMap := by
  have hPU : LinearMap.range (discretizationProj hμ hD hφ).toLinearMap =
      LinearMap.range (discretizationIsometry hμ hD hφ).toLinearMap := by
    ext g
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearIsometry.coe_toLinearMap]
    exact ⟨fun ⟨f, hf⟩ ↦ ⟨(discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint f, hf⟩,
      fun ⟨ξ, hξ⟩ ↦ ⟨discretizationIsometry hμ hD hφ ξ,
        hξ ▸ discretizationProj_discretizationIsometry hμ hD hφ ξ⟩⟩
  refine ⟨hPU.trans ?_, hPU⟩; ext g
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearIsometry.coe_toLinearMap]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨gramOperatorInvSqrt hμ hD hφ ξ, hξ⟩,
    fun ⟨η, hη⟩ ↦ ⟨gramOperatorSqrt hμ hD hφ η,
      (DFunLike.congr_fun (discretizationIsometry_comp_gramOperatorSqrt hμ hD hφ) η).trans hη⟩⟩

private lemma range_clm_eq_topologicalClosure_span_ell2Basis {D : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] E)
    (hclosed : IsClosed ((LinearMap.range T.toLinearMap : Submodule ℂ E) : Set E)) :
    LinearMap.range T.toLinearMap =
      (Submodule.span ℂ (Set.range fun u : D ↦ T (ell2Basis D u))).topologicalClosure := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _ ?_ hclosed)
  · intro g hg
    obtain ⟨ξ, rfl⟩ := hg
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto ((lp.hasSum_single (by norm_num) ξ).map T T.continuous)
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun u _ ↦ ?_)
    have hs : lp.single 2 u (ξ u) = ξ u • ell2Basis D u := by
      ext w; by_cases hw : w = u
      · subst hw; simp
      · simp [ell2Basis_apply_of_ne hw, lp.single_apply, Pi.single_eq_of_ne hw]
    simp only [Function.comp_apply, hs, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩; exact ⟨ell2Basis D u, rfl⟩

/-- The operator range `H^D` of `discretizationProj` equals the closed linear spans of
`delonePouL2 hμ hφ` and `discretizationOrthonormal hμ hD hφ`. -/
theorem range_discretizationProj_eq_topologicalClosure_span {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    LinearMap.range (discretizationProj hμ hD hφ).toLinearMap =
      (Submodule.span ℂ (Set.range (delonePouL2 hμ hφ))).topologicalClosure ∧
    LinearMap.range (discretizationProj hμ hD hφ).toLinearMap =
      (Submodule.span ℂ (Set.range (discretizationOrthonormal hμ hD hφ))).topologicalClosure := by
  obtain ⟨hPV, hPU⟩ := range_discretizationProj_eq_range_synthesisCLM hμ hD hφ
  have hclosed_U : IsClosed
      ((LinearMap.range (discretizationIsometry hμ hD hφ).toContinuousLinearMap.toLinearMap :
        Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := by
    have himg : ((LinearMap.range (discretizationIsometry hμ hD hφ).toLinearMap :
        Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) =
          (discretizationIsometry hμ hD hφ) '' Set.univ := by ext; simp
    exact himg ▸ ((LinearIsometry.isComplete_image_iff
      (discretizationIsometry hμ hD hφ)).mpr isComplete_univ).isClosed
  refine ⟨hPV.trans ?_, hPU.trans
    (range_clm_eq_topologicalClosure_span_ell2Basis _ hclosed_U)⟩
  simpa only [synthesisCLM_ell2Basis] using range_clm_eq_topologicalClosure_span_ell2Basis
    (synthesisCLM hμ hD hφ) (hPV.symm.trans hPU ▸ hclosed_U)

/-- Best-approximation inequality `‖f - P_D f‖ ≤ ‖f - g‖` for `g ∈ range (synthesisCLM hμ hD hφ)`.
-/
theorem norm_sub_discretizationProj_le {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (f : Lp ℂ 2 μ)
    {g : Lp ℂ 2 μ} (hg : g ∈ Set.range (synthesisCLM hμ hD hφ)) :
    ‖f - discretizationProj hμ hD hφ f‖ ≤ ‖f - g‖ := by
  obtain ⟨ξ, rfl⟩ := hg
  let P := discretizationProj hμ hD hφ
  let Q := ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) - P
  have hP_sa : P.adjoint = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact isSelfAdjoint_discretizationProj hμ hD hφ
  have hQ_idem : Q.comp Q = Q := ContinuousLinearMap.ext fun h ↦ by
    have hPP : P (P h) = P h := DFunLike.congr_fun (discretizationProj_comp_self hμ hD hφ) h
    change (h - P h) - P (h - P h) = h - P h; rw [map_sub, hPP, sub_self, sub_zero]
  have hQ_diff : Q (f - synthesisCLM hμ hD hφ ξ) = f - P f := by
    have hQ_syn : Q (synthesisCLM hμ hD hφ ξ) = 0 :=
      sub_eq_zero.mpr (discretizationProj_synthesisCLM hμ hD hφ ξ).symm
    rw [map_sub, hQ_syn, sub_zero]; rfl
  rw [← hQ_diff]
  exact norm_proj_le_of_sa_idem (by rw [map_sub, ContinuousLinearMap.adjoint_id, hP_sa]) hQ_idem _

end DiscretizationOperators

section CanonicalDiscretizationOperators

variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X] [PerfectSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Canonical discretization isometry `U_D : ℓ²(D, ℂ) →ₗᵢ[ℂ] L²(X, μ)` via `canonicalDelonePou`. -/
noncomputable def canonicalDiscretizationIsometry {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {D : Set X} (hD : IsDeloneSet D) :
    lp (fun _ : D ↦ ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  discretizationIsometry hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD)

lemma canonicalDiscretizationIsometry_def {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {D : Set X} (hD : IsDeloneSet D) :
    canonicalDiscretizationIsometry hμ hD =
      discretizationIsometry hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) := rfl

/-- Canonical orthogonal projection `P_D : L²(X, μ) →L[ℂ] L²(X, μ)` via `canonicalDelonePou`. -/
noncomputable def canonicalDiscretizationProj {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {D : Set X} (hD : IsDeloneSet D) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  discretizationProj hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD)

lemma canonicalDiscretizationProj_def {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {D : Set X} (hD : IsDeloneSet D) :
    canonicalDiscretizationProj hμ hD =
      discretizationProj hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) := rfl

end CanonicalDiscretizationOperators

/-! ### Strong Limit `P_{D_n} → 1` and Uniform Lipschitz-Subspace Approximation -/

section StrongLimitAndUniformApprox

private lemma norm_toLp_le_of_forall_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : X → ℂ} {K : Set X} {ε : ℝ} (hK : MeasurableSet K) (hμK : μ K ≠ ⊤)
    (hh : MemLp h 2 μ) (hε : 0 ≤ ε) (hsupp : ∀ x, x ∉ K → h x = 0) (hbd : ∀ x, ‖h x‖ ≤ ε) :
    ‖hh.toLp h‖ ≤ (μ K).toReal ^ (1 / (2 : ℝ)) * ε := by
  have hind : MemLp (K.indicator (fun _ : X ↦ ε)) 2 μ :=
    memLp_indicator_const 2 hK.nullMeasurableSet ε (Or.inr hμK)
  have hle_eLp : eLpNorm h 2 μ ≤ eLpNorm (K.indicator (fun _ : X ↦ ε)) 2 μ :=
    eLpNorm_mono_real hh.aestronglyMeasurable fun x ↦ by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]; exact hbd x
      · rw [Set.indicator_of_notMem hx, hsupp x hx, norm_zero]
  rw [Lp.norm_toLp]
  calc (eLpNorm h 2 μ).toReal
    _ ≤ (eLpNorm (K.indicator (fun _ : X ↦ ε)) 2 μ).toReal := ENNReal.toReal_mono hind.ne hle_eLp
    _ ≤ (ENNReal.ofReal ε * μ K ^ (1 / (2 : ℝ))).toReal := by
        have hind_le := eLpNorm_indicator_const_le (s := K) (μ := μ) ε 2 hK.nullMeasurableSet
        rw [ENNReal.toReal_ofNat, ← ofReal_norm, Real.norm_of_nonneg hε] at hind_le
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hμK)) hind_le
    _ = (μ K).toReal ^ (1 / (2 : ℝ)) * ε := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ← ENNReal.toReal_rpow, mul_comm]

private lemma exists_compactSupport_approx_L2 {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    (f : Lp ℂ 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f₀ : X → ℂ, HasCompactSupport f₀ ∧ Continuous f₀ ∧ ∃ hf₀_mem : MemLp f₀ 2 μ,
      ‖f - hf₀_mem.toLp f₀‖ ≤ δ := by
  obtain ⟨f₀, hf₀_comp, hf₀_eLp, hf₀_cont, hf₀_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hδ).ne'
  refine ⟨f₀, hf₀_comp, hf₀_cont, hf₀_mem, ?_⟩
  have hdiff : f - hf₀_mem.toLp f₀ = ((Lp.memLp f).sub hf₀_mem).toLp ((f : X → ℂ) - f₀) :=
    Lp.ext <| by
      filter_upwards [Lp.coeFn_sub f (hf₀_mem.toLp f₀), hf₀_mem.coeFn_toLp,
        ((Lp.memLp f).sub hf₀_mem).coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, Pi.sub_apply]
  rw [hdiff, Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf₀_eLp).trans_eq (ENNReal.toReal_ofReal hδ.le)

/-- Parametric strong operator convergence of `discretizationProj`: along any sequence
of `(r n, R n)`-Delone partitions of unity over a proper Borel metric measure space of bounded
geometry with `R n → 0`, `discretizationProj hμ (hD n) (hφ n) f` tends to `f` in `L²(X, μ)` for
every `f : Lp ℂ 2 μ`. -/
theorem tendsto_discretizationProj_strong {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))
    (hR : Tendsto R atTop (𝓝 0)) (f : Lp ℂ 2 μ) :
    Tendsto (fun n ↦ discretizationProj hμ (hD n) (hφ n) f) atTop (𝓝 f) := by
  have : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨f₀, hf₀_comp, hf₀_cont, hf₀_mem, h_f_f₀⟩ :=
    exists_compactSupport_approx_L2 f (by positivity : 0 < ε / 4)
  let f₀_Lp : Lp ℂ 2 μ := hf₀_mem.toLp f₀
  let K : Set X := Metric.cthickening 1 (tsupport f₀)
  have hK_fin : μ K ≠ ⊤ := (hf₀_comp : IsCompact (tsupport f₀)).cthickening.measure_lt_top.ne
  set A : ℝ := (μ K).toReal ^ (1 / (2 : ℝ)) + 1
  have hA_pos : 0 < A := by positivity
  set η : ℝ := ε / (4 * A)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ :=
    Metric.uniformContinuous_iff.mp (hf₀_comp.uniformContinuous_of_continuous hf₀_cont) η hη_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (show Tendsto (fun n ↦ 2 * R n) atTop (𝓝 0) by simpa using hR.const_mul 2).eventually
      (gt_mem_nhds (lt_min hδ_pos one_pos))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h2R_δ : 2 * R n < δ := (hN₀ n hn).trans_le (min_le_left _ _)
  have h2R_one : 2 * R n < 1 := (hN₀ n hn).trans_le (min_le_right _ _)
  let c : D n → ℂ := fun u ↦ f₀ u.1
  have hc_fin : {u : D n | c u ≠ 0}.Finite :=
    ((IsRDiscrete.finite_inter_isCompact (hD n).1 (hD n).2.2.1 hf₀_comp).preimage
      Subtype.val_injective.injOn).subset fun u hu ↦ ⟨u.2, subset_tsupport f₀ hu⟩
  have hc_lp : Memℓp c 2 :=
    memℓp_gen (summable_of_ne_finset_zero (s := hc_fin.toFinset) fun u hu ↦ by
      have h0 : c u = 0 := by by_contra hne; exact hu (hc_fin.mem_toFinset.mpr hne)
      simp [h0])
  let ξn : lp (fun _ : D n ↦ ℂ) 2 := ⟨c, hc_lp⟩
  let gn_Lp : Lp ℂ 2 μ := synthesisCLM hμ (hD n) (hφ n) ξn
  let gn_fn : X → ℂ := pointwiseSynthesis (φ n) c
  have hgn_mem : MemLp gn_fn 2 μ := by
    obtain ⟨_, _, C_n, hC_n, hCn_bd⟩ := hμ (2 * R n) (by linarith [(hD n).2.1])
    exact (memLp_pointwiseSynthesis_and_eLpNorm_le hμ (hD n) (hφ n) hC_n.le
      (fun x ↦ (hCn_bd x).2) ξn).1
  have hdiff_Lp : f₀_Lp - gn_Lp = (hf₀_mem.sub hgn_mem).toLp (f₀ - gn_fn) := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub f₀_Lp gn_Lp, hf₀_mem.coeFn_toLp,
      coeFn_synthesisCLM hμ (hD n) (hφ n) ξn, (hf₀_mem.sub hgn_mem).coeFn_toLp] with x hs h1 h2 h3
    rw [hs, Pi.sub_apply, h1, h2, h3]; rfl
  have hsupp_diff : ∀ x, x ∉ K → (f₀ - gn_fn) x = 0 := fun x hxK ↦ by
    have hf₀x : f₀ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (Metric.self_subset_cthickening _ hm)
    have hgnx : gn_fn x = 0 := by
      dsimp only [gn_fn]; rw [pointwiseSynthesis_eq_sum_support (hφ n)]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne_φ : φ n u x ≠ 0 := ((hφ n).finite_support_eval x).mem_toFinset.mp hu
      have hdist_xu : dist x u.1 < 2 * R n := Metric.mem_ball.mp ((hφ n).support_subset u hne_φ)
      have hu_not : u.1 ∉ tsupport f₀ := fun hm ↦ hxK <|
        Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hm).trans <| by
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdist_xu.le.trans h2R_one.le))
      simp [c, image_eq_zero_of_notMem_tsupport hu_not]
    simp [hf₀x, hgnx]
  have hbd_diff : ∀ x, ‖(f₀ - gn_fn) x‖ ≤ η := fun x ↦ by
    let S : Finset (D n) := ((hφ n).finite_support_eval x).toFinset
    have hsum1 : ∑ u ∈ S, φ n u x = 1 := finset_sum_pou_eq_one (hφ n) x
    have hrew : (f₀ - gn_fn) x = ∑ u ∈ S, (f₀ x - f₀ u.1) * (φ n u x : ℂ) := by
      change f₀ x - pointwiseSynthesis (φ n) c x = _
      rw [pointwiseSynthesis_eq_sum_support (hφ n)]
      have hf₀_sum : f₀ x = ∑ u ∈ S, f₀ x * (φ n u x : ℂ) := by
        rw [← Finset.mul_sum]
        have hcast : (∑ u ∈ S, (φ n u x : ℂ)) = ((∑ u ∈ S, φ n u x : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, hsum1, Complex.ofReal_one, mul_one]
      conv_lhs => rw [hf₀_sum]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ (sub_mul (f₀ x) (f₀ u.1) (φ n u x : ℂ)).symm
    rw [hrew]
    calc ‖∑ u ∈ S, (f₀ x - f₀ u.1) * (φ n u x : ℂ)‖
      _ ≤ ∑ u ∈ S, ‖(f₀ x - f₀ u.1) * (φ n u x : ℂ)‖ := norm_sum_le S _
      _ ≤ ∑ u ∈ S, η * φ n u x := Finset.sum_le_sum fun u hu ↦ by
          have hne_φ : φ n u x ≠ 0 := ((hφ n).finite_support_eval x).mem_toFinset.mp hu
          have hdf : ‖f₀ x - f₀ u.1‖ ≤ η := by
            rw [← dist_eq_norm]
            exact (hδ_uc ((Metric.mem_ball.mp ((hφ n).support_subset u hne_φ)).trans h2R_δ)).le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hφ n).nonneg u x)]
          exact mul_le_mul_of_nonneg_right hdf ((hφ n).nonneg u x)
      _ = η := by rw [← Finset.mul_sum, hsum1, mul_one]
  have hnorm_f₀_gn : ‖f₀_Lp - gn_Lp‖ < ε / 4 := by
    rw [hdiff_Lp]
    refine (norm_toLp_le_of_forall_norm_le Metric.isClosed_cthickening.measurableSet hK_fin
      (hf₀_mem.sub hgn_mem) hη_pos.le hsupp_diff hbd_diff).trans_lt ?_
    exact (mul_lt_mul_of_pos_right (lt_add_one ((μ K).toReal ^ (1 / (2 : ℝ)))) hη_pos).trans_eq
      (by dsimp only [η, A]; field_simp [hA_pos.ne'])
  have hproj_f₀ : ‖f₀_Lp - discretizationProj hμ (hD n) (hφ n) f₀_Lp‖ < ε / 4 :=
    (norm_sub_discretizationProj_le hμ (hD n) (hφ n) f₀_Lp ⟨ξn, rfl⟩).trans_lt hnorm_f₀_gn
  let Pn := discretizationProj hμ (hD n) (hφ n)
  rw [dist_eq_norm, norm_sub_rev]
  have hPn_diff : ‖Pn (f₀_Lp - f)‖ ≤ ε / 4 :=
    (norm_discretizationProj_apply_le hμ (hD n) (hφ n) (f₀_Lp - f)).trans
      (norm_sub_rev f f₀_Lp ▸ h_f_f₀)
  have htri : ‖f - Pn f‖ ≤ ‖f - f₀_Lp‖ + ‖f₀_Lp - Pn f₀_Lp‖ + ‖Pn (f₀_Lp - f)‖ := by
    have hsplit : f - Pn f = (f - f₀_Lp) + (f₀_Lp - Pn f₀_Lp) + Pn (f₀_Lp - f) := by
      rw [map_sub]; abel
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  linarith

/-- Strong operator convergence of `canonicalDiscretizationProj`: along any sequence `D n` in
`controlledDeloneSpace X x₀ F` converging to `X`, `canonicalDiscretizationProj` converges
strongly to the identity on `L²(X, μ)`. -/
theorem tendsto_canonicalDiscretizationProj_strong {X : Type*} [MetricSpace X] [ProperSpace X]
    [PerfectSpace X] [MeasurableSpace X] [BorelSpace X] (x₀ : X) {F : ℝ → ℝ}
    (hF : IsControlFun F) {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {D : ℕ → ChabautyMetricCloseds X x₀}
    (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) (f : Lp ℂ 2 μ) :
    have : Nonempty X := ⟨x₀⟩
    Tendsto (fun n ↦ canonicalDiscretizationProj hμ (hD_mem n).1 f) atTop (𝓝 f) := by
  have : Nonempty X := ⟨x₀⟩
  exact tendsto_discretizationProj_strong hμ (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)
    (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim) f

private lemma memℓp_eval_pointwiseSynthesis {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ) {r₀ R₀ r' R' : ℝ}
    {D₀ D' : Set X} {φ₀ : D₀ → X → ℝ} (hD₀ : IsDeloneWith r₀ R₀ D₀)
    (hφ₀ : IsDelonePartitionOfUnity r₀ R₀ D₀ φ₀) (hD' : IsDeloneWith r' R' D')
    (η : lp (fun _ : D₀ ↦ ℂ) 2) : Memℓp (fun v : D' ↦ pointwiseSynthesis φ₀ η v.1) 2 := by
  classical
  obtain ⟨N_pack, hN_pack⟩ :=
    hμ.exists_inter_ball_ncard_le hD'.1 hD'.2.2.1 (2 * R₀) (by linarith [hD₀.2.1])
  have hxi : Summable (fun u : D₀ ↦ ‖η u‖ ^ 2) := by simpa using (lp.memℓp η).summable two_pos
  have htsum_η : (∑' u : D₀, ‖η u‖ ^ 2) = ‖η‖ ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) two_pos η; norm_num at hnorm; exact hnorm.symm
  refine memℓp_gen' (C := (N_pack : ℝ) * ‖η‖ ^ 2) fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hinner_le : ∀ u : D₀,
      (∑ v ∈ s, (Metric.ball u.1 (2 * R₀)).indicator (fun _ : X ↦ ‖η u‖ ^ 2) v.1) ≤
        (N_pack : ℝ) * ‖η u‖ ^ 2 := fun u ↦ by
    let s_hit := s.filter (fun v : D' ↦ v.1 ∈ Metric.ball u.1 (2 * R₀))
    have hite : (∑ v ∈ s, (Metric.ball u.1 (2 * R₀)).indicator (fun _ : X ↦ ‖η u‖ ^ 2) v.1) =
        ∑ v ∈ s, if v.1 ∈ Metric.ball u.1 (2 * R₀) then ‖η u‖ ^ 2 else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by by_cases h : v.1 ∈ Metric.ball u.1 (2 * R₀) <;> simp [h]
    have himg : (Subtype.val : D' → X) '' (s_hit : Set D') ⊆ D' ∩ Metric.ball u.1 (2 * R₀) := by
      rintro _ ⟨v, hv, rfl⟩; exact ⟨v.2, (Finset.mem_filter.mp hv).2⟩
    have hcard : s_hit.card ≤ N_pack := by
      rw [← Set.ncard_coe_finset s_hit, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard himg (hN_pack u.1).1).trans (hN_pack u.1).2
    rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
  calc ∑ v ∈ s, ‖pointwiseSynthesis φ₀ η v.1‖ ^ 2
    _ ≤ ∑' u : D₀, ∑ v ∈ s, (Metric.ball u.1 (2 * R₀)).indicator (fun _ : X ↦ ‖η u‖ ^ 2) v.1 :=
        (Finset.sum_le_sum fun v _ ↦ norm_sq_pointwiseSynthesis_le_indicator hφ₀ η v.1).trans_eq
          (Summable.tsum_finsetSum fun v _ ↦ hxi.of_nonneg_of_le
            (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) v.1)
            (fun u ↦ Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) v.1)).symm
    _ ≤ ∑' u : D₀, (N_pack : ℝ) * ‖η u‖ ^ 2 :=
        (summable_sum fun v _ ↦ hxi.of_nonneg_of_le
          (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) v.1)
          (fun u ↦ Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) v.1)).tsum_le_tsum
          hinner_le (hxi.mul_left (N_pack : ℝ))
    _ = (N_pack : ℝ) * ‖η‖ ^ 2 := by rw [tsum_mul_left, htsum_η]

/-- Uniform operator-norm approximation on a fixed Delone subspace: for any fixed `(r₀, R₀)`-Delone
partition of unity `(D₀, φ₀)` and any sequence `(D n, φ n)` with `R n → 0`,
`‖(1 - P_{D_n}) ∘ P_{D_0}‖ → 0` as `n → ∞`. -/
theorem tendsto_norm_sub_discretizationProj_comp {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r₀ R₀ : ℝ} {D₀ : Set X} {φ₀ : D₀ → X → ℝ}
    (hD₀ : IsDeloneWith r₀ R₀ D₀) (hφ₀ : IsDelonePartitionOfUnity r₀ R₀ D₀ φ₀)
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n)) (hR : Tendsto R atTop (𝓝 0)) :
    Tendsto (fun n ↦
      ‖(ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) - discretizationProj hμ (hD n) (hφ n)).comp
        (discretizationProj hμ hD₀ hφ₀)‖) atTop (𝓝 0) := by
  classical
  obtain ⟨L₀, hL₀_pos, hLip₀⟩ := hφ₀.2.2.2.2.2
  obtain ⟨M₀, hM₀⟩ := hμ.exists_inter_ball_ncard_le hD₀.1 hD₀.2.2.1 (2 * R₀ + 2)
    (by linarith [hD₀.2.1])
  obtain ⟨_, _, C₀, hC₀_pos, hC₀_bd⟩ := hμ (2 * R₀ + 2) (by linarith [hD₀.2.1])
  set K_const : ℝ := (M₀ : ℝ) * (L₀ : ℝ) * 2 * Real.sqrt C₀ * ‖gramOperatorInvSqrt hμ hD₀ hφ₀‖
  have hK_nonneg : 0 ≤ K_const := by positivity
  have hlim_KR : Tendsto (fun n ↦ K_const * R n) atTop (𝓝 0) := by simpa using hR.const_mul K_const
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    (hR.eventually (gt_mem_nhds one_pos)).and (hlim_KR.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hRn_lt_one, hKR_lt_ε⟩ := hN₀ n hn
  let Op_n := (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) - discretizationProj hμ (hD n) (hφ n)).comp
    (discretizationProj hμ hD₀ hφ₀)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg Op_n)]
  refine (Op_n.opNorm_le_bound (mul_nonneg hK_nonneg (hD n).2.1.le) fun f ↦ ?_).trans_lt hKR_lt_ε
  let U₀ := (discretizationIsometry hμ hD₀ hφ₀).toContinuousLinearMap
  let η : lp (fun _ : D₀ ↦ ℂ) 2 := gramOperatorInvSqrt hμ hD₀ hφ₀ (U₀.adjoint f)
  have hU₀_adj : ‖U₀.adjoint f‖ ≤ ‖f‖ := by
    have h1 : ‖U₀.adjoint‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact U₀.opNorm_le_bound zero_le_one fun ξ ↦ by
        rw [one_mul]; exact (LinearIsometry.norm_map (discretizationIsometry hμ hD₀ hφ₀) ξ).le
    exact (U₀.adjoint.le_opNorm f).trans
      ((mul_le_mul_of_nonneg_right h1 (norm_nonneg f)).trans_eq (one_mul ‖f‖))
  have hη_norm : ‖η‖ ≤ ‖gramOperatorInvSqrt hμ hD₀ hφ₀‖ * ‖f‖ :=
    ((gramOperatorInvSqrt hμ hD₀ hφ₀).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hU₀_adj (norm_nonneg _))
  let h₀_fn : X → ℂ := pointwiseSynthesis φ₀ η
  let c : D n → ℂ := fun v ↦ h₀_fn v.1
  let ξn : lp (fun _ : D n ↦ ℂ) 2 := ⟨c, memℓp_eval_pointwiseSynthesis hμ hD₀ hφ₀ (hD n) η⟩
  let gn_Lp : Lp ℂ 2 μ := synthesisCLM hμ (hD n) (hφ n) ξn
  have hOp_le : ‖Op_n f‖ ≤ ‖synthesisCLM hμ hD₀ hφ₀ η - gn_Lp‖ :=
    norm_sub_discretizationProj_le hμ (hD n) (hφ n) (synthesisCLM hμ hD₀ hφ₀ η) ⟨ξn, rfl⟩
  let diff_fn : X → ℂ := h₀_fn - pointwiseSynthesis (φ n) c
  have hh₀_mem : MemLp h₀_fn 2 μ := by
    obtain ⟨_, _, C_0, hC_0, hC0_bd⟩ := hμ (2 * R₀) (by linarith [hD₀.2.1])
    exact (memLp_pointwiseSynthesis_and_eLpNorm_le hμ hD₀ hφ₀ hC_0.le (fun x ↦ (hC0_bd x).2) η).1
  have hgn_mem : MemLp (pointwiseSynthesis (φ n) c) 2 μ := by
    obtain ⟨_, _, C_n, hC_n, hCn_bd⟩ := hμ (2 * R n) (by linarith [(hD n).2.1])
    exact (memLp_pointwiseSynthesis_and_eLpNorm_le hμ (hD n) (hφ n) hC_n.le
      (fun x ↦ (hCn_bd x).2) ξn).1
  have hdiff_mem : MemLp diff_fn 2 μ := hh₀_mem.sub hgn_mem
  have hdiff_toLp : synthesisCLM hμ hD₀ hφ₀ η - gn_Lp = hdiff_mem.toLp diff_fn := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (synthesisCLM hμ hD₀ hφ₀ η) gn_Lp,
      coeFn_synthesisCLM hμ hD₀ hφ₀ η, coeFn_synthesisCLM hμ (hD n) (hφ n) ξn,
      hdiff_mem.coeFn_toLp] with x hs h1 h2 h3
    rw [hs, Pi.sub_apply, h1, h2, h3]; rfl
  have hRn_pos : 0 < R n := (hD n).2.1
  set B_n : ℝ := (M₀ : ℝ) * (L₀ : ℝ) * 2 * R n
  have hxi_sum : Summable (fun u : D₀ ↦ ‖η u‖ ^ 2) := by simpa using (lp.memℓp η).summable two_pos
  have hpt_diff_sq : ∀ x : X, ‖diff_fn x‖ ^ 2 ≤ B_n ^ 2 *
      ∑' u : D₀, (Metric.ball u.1 (2 * R₀ + 2)).indicator (fun _ : X ↦ ‖η u‖ ^ 2) x := fun x ↦ by
    let S_n : Finset (D n) := ((hφ n).finite_support_eval x).toFinset
    have hsum_n_one : ∑ v ∈ S_n, φ n v x = 1 := finset_sum_pou_eq_one (hφ n) x
    have himg_Ux : (Subtype.val : D₀ → X) '' {u : D₀ | u.1 ∈ Metric.ball x (2 * R₀ + 2)} ⊆
        D₀ ∩ Metric.ball x (2 * R₀ + 2) := by rintro _ ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
    have hUx_fin := ((hM₀ x).1.subset himg_Ux).of_finite_image Subtype.val_injective.injOn
    let U_x : Finset D₀ := hUx_fin.toFinset
    have hUx_card : U_x.card ≤ M₀ := by
      rw [← Set.ncard_eq_toFinset_card _ hUx_fin,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard himg_Ux (hM₀ x).1).trans (hM₀ x).2
    have hh₀_at : ∀ y : X, dist y x < 2 → h₀_fn y = ∑ u ∈ U_x, η u * (φ₀ u y : ℂ) := fun y hyx ↦
      tsum_eq_sum fun u hu ↦ by
        have hu_not : u.1 ∉ Metric.ball x (2 * R₀ + 2) := fun hm ↦ hu (hUx_fin.mem_toFinset.mpr hm)
        have hy_not : y ∉ Metric.ball u.1 (2 * R₀) := fun hyu ↦ hu_not <| Metric.mem_ball.mpr <| by
          have htri := dist_triangle u.1 y x; rw [dist_comm u.1 y] at htri
          linarith [Metric.mem_ball.mp hyu]
        simp [hφ₀.apply_eq_zero_of_notMem_ball hy_not]
    have hdiff_eq : diff_fn x =
        ∑ u ∈ U_x, η u * ∑ v ∈ S_n, ((φ₀ u x - φ₀ u v.1 : ℝ) : ℂ) * (φ n v x : ℂ) := by
      change h₀_fn x - pointwiseSynthesis (φ n) c x = _
      rw [hh₀_at x (by simp), pointwiseSynthesis_eq_sum_support (hφ n)]
      have hc_sum : (∑ v ∈ S_n, c v * (φ n v x : ℂ)) =
          ∑ v ∈ S_n, (∑ u ∈ U_x, η u * (φ₀ u v.1 : ℂ)) * (φ n v x : ℂ) :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hvx : dist v.1 x < 2 := by
            rw [dist_comm]; linarith [Metric.mem_ball.mp ((hφ n).support_subset v
              (((hφ n).finite_support_eval x).mem_toFinset.mp hv))]
          change h₀_fn v.1 * (φ n v x : ℂ) = _; rw [hh₀_at v.1 hvx]
      rw [hc_sum]; simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      have hlhs : (∑ u ∈ U_x, η u * (φ₀ u x : ℂ)) =
          ∑ u ∈ U_x, ∑ v ∈ S_n, η u * ((φ₀ u x : ℂ) * (φ n v x : ℂ)) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hcast : (∑ v ∈ S_n, (φ n v x : ℂ)) = ((∑ v ∈ S_n, φ n v x : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hcast, hsum_n_one, Complex.ofReal_one, mul_one]
      rw [hlhs, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by push_cast; ring
    have hcoef_le : ∀ u ∈ U_x,
        ‖∑ v ∈ S_n, ((φ₀ u x - φ₀ u v.1 : ℝ) : ℂ) * (φ n v x : ℂ)‖ ≤ (L₀ : ℝ) * (2 * R n) :=
      fun u _ ↦ calc
        ‖∑ v ∈ S_n, ((φ₀ u x - φ₀ u v.1 : ℝ) : ℂ) * (φ n v x : ℂ)‖
          ≤ ∑ v ∈ S_n, ‖((φ₀ u x - φ₀ u v.1 : ℝ) : ℂ) * (φ n v x : ℂ)‖ := norm_sum_le S_n _
        _ ≤ ∑ v ∈ S_n, ((L₀ : ℝ) * (2 * R n)) * φ n v x := Finset.sum_le_sum fun v hv ↦ by
            have hxv : dist x v.1 ≤ 2 * R n := (Metric.mem_ball.mp ((hφ n).support_subset v
              (((hφ n).finite_support_eval x).mem_toFinset.mp hv))).le
            have hlip := (hLip₀ u).dist_le_mul x v.1; rw [Real.dist_eq] at hlip
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_real, Real.norm_of_nonneg ((hφ n).nonneg v x)]
            exact mul_le_mul_of_nonneg_right
              (hlip.trans (mul_le_mul_of_nonneg_left hxv (NNReal.coe_nonneg L₀)))
              ((hφ n).nonneg v x)
        _ = (L₀ : ℝ) * (2 * R n) := by rw [← Finset.mul_sum, hsum_n_one, mul_one]
    have hnorm_diff : ‖diff_fn x‖ ≤ ((L₀ : ℝ) * 2 * R n) * ∑ u ∈ U_x, ‖η u‖ := by
      rw [hdiff_eq]
      calc ‖∑ u ∈ U_x, η u * ∑ v ∈ S_n, ((φ₀ u x - φ₀ u v.1 : ℝ) : ℂ) * (φ n v x : ℂ)‖
        _ ≤ ∑ u ∈ U_x, ‖η u * ∑ v ∈ S_n, ((φ₀ u x - φ₀ u v.1 : ℝ) : ℂ) * (φ n v x : ℂ)‖ :=
            norm_sum_le U_x _
        _ ≤ ∑ u ∈ U_x, ‖η u‖ * ((L₀ : ℝ) * 2 * R n) := Finset.sum_le_sum fun u hu ↦ by
            rw [norm_mul, mul_assoc (L₀ : ℝ) 2 (R n)]
            exact mul_le_mul_of_nonneg_left (hcoef_le u hu) (norm_nonneg _)
        _ = ((L₀ : ℝ) * 2 * R n) * ∑ u ∈ U_x, ‖η u‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hcs_Ux : (∑ u ∈ U_x, ‖η u‖) ^ 2 ≤ (M₀ : ℝ) ^ 2 * ∑ u ∈ U_x, ‖η u‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq U_x (fun u ↦ ‖η u‖) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h1
      have hM₀_sq : (U_x.card : ℝ) ≤ (M₀ : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos M₀ with rfl | hpos
        · simp [Nat.le_zero.mp hUx_card]
        · have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hpos
          have hcard : (U_x.card : ℝ) ≤ (M₀ : ℝ) := Nat.cast_le.mpr hUx_card
          nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_left hM₀_sq
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (mul_comm _ _))
    have hsum_Ux_le_tsum : (∑ u ∈ U_x, ‖η u‖ ^ 2) ≤
        ∑' u : D₀, (Metric.ball u.1 (2 * R₀ + 2)).indicator (fun _ : X ↦ ‖η u‖ ^ 2) x := by
      have hs_ind : Summable (fun u : D₀ ↦
          (Metric.ball u.1 (2 * R₀ + 2)).indicator (fun _ : X ↦ ‖η u‖ ^ 2) x) :=
        hxi_sum.of_nonneg_of_le (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
          (fun u ↦ Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) x)
      have heq_on : (∑ u ∈ U_x, ‖η u‖ ^ 2) =
          ∑ u ∈ U_x, (Metric.ball u.1 (2 * R₀ + 2)).indicator (fun _ : X ↦ ‖η u‖ ^ 2) x :=
        Finset.sum_congr rfl fun u hu ↦ by
          have hux : x ∈ Metric.ball u.1 (2 * R₀ + 2) := by
            rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.mp (hUx_fin.mem_toFinset.mp hu)
          exact (Set.indicator_of_mem hux (fun _ : X ↦ ‖η u‖ ^ 2)).symm
      rw [heq_on]; exact hs_ind.sum_le_tsum U_x fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
    calc ‖diff_fn x‖ ^ 2
      _ ≤ ((L₀ : ℝ) * 2 * R n) ^ 2 * ((M₀ : ℝ) ^ 2 * ∑ u ∈ U_x, ‖η u‖ ^ 2) :=
          ((pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2).trans_eq (mul_pow _ _ 2)).trans
            (mul_le_mul_of_nonneg_left hcs_Ux (sq_nonneg _))
      _ = B_n ^ 2 * ∑ u ∈ U_x, ‖η u‖ ^ 2 := by dsimp only [B_n]; ring
      _ ≤ B_n ^ 2 * ∑' u : D₀,
            (Metric.ball u.1 (2 * R₀ + 2)).indicator (fun _ : X ↦ ‖η u‖ ^ 2) x :=
          mul_le_mul_of_nonneg_left hsum_Ux_le_tsum (sq_nonneg _)
  have heLp_diff := (eLpNorm_two_le_of_norm_sq_le_tsum_indicator hdiff_mem.aestronglyMeasurable
    (by positivity) hC₀_pos.le (fun x ↦ (hC₀_bd x).2) η hpt_diff_sq).2
  calc ‖Op_n f‖
    _ ≤ ‖hdiff_mem.toLp diff_fn‖ := hdiff_toLp ▸ hOp_le
    _ ≤ B_n * Real.sqrt C₀ * ‖η‖ := by
        rw [Lp.norm_toLp]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_diff).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
    _ ≤ B_n * Real.sqrt C₀ * (‖gramOperatorInvSqrt hμ hD₀ hφ₀‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left hη_norm (by positivity)
    _ = (K_const * R n) * ‖f‖ := by dsimp only [K_const, B_n]; ring

end StrongLimitAndUniformApprox

end Papers.arxiv_2312_09363
