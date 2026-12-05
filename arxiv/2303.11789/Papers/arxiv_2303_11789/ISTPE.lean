module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11789.Convergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Infinite-Dimensional Spatio-Temporal Persistence of Excitation (`arXiv:2303.11789v12`, Sec. 3.2)

This module formalizes the Section 3.2 discussion of the infinite-dimensional spatio-temporal
persistence of excitation (ISTPE) condition (`ZLCL-arXiv-2026-3-30.tex` L1065–1105) and provides a
joint infinite-dimensional `ℓ²(ℕ)` non-vacuity witness for `theorem_vnknoklfl` and
`corollary_xiaosirendetuilun`:

- `Papers.arxiv_2303_11789.istpe_quant_estimate`: quantitative operator-orbit bound
  (`L1068–1076`).
- `Papers.arxiv_2303_11789.istpe_implies_pointwise_pos_and_summable`: forward implication of
  `L1077–1088`.
- `Papers.arxiv_2303_11789.istpe_iff_uniform_pos_and_summable`: exact corrected equivalence under
  a uniform block-Gram lower bound `δ(x) > 0`.
- `Papers.arxiv_2303_11789.erratum_istpe_converse_counterexample`: genuine-carrier counterexample
  refuting the un-strengthened converse at `L1077–1088`.
- `Papers.arxiv_2303_11789.convergence_nonvacuity_lp2`: joint witness on `ℓ²(ℕ)` with
  `compactDiagOp`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open ContinuousLinearMap (adjoint_inner_left id_apply isSelfAdjoint_iff_isSymmetric
  reApplyInnerSelf_apply)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2303_11789

/-! ### 1. Quantitative ISTPE estimate and sharp equivalence (`L1068–1088`) -/

/-- Quantitative ISTPE estimate (`ZLCL-arXiv-2026-3-30.tex` L1068–1076). -/
theorem istpe_quant_estimate {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j) (Hbar : V → X →L[ℝ] X) (h : ℕ) (x : X) (k : ℕ)
    (h_mem : ∀ i ∈ Finset.Ico (k * h) ((k + 1) * h), ∀ j : V,
      MemLp (fun ω ↦ (H i j ω).adjoint (H i j ω x)) 2 P) :
    |∑ j : V, ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h), ∫ ω, ‖H i j ω x‖ ^ 2 ∂P -
        ⟪(∑ j : V, Hbar j) x, x⟫_ℝ| ≤
      ∑ j : V, (∫ ω, ‖Hbar j x - ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h),
        P[fun ω' ↦ (H i j ω').adjoint (H i j ω' x) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ^
          (1 / 2 : ℝ) * ‖x‖ := by
  let I := Finset.Ico (k * h) ((k + 1) * h)
  have hj_eq (j : V) :
      ∑ i ∈ I, ∫ ω, ‖H i j ω x‖ ^ 2 ∂P - ⟪Hbar j x, x⟫_ℝ =
        ⟪∫ ω, (∑ i ∈ I, P[fun ω' ↦ (H i j ω').adjoint (H i j ω' x) | prevSigma ℱ (k * h)] ω -
          Hbar j x) ∂P, x⟫_ℝ := by
    have hnorm (i : ℕ) (hi : i ∈ I) :
        ∫ ω, ‖H i j ω x‖ ^ 2 ∂P = ⟪∫ ω, (H i j ω).adjoint (H i j ω x) ∂P, x⟫_ℝ := by
      rw [real_inner_comm, ← integral_inner ((h_mem i hi j).integrable one_le_two) x]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [real_inner_comm, adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hce_int (i : ℕ) :
        ∫ ω, P[fun ω' ↦ (H i j ω').adjoint (H i j ω' x) | prevSigma ℱ (k * h)] ω ∂P =
          ∫ ω, (H i j ω).adjoint (H i j ω x) ∂P :=
      integral_condExp (prevSigma_le_ambient ℱ (k * h))
    have hsum_int :
        ∑ i ∈ I, ∫ ω, (H i j ω).adjoint (H i j ω x) ∂P =
          ∫ ω, ∑ i ∈ I, P[fun ω' ↦ (H i j ω').adjoint (H i j ω' x) |
            prevSigma ℱ (k * h)] ω ∂P := by
      simp_rw [← hce_int]
      exact (integral_finsetSum I fun i _ ↦ integrable_condExp).symm
    have hsum_n : ∑ i ∈ I, ∫ ω, ‖H i j ω x‖ ^ 2 ∂P =
        ⟪∑ i ∈ I, ∫ ω, (H i j ω).adjoint (H i j ω x) ∂P, x⟫_ℝ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun i hi ↦ hnorm i hi
    rw [hsum_n, hsum_int, ← inner_sub_left]
    congr 1
    rw [integral_sub (integrable_finsetSum I fun i _ ↦ integrable_condExp) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hj_le (j : V) :
      |∑ i ∈ I, ∫ ω, ‖H i j ω x‖ ^ 2 ∂P - ⟪Hbar j x, x⟫_ℝ| ≤
        (∫ ω, ‖Hbar j x - ∑ i ∈ I, P[fun ω' ↦ (H i j ω').adjoint (H i j ω' x) |
          prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) * ‖x‖ := by
    rw [hj_eq j]
    let g : Ω → X := fun ω ↦ ∑ i ∈ I, P[fun ω' ↦ (H i j ω').adjoint (H i j ω' x) |
      prevSigma ℱ (k * h)] ω - Hbar j x
    have hg_mem : MemLp g 2 P :=
      (memLp_finsetSum I fun i hi ↦ (h_mem i hi j).condExp one_le_two).sub
        (memLp_const (Hbar j x))
    have hg_nint : Integrable (fun ω ↦ ‖g ω‖) P := (hg_mem.integrable one_le_two).norm
    have hg_sq_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
    let m : ℝ := ∫ ω, ‖g ω‖ ∂P
    have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
    have hvar : m ^ 2 ≤ ∫ ω, ‖g ω‖ ^ 2 ∂P := by
      have h0 : 0 ≤ ∫ ω, (‖g ω‖ ^ 2 - 2 * m * ‖g ω‖ + m ^ 2) ∂P :=
        integral_nonneg fun ω ↦ by
          change (0 : ℝ) ≤ _
          nlinarith [sq_nonneg (‖g ω‖ - m)]
      have hsub : Integrable (fun ω ↦ ‖g ω‖ ^ 2 - 2 * m * ‖g ω‖) P :=
        hg_sq_int.sub (hg_nint.const_mul (2 * m))
      rw [integral_add hsub (integrable_const (m ^ 2)),
        integral_sub hg_sq_int (hg_nint.const_mul (2 * m)), integral_const_mul,
        integral_const, probReal_univ, one_smul] at h0
      linarith
    have hm_le : m ≤ (∫ ω, ‖g ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hvar
      rwa [Real.sqrt_sq hm_nn, Real.sqrt_eq_rpow] at h1
    have h_norm_g : (fun ω ↦ ‖Hbar j x - ∑ i ∈ I, P[fun ω' ↦ (H i j ω').adjoint (H i j ω' x) |
        prevSigma ℱ (k * h)] ω‖ ^ 2) = fun ω ↦ ‖g ω‖ ^ 2 := by
      ext ω; rw [norm_sub_rev]
    rw [h_norm_g]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm g).trans hm_le) (norm_nonneg x))
  rw [sum_apply, sum_inner, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hj_le j)

/-- Forward direction of `L1209–1220`: ISTPE implies pointwise eventual positivity `(C1)` and
joint summable convergence `(C2)`. -/
theorem istpe_implies_pointwise_pos_and_summable {Ω V X : Type*} [Fintype V]
    {mΩ : MeasurableSpace Ω} {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    [∀ i, CompleteSpace (Y i)] {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j) {Hbar : V → X →L[ℝ] X}
    (hHbar_sum : IsStrictlyPositive (∑ j : V, Hbar j))
    (h : ℕ)
    (hH_mem : ∀ (i : ℕ) (j : V) (x : X), MemLp (fun ω ↦ (H i j ω).adjoint (H i j ω x)) 2 P)
    (h_exc : ∀ x : ℕ → Ω → X, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x → IsLpBounded P 2 x →
      ∀ j : V, Summable fun k : ℕ ↦ ∫ ω, ‖Hbar j (x k ω) - ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
        P[fun ω' ↦ (H s j ω').adjoint (H s j ω' (x k ω')) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) :
    (∀ x : X, x ≠ 0 → ∃ K : ℕ, ∀ k ≥ K,
      0 < ∑ j : V, ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h), ∫ ω, ‖H i j ω x‖ ^ 2 ∂P) ∧
      ∀ x : ℕ → Ω → X, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x → IsLpBounded P 2 x →
        Summable fun k : ℕ ↦ ∑ j : V, ∫ ω, ‖Hbar j (x k ω) -
          ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
            P[fun ω' ↦ (H s j ω').adjoint (H s j ω' (x k ω')) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P := by
  refine ⟨fun x hx ↦ ?_, fun x hx_ad hx_bdd ↦ summable_sum fun j _ ↦ h_exc x hx_ad hx_bdd j⟩
  have hx_ad : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) (fun _ _ ↦ x) :=
    isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr ⟨fun k ↦ prevSigma_le_ambient ℱ (k * h),
        fun _ _ hmn ↦ prevSigma_mono ℱ (Nat.mul_le_mul_right h hmn)⟩,
      fun k ↦ inL0Sub_iff.mpr ⟨prevSigma_le_ambient ℱ (k * h), aestronglyMeasurable_const⟩⟩
  have hx_bdd : IsLpBounded P 2 (fun _ _ ↦ x) := isLpBounded_iff.mpr ⟨zero_lt_two,
    fun _ ↦ integrable_const _, ‖x‖ ^ (2 : ℝ), fun _ ↦ by simp⟩
  have hterm (j : V) : Tendsto (fun k : ℕ ↦ (∫ ω, ‖Hbar j x -
      ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
        P[fun ω' ↦ (H s j ω').adjoint (H s j ω' x) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ^
          (1 / 2 : ℝ) * ‖x‖) atTop (𝓝 0) := by
    have ht0 := (h_exc (fun _ _ ↦ x) hx_ad hx_bdd j).tendsto_atTop_zero
    have hsqrt : Tendsto (fun k : ℕ ↦ (∫ ω, ‖Hbar j x -
        ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
          P[fun ω' ↦ (H s j ω').adjoint (H s j ω' x) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ^
            (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0 |>.comp ht0
    simpa [zero_mul] using hsqrt.mul_const ‖x‖
  have hsum_t : Tendsto (fun k : ℕ ↦ ∑ j : V, (∫ ω, ‖Hbar j x -
      ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
        P[fun ω' ↦ (H s j ω').adjoint (H s j ω' x) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ^
          (1 / 2 : ℝ) * ‖x‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  set δ := ⟪(∑ j : V, Hbar j) x, x⟫_ℝ
  have hδ : 0 < δ := (isStrictlyPositive_iff.mp hHbar_sum).2 x hx
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hsum_t.eventually (Iio_mem_nhds hδ))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hq := istpe_quant_estimate ℱ H Hbar h x k (fun i _ j ↦ hH_mem i j x)
  linarith [(abs_sub_lt_iff.mp (hq.trans_lt (hK k hk))).2]

/-- Repaired ISTPE equivalence (`ZLCL-arXiv-2026-3-30.tex` L1077–1088): ISTPE is equivalent to
joint summable convergence together with a uniform positive block-Gram lower bound `δ(x) > 0` for
every nonzero `x ∈ X`. -/
theorem istpe_iff_uniform_pos_and_summable {Ω V X : Type*} [Fintype V]
    {mΩ : MeasurableSpace Ω} {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    [∀ i, CompleteSpace (Y i)] {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j) (h : ℕ)
    (hH_mem : ∀ (i : ℕ) (j : V) (x : X), MemLp (fun ω ↦ (H i j ω).adjoint (H i j ω x)) 2 P) :
    (∃ Hbar : V → X →L[ℝ] X, (∀ j, (Hbar j).IsPositive) ∧ IsStrictlyPositive (∑ j : V, Hbar j) ∧
      ∀ x : ℕ → Ω → X, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x → IsLpBounded P 2 x →
        ∀ j : V, Summable fun k : ℕ ↦ ∫ ω, ‖Hbar j (x k ω) -
          ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
            P[fun ω' ↦ (H s j ω').adjoint (H s j ω' (x k ω')) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ↔
      (∃ Hbar : V → X →L[ℝ] X,
        (∀ x : X, x ≠ 0 → ∃ δ > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K,
          δ ≤ ∑ j : V, ∑ i ∈ Finset.Ico (k * h) ((k + 1) * h), ∫ ω, ‖H i j ω x‖ ^ 2 ∂P) ∧
        ∀ x : ℕ → Ω → X, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x → IsLpBounded P 2 x →
          Summable fun k : ℕ ↦ ∑ j : V, ∫ ω, ‖Hbar j (x k ω) -
            ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
              P[fun ω' ↦ (H s j ω').adjoint (H s j ω' (x k ω')) |
                prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) := by
  have const_ad (u : X) : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) (fun _ _ ↦ u) :=
    isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr ⟨fun k ↦ prevSigma_le_ambient ℱ (k * h),
        fun _ _ hmn ↦ prevSigma_mono ℱ (Nat.mul_le_mul_right h hmn)⟩,
      fun k ↦ inL0Sub_iff.mpr ⟨prevSigma_le_ambient ℱ (k * h), aestronglyMeasurable_const⟩⟩
  have const_bdd (u : X) : IsLpBounded P 2 (fun _ _ ↦ u) :=
    isLpBounded_iff.mpr ⟨zero_lt_two, fun _ ↦ integrable_const _, ‖u‖ ^ (2 : ℝ), fun _ ↦ by simp⟩
  constructor
  · rintro ⟨Hbar, _, hHbar_sum, h_exc⟩
    refine ⟨Hbar, fun x hx ↦ ?_, fun x hx_ad hx_bdd ↦ summable_sum fun j _ ↦ h_exc x hx_ad hx_bdd j⟩
    have hterm (j : V) : Tendsto (fun k : ℕ ↦ (∫ ω, ‖Hbar j x -
        ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
          P[fun ω' ↦ (H s j ω').adjoint (H s j ω' x) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ^
            (1 / 2 : ℝ) * ‖x‖) atTop (𝓝 0) := by
      have ht0 := (h_exc (fun _ _ ↦ x) (const_ad x) (const_bdd x) j).tendsto_atTop_zero
      have hsq : Tendsto (fun k ↦ (∫ ω, ‖Hbar j x -
          ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
            P[fun ω' ↦ (H s j ω').adjoint (H s j ω' x) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ^
              (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0 |>.comp ht0
      simpa [zero_mul] using hsq.mul_const ‖x‖
    have hsum_t : Tendsto (fun k : ℕ ↦ ∑ j : V, (∫ ω, ‖Hbar j x -
        ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
          P[fun ω' ↦ (H s j ω').adjoint (H s j ω' x) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ^
            (1 / 2 : ℝ) * ‖x‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
    set d := ⟪(∑ j : V, Hbar j) x, x⟫_ℝ
    have hd : 0 < d := (isStrictlyPositive_iff.mp hHbar_sum).2 x hx
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hsum_t.eventually (Iio_mem_nhds (half_pos hd)))
    refine ⟨d / 2, half_pos hd, K, fun k hk ↦ ?_⟩
    have hq := istpe_quant_estimate ℱ H Hbar h x k (fun i _ j ↦ hH_mem i j x)
    linarith [(abs_sub_lt_iff.mp (hq.trans_lt (hK k hk))).2]
  · rintro ⟨Hbar, hunif, h_exc⟩
    have hlim_in (j : V) (u w : X) :
        Tendsto (fun k : ℕ ↦ ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
          ∫ ω, ⟪H s j ω u, H s j ω w⟫_ℝ ∂P) atTop (𝓝 ⟪Hbar j u, w⟫_ℝ) := by
      have ht_sum := (h_exc (fun _ _ ↦ u) (const_ad u) (const_bdd u)).tendsto_atTop_zero
      have hj_t : Tendsto (fun k : ℕ ↦ ∫ ω, ‖Hbar j u - ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
          P[fun ω' ↦ (H s j ω').adjoint (H s j ω' u) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P)
            atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ Finset.single_le_sum
          (f := fun j' : V ↦ ∫ ω, ‖Hbar j' u - ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
            P[fun ω' ↦ (H s j' ω').adjoint (H s j' ω' u) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P)
          (fun j' _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ j)) ht_sum
      have hj_sq : Tendsto (fun k : ℕ ↦ (∫ ω, ‖Hbar j u - ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
          P[fun ω' ↦ (H s j ω').adjoint (H s j ω' u) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P) ^
            (1 / 2 : ℝ) * ‖w‖) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0 |>.comp
            hj_t).mul_const ‖w‖
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hj_sq)
      let I := Finset.Ico (k * h) ((k + 1) * h)
      let g : Ω → X := fun ω ↦ ∑ s ∈ I, P[fun ω' ↦ (H s j ω').adjoint (H s j ω' u) |
        prevSigma ℱ (k * h)] ω - Hbar j u
      have hg_mem : MemLp g 2 P :=
        (memLp_finsetSum I fun s _ ↦ (hH_mem s j u).condExp one_le_two).sub
          (memLp_const (Hbar j u))
      have hg_nint : Integrable (fun ω ↦ ‖g ω‖) P := (hg_mem.integrable one_le_two).norm
      have hg_sq_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
      let m : ℝ := ∫ ω, ‖g ω‖ ∂P
      have hm_le : m ≤ (∫ ω, ‖g ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
        have h0 : 0 ≤ ∫ ω, (‖g ω‖ ^ 2 - 2 * m * ‖g ω‖ + m ^ 2) ∂P :=
          integral_nonneg fun ω ↦ by
            change (0 : ℝ) ≤ _
            nlinarith [sq_nonneg (‖g ω‖ - m)]
        have hsub : Integrable (fun ω ↦ ‖g ω‖ ^ 2 - 2 * m * ‖g ω‖) P :=
          hg_sq_int.sub (hg_nint.const_mul (2 * m))
        rw [integral_add hsub (integrable_const (m ^ 2)),
          integral_sub hg_sq_int (hg_nint.const_mul (2 * m)), integral_const_mul,
          integral_const, probReal_univ, one_smul] at h0
        have hs := Real.sqrt_le_sqrt (by linarith : m ^ 2 ≤ ∫ ω, ‖g ω‖ ^ 2 ∂P)
        rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _), Real.sqrt_eq_rpow] at hs
      have hdiff_eq : ∑ s ∈ I, ∫ ω, ⟪H s j ω u, H s j ω w⟫_ℝ ∂P - ⟪Hbar j u, w⟫_ℝ =
          ⟪∫ ω, g ω ∂P, w⟫_ℝ := by
        have hin (s : ℕ) : ∫ ω, ⟪H s j ω u, H s j ω w⟫_ℝ ∂P =
            ⟪∫ ω, P[fun ω' ↦ (H s j ω').adjoint (H s j ω' u) | prevSigma ℱ (k * h)] ω ∂P, w⟫_ℝ := by
          rw [integral_condExp (prevSigma_le_ambient ℱ (k * h))]
          symm
          rw [real_inner_comm, ← integral_inner ((hH_mem s j u).integrable one_le_two) w]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by
            dsimp only; rw [real_inner_comm, adjoint_inner_left])
        simp_rw [hin]
        rw [← sum_inner, ← integral_finsetSum I fun _ _ ↦ integrable_condExp, ← inner_sub_left]
        congr 1; dsimp only [g]
        rw [integral_sub (integrable_finsetSum I fun _ _ ↦ integrable_condExp) (integrable_const _),
          integral_const, probReal_univ, one_smul]
      rw [Real.norm_eq_abs, hdiff_eq]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_integral_le_integral_norm g).trans (hm_le.trans_eq ?_)) (norm_nonneg w))
      congr 1; exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [g, I, norm_sub_rev])
    have hHbar_pos (j : V) : (Hbar j).IsPositive := by
      have hsym (u w : X) : ⟪Hbar j u, w⟫_ℝ = ⟪u, Hbar j w⟫_ℝ := by
        have h1 := hlim_in j u w
        have h2 := hlim_in j w u
        have heq : (fun k : ℕ ↦ ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
            ∫ ω, ⟪H s j ω u, H s j ω w⟫_ℝ ∂P) = fun k : ℕ ↦
            ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h), ∫ ω, ⟪H s j ω w, H s j ω u⟫_ℝ ∂P := by
          ext k; refine Finset.sum_congr rfl fun s _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦
            real_inner_comm _ _)
        rw [heq] at h1
        rw [tendsto_nhds_unique h1 h2, real_inner_comm]
      refine ⟨isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_iff_isSymmetric.mpr hsym), fun u ↦ ?_⟩
      rw [reApplyInnerSelf_apply]
      have hnon : ∀ k : ℕ, 0 ≤ ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
          ∫ ω, ⟪H s j ω u, H s j ω u⟫_ℝ ∂P := fun k ↦ Finset.sum_nonneg fun s _ ↦
        integral_nonneg fun ω ↦ real_inner_self_nonneg
      exact ge_of_tendsto (hlim_in j u u) (Eventually.of_forall hnon)
    refine ⟨Hbar, hHbar_pos, isStrictlyPositive_iff.mpr ⟨isSelfAdjoint_sum Finset.univ fun j _ ↦
      isSelfAdjoint_iff_isSymmetric.mpr (hHbar_pos j).1, fun u hu ↦ ?_⟩,
      fun x hx_ad hx_bdd j ↦ Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (fun k ↦ Finset.single_le_sum
          (f := fun j' : V ↦ ∫ ω, ‖Hbar j' (x k ω) - ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
            P[fun ω' ↦ (H s j' ω').adjoint (H s j' ω' (x k ω')) | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P)
          (fun j' _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ j))
        (h_exc x hx_ad hx_bdd)⟩
    obtain ⟨δ, hδ, K, hK⟩ := hunif u hu
    have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ j : V, ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
        ∫ ω, ‖H s j ω u‖ ^ 2 ∂P) atTop (𝓝 ⟪(∑ j : V, Hbar j) u, u⟫_ℝ) := by
      rw [sum_apply, sum_inner]
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      simpa only [real_inner_self_eq_norm_sq] using hlim_in j u u
    exact lt_of_lt_of_le hδ (ge_of_tendsto hsum_lim (eventually_atTop.mpr ⟨K, hK⟩))

/-! ### 2. Counterexample to literal converse (`L1209–1220`) and `ℓ²(ℕ)` witness -/

section Examples

private noncomputable abbrev convUnitIcc : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
private abbrev convOmega : Type := NullMeasurableSpace ℝ convUnitIcc
private noncomputable abbrev convProb : Measure convOmega := convUnitIcc.completion
private lemma isProb_convUnitIcc : IsProbabilityMeasure convUnitIcc :=
  ⟨by rw [convUnitIcc, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
private local instance instIsProbConv : IsProbabilityMeasure convProb := ⟨isProb_convUnitIcc.1⟩
private local instance instInhabitedConv : Inhabited convOmega := ⟨(0 : ℝ)⟩
private lemma genSigma_const_conv {Ω U : Type*} (τ : TopologicalSpace U) (u₀ : U) :
    genSigma τ (fun _ : Ω ↦ u₀) = ⊥ := by
  rw [eq_bot_iff]; intro A hA; rw [genSigma_def] at hA; obtain ⟨B, _, rfl⟩ := hA
  rw [MeasurableSpace.measurableSet_bot_iff]
  by_cases h : u₀ ∈ B <;> [exact Or.inr (by ext; simp [h]); exact Or.inl (by ext; simp [h])]
private lemma isClosed_singleton_sot {Y Z : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T₀ : Y →L[ℝ] Z) :
    @IsClosed (Y →L[ℝ] Z) (strongOpTopology Y Z) {T₀} := by
  rw [show ({T₀} : Set (Y →L[ℝ] Z)) = ⋂ y : Y, (fun S : Y →L[ℝ] Z ↦ S y) ⁻¹' {T₀ y} by
    ext S; simp [ContinuousLinearMap.ext_iff]]
  exact @isClosed_iInter _ _ (strongOpTopology Y Z) _ fun y ↦ @IsClosed.preimage (Y →L[ℝ] Z) Z
    (strongOpTopology Y Z) inferInstance _ (continuous_eval_strongOp y) _ isClosed_singleton
private lemma isRandomElem_const {Ω U : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : TopologicalSpace U} (u₀ : U)
    (hu₀ : @IsClosed U τ {u₀}) : IsRandomElement P τ (fun _ : Ω ↦ u₀) :=
  isRandomElement_iff.mpr ⟨@measurable_const U Ω (@borel U τ) inferInstance u₀,
    isAlmostSeparablyValued_iff.mpr ⟨{u₀}, ⟨{u₀}, countable_singleton u₀, @subset_closure U τ _⟩,
      hu₀, univ, MeasurableSet.univ, measure_univ, fun _ _ ↦ rfl⟩⟩
private lemma isIID_const {Ω U : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : TopologicalSpace U} (u₀ : U)
    (hu₀ : @IsClosed U τ {u₀}) :
    IsIIDRandomElemSeq P τ (fun (_ : ℕ) (_ : Ω) ↦ u₀) := by
  rw [isIIDRandomElemSeq_iff, areMutuallyIndep_iff]
  refine ⟨⟨fun _ ↦ isRandomElem_const u₀ hu₀, fun s B _ ↦ ?_⟩, fun _ ↦ rfl⟩
  by_cases hall : ∀ j ∈ s, u₀ ∈ B j
  · rw [show (⋂ j ∈ s, (fun _ : Ω ↦ u₀) ⁻¹' B j) = univ by
        ext; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iInter₂.mpr hall⟩,
      measure_univ, Finset.prod_eq_one fun j hj ↦ by simp [hall j hj]]
  · push Not at hall; obtain ⟨j₀, hj₀, hnot⟩ := hall
    rw [show (⋂ j ∈ s, (fun _ : Ω ↦ u₀) ⁻¹' B j) = ∅ by
        ext; simp only [mem_iInter, Set.mem_preimage, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨j₀, hj₀, hnot⟩, measure_empty, Finset.prod_eq_zero hj₀ (by simp [hnot])]
private lemma isMartingaleDiffSeq_zero_conv {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℱ : Filtration ℕ mΩ) :
    IsMartingaleDiffSeq P ℱ (fun _ _ ↦ (0 : E)) :=
  isMartingaleDiffSeq_iff.mpr ⟨isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr
    ⟨ℱ.le, fun _ _ h ↦ ℱ.mono h⟩, fun k ↦ inL0Sub_iff.mpr ⟨ℱ.le k, aestronglyMeasurable_zero⟩⟩,
    fun _ ↦ integrable_zero _ _ _, fun _ ↦ EventuallyEq.of_eq condExp_zero⟩

/-- **Formalization Note 2 (`ZLCL-arXiv-2026-3-30.tex` L1077–1088)**: the un-strengthened converse
claimed for ISTPE fails even on `X = ℝ`, `V = Fin 1`, `h = 1`, under all standing assumptions, with
`H(k) = (k + 1)^(-1/2) id`. -/
theorem erratum_istpe_converse_counterexample :
    let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Ω : Type := NullMeasurableSpace ℝ μ₁; let P : Measure Ω := μ₁.completion
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![0]
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    ∃ (hA : IsWeightedAdjMatrix A) (H : ℕ → ∀ _ : Fin 1, Ω → ℝ →L[ℝ] ℝ)
      (v : ℕ → Ω → PiLp 2 (fun _ : Fin 1 ↦ ℝ))
      (hH : ∀ i, @Measurable Ω (NodeSpace (Fin 1) ℝ →L[ℝ] PiLp 2 (fun _ : Fin 1 ↦ ℝ))
        inferInstance (strongOpBorel (NodeSpace (Fin 1) ℝ) (PiLp 2 (fun _ : Fin 1 ↦ ℝ)))
        (fun ω ↦ diagOp fun j ↦ H i j ω))
      (hv : ∀ i, @Measurable Ω (PiLp 2 (fun _ : Fin 1 ↦ ℝ)) inferInstance
        (@borel (PiLp 2 (fun _ : Fin 1 ↦ ℝ)) inferInstance) (v i)),
      let ℱ := algFiltration H v hH hv
      IsProbabilityMeasure P ∧ P.IsComplete ∧ (supportGraph A hA).Connected ∧
        Condition1 a b ∧ Condition2 a b ∧ Condition3 a b ∧ Assumption1 P H v ∧
        Assumption2 P ℱ v ∧
        (∀ i j x, MemLp (fun ω ↦ (H i j ω).adjoint (H i j ω x)) 2 P) ∧
        (∀ x : ℝ, x ≠ 0 → ∃ K : ℕ, ∀ k ≥ K,
          0 < ∑ j : Fin 1, ∑ i ∈ Finset.Ico (k * 1) ((k + 1) * 1), ∫ ω, ‖H i j ω x‖ ^ 2 ∂P) ∧
        (∃ Hbar : Fin 1 → ℝ →L[ℝ] ℝ, ∀ x : ℕ → Ω → ℝ,
          IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * 1)) x → IsLpBounded P 2 x →
            Summable fun k : ℕ ↦ ∑ j : Fin 1, ∫ ω, ‖Hbar j (x k ω) -
              ∑ s ∈ Finset.Ico (k * 1) ((k + 1) * 1), P[fun ω' ↦ (H s j ω').adjoint
                (H s j ω' (x k ω')) | prevSigma ℱ (k * 1)] ω‖ ^ 2 ∂P) ∧
        ¬∃ Hbar : Fin 1 → ℝ →L[ℝ] ℝ, (∀ j, (Hbar j).IsPositive) ∧
          IsStrictlyPositive (∑ j : Fin 1, Hbar j) ∧ ∀ x : ℕ → Ω → ℝ,
            IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * 1)) x → IsLpBounded P 2 x →
              ∀ j : Fin 1, Summable fun k : ℕ ↦ ∫ ω, ‖Hbar j (x k ω) -
                ∑ s ∈ Finset.Ico (k * 1) ((k + 1) * 1), P[fun ω' ↦ (H s j ω').adjoint
                  (H s j ω' (x k ω')) | prevSigma ℱ (k * 1)] ω‖ ^ 2 ∂P := by
  intro μ₁ Ω P A a b
  have hA : IsWeightedAdjMatrix A :=
    isWeightedAdjMatrix_iff.mpr ⟨fun i ↦ by fin_cases i; dsimp only [A]; rfl,
      by ext i j; fin_cases i; fin_cases j; dsimp only [A]; rfl,
      fun i j ↦ by fin_cases i; fin_cases j; simp [A]⟩
  let H : ℕ → ∀ _ : Fin 1, Ω → ℝ →L[ℝ] ℝ :=
    fun k _ _ ↦ (Real.sqrt ((k : ℝ) + 1))⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let v : ℕ → Ω → PiLp 2 (fun _ : Fin 1 ↦ ℝ) := fun _ _ ↦ 0
  have hH (i : ℕ) : @Measurable Ω (NodeSpace (Fin 1) ℝ →L[ℝ] PiLp 2 (fun _ : Fin 1 ↦ ℝ))
      inferInstance (strongOpBorel _ _) (fun ω ↦ diagOp fun j ↦ H i j ω) :=
    @measurable_const _ Ω (strongOpBorel _ _) inferInstance (diagOp fun j ↦ H i j ((0 : ℝ) : Ω))
  have hv (i : ℕ) : @Measurable Ω (PiLp 2 (fun _ : Fin 1 ↦ ℝ)) inferInstance
      (@borel _ inferInstance) (v i) :=
    @measurable_const _ Ω (@borel _ inferInstance) inferInstance 0
  let ℱ := algFiltration H v hH hv
  have hpos (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hc1 : Condition1 a b := condition1_iff.mpr ⟨fun k ↦ inv_pos.mpr (hpos k),
    fun k ↦ inv_pos.mpr (hpos k),
    fun m n hmn ↦ inv_anti₀ (hpos m) (by exact_mod_cast Nat.add_le_add_right hmn 1),
    fun m n hmn ↦ inv_anti₀ (hpos m) (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩
  have hc2 : Condition2 a b := by
    have hsum : Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2 :=
      ((Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).comp_injective
        (add_left_injective 1)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; push_cast
        rw [Real.rpow_neg (hpos k).le, Real.rpow_two, inv_pow]
    exact condition2_iff.mpr ⟨hsum, hsum⟩
  have hc3 : Condition3 a b := condition3_iff.mpr ⟨fun hs ↦ by
    have hs' := hs
    rw [show a = fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) from funext fun k ↦ by
        simp [a, Real.rpow_neg_one],
      summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ))), Real.summable_nat_rpow]
      at hs'
    linarith, 1, zero_lt_one, fun k ↦ by
      rw [one_mul, show |b k - a k| = 0 by simp [a, b], max_eq_left (by
        dsimp only [a]; exact sub_nonneg.mpr (inv_anti₀ (hpos k) (by push_cast; linarith)))]
      have hdiff : a k - a (k + 1) ≤ a k ^ 2 := by
        dsimp only [a]; push_cast; simp_rw [← one_div]
        rw [div_sub_div 1 1 (hpos k).ne' (by positivity : (k : ℝ) + 1 + 1 ≠ 0), one_div_pow,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [sq_nonneg (b k)]⟩
  have hv_bot : (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (PiLp 2 fun _ : Fin 1 ↦ ℝ))
      (v k)) = ⊥ := iSup_eq_bot.mpr fun _ ↦ genSigma_const_conv _ 0
  refine ⟨hA, H, v, hH, hv, instIsProbConv, inferInstance, ⟨fun i j ↦ by
      rw [Subsingleton.elim i j]⟩, hc1, hc2, hc3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [assumption1_iff, isSOTRandomElement_iff, isNormRandomElement_iff]
    exact ⟨fun k ↦ isRandomElem_const (P := P) (stackedOp fun i ↦ H k i ((0 : ℝ) : Ω))
        (isClosed_singleton_sot _),
      fun _ ↦ isRandomElem_const (P := P) 0 isClosed_singleton, hv_bot ▸ indep_bot_right _⟩
  · refine assumption2_iff.mpr ⟨isMartingaleDiffSeq_zero_conv ℱ, fun _ ↦ MemLp.zero, 1,
      zero_lt_one, fun k ↦ ?_⟩
    rw [show (fun ω : Ω ↦ ‖v k ω‖ ^ 2) = 0 by ext; simp [v], condExp_zero]
    exact Eventually.of_forall fun _ ↦ zero_le_one
  · intro i j x; exact memLp_const ((H i j ((0 : ℝ) : Ω)).adjoint (H i j ((0 : ℝ) : Ω) x))
  · intro x hx; refine ⟨0, fun k _ ↦ ?_⟩
    rw [show Finset.Ico (k * 1) ((k + 1) * 1) = {k} by simp]
    simp only [Finset.univ_unique, Finset.sum_singleton, H, smul_apply, id_apply, smul_eq_mul,
      norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
      inv_pow, Real.sq_sqrt (hpos k).le, integral_const, probReal_univ, one_mul]
    exact mul_pos (inv_pos.mpr (hpos k)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  · refine ⟨fun _ ↦ 0, fun x hx_ad hx_bdd ↦ ?_⟩
    obtain ⟨_, hsq_int, C, hCx⟩ := isLpBounded_iff.mp hx_bdd
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((condition2_iff.mp hc2).1).mul_left (max C 0))
    rw [show Finset.Ico (k * 1) ((k + 1) * 1) = {k} by simp]
    simp only [Finset.univ_unique, Finset.sum_singleton, zero_apply, zero_sub, norm_neg,
      Nat.mul_one]
    have hpt (ω' : Ω) : (H k 0 ω').adjoint (H k 0 ω' (x k ω')) = ((k : ℝ) + 1)⁻¹ * x k ω' := by
      simp only [H, map_smul, ContinuousLinearMap.adjoint_id, smul_apply, id_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos k).le]
    have hce : P[fun ω' ↦ (H k 0 ω').adjoint (H k 0 ω' (x k ω')) | prevSigma ℱ k] =ᵐ[P]
        fun ω ↦ ((k : ℝ) + 1)⁻¹ * P[x k | prevSigma ℱ k] ω := by
      simp_rw [hpt]; exact condExp_smul ((k : ℝ) + 1)⁻¹ (x k) (prevSigma ℱ k)
    have hx_asm : AEStronglyMeasurable (x k) P :=
      InL0Sub.aestronglyMeasurable (Nat.mul_one k ▸ (isAdaptiveSeq_iff.mp hx_ad).2 k)
    have hx_sq : Integrable (fun ω ↦ ‖x k ω‖ ^ 2) P := by simpa using hsq_int k
    have hx_lp : MemLp (x k) 2 P := (memLp_two_iff_integrable_sq_norm hx_asm).mpr hx_sq
    have hjen := Integrable.norm_condExp_rpow_le (m := prevSigma ℱ k) (μ := P) (p := 2)
      (f := x k) one_le_two (hsq_int k)
    have hsq_ce : (fun ω ↦ ‖((k : ℝ) + 1)⁻¹ * P[x k | prevSigma ℱ k] ω‖ ^ 2) =ᵐ[P]
        fun ω ↦ ((k : ℝ) + 1)⁻¹ ^ 2 * ‖P[x k | prevSigma ℱ k] ω‖ ^ 2 := by
      refine ae_of_all _ fun ω ↦ ?_
      dsimp only; rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le), mul_pow]
    rw [integral_congr_ae (hce.mono fun ω hω ↦ by rw [hω]), integral_congr_ae hsq_ce,
      integral_const_mul]
    have hx_ce_lp : MemLp (P[x k | prevSigma ℱ k]) 2 P :=
      hx_lp.condExp (m := prevSigma ℱ k) one_le_two
    have hint_ce_sq : Integrable (fun ω ↦ ‖P[x k | prevSigma ℱ k] ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hx_ce_lp.aestronglyMeasurable).mp hx_ce_lp
    have hint_ce_bd : ∫ ω, ‖P[x k | prevSigma ℱ k] ω‖ ^ 2 ∂P ≤ max C 0 := by
      have h1 : ∫ ω, ‖P[x k | prevSigma ℱ k] ω‖ ^ 2 ∂P ≤
          ∫ ω, P[fun ω' ↦ ‖x k ω'‖ ^ 2 | prevSigma ℱ k] ω ∂P :=
        integral_mono_ae hint_ce_sq integrable_condExp (hjen.mono fun ω hω ↦ by
          simpa only [Real.rpow_two] using hω)
      rw [integral_condExp (prevSigma_le_ambient ℱ k)] at h1
      exact h1.trans (((by simpa using hCx k : ∫ ω, ‖x k ω‖ ^ 2 ∂P ≤ C)).trans (le_max_left _ _))
    rw [mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left hint_ce_bd (sq_nonneg _)
  · rintro ⟨Hbar, _, hHbar_sum, h_exc⟩
    have hx_ad : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * 1)) (fun _ _ ↦ (1 : ℝ)) :=
      isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr ⟨fun k ↦ prevSigma_le_ambient ℱ (k * 1),
          fun _ _ hmn ↦ prevSigma_mono ℱ (Nat.mul_le_mul_right 1 hmn)⟩,
        fun k ↦ inL0Sub_iff.mpr ⟨prevSigma_le_ambient ℱ (k * 1), aestronglyMeasurable_const⟩⟩
    have hx_bdd : IsLpBounded P 2 (fun _ _ ↦ (1 : ℝ)) :=
      isLpBounded_iff.mpr ⟨zero_lt_two, fun _ ↦ integrable_const _, 1, fun _ ↦ by simp⟩
    have ht0 := (h_exc _ hx_ad hx_bdd 0).tendsto_atTop_zero
    have h0_eq : ∀ k : ℕ, ∫ ω, ‖Hbar 0 1 - ∑ s ∈ Finset.Ico (k * 1) ((k + 1) * 1),
        P[fun ω' ↦ (H s 0 ω').adjoint (H s 0 ω' 1) | prevSigma ℱ (k * 1)] ω‖ ^ 2 ∂P =
        (Hbar 0 1 - ((k : ℝ) + 1)⁻¹) ^ 2 := fun k ↦ by
      simp_rw [show Finset.Ico (k * 1) ((k + 1) * 1) = {k} by simp, Finset.sum_singleton]
      have hc (ω' : Ω) : (H k 0 ω').adjoint (H k 0 ω' 1) = ((k : ℝ) + 1)⁻¹ := by
        simp [H, ContinuousLinearMap.adjoint_id, ← mul_inv, Real.mul_self_sqrt (hpos k).le]
      simp_rw [hc]; rw [condExp_const (prevSigma_le_ambient ℱ (k * 1)), integral_const,
        probReal_univ, one_smul, Real.norm_eq_abs, sq_abs]
    have ht0' : Tendsto (fun k : ℕ ↦ (Hbar 0 1 - ((k : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) :=
      ht0.congr h0_eq
    have ht_lin : Tendsto (fun k : ℕ ↦ Hbar 0 1 - ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k : ℕ ↦ |Hbar 0 1 - ((k : ℝ) + 1)⁻¹|) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp ht0'
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hsq
    have hinv_t : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hH0 : Hbar 0 1 = 0 := by
      have hlim := ht_lin.add hinv_t
      simp only [sub_add_cancel, add_zero] at hlim
      exact tendsto_const_nhds_iff.mp hlim
    have hpos1 := (isStrictlyPositive_iff.mp hHbar_sum).2 1 one_ne_zero
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hH0, inner_zero_left,
      lt_self_iff_false] at hpos1

/-- Joint non-vacuity witness on infinite-dimensional `ℓ²(ℕ)` (`compactDiagOp` on node `0`, `0` on
node `1`, connected 2-node graph, equal gains `a(k) = b(k) = 1/(16(k+1))`): satisfies every
hypothesis of `theorem_vnknoklfl` and `corollary_xiaosirendetuilun` simultaneously. -/
theorem convergence_nonvacuity_lp2 :
    let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Ω : Type := NullMeasurableSpace ℝ μ₁; let P : Measure Ω := μ₁.completion
    let X : Type := lp (fun _ : ℕ ↦ ℝ) 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let a : ℕ → ℝ := fun k ↦ 1 / (16 * ((k : ℝ) + 1))
    let b : ℕ → ℝ := fun k ↦ 1 / (16 * ((k : ℝ) + 1))
    let H : ℕ → ∀ _ : Fin 2, Ω → X →L[ℝ] X := fun _ j _ ↦ if j = 0 then compactDiagOp else 0
    let v : ℕ → Ω → PiLp 2 (fun _ : Fin 2 ↦ X) := fun _ _ ↦ 0
    let f₀ : X := lp.single 2 0 (1 : ℝ)
    let fInit : NodeSpace (Fin 2) X := 0
    ∃ (hA : IsWeightedAdjMatrix A) (hH : ∀ i, @Measurable Ω (NodeSpace (Fin 2) X →L[ℝ]
        PiLp 2 (fun _ : Fin 2 ↦ X)) inferInstance (strongOpBorel _ _) (fun ω ↦ diagOp fun j ↦
          H i j ω)) (hv : ∀ i, @Measurable Ω (PiLp 2 (fun _ : Fin 2 ↦ X)) inferInstance
        (@borel _ inferInstance) (v i)),
      let ℱ := algFiltration H v hH hv
      ¬FiniteDimensional ℝ X ∧ IsCompactOperator compactDiagOp ∧ f₀ ≠ 0 ∧
        IsProbabilityMeasure P ∧ P.IsComplete ∧ (supportGraph A hA).Connected ∧
        Condition1 a b ∧ Condition2 a b ∧ Condition3 a b ∧
        Assumption1 P H v ∧ Assumption2 P ℱ v ∧
        IsIIDRandomElemSeq P (strongOpTopology (NodeSpace (Fin 2) X)
          (PiLp 2 (fun _ : Fin 2 ↦ X))) (fun k ω ↦ diagOp fun i ↦ H k i ω) ∧
        IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (PiLp 2 (fun _ : Fin 2 ↦ X))) v ∧
        (∀ᵐ ω ∂P, ‖diagOp fun i ↦ H 0 i ω‖ ≤ 1) ∧
        (∀ x : X, x ≠ 0 → 0 < ∑ j : Fin 2, ∫ ω, ‖H 0 j ω x‖ ^ 2 ∂P) ∧
        IsMeanSquareConsistent P (decentralizedIter A a b H (measurementSeq H f₀ v) fInit) f₀ ∧
        IsAlmostSurelyConsistent P
          (decentralizedIter A a b H (measurementSeq H f₀ v) fInit) f₀ := by
  intro μ₁ Ω P X A a b H v f₀ fInit
  have hA : IsWeightedAdjMatrix A :=
    isWeightedAdjMatrix_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp only [A] <;> rfl,
      by ext i j; fin_cases i <;> fin_cases j <;> dsimp only [A] <;> rfl,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp only [A] <;> norm_num⟩
  have hconn : (supportGraph A hA).Connected := ⟨fun i j ↦ by
    fin_cases i <;> fin_cases j <;> [exact .refl _;
      exact SimpleGraph.Adj.reachable (by rw [supportGraph_adj]; dsimp only [A]; norm_num);
      exact SimpleGraph.Adj.reachable (by rw [supportGraph_adj]; dsimp only [A]; norm_num);
      exact .refl _]⟩
  let H₀ : Fin 2 → X →L[ℝ] X := fun j ↦ if j = 0 then compactDiagOp else 0
  have hH (i : ℕ) : @Measurable Ω (NodeSpace (Fin 2) X →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ X))
      inferInstance (strongOpBorel _ _) (fun ω ↦ diagOp fun j ↦ H i j ω) :=
    @measurable_const _ Ω (strongOpBorel _ _) inferInstance (diagOp H₀)
  have hv (i : ℕ) : @Measurable Ω (PiLp 2 (fun _ : Fin 2 ↦ X)) inferInstance
      (@borel _ inferInstance) (v i) :=
    @measurable_const _ Ω (@borel _ inferInstance) inferInstance 0
  have hpos (k : ℕ) : (0 : ℝ) < 16 * ((k : ℝ) + 1) := by positivity
  have hc1 : Condition1 a b := condition1_iff.mpr ⟨fun k ↦ one_div_pos.mpr (hpos k),
    fun k ↦ one_div_pos.mpr (hpos k),
    fun m _ hmn ↦ one_div_le_one_div_of_le (hpos m) (by linarith [Nat.cast_le (α := ℝ).mpr hmn]),
    fun m _ hmn ↦ one_div_le_one_div_of_le (hpos m) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])⟩
  have hc2 : Condition2 a b := by
    have hsum : Summable fun k : ℕ ↦ (1 / (16 * ((k : ℝ) + 1))) ^ 2 :=
      (((Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).comp_injective
        (add_left_injective 1)).mul_left (1 / 256 : ℝ)).congr fun k ↦ by
        dsimp; rw [Real.rpow_neg (by positivity), Real.rpow_two]; push_cast; field_simp; ring
    exact condition2_iff.mpr ⟨hsum, hsum⟩
  have hc3 : Condition3 a b := condition3_iff.mpr ⟨fun hs ↦ by
    have h16 := hs.mul_left 16
    rw [show (fun k : ℕ ↦ 16 * a k) = fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) from
        funext fun k ↦ by dsimp only [a]; rw [Real.rpow_neg_one]; push_cast; field_simp,
      summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ))), Real.summable_nat_rpow]
      at h16
    linarith, 16, by norm_num, fun k ↦ by
      rw [show |b k - a k| = 0 by simp [a, b], max_eq_left (by
        dsimp only [a]; exact sub_nonneg.mpr (one_div_le_one_div_of_le (hpos k) (by
          push_cast; linarith)))]
      have hdiff : a k - a (k + 1) ≤ 16 * a k ^ 2 := by
        dsimp only [a]; push_cast
        rw [div_sub_div 1 1 (hpos k).ne' (by positivity), show 16 * (1 / (16 * ((k : ℝ) + 1))) ^ 2 =
            1 / (16 * ((k : ℝ) + 1) ^ 2) by field_simp,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [sq_nonneg (b k)]⟩
  have hv_bot : (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace
      (PiLp 2 (fun _ : Fin 2 ↦ X))) (v k)) = ⊥ := iSup_eq_bot.mpr fun _ ↦ genSigma_const_conv _ 0
  have hA1 : Assumption1 P H v := by
    simp only [assumption1_iff, isSOTRandomElement_iff, isNormRandomElement_iff]
    exact ⟨fun _ ↦ isRandomElem_const (P := P) (stackedOp H₀) (isClosed_singleton_sot _),
      fun _ ↦ isRandomElem_const (P := P) 0 isClosed_singleton, hv_bot ▸ indep_bot_right _⟩
  let ℱ := algFiltration H v hH hv
  have hA2 : Assumption2 P ℱ v := by
    refine assumption2_iff.mpr ⟨isMartingaleDiffSeq_zero_conv ℱ, fun _ ↦ MemLp.zero, 1,
      zero_lt_one, fun k ↦ ?_⟩
    rw [show (fun ω : Ω ↦ ‖v k ω‖ ^ 2) = 0 by ext; simp [v], condExp_zero]
    exact Eventually.of_forall fun _ ↦ zero_le_one
  have hHiid : IsIIDRandomElemSeq P (strongOpTopology (NodeSpace (Fin 2) X)
      (PiLp 2 (fun _ : Fin 2 ↦ X))) (fun k ω ↦ diagOp fun i ↦ H k i ω) :=
    isIID_const (P := P) (diagOp H₀) (isClosed_singleton_sot _)
  have hViid : IsIIDRandomElemSeq P (inferInstance : TopologicalSpace
      (PiLp 2 (fun _ : Fin 2 ↦ X))) v := isIID_const (P := P) 0 isClosed_singleton
  have hbdd : ∀ᵐ ω ∂P, ‖diagOp fun i ↦ H 0 i ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
    have hsq : ‖diagOp (fun i ↦ H 0 i ω) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [diagOp_ofLp_apply, H, Fin.isValue, ↓reduceIte, one_ne_zero, zero_apply,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        ((compactDiagOp.le_opNorm (u.ofLp 0)).trans (mul_le_of_le_one_left (norm_nonneg _)
          norm_compactDiagOp_le_one)) 2
      linarith [sq_nonneg ‖u.ofLp 1‖]
    nlinarith [norm_nonneg (diagOp (fun i ↦ H 0 i ω) u), norm_nonneg u]
  have hpos_x (x : X) (hx : x ≠ 0) : 0 < ∑ j : Fin 2, ∫ ω, ‖H 0 j ω x‖ ^ 2 ∂P := by
    rw [Fin.sum_univ_two]; simp only [H, Fin.isValue, ↓reduceIte, one_ne_zero, zero_apply,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_const,
      probReal_univ, one_smul, add_zero]
    have hinner := (isStrictlyPositive_iff.mp isStrictlyPositive_compactDiagOp).2 x hx
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ by simp [h0] at hinner)
  obtain ⟨hmsc, hasc⟩ := corollary_xiaosirendetuilun hA hconn hc1 hc2 hc3 f₀ fInit hA1 hA2
    hHiid hViid zero_lt_one hbdd hpos_x
  have hinf : ¬FiniteDimensional ℝ X := fun hfd ↦ by
    let n : ℕ := Module.finrank ℝ X + 1
    have hli : LinearIndependent ℝ (fun i : Fin n ↦ (lp.single 2 i.1 (1 : ℝ) : X)) :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        have hi := congr_arg (fun z : X ↦ ⟪(lp.single 2 i.1 (1 : ℝ) : X), z⟫_ℝ) hg
        simp only [inner_sum, inner_smul_right, inner_zero_right, lp.inner_single_right,
          lp.single_apply, RCLike.inner_apply, conj_trivial] at hi
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.ext_iff.ne.mp hj])
          (fun h ↦ absurd (Finset.mem_univ i) h)] at hi
        simpa using hi
    have hle := hli.fintype_card_le_finrank
    dsimp only [n, X] at hle
    simp only [Fintype.card_fin] at hle
    omega
  have hf0 : f₀ ≠ 0 := fun h ↦ by
    have := congr_arg (fun z : X ↦ z 0) h; simp [f₀, lp.single_apply] at this
  exact ⟨hA, hH, hv, hinf, isCompactOperator_compactDiagOp, hf0, instIsProbConv, inferInstance,
    hconn, hc1, hc2, hc3, hA1, hA2, hHiid, hViid, hbdd, hpos_x, hmsc, hasc⟩

end Examples

end Papers.arxiv_2303_11789
