module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andries Steenkamp, "Convex scalarizations
   of the mean-variance-skewness-kurtosis problem in portfolio selection", arXiv:2302.10573
   (v1), https://arxiv.org/abs/2302.10573. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Papers.arxiv_2302_10573.SparseMvsk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2302_10573.FistaIndicatorRate

/-!
# MVSK FISTA Convergence Rates, Projection, and Sparse Optimizer Sets

Formalization of Section 4.1 (`MVSK.tex:772-868`) of Andries Steenkamp,
*Convex scalarizations of the mean-variance-skewness-kurtosis problem in portfolio selection*,
`arXiv:2302.10573v1`. Specializes the global and local-ball Beck Theorem 10.34 indicator FISTA
theorems from `FistaIndicatorRate.lean` to MVSK objectives.

## Main declarations

- **MVSK FISTA `O(1 / k^2)` rates (general, quartic, and Markowitz quadratic)**:
  `mvskGradientSub`, `mvskLipConst`, `mvskLipConst_pos`, `mvskLipConst_three_mul_pos`,
  `norm_mvskGradient_sub_le_on_closedBall`, `portfolioSimplex_subset_closedBall`,
  `portfolioCube_subset_closedBall`, `subSimplex_subset_closedBall`, `subCube_subset_closedBall`,
  `scalarizedMvsk_fista_rate_of_convexOn_closedBall`,
  `scalarizedMvsk_fista_rate_of_posCoefCond_ball`,
  `scalarizedMvsk_quartic_fista_rate`, `scalarizedMvsk_quartic_fista_rate_portfolioSimplex`,
  `scalarizedMvsk_quartic_fista_rate_portfolioCube`,
  `scalarizedMvsk_quartic_fista_rate_subSimplex`, `scalarizedMvsk_quartic_fista_rate_subCube`,
  and Markowitz specializations `scalarizedMvsk_quadratic_fista_rate*`.
- **Projection, sparse warm starts & optimizer sets (`MVSK.tex:784,813-867`)**:
  `fistaProjection`, `fistaProjection_mem`, `fistaProjection_norm_le`, `fistaProjection_eq_iff`,
  `fistaSubSimplexWarmStart`, `fistaSubCubeWarmStart`, `sparseWarmStartCandidates`,
  `sparseWarmStartCandidatesCube`, `supportPrunedSubsets`, `fistaMvskIter`, `fistaMvskSubIter`,
  `fistaOptimizerSet`, `fistaOptimizerSimplexSet`, `fistaOptimizerCubeSet`,
  `IsSparseFistaOptimizer`, `fistaOptimizerSparseSimplexSet`, `fistaOptimizerSparseCubeSet`,
  `fistaOptimizerSparseSimplexSetCanonical`, `fistaOptimizerSparseCubeSetCanonical`,
  `exists_isSparseFistaOptimizer_of_nonempty`, `fistaSubSimplex_mem_sparseSimplexSet`,
  `fistaSubCube_mem_sparseCubeSet`, `fistaOptimizerSparseSimplexSetCanonical_nonempty`,
  `fistaOptimizerSparseCubeSetCanonical_nonempty`,
  `exists_mem_sparseCubeSetCanonical_subIter_of_full_support`.

## Formalization Notes

None in this module (`MVSK.tex:779` refers to `L_F` as the Lipschitz constant of `F_λ` rather
than `∇ F_λ`, handled via explicit gradient Lipschitz bounds on `g = ∇ F_λ`).
-/

public section

namespace Papers.arxiv_2302_10573

open Filter MeasureTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### 1. MVSK FISTA `O(1 / k^2)` Specializations (Quadratic, Quartic, and Local-Ball) -/

section QuadraticMvskFista

/-- Restricted MVSK gradient `∇(F_{λ|_U})(x) = (∇F_λ(x(0, U)))|_U` (`MVSK.tex:686,773`). -/
@[expose] noncomputable def mvskGradientSub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (U : Finset (Fin n)) (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ω) (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) : EuclideanSpace ℝ U :=
  restrictSub U (mvskGradient M R μ lam (liftSub U x))

/-- Definitional equality for `mvskGradientSub`. -/
theorem mvskGradientSub_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (U : Finset (Fin n))
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) :
    mvskGradientSub U M R μ lam x = restrictSub U (mvskGradient M R μ lam (liftSub U x)) := rfl

/-- Coordinate evaluation for `mvskGradientSub`. -/
theorem mvskGradientSub_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (U : Finset (Fin n))
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ U) (i : U) :
    mvskGradientSub U M R μ lam x i =
      -(lam 0 * restrictSub U M i) +
        2 * lam 1 * ∫ ω, restrictSub U (R ω) i * ⟪restrictSub U (R ω), x⟫ ∂μ -
        3 * lam 2 * ∫ ω, restrictSub U (R ω) i * ⟪restrictSub U (R ω), x⟫ ^ 2 ∂μ +
        4 * lam 3 * ∫ ω, restrictSub U (R ω) i * ⟪restrictSub U (R ω), x⟫ ^ 3 ∂μ := by
  simp [mvskGradientSub, mvskGradient_apply, inner_liftSub_eq]

private lemma integrable_coord_mul_inner {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ R ω i * ⟪R ω, z⟫) μ := by
  have hdom : Integrable (fun ω ↦ ‖z‖ * ‖R ω‖ ^ 2) μ :=
    (hR2.integrable_norm_pow (by decide)).const_mul _
  have h1 := (hR2.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω ↦ ⟪R ω, z⟫) μ := by
    have h0 := (hR2.continuousLinearMap_comp
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) z)).aestronglyMeasurable
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h0
  refine hdom.mono (h1.mul h2) (ae_of_all μ fun ω ↦ ?_)
  have hi : |R ω i| ≤ ‖R ω‖ := PiLp.norm_apply_le (R ω) i
  have hin : |⟪R ω, z⟫| ≤ ‖R ω‖ * ‖z‖ := abs_real_inner_le_norm (R ω) z
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
  calc |R ω i| * |⟪R ω, z⟫| ≤ ‖R ω‖ * (‖R ω‖ * ‖z‖) := by gcongr
    _ = ‖z‖ * ‖R ω‖ ^ 2 := by ring

private lemma hasGradientAt_quadratic_mvsk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl2 : lam 2 = 0) (hl3 : lam 3 = 0)
    (w : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (scalarizedMvsk M R μ lam) (mvskGradient M R μ lam w) w := by
  have hf1 := ((hasGradientAt_meanObj M w).hasFDerivAt.const_mul (lam 0)).neg
  have hf2 := (hasGradientAt_momentObj_two hR2 w).hasFDerivAt.const_mul (lam 1)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf1.add hf2 using 1
  · ext y; simp [scalarizedMvsk_apply, hl2, hl3]
  · ext v
    simp only [FunLike.coe_neg, FunLike.coe_smul, add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mvskGradient_apply, hl2, hl3, zero_mul, mul_zero,
      sub_zero, add_zero]
    have hterm : ∀ i : Fin n,
        v.ofLp i * (-(lam 0 * M.ofLp i) + 2 * lam 1 * ∫ ω, (R ω).ofLp i * ⟪R ω, w⟫ ∂μ) =
          -(lam 0 * (v.ofLp i * M.ofLp i)) +
            lam 1 * (v.ofLp i * (2 * ∫ ω, (R ω).ofLp i * ⟪R ω, w⟫ ∂μ)) := fun i ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma convexOn_quadratic_mvsk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) :
    ConvexOn ℝ Set.univ (scalarizedMvsk M R μ lam) := by
  have h1 : ConvexOn ℝ Set.univ (fun w ↦ -(lam 0 * meanObj M w)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [meanObj_apply, inner_add_right, inner_smul_right, smul_eq_mul]; linarith
  convert h1.add ((convexOn_momentObj_two hR2).smul hl1) using 1
  ext w; simp [scalarizedMvsk_apply, hl2, hl3]

private lemma norm_mvskGradient_quadratic_sub_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖mvskGradient M R μ lam x - mvskGradient M R μ lam y‖ ≤
      (2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖x - y‖ := by
  let v := x - y
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ∫ ω, R ω i * ⟪R ω, v⟫ ∂μ
  have hdiff : mvskGradient M R μ lam x - mvskGradient M R μ lam y = (2 * lam 1) • u := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mvskGradient_apply, hl2, hl3,
      zero_mul, mul_zero, sub_zero, add_zero, u]
    have hsub : ∫ ω, R ω i * ⟪R ω, x⟫ ∂μ - ∫ ω, R ω i * ⟪R ω, y⟫ ∂μ =
        ∫ ω, R ω i * ⟪R ω, v⟫ ∂μ := by
      rw [← integral_sub (integrable_coord_mul_inner hR2 i x)
        (integrable_coord_mul_inner hR2 i y)]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      simp [v, inner_sub_right, mul_sub]
    rw [← hsub]; ring
  have hid : ∀ ω, ⟪R ω, v⟫ * ⟪R ω, u⟫ = ∑ i : Fin n, (R ω i * ⟪R ω, v⟫) * u i := fun ω ↦ by
    rw [PiLp.inner_apply (R ω) u]; simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hu_bound : ‖u‖ ≤ (∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖v‖ := by
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; exact mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (norm_nonneg _)
    · have hu_pos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' hu0
      have hsq : ‖u‖ ^ 2 = ∫ ω, ⟪R ω, v⟫ * ⟪R ω, u⟫ ∂μ := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp_rw [RCLike.inner_apply, conj_trivial, hid,
          integral_finsetSum _ fun i _ ↦ (integrable_coord_mul_inner hR2 i v).mul_const _,
          integral_mul_const]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [u]
      have hint_uv : Integrable (fun ω ↦ ⟪R ω, v⟫ * ⟪R ω, u⟫) μ := by
        simp_rw [hid]
        exact integrable_finsetSum _ fun i _ ↦ (integrable_coord_mul_inner hR2 i v).mul_const _
      have hdom : Integrable (fun ω ↦ ‖R ω‖ ^ 2 * (‖v‖ * ‖u‖)) μ :=
        (hR2.integrable_norm_pow (by decide)).mul_const _
      have hcs : ∫ ω, ⟪R ω, v⟫ * ⟪R ω, u⟫ ∂μ ≤ (∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖v‖ * ‖u‖ := by
        calc ∫ ω, ⟪R ω, v⟫ * ⟪R ω, u⟫ ∂μ
            ≤ ∫ ω, ‖R ω‖ ^ 2 * (‖v‖ * ‖u‖) ∂μ := integral_mono hint_uv hdom fun ω ↦ by
              have hv := abs_real_inner_le_norm (R ω) v
              have hu := abs_real_inner_le_norm (R ω) u
              calc ⟪R ω, v⟫ * ⟪R ω, u⟫ ≤ |⟪R ω, v⟫| * |⟪R ω, u⟫| :=
                    (le_abs_self _).trans (by rw [abs_mul])
                _ ≤ (‖R ω‖ * ‖v‖) * (‖R ω‖ * ‖u‖) := by gcongr
                _ = ‖R ω‖ ^ 2 * (‖v‖ * ‖u‖) := by ring
          _ = (∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖v‖ * ‖u‖ := by rw [integral_mul_const, mul_assoc]
      rw [← hsq, sq] at hcs
      exact le_of_mul_le_mul_right hcs hu_pos
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 2 * lam 1 * ‖u‖ ≤ 2 * lam 1 * ((∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hu_bound (by positivity)
    _ = (2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖x - y‖ := by ring

/-- **Markowitz quadratic FISTA `O(1 / k^2)` theorem (`MVSK.tex:773-780`)**. -/
theorem scalarizedMvsk_quadratic_fista_rate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ S)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := 2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ + 1
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (by
      have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint])⟩
    let x := TauCeti.fistaX (mvskGradient M R μ lam) (MonotoneOperator.indicatorEReal S) γ
      TauCeti.nesterovWeight x₀
    x k ∈ S ∧
      scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  intro L γ x
  have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hL : 0 < L := by dsimp [L]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint]
  have hlip : ∀ u v : EuclideanSpace ℝ (Fin n),
      ‖mvskGradient M R μ lam u - mvskGradient M R μ lam v‖ ≤ L * ‖u - v‖ := fun u v ↦
    (norm_mvskGradient_quadratic_sub_le hR2 M hl1 hl2 hl3 u v).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  exact fista_indicator_rate_of_smooth_convex hS_closed hS_conv hS_ne hL
    (convexOn_quadratic_mvsk hR2 M hl1 hl2 hl3)
    (hasGradientAt_quadratic_mvsk hR2 M hl2 hl3) hlip x₀ hxStar hk

/-- FISTA `O(1 / k^2)` specialization for Markowitz quadratic MVSK on `portfolioSimplex n`. -/
theorem scalarizedMvsk_quadratic_fista_rate_portfolioSimplex {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) (x₀ : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ portfolioSimplex n)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := 2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ + 1
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (by
      have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint])⟩
    let x := TauCeti.fistaX (mvskGradient M R μ lam)
      (MonotoneOperator.indicatorEReal (portfolioSimplex n)) γ TauCeti.nesterovWeight x₀
    x k ∈ portfolioSimplex n ∧
      scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  scalarizedMvsk_quadratic_fista_rate hR2 M hl1 hl2 hl3
    (isCompact_portfolioSimplex n).isClosed (convex_portfolioSimplex n)
    (portfolioSimplex_nonempty_iff.mpr hn) x₀ hxStar hk

/-- FISTA `O(1 / k^2)` specialization for Markowitz quadratic MVSK on `portfolioCube n`. -/
theorem scalarizedMvsk_quadratic_fista_rate_portfolioCube {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) (x₀ : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ portfolioCube n)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := 2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ + 1
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (by
      have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint])⟩
    let x := TauCeti.fistaX (mvskGradient M R μ lam)
      (MonotoneOperator.indicatorEReal (portfolioCube n)) γ TauCeti.nesterovWeight x₀
    x k ∈ portfolioCube n ∧
      scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  scalarizedMvsk_quadratic_fista_rate hR2 M hl1 hl2 hl3
    (isCompact_portfolioCube n).isClosed (convex_portfolioCube n)
    (portfolioCube_nonempty n) x₀ hxStar hk

/-- FISTA `O(1 / k^2)` specialization for Markowitz quadratic MVSK on `subSimplex U`. -/
theorem scalarizedMvsk_quadratic_fista_rate_subSimplex {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {U : Finset (Fin n)} (hU : U.Nonempty) {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)}
    (hR2 : MemLp R 2 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (hl1 : 0 ≤ lam 1)
    (hl2 : lam 2 = 0) (hl3 : lam 3 = 0) (x₀ : EuclideanSpace ℝ U)
    {xStar : EuclideanSpace ℝ U} (hxStar : xStar ∈ subSimplex U) {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := 2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ + 1
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (by
      have hint : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint])⟩
    let x := TauCeti.fistaX (mvskGradientSub U M R μ lam)
      (MonotoneOperator.indicatorEReal (subSimplex U)) γ TauCeti.nesterovWeight x₀
    x k ∈ subSimplex U ∧
      scalarizedMvskSub U M R μ lam (x k) - scalarizedMvskSub U M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  intro L γ x
  have hint_nn : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hL : 0 < L := by dsimp [L]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * lam 1) hint_nn]
  have hf_conv : ConvexOn ℝ Set.univ (scalarizedMvskSub U M R μ lam) := by
    have hcomp := (convexOn_quadratic_mvsk hR2 M hl1 hl2 hl3).comp_linearMap (liftSubLinear U)
    rw [Set.preimage_univ] at hcomp
    convert hcomp using 1
    ext w; exact (scalarizedMvsk_liftSub U M R μ lam w).symm
  have hf_grad : ∀ w, HasGradientAt (scalarizedMvskSub U M R μ lam)
      (mvskGradientSub U M R μ lam w) w := fun w ↦ by
    have heq_f : scalarizedMvskSub U M R μ lam =
        fun y ↦ scalarizedMvsk M R μ lam (liftSub U y) := funext fun y ↦
      (scalarizedMvsk_liftSub U M R μ lam y).symm
    rw [heq_f, hasGradientAt_iff_hasFDerivAt]
    have hL_fderiv : HasFDerivAt (liftSubLinear U : EuclideanSpace ℝ U →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) (LinearMap.toContinuousLinearMap (liftSubLinear U)) w :=
      (LinearMap.toContinuousLinearMap (liftSubLinear U)).hasFDerivAt
    convert (hasGradientAt_quadratic_mvsk hR2 M hl2 hl3 (liftSub U w)).hasFDerivAt.comp w
      hL_fderiv using 1
    · rfl
    · ext v
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        liftSubLinear_apply, InnerProductSpace.toDual_apply_apply]
      change ⟪mvskGradientSub U M R μ lam w, v⟫ =
        ⟪mvskGradient M R μ lam (liftSub U w), liftSub U v⟫
      rw [inner_liftSub_eq, mvskGradientSub_def]
  have hlip : ∀ u v : EuclideanSpace ℝ U,
      ‖mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v‖ ≤ L * ‖u - v‖ := by
    intro u v
    have hle : ‖mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v‖ ≤
        ‖mvskGradient M R μ lam (liftSub U u) - mvskGradient M R μ lam (liftSub U v)‖ := by
      have heq : mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v =
          restrictSub U (mvskGradient M R μ lam (liftSub U u) -
            mvskGradient M R μ lam (liftSub U v)) := by ext i; rfl
      rw [heq]; exact norm_restrictSub_le U _
    have hnorm_lift : ‖liftSub U u - liftSub U v‖ = ‖u - v‖ := by
      rw [← liftSubLinear_apply, ← liftSubLinear_apply, ← map_sub,
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, liftSubLinear_apply]
      rw [sum_liftSub_eq U (fun i ↦ ‖liftSub U (u - v) i‖ ^ 2)
        fun i hi ↦ by simp [liftSub_apply_notMem _ hi]]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    calc ‖mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v‖
        ≤ ‖mvskGradient M R μ lam (liftSub U u) - mvskGradient M R μ lam (liftSub U v)‖ := hle
      _ ≤ (2 * lam 1 * ∫ ω, ‖R ω‖ ^ 2 ∂μ) * ‖liftSub U u - liftSub U v‖ :=
          norm_mvskGradient_quadratic_sub_le hR2 M hl1 hl2 hl3 _ _
      _ ≤ L * ‖u - v‖ := by
          rw [hnorm_lift]
          exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
  exact fista_indicator_rate_of_smooth_convex (isClosed_subSimplex U) (convex_subSimplex U)
    (subSimplex_nonempty_iff.mpr hU) hL hf_conv hf_grad hlip x₀ hxStar hk

private lemma integrable_coord_mul_g {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : 1 ≤ k) (hR : MemLp R k μ)
    {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hg_bnd : ∀ ω, ‖R ω‖ * |g ω| ≤ C * ‖R ω‖ ^ k) (i : Fin n) :
    Integrable (fun ω ↦ R ω i * g ω) μ := by
  have hdom : Integrable (fun ω ↦ C * ‖R ω‖ ^ k) μ :=
    (hR.integrable_norm_pow (by exact_mod_cast (by omega : k ≠ 0))).const_mul C
  have h1 := (hR.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).aestronglyMeasurable
  refine hdom.mono (h1.mul hg_meas) (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg hC (pow_nonneg (norm_nonneg _) _))]
  exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (R ω) i) (abs_nonneg (g ω))).trans
    (hg_bnd ω)

private lemma norm_integral_coord_mul_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hk : 1 ≤ k) (hR : MemLp R k μ)
    {g : Ω → ℝ} (hg_meas : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hg_bnd : ∀ ω, ‖R ω‖ * |g ω| ≤ C * ‖R ω‖ ^ k) :
    ‖(WithLp.toLp 2 fun i : Fin n ↦ ∫ ω, R ω i * g ω ∂μ : EuclideanSpace ℝ (Fin n))‖ ≤
      C * ∫ ω, ‖R ω‖ ^ k ∂μ := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ∫ ω, R ω i * g ω ∂μ
  have hint : ∀ i : Fin n, Integrable (fun ω ↦ R ω i * g ω) μ :=
    integrable_coord_mul_g hk hR hg_meas hC hg_bnd
  have hid : ∀ ω, g ω * ⟪R ω, u⟫ = ∑ i : Fin n, (R ω i * g ω) * u i := fun ω ↦ by
    rw [PiLp.inner_apply (R ω) u]; simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  by_cases hu0 : ‖u‖ = 0
  · change ‖u‖ ≤ C * ∫ ω, ‖R ω‖ ^ k ∂μ
    rw [hu0]; exact mul_nonneg hC (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
  · have hu_pos : 0 < ‖u‖ := (norm_nonneg u).lt_of_ne' hu0
    have hsq : ‖u‖ ^ 2 = ∫ ω, g ω * ⟪R ω, u⟫ ∂μ := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, hid,
        integral_finsetSum _ fun i _ ↦ (hint i).mul_const _, integral_mul_const]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [u]
    have hint_gu : Integrable (fun ω ↦ g ω * ⟪R ω, u⟫) μ := by
      simp_rw [hid]; exact integrable_finsetSum _ fun i _ ↦ (hint i).mul_const _
    have hdom : Integrable (fun ω ↦ C * ‖R ω‖ ^ k * ‖u‖) μ :=
      ((hR.integrable_norm_pow (by exact_mod_cast (by omega : k ≠ 0))).const_mul C).mul_const ‖u‖
    have hcs : ∫ ω, g ω * ⟪R ω, u⟫ ∂μ ≤ (C * ∫ ω, ‖R ω‖ ^ k ∂μ) * ‖u‖ := by
      calc ∫ ω, g ω * ⟪R ω, u⟫ ∂μ
          ≤ ∫ ω, C * ‖R ω‖ ^ k * ‖u‖ ∂μ := integral_mono hint_gu hdom fun ω ↦ by
            have hu := abs_real_inner_le_norm (R ω) u
            calc g ω * ⟪R ω, u⟫ ≤ |g ω| * |⟪R ω, u⟫| :=
                  (le_abs_self _).trans (by rw [abs_mul])
              _ ≤ |g ω| * (‖R ω‖ * ‖u‖) := by gcongr
              _ = (‖R ω‖ * |g ω|) * ‖u‖ := by ring
              _ ≤ (C * ‖R ω‖ ^ k) * ‖u‖ := mul_le_mul_of_nonneg_right (hg_bnd ω) (norm_nonneg u)
        _ = (C * ∫ ω, ‖R ω‖ ^ k ∂μ) * ‖u‖ := by
            rw [integral_mul_const, integral_const_mul]
    rw [← hsq, sq] at hcs
    exact le_of_mul_le_mul_right hcs hu_pos

private lemma aesm_inner_fista {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {k : ENNReal} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR : MemLp R k μ)
    (z : EuclideanSpace ℝ (Fin n)) : AEStronglyMeasurable (fun ω ↦ ⟪R ω, z⟫) μ := by
  have h0 := (hR.continuousLinearMap_comp
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) z)).aestronglyMeasurable
  simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h0

/-- Lipschitz constant of `mvskGradient M R μ lam` on `Metric.closedBall 0 rho` (`0 ≤ rho`),
plus `+ 1` to ensure strict positivity (`MVSK.tex:777-780`). -/
@[expose] noncomputable def mvskLipConst {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ) (rho : ℝ) : ℝ :=
  2 * |lam 1| * (∫ ω, ‖R ω‖ ^ 2 ∂μ) +
    6 * |lam 2| * rho * (∫ ω, ‖R ω‖ ^ 3 ∂μ) +
    12 * |lam 3| * rho ^ 2 * (∫ ω, ‖R ω‖ ^ 4 ∂μ) + 1

/-- Strict positivity `0 < mvskLipConst R μ lam rho` whenever `0 ≤ rho`. -/
theorem mvskLipConst_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ) {rho : ℝ}
    (hrho : 0 ≤ rho) : 0 < mvskLipConst R μ lam rho := by
  dsimp [mvskLipConst]
  have hi2 : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hi3 : 0 ≤ ∫ ω, ‖R ω‖ ^ 3 ∂μ := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hi4 : 0 ≤ ∫ ω, ‖R ω‖ ^ 4 ∂μ := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  positivity

/-- FISTA iterate trajectory on domain `S` for `scalarizedMvsk M R μ lam`. -/
@[expose] noncomputable def fistaMvskIter {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (lam : Fin 4 → ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.fistaX (mvskGradient M R μ lam) (MonotoneOperator.indicatorEReal S) γ
    TauCeti.nesterovWeight x₀ k

private lemma integrable_coord_mul_inner_sq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR3 : MemLp R 3 μ) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) : Integrable (fun ω ↦ R ω i * ⟪R ω, z⟫ ^ 2) μ := by
  have hdom : Integrable (fun ω ↦ ‖z‖ ^ 2 * ‖R ω‖ ^ 3) μ :=
    (hR3.integrable_norm_pow (by decide)).const_mul _
  have h1 := (hR3.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω ↦ ⟪R ω, z⟫ ^ 2) μ := (aesm_inner_fista hR3 z).pow 2
  refine hdom.mono (h1.mul h2) (ae_of_all μ fun ω ↦ ?_)
  have hi : |R ω i| ≤ ‖R ω‖ := PiLp.norm_apply_le (R ω) i
  have hin : |⟪R ω, z⟫| ≤ ‖R ω‖ * ‖z‖ := abs_real_inner_le_norm (R ω) z
  rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_of_nonneg (by positivity)]
  calc |R ω i| * |⟪R ω, z⟫| ^ 2 ≤ ‖R ω‖ * (‖R ω‖ * ‖z‖) ^ 2 := by gcongr
    _ = ‖z‖ ^ 2 * ‖R ω‖ ^ 3 := by ring

private lemma integrable_coord_mul_inner_cube {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR4 : MemLp R 4 μ) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) : Integrable (fun ω ↦ R ω i * ⟪R ω, z⟫ ^ 3) μ := by
  have hdom : Integrable (fun ω ↦ ‖z‖ ^ 3 * ‖R ω‖ ^ 4) μ :=
    (hR4.integrable_norm_pow (by decide)).const_mul _
  have h1 := (hR4.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω ↦ ⟪R ω, z⟫ ^ 3) μ := (aesm_inner_fista hR4 z).pow 3
  refine hdom.mono (h1.mul h2) (ae_of_all μ fun ω ↦ ?_)
  have hi : |R ω i| ≤ ‖R ω‖ := PiLp.norm_apply_le (R ω) i
  have hin : |⟪R ω, z⟫| ≤ ‖R ω‖ * ‖z‖ := abs_real_inner_le_norm (R ω) z
  rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_of_nonneg (by positivity)]
  calc |R ω i| * |⟪R ω, z⟫| ^ 3 ≤ ‖R ω‖ * (‖R ω‖ * ‖z‖) ^ 3 := by gcongr
    _ = ‖z‖ ^ 3 * ‖R ω‖ ^ 4 := by ring

/-- Local Lipschitz bound for the full 4-moment MVSK gradient `mvskGradient M R μ lam` on
`Metric.closedBall 0 rho` (`0 ≤ rho`). -/
theorem norm_mvskGradient_sub_le_on_closedBall {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ) {rho : ℝ}
    (hrho : 0 ≤ rho) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rho)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rho) :
    ‖mvskGradient M R μ lam x - mvskGradient M R μ lam y‖ ≤
      mvskLipConst R μ lam rho * ‖x - y‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  let g₁ : Ω → ℝ := fun ω ↦ ⟪R ω, x - y⟫
  let g₂ : Ω → ℝ := fun ω ↦ ⟪R ω, x⟫ ^ 2 - ⟪R ω, y⟫ ^ 2
  let g₃ : Ω → ℝ := fun ω ↦ ⟪R ω, x⟫ ^ 3 - ⟪R ω, y⟫ ^ 3
  let u₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ∫ ω, R ω i * g₁ ω ∂μ
  let u₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ∫ ω, R ω i * g₂ ω ∂μ
  let u₃ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ∫ ω, R ω i * g₃ ω ∂μ
  have hg1_meas : AEStronglyMeasurable g₁ μ := aesm_inner_fista hR2 (x - y)
  have hg2_meas : AEStronglyMeasurable g₂ μ :=
    ((aesm_inner_fista hR3 x).pow 2).sub ((aesm_inner_fista hR3 y).pow 2)
  have hg3_meas : AEStronglyMeasurable g₃ μ :=
    ((aesm_inner_fista hR4 x).pow 3).sub ((aesm_inner_fista hR4 y).pow 3)
  have hg1_bnd : ∀ ω, ‖R ω‖ * |g₁ ω| ≤ ‖x - y‖ * ‖R ω‖ ^ 2 := fun ω ↦ by
    have h := abs_real_inner_le_norm (R ω) (x - y)
    calc ‖R ω‖ * |⟪R ω, x - y⟫| ≤ ‖R ω‖ * (‖R ω‖ * ‖x - y‖) := by gcongr
      _ = ‖x - y‖ * ‖R ω‖ ^ 2 := by ring
  have hg2_bnd : ∀ ω, ‖R ω‖ * |g₂ ω| ≤ (2 * rho * ‖x - y‖) * ‖R ω‖ ^ 3 := fun ω ↦ by
    have heq : g₂ ω = (⟪R ω, x⟫ + ⟪R ω, y⟫) * ⟪R ω, x - y⟫ := by
      dsimp [g₂]; rw [inner_sub_right]; ring
    have hax : |⟪R ω, x⟫| ≤ rho * ‖R ω‖ := by
      calc |⟪R ω, x⟫| ≤ ‖R ω‖ * ‖x‖ := abs_real_inner_le_norm (R ω) x
        _ ≤ ‖R ω‖ * rho := by gcongr
        _ = rho * ‖R ω‖ := mul_comm _ _
    have hay : |⟪R ω, y⟫| ≤ rho * ‖R ω‖ := by
      calc |⟪R ω, y⟫| ≤ ‖R ω‖ * ‖y‖ := abs_real_inner_le_norm (R ω) y
        _ ≤ ‖R ω‖ * rho := by gcongr
        _ = rho * ‖R ω‖ := mul_comm _ _
    have hsum : |⟪R ω, x⟫ + ⟪R ω, y⟫| ≤ 2 * rho * ‖R ω‖ :=
      (abs_add_le _ _).trans (by linarith)
    have hdiff : |⟪R ω, x - y⟫| ≤ ‖R ω‖ * ‖x - y‖ := abs_real_inner_le_norm (R ω) (x - y)
    calc ‖R ω‖ * |g₂ ω| = ‖R ω‖ * (|⟪R ω, x⟫ + ⟪R ω, y⟫| * |⟪R ω, x - y⟫|) := by
          rw [heq, abs_mul]
      _ ≤ ‖R ω‖ * ((2 * rho * ‖R ω‖) * (‖R ω‖ * ‖x - y‖)) := by gcongr
      _ = (2 * rho * ‖x - y‖) * ‖R ω‖ ^ 3 := by ring
  have hg3_bnd : ∀ ω, ‖R ω‖ * |g₃ ω| ≤ (3 * rho ^ 2 * ‖x - y‖) * ‖R ω‖ ^ 4 := fun ω ↦ by
    have heq : g₃ ω = (⟪R ω, x⟫ ^ 2 + ⟪R ω, x⟫ * ⟪R ω, y⟫ + ⟪R ω, y⟫ ^ 2) * ⟪R ω, x - y⟫ := by
      dsimp [g₃]; rw [inner_sub_right]; ring
    have hax : |⟪R ω, x⟫| ≤ rho * ‖R ω‖ := by
      calc |⟪R ω, x⟫| ≤ ‖R ω‖ * ‖x‖ := abs_real_inner_le_norm (R ω) x
        _ ≤ ‖R ω‖ * rho := by gcongr
        _ = rho * ‖R ω‖ := mul_comm _ _
    have hay : |⟪R ω, y⟫| ≤ rho * ‖R ω‖ := by
      calc |⟪R ω, y⟫| ≤ ‖R ω‖ * ‖y‖ := abs_real_inner_le_norm (R ω) y
        _ ≤ ‖R ω‖ * rho := by gcongr
        _ = rho * ‖R ω‖ := mul_comm _ _
    have hquad : |⟪R ω, x⟫ ^ 2 + ⟪R ω, x⟫ * ⟪R ω, y⟫ + ⟪R ω, y⟫ ^ 2| ≤
        3 * rho ^ 2 * ‖R ω‖ ^ 2 := by
      calc |⟪R ω, x⟫ ^ 2 + ⟪R ω, x⟫ * ⟪R ω, y⟫ + ⟪R ω, y⟫ ^ 2|
          ≤ |⟪R ω, x⟫ ^ 2 + ⟪R ω, x⟫ * ⟪R ω, y⟫| + |⟪R ω, y⟫ ^ 2| := abs_add_le _ _
        _ ≤ |⟪R ω, x⟫ ^ 2| + |⟪R ω, x⟫ * ⟪R ω, y⟫| + |⟪R ω, y⟫ ^ 2| := by
            gcongr; exact abs_add_le _ _
        _ = |⟪R ω, x⟫| ^ 2 + |⟪R ω, x⟫| * |⟪R ω, y⟫| + |⟪R ω, y⟫| ^ 2 := by
            simp only [abs_pow, abs_mul]
        _ ≤ (rho * ‖R ω‖) ^ 2 + (rho * ‖R ω‖) * (rho * ‖R ω‖) + (rho * ‖R ω‖) ^ 2 := by
            gcongr
        _ = 3 * rho ^ 2 * ‖R ω‖ ^ 2 := by ring
    have hdiff : |⟪R ω, x - y⟫| ≤ ‖R ω‖ * ‖x - y‖ := abs_real_inner_le_norm (R ω) (x - y)
    calc ‖R ω‖ * |g₃ ω|
          = ‖R ω‖ * (|⟪R ω, x⟫ ^ 2 + ⟪R ω, x⟫ * ⟪R ω, y⟫ + ⟪R ω, y⟫ ^ 2| * |⟪R ω, x - y⟫|) := by
            rw [heq, abs_mul]
      _ ≤ ‖R ω‖ * ((3 * rho ^ 2 * ‖R ω‖ ^ 2) * (‖R ω‖ * ‖x - y‖)) := by gcongr
      _ = (3 * rho ^ 2 * ‖x - y‖) * ‖R ω‖ ^ 4 := by ring
  have hu1 : ‖u₁‖ ≤ ‖x - y‖ * ∫ ω, ‖R ω‖ ^ 2 ∂μ :=
    norm_integral_coord_mul_le (by decide) hR2 hg1_meas (norm_nonneg _) hg1_bnd
  have hu2 : ‖u₂‖ ≤ 2 * rho * ‖x - y‖ * ∫ ω, ‖R ω‖ ^ 3 ∂μ :=
    norm_integral_coord_mul_le (by decide) hR3 hg2_meas (by positivity) hg2_bnd
  have hu3 : ‖u₃‖ ≤ 3 * rho ^ 2 * ‖x - y‖ * ∫ ω, ‖R ω‖ ^ 4 ∂μ :=
    norm_integral_coord_mul_le (by decide) hR4 hg3_meas (by positivity) hg3_bnd
  have hdiff : mvskGradient M R μ lam x - mvskGradient M R μ lam y =
      (2 * lam 1) • u₁ - (3 * lam 2) • u₂ + (4 * lam 3) • u₃ := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mvskGradient_apply, u₁, u₂, u₃]
    have hs1 : ∫ ω, R ω i * ⟪R ω, x⟫ ∂μ - ∫ ω, R ω i * ⟪R ω, y⟫ ∂μ = ∫ ω, R ω i * g₁ ω ∂μ := by
      rw [← integral_sub (integrable_coord_mul_inner hR2 i x) (integrable_coord_mul_inner hR2 i y)]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_); simp [g₁, inner_sub_right, mul_sub]
    have hs2 : ∫ ω, R ω i * ⟪R ω, x⟫ ^ 2 ∂μ - ∫ ω, R ω i * ⟪R ω, y⟫ ^ 2 ∂μ =
        ∫ ω, R ω i * g₂ ω ∂μ := by
      have hsub := integral_congr_ae (ae_of_all μ fun ω ↦ show
        R ω i * ⟪R ω, x⟫ ^ 2 - R ω i * ⟪R ω, y⟫ ^ 2 = R ω i * g₂ ω by dsimp [g₂]; ring)
      rw [← hsub]
      exact (integral_sub
        (integrable_coord_mul_inner_sq hR3 i x) (integrable_coord_mul_inner_sq hR3 i y)).symm
    have hs3 : ∫ ω, R ω i * ⟪R ω, x⟫ ^ 3 ∂μ - ∫ ω, R ω i * ⟪R ω, y⟫ ^ 3 ∂μ =
        ∫ ω, R ω i * g₃ ω ∂μ := by
      have hsub := integral_congr_ae (ae_of_all μ fun ω ↦ show
        R ω i * ⟪R ω, x⟫ ^ 3 - R ω i * ⟪R ω, y⟫ ^ 3 = R ω i * g₃ ω by dsimp [g₃]; ring)
      rw [← hsub]
      exact (integral_sub
        (integrable_coord_mul_inner_cube hR4 i x) (integrable_coord_mul_inner_cube hR4 i y)).symm
    linear_combination 2 * lam 1 * hs1 - 3 * lam 2 * hs2 + 4 * lam 3 * hs3
  rw [hdiff]
  calc ‖(2 * lam 1) • u₁ - (3 * lam 2) • u₂ + (4 * lam 3) • u₃‖
      ≤ ‖(2 * lam 1) • u₁ - (3 * lam 2) • u₂‖ + ‖(4 * lam 3) • u₃‖ := norm_add_le _ _
    _ ≤ (‖(2 * lam 1) • u₁‖ + ‖(3 * lam 2) • u₂‖) + ‖(4 * lam 3) • u₃‖ := by
        gcongr; exact norm_sub_le _ _
    _ = 2 * |lam 1| * ‖u₁‖ + 3 * |lam 2| * ‖u₂‖ + 4 * |lam 3| * ‖u₃‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_mul]
        norm_num
    _ ≤ 2 * |lam 1| * (‖x - y‖ * ∫ ω, ‖R ω‖ ^ 2 ∂μ) +
          3 * |lam 2| * (2 * rho * ‖x - y‖ * ∫ ω, ‖R ω‖ ^ 3 ∂μ) +
          4 * |lam 3| * (3 * rho ^ 2 * ‖x - y‖ * ∫ ω, ‖R ω‖ ^ 4 ∂μ) := by
        gcongr
    _ ≤ mvskLipConst R μ lam rho * ‖x - y‖ := by
        dsimp [mvskLipConst]; nlinarith [norm_nonneg (x - y)]

/-- Containment `portfolioSimplex n ⊆ Metric.closedBall 0 1`. -/
theorem portfolioSimplex_subset_closedBall (n : ℕ) :
    portfolioSimplex n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖w‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hle : ∀ i : Fin n, ‖w i‖ ^ 2 ≤ w i := fun i ↦ by
      have hi0 : 0 ≤ w i := hw.1 i
      have hi1 : w i ≤ 1 := by
        simpa [hw.2] using Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
      rw [Real.norm_of_nonneg hi0]
      nlinarith
    exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq hw.2
  nlinarith [norm_nonneg w]

/-- Containment `portfolioCube n ⊆ Metric.closedBall 0 (Real.sqrt n)`. -/
theorem portfolioCube_subset_closedBall (n : ℕ) :
    portfolioCube n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n) := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖w‖ ^ 2 ≤ (n : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hle : ∀ i : Fin n, ‖w i‖ ^ 2 ≤ 1 := fun i ↦ by
      have hi : |w i| ≤ 1 := mem_portfolioCube_iff_abs.mp hw i
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (w i)]
    exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by simp)
  exact Real.le_sqrt_of_sq_le hsq

/-- Containment `subSimplex U ⊆ Metric.closedBall 0 1`. -/
theorem subSimplex_subset_closedBall {n : ℕ} (U : Finset (Fin n)) :
    subSimplex U ⊆ Metric.closedBall (0 : EuclideanSpace ℝ U) 1 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hle : ∀ i : U, ‖x i‖ ^ 2 ≤ x i := fun i ↦ by
      have hi0 : 0 ≤ x i := hx.1 i
      have hi1 : x i ≤ 1 := by
        rw [← hx.2]; exact Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
      rw [Real.norm_of_nonneg hi0]
      nlinarith
    exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq hx.2
  nlinarith [norm_nonneg x]

/-- Containment `subCube U ⊆ Metric.closedBall 0 (Real.sqrt U.card)`. -/
theorem subCube_subset_closedBall {n : ℕ} (U : Finset (Fin n)) :
    subCube U ⊆ Metric.closedBall (0 : EuclideanSpace ℝ U) (Real.sqrt U.card) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (U.card : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hle : ∀ i : U, ‖x i‖ ^ 2 ≤ 1 := fun i ↦ by
      have hi : |x i| ≤ 1 := abs_le.mpr (hx i)
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (x i)]
    exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by simp)
  exact Real.le_sqrt_of_sq_le hsq

private lemma radius_nonneg_of_subset_closedBall {H : Type*} [NormedAddCommGroup H]
    {S : Set H} (hS_ne : S.Nonempty) {r : ℝ} (hS_sub : S ⊆ Metric.closedBall (0 : H) r) :
    0 ≤ r := by
  obtain ⟨s, hs⟩ := hS_ne
  have hsm := hS_sub hs
  rw [Metric.mem_closedBall, dist_zero_right] at hsm
  exact (norm_nonneg s).trans hsm

/-- Strict positivity `0 < mvskLipConst R μ lam (3 * r)` whenever `S.Nonempty` and
`S ⊆ Metric.closedBall 0 r`. -/
theorem mvskLipConst_three_mul_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty) {r : ℝ}
    (hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :
    0 < mvskLipConst R μ lam (3 * r) :=
  mvskLipConst_pos R μ lam (by linarith [radius_nonneg_of_subset_closedBall hS_ne hS_sub])

/-- **General 4-moment MVSK FISTA `O(1 / k^2)` theorem (`MVSK.tex:773-780`)**: holds for any
`lam : Fin 4 → ℝ` whenever `scalarizedMvsk M R μ lam` is convex on `Metric.closedBall 0 (3 * r)`
containing the bounded closed convex domain `S ⊆ Metric.closedBall 0 r`. -/
theorem scalarizedMvsk_fista_rate_of_convexOn_closedBall {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (lam : Fin 4 → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {r : ℝ} (hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    (hconv : ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r))
      (scalarizedMvsk M R μ lam))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ S) {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := mvskLipConst R μ lam (3 * r)
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (mvskLipConst_three_mul_pos R μ lam hS_ne hS_sub).le⟩
    let x := fistaMvskIter M R μ lam S γ x₀
    x k ∈ S ∧ scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
      2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hr_nn : 0 ≤ r := radius_nonneg_of_subset_closedBall hS_ne hS_sub
  have hL : 0 < mvskLipConst R μ lam (3 * r) := mvskLipConst_three_mul_pos R μ lam hS_ne hS_sub
  exact fista_indicator_rate_of_smooth_convex_closedBall hS_closed hS_conv hS_ne hS_sub hL hconv
    (fun w _ ↦ hasGradientAt_scalarizedMvsk hR2 hR3 hR4 M lam w)
    (fun u hu v hv ↦ norm_mvskGradient_sub_le_on_closedBall hR2 hR3 hR4 M lam (by linarith) hu hv)
    hx₀ hxStar hk

/-- **General 4-moment MVSK FISTA `O(1 / k^2)` theorem under `posCoefCond` on the 3r-ball**:
allows nonzero skewness `lam 2 > 0` and kurtosis `lam 3 > 0`. -/
theorem scalarizedMvsk_fista_rate_of_posCoefCond_ball {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} {a b : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {r : ℝ} (hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3) (hab : a ≤ b)
    (hcond : posCoefCond lam a b)
    (hbnd : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 * r),
      ∀ᵐ ω ∂μ, ⟪R ω, w⟫ ∈ Set.Icc a b)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ S) {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := mvskLipConst R μ lam (3 * r)
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (mvskLipConst_three_mul_pos R μ lam hS_ne hS_sub).le⟩
    let x := fistaMvskIter M R μ lam S γ x₀
    x k ∈ S ∧ scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
      2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  scalarizedMvsk_fista_rate_of_convexOn_closedBall hR2 hR3 hR4 M lam hS_closed hS_conv hS_ne
    hS_sub (convexOn_scalarizedMvsk_of_posCoefCond hR2 hR3 hR4 M (convex_closedBall _ _) h1 h2 h3
      hab hcond hbnd) hx₀ hxStar hk

private lemma convexOn_scalarizedMvsk_univ_of_quartic_cond {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (h1 : 0 ≤ lam 1)
    (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3)
    (hcond : lam 2 = 0 ∨ (0 < lam 3 ∧ lam 2 ≤ Real.sqrt (8 / 3 * lam 1 * lam 3))) :
    ConvexOn ℝ Set.univ (scalarizedMvsk M R μ lam) := by
  rcases hcond with hl2 | ⟨hl3, hle⟩
  · refine convexOn_of_mvskHessian_posSemidef hR2 hR3 hR4 M lam convex_univ fun _ _ ↦
      mvskHessian_posSemidef_of_ae_phiScalar_nonneg hR2 hR3 hR4 (ae_of_all μ fun ω ↦ ?_)
    simp only [phiScalar_def, hl2, mul_zero, zero_mul, sub_zero]
    positivity
  · exact convexOn_scalarizedMvsk_univ_of_case_ii hR2 hR3 hR4 M h1 h2 hl3 hle

/-- **Unconditional quartic MVSK FISTA `O(1 / k^2)` theorem (`MVSK.tex:773-780`)**: applies to
both `lam 2 = 0, 0 ≤ lam 3` (mean-variance-kurtosis, including `lam 3 > 0`) and full 4-moment
condition (ii) `0 < lam 3 ∧ lam 2 ≤ √(8/3 * lam 1 * lam 3)`. -/
theorem scalarizedMvsk_quartic_fista_rate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (h1 : 0 ≤ lam 1)
    (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3)
    (hcond : lam 2 = 0 ∨ (0 < lam 3 ∧ lam 2 ≤ Real.sqrt (8 / 3 * lam 1 * lam 3)))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {r : ℝ} (hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ S)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ S) {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := mvskLipConst R μ lam (3 * r)
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (mvskLipConst_three_mul_pos R μ lam hS_ne hS_sub).le⟩
    let x := fistaMvskIter M R μ lam S γ x₀
    x k ∈ S ∧ scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
      2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  scalarizedMvsk_fista_rate_of_convexOn_closedBall hR2 hR3 hR4 M lam hS_closed hS_conv hS_ne
    hS_sub ((convexOn_scalarizedMvsk_univ_of_quartic_cond hR2 hR3 hR4 M h1 h2 h3 hcond).subset
      (Set.subset_univ _) (convex_closedBall _ _)) hx₀ hxStar hk

/-- Unconditional quartic MVSK FISTA `O(1 / k^2)` rate on `portfolioSimplex n`. -/
theorem scalarizedMvsk_quartic_fista_rate_portfolioSimplex {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ}
    (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3)
    (hcond : lam 2 = 0 ∨ (0 < lam 3 ∧ lam 2 ≤ Real.sqrt (8 / 3 * lam 1 * lam 3)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ portfolioSimplex n)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ portfolioSimplex n)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := mvskLipConst R μ lam 3
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (mvskLipConst_pos R μ lam (by norm_num)).le⟩
    let x := TauCeti.fistaX (mvskGradient M R μ lam)
      (MonotoneOperator.indicatorEReal (portfolioSimplex n)) γ TauCeti.nesterovWeight x₀
    x k ∈ portfolioSimplex n ∧
      scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  simpa only [fistaMvskIter, show (3 : ℝ) * 1 = 3 by norm_num] using
    scalarizedMvsk_quartic_fista_rate hR2 hR3 hR4 M h1 h2 h3 hcond
      (isCompact_portfolioSimplex n).isClosed (convex_portfolioSimplex n)
      (portfolioSimplex_nonempty_iff.mpr hn) (portfolioSimplex_subset_closedBall n)
      hx₀ hxStar hk

/-- Unconditional quartic MVSK FISTA `O(1 / k^2)` rate on `portfolioCube n`. -/
theorem scalarizedMvsk_quartic_fista_rate_portfolioCube {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (h1 : 0 ≤ lam 1)
    (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3)
    (hcond : lam 2 = 0 ∨ (0 < lam 3 ∧ lam 2 ≤ Real.sqrt (8 / 3 * lam 1 * lam 3)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ portfolioCube n)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ portfolioCube n)
    {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := mvskLipConst R μ lam (3 * Real.sqrt n)
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (mvskLipConst_pos R μ lam (by positivity)).le⟩
    let x := TauCeti.fistaX (mvskGradient M R μ lam)
      (MonotoneOperator.indicatorEReal (portfolioCube n)) γ TauCeti.nesterovWeight x₀
    x k ∈ portfolioCube n ∧
      scalarizedMvsk M R μ lam (x k) - scalarizedMvsk M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  scalarizedMvsk_quartic_fista_rate hR2 hR3 hR4 M h1 h2 h3 hcond
    (isCompact_portfolioCube n).isClosed (convex_portfolioCube n)
    (portfolioCube_nonempty n) (portfolioCube_subset_closedBall n) hx₀ hxStar hk

private lemma hasGradientAt_scalarizedMvskSub {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (U : Finset (Fin n)) (lam : Fin 4 → ℝ)
    (w : EuclideanSpace ℝ U) :
    HasGradientAt (scalarizedMvskSub U M R μ lam) (mvskGradientSub U M R μ lam w) w := by
  have heq_f : scalarizedMvskSub U M R μ lam =
      fun y ↦ scalarizedMvsk M R μ lam (liftSub U y) := funext fun y ↦
    (scalarizedMvsk_liftSub U M R μ lam y).symm
  rw [heq_f, hasGradientAt_iff_hasFDerivAt]
  have hL_fderiv : HasFDerivAt (liftSubLinear U : EuclideanSpace ℝ U →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) (LinearMap.toContinuousLinearMap (liftSubLinear U)) w :=
    (LinearMap.toContinuousLinearMap (liftSubLinear U)).hasFDerivAt
  convert (hasGradientAt_scalarizedMvsk hR2 hR3 hR4 M lam (liftSub U w)).hasFDerivAt.comp w
    hL_fderiv using 1
  · rfl
  · ext v
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      liftSubLinear_apply, InnerProductSpace.toDual_apply_apply]
    change ⟪mvskGradientSub U M R μ lam w, v⟫ =
      ⟪mvskGradient M R μ lam (liftSub U w), liftSub U v⟫
    rw [inner_liftSub_eq, mvskGradientSub_def]

private lemma norm_liftSub_eq {n : ℕ} (U : Finset (Fin n)) (u : EuclideanSpace ℝ U) :
    ‖liftSub U u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  rw [sum_liftSub_eq U (fun i ↦ ‖liftSub U u i‖ ^ 2)
    fun i hi ↦ by simp [liftSub_apply_notMem _ hi]]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

private lemma norm_mvskGradientSub_sub_le_on_closedBall {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) (U : Finset (Fin n)) (lam : Fin 4 → ℝ)
    {rho : ℝ} (hrho : 0 ≤ rho) {u v : EuclideanSpace ℝ U}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ U) rho)
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ U) rho) :
    ‖mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v‖ ≤
      mvskLipConst R μ lam rho * ‖u - v‖ := by
  have hle : ‖mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v‖ ≤
      ‖mvskGradient M R μ lam (liftSub U u) - mvskGradient M R μ lam (liftSub U v)‖ := by
    have heq : mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v =
        restrictSub U (mvskGradient M R μ lam (liftSub U u) -
          mvskGradient M R μ lam (liftSub U v)) := by ext i; rfl
    rw [heq]; exact norm_restrictSub_le U _
  have hu_lift : liftSub U u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rho := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_liftSub_eq]
    rwa [Metric.mem_closedBall, dist_zero_right] at hu
  have hv_lift : liftSub U v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) rho := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_liftSub_eq]
    rwa [Metric.mem_closedBall, dist_zero_right] at hv
  have hdiff_lift : ‖liftSub U u - liftSub U v‖ = ‖u - v‖ := by
    rw [← liftSubLinear_apply, ← liftSubLinear_apply, ← map_sub, liftSubLinear_apply,
      norm_liftSub_eq]
  calc ‖mvskGradientSub U M R μ lam u - mvskGradientSub U M R μ lam v‖
      ≤ ‖mvskGradient M R μ lam (liftSub U u) - mvskGradient M R μ lam (liftSub U v)‖ := hle
    _ ≤ mvskLipConst R μ lam rho * ‖liftSub U u - liftSub U v‖ :=
        norm_mvskGradient_sub_le_on_closedBall hR2 hR3 hR4 M lam hrho hu_lift hv_lift
    _ = mvskLipConst R μ lam rho * ‖u - v‖ := by rw [hdiff_lift]

/-- Unconditional quartic MVSK FISTA `O(1 / k^2)` rate on `subSimplex U`. -/
theorem scalarizedMvsk_quartic_fista_rate_subSimplex {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {U : Finset (Fin n)} (hU : U.Nonempty) {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)}
    (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ)
    (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ} (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2)
    (h3 : 0 ≤ lam 3) (hcond : lam 2 = 0 ∨ (0 < lam 3 ∧ lam 2 ≤ Real.sqrt (8 / 3 * lam 1 * lam 3)))
    {x₀ : EuclideanSpace ℝ U} (hx₀ : x₀ ∈ subSimplex U)
    {xStar : EuclideanSpace ℝ U} (hxStar : xStar ∈ subSimplex U) {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := mvskLipConst R μ lam 3
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (mvskLipConst_pos R μ lam (by norm_num)).le⟩
    let x := TauCeti.fistaX (mvskGradientSub U M R μ lam)
      (MonotoneOperator.indicatorEReal (subSimplex U)) γ TauCeti.nesterovWeight x₀
    x k ∈ subSimplex U ∧
      scalarizedMvskSub U M R μ lam (x k) - scalarizedMvskSub U M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hL : 0 < mvskLipConst R μ lam 3 := mvskLipConst_pos R μ lam (by norm_num)
  have hf_conv : ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ U) (3 * 1))
      (scalarizedMvskSub U M R μ lam) := by
    have hcomp := (convexOn_scalarizedMvsk_univ_of_quartic_cond hR2 hR3 hR4 M h1 h2 h3
      hcond).comp_linearMap (liftSubLinear U)
    rw [Set.preimage_univ] at hcomp
    refine (hcomp.subset (Set.subset_univ _) (convex_closedBall _ _)).congr ?_
    intro w _; exact scalarizedMvsk_liftSub U M R μ lam w
  rw [show (3 : ℝ) * 1 = 3 by norm_num] at hf_conv
  simpa only [show (3 : ℝ) * 1 = 3 by norm_num] using
    fista_indicator_rate_of_smooth_convex_closedBall (isClosed_subSimplex U) (convex_subSimplex U)
      (subSimplex_nonempty_iff.mpr hU) (subSimplex_subset_closedBall U) hL
      (by simpa only [show (3 : ℝ) * 1 = 3 by norm_num] using hf_conv)
      (fun w _ ↦ hasGradientAt_scalarizedMvskSub hR2 hR3 hR4 M U lam w)
      (fun u hu v hv ↦ by
        rw [show (3 : ℝ) * 1 = 3 by norm_num] at hu hv
        exact norm_mvskGradientSub_sub_le_on_closedBall hR2 hR3 hR4 M U lam
          (by norm_num) hu hv)
      hx₀ hxStar hk

/-- Unconditional quartic MVSK FISTA `O(1 / k^2)` rate on `subCube U`. -/
theorem scalarizedMvsk_quartic_fista_rate_subCube {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (U : Finset (Fin n)) {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) {lam : Fin 4 → ℝ}
    (h1 : 0 ≤ lam 1) (h2 : 0 ≤ lam 2) (h3 : 0 ≤ lam 3)
    (hcond : lam 2 = 0 ∨ (0 < lam 3 ∧ lam 2 ≤ Real.sqrt (8 / 3 * lam 1 * lam 3)))
    {x₀ : EuclideanSpace ℝ U} (hx₀ : x₀ ∈ subCube U)
    {xStar : EuclideanSpace ℝ U} (hxStar : xStar ∈ subCube U) {k : ℕ} (hk : 1 ≤ k) :
    let L : ℝ := mvskLipConst R μ lam (3 * Real.sqrt U.card)
    let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (mvskLipConst_pos R μ lam (by positivity)).le⟩
    let x := TauCeti.fistaX (mvskGradientSub U M R μ lam)
      (MonotoneOperator.indicatorEReal (subCube U)) γ TauCeti.nesterovWeight x₀
    x k ∈ subCube U ∧
      scalarizedMvskSub U M R μ lam (x k) - scalarizedMvskSub U M R μ lam xStar ≤
        2 * L * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hL : 0 < mvskLipConst R μ lam (3 * Real.sqrt U.card) :=
    mvskLipConst_pos R μ lam (by positivity)
  have hf_conv : ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ U) (3 * Real.sqrt U.card))
      (scalarizedMvskSub U M R μ lam) := by
    have hcomp := (convexOn_scalarizedMvsk_univ_of_quartic_cond hR2 hR3 hR4 M h1 h2 h3
      hcond).comp_linearMap (liftSubLinear U)
    rw [Set.preimage_univ] at hcomp
    refine (hcomp.subset (Set.subset_univ _) (convex_closedBall _ _)).congr ?_
    intro w _; exact scalarizedMvsk_liftSub U M R μ lam w
  exact fista_indicator_rate_of_smooth_convex_closedBall (isClosed_subCube U) (convex_subCube U)
    (subCube_nonempty U) (subCube_subset_closedBall U) hL hf_conv
    (fun w _ ↦ hasGradientAt_scalarizedMvskSub hR2 hR3 hR4 M U lam w)
    (fun u hu v hv ↦ norm_mvskGradientSub_sub_le_on_closedBall hR2 hR3 hR4 M U lam
      (by positivity) hu hv)
    hx₀ hxStar hk

end QuadraticMvskFista

/-! ### 3. Euclidean Projection, Sparse Warm Starts, and Optimizer Sets -/

section ProjectionAndOptimizerSets

/-- Proximal projection operator onto `S` via
`proxGradStep 0 (MonotoneOperator.indicatorEReal S) 1 x` (`MVSK.tex:784`). -/
@[expose] noncomputable def fistaProjection {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (S : Set H) (x : H) : H :=
  TauCeti.proxGradStep 0 (MonotoneOperator.indicatorEReal S) 1 x

/-- Definitional equality for `fistaProjection`. -/
theorem fistaProjection_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Set H) (x : H) :
    fistaProjection S x = TauCeti.proxGradStep 0 (MonotoneOperator.indicatorEReal S) 1 x := rfl

/-- Characterization of `fistaProjection` as
`TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x`. -/
theorem fistaProjection_eq_proximalMap {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (S : Set H) (x : H) :
    fistaProjection S x = TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x :=
  TauCeti.proxGradStep_zero_grad (MonotoneOperator.indicatorEReal S) 1 x

/-- Feasibility `fistaProjection S x ∈ S` for closed convex nonempty `S`. -/
theorem fistaProjection_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) (x : H) : fistaProjection S x ∈ S := by
  rw [fistaProjection_eq_proximalMap, ← indicatorEReal_ne_top_iff]
  exact TauCeti.apply_proximalMap_ne_top (indicatorEReal_isProper hS_ne)
    (indicatorEReal_convex_epigraph hS_conv) (indicatorEReal_lowerSemicontinuous hS_closed)
    zero_lt_one x

/-- Nearest-point optimality `‖x - fistaProjection S x‖ ≤ ‖x - y‖` for `y ∈ S`. -/
theorem fistaProjection_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) (x : H) {y : H} (hy : y ∈ S) :
    ‖x - fistaProjection S x‖ ≤ ‖x - y‖ := by
  rw [fistaProjection_eq_proximalMap]
  have hineq := TauCeti.apply_proximalMap_add_add_le_apply_add (indicatorEReal_isProper hS_ne)
    (indicatorEReal_convex_epigraph hS_conv) (indicatorEReal_lowerSemicontinuous hS_closed)
    zero_lt_one x y
  have hp : TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x ∈ S := by
    rw [← fistaProjection_eq_proximalMap]; exact fistaProjection_mem hS_closed hS_conv hS_ne x
  rw [MonotoneOperator.indicatorEReal_of_mem hp, MonotoneOperator.indicatorEReal_of_mem hy,
    zero_add, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff, NNReal.coe_one] at hineq
  have hsq : ‖x - TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
    have : 0 ≤ ‖y - TauCeti.proximalMap (MonotoneOperator.indicatorEReal S) 1 x‖ ^ 2 /
        (2 * (1 : ℝ)) := by positivity
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Unique characterization of `fistaProjection S x` (`MVSK.tex:784`). -/
theorem fistaProjection_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {x p : H} :
    p = fistaProjection S x ↔ p ∈ S ∧ ∀ y ∈ S, ‖x - p‖ ≤ ‖x - y‖ := by
  refine ⟨fun h ↦ h ▸ ⟨fistaProjection_mem hS_closed hS_conv hS_ne x,
    fun y hy ↦ fistaProjection_norm_le hS_closed hS_conv hS_ne x hy⟩, fun ⟨hp, hmin⟩ ↦ ?_⟩
  rw [fistaProjection_eq_proximalMap,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (indicatorEReal_isProper hS_ne)
      (indicatorEReal_convex_epigraph hS_conv) (indicatorEReal_lowerSemicontinuous hS_closed)
      zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff]
  refine ⟨edist_ne_top x p, fun z _ ↦ ?_⟩
  by_cases hz : z ∈ S
  · rw [MonotoneOperator.indicatorEReal_of_mem hp, MonotoneOperator.indicatorEReal_of_mem hz,
      zero_add, zero_add, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, EReal.coe_le_coe_iff,
      NNReal.coe_one, dist_eq_norm, dist_eq_norm]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmin z hz) 2
    linarith
  · rw [MonotoneOperator.indicatorEReal_of_notMem hz,
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
    exact le_top

/-- Warm start `Proj_{Δ^U}(w|_U)` on sub-simplex `subSimplex U` (`MVSK.tex:837,844`). -/
@[expose] noncomputable def fistaSubSimplexWarmStart {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (U : Finset (Fin n)) : EuclideanSpace ℝ U :=
  fistaProjection (subSimplex U) (restrictSub U w)

/-- Warm start `Proj_{[-1,1]^U}(w|_U)` on sub-cube `subCube U` (`MVSK.tex:837,867`). -/
@[expose] noncomputable def fistaSubCubeWarmStart {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (U : Finset (Fin n)) : EuclideanSpace ℝ U :=
  fistaProjection (subCube U) (restrictSub U w)

/-- Support-pruned warm-start candidate set `W_{λ, k}` (`MVSK.tex:844`). -/
@[expose] noncomputable def sparseWarmStartCandidates {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ U : Finset (Fin n), U.card = k ∧ U ⊆ portfolioSupport w ∧
    v = liftSub U (fistaSubSimplexWarmStart w U)}

/-- Every candidate in `sparseWarmStartCandidates w k` (`1 ≤ k`) lies in
`sparseSimplexSet n (cardGtSets n k)`. -/
theorem sparseWarmStartCandidates_subset_sparseSimplexSet {n k : ℕ} (hk : 1 ≤ k)
    (w : EuclideanSpace ℝ (Fin n)) :
    sparseWarmStartCandidates w k ⊆ sparseSimplexSet n (cardGtSets n k) := by
  rintro v ⟨U, hcard, -, rfl⟩
  refine liftSub_mem_sparseSimplexSet_of_cFree (fun C hC hsub ↦ ?_)
    (fistaProjection_mem (isClosed_subSimplex U) (convex_subSimplex U)
      (subSimplex_nonempty_iff.mpr (Finset.card_pos.mp (by omega))) _)
  have := Finset.card_le_card hsub; simp only [mem_cardGtSets_iff] at hC; omega

/-- Cube support-pruned warm-start candidate set (`MVSK.tex:844,867`). -/
@[expose] noncomputable def sparseWarmStartCandidatesCube {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ U : Finset (Fin n), U.card = k ∧ U ⊆ portfolioSupport w ∧
    v = liftSub U (fistaSubCubeWarmStart w U)}

/-- Every candidate in `sparseWarmStartCandidatesCube w k` lies in
`sparseCubeSet n (cardGtSets n k)`. -/
theorem sparseWarmStartCandidatesCube_subset_sparseCubeSet {n k : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) :
    sparseWarmStartCandidatesCube w k ⊆ sparseCubeSet n (cardGtSets n k) := by
  rintro v ⟨U, hcard, -, rfl⟩
  refine liftSub_mem_sparseCubeSet_of_cFree (fun C hC hsub ↦ ?_)
    (fistaProjection_mem (isClosed_subCube U) (convex_subCube U) (subCube_nonempty U) _)
  have := Finset.card_le_card hsub; simp only [mem_cardGtSets_iff] at hC; omega

/-- Heuristic 1 (`MVSK.tex:842`): all `k`-element subsets of `portfolioSupport w`. -/
@[expose] noncomputable def supportPrunedSubsets {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : Finset (Finset (Fin n)) :=
  (portfolioSupport w).powersetCard k

/-- Every subset in `supportPrunedSubsets w k` has cardinality `k`. -/
theorem supportPrunedSubsets_card_eq {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    {U : Finset (Fin n)} (hU : U ∈ supportPrunedSubsets w k) : U.card = k :=
  (Finset.mem_powersetCard.mp hU).2

/-- When `k < (portfolioSupport w).card`, `supportPrunedSubsets w k` is nonempty (`MVSK.tex:842`).
-/
theorem supportPrunedSubsets_nonempty_of_lt {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hlt : k < (portfolioSupport w).card) : (supportPrunedSubsets w k).Nonempty := by
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hlt.le
  exact ⟨U, Finset.mem_powersetCard.mpr ⟨hU_sub, hU_card⟩⟩

/-- Sub-problem FISTA iterate trajectory on `SU ⊆ ℝ^U` for `scalarizedMvskSub U M R μ lam`
(`MVSK.tex:831-837`). -/
@[expose] noncomputable def fistaMvskSubIter {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (U : Finset (Fin n)) (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ω) (lam : Fin 4 → ℝ) (SU : Set (EuclideanSpace ℝ U)) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ U) (K : ℕ) : EuclideanSpace ℝ U :=
  TauCeti.fistaX (mvskGradientSub U M R μ lam) (MonotoneOperator.indicatorEReal SU) γ
    TauCeti.nesterovWeight x₀ K

/-- Lifting any `subSimplex U` FISTA iterate (`U.card = k`, `1 ≤ k`) stays in `sparseSimplexSet`
(`MVSK.tex:831-837`). -/
theorem fistaSubSimplex_mem_sparseSimplexSet {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (hk : 1 ≤ k) {U : Finset (Fin n)} (hU : U.card = k) (M : EuclideanSpace ℝ (Fin n))
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ) {γ : ℝ≥0}
    (hγ : 0 < γ) (x₀ : EuclideanSpace ℝ U) {K : ℕ} (hK : 1 ≤ K) :
    liftSub U (TauCeti.fistaX (mvskGradientSub U M R μ lam)
      (MonotoneOperator.indicatorEReal (subSimplex U)) γ TauCeti.nesterovWeight x₀ K) ∈
      sparseSimplexSet n (cardGtSets n k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : TauCeti.fistaX (mvskGradientSub U M R μ lam)
      (MonotoneOperator.indicatorEReal (subSimplex U)) γ
      TauCeti.nesterovWeight x₀ (m + 1) ∈ subSimplex U :=
    indicatorEReal_ne_top_iff.mp
      (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq
        (indicatorEReal_isProper (subSimplex_nonempty_iff.mpr hne))
        (indicatorEReal_lowerSemicontinuous (isClosed_subSimplex U))
        (indicatorEReal_convex_epigraph (convex_subSimplex U)) hγ
        (TauCeti.isAcceleratedProxGradSeq_fista _ _ _
          TauCeti.isNesterovWeightSeq_nesterovWeight _) m)
  refine liftSub_mem_sparseSimplexSet_of_cFree (fun C hC hsub ↦ ?_) hmem
  have := Finset.card_le_card hsub; simp only [mem_cardGtSets_iff] at hC; omega

/-- Lifting any `subCube U` FISTA iterate (`U.card = k`) stays in `sparseCubeSet`
(`MVSK.tex:831-837,867`). -/
theorem fistaSubCube_mem_sparseCubeSet {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    {U : Finset (Fin n)} (hU : U.card = k) (M : EuclideanSpace ℝ (Fin n))
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (lam : Fin 4 → ℝ) {γ : ℝ≥0}
    (hγ : 0 < γ) (x₀ : EuclideanSpace ℝ U) {K : ℕ} (hK : 1 ≤ K) :
    liftSub U (fistaMvskSubIter U M R μ lam (subCube U) γ x₀ K) ∈
      sparseCubeSet n (cardGtSets n k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hmem : fistaMvskSubIter U M R μ lam (subCube U) γ x₀ (m + 1) ∈ subCube U :=
    indicatorEReal_ne_top_iff.mp
      (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq
        (indicatorEReal_isProper (subCube_nonempty U))
        (indicatorEReal_lowerSemicontinuous (isClosed_subCube U))
        (indicatorEReal_convex_epigraph (convex_subCube U)) hγ
        (TauCeti.isAcceleratedProxGradSeq_fista _ _ _
          TauCeti.isNesterovWeightSeq_nesterovWeight _) m)
  refine liftSub_mem_sparseCubeSet_of_cFree (fun C hC hsub ↦ ?_) hmem
  have := Finset.card_le_card hsub; simp only [mem_cardGtSets_iff] at hC; omega

/-- FISTA optimizer set over `lam ∈ stdSimplexSet 4` on feasible set `S`. -/
@[expose] noncomputable def fistaOptimizerSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (γ : (Fin 4 → ℝ) → ℝ≥0)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ lam ∈ Multiobjective.stdSimplexSet 4, w = fistaMvskIter M R μ lam S (γ lam) (x₀ lam) K}

/-- FISTA simplex optimizer set `W_Δ` (Eq. (30), `MVSK.tex:853`). -/
@[expose] noncomputable def fistaOptimizerSimplexSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  fistaOptimizerSet M R μ (portfolioSimplex n) γ x₀ K

/-- FISTA cube optimizer set `W_□` (Eq. (30), `MVSK.tex:854`). -/
@[expose] noncomputable def fistaOptimizerCubeSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  fistaOptimizerSet M R μ (portfolioCube n) γ x₀ K

/-- Sparse FISTA selection rule (`MVSK.tex:817-847,859-867`): given a dense FISTA solution
`wDense` at `lam`, if `|supp(wDense)| ≤ k` keep `wDense`; otherwise solve `KSub` FISTA iterations
on each sub-domain `Ssub U` for `U ∈ candU lam wDense` with warm start `x₀Sub lam wDense U`, lift
back to `ℝ^n`, and pick a minimizer of `scalarizedMvsk M R μ lam` among those lifted iterates. -/
@[expose] noncomputable def IsSparseFistaOptimizer {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (Ssub : ∀ U : Finset (Fin n), Set (EuclideanSpace ℝ U))
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0)
    (candU : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → Finset (Finset (Fin n)))
    (x₀Sub : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → ∀ U : Finset (Fin n), EuclideanSpace ℝ U)
    (KSub k : ℕ) (lam : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  let wDense := fistaMvskIter M R μ lam S (γ lam) (x₀ lam) K
  if (portfolioSupport wDense).card ≤ k then
    w = wDense
  else
    ∃ U ∈ candU lam wDense,
      w = liftSub U (fistaMvskSubIter U M R μ lam (Ssub U) (γSub lam U)
        (x₀Sub lam wDense U) KSub) ∧
      ∀ V ∈ candU lam wDense,
        scalarizedMvsk M R μ lam w ≤
          scalarizedMvsk M R μ lam (liftSub V (fistaMvskSubIter V M R μ lam (Ssub V)
            (γSub lam V) (x₀Sub lam wDense V) KSub))

/-- Sparse FISTA simplex optimizer set `W_{Δ, k}` (`MVSK.tex:862`), obtained via
`IsSparseFistaOptimizer` over sub-simplices `subSimplex U`. -/
@[expose] noncomputable def fistaOptimizerSparseSimplexSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0)
    (candU : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → Finset (Finset (Fin n)))
    (x₀Sub : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → ∀ U : Finset (Fin n), EuclideanSpace ℝ U)
    (KSub k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ lam ∈ Multiobjective.stdSimplexSet 4,
    IsSparseFistaOptimizer M R μ (portfolioSimplex n) subSimplex γ x₀ K
      γSub candU x₀Sub KSub k lam w}

/-- Sparse FISTA cube optimizer set `W_{□, k}` (`MVSK.tex:863`), obtained via
`IsSparseFistaOptimizer` over sub-cubes `subCube U`. -/
@[expose] noncomputable def fistaOptimizerSparseCubeSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0)
    (candU : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → Finset (Finset (Fin n)))
    (x₀Sub : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → ∀ U : Finset (Fin n), EuclideanSpace ℝ U)
    (KSub k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ lam ∈ Multiobjective.stdSimplexSet 4,
    IsSparseFistaOptimizer M R μ (portfolioCube n) subCube γ x₀ K
      γSub candU x₀Sub KSub k lam w}

/-- Canonical Heuristic-1 + projection warm-start specialization of `W_{Δ, k}`
(`MVSK.tex:837,842,862`). -/
@[expose] noncomputable def fistaOptimizerSparseSimplexSetCanonical {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0) (KSub k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  fistaOptimizerSparseSimplexSet M R μ γ x₀ K γSub
    (fun _ w ↦ supportPrunedSubsets w k) (fun _ w U ↦ fistaSubSimplexWarmStart w U) KSub k

/-- Canonical Heuristic-1 + projection warm-start specialization of `W_{□, k}`
(`MVSK.tex:837,842,863`). -/
@[expose] noncomputable def fistaOptimizerSparseCubeSetCanonical {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0) (KSub k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  fistaOptimizerSparseCubeSet M R μ γ x₀ K γSub
    (fun _ w ↦ supportPrunedSubsets w k) (fun _ w U ↦ fistaSubCubeWarmStart w U) KSub k

/-- Existence of a sparse FISTA optimizer for any `lam` whenever `candU lam wDense` is nonempty
in the `k < |supp(wDense)|` branch. -/
theorem exists_isSparseFistaOptimizer_of_nonempty {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (Ssub : ∀ U : Finset (Fin n), Set (EuclideanSpace ℝ U))
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0)
    (candU : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → Finset (Finset (Fin n)))
    (x₀Sub : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → ∀ U : Finset (Fin n), EuclideanSpace ℝ U)
    (KSub k : ℕ) (lam : Fin 4 → ℝ)
    (hcand : k < (portfolioSupport (fistaMvskIter M R μ lam S (γ lam) (x₀ lam) K)).card →
      (candU lam (fistaMvskIter M R μ lam S (γ lam) (x₀ lam) K)).Nonempty) :
    ∃ w : EuclideanSpace ℝ (Fin n),
      IsSparseFistaOptimizer M R μ S Ssub γ x₀ K γSub candU x₀Sub KSub k lam w := by
  set wDense := fistaMvskIter M R μ lam S (γ lam) (x₀ lam) K
  by_cases hle : (portfolioSupport wDense).card ≤ k
  · exact ⟨wDense, by simp [IsSparseFistaOptimizer, wDense, hle]⟩
  · have hne := hcand (Nat.lt_of_not_ge hle)
    let eval : Finset (Fin n) → ℝ := fun U ↦
      scalarizedMvsk M R μ lam (liftSub U (fistaMvskSubIter U M R μ lam (Ssub U) (γSub lam U)
        (x₀Sub lam wDense U) KSub))
    obtain ⟨U₀, hU₀, hmin⟩ := Finset.exists_min_image (candU lam wDense) eval hne
    refine ⟨liftSub U₀ (fistaMvskSubIter U₀ M R μ lam (Ssub U₀) (γSub lam U₀)
      (x₀Sub lam wDense U₀) KSub), ?_⟩
    simp only [IsSparseFistaOptimizer, wDense, hle, ↓reduceIte]
    exact ⟨U₀, hU₀, rfl, hmin⟩

/-- Feasibility of `fistaOptimizerSet` (`1 ≤ K`). -/
theorem fistaOptimizerSet_subset {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty) {γ : (Fin 4 → ℝ) → ℝ≥0} (hγ : ∀ lam, 0 < γ lam)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K) :
    fistaOptimizerSet M R μ S γ x₀ K ⊆ S := by
  rintro w ⟨lam, -, rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  exact indicatorEReal_ne_top_iff.mp
    (TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq (indicatorEReal_isProper hS_ne)
      (indicatorEReal_lowerSemicontinuous hS_closed) (indicatorEReal_convex_epigraph hS_conv)
      (hγ lam) (TauCeti.isAcceleratedProxGradSeq_fista _ _ _
        TauCeti.isNesterovWeightSeq_nesterovWeight _) m)

/-- Feasibility `fistaOptimizerSimplexSet ⊆ portfolioSimplex n` (`0 < n`, `1 ≤ K`). -/
theorem fistaOptimizerSimplexSet_subset {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    {γ : (Fin 4 → ℝ) → ℝ≥0} (hγ : ∀ lam, 0 < γ lam)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K) :
    fistaOptimizerSimplexSet M R μ γ x₀ K ⊆ portfolioSimplex n :=
  fistaOptimizerSet_subset (isCompact_portfolioSimplex n).isClosed (convex_portfolioSimplex n)
    (portfolioSimplex_nonempty_iff.mpr hn) hγ x₀ hK

/-- Feasibility `fistaOptimizerCubeSet ⊆ portfolioCube n` (`1 ≤ K`). -/
theorem fistaOptimizerCubeSet_subset {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    {γ : (Fin 4 → ℝ) → ℝ≥0} (hγ : ∀ lam, 0 < γ lam)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K) :
    fistaOptimizerCubeSet M R μ γ x₀ K ⊆ portfolioCube n :=
  fistaOptimizerSet_subset (isCompact_portfolioCube n).isClosed (convex_portfolioCube n)
    (portfolioCube_nonempty n) hγ x₀ hK

/-- Feasibility `fistaOptimizerSparseSimplexSet ⊆ sparseSimplexSet n (cardGtSets n k)`. -/
theorem fistaOptimizerSparseSimplexSet_subset {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (hn : 0 < n) (hk : 1 ≤ k) {M : EuclideanSpace ℝ (Fin n)}
    {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω} {γ : (Fin 4 → ℝ) → ℝ≥0}
    (hγ : ∀ lam, 0 < γ lam) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K)
    {γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0} (hγSub : ∀ lam U, 0 < γSub lam U)
    {candU : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → Finset (Finset (Fin n))}
    (hcand : ∀ lam w U, U ∈ candU lam w → U.card = k)
    (x₀Sub : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → ∀ U : Finset (Fin n), EuclideanSpace ℝ U)
    {KSub : ℕ} (hKSub : 1 ≤ KSub) :
    fistaOptimizerSparseSimplexSet M R μ γ x₀ K γSub candU x₀Sub KSub k ⊆
      sparseSimplexSet n (cardGtSets n k) := by
  rintro w ⟨lam, hlam, hw⟩
  dsimp [IsSparseFistaOptimizer] at hw
  by_cases hle :
      (portfolioSupport (fistaMvskIter M R μ lam (portfolioSimplex n) (γ lam) (x₀ lam) K)).card
        ≤ k
  · simp only [hle, ↓reduceIte] at hw
    subst hw
    exact mem_sparseSet_cardGtSets_iff.mpr
      ⟨fistaOptimizerSimplexSet_subset hn hγ x₀ hK ⟨lam, hlam, rfl⟩, hle⟩
  · simp only [hle, ↓reduceIte] at hw
    rcases hw with ⟨U, hU, rfl, -⟩
    exact fistaSubSimplex_mem_sparseSimplexSet hk (hcand lam _ U hU) M R μ lam (hγSub lam U)
      _ hKSub

/-- Feasibility `fistaOptimizerSparseCubeSet ⊆ sparseCubeSet n (cardGtSets n k)`. -/
theorem fistaOptimizerSparseCubeSet_subset {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    {γ : (Fin 4 → ℝ) → ℝ≥0} (hγ : ∀ lam, 0 < γ lam)
    (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 1 ≤ K)
    {γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0} (hγSub : ∀ lam U, 0 < γSub lam U)
    {candU : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → Finset (Finset (Fin n))}
    (hcand : ∀ lam w U, U ∈ candU lam w → U.card = k)
    (x₀Sub : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n) → ∀ U : Finset (Fin n), EuclideanSpace ℝ U)
    {KSub : ℕ} (hKSub : 1 ≤ KSub) :
    fistaOptimizerSparseCubeSet M R μ γ x₀ K γSub candU x₀Sub KSub k ⊆
      sparseCubeSet n (cardGtSets n k) := by
  rintro w ⟨lam, hlam, hw⟩
  dsimp [IsSparseFistaOptimizer] at hw
  by_cases hle :
      (portfolioSupport (fistaMvskIter M R μ lam (portfolioCube n) (γ lam) (x₀ lam) K)).card ≤ k
  · simp only [hle, ↓reduceIte] at hw
    subst hw
    exact mem_sparseSet_cardGtSets_iff.mpr
      ⟨fistaOptimizerCubeSet_subset hγ x₀ hK ⟨lam, hlam, rfl⟩, hle⟩
  · simp only [hle, ↓reduceIte] at hw
    rcases hw with ⟨U, hU, rfl, -⟩
    exact fistaSubCube_mem_sparseCubeSet (hcand lam _ U hU) M R μ lam (hγSub lam U) _ hKSub

/-- Nonemptiness of `fistaOptimizerSparseSimplexSetCanonical` (`MVSK.tex:862`). -/
theorem fistaOptimizerSparseSimplexSetCanonical_nonempty {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0) (KSub k : ℕ) :
    (fistaOptimizerSparseSimplexSetCanonical M R μ γ x₀ K γSub KSub k).Nonempty := by
  let lam0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hlam0 : lam0 ∈ Multiobjective.stdSimplexSet 4 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [lam0], by simp [lam0, Fin.sum_univ_four]⟩
  obtain ⟨w, hw⟩ := exists_isSparseFistaOptimizer_of_nonempty M R μ (portfolioSimplex n) subSimplex
    γ x₀ K γSub (fun _ w ↦ supportPrunedSubsets w k)
    (fun _ w U ↦ fistaSubSimplexWarmStart w U) KSub k lam0
    (fun hlt ↦ supportPrunedSubsets_nonempty_of_lt hlt)
  exact ⟨w, lam0, hlam0, hw⟩

/-- Unconditional nonemptiness of `fistaOptimizerSparseCubeSetCanonical` (`MVSK.tex:863`). -/
theorem fistaOptimizerSparseCubeSetCanonical_nonempty {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0) (KSub k : ℕ) :
    (fistaOptimizerSparseCubeSetCanonical M R μ γ x₀ K γSub KSub k).Nonempty := by
  let lam0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hlam0 : lam0 ∈ Multiobjective.stdSimplexSet 4 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [lam0], by simp [lam0, Fin.sum_univ_four]⟩
  obtain ⟨w, hw⟩ := exists_isSparseFistaOptimizer_of_nonempty M R μ (portfolioCube n) subCube
    γ x₀ K γSub (fun _ w ↦ supportPrunedSubsets w k)
    (fun _ w U ↦ fistaSubCubeWarmStart w U) KSub k lam0
    (fun hlt ↦ supportPrunedSubsets_nonempty_of_lt hlt)
  exact ⟨w, lam0, hlam0, hw⟩

/-- In the full-support cube regime (`MVSK.tex:787,863,867`), where every dense iterate in
`W_□` has support size `> k` (so naive filtering of `W_□` would be empty),
`fistaOptimizerSparseCubeSetCanonical` still produces an optimizer strictly via the
`k`-dimensional sub-problem FISTA branch. -/
theorem exists_mem_sparseCubeSetCanonical_subIter_of_full_support {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (γ : (Fin 4 → ℝ) → ℝ≥0) (x₀ : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (γSub : (Fin 4 → ℝ) → Finset (Fin n) → ℝ≥0) (KSub k : ℕ)
    (hfull : ∀ w ∈ fistaOptimizerCubeSet M R μ γ x₀ K, k < (portfolioSupport w).card) :
    ∃ w ∈ fistaOptimizerSparseCubeSetCanonical M R μ γ x₀ K γSub KSub k,
      ∃ lam ∈ Multiobjective.stdSimplexSet 4,
        let wDense := fistaMvskIter M R μ lam (portfolioCube n) (γ lam) (x₀ lam) K
        ∃ U ∈ supportPrunedSubsets wDense k,
          w = liftSub U (fistaMvskSubIter U M R μ lam (subCube U) (γSub lam U)
            (fistaSubCubeWarmStart wDense U) KSub) := by
  let lam0 : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hlam0 : lam0 ∈ Multiobjective.stdSimplexSet 4 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [lam0], by simp [lam0, Fin.sum_univ_four]⟩
  set wDense := fistaMvskIter M R μ lam0 (portfolioCube n) (γ lam0) (x₀ lam0) K
  have hlt : k < (portfolioSupport wDense).card := hfull wDense ⟨lam0, hlam0, rfl⟩
  have hnotle : ¬ (portfolioSupport wDense).card ≤ k := Nat.not_le_of_lt hlt
  obtain ⟨w, hw⟩ := exists_isSparseFistaOptimizer_of_nonempty M R μ (portfolioCube n) subCube
    γ x₀ K γSub (fun _ w ↦ supportPrunedSubsets w k)
    (fun _ w U ↦ fistaSubCubeWarmStart w U) KSub k lam0
    (fun h ↦ supportPrunedSubsets_nonempty_of_lt h)
  have hw_sub : ∃ U ∈ supportPrunedSubsets wDense k,
      w = liftSub U (fistaMvskSubIter U M R μ lam0 (subCube U) (γSub lam0 U)
        (fistaSubCubeWarmStart wDense U) KSub) := by
    dsimp only [IsSparseFistaOptimizer] at hw
    split_ifs at hw with hle
    · exact absurd hle hnotle
    · rcases hw with ⟨U, hU, hw_eq, -⟩
      exact ⟨U, hU, hw_eq⟩
  exact ⟨w, ⟨lam0, hlam0, hw⟩, lam0, hlam0, hw_sub⟩

end ProjectionAndOptimizerSets

end Papers.arxiv_2302_10573

end
