module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Constantin P. Niculescu,
   "Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's
   theorems", arXiv:2302.04779 (v1), https://arxiv.org/abs/2302.04779, DOI:
   https://doi.org/10.1007/s40574-023-00397-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04779.KorovkinCore
public import Papers.arxiv_2302_04779.BernsteinIdentities

/-!
# Qualitative Nonlinear Korovkin Theorem and Univariate Quantitative Corollary

This module formalizes the qualitative nonlinear Korovkin convergence theorems and the univariate
$[0, 1]$ quantitative corollary from Sections 1 and 3 of Sorin G. Gal and Constantin P. Niculescu,
*Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's theorems*
(`arXiv:2302.04779v1`), building on `Papers.arxiv_2302_04779.KorovkinCore` and
`Papers.arxiv_2302_04779.BernsteinIdentities`:

1. **Algebraic test-set decomposition and unconditional qualitative Theorem 1**:
   `Papers.arxiv_2302_04779.korovkinQuadExpr_eq_decomp`, Remark 1
   (`Papers.arxiv_2302_04779.tendsto_of_testSet_of_convex`), and unconditional Theorem 1
   (`Papers.arxiv_2302_04779.forall_tendsto_norm_sub_zero_iff_testSet`,
   `Papers.arxiv_2302_04779.forall_tendsto_iff_testSet`) holding for every compact subset
   $K \subseteq \mathbb{R}_+^N$ without requiring convexity of $K$.
2. **Univariate $[0, 1]$ quantitative Korovkin corollary**:
   `Papers.arxiv_2302_04779.korovkinModulusScaleIcc01`,
   `Papers.arxiv_2302_04779.norm_sub_le_korovkin_unitInterval`,
   `Papers.arxiv_2302_04779.norm_sub_le_korovkin_unitInterval_of_map_one_eq`, and
   `Papers.arxiv_2302_04779.norm_sub_le_two_mul_modulusOfContinuity_unitInterval`.

## Main declarations

- `Papers.arxiv_2302_04779.korovkinQuadExpr_eq_decomp`,
  `Papers.arxiv_2302_04779.tendsto_korovkinQuadExpr_zero`,
  `Papers.arxiv_2302_04779.tendsto_korovkinModulusScale_zero`,
  `Papers.arxiv_2302_04779.tendsto_of_testSet_of_convex`,
  `Papers.arxiv_2302_04779.forall_tendsto_norm_sub_zero_iff_testSet`,
  `Papers.arxiv_2302_04779.forall_tendsto_iff_testSet`
- `Papers.arxiv_2302_04779.korovkinModulusScaleIcc01`,
  `Papers.arxiv_2302_04779.norm_sub_le_korovkin_unitInterval`,
  `Papers.arxiv_2302_04779.norm_sub_le_korovkin_unitInterval_of_map_one_eq`,
  `Papers.arxiv_2302_04779.norm_sub_le_two_mul_modulusOfContinuity_unitInterval`

## Source correspondence

Sorin G. Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems* (`arXiv:2302.04779v1`):
- Section 1, and Theorem 1:
  `Papers.arxiv_2302_04779.forall_tendsto_norm_sub_zero_iff_testSet`,
  `Papers.arxiv_2302_04779.forall_tendsto_iff_testSet`.
- Section 3, Remark 1:
  `Papers.arxiv_2302_04779.korovkinQuadExpr_eq_decomp`,
  `Papers.arxiv_2302_04779.tendsto_korovkinQuadExpr_zero`,
  `Papers.arxiv_2302_04779.tendsto_korovkinModulusScale_zero`,
  `Papers.arxiv_2302_04779.tendsto_of_testSet_of_convex`.
- Section 3, Corollary 1:
  `Papers.arxiv_2302_04779.korovkinModulusScaleIcc01`,
  `Papers.arxiv_2302_04779.korovkinModulusScaleIcc01_def`,
  `Papers.arxiv_2302_04779.korovkinModulusScaleIcc01_eq_sqrt`,
  `Papers.arxiv_2302_04779.korovkinModulusScaleIcc01_sq`,
  `Papers.arxiv_2302_04779.norm_sub_le_korovkin_unitInterval`,
  `Papers.arxiv_2302_04779.norm_sub_le_korovkin_unitInterval_of_map_one_eq`,
  `Papers.arxiv_2302_04779.norm_sub_le_two_mul_modulusOfContinuity_unitInterval`.

## Formalization Notes

1. Qualitative Theorem 1 (`\label{thm1}`, `forall_tendsto_norm_sub_zero_iff_testSet`) holds
   unconditionally for every compact subset $K \subseteq \mathbb{R}_+^N$ without `Convex ℝ K` via
   uniform continuity on compact `K` (`norm_apply_mul_one_sub_le_of_quad_bound`), whereas the
   quantitative deduction in Remark 1 (`tendsto_of_testSet_of_convex`) uses Theorem 2 and thus
   requires `Convex ℝ K` and `[Nonempty X]`.
2. In Remark 1 (`\label{rem1}`, lines 518–526), $\Delta$ is written with
   $(\sum_{k=1}^N A(-\mathrm{pr}_k))^2$ and line 525 omits the square in
   $T_n(\sum_{k=1}^N \mathrm{pr}_k^2)$; the algebraic identity requires the sum of squares
   $\sum_{k=1}^N (A(-\mathrm{pr}_k))^2$ matching `\eqref{hypA}` in Theorem 1, as formalized in
   `korovkinQuadExpr_eq_decomp`.
-/

public section

namespace Papers.arxiv_2302_04779

open Filter Set
open scoped Topology unitInterval

/-! ### 1. Remark 1 and unconditional Theorem 1 -/

section Theorem1AndRemark1

/-- Algebraic decomposition of `korovkinQuadExpr T A` into test-function approximation errors plus
$2 \Delta$, where
$\Delta = A(1) A\bigl(\sum_{k=1}^N \mathrm{pr}_k^2\bigr) - \sum_{k=1}^N A(-\mathrm{pr}_k)^2$. -/
theorem korovkinQuadExpr_eq_decomp {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] (T A : C(K, ℝ) → C(X, ℝ)) :
    korovkinQuadExpr T A =
      (T (sumCoordProjSq K) - A (sumCoordProjSq K)) * A 1 -
        (2 : ℝ) • ∑ k : Fin N, A (-coordProj K k) * (T (-coordProj K k) - A (-coordProj K k)) +
        (T 1 - A 1) * A (sumCoordProjSq K) +
        (2 : ℝ) • (A 1 * A (sumCoordProjSq K) - ∑ k : Fin N, A (-coordProj K k) ^ 2) := by
  ext x
  simp only [korovkinQuadExpr_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.pow_apply, smul_eq_mul]
  have hmid : ∑ k : Fin N, A (-coordProj K k) x * (T (-coordProj K k) x - A (-coordProj K k) x) =
      (∑ k : Fin N, A (-coordProj K k) x * T (-coordProj K k) x) -
        ∑ k : Fin N, A (-coordProj K k) x ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmid]
  ring

/-- Under the quadratic moment identity
$A(1) A\bigl(\sum_{k=1}^N \mathrm{pr}_k^2\bigr) = \sum_{k=1}^N A(-\mathrm{pr}_k)^2$ on a compact
space $X$ and norm convergence of $T_n$ to $A$ on $1$, $-\mathrm{pr}_k$, and
$\sum_{k=1}^N \mathrm{pr}_k^2$, `‖korovkinQuadExpr (T n) A‖ → 0` as `n → ∞`. -/
theorem tendsto_korovkinQuadExpr_zero {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hA_sq : A 1 * A (sumCoordProjSq K) = ∑ k : Fin N, A (-coordProj K k) ^ 2)
    (h1 : Tendsto (fun n ↦ ‖T n 1 - A 1‖) atTop (𝓝 0))
    (hpr : ∀ k : Fin N, Tendsto (fun n ↦ ‖T n (-coordProj K k) - A (-coordProj K k)‖) atTop (𝓝 0))
    (hsq : Tendsto (fun n ↦ ‖T n (sumCoordProjSq K) - A (sumCoordProjSq K)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖korovkinQuadExpr (T n) A‖) atTop (𝓝 0) := by
  have hsub0 : A 1 * A (sumCoordProjSq K) - ∑ k : Fin N, A (-coordProj K k) ^ 2 = 0 :=
    sub_eq_zero.mpr hA_sq
  have hterm1 : Tendsto (fun n ↦ (T n (sumCoordProjSq K) - A (sumCoordProjSq K)) * A 1)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mpr hsq).mul_const (A 1)
  have hterm2 : Tendsto
      (fun n ↦ (2 : ℝ) • ∑ k : Fin N, A (-coordProj K k) *
        (T n (-coordProj K k) - A (-coordProj K k)))
      atTop (𝓝 0) := by
    have hsum : ∀ s : Finset (Fin N), Tendsto (fun n ↦ ∑ k ∈ s, A (-coordProj K k) *
        (T n (-coordProj K k) - A (-coordProj K k))) atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        have hk0 : Tendsto (fun n ↦ A (-coordProj K k) *
            (T n (-coordProj K k) - A (-coordProj K k))) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_zero_iff_norm_tendsto_zero.mpr (hpr k)).const_mul (A (-coordProj K k))
        simpa only [Finset.sum_insert hk, add_zero] using hk0.add ih
    simpa only [smul_zero] using (hsum Finset.univ).const_smul (2 : ℝ)
  have hterm3 : Tendsto (fun n ↦ (T n 1 - A 1) * A (sumCoordProjSq K)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr h1).mul_const (A (sumCoordProjSq K))
  have htot : Tendsto (fun n ↦ korovkinQuadExpr (T n) A) atTop (𝓝 0) := by
    have hcomb := (hterm1.sub hterm2).add hterm3
    simp only [sub_zero, add_zero] at hcomb
    refine hcomb.congr fun n ↦ ?_
    rw [korovkinQuadExpr_eq_decomp (T n) A, hsub0, smul_zero, add_zero]
  exact tendsto_zero_iff_norm_tendsto_zero.mp htot

/-- Under the quadratic moment identity
$A(1) A\bigl(\sum_{k=1}^N \mathrm{pr}_k^2\bigr) = \sum_{k=1}^N A(-\mathrm{pr}_k)^2$ on a compact
space $X$ and norm convergence of $T_n$ to $A$ on the Korovkin test functions,
`korovkinModulusScale (T n) A → 0` as `n → ∞`. -/
theorem tendsto_korovkinModulusScale_zero {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hA_sq : A 1 * A (sumCoordProjSq K) = ∑ k : Fin N, A (-coordProj K k) ^ 2)
    (h1 : Tendsto (fun n ↦ ‖T n 1 - A 1‖) atTop (𝓝 0))
    (hpr : ∀ k : Fin N, Tendsto (fun n ↦ ‖T n (-coordProj K k) - A (-coordProj K k)‖) atTop (𝓝 0))
    (hsq : Tendsto (fun n ↦ ‖T n (sumCoordProjSq K) - A (sumCoordProjSq K)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ korovkinModulusScale (T n) A) atTop (𝓝 0) := by
  have hq := tendsto_korovkinQuadExpr_zero T A hA_sq h1 hpr hsq
  have hcont : Continuous fun t : ℝ ↦ √t := Real.continuous_sqrt
  simpa only [Function.comp_def, korovkinModulusScale_eq_sqrt, Real.sqrt_zero] using
    hcont.continuousAt.tendsto.comp hq

private lemma tendsto_modulusOfContinuity_nhds_zero {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (f : C(Y, ℝ)) : Tendsto (Metric.modulusOfContinuity f) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hright⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (Metric.tendsto_modulusOfContinuity_of_compactSpace f) ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  rcases le_or_gt δ 0 with hle | hgt
  · simpa [Metric.modulusOfContinuity_of_nonpos f hle] using hε
  · exact hright hgt hδ

/-- Qualitative Korovkin convergence on convex domains via `norm_sub_le_korovkin_quantitative`: on
a compact convex subset $K \subseteq \mathbb{R}_+^N$ and a nonempty compact space $X$, for weakly
nonlinear monotone operators $T_n, A : C(K, \mathbb{R}) \to C(X, \mathbb{R})$ with $A(1)(x) > 0$
and $A(1) A\bigl(\sum_{k=1}^N \mathrm{pr}_k^2\bigr) = \sum_{k=1}^N A(-\mathrm{pr}_k)^2$, norm
convergence on $1$, $-\mathrm{pr}_k$, and $\sum_{k=1}^N \mathrm{pr}_k^2$ implies
$\|T_n(f) - A(f)\| \to 0$ for every $f \in C(K, \mathbb{R})$. -/
theorem tendsto_of_testSet_of_convex {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_nonneg : ∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (hA_pos : ∀ x : X, 0 < A 1 x)
    (hA_sq : A 1 * A (sumCoordProjSq K) = ∑ k : Fin N, A (-coordProj K k) ^ 2)
    (h1 : Tendsto (fun n ↦ ‖T n 1 - A 1‖) atTop (𝓝 0))
    (hpr : ∀ k : Fin N, Tendsto (fun n ↦ ‖T n (-coordProj K k) - A (-coordProj K k)‖) atTop (𝓝 0))
    (hsq : Tendsto (fun n ↦ ‖T n (sumCoordProjSq K) - A (sumCoordProjSq K)‖) atTop (𝓝 0))
    (f : C(K, ℝ)) :
    Tendsto (fun n ↦ ‖T n f - A f‖) atTop (𝓝 0) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hTn1 : Tendsto (fun n ↦ T n 1) atTop (𝓝 (A 1)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr h1
  have hnorm_prod : Tendsto (fun n ↦ ‖T n 1 * A 1‖) atTop (𝓝 ‖A 1 * A 1‖) :=
    (hTn1.mul_const (A 1)).norm
  have hω : Tendsto (fun n ↦ Metric.modulusOfContinuity f (korovkinModulusScale (T n) A))
      atTop (𝓝 0) :=
    (tendsto_modulusOfContinuity_nhds_zero f).comp
      (tendsto_korovkinModulusScale_zero T A hA_sq h1 hpr hsq)
  have hrhs : Tendsto
      (fun n ↦ korovkinConst A *
        (‖T n 1 - A 1‖ * ‖A f‖ +
          (‖T n 1 * A 1‖ + 1) *
            Metric.modulusOfContinuity f (korovkinModulusScale (T n) A)))
      atTop (𝓝 0) := by
    have hinner := (h1.mul_const ‖A f‖).add ((hnorm_prod.add_const (1 : ℝ)).mul hω)
    simp only [zero_mul, mul_zero, add_zero] at hinner
    simpa only [mul_zero] using hinner.const_mul (korovkinConst A)
  exact squeeze_zero (fun n ↦ norm_nonneg _)
    (fun n ↦ norm_sub_le_korovkin_quantitative hK hK_conv hK_nonneg T A
      hT_wn hT_mono hA_wn hA_mono hA_pos f n)
    hrhs

/-- Qualitative nonlinear Korovkin theorem (norm-convergence formulation): for any compact subset
$K \subseteq \mathbb{R}_+^N$ (without assuming `Convex ℝ K`) and any compact space $X$, if $T_n$
and $A$ are weakly nonlinear monotone operators from $C(K, \mathbb{R})$ to $C(X, \mathbb{R})$ with
$A(1)(x) > 0$ for all $x \in X$ and
$A(1) A\bigl(\sum_{k=1}^N \mathrm{pr}_k^2\bigr) = \sum_{k=1}^N A(-\mathrm{pr}_k)^2$, then
$\|T_n(f) - A(f)\| \to 0$ for all $f \in C(K, \mathbb{R})$ if and only if norm convergence holds on
the test set $\{1, -\mathrm{pr}_1, \dots, -\mathrm{pr}_N, \sum_{k=1}^N \mathrm{pr}_k^2\}$. -/
theorem forall_tendsto_norm_sub_zero_iff_testSet {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    (hK_nonneg : ∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (hA_pos : ∀ x : X, 0 < A 1 x)
    (hA_sq : A 1 * A (sumCoordProjSq K) = ∑ k : Fin N, A (-coordProj K k) ^ 2) :
    (∀ f : C(K, ℝ), Tendsto (fun n ↦ ‖T n f - A f‖) atTop (𝓝 0)) ↔
      Tendsto (fun n ↦ ‖T n 1 - A 1‖) atTop (𝓝 0) ∧
        (∀ k : Fin N, Tendsto (fun n ↦ ‖T n (-coordProj K k) - A (-coordProj K k)‖) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ‖T n (sumCoordProjSq K) - A (sumCoordProjSq K)‖) atTop (𝓝 0) := by
  refine ⟨fun hall ↦ ⟨hall 1, fun k ↦ hall (-coordProj K k), hall (sumCoordProjSq K)⟩, ?_⟩
  rintro ⟨h1, hpr, hsq⟩ f
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    exact (le_antisymm ((ContinuousMap.norm_le _ le_rfl).mpr fun x ↦ isEmptyElim x)
      (norm_nonneg _)).symm
  · let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hM : 0 < korovkinConst A := korovkinConst_pos hA_pos
    have hdenom : 0 < 4 * korovkinConst A * (‖A 1 * A 1‖ + 1) := by positivity
    let η : ℝ := ε / (4 * korovkinConst A * (‖A 1 * A 1‖ + 1))
    have hη : 0 < η := div_pos hε hdenom
    obtain ⟨δ, hδ, huc⟩ :=
      Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous f.continuous) η hη
    let b : ℝ := 2 * ‖f‖ / δ ^ 2
    have hb : 0 ≤ b := div_nonneg (mul_nonneg zero_le_two (norm_nonneg f)) (sq_nonneg δ)
    have hquad : ∀ u y : K,
        |f u - f y| ≤ η + b * ‖(u : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2 := fun u y ↦ by
      rcases lt_or_ge (dist u y) δ with hlt | hge
      · have hfy : |f u - f y| < η := by simpa [Real.dist_eq] using huc hlt
        exact hfy.le.trans (le_add_of_nonneg_right (mul_nonneg hb (sq_nonneg _)))
      · have hdist : δ ≤ ‖(u : EuclideanSpace ℝ (Fin N)) - y‖ := by
          simpa [Subtype.dist_eq, dist_eq_norm] using hge
        have hratio : 1 ≤ ‖(u : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2 / δ ^ 2 := by
          rw [← div_pow]
          have h1 : 1 ≤ ‖(u : EuclideanSpace ℝ (Fin N)) - y‖ / δ := (one_le_div hδ).mpr hdist
          nlinarith
        have hosc : |f u - f y| ≤ 2 * ‖f‖ := by
          have hu : |f u| ≤ ‖f‖ := f.norm_coe_le_norm u
          have hy : |f y| ≤ ‖f‖ := f.norm_coe_le_norm y
          linarith [abs_sub (f u) (f y)]
        have hmul : 2 * ‖f‖ ≤ b * ‖(u : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2 := by
          dsimp [b]
          calc 2 * ‖f‖ = 2 * ‖f‖ * 1 := (mul_one _).symm
            _ ≤ 2 * ‖f‖ * (‖(u : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2 / δ ^ 2) :=
                mul_le_mul_of_nonneg_left hratio (mul_nonneg zero_le_two (norm_nonneg f))
            _ = 2 * ‖f‖ / δ ^ 2 * ‖(u : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2 := by ring
        exact (hosc.trans hmul).trans (le_add_of_nonneg_left hη.le)
    have hstep_n : ∀ n : ℕ, ‖T n f - A f‖ ≤
        korovkinConst A *
          (‖T n 1 - A 1‖ * ‖A f‖ + η * ‖T n 1 * A 1‖ + b * ‖korovkinQuadExpr (T n) A‖) := by
      intro n
      have hcross := norm_apply_mul_one_sub_le_of_quad_bound hK_nonneg (T n) A
        (hT_wn n) (hT_mono n) hA_wn hA_mono f hη.le hb hquad
      have hsplit : (T n f - A f) * A 1 = (T n f * A 1 - T n 1 * A f) + (T n 1 - A 1) * A f := by
        ring
      have hprod_le : ‖(T n f - A f) * A 1‖ ≤
          ‖T n 1 - A 1‖ * ‖A f‖ + η * ‖T n 1 * A 1‖ + b * ‖korovkinQuadExpr (T n) A‖ := by
        calc ‖(T n f - A f) * A 1‖
            = ‖(T n f * A 1 - T n 1 * A f) + (T n 1 - A 1) * A f‖ := by rw [hsplit]
          _ ≤ ‖T n f * A 1 - T n 1 * A f‖ + ‖(T n 1 - A 1) * A f‖ := norm_add_le _ _
          _ ≤ (η * ‖T n 1 * A 1‖ + b * ‖korovkinQuadExpr (T n) A‖) + ‖T n 1 - A 1‖ * ‖A f‖ :=
              add_le_add hcross (norm_mul_le _ _)
          _ = ‖T n 1 - A 1‖ * ‖A f‖ + η * ‖T n 1 * A 1‖ + b * ‖korovkinQuadExpr (T n) A‖ := by
              ring
      calc ‖T n f - A f‖
          = korovkinConst A * ((korovkinConst A)⁻¹ * ‖T n f - A f‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
        _ ≤ korovkinConst A * ‖(T n f - A f) * A 1‖ :=
            mul_le_mul_of_nonneg_left (inv_korovkinConst_mul_norm_sub_le T A hA_pos f n) hM.le
        _ ≤ korovkinConst A *
            (‖T n 1 - A 1‖ * ‖A f‖ + η * ‖T n 1 * A 1‖ + b * ‖korovkinQuadExpr (T n) A‖) :=
            mul_le_mul_of_nonneg_left hprod_le hM.le
    have hTn1 : Tendsto (fun n ↦ T n 1) atTop (𝓝 (A 1)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr h1
    have hlim_rhs : Tendsto
        (fun n ↦ korovkinConst A *
          (‖T n 1 - A 1‖ * ‖A f‖ + η * ‖T n 1 * A 1‖ + b * ‖korovkinQuadExpr (T n) A‖))
        atTop (𝓝 (korovkinConst A * (η * ‖A 1 * A 1‖))) := by
      have hq := tendsto_korovkinQuadExpr_zero T A hA_sq h1 hpr hsq
      have hinner :=
        ((h1.mul_const ‖A f‖).add ((hTn1.mul_const (A 1)).norm.const_mul η)).add
          (hq.const_mul b)
      simp only [zero_mul, zero_add, mul_zero, add_zero] at hinner
      exact hinner.const_mul (korovkinConst A)
    have hlt_eps : korovkinConst A * (η * ‖A 1 * A 1‖) < ε := by
      have hle_quarter : korovkinConst A * (η * (‖A 1 * A 1‖ + 1)) = ε / 4 := by
        dsimp [η]
        field_simp [hM.ne']
      have hle1 : korovkinConst A * (η * ‖A 1 * A 1‖) ≤
          korovkinConst A * (η * (‖A 1 * A 1‖ + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) hη.le) hM.le
      linarith
    obtain ⟨N₀, hN₀⟩ := (tendsto_order.mp hlim_rhs).2 ε hlt_eps |> eventually_atTop.mp
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hstep_n n).trans_lt (hN₀ n hn)

/-- Qualitative nonlinear Korovkin theorem (topological `Tendsto` formulation): for any compact
subset $K \subseteq \mathbb{R}_+^N$ and any compact space $X$, if $T_n$ and $A$ are weakly
nonlinear monotone operators from $C(K, \mathbb{R})$ to $C(X, \mathbb{R})$ with $A(1)(x) > 0$ for
all $x \in X$ and
$A(1) A\bigl(\sum_{k=1}^N \mathrm{pr}_k^2\bigr) = \sum_{k=1}^N A(-\mathrm{pr}_k)^2$, then
$T_n(f) \to A(f)$ in $C(X, \mathbb{R})$ for all $f \in C(K, \mathbb{R})$ if and only if convergence
holds on $1$, $-\mathrm{pr}_1, \dots, -\mathrm{pr}_N$, and $\sum_{k=1}^N \mathrm{pr}_k^2$. -/
theorem forall_tendsto_iff_testSet {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    (hK_nonneg : ∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (hA_pos : ∀ x : X, 0 < A 1 x)
    (hA_sq : A 1 * A (sumCoordProjSq K) = ∑ k : Fin N, A (-coordProj K k) ^ 2) :
    (∀ f : C(K, ℝ), Tendsto (fun n ↦ T n f) atTop (𝓝 (A f))) ↔
      Tendsto (fun n ↦ T n 1) atTop (𝓝 (A 1)) ∧
        (∀ k : Fin N, Tendsto (fun n ↦ T n (-coordProj K k)) atTop (𝓝 (A (-coordProj K k)))) ∧
        Tendsto (fun n ↦ T n (sumCoordProjSq K)) atTop (𝓝 (A (sumCoordProjSq K))) := by
  have hlhs : (∀ f : C(K, ℝ), Tendsto (fun n ↦ T n f) atTop (𝓝 (A f))) ↔
      ∀ f : C(K, ℝ), Tendsto (fun n ↦ ‖T n f - A f‖) atTop (𝓝 0) :=
    forall_congr' fun _ ↦ tendsto_iff_norm_sub_tendsto_zero
  have hrhs : (Tendsto (fun n ↦ T n 1) atTop (𝓝 (A 1)) ∧
        (∀ k : Fin N, Tendsto (fun n ↦ T n (-coordProj K k)) atTop (𝓝 (A (-coordProj K k)))) ∧
        Tendsto (fun n ↦ T n (sumCoordProjSq K)) atTop (𝓝 (A (sumCoordProjSq K)))) ↔
      Tendsto (fun n ↦ ‖T n 1 - A 1‖) atTop (𝓝 0) ∧
        (∀ k : Fin N, Tendsto (fun n ↦ ‖T n (-coordProj K k) - A (-coordProj K k)‖) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ‖T n (sumCoordProjSq K) - A (sumCoordProjSq K)‖) atTop (𝓝 0) :=
    and_congr tendsto_iff_norm_sub_tendsto_zero
      (and_congr (forall_congr' fun _ ↦ tendsto_iff_norm_sub_tendsto_zero)
        tendsto_iff_norm_sub_tendsto_zero)
  rw [hlhs, hrhs]
  exact forall_tendsto_norm_sub_zero_iff_testSet hK hK_nonneg T A
    hT_wn hT_mono hA_wn hA_mono hA_pos hA_sq

end Theorem1AndRemark1

/-! ### 2. Corollary 1: quantitative estimates on $C([0, 1], \mathbb{R})$ -/

section Corollary1

/-- Univariate Korovkin modulus scale
$\|T(e_2) A(1) - 2 T(-e_1) A(-e_1) + T(1) A(e_2)\|^{1/2}$ attached to operators
$T, A : C([0, 1], \mathbb{R}) \to C([0, 1], \mathbb{R})$, where $e_k(t) = t^k$. -/
noncomputable def korovkinModulusScaleIcc01 (T A : C(I, ℝ) → C(I, ℝ)) : ℝ :=
  ‖T (unitIntervalMonomial 2) * A 1 -
      (2 : ℝ) • (T (-unitIntervalMonomial 1) * A (-unitIntervalMonomial 1)) +
      T 1 * A (unitIntervalMonomial 2)‖ ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2302_04779.korovkinModulusScaleIcc01`. -/
theorem korovkinModulusScaleIcc01_def (T A : C(I, ℝ) → C(I, ℝ)) :
    korovkinModulusScaleIcc01 T A =
      ‖T (unitIntervalMonomial 2) * A 1 -
          (2 : ℝ) • (T (-unitIntervalMonomial 1) * A (-unitIntervalMonomial 1)) +
          T 1 * A (unitIntervalMonomial 2)‖ ^ (1 / 2 : ℝ) := by
  unfold korovkinModulusScaleIcc01
  rfl

/-- Square-root representation of `korovkinModulusScaleIcc01`. -/
theorem korovkinModulusScaleIcc01_eq_sqrt (T A : C(I, ℝ) → C(I, ℝ)) :
    korovkinModulusScaleIcc01 T A =
      √‖T (unitIntervalMonomial 2) * A 1 -
          (2 : ℝ) • (T (-unitIntervalMonomial 1) * A (-unitIntervalMonomial 1)) +
          T 1 * A (unitIntervalMonomial 2)‖ :=
  (Real.sqrt_eq_rpow _).symm

/-- Squaring `korovkinModulusScaleIcc01 T A` recovers the norm of the univariate quadratic test
combination. -/
theorem korovkinModulusScaleIcc01_sq (T A : C(I, ℝ) → C(I, ℝ)) :
    korovkinModulusScaleIcc01 T A ^ 2 =
      ‖T (unitIntervalMonomial 2) * A 1 -
          (2 : ℝ) • (T (-unitIntervalMonomial 1) * A (-unitIntervalMonomial 1)) +
          T 1 * A (unitIntervalMonomial 2)‖ := by
  rw [korovkinModulusScaleIcc01_eq_sqrt, Real.sq_sqrt (norm_nonneg _)]

private def orthantUnitInterval : Set (EuclideanSpace ℝ (Fin 1)) :=
  {y | y 0 ∈ Set.Icc (0 : ℝ) 1}

private noncomputable def unitIntervalIsometryEquiv : I ≃ᵢ orthantUnitInterval where
  toFun x := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (x : ℝ)), x.2⟩
  invFun y := ⟨(y : EuclideanSpace ℝ (Fin 1)) 0, y.2⟩
  left_inv x := Subtype.ext rfl
  right_inv y := Subtype.ext <| PiLp.ext fun i ↦ by fin_cases i; rfl
  isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, Real.dist_eq]
    have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ (x₁ : ℝ)) : EuclideanSpace ℝ (Fin 1)) -
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (x₂ : ℝ))‖ ^ 2 = |(x₁ : ℝ) - x₂| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg ((WithLp.toLp 2 (fun _ : Fin 1 ↦ (x₁ : ℝ)) : EuclideanSpace ℝ (Fin 1)) -
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (x₂ : ℝ))), abs_nonneg ((x₁ : ℝ) - x₂)]

/-- Univariate quantitative nonlinear Korovkin estimate on $C([0, 1], \mathbb{R})$: for weakly
nonlinear monotone operators $T_n, A : C([0, 1], \mathbb{R}) \to C([0, 1], \mathbb{R})$ with
$A(1)(x) > 0$ for all $x \in [0, 1]$,
$\|T_n(f) - A(f)\| \le M \bigl(\|T_n(1) - A(1)\| \|A(f)\| +
(\|T_n(1) A(1)\| + 1) \omega(f, \mu_n)\bigr)$, where $M = \mathrm{korovkinConst}\,A$ and
$\mu_n = \mathrm{korovkinModulusScaleIcc01}(T_n, A)$. -/
theorem norm_sub_le_korovkin_unitInterval
    (T : ℕ → C(I, ℝ) → C(I, ℝ)) (A : C(I, ℝ) → C(I, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (hA_pos : ∀ x : I, 0 < A 1 x) (f : C(I, ℝ)) (n : ℕ) :
    ‖T n f - A f‖ ≤
      korovkinConst A *
        (‖T n 1 - A 1‖ * ‖A f‖ +
          (‖T n 1 * A 1‖ + 1) *
            Metric.modulusOfContinuity f (korovkinModulusScaleIcc01 (T n) A)) := by
  let e := unitIntervalIsometryEquiv
  let φ : C(I, orthantUnitInterval) := ⟨e, e.continuous⟩
  let ψ : C(orthantUnitInterval, I) := ⟨e.symm, e.symm.continuous⟩
  let pull : C(orthantUnitInterval, ℝ) →ₗ[ℝ] C(I, ℝ) :=
    (ContinuousMap.compRightAlgHom ℝ ℝ φ).toLinearMap
  have hpull_mono : Monotone pull := fun g₁ g₂ h x ↦ h (φ x)
  have hpull_unital : IsUnital pull := by ext x; rfl
  have hpull_wn : IsWeaklyNonlinear pull := IsWeaklyNonlinear.of_linearMap pull
  let T' : ℕ → C(orthantUnitInterval, ℝ) → C(I, ℝ) := fun m ↦ T m ∘ pull
  let A' : C(orthantUnitInterval, ℝ) → C(I, ℝ) := A ∘ pull
  have hT'_wn : ∀ m, IsWeaklyNonlinear (T' m) :=
    fun m ↦ (hT_wn m).comp (hT_mono m) hpull_wn hpull_unital
  have hT'_mono : ∀ m, Monotone (T' m) := fun m ↦ (hT_mono m).comp hpull_mono
  have hA'_wn : IsWeaklyNonlinear A' := hA_wn.comp hA_mono hpull_wn hpull_unital
  have hA'_mono : Monotone A' := hA_mono.comp hpull_mono
  have hA'_one : A' 1 = A 1 := by
    change A (pull 1) = A 1
    rw [hpull_unital.map_one]
  have hT'_one : T' n 1 = T n 1 := by
    change T n (pull 1) = T n 1
    rw [hpull_unital.map_one]
  have hA'_pos : ∀ x : I, 0 < A' 1 x := hA'_one ▸ hA_pos
  have hK_comp : IsCompact orthantUnitInterval := by
    have hrng : orthantUnitInterval =
        Set.range (fun x : I ↦ (e x : EuclideanSpace ℝ (Fin 1))) := by
      ext y
      exact ⟨fun hy ↦ ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩,
        by rintro ⟨x, rfl⟩; exact (e x).2⟩
    rw [hrng]
    exact isCompact_range (continuous_subtype_val.comp e.continuous)
  have hK_conv : Convex ℝ orthantUnitInterval := by
    intro u hu v hv a b ha hb hab
    change (a • u + b • v) 0 ∈ Set.Icc (0 : ℝ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact convex_Icc (0 : ℝ) 1 hu hv ha hb hab
  have hK_nonneg : ∀ y ∈ orthantUnitInterval, ∀ k : Fin 1, 0 ≤ y k := by
    intro y hy k
    fin_cases k
    exact hy.1
  let fK : C(orthantUnitInterval, ℝ) := f.comp ψ
  have hpull_fK : pull fK = f := by
    ext x
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  have hpull_neg_proj : pull (-coordProj orthantUnitInterval 0) = -unitIntervalMonomial 1 := by
    ext x
    simp [pull, φ, e, unitIntervalIsometryEquiv]
  have hpull_sq : pull (sumCoordProjSq orthantUnitInterval) = unitIntervalMonomial 2 := by
    ext x
    simp [pull, φ, e, unitIntervalIsometryEquiv]
  have hscale_eq : korovkinModulusScale (T' n) A' = korovkinModulusScaleIcc01 (T n) A := by
    rw [korovkinModulusScale_def, korovkinModulusScaleIcc01_def]
    congr 2
    rw [korovkinQuadExpr_def, Finset.univ_unique, Finset.sum_singleton]
    change T n (pull (sumCoordProjSq orthantUnitInterval)) * A' 1 -
        2 • (A (pull (-coordProj orthantUnitInterval 0)) *
          T n (pull (-coordProj orthantUnitInterval 0))) +
        A (pull (sumCoordProjSq orthantUnitInterval)) * T' n 1 = _
    rw [hpull_sq, hpull_neg_proj, hA'_one, hT'_one,
      mul_comm (A (-unitIntervalMonomial 1)) (T n (-unitIntervalMonomial 1)),
      mul_comm (A (unitIntervalMonomial 2)) (T n 1)]
  have hmod_eq : ∀ δ : ℝ, Metric.modulusOfContinuity fK δ = Metric.modulusOfContinuity f δ := by
    intro δ
    rw [Metric.modulusOfContinuity_apply, Metric.modulusOfContinuity_apply,
      Metric.modulusOfContinuityOn_def, Metric.modulusOfContinuityOn_def]
    congr 1
    ext r
    simp only [mem_image, mem_ofPred_eq, mem_univ, true_and, Prod.exists]
    refine ⟨fun ⟨u, v, huv, hr⟩ ↦ ⟨e.symm u, e.symm v, ?_, hr⟩,
      fun ⟨x, y, hxy, hr⟩ ↦ ⟨e x, e y, ?_, ?_⟩⟩
    · rwa [e.symm.dist_eq]
    · rwa [e.dist_eq]
    · simp only [fK, ψ, ContinuousMap.comp_apply, ContinuousMap.coe_mk, e.symm_apply_apply, hr]
  have hconst_eq : korovkinConst A' = korovkinConst A := by
    rw [korovkinConst_def, korovkinConst_def, hA'_one]
  have hquant := norm_sub_le_korovkin_quantitative hK_comp hK_conv hK_nonneg T' A'
    hT'_wn hT'_mono hA'_wn hA'_mono hA'_pos fK n
  have hT'_fK : T' n fK = T n f := congrArg (T n) hpull_fK
  have hA'_fK : A' fK = A f := congrArg A hpull_fK
  rw [hT'_fK, hA'_fK, hconst_eq, hT'_one, hA'_one, hscale_eq, hmod_eq] at hquant
  exact hquant

/-- Equal-unit specialization of `norm_sub_le_korovkin_unitInterval`: for weakly nonlinear monotone
operators $T_n, A : C([0, 1], \mathbb{R}) \to C([0, 1], \mathbb{R})$ with $A(1)(x) > 0$ on $[0, 1]$
and $T_n(1) = A(1)$,
$\|T_n(f) - A(f)\| \le \mathrm{korovkinConst}\,A \cdot (\|A(1)^2\| + 1)
\omega\bigl(f, \mathrm{korovkinModulusScaleIcc01}(T_n, A)\bigr)$. -/
theorem norm_sub_le_korovkin_unitInterval_of_map_one_eq
    (T : ℕ → C(I, ℝ) → C(I, ℝ)) (A : C(I, ℝ) → C(I, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (hA_pos : ∀ x : I, 0 < A 1 x) {n : ℕ} (h1 : T n 1 = A 1) (f : C(I, ℝ)) :
    ‖T n f - A f‖ ≤
      korovkinConst A * (‖A 1 ^ 2‖ + 1) *
        Metric.modulusOfContinuity f (korovkinModulusScaleIcc01 (T n) A) := by
  have h := norm_sub_le_korovkin_unitInterval T A hT_wn hT_mono hA_wn hA_mono hA_pos f n
  rw [h1, sub_self, norm_zero, zero_mul, zero_add, ← sq] at h
  exact h.trans_eq (by ring)

/-- Unital quantitative nonlinear Korovkin estimate on $C([0, 1], \mathbb{R})$: when $T_n$ and $A$
are weakly nonlinear monotone operators on $C([0, 1], \mathbb{R})$ with $T_n(1) = 1$ and
$A(1) = 1$,
$\|T_n(f) - A(f)\| \le 2 \omega\bigl(f, \mathrm{korovkinModulusScaleIcc01}(T_n, A)\bigr)$. -/
theorem norm_sub_le_two_mul_modulusOfContinuity_unitInterval
    (T : ℕ → C(I, ℝ) → C(I, ℝ)) (A : C(I, ℝ) → C(I, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    {n : ℕ} (hTn1 : IsUnital (T n)) (hA1 : IsUnital A) (f : C(I, ℝ)) :
    ‖T n f - A f‖ ≤
      2 * Metric.modulusOfContinuity f (korovkinModulusScaleIcc01 (T n) A) := by
  have hA_pos : ∀ x : I, 0 < A 1 x := fun x ↦ by
    rw [hA1.map_one]
    exact zero_lt_one
  have h := norm_sub_le_korovkin_unitInterval_of_map_one_eq T A hT_wn hT_mono hA_wn hA_mono
    hA_pos (hTn1.map_one.trans hA1.map_one.symm) f
  rw [korovkinConst_of_isUnital hA1, hA1.map_one, one_pow, norm_one] at h
  linarith

end Corollary1

end Papers.arxiv_2302_04779
