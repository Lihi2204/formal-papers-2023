/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03482.AutomorphismSufficiency
public import Papers.arxiv_2312_03482.BlaschkeCoeffMean
public import Papers.arxiv_2312_03482.OriginFixing

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Necessity of Slowly Oscillating Weights and Automorphism Characterization

This module formalizes Subsection 4.3, Theorem `\label{theo CN T_a
beta SO}`, Proposition `\label{T_a not bounded}`, Theorem `\label{theo CNS for T_a}`, and Theorem
`\label{main theorem completed}` of Pascal Lefèvre, Daniel Li, Hervé Queffélec, and Luis
Rodríguez-Piazza, *Characterization of weighted Hardy spaces on which all composition operators are
bounded* (`arXiv:2312.03482`):

- Matrix column and row Bessel bounds for $C_{T_a}$ ($a \in (-1, 1)$) in the canonical orthonormal
  basis of $H^2(\beta)$ (`Complex.WeightedHardySpace β`), in terms of `discAutPowCoeff a n m`.
- Integration over $a \in [1/2, 2/3]$ against the uniform mean-square lower bound
  `exists_mean_sq_discAutPowCoeff_lower_bound` and the harmonic-arithmetic mean (Cauchy–Schwarz)
  inequality to deduce `(4/5, 5/4)` regularity and hence `Complex.IsSlowlyOscillating β`.
- Failure of disc-automorphism boundedness for every nonzero $a \in \mathbb{D}$ on the bounded,
  weakly decreasing, non-essentially-decreasing weight `weaklyDecreasingNonEDWeight` (and on
  `factorialStepWeight 1`).
- Complete three-way equivalence between single nonzero automorphism boundedness, all-automorphism
  boundedness, and `Complex.IsSlowlyOscillating β` (both for `MapsToWeightedHardy` and for bounded
  linear operator existence, as well as positive sequences with a disc-weight realization).

## Main declarations

- `sum_norm_sq_discAutPowCoeff_mul_weight_le`,
  `sum_norm_sq_discAutPowCoeff_div_weight_le`: matrix column and row Bessel bounds
  for $C_{T_a}$ on `WeightedHardySpace β`.
- `isSlowlyOscillating_of_exists_mapsToWeightedHardy_discAutMap`,
  `isSlowlyOscillating_of_mapsToWeightedHardy_discAutMap`,
  `isSlowlyOscillating_of_exists_clm_discAutMap`: necessity of
  `Complex.IsSlowlyOscillating β` when some nonzero disc automorphism $T_a$ induces a bounded
  composition operator on `WeightedHardySpace β`.
- `not_mapsToWeightedHardy_weaklyDecreasingNonEDWeight_discAutMap`,
  `not_mapsToWeightedHardy_weaklyDecreasingNonEDWeight_discAutMap_ofReal`,
  `exists_isDiscWeight_isWeaklyDecreasing_not_mapsToWeightedHardy_discAutMap`,
  `not_mapsToWeightedHardy_factorialStepWeight_one_discAutMap`: counterexamples
  showing that `weaklyDecreasingNonEDWeight` and `factorialStepWeight 1` fail boundedness of
  $C_{T_a}$ for every nonzero $a \in \mathbb{D}$.
- `discAutMap_bounded_tfae`, `discAutMap_clm_tfae`,
  `exists_mapsToWeightedHardy_discAutMap_iff_forall`,
  `exists_mapsToWeightedHardy_discAutMap_iff_isSlowlyOscillating`,
  `forall_mapsToWeightedHardy_discAutMap_iff_isSlowlyOscillating`,
  `forall_exists_clm_discAutMap_iff_isSlowlyOscillating`,
  `exists_isDiscWeight_forall_mapsToWeightedHardy_discAutMap_iff`,
  `exists_isDiscWeight_exists_mapsToWeightedHardy_discAutMap_iff`: full
  characterization of disc-automorphism invariance on $H^2(\beta)$ via slow oscillation.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{subsec: CN for T_a}`, `\label{eq: column}`:
  `sum_norm_sq_discAutPowCoeff_mul_weight_le`,
  `sum_norm_sq_discAutPowCoeff_div_weight_le`.
- `\label{first piece}`, `\label{second piece2}`: private window-sum and harmonic-mean estimates
  `sum_window_weight_le`, `sum_window_inv_weight_le_left`, `sum_window_inv_weight_le_right`,
  `weight_le_window_avg_left`, `weight_le_window_avg_right` inside the proof of
  `isSlowlyOscillating_of_exists_mapsToWeightedHardy_discAutMap`.
- `\label{theo CN T_a beta SO}`:
  `isSlowlyOscillating_of_exists_mapsToWeightedHardy_discAutMap`,
  `isSlowlyOscillating_of_mapsToWeightedHardy_discAutMap`,
  `isSlowlyOscillating_of_exists_clm_discAutMap`.
- `\label{T_a not bounded}`:
  `not_mapsToWeightedHardy_weaklyDecreasingNonEDWeight_discAutMap`,
  `not_mapsToWeightedHardy_weaklyDecreasingNonEDWeight_discAutMap_ofReal`,
  `exists_isDiscWeight_isWeaklyDecreasing_not_mapsToWeightedHardy_discAutMap`.
- `\label{theo CNS for T_a}`, `\label{main theorem completed}`:
  `discAutMap_bounded_tfae`, `discAutMap_clm_tfae`,
  `exists_mapsToWeightedHardy_discAutMap_iff_forall`,
  `exists_mapsToWeightedHardy_discAutMap_iff_isSlowlyOscillating`,
  `forall_mapsToWeightedHardy_discAutMap_iff_isSlowlyOscillating`,
  `forall_exists_clm_discAutMap_iff_isSlowlyOscillating`,
  `exists_isDiscWeight_forall_mapsToWeightedHardy_discAutMap_iff`,
  `exists_isDiscWeight_exists_mapsToWeightedHardy_discAutMap_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2312_03482

/-! ### Section 1: Matrix Column and Row Bessel Bounds for Disc Automorphisms -/

private lemma finset_sum_norm_inner_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) (S : Finset ℕ) (x : H) :
    ∑ i ∈ S, ‖⟪b i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hsum : HasSum (fun i : ℕ ↦ ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      b.repr_apply_apply] using h
  exact (hsum.summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans_eq hsum.tsum_eq

private lemma inner_hilbertBasis_discAutMap (β : ℕ → ℝ) [IsDiscWeight β] {a : ℝ}
    (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
    (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))) (m n : ℕ) :
    ⟪WeightedHardySpace.hilbertBasis β m,
        WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap
          (WeightedHardySpace.hilbertBasis β n)⟫_ℂ =
      ((Real.sqrt (β m) / Real.sqrt (β n) : ℝ) : ℂ) * discAutPowCoeff a n m := by
  rw [WeightedHardySpace.inner_hilbertBasis_compositionCLM,
    discAutPowCoeff_eq_iteratedDeriv_conj a n m]
  simp only [Complex.ofReal_div]
  congr 2

private lemma norm_sq_inner_hilbertBasis_discAutMap (β : ℕ → ℝ) [IsDiscWeight β] {a : ℝ}
    (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
    (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))) (m n : ℕ) :
    ‖⟪WeightedHardySpace.hilbertBasis β m,
        WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap
          (WeightedHardySpace.hilbertBasis β n)⟫_ℂ‖ ^ 2 =
      ‖discAutPowCoeff a n m‖ ^ 2 * β m / β n := by
  rw [inner_hilbertBasis_discAutMap β ha hmap m n, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (IsDiscWeight.nonneg m),
    Real.sq_sqrt (IsDiscWeight.nonneg n)]
  ring

/-- Matrix column Bessel bound: for every real $a \in (-1, 1)$ inducing
a bounded composition operator $C_{T_a}$ on `WeightedHardySpace β`, every $n \in \mathbb{N}$, and
every finite index set $S \subseteq \mathbb{N}$,
$\sum_{m \in S} |\widehat{T_a^n}(m)|^2 \beta_m \le \|C_{T_a}\|^2 \beta_n$. -/
theorem sum_norm_sq_discAutPowCoeff_mul_weight_le (β : ℕ → ℝ) [IsDiscWeight β] {a : ℝ}
    (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
    (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))) (n : ℕ) (S : Finset ℕ) :
    ∑ m ∈ S, ‖discAutPowCoeff a n m‖ ^ 2 * β m ≤
      ‖WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap‖ ^ 2 * β n := by
  let hself := isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)
  let T := WeightedHardySpace.compositionCLM β hself hmap
  let b := WeightedHardySpace.hilbertBasis β
  have hbes := finset_sum_norm_inner_sq_le b S (T (b n))
  have hnorm_le : ‖T (b n)‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    have h1 : ‖T (b n)‖ ≤ ‖T‖ := by
      simpa [(b.orthonormal).1 n] using T.le_opNorm (b n)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsum_le : (∑ m ∈ S, ‖discAutPowCoeff a n m‖ ^ 2 * β m) / β n ≤ ‖T‖ ^ 2 := by
    calc
      (∑ m ∈ S, ‖discAutPowCoeff a n m‖ ^ 2 * β m) / β n
          = ∑ m ∈ S, ‖discAutPowCoeff a n m‖ ^ 2 * β m / β n := Finset.sum_div _ _ _
      _ = ∑ m ∈ S, ‖⟪b m, T (b n)⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ (norm_sq_inner_hilbertBasis_discAutMap β ha hmap m n).symm
      _ ≤ ‖T (b n)‖ ^ 2 := hbes
      _ ≤ ‖T‖ ^ 2 := hnorm_le
  exact (div_le_iff₀ (IsDiscWeight.pos n)).mp hsum_le

/-- Matrix row Bessel bound: for every real $a \in (-1, 1)$ inducing a
bounded composition operator $C_{T_a}$ on `WeightedHardySpace β`, every $m \in \mathbb{N}$, and
every finite index set $S \subseteq \mathbb{N}$,
$\sum_{n \in S} |\widehat{T_a^n}(m)|^2 / \beta_n \le \|C_{T_a}\|^2 / \beta_m$. -/
theorem sum_norm_sq_discAutPowCoeff_div_weight_le (β : ℕ → ℝ) [IsDiscWeight β] {a : ℝ}
    (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
    (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))) (m : ℕ) (S : Finset ℕ) :
    ∑ n ∈ S, ‖discAutPowCoeff a n m‖ ^ 2 / β n ≤
      ‖WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap‖ ^ 2 / β m := by
  let hself := isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)
  let T := WeightedHardySpace.compositionCLM β hself hmap
  let b := WeightedHardySpace.hilbertBasis β
  have hbes := finset_sum_norm_inner_sq_le b S (T.adjoint (b m))
  have hnorm_le : ‖T.adjoint (b m)‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    have h1 : ‖T.adjoint (b m)‖ ≤ ‖T‖ := by
      simpa [(b.orthonormal).1 m, ContinuousLinearMap.adjoint.norm_map] using
        T.adjoint.le_opNorm (b m)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsum_le : β m * (∑ n ∈ S, ‖discAutPowCoeff a n m‖ ^ 2 / β n) ≤ ‖T‖ ^ 2 := by
    calc
      β m * (∑ n ∈ S, ‖discAutPowCoeff a n m‖ ^ 2 / β n)
          = ∑ n ∈ S, ‖discAutPowCoeff a n m‖ ^ 2 * β m / β n := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ = ∑ n ∈ S, ‖⟪b m, T (b n)⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun n _ ↦ (norm_sq_inner_hilbertBasis_discAutMap β ha hmap m n).symm
      _ = ∑ n ∈ S, ‖⟪b n, T.adjoint (b m)⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
      _ ≤ ‖T.adjoint (b m)‖ ^ 2 := hbes
      _ ≤ ‖T‖ ^ 2 := hnorm_le
  exact (le_div_iff₀ (IsDiscWeight.pos m)).mpr (by linarith)

/-! ### Section 2: Continuity, Interval Integration, and Necessity of Slow Oscillation -/

private lemma continuous_poissonNegKernel_right {a : ℝ} (ha : |a| < 1) :
    Continuous (poissonNegKernel a) := by
  simp only [funext (poissonNegKernel_def a)]
  exact continuous_const.div (by fun_prop) fun x ↦
    (poissonDenom_pos_of_abs_lt_one ha x).ne'

private lemma continuousAt_poissonPhase_left {a₀ : ℝ}
    (ha₀ : a₀ ∈ Set.Ioo (2 / 5 : ℝ) (4 / 5)) (x : ℝ) :
    ContinuousAt (fun a : ℝ ↦ poissonPhase a x) a₀ := by
  simp_rw [poissonPhase_def]
  have hnhd : Set.Ioo (2 / 5 : ℝ) (4 / 5) ∈ 𝓝 a₀ := isOpen_Ioo.mem_nhds ha₀
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ (25 : ℝ))
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hnhd] with a ha
    have habs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    exact (continuous_poissonNegKernel_right habs).aestronglyMeasurable
  · filter_upwards [hnhd] with a ha
    refine Eventually.of_forall fun t _ ↦ ?_
    rw [poissonNegKernel_def, Real.norm_eq_abs, abs_div]
    have hD_ge : (1 / 25 : ℝ) ≤ 1 + 2 * a * Real.cos t + a ^ 2 := by
      have h1 := one_sub_abs_sq_le_poissonDenom (a := a) t
      rw [abs_of_pos (by linarith [ha.1] : 0 < a)] at h1; nlinarith [ha.2]
    have hnum_le : |1 - a ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by nlinarith [ha.1, ha.2] : 0 ≤ 1 - a ^ 2)]; nlinarith [ha.1]
    rw [abs_of_pos (by linarith : 0 < 1 + 2 * a * Real.cos t + a ^ 2), div_le_iff₀ (by linarith)]
    linarith
  · refine Eventually.of_forall fun t _ ↦ ?_
    simp_rw [poissonNegKernel_def]
    have habs₀ : |a₀| < 1 := abs_lt.mpr ⟨by linarith [ha₀.1], by linarith [ha₀.2]⟩
    exact (continuousAt_const.sub (continuousAt_id.pow 2)).div
      ((continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul
        continuousAt_const)).add (continuousAt_id.pow 2))
      (poissonDenom_pos_of_abs_lt_one habs₀ t).ne'

private lemma continuous_poissonPhase_right {a : ℝ} (ha : |a| < 1) :
    Continuous (poissonPhase a) := by
  simp only [funext (poissonPhase_def a)]
  exact intervalIntegral.continuous_primitive (fun x y ↦
    (continuous_poissonNegKernel_right ha).intervalIntegrable x y) 0

private lemma intervalIntegrable_norm_sq_discAutPowCoeff (n m : ℕ) :
    IntervalIntegrable (fun a ↦ ‖discAutPowCoeff a n m‖ ^ 2) volume (1 / 2) (2 / 3) := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by norm_num)]
  refine ContinuousOn.congr ?_
    (fun a ha ↦ norm_sq_discAutPowCoeff_eq (admissibleA_subset_Ioo ha) n m)
  have hcont_int : ContinuousOn (fun a : ℝ ↦ ∫ x in (0 : ℝ)..Real.pi,
      Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ)))
      (Set.Icc (1 / 2) (2 / 3)) := fun a₀ ha₀ ↦ by
    have hnhd : Set.Ioo (2 / 5 : ℝ) (4 / 5) ∈ 𝓝 a₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith [ha₀.1], by linarith [ha₀.2]⟩
    refine (intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ (1 : ℝ))
      ?_ ?_ intervalIntegrable_const ?_).continuousWithinAt
    · filter_upwards [hnhd] with a ha
      have habs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul (continuous_poissonPhase_right habs)).sub
          (continuous_const.mul continuous_id))))).aestronglyMeasurable
    · filter_upwards [hnhd] with a _
      exact Eventually.of_forall fun x _ ↦ by rw [Complex.norm_exp_I_mul_ofReal]
    · exact Eventually.of_forall fun x _ ↦ (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_id))).continuousAt.comp
        ((continuousAt_const.mul (continuousAt_poissonPhase_left ⟨by linarith [ha₀.1],
          by linarith [ha₀.2]⟩ x)).sub continuousAt_const)
  exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hcont_int)).pow 2

private lemma intervalIntegrable_finsetSum_mul (S : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k ∈ S, IntervalIntegrable (f k) volume (1 / 2) (2 / 3)) :
    IntervalIntegrable (fun a ↦ ∑ k ∈ S, f k a) volume (1 / 2) (2 / 3) := by
  have heq : (fun a ↦ ∑ k ∈ S, f k a) = ∑ k ∈ S, f k :=
    funext fun a ↦ (Finset.sum_apply a S f).symm
  rw [heq]
  exact IntervalIntegrable.sum S hf

private lemma ofReal_mem_ball_of_admissibleA {a : ℝ} (ha : a ∈ admissibleA) :
    (a : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_admissibleA_iff] at ha
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

private lemma intervalIntegral_le_div_six {f : ℝ → ℝ} (C : ℝ)
    (hf : IntervalIntegrable f volume (1 / 2) (2 / 3))
    (hbd : ∀ a ∈ admissibleA, f a ≤ C) :
    (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), f a) ≤ C / 6 := by
  have hmono := intervalIntegral.integral_mono_on (a := (1 / 2 : ℝ)) (b := 2 / 3)
    (by norm_num) hf (intervalIntegrable_const (c := C)) (fun a ha ↦ hbd a ha)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact hmono.trans_eq (by ring)

private lemma integral_sum_row_le {β : ℕ → ℝ} [IsDiscWeight β] {M : ℝ}
    (hbd : ∀ {a : ℝ}, a ∈ admissibleA → ∀ (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
      (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))),
      ‖WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap‖ ≤ M)
    (hall : ∀ b ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap b))
    (m : ℕ) (S : Finset ℕ) :
    (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ∑ k ∈ S, ‖discAutPowCoeff a k m‖ ^ 2 / β k) ≤
      (M ^ 2 / 6) / β m := by
  have hint_sum : IntervalIntegrable (fun a ↦ ∑ k ∈ S, ‖discAutPowCoeff a k m‖ ^ 2 / β k)
      volume (1 / 2) (2 / 3) :=
    intervalIntegrable_finsetSum_mul S (fun k a ↦ ‖discAutPowCoeff a k m‖ ^ 2 / β k)
      fun k _ ↦ (intervalIntegrable_norm_sq_discAutPowCoeff k m).div_const (β k)
  refine (intervalIntegral_le_div_six (M ^ 2 / β m) hint_sum fun a ha_adm ↦ ?_).trans_eq
    (by ring)
  have ha_ball := ofReal_mem_ball_of_admissibleA ha_adm
  have hmap := hall (a : ℂ) ha_ball
  have hrow := sum_norm_sq_discAutPowCoeff_div_weight_le β ha_ball hmap m S
  have hT := hbd ha_adm ha_ball hmap
  exact hrow.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hT 2) (IsDiscWeight.nonneg m))

private lemma sum_window_weight_le {β : ℕ → ℝ} [IsDiscWeight β] {M δ : ℝ} {n₀ : ℕ}
    (_hδ : 0 < δ)
    (hbd : ∀ {a : ℝ}, a ∈ admissibleA → ∀ (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
      (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))),
      ‖WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap‖ ≤ M)
    (hall : ∀ b ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap b))
    (hmean : ∀ {n m : ℕ}, n₀ ≤ n → (4 / 5 : ℝ) * (n : ℝ) ≤ (m : ℝ) →
      (m : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) →
      δ / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n m‖ ^ 2)
    {n : ℕ} (hn₀ : n₀ ≤ n) (_hn₁ : 1 ≤ n) :
    let S := Finset.Icc (Nat.ceil ((4 / 5 : ℝ) * (n : ℝ))) (Nat.floor ((5 / 4 : ℝ) * (n : ℝ)))
    (δ / (n : ℝ)) * ∑ j ∈ S, β j ≤ (M ^ 2 / 6) * β n := by
  intro S
  have hS_mem : ∀ j ∈ S, (4 / 5 : ℝ) * (n : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨Nat.ceil_le.mp hj.1, (Nat.le_floor_iff (by positivity)).mp hj.2⟩
  have h1 : (δ / (n : ℝ)) * ∑ j ∈ S, β j ≤
      ∑ j ∈ S, (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n j‖ ^ 2) * β j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_bounds := hS_mem j hj
    exact mul_le_mul_of_nonneg_right (hmean hn₀ hj_bounds.1 hj_bounds.2) (IsDiscWeight.nonneg j)
  have h2 : ∑ j ∈ S, (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n j‖ ^ 2) * β j =
      ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ∑ j ∈ S, ‖discAutPowCoeff a n j‖ ^ 2 * β j := by
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (intervalIntegrable_norm_sq_discAutPowCoeff n j).mul_const (β j)]
    refine Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_mul_const _ _).symm
  have hint_sum : IntervalIntegrable (fun a ↦ ∑ j ∈ S, ‖discAutPowCoeff a n j‖ ^ 2 * β j)
      volume (1 / 2) (2 / 3) :=
    intervalIntegrable_finsetSum_mul S (fun j a ↦ ‖discAutPowCoeff a n j‖ ^ 2 * β j)
      fun j _ ↦ (intervalIntegrable_norm_sq_discAutPowCoeff n j).mul_const (β j)
  have h3 : (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ∑ j ∈ S, ‖discAutPowCoeff a n j‖ ^ 2 * β j) ≤
      (M ^ 2 / 6) * β n := by
    refine (intervalIntegral_le_div_six (M ^ 2 * β n) hint_sum fun a ha_adm ↦ ?_).trans_eq
      (by ring)
    have ha_ball := ofReal_mem_ball_of_admissibleA ha_adm
    have hmap := hall (a : ℂ) ha_ball
    have hcol := sum_norm_sq_discAutPowCoeff_mul_weight_le β ha_ball hmap n S
    have hT := hbd ha_adm ha_ball hmap
    exact hcol.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hT 2) (IsDiscWeight.nonneg n))
  exact h1.trans (h2 ▸ h3)

private lemma sum_window_inv_weight_le_left {β : ℕ → ℝ} [IsDiscWeight β] {M δ : ℝ} {n₀ : ℕ}
    (hδ : 0 < δ)
    (hbd : ∀ {a : ℝ}, a ∈ admissibleA → ∀ (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
      (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))),
      ‖WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap‖ ≤ M)
    (hall : ∀ b ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap b))
    (hmean : ∀ {n m : ℕ}, n₀ ≤ n → (4 / 5 : ℝ) * (n : ℝ) ≤ (m : ℝ) →
      (m : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) →
      δ / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n m‖ ^ 2)
    {m : ℕ} (hm₀ : 2 * n₀ ≤ m) (hm₁ : 1 ≤ m) :
    let S := Finset.Icc (Nat.ceil ((4 / 5 : ℝ) * (m : ℝ))) m
    (δ / (m : ℝ)) * ∑ k ∈ S, (β k)⁻¹ ≤ (5 * M ^ 2 / 24) / β m := by
  intro S
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm₁
  have h1 : (δ / (m : ℝ)) * ∑ k ∈ S, (β k)⁻¹ ≤
      ∑ k ∈ S, (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a k m‖ ^ 2) / β k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_lo : (4 / 5 : ℝ) * (m : ℝ) ≤ (k : ℝ) := Nat.ceil_le.mp hk.1
    have hk_hi : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk.2
    have hk_n0 : n₀ ≤ k := by
      have : (n₀ : ℝ) ≤ (k : ℝ) := by
        have hm_r : (2 * n₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₀
        linarith
      exact Nat.cast_le.mp this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hm_int := @hmean k m hk_n0 (by linarith) (by linarith)
    have hdk : δ / (m : ℝ) ≤ δ / (k : ℝ) := div_le_div_of_nonneg_left hδ.le hk_pos hk_hi
    rw [← div_eq_mul_inv, div_eq_mul_inv (∫ _ in _.._, _), div_eq_mul_inv (δ / (m : ℝ))]
    exact mul_le_mul_of_nonneg_right (hdk.trans hm_int) (inv_nonneg.mpr (IsDiscWeight.nonneg k))
  have h2 : ∑ k ∈ S, (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a k m‖ ^ 2) / β k =
      ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ∑ k ∈ S, ‖discAutPowCoeff a k m‖ ^ 2 / β k := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_norm_sq_discAutPowCoeff k m).div_const (β k)]
    refine Finset.sum_congr rfl fun k _ ↦ (intervalIntegral.integral_div _ _).symm
  have h3 := integral_sum_row_le hbd hall m S
  have h4 : (M ^ 2 / 6) / β m ≤ (5 * M ^ 2 / 24) / β m :=
    div_le_div_of_nonneg_right (by linarith [sq_nonneg M]) (IsDiscWeight.nonneg m)
  exact h1.trans ((h2 ▸ h3).trans h4)

private lemma sum_window_inv_weight_le_right {β : ℕ → ℝ} [IsDiscWeight β] {M δ : ℝ} {n₀ : ℕ}
    (hδ : 0 < δ)
    (hbd : ∀ {a : ℝ}, a ∈ admissibleA → ∀ (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
      (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))),
      ‖WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap‖ ≤ M)
    (hall : ∀ b ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap b))
    (hmean : ∀ {n m : ℕ}, n₀ ≤ n → (4 / 5 : ℝ) * (n : ℝ) ≤ (m : ℝ) →
      (m : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) →
      δ / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n m‖ ^ 2)
    {m : ℕ} (hm₀ : 2 * n₀ ≤ m) (hm₁ : 1 ≤ m) :
    let S := Finset.Icc m (Nat.floor ((5 / 4 : ℝ) * (m : ℝ)))
    (δ / (m : ℝ)) * ∑ k ∈ S, (β k)⁻¹ ≤ (5 * M ^ 2 / 24) / β m := by
  intro S
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm₁
  have h1 : (4 / 5 : ℝ) * ((δ / (m : ℝ)) * ∑ k ∈ S, (β k)⁻¹) ≤
      ∑ k ∈ S, (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a k m‖ ^ 2) / β k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_lo : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk.1
    have hk_hi : (k : ℝ) ≤ (5 / 4 : ℝ) * (m : ℝ) := (Nat.le_floor_iff (by positivity)).mp hk.2
    have hk_n0 : n₀ ≤ k := le_trans (by omega) hk.1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hm_int := @hmean k m hk_n0 (by linarith) (by linarith)
    have hdk : (4 / 5 : ℝ) * (δ / (m : ℝ)) ≤ δ / (k : ℝ) := by
      have h_eq : (4 / 5 : ℝ) * (δ / (m : ℝ)) = δ / ((5 / 4 : ℝ) * (m : ℝ)) := by ring
      rw [h_eq]
      exact div_le_div_of_nonneg_left hδ.le hk_pos hk_hi
    rw [div_eq_mul_inv (∫ _ in _.._, _)]
    calc
      (4 / 5 : ℝ) * (δ / (m : ℝ) * (β k)⁻¹)
          = ((4 / 5 : ℝ) * (δ / (m : ℝ))) * (β k)⁻¹ := by ring
      _ ≤ (δ / (k : ℝ)) * (β k)⁻¹ :=
          mul_le_mul_of_nonneg_right hdk (inv_nonneg.mpr (IsDiscWeight.nonneg k))
      _ ≤ (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a k m‖ ^ 2) * (β k)⁻¹ :=
          mul_le_mul_of_nonneg_right hm_int (inv_nonneg.mpr (IsDiscWeight.nonneg k))
  have h2 : ∑ k ∈ S, (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a k m‖ ^ 2) / β k =
      ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ∑ k ∈ S, ‖discAutPowCoeff a k m‖ ^ 2 / β k := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_norm_sq_discAutPowCoeff k m).div_const (β k)]
    refine Finset.sum_congr rfl fun k _ ↦ (intervalIntegral.integral_div _ _).symm
  have h3 := integral_sum_row_le hbd hall m S
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3)) (by norm_num : (0 : ℝ) ≤ 5 / 4)
  exact (h4.trans_eq' (by ring)).trans_eq (by ring)

private lemma harmonic_mean_window_bound {β : ℕ → ℝ} [IsDiscWeight β] {S : Finset ℕ}
    {c δ M : ℝ} {m : ℕ} (hc : 0 < c) (hδ : 0 < δ) (hm : 1 ≤ m)
    (hcard : c * (m : ℝ) ≤ (S.card : ℝ))
    (hinv : (δ / (m : ℝ)) * ∑ k ∈ S, (β k)⁻¹ ≤ (5 * M ^ 2 / 24) / β m) :
    β m ≤ ((5 / 24) / (c ^ 2 * δ)) * (M ^ 2 / (m : ℝ)) * ∑ k ∈ S, β k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hβm_pos : 0 < β m := IsDiscWeight.pos m
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun k ↦ Real.sqrt (β k)) (fun k ↦ (Real.sqrt (β k))⁻¹)
  have h1 : (S.card : ℝ) ^ 2 ≤ (∑ k ∈ S, β k) * (∑ k ∈ S, (β k)⁻¹) := by
    have hprod1 : ∑ k ∈ S, Real.sqrt (β k) * (Real.sqrt (β k))⁻¹ = (S.card : ℝ) := by
      calc
        ∑ k ∈ S, Real.sqrt (β k) * (Real.sqrt (β k))⁻¹
            = ∑ _k ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦
              mul_inv_cancel₀ (Real.sqrt_pos.mpr (IsDiscWeight.pos k)).ne'
        _ = (S.card : ℝ) := by simp
    have hprod2 : ∑ k ∈ S, (Real.sqrt (β k)) ^ 2 = ∑ k ∈ S, β k :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (IsDiscWeight.nonneg k)
    have hprod3 : ∑ k ∈ S, ((Real.sqrt (β k))⁻¹) ^ 2 = ∑ k ∈ S, (β k)⁻¹ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [inv_pow, Real.sq_sqrt (IsDiscWeight.nonneg k)]
    rwa [hprod1, hprod2, hprod3] at hcs
  have hsum_nn : 0 ≤ ∑ k ∈ S, β k := Finset.sum_nonneg fun k _ ↦ IsDiscWeight.nonneg k
  have hchain : c ^ 2 * δ * (m : ℝ) * β m ≤ (5 * M ^ 2 / 24) * ∑ k ∈ S, β k := by
    calc
      c ^ 2 * δ * (m : ℝ) * β m
          = (δ / (m : ℝ)) * (c * (m : ℝ)) ^ 2 * β m := by field_simp [hm_pos.ne']
      _ ≤ (δ / (m : ℝ)) * (S.card : ℝ) ^ 2 * β m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard 2) (by positivity))
            hβm_pos.le
      _ ≤ (δ / (m : ℝ)) * ((∑ k ∈ S, β k) * ∑ k ∈ S, (β k)⁻¹) * β m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hβm_pos.le
      _ = (∑ k ∈ S, β k) * ((δ / (m : ℝ)) * ∑ k ∈ S, (β k)⁻¹) * β m := by ring
      _ ≤ (∑ k ∈ S, β k) * ((5 * M ^ 2 / 24) / β m) * β m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hsum_nn) hβm_pos.le
      _ = (5 * M ^ 2 / 24) * ∑ k ∈ S, β k := by field_simp [hβm_pos.ne']
  have hden_pos : 0 < c ^ 2 * δ * (m : ℝ) := by positivity
  have hdiv : β m ≤ (5 * M ^ 2 / 24 * ∑ k ∈ S, β k) / (c ^ 2 * δ * (m : ℝ)) :=
    (le_div_iff₀ hden_pos).mpr (by linarith [hchain])
  refine hdiv.trans_eq ?_
  field_simp [hc.ne', hδ.ne', hm_pos.ne']

private lemma weight_le_window_avg_left {β : ℕ → ℝ} [IsDiscWeight β] {M δ : ℝ} {n₀ : ℕ}
    (hδ : 0 < δ)
    (hbd : ∀ {a : ℝ}, a ∈ admissibleA → ∀ (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
      (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))),
      ‖WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap‖ ≤ M)
    (hall : ∀ b ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap b))
    (hmean : ∀ {n m : ℕ}, n₀ ≤ n → (4 / 5 : ℝ) * (n : ℝ) ≤ (m : ℝ) →
      (m : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) →
      δ / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n m‖ ^ 2)
    {m : ℕ} (hm₀ : 2 * n₀ ≤ m) (hm₁ : 1 ≤ m) :
    let S := Finset.Icc (Nat.ceil ((4 / 5 : ℝ) * (m : ℝ))) m
    β m ≤ (125 / (24 * δ)) * (M ^ 2 / (m : ℝ)) * ∑ k ∈ S, β k := by
  intro S
  have hceil_le : Nat.ceil ((4 / 5 : ℝ) * (m : ℝ)) ≤ m :=
    Nat.ceil_le.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hceil_lt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (4 / 5 : ℝ) * (m : ℝ))
  have hcard : (1 / 5 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) := by
    have hc_eq : S.card = m + 1 - Nat.ceil ((4 / 5 : ℝ) * (m : ℝ)) := by simp [S]
    rw [hc_eq, Nat.cast_sub (le_trans hceil_le (Nat.le_succ m)), Nat.succ_eq_add_one,
      Nat.cast_add, Nat.cast_one]
    linarith
  have hhm := harmonic_mean_window_bound (by norm_num : (0 : ℝ) < 1 / 5) hδ hm₁ hcard
    (sum_window_inv_weight_le_left hδ hbd hall hmean hm₀ hm₁)
  exact hhm.trans_eq (by ring)

private lemma weight_le_window_avg_right {β : ℕ → ℝ} [IsDiscWeight β] {M δ : ℝ} {n₀ : ℕ}
    (hδ : 0 < δ)
    (hbd : ∀ {a : ℝ}, a ∈ admissibleA → ∀ (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
      (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))),
      ‖WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap‖ ≤ M)
    (hall : ∀ b ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap b))
    (hmean : ∀ {n m : ℕ}, n₀ ≤ n → (4 / 5 : ℝ) * (n : ℝ) ≤ (m : ℝ) →
      (m : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) →
      δ / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n m‖ ^ 2)
    {m : ℕ} (hm₀ : 2 * n₀ ≤ m) (hm₁ : 1 ≤ m) :
    let S := Finset.Icc m (Nat.floor ((5 / 4 : ℝ) * (m : ℝ)))
    β m ≤ (10 / (3 * δ)) * (M ^ 2 / (m : ℝ)) * ∑ k ∈ S, β k := by
  intro S
  have hm_le_fl : m ≤ Nat.floor ((5 / 4 : ℝ) * (m : ℝ)) :=
    (Nat.le_floor_iff (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hfl_lt := Nat.lt_floor_add_one ((5 / 4 : ℝ) * (m : ℝ))
  have hcard : (1 / 4 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) := by
    have hc_eq : S.card = Nat.floor ((5 / 4 : ℝ) * (m : ℝ)) + 1 - m := by simp [S]
    rw [hc_eq, Nat.cast_sub (le_trans hm_le_fl (Nat.le_succ _)), Nat.succ_eq_add_one,
      Nat.cast_add, Nat.cast_one]
    linarith
  have hhm := harmonic_mean_window_bound (by norm_num : (0 : ℝ) < 1 / 4) hδ hm₁ hcard
    (sum_window_inv_weight_le_right hδ hbd hall hmean hm₀ hm₁)
  exact hhm.trans_eq (by ring)

private lemma isSlowlyOscillating_of_eventually_four_fifths_five_fourths {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < β n)
    (hasymp : ∃ N : ℕ, ∃ C > (0 : ℝ), ∀ m n : ℕ, N ≤ n → N ≤ m →
      (4 / 5 : ℝ) * (n : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) → β m ≤ C * β n) :
    IsSlowlyOscillating β := by
  obtain ⟨N, C₀, hC₀, hstep⟩ := hasymp
  let C₁ : ℝ := max C₀ 2
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₁_gt : 1 < C₁ := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hstep₁ : ∀ u v : ℕ, N ≤ u → u ≤ v → 4 * v ≤ 5 * u →
      β v ≤ C₁ * β u ∧ β u ≤ C₁ * β v := fun u v hu huv h45 ↦ by
    have h_uv : (u : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr huv
    have h_45 : (4 : ℝ) * (v : ℝ) ≤ 5 * (u : ℝ) := by exact_mod_cast h45
    exact ⟨(hstep v u hu (hu.trans huv) (by linarith) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos u).le),
      (hstep u v (hu.trans huv) hu (by linarith) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos v).le)⟩
  let M : ℕ := max N 10
  have hlarge : ∀ k m : ℕ, M ≤ k → k ≤ m → m ≤ 2 * k →
      β m ≤ C₁ ^ 4 * β k ∧ β k ≤ C₁ ^ 4 * β m := fun k m hk hkm hm2k ↦ by
    have hkN : N ≤ k := (le_max_left N 10).trans hk
    have hk10 : 10 ≤ k := (le_max_right N 10).trans hk
    let u₁ : ℕ := min m (k + k / 4)
    let u₂ : ℕ := min m (u₁ + u₁ / 4)
    let u₃ : ℕ := min m (u₂ + u₂ / 4)
    let u₄ : ℕ := min m (u₃ + u₃ / 4)
    have hs₁ := hstep₁ k u₁ hkN (by omega) (by omega)
    have hs₂ := hstep₁ u₁ u₂ (hkN.trans (by omega)) (by omega) (by omega)
    have hs₃ := hstep₁ u₂ u₃ (hkN.trans (by omega)) (by omega) (by omega)
    have hs₄ := hstep₁ u₃ u₄ (hkN.trans (by omega)) (by omega) (by omega)
    rw [show u₄ = m by omega] at hs₄
    refine ⟨?_, ?_⟩ <;> nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2, hs₃.1, hs₃.2, hs₄.1, hs₄.2,
      pow_pos hC₁_pos 2, pow_pos hC₁_pos 3]
  let S : Finset ℕ := Finset.Iic (2 * M)
  have hS_ne : S.Nonempty := ⟨0, by simp [S]⟩
  let Bmax : ℝ := S.sup' hS_ne β
  let Bmin : ℝ := S.inf' hS_ne β
  have hBmin_pos : 0 < Bmin := (Finset.lt_inf'_iff hS_ne).mpr fun j _ ↦ hpos j
  let C : ℝ := max (C₁ ^ 4) (Bmax / Bmin)
  rw [isSlowlyOscillating_iff_exists_le_mul hpos]
  refine ⟨C, lt_of_lt_of_le (one_lt_pow₀ hC₁_gt (by norm_num)) (le_max_left _ _),
    fun m n h1 h2 ↦ ?_⟩
  have hm2n : m ≤ 2 * n := Nat.cast_le.mp (by simpa using h2 : (m : ℝ) ≤ ((2 * n : ℕ) : ℝ))
  have hn2m : n ≤ 2 * m := Nat.cast_le.mp (by push_cast; linarith : (n : ℝ) ≤ ((2 * m : ℕ) : ℝ))
  by_cases hmin : M ≤ min m n
  · rcases le_total n m with hnm | hmn
    · exact ((hlarge n m (le_min_iff.mp hmin).2 hnm hm2n).1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos n).le)
    · exact ((hlarge m n (le_min_iff.mp hmin).1 hmn hn2m).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos n).le)
  · have hβm : β m ≤ Bmax := Finset.le_sup' β (Finset.mem_Iic.mpr (by omega))
    have hβn : Bmin ≤ β n := Finset.inf'_le β (Finset.mem_Iic.mpr (by omega))
    calc
      β m ≤ (Bmax / Bmin) * Bmin := by rw [div_mul_cancel₀ Bmax hBmin_pos.ne']; exact hβm
      _ ≤ (Bmax / Bmin) * β n :=
        mul_le_mul_of_nonneg_left hβn (div_nonneg ((hpos m).le.trans hβm) hBmin_pos.le)
      _ ≤ C * β n := mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos n).le

/-- If `β` is a positive disc weight and there exists at least one nonzero $a \in \mathbb{D}$ such
that $T_a$ maps `WeightedHardySpace β` into itself (equivalently induces a bounded composition
operator $C_{T_a}$ on $H^2(\beta)$), then `β` is slowly oscillating. -/
theorem isSlowlyOscillating_of_exists_mapsToWeightedHardy_discAutMap {β : ℕ → ℝ} [IsDiscWeight β]
    (hex : ∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ MapsToWeightedHardy β (discAutMap a)) :
    IsSlowlyOscillating β := by
  have hall := forall_mapsToWeightedHardy_discAutMap_of_ne_zero hex
  have hK_cpt : IsCompact ((Complex.ofReal) '' admissibleA) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hK_sub : (Complex.ofReal) '' admissibleA ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨a, ha, rfl⟩; exact ofReal_mem_ball_of_admissibleA ha
  obtain ⟨M, hM_pos, hM_bd⟩ := exists_uniform_norm_bound_discAutMap_of_isCompact hex hK_cpt hK_sub
  have hbd : ∀ {a : ℝ}, a ∈ admissibleA → ∀ (ha : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1)
      (hmap : MapsToWeightedHardy β (discAutMap (a : ℂ))),
      ‖WeightedHardySpace.compositionCLM β
          (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)) hmap‖ ≤ M :=
    fun {a} ha_adm ha_ball hmap ↦ hM_bd (a : ℂ) ⟨a, ha_adm, rfl⟩ ha_ball hmap
  obtain ⟨δ, hδ_mem, n₀, hmean⟩ := exists_mean_sq_discAutPowCoeff_lower_bound
  have hδ : 0 < δ := hδ_mem.1
  let N : ℕ := max (2 * n₀) 1
  let C : ℝ := (125 / (24 * δ)) * M ^ 2 * (M ^ 2 / (6 * δ))
  have hC_pos : 0 < C := by positivity
  refine isSlowlyOscillating_of_eventually_four_fifths_five_fourths IsDiscWeight.pos
    ⟨N, C, hC_pos, fun m n hnN hmN h45 h54 ↦ ?_⟩
  have hn0 : n₀ ≤ n := le_trans (by omega : n₀ ≤ 2 * n₀) (le_trans (le_max_left _ _) hnN)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnN
  have hm0 : 2 * n₀ ≤ m := le_trans (le_max_left _ _) hmN
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hmN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let Sn := Finset.Icc (Nat.ceil ((4 / 5 : ℝ) * (n : ℝ))) (Nat.floor ((5 / 4 : ℝ) * (n : ℝ)))
  have hfirst_raw := sum_window_weight_le hδ hbd hall hmean hn0 hn1
  have hfirst : (1 / (n : ℝ)) * ∑ j ∈ Sn, β j ≤ (M ^ 2 / (6 * δ)) * β n := by
    change (δ / (n : ℝ)) * ∑ j ∈ Sn, β j ≤ (M ^ 2 / 6) * β n at hfirst_raw
    have hdiv := div_le_div_of_nonneg_right hfirst_raw hδ.le
    calc
      (1 / (n : ℝ)) * ∑ j ∈ Sn, β j = ((δ / (n : ℝ)) * ∑ j ∈ Sn, β j) / δ := by
        field_simp [hn_pos.ne', hδ.ne']
      _ ≤ ((M ^ 2 / 6) * β n) / δ := hdiv
      _ = (M ^ 2 / (6 * δ)) * β n := by ring
  rcases le_total n m with hnm | hmn
  · let Sm := Finset.Icc (Nat.ceil ((4 / 5 : ℝ) * (m : ℝ))) m
    have hsub : Sm ⊆ Sn := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk ⊢
      have hk_lo : (4 / 5 : ℝ) * (m : ℝ) ≤ (k : ℝ) := Nat.ceil_le.mp hk.1
      have hk_hi : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk.2
      exact ⟨Nat.ceil_le.mpr (by linarith [(Nat.cast_le (α := ℝ)).mpr hnm]),
        (Nat.le_floor_iff (by positivity)).mpr (hk_hi.trans h54)⟩
    have hsum_le : ∑ k ∈ Sm, β k ≤ ∑ k ∈ Sn, β k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ IsDiscWeight.nonneg _
    have havg : (M ^ 2 / (m : ℝ)) * ∑ k ∈ Sm, β k ≤ M ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Sn, β k) := by
      have hm_inv : (m : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos (Nat.cast_le.mpr hnm)
      calc
        (M ^ 2 / (m : ℝ)) * ∑ k ∈ Sm, β k
            ≤ (M ^ 2 / (m : ℝ)) * ∑ k ∈ Sn, β k :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = M ^ 2 * ((m : ℝ)⁻¹ * ∑ k ∈ Sn, β k) := by rw [div_eq_mul_inv]; ring
        _ ≤ M ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Sn, β k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_inv
              (Finset.sum_nonneg fun _ _ ↦ IsDiscWeight.nonneg _)) (sq_nonneg M)
        _ = M ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Sn, β k) := by rw [one_div]
    calc
      β m ≤ (125 / (24 * δ)) * (M ^ 2 / (m : ℝ)) * ∑ k ∈ Sm, β k :=
          weight_le_window_avg_left hδ hbd hall hmean hm0 hm1
      _ = (125 / (24 * δ)) * ((M ^ 2 / (m : ℝ)) * ∑ k ∈ Sm, β k) := by ring
      _ ≤ (125 / (24 * δ)) * (M ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Sn, β k)) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ ≤ (125 / (24 * δ)) * (M ^ 2 * ((M ^ 2 / (6 * δ)) * β n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfirst (sq_nonneg M)) (by positivity)
      _ = C * β n := by dsimp [C]; ring
  · let Sm := Finset.Icc m (Nat.floor ((5 / 4 : ℝ) * (m : ℝ)))
    have hsub : Sm ⊆ Sn := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk ⊢
      have hk_lo : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk.1
      have hk_hi : (k : ℝ) ≤ (5 / 4 : ℝ) * (m : ℝ) := (Nat.le_floor_iff (by positivity)).mp hk.2
      exact ⟨Nat.ceil_le.mpr (h45.trans hk_lo),
        (Nat.le_floor_iff (by positivity)).mpr
          (hk_hi.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) (by norm_num)))⟩
    have hsum_le : ∑ k ∈ Sm, β k ≤ ∑ k ∈ Sn, β k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ IsDiscWeight.nonneg _
    have hm_inv : (m : ℝ)⁻¹ ≤ (5 / 4 : ℝ) * (n : ℝ)⁻¹ := by
      rw [← one_div, div_le_iff₀ hm_pos]
      have h1 : (4 / 5 : ℝ) * (n : ℝ) * (5 / 4 * (n : ℝ)⁻¹) = 1 := by field_simp [hn_pos.ne']
      linarith [mul_le_mul_of_nonneg_right h45 (by positivity : 0 ≤ (5 / 4 : ℝ) * (n : ℝ)⁻¹)]
    have havg : (M ^ 2 / (m : ℝ)) * ∑ k ∈ Sm, β k ≤
        (5 / 4 : ℝ) * M ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Sn, β k) := by
      calc
        (M ^ 2 / (m : ℝ)) * ∑ k ∈ Sm, β k
            ≤ (M ^ 2 / (m : ℝ)) * ∑ k ∈ Sn, β k :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = M ^ 2 * ((m : ℝ)⁻¹ * ∑ k ∈ Sn, β k) := by rw [div_eq_mul_inv]; ring
        _ ≤ M ^ 2 * (((5 / 4 : ℝ) * (n : ℝ)⁻¹) * ∑ k ∈ Sn, β k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_inv
              (Finset.sum_nonneg fun _ _ ↦ IsDiscWeight.nonneg _)) (sq_nonneg M)
        _ = (5 / 4 : ℝ) * M ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Sn, β k) := by rw [one_div]; ring
    have hconst_le : (25 / (6 * δ)) ≤ (125 / (24 * δ)) := by
      have : (25 / (6 * δ)) = (100 / (24 * δ)) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hfac_nn : 0 ≤ M ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Sn, β k) :=
      mul_nonneg (sq_nonneg M) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ IsDiscWeight.nonneg _))
    calc
      β m ≤ (10 / (3 * δ)) * (M ^ 2 / (m : ℝ)) * ∑ k ∈ Sm, β k :=
          weight_le_window_avg_right hδ hbd hall hmean hm0 hm1
      _ = (10 / (3 * δ)) * ((M ^ 2 / (m : ℝ)) * ∑ k ∈ Sm, β k) := by ring
      _ ≤ (10 / (3 * δ)) * ((5 / 4 : ℝ) * M ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Sn, β k)) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = (25 / (6 * δ)) * (M ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Sn, β k)) := by ring
      _ ≤ (125 / (24 * δ)) * (M ^ 2 * ((1 / (n : ℝ)) * ∑ k ∈ Sn, β k)) :=
          mul_le_mul_of_nonneg_right hconst_le hfac_nn
      _ ≤ (125 / (24 * δ)) * (M ^ 2 * ((M ^ 2 / (6 * δ)) * β n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfirst (sq_nonneg M)) (by positivity)
      _ = C * β n := by dsimp [C]; ring

/-- Single-parameter necessity of slow oscillation: if `T_a` maps
`WeightedHardySpace β` into itself for a single nonzero $a \in \mathbb{D}$, then `β` is slowly
oscillating. -/
theorem isSlowlyOscillating_of_mapsToWeightedHardy_discAutMap {β : ℕ → ℝ} [IsDiscWeight β]
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (ha0 : a ≠ 0)
    (hmap : MapsToWeightedHardy β (discAutMap a)) : IsSlowlyOscillating β :=
  isSlowlyOscillating_of_exists_mapsToWeightedHardy_discAutMap ⟨a, ha, ha0, hmap⟩

/-- Bounded-operator necessity of slow oscillation: if for some nonzero
$a \in \mathbb{D}$ there exists a bounded linear operator `T` on `WeightedHardySpace β` acting as
$f \mapsto f \circ T_a$ on $\mathbb{D}$, then `β` is slowly oscillating. -/
theorem isSlowlyOscillating_of_exists_clm_discAutMap {β : ℕ → ℝ} [IsDiscWeight β]
    (hex : ∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧
      ∃ T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
        ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
          T f z = f (discAutMap a z)) :
    IsSlowlyOscillating β := by
  obtain ⟨a, ha, ha0, T, hT⟩ := hex
  have hself := isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha)
  exact isSlowlyOscillating_of_mapsToWeightedHardy_discAutMap ha ha0
    ((WeightedHardySpace.mapsToWeightedHardy_iff_exists_clm β hself).mpr ⟨T, hT⟩)

/-! ### Section 3: Non-Boundedness Witnesses -/

/-- For the bounded, weakly decreasing, non-essentially-decreasing weight
`weaklyDecreasingNonEDWeight` (for which every origin-fixing composition operator is bounded on
$H^2(\beta)$), no nonzero disc automorphism `discAutMap a` induces a bounded composition operator on
`WeightedHardySpace weaklyDecreasingNonEDWeight`. -/
theorem not_mapsToWeightedHardy_weaklyDecreasingNonEDWeight_discAutMap {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (ha0 : a ≠ 0) :
    ¬ @MapsToWeightedHardy weaklyDecreasingNonEDWeight
        isDiscWeight_weaklyDecreasingNonEDWeight (discAutMap a) := by
  let hdisc := isDiscWeight_weaklyDecreasingNonEDWeight
  intro hmap
  exact not_isSlowlyOscillating_weaklyDecreasingNonEDWeight
    (@isSlowlyOscillating_of_mapsToWeightedHardy_discAutMap weaklyDecreasingNonEDWeight hdisc
      a ha ha0 hmap)

/-- No real disc
automorphism $T_a$ with $0 < a < 1$ induces a bounded composition operator on
`WeightedHardySpace weaklyDecreasingNonEDWeight`. -/
theorem not_mapsToWeightedHardy_weaklyDecreasingNonEDWeight_discAutMap_ofReal {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ @MapsToWeightedHardy weaklyDecreasingNonEDWeight
        isDiscWeight_weaklyDecreasingNonEDWeight (discAutMap (a : ℂ)) := by
  have ha_ball : (a : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha.1.le]; exact ha.2
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.1.ne'
  exact not_mapsToWeightedHardy_weaklyDecreasingNonEDWeight_discAutMap ha_ball ha0

/-- Separating witness: there exists a bounded disc weight with polynomial decay and weak
decreasingness for which all origin-fixing composition operators are bounded on $H^2(\beta)$, yet no
nonzero disc automorphism $T_a$ induces a bounded composition operator on $H^2(\beta)$. -/
theorem exists_isDiscWeight_isWeaklyDecreasing_not_mapsToWeightedHardy_discAutMap :
    ∃ (β : ℕ → ℝ) (hdisc : IsDiscWeight β),
      BddAbove (Set.range β) ∧ HasPolynomialDecay β ∧ IsWeaklyDecreasing β ∧
        ¬ IsEssentiallyDecreasing β ∧
        (∀ φ : ℂ → ℂ, IsDiscSelfMap φ → φ 0 = 0 → @MapsToWeightedHardy β hdisc φ) ∧
        ∀ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 → ¬ @MapsToWeightedHardy β hdisc (discAutMap a) := by
  let hdisc := isDiscWeight_weaklyDecreasingNonEDWeight
  exact ⟨weaklyDecreasingNonEDWeight, hdisc,
    bddAbove_range_weaklyDecreasingNonEDWeight,
    hasPolynomialDecay_weaklyDecreasingNonEDWeight,
    isWeaklyDecreasing_weaklyDecreasingNonEDWeight,
    not_isEssentiallyDecreasing_weaklyDecreasingNonEDWeight,
    fun φ hφ hφ0 ↦ @mapsToWeightedHardy_of_hasPolynomialDecay_of_isWeaklyDecreasing_of_map_zero
      weaklyDecreasingNonEDWeight hdisc hasPolynomialDecay_weaklyDecreasingNonEDWeight
      isWeaklyDecreasing_weaklyDecreasingNonEDWeight φ hφ hφ0,
    fun a ha ha0 ↦ not_mapsToWeightedHardy_weaklyDecreasingNonEDWeight_discAutMap ha ha0⟩

/-- Negative witness for essential decreasingness without slow oscillation: on
`factorialStepWeight 1` (which is antitone with polynomial decay, hence all origin-fixing symbols
are bounded), no nonzero disc automorphism $T_a$ induces a bounded composition operator. -/
theorem not_mapsToWeightedHardy_factorialStepWeight_one_discAutMap {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (ha0 : a ≠ 0) :
    ¬ @MapsToWeightedHardy (factorialStepWeight 1) (factorialStepWeight_separates zero_lt_one).1
        (discAutMap a) := by
  let hdisc := (factorialStepWeight_separates zero_lt_one).1
  intro hmap
  exact (factorialStepWeight_separates zero_lt_one).2.2.2.2.2
    (@isSlowlyOscillating_of_mapsToWeightedHardy_discAutMap (factorialStepWeight 1) hdisc
      a ha ha0 hmap)

/-! ### Section 4: Complete Characterization -/

/-- For any positive disc weight `β`, the
following three assertions are equivalent:
1. for some $a \in \mathbb{D} \setminus \{0\}$, $T_a$ induces a bounded composition operator on
   `WeightedHardySpace β`;
2. for all $a \in \mathbb{D}$, $T_a$ induces a bounded composition operator on
   `WeightedHardySpace β`;
3. `β` is slowly oscillating. -/
theorem discAutMap_bounded_tfae (β : ℕ → ℝ) [IsDiscWeight β] :
    List.TFAE
      [∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ MapsToWeightedHardy β (discAutMap a),
       ∀ a ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap a),
       IsSlowlyOscillating β] := by
  tfae_have 1 → 2 := forall_mapsToWeightedHardy_discAutMap_of_ne_zero
  tfae_have 2 → 1 := fun hall ↦
    ⟨1 / 2, by simp; norm_num, by norm_num, hall (1 / 2) (by simp; norm_num)⟩
  tfae_have 1 → 3 := isSlowlyOscillating_of_exists_mapsToWeightedHardy_discAutMap
  tfae_have 3 → 2 := fun hSO _ ha ↦ mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating hSO ha
  tfae_finish

/-- Equivalence between existence of
a bounded linear composition operator for some nonzero disc automorphism, existence of a bounded
linear composition operator for every disc automorphism, and `Complex.IsSlowlyOscillating β`. -/
theorem discAutMap_clm_tfae (β : ℕ → ℝ) [IsDiscWeight β] :
    List.TFAE
      [∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧
         ∃ T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
           ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
             T f z = f (discAutMap a z),
       ∀ a ∈ Metric.ball (0 : ℂ) 1,
         ∃ T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
           ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
             T f z = f (discAutMap a z),
       IsSlowlyOscillating β] := by
  tfae_have 1 → 3 := isSlowlyOscillating_of_exists_clm_discAutMap
  tfae_have 3 → 2 := fun hSO a ha ↦
    (WeightedHardySpace.mapsToWeightedHardy_iff_exists_clm β
      (isDiscSelfMap_discAutMap (mem_ball_zero_iff.mp ha))).mp
      (mapsToWeightedHardy_discAutMap_of_isSlowlyOscillating hSO ha)
  tfae_have 2 → 1 := fun hall ↦
    ⟨1 / 2, by simp; norm_num, by norm_num, hall (1 / 2) (by simp; norm_num)⟩
  tfae_finish

/-- Equivalence between boundedness of a single nonzero disc automorphism $C_{T_a}$ and
boundedness of all disc automorphisms $C_{T_b}$ ($b \in \mathbb{D}$) on `WeightedHardySpace β`. -/
theorem exists_mapsToWeightedHardy_discAutMap_iff_forall (β : ℕ → ℝ) [IsDiscWeight β] :
    (∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ MapsToWeightedHardy β (discAutMap a)) ↔
      ∀ a ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap a) :=
  (discAutMap_bounded_tfae β).out 1 2

/-- Equivalence between boundedness of a single nonzero disc automorphism $C_{T_a}$ on
`WeightedHardySpace β` and `Complex.IsSlowlyOscillating β`. -/
theorem exists_mapsToWeightedHardy_discAutMap_iff_isSlowlyOscillating (β : ℕ → ℝ)
    [IsDiscWeight β] :
    (∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ MapsToWeightedHardy β (discAutMap a)) ↔
      IsSlowlyOscillating β :=
  (discAutMap_bounded_tfae β).out 1 3

/-- All composition operators $C_{T_a}$ with
$a \in \mathbb{D}$ are bounded on `WeightedHardySpace β` if and only if `β` is slowly
oscillating. -/
theorem forall_mapsToWeightedHardy_discAutMap_iff_isSlowlyOscillating (β : ℕ → ℝ)
    [IsDiscWeight β] :
    (∀ a ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy β (discAutMap a)) ↔
      IsSlowlyOscillating β :=
  (discAutMap_bounded_tfae β).out 2 3

/-- Every disc automorphism $T_a$
($a \in \mathbb{D}$) induces a continuous linear operator $f \mapsto f \circ T_a$ on
`WeightedHardySpace β` if and only if `β` is slowly oscillating. -/
theorem forall_exists_clm_discAutMap_iff_isSlowlyOscillating (β : ℕ → ℝ) [IsDiscWeight β] :
    (∀ a ∈ Metric.ball (0 : ℂ) 1,
      ∃ T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
        ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
          T f z = f (discAutMap a z)) ↔ IsSlowlyOscillating β :=
  (discAutMap_clm_tfae β).out 2 3

/-- For any strictly positive
sequence `β : ℕ → ℝ`, `β` admits a disc-weight realization on which all disc automorphisms
induce bounded composition operators if and only if `β` is slowly oscillating. -/
theorem exists_isDiscWeight_forall_mapsToWeightedHardy_discAutMap_iff {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < β n) :
    (∃ hdisc : IsDiscWeight β,
      ∀ a ∈ Metric.ball (0 : ℂ) 1, @MapsToWeightedHardy β hdisc (discAutMap a)) ↔
      IsSlowlyOscillating β := by
  refine ⟨fun ⟨hdisc, hall⟩ ↦
    (@forall_mapsToWeightedHardy_discAutMap_iff_isSlowlyOscillating β hdisc).mp hall,
    fun hSO ↦ ⟨hSO.isDiscWeight hpos, fun _ ha ↦
      mapsToWeightedHardy_discAutMap_of_pos_of_isSlowlyOscillating hpos hSO ha⟩⟩

/-- A strictly positive sequence `β : ℕ → ℝ` admits a disc-weight realization on which some nonzero
disc automorphism induces a bounded composition operator if and only if `β` is slowly
oscillating. -/
theorem exists_isDiscWeight_exists_mapsToWeightedHardy_discAutMap_iff {β : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 0 < β n) :
    (∃ hdisc : IsDiscWeight β, ∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧
      @MapsToWeightedHardy β hdisc (discAutMap a)) ↔ IsSlowlyOscillating β := by
  refine ⟨fun ⟨hdisc, hex⟩ ↦
    (@isSlowlyOscillating_of_exists_mapsToWeightedHardy_discAutMap β hdisc hex),
    fun hSO ↦ ⟨hSO.isDiscWeight hpos, 1 / 2, by simp; norm_num, by norm_num,
      mapsToWeightedHardy_discAutMap_of_pos_of_isSlowlyOscillating hpos hSO
        (by simp; norm_num)⟩⟩

/-- Positive witness: on the classical Hardy space
$H^2 = H^2(1)$, every Möbius disc automorphism induces a bounded composition operator. -/
theorem forall_mapsToWeightedHardy_hardyWeight_discAutMap :
    ∀ a ∈ Metric.ball (0 : ℂ) 1, MapsToWeightedHardy hardyWeight (discAutMap a) :=
  (forall_mapsToWeightedHardy_discAutMap_iff_isSlowlyOscillating hardyWeight).mpr
    ⟨1 / 2, 2, by norm_num, by norm_num, by norm_num, fun _ _ _ _ ↦ by norm_num⟩

end Papers.arxiv_2312_03482
