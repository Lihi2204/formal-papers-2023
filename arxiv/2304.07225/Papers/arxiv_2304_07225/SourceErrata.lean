/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Distributed
   detection of ARMA signals", arXiv:2304.07225 (v1), https://arxiv.org/abs/2304.07225. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DifferenceEquation.FractionalDifference.ZTransform
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2304_07225.AuxLimits
public import Papers.arxiv_2304_07225.CholeskyARMA

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Separable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Source Discrepancies, Genuine-Carrier Counterexamples, and Sharp Repairs

Compiling genuine-carrier counterexamples and sharp repaired theorems for all four mathematical
discrepancies in `arXiv:2304.07225v1` (João Domingos and João Xavier, *"Distributed detection of
ARMA signals"*):

## Main declarations

* **Erratum 1 (Section 2.2, eq. (274) vs eq. (267))**:
  `Papers.arxiv_2304_07225.erratum1_arma_zTransform_eq274_counterexample`,
  `Papers.arxiv_2304_07225.erratum1_arma_zTransform_repaired_complex`,
  `Papers.arxiv_2304_07225.erratum1_arma_zTransform_repaired`.
* **Erratum 2 (Section 3.2 eq. (415) & Section 6.2 eq. (985) / Theorem 4)**:
  `Papers.arxiv_2304_07225.erratum2Model`, `Papers.arxiv_2304_07225.eq415WhitenedDenom`,
  `Papers.arxiv_2304_07225.eq415WhitenedNum`,
  `Papers.arxiv_2304_07225.erratum2_whitened_transfer_eq415_counterexample`.
* **Erratum 3 (Section 3.2 Assumption 1 vs Section 6.1 Theorem 3)**:
  `Papers.arxiv_2304_07225.HasEqualTimeSpatialIndep`,
  `Papers.arxiv_2304_07225.erratum3Measure`, `Papers.arxiv_2304_07225.erratum3Noise`,
  `Papers.arxiv_2304_07225.erratum3Weight`,
  `Papers.arxiv_2304_07225.erratum3_equal_time_spatial_indep_counterexample`.
* **Erratum 4 (Section 6.1 Lemma 1 & eq. (803) vs Appendix L1225)**:
  `Papers.arxiv_2304_07225.erratum4_lemma1_unconstrained_init_counterexample`,
  `Papers.arxiv_2304_07225.lemma1_consensus_recursion_zero_init`,
  `Papers.arxiv_2304_07225.erratum4_rcd_mean_eq803_mismatch`,
  `Papers.arxiv_2304_07225.erratum4_rcd_mean_repaired`.

## Source correspondence

Section 2.2 eqs. (267)–(274); Section 3.2 Assumption 1 & eq. (415); Section 6.1 eq. (803),
Theorem 3 & Lemma 1; Section 6.2 eq. (985) & Theorem 4; Appendix L1225.

## Formalization Notes

Formalizes all four counterexamples and repaired statements documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_07225

open MeasureTheory Filter Asymptotics Matrix ProbabilityTheory PaperLib
open scoped Topology NNReal

/-! ### 1. Erratum 1: Section 2.2 ARMA $\mathcal{Z}$-Domain Identity (Eq. (274) vs Eq. (267)) -/

/-- **Erratum 1 counterexample**: for $p = q = 1$, $b(1) = 1/2$, $a \equiv 0$, $x = \delta$, and
$z = 2$, eq. (267) yields $y(k) = (1/2)^k$ with $Y(2^{-1}) = 4/3$, whereas eq. (274) evaluates to
$3/4 \ne 4/3$. -/
theorem erratum1_arma_zTransform_eq274_counterexample :
    let b : ℕ → ℝ := fun j ↦ if j = 1 then (1 / 2 : ℝ) else 0
    let a : ℕ → ℝ := fun _ ↦ 0
    (∀ k : ℕ, armaRec 1 1 b a unitImpulseReal k = (1 / 2 : ℝ) ^ k) ∧
      FractionalDifference.HasRealZTransformAt (armaRec 1 1 b a unitImpulseReal) 2 ∧
      FractionalDifference.HasRealZTransformAt unitImpulseReal 2 ∧
      FractionalDifference.realZTransform (armaRec 1 1 b a unitImpulseReal) 2 = 4 / 3 ∧
      ((1 - ∑ j ∈ Finset.Icc 1 1, (b j : ℂ) * (2 : ℂ)⁻¹ ^ j) /
          (1 + ∑ j ∈ Finset.Icc 1 1, (a j : ℂ) * (2 : ℂ)⁻¹ ^ j)) *
        FractionalDifference.realZTransform unitImpulseReal 2 = 3 / 4 ∧
      FractionalDifference.realZTransform (armaRec 1 1 b a unitImpulseReal) 2 ≠
        ((1 - ∑ j ∈ Finset.Icc 1 1, (b j : ℂ) * (2 : ℂ)⁻¹ ^ j) /
            (1 + ∑ j ∈ Finset.Icc 1 1, (a j : ℂ) * (2 : ℂ)⁻¹ ^ j)) *
          FractionalDifference.realZTransform unitImpulseReal 2 := by
  intro b a
  have hy : ∀ k : ℕ, armaRec 1 1 b a unitImpulseReal k = (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => rw [armaRec_apply]; simp [a]
    | succ k ih =>
      have hIcc : Finset.Icc 1 1 = {1} := by decide
      rw [armaRec_apply, hIcc]; simp only [Finset.sum_singleton, le_add_iff_nonneg_left, zero_le,
        ↓reduceIte, Nat.add_sub_cancel, unitImpulseReal_succ, b, a]
      rw [ih, pow_succ]; ring
  have hterm : (fun k : ℕ ↦ (armaRec 1 1 b a unitImpulseReal k : ℂ) * (2 : ℂ)⁻¹ ^ k) =
      fun k : ℕ ↦ (1 / 4 : ℂ) ^ k := by
    ext k; rw [hy k]; push_cast; rw [← mul_pow]; norm_num
  have hsum_y : FractionalDifference.HasRealZTransformAt (armaRec 1 1 b a unitImpulseReal) 2 := by
    refine FractionalDifference.hasRealZTransformAt_of_abs_le_mul_pow (C := 1) (R := 1 / 2)
      (by norm_num) (by norm_num) fun k ↦ ?_
    rw [hy k, one_mul, abs_of_nonneg (by positivity)]
  have htsum_y : FractionalDifference.realZTransform (armaRec 1 1 b a unitImpulseReal) 2 =
      4 / 3 := by
    rw [FractionalDifference.realZTransform_def, FractionalDifference.zTransform_def, hterm,
      tsum_geometric_of_norm_lt_one (by norm_num)]
    norm_num
  have hhas_x : HasSum (fun k : ℕ ↦ (unitImpulseReal k : ℂ) * (2 : ℂ)⁻¹ ^ k) 1 := by
    have h0 : (unitImpulseReal 0 : ℂ) * (2 : ℂ)⁻¹ ^ 0 = 1 := by simp
    rw [← h0]; refine hasSum_single 0 fun k hk ↦ ?_
    rcases k with _ | k; · exact absurd rfl hk
    simp
  have hsum_x : FractionalDifference.HasRealZTransformAt unitImpulseReal 2 := by
    refine FractionalDifference.hasRealZTransformAt_of_abs_le_mul_pow (C := 1) (R := 0) le_rfl
      (by norm_num) fun k ↦ ?_
    rcases k with _ | k <;> simp
  have hx_val : FractionalDifference.realZTransform unitImpulseReal 2 = 1 := by
    rw [FractionalDifference.realZTransform_def, FractionalDifference.zTransform_def,
      hhas_x.tsum_eq]
  have hrhs : ((1 - ∑ j ∈ Finset.Icc 1 1, (b j : ℂ) * (2 : ℂ)⁻¹ ^ j) /
      (1 + ∑ j ∈ Finset.Icc 1 1, (a j : ℂ) * (2 : ℂ)⁻¹ ^ j)) *
        FractionalDifference.realZTransform unitImpulseReal 2 = 3 / 4 := by
    rw [hx_val]; simp [b, a]; norm_num
  exact ⟨hy, hsum_y, hsum_x, htsum_y, hrhs, by rw [htsum_y, hrhs]; norm_num⟩

private lemma summable_and_tsum_lag_complex (f : ℕ → ℝ) (c : ℝ) (j : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hf : Summable fun k : ℕ ↦ (f k : ℂ) * z⁻¹ ^ k) :
    Summable (fun k : ℕ ↦ ((if j ≤ k then c * f (k - j) else 0 : ℝ) : ℂ) * z⁻¹ ^ k) ∧
      (∑' k : ℕ, ((if j ≤ k then c * f (k - j) else 0 : ℝ) : ℂ) * z⁻¹ ^ k) =
        ((c : ℂ) * z⁻¹ ^ j) * (∑' k : ℕ, (f k : ℂ) * z⁻¹ ^ k) := by
  let g : ℕ → ℂ := fun k ↦ ((if j ≤ k then c * f (k - j) else 0 : ℝ) : ℂ) * z⁻¹ ^ k
  have hinv_zpow : ∀ n : ℕ, z⁻¹ ^ n = z ^ (-(n : ℤ)) := fun n ↦ by
    rw [← _root_.zpow_neg_one, ← zpow_natCast, ← _root_.zpow_mul, neg_one_mul]
  have hshift : (fun m : ℕ ↦ g (m + j)) =
      fun m : ℕ ↦ ((c : ℂ) * z⁻¹ ^ j) * ((f m : ℂ) * z⁻¹ ^ m) := by
    ext m; simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Complex.ofReal_mul]
    rw [hinv_zpow (m + j), hinv_zpow j, hinv_zpow m, Nat.cast_add,
      show -((m : ℤ) + (j : ℤ)) = -(j : ℤ) + -(m : ℤ) by ring, zpow_add₀ hz]
    ring
  have hg : Summable g := (summable_nat_add_iff j).mp (hshift ▸ hf.mul_left ((c : ℂ) * z⁻¹ ^ j))
  refine ⟨hg, ?_⟩
  rw [← hg.sum_add_tsum_nat_add j, Finset.sum_eq_zero fun k hk ↦ by
      simp [g, not_le.mpr (Finset.mem_range.mp hk)], zero_add, hshift, tsum_mul_left]

/-- **Erratum 1 sharp repair (complex $\mathcal{Z}$-transform)**: for any causal pair obeying
eq. (267) (`y = armaRec p q b a x`) and $z \in \mathbb{C} \setminus \{0\}$ with absolutely
summable $\mathcal{Z}$-series (`FractionalDifference.HasRealZTransformAt`),
$(1 - \sum_{j=1}^p b(j) z^{-j}) Y(z^{-1}) = (1 + \sum_{j=1}^q a(j) z^{-j}) X(z^{-1})$. -/
theorem erratum1_arma_zTransform_repaired_complex (p q : ℕ) (b a x : ℕ → ℝ) {z : ℂ} (hz : z ≠ 0)
    (hx : FractionalDifference.HasRealZTransformAt x z)
    (hy : FractionalDifference.HasRealZTransformAt (armaRec p q b a x) z) :
    (1 - ∑ j ∈ Finset.Icc 1 p, (b j : ℂ) * z⁻¹ ^ j) *
        FractionalDifference.realZTransform (armaRec p q b a x) z =
      (1 + ∑ j ∈ Finset.Icc 1 q, (a j : ℂ) * z⁻¹ ^ j) *
        FractionalDifference.realZTransform x z := by
  let y := armaRec p q b a x
  have hxc : Summable fun k : ℕ ↦ (x k : ℂ) * z⁻¹ ^ k :=
    FractionalDifference.HasZTransformAt.summable
      (FractionalDifference.hasRealZTransformAt_def x z ▸ hx)
  have hyc : Summable fun k : ℕ ↦ (y k : ℂ) * z⁻¹ ^ k :=
    FractionalDifference.HasZTransformAt.summable
      (FractionalDifference.hasRealZTransformAt_def y z ▸ hy)
  have har_s : ∀ j ∈ Finset.Icc 1 p,
      Summable fun k : ℕ ↦ ((if j ≤ k then b j * y (k - j) else 0 : ℝ) : ℂ) * z⁻¹ ^ k :=
    fun j _ ↦ (summable_and_tsum_lag_complex y (b j) j hz hyc).1
  have hma_s : ∀ j ∈ Finset.Icc 1 q,
      Summable fun k : ℕ ↦ ((if j ≤ k then a j * x (k - j) else 0 : ℝ) : ℂ) * z⁻¹ ^ k :=
    fun j _ ↦ (summable_and_tsum_lag_complex x (a j) j hz hxc).1
  have hy_expand : (∑' k : ℕ, (y k : ℂ) * z⁻¹ ^ k) =
      ((∑' k : ℕ, ∑ j ∈ Finset.Icc 1 p,
          ((if j ≤ k then b j * y (k - j) else 0 : ℝ) : ℂ) * z⁻¹ ^ k) +
        ∑' k : ℕ, (x k : ℂ) * z⁻¹ ^ k) +
      (∑' k : ℕ, ∑ j ∈ Finset.Icc 1 q,
          ((if j ≤ k then a j * x (k - j) else 0 : ℝ) : ℂ) * z⁻¹ ^ k) := by
    rw [← (summable_sum har_s).tsum_add hxc,
      ← ((summable_sum har_s).add hxc).tsum_add (summable_sum hma_s)]
    refine tsum_congr fun k ↦ ?_
    dsimp only [y]; rw [armaRec_apply]; push_cast; simp only [add_mul, Finset.sum_mul]
  rw [Summable.tsum_finsetSum har_s, Summable.tsum_finsetSum hma_s] at hy_expand
  have har_val : (∑ j ∈ Finset.Icc 1 p,
      ∑' k : ℕ, ((if j ≤ k then b j * y (k - j) else 0 : ℝ) : ℂ) * z⁻¹ ^ k) =
      (∑ j ∈ Finset.Icc 1 p, (b j : ℂ) * z⁻¹ ^ j) * (∑' k : ℕ, (y k : ℂ) * z⁻¹ ^ k) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (summable_and_tsum_lag_complex y (b j) j hz hyc).2
  have hma_val : (∑ j ∈ Finset.Icc 1 q,
      ∑' k : ℕ, ((if j ≤ k then a j * x (k - j) else 0 : ℝ) : ℂ) * z⁻¹ ^ k) =
      (∑ j ∈ Finset.Icc 1 q, (a j : ℂ) * z⁻¹ ^ j) * (∑' k : ℕ, (x k : ℂ) * z⁻¹ ^ k) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (summable_and_tsum_lag_complex x (a j) j hz hxc).2
  rw [har_val, hma_val] at hy_expand
  simp only [FractionalDifference.realZTransform_def, FractionalDifference.zTransform_def]
  dsimp only [y] at hy_expand
  linear_combination hy_expand

/-- **Erratum 1 sharp repair (real specialization)**: real-$z$ specialization of
`erratum1_arma_zTransform_repaired_complex`. -/
theorem erratum1_arma_zTransform_repaired (p q : ℕ) (b a x : ℕ → ℝ) {z : ℝ} (hz : z ≠ 0)
    (hx : FractionalDifference.HasRealZTransformAt x z)
    (hy : FractionalDifference.HasRealZTransformAt (armaRec p q b a x) z) :
    (1 - ∑ j ∈ Finset.Icc 1 p, b j * z⁻¹ ^ j) *
        (FractionalDifference.realZTransform (armaRec p q b a x) z).re =
      (1 + ∑ j ∈ Finset.Icc 1 q, a j * z⁻¹ ^ j) *
        (FractionalDifference.realZTransform x z).re := by
  have h := congrArg Complex.re
    (erratum1_arma_zTransform_repaired_complex p q b a x (Complex.ofReal_ne_zero.mpr hz) hx hy)
  have hlhs : 1 - ∑ j ∈ Finset.Icc 1 p, (b j : ℂ) * (z : ℂ)⁻¹ ^ j =
      ((1 - ∑ j ∈ Finset.Icc 1 p, b j * z⁻¹ ^ j : ℝ) : ℂ) := by push_cast; rfl
  have hrhs : 1 + ∑ j ∈ Finset.Icc 1 q, (a j : ℂ) * (z : ℂ)⁻¹ ^ j =
      ((1 + ∑ j ∈ Finset.Icc 1 q, a j * z⁻¹ ^ j : ℝ) : ℂ) := by push_cast; rfl
  have hre : ∀ (r : ℝ) (c : ℂ), ((r : ℂ) * c).re = r * c.re := fun r c ↦ by simp
  rw [hlhs, hrhs, hre, hre] at h
  exact h

/-! ### 2. Erratum 2: Swapped Noise Orders in Eqs. (415) & (985) and Theorem 4 -/

/-- Explicit `DistributedARMA 1` model witnessing the noise order swap in eqs. (415) and (985):
$p_0 = 1$ ($a_0(1) = 1/5$), $q_0 = 2$ ($b_0(1) = 2/3$, $b_0(2) = 1/12$), $\bar p_0 = 3$ with
$1 - \sum_{j=1}^3 \bar a_0(j) w^j = (1 - w)(1 - w/3)(1 - w/4)$, $\bar q_0 = 0$, $A = \sigma = 1$. -/
def erratum2Model : DistributedARMA 1 where
  p := fun _ ↦ 1
  q := fun _ ↦ 2
  a := fun _ j ↦ if j = 1 then (1 / 5 : ℝ) else 0
  b := fun _ j ↦ if j = 1 then (2 / 3 : ℝ) else if j = 2 then (1 / 12 : ℝ) else 0
  pBar := fun _ ↦ 3
  qBar := fun _ ↦ 0
  aBar := fun _ j ↦
    if j = 1 then (19 / 12 : ℝ) else if j = 2 then -(2 / 3 : ℝ) else if j = 3 then (1 / 12 : ℝ)
    else 0
  bBar := fun _ _ ↦ 0
  sigma := 1
  sigma_pos := zero_lt_one
  amp := 1
  amp_ne_zero := one_ne_zero

@[simp] theorem erratum2Model_p (i : Fin 1) : erratum2Model.p i = 1 := by rfl
@[simp] theorem erratum2Model_q (i : Fin 1) : erratum2Model.q i = 2 := by rfl
@[simp] theorem erratum2Model_a (i : Fin 1) (j : ℕ) :
    erratum2Model.a i j = if j = 1 then (1 / 5 : ℝ) else 0 := by rfl
@[simp] theorem erratum2Model_b (i : Fin 1) (j : ℕ) :
    erratum2Model.b i j = if j = 1 then (2 / 3 : ℝ) else if j = 2 then (1 / 12 : ℝ) else 0 := by
  rfl
@[simp] theorem erratum2Model_pBar (i : Fin 1) : erratum2Model.pBar i = 3 := by rfl
@[simp] theorem erratum2Model_qBar (i : Fin 1) : erratum2Model.qBar i = 0 := by rfl
@[simp] theorem erratum2Model_aBar (i : Fin 1) (j : ℕ) :
    erratum2Model.aBar i j =
      if j = 1 then (19 / 12 : ℝ) else if j = 2 then -(2 / 3 : ℝ) else if j = 3 then (1 / 12 : ℝ)
      else 0 := by rfl
@[simp] theorem erratum2Model_bBar (i : Fin 1) (j : ℕ) : erratum2Model.bBar i j = 0 := by rfl
@[simp] theorem erratum2Model_sigma : erratum2Model.sigma = 1 := by rfl
@[simp] theorem erratum2Model_amp : erratum2Model.amp = 1 := by rfl

/-- Denominator polynomial of eqs. (415) and (985) as printed in `arXiv:2304.07225v1`
(summing $b_i(j)$ up to $p_i$ instead of $q_i$). -/
def eq415WhitenedDenom {N : ℕ} (M : DistributedARMA N) (i : Fin N) : Polynomial ℝ :=
  maLagPoly (M.p i) (M.b i) * arLagPoly (M.pBar i) (M.aBar i)

theorem eq415WhitenedDenom_def {N : ℕ} (M : DistributedARMA N) (i : Fin N) :
    eq415WhitenedDenom M i = maLagPoly (M.p i) (M.b i) * arLagPoly (M.pBar i) (M.aBar i) := by
  rfl

/-- Numerator polynomial of eqs. (415) and (985) as printed in `arXiv:2304.07225v1`
(summing $a_i(j)$ up to $q_i$ instead of $p_i$). -/
def eq415WhitenedNum {N : ℕ} (M : DistributedARMA N) (i : Fin N) : Polynomial ℝ :=
  Polynomial.C (M.amp / M.sigma) * arLagPoly (M.q i) (M.a i) * maLagPoly (M.qBar i) (M.bBar i)

theorem eq415WhitenedNum_def {N : ℕ} (M : DistributedARMA N) (i : Fin N) :
    eq415WhitenedNum M i =
      Polynomial.C (M.amp / M.sigma) * arLagPoly (M.q i) (M.a i) *
        maLagPoly (M.qBar i) (M.bBar i) := by rfl

private lemma eq415WhitenedNum_erratum2 :
    eq415WhitenedNum erratum2Model 0 = 1 - Polynomial.C (1 / 5 : ℝ) * Polynomial.X := by
  have h2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [eq415WhitenedNum_def, arLagPoly_def, maLagPoly_def]
  simp only [erratum2Model_amp, erratum2Model_sigma, div_one, map_one, one_mul, erratum2Model_q,
    erratum2Model_qBar, h2]; simp

private lemma eq415WhitenedDenom_erratum2 :
    eq415WhitenedDenom erratum2Model 0 =
      (1 - Polynomial.X) *
        ((1 + Polynomial.C (2 / 3 : ℝ) * Polynomial.X) *
          (1 - Polynomial.C (1 / 3 : ℝ) * Polynomial.X) *
          (1 - Polynomial.C (1 / 4 : ℝ) * Polynomial.X)) := by
  have h1 : Finset.Icc 1 1 = {1} := by decide
  have h3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [eq415WhitenedDenom_def, maLagPoly_def, arLagPoly_def]
  simp only [erratum2Model_p, erratum2Model_pBar, h1, h3]
  ext n; rcases n with _ | _ | _ | _ | _ | n <;>
    simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pow_succ,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_mul, Polynomial.coeff_mul_X] <;> norm_num

private lemma rawWhitenedNum_erratum2 :
    rawWhitenedNum erratum2Model 0 = 1 - Polynomial.C (1 / 5 : ℝ) * Polynomial.X := by
  have h1 : Finset.Icc 1 1 = {1} := by decide
  rw [rawWhitenedNum_def, arLagPoly_def, maLagPoly_def]
  simp only [erratum2Model_amp, erratum2Model_sigma, div_one, map_one, one_mul, erratum2Model_p,
    erratum2Model_qBar, h1]; simp

private lemma rawWhitenedDenom_erratum2 :
    rawWhitenedDenom erratum2Model 0 =
      (1 - Polynomial.C (1 : ℝ) * Polynomial.X) *
        (1 - Polynomial.C (-1 / 2 : ℝ) * Polynomial.X) *
        (1 - Polynomial.C (1 / 3 : ℝ) * Polynomial.X) *
        (1 - Polynomial.C (1 / 4 : ℝ) * Polynomial.X) *
        (1 - Polynomial.C (-1 / 6 : ℝ) * Polynomial.X) := by
  have h2 : Finset.Icc 1 2 = {1, 2} := by decide
  have h3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [rawWhitenedDenom_def, maLagPoly_def, arLagPoly_def]
  simp only [erratum2Model_q, erratum2Model_pBar, h2, h3]
  ext n; rcases n with _ | _ | _ | _ | _ | _ | n <;>
    simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pow_succ,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_mul, Polynomial.coeff_mul_X] <;> norm_num

private lemma isCoprime_one_sub_C_mul_X {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (1 - Polynomial.C a * Polynomial.X) (1 - Polynomial.C b * Polynomial.X) := by
  refine ⟨Polynomial.C (-b / (a - b)), Polynomial.C (a / (a - b)), ?_⟩
  have h1 : -b / (a - b) * a + a / (a - b) * b = 0 := by ring
  have h2 : -b / (a - b) + a / (a - b) = 1 := by
    rw [show -b / (a - b) + a / (a - b) = (a - b) / (a - b) by ring,
      div_self (sub_ne_zero.mpr hab)]
  ext n; rcases n with _ | _ | n <;>
    simp [mul_sub, mul_one, ← mul_assoc, Polynomial.coeff_X,
      Polynomial.coeff_one] <;> linarith

private lemma separable_one_sub_C_mul_X {a : ℝ} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X).Separable :=
  ⟨0, Polynomial.C (-a⁻¹), by
    simp [Polynomial.derivative_sub, Polynomial.derivative_one, ← Polynomial.C_mul,
      inv_mul_cancel₀ ha]⟩

private lemma erratum2_eq415_isReduced :
    IsReducedARMATransfer (eq415WhitenedDenom erratum2Model 0)
      (eq415WhitenedNum erratum2Model 0) := by
  let L1 : Polynomial ℝ := 1 - Polynomial.C (1 : ℝ) * Polynomial.X
  let L2 : Polynomial ℝ := 1 - Polynomial.C (-2 / 3 : ℝ) * Polynomial.X
  let L3 : Polynomial ℝ := 1 - Polynomial.C (1 / 3 : ℝ) * Polynomial.X
  let L4 : Polynomial ℝ := 1 - Polynomial.C (1 / 4 : ℝ) * Polynomial.X
  have hDen : eq415WhitenedDenom erratum2Model 0 = L1 * L2 * L3 * L4 := by
    rw [eq415WhitenedDenom_erratum2]; dsimp [L1, L2, L3, L4]
    ext n; rcases n with _ | _ | _ | _ | _ | n <;>
      simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
        Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X_mul, Polynomial.coeff_mul_X] <;> norm_num
  have haeval_roots : ∀ z : ℂ,
      Polynomial.aeval z (eq415WhitenedDenom erratum2Model 0) = 0 ↔
        z = 1 ∨ z = -(3 / 2 : ℂ) ∨ z = 3 ∨ z = 4 := fun z ↦ by
    rw [hDen]; simp only [L1, L2, L3, L4, map_mul, map_sub, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, mul_eq_zero]
    refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> norm_num⟩
    rintro (((h1 | h2) | h3) | h4)
    · left; linear_combination -h1
    · right; left; push_cast at h2; linear_combination (3 / 2 : ℂ) * h2
    · right; right; left; push_cast at h3; linear_combination -3 * h3
    · right; right; right; push_cast at h4; linear_combination -4 * h4
  refine ⟨by rw [hDen]; simp [L1, L2, L3, L4], ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq415WhitenedNum_erratum2, hDen]
    have hdN : (1 - Polynomial.C (1 / 5 : ℝ) * Polynomial.X).degree = 1 := by compute_degree!
    have hdD : (L1 * L2 * L3 * L4).degree = 4 := by dsimp [L1, L2, L3, L4]; compute_degree!
    rw [hdN, hdD]; exact Nat.cast_lt.mpr (by decide)
  · intro z hz; rw [eq415WhitenedNum_erratum2]
    rcases (haeval_roots z).mp hz with rfl | rfl | rfl | rfl <;> simp <;> norm_num
  · rw [hDen]
    have hs12 := (separable_one_sub_C_mul_X (a := 1) (by norm_num)).mul
      (separable_one_sub_C_mul_X (a := -2 / 3) (by norm_num))
      (isCoprime_one_sub_C_mul_X (by norm_num))
    have hs123 := hs12.mul (separable_one_sub_C_mul_X (a := 1 / 3) (by norm_num))
      (IsCoprime.mul_left (isCoprime_one_sub_C_mul_X (by norm_num))
        (isCoprime_one_sub_C_mul_X (by norm_num)))
    exact hs123.mul (separable_one_sub_C_mul_X (a := 1 / 4) (by norm_num))
      (IsCoprime.mul_left
        (IsCoprime.mul_left (isCoprime_one_sub_C_mul_X (by norm_num))
          (isCoprime_one_sub_C_mul_X (by norm_num)))
        (isCoprime_one_sub_C_mul_X (by norm_num)))
  · intro w hw; rcases (haeval_roots w).mp hw with rfl | rfl | rfl | rfl <;> norm_num
  · refine ⟨1, (haeval_roots 1).mpr (Or.inl rfl), fun w hw hne ↦ ?_⟩
    rcases (haeval_roots w).mp hw with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    all_goals norm_num

private lemma one_sub_C_mul_X_mul_geom_series (r c : ℝ) :
    ((1 - Polynomial.C r * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
        PowerSeries.mk (fun k ↦ c * r ^ k) = (Polynomial.C c : PowerSeries ℝ) := by
  ext k; cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a _ * PowerSeries.coeff b _),
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range k,
        PowerSeries.coeff (x + 2)
          ((1 - Polynomial.C r * Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) *
          PowerSeries.coeff (k + 1 - (x + 2)) (PowerSeries.mk fun m ↦ c * r ^ m) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X]
        simp
    rw [hrest, zero_add]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, Polynomial.coeff_sub,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    norm_num; ring

private lemma mul_geom_cancel (P Q : Polynomial ℝ) (r c : ℝ)
    (hP : P = (1 - Polynomial.C r * Polynomial.X) * Q) :
    (P : PowerSeries ℝ) * PowerSeries.mk (fun m ↦ c * r ^ m) =
      ((Polynomial.C c * Q : Polynomial ℝ) : PowerSeries ℝ) := by
  rw [hP, Polynomial.coe_mul, mul_comm _ (Q : PowerSeries ℝ), mul_assoc,
    one_sub_C_mul_X_mul_geom_series, Polynomial.coe_mul, mul_comm]

private lemma erratum2_whitenedSignal_closed_form (k : ℕ) :
    armaWhiteningFilter erratum2Model.sigma (erratum2Model.p 0) (erratum2Model.q 0)
        (erratum2Model.a 0) (erratum2Model.b 0) (armaSignalSeq erratum2Model 0) k =
      (32 / 35 : ℝ) + (7 / 25 : ℝ) * (-1 / 2 : ℝ) ^ k - (16 / 75 : ℝ) * (1 / 3 : ℝ) ^ k +
        (1 / 25 : ℝ) * (1 / 4 : ℝ) ^ k - (11 / 525 : ℝ) * (-1 / 6 : ℝ) ^ k := by
  let f : ℕ → ℝ := fun m ↦
    (32 / 35 : ℝ) * (1 : ℝ) ^ m + (7 / 25 : ℝ) * (-1 / 2 : ℝ) ^ m +
      (-16 / 75 : ℝ) * (1 / 3 : ℝ) ^ m + (1 / 25 : ℝ) * (1 / 4 : ℝ) ^ m +
      (-11 / 525 : ℝ) * (-1 / 6 : ℝ) ^ m
  let P1 : Polynomial ℝ := 1 - Polynomial.C (1 : ℝ) * Polynomial.X
  let P2 : Polynomial ℝ := 1 - Polynomial.C (-1 / 2 : ℝ) * Polynomial.X
  let P3 : Polynomial ℝ := 1 - Polynomial.C (1 / 3 : ℝ) * Polynomial.X
  let P4 : Polynomial ℝ := 1 - Polynomial.C (1 / 4 : ℝ) * Polynomial.X
  let P5 : Polynomial ℝ := 1 - Polynomial.C (-1 / 6 : ℝ) * Polynomial.X
  have hmk : PowerSeries.mk f =
      PowerSeries.mk (fun m ↦ (32 / 35 : ℝ) * (1 : ℝ) ^ m) +
        PowerSeries.mk (fun m ↦ (7 / 25 : ℝ) * (-1 / 2 : ℝ) ^ m) +
        PowerSeries.mk (fun m ↦ (-16 / 75 : ℝ) * (1 / 3 : ℝ) ^ m) +
        PowerSeries.mk (fun m ↦ (1 / 25 : ℝ) * (1 / 4 : ℝ) ^ m) +
        PowerSeries.mk (fun m ↦ (-11 / 525 : ℝ) * (-1 / 6 : ℝ) ^ m) := by ext m; simp [f]
  have hprod : (rawWhitenedDenom erratum2Model 0 : PowerSeries ℝ) * PowerSeries.mk f =
      (rawWhitenedNum erratum2Model 0 : PowerSeries ℝ) := by
    rw [rawWhitenedDenom_erratum2, rawWhitenedNum_erratum2, hmk]
    change ((P1 * P2 * P3 * P4 * P5 : Polynomial ℝ) : PowerSeries ℝ) * _ = _
    simp only [mul_add]
    rw [mul_geom_cancel _ (P2 * P3 * P4 * P5) 1 (32 / 35) (by ring),
      mul_geom_cancel _ (P1 * P3 * P4 * P5) (-1 / 2) (7 / 25) (by ring),
      mul_geom_cancel _ (P1 * P2 * P4 * P5) (1 / 3) (-16 / 75) (by ring),
      mul_geom_cancel _ (P1 * P2 * P3 * P5) (1 / 4) (1 / 25) (by ring),
      mul_geom_cancel _ (P1 * P2 * P3 * P4) (-1 / 6) (-11 / 525) (by ring)]
    simp only [← Polynomial.coe_add, Polynomial.coe_inj]
    dsimp [P1, P2, P3, P4, P5]
    ext n
    rcases n with _ | _ | _ | _ | _ | n <;>
      simp [mul_sub, sub_mul, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_one] <;> norm_num
  have h0 : (rawWhitenedDenom erratum2Model 0).coeff 0 = 1 := by
    rw [rawWhitenedDenom_def, Polynomial.mul_coeff_zero, maLagPoly_coeff_zero,
      arLagPoly_coeff_zero, mul_one]
  have hunit : IsUnit (rawWhitenedDenom erratum2Model 0 : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe, h0]
    exact isUnit_one
  have heq := hunit.mul_left_cancel
    ((rawWhitenedDenom_mul_powerSeries_whitenedSignal erratum2Model 0).trans hprod.symm)
  have hk := congrArg (PowerSeries.coeff k) heq
  simp only [PowerSeries.coeff_mk, f, one_pow, mul_one] at hk; linarith

/-- **Erratum 2 counterexample**: `erratum2Model` obeys eqs. (366)–(368) with
$p_0 + \bar p_0 = 4 > 2 = q_0 + \bar q_0$, and eq. (415)'s printed transfer function satisfies
`IsReducedARMATransfer` with residue $24/25$ at $z = 1$, yet the actual whitened signal has
Cesàro energy slope $(32/35)^2 \ne (24/25)^2$. -/
theorem erratum2_whitened_transfer_eq415_counterexample :
    ((∀ j, erratum2Model.p 0 < j → erratum2Model.a 0 j = 0) ∧
      (∀ j, erratum2Model.q 0 < j → erratum2Model.b 0 j = 0) ∧
      (∀ j, erratum2Model.pBar 0 < j → erratum2Model.aBar 0 j = 0) ∧
      (∀ j, erratum2Model.qBar 0 < j → erratum2Model.bBar 0 j = 0) ∧
      erratum2Model.q 0 + erratum2Model.qBar 0 < erratum2Model.p 0 + erratum2Model.pBar 0) ∧
    IsReducedARMATransfer (eq415WhitenedDenom erratum2Model 0)
      (eq415WhitenedNum erratum2Model 0) ∧
    (∃ Q415 : Polynomial ℝ,
      eq415WhitenedDenom erratum2Model 0 = (1 - Polynomial.X) * Q415 ∧
      Q415.eval 1 ≠ 0 ∧
      (eq415WhitenedNum erratum2Model 0).eval 1 / Q415.eval 1 = 24 / 25) ∧
    Tendsto
      (fun k ↦
        (∑ m ∈ Finset.range (k + 1),
            (armaWhiteningFilter erratum2Model.sigma (erratum2Model.p 0) (erratum2Model.q 0)
              (erratum2Model.a 0) (erratum2Model.b 0) (armaSignalSeq erratum2Model 0) m) ^ 2) /
          ((k : ℝ) + 1))
      atTop (𝓝 ((32 / 35 : ℝ) ^ 2)) ∧
    ((32 / 35 : ℝ) ^ 2) ≠ ((24 / 25 : ℝ) ^ 2) := by
  refine ⟨⟨fun j hj ↦ by rw [erratum2Model_p] at hj; simp [show j ≠ 1 by omega],
      fun j hj ↦ by rw [erratum2Model_q] at hj; simp [show j ≠ 1 by omega, show j ≠ 2 by omega],
      fun j hj ↦ by
        rw [erratum2Model_pBar] at hj
        simp [show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega],
      fun _ _ ↦ by simp, by simp⟩,
    erratum2_eq415_isReduced, ?_, ?_, by norm_num⟩
  · refine ⟨(1 + Polynomial.C (2 / 3 : ℝ) * Polynomial.X) *
        (1 - Polynomial.C (1 / 3 : ℝ) * Polynomial.X) *
        (1 - Polynomial.C (1 / 4 : ℝ) * Polynomial.X),
      eq415WhitenedDenom_erratum2, by simp; norm_num, ?_⟩
    rw [eq415WhitenedNum_erratum2]; simp; norm_num
  · let θHat := armaWhiteningFilter erratum2Model.sigma (erratum2Model.p 0) (erratum2Model.q 0)
      (erratum2Model.a 0) (erratum2Model.b 0) (armaSignalSeq erratum2Model 0)
    let c₀ : ℝ := 32 / 35
    let Δ : ℕ → ℝ := fun m ↦ θHat m - c₀
    have hΔ_bound : ∀ m : ℕ, |Δ m| ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
      have hcf := erratum2_whitenedSignal_closed_form m
      have hΔ_eq : Δ m = (7 / 25 : ℝ) * (-1 / 2 : ℝ) ^ m + (-16 / 75 : ℝ) * (1 / 3 : ℝ) ^ m +
          (1 / 25 : ℝ) * (1 / 4 : ℝ) ^ m + (-11 / 525 : ℝ) * (-1 / 6 : ℝ) ^ m := by
        dsimp [Δ, θHat, c₀]; linarith
      have hp2 : |(-1 / 2 : ℝ) ^ m| = (1 / 2 : ℝ) ^ m := by
        rw [abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have hp3 : |(1 / 3 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m := by
        rw [abs_of_nonneg (by positivity)]; gcongr; norm_num
      have hp4 : |(1 / 4 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m := by
        rw [abs_of_nonneg (by positivity)]; gcongr; norm_num
      have hp6 : |(-1 / 6 : ℝ) ^ m| ≤ (1 / 2 : ℝ) ^ m := by
        rw [abs_pow, show |(-1 / 6 : ℝ)| = 1 / 6 by norm_num]; gcongr; norm_num
      have htri : |Δ m| ≤ |(7 / 25 : ℝ) * (-1 / 2 : ℝ) ^ m| +
          |(-16 / 75 : ℝ) * (1 / 3 : ℝ) ^ m| + |(1 / 25 : ℝ) * (1 / 4 : ℝ) ^ m| +
          |(-11 / 525 : ℝ) * (-1 / 6 : ℝ) ^ m| := by
        rw [hΔ_eq]
        linarith [abs_add_le
          ((7 / 25 : ℝ) * (-1 / 2 : ℝ) ^ m + (-16 / 75 : ℝ) * (1 / 3 : ℝ) ^ m +
            (1 / 25 : ℝ) * (1 / 4 : ℝ) ^ m) ((-11 / 525 : ℝ) * (-1 / 6 : ℝ) ^ m),
          abs_add_le ((7 / 25 : ℝ) * (-1 / 2 : ℝ) ^ m + (-16 / 75 : ℝ) * (1 / 3 : ℝ) ^ m)
            ((1 / 25 : ℝ) * (1 / 4 : ℝ) ^ m),
          abs_add_le ((7 / 25 : ℝ) * (-1 / 2 : ℝ) ^ m) ((-16 / 75 : ℝ) * (1 / 3 : ℝ) ^ m)]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, show |(7 / 25 : ℝ)| = 7 / 25 by norm_num,
        show |(-16 / 75 : ℝ)| = 16 / 75 by norm_num, show |(1 / 25 : ℝ)| = 1 / 25 by norm_num,
        show |(-11 / 525 : ℝ)| = 11 / 525 by norm_num, hp2] at htri
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
    have hsq_bound : ∀ m : ℕ, |(θHat m) ^ 2 - c₀ ^ 2| ≤ 3 * (1 / 2 : ℝ) ^ m := fun m ↦ by
      have h1 : |Δ m| ≤ 1 := (hΔ_bound m).trans (pow_le_one₀ (by norm_num) (by norm_num))
      have h2c : |2 * c₀ + Δ m| ≤ 3 := by
        calc
          |2 * c₀ + Δ m| ≤ |2 * c₀| + |Δ m| := abs_add_le (2 * c₀) (Δ m)
          _ ≤ 64 / 35 + 1 := add_le_add (by dsimp [c₀]; norm_num) h1
          _ ≤ 3 := by norm_num
      rw [show (θHat m) ^ 2 - c₀ ^ 2 = Δ m * (2 * c₀ + Δ m) by dsimp [Δ]; ring, abs_mul]
      linarith [mul_le_mul (hΔ_bound m) h2c (abs_nonneg _) (by positivity)]
    have hsum_bound : ∀ k : ℕ,
        |(∑ m ∈ Finset.range (k + 1), ((θHat m) ^ 2 - c₀ ^ 2))| ≤ 6 := fun k ↦ by
      have hgeom : ∑ m ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ m ≤ 2 := by
        have hs := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).sum_le_tsum (Finset.range (k + 1)) (fun m _ ↦ by positivity)
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hs; linarith
      calc
        |(∑ m ∈ Finset.range (k + 1), ((θHat m) ^ 2 - c₀ ^ 2))|
            ≤ ∑ m ∈ Finset.range (k + 1), |(θHat m) ^ 2 - c₀ ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range (k + 1), 3 * (1 / 2 : ℝ) ^ m :=
              Finset.sum_le_sum fun m _ ↦ hsq_bound m
        _ = 3 * ∑ m ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ m := by rw [← Finset.mul_sum]
        _ ≤ 6 := by linarith
    have hdiff_zero : Tendsto
        (fun k : ℕ ↦ (∑ m ∈ Finset.range (k + 1), ((θHat m) ^ 2 - c₀ ^ 2)) / ((k : ℝ) + 1))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
      exact div_le_div_of_nonneg_right (hsum_bound k) (by positivity)
    have hlim := hdiff_zero.add_const (c₀ ^ 2)
    rw [zero_add] at hlim; refine hlim.congr fun k ↦ ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp [hk1]; ring

/-! ### 3. Erratum 3: Equal-Time vs Process-Level Spatial Independence (Theorem 3) -/

/-- Verbatim equal-time spatial independence (Section 3.2, Assumption 1 as written in
`arXiv:2304.07225v1`): for each $k$, $(n_i(k))_{i=0}^{N-1}$ has independent components. -/
def HasEqualTimeSpatialIndep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (n : Fin N → ℕ → Ω → ℝ) : Prop :=
  ∀ k : ℕ, ProbabilityTheory.iIndepFun (fun i ω ↦ n i k ω) P

theorem hasEqualTimeSpatialIndep_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (n : Fin N → ℕ → Ω → ℝ) :
    HasEqualTimeSpatialIndep P n =
      (∀ k : ℕ, ProbabilityTheory.iIndepFun (fun i ω ↦ n i k ω) P) := by rfl

/-- Canonical standard Gaussian infinite-product measure on $\mathbb{N} \to \mathbb{R}$. -/
def erratum3Measure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

theorem erratum3Measure_def :
    erratum3Measure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

instance instIsProbabilityMeasureErratum3Measure : IsProbabilityMeasure erratum3Measure := by
  rw [erratum3Measure_def]; infer_instance

/-- Two-agent lag-shifted white Gaussian noise: $n_0(k)(\omega) = \omega(k + 1)$ and
$n_1(k)(\omega) = \omega(k)$. -/
def erratum3Noise : Fin 2 → ℕ → (ℕ → ℝ) → ℝ :=
  fun i k ω ↦ if i = 0 then ω (k + 1) else ω k

theorem erratum3Noise_def :
    erratum3Noise = fun i k ω ↦ if i = 0 then ω (k + 1) else ω k := by rfl

@[simp] theorem erratum3Noise_zero (k : ℕ) (ω : ℕ → ℝ) : erratum3Noise 0 k ω = ω (k + 1) := by
  rfl
@[simp] theorem erratum3Noise_one (k : ℕ) (ω : ℕ → ℝ) : erratum3Noise 1 k ω = ω k := by rfl

/-- Equal-averaging $2 \times 2$ consensus matrix $W = \frac{1}{2} \mathbf{1}\mathbf{1}^T$. -/
def erratum3Weight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))

theorem erratum3Weight_def : erratum3Weight = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) := by rfl
@[simp] theorem erratum3Weight_apply (i j : Fin 2) : erratum3Weight i j = 1 / 2 := by rfl

private lemma erratum3_coord_iIndepFun :
    iIndepFun (fun (m : ℕ) (ω : ℕ → ℝ) ↦ ω m) erratum3Measure := by
  rw [erratum3Measure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
    (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

private lemma erratum3_coord_hasLaw (m : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω m) (gaussianReal 0 1) erratum3Measure :=
  ⟨(measurable_pi_apply m).aemeasurable, by
    rw [erratum3Measure_def]; exact Measure.infinitePi_map_eval _ m⟩

private lemma erratum3_coord_integral_zero (m : ℕ) : ∫ ω, ω m ∂erratum3Measure = 0 := by
  rw [(erratum3_coord_hasLaw m).integral_eq, integral_id_gaussianReal]

private lemma erratum3_coord_var_one (m : ℕ) :
    Var[fun ω : ℕ → ℝ ↦ ω m; erratum3Measure] = 1 := by
  have hl := erratum3_coord_hasLaw m
  have h := variance_id_map hl.aemeasurable
  rw [hl.map_eq, variance_id_gaussianReal] at h; exact h.symm

private lemma erratum3_agent_iIndepFun (i : Fin 2) (k : ℕ) :
    iIndepFun (fun (r : Fin (k + 1)) ω ↦ erratum3Noise i r.1 ω) erratum3Measure := by
  let g : Fin (k + 1) → ℕ := fun r ↦ if i = 0 then r.1 + 1 else r.1
  have hg : Function.Injective g := fun a b hab ↦ by
    dsimp [g] at hab; split_ifs at hab <;> exact Fin.ext (by omega)
  exact (erratum3_coord_iIndepFun.precomp hg).congr fun r ↦
    Eventually.of_forall fun ω ↦ by fin_cases i <;> simp [g]

/-- Finite-horizon Gaussian law of each agent's noise trajectory in Erratum 3. -/
theorem erratum3_hasGaussianLaw (i : Fin 2) (k : ℕ) :
    HasGaussianLaw (fun ω (r : Fin (k + 1)) ↦ erratum3Noise i r.1 ω) erratum3Measure := by
  refine iIndepFun.hasGaussianLaw (fun r ↦ ?_) (erratum3_agent_iIndepFun i k)
  fin_cases i
  · exact (erratum3_coord_hasLaw (r.1 + 1)).hasGaussianLaw
  · exact (erratum3_coord_hasLaw r.1).hasGaussianLaw

/-- Exact identity covariance $\pmb{\Sigma}_i(k) = I_{k+1}$ for each agent in Erratum 3. -/
theorem erratum3_noiseCov_eq_one (i : Fin 2) (k : ℕ) :
    noiseCov erratum3Measure erratum3Noise i k = 1 := by
  have hindep := erratum3_agent_iIndepFun i k
  have hG := erratum3_hasGaussianLaw i k
  ext r s; rw [noiseCov_apply]
  by_cases hrs : r = s
  · subst hrs; rw [Matrix.one_apply_eq, covariance_self (hG.eval r).aemeasurable]
    fin_cases i
    · exact erratum3_coord_var_one (r.1 + 1)
    · exact erratum3_coord_var_one r.1
  · rw [Matrix.one_apply_ne hrs]
    exact (hindep.indepFun hrs).covariance_eq_zero (hG.eval r).memLp_two (hG.eval s).memLp_two

/-- Positive definiteness of each agent's finite-horizon noise covariance in Erratum 3. -/
theorem erratum3_noiseCov_posDef (i : Fin 2) (k : ℕ) :
    (noiseCov erratum3Measure erratum3Noise i k).PosDef := by
  rw [erratum3_noiseCov_eq_one]; exact Matrix.PosDef.one

private lemma erratum3_choleskyFactor_eq_one (i : Fin 2) (k : ℕ) :
    choleskyFactor erratum3Measure erratum3Noise i k (erratum3_noiseCov_posDef i k) = 1 :=
  (eq_choleskyFactor_of_isPosDiagLowerTriangular erratum3Measure erratum3Noise i k
    (erratum3_noiseCov_posDef i k) ⟨Matrix.blockTriangular_one, fun _ ↦ by simp⟩
    (by rw [Matrix.transpose_one, Matrix.mul_one, erratum3_noiseCov_eq_one])).symm

private lemma erratum3_rcd_closed_form (k : ℕ) (ω : ℕ → ℝ) :
    rcdUpdate erratum3Weight (fun _ _ ↦ 1) (fun m i ↦ erratum3Noise i m ω) (k + 1) 0 =
      (∑ r : Fin (k + 3),
          (if r.1 = 0 then (1 / 2 : ℝ) else if r.1 = k + 1 then 1 / 2 else 1) * ω r.1) -
        ((k : ℝ) + 2) / 2 := by
  let l := fun m ↦ rcdUpdate erratum3Weight (fun _ _ ↦ 1) (fun t i ↦ erratum3Noise i t ω) m
  have havg_mul : ∀ x : Fin 2 → ℝ, ∀ i : Fin 2, (erratum3Weight *ᵥ x) i = (x 0 + x 1) / 2 :=
    fun x i ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have havg : ∀ m : ℕ, (l m 0 + l m 1) / 2 =
      ((1 / 2 : ℝ) * ω 0 + (∑ j ∈ Finset.Icc 1 m, ω j) + (1 / 2 : ℝ) * ω (m + 1)) -
        ((m : ℝ) + 1) / 2 := fun m ↦ by
    induction m with
    | zero => simp [l]; ring
    | succ m ih =>
      have hl0 : l (m + 1) 0 = (l m 0 + l m 1) / 2 + (ω (m + 2) - 1 / 2) := by
        simp only [l, rcdUpdate_succ, Pi.add_apply, havg_mul, erratum3Noise_zero]; ring
      have hl1 : l (m + 1) 1 = (l m 0 + l m 1) / 2 + (ω (m + 1) - 1 / 2) := by
        simp only [l, rcdUpdate_succ, Pi.add_apply, havg_mul, erratum3Noise_one]; ring
      rw [hl0, hl1, Finset.sum_Icc_succ_top (by omega)]; push_cast; linarith
  have hsum_fin : ∀ m : ℕ, (∑ r : Fin (m + 3),
      (if r.1 = 0 then (1 / 2 : ℝ) else if r.1 = m + 1 then 1 / 2 else 1) * ω r.1) =
      (1 / 2 : ℝ) * ω 0 + (∑ j ∈ Finset.Icc 1 m, ω j) +
        (1 / 2 : ℝ) * ω (m + 1) + ω (m + 2) := fun m ↦ by
    induction m with
    | zero => simp [Fin.sum_univ_three]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc (n := m + 3), Fin.sum_univ_castSucc (n := m + 2)]
      rw [Fin.sum_univ_castSucc (n := m + 2), Fin.sum_univ_castSucc (n := m + 1)] at ih
      simp only [Fin.val_last, Fin.val_castSucc] at ih ⊢
      have hcongr : (∑ r : Fin (m + 2),
          (if r.1 = 0 then (1 / 2 : ℝ) else if r.1 = m + 1 + 1 then 1 / 2 else 1) * ω r.1) =
          (∑ r : Fin (m + 1),
            (if r.1 = 0 then (1 / 2 : ℝ) else if r.1 = m + 1 then 1 / 2 else 1) * ω r.1) +
            ω (m + 1) := by
        rw [Fin.sum_univ_castSucc (n := m + 1)]; simp only [Fin.val_last, Fin.val_castSucc]
        congr 1
        · exact Finset.sum_congr rfl fun r _ ↦ by
            simp [show r.1 ≠ m + 1 by omega, show r.1 ≠ m + 1 + 1 by omega]
        · simp
      rw [hcongr, Finset.sum_Icc_succ_top (by omega)]
      simp only [↓reduceIte, show m + 3 ≠ 0 by omega, show m + 3 ≠ m + 1 + 1 by omega,
        show m + 2 ≠ 0 by omega, show m + 2 = m + 1 + 1 by rfl, show m + 2 ≠ m + 1 by omega,
        show m + 1 ≠ 0 by omega, one_mul] at ih ⊢
      linarith
  have hl0_succ : l (k + 1) 0 = (l k 0 + l k 1) / 2 + (ω (k + 2) - 1 / 2) := by
    simp only [l, rcdUpdate_succ, Pi.add_apply, havg_mul, erratum3Noise_zero]; ring
  rw [hsum_fin k]; change l (k + 1) 0 = _; rw [hl0_succ, havg k]; ring

private lemma erratum3_probFalseAlarm_succ (k : ℕ) :
    probFalseAlarm erratum3Measure 0
        (fun m ω ↦ rcdUpdate erratum3Weight (fun _ _ ↦ 1) (fun t i ↦ erratum3Noise i t ω) m)
        0 (k + 1) =
      gaussianQ (((k : ℝ) + 2) / (2 * Real.sqrt ((k : ℝ) + 3 / 2))) := by
  let c : Fin (k + 3) → ℝ :=
    fun r ↦ if r.1 = 0 then (1 / 2 : ℝ) else if r.1 = k + 1 then 1 / 2 else 1
  let v : ℝ := (k : ℝ) + 3 / 2
  have hv_pos : 0 < v := by dsimp [v]; positivity
  let σ : ℝ := Real.sqrt v
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hc_sq : ∑ r : Fin (k + 3), (c r) ^ 2 = v := by
    rw [Fin.sum_univ_castSucc (n := k + 2), Fin.sum_univ_castSucc (n := k + 1),
      Fin.sum_univ_succ (n := k)]
    have hmid : (∑ j : Fin k, (c j.succ.castSucc.castSucc) ^ 2) = (k : ℝ) := by
      have h1 : ∀ j : Fin k, (c j.succ.castSucc.castSucc) ^ 2 = 1 := fun j ↦ by
        have hlt := j.isLt
        dsimp only [c]
        split_ifs with h0 hk
        · simp at h0
        · exfalso; simp at hk; omega
        · norm_num
      simp_rw [h1]; simp
    rw [hmid]; simp only [c, Fin.val_last, Fin.val_castSucc, Fin.val_zero, ↓reduceIte,
      show k + 2 ≠ 0 by omega, show k + 2 ≠ k + 1 by omega, show k + 1 ≠ 0 by omega, v]; ring
  let X : (ℕ → ℝ) → (Fin (k + 3) → ℝ) := fun ω r ↦ ω r.1
  have hindepX : iIndepFun (fun (r : Fin (k + 3)) (ω : ℕ → ℝ) ↦ ω r.1) erratum3Measure :=
    erratum3_coord_iIndepFun.precomp Fin.val_injective
  have hGX : HasGaussianLaw X erratum3Measure :=
    iIndepFun.hasGaussianLaw (fun r ↦ (erratum3_coord_hasLaw r.1).hasGaussianLaw) hindepX
  have hX_mean : vecMean erratum3Measure X = 0 := funext fun r ↦ erratum3_coord_integral_zero r.1
  have hX_cov : vecCov erratum3Measure X = 1 := by
    ext r s; rw [vecCov_apply]
    by_cases hrs : r = s
    · subst hrs; rw [Matrix.one_apply_eq, covariance_self (hGX.eval r).aemeasurable]
      exact erratum3_coord_var_one r.1
    · rw [Matrix.one_apply_ne hrs]
      exact (hindepX.indepFun hrs).covariance_eq_zero (hGX.eval r).memLp_two (hGX.eval s).memLp_two
  let M : Matrix (Fin 1) (Fin (k + 3)) ℝ := Matrix.of fun _ r ↦ c r / σ
  let Z : (ℕ → ℝ) → ℝ := fun ω ↦ (M *ᵥ X ω) 0
  have hGZ : HasGaussianLaw Z erratum3Measure :=
    (hGX.map M.mulVecLin.toContinuousLinearMap).eval 0
  have hZ_mean : erratum3Measure[Z] = 0 := by
    have hm := congrFun (vecMean_mulVec M (fun r ↦ (hGX.eval r).integrable)) 0
    rw [hX_mean, Matrix.mulVec_zero, Pi.zero_apply] at hm; simpa [vecMean_apply, Z] using hm
  have hZ_var : Var[Z; erratum3Measure] = 1 := by
    have hc := congrFun (congrFun (vecCov_mulVec M (fun r ↦ (hGX.eval r).memLp_two)) 0) 0
    rw [hX_cov, Matrix.mul_one, Matrix.mul_apply, vecCov_apply,
      covariance_self hGZ.aemeasurable] at hc
    simp only [M, Matrix.of_apply, Matrix.transpose_apply, ← sq, div_pow, ← Finset.sum_div,
      hc_sq] at hc
    rwa [Real.sq_sqrt hv_pos.le, div_self hv_pos.ne'] at hc
  have hmap : erratum3Measure.map Z = gaussianReal 0 1 := by
    rw [hGZ.map_eq_gaussianReal, hZ_mean, hZ_var, Real.toNNReal_one]
  let t : ℝ := ((k : ℝ) + 2) / (2 * σ)
  have hset : {ω : ℕ → ℝ |
      0 ≤ rcdUpdate erratum3Weight (fun _ _ ↦ 1) (fun m i ↦ erratum3Noise i m ω) (k + 1) 0} =
      Z ⁻¹' Set.Ici t := by
    ext ω; simp only [Set.mem_preimage, Set.mem_Ici]
    change 0 ≤ rcdUpdate erratum3Weight (fun _ _ ↦ 1) (fun m i ↦ erratum3Noise i m ω) (k + 1) 0 ↔
      t ≤ Z ω
    rw [erratum3_rcd_closed_form]
    have hlin : (∑ r : Fin (k + 3), c r * ω r.1) = σ * Z ω := by
      simp only [Z, M, X, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by field_simp [hσ_pos.ne']
    change 0 ≤ (∑ r : Fin (k + 3), c r * ω r.1) - ((k : ℝ) + 2) / 2 ↔ t ≤ Z ω
    rw [hlin]; dsimp [t]; rw [div_le_iff₀ (mul_pos two_pos hσ_pos)]
    constructor <;> intro h <;> nlinarith
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [probFalseAlarm_def, hset]
  simp only [Measure.real,
    ← Measure.map_apply_of_aemeasurable hGZ.aemeasurable measurableSet_Ici, hmap]
  change (gaussianReal 0 1).real (Set.Ici t) = gaussianQ t
  rw [measureReal_congr Ioi_ae_eq_Ici.symm, ← gaussianQ_eq_measureReal_Ioi]

/-- **Erratum 3 counterexample**: on $N = 2$ with complete graph $G = \top$, equal-averaging
weights `erratum3Weight`, lag-shifted Gaussian noise `erratum3Noise`, constant signal
$\theta_i(k) = 1$, and threshold $\gamma = 0$, `Assumption2`, `HasEqualTimeSpatialIndep`, locally
white $\mathcal{N}(0, I_{k+1})$ agent laws, and `HasEnergyGrowth` ($\alpha = 2$) all hold, yet
$-\log \mathbb{P}_{F,0}(k) / (k + 1) \to 1/8 \ne 2/8 = 1/4$. -/
theorem erratum3_equal_time_spatial_indep_counterexample :
    let θ : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1
    let thetaHat : ℕ → Fin 2 → ℝ := fun m i ↦
      whitenStep (choleskyFactor erratum3Measure erratum3Noise i m (erratum3_noiseCov_posDef i m))
        (θ i)
    let lH0 : ℕ → (ℕ → ℝ) → Fin 2 → ℝ := fun k ω ↦
      rcdUpdate erratum3Weight thetaHat
        (fun m i ↦ whitenStep
          (choleskyFactor erratum3Measure erratum3Noise i m (erratum3_noiseCov_posDef i m))
          (fun t ↦ erratum3Noise i t ω)) k
    Assumption2 (⊤ : SimpleGraph (Fin 2)) erratum3Weight ∧
      HasEqualTimeSpatialIndep erratum3Measure erratum3Noise ∧
      (∀ i k,
        HasGaussianLaw (fun ω (r : Fin (k + 1)) ↦ erratum3Noise i r.1 ω) erratum3Measure ∧
          ∫ ω, erratum3Noise i k ω ∂erratum3Measure = 0 ∧
          noiseCov erratum3Measure erratum3Noise i k = 1) ∧
      HasEnergyGrowth thetaHat 2 TimeScaling.regimeA ∧
      Tendsto
        (fun k ↦ -Real.log (probFalseAlarm erratum3Measure 0 lH0 0 k) /
          TimeScaling.regimeA.eval k)
        atTop (𝓝 (1 / 8 : ℝ)) ∧
      (1 / 8 : ℝ) ≠ (2 : ℝ) / 8 := by
  intro θ thetaHat lH0
  have hthetaHat : thetaHat = fun _ _ ↦ 1 := by
    ext m i; simp [thetaHat, θ, whitenStep_def, erratum3_choleskyFactor_eq_one]
  have hyHat : ∀ (m : ℕ) (i : Fin 2) (ω : ℕ → ℝ),
      whitenStep (choleskyFactor erratum3Measure erratum3Noise i m (erratum3_noiseCov_posDef i m))
        (fun t ↦ erratum3Noise i t ω) = erratum3Noise i m ω := fun m i ω ↦ by
    simp [whitenStep_def, erratum3_choleskyFactor_eq_one]
  have hlH0 : lH0 = fun k ω ↦
      rcdUpdate erratum3Weight (fun _ _ ↦ 1) (fun m i ↦ erratum3Noise i m ω) k := by
    ext k ω i; simp [lH0, hthetaHat, hyHat]
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [assumption2_def]; refine ⟨inferInstance, ⟨fun i j ↦ ?_⟩, ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; exact SimpleGraph.Reachable.refl i
      · exact SimpleGraph.Adj.reachable (by simp [hij])
    · rw [isNetworkSparse_def]; intro i j hij hadj; exact absurd (by simp [hij]) hadj
    · obtain ⟨S, hS⟩ := Matrix.exists_isDisagreementBasis (ι := Fin 2)
      rw [hasConsensusEigenDecomp_def]
      refine ⟨S, 0, hS, fun _ ↦ by norm_num, ?_⟩
      rw [show (0 : Fin (Fintype.card (Fin 2) - 1) → ℝ) = fun _ ↦ 0 from rfl,
        Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      ext i j; simp [Matrix.vecMulVec_apply, Matrix.consensusUnitVec_apply, ← mul_inv]
  · rw [hasEqualTimeSpatialIndep_def]; intro k
    let f : Fin 2 → ℕ := fun i ↦ if i = 0 then k + 1 else k
    have hf : Function.Injective f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    exact (erratum3_coord_iIndepFun.precomp hf).congr fun i ↦
      Eventually.of_forall fun ω ↦ by fin_cases i <;> simp [f]
  · intro i k; refine ⟨erratum3_hasGaussianLaw i k, ?_, erratum3_noiseCov_eq_one i k⟩
    fin_cases i
    · exact erratum3_coord_integral_zero (k + 1)
    · exact erratum3_coord_integral_zero k
  · rw [hasEnergyGrowth_def]; refine ⟨by norm_num, ?_⟩
    have hzero : (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i : Fin 2, (thetaHat m i) ^ 2) -
        2 * TimeScaling.regimeA.eval k) = 0 := by ext k; simp [hthetaHat]; ring
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  · rw [hlH0, ← tendsto_add_atTop_iff_nat 1]
    let u : ℕ → ℝ := fun k ↦ (2 * Real.sqrt (((k : ℝ) + 3 / 2) / ((k : ℝ) + 2)))⁻¹
    let v : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
    have hv_atTop : Tendsto v atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hratio : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 3 / 2) / ((k : ℝ) + 2))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (1 / 2) / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hv_atTop)
      rw [sub_zero] at h1; refine h1.congr fun k ↦ ?_
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk2]; ring
    have hu_lim : Tendsto u atTop (𝓝 (1 / 2 : ℝ)) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ (2 * Real.sqrt x)⁻¹) 1 :=
        (continuousAt_const.mul Real.continuous_sqrt.continuousAt).inv₀ (by norm_num)
      simpa [u, Function.comp_def] using hcont.tendsto.comp hratio
    have hlem2 := lemma2_gaussianQ_asymptotic_eventually (by norm_num : (0 : ℝ) < 1 / 2)
      hu_lim hv_atTop
    rw [show ((1 / 2 : ℝ) ^ 2 / 2) = (1 / 8 : ℝ) by norm_num] at hlem2
    refine hlem2.congr fun k ↦ ?_
    have hk2 : 0 < (k : ℝ) + 2 := by positivity
    have hk3 : 0 < (k : ℝ) + 3 / 2 := by positivity
    have huv : u k * Real.sqrt (v k) =
        ((k : ℝ) + 2) / (2 * Real.sqrt ((k : ℝ) + 3 / 2)) := by
      dsimp [u, v]; rw [Real.sqrt_div hk3.le]
      have hs2 := Real.mul_self_sqrt hk2.le
      field_simp [(Real.sqrt_pos.mpr hk2).ne', (Real.sqrt_pos.mpr hk3).ne']; linarith
    rw [huv, ← erratum3_probFalseAlarm_succ k]
    simp [v, TimeScaling.eval_regimeA, add_assoc]; norm_num

/-! ### 4. Erratum 4: Lemma 1 Initial Condition and Eq. (803) Mean Index Shift -/

/-- **Erratum 4 (Part 1 — Lemma 1 counterexample)**: without $v(0) = 0$, $v(k + 1) = \mathcal{W}
v(k) + u(k)$ on $n = 1$, $\mathcal{W} = I_1$, $u(0) = 1$, $u(k + 1) = 0$, $v(0) = 1$,
$v(k + 1) = 2$ satisfies Lemma 1's hypotheses ($\theta = 1$, $f = f_b$) yet $v(k)/f_b(k) \to 2 \ne
1$. -/
theorem erratum4_lemma1_unconstrained_init_counterexample :
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
    let v : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 2
    HasConsensusEigenDecomp W ∧
      (∀ k : ℕ, v (k + 1) = W *ᵥ v k + u k) ∧
      (∀ k i, 0 ≤ u k i) ∧
      ((fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i : Fin 1, u m i) -
          1 * TimeScaling.regimeB.eval k) =o[atTop] TimeScaling.regimeB.eval) ∧
      Tendsto (fun k ↦ v k 0 / TimeScaling.regimeB.eval k) atTop (𝓝 2) ∧
      (2 : ℝ) ≠ (1 : ℝ) / Fintype.card (Fin 1) := by
  intro W u v
  refine ⟨?_, ?_, fun k _ ↦ by dsimp [u]; split_ifs <;> norm_num, ?_, ?_, by norm_num⟩
  · obtain ⟨S, hS⟩ := Matrix.exists_isDisagreementBasis (ι := Fin 1)
    rw [hasConsensusEigenDecomp_def]
    refine ⟨S, 0, hS, fun j ↦ Fin.elim0 j, ?_⟩
    rw [show (0 : Fin (Fintype.card (Fin 1) - 1) → ℝ) = fun _ ↦ 0 from rfl,
      Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    ext i j; fin_cases i; fin_cases j
    simp [W, Matrix.vecMulVec_apply, Matrix.consensusUnitVec_apply]
  · intro k; ext i; fin_cases i; cases k <;> simp [W, u, v]; norm_num
  · have hzero : (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i : Fin 1, u m i) -
        1 * TimeScaling.regimeB.eval k) = 0 := by
      ext k
      have hsum : ∑ m ∈ Finset.range (k + 1), u m 0 = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [u]
        · intro m _ hm; simp [u, hm]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
      simp [hsum]
    rw [hzero]; exact Asymptotics.isLittleO_zero _ _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk; simp [v, show k ≠ 0 by omega]

/-- **Erratum 4 (Part 2 — Lemma 1 sharp repair with $v(0) = 0$)**: adding $v(0) = 0$ to
$v(k + 1) = \mathcal{W} v(k) + u(k)$ yields $v(k) / f(k) \to (\theta / |\iota|) \mathbf{1}$. -/
theorem lemma1_consensus_recursion_zero_init {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : Matrix ι ι ℝ} {u v : ℕ → ι → ℝ} {θ : ℝ} {reg : TimeScaling}
    (hW : HasConsensusEigenDecomp W) (hv0 : v 0 = 0)
    (hrec : ∀ k : ℕ, v (k + 1) = W *ᵥ v k + u k)
    (hu_nonneg : ∀ k i, 0 ≤ u k i)
    (hsum : (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i, u m i) - θ * reg.eval k) =o[atTop]
      reg.eval) :
    Tendsto (fun k i ↦ v k i / reg.eval k) atTop (𝓝 (fun _ ↦ θ / Fintype.card ι)) := by
  have hv_eq : ∀ k : ℕ, v (k + 1) = consensusRec W u k := fun k ↦ by
    induction k with
    | zero => rw [hrec 0, hv0, Matrix.mulVec_zero, zero_add, consensusRec_zero]
    | succ k ih => rw [hrec (k + 1), ih, consensusRec_succ]
  have hratio : Tendsto (fun k : ℕ ↦ reg.eval k / reg.eval (k + 1)) atTop (𝓝 1) := by
    cases reg with
    | regimeA =>
      have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
      rw [sub_zero] at h1; refine h1.congr fun k ↦ ?_
      simp only [TimeScaling.eval_regimeA, Nat.cast_add, Nat.cast_one]
      have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [hk2]; ring
    | regimeB => simp
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have hbase := (lemma1_consensus_recursion_entry hW hu_nonneg hsum i).mul hratio
  rw [mul_one] at hbase; refine hbase.congr fun k ↦ ?_
  rw [hv_eq k]; field_simp [(reg.eval_pos k).ne', (reg.eval_pos (k + 1)).ne']

/-- **Erratum 4 (Part 3 — Eq. (803) $H_1$-mean index mismatch)**: for $N = 1$, $W = I_1$,
$\widehat\theta_0(0) = 1$, $\widehat\theta_0(k + 1) = 0$, the actual $H_1$ mean
$\mathbb{E}_{H_1}[l_0(1)]$ is $1/2$, whereas eq. (803) initialized at $\mu(0) = 1/2$ gives
$\mu_0(1) = 1 \ne 1/2$. -/
theorem erratum4_rcd_mean_eq803_mismatch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {eps : Fin 1 → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    {μ : ℕ → Fin 1 → ℝ} (hμ0 : μ 0 = fun _ ↦ (1 / 2 : ℝ))
    (hμ_eq803 : ∀ k : ℕ,
      μ (k + 1) = (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ μ k +
        fun _ ↦ ((if k = 0 then (1 : ℝ) else 0) : ℝ) ^ 2 / 2) :
    let thetaHat : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
    (∫ ω, rcdUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ) thetaHat
        (fun m i ↦ thetaHat m i + eps i m ω) 1 0 ∂P) = 1 / 2 ∧
      μ 1 0 = 1 ∧
      (∫ ω, rcdUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ) thetaHat
          (fun m i ↦ thetaHat m i + eps i m ω) 1 0 ∂P) ≠ μ 1 0 := by
  intro thetaHat; rw [isStandardGaussianWGN_def] at heps
  have : IsProbabilityMeasure P := heps.1.isProbabilityMeasure
  have hl0 := heps.2 0 0
  have hrcd1 : (fun ω ↦ rcdUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ) thetaHat
      (fun m i ↦ thetaHat m i + eps i m ω) 1 0) = fun ω ↦ eps 0 0 ω + (1 / 2 : ℝ) := by
    ext ω; simp [thetaHat]; ring
  have hactual : (∫ ω, rcdUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ) thetaHat
      (fun m i ↦ thetaHat m i + eps i m ω) 1 0 ∂P) = 1 / 2 := by
    rw [hrcd1, integral_add hl0.hasGaussianLaw.integrable (integrable_const _),
      hl0.integral_eq, integral_id_gaussianReal, zero_add, integral_const]; simp
  have hmu1 : μ 1 0 = 1 := by have h := congrFun (hμ_eq803 0) 0; rw [hμ0] at h; simp at h; linarith
  exact ⟨hactual, hmu1, by rw [hactual, hmu1]; norm_num⟩

private lemma integrable_mulVec_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ) {x : Ω → Fin N → ℝ}
    (hx : ∀ j, Integrable (fun ω ↦ x ω j) P) (i : Fin N) :
    Integrable (fun ω ↦ (W *ᵥ x ω) i) P := by
  have h : Integrable (∑ j : Fin N, fun ω ↦ W i j * x ω j) P :=
    Finset.sum_induction _ (fun g ↦ Integrable g P) (fun _ _ ha hb ↦ ha.add hb)
      (integrable_zero _ _ _) fun j _ ↦ (hx j).const_mul (W i j)
  refine h.congr (Eventually.of_forall fun ω ↦ ?_)
  simp [Matrix.mulVec, dotProduct]

private lemma rcdUpdate_integrable_h1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    (W : Matrix (Fin N) (Fin N) ℝ) (thetaHat : ℕ → Fin N → ℝ) (k : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ rcdUpdate W thetaHat (fun m j ↦ thetaHat m j + eps j m ω) k i) P := by
  rw [isStandardGaussianWGN_def] at heps
  have : IsProbabilityMeasure P := heps.1.isProbabilityMeasure
  induction k generalizing i with
  | zero =>
    have h0 : (fun ω ↦ rcdUpdate W thetaHat (fun m j ↦ thetaHat m j + eps j m ω) 0 i) =
        fun ω ↦ thetaHat 0 i * eps i 0 ω + (thetaHat 0 i) ^ 2 / 2 := by ext ω; simp; ring
    rw [h0]; exact (((heps.2 i 0).hasGaussianLaw.integrable).const_mul _).add (integrable_const _)
  | succ k ih =>
    have hsucc : (fun ω ↦ rcdUpdate W thetaHat (fun m j ↦ thetaHat m j + eps j m ω) (k + 1) i) =
        fun ω ↦ (W *ᵥ rcdUpdate W thetaHat (fun m j ↦ thetaHat m j + eps j m ω) k) i +
          (thetaHat (k + 1) i * eps i (k + 1) ω + (thetaHat (k + 1) i) ^ 2 / 2) := by
      ext ω; simp; ring
    rw [hsucc]; exact (integrable_mulVec_apply W ih i).add
      ((((heps.2 i (k + 1)).hasGaussianLaw.integrable).const_mul _).add (integrable_const _))

/-- **Erratum 4 (Part 4 — Sharp repaired $H_1$-mean recursion)**: under $H_1$ with standard
Gaussian WGN $\epsilon$, $\mu_i(k) := \mathbb{E}_{H_1}[l_i(k)]$ obeys
$\mu(0) = \frac{1}{2}\widehat\Theta(0)^2 \mathbf{1}$ and
$\mu(k + 1) = W \mu(k) + \frac{1}{2}\widehat\Theta(k + 1)^2 \mathbf{1}$ for all $k \ge 0$. -/
theorem erratum4_rcd_mean_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {eps : Fin N → ℕ → Ω → ℝ} (heps : IsStandardGaussianWGN P eps)
    (W : Matrix (Fin N) (Fin N) ℝ) (thetaHat : ℕ → Fin N → ℝ) :
    let μ : ℕ → Fin N → ℝ := fun k i ↦
      ∫ ω, rcdUpdate W thetaHat (fun m j ↦ thetaHat m j + eps j m ω) k i ∂P
    μ 0 = (fun i ↦ (thetaHat 0 i) ^ 2 / 2) ∧
      ∀ k : ℕ, μ (k + 1) = W *ᵥ μ k + fun i ↦ (thetaHat (k + 1) i) ^ 2 / 2 := by
  intro μ; have heps_orig := heps; rw [isStandardGaussianWGN_def] at heps
  have : IsProbabilityMeasure P := heps.1.isProbabilityMeasure
  refine ⟨?_, fun k ↦ ?_⟩
  · ext i
    have h0 : (fun ω ↦ rcdUpdate W thetaHat (fun m j ↦ thetaHat m j + eps j m ω) 0 i) =
        fun ω ↦ thetaHat 0 i * eps i 0 ω + (thetaHat 0 i) ^ 2 / 2 := by ext ω; simp; ring
    dsimp [μ]
    rw [h0, integral_add (((heps.2 i 0).hasGaussianLaw.integrable).const_mul _)
      (integrable_const _), integral_const_mul, (heps.2 i 0).integral_eq, integral_id_gaussianReal,
      mul_zero, zero_add, integral_const]; simp
  · ext i
    let l := fun ω ↦ rcdUpdate W thetaHat (fun m j ↦ thetaHat m j + eps j m ω) k
    have hl_int : ∀ j, Integrable (fun ω ↦ l ω j) P :=
      fun j ↦ rcdUpdate_integrable_h1 heps_orig W thetaHat k j
    have hWl_mean : ∫ ω, (W *ᵥ l ω) i ∂P = (W *ᵥ μ k) i := by
      have hm := congrFun (vecMean_mulVec W hl_int) i
      have hvl : vecMean P l = μ k := funext fun j ↦ rfl
      rw [vecMean_apply, hvl] at hm
      exact hm
    have hinno_int : Integrable
        (fun ω ↦ thetaHat (k + 1) i * eps i (k + 1) ω + (thetaHat (k + 1) i) ^ 2 / 2) P :=
      (((heps.2 i (k + 1)).hasGaussianLaw.integrable).const_mul _).add (integrable_const _)
    have hsucc : (fun ω ↦ rcdUpdate W thetaHat (fun m j ↦ thetaHat m j + eps j m ω) (k + 1) i) =
        fun ω ↦ (W *ᵥ l ω) i +
          (thetaHat (k + 1) i * eps i (k + 1) ω + (thetaHat (k + 1) i) ^ 2 / 2) := by
      ext ω; simp [l]; ring
    change ∫ ω, rcdUpdate W thetaHat (fun m j ↦ thetaHat m j + eps j m ω) (k + 1) i ∂P =
      (W *ᵥ μ k) i + (thetaHat (k + 1) i) ^ 2 / 2
    rw [hsucc, integral_add (integrable_mulVec_apply W hl_int i) hinno_int, hWl_mean,
      integral_add (((heps.2 i (k + 1)).hasGaussianLaw.integrable).const_mul _)
        (integrable_const _), integral_const_mul, (heps.2 i (k + 1)).integral_eq,
      integral_id_gaussianReal, mul_zero, zero_add, integral_const]
    simp

end Papers.arxiv_2304_07225
