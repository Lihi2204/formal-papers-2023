module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Yang Li, Dongzhu Liu, Richeng
   Jin, Guangxu Zhu, Caijun Zhong, Tony Q. S. Quek, "Joint Compression and Deadline Optimization
   for Wireless Federated Learning", arXiv:2305.03969 (v2), https://arxiv.org/abs/2305.03969.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WaterfillSparsification
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2305_03969.SystemModel

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Variance-Optimal Stochastic Sparsification and Unbiased Gradient Aggregation

Formalization of variance-optimal coordinatewise stochastic sparsification, sparse index-value
vector coding, $L^2$ and in-probability Law of Large Numbers convergence for the sparsified
support ratio, exact and relaxed compression variance bounds, inverse-probability weighted global
gradient aggregation, and a joint multi-device non-vacuity witness from Zhang, Li, Liu, Jin, Zhu,
Zhong, and Quek, *Joint Compression and Deadline Optimization for Wireless Federated Learning*
(`arXiv:2305.03969v2`, Sections 2.3, 3.1.1, 3.1.3, and Appendix A).

## Main declarations

- `sparsifyProb`, `sparsifyProb_waterfill_eq`, `problemP1_optimal`, `problemP1_unique`:
  variance-optimal coordinatewise Bernoulli retention probabilities, global KKT optimality, and
  active-support uniqueness.
- `compressEncode`, `compressVec`, `compressVec_eq_stochasticSparsify`, `compressor_unbiased`,
  `compressVec_unbiased`, `expected_upload_bits_eq`, `expected_upload_bits_optimal_eq`:
  lossless sparse index-value coding, unbiased reconstruction, and upload bit budget $b r S$.
- `ae_zero_or_one_bernoulliMaskLaw`, `ae_card_sparseEncode_stochasticSparsify_eq_sum`,
  `variance_sparseEncode_ratio_eq`, `variance_sparseEncode_ratio_le`,
  `prob_abs_sparseEncode_ratio_sub_le`, `tendsto_l2_sparseEncode_ratio`,
  `tendsto_inProb_sparseEncode_ratio`, `tendsto_l2_compressEncode_ratio`,
  `tendsto_inProb_compressEncode_ratio`: $L^2$ and in-probability Law of Large Numbers for
  $\|\mathrm{Comp}(\mathbf{g}, r)\|_0 / S \to \sum_{i=1}^S p_i / S$ as $S \to \infty$.
- `gradientShapeFactor`, `lemma1_variance_exact_and_relaxed`: gradient shape factor
  $a = \|\mathbf{g}\|_1^2 / (S \|\mathbf{g}\|_2^2) \in [0, 1]$, exact water-filling tail variance,
  unclipped closed form $(a / r - 1)\|\mathbf{g}\|^2$, and universal Cauchy-Schwarz lower bound.
- `receivedGradient`, `aggregatedGradient`, `aggregatedGradient_eq_sum_deviceWeight`,
  `aggregatedGradient_unbiased`: inverse-probability weighted global gradient aggregation.
- `canonicalFeelSystem`, `canonicalFactor`, `canonicalCov`, `canonicalCov_posSemidef`,
  `CanonicalChanSpace`, `CanonicalAggSpace`, `canonicalSuccProb`, `canonicalFeelSystem_nonvacuous`:
  explicit non-degenerate two-device wireless federated learning witness.

## Source correspondence

- `JCDO_formal_paper_final.tex` (`arXiv:2305.03969v2`):
  - Section 2.3 (`\label{subsec: compression model}`, `\label{eq: definition of the compressor}`
    line 470, LLN statement line 482, variance minimization lines 487--496 noting v2 drops the
    `\mathscr{P}_1:` prefix here, `\label{eq:coding process}` line 501): `sparsifyProb`,
    `sparsifyProb_waterfill_eq`, `problemP1_optimal`, `problemP1_unique`, `compressEncode`,
    `compressVec`, `expected_upload_bits_eq`, `expected_upload_bits_optimal_eq`,
    `ae_zero_or_one_bernoulliMaskLaw`, `ae_card_sparseEncode_stochasticSparsify_eq_sum`,
    `variance_sparseEncode_ratio_eq`, `variance_sparseEncode_ratio_le`,
    `prob_abs_sparseEncode_ratio_sub_le`, `tendsto_l2_sparseEncode_ratio`,
    `tendsto_inProb_sparseEncode_ratio`, `tendsto_l2_compressEncode_ratio`,
    `tendsto_inProb_compressEncode_ratio`.
  - Section 3.1.1 (`\label{lemma: cmopressor properties}` lines 541--547) & Appendix A
    (lines 1413--1464, `\label{eq:lambda close form solution}` line 1424,
    `\label{eq:middle equation of comp}` line 1431): `gradientShapeFactor`,
    `compressor_unbiased`, `compressVec_unbiased`, `lemma1_variance_exact_and_relaxed`.
  - Section 3.1.3 (`\label{eq:received gradient expression}` line 623,
    `\label{eq:aggregation scheme}` line 637): `receivedGradient`, `aggregatedGradient`,
    `aggregatedGradient_unbiased`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ProbabilityTheory

namespace Papers.arxiv_2305_03969

/-! ### 1. Stochastic Sparsification, Sparse Coding & Compression Variance -/

/-- Variance-optimal coordinatewise sparsification probabilities `p_i^*` for gradient `g` under
sparsity ratio `r` (expected support budget `r * S`). -/
def sparsifyProb {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) (r : ℝ) : Fin S → ℝ :=
  Optimization.optimalSparsifyProb g (r * (S : ℝ))

/-- Definitional equality for `sparsifyProb`. -/
theorem sparsifyProb_def {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) (r : ℝ) :
    sparsifyProb g r = Optimization.optimalSparsifyProb g (r * (S : ℝ)) := by rfl

/-- Coordinate evaluation of `sparsifyProb`. -/
@[simp, grind =]
theorem sparsifyProb_apply {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) (r : ℝ) (i : Fin S) :
    sparsifyProb g r i = Optimization.optimalSparsifyProb g (r * (S : ℝ)) i := by rfl

/-- Water-filling characterization of `sparsifyProb`: when `0 < S`, `0 < r`, and `r * S` is
strictly below `|supp(g)|`, every coordinate probability has the clipped form `min (|g i| / λ) 1`
with `λ = waterfillThreshold g (r * S)` and average retention ratio `r`. -/
theorem sparsifyProb_waterfill_eq {S : ℕ} (hS : 0 < S) (g : EuclideanSpace ℝ (Fin S))
    {r : ℝ} (hr : 0 < r)
    (hlt : r * (S : ℝ) < ((Finset.univ.filter (fun j : Fin S ↦ g j ≠ 0)).card : ℝ)) :
    (∀ i : Fin S,
      sparsifyProb g r i = min (|g i| / Optimization.waterfillThreshold g (r * (S : ℝ))) 1) ∧
    (∑ i : Fin S, sparsifyProb g r i) / (S : ℝ) = r := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  refine ⟨fun i ↦ by rw [sparsifyProb_apply]; exact
      Optimization.optimalSparsifyProb_apply_of_lt_card g hlt i, ?_⟩
  rw [sparsifyProb_def, Optimization.sum_optimalSparsifyProb_eq_min g (mul_pos hr hS_pos).le,
    min_eq_left hlt.le, mul_div_cancel_right₀ r hS_pos.ne']

/-- Sparse index-value encoding of a stochastically sparsified gradient vector. -/
def compressEncode {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) (r : ℝ)
    (ω : Fin S → ℝ) : Finset (Fin S × ℝ) :=
  Optimization.sparseEncode (Optimization.stochasticSparsify g (sparsifyProb g r) ω)

/-- Definitional equality for `compressEncode`. -/
theorem compressEncode_def {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) (r : ℝ) (ω : Fin S → ℝ) :
    compressEncode g r ω =
      Optimization.sparseEncode (Optimization.stochasticSparsify g (sparsifyProb g r) ω) := by rfl

/-- Reconstructed sparse gradient vector obtained by decoding `compressEncode g r ω`. -/
def compressVec {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) (r : ℝ)
    (ω : Fin S → ℝ) : EuclideanSpace ℝ (Fin S) :=
  Optimization.sparseDecode (compressEncode g r ω)

/-- Definitional equality for `compressVec`. -/
theorem compressVec_def {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) (r : ℝ) (ω : Fin S → ℝ) :
    compressVec g r ω = Optimization.sparseDecode (compressEncode g r ω) := by rfl

/-- Lossless sparse coding-decoding identity:
`compressVec g r ω = Optimization.stochasticSparsify g (sparsifyProb g r) ω`. -/
@[simp]
theorem compressVec_eq_stochasticSparsify {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) (r : ℝ)
    (ω : Fin S → ℝ) :
    compressVec g r ω = Optimization.stochasticSparsify g (sparsifyProb g r) ω := by
  rw [compressVec_def, compressEncode_def, Optimization.sparseDecode_sparseEncode]

/-- Gradient uniformity shape factor `a = (∑ i, |g i|) ^ 2 / (S * ∑ i, g i ^ 2)`. -/
def gradientShapeFactor {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) : ℝ :=
  Optimization.sparsifyShapeFactor g

/-- Definitional equality for `gradientShapeFactor`. -/
theorem gradientShapeFactor_def {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) :
    gradientShapeFactor g = Optimization.sparsifyShapeFactor g := by rfl

/-- Nonnegativity of `gradientShapeFactor`. -/
theorem gradientShapeFactor_nonneg {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) :
    0 ≤ gradientShapeFactor g := by
  rw [gradientShapeFactor_def]; exact Optimization.sparsifyShapeFactor_nonneg g

/-- Unit upper bound `gradientShapeFactor g ≤ 1`. -/
theorem gradientShapeFactor_le_one {S : ℕ} (g : EuclideanSpace ℝ (Fin S)) :
    gradientShapeFactor g ≤ 1 := by
  rw [gradientShapeFactor_def]; exact Optimization.sparsifyShapeFactor_le_one g

private lemma sum_filter_ne_zero_fin {S : ℕ} (g : Fin S → ℝ) (f : Fin S → ℝ)
    (hf0 : ∀ i, g i = 0 → f i = 0) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), f i = ∑ i : Fin S, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ g i ≠ 0)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hf0 i (not_not.mp (Finset.mem_filter.mp hi).2)
  rw [h0, add_zero]

/-- Karush-Kuhn-Tucker global optimality of `sparsifyProb g r` for minimizing expected squared
compression error subject to `(∑ i, p i) / S ≤ r` and `0 ≤ p i ≤ 1`. -/
theorem problemP1_optimal {S : ℕ} (hS : 0 < S) (g : EuclideanSpace ℝ (Fin S)) (r : ℝ)
    {p : Fin S → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_avg : (∑ i : Fin S, p i) / (S : ℝ) ≤ r) :
    ∫ ω, ‖Optimization.stochasticSparsify g (sparsifyProb g r) ω - g‖ ^ 2
        ∂(Optimization.bernoulliMaskLaw (sparsifyProb g r)) ≤
      ∫ ω, ‖Optimization.stochasticSparsify g p ω - g‖ ^ 2
        ∂(Optimization.bernoulliMaskLaw p) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hp_sum : ∑ i : Fin S, p i ≤ r * (S : ℝ) := (div_le_iff₀ hS_pos).mp hp_avg
  have hopt_pos :
      ∀ i : Fin S, g i ≠ 0 → 0 < Optimization.optimalSparsifyProb g (r * (S : ℝ)) i := by
    intro i hgi
    have hrS_pos : 0 < r * (S : ℝ) := (hp_pos i hgi).trans_le
      ((Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)).trans hp_sum)
    exact Optimization.optimalSparsifyProb_pos_of_ne_zero g hrS_pos hgi
  rw [sparsifyProb_def,
    Optimization.integral_norm_sq_stochasticSparsify_sub g
      (Optimization.optimalSparsifyProb_nonneg g (r * (S : ℝ)))
      (Optimization.optimalSparsifyProb_le_one g (r * (S : ℝ))) hopt_pos,
    Optimization.integral_norm_sq_stochasticSparsify_sub g hp0 hp1 hp_pos]
  exact Optimization.sparsifyVarianceObj_optimalSparsifyProb_le g (r * (S : ℝ))
    hp0 hp1 hp_pos hp_sum

/-- Active-support uniqueness for variance-optimal coordinatewise sparsification: any feasible
probability allocation `p` achieving the minimum expected squared compression error coincides with
`sparsifyProb g r` on every nonzero coordinate `g i ≠ 0`. -/
theorem problemP1_unique {S : ℕ} (hS : 0 < S) (g : EuclideanSpace ℝ (Fin S)) (r : ℝ)
    {p : Fin S → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_avg : (∑ i : Fin S, p i) / (S : ℝ) ≤ r)
    (heq : ∫ ω, ‖Optimization.stochasticSparsify g p ω - g‖ ^ 2
          ∂(Optimization.bernoulliMaskLaw p) =
        ∫ ω, ‖Optimization.stochasticSparsify g (sparsifyProb g r) ω - g‖ ^ 2
          ∂(Optimization.bernoulliMaskLaw (sparsifyProb g r)))
    {i : Fin S} (hgi : g i ≠ 0) :
    p i = sparsifyProb g r i := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hp_sum : ∑ j : Fin S, p j ≤ r * (S : ℝ) := (div_le_iff₀ hS_pos).mp hp_avg
  have hrS_pos : 0 < r * (S : ℝ) := (hp_pos i hgi).trans_le
    ((Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)).trans hp_sum)
  have hopt_pos : ∀ j : Fin S, g j ≠ 0 → 0 < Optimization.optimalSparsifyProb g (r * (S : ℝ)) j :=
    fun j hgj ↦ Optimization.optimalSparsifyProb_pos_of_ne_zero g hrS_pos hgj
  rw [sparsifyProb_def,
    Optimization.integral_norm_sq_stochasticSparsify_sub g hp0 hp1 hp_pos,
    Optimization.integral_norm_sq_stochasticSparsify_sub g
      (Optimization.optimalSparsifyProb_nonneg g (r * (S : ℝ)))
      (Optimization.optimalSparsifyProb_le_one g (r * (S : ℝ))) hopt_pos,
    ← Optimization.sparsifyVarianceObj_def, ← Optimization.sparsifyVarianceObj_def] at heq
  rw [sparsifyProb_apply]
  exact Optimization.eq_optimalSparsifyProb_of_sparsifyVarianceObj_eq_of_ne_zero g (r * (S : ℝ))
    hp0 hp1 hp_pos hp_sum heq hgi

/-- Unbiasedness of the optimal stochastic sparsifier `stochasticSparsify g (sparsifyProb g r)`
for `0 < r`. -/
theorem compressor_unbiased {S : ℕ} (hS : 0 < S) (g : EuclideanSpace ℝ (Fin S))
    {r : ℝ} (hr : 0 < r) :
    ∫ ω, Optimization.stochasticSparsify g (sparsifyProb g r) ω
        ∂(Optimization.bernoulliMaskLaw (sparsifyProb g r)) = g := by
  rw [sparsifyProb_def]
  exact Optimization.integral_stochasticSparsify_optimalSparsifyProb g
    (mul_pos hr (Nat.cast_pos.mpr hS))

/-- Unbiasedness of the encoded-and-decoded compressor `compressVec g r` for `0 < r`. -/
theorem compressVec_unbiased {S : ℕ} (hS : 0 < S) (g : EuclideanSpace ℝ (Fin S))
    {r : ℝ} (hr : 0 < r) :
    ∫ ω, compressVec g r ω ∂(Optimization.bernoulliMaskLaw (sparsifyProb g r)) = g := by
  simp_rw [compressVec_eq_stochasticSparsify]
  exact compressor_unbiased hS g hr

/-- Expected encoded bit count `b * ∑ i, p i` under coordinate probabilities `p` supported on
`supp(g)`. -/
theorem expected_upload_bits_eq {S : ℕ} (b : ℝ) (g : EuclideanSpace ℝ (Fin S))
    {p : Fin S → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_zero : ∀ i, g i = 0 → p i = 0) :
    ∫ ω, b * ((Optimization.sparseEncode (Optimization.stochasticSparsify g p ω)).card : ℝ)
        ∂(Optimization.bernoulliMaskLaw p) =
      b * ∑ i : Fin S, p i := by
  rw [integral_const_mul,
    Optimization.integral_card_sparseEncode_stochasticSparsify g hp0 hp1 hp_pos,
    sum_filter_ne_zero_fin g p hp_zero]

/-- Expected encoded bit count `b * r * S` under optimal sparsification probabilities
`sparsifyProb g r` when `0 ≤ r ≤ 1` and `g` has full support. -/
theorem expected_upload_bits_optimal_eq {S : ℕ} (b : ℝ) (g : EuclideanSpace ℝ (Fin S))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hg : ∀ i, g i ≠ 0) :
    ∫ ω, b * ((compressEncode g r ω).card : ℝ)
        ∂(Optimization.bernoulliMaskLaw (sparsifyProb g r)) =
      b * r * (S : ℝ) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hp0 : ∀ i : Fin S, Optimization.optimalSparsifyProb g (0 * (S : ℝ)) i = 0 := fun i ↦ by
      have hsum0 : ∑ j : Fin S, Optimization.optimalSparsifyProb g (0 * (S : ℝ)) j = 0 := by
        rw [zero_mul, Optimization.sum_optimalSparsifyProb_eq_min g le_rfl]; simp
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ Optimization.optimalSparsifyProb_nonneg g (0 * (S : ℝ)) j)).mp
        hsum0 i (Finset.mem_univ i)
    have hzero : ∀ ω : Fin S → ℝ, b * ((compressEncode g 0 ω).card : ℝ) = 0 := fun ω ↦ by
      have hvec0 : Optimization.stochasticSparsify g (sparsifyProb g 0) ω = 0 := by
        ext i; rw [Optimization.stochasticSparsify_apply, sparsifyProb_apply, hp0 i]; simp
      have henc0 : compressEncode g 0 ω = ∅ := by
        rw [compressEncode_def, hvec0, Optimization.sparseEncode_def]; simp
      simp [henc0]
    simp [hzero]
  · by_cases hS0 : S = 0
    · subst hS0
      have henc0 : ∀ ω : Fin 0 → ℝ, compressEncode g r ω = ∅ :=
        fun ω ↦ Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x.1
      simp [henc0]
    · have hrS_pos : 0 < r * (S : ℝ) :=
        mul_pos hr_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0))
      have hsupp : Finset.univ.filter (fun i : Fin S ↦ g i ≠ 0) = Finset.univ := by
        ext i; simp [hg i]
      simp_rw [compressEncode_def, sparsifyProb_def]
      rw [integral_const_mul,
        Optimization.integral_card_sparseEncode_optimalSparsifyProb g hrS_pos,
        hsupp, Finset.card_fin, min_eq_left (mul_le_of_le_one_left (Nat.cast_nonneg _) hr1),
        ← mul_assoc]

/-- Exact water-filling tail variance, unclipped closed form
`(gradientShapeFactor g / r - 1) * ‖g‖ ^ 2` under `r * S * ‖g‖_∞ ≤ ‖g‖_1`, and universal
Cauchy-Schwarz lower bound for optimal stochastic sparsification. -/
theorem lemma1_variance_exact_and_relaxed {S : ℕ} (hS : 0 < S)
    (g : EuclideanSpace ℝ (Fin S)) (hg : g ≠ 0) {r : ℝ} (hr : 0 < r) :
    (r * (S : ℝ) < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) →
      let lam := Optimization.waterfillThreshold g (r * (S : ℝ))
      let S_sat := Finset.univ.filter (fun i ↦ lam ≤ |g i|)
      let U := Finset.univ.filter (fun i ↦ 0 < |g i| ∧ |g i| < lam)
      ∫ ω, ‖Optimization.stochasticSparsify g (sparsifyProb g r) ω - g‖ ^ 2
          ∂(Optimization.bernoulliMaskLaw (sparsifyProb g r)) =
        (∑ i ∈ U, |g i|) ^ 2 / (r * (S : ℝ) - (S_sat.card : ℝ)) - ∑ i ∈ U, g i ^ 2) ∧
    (r * (S : ℝ) * ‖(g : Fin S → ℝ)‖ ≤ ∑ i : Fin S, |g i| →
      ∫ ω, ‖Optimization.stochasticSparsify g (sparsifyProb g r) ω - g‖ ^ 2
          ∂(Optimization.bernoulliMaskLaw (sparsifyProb g r)) =
        (gradientShapeFactor g / r - 1) * ‖g‖ ^ 2) ∧
    ((gradientShapeFactor g / r - 1) * ‖g‖ ^ 2 ≤
      ∫ ω, ‖Optimization.stochasticSparsify g (sparsifyProb g r) ω - g‖ ^ 2
          ∂(Optimization.bernoulliMaskLaw (sparsifyProb g r))) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hrS_pos : 0 < r * (S : ℝ) := mul_pos hr hS_pos
  have hvar_eq :
      ∫ ω, ‖Optimization.stochasticSparsify g (sparsifyProb g r) ω - g‖ ^ 2
          ∂(Optimization.bernoulliMaskLaw (sparsifyProb g r)) =
        Optimization.sparsifyVarianceObj g (sparsifyProb g r) := by
    rw [sparsifyProb_def, Optimization.integral_norm_sq_stochasticSparsify_sub g
      (Optimization.optimalSparsifyProb_nonneg g (r * (S : ℝ)))
      (Optimization.optimalSparsifyProb_le_one g (r * (S : ℝ)))
      (fun i hgi ↦ Optimization.optimalSparsifyProb_pos_of_ne_zero g hrS_pos hgi),
      ← Optimization.sparsifyVarianceObj_def]
  have hg_pi : (g : Fin S → ℝ) ≠ 0 := fun h0 ↦ hg (by ext i; exact congrFun h0 i)
  have hnorm_sq : ∑ i : Fin S, g i ^ 2 = ‖g‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq g).symm
  have hdiv_S : (r * (S : ℝ)) / (S : ℝ) = r := mul_div_cancel_right₀ r hS_pos.ne'
  have hcard_S : (Fintype.card (Fin S) : ℝ) = (S : ℝ) := by simp
  refine ⟨fun hlt ↦ ?_, fun hunclip_inf ↦ ?_, ?_⟩
  · rw [hvar_eq, sparsifyProb_def]
    exact Optimization.sparsifyVarianceObj_optimalSparsifyProb_eq_tail g hrS_pos hlt
  · have hunclip : ∀ i : Fin S, (r * (S : ℝ)) * |g i| ≤ ∑ j : Fin S, |g j| := fun i ↦ by
      have hi_le : |g i| ≤ ‖(g : Fin S → ℝ)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (g : Fin S → ℝ) i
      exact (mul_le_mul_of_nonneg_left hi_le hrS_pos.le).trans hunclip_inf
    have hspec :=
      (Optimization.sparsifyVarianceObj_optimalSparsifyProb_of_unclipped
        g hg_pi hrS_pos hunclip).2.2
    rw [hvar_eq, sparsifyProb_def, hspec, hcard_S, hdiv_S, hnorm_sq, gradientShapeFactor_def]
  · have hlb := Optimization.unclipped_variance_le_sparsifyVarianceObj g hg_pi hrS_pos
      (Optimization.optimalSparsifyProb_nonneg g (r * (S : ℝ)))
      (fun i hgi ↦ Optimization.optimalSparsifyProb_pos_of_ne_zero g hrS_pos hgi)
      (by
        rw [Optimization.sum_optimalSparsifyProb_eq_min g hrS_pos.le]
        exact min_le_left _ _)
    rw [hcard_S, hdiv_S, hnorm_sq, ← gradientShapeFactor_def, ← sparsifyProb_def, ← hvar_eq]
      at hlb
    exact hlb

/-! ### 2. Asymptotically Unbiased Global Gradient Aggregation -/

/-- Received local gradient vector `Y • compG` at the edge server when transmission indicator `Y`
is `1` (successful reception) or `0` (outage). -/
def receivedGradient {S : ℕ} (Y : ℝ) (compG : EuclideanSpace ℝ (Fin S)) :
    EuclideanSpace ℝ (Fin S) :=
  Y • compG

/-- Definitional equality for `receivedGradient`. -/
theorem receivedGradient_def {S : ℕ} (Y : ℝ) (compG : EuclideanSpace ℝ (Fin S)) :
    receivedGradient Y compG = Y • compG := by rfl

/-- Coordinate evaluation of `receivedGradient`. -/
@[simp, grind =]
theorem receivedGradient_apply {S : ℕ} (Y : ℝ) (compG : EuclideanSpace ℝ (Fin S)) (i : Fin S) :
    receivedGradient Y compG i = Y * compG i := by rfl

/-- Inverse-probability weighted global gradient aggregator
`∑ m, (d_m / (q_m * d)) • (Y_m • compG_m)`. -/
def aggregatedGradient (sys : FeelSystem) (q : Fin sys.M → ℝ) (Y : Fin sys.M → ℝ)
    (compG : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) : EuclideanSpace ℝ (Fin sys.S) :=
  ∑ m : Fin sys.M,
    ((sys.d m : ℝ) / (q m * (totalSamples sys : ℝ))) • receivedGradient (Y m) (compG m)

/-- Definitional equality for `aggregatedGradient`. -/
theorem aggregatedGradient_def (sys : FeelSystem) (q : Fin sys.M → ℝ) (Y : Fin sys.M → ℝ)
    (compG : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) :
    aggregatedGradient sys q Y compG =
      ∑ m : Fin sys.M,
        ((sys.d m : ℝ) / (q m * (totalSamples sys : ℝ))) • receivedGradient (Y m) (compG m) := by
  rfl

/-- Coordinate evaluation of `aggregatedGradient`. -/
@[simp, grind =]
theorem aggregatedGradient_apply (sys : FeelSystem) (q : Fin sys.M → ℝ) (Y : Fin sys.M → ℝ)
    (compG : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) (i : Fin sys.S) :
    aggregatedGradient sys q Y compG i =
      ∑ m : Fin sys.M,
        ((sys.d m : ℝ) / (q m * (totalSamples sys : ℝ))) * (Y m * compG m i) := by
  simp [aggregatedGradient_def, Finset.sum_apply]

/-- Expressing `aggregatedGradient` via normalized sample weights `deviceWeight sys.d m`. -/
theorem aggregatedGradient_eq_sum_deviceWeight (sys : FeelSystem) (q : Fin sys.M → ℝ)
    (Y : Fin sys.M → ℝ) (compG : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)) :
    aggregatedGradient sys q Y compG =
      ∑ m : Fin sys.M, (deviceWeight sys.d m / q m) • receivedGradient (Y m) (compG m) := by
  rw [aggregatedGradient_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sys.deviceWeight_eq m, div_div, mul_comm (totalSamples sys : ℝ) (q m)]

/-- Unbiasedness of `aggregatedGradient`: when each device's Bernoulli transmission indicator `Y m`
has success probability `q m ≠ 0` and is independent of its integrable unbiased compressed gradient
`compG m` (with `𝔼[compG m] = g m`), the expected aggregated gradient equals both
`∑ m, (d m / totalSamples sys) • g m` and `∑ m, deviceWeight sys.d m • g m`. -/
theorem aggregatedGradient_unbiased (sys : FeelSystem)
    {Ω : Type*} [MeasureSpace Ω]
    {q : Fin sys.M → ℝ} (hq : ∀ m, q m ≠ 0)
    {Y : Fin sys.M → Ω → ℝ} (hY_meas : ∀ m, Measurable (Y m))
    (hY_zero_one : ∀ m ω, Y m ω = 0 ∨ Y m ω = 1)
    (hY_prob : ∀ m, (ℙ : Measure Ω).real {ω | Y m ω = 1} = q m)
    {compG : Fin sys.M → Ω → EuclideanSpace ℝ (Fin sys.S)}
    {g : Fin sys.M → EuclideanSpace ℝ (Fin sys.S)}
    (hcompG_int : ∀ m, Integrable (compG m) (ℙ : Measure Ω))
    (hcompG_mean : ∀ m, ∫ ω, compG m ω ∂(ℙ : Measure Ω) = g m)
    (hindep : ∀ m, ProbabilityTheory.IndepFun (Y m) (compG m) (ℙ : Measure Ω)) :
    (∫ ω, aggregatedGradient sys q (fun m ↦ Y m ω) (fun m ↦ compG m ω) ∂(ℙ : Measure Ω) =
      ∑ m : Fin sys.M, ((sys.d m : ℝ) / (totalSamples sys : ℝ)) • g m) ∧
    (∫ ω, aggregatedGradient sys q (fun m ↦ Y m ω) (fun m ↦ compG m ω) ∂(ℙ : Measure Ω) =
      ∑ m : Fin sys.M, deviceWeight sys.d m • g m) := by
  have heq : ∫ ω, aggregatedGradient sys q (fun m ↦ Y m ω) (fun m ↦ compG m ω) ∂(ℙ : Measure Ω) =
      ∑ m : Fin sys.M, ((sys.d m : ℝ) / (totalSamples sys : ℝ)) • g m := by
    have hint_term : ∀ m : Fin sys.M,
        Integrable (fun ω ↦
          ((sys.d m : ℝ) / (q m * (totalSamples sys : ℝ))) •
            receivedGradient (Y m ω) (compG m ω)) (ℙ : Measure Ω) := fun m ↦ by
      have haesm : AEStronglyMeasurable (fun ω ↦ Y m ω • compG m ω) (ℙ : Measure Ω) :=
        (hY_meas m).aestronglyMeasurable.smul (hcompG_int m).aestronglyMeasurable
      have hbound : ∀ᵐ ω ∂(ℙ : Measure Ω), ‖Y m ω • compG m ω‖ ≤ ‖compG m ω‖ := by
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        rcases hY_zero_one m ω with h0 | h1
        · simp [h0]
        · simp [h1]
      have hsmul : Integrable (fun ω ↦ receivedGradient (Y m ω) (compG m ω)) (ℙ : Measure Ω) := by
        simp_rw [receivedGradient_def]
        exact (hcompG_int m).norm.mono' haesm hbound
      exact hsmul.smul ((sys.d m : ℝ) / (q m * (totalSamples sys : ℝ)))
    simp_rw [aggregatedGradient_def]
    rw [integral_finsetSum Finset.univ (fun m _ ↦ hint_term m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_smul]
    simp_rw [receivedGradient_def]
    rw [(hindep m).integral_fun_smul_eq_smul_integral
        (hY_meas m).aestronglyMeasurable (hcompG_int m).aestronglyMeasurable,
      hcompG_mean m]
    have hY_mean : ∫ ω, Y m ω ∂(ℙ : Measure Ω) = q m := by
      have hset : MeasurableSet {ω : Ω | Y m ω = 1} := hY_meas m (measurableSet_singleton 1)
      have hind_eq : Y m = Set.indicator {ω : Ω | Y m ω = 1} 1 := by
        ext ω
        by_cases hω : Y m ω = 1
        · simp [hω]
        · simp [(hY_zero_one m ω).resolve_right hω]
      rw [hind_eq, integral_indicator_one hset]
      exact hY_prob m
    rw [hY_mean, smul_smul]
    congr 1
    have hqm : q m ≠ 0 := hq m
    field_simp [hqm]
  exact ⟨heq, heq.trans (Finset.sum_congr rfl fun m _ ↦ by rw [sys.deviceWeight_eq m])⟩

/-! ### 3. Joint Non-Vacuity Witness -/

/-- Explicit non-degenerate two-device wireless federated learning system (`M = 2`, `S = 3`,
distinct dataset sizes `d = ![2, 1]`, heterogeneous transmit powers, channel variances, and CPU
frequencies). -/
@[expose, reducible]
def canonicalFeelSystem : FeelSystem :=
  { S := 3, hS := by norm_num, M := 2, hM := by norm_num
    B := 1, hB := by norm_num, N₀ := 1, hN₀ := by norm_num
    κ := 1, hκ := by norm_num, b := 32, hb := by norm_num
    d := ![2, 1], hd_pos := fun m ↦ by fin_cases m <;> norm_num
    P := ![2, 1], hP := fun m ↦ by fin_cases m <;> norm_num
    σSq := ![1, 2], hσSq := fun m ↦ by fin_cases m <;> norm_num
    f := ![1, 2], hf := fun m ↦ by fin_cases m <;> norm_num
    sampleLoss := fun m j w ↦ ((m : ℝ) + 1) * ((j : ℝ) + 1) * ‖w‖ ^ 2 }

/-- Lower-triangular Cholesky factor for `canonicalCov`. -/
def canonicalFactor : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (1 : ℂ) else if i = 1 ∧ j = 0 then Complex.I else 0

/-- Definitional equality for `canonicalFactor`. -/
theorem canonicalFactor_def :
    canonicalFactor = Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 : ℂ) else if i = 1 ∧ j = 0 then Complex.I else 0 := by rfl

/-- Hermitian positive semidefinite complex channel covariance matrix matching the diagonal
channel variances `σSq = ![1, 2]` of `canonicalFeelSystem` with nonzero off-diagonal correlation. -/
def canonicalCov : Matrix (Fin 2) (Fin 2) ℂ :=
  canonicalFactor * Matrix.conjTranspose canonicalFactor

/-- Definitional equality for `canonicalCov`. -/
theorem canonicalCov_def :
    canonicalCov = canonicalFactor * Matrix.conjTranspose canonicalFactor := by rfl

/-- Positive semidefiniteness of `canonicalCov`. -/
theorem canonicalCov_posSemidef : canonicalCov.PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose canonicalFactor

/-- Channel sample space for the canonical wireless Rayleigh fading witness. -/
structure CanonicalChanSpace where
  /-- Complex channel gain vector across the two edge devices. -/
  val : Fin 2 → ℂ

/-- Equivalence between `CanonicalChanSpace` and `Fin 2 → ℂ`. -/
@[expose, reducible]
def canonicalChanEquiv : CanonicalChanSpace ≃ (Fin 2 → ℂ) :=
  { toFun := CanonicalChanSpace.val, invFun := CanonicalChanSpace.mk
    left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

instance instMeasurableSpaceCanonicalChanSpace : MeasurableSpace CanonicalChanSpace :=
  MeasurableSpace.comap canonicalChanEquiv inferInstance

/-- Measurable equivalence between `CanonicalChanSpace` and `Fin 2 → ℂ`. -/
@[expose, reducible]
def canonicalChanMeasEquiv : CanonicalChanSpace ≃ᵐ (Fin 2 → ℂ) where
  toEquiv := canonicalChanEquiv
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := measurable_iff_comap_le.mpr (by
    change MeasurableSpace.comap canonicalChanEquiv.symm
      (MeasurableSpace.comap canonicalChanEquiv MeasurableSpace.pi) ≤ MeasurableSpace.pi
    rw [MeasurableSpace.comap_comp]
    have hid : (⇑canonicalChanEquiv ∘ ⇑canonicalChanEquiv.symm) = id :=
      funext canonicalChanEquiv.apply_symm_apply
    rw [hid, MeasurableSpace.comap_id])

instance instMeasureSpaceCanonicalChanSpace : MeasureSpace CanonicalChanSpace :=
  ⟨(TauCeti.Probability.properComplexGaussianMeasure 0 canonicalCov).map
    canonicalChanMeasEquiv.symm⟩

instance instIsProbabilityMeasureCanonicalChanSpace :
    IsProbabilityMeasure (ℙ : Measure CanonicalChanSpace) :=
  (Measure.isProbabilityMeasure_map_iff
    canonicalChanMeasEquiv.symm.measurable.aemeasurable).mpr inferInstance

/-- Product sample space for the canonical wireless aggregation witness. -/
structure CanonicalAggSpace where
  /-- Per-device Bernoulli transmission success indicators. -/
  outage : Fin 2 → Bool
  /-- Coordinate sparsification mask for device `0`. -/
  mask0 : Fin 3 → ℝ
  /-- Coordinate sparsification mask for device `1`. -/
  mask1 : Fin 3 → ℝ

/-- Equivalence between `CanonicalAggSpace` and its underlying product carrier. -/
@[expose, reducible]
def canonicalAggEquiv :
    CanonicalAggSpace ≃ (Fin 2 → Bool) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  { toFun := fun ω ↦ (ω.outage, (ω.mask0, ω.mask1))
    invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
    left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

instance instMeasurableSpaceCanonicalAggSpace : MeasurableSpace CanonicalAggSpace :=
  MeasurableSpace.comap canonicalAggEquiv inferInstance

/-- Measurable equivalence between `CanonicalAggSpace` and its underlying product carrier. -/
@[expose, reducible]
def canonicalAggMeasEquiv :
    CanonicalAggSpace ≃ᵐ (Fin 2 → Bool) × ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toEquiv := canonicalAggEquiv
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := measurable_iff_comap_le.mpr (by
    change MeasurableSpace.comap canonicalAggEquiv.symm
      (MeasurableSpace.comap canonicalAggEquiv Prod.instMeasurableSpace) ≤
      Prod.instMeasurableSpace
    rw [MeasurableSpace.comap_comp]
    have hid : (⇑canonicalAggEquiv ∘ ⇑canonicalAggEquiv.symm) = id :=
      funext canonicalAggEquiv.apply_symm_apply
    rw [hid, MeasurableSpace.comap_id])

/-- Deterministic deadline upload success probabilities for `canonicalFeelSystem` at `r = 1/3`
and `T_D = 2`. -/
def canonicalSuccProb (m : Fin 2) : ℝ :=
  llnSuccessProb canonicalFeelSystem m (1 / 3) 2

/-- Definitional equality for `canonicalSuccProb`. -/
theorem canonicalSuccProb_def (m : Fin 2) :
    canonicalSuccProb m = llnSuccessProb canonicalFeelSystem m (1 / 3) 2 := by rfl

/-- Nonnegativity of `canonicalSuccProb`. -/
lemma canonicalSuccProb_nonneg (m : Fin 2) : 0 ≤ canonicalSuccProb m := by
  rw [canonicalSuccProb_def]; exact (llnSuccessProb_pos _ _ _ _).le

/-- Unit upper bound for `canonicalSuccProb`. -/
lemma canonicalSuccProb_le_one (m : Fin 2) : canonicalSuccProb m ≤ 1 := by
  rw [canonicalSuccProb_def]
  refine llnSuccessProb_le_one _ _ (by norm_num) ?_
  rw [compTime_def]; fin_cases m <;> norm_num [canonicalFeelSystem]

instance instMeasureSpaceCanonicalAggSpace : MeasureSpace CanonicalAggSpace :=
  ⟨(Measure.prod
    (Measure.pi fun m : Fin 2 ↦
      ProbabilityTheory.bernoulliMeasure true false
        ⟨canonicalSuccProb m, canonicalSuccProb_nonneg m, canonicalSuccProb_le_one m⟩)
    ((Optimization.bernoulliMaskLaw (sparsifyProb (WithLp.toLp 2 ![4, 2, 1]) (2 / 3))).prod
      (Optimization.bernoulliMaskLaw (sparsifyProb (WithLp.toLp 2 ![6, 3, 3]) (2 / 3))))).map
    canonicalAggMeasEquiv.symm⟩

instance instIsProbabilityMeasureCanonicalAggSpace :
    IsProbabilityMeasure (ℙ : Measure CanonicalAggSpace) :=
  (Measure.isProbabilityMeasure_map_iff
    canonicalAggMeasEquiv.symm.measurable.aemeasurable).mpr inferInstance

/-- Joint intended-domain non-vacuity witness: `canonicalFeelSystem` and `canonicalCov` satisfy
the global loss decomposition, Rayleigh fading tail distribution, variance-optimal compression on
non-uniform `Fin 3` gradients, and unbiased global gradient aggregation on a concrete product
probability space. -/
theorem canonicalFeelSystem_nonvacuous :
    totalSamples canonicalFeelSystem = 3 ∧
    canonicalFeelSystem.d 0 ≠ canonicalFeelSystem.d 1 ∧
    (∀ m : Fin 2, (canonicalCov m m).re = canonicalFeelSystem.σSq m) ∧
    (∀ w : EuclideanSpace ℝ (Fin 3),
      globalLoss canonicalFeelSystem w =
        (2 / 3 : ℝ) * localLoss canonicalFeelSystem 0 w +
          (1 / 3 : ℝ) * localLoss canonicalFeelSystem 1 w) ∧
    (∀ u : ℝ, 0 ≤ u →
      (ℙ : Measure CanonicalChanSpace).real {ω | u ≤ ‖ω.val 0‖ ^ 2} = Real.exp (-u)) ∧
    (let g₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 2, 1];
      sparsifyProb g₀ (2 / 3) = ![1, 2 / 3, 1 / 3] ∧
      Optimization.sparsifyVarianceObj g₀ (sparsifyProb g₀ (2 / 3)) = 4 ∧
      (∀ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) →
        (∀ i, g₀ i ≠ 0 → 0 < p i) → (∑ i : Fin 3, p i) / 3 ≤ 2 / 3 →
        ∫ ω, ‖Optimization.stochasticSparsify g₀ (sparsifyProb g₀ (2 / 3)) ω - g₀‖ ^ 2
            ∂(Optimization.bernoulliMaskLaw (sparsifyProb g₀ (2 / 3))) ≤
          ∫ ω, ‖Optimization.stochasticSparsify g₀ p ω - g₀‖ ^ 2
            ∂(Optimization.bernoulliMaskLaw p))) ∧
    (let g₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 2, 1];
      let g₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![6, 3, 3];
      let q : Fin 2 → ℝ := canonicalSuccProb;
      let Y : Fin 2 → CanonicalAggSpace → ℝ := fun m ω ↦ if ω.outage m then 1 else 0;
      let compG : Fin 2 → CanonicalAggSpace → EuclideanSpace ℝ (Fin 3) := fun m ω ↦
        Fin.cases
          (Optimization.stochasticSparsify g₀ (sparsifyProb g₀ (2 / 3)) ω.mask0)
          (fun _ ↦
            Optimization.stochasticSparsify g₁ (sparsifyProb g₁ (2 / 3)) ω.mask1) m;
      ∫ ω, aggregatedGradient canonicalFeelSystem q (fun m ↦ Y m ω) (fun m ↦ compG m ω)
          ∂(ℙ : Measure CanonicalAggSpace) =
        (2 / 3 : ℝ) • g₀ + (1 / 3 : ℝ) • g₁) := by
  have htot : totalSamples canonicalFeelSystem = 3 := by
    rw [totalSamples_def, Fin.sum_univ_two]; norm_num [canonicalFeelSystem]
  have hd_ne : canonicalFeelSystem.d 0 ≠ canonicalFeelSystem.d 1 := by simp
  have hdiag : ∀ m : Fin 2, (canonicalCov m m).re = canonicalFeelSystem.σSq m := fun m ↦ by
    fin_cases m <;> simp [canonicalCov_def, canonicalFactor_def,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; norm_num
  have hloss : ∀ w : EuclideanSpace ℝ (Fin 3),
      globalLoss canonicalFeelSystem w =
        (2 / 3 : ℝ) * localLoss canonicalFeelSystem 0 w +
          (1 / 3 : ℝ) * localLoss canonicalFeelSystem 1 w := fun w ↦ by
    rw [globalLoss_eq_weighted_sum, Fin.sum_univ_two,
      canonicalFeelSystem.deviceWeight_eq 0, canonicalFeelSystem.deviceWeight_eq 1, htot]
    norm_num [canonicalFeelSystem]
  have hray : ∀ u : ℝ, 0 ≤ u →
      (ℙ : Measure CanonicalChanSpace).real {ω | u ≤ ‖ω.val 0‖ ^ 2} = Real.exp (-u) := by
    intro u hu
    have hlaw : HasLaw canonicalChanMeasEquiv
        (TauCeti.Probability.properComplexGaussianMeasure 0 canonicalCov)
        (ℙ : Measure CanonicalChanSpace) := by
      refine ⟨canonicalChanMeasEquiv.measurable.aemeasurable, ?_⟩
      change Measure.map canonicalChanMeasEquiv
        ((TauCeti.Probability.properComplexGaussianMeasure 0 canonicalCov).map
          canonicalChanMeasEquiv.symm) =
        TauCeti.Probability.properComplexGaussianMeasure 0 canonicalCov
      rw [Measure.map_map canonicalChanMeasEquiv.measurable
        canonicalChanMeasEquiv.symm.measurable]
      simp [Function.comp_def]
    simpa [canonicalFeelSystem] using
      rayleigh_channelGain_tail canonicalFeelSystem canonicalCov_posSemidef hdiag hlaw 0 hu
  let g₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 2, 1]
  have hg₀_supp : Finset.univ.filter (fun i : Fin 3 ↦ g₀ i ≠ 0) = Finset.univ := by
    ext i; fin_cases i <;> simp [g₀]
  have hkkt : sparsifyProb g₀ (2 / 3) = ![1, 2 / 3, 1 / 3] ∧
      Optimization.sparsifyVarianceObj g₀ (sparsifyProb g₀ (2 / 3)) = 4 ∧
      (∀ p : Fin 3 → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) →
        (∀ i, g₀ i ≠ 0 → 0 < p i) → (∑ i : Fin 3, p i) / 3 ≤ 2 / 3 →
        ∫ ω, ‖Optimization.stochasticSparsify g₀ (sparsifyProb g₀ (2 / 3)) ω - g₀‖ ^ 2
            ∂(Optimization.bernoulliMaskLaw (sparsifyProb g₀ (2 / 3))) ≤
          ∫ ω, ‖Optimization.stochasticSparsify g₀ p ω - g₀‖ ^ 2
            ∂(Optimization.bernoulliMaskLaw p)) := by
    have hK_eq : (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 2 := by norm_num
    have hK1 : (2 : ℝ) < ((Finset.univ.filter (fun i : Fin 3 ↦ g₀ i ≠ 0)).card : ℝ) := by
      rw [hg₀_supp, Finset.card_fin]; norm_num
    have hclip : Optimization.clippedAbsSum g₀ 3 = 2 := by
      rw [Optimization.clippedAbsSum_def, Fin.sum_univ_three]; norm_num [g₀]
    have hlam : Optimization.waterfillThreshold g₀ 2 = 3 :=
      (Optimization.eq_waterfillThreshold_of_clippedAbsSum_eq g₀ (by norm_num) hK1
        (by norm_num) hclip).symm
    have hprob : sparsifyProb g₀ (2 / 3) = ![1, 2 / 3, 1 / 3] := by
      rw [sparsifyProb_def, hK_eq]; ext i
      rw [Optimization.optimalSparsifyProb_apply_of_lt_card g₀ hK1 i, hlam]
      fin_cases i <;> norm_num [g₀]
    have hvar : Optimization.sparsifyVarianceObj g₀ (sparsifyProb g₀ (2 / 3)) = 4 := by
      rw [hprob, Optimization.sparsifyVarianceObj_def, hg₀_supp, Fin.sum_univ_three]; norm_num [g₀]
    refine ⟨hprob, hvar, fun p hp0 hp1 hp_pos hp_avg ↦ ?_⟩
    exact problemP1_optimal (by norm_num) g₀ (2 / 3) hp0 hp1 hp_pos (by simpa using hp_avg)
  refine ⟨htot, hd_ne, hdiag, hloss, hray, hkkt, ?_⟩
  let g₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![6, 3, 3]
  let Y : Fin 2 → CanonicalAggSpace → ℝ := fun m ω ↦ if ω.outage m then 1 else 0
  let compG : Fin 2 → CanonicalAggSpace → EuclideanSpace ℝ (Fin 3) := fun m ω ↦
    Fin.cases (Optimization.stochasticSparsify g₀ (sparsifyProb g₀ (2 / 3)) ω.mask0)
      (fun _ ↦ Optimization.stochasticSparsify g₁ (sparsifyProb g₁ (2 / 3)) ω.mask1) m
  let μY : Measure (Fin 2 → Bool) := Measure.pi fun m : Fin 2 ↦
    ProbabilityTheory.bernoulliMeasure true false
      ⟨canonicalSuccProb m, canonicalSuccProb_nonneg m, canonicalSuccProb_le_one m⟩
  let μC : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    (Optimization.bernoulliMaskLaw (sparsifyProb g₀ (2 / 3))).prod
      (Optimization.bernoulliMaskLaw (sparsifyProb g₁ (2 / 3)))
  have hmp_equiv : MeasurePreserving canonicalAggMeasEquiv
      (ℙ : Measure CanonicalAggSpace) (μY.prod μC) := by
    refine ⟨canonicalAggMeasEquiv.measurable, ?_⟩
    change Measure.map canonicalAggMeasEquiv
      ((μY.prod μC).map canonicalAggMeasEquiv.symm) = μY.prod μC
    rw [Measure.map_map canonicalAggMeasEquiv.measurable canonicalAggMeasEquiv.symm.measurable]
    have hid : (⇑canonicalAggMeasEquiv ∘ ⇑canonicalAggMeasEquiv.symm) = id :=
      funext canonicalAggMeasEquiv.apply_symm_apply
    rw [hid, Measure.map_id]
  have hq_ne : ∀ m, canonicalSuccProb m ≠ 0 := fun m ↦ by
    rw [canonicalSuccProb_def]; exact (llnSuccessProb_pos _ _ _ _).ne'
  have hY_meas : ∀ m, Measurable (Y m) := fun m ↦
    Measurable.ite (measurableSet_eq_fun
      ((measurable_pi_apply m).comp (measurable_fst.comp canonicalAggMeasEquiv.measurable))
      measurable_const) measurable_const measurable_const
  have hY_zo : ∀ m ω, Y m ω = 0 ∨ Y m ω = 1 := fun m ω ↦ by
    dsimp [Y]; cases ω.outage m <;> simp
  have hY_prob : ∀ m, (ℙ : Measure CanonicalAggSpace).real {ω | Y m ω = 1} =
      canonicalSuccProb m := fun m ↦ by
    let qUnit : Fin 2 → unitInterval := fun k ↦
      ⟨canonicalSuccProb k, canonicalSuccProb_nonneg k, canonicalSuccProb_le_one k⟩
    have hmp := ((measurePreserving_eval (fun k : Fin 2 ↦
      ProbabilityTheory.bernoulliMeasure true false (qUnit k)) m).comp
      (measurePreserving_fst (μ := μY) (ν := μC))).comp hmp_equiv
    have hset_eq : {ω : CanonicalAggSpace | Y m ω = 1} =
        ((Function.eval m ∘ Prod.fst) ∘ ⇑canonicalAggMeasEquiv) ⁻¹' ({true} : Set Bool) := by
      ext ω
      change (if ω.outage m = true then (1 : ℝ) else 0) = 1 ↔ ω.outage m = true
      cases ω.outage m <;> simp
    rw [hset_eq, hmp.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem (qUnit m)
        (measurableSet_singleton true) (by simp) (by simp)]
  have hmp_mask0 := ((measurePreserving_fst
    (μ := Optimization.bernoulliMaskLaw (sparsifyProb g₀ (2 / 3)))
    (ν := Optimization.bernoulliMaskLaw (sparsifyProb g₁ (2 / 3)))).comp
    (measurePreserving_snd (μ := μY) (ν := μC))).comp hmp_equiv
  have hmp_mask1 := ((measurePreserving_snd
    (μ := Optimization.bernoulliMaskLaw (sparsifyProb g₀ (2 / 3)))
    (ν := Optimization.bernoulliMaskLaw (sparsifyProb g₁ (2 / 3)))).comp
    (measurePreserving_snd (μ := μY) (ν := μC))).comp hmp_equiv
  have hcompG_int : ∀ m, Integrable (compG m) (ℙ : Measure CanonicalAggSpace) := fun m ↦ by
    fin_cases m
    · exact hmp_mask0.integrable_comp_of_integrable
        (Optimization.integrable_stochasticSparsify g₀ (sparsifyProb g₀ (2 / 3)))
    · exact hmp_mask1.integrable_comp_of_integrable
        (Optimization.integrable_stochasticSparsify g₁ (sparsifyProb g₁ (2 / 3)))
  have hcompG_mean : ∀ m, ∫ ω, compG m ω ∂(ℙ : Measure CanonicalAggSpace) =
      Fin.cases g₀ (fun _ ↦ g₁) m := fun m ↦ by
    fin_cases m
    · change ∫ x, Optimization.stochasticSparsify g₀ (sparsifyProb g₀ (2 / 3))
          (((Prod.fst ∘ Prod.snd) ∘ ⇑canonicalAggMeasEquiv) x) ∂ℙ = g₀
      rw [← integral_map hmp_mask0.measurable.aemeasurable
          (Optimization.measurable_stochasticSparsify g₀ _).aestronglyMeasurable,
        hmp_mask0.map_eq]
      exact compressor_unbiased (by norm_num) g₀ (by norm_num)
    · change ∫ x, Optimization.stochasticSparsify g₁ (sparsifyProb g₁ (2 / 3))
          (((Prod.snd ∘ Prod.snd) ∘ ⇑canonicalAggMeasEquiv) x) ∂ℙ = g₁
      rw [← integral_map hmp_mask1.measurable.aemeasurable
          (Optimization.measurable_stochasticSparsify g₁ _).aestronglyMeasurable,
        hmp_mask1.map_eq]
      exact compressor_unbiased (by norm_num) g₁ (by norm_num)
  have hindep : ∀ m,
      ProbabilityTheory.IndepFun (Y m) (compG m) (ℙ : Measure CanonicalAggSpace) := fun m ↦ by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    let φ : (Fin 2 → Bool) → ℝ := fun x ↦ if x m then 1 else 0
    let ψ : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → EuclideanSpace ℝ (Fin 3) := fun z ↦
      Fin.cases (Optimization.stochasticSparsify g₀ (sparsifyProb g₀ (2 / 3)) z.1)
        (fun _ ↦ Optimization.stochasticSparsify g₁ (sparsifyProb g₁ (2 / 3)) z.2) m
    have hφ : Measurable φ :=
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply m) measurable_const)
        measurable_const measurable_const
    have hψ : Measurable ψ := by
      fin_cases m
      · exact (Optimization.measurable_stochasticSparsify g₀ (sparsifyProb g₀ (2 / 3))).comp
          measurable_fst
      · exact (Optimization.measurable_stochasticSparsify g₁ (sparsifyProb g₁ (2 / 3))).comp
          measurable_snd
    have hpreInter : (Y m ⁻¹' s) ∩ (compG m ⁻¹' t) =
        canonicalAggMeasEquiv ⁻¹' ((φ ⁻¹' s) ×ˢ (ψ ⁻¹' t)) := by
      fin_cases m <;> { ext ω; simp [Y, compG, φ, ψ, Set.mem_prod] }
    have hpreY' : Y m ⁻¹' s = canonicalAggMeasEquiv ⁻¹' ((φ ⁻¹' s) ×ˢ Set.univ) := by
      ext ω; simp [Y, φ, Set.mem_prod]
    have hpreG' : compG m ⁻¹' t = canonicalAggMeasEquiv ⁻¹' (Set.univ ×ˢ (ψ ⁻¹' t)) := by
      fin_cases m <;> { ext ω; simp [compG, ψ, Set.mem_prod] }
    rw [hpreInter, hpreY', hpreG',
      hmp_equiv.measure_preimage ((hφ hs).prod (hψ ht)).nullMeasurableSet,
      hmp_equiv.measure_preimage ((hφ hs).prod MeasurableSet.univ).nullMeasurableSet,
      hmp_equiv.measure_preimage (MeasurableSet.univ.prod (hψ ht)).nullMeasurableSet,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, one_mul]
  have hagg := (aggregatedGradient_unbiased canonicalFeelSystem hq_ne hY_meas hY_zo hY_prob
    hcompG_int hcompG_mean hindep).1
  refine hagg.trans ?_
  rw [Fin.sum_univ_two, htot]; norm_num [canonicalFeelSystem]; rfl

/-! ### 4. Section 2.3 Law of Large Numbers for Sparse Support Ratio -/

/-- Almost surely under `Optimization.bernoulliMaskLaw p` (for `0 ≤ p i ≤ 1`), every coordinate
mask entry `ω i` lies in `{0, 1}`. -/
theorem ae_zero_or_one_bernoulliMaskLaw {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    ∀ᵐ ω ∂(Optimization.bernoulliMaskLaw p), ∀ i, ω i = 0 ∨ ω i = 1 := by
  have hlaw : Optimization.bernoulliMaskLaw p = Measure.pi fun j ↦
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p j, hp0 j, hp1 j⟩ := by
    rw [Optimization.bernoulliMaskLaw_def]
    congr with j; congr 1; ext
    simp only [max_eq_left (hp0 j), min_eq_left (hp1 j)]
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i) (Optimization.bernoulliMaskLaw p)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p i, hp0 i, hp1 i⟩) := by
    rw [hlaw]; exact measurePreserving_eval _ i
  rw [ae_iff]
  have hpre : {ω : ι → ℝ | ¬(ω i = 0 ∨ ω i = 1)} =
      Function.eval i ⁻¹' ({0, 1} : Set ℝ)ᶜ := rfl
  have hmeas : MeasurableSet ({0, 1} : Set ℝ)ᶜ :=
    ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).compl
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem ⟨p i, hp0 i, hp1 i⟩
    hmeas (by simp) (by simp)

/-- Almost surely under `Optimization.bernoulliMaskLaw p` (for `0 ≤ p i ≤ 1`, `g i ≠ 0 → 0 < p i`,
and `g i = 0 → p i = 0`), the encoded support cardinality of `stochasticSparsify g p ω` equals
`∑ i, ω i`. -/
theorem ae_card_sparseEncode_stochasticSparsify_eq_sum {S : ℕ}
    (g : EuclideanSpace ℝ (Fin S)) {p : Fin S → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_zero : ∀ i, g i = 0 → p i = 0) :
    ∀ᵐ ω ∂(Optimization.bernoulliMaskLaw p),
      ((Optimization.sparseEncode (Optimization.stochasticSparsify g p ω)).card : ℝ) =
        ∑ i : Fin S, ω i := by
  have hlaw : Optimization.bernoulliMaskLaw p = Measure.pi fun j ↦
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p j, hp0 j, hp1 j⟩ := by
    rw [Optimization.bernoulliMaskLaw_def]
    congr with j; congr 1; ext
    simp only [max_eq_left (hp0 j), min_eq_left (hp1 j)]
  have hzero_ae : ∀ᵐ ω ∂(Optimization.bernoulliMaskLaw p), ∀ i : Fin S, g i = 0 → ω i = 0 := by
    rw [ae_all_iff]
    intro i
    by_cases hgi : g i = 0
    · have hmp : MeasurePreserving (Function.eval i) (Optimization.bernoulliMaskLaw p)
          (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p i, hp0 i, hp1 i⟩) := by
        rw [hlaw]; exact measurePreserving_eval _ i
      have hae0 : ∀ᵐ ω ∂(Optimization.bernoulliMaskLaw p), ω i = 0 := by
        rw [ae_iff]
        have hpre : {ω : Fin S → ℝ | ¬ω i = 0} = Function.eval i ⁻¹' ({0} : Set ℝ)ᶜ := rfl
        have hmeas : MeasurableSet ({0} : Set ℝ)ᶜ := (measurableSet_singleton (0 : ℝ)).compl
        have hpi0 : (⟨p i, hp0 i, hp1 i⟩ : unitInterval) = 0 := Subtype.ext (hp_zero i hgi)
        rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet,
          ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem ⟨p i, hp0 i, hp1 i⟩
            hmeas (by simp) (by simp), hpi0]
        simp
      filter_upwards [hae0] with ω hω
      intro _
      exact hω
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hgi
  filter_upwards [ae_zero_or_one_bernoulliMaskLaw hp0 hp1, hzero_ae] with ω hzo hz
  rw [Optimization.card_sparseEncode_eq_l0Norm, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Optimization.stochasticSparsify_apply]
  by_cases hgi : g i = 0
  · rw [hgi, zero_div, mul_zero, hz i hgi, ite_eq_right_iff.mpr fun h ↦ absurd rfl h]
  · have hpi : p i ≠ 0 := (hp_pos i hgi).ne'
    rcases hzo i with h0 | h1
    · rw [h0, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd rfl h]
    · rw [h1, one_mul, ite_eq_left_iff.mpr fun h ↦ absurd (div_ne_zero hgi hpi) h]

private lemma sum_div_stats_bernoulliMaskLaw {S : ℕ} (hS : 0 < S) {p : Fin S → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    let μ := Optimization.bernoulliMaskLaw p
    let u : (Fin S → ℝ) → ℝ := fun ω ↦ (∑ i : Fin S, ω i) / (S : ℝ)
    MemLp u 2 μ ∧ ∫ ω, u ω ∂μ = (∑ i : Fin S, p i) / (S : ℝ) ∧
      Var[u; μ] = (∑ i : Fin S, p i * (1 - p i)) / (S : ℝ) ^ 2 := by
  intro μ u
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hu_meas : Measurable u :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const (S : ℝ)
  have hu_memLp : MemLp u 2 μ := by
    refine memLp_of_bounded (a := 0) (b := 1) ?_ hu_meas.aestronglyMeasurable 2
    filter_upwards [ae_zero_or_one_bernoulliMaskLaw hp0 hp1] with ω hω
    have h01 : ∀ i, ω i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      rcases hω i with h0 | h1
      · simp only [h0, Set.mem_Icc, le_rfl, zero_le_one, and_self]
      · simp only [h1, Set.mem_Icc, le_rfl, zero_le_one, and_self]
    exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (h01 i).1) hS_pos.le,
      (div_le_one hS_pos).mpr ((Finset.sum_le_sum fun i _ ↦ (h01 i).2).trans_eq
        (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]))⟩
  have hcoord : ∀ i : Fin S, MemLp (fun ω : Fin S → ℝ ↦ ω i) 2 μ := fun i ↦ by
    refine memLp_of_bounded (a := 0) (b := 1) ?_
      (measurable_pi_apply i).aestronglyMeasurable 2
    filter_upwards [ae_zero_or_one_bernoulliMaskLaw hp0 hp1] with ω hω
    rcases hω i with h0 | h1
    · simp only [h0, Set.mem_Icc, le_rfl, zero_le_one, and_self]
    · simp only [h1, Set.mem_Icc, le_rfl, zero_le_one, and_self]
  have hu_mean : ∫ ω, u ω ∂μ = (∑ i : Fin S, p i) / (S : ℝ) := by
    dsimp [u]
    rw [integral_div,
      integral_finsetSum Finset.univ fun i _ ↦ (hcoord i).integrable one_le_two]
    exact congrArg (· / (S : ℝ))
      (Finset.sum_congr rfl fun i _ ↦ Optimization.integral_eval_bernoulliMaskLaw hp0 hp1 i)
  have hu_smul : u = (1 / (S : ℝ)) • ∑ i ∈ Finset.univ, fun ω : Fin S → ℝ ↦ ω i := by
    ext ω
    simp only [u, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_inv_mul, mul_one]
  have hvar_sum : Var[∑ i ∈ Finset.univ, fun ω : Fin S → ℝ ↦ ω i; μ] =
      ∑ i : Fin S, p i * (1 - p i) := by
    rw [IndepFun.variance_sum (fun i _ ↦ hcoord i)
      (fun i _ j _ hij ↦ Optimization.indepFun_eval_bernoulliMaskLaw p hij)]
    exact Finset.sum_congr rfl fun i _ ↦ Optimization.variance_eval_bernoulliMaskLaw hp0 hp1 i
  have hvar : Var[u; μ] = (∑ i : Fin S, p i * (1 - p i)) / (S : ℝ) ^ 2 := by
    rw [hu_smul, variance_smul, hvar_sum]
    field_simp [hS_pos.ne']
  exact ⟨hu_memLp, hu_mean, hvar⟩

/-- Exact mean-squared deviation of the sparsified support ratio
`(sparseEncode (stochasticSparsify g p ω)).card / S` around `(∑ i, p i) / S`. -/
theorem variance_sparseEncode_ratio_eq {S : ℕ} (hS : 0 < S)
    (g : EuclideanSpace ℝ (Fin S)) {p : Fin S → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_zero : ∀ i, g i = 0 → p i = 0) :
    ∫ ω, (((Optimization.sparseEncode (Optimization.stochasticSparsify g p ω)).card : ℝ) /
        (S : ℝ) - (∑ i : Fin S, p i) / (S : ℝ)) ^ 2 ∂(Optimization.bernoulliMaskLaw p) =
      (∑ i : Fin S, p i * (1 - p i)) / (S : ℝ) ^ 2 := by
  let μ := Optimization.bernoulliMaskLaw p
  let u : (Fin S → ℝ) → ℝ := fun ω ↦ (∑ i : Fin S, ω i) / (S : ℝ)
  let r : ℝ := (∑ i : Fin S, p i) / (S : ℝ)
  obtain ⟨hu_memLp, hu_mean, hu_var⟩ := sum_div_stats_bernoulliMaskLaw hS hp0 hp1
  have hae : (fun ω : Fin S → ℝ ↦
        (((Optimization.sparseEncode (Optimization.stochasticSparsify g p ω)).card : ℝ) /
          (S : ℝ) - r) ^ 2) =ᵐ[μ] fun ω ↦ (u ω - r) ^ 2 := by
    filter_upwards [ae_card_sparseEncode_stochasticSparsify_eq_sum g hp0 hp1 hp_pos hp_zero]
      with ω hω
    dsimp only [u]; rw [hω]
  rw [integral_congr_ae hae]
  dsimp only [u, r]
  rw [← hu_var, ← hu_mean, ProbabilityTheory.variance_eq_integral hu_memLp.aemeasurable]

/-- Variance upper bound `1 / (4 * S)` for the sparsified support ratio around
`(∑ i, p i) / S`. -/
theorem variance_sparseEncode_ratio_le {S : ℕ} (hS : 0 < S)
    (g : EuclideanSpace ℝ (Fin S)) {p : Fin S → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_zero : ∀ i, g i = 0 → p i = 0) :
    ∫ ω, (((Optimization.sparseEncode (Optimization.stochasticSparsify g p ω)).card : ℝ) /
        (S : ℝ) - (∑ i : Fin S, p i) / (S : ℝ)) ^ 2 ∂(Optimization.bernoulliMaskLaw p) ≤
      1 / (4 * (S : ℝ)) := by
  rw [variance_sparseEncode_ratio_eq hS g hp0 hp1 hp_pos hp_zero]
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hsum_le : ∑ i : Fin S, p i * (1 - p i) ≤ (S : ℝ) / 4 :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 / 4 : ℝ)) fun i _ ↦ by
      nlinarith [sq_nonneg (p i - 1 / 2)]).trans_eq
      (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
  exact (div_le_div_of_nonneg_right hsum_le (sq_nonneg (S : ℝ))).trans_eq
    (by field_simp [hS_pos.ne'])

/-- Finite-dimension Chebyshev tail bound for the sparsified coordinate ratio: for `0 < S` and
`0 < ε`, the deviation probability `ℙ(|card / S - (∑ i, p i) / S| ≥ ε)` is at most
`1 / (4 * S * ε ^ 2)`. -/
theorem prob_abs_sparseEncode_ratio_sub_le {S : ℕ} (hS : 0 < S)
    (g : EuclideanSpace ℝ (Fin S)) {p : Fin S → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hp_pos : ∀ i, g i ≠ 0 → 0 < p i) (hp_zero : ∀ i, g i = 0 → p i = 0)
    {ε : ℝ} (hε : 0 < ε) :
    (Optimization.bernoulliMaskLaw p).real
        {ω : Fin S → ℝ |
          ε ≤ |((Optimization.sparseEncode (Optimization.stochasticSparsify g p ω)).card : ℝ) /
            (S : ℝ) - (∑ i : Fin S, p i) / (S : ℝ)|} ≤
      1 / (4 * (S : ℝ) * ε ^ 2) := by
  let μ := Optimization.bernoulliMaskLaw p
  let u : (Fin S → ℝ) → ℝ := fun ω ↦ (∑ i : Fin S, ω i) / (S : ℝ)
  let r : ℝ := (∑ i : Fin S, p i) / (S : ℝ)
  obtain ⟨hu_memLp, hu_mean, hu_var⟩ := sum_div_stats_bernoulliMaskLaw hS hp0 hp1
  have hae_set : {ω : Fin S → ℝ |
        ε ≤ |((Optimization.sparseEncode (Optimization.stochasticSparsify g p ω)).card : ℝ) /
          (S : ℝ) - r|} =ᵐ[μ] {ω | ε ≤ |u ω - μ[u]|} := by
    filter_upwards [ae_card_sparseEncode_stochasticSparsify_eq_sum g hp0 hp1 hp_pos hp_zero]
      with ω hω
    change ε ≤ |((Optimization.sparseEncode
        (Optimization.stochasticSparsify g p ω)).card : ℝ) / (S : ℝ) - r| ↔
      ε ≤ |u ω - μ[u]|
    dsimp only [u]; rw [hω, hu_mean]
  have hcheb : μ.real {ω | ε ≤ |u ω - μ[u]|} ≤ Var[u; μ] / ε ^ 2 := by
    have hle := ProbabilityTheory.meas_ge_le_variance_div_sq hu_memLp hε
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _)) hle
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hsum_le : ∑ i : Fin S, p i * (1 - p i) ≤ (S : ℝ) / 4 :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 / 4 : ℝ)) fun i _ ↦ by
      nlinarith [sq_nonneg (p i - 1 / 2)]).trans_eq
      (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
  have hvar_le : Var[u; μ] ≤ 1 / (4 * (S : ℝ)) := by
    rw [hu_var]
    exact (div_le_div_of_nonneg_right hsum_le (sq_nonneg (S : ℝ))).trans_eq
      (by field_simp [hS_pos.ne'])
  change μ.real _ ≤ _
  rw [measureReal_congr hae_set]
  calc μ.real {ω | ε ≤ |u ω - μ[u]|} ≤ Var[u; μ] / ε ^ 2 := hcheb
    _ ≤ (1 / (4 * (S : ℝ))) / ε ^ 2 := div_le_div_of_nonneg_right hvar_le (sq_nonneg ε)
    _ = 1 / (4 * (S : ℝ) * ε ^ 2) := by ring

/-- Law of Large Numbers in $L^2$ for the sparsified coordinate ratio: as `S → ∞`, the
mean-squared deviation of `(sparseEncode (stochasticSparsify (g S) (p S) ω)).card / S` from
`(∑ i, p S i) / S` converges to `0`. -/
theorem tendsto_l2_sparseEncode_ratio
    (g : (S : ℕ) → EuclideanSpace ℝ (Fin S)) (p : (S : ℕ) → Fin S → ℝ)
    (hp0 : ∀ S i, 0 ≤ p S i) (hp1 : ∀ S i, p S i ≤ 1)
    (hp_pos : ∀ S i, g S i ≠ 0 → 0 < p S i) (hp_zero : ∀ S i, g S i = 0 → p S i = 0) :
    Filter.Tendsto
      (fun S : ℕ ↦
        ∫ ω, (((Optimization.sparseEncode
          (Optimization.stochasticSparsify (g S) (p S) ω)).card : ℝ) / (S : ℝ) -
            (∑ i : Fin S, p S i) / (S : ℝ)) ^ 2
          ∂(Optimization.bernoulliMaskLaw (p S)))
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ S : ℕ in Filter.atTop,
      ∫ ω, (((Optimization.sparseEncode
        (Optimization.stochasticSparsify (g S) (p S) ω)).card : ℝ) / (S : ℝ) -
          (∑ i : Fin S, p S i) / (S : ℝ)) ^ 2
        ∂(Optimization.bernoulliMaskLaw (p S)) ≤ 1 / (4 * (S : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    exact variance_sparseEncode_ratio_le (Nat.succ_le_iff.mp hS) (g S)
      (hp0 S) (hp1 S) (hp_pos S) (hp_zero S)
  have htend_rhs : Filter.Tendsto (fun S : ℕ ↦ 1 / (4 * (S : ℝ))) Filter.atTop (nhds 0) := by
    have h4S : Filter.Tendsto (fun S : ℕ ↦ 4 * (S : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h4S).congr fun S ↦ (one_div _).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound

/-- Law of Large Numbers in probability for the sparsified coordinate ratio: for every `ε > 0`,
the probability that `|(sparseEncode (stochasticSparsify (g S) (p S) ω)).card / S - (∑ i,
p S i) / S| ≥ ε` converges to `0` as `S → ∞`. -/
theorem tendsto_inProb_sparseEncode_ratio
    (g : (S : ℕ) → EuclideanSpace ℝ (Fin S)) (p : (S : ℕ) → Fin S → ℝ)
    (hp0 : ∀ S i, 0 ≤ p S i) (hp1 : ∀ S i, p S i ≤ 1)
    (hp_pos : ∀ S i, g S i ≠ 0 → 0 < p S i) (hp_zero : ∀ S i, g S i = 0 → p S i = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun S : ℕ ↦
        (Optimization.bernoulliMaskLaw (p S)).real
          {ω : Fin S → ℝ |
            ε ≤ |((Optimization.sparseEncode
              (Optimization.stochasticSparsify (g S) (p S) ω)).card : ℝ) / (S : ℝ) -
                (∑ i : Fin S, p S i) / (S : ℝ)|})
      Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ S : ℕ in Filter.atTop,
      (Optimization.bernoulliMaskLaw (p S)).real
        {ω : Fin S → ℝ |
          ε ≤ |((Optimization.sparseEncode
            (Optimization.stochasticSparsify (g S) (p S) ω)).card : ℝ) / (S : ℝ) -
              (∑ i : Fin S, p S i) / (S : ℝ)|} ≤ 1 / (4 * (S : ℝ) * ε ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    exact prob_abs_sparseEncode_ratio_sub_le (Nat.succ_le_iff.mp hS) (g S)
      (hp0 S) (hp1 S) (hp_pos S) (hp_zero S) hε
  have htend_rhs : Filter.Tendsto (fun S : ℕ ↦ 1 / (4 * (S : ℝ) * ε ^ 2))
      Filter.atTop (nhds 0) := by
    have h4S : Filter.Tendsto (fun S : ℕ ↦ 4 * (S : ℝ) * ε ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hε)
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    exact (tendsto_inv_atTop_zero.comp h4S).congr fun S ↦ (one_div _).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

private lemma compressEncode_zero_eq_empty {S : ℕ} (g : EuclideanSpace ℝ (Fin S))
    (ω : Fin S → ℝ) :
    compressEncode g 0 ω = ∅ := by
  have hp0 : ∀ i, sparsifyProb g 0 i = 0 := fun i ↦ by
    have hsum0 : ∑ j : Fin S, Optimization.optimalSparsifyProb g (0 * (S : ℝ)) j = 0 := by
      rw [zero_mul, Optimization.sum_optimalSparsifyProb_eq_min g le_rfl,
        min_eq_left (Nat.cast_nonneg _)]
    rw [sparsifyProb_apply]
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ Optimization.optimalSparsifyProb_nonneg g (0 * (S : ℝ)) j)).mp
      hsum0 i (Finset.mem_univ i)
  have hvec0 : Optimization.stochasticSparsify g (sparsifyProb g 0) ω = 0 := by
    ext i; rw [Optimization.stochasticSparsify_apply, hp0 i, div_zero, mul_zero]; rfl
  rw [compressEncode_def, hvec0, Optimization.sparseEncode_def]
  ext x; simp

private lemma sparsifyProb_pos_mean {S : ℕ} (hS : 0 < S)
    (g : EuclideanSpace ℝ (Fin S)) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hg : ∀ i, g i ≠ 0) :
    (∑ i : Fin S, sparsifyProb g r i) / (S : ℝ) = r := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hsupp : Finset.univ.filter (fun i : Fin S ↦ g i ≠ 0) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ hg i
  rw [sparsifyProb_def,
    Optimization.sum_optimalSparsifyProb_eq_min g (mul_pos hr0 hS_pos).le,
    hsupp, Finset.card_fin, min_eq_left (mul_le_of_le_one_left hS_pos.le hr1),
    mul_div_cancel_right₀ r hS_pos.ne']

/-- Law of Large Numbers in $L^2$ for optimal stochastic compression (`compressEncode`): when
`r ∈ [0, 1]` and each `g S` has full support, the mean-squared deviation of
`((compressEncode (g S) r ω).card : ℝ) / (S : ℝ)` from `r` converges to `0` as `S → ∞`. -/
theorem tendsto_l2_compressEncode_ratio
    (g : (S : ℕ) → EuclideanSpace ℝ (Fin S)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ S i, g S i ≠ 0) :
    Filter.Tendsto
      (fun S : ℕ ↦
        ∫ ω, (((compressEncode (g S) r ω).card : ℝ) / (S : ℝ) - r) ^ 2
          ∂(Optimization.bernoulliMaskLaw (sparsifyProb (g S) r)))
      Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · have hzero : ∀ S : ℕ,
        ∫ ω, (((compressEncode (g S) 0 ω).card : ℝ) / (S : ℝ) - 0) ^ 2
          ∂(Optimization.bernoulliMaskLaw (sparsifyProb (g S) 0)) = 0 := fun S ↦ by
      simp_rw [compressEncode_zero_eq_empty (g S)]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    simp_rw [hzero]
    exact tendsto_const_nhds
  · let p : (S : ℕ) → Fin S → ℝ := fun S ↦ sparsifyProb (g S) r
    refine (tendsto_l2_sparseEncode_ratio g p
      (fun S i ↦ Optimization.optimalSparsifyProb_nonneg _ _ i)
      (fun S i ↦ Optimization.optimalSparsifyProb_le_one _ _ i)
      (fun S i hgi ↦ by
        rcases Nat.eq_zero_or_pos S with rfl | hS
        · exact Fin.elim0 i
        · exact Optimization.optimalSparsifyProb_pos_of_ne_zero (g S)
            (mul_pos hr_pos (Nat.cast_pos.mpr hS)) hgi)
      (fun S i hgi ↦ Optimization.optimalSparsifyProb_apply_of_eq_zero _ hgi)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hmean := sparsifyProb_pos_mean (Nat.succ_le_iff.mp hS) (g S) hr_pos hr.2 (hg S)
    simp_rw [compressEncode_def, p, hmean]

/-- Law of Large Numbers in probability for optimal stochastic compression (`compressEncode`): when
`r ∈ [0, 1]` and each `g S` has full support, for every `ε > 0`, the probability that
`|((compressEncode (g S) r ω).card : ℝ) / (S : ℝ) - r| ≥ ε` converges to `0` as `S → ∞`. -/
theorem tendsto_inProb_compressEncode_ratio
    (g : (S : ℕ) → EuclideanSpace ℝ (Fin S)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ S i, g S i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun S : ℕ ↦
        (Optimization.bernoulliMaskLaw (sparsifyProb (g S) r)).real
          {ω : Fin S → ℝ |
            ε ≤ |((compressEncode (g S) r ω).card : ℝ) / (S : ℝ) - r|})
      Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · have hset0 : ∀ S,
        {ω : Fin S → ℝ | ε ≤ |((compressEncode (g S) 0 ω).card : ℝ) / (S : ℝ) - 0|} = ∅ := by
      intro S; ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [compressEncode_zero_eq_empty]
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]
      exact hε
    simp_rw [hset0, measureReal_empty]
    exact tendsto_const_nhds
  · let p : (S : ℕ) → Fin S → ℝ := fun S ↦ sparsifyProb (g S) r
    refine (tendsto_inProb_sparseEncode_ratio g p
      (fun S i ↦ Optimization.optimalSparsifyProb_nonneg _ _ i)
      (fun S i ↦ Optimization.optimalSparsifyProb_le_one _ _ i)
      (fun S i hgi ↦ by
        rcases Nat.eq_zero_or_pos S with rfl | hS
        · exact Fin.elim0 i
        · exact Optimization.optimalSparsifyProb_pos_of_ne_zero (g S)
            (mul_pos hr_pos (Nat.cast_pos.mpr hS)) hgi)
      (fun S i hgi ↦ Optimization.optimalSparsifyProb_apply_of_eq_zero _ hgi) hε).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hmean := sparsifyProb_pos_mean (Nat.succ_le_iff.mp hS) (g S) hr_pos hr.2 (hg S)
    simp_rw [compressEncode_def, p, hmean]

end Papers.arxiv_2305_03969

end
