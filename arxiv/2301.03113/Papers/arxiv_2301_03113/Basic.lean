module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Yang Luo, "Randomized
   Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems", arXiv:2301.03113v5,
   https://arxiv.org/abs/2301.03113v5, DOI: https://doi.org/10.1287/moor.2024.0414. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Foundations for Randomized Block-Coordinate Optimistic Gradient Algorithms

This module provides the foundational block-coordinate Euclidean/Hilbert space geometry, operator
regularity assumptions, deterministic and practical algorithmic recurrences, and filtered block
sampling infrastructure for the formalization of Quoc Tran-Dinh and Yang Luo, *Randomized
Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems* (`arXiv:2301.03113v5`,
DOI `10.1287/moor.2024.0414`):

- **Block projections and weighted norms** on `PiLp 2 E`: `blockProj`, `weightedNormSq`, and
  `weightedNorm`, together with algebraic, inner-product, and norm identities.
- **Operator assumptions**: block-coordinate Lipschitz continuity (`IsBlockLipschitz`), the scalar
  and block-weighted weak Minty solution conditions (`IsWeakMinty`, `IsWeightedWeakMinty`),
  block-coordinate cocoercivity (`IsBlockCocoercive`), and summed weighted cocoercivity
  (`IsWeightedCocoercive`), together with Lipschitz and continuity consequences and the equivalence
  between constant-weight cocoercivity and `IsCocoercive`.
- **ARCOG, RCOG, and practical variant**: recursive definitions of the general accelerated scheme
  (`arcogPair`, `arcogSeq`, `arcogPrev`), its non-accelerated constant-stepsize specialization
  (`rcogSeq`, `rcogPrev`), finite-history dependence (`arcogPair_eq_of_eq_lt`), and the sparse
  change-of-variables practical variant (`tauSeq`, `cSeq`, `cPrev`, `arcogPracticalRec`,
  `arcogPracticalW`, `arcogPracticalZ`, `arcogPracticalX`) together with its exact equivalence to
  ARCOG (`arcogPractical_eq_arcogSeq`).
- **Block sampling, conditional expectation, and canonical product space**: the filtered sampling
  predicate `IsBlockSampling`, finite-history factorization (`histMap`, `exists_hist_arcogPair`,
  strong measurability and integrability of iterates), one-step conditional and total expectation
  identities (`IsBlockSampling.condExp_step_eq_sum`, `IsBlockSampling.integral_step_eq_sum`), and
  an explicit canonical probability space constructed via `MeasureTheory.Measure.infinitePi`
  (`categoricalMeasure`, `blockSamplingMeasure`, `blockSamplingFiltration`,
  `isBlockSampling_canonical`).

## Main declarations

- `blockProj`, `blockProj_def`, `blockProj_apply_self`, `blockProj_apply_ne`, `blockProj_zero`,
  `blockProj_add`, `blockProj_sub`, `blockProj_smul`, `blockProj_neg`, `inner_blockProj_left`,
  `inner_blockProj_right`, `norm_blockProj_sq`, `sum_blockProj`
- `weightedNormSq`, `weightedNormSq_def`, `weightedNormSq_nonneg`, `weightedNormSq_one`,
  `weightedNormSq_blockProj`, `weightedNormSq_smul`, `weightedNormSq_zero`,
  `weightedNorm`, `weightedNorm_def`, `weightedNorm_sq_eq`
- `IsBlockLipschitz`, `isBlockLipschitz_def`, `isBlockLipschitz_iff`,
  `IsWeakMinty`, `isWeakMinty_def`, `isWeakMinty_iff`,
  `IsWeightedWeakMinty`, `isWeightedWeakMinty_iff`, `isWeightedWeakMinty_const_iff_isWeakMinty`,
  `IsWeightedWeakMinty.blockwise_of_isBlockLipschitz`,
  `IsBlockCocoercive`, `isBlockCocoercive_def`, `isBlockCocoercive_iff`,
  `IsWeightedCocoercive`, `isWeightedCocoercive_def`, `isWeightedCocoercive_iff`,
  `IsBlockCocoercive.isWeightedCocoercive`, `isWeightedCocoercive_const_iff_isCocoercive`,
  `IsBlockLipschitz.norm_sub_le_max`, `IsWeightedCocoercive.norm_sub_le`,
  `IsWeightedCocoercive.continuous`, `IsWeightedCocoercive.norm_le_of_zero`,
  `IsWeightedCocoercive.inner_le_of_zero`
- `arcogPair`, `arcogPair_def`, `arcogPair_zero`, `arcogPair_succ`,
  `arcogSeq`, `arcogSeq_def`, `arcogSeq_zero`, `arcogSeq_succ`,
  `arcogPrev`, `arcogPrev_def`, `arcogPrev_zero`, `arcogPrev_succ`,
  `arcogPair_eq_of_eq_lt`, `rcogSeq`, `rcogSeq_def`, `rcogSeq_zero`, `rcogSeq_succ`,
  `rcogPrev`, `rcogPrev_def`, `rcogPrev_zero`, `rcogPrev_succ`
- `tauSeq`, `tauSeq_def`, `tauSeq_zero`, `tauSeq_succ`, `tauSeq_ne_zero`,
  `cSeq`, `cSeq_def`, `cSeq_zero`, `cSeq_succ`,
  `cPrev`, `cPrev_def`, `cPrev_zero`, `cPrev_succ`,
  `arcogPracticalRec`, `arcogPracticalRec_def`, `arcogPracticalRec_zero`, `arcogPracticalRec_succ`,
  `arcogPracticalW`, `arcogPracticalW_def`, `arcogPracticalW_zero`,
  `arcogPracticalZ`, `arcogPracticalZ_def`, `arcogPracticalZ_zero`,
  `arcogPracticalX`, `arcogPracticalX_def`, `arcogPracticalX_zero`,
  `tauSeq_smul_arcogPracticalW`, `arcogPractical_eq_arcogSeq`
- `IsBlockSampling`, `isBlockSampling_def`, `isBlockSampling_iff`,
  `IsBlockSampling.pos`, `IsBlockSampling.sum_eq_one`, `IsBlockSampling.measurable_iSeq`,
  `IsBlockSampling.indep`, `IsBlockSampling.measure_preimage_singleton`,
  `histMap`, `histMap_def`, `histMap_apply`, `IsBlockSampling.measurable_histMap`,
  `IsBlockSampling.stronglyMeasurable_of_hist`, `IsBlockSampling.integrable_of_hist`,
  `exists_hist_arcogPair`, `IsBlockSampling.stronglyMeasurable_arcogPair`,
  `IsBlockSampling.stronglyMeasurable_arcogSeq`, `IsBlockSampling.stronglyMeasurable_arcogPrev`,
  `IsBlockSampling.integrable_of_arcogPair`,
  `IsBlockSampling.condExp_step_eq_sum`, `IsBlockSampling.integral_step_eq_sum`,
  `categoricalMeasure`, `categoricalMeasure_def`, `categoricalMeasure_singleton`,
  `isProbabilityMeasure_categoricalMeasure`,
  `blockSamplingMeasure`, `blockSamplingMeasure_def`, `isProbabilityMeasure_blockSamplingMeasure`,
  `blockSamplingFiltration`, `blockSamplingFiltration_def`, `blockSamplingFiltration_apply`,
  `isBlockSampling_canonical`

## Source correspondence

Anchored to `ARBC_Method_AcceptedVersion.tex` (`arXiv:2301.03113v5`):
- Section 3: `blockProj`, `weightedNormSq`, `weightedNorm`.
- , , :
  `IsBlockLipschitz`, `IsWeightedWeakMinty`, `IsWeakMinty`, `IsBlockLipschitz.norm_sub_le_max`,
  `IsWeightedWeakMinty.blockwise_of_isBlockLipschitz`.
- , : `IsWeightedCocoercive`, `IsBlockCocoercive`,
  `IsBlockCocoercive.isWeightedCocoercive`, `isWeightedCocoercive_const_iff_isCocoercive`,
  `IsWeightedCocoercive.norm_sub_le`, `IsWeightedCocoercive.continuous`,
  `IsWeightedCocoercive.norm_le_of_zero`, `IsWeightedCocoercive.inner_le_of_zero`.
- , , :
  `arcogPair`, `arcogSeq`, `arcogPrev`, `rcogSeq`, `rcogPrev`, `IsBlockSampling`.
- , ,
  , :
  `tauSeq`, `cSeq`, `cPrev`, `arcogPracticalRec`, `arcogPracticalW`, `arcogPracticalZ`,
  `arcogPracticalX`, `tauSeq_smul_arcogPracticalW`, `arcogPractical_eq_arcogSeq`.
-/

public section

namespace Papers.arxiv_2301_03113

open scoped InnerProductSpace ENNReal MeasureTheory

/-! ### Block Projections and Weighted Norms on `PiLp 2 E` -/

section BlockProjZero

variable {ι : Type*} {E : ι → Type*} [∀ i, Zero (E i)]

/-- Projection of a block vector $x \in \Pi_2 E$ onto the $i$-th block coordinate, retaining the
$i$-th block and setting all other blocks to zero. -/
noncomputable def blockProj (i : ι) (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 (fun j ↦ by classical exact if h : j = i then h ▸ x i else 0)

/-- Definitional equality for `blockProj`. -/
theorem blockProj_def (i : ι) (x : PiLp 2 E) :
    blockProj i x =
      WithLp.toLp 2 (fun j ↦ by classical exact if h : j = i then h ▸ x i else 0) :=
  by rfl

/-- Evaluating `blockProj i x` at block `i` recovers `x i`. -/
@[simp, grind =]
theorem blockProj_apply_self (i : ι) (x : PiLp 2 E) : blockProj i x i = x i := by
  change (by classical exact if h : i = i then h ▸ x i else (0 : E i)) = x i
  simp

/-- Evaluating `blockProj i x` at any block `j ≠ i` yields `0`. -/
@[simp, grind =]
theorem blockProj_apply_ne {i j : ι} (h : j ≠ i) (x : PiLp 2 E) : blockProj i x j = 0 := by
  dsimp only [blockProj]
  exact dite_eq_right h

/-- Block projection commutes with scalar multiplication. -/
@[simp]
theorem blockProj_smul {R : Type*} [∀ i, SMulZeroClass R (E i)]
    (i : ι) (c : R) (x : PiLp 2 E) :
    blockProj i (c • x) = c • blockProj i x := by
  ext j
  rw [WithLp.ofLp_smul, Pi.smul_apply]
  by_cases h : j = i
  · subst h
    rw [blockProj_apply_self, blockProj_apply_self]
    rfl
  · rw [blockProj_apply_ne h, blockProj_apply_ne h, smul_zero]

end BlockProjZero

section BlockProjAddCommGroup

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]

/-- Projecting the zero block vector onto block `i` gives `0`. -/
@[simp, grind =]
theorem blockProj_zero (i : ι) : blockProj i (0 : PiLp 2 E) = 0 := by
  ext j
  rw [WithLp.ofLp_zero, Pi.zero_apply]
  by_cases h : j = i
  · subst h
    change blockProj j (0 : PiLp 2 E) j = 0
    rw [blockProj_apply_self]
    rfl
  · exact blockProj_apply_ne h (0 : PiLp 2 E)

/-- Block projection commutes with vector addition. -/
@[simp]
theorem blockProj_add (i : ι) (x y : PiLp 2 E) :
    blockProj i (x + y) = blockProj i x + blockProj i y := by
  ext j
  rw [WithLp.ofLp_add, Pi.add_apply]
  by_cases h : j = i
  · subst h
    change blockProj j (x + y) j = blockProj j x j + blockProj j y j
    rw [blockProj_apply_self, blockProj_apply_self, blockProj_apply_self]
    rfl
  · change blockProj i (x + y) j = blockProj i x j + blockProj i y j
    rw [blockProj_apply_ne h, blockProj_apply_ne h, blockProj_apply_ne h, add_zero]

/-- Block projection commutes with vector subtraction. -/
@[simp]
theorem blockProj_sub (i : ι) (x y : PiLp 2 E) :
    blockProj i (x - y) = blockProj i x - blockProj i y := by
  ext j
  rw [WithLp.ofLp_sub, Pi.sub_apply]
  by_cases h : j = i
  · subst h
    change blockProj j (x - y) j = blockProj j x j - blockProj j y j
    rw [blockProj_apply_self, blockProj_apply_self, blockProj_apply_self]
    rfl
  · change blockProj i (x - y) j = blockProj i x j - blockProj i y j
    rw [blockProj_apply_ne h, blockProj_apply_ne h, blockProj_apply_ne h, sub_self]

/-- Block projection commutes with negation. -/
@[simp]
theorem blockProj_neg (i : ι) (x : PiLp 2 E) :
    blockProj i (-x) = -blockProj i x := by
  ext j
  rw [WithLp.ofLp_neg, Pi.neg_apply]
  by_cases h : j = i
  · subst h
    change blockProj j (-x) j = -blockProj j x j
    rw [blockProj_apply_self, blockProj_apply_self]
    rfl
  · change blockProj i (-x) j = -blockProj i x j
    rw [blockProj_apply_ne h, blockProj_apply_ne h, neg_zero]

/-- Summing all block projections reconstructs the original block vector. -/
theorem sum_blockProj [Fintype ι] (x : PiLp 2 E) : ∑ i : ι, blockProj i x = x := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · exact blockProj_apply_self j x
  · intro i _ hij
    exact blockProj_apply_ne (Ne.symm hij) x
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end BlockProjAddCommGroup

section BlockProjInnerNorm

variable {ι : Type*} [Fintype ι] {E : ι → Type*}

/-- The squared norm of the $i$-th block projection equals the squared norm of the $i$-th block. -/
@[simp, grind =]
theorem norm_blockProj_sq [∀ i, SeminormedAddCommGroup (E i)] (i : ι) (x : PiLp 2 E) :
    ‖blockProj i x‖ ^ 2 = ‖x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
  · simp only [blockProj_apply_self]
  · intro j _ hji
    simp only [blockProj_apply_ne hji, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Inner product with a block projection on the left restricts to the $i$-th block inner
product. -/
@[simp, grind =]
theorem inner_blockProj_left [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (i : ι) (x y : PiLp 2 E) :
    ⟪blockProj i x, y⟫_ℝ = ⟪x i, y i⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp only [blockProj_apply_self]
  · intro j _ hji
    simp only [blockProj_apply_ne hji, inner_zero_left]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Inner product with a block projection on the right restricts to the $i$-th block inner
product. -/
@[simp, grind =]
theorem inner_blockProj_right [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (i : ι) (x y : PiLp 2 E) :
    ⟪x, blockProj i y⟫_ℝ = ⟪x i, y i⟫_ℝ := by
  rw [real_inner_comm, inner_blockProj_left, real_inner_comm]

end BlockProjInnerNorm

section WeightedNorm

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-- Block-weighted squared norm $\sum_{i} \sigma_i \|x_i\|^2$ on `PiLp 2 E` for block weights
$\sigma : \iota \to \mathbb{R}$. -/
def weightedNormSq (σ : ι → ℝ) (x : PiLp 2 E) : ℝ :=
  ∑ i : ι, σ i * ‖x i‖ ^ 2

/-- Definitional equality for `weightedNormSq`. -/
theorem weightedNormSq_def (σ : ι → ℝ) (x : PiLp 2 E) :
    weightedNormSq σ x = ∑ i : ι, σ i * ‖x i‖ ^ 2 :=
  by rfl

/-- The weighted squared norm is nonnegative whenever all block weights are nonnegative. -/
theorem weightedNormSq_nonneg {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i) (x : PiLp 2 E) :
    0 ≤ weightedNormSq σ x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ i) (sq_nonneg _)

/-- With unit weights $\sigma_i = 1$, the weighted squared norm equals the standard squared
`PiLp 2` norm. -/
@[simp, grind =]
theorem weightedNormSq_one (x : PiLp 2 E) :
    weightedNormSq (fun _ ↦ 1) x = ‖x‖ ^ 2 := by
  simp [weightedNormSq, PiLp.norm_sq_eq_of_L2]

/-- The weighted squared norm of a single-block projection equals $\sigma_i \|x_i\|^2$. -/
@[simp, grind =]
theorem weightedNormSq_blockProj (σ : ι → ℝ) (i : ι) (x : PiLp 2 E) :
    weightedNormSq σ (blockProj i x) = σ i * ‖x i‖ ^ 2 := by
  rw [weightedNormSq, Finset.sum_eq_single i]
  · simp only [blockProj_apply_self]
  · intro j _ hji
    simp only [blockProj_apply_ne hji, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The weighted squared norm of the zero block vector vanishes. -/
@[simp, grind =]
theorem weightedNormSq_zero (σ : ι → ℝ) : weightedNormSq σ (0 : PiLp 2 E) = 0 := by
  simp [weightedNormSq]

/-- Scaling a block vector by $c \in \mathbb{R}$ multiplies its weighted squared norm by $c^2$. -/
@[simp, grind =]
theorem weightedNormSq_smul [∀ i, NormedSpace ℝ (E i)] (σ : ι → ℝ) (c : ℝ) (x : PiLp 2 E) :
    weightedNormSq σ (c • x) = c ^ 2 * weightedNormSq σ x := by
  simp only [weightedNormSq, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Block-weighted norm $\|x\|_{\sigma} = \sqrt{\sum_i \sigma_i \|x_i\|^2}$ on `PiLp 2 E`. -/
noncomputable def weightedNorm (σ : ι → ℝ) (x : PiLp 2 E) : ℝ :=
  Real.sqrt (weightedNormSq σ x)

/-- Definitional equality for `weightedNorm`. -/
theorem weightedNorm_def (σ : ι → ℝ) (x : PiLp 2 E) :
    weightedNorm σ x = Real.sqrt (weightedNormSq σ x) :=
  by rfl

/-- Squaring `weightedNorm σ x` recovers `weightedNormSq σ x` whenever all block weights are
nonnegative. -/
@[simp, grind =]
theorem weightedNorm_sq_eq {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i) (x : PiLp 2 E) :
    weightedNorm σ x ^ 2 = weightedNormSq σ x :=
  Real.sq_sqrt (weightedNormSq_nonneg hσ x)

end WeightedNorm

/-! ### Operator Assumptions -/

section BlockLipschitz

variable {ι : Type*} {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]

/-- An operator $G : \Pi_2 E \to \Pi_2 E$ is block-coordinate-wise $L$-Lipschitz continuous if
$\|[Gx]_i - [Gy]_i\| \le L_i \|x_i - y_i\|$ for all $x, y$ and all blocks $i$. -/
@[expose] def IsBlockLipschitz (G : PiLp 2 E → PiLp 2 E) (L : ι → ℝ) : Prop :=
  ∀ x y i, ‖G x i - G y i‖ ≤ L i * ‖x i - y i‖

/-- Definitional equality for `IsBlockLipschitz`. -/
theorem isBlockLipschitz_def (G : PiLp 2 E → PiLp 2 E) (L : ι → ℝ) :
    IsBlockLipschitz G L = (∀ x y i, ‖G x i - G y i‖ ≤ L i * ‖x i - y i‖) :=
  by rfl

/-- Characterization of `IsBlockLipschitz`. -/
@[grind =]
theorem isBlockLipschitz_iff {G : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} :
    IsBlockLipschitz G L ↔ ∀ x y i, ‖G x i - G y i‖ ≤ L i * ‖x i - y i‖ :=
  Iff.rfl

/-- A block-coordinate-wise $L$-Lipschitz operator with $L_i \ge 0$ is globally Lipschitz with
constant $\max_i L_i$. -/
theorem IsBlockLipschitz.norm_sub_le_max [Fintype ι] [Nonempty ι]
    {G : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hG : IsBlockLipschitz G L) (hL : ∀ i, 0 ≤ L i) (x y : PiLp 2 E) :
    ‖G x - G y‖ ≤ (Finset.univ.sup' Finset.univ_nonempty L) * ‖x - y‖ := by
  set Lmax := Finset.univ.sup' Finset.univ_nonempty L
  have hLmax : 0 ≤ Lmax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hL i₀).trans (Finset.le_sup' L (Finset.mem_univ i₀))
  have hsq : ‖G x - G y‖ ^ 2 ≤ (Lmax * ‖x - y‖) ^ 2 := by
    calc ‖G x - G y‖ ^ 2
        = ∑ i, ‖G x i - G y i‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            simp only [PiLp.sub_apply]
      _ ≤ ∑ i, (L i * ‖x i - y i‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hG x y i) 2
      _ = ∑ i, L i ^ 2 * ‖x i - y i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ mul_pow _ _ 2
      _ ≤ ∑ i, Lmax ^ 2 * ‖x i - y i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hL i) (Finset.le_sup' L (Finset.mem_univ i)) 2) (sq_nonneg _)
      _ = Lmax ^ 2 * ∑ i, ‖x i - y i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (Lmax * ‖x - y‖) ^ 2 := by
            rw [mul_pow, PiLp.norm_sq_eq_of_L2]
            simp only [PiLp.sub_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hLmax (norm_nonneg _))).mp hsq

end BlockLipschitz

section BlockCocoercive

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- An operator $G : \Pi_2 E \to \Pi_2 E$ is block-coordinate-wise $\bar{\beta}$-cocoercive if
$\bar{\beta}_i \|[Gx]_i - [Gy]_i\|^2 \le \langle [Gx]_i - [Gy]_i, x_i - y_i \rangle$ for all
$x, y$ and all blocks $i$. -/
def IsBlockCocoercive (G : PiLp 2 E → PiLp 2 E) (βBar : ι → ℝ) : Prop :=
  ∀ x y i, βBar i * ‖G x i - G y i‖ ^ 2 ≤ ⟪G x i - G y i, x i - y i⟫_ℝ

/-- Definitional equality for `IsBlockCocoercive`. -/
theorem isBlockCocoercive_def (G : PiLp 2 E → PiLp 2 E) (βBar : ι → ℝ) :
    IsBlockCocoercive G βBar =
      (∀ x y i, βBar i * ‖G x i - G y i‖ ^ 2 ≤ ⟪G x i - G y i, x i - y i⟫_ℝ) :=
  by rfl

/-- Characterization of `IsBlockCocoercive`. -/
@[grind =]
theorem isBlockCocoercive_iff {G : PiLp 2 E → PiLp 2 E} {βBar : ι → ℝ} :
    IsBlockCocoercive G βBar ↔
      ∀ x y i, βBar i * ‖G x i - G y i‖ ^ 2 ≤ ⟪G x i - G y i, x i - y i⟫_ℝ :=
  Iff.rfl

end BlockCocoercive

section InnerProductAssumptions

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- An operator $G : \Pi_2 E \to \Pi_2 E$ satisfies the $\rho$-weak Minty solution condition at
$x^\star$ if $\langle Gx, x - x^\star \rangle \ge -\rho \|Gx\|^2$ for all $x$. -/
@[expose] def IsWeakMinty (G : PiLp 2 E → PiLp 2 E) (xStar : PiLp 2 E) (ρ : ℝ) : Prop :=
  ∀ x, -ρ * ‖G x‖ ^ 2 ≤ ⟪G x, x - xStar⟫_ℝ

/-- Definitional equality for `IsWeakMinty`. -/
theorem isWeakMinty_def (G : PiLp 2 E → PiLp 2 E) (xStar : PiLp 2 E) (ρ : ℝ) :
    IsWeakMinty G xStar ρ = (∀ x, -ρ * ‖G x‖ ^ 2 ≤ ⟪G x, x - xStar⟫_ℝ) :=
  by rfl

/-- Characterization of `IsWeakMinty`. -/
@[grind =]
theorem isWeakMinty_iff {G : PiLp 2 E → PiLp 2 E} {xStar : PiLp 2 E} {ρ : ℝ} :
    IsWeakMinty G xStar ρ ↔ ∀ x, -ρ * ‖G x‖ ^ 2 ≤ ⟪G x, x - xStar⟫_ℝ :=
  Iff.rfl

/-- An operator $G : \Pi_2 E \to \Pi_2 E$ satisfies the block-weighted $\rho$-weak Minty solution
condition at $x^\star$ if
$\langle Gx, x - x^\star \rangle \ge -\sum_i \rho_i \|[Gx]_i\|^2$ for all $x$. -/
def IsWeightedWeakMinty (G : PiLp 2 E → PiLp 2 E) (xStar : PiLp 2 E) (ρ : ι → ℝ) : Prop :=
  ∀ x, -(∑ i, ρ i * ‖G x i‖ ^ 2) ≤ ⟪G x, x - xStar⟫_ℝ

/-- Characterization of `IsWeightedWeakMinty`. -/
theorem isWeightedWeakMinty_iff {G : PiLp 2 E → PiLp 2 E} {xStar : PiLp 2 E} {ρ : ι → ℝ} :
    IsWeightedWeakMinty G xStar ρ ↔ ∀ x, -(∑ i, ρ i * ‖G x i‖ ^ 2) ≤ ⟪G x, x - xStar⟫_ℝ :=
  Iff.rfl

/-- Constant-weight `IsWeightedWeakMinty` coincides with scalar `IsWeakMinty`. -/
theorem isWeightedWeakMinty_const_iff_isWeakMinty {G : PiLp 2 E → PiLp 2 E} {xStar : PiLp 2 E}
    {ρ : ℝ} :
    IsWeightedWeakMinty G xStar (fun _ ↦ ρ) ↔ IsWeakMinty G xStar ρ := by
  simp only [isWeightedWeakMinty_iff, isWeakMinty_iff, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2,
    neg_mul]

/-- Under block-coordinate Lipschitz continuity (`IsBlockLipschitz`) with $G x^\star = 0$, the
summed block-weighted weak Minty inequality (`IsWeightedWeakMinty`) automatically holds
block-by-block: $\langle [Gx]_i, x_i - x^\star_i \rangle \ge -\rho_i \|[Gx]_i\|^2$ for every
$x$ and every block $i$. -/
theorem IsWeightedWeakMinty.blockwise_of_isBlockLipschitz {G : PiLp 2 E → PiLp 2 E}
    {xStar : PiLp 2 E} {L ρ : ι → ℝ}
    (hWM : IsWeightedWeakMinty G xStar ρ) (hLip : IsBlockLipschitz G L) (hxStar : G xStar = 0)
    (x : PiLp 2 E) (j : ι) :
    -ρ j * ‖G x j‖ ^ 2 ≤ ⟪G x j, x j - xStar j⟫_ℝ := by
  classical
  let y : PiLp 2 E := WithLp.toLp 2 (fun i ↦ if i = j then x i else xStar i)
  have hGyj : G y j = G x j := by
    have h0 := hLip y x j
    simp only [y, ↓reduceIte, sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hGyne : ∀ i, i ≠ j → G y i = 0 := fun i hi ↦ by
    have h0 := hLip y xStar i
    simp only [y, hi, ↓reduceIte, hxStar, PiLp.zero_apply, sub_zero, sub_self, norm_zero,
      mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  have hsumL : ∑ i, ρ i * ‖G y i‖ ^ 2 = ρ j * ‖G x j‖ ^ 2 := by
    rw [Finset.sum_eq_single j]
    · rw [hGyj]
    · intro i _ hi
      rw [hGyne i hi, norm_zero, zero_pow two_ne_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hsumR : ⟪G y, y - xStar⟫_ℝ = ⟪G x j, x j - xStar j⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp only [PiLp.sub_apply, hGyj, y, ↓reduceIte]
    · intro i _ hi
      simp only [PiLp.sub_apply, y, hi, ↓reduceIte, sub_self, inner_zero_right]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have h := hWM y
  rw [hsumL, hsumR, ← neg_mul] at h
  exact h

/-- An operator $G : \Pi_2 E \to \Pi_2 E$ is $\bar{\beta}$-weighted cocoercive if
$\sum_i \bar{\beta}_i \|[Gx]_i - [Gy]_i\|^2 \le \langle Gx - Gy, x - y \rangle$ for all $x, y$. -/
def IsWeightedCocoercive (G : PiLp 2 E → PiLp 2 E) (βBar : ι → ℝ) : Prop :=
  ∀ x y, ∑ i, βBar i * ‖G x i - G y i‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ

/-- Definitional equality for `IsWeightedCocoercive`. -/
theorem isWeightedCocoercive_def (G : PiLp 2 E → PiLp 2 E) (βBar : ι → ℝ) :
    IsWeightedCocoercive G βBar =
      (∀ x y, ∑ i, βBar i * ‖G x i - G y i‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ) :=
  by rfl

/-- Characterization of `IsWeightedCocoercive`. -/
@[grind =]
theorem isWeightedCocoercive_iff {G : PiLp 2 E → PiLp 2 E} {βBar : ι → ℝ} :
    IsWeightedCocoercive G βBar ↔
      ∀ x y, ∑ i, βBar i * ‖G x i - G y i‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ :=
  Iff.rfl

/-- Block-coordinate-wise cocoercivity implies summed weighted cocoercivity with the same
weights. -/
theorem IsBlockCocoercive.isWeightedCocoercive {G : PiLp 2 E → PiLp 2 E} {βBar : ι → ℝ}
    (hG : IsBlockCocoercive G βBar) :
    IsWeightedCocoercive G βBar := by
  intro x y
  rw [PiLp.inner_apply]
  exact Finset.sum_le_sum fun i _ ↦ hG x y i

/-- Summed weighted cocoercivity with constant weights $\beta$ is equivalent to standard
$\beta$-cocoercivity `IsCocoercive β G`. -/
theorem isWeightedCocoercive_const_iff_isCocoercive {G : PiLp 2 E → PiLp 2 E} {β : ℝ} :
    IsWeightedCocoercive G (fun _ ↦ β) ↔ IsCocoercive β G := by
  simp only [isWeightedCocoercive_iff, isCocoercive_iff, ← Finset.mul_sum,
    PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]

private lemma isCocoercive_inv_sup_of_isWeightedCocoercive [Nonempty ι]
    {G : PiLp 2 E → PiLp 2 E} {βBar : ι → ℝ}
    (hG : IsWeightedCocoercive G βBar) (hβ : ∀ i, 0 < βBar i) :
    IsCocoercive (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹))⁻¹ G := by
  set Λ₀ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹)
  intro x y
  calc Λ₀⁻¹ * ‖G x - G y‖ ^ 2
      = ∑ i, Λ₀⁻¹ * ‖G x i - G y i‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          simp only [PiLp.sub_apply]
    _ ≤ ∑ i, βBar i * ‖G x i - G y i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hle : (βBar i)⁻¹ ≤ Λ₀ :=
            Finset.le_sup' (fun j ↦ (βBar j)⁻¹) (Finset.mem_univ i)
          have hinv : Λ₀⁻¹ ≤ (βBar i)⁻¹⁻¹ := inv_anti₀ (inv_pos.mpr (hβ i)) hle
          rwa [inv_inv] at hinv
    _ ≤ ⟪G x - G y, x - y⟫_ℝ := hG x y

private lemma sup_inv_pos [Nonempty ι] {βBar : ι → ℝ} (hβ : ∀ i, 0 < βBar i) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (inv_pos.mpr (hβ i₀)).trans_le (Finset.le_sup' (fun j ↦ (βBar j)⁻¹) (Finset.mem_univ i₀))

/-- A $\bar{\beta}$-weighted cocoercive operator with positive weights is Lipschitz continuous with
constant $\Lambda_0 = \max_i \bar{\beta}_i^{-1}$. -/
theorem IsWeightedCocoercive.norm_sub_le [Nonempty ι]
    {G : PiLp 2 E → PiLp 2 E} {βBar : ι → ℝ}
    (hG : IsWeightedCocoercive G βBar) (hβ : ∀ i, 0 < βBar i) (x y : PiLp 2 E) :
    ‖G x - G y‖ ≤ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹)) * ‖x - y‖ := by
  have hc := isCocoercive_inv_sup_of_isWeightedCocoercive hG hβ
  have hpos := inv_pos.mpr (sup_inv_pos hβ)
  simpa only [inv_inv] using hc.norm_sub_le hpos x y

/-- Every $\bar{\beta}$-weighted cocoercive operator with positive weights is continuous. -/
theorem IsWeightedCocoercive.continuous [Nonempty ι]
    {G : PiLp 2 E → PiLp 2 E} {βBar : ι → ℝ}
    (hG : IsWeightedCocoercive G βBar) (hβ : ∀ i, 0 < βBar i) :
    Continuous G :=
  ((isCocoercive_inv_sup_of_isWeightedCocoercive hG hβ).lipschitzWith
    (inv_pos.mpr (sup_inv_pos hβ))).continuous

/-- Residual norm upper bound $\|Gx\| \le (\max_i \bar{\beta}_i^{-1}) \|x - x^\star\|$ at any
root $x^\star$ of a $\bar{\beta}$-weighted cocoercive operator with positive weights. -/
theorem IsWeightedCocoercive.norm_le_of_zero [Nonempty ι]
    {G : PiLp 2 E → PiLp 2 E} {βBar : ι → ℝ} {xStar : PiLp 2 E}
    (hG : IsWeightedCocoercive G βBar) (hβ : ∀ i, 0 < βBar i) (hxStar : G xStar = 0)
    (x : PiLp 2 E) :
    ‖G x‖ ≤ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹)) * ‖x - xStar‖ := by
  simpa only [hxStar, sub_zero] using hG.norm_sub_le hβ x xStar

/-- Inner-product upper bound $\langle Gx, x - x^\star \rangle \le (\max_i \bar{\beta}_i^{-1})
\|x - x^\star\|^2$ at any root $x^\star$ of a $\bar{\beta}$-weighted cocoercive operator with
positive weights. -/
theorem IsWeightedCocoercive.inner_le_of_zero [Nonempty ι]
    {G : PiLp 2 E → PiLp 2 E} {βBar : ι → ℝ} {xStar : PiLp 2 E}
    (hG : IsWeightedCocoercive G βBar) (hβ : ∀ i, 0 < βBar i) (hxStar : G xStar = 0)
    (x : PiLp 2 E) :
    ⟪G x, x - xStar⟫_ℝ ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹)) * ‖x - xStar‖ ^ 2 := by
  calc ⟪G x, x - xStar⟫_ℝ
      ≤ ‖G x‖ * ‖x - xStar‖ := real_inner_le_norm _ _
    _ ≤ ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹)) * ‖x - xStar‖) *
          ‖x - xStar‖ :=
        mul_le_mul_of_nonneg_right (hG.norm_le_of_zero hβ hxStar x) (norm_nonneg _)
    _ = (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹)) * ‖x - xStar‖ ^ 2 := by
        ring

end InnerProductAssumptions

/-! ### ARCOG, RCOG, and Practical Variant Recurrences -/

section Arcog

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  (G : PiLp 2 E → PiLp 2 E) (p : ι → ℝ) (ω : ℝ) (θ η γ : ℕ → ℝ) (x₀ : PiLp 2 E) (iSeq : ℕ → ι)

/-- Recursive pair $(x^k, x^{k-1})$ generated by the Accelerated Randomized Block-Coordinate
Optimistic Gradient (ARCOG) scheme, initialized at $(x_0, x_0)$. -/
@[expose] noncomputable def arcogPair : ℕ → PiLp 2 E × PiLp 2 E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let st := arcogPair k
    let i := iSeq k
    (st.1 + θ k • (st.1 - st.2) -
      (ω / p i) • (η k • blockProj i (G st.1) - γ k • blockProj i (G st.2)), st.1)

/-- Stepwise definitional equation for `arcogPair`. -/
theorem arcogPair_def :
    ∀ k : ℕ,
      arcogPair G p ω θ η γ x₀ iSeq k =
        match k with
        | 0 => (x₀, x₀)
        | m + 1 =>
          let st := arcogPair G p ω θ η γ x₀ iSeq m
          let i := iSeq m
          (st.1 + θ m • (st.1 - st.2) -
            (ω / p i) • (η m • blockProj i (G st.1) - γ m • blockProj i (G st.2)), st.1)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state of `arcogPair` at index `0`. -/
@[simp, grind =]
theorem arcogPair_zero : arcogPair G p ω θ η γ x₀ iSeq 0 = (x₀, x₀) :=
  by rfl

/-- One-step recurrence of `arcogPair` at index `k + 1`. -/
@[simp, grind =]
theorem arcogPair_succ (k : ℕ) :
    arcogPair G p ω θ η γ x₀ iSeq (k + 1) =
      let st := arcogPair G p ω θ η γ x₀ iSeq k
      let i := iSeq k
      (st.1 + θ k • (st.1 - st.2) -
        (ω / p i) • (η k • blockProj i (G st.1) - γ k • blockProj i (G st.2)), st.1) :=
  by rfl

/-- Current iterate $x^k$ of the ARCOG scheme. -/
@[expose] noncomputable def arcogSeq (k : ℕ) : PiLp 2 E :=
  (arcogPair G p ω θ η γ x₀ iSeq k).1

/-- Definitional equality for `arcogSeq`. -/
theorem arcogSeq_def (k : ℕ) :
    arcogSeq G p ω θ η γ x₀ iSeq k = (arcogPair G p ω θ η γ x₀ iSeq k).1 :=
  by rfl

/-- Previous iterate $x^{k-1}$ of the ARCOG scheme (with $x^{-1} = x_0$). -/
@[expose] noncomputable def arcogPrev (k : ℕ) : PiLp 2 E :=
  (arcogPair G p ω θ η γ x₀ iSeq k).2

/-- Definitional equality for `arcogPrev`. -/
theorem arcogPrev_def (k : ℕ) :
    arcogPrev G p ω θ η γ x₀ iSeq k = (arcogPair G p ω θ η γ x₀ iSeq k).2 :=
  by rfl

/-- Initial iterate of `arcogSeq` at index `0`. -/
@[simp, grind =]
theorem arcogSeq_zero : arcogSeq G p ω θ η γ x₀ iSeq 0 = x₀ :=
  by rfl

/-- Initial previous iterate of `arcogPrev` at index `0`. -/
@[simp, grind =]
theorem arcogPrev_zero : arcogPrev G p ω θ η γ x₀ iSeq 0 = x₀ :=
  by rfl

/-- At index `k + 1`, `arcogPrev` equals `arcogSeq` at index `k`. -/
@[simp, grind =]
theorem arcogPrev_succ (k : ℕ) :
    arcogPrev G p ω θ η γ x₀ iSeq (k + 1) = arcogSeq G p ω θ η γ x₀ iSeq k :=
  by rfl

/-- One-step ARCOG update equation for `arcogSeq` at index `k + 1`. -/
@[simp, grind =]
theorem arcogSeq_succ (k : ℕ) :
    arcogSeq G p ω θ η γ x₀ iSeq (k + 1) =
      arcogSeq G p ω θ η γ x₀ iSeq k +
        θ k • (arcogSeq G p ω θ η γ x₀ iSeq k - arcogPrev G p ω θ η γ x₀ iSeq k) -
        (ω / p (iSeq k)) •
          (η k • blockProj (iSeq k) (G (arcogSeq G p ω θ η γ x₀ iSeq k)) -
            γ k • blockProj (iSeq k) (G (arcogPrev G p ω θ η γ x₀ iSeq k))) :=
  by rfl

end Arcog

section ArcogHistory

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- The ARCOG state at iteration `k` depends only on the block indices `iSeq j` for `j < k`. -/
theorem arcogPair_eq_of_eq_lt (G : PiLp 2 E → PiLp 2 E) (p : ι → ℝ) (ω : ℝ) (θ η γ : ℕ → ℝ)
    (x₀ : PiLp 2 E) {iSeq₁ iSeq₂ : ℕ → ι} {k : ℕ} (h : ∀ j < k, iSeq₁ j = iSeq₂ j) :
    arcogPair G p ω θ η γ x₀ iSeq₁ k = arcogPair G p ω θ η γ x₀ iSeq₂ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hm : arcogPair G p ω θ η γ x₀ iSeq₁ m = arcogPair G p ω θ η γ x₀ iSeq₂ m :=
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hidx : iSeq₁ m = iSeq₂ m := h m (Nat.lt_succ_self m)
    simp only [arcogPair_succ, hm, hidx]

end ArcogHistory

section Rcog

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  (G : PiLp 2 E → PiLp 2 E) (p : ι → ℝ) (ω η γ : ℝ) (x₀ : PiLp 2 E) (iSeq : ℕ → ι)

/-- Current iterate $x^k$ of the non-accelerated Randomized Block-Coordinate Optimistic Gradient
(RCOG) scheme, obtained from ARCOG with $\theta_k = 0$ and constant stepsizes $\eta, \gamma$. -/
@[expose] noncomputable def rcogSeq : ℕ → PiLp 2 E :=
  arcogSeq G p ω (fun _ ↦ 0) (fun _ ↦ η) (fun _ ↦ γ) x₀ iSeq

/-- Definitional equality for `rcogSeq`. -/
theorem rcogSeq_def :
    rcogSeq G p ω η γ x₀ iSeq =
      arcogSeq G p ω (fun _ ↦ 0) (fun _ ↦ η) (fun _ ↦ γ) x₀ iSeq :=
  by rfl

/-- Previous iterate $x^{k-1}$ of the non-accelerated RCOG scheme. -/
@[expose] noncomputable def rcogPrev : ℕ → PiLp 2 E :=
  arcogPrev G p ω (fun _ ↦ 0) (fun _ ↦ η) (fun _ ↦ γ) x₀ iSeq

/-- Definitional equality for `rcogPrev`. -/
theorem rcogPrev_def :
    rcogPrev G p ω η γ x₀ iSeq =
      arcogPrev G p ω (fun _ ↦ 0) (fun _ ↦ η) (fun _ ↦ γ) x₀ iSeq :=
  by rfl

/-- Initial iterate of `rcogSeq` at index `0`. -/
@[simp, grind =]
theorem rcogSeq_zero : rcogSeq G p ω η γ x₀ iSeq 0 = x₀ :=
  by rfl

/-- Initial previous iterate of `rcogPrev` at index `0`. -/
@[simp, grind =]
theorem rcogPrev_zero : rcogPrev G p ω η γ x₀ iSeq 0 = x₀ :=
  by rfl

/-- At index `k + 1`, `rcogPrev` equals `rcogSeq` at index `k`. -/
@[simp, grind =]
theorem rcogPrev_succ (k : ℕ) :
    rcogPrev G p ω η γ x₀ iSeq (k + 1) = rcogSeq G p ω η γ x₀ iSeq k :=
  by rfl

/-- One-step non-accelerated RCOG update equation for `rcogSeq` at index `k + 1`. -/
@[simp, grind =]
theorem rcogSeq_succ (k : ℕ) :
    rcogSeq G p ω η γ x₀ iSeq (k + 1) =
      rcogSeq G p ω η γ x₀ iSeq k -
        (ω / p (iSeq k)) •
          (η • blockProj (iSeq k) (G (rcogSeq G p ω η γ x₀ iSeq k)) -
            γ • blockProj (iSeq k) (G (rcogPrev G p ω η γ x₀ iSeq k))) := by
  simp [rcogSeq, rcogPrev, arcogSeq_succ]

end Rcog

section PracticalParams

/-- Auxiliary multiplicative parameter sequence $\tau_0 = 1$, $\tau_{k+1} = \tau_k \theta_k$
for the practical block-update variant of ARCOG. -/
def tauSeq (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => tauSeq θ k * θ k

/-- Stepwise definitional equation for `tauSeq`. -/
theorem tauSeq_def (θ : ℕ → ℝ) :
    ∀ k : ℕ, tauSeq θ k = match k with | 0 => 1 | m + 1 => tauSeq θ m * θ m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `tauSeq θ 0 = 1`. -/
@[simp, grind =]
theorem tauSeq_zero (θ : ℕ → ℝ) : tauSeq θ 0 = 1 :=
  by rfl

/-- Recursive step `tauSeq θ (k + 1) = tauSeq θ k * θ k`. -/
@[simp, grind =]
theorem tauSeq_succ (θ : ℕ → ℝ) (k : ℕ) : tauSeq θ (k + 1) = tauSeq θ k * θ k :=
  by rfl

/-- If $\theta_k \ne 0$ for all $k$, then $\tau_k \ne 0$ for all $k$. -/
theorem tauSeq_ne_zero {θ : ℕ → ℝ} (hθ : ∀ k, θ k ≠ 0) (k : ℕ) : tauSeq θ k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ m ih => exact mul_ne_zero ih (hθ m)

/-- Cumulative sum sequence $c_0 = 0$, $c_{k+1} = c_k + \tau_{k+1}$ for the practical ARCOG
variant. -/
def cSeq (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => cSeq θ k + tauSeq θ (k + 1)

/-- Stepwise definitional equation for `cSeq`. -/
theorem cSeq_def (θ : ℕ → ℝ) :
    ∀ k : ℕ, cSeq θ k = match k with | 0 => 0 | m + 1 => cSeq θ m + tauSeq θ (m + 1)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `cSeq θ 0 = 0`. -/
@[simp, grind =]
theorem cSeq_zero (θ : ℕ → ℝ) : cSeq θ 0 = 0 :=
  by rfl

/-- Recursive step `cSeq θ (k + 1) = cSeq θ k + tauSeq θ (k + 1)`. -/
@[simp, grind =]
theorem cSeq_succ (θ : ℕ → ℝ) (k : ℕ) : cSeq θ (k + 1) = cSeq θ k + tauSeq θ (k + 1) :=
  by rfl

/-- Shifted cumulative sum sequence $c_{-1} = 0$, $c_{(k+1)-1} = c_k$ for the practical ARCOG
variant. -/
def cPrev (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => cSeq θ k

/-- Stepwise definitional equation for `cPrev`. -/
theorem cPrev_def (θ : ℕ → ℝ) :
    ∀ k : ℕ, cPrev θ k = match k with | 0 => 0 | m + 1 => cSeq θ m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `cPrev θ 0 = 0`. -/
@[simp, grind =]
theorem cPrev_zero (θ : ℕ → ℝ) : cPrev θ 0 = 0 :=
  by rfl

/-- Shifted step `cPrev θ (k + 1) = cSeq θ k`. -/
@[simp, grind =]
theorem cPrev_succ (θ : ℕ → ℝ) (k : ℕ) : cPrev θ (k + 1) = cSeq θ k :=
  by rfl

end PracticalParams

section PracticalRec

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  (G : PiLp 2 E → PiLp 2 E) (p : ι → ℝ) (ω : ℝ) (θ η γ : ℕ → ℝ) (x₀ : PiLp 2 E) (iSeq : ℕ → ι)

/-- Recursive state $((w^k, z^k), (w^{k-1}, z^{k-1}))$ for the practical single-block-update
variant of ARCOG, initialized at $((0, x_0), (0, x_0))$. -/
@[expose] noncomputable def arcogPracticalRec :
    ℕ → (PiLp 2 E × PiLp 2 E) × (PiLp 2 E × PiLp 2 E)
  | 0 => ((0, x₀), (0, x₀))
  | k + 1 =>
    let st := arcogPracticalRec k
    let wk := st.1.1
    let zk := st.1.2
    let wPrev := st.2.1
    let zPrev := st.2.2
    let i := iSeq k
    let d := η k • G (zk + cSeq θ k • wk) - γ k • G (zPrev + cPrev θ k • wPrev)
    let wk1 := wk - (ω / (p i * tauSeq θ (k + 1))) • blockProj i d
    let zk1 := zk + (ω * cSeq θ k / (p i * tauSeq θ (k + 1))) • blockProj i d
    ((wk1, zk1), (wk, zk))

/-- Stepwise definitional equation for `arcogPracticalRec`. -/
theorem arcogPracticalRec_def :
    ∀ k : ℕ,
      arcogPracticalRec G p ω θ η γ x₀ iSeq k =
        match k with
        | 0 => ((0, x₀), (0, x₀))
        | m + 1 =>
          let st := arcogPracticalRec G p ω θ η γ x₀ iSeq m
          let wk := st.1.1
          let zk := st.1.2
          let wPrev := st.2.1
          let zPrev := st.2.2
          let i := iSeq m
          let d := η m • G (zk + cSeq θ m • wk) - γ m • G (zPrev + cPrev θ m • wPrev)
          let wk1 := wk - (ω / (p i * tauSeq θ (m + 1))) • blockProj i d
          let zk1 := zk + (ω * cSeq θ m / (p i * tauSeq θ (m + 1))) • blockProj i d
          ((wk1, zk1), (wk, zk))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state of `arcogPracticalRec` at index `0`. -/
@[simp, grind =]
theorem arcogPracticalRec_zero :
    arcogPracticalRec G p ω θ η γ x₀ iSeq 0 = ((0, x₀), (0, x₀)) :=
  by rfl

/-- One-step recurrence of `arcogPracticalRec` at index `k + 1`. -/
@[simp, grind =]
theorem arcogPracticalRec_succ (k : ℕ) :
    arcogPracticalRec G p ω θ η γ x₀ iSeq (k + 1) =
      let st := arcogPracticalRec G p ω θ η γ x₀ iSeq k
      let wk := st.1.1
      let zk := st.1.2
      let wPrev := st.2.1
      let zPrev := st.2.2
      let i := iSeq k
      let d := η k • G (zk + cSeq θ k • wk) - γ k • G (zPrev + cPrev θ k • wPrev)
      let wk1 := wk - (ω / (p i * tauSeq θ (k + 1))) • blockProj i d
      let zk1 := zk + (ω * cSeq θ k / (p i * tauSeq θ (k + 1))) • blockProj i d
      ((wk1, zk1), (wk, zk)) :=
  by rfl

/-- Auxiliary momentum variable $w^k$ of the practical ARCOG variant. -/
noncomputable def arcogPracticalW (k : ℕ) : PiLp 2 E :=
  (arcogPracticalRec G p ω θ η γ x₀ iSeq k).1.1

/-- Definitional equality for `arcogPracticalW`. -/
theorem arcogPracticalW_def (k : ℕ) :
    arcogPracticalW G p ω θ η γ x₀ iSeq k = (arcogPracticalRec G p ω θ η γ x₀ iSeq k).1.1 :=
  by rfl

/-- Initial value `arcogPracticalW ... 0 = 0`. -/
@[simp, grind =]
theorem arcogPracticalW_zero : arcogPracticalW G p ω θ η γ x₀ iSeq 0 = 0 :=
  by rfl

/-- Auxiliary base variable $z^k$ of the practical ARCOG variant. -/
noncomputable def arcogPracticalZ (k : ℕ) : PiLp 2 E :=
  (arcogPracticalRec G p ω θ η γ x₀ iSeq k).1.2

/-- Definitional equality for `arcogPracticalZ`. -/
theorem arcogPracticalZ_def (k : ℕ) :
    arcogPracticalZ G p ω θ η γ x₀ iSeq k = (arcogPracticalRec G p ω θ η γ x₀ iSeq k).1.2 :=
  by rfl

/-- Initial value `arcogPracticalZ ... 0 = x₀`. -/
@[simp, grind =]
theorem arcogPracticalZ_zero : arcogPracticalZ G p ω θ η γ x₀ iSeq 0 = x₀ :=
  by rfl

/-- Reconstructed iterate $x^k = z^k + c_k w^k$ of the practical ARCOG variant. -/
noncomputable def arcogPracticalX (k : ℕ) : PiLp 2 E :=
  arcogPracticalZ G p ω θ η γ x₀ iSeq k +
    cSeq θ k • arcogPracticalW G p ω θ η γ x₀ iSeq k

/-- Definitional equality for `arcogPracticalX`. -/
theorem arcogPracticalX_def (k : ℕ) :
    arcogPracticalX G p ω θ η γ x₀ iSeq k =
      arcogPracticalZ G p ω θ η γ x₀ iSeq k +
        cSeq θ k • arcogPracticalW G p ω θ η γ x₀ iSeq k :=
  by rfl

/-- Initial value `arcogPracticalX ... 0 = x₀`. -/
@[simp, grind =]
theorem arcogPracticalX_zero : arcogPracticalX G p ω θ η γ x₀ iSeq 0 = x₀ := by
  simp [arcogPracticalX]

private lemma arcogPractical_invariant (hθ : ∀ k, θ k ≠ 0) (k : ℕ) :
    let st := arcogPracticalRec G p ω θ η γ x₀ iSeq k
    st.1.2 + cSeq θ k • st.1.1 = arcogSeq G p ω θ η γ x₀ iSeq k ∧
      st.2.2 + cPrev θ k • st.2.1 = arcogPrev G p ω θ η γ x₀ iSeq k ∧
      tauSeq θ k • st.1.1 =
        arcogSeq G p ω θ η γ x₀ iSeq k - arcogPrev G p ω θ η γ x₀ iSeq k := by
  induction k with
  | zero =>
    simp [arcogPracticalRec_zero, arcogSeq_zero, arcogPrev_zero]
  | succ m ih =>
    obtain ⟨ihX, ihPrev, ihW⟩ := ih
    set st := arcogPracticalRec G p ω θ η γ x₀ iSeq m
    set wk := st.1.1
    set zk := st.1.2
    set wPrev := st.2.1
    set zPrev := st.2.2
    set i := iSeq m
    set d := η m • G (zk + cSeq θ m • wk) - γ m • G (zPrev + cPrev θ m • wPrev)
    set t1 := tauSeq θ (m + 1)
    have ht1 : t1 ≠ 0 := tauSeq_ne_zero hθ (m + 1)
    have hdProj :
        blockProj i d =
          η m • blockProj i (G (arcogSeq G p ω θ η γ x₀ iSeq m)) -
            γ m • blockProj i (G (arcogPrev G p ω θ η γ x₀ iSeq m)) := by
      simp only [d, ihX, ihPrev, blockProj_sub, blockProj_smul]
    have hcoeff : t1 * (ω / (p i * t1)) = ω / p i := by
      rw [div_mul_eq_div_div, mul_div_cancel₀ _ ht1]
    have hstepW :
        t1 • (wk - (ω / (p i * t1)) • blockProj i d) =
          arcogSeq G p ω θ η γ x₀ iSeq (m + 1) - arcogSeq G p ω θ η γ x₀ iSeq m := by
      have htau : t1 • wk = θ m • (tauSeq θ m • wk) := by
        rw [smul_smul, mul_comm, ← tauSeq_succ]
      rw [smul_sub, htau, ihW, smul_smul, hcoeff, hdProj, arcogSeq_succ]
      abel
    have hstepX :
        (zk + (ω * cSeq θ m / (p i * t1)) • blockProj i d) +
            cSeq θ (m + 1) • (wk - (ω / (p i * t1)) • blockProj i d) =
          arcogSeq G p ω θ η γ x₀ iSeq (m + 1) := by
      have hcancel :
          (ω * cSeq θ m / (p i * t1)) • blockProj i d -
              (cSeq θ m * (ω / (p i * t1))) • blockProj i d = 0 := by
        rw [← sub_smul]
        have hzero : ω * cSeq θ m / (p i * t1) - cSeq θ m * (ω / (p i * t1)) = 0 := by ring
        rw [hzero, zero_smul]
      rw [cSeq_succ, add_smul, hstepW, smul_sub, smul_smul]
      calc (zk + (ω * cSeq θ m / (p i * t1)) • blockProj i d) +
              (cSeq θ m • wk - (cSeq θ m * (ω / (p i * t1))) • blockProj i d +
                (arcogSeq G p ω θ η γ x₀ iSeq (m + 1) - arcogSeq G p ω θ η γ x₀ iSeq m))
          = (zk + cSeq θ m • wk) +
              ((ω * cSeq θ m / (p i * t1)) • blockProj i d -
                (cSeq θ m * (ω / (p i * t1))) • blockProj i d) +
              (arcogSeq G p ω θ η γ x₀ iSeq (m + 1) - arcogSeq G p ω θ η γ x₀ iSeq m) := by abel
        _ = arcogSeq G p ω θ η γ x₀ iSeq m + 0 +
              (arcogSeq G p ω θ η γ x₀ iSeq (m + 1) - arcogSeq G p ω θ η γ x₀ iSeq m) := by
            rw [ihX, hcancel]
        _ = arcogSeq G p ω θ η γ x₀ iSeq (m + 1) := by abel
    refine ⟨?_, ?_, ?_⟩
    · simpa only [arcogPracticalRec_succ] using hstepX
    · simpa only [arcogPracticalRec_succ, cPrev_succ, arcogPrev_succ] using ihX
    · simpa only [arcogPracticalRec_succ, arcogPrev_succ] using hstepW

/-- Scaling invariant of the practical ARCOG momentum variable: whenever $\theta_k \ne 0$ for all
$k$, $\tau_k w^k = x^k - x^{k-1}$. -/
theorem tauSeq_smul_arcogPracticalW (hθ : ∀ k, θ k ≠ 0) (k : ℕ) :
    tauSeq θ k • arcogPracticalW G p ω θ η γ x₀ iSeq k =
      arcogSeq G p ω θ η γ x₀ iSeq k - arcogPrev G p ω θ η γ x₀ iSeq k :=
  (arcogPractical_invariant G p ω θ η γ x₀ iSeq hθ k).2.2

/-- Exact equivalence of the practical single-block-update variant and ARCOG: whenever
$\theta_k \ne 0$ for all $k$, the reconstructed iterate $z^k + c_k w^k$ coincides with the
ARCOG iterate $x^k$ for every $k \in \mathbb{N}$. -/
theorem arcogPractical_eq_arcogSeq (hθ : ∀ k, θ k ≠ 0) (k : ℕ) :
    arcogPracticalX G p ω θ η γ x₀ iSeq k = arcogSeq G p ω θ η γ x₀ iSeq k :=
  (arcogPractical_invariant G p ω θ η γ x₀ iSeq hθ k).1

end PracticalRec

/-! ### Filtered Block Sampling, Conditional Expectation, and Canonical Product Space -/

section HistMap

/-- Finite-history projection collecting the first $k$ sampled block indices
$\omega \mapsto (i_0(\omega), \dots, i_{k-1}(\omega))$. -/
def histMap {Ω ι : Type*} (iSeq : ℕ → Ω → ι) (k : ℕ) (ω : Ω) : Fin k → ι :=
  fun j ↦ iSeq j.1 ω

/-- Definitional equality for `histMap`. -/
theorem histMap_def {Ω ι : Type*} (iSeq : ℕ → Ω → ι) (k : ℕ) (ω : Ω) :
    histMap iSeq k ω = fun j ↦ iSeq j.1 ω :=
  by rfl

/-- Coordinate evaluation of `histMap`. -/
@[simp, grind =]
theorem histMap_apply {Ω ι : Type*} (iSeq : ℕ → Ω → ι) (k : ℕ) (ω : Ω) (j : Fin k) :
    histMap iSeq k ω j = iSeq j.1 ω :=
  by rfl

/-- The $k$-th ARCOG state pair $(x^k(\omega), x^{k-1}(\omega))$ factors deterministically
through the finite history `histMap iSeq k ω`. -/
theorem exists_hist_arcogPair {Ω ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (G : PiLp 2 E → PiLp 2 E) (p : ι → ℝ) (ωVal : ℝ) (θ η γ : ℕ → ℝ)
    (x₀ : PiLp 2 E) (iSeq : ℕ → Ω → ι) (k : ℕ) :
    ∃ f : (Fin k → ι) → PiLp 2 E × PiLp 2 E,
      ∀ ω : Ω, arcogPair G p ωVal θ η γ x₀ (fun j ↦ iSeq j ω) k = f (histMap iSeq k ω) := by
  cases k with
  | zero =>
    exact ⟨fun _ ↦ (x₀, x₀), fun _ ↦ rfl⟩
  | succ m =>
    refine ⟨fun v ↦ arcogPair G p ωVal θ η γ x₀
      (fun j ↦ if hj : j < m + 1 then v ⟨j, hj⟩ else v ⟨0, Nat.zero_lt_succ m⟩) (m + 1), ?_⟩
    intro ω
    refine arcogPair_eq_of_eq_lt G p ωVal θ η γ x₀ fun j hj ↦ ?_
    simp [hj, histMap]

end HistMap

section BlockSamplingBasic

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [MeasurableSpace ι]

/-- Predicate expressing that `iSeq` is an i.i.d. sequence of block indices distributed according
to positive probabilities `p` with $\sum_i p_i = 1$, adapted to the shifted filtration
$\mathcal{F}_{k+1}$ and independent of $\mathcal{F}_k$ under `μ`. -/
def IsBlockSampling (p : ι → ℝ) (iSeq : ℕ → Ω → ι) (ℱ : MeasureTheory.Filtration ℕ mΩ)
    (μ : MeasureTheory.Measure Ω) : Prop :=
  (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
    (∀ k, @Measurable Ω ι (ℱ (k + 1)) inferInstance (iSeq k)) ∧
    (∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (iSeq k) inferInstance) (ℱ k) μ) ∧
    (∀ k i, μ (iSeq k ⁻¹' {i}) = ENNReal.ofReal (p i))

/-- Definitional equality for `IsBlockSampling`. -/
theorem isBlockSampling_def (p : ι → ℝ) (iSeq : ℕ → Ω → ι) (ℱ : MeasureTheory.Filtration ℕ mΩ)
    (μ : MeasureTheory.Measure Ω) :
    IsBlockSampling p iSeq ℱ μ =
      ((∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
        (∀ k, @Measurable Ω ι (ℱ (k + 1)) inferInstance (iSeq k)) ∧
        (∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (iSeq k) inferInstance) (ℱ k) μ) ∧
        (∀ k i, μ (iSeq k ⁻¹' {i}) = ENNReal.ofReal (p i))) :=
  by rfl

/-- Characterization of `IsBlockSampling`. -/
@[grind =]
theorem isBlockSampling_iff {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {μ : MeasureTheory.Measure Ω} :
    IsBlockSampling p iSeq ℱ μ ↔
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
        (∀ k, @Measurable Ω ι (ℱ (k + 1)) inferInstance (iSeq k)) ∧
        (∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (iSeq k) inferInstance) (ℱ k) μ) ∧
        (∀ k i, μ (iSeq k ⁻¹' {i}) = ENNReal.ofReal (p i)) :=
  Iff.rfl

variable {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {ℱ : MeasureTheory.Filtration ℕ mΩ}
  {μ : MeasureTheory.Measure Ω}

/-- Positivity of block sampling probabilities. -/
theorem IsBlockSampling.pos (h : IsBlockSampling p iSeq ℱ μ) (i : ι) : 0 < p i :=
  h.1 i

/-- Block sampling probabilities sum to `1`. -/
theorem IsBlockSampling.sum_eq_one (h : IsBlockSampling p iSeq ℱ μ) : ∑ i, p i = 1 :=
  h.2.1

/-- Measurability of the $k$-th sampled block index with respect to $\mathcal{F}_{k+1}$. -/
theorem IsBlockSampling.measurable_iSeq (h : IsBlockSampling p iSeq ℱ μ) (k : ℕ) :
    @Measurable Ω ι (ℱ (k + 1)) inferInstance (iSeq k) :=
  h.2.2.1 k

/-- Independence of the $k$-th sampled block index from $\mathcal{F}_k$. -/
theorem IsBlockSampling.indep (h : IsBlockSampling p iSeq ℱ μ) (k : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (iSeq k) inferInstance) (ℱ k) μ :=
  h.2.2.2.1 k

/-- Marginal distribution of the $k$-th sampled block index on singletons. -/
theorem IsBlockSampling.measure_preimage_singleton (h : IsBlockSampling p iSeq ℱ μ)
    (k : ℕ) (i : ι) :
    μ (iSeq k ⁻¹' {i}) = ENNReal.ofReal (p i) :=
  h.2.2.2.2 k i

/-- The finite-history map `histMap iSeq k` is $\mathcal{F}_k$-measurable. -/
theorem IsBlockSampling.measurable_histMap (h : IsBlockSampling p iSeq ℱ μ) (k : ℕ) :
    @Measurable Ω (Fin k → ι) (ℱ k) inferInstance (histMap iSeq k) := by
  refine @Measurable.of_eval Ω (Fin k) (fun _ ↦ ι) (ℱ k) (fun _ ↦ inferInstance)
    (histMap iSeq k) fun j ↦ ?_
  exact (h.measurable_iSeq j.1).mono (ℱ.mono j.2) le_rfl

end BlockSamplingBasic

section BlockSamplingDiscrete

private lemma measurableSet_of_fin_fun {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {k : ℕ} (S : Set (Fin k → ι)) : MeasurableSet S := by
  have : MeasurableSingletonClass (Fin k → ι) := by
    constructor
    intro v
    have hv : ({v} : Set (Fin k → ι)) = Set.univ.pi fun j ↦ {v j} := by
      ext w
      simp [funext_iff]
    rw [hv]
    exact MeasurableSet.univ_pi fun j ↦ MeasurableSet.of_discrete
  exact (Set.toFinite S).measurableSet

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {ℱ : MeasureTheory.Filtration ℕ mΩ}
  {μ : MeasureTheory.Measure Ω}

/-- Any function of the first $k$ block indices is $\mathcal{F}_k$-strongly measurable. -/
theorem IsBlockSampling.stronglyMeasurable_of_hist (h : IsBlockSampling p iSeq ℱ μ)
    {α : Type*} [TopologicalSpace α] (k : ℕ) (f : (Fin k → ι) → α) :
    StronglyMeasurable[ℱ k] (fun ω ↦ f (histMap iSeq k ω)) := by
  let sf : @MeasureTheory.SimpleFunc Ω (ℱ k) α :=
    @MeasureTheory.SimpleFunc.mk Ω (ℱ k) α (fun ω ↦ f (histMap iSeq k ω))
      (fun a ↦ (h.measurable_histMap k) (measurableSet_of_fin_fun (f ⁻¹' {a})))
      ((Set.finite_range f).subset fun _ ⟨ω, hω⟩ ↦ ⟨histMap iSeq k ω, hω⟩)
  exact ⟨fun _ ↦ sf, fun _ ↦ tendsto_const_nhds⟩

/-- On a probability space, any normed-group-valued function of the first $k$ block indices is
integrable. -/
theorem IsBlockSampling.integrable_of_hist [MeasureTheory.IsProbabilityMeasure μ]
    {V : Type*} [NormedAddCommGroup V]
    (h : IsBlockSampling p iSeq ℱ μ) (k : ℕ) (f : (Fin k → ι) → V) :
    MeasureTheory.Integrable (fun ω ↦ f (histMap iSeq k ω)) μ := by
  have hsm : MeasureTheory.StronglyMeasurable (fun ω ↦ f (histMap iSeq k ω)) :=
    (h.stronglyMeasurable_of_hist k f).mono (ℱ.le k)
  refine MeasureTheory.Integrable.of_bound hsm.aestronglyMeasurable
    (∑ v : Fin k → ι, ‖f v‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact Finset.single_le_sum (fun v _ ↦ norm_nonneg (f v)) (Finset.mem_univ (histMap iSeq k ω))

/-- The $k$-th ARCOG iterate pair is $\mathcal{F}_k$-strongly measurable. -/
theorem IsBlockSampling.stronglyMeasurable_arcogPair
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (h : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (ωVal : ℝ) (θ η γ : ℕ → ℝ) (x₀ : PiLp 2 E) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ arcogPair G p ωVal θ η γ x₀ (fun j ↦ iSeq j ω) k) := by
  obtain ⟨f, hf⟩ := exists_hist_arcogPair G p ωVal θ η γ x₀ iSeq k
  simpa only [← hf] using h.stronglyMeasurable_of_hist k f

/-- The $k$-th ARCOG iterate $x^k$ is $\mathcal{F}_k$-strongly measurable. -/
theorem IsBlockSampling.stronglyMeasurable_arcogSeq
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (h : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (ωVal : ℝ) (θ η γ : ℕ → ℝ) (x₀ : PiLp 2 E) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ arcogSeq G p ωVal θ η γ x₀ (fun j ↦ iSeq j ω) k) := by
  obtain ⟨f, hf⟩ := exists_hist_arcogPair G p ωVal θ η γ x₀ iSeq k
  have hEq : (fun ω ↦ arcogSeq G p ωVal θ η γ x₀ (fun j ↦ iSeq j ω) k) =
      fun ω ↦ (f (histMap iSeq k ω)).1 := by
    ext ω
    simp only [arcogSeq_def, hf]
  rw [hEq]
  exact h.stronglyMeasurable_of_hist k (fun v ↦ (f v).1)

/-- The previous ARCOG iterate $x^{k-1}$ is $\mathcal{F}_k$-strongly measurable. -/
theorem IsBlockSampling.stronglyMeasurable_arcogPrev
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (h : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (ωVal : ℝ) (θ η γ : ℕ → ℝ) (x₀ : PiLp 2 E) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ arcogPrev G p ωVal θ η γ x₀ (fun j ↦ iSeq j ω) k) := by
  obtain ⟨f, hf⟩ := exists_hist_arcogPair G p ωVal θ η γ x₀ iSeq k
  have hEq : (fun ω ↦ arcogPrev G p ωVal θ η γ x₀ (fun j ↦ iSeq j ω) k) =
      fun ω ↦ (f (histMap iSeq k ω)).2 := by
    ext ω
    simp only [arcogPrev_def, hf]
  rw [hEq]
  exact h.stronglyMeasurable_of_hist k (fun v ↦ (f v).2)

/-- Any function $\varphi(x^k, x^{k-1})$ of the $k$-th ARCOG state pair is integrable under `μ`. -/
theorem IsBlockSampling.integrable_of_arcogPair
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [MeasureTheory.IsProbabilityMeasure μ] {V : Type*} [NormedAddCommGroup V]
    (h : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (ωVal : ℝ) (θ η γ : ℕ → ℝ) (x₀ : PiLp 2 E) (k : ℕ)
    (φ : PiLp 2 E × PiLp 2 E → V) :
    MeasureTheory.Integrable
      (fun ω ↦ φ (arcogPair G p ωVal θ η γ x₀ (fun j ↦ iSeq j ω) k)) μ := by
  obtain ⟨f, hf⟩ := exists_hist_arcogPair G p ωVal θ η γ x₀ iSeq k
  have hEq : (fun ω ↦ φ (arcogPair G p ωVal θ η γ x₀ (fun j ↦ iSeq j ω) k)) =
      fun ω ↦ φ (f (histMap iSeq k ω)) := by
    ext ω
    rw [hf]
  rw [hEq]
  exact h.integrable_of_hist k (fun v ↦ φ (f v))

/-- **One-step conditional expectation identity**: conditioned on $\mathcal{F}_k$, the expectation
of any real-valued function $f(\mathrm{hist}_k, i_k)$ averages over the newly sampled block
$i_k \sim p$. -/
theorem IsBlockSampling.condExp_step_eq_sum [MeasureTheory.IsProbabilityMeasure μ]
    (h : IsBlockSampling p iSeq ℱ μ) (k : ℕ) (f : (Fin k → ι) → ι → ℝ) :
    μ[fun ω ↦ f (histMap iSeq k ω) (iSeq k ω) | ℱ k] =ᵐ[μ]
      fun ω ↦ ∑ i : ι, p i * f (histMap iSeq k ω) i := by
  let F : Ω → ℝ := fun ω ↦ f (histMap iSeq k ω) (iSeq k ω)
  let g : Ω → ℝ := fun ω ↦ ∑ i : ι, p i * f (histMap iSeq k ω) i
  have hF_int : MeasureTheory.Integrable F μ := by
    let f' : (Fin (k + 1) → ι) → ℝ := fun v ↦ f (fun j : Fin k ↦ v j.castSucc) (v (Fin.last k))
    have hEq : F = fun ω ↦ f' (histMap iSeq (k + 1) ω) := by
      ext ω
      rfl
    rw [hEq]
    exact h.integrable_of_hist (k + 1) f'
  have hg_int : MeasureTheory.Integrable g μ :=
    h.integrable_of_hist k (fun v ↦ ∑ i : ι, p i * f v i)
  have hg_sm : AEStronglyMeasurable[ℱ k] g μ :=
    (h.stronglyMeasurable_of_hist k (fun v ↦ ∑ i : ι, p i * f v i)).aestronglyMeasurable
  symm
  refine MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hF_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm
  change ∫ ω in s, g ω ∂μ = ∫ ω in s, F ω ∂μ
  have h_hist_meas : ∀ v : Fin k → ι, MeasurableSet[ℱ k] (histMap iSeq k ⁻¹' {v}) := fun v ↦
    h.measurable_histMap k (measurableSet_of_fin_fun {v})
  have h_i_comap : ∀ i : ι,
      MeasurableSet[MeasurableSpace.comap (iSeq k) inferInstance] (iSeq k ⁻¹' {i}) := fun i ↦
    ⟨{i}, MeasurableSet.of_discrete, rfl⟩
  have h_i_meas : ∀ i : ι, MeasurableSet (iSeq k ⁻¹' {i}) := fun i ↦
    ℱ.le (k + 1) _ (h.measurable_iSeq k MeasurableSet.of_discrete)
  have hg_sum : g = fun ω ↦ ∑ v : Fin k → ι, ∑ i : ι,
      (histMap iSeq k ⁻¹' {v}).indicator (fun _ ↦ p i * f v i) ω := by
    ext ω
    rw [Finset.sum_eq_single (histMap iSeq k ω)]
    · simp [g]
    · intro v _ hv
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Set.indicator_of_notMem]
      simpa using hv.symm
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hF_sum : F = fun ω ↦ ∑ v : Fin k → ι, ∑ i : ι,
      (histMap iSeq k ⁻¹' {v} ∩ iSeq k ⁻¹' {i}).indicator (fun _ ↦ f v i) ω := by
    ext ω
    rw [Finset.sum_eq_single (histMap iSeq k ω)]
    · rw [Finset.sum_eq_single (iSeq k ω)]
      · simp [F]
      · intro i _ hi
        rw [Set.indicator_of_notMem]
        simp [hi.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro v _ hv
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Set.indicator_of_notMem]
      simp [hv.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hint_ind : ∀ (A : Set Ω) (c : ℝ), MeasurableSet A →
      MeasureTheory.Integrable (A.indicator (fun _ ↦ c)) (μ.restrict s) := fun A c hA ↦
    (MeasureTheory.integrable_const c).indicator hA
  rw [hg_sum, hF_sum]
  dsimp only
  rw [MeasureTheory.integral_finsetSum _ (fun v _ ↦
      MeasureTheory.integrable_finsetSum _ fun i _ ↦
        hint_ind _ _ (ℱ.le k _ (h_hist_meas v))),
    MeasureTheory.integral_finsetSum _ (fun v _ ↦
      MeasureTheory.integrable_finsetSum _ fun i _ ↦
        hint_ind _ _ ((ℱ.le k _ (h_hist_meas v)).inter (h_i_meas i)))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint_ind _ _ (ℱ.le k _ (h_hist_meas v))),
    MeasureTheory.integral_finsetSum _ (fun i _ ↦
      hint_ind _ _ ((ℱ.le k _ (h_hist_meas v)).inter (h_i_meas i)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hHv : MeasurableSet (histMap iSeq k ⁻¹' {v}) := ℱ.le k _ (h_hist_meas v)
  have hHi : MeasurableSet (histMap iSeq k ⁻¹' {v} ∩ iSeq k ⁻¹' {i}) := hHv.inter (h_i_meas i)
  rw [MeasureTheory.integral_indicator hHv, MeasureTheory.integral_indicator hHi,
    MeasureTheory.Measure.restrict_restrict hHv, MeasureTheory.Measure.restrict_restrict hHi,
    MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hset : (histMap iSeq k ⁻¹' {v} ∩ iSeq k ⁻¹' {i}) ∩ s =
      iSeq k ⁻¹' {i} ∩ (histMap iSeq k ⁻¹' {v} ∩ s) := by
    rw [Set.inter_assoc, Set.inter_left_comm]
  rw [hset]
  have hind : μ (iSeq k ⁻¹' {i} ∩ (histMap iSeq k ⁻¹' {v} ∩ s)) =
      μ (iSeq k ⁻¹' {i}) * μ (histMap iSeq k ⁻¹' {v} ∩ s) :=
    (ProbabilityTheory.Indep_iff _ _ μ).mp (h.indep k) _ _
      (h_i_comap i) ((h_hist_meas v).inter hs)
  simp only [MeasureTheory.measureReal_def, hind, h.measure_preimage_singleton k i,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (h.pos i).le]
  ring

/-- **One-step total expectation identity**: the expectation of any real-valued function
$f(\mathrm{hist}_k, i_k)$ equals the expectation of its conditional average
$\sum_i p_i f(\mathrm{hist}_k, i)$. -/
theorem IsBlockSampling.integral_step_eq_sum [MeasureTheory.IsProbabilityMeasure μ]
    (h : IsBlockSampling p iSeq ℱ μ) (k : ℕ) (f : (Fin k → ι) → ι → ℝ) :
    ∫ ω, f (histMap iSeq k ω) (iSeq k ω) ∂μ =
      ∫ ω, (∑ i : ι, p i * f (histMap iSeq k ω) i) ∂μ := by
  rw [← MeasureTheory.integral_condExp (ℱ.le k)]
  exact MeasureTheory.integral_congr_ae (h.condExp_step_eq_sum k f)

end BlockSamplingDiscrete

section CanonicalFiltration

/-- Canonical filtration on $\mathbb{N} \to \iota$ generated by the first $k$ coordinate
projections $\omega \mapsto \omega_j$ for $j < k$. -/
def blockSamplingFiltration (ι : Type*) [MeasurableSpace ι] :
    MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ι)) where
  seq k := ⨆ j : Fin k, MeasurableSpace.comap (fun ω : ℕ → ι ↦ ω j.1) inferInstance
  mono' _ _ hij := iSup_le fun l ↦ le_iSup_of_le ⟨l.1, lt_of_lt_of_le l.2 hij⟩ le_rfl
  le' _ := iSup_le fun j ↦ (measurable_pi_apply j.1).comap_le

/-- Definitional equality for the $k$-th $\sigma$-algebra of `blockSamplingFiltration`. -/
theorem blockSamplingFiltration_def (ι : Type*) [MeasurableSpace ι] (k : ℕ) :
    blockSamplingFiltration ι k =
      ⨆ j : Fin k, MeasurableSpace.comap (fun ω : ℕ → ι ↦ ω j.1) inferInstance :=
  by rfl

/-- Evaluation of `blockSamplingFiltration` at step `k`. -/
@[simp, grind =]
theorem blockSamplingFiltration_apply (ι : Type*) [MeasurableSpace ι] (k : ℕ) :
    blockSamplingFiltration ι k =
      ⨆ j : Fin k, MeasurableSpace.comap (fun ω : ℕ → ι ↦ ω j.1) inferInstance :=
  by rfl

end CanonicalFiltration

section CanonicalSpace

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]

/-- Finite categorical measure $\sum_i p_i \delta_i$ on a finite measurable index type `ι`. -/
noncomputable def categoricalMeasure (p : ι → ℝ) : MeasureTheory.Measure ι :=
  ∑ i : ι, ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac i

/-- Definitional equality for `categoricalMeasure`. -/
theorem categoricalMeasure_def (p : ι → ℝ) :
    categoricalMeasure p = ∑ i : ι, ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac i :=
  by rfl

/-- Mass assigned by `categoricalMeasure p` to a singleton `{i}`. -/
@[simp, grind =]
theorem categoricalMeasure_singleton [MeasurableSingletonClass ι] (p : ι → ℝ) (i : ι) :
    categoricalMeasure p {i} = ENNReal.ofReal (p i) := by
  classical
  rw [categoricalMeasure, ← MeasureTheory.Measure.sum_fintype,
    MeasureTheory.Measure.sum_apply _ (MeasurableSet.singleton i), tsum_fintype,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- When $p_i \ge 0$ and $\sum_i p_i = 1$, `categoricalMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_categoricalMeasure {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    MeasureTheory.IsProbabilityMeasure (categoricalMeasure p) := by
  refine ⟨?_⟩
  rw [categoricalMeasure, ← MeasureTheory.Measure.sum_fintype,
    MeasureTheory.Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]

/-- Canonical i.i.d. product measure on $\mathbb{N} \to \iota$ with marginal
`categoricalMeasure p`, constructed via `MeasureTheory.Measure.infinitePi`. -/
noncomputable def blockSamplingMeasure (p : ι → ℝ) : MeasureTheory.Measure (ℕ → ι) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ categoricalMeasure p)

/-- Definitional equality for `blockSamplingMeasure`. -/
theorem blockSamplingMeasure_def (p : ι → ℝ) :
    blockSamplingMeasure p =
      MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ categoricalMeasure p) :=
  by rfl

/-- When $p_i \ge 0$ and $\sum_i p_i = 1$, `blockSamplingMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_blockSamplingMeasure {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    MeasureTheory.IsProbabilityMeasure (blockSamplingMeasure p) := by
  have : MeasureTheory.IsProbabilityMeasure (categoricalMeasure p) :=
    isProbabilityMeasure_categoricalMeasure hp0 hp1
  rw [blockSamplingMeasure]
  infer_instance

/-- The coordinate process $(k, \omega) \mapsto \omega_k$ on the canonical infinite-product space
$(\mathbb{N} \to \iota, \text{blockSamplingFiltration}, \text{blockSamplingMeasure } p)$ satisfies
`IsBlockSampling` whenever $p_i > 0$ for all $i$ and $\sum_i p_i = 1$. -/
theorem isBlockSampling_canonical [DiscreteMeasurableSpace ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    IsBlockSampling p (fun k (ω : ℕ → ι) ↦ ω k) (blockSamplingFiltration ι)
      (blockSamplingMeasure p) := by
  have : MeasureTheory.IsProbabilityMeasure (categoricalMeasure p) :=
    isProbabilityMeasure_categoricalMeasure (fun i ↦ (hp0 i).le) hp1
  refine ⟨hp0, hp1, ?_, ?_, ?_⟩
  · intro k
    exact Measurable.of_comap_le (le_iSup_of_le ⟨k, Nat.lt_succ_self k⟩ le_rfl)
  · intro k
    have hind : ProbabilityTheory.iIndepFun (fun n (ω : ℕ → ι) ↦ ω n) (blockSamplingMeasure p) :=
      ProbabilityTheory.iIndepFun_infinitePi
        (P := fun _ : ℕ ↦ categoricalMeasure p) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hdisj : Disjoint ({k} : Set ℕ) (Set.Iio k) :=
      Set.disjoint_singleton_left.mpr (lt_irrefl k)
    have hsup := ProbabilityTheory.indep_iSup_of_disjoint
      (fun n ↦ (measurable_pi_apply n).comap_le) hind hdisj
    have hleft :
        (⨆ n ∈ ({k} : Set ℕ),
          MeasurableSpace.comap (fun ω : ℕ → ι ↦ ω n) inferInstance) =
        MeasurableSpace.comap (fun ω : ℕ → ι ↦ ω k) inferInstance := by
      simp
    have hright :
        (⨆ n ∈ Set.Iio k,
          MeasurableSpace.comap (fun ω : ℕ → ι ↦ ω n) inferInstance) =
        blockSamplingFiltration ι k := by
      refine le_antisymm ?_ ?_
      · exact iSup₂_le fun n hn ↦ le_iSup_of_le ⟨n, hn⟩ le_rfl
      · exact iSup_le fun j ↦ le_iSup₂_of_le j.1 j.2 le_rfl
    simpa only [hleft, hright] using hsup
  · intro k i
    have hmeas : MeasurableSet ({i} : Set ι) := MeasurableSet.of_discrete
    rw [← MeasureTheory.Measure.map_apply (measurable_pi_apply k) hmeas,
      blockSamplingMeasure, MeasureTheory.Measure.infinitePi_map_eval,
      categoricalMeasure_singleton]

end CanonicalSpace

end Papers.arxiv_2301_03113
