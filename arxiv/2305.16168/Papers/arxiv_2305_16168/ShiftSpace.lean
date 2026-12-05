module

/- Source paper attribution (adapted work):
   Adapted from: Cordell Hammon, Jonathan Meddaugh, Jasmin Mohn, and Brian E. Raines,
   "Specification and $\omega$-chaos in non-compact systems", arXiv:2305.16168 (v1),
   https://arxiv.org/abs/2305.16168v1. Copyright (c) 2023 Cordell Hammon, Jonathan Meddaugh,
   Jasmin Mohn, and Brian E. Raines; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_16168.Defs
public import PaperLib.Dynamics.Topological.OmegaChaos.SturmianFamily
public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Nat

/-!
# Shift Spaces, Infinite Specification, and Dense Omega-Chaos on Binary Shift Space

This module formalizes the symbolic shift space definitions, infinite specification property on
one-sided full shifts, topological properties of sequence spaces, and dense $\omega$-chaos on the
binary shift space $2^\omega$ from Section 2 of Cordell Hammon, Jonathan Meddaugh, Jasmin Mohn,
and Brian E. Raines, *Specification and $\omega$-chaos in non-compact systems*
(`arXiv:2305.16168v1`):

1. **Number-alphabet shift metric** (`Papers.arxiv_2305_16168.numberShiftDist`):
   $$d(x, y) = \sum_{i = 0}^{\infty} \frac{\min\{d(x_i, y_i), 1\}}{2^i}$$
   on $\mathbb{N} \to A$ for any pseudometric or metric alphabet $A$, together with summability,
   triangle inequality, geometric tail bounds, recursive shift identity
   $d(x, y) = \min\{d(x_0, y_0), 1\} + \frac{1}{2}\,d(\sigma(x), \sigma(y))$, product-topology
   compatibility (`Papers.arxiv_2305_16168.isOpen_pi_iff_numberShiftDist`), pseudometric and
   metric space
   constructors (`Papers.arxiv_2305_16168.numberShiftPseudoMetricSpace`,
   `Papers.arxiv_2305_16168.numberShiftMetricSpace`)
   inducing `Pi.topologicalSpace` definitionally, standing dynamical system realization
   (`Papers.arxiv_2305_16168.isSurjectiveDynamicalSystem_oneSidedShift_numberShift`), explicit
   specialization to number subsets $\Sigma \subseteq \mathbb{R}$
   (`Papers.arxiv_2305_16168.numberShiftDist_subtype_real_eq`,
   `Papers.arxiv_2305_16168.isSurjectiveDynamicalSystem_oneSidedShift_subtype_real`), and the
   Euclidean subset metric `Papers.arxiv_2305_16168.finTwoRealMetricSpace` on `Fin 2`.
2. **Local distance expansion and infinite specification on $\Sigma^\omega$**:
   local expansion `Dynamics.IsLocallyExpandingWith (Dynamics.oneSidedShift (A := A)) 1 (3 / 2)`
   both under the combinatorial metric `Dynamics.oneSidedShiftMetricSpace A` for discrete alphabets
   (`Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift`,
   `Papers.arxiv_2305_16168.isLocallyExpanding_oneSidedShift`)
   and under `Papers.arxiv_2305_16168.numberShiftMetricSpace A` for `1`-separated metric alphabets
   such as `Fin 2` and $\mathbb{N}$
   (`Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift_numberShift_of_le_dist`,
   `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift_finTwo_numberShift`,
   `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift_nat_numberShift`), together with
   the infinite specification property on $\Sigma^\omega$ under both metrics
   (`Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_numberShift`,
   `Papers.arxiv_2305_16168.hasInfiniteSpecification_oneSidedShift_numberShift`,
   `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift`,
   `Papers.arxiv_2305_16168.hasInfiniteSpecification_oneSidedShift`, and specializations to
   $\Sigma \subseteq \mathbb{R}$, `Fin 2`, and $\mathbb{N}$:
   `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_subtype_real`,
   `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_finTwo_numberShift`,
   `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_nat_numberShift`).
3. **Word prepending, cylinder uncountability, Baire space, and dense $\omega$-chaos**:
   invariance of $\omega_{\sigma}$ under prepending any finite word $w$
   (`Papers.arxiv_2305_16168.oneSidedShift_iterate_prependWord_length`,
   `Papers.arxiv_2305_16168.discreteOmegaLimit_oneSidedShift_prependWord`,
   `Papers.arxiv_2305_16168.IsOmegaScrambled.image_prependWord`), promotion of global
   $\omega$-chaos to dense $\omega$-chaos on $\Sigma^\omega$ via word cylinders
   (`Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_of_exhibitsOmegaChaos`),
   uncountability of nontrivial sequence spaces, word cylinders, and nonempty open sets alongside
   the Lindelöf property and non-compactness of Baire space $\mathbb{N}^\omega$
   (`Papers.arxiv_2305_16168.not_countable_univ_pi_nat`,
   `Papers.arxiv_2305_16168.not_countable_wordCylinder`,
   `Papers.arxiv_2305_16168.not_countable_of_isOpen_nonempty_pi_nat`,
   `Papers.arxiv_2305_16168.lindelofSpace_pi_nat`,
   `Papers.arxiv_2305_16168.not_compactSpace_nat_arrow_nat`), and explicit self-contained proofs
   of $\omega$-chaos and dense $\omega$-chaos on $2^\omega$
   (`Papers.arxiv_2305_16168.zeroPaddedPrefixSeq`,
   `Papers.arxiv_2305_16168.exhibitsOmegaChaos_oneSidedShift_finTwo`,
   `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_finTwo`,
   `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_finTwo_numberShift`).

## Main declarations

- `Papers.arxiv_2305_16168.numberShiftDist`, `Papers.arxiv_2305_16168.numberShiftDist_def`,
  `Papers.arxiv_2305_16168.numberShiftDist_summable`,
  `Papers.arxiv_2305_16168.numberShiftDist_nonneg`,
  `Papers.arxiv_2305_16168.numberShiftDist_self`,
  `Papers.arxiv_2305_16168.numberShiftDist_comm`,
  `Papers.arxiv_2305_16168.numberShiftDist_triangle`,
  `Papers.arxiv_2305_16168.numberShiftDist_le_two`,
  `Papers.arxiv_2305_16168.numberShiftDist_tail_le_of_lt`,
  `Papers.arxiv_2305_16168.numberShiftDist_tail_le`,
  `Papers.arxiv_2305_16168.numberShiftDist_eq_add_half_oneSidedShift`,
  `Papers.arxiv_2305_16168.isOpen_pi_iff_numberShiftDist`,
  `Papers.arxiv_2305_16168.numberShiftDist_eq_zero_iff`,
  `Papers.arxiv_2305_16168.numberShiftPseudoMetricSpace`,
  `Papers.arxiv_2305_16168.numberShiftMetricSpace`,
  `Papers.arxiv_2305_16168.isSurjectiveDynamicalSystem_oneSidedShift_numberShift`,
  `Papers.arxiv_2305_16168.numberShiftDist_subtype_real_eq`,
  `Papers.arxiv_2305_16168.isSurjectiveDynamicalSystem_oneSidedShift_subtype_real`,
  `Papers.arxiv_2305_16168.finTwoRealDist`,
  `Papers.arxiv_2305_16168.finTwoRealMetricSpace`: truncated-distance dyadic shift metric API and
  metric instances.
- `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift`,
  `Papers.arxiv_2305_16168.isLocallyExpanding_oneSidedShift`,
  `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift_numberShift_of_le_dist`,
  `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift_finTwo_numberShift`,
  `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift_nat_numberShift`: local distance
  expansion of `Dynamics.oneSidedShift`.
- `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_numberShift`,
  `Papers.arxiv_2305_16168.hasInfiniteSpecification_oneSidedShift_numberShift`,
  `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift`,
  `Papers.arxiv_2305_16168.hasInfiniteSpecification_oneSidedShift`,
  `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_subtype_real`,
  `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_finTwo_numberShift`,
  `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_nat_numberShift`: infinite
  specification on one-sided full shifts.
- `Papers.arxiv_2305_16168.oneSidedShift_iterate_prependWord_length`,
  `Papers.arxiv_2305_16168.discreteOmegaLimit_oneSidedShift_prependWord`,
  `Papers.arxiv_2305_16168.IsOmegaScrambled.image_prependWord`,
  `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_of_exhibitsOmegaChaos`: word
  prepending and cylinder promotion from $\omega$-chaos to dense $\omega$-chaos.
- `Papers.arxiv_2305_16168.not_countable_univ_pi_nat`,
  `Papers.arxiv_2305_16168.not_countable_wordCylinder`,
  `Papers.arxiv_2305_16168.not_countable_of_isOpen_nonempty_pi_nat`,
  `Papers.arxiv_2305_16168.lindelofSpace_pi_nat`,
  `Papers.arxiv_2305_16168.not_compactSpace_nat_arrow_nat`: uncountability of open sets, Lindelöf
  property on countable alphabets, and non-compactness of $\mathbb{N}^\omega$.
- `Papers.arxiv_2305_16168.zeroPaddedBlockOffset`,
  `Papers.arxiv_2305_16168.zeroPaddedPrefixSeq`,
  `Papers.arxiv_2305_16168.exhibitsOmegaChaos_oneSidedShift_finTwo`,
  `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_finTwo`,
  `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_finTwo_numberShift`: splicing of
  zero-padded prefixes and dense $\omega$-chaos on the binary shift space $2^\omega$.

## Source correspondence

Corresponds to `FINALDRAFT_Lindelof_Spaces_With_Infinite_Spec.tex`,
Section 2 (`\label{defs}`, lines 170–189 and 238–247):

- Definition 5 (lines 172–177):
  - One-sided full shift space $\Sigma^\omega$ and shift map $\sigma$ (re-exported from
    `PaperLib.Dynamics.Topological.Expansivity` and `Papers.arxiv-2305.16168.Defs`):
    `Dynamics.oneSidedShift`, `Papers.arxiv_2305_16168.surjective_oneSidedShift`,
    `Papers.arxiv_2305_16168.isSurjectiveDynamicalSystem_oneSidedShift`.
  - Number-alphabet shift metric $d(x, y) = \sum_{i = 0}^\infty \min\{|x_i - y_i|, 1\} / 2^i$:
    `Papers.arxiv_2305_16168.numberShiftDist`, `Papers.arxiv_2305_16168.numberShiftDist_def`,
    `Papers.arxiv_2305_16168.numberShiftDist_summable`,
    `Papers.arxiv_2305_16168.numberShiftDist_nonneg`,
    `Papers.arxiv_2305_16168.numberShiftDist_self`,
    `Papers.arxiv_2305_16168.numberShiftDist_comm`,
    `Papers.arxiv_2305_16168.numberShiftDist_triangle`,
    `Papers.arxiv_2305_16168.numberShiftDist_le_two`,
    `Papers.arxiv_2305_16168.numberShiftDist_tail_le_of_lt`,
    `Papers.arxiv_2305_16168.numberShiftDist_tail_le`,
    `Papers.arxiv_2305_16168.numberShiftDist_eq_add_half_oneSidedShift`,
    `Papers.arxiv_2305_16168.isOpen_pi_iff_numberShiftDist`,
    `Papers.arxiv_2305_16168.numberShiftDist_eq_zero_iff`,
    `Papers.arxiv_2305_16168.numberShiftPseudoMetricSpace`,
    `Papers.arxiv_2305_16168.numberShiftMetricSpace`,
    `Papers.arxiv_2305_16168.isSurjectiveDynamicalSystem_oneSidedShift_numberShift`,
    `Papers.arxiv_2305_16168.numberShiftDist_subtype_real_eq`,
    `Papers.arxiv_2305_16168.isSurjectiveDynamicalSystem_oneSidedShift_subtype_real`,
    `Papers.arxiv_2305_16168.finTwoRealDist`,
    `Papers.arxiv_2305_16168.finTwoRealMetricSpace`.
- Local distance expansion and Lemma 6 (ISP on $\Sigma^\omega$, lines 181–188):
  - `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift`,
    `Papers.arxiv_2305_16168.isLocallyExpanding_oneSidedShift`,
    `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift_numberShift_of_le_dist`,
    `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift_finTwo_numberShift`,
    `Papers.arxiv_2305_16168.isLocallyExpandingWith_oneSidedShift_nat_numberShift`,
    `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_numberShift`,
    `Papers.arxiv_2305_16168.hasInfiniteSpecification_oneSidedShift_numberShift`,
    `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift`,
    `Papers.arxiv_2305_16168.hasInfiniteSpecification_oneSidedShift`,
    `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_subtype_real`,
    `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_finTwo_numberShift`,
    `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_oneSidedShift_nat_numberShift`.
- Word prepending, cylinder sets, countable-alphabet sequence-space properties, and dense
  $\omega$-chaos on $2^\omega$ (lines 179, 238–247):
  - `Papers.arxiv_2305_16168.oneSidedShift_iterate_prependWord_length`,
    `Papers.arxiv_2305_16168.discreteOmegaLimit_oneSidedShift_prependWord`,
    `Papers.arxiv_2305_16168.IsOmegaScrambled.image_prependWord`,
    `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_of_exhibitsOmegaChaos`,
    `Papers.arxiv_2305_16168.not_countable_univ_pi_nat`,
    `Papers.arxiv_2305_16168.not_countable_wordCylinder`,
    `Papers.arxiv_2305_16168.not_countable_of_isOpen_nonempty_pi_nat`,
    `Papers.arxiv_2305_16168.lindelofSpace_pi_nat`,
    `Papers.arxiv_2305_16168.not_compactSpace_nat_arrow_nat`,
    `Papers.arxiv_2305_16168.zeroPaddedBlockOffset`,
    `Papers.arxiv_2305_16168.zeroPaddedPrefixSeq`,
    `Papers.arxiv_2305_16168.exhibitsOmegaChaos_oneSidedShift_finTwo`,
    `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_finTwo`,
    `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_oneSidedShift_finTwo_numberShift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_16168

open PaperLib.Dynamics Dynamics Filter Function Set
open scoped Topology

/-! ### 1. Number-alphabet dyadic shift metric -/

section NumberShiftDist

private lemma hasSum_inv_two_pow : HasSum (fun i : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ i) 2 := by
  simpa only [one_div, inv_pow] using hasSum_geometric_two

private lemma summable_inv_two_pow : Summable (fun i : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ i) :=
  hasSum_inv_two_pow.summable

private lemma min_dist_one_nonneg {A : Type*} [PseudoMetricSpace A] (a b : A) :
    0 ≤ min (dist a b) 1 :=
  le_min dist_nonneg zero_le_one

private lemma min_dist_one_div_two_pow_nonneg {A : Type*} [PseudoMetricSpace A]
    (x y : ℕ → A) (i : ℕ) :
    0 ≤ min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i :=
  div_nonneg (min_dist_one_nonneg (x i) (y i)) (by positivity)

private lemma min_dist_one_div_two_pow_le {A : Type*} [PseudoMetricSpace A]
    (x y : ℕ → A) (i : ℕ) :
    min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i ≤ (1 : ℝ) / (2 : ℝ) ^ i :=
  div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)

private lemma min_dist_one_triangle {A : Type*} [PseudoMetricSpace A] (a b c : A) :
    min (dist a c) 1 ≤ min (dist a b) 1 + min (dist b c) 1 := by
  refine min_le_iff.mpr ?_
  by_cases hab : dist a b ≤ 1
  · by_cases hbc : dist b c ≤ 1
    · left
      rw [min_eq_left hab, min_eq_left hbc]
      exact dist_triangle a b c
    · right
      have h1 : 1 ≤ min (dist b c) 1 := le_min (le_of_not_ge hbc) le_rfl
      linarith [min_dist_one_nonneg a b]
  · right
    have h1 : 1 ≤ min (dist a b) 1 := le_min (le_of_not_ge hab) le_rfl
    linarith [min_dist_one_nonneg b c]

/-- Truncated dyadic shift distance
$$d(x, y) = \sum_{i = 0}^{\infty} \frac{\min\{d(x_i, y_i), 1\}}{2^i}$$
on sequences `ℕ → A` valued in a pseudometric space `A`. -/
noncomputable def numberShiftDist {A : Type*} [PseudoMetricSpace A] (x y : ℕ → A) : ℝ :=
  ∑' i : ℕ, min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i

/-- Definitional unfolding of `Papers.arxiv_2305_16168.numberShiftDist`. -/
lemma numberShiftDist_def {A : Type*} [PseudoMetricSpace A] (x y : ℕ → A) :
    numberShiftDist x y = ∑' i : ℕ, min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i := by
  rfl

/-- Summability of the geometric-weighted series defining
`Papers.arxiv_2305_16168.numberShiftDist`. -/
theorem numberShiftDist_summable {A : Type*} [PseudoMetricSpace A] (x y : ℕ → A) :
    Summable (fun i : ℕ ↦ min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i) :=
  summable_inv_two_pow.of_nonneg_of_le (min_dist_one_div_two_pow_nonneg x y)
    (min_dist_one_div_two_pow_le x y)

/-- Nonnegativity of `Papers.arxiv_2305_16168.numberShiftDist`. -/
theorem numberShiftDist_nonneg {A : Type*} [PseudoMetricSpace A] (x y : ℕ → A) :
    0 ≤ numberShiftDist x y :=
  tsum_nonneg (min_dist_one_div_two_pow_nonneg x y)

/-- Distance from a sequence to itself under `Papers.arxiv_2305_16168.numberShiftDist` vanishes.
-/
@[simp]
theorem numberShiftDist_self {A : Type*} [PseudoMetricSpace A] (x : ℕ → A) :
    numberShiftDist x x = 0 := by
  rw [numberShiftDist_def]
  simp only [dist_self, min_eq_left zero_le_one, zero_div, tsum_zero]

/-- Symmetry of `Papers.arxiv_2305_16168.numberShiftDist`. -/
theorem numberShiftDist_comm {A : Type*} [PseudoMetricSpace A] (x y : ℕ → A) :
    numberShiftDist x y = numberShiftDist y x := by
  simp only [numberShiftDist_def, dist_comm]

/-- Triangle inequality for `Papers.arxiv_2305_16168.numberShiftDist`. -/
theorem numberShiftDist_triangle {A : Type*} [PseudoMetricSpace A] (x y z : ℕ → A) :
    numberShiftDist x z ≤ numberShiftDist x y + numberShiftDist y z := by
  rw [numberShiftDist_def, numberShiftDist_def, numberShiftDist_def,
    ← (numberShiftDist_summable x y).tsum_add (numberShiftDist_summable y z)]
  refine (numberShiftDist_summable x z).tsum_le_tsum (fun i ↦ ?_)
    ((numberShiftDist_summable x y).add (numberShiftDist_summable y z))
  rw [← add_div]
  exact div_le_div_of_nonneg_right (min_dist_one_triangle (x i) (y i) (z i)) (by positivity)

/-- Global upper bound `numberShiftDist x y ≤ 2` for all sequences `x, y : ℕ → A`. -/
theorem numberShiftDist_le_two {A : Type*} [PseudoMetricSpace A] (x y : ℕ → A) :
    numberShiftDist x y ≤ 2 := by
  calc numberShiftDist x y
      ≤ ∑' i : ℕ, (1 : ℝ) / (2 : ℝ) ^ i :=
        (numberShiftDist_summable x y).tsum_le_tsum
          (min_dist_one_div_two_pow_le x y) summable_inv_two_pow
    _ = 2 := hasSum_inv_two_pow.tsum_eq

private lemma term_le_numberShiftDist {A : Type*} [PseudoMetricSpace A]
    (x y : ℕ → A) (i : ℕ) :
    min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i ≤ numberShiftDist x y :=
  (numberShiftDist_summable x y).le_tsum i fun j _ ↦ min_dist_one_div_two_pow_nonneg x y j

private lemma numberShiftDist_le_sum_add_tail {A : Type*} [PseudoMetricSpace A]
    (x y : ℕ → A) (K : ℕ) :
    numberShiftDist x y ≤
      (∑ i ∈ Finset.range K, min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i) +
        2 / (2 : ℝ) ^ K := by
  rw [numberShiftDist_def, ← (numberShiftDist_summable x y).sum_add_tsum_nat_add K]
  refine add_le_add le_rfl ?_
  have hdom : ∀ i : ℕ, min (dist (x (i + K)) (y (i + K))) 1 / (2 : ℝ) ^ (i + K) ≤
      (1 / (2 : ℝ) ^ K) * ((1 : ℝ) / (2 : ℝ) ^ i) := fun i ↦ by
    calc min (dist (x (i + K)) (y (i + K))) 1 / (2 : ℝ) ^ (i + K)
        ≤ (1 : ℝ) / (2 : ℝ) ^ (i + K) := min_dist_one_div_two_pow_le x y (i + K)
      _ = (1 / (2 : ℝ) ^ K) * ((1 : ℝ) / (2 : ℝ) ^ i) := by rw [pow_add]; ring
  calc (∑' i : ℕ, min (dist (x (i + K)) (y (i + K))) 1 / (2 : ℝ) ^ (i + K))
      ≤ ∑' i : ℕ, (1 / (2 : ℝ) ^ K) * ((1 : ℝ) / (2 : ℝ) ^ i) :=
        ((summable_nat_add_iff K).mpr (numberShiftDist_summable x y)).tsum_le_tsum
          hdom (summable_inv_two_pow.mul_left _)
    _ = (1 / (2 : ℝ) ^ K) * ∑' i : ℕ, (1 : ℝ) / (2 : ℝ) ^ i := tsum_mul_left
    _ = 2 / (2 : ℝ) ^ K := by rw [hasSum_inv_two_pow.tsum_eq]; ring

/-- Tail upper bound when `x` and `y` agree on the first `K` coordinates (`i < K`):
`numberShiftDist x y ≤ 2 / 2 ^ K`. -/
theorem numberShiftDist_tail_le_of_lt {A : Type*} [PseudoMetricSpace A] {x y : ℕ → A} {K : ℕ}
    (heq : ∀ i < K, x i = y i) :
    numberShiftDist x y ≤ 2 / (2 : ℝ) ^ K := by
  have hsum : (∑ i ∈ Finset.range K, min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [heq i (Finset.mem_range.mp hi), dist_self, min_eq_left zero_le_one, zero_div]
  simpa only [hsum, zero_add] using numberShiftDist_le_sum_add_tail x y K

/-- Tail upper bound when `x` and `y` agree on all coordinates `i ≤ N`:
`numberShiftDist x y ≤ 1 / 2 ^ N`. -/
theorem numberShiftDist_tail_le {A : Type*} [PseudoMetricSpace A] {x y : ℕ → A} {N : ℕ}
    (heq : ∀ i ≤ N, x i = y i) :
    numberShiftDist x y ≤ 1 / (2 : ℝ) ^ N := by
  have hlt : numberShiftDist x y ≤ 2 / (2 : ℝ) ^ (N + 1) :=
    numberShiftDist_tail_le_of_lt fun i hi ↦ heq i (Nat.le_of_lt_succ hi)
  have hpow : (2 : ℝ) / (2 : ℝ) ^ (N + 1) = 1 / (2 : ℝ) ^ N := by
    rw [pow_succ]
    ring
  rwa [hpow] at hlt

/-- Recursive shift decomposition of `Papers.arxiv_2305_16168.numberShiftDist`:
`numberShiftDist x y = min (dist (x 0) (y 0)) 1 + (1 / 2) * numberShiftDist (σ x) (σ y)`. -/
theorem numberShiftDist_eq_add_half_oneSidedShift {A : Type*} [PseudoMetricSpace A]
    (x y : ℕ → A) :
    numberShiftDist x y =
      min (dist (x 0) (y 0)) 1 +
        (1 / 2 : ℝ) * numberShiftDist (oneSidedShift x) (oneSidedShift y) := by
  rw [numberShiftDist_def, ← (numberShiftDist_summable x y).sum_add_tsum_nat_add 1]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one]
  congr 1
  rw [numberShiftDist_def, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [oneSidedShift_apply, oneSidedShift_apply, pow_succ]
  ring

/-- Open sets in the product topology on `ℕ → A` coincide with open sets defined via
`Papers.arxiv_2305_16168.numberShiftDist`-balls. -/
theorem isOpen_pi_iff_numberShiftDist {A : Type*} [PseudoMetricSpace A] (s : Set (ℕ → A)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, numberShiftDist x y < ε → y ∈ s := by
  refine ⟨fun hs x hx ↦ ?_, fun hs ↦ ?_⟩
  · rw [isOpen_pi_iff] at hs
    obtain ⟨I, u, hu, hsub⟩ := hs x hx
    choose r hr using fun i (hi : i ∈ I) ↦ Metric.isOpen_iff.mp (hu i hi).1 (x i) (hu i hi).2
    classical
    let δ : ℕ → ℝ := fun i ↦ if hi : i ∈ I then min (r i hi) 1 / (2 : ℝ) ^ i else 1
    by_cases hI : I.Nonempty
    · refine ⟨I.inf' hI δ, (Finset.lt_inf'_iff hI).mpr fun i hi ↦ ?_,
        fun y hy ↦ hsub fun i hi ↦ ?_⟩
      · simp only [δ, dite_eq_left hi]
        exact div_pos (lt_min (hr i hi).1 zero_lt_one) (by positivity)
      · have hle : I.inf' hI δ ≤ min (r i hi) 1 / (2 : ℝ) ^ i := by
          have h := Finset.inf'_le δ hi
          rwa [show δ i = min (r i hi) 1 / (2 : ℝ) ^ i from dite_eq_left hi] at h
        have hterm : min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i < min (r i hi) 1 / (2 : ℝ) ^ i :=
          lt_of_le_of_lt (term_le_numberShiftDist x y i) (lt_of_lt_of_le hy hle)
        have hmin_lt : min (dist (x i) (y i)) 1 < min (r i hi) 1 :=
          (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)).mp hterm
        have hd_lt : dist (x i) (y i) < r i hi := by
          rcases lt_or_ge (dist (x i) (y i)) 1 with hd1 | hd1
          · rw [min_eq_left hd1.le] at hmin_lt
            exact lt_of_lt_of_le hmin_lt (min_le_left _ _)
          · rw [min_eq_right hd1] at hmin_lt
            exact absurd hmin_lt (not_lt_of_ge (min_le_right _ _))
        exact (hr i hi).2 (by rwa [Metric.mem_ball, dist_comm])
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      exact ⟨1, zero_lt_one, fun y _ ↦ hsub fun i hi ↦ by simp [hI] at hi⟩
  · rw [isOpen_pi_iff]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε / 4 :=
      exists_pow_lt_of_lt_one (by positivity) (by norm_num)
    let K : ℕ := N + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.succ_pos N
    let r : ℝ := ε / (2 * (K : ℝ))
    have hr : 0 < r := div_pos hε (by positivity)
    refine ⟨Finset.range K, fun i ↦ Metric.ball (x i) r,
      fun i _ ↦ ⟨Metric.isOpen_ball, Metric.mem_ball_self hr⟩, fun y hy ↦ hball y ?_⟩
    have hsum_le : (∑ i ∈ Finset.range K, min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i) ≤ ε / 2 := by
      calc ∑ i ∈ Finset.range K, min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i
          ≤ ∑ _i ∈ Finset.range K, r := Finset.sum_le_sum fun i hi ↦ by
            have hyi : dist (x i) (y i) < r := by
              have hmem := hy i hi
              rwa [Metric.mem_ball, dist_comm] at hmem
            calc min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i
                ≤ dist (x i) (y i) / (2 : ℝ) ^ i :=
                  div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
              _ ≤ dist (x i) (y i) := div_le_self dist_nonneg (one_le_pow₀ (by norm_num))
              _ ≤ r := hyi.le
        _ = (K : ℝ) * r := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ε / 2 := by dsimp only [r]; field_simp [hK_pos.ne']
    have htail_lt : 2 / (2 : ℝ) ^ K < ε / 2 := by
      have hpow : 2 / (2 : ℝ) ^ K = 2 * (1 / 2 : ℝ) ^ (N + 1) := by
        dsimp only [K]
        rw [one_div, inv_pow]
        ring
      have hpow' : 2 * (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N := by
        rw [pow_succ]
        ring
      rw [hpow, hpow']
      linarith
    linarith [numberShiftDist_le_sum_add_tail x y K]

/-- On a metric space `A`, `numberShiftDist x y = 0` holds if and only if `x = y`. -/
theorem numberShiftDist_eq_zero_iff {A : Type*} [MetricSpace A] {x y : ℕ → A} :
    numberShiftDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ numberShiftDist_self x⟩
  have hle : min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i ≤ 0 := by
    simpa only [h] using term_le_numberShiftDist x y i
  have h0 : min (dist (x i) (y i)) 1 / (2 : ℝ) ^ i = 0 :=
    le_antisymm hle (min_dist_one_div_two_pow_nonneg x y i)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hmin0 : min (dist (x i) (y i)) 1 = 0 := by
    rcases div_eq_zero_iff.mp h0 with hmin | hp
    · exact hmin
    · exact absurd hp hpos.ne'
  rcases min_eq_iff.mp hmin0 with ⟨hd0, _⟩ | ⟨h10, _⟩
  · exact dist_eq_zero.mp hd0
  · norm_num at h10

/-- Truncated dyadic pseudometric space structure on `ℕ → A` for a pseudometric space `A`, with
distance `Papers.arxiv_2305_16168.numberShiftDist` and induced topology definitionally equal to
`Pi.topologicalSpace`. -/
@[expose, instance_reducible]
noncomputable def numberShiftPseudoMetricSpace (A : Type*) [PseudoMetricSpace A] :
    PseudoMetricSpace (ℕ → A) :=
  PseudoMetricSpace.ofDistTopology numberShiftDist
    numberShiftDist_self numberShiftDist_comm numberShiftDist_triangle
    isOpen_pi_iff_numberShiftDist

/-- Truncated dyadic metric space structure on `ℕ → A` for a metric space `A`, with distance
`Papers.arxiv_2305_16168.numberShiftDist` and induced topology definitionally equal to
`Pi.topologicalSpace`. -/
@[expose, instance_reducible]
noncomputable def numberShiftMetricSpace (A : Type*) [MetricSpace A] :
    MetricSpace (ℕ → A) :=
  { numberShiftPseudoMetricSpace A with
    eq_of_dist_eq_zero := fun h ↦ numberShiftDist_eq_zero_iff.mp h }

/-- Over any nonempty metric alphabet `A`, `Dynamics.oneSidedShift` equipped with
`Papers.arxiv_2305_16168.numberShiftMetricSpace A` forms a surjective dynamical system. -/
theorem isSurjectiveDynamicalSystem_oneSidedShift_numberShift (A : Type*) [MetricSpace A]
    [Nonempty A] :
    let _ : MetricSpace (ℕ → A) := numberShiftMetricSpace A
    IsSurjectiveDynamicalSystem (ℕ → A) (oneSidedShift (A := A)) :=
  let _ : MetricSpace (ℕ → A) := numberShiftMetricSpace A
  ⟨continuous_oneSidedShift, surjective_oneSidedShift A⟩

/-- On sequences `ℕ → S` valued in a subset `S : Set ℝ` equipped with the subspace Euclidean
metric, `Papers.arxiv_2305_16168.numberShiftDist` coincides explicitly with the series
`∑' i : ℕ, min |(x i : ℝ) - (y i : ℝ)| 1 / (2 : ℝ) ^ i`. -/
theorem numberShiftDist_subtype_real_eq (S : Set ℝ) (x y : ℕ → S) :
    numberShiftDist x y = ∑' i : ℕ, min |(x i : ℝ) - (y i : ℝ)| 1 / (2 : ℝ) ^ i := by
  rw [numberShiftDist_def]
  refine tsum_congr fun i ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq]

/-- Over any nonempty subset `S : Set ℝ`, `Dynamics.oneSidedShift` on `ℕ → S` equipped with
`Papers.arxiv_2305_16168.numberShiftMetricSpace S` forms a surjective dynamical system. -/
theorem isSurjectiveDynamicalSystem_oneSidedShift_subtype_real (S : Set ℝ) [Nonempty S] :
    let _ : MetricSpace (ℕ → S) := numberShiftMetricSpace S
    IsSurjectiveDynamicalSystem (ℕ → S) (oneSidedShift (A := S)) :=
  isSurjectiveDynamicalSystem_oneSidedShift_numberShift S

/-- Euclidean absolute-difference distance $|a - b|$ on `Fin 2 = {0, 1}` viewed as a subset of
`ℝ`. -/
def finTwoRealDist (a b : Fin 2) : ℝ :=
  |(a.1 : ℝ) - (b.1 : ℝ)|

private lemma finTwoRealDist_eq_zero_or_one (a b : Fin 2) :
    finTwoRealDist a b = if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [finTwoRealDist]

/-- Metric space structure on `Fin 2` with distance `|(a : ℝ) - (b : ℝ)|`, whose induced topology
is definitionally `instTopologicalSpaceFin`. -/
@[expose, instance_reducible]
def finTwoRealMetricSpace : MetricSpace (Fin 2) :=
  MetricSpace.ofDistTopology finTwoRealDist
    (fun a ↦ by simp [finTwoRealDist_eq_zero_or_one])
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [finTwoRealDist])
    (fun a b c ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [finTwoRealDist])
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hxy : x = y := by
        by_contra hne
        rw [finTwoRealDist_eq_zero_or_one, ite_eq_right hne] at hy
        linarith
      rwa [← hxy])
    (fun {a b} h ↦ by
      by_contra hne
      rw [finTwoRealDist_eq_zero_or_one, ite_eq_right hne] at h
      norm_num at h)

end NumberShiftDist

/-! ### 2. Local distance expansion and infinite specification on one-sided full shifts -/

section LocalExpansionAndISP

/-- With respect to the combinatorial metric `Dynamics.oneSidedShiftMetricSpace A` over any
discrete alphabet `A`, `Dynamics.oneSidedShift` is locally distance expanding with radius `1` and
factor `3 / 2`. -/
theorem isLocallyExpandingWith_oneSidedShift (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
    IsLocallyExpandingWith (oneSidedShift (A := A)) 1 (3 / 2) := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  rw [isLocallyExpandingWith_iff]
  refine ⟨zero_lt_one, by norm_num, fun x y hpos hlt ↦ ?_⟩
  have hxy : x ≠ y := dist_pos.mp hpos
  have h0_eq : x 0 = y 0 := PiNat.apply_eq_of_dist_lt (by simpa using hlt) le_rfl
  obtain ⟨k, hk_ne⟩ := Function.ne_iff.mp hxy
  have hk_pos : 0 < k := by
    rcases eq_or_ne k 0 with rfl | hne
    · exact absurd h0_eq hk_ne
    · exact Nat.pos_of_ne_zero hne
  have hshift_ne : oneSidedShift x ≠ oneSidedShift y := by
    intro hseq
    have hkeq := congrFun hseq (k - 1)
    simp only [oneSidedShift_apply, Nat.sub_add_cancel hk_pos] at hkeq
    exact hk_ne hkeq
  have hfd_pos : 0 < PiNat.firstDiff x y := by
    by_contra hfd0
    have hfd_eq : PiNat.firstDiff x y = 0 := by omega
    have hne0 := PiNat.apply_firstDiff_ne hxy
    rw [hfd_eq] at hne0
    exact hne0 h0_eq
  have hfd_shift : PiNat.firstDiff (oneSidedShift x) (oneSidedShift y) + 1 =
      PiNat.firstDiff x y := by
    apply le_antisymm
    · by_contra! hgt
      have hpred : PiNat.firstDiff x y - 1 <
          PiNat.firstDiff (oneSidedShift x) (oneSidedShift y) := by omega
      have heq_pred := PiNat.apply_eq_of_lt_firstDiff hpred
      simp only [oneSidedShift_apply, Nat.sub_add_cancel hfd_pos] at heq_pred
      exact PiNat.apply_firstDiff_ne hxy heq_pred
    · have hne_s := PiNat.apply_firstDiff_ne hshift_ne
      simp only [oneSidedShift_apply] at hne_s
      by_contra! hlt_s
      exact hne_s (PiNat.apply_eq_of_lt_firstDiff hlt_s)
  rw [PiNat.dist_eq_of_ne hxy, PiNat.dist_eq_of_ne hshift_ne, ← hfd_shift, pow_succ]
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ PiNat.firstDiff (oneSidedShift x) (oneSidedShift y) := by
    positivity
  linarith

/-- With respect to `Dynamics.oneSidedShiftMetricSpace A` over any discrete alphabet `A`,
`Dynamics.oneSidedShift` is locally distance expanding. -/
theorem isLocallyExpanding_oneSidedShift (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
    IsLocallyExpanding (oneSidedShift (A := A)) :=
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  isLocallyExpanding_iff.mpr ⟨1, 3 / 2, isLocallyExpandingWith_oneSidedShift A⟩

/-- Whenever distinct symbols of a metric alphabet `A` have distance at least `c > 0`,
`Dynamics.oneSidedShift` is locally distance expanding with radius `min c 1` and factor `3 / 2`
under `Papers.arxiv_2305_16168.numberShiftMetricSpace A`. -/
theorem isLocallyExpandingWith_oneSidedShift_numberShift_of_le_dist {A : Type*} [MetricSpace A]
    {c : ℝ} (hc_pos : 0 < c) (hsep : Pairwise fun a b : A ↦ c ≤ dist a b) :
    let _ : MetricSpace (ℕ → A) := numberShiftMetricSpace A
    IsLocallyExpandingWith (oneSidedShift (A := A)) (min c 1) (3 / 2) := by
  let _ : MetricSpace (ℕ → A) := numberShiftMetricSpace A
  have hη : 0 < min c 1 := lt_min hc_pos zero_lt_one
  rw [isLocallyExpandingWith_iff]
  refine ⟨hη, by norm_num, fun x y hpos hlt ↦ ?_⟩
  change 0 < numberShiftDist x y at hpos
  change numberShiftDist x y < min c 1 at hlt
  change (3 / 2 : ℝ) * numberShiftDist x y <
    numberShiftDist (oneSidedShift x) (oneSidedShift y)
  have h0_eq : x 0 = y 0 := by
    by_contra hne0
    have hle_c : min c 1 ≤ min (dist (x 0) (y 0)) 1 := min_le_min_right 1 (hsep hne0)
    have hrec := numberShiftDist_eq_add_half_oneSidedShift x y
    have hnn := numberShiftDist_nonneg (oneSidedShift x) (oneSidedShift y)
    linarith
  have hrec := numberShiftDist_eq_add_half_oneSidedShift x y
  rw [h0_eq, dist_self, min_eq_left zero_le_one, zero_add] at hrec
  linarith

/-- On the binary shift space `ℕ → Fin 2` equipped with
`Papers.arxiv_2305_16168.finTwoRealMetricSpace` and
`Papers.arxiv_2305_16168.numberShiftMetricSpace (Fin 2)`, `Dynamics.oneSidedShift` is locally
distance expanding
with radius `1` and factor `3 / 2`. -/
theorem isLocallyExpandingWith_oneSidedShift_finTwo_numberShift :
    let _ : MetricSpace (Fin 2) := finTwoRealMetricSpace
    let _ : MetricSpace (ℕ → Fin 2) := numberShiftMetricSpace (Fin 2)
    IsLocallyExpandingWith (oneSidedShift (A := Fin 2)) 1 (3 / 2) := by
  let _ : MetricSpace (Fin 2) := finTwoRealMetricSpace
  have hsep : Pairwise fun a b : Fin 2 ↦ (1 : ℝ) ≤ dist a b := fun a b hne ↦ by
    change 1 ≤ finTwoRealDist a b
    rw [finTwoRealDist_eq_zero_or_one, ite_eq_right hne]
  simpa only [min_self] using
    isLocallyExpandingWith_oneSidedShift_numberShift_of_le_dist zero_lt_one hsep

/-- On the natural-number shift space `ℕ → ℕ` equipped with
`Papers.arxiv_2305_16168.numberShiftMetricSpace ℕ`,
`Dynamics.oneSidedShift` is locally distance expanding with radius `1` and factor `3 / 2`. -/
theorem isLocallyExpandingWith_oneSidedShift_nat_numberShift :
    let _ : MetricSpace (ℕ → ℕ) := numberShiftMetricSpace ℕ
    IsLocallyExpandingWith (oneSidedShift (A := ℕ)) 1 (3 / 2) := by
  simpa only [min_self] using
    isLocallyExpandingWith_oneSidedShift_numberShift_of_le_dist zero_lt_one Nat.pairwise_one_le_dist

private lemma intervals_disjoint_of_gap {N : ℕ} {a b : ℕ → ℕ}
    (hab : ∀ i : ℕ, a i ≤ b i) (hgap : ∀ i : ℕ, b i + (N + 1) ≤ a (i + 1))
    {i₁ i₂ : ℕ} (hlt : i₁ < i₂) :
    b i₁ + N < a i₂ := by
  have hmono : ∀ d : ℕ, b i₁ + (N + 1) ≤ a (i₁ + 1 + d) := by
    intro d
    induction d with
    | zero => simpa using hgap i₁
    | succ d ih =>
      have h1 := hab (i₁ + 1 + d)
      have h2 := hgap (i₁ + 1 + d)
      have hidx1 : i₁ + 1 + (d + 1) = i₁ + 1 + d + 1 := by omega
      rw [hidx1]
      omega
  have hstep := hmono (i₂ - i₁ - 1)
  have hidx : i₁ + 1 + (i₂ - i₁ - 1) = i₂ := by omega
  rw [hidx] at hstep
  omega

private noncomputable def spliceShiftSeq {A : Type*} (x : ℕ → ℕ → A) (a b : ℕ → ℕ) (N : ℕ)
    (k : ℕ) : A := by
  classical
  exact if h : ∃ i : ℕ, a i ≤ k ∧ k ≤ b i + N then x (Nat.find h) k else x 0 k

private lemma spliceShiftSeq_eq {A : Type*} (x : ℕ → ℕ → A) {a b : ℕ → ℕ} {N : ℕ}
    (hab : ∀ i : ℕ, a i ≤ b i) (hgap : ∀ i : ℕ, b i + (N + 1) ≤ a (i + 1))
    {i k : ℕ} (hk1 : a i ≤ k) (hk2 : k ≤ b i + N) :
    spliceShiftSeq x a b N k = x i k := by
  classical
  have hex : ∃ m : ℕ, a m ≤ k ∧ k ≤ b m + N := ⟨i, hk1, hk2⟩
  dsimp only [spliceShiftSeq]
  rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have heq : Nat.find hex = i := by
    rcases lt_trichotomy (Nat.find hex) i with hlt | heq | hgt
    · have hd := intervals_disjoint_of_gap hab hgap hlt
      omega
    · exact heq
    · have hd := intervals_disjoint_of_gap hab hgap hgt
      omega
  rw [heq]

/-- Over any pseudometric alphabet `A`, `Dynamics.oneSidedShift` equipped with
`Papers.arxiv_2305_16168.numberShiftPseudoMetricSpace A` satisfies the infinite orbit
specification property
`Dynamics.HasInfiniteOrbitSpecification`. -/
theorem hasInfiniteOrbitSpecification_oneSidedShift_numberShift (A : Type*)
    [PseudoMetricSpace A] :
    let _ : PseudoMetricSpace (ℕ → A) := numberShiftPseudoMetricSpace A
    HasInfiniteOrbitSpecification (oneSidedShift (A := A)) := by
  let _ : PseudoMetricSpace (ℕ → A) := numberShiftPseudoMetricSpace A
  rw [hasInfiniteOrbitSpecification_iff_exists_gap]
  intro δ hδ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < δ :=
    exists_pow_lt_of_lt_one hδ (by norm_num)
  refine ⟨N + 1, Nat.succ_pos N, fun x a b hab hgap ↦ ?_⟩
  refine ⟨spliceShiftSeq x a b N, fun i j hj1 hj2 ↦ ?_⟩
  have hle : numberShiftDist ((oneSidedShift (A := A))^[j] (spliceShiftSeq x a b N))
      ((oneSidedShift (A := A))^[j] (x i)) ≤ 1 / (2 : ℝ) ^ N := by
    refine numberShiftDist_tail_le fun m hm ↦ ?_
    rw [oneSidedShift_iterate_apply, oneSidedShift_iterate_apply]
    exact spliceShiftSeq_eq x hab hgap (by omega) (by omega)
  have hpow : (1 : ℝ) / (2 : ℝ) ^ N = (1 / 2 : ℝ) ^ N := (one_div_pow (2 : ℝ) N).symm
  exact lt_of_le_of_lt hle (hpow ▸ hN)

/-- Over any nonempty pseudometric alphabet `A`, `Dynamics.oneSidedShift` equipped with
`Papers.arxiv_2305_16168.numberShiftPseudoMetricSpace A` satisfies segment-shifted infinite
specification
`Dynamics.HasInfiniteSpecification`. -/
theorem hasInfiniteSpecification_oneSidedShift_numberShift (A : Type*)
    [PseudoMetricSpace A] [Nonempty A] :
    let _ : PseudoMetricSpace (ℕ → A) := numberShiftPseudoMetricSpace A
    HasInfiniteSpecification (oneSidedShift (A := A)) :=
  let _ : PseudoMetricSpace (ℕ → A) := numberShiftPseudoMetricSpace A
  (hasInfiniteOrbitSpecification_oneSidedShift_numberShift A).hasInfiniteSpecification
    (surjective_oneSidedShift A)

/-- Over any discrete alphabet `A`, `Dynamics.oneSidedShift` equipped with
`Dynamics.oneSidedShiftMetricSpace A` satisfies the infinite orbit specification property
`Dynamics.HasInfiniteOrbitSpecification`. -/
theorem hasInfiniteOrbitSpecification_oneSidedShift (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
    HasInfiniteOrbitSpecification (oneSidedShift (A := A)) := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  rw [hasInfiniteOrbitSpecification_iff_exists_gap]
  intro δ hδ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < δ :=
    exists_pow_lt_of_lt_one hδ (by norm_num)
  refine ⟨N + 1, Nat.succ_pos N, fun x a b hab hgap ↦ ?_⟩
  refine ⟨spliceShiftSeq x a b N, fun i j hj1 hj2 ↦ ?_⟩
  have hcyl : (oneSidedShift (A := A))^[j] (spliceShiftSeq x a b N) ∈
      PiNat.cylinder ((oneSidedShift (A := A))^[j] (x i)) N := by
    rw [PiNat.mem_cylinder_iff]
    intro m hm
    rw [oneSidedShift_iterate_apply, oneSidedShift_iterate_apply]
    exact spliceShiftSeq_eq x hab hgap (by omega) (by omega)
  exact lt_of_le_of_lt (PiNat.mem_cylinder_iff_dist_le.mp hcyl) hN

/-- Over any nonempty discrete alphabet `A`, `Dynamics.oneSidedShift` equipped with
`Dynamics.oneSidedShiftMetricSpace A` satisfies segment-shifted infinite specification
`Dynamics.HasInfiniteSpecification`. -/
theorem hasInfiniteSpecification_oneSidedShift (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] :
    let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
    HasInfiniteSpecification (oneSidedShift (A := A)) :=
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  (hasInfiniteOrbitSpecification_oneSidedShift A).hasInfiniteSpecification
    (surjective_oneSidedShift A)

/-- Over any subset `S : Set ℝ` equipped with the subspace Euclidean metric,
`Dynamics.oneSidedShift` on `ℕ → S` equipped with
`Papers.arxiv_2305_16168.numberShiftMetricSpace S` satisfies the infinite orbit specification
property `Dynamics.HasInfiniteOrbitSpecification`. -/
theorem hasInfiniteOrbitSpecification_oneSidedShift_subtype_real (S : Set ℝ) :
    let _ : MetricSpace (ℕ → S) := numberShiftMetricSpace S
    HasInfiniteOrbitSpecification (oneSidedShift (A := S)) :=
  let _ : MetricSpace (ℕ → S) := numberShiftMetricSpace S
  hasInfiniteOrbitSpecification_oneSidedShift_numberShift S

/-- Infinite orbit specification for the binary shift space `ℕ → Fin 2` equipped with
`Papers.arxiv_2305_16168.finTwoRealMetricSpace` and
`Papers.arxiv_2305_16168.numberShiftMetricSpace (Fin 2)`. -/
theorem hasInfiniteOrbitSpecification_oneSidedShift_finTwo_numberShift :
    let _ : MetricSpace (Fin 2) := finTwoRealMetricSpace
    let _ : MetricSpace (ℕ → Fin 2) := numberShiftMetricSpace (Fin 2)
    HasInfiniteOrbitSpecification (oneSidedShift (A := Fin 2)) :=
  let _ : MetricSpace (Fin 2) := finTwoRealMetricSpace
  hasInfiniteOrbitSpecification_oneSidedShift_numberShift (Fin 2)

/-- Infinite orbit specification for the natural-number shift space `ℕ → ℕ` equipped with
`Papers.arxiv_2305_16168.numberShiftMetricSpace ℕ`. -/
theorem hasInfiniteOrbitSpecification_oneSidedShift_nat_numberShift :
    let _ : MetricSpace (ℕ → ℕ) := numberShiftMetricSpace ℕ
    HasInfiniteOrbitSpecification (oneSidedShift (A := ℕ)) :=
  hasInfiniteOrbitSpecification_oneSidedShift_numberShift ℕ

end LocalExpansionAndISP

/-! ### 3. Word prepending, open-set uncountability, Baire space, and dense ω-chaos on `2^ω` -/

section PrependWordAndTopology

/-- Iterating `Dynamics.oneSidedShift` `w.length` times on `PiNat.prependWord w α` recovers `α`. -/
@[scoped simp]
theorem oneSidedShift_iterate_prependWord_length {A : Type*} (w : List A) (α : ℕ → A) :
    (oneSidedShift (A := A))^[w.length] (PiNat.prependWord w α) = α := by
  funext k
  rw [oneSidedShift_iterate_apply, add_comm, PiNat.prependWord_apply_length_add]

/-- Prepending any finite word `w : List A` to an infinite sequence `α : ℕ → A` leaves its
discrete `ω`-limit set under `Dynamics.oneSidedShift` unchanged:
`discreteOmegaLimit oneSidedShift (PiNat.prependWord w α) = discreteOmegaLimit oneSidedShift α`. -/
@[scoped simp]
theorem discreteOmegaLimit_oneSidedShift_prependWord {A : Type*} [TopologicalSpace A]
    (w : List A) (α : ℕ → A) :
    discreteOmegaLimit (oneSidedShift (A := A)) (PiNat.prependWord w α) =
      discreteOmegaLimit (oneSidedShift (A := A)) α := by
  rw [← discreteOmegaLimit_iterate (oneSidedShift (A := A)) (PiNat.prependWord w α) w.length,
    oneSidedShift_iterate_prependWord_length]

/-- Prepending a fixed finite word `w : List A` to every sequence in an `ω`-scrambled subset
`S ⊆ (ℕ → A)` produces an `ω`-scrambled subset inside `PiNat.wordCylinder w`. -/
theorem IsOmegaScrambled.image_prependWord {A : Type*} [TopologicalSpace A] {S : Set (ℕ → A)}
    (hS : IsOmegaScrambled (oneSidedShift (A := A)) S) (w : List A) :
    IsOmegaScrambled (oneSidedShift (A := A)) (PiNat.prependWord w '' S) := by
  rw [isOmegaScrambled_iff] at hS ⊢
  rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩ hne
  have hxy : x ≠ y := fun heq ↦ hne (congrArg (PiNat.prependWord w) heq)
  simpa only [discreteOmegaLimit_oneSidedShift_prependWord] using hS x hxS y hyS hxy

/-- On any discrete-alphabet shift space `ℕ → A`, global `ω`-chaos for `Dynamics.oneSidedShift`
implies dense `ω`-chaos, because every nonempty open subset contains a word cylinder
`PiNat.wordCylinder w` and prepending `w` preserves `ω`-scrambledness and uncountability. -/
theorem exhibitsDenseOmegaChaos_oneSidedShift_of_exhibitsOmegaChaos {A : Type*}
    [TopologicalSpace A] [DiscreteTopology A]
    (hchaos : ExhibitsOmegaChaos (oneSidedShift (A := A))) :
    ExhibitsDenseOmegaChaos (oneSidedShift (A := A)) := by
  rw [exhibitsDenseOmegaChaos_iff]
  intro U hU ⟨x, hxU⟩
  obtain ⟨V, ⟨y, n, rfl⟩, hxV, hVU⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ A).exists_subset_of_mem_open hxU hU
  rw [← PiNat.mem_cylinder_iff_eq.mp hxV, ← PiNat.wordCylinder_reverse_res] at hVU
  let w : List A := (PiNat.res x n).reverse
  obtain ⟨S, hS_unc, hS_scr⟩ := exhibitsOmegaChaos_iff.mp hchaos
  refine ⟨PiNat.prependWord w '' S, ?_, ?_, IsOmegaScrambled.image_prependWord hS_scr w⟩
  · refine (Set.image_subset_range (PiNat.prependWord w) S).trans ?_
    rw [PiNat.range_prependWord]
    exact hVU
  · exact fun hc ↦ hS_unc
      (Set.countable_of_injective_of_countable_image (PiNat.prependWord_injective w).injOn hc)

/-- For any nontrivial alphabet `A`, the full sequence space `Set.univ : Set (ℕ → A)` is
uncountable (Cantor diagonalization). -/
theorem not_countable_univ_pi_nat (A : Type*) [Nontrivial A] :
    ¬ (Set.univ : Set (ℕ → A)).Countable := by
  rw [Set.countable_univ_iff]
  intro hcnt
  have : Nonempty (ℕ → A) := inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → A)
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  classical
  let d : ℕ → A := fun n ↦ if f n n = a₀ then a₁ else a₀
  obtain ⟨n, hn⟩ := hf d
  have hdiag : f n n = d n := congrFun hn n
  dsimp only [d] at hdiag
  by_cases h : f n n = a₀
  · rw [ite_eq_left h, h] at hdiag
    exact hne hdiag
  · rw [ite_eq_right h] at hdiag
    exact h hdiag

/-- Over any nontrivial alphabet `A`, every word cylinder `PiNat.wordCylinder w ⊆ (ℕ → A)` is
uncountable. -/
theorem not_countable_wordCylinder {A : Type*} [Nontrivial A] (w : List A) :
    ¬ (PiNat.wordCylinder w).Countable := by
  rw [← PiNat.range_prependWord, ← Set.image_univ]
  exact fun hc ↦ not_countable_univ_pi_nat A
    (Set.countable_of_injective_of_countable_image (PiNat.prependWord_injective w).injOn hc)

/-- Over any nontrivial topological alphabet `A`, every nonempty open subset `U ⊆ (ℕ → A)` in the
product topology is uncountable. -/
theorem not_countable_of_isOpen_nonempty_pi_nat {A : Type*} [TopologicalSpace A] [Nontrivial A]
    {U : Set (ℕ → A)} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ U.Countable := by
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hU x hxU
  let n : ℕ := I.sup id + 1
  have hsub : PiNat.wordCylinder (PiNat.res x n).reverse ⊆ U := by
    rw [PiNat.wordCylinder_reverse_res]
    intro y hy
    refine hIu fun i hi ↦ ?_
    have hi_lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [PiNat.mem_cylinder_iff.mp hy i hi_lt]
    exact (hu i hi).2
  exact fun hc ↦ not_countable_wordCylinder (PiNat.res x n).reverse (hc.mono hsub)

/-- Over any countable discrete alphabet `A`, the sequence space `ℕ → A` with the product topology
is a Lindelöf space (`LindelofSpace (ℕ → A)`). -/
theorem lindelofSpace_pi_nat (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] :
    LindelofSpace (ℕ → A) := by
  have _ : SecondCountableTopology A := DiscreteTopology.secondCountableTopology_of_countable
  exact inferInstance

/-- Baire space `ℕ → ℕ` (equipped with the product topology) is not compact, witnessing that
countable-alphabet shift spaces satisfying Lindelöf, open-set uncountability, local distance
expansion, and infinite specification need not be compact. -/
theorem not_compactSpace_nat_arrow_nat : ¬ CompactSpace (ℕ → ℕ) := by
  intro hcomp
  have hcont : Continuous (fun x : ℕ → ℕ ↦ x 0) := continuous_apply 0
  have hsurj : Function.Surjective (fun x : ℕ → ℕ ↦ x 0) := fun n ↦ ⟨fun _ ↦ n, rfl⟩
  have huniv : IsCompact (Set.univ : Set ℕ) := by
    rw [← hsurj.range_eq, ← Set.image_univ]
    exact isCompact_univ.image hcont
  have : CompactSpace ℕ := ⟨huniv⟩
  exact not_compactSpace_iff.mpr inferInstance this

end PrependWordAndTopology

/-! ### 4. Self-contained ω-chaos and dense ω-chaos on binary shift space `2^ω` -/

section BinaryShiftDenseOmegaChaos

/-- Cumulative start index of the `m`-th block (consisting of `m + 1` prefix entries followed by
`m + 1` zeros) in `Papers.arxiv_2305_16168.zeroPaddedPrefixSeq`. -/
def zeroPaddedBlockOffset : ℕ → ℕ
  | 0 => 0
  | m + 1 => zeroPaddedBlockOffset m + 2 * (m + 1)

private lemma zeroPaddedBlockOffset_strictMono : StrictMono zeroPaddedBlockOffset :=
  strictMono_nat_of_lt_succ fun m ↦ by dsimp only [zeroPaddedBlockOffset]; omega

private lemma zeroPaddedBlockOffset_le_self (m : ℕ) : m ≤ zeroPaddedBlockOffset m :=
  zeroPaddedBlockOffset_strictMono.id_le m

private lemma zeroPaddedBlockOffset_disjoint {m₁ m₂ k : ℕ} (hlt : m₁ < m₂)
    (h1b : k < zeroPaddedBlockOffset (m₁ + 1)) (h2a : zeroPaddedBlockOffset m₂ ≤ k) : False := by
  have hle : zeroPaddedBlockOffset (m₁ + 1) ≤ zeroPaddedBlockOffset m₂ :=
    zeroPaddedBlockOffset_strictMono.monotone hlt
  omega

/-- Explicit sequence on `ℕ → Fin 2` obtained by concatenating, for `m = 0, 1, 2, ...`, the length
`m + 1` prefix `(β 0, ..., β m)` followed by `m + 1` zeros `0^(m + 1)`. Its `ω`-limit set under
`Dynamics.oneSidedShift` contains both `0^ω` and `ω_σ(β)`, while remaining contained in the union
`closure (Orb_σ(β)) ∪ ⋃_{d : ℕ} {0^d · y | y ∈ closure (Orb_σ(β))} ∪ {y · 0^∞}`. -/
noncomputable def zeroPaddedPrefixSeq (β : ℕ → Fin 2) (k : ℕ) : Fin 2 := by
  classical
  exact if h : ∃ m : ℕ, zeroPaddedBlockOffset m ≤ k ∧ k < zeroPaddedBlockOffset m + (m + 1) then
    β (k - zeroPaddedBlockOffset (Nat.find h))
  else
    0

/-- Definitional unfolding of `Papers.arxiv_2305_16168.zeroPaddedPrefixSeq`. -/
lemma zeroPaddedPrefixSeq_def (β : ℕ → Fin 2) (k : ℕ) :
    zeroPaddedPrefixSeq β k = by
      classical
      exact if h : ∃ m : ℕ,
          zeroPaddedBlockOffset m ≤ k ∧ k < zeroPaddedBlockOffset m + (m + 1) then
        β (k - zeroPaddedBlockOffset (Nat.find h))
      else
        0 := by
  rfl

private lemma zeroPaddedPrefixSeq_prefix (β : ℕ → Fin 2) {m j : ℕ} (hj : j < m + 1) :
    zeroPaddedPrefixSeq β (zeroPaddedBlockOffset m + j) = β j := by
  classical
  have hex : ∃ r : ℕ, zeroPaddedBlockOffset r ≤ zeroPaddedBlockOffset m + j ∧
      zeroPaddedBlockOffset m + j < zeroPaddedBlockOffset r + (r + 1) :=
    ⟨m, Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  rw [zeroPaddedPrefixSeq_def, dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have heq : Nat.find hex = m := by
    rcases lt_trichotomy (Nat.find hex) m with hlt | heq | hgt
    · exfalso
      refine zeroPaddedBlockOffset_disjoint (k := zeroPaddedBlockOffset m + j) hlt ?_
        (Nat.le_add_right _ _)
      dsimp only [zeroPaddedBlockOffset]
      omega
    · exact heq
    · exfalso
      refine zeroPaddedBlockOffset_disjoint hgt ?_ hspec.1
      dsimp only [zeroPaddedBlockOffset]
      omega
  rw [heq, Nat.add_sub_cancel_left]

private lemma zeroPaddedPrefixSeq_zeros (β : ℕ → Fin 2) {m j : ℕ} (hj : j < m + 1) :
    zeroPaddedPrefixSeq β (zeroPaddedBlockOffset m + (m + 1) + j) = 0 := by
  classical
  have hnot : ¬ ∃ r : ℕ, zeroPaddedBlockOffset r ≤ zeroPaddedBlockOffset m + (m + 1) + j ∧
      zeroPaddedBlockOffset m + (m + 1) + j < zeroPaddedBlockOffset r + (r + 1) := by
    rintro ⟨r, hr1, hr2⟩
    rcases lt_trichotomy r m with hlt | rfl | hgt
    · refine zeroPaddedBlockOffset_disjoint
        (k := zeroPaddedBlockOffset m + (m + 1) + j) hlt ?_ (by omega)
      dsimp only [zeroPaddedBlockOffset]
      omega
    · omega
    · refine zeroPaddedBlockOffset_disjoint hgt ?_ hr1
      dsimp only [zeroPaddedBlockOffset]
      omega
  rw [zeroPaddedPrefixSeq_def, dite_eq_right hnot]

private lemma nat_classify_zeroPaddedBlockOffset (k : ℕ) :
    ∃ m : ℕ, zeroPaddedBlockOffset m ≤ k ∧ k < zeroPaddedBlockOffset (m + 1) := by
  classical
  have hex : ∃ m : ℕ, k < zeroPaddedBlockOffset (m + 1) :=
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (zeroPaddedBlockOffset_le_self (k + 1))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hm : Nat.find hex with
  | zero => dsimp only [zeroPaddedBlockOffset]; exact Nat.zero_le k
  | succ r =>
    refine Nat.le_of_not_lt (Nat.find_min hex ?_)
    rw [hm]
    exact Nat.lt_succ_self r

private lemma zero_mem_discreteOmegaLimit_zeroPaddedPrefixSeq (β : ℕ → Fin 2) :
    (fun _ : ℕ ↦ (0 : Fin 2)) ∈
      discreteOmegaLimit (oneSidedShift (A := Fin 2)) (zeroPaddedPrefixSeq β) := by
  refine mem_discreteOmegaLimit_of_tendsto (k := fun m ↦ zeroPaddedBlockOffset m + (m + 1)) ?_ ?_
  · refine tendsto_atTop_mono (fun m ↦ ?_) tendsto_id
    dsimp only [id_eq]
    have := zeroPaddedBlockOffset_le_self m
    omega
  · rw [tendsto_pi_nhds]
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with m hm
    rw [oneSidedShift_iterate_apply, add_comm j (zeroPaddedBlockOffset m + (m + 1))]
    exact (zeroPaddedPrefixSeq_zeros β (Nat.lt_succ_of_le hm)).symm

private lemma discreteOmegaLimit_subset_zeroPaddedPrefixSeq (β : ℕ → Fin 2) :
    discreteOmegaLimit (oneSidedShift (A := Fin 2)) β ⊆
      discreteOmegaLimit (oneSidedShift (A := Fin 2)) (zeroPaddedPrefixSeq β) := by
  intro y hy
  rw [mem_discreteOmegaLimit_iff_frequently] at hy ⊢
  intro U hU N
  obtain ⟨V, ⟨z, L, rfl⟩, hyV, hVU⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Fin 2).exists_subset_of_mem_open
      (mem_interior_iff_mem_nhds.mpr hU) isOpen_interior
  have hVU' : PiNat.cylinder y L ⊆ U :=
    (PiNat.mem_cylinder_iff_eq.mp hyV ▸ hVU).trans interior_subset
  obtain ⟨n, hnN, hny⟩ :=
    hy (PiNat.cylinder y L) ((PiNat.isOpen_cylinder _ y L).mem_nhds (PiNat.self_mem_cylinder y L)) N
  let m : ℕ := n + L
  refine ⟨zeroPaddedBlockOffset m + n, ?_, hVU' ?_⟩
  · have := zeroPaddedBlockOffset_le_self m
    omega
  · rw [PiNat.mem_cylinder_iff]
    intro i hi
    rw [oneSidedShift_iterate_apply]
    have hadd : i + (zeroPaddedBlockOffset m + n) = zeroPaddedBlockOffset m + (n + i) := by omega
    rw [hadd, zeroPaddedPrefixSeq_prefix β (show n + i < m + 1 by omega)]
    have hmem := PiNat.mem_cylinder_iff.mp hny i hi
    rwa [oneSidedShift_iterate_apply, add_comm i n] at hmem

private lemma eventually_zero_or_shift_mem_closure_of_mem_omegaLimit_zeroPaddedPrefixSeq
    {β y : ℕ → Fin 2}
    (hy : y ∈ discreteOmegaLimit (oneSidedShift (A := Fin 2)) (zeroPaddedPrefixSeq β)) :
    (∃ K : ℕ, ∀ i ≥ K, y i = 0) ∨
      ∃ d : ℕ, (oneSidedShift (A := Fin 2))^[d] y ∈
        closure (forwardOrbit (oneSidedShift (A := Fin 2)) β) := by
  by_cases hzero : ∃ K : ℕ, ∀ i ≥ K, y i = 0
  · exact Or.inl hzero
  · right
    push Not at hzero
    by_cases hcross : ∃ d : ℕ, ∀ L : ℕ, y (d + L) = β L
    · obtain ⟨d, hd⟩ := hcross
      refine ⟨d, ?_⟩
      have heq : (oneSidedShift (A := Fin 2))^[d] y = β := by
        funext L
        rw [oneSidedShift_iterate_apply, add_comm L d]
        exact hd L
      rw [heq]
      exact subset_closure (mem_forwardOrbit_self _ β)
    · push Not at hcross
      choose L_bad hL_bad using hcross
      obtain ⟨i₀, _, hi₀_ne⟩ := hzero 0
      let B : ℕ := (Finset.range (i₀ + 1)).sup L_bad + i₀ + 1
      refine ⟨0, mem_closure_iff.mpr fun V hVo hyV ↦ ?_⟩
      simp only [Function.iterate_zero, id_eq] at hyV ⊢
      obtain ⟨W, ⟨z, L, rfl⟩, hyW, hWV⟩ :=
        (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ Fin 2).exists_subset_of_mem_open hyV hVo
      rw [← PiNat.mem_cylinder_iff_eq.mp hyW] at hWV
      obtain ⟨i₁, hi₁_ge, hi₁_ne⟩ := hzero (max L B)
      let M : ℕ := i₁ + 1
      obtain ⟨k, hkN, hky⟩ := (mem_discreteOmegaLimit_iff_frequently.mp hy)
        (PiNat.cylinder y M)
        ((PiNat.isOpen_cylinder _ y M).mem_nhds (PiNat.self_mem_cylinder y M))
        (zeroPaddedBlockOffset M)
      obtain ⟨m, hm1, hm2⟩ := nat_classify_zeroPaddedBlockOffset k
      have hm_ge : M ≤ m := by
        by_contra! hlt_m
        have hle_b : zeroPaddedBlockOffset (m + 1) ≤ zeroPaddedBlockOffset M :=
          zeroPaddedBlockOffset_strictMono.monotone hlt_m
        omega
      have hk_end : k + i₁ < zeroPaddedBlockOffset m + (m + 1) := by
        by_contra hge_end
        have hle_end : zeroPaddedBlockOffset m + (m + 1) ≤ k + i₁ := Nat.le_of_not_lt hge_end
        rcases lt_or_ge k (zeroPaddedBlockOffset m + (m + 1)) with hk_lt | hk_ge
        · have hi₁_lt_M : i₁ < M := Nat.lt_succ_self i₁
          have hyi₁ := PiNat.mem_cylinder_iff.mp hky i₁ hi₁_lt_M
          rw [oneSidedShift_iterate_apply] at hyi₁
          have hidx : i₁ + k =
              zeroPaddedBlockOffset m + (m + 1) + (k + i₁ - (zeroPaddedBlockOffset m + (m + 1))) :=
            by omega
          rw [hidx, zeroPaddedPrefixSeq_zeros β (by omega)] at hyi₁
          exact hi₁_ne hyi₁.symm
        · by_cases hk_i₀ : k + i₀ < zeroPaddedBlockOffset (m + 1)
          · have hi₀_lt_M : i₀ < M := by
              have : B ≤ i₁ := le_trans (le_max_right L B) hi₁_ge
              dsimp only [B, M] at this ⊢
              omega
            have hyi₀ := PiNat.mem_cylinder_iff.mp hky i₀ hi₀_lt_M
            rw [oneSidedShift_iterate_apply] at hyi₀
            have hidx : i₀ + k = zeroPaddedBlockOffset m + (m + 1) +
                (k + i₀ - (zeroPaddedBlockOffset m + (m + 1))) :=
              by omega
            have hj_lt : k + i₀ - (zeroPaddedBlockOffset m + (m + 1)) < m + 1 := by
              dsimp only [zeroPaddedBlockOffset] at hk_i₀
              omega
            rw [hidx, zeroPaddedPrefixSeq_zeros β hj_lt] at hyi₀
            exact hi₀_ne hyi₀.symm
          · let d : ℕ := zeroPaddedBlockOffset (m + 1) - k
            have hd_le : d ≤ i₀ := by dsimp only [d]; omega
            have hd_mem : d ∈ Finset.range (i₀ + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le)
            have hLd_le : L_bad d ≤ (Finset.range (i₀ + 1)).sup L_bad := Finset.le_sup hd_mem
            have hdL_lt_M : d + L_bad d < M := by
              have : B ≤ i₁ := le_trans (le_max_right L B) hi₁_ge
              dsimp only [B, M] at this ⊢
              omega
            have hy_dL := PiNat.mem_cylinder_iff.mp hky (d + L_bad d) hdL_lt_M
            rw [oneSidedShift_iterate_apply] at hy_dL
            have hidx : d + L_bad d + k = zeroPaddedBlockOffset (m + 1) + L_bad d := by
              dsimp only [d]
              omega
            have hL_lt : L_bad d < (m + 1) + 1 := by omega
            rw [hidx, zeroPaddedPrefixSeq_prefix β hL_lt] at hy_dL
            exact hL_bad d hy_dL.symm
      refine ⟨(oneSidedShift (A := Fin 2))^[k - zeroPaddedBlockOffset m] β, hWV ?_,
        iterate_mem_forwardOrbit _ β _⟩
      rw [PiNat.mem_cylinder_iff]
      intro j hj
      have hj_le_i₁ : j ≤ i₁ := le_trans hj.le (le_trans (le_max_left L B) hi₁_ge)
      have hjM : j < M := Nat.lt_succ_of_le hj_le_i₁
      have hyj := PiNat.mem_cylinder_iff.mp hky j hjM
      rw [oneSidedShift_iterate_apply] at hyj ⊢
      have hidx : j + k = zeroPaddedBlockOffset m + (j + (k - zeroPaddedBlockOffset m)) := by omega
      rw [hidx, zeroPaddedPrefixSeq_prefix β (by omega)] at hyj
      exact hyj

private lemma countable_eventually_zero_finTwo :
    {y : ℕ → Fin 2 | ∃ K : ℕ, ∀ i ≥ K, y i = 0}.Countable := by
  have heq : {y : ℕ → Fin 2 | ∃ K : ℕ, ∀ i ≥ K, y i = 0} =
      ⋃ K : ℕ, Set.range fun w : List (Fin 2) ↦
        PiNat.prependWord (w.take K) (fun _ ↦ 0) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨K, hK⟩
      refine ⟨K, (PiNat.res y K).reverse, ?_⟩
      have hlen : (PiNat.res y K).reverse.length = K := by simp
      rw [List.take_of_length_le hlen.le]
      funext i
      rcases lt_or_ge i K with hi | hi
      · have hi' : i < (PiNat.res y K).reverse.length := by rw [hlen]; exact hi
        rw [PiNat.prependWord_apply_of_lt hi']
        simp [PiNat.reverse_res]
      · have hi' : (PiNat.res y K).reverse.length ≤ i := by rw [hlen]; exact hi
        rw [PiNat.prependWord_apply_of_le hi', hK i hi]
    · rintro ⟨K, w, rfl⟩
      refine ⟨(w.take K).length, fun i hi ↦ ?_⟩
      rw [PiNat.prependWord_apply_of_le hi]
  rw [heq]
  exact Set.countable_iUnion fun K ↦ Set.countable_range _

private lemma not_countable_sdiff_discreteOmegaLimit_zeroPaddedPrefixSeq
    {β γ : ℕ → Fin 2}
    (hβ_unc : ¬ (discreteOmegaLimit (oneSidedShift (A := Fin 2)) β).Countable)
    (hdisj : Disjoint (closure (forwardOrbit (oneSidedShift (A := Fin 2)) β))
      (closure (forwardOrbit (oneSidedShift (A := Fin 2)) γ))) :
    ¬ (discreteOmegaLimit (oneSidedShift (A := Fin 2)) (zeroPaddedPrefixSeq β) \
        discreteOmegaLimit (oneSidedShift (A := Fin 2)) (zeroPaddedPrefixSeq γ)).Countable := by
  have hsub : discreteOmegaLimit (oneSidedShift (A := Fin 2)) β \
      {y : ℕ → Fin 2 | ∃ K : ℕ, ∀ i ≥ K, y i = 0} ⊆
        discreteOmegaLimit (oneSidedShift (A := Fin 2)) (zeroPaddedPrefixSeq β) \
          discreteOmegaLimit (oneSidedShift (A := Fin 2)) (zeroPaddedPrefixSeq γ) := by
    rintro y ⟨hy_om, hy_nz⟩
    refine ⟨discreteOmegaLimit_subset_zeroPaddedPrefixSeq β hy_om, fun hy_γ ↦ ?_⟩
    rcases eventually_zero_or_shift_mem_closure_of_mem_omegaLimit_zeroPaddedPrefixSeq hy_γ with
      hz | ⟨d, hd⟩
    · exact hy_nz hz
    · have hyd_om : (oneSidedShift (A := Fin 2))^[d] y ∈
          discreteOmegaLimit (oneSidedShift (A := Fin 2)) β :=
        iterate_mem_discreteOmegaLimit continuous_oneSidedShift hy_om d
      have hyd_cl : (oneSidedShift (A := Fin 2))^[d] y ∈
          closure (forwardOrbit (oneSidedShift (A := Fin 2)) β) := by
        have hmem := discreteOmegaLimit_subset_forwardOrbitClosure
          (oneSidedShift (A := Fin 2)) β hyd_om
        rwa [forwardOrbitClosure_def] at hmem
      exact Set.disjoint_left.mp hdisj hyd_cl hd
  intro hcnt
  have hcnt' := hcnt.mono hsub
  have hcov : discreteOmegaLimit (oneSidedShift (A := Fin 2)) β ⊆
      (discreteOmegaLimit (oneSidedShift (A := Fin 2)) β \
        {y : ℕ → Fin 2 | ∃ K : ℕ, ∀ i ≥ K, y i = 0}) ∪
        {y : ℕ → Fin 2 | ∃ K : ℕ, ∀ i ≥ K, y i = 0} := fun y hy ↦ by
    by_cases hz : y ∈ {y : ℕ → Fin 2 | ∃ K : ℕ, ∀ i ≥ K, y i = 0}
    · exact Or.inr hz
    · exact Or.inl ⟨hy, hz⟩
  exact hβ_unc ((hcnt'.union countable_eventually_zero_finTwo).mono hcov)

private lemma exists_notMem_periodicPts_discreteOmegaLimit_sturmian
    {β : ℕ → Fin 2} (hβ_unc : ¬ (discreteOmegaLimit (oneSidedShift (A := Fin 2)) β).Countable) :
    ∃ z ∈ discreteOmegaLimit (oneSidedShift (A := Fin 2)) β,
      z ∉ Function.periodicPts (oneSidedShift (A := Fin 2)) := by
  have hper_cnt : (Function.periodicPts (oneSidedShift (A := Fin 2))).Countable := by
    have heq : Function.periodicPts (oneSidedShift (A := Fin 2)) =
        ⋃ p : {p : ℕ // 0 < p},
          {x : ℕ → Fin 2 | Function.IsPeriodicPt (oneSidedShift (A := Fin 2)) p.1 x} := by
      ext x
      simp only [Function.mem_periodicPts, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists,
        exists_prop]
    rw [heq]
    refine Set.countable_iUnion fun p ↦ ?_
    have hfin : Finite {x : ℕ → Fin 2 |
        Function.IsPeriodicPt (oneSidedShift (A := Fin 2)) p.1 x} :=
      Finite.of_equiv (Fin p.1 → Fin 2) (oneSidedShiftPeriodicEquiv (Fin 2) p.2).symm
    exact Set.to_countable _
  by_contra! hall
  exact hβ_unc (hper_cnt.mono hall)

/-- The binary one-sided shift `(ℕ → Fin 2, Dynamics.oneSidedShift)` exhibits `ω`-chaos. -/
theorem exhibitsOmegaChaos_oneSidedShift_finTwo :
    ExhibitsOmegaChaos (oneSidedShift (A := Fin 2)) := by
  obtain ⟨W, hW_unc, _, hW_om_unc, hW_disj⟩ :=
    exists_uncountable_sturmian_disjoint_orbit_closures
  have hinj : Set.InjOn zeroPaddedPrefixSeq W := by
    intro β hβ γ hγ hEq
    by_contra hne
    have hsdiff := not_countable_sdiff_discreteOmegaLimit_zeroPaddedPrefixSeq
      (hW_om_unc β hβ) (hW_disj hβ hγ hne)
    rw [hEq, sdiff_self] at hsdiff
    exact hsdiff Set.countable_empty
  rw [exhibitsOmegaChaos_iff]
  refine ⟨zeroPaddedPrefixSeq '' W, ?_, ?_⟩
  · exact fun hc ↦ hW_unc (Set.countable_of_injective_of_countable_image hinj hc)
  · rw [isOmegaScrambled_iff]
    rintro _ ⟨β, hβ, rfl⟩ _ ⟨γ, hγ, rfl⟩ hne
    have hβγ : β ≠ γ := fun heq ↦ hne (congrArg zeroPaddedPrefixSeq heq)
    obtain ⟨z, hz_om, hz_nper⟩ :=
      exists_notMem_periodicPts_discreteOmegaLimit_sturmian (hW_om_unc β hβ)
    refine ⟨⟨fun _ ↦ 0, zero_mem_discreteOmegaLimit_zeroPaddedPrefixSeq β,
      zero_mem_discreteOmegaLimit_zeroPaddedPrefixSeq γ⟩,
      not_countable_sdiff_discreteOmegaLimit_zeroPaddedPrefixSeq
        (hW_om_unc β hβ) (hW_disj hβ hγ hβγ),
      ⟨z, discreteOmegaLimit_subset_zeroPaddedPrefixSeq β hz_om, hz_nper⟩⟩

/-- The binary one-sided shift `(ℕ → Fin 2, Dynamics.oneSidedShift)` exhibits dense `ω`-chaos. -/
theorem exhibitsDenseOmegaChaos_oneSidedShift_finTwo :
    ExhibitsDenseOmegaChaos (oneSidedShift (A := Fin 2)) :=
  exhibitsDenseOmegaChaos_oneSidedShift_of_exhibitsOmegaChaos
    exhibitsOmegaChaos_oneSidedShift_finTwo

/-- Under `Papers.arxiv_2305_16168.finTwoRealMetricSpace` and
`Papers.arxiv_2305_16168.numberShiftMetricSpace (Fin 2)`, the binary one-sided shift
`(ℕ → Fin 2, Dynamics.oneSidedShift)` simultaneously forms a surjective dynamical system, is
locally distance expanding, satisfies infinite orbit specification, and exhibits both dense and
global `ω`-chaos. -/
theorem exhibitsDenseOmegaChaos_oneSidedShift_finTwo_numberShift :
    let _ : MetricSpace (Fin 2) := finTwoRealMetricSpace
    let _ : MetricSpace (ℕ → Fin 2) := numberShiftMetricSpace (Fin 2)
    IsSurjectiveDynamicalSystem (ℕ → Fin 2) (oneSidedShift (A := Fin 2)) ∧
      IsLocallyExpanding (oneSidedShift (A := Fin 2)) ∧
      HasInfiniteOrbitSpecification (oneSidedShift (A := Fin 2)) ∧
      ExhibitsDenseOmegaChaos (oneSidedShift (A := Fin 2)) ∧
      ExhibitsOmegaChaos (oneSidedShift (A := Fin 2)) := by
  let _ : MetricSpace (Fin 2) := finTwoRealMetricSpace
  let _ : MetricSpace (ℕ → Fin 2) := numberShiftMetricSpace (Fin 2)
  exact ⟨isSurjectiveDynamicalSystem_oneSidedShift_numberShift (Fin 2),
    isLocallyExpanding_iff.mpr
      ⟨1, 3 / 2, isLocallyExpandingWith_oneSidedShift_finTwo_numberShift⟩,
    hasInfiniteOrbitSpecification_oneSidedShift_finTwo_numberShift,
    exhibitsDenseOmegaChaos_oneSidedShift_finTwo,
    exhibitsOmegaChaos_oneSidedShift_finTwo⟩

end BinaryShiftDenseOmegaChaos

end Papers.arxiv_2305_16168
