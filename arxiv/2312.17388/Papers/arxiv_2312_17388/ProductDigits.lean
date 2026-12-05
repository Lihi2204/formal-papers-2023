module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo González Robert, Mumtaz Hussain,
   Nikita Shulga, Hiroki Takahasi, "Restricted slowly growing digits for infinite iterated
   function systems", arXiv:2312.17388, https://arxiv.org/abs/2312.17388. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2312_17388.Examples

import Papers.arxiv_2312_17388.InfiniteIFS
import Papers.arxiv_2312_17388.OneDigit
import Papers.arxiv_2312_17388.ProductReduction

/-!
# Exact Hausdorff Dimension of Weighted Product Digit Sets and Classical Consequences

This module establishes the main Hausdorff dimension theorem for weighted multi-digit product sets
`Dynamics.weightedProductDigitSet` in `ξ`-regular infinite iterated function systems satisfying the
Bounded Distortion Property, derives explicit specializations to consecutive and
arithmetic-progression digit products, deduces Takahasi's continued-fraction theorem together with
the Hirst–Wang–Wu and Good theorems, and certifies joint hypothesis non-vacuity across all four
canonical systems in the paper.

## Main declarations

- **Weighted multi-digit product theorem**:
  `Dynamics.dimH_weightedProductDigitSet`,
  `Dynamics.dimH_weightedProductDigitSet_eq_dimH_slowlyGrowing`,
  `Dynamics.dimH_weightedProductDigitSet_and_slowlyGrowing`.
- **Explicit product specializations**:
  `Dynamics.dimH_consecutiveProductDigitSet`,
  `Dynamics.dimH_arithProgProductDigitSet`.
- **Continued-fraction theorems**:
  `Dynamics.dimH_hirstSet_slowlyGrowing`,
  `Dynamics.dimH_hirstSet_le`,
  `Dynamics.dimH_hirstSet`,
  `Dynamics.dimH_hirstSet_univ`.
- **Intended-domain joint non-vacuity witnesses**:
  `Dynamics.rcfIFS_log_growth_witness`,
  `Dynamics.lurothIFS_log_growth_witness`,
  `Dynamics.quadGaussIFS_log_growth_witness`,
  `Dynamics.convergenceExponent_dyadicGLS`,
  `Dynamics.dyadicGLS_growth_witness`,
  `Dynamics.rcfIFS_weighted_nontrivial_threshold_witness`.

## Source correspondence

In `main.tex`:
- Section 1, lines 525–527 (Good's 1941 theorem): `Dynamics.dimH_hirstSet_univ`.
- Section 1, lines 558–560 (Hirst's upper bound and Wang–Wu's theorem):
  `Dynamics.dimH_hirstSet_le`, `Dynamics.dimH_hirstSet`.
- Section 1, lines 577–584 (Takahasi's continued-fraction theorem `\label{thm:Takahasi}`):
  `Dynamics.dimH_hirstSet_slowlyGrowing`.
- Section 1.2, lines 726–731 and Section 3.2, lines 1402–1500:
  `Dynamics.dimH_weightedProductDigitSet`,
  `Dynamics.dimH_weightedProductDigitSet_eq_dimH_slowlyGrowing`,
  `Dynamics.dimH_weightedProductDigitSet_and_slowlyGrowing`.
- Section 1.2, lines 739–747 (consecutive and arithmetic-progression specializations):
  `Dynamics.dimH_consecutiveProductDigitSet`, `Dynamics.dimH_arithProgProductDigitSet`.
- Section 1.3, lines 788–977 (benchmark instantiations on RCF, Lüroth, Quadratic Gauss, and
  dyadic GLS): `Dynamics.rcfIFS_log_growth_witness`, `Dynamics.lurothIFS_log_growth_witness`,
  `Dynamics.quadGaussIFS_log_growth_witness`, `Dynamics.convergenceExponent_dyadicGLS`,
  `Dynamics.dyadicGLS_growth_witness`, `Dynamics.rcfIFS_weighted_nontrivial_threshold_witness`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped ENNReal

namespace Dynamics

/-! ### Section 1: Weighted Multi-Digit Product Main Theorem -/

section WeightedProductTheorems

/-- Exact Hausdorff dimension of weighted multi-digit product sets: for every `ξ`-regular iIFS `f`
on `[0, 1]` satisfying the Bounded Distortion Property, every infinite subset `D ⊆ ℕ+`, every
positive exponent vector `t : Fin m → ℝ`, every index family `g : Fin m → ℕ+ → ℕ+`, and every
threshold `φ : ℕ+ → ℝ` diverging to `∞` with `productThreshold D t ≤ φ n`,
`dimH (weightedProductDigitSet f D φ t g) = ENNReal.ofReal (convergenceExponent D ξ)`. -/
theorem dimH_weightedProductDigitSet {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] [IsBoundedDistortionIFS f]
    {D : Set ℕ+} (hD : D.Infinite) {m : ℕ+} {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} (ht : ∀ i : Fin m, 0 < t i)
    (g : Fin m → ℕ+ → ℕ+)
    (hφ_ge : ∀ n : ℕ+, productThreshold D t ≤ φ n)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    dimH (weightedProductDigitSet f D φ t g) = ENNReal.ofReal (convergenceExponent D ξ) := by
  obtain ⟨ζ, hζ_ge, hζ_lim, hζ_sub⟩ :=
    exists_slowlyGrowing_subset_weightedProductDigitSet f D ht g hφ_ge hφ_lim
  exact le_antisymm
    ((dimH_mono (weightedProductDigitSet_subset_divergentDigitSet f D φ t g)).trans
      (dimH_divergentDigitSet_le D))
    ((le_dimH_slowlyGrowingDigitSet hD hζ_ge hζ_lim).trans (dimH_mono hζ_sub))

/-- Equality of Hausdorff dimensions between the weighted multi-digit product set
`weightedProductDigitSet f D φ t g` and the single-digit slowly growing set
`slowlyGrowingDigitSet f D φ` under `productThreshold D t ≤ φ n` and `φ n → ∞`. -/
theorem dimH_weightedProductDigitSet_eq_dimH_slowlyGrowing {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] [IsBoundedDistortionIFS f]
    {D : Set ℕ+} (hD : D.Infinite) {m : ℕ+} {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} (ht : ∀ i : Fin m, 0 < t i)
    (g : Fin m → ℕ+ → ℕ+)
    (hφ_ge : ∀ n : ℕ+, productThreshold D t ≤ φ n)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    dimH (weightedProductDigitSet f D φ t g) = dimH (slowlyGrowingDigitSet f D φ) := by
  have hφ_min : ∀ n : ℕ+, (minDigit D : ℝ) ≤ φ n :=
    fun n ↦ (minDigit_le_productThreshold D t).trans (hφ_ge n)
  exact (dimH_weightedProductDigitSet (f := f) (ξ := ξ) hD ht g hφ_ge hφ_lim).trans
    (dimH_slowlyGrowingDigitSet (f := f) (ξ := ξ) hD hφ_min hφ_lim).symm

/-- Combined Hausdorff dimension identity for weighted multi-digit product sets and single-digit
slowly growing sets:
`dimH (weightedProductDigitSet f D φ t g) = dimH (slowlyGrowingDigitSet f D φ)` and
`dimH (slowlyGrowingDigitSet f D φ) = ENNReal.ofReal (convergenceExponent D ξ)`. -/
theorem dimH_weightedProductDigitSet_and_slowlyGrowing {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] [IsBoundedDistortionIFS f]
    {D : Set ℕ+} (hD : D.Infinite) {m : ℕ+} {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} (ht : ∀ i : Fin m, 0 < t i)
    (g : Fin m → ℕ+ → ℕ+)
    (hφ_ge : ∀ n : ℕ+, productThreshold D t ≤ φ n)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    dimH (weightedProductDigitSet f D φ t g) = dimH (slowlyGrowingDigitSet f D φ) ∧
      dimH (slowlyGrowingDigitSet f D φ) = ENNReal.ofReal (convergenceExponent D ξ) := by
  have hφ_min : ∀ n : ℕ+, (minDigit D : ℝ) ≤ φ n :=
    fun n ↦ (minDigit_le_productThreshold D t).trans (hφ_ge n)
  have hs := dimH_slowlyGrowingDigitSet (f := f) (ξ := ξ) hD hφ_min hφ_lim
  exact ⟨(dimH_weightedProductDigitSet (f := f) (ξ := ξ) hD ht g hφ_ge hφ_lim).trans hs.symm, hs⟩

end WeightedProductTheorems

/-! ### Section 2: Explicit Specializations to Consecutive and Arithmetic-Progression Digits -/

section ProductSpecializations

/-- Exact Hausdorff dimension of the set of points in `divergentDigitSet f D` whose products of `m`
consecutive digits `a_{n + 1}(x) ⋯ a_{n + m}(x)` grow at most as fast as `φ(n)`, whenever
`(minDigit D : ℝ) ^ (m : ℕ) ≤ φ n` and `φ n → ∞`. -/
theorem dimH_consecutiveProductDigitSet {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] [IsBoundedDistortionIFS f]
    {D : Set ℕ+} (hD : D.Infinite) {m : ℕ+} {φ : ℕ+ → ℝ}
    (hφ_ge : ∀ n : ℕ+, (minDigit D : ℝ) ^ (m : ℕ) ≤ φ n)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    dimH {x ∈ divergentDigitSet f D |
      ∀ n : ℕ+, (∏ i : Fin m, (ifsDigit f x (n + ⟨i.1 + 1, Nat.succ_pos i.1⟩) : ℝ)) ≤ φ n} =
        ENNReal.ofReal (convergenceExponent D ξ) := by
  let t : Fin m → ℝ := fun _ ↦ 1
  let g : Fin m → ℕ+ → ℕ+ := fun i n ↦ n + ⟨i.1 + 1, Nat.succ_pos i.1⟩
  have hset :
      {x ∈ divergentDigitSet f D |
        ∀ n : ℕ+, (∏ i : Fin m, (ifsDigit f x (n + ⟨i.1 + 1, Nat.succ_pos i.1⟩) : ℝ)) ≤ φ n} =
        weightedProductDigitSet f D φ t g := by
    ext x
    simp [mem_weightedProductDigitSet_iff, t, g, Real.rpow_one]
  rw [hset]
  refine dimH_weightedProductDigitSet (f := f) (ξ := ξ) hD (fun _ ↦ zero_lt_one) g (fun n ↦ ?_)
    hφ_lim
  simpa only [t, productThreshold_const_one] using hφ_ge n

/-- Exact Hausdorff dimension of the set of points in `divergentDigitSet f D` whose products of `m`
digits along arithmetic progressions `a_n(x) ⋯ a_{n m}(x)` grow at most as fast as `φ(n)`,
whenever `(minDigit D : ℝ) ^ (m : ℕ) ≤ φ n` and `φ n → ∞`. -/
theorem dimH_arithProgProductDigitSet {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ}
    [IsXiRegularIFS f ξ] [IsBoundedDistortionIFS f]
    {D : Set ℕ+} (hD : D.Infinite) {m : ℕ+} {φ : ℕ+ → ℝ}
    (hφ_ge : ∀ n : ℕ+, (minDigit D : ℝ) ^ (m : ℕ) ≤ φ n)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    dimH {x ∈ divergentDigitSet f D |
      ∀ n : ℕ+, (∏ i : Fin m, (ifsDigit f x (n * ⟨i.1 + 1, Nat.succ_pos i.1⟩) : ℝ)) ≤ φ n} =
        ENNReal.ofReal (convergenceExponent D ξ) := by
  let t : Fin m → ℝ := fun _ ↦ 1
  let g : Fin m → ℕ+ → ℕ+ := fun i n ↦ n * ⟨i.1 + 1, Nat.succ_pos i.1⟩
  have hset :
      {x ∈ divergentDigitSet f D |
        ∀ n : ℕ+, (∏ i : Fin m, (ifsDigit f x (n * ⟨i.1 + 1, Nat.succ_pos i.1⟩) : ℝ)) ≤ φ n} =
        weightedProductDigitSet f D φ t g := by
    ext x
    simp [mem_weightedProductDigitSet_iff, t, g, Real.rpow_one]
  rw [hset]
  refine dimH_weightedProductDigitSet (f := f) (ξ := ξ) hD (fun _ ↦ zero_lt_one) g (fun n ↦ ?_)
    hφ_lim
  simpa only [t, productThreshold_const_one] using hφ_ge n

end ProductSpecializations

/-! ### Section 3: Takahasi's Continued-Fraction Theorem and Classical Corollaries -/

section ContinuedFractionTheorems

/-- Takahasi's continued-fraction theorem: for every infinite subset `D ⊆ ℕ+` and every function
`φ : ℕ+ → ℝ` satisfying `(minDigit D : ℝ) ≤ φ n` and `φ n → ∞`, the set of points in
`hirstSet D` whose regular continued-fraction partial quotients satisfy `aₙ(x) ≤ φ(n)` for all
`n ∈ ℕ+` has Hausdorff dimension `ENNReal.ofReal (hirstExponent D / 2)`. -/
theorem dimH_hirstSet_slowlyGrowing {D : Set ℕ+} (hD : D.Infinite) {φ : ℕ+ → ℝ}
    (hφ_ge : ∀ n : ℕ+, (minDigit D : ℝ) ≤ φ n)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    dimH {x ∈ hirstSet D | ∀ n : ℕ+, (GenContFract.cfDigit x (n : ℕ) : ℝ) ≤ φ n} =
      ENNReal.ofReal (hirstExponent D / 2) := by
  rw [hirstSlowlyGrowingSet_eq_slowlyGrowingDigitSet_rcfIFS,
    dimH_slowlyGrowingDigitSet (f := rcfIFS) (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ))
      hD hφ_ge hφ_lim,
    convergenceExponent_pow_eq_hirstExponent_div zero_lt_two]

/-- Hirst's continued-fraction Hausdorff dimension upper bound: for every subset `D ⊆ ℕ+`,
`dimH (hirstSet D) ≤ ENNReal.ofReal (hirstExponent D / 2)`. -/
theorem dimH_hirstSet_le (D : Set ℕ+) :
    dimH (hirstSet D) ≤ ENNReal.ofReal (hirstExponent D / 2) := by
  rw [hirstSet_eq_divergentDigitSet_rcfIFS,
    ← convergenceExponent_pow_eq_hirstExponent_div (D := D) zero_lt_two]
  exact dimH_divergentDigitSet_le (f := rcfIFS) (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ)) D

/-- Exact Hausdorff dimension of Hirst's set (Wang–Wu theorem): for every infinite subset `D ⊆ ℕ+`,
`dimH (hirstSet D) = ENNReal.ofReal (hirstExponent D / 2)`. -/
theorem dimH_hirstSet {D : Set ℕ+} (hD : D.Infinite) :
    dimH (hirstSet D) = ENNReal.ofReal (hirstExponent D / 2) := by
  rw [hirstSet_eq_divergentDigitSet_rcfIFS,
    dimH_divergentDigitSet (f := rcfIFS) (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ)) hD,
    convergenceExponent_pow_eq_hirstExponent_div zero_lt_two]

/-- Good's continued-fraction theorem: the set of irrational numbers in `(0, 1)` whose partial
quotients tend to `∞` has Hausdorff dimension `1 / 2`. -/
theorem dimH_hirstSet_univ : dimH (hirstSet Set.univ) = 1 / 2 := by
  rw [dimH_hirstSet Set.infinite_univ, hirstExponent_univ]
  simp

end ContinuedFractionTheorems

/-! ### Section 4: Intended-Domain Joint Non-Vacuity and Benchmark Witnesses -/

section BenchmarkWitnesses

private lemma tendsto_pnat_coe_atTop :
    Filter.Tendsto (fun n : ℕ+ ↦ (n : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨⟨max 1 ⌈B⌉₊, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 ⌈B⌉₊)⟩, fun n hn ↦ ?_⟩
  have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
  have h2 : (⌈B⌉₊ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_trans (le_max_right 1 ⌈B⌉₊) hn)
  exact h1.trans h2

private lemma one_le_one_add_log_pnat (n : ℕ+) : 1 ≤ 1 + Real.log (n : ℝ) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (one_le : (1 : ℕ+) ≤ n)
  linarith [Real.log_nonneg hn]

private lemma tendsto_one_add_log_pnat :
    Filter.Tendsto (fun n : ℕ+ ↦ 1 + Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp tendsto_pnat_coe_atTop)

/-- Joint non-vacuity and benchmark evaluation on regular continued fractions (`rcfIFS`, a
nonlinear `2`-decaying system with contraction `m = 2`) under logarithmic digit growth
`φ(n) = 1 + log n`: Takahasi's continued-fraction set, the single-digit slowly growing set, and
the `m = 2` consecutive weighted-product set all have Hausdorff dimension `1 / 2`, and the
corresponding continued-fraction set is nonempty. -/
theorem rcfIFS_log_growth_witness :
    dimH {x ∈ hirstSet Set.univ |
        ∀ n : ℕ+, (GenContFract.cfDigit x (n : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ)} = 1 / 2 ∧
      dimH (slowlyGrowingDigitSet rcfIFS Set.univ (fun n ↦ 1 + Real.log (n : ℝ))) = 1 / 2 ∧
      dimH (weightedProductDigitSet rcfIFS Set.univ (fun n ↦ 1 + Real.log (n : ℝ))
        (fun _ : Fin (2 : ℕ+) ↦ 1) (fun i n ↦ n + ⟨i.1 + 1, Nat.succ_pos i.1⟩)) = 1 / 2 ∧
      {x ∈ hirstSet Set.univ |
        ∀ n : ℕ+, (GenContFract.cfDigit x (n : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ)}.Nonempty := by
  have hge_min : ∀ n : ℕ+, (minDigit Set.univ : ℝ) ≤ 1 + Real.log (n : ℝ) := fun n ↦ by
    simpa only [minDigit_univ, PNat.one_coe, Nat.cast_one] using one_le_one_add_log_pnat n
  have hge_prod :
      ∀ n : ℕ+, productThreshold Set.univ (fun _ : Fin (2 : ℕ+) ↦ (1 : ℝ)) ≤
        1 + Real.log (n : ℝ) := fun n ↦ by
    simpa only [productThreshold_const_one, minDigit_univ, PNat.one_coe, Nat.cast_one, one_pow]
      using one_le_one_add_log_pnat n
  have h1 :
      dimH {x ∈ hirstSet Set.univ |
        ∀ n : ℕ+, (GenContFract.cfDigit x (n : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ)} = 1 / 2 := by
    rw [dimH_hirstSet_slowlyGrowing Set.infinite_univ hge_min tendsto_one_add_log_pnat,
      hirstExponent_univ]
    simp
  have h2 :
      dimH (slowlyGrowingDigitSet rcfIFS Set.univ (fun n ↦ 1 + Real.log (n : ℝ))) = 1 / 2 := by
    rw [dimH_slowlyGrowingDigitSet (f := rcfIFS) (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ))
      Set.infinite_univ hge_min tendsto_one_add_log_pnat,
      convergenceExponent_pow_eq_hirstExponent_div zero_lt_two, hirstExponent_univ]
    simp
  have h3 :
      dimH (weightedProductDigitSet rcfIFS Set.univ (fun n ↦ 1 + Real.log (n : ℝ))
        (fun _ : Fin (2 : ℕ+) ↦ 1) (fun i n ↦ n + ⟨i.1 + 1, Nat.succ_pos i.1⟩)) = 1 / 2 := by
    rw [dimH_weightedProductDigitSet (f := rcfIFS) (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ))
      (m := (2 : ℕ+)) Set.infinite_univ (fun _ ↦ zero_lt_one)
      (fun i n ↦ n + ⟨i.1 + 1, Nat.succ_pos i.1⟩) hge_prod tendsto_one_add_log_pnat,
      convergenceExponent_pow_eq_hirstExponent_div zero_lt_two, hirstExponent_univ]
    simp
  have hne :
      {x ∈ hirstSet Set.univ |
        ∀ n : ℕ+, (GenContFract.cfDigit x (n : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ)}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, dimH_empty] at h1
    have h1' := congrArg ENNReal.toReal h1
    norm_num at h1'
  exact ⟨h1, h2, h3, hne⟩

/-- Benchmark evaluation on Lüroth expansions (`lurothIFS`, a `2`-decaying iIFS with contraction
`m = 1`): under logarithmic growth `φ(n) = 1 + log n`, the single-digit slowly growing set on
`Set.univ` has Hausdorff dimension `1 / 2`. -/
theorem lurothIFS_log_growth_witness :
    dimH (slowlyGrowingDigitSet lurothIFS Set.univ (fun n ↦ 1 + Real.log (n : ℝ))) = 1 / 2 := by
  have hge : ∀ n : ℕ+, (minDigit Set.univ : ℝ) ≤ 1 + Real.log (n : ℝ) := fun n ↦ by
    simpa only [minDigit_univ, PNat.one_coe, Nat.cast_one] using one_le_one_add_log_pnat n
  rw [dimH_slowlyGrowingDigitSet (f := lurothIFS) (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ))
    Set.infinite_univ hge tendsto_one_add_log_pnat,
    convergenceExponent_pow_eq_hirstExponent_div zero_lt_two, hirstExponent_univ]
  simp

/-- Benchmark evaluation on the Quadratic Gauss map (`quadGaussIFS`, a nonlinear `3`-decaying iIFS
with contraction `m = 2`): under logarithmic growth `φ(n) = 1 + log n`, the single-digit slowly
growing set on `Set.univ` has Hausdorff dimension `1 / 3`. -/
theorem quadGaussIFS_log_growth_witness :
    dimH (slowlyGrowingDigitSet quadGaussIFS Set.univ (fun n ↦ 1 + Real.log (n : ℝ))) = 1 / 3 := by
  have hge : ∀ n : ℕ+, (minDigit Set.univ : ℝ) ≤ 1 + Real.log (n : ℝ) := fun n ↦ by
    simpa only [minDigit_univ, PNat.one_coe, Nat.cast_one] using one_le_one_add_log_pnat n
  rw [dimH_slowlyGrowingDigitSet (f := quadGaussIFS) (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (3 : ℝ))
    Set.infinite_univ hge tendsto_one_add_log_pnat,
    convergenceExponent_pow_eq_hirstExponent_div (by norm_num : (0 : ℝ) < 3), hirstExponent_univ]
  simp

/-- For the dyadic Generalised Lüroth Series weights `ξₙ = 1 / (dyadicGLSR n - dyadicGLSL n) = 2ⁿ`,
the convergence exponent on `Set.univ` vanishes: `convergenceExponent Set.univ ξ = 0`. -/
theorem convergenceExponent_dyadicGLS :
    convergenceExponent Set.univ (fun n : ℕ+ ↦ 1 / (dyadicGLSR n - dyadicGLSL n)) = 0 := by
  let ξ : ℕ+ → ℝ := fun n ↦ 1 / (dyadicGLSR n - dyadicGLSL n)
  refine le_antisymm ?_ (convergenceExponent_nonneg Set.univ ξ)
  refine le_of_forall_pos_le_add fun s hs ↦ ?_
  rw [zero_add]
  refine convergenceExponent_le_of_summable hs.le ?_
  have hgeom : Summable fun k : ℕ ↦ ((1 / (2 : ℝ) ^ s) : ℝ) ^ k :=
    summable_geometric_of_lt_one (by positivity)
      (div_lt_one (Real.rpow_pos_of_pos zero_lt_two s) |>.mpr
        (Real.one_lt_rpow one_lt_two hs))
  have hpnat : Summable fun n : ℕ+ ↦ 1 / (ξ n) ^ s := by
    have hnat : Summable fun n : ℕ+ ↦ ((1 / (2 : ℝ) ^ s) : ℝ) ^ (n : ℕ) :=
      hgeom.comp_injective PNat.coe_injective
    refine hnat.congr fun n ↦ ?_
    have hxi : ξ n = (2 : ℝ) ^ (n : ℕ) := by
      simp only [ξ, dyadicGLSR_sub_dyadicGLSL, one_div_pow, one_div_one_div]
    rw [hxi, ← Real.rpow_natCast (2 : ℝ) (n : ℕ), ← Real.rpow_mul zero_le_two,
      mul_comm ((n : ℕ) : ℝ) s, Real.rpow_mul zero_le_two, Real.rpow_natCast,
      one_div_pow]
  exact hpnat.comp_injective Subtype.coe_injective

/-- Joint non-vacuity and exact `0`-dimensional witness on the exponential, non-`d`-decaying
dyadic Generalised Lüroth Series `glsIFS dyadicGLSL dyadicGLSR ε`: for every orientation sequence
`ε : ℕ+ → ℕ`, the slowly growing digit set with linear bound `φ(n) = n` on `Set.univ` has
Hausdorff dimension `0` and is nonempty (witnessed by
`ifsProj (glsIFS dyadicGLSL dyadicGLSR ε) id`). -/
theorem dyadicGLS_growth_witness (ε : ℕ+ → ℕ) :
    dimH (slowlyGrowingDigitSet (glsIFS dyadicGLSL dyadicGLSR ε) Set.univ
        (fun n : ℕ+ ↦ (n : ℝ))) = 0 ∧
      (slowlyGrowingDigitSet (glsIFS dyadicGLSL dyadicGLSR ε) Set.univ
        (fun n : ℕ+ ↦ (n : ℝ))).Nonempty := by
  let f := glsIFS dyadicGLSL dyadicGLSR ε
  have hge : ∀ n : ℕ+, (minDigit Set.univ : ℝ) ≤ (n : ℝ) := fun n ↦ by
    rw [minDigit_univ, PNat.one_coe, Nat.cast_one]
    exact_mod_cast (one_le : (1 : ℕ+) ≤ n)
  have hdim :
      dimH (slowlyGrowingDigitSet f Set.univ (fun n : ℕ+ ↦ (n : ℝ))) = 0 := by
    rw [dimH_slowlyGrowingDigitSet (f := f) (ξ := fun n : ℕ+ ↦ 1 / (dyadicGLSR n - dyadicGLSL n))
      Set.infinite_univ hge tendsto_pnat_coe_atTop,
      convergenceExponent_dyadicGLS, ENNReal.ofReal_zero]
  have hmem :
      ifsProj f id ∈ slowlyGrowingDigitSet f Set.univ (fun n : ℕ+ ↦ (n : ℝ)) :=
    (IsInfiniteIFS.mem_slowlyGrowingDigitSet_iff_exists (f := f)).mpr
      ⟨id, fun _ ↦ trivial, Filter.tendsto_id, fun _ ↦ le_rfl, rfl⟩
  exact ⟨hdim, ⟨ifsProj f id, hmem⟩⟩

/-- Joint non-vacuity witness with proper digit set `D = {n : ℕ+ | 2 ≤ n}` (`minDigit D = 2`)
and heterogeneous exponents `t = (1, 2)` (giving nontrivial `productThreshold D t = 16 > 2`) on
regular continued fractions `rcfIFS` under shifted logarithmic growth `φ(n) = 16 + log n`. -/
theorem rcfIFS_weighted_nontrivial_threshold_witness :
    let D : Set ℕ+ := {n : ℕ+ | 2 ≤ n}
    let t : Fin (2 : ℕ+) → ℝ := fun i ↦ (i.1 : ℝ) + 1
    let φ : ℕ+ → ℝ := fun n ↦ 16 + Real.log (n : ℝ)
    let g : Fin (2 : ℕ+) → ℕ+ → ℕ+ := fun i n ↦ n * ⟨i.1 + 1, Nat.succ_pos i.1⟩
    minDigit D = 2 ∧
      productThreshold D t = 16 ∧
      dimH (weightedProductDigitSet rcfIFS D φ t g) = 1 / 2 ∧
      (weightedProductDigitSet rcfIFS D φ t g).Nonempty := by
  intro D t φ g
  have hD_inf : D.Infinite := by
    have hdiff : Set.univ \ ({1} : Set ℕ+) = D := by
      ext n
      simp only [D, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
        Set.mem_ofPred_eq]
      constructor <;> intro hn
      · have hn1 : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.coe_inj.mp h)
        have hn0 : 0 < (n : ℕ) := n.pos
        change 2 ≤ (n : ℕ)
        omega
      · intro h1
        have hval : (n : ℕ) = 1 := congrArg (fun p : ℕ+ ↦ (p : ℕ)) h1
        have h2 : 2 ≤ (n : ℕ) := hn
        omega
    exact hdiff ▸ Set.infinite_univ.sdiff (Set.finite_singleton 1)
  have hmin : minDigit D = 2 :=
    (minDigit_eq_iff hD_inf.nonempty).mpr ⟨(le_rfl : (2 : ℕ+) ≤ 2), fun _ hd ↦ hd⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty t = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · have hi : i.1 ≤ 1 := Nat.lt_succ_iff.mp i.2
      have hi_real : (i.1 : ℝ) ≤ 1 := by exact_mod_cast hi
      dsimp only [t]
      linarith
    · have hge2 : (2 : ℝ) ≤ t ⟨1, by decide⟩ := by
        dsimp only [t]
        norm_num
      exact hge2.trans (Finset.le_sup' t (Finset.mem_univ (⟨1, by decide⟩ : Fin (2 : ℕ+))))
  have hthresh : productThreshold D t = 16 := by
    rw [productThreshold_def, hsup, hmin]
    norm_num
  have hge : ∀ n : ℕ+, productThreshold D t ≤ φ n := fun n ↦ by
    rw [hthresh]
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (one_le : (1 : ℕ+) ≤ n)
    dsimp only [φ]
    linarith [Real.log_nonneg hn]
  have hlim : Filter.Tendsto φ Filter.atTop Filter.atTop := by
    simpa [φ] using
      tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp tendsto_pnat_coe_atTop)
  have ht_pos : ∀ i : Fin (2 : ℕ+), 0 < t i := fun i ↦ by
    dsimp only [t]; positivity
  have hexp : hirstExponent D = 1 := by
    refine le_antisymm (hirstExponent_le_one D) ?_
    have hsum2 : Summable fun n : D ↦ ((n.1 : ℕ) : ℝ) ^ (-(4 : ℝ)) := by
      have hxi := (IsXiRegularIFS.summable_one_div_xi_rpow (f := rcfIFS)
        (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ)) zero_lt_one).comp_injective
        (Subtype.coe_injective : Function.Injective fun n : D ↦ n.1)
      refine hxi.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      have hnn : (0 : ℝ) ≤ ((n.1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [one_div, ← Real.rpow_mul hnn, ← Real.rpow_neg hnn]
      norm_num
    have hne : {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ ((n.1 : ℕ) : ℝ) ^ (-s)}.Nonempty :=
      ⟨4, by norm_num, hsum2⟩
    rw [← hirstExponent_univ, hirstExponent_def, hirstExponent_def]
    refine le_csInf hne fun s ⟨hs0, hsumD⟩ ↦ csInf_le (bddBelow_hirstExponentSet Set.univ) ⟨hs0, ?_⟩
    classical
    refine summable_of_sum_le (fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (c := 1 + ∑' n : D, ((n.1 : ℕ) : ℝ) ^ (-s)) fun F ↦ ?_
    let FD : Finset (Set.univ : Set ℕ+) := F.filter fun n ↦ n.1 ∈ D
    let F1 : Finset (Set.univ : Set ℕ+) := F.filter fun n ↦ n.1 ∉ D
    have hsplit : ∑ n ∈ F, ((n.1 : ℕ) : ℝ) ^ (-s) =
        (∑ n ∈ FD, ((n.1 : ℕ) : ℝ) ^ (-s)) + ∑ n ∈ F1, ((n.1 : ℕ) : ℝ) ^ (-s) :=
      (Finset.sum_filter_add_sum_filter_not F (fun n : (Set.univ : Set ℕ+) ↦ n.1 ∈ D)
        fun n ↦ ((n.1 : ℕ) : ℝ) ^ (-s)).symm
    have hF1_le : ∑ n ∈ F1, ((n.1 : ℕ) : ℝ) ^ (-s) ≤ 1 := by
      have hsub1 : F1 ⊆ ({⟨1, trivial⟩} : Finset (Set.univ : Set ℕ+)) := by
        intro n hn
        have hnotD : n.1 ∉ D := (Finset.mem_filter.mp hn).2
        have hn1 : n.1 = 1 := by
          by_contra hne1
          have hne_nat : (n.1 : ℕ) ≠ 1 := fun h ↦ hne1 (PNat.coe_inj.mp h)
          have hpos : 0 < (n.1 : ℕ) := n.1.pos
          exact hnotD (show 2 ≤ (n.1 : ℕ) by omega)
        exact Finset.mem_singleton.mpr (Subtype.ext hn1)
      calc
        ∑ n ∈ F1, ((n.1 : ℕ) : ℝ) ^ (-s)
          ≤ ∑ n ∈ ({⟨1, trivial⟩} : Finset (Set.univ : Set ℕ+)), ((n.1 : ℕ) : ℝ) ^ (-s) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦
              Real.rpow_nonneg (Nat.cast_nonneg _) _
        _ = 1 := by simp
    have hFD_le : ∑ n ∈ FD, ((n.1 : ℕ) : ℝ) ^ (-s) ≤ ∑' n : D, ((n.1 : ℕ) : ℝ) ^ (-s) := by
      let emb : FD → D := fun n ↦ ⟨n.1.1, (Finset.mem_filter.mp n.2).2⟩
      have hinj : Function.Injective emb := fun a b h ↦
        Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      have heq : ∑ n ∈ FD, ((n.1 : ℕ) : ℝ) ^ (-s) =
          ∑ n ∈ Finset.univ.image emb, ((n.1 : ℕ) : ℝ) ^ (-s) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), ← Finset.sum_coe_sort FD]
      rw [heq]
      exact hsumD.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have hdim : dimH (weightedProductDigitSet rcfIFS D φ t g) = 1 / 2 := by
    rw [dimH_weightedProductDigitSet (f := rcfIFS) (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (2 : ℝ))
      hD_inf ht_pos g hge hlim,
      convergenceExponent_pow_eq_hirstExponent_div zero_lt_two, hexp]
    simp
  have hne : (weightedProductDigitSet rcfIFS D φ t g).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, dimH_empty] at hdim
    have hdim' := congrArg ENNReal.toReal hdim
    norm_num at hdim'
  exact ⟨hmin, hthresh, hdim, hne⟩

end BenchmarkWitnesses

end Dynamics
