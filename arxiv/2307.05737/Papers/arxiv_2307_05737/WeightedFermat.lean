module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "D'Alembert-Lagrange
   principle for point masses yields a system of weighted balancing unit vectors in the three
   dimensional Euclidean Space", arXiv:2307.05737 (v1), https://arxiv.org/abs/2307.05737v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2307_05737.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# The Weighted Fermat Problem and Characterization of Solutions

This module formalizes the weighted Fermat-Torricelli optimization problem and its existence,
uniqueness, exterior-point, and weighted-balancing characterization in real inner product spaces
and specifically in `EuclideanSpace ℝ (Fin 3)`, proved entirely under standard Lean axioms.

## Main declarations

* `IsWeightedFermatPoint`, `isWeightedFermatPoint_def`, `isWeightedFermatPoint_iff`:
  global minimizer of `pulleyPotential s b A`.
* `strictConvexOn_pulleyPotential`: strict convexity of `pulleyPotential s b A` for positive
  weights and non-collinear anchor points.
* `exists_isWeightedFermatPoint`, `existsUnique_isWeightedFermatPoint`: existence and uniqueness
  of the weighted Fermat point in finite-dimensional real inner product spaces.
* `weightedFermatPoint_not_mem`, `weightedFermatPoint_not_mem_and_balancing`: under the
  dominance inequality `b i < ‖∑ j ∈ s.erase i, b j • unitVec (A j) (A i)‖`, any weighted Fermat
  point avoids all anchor points `A i` and satisfies the weighted balancing condition
  `∑ i ∈ s, b i • unitVec A₀ (A i) = 0`.
* `pulleyPotential_subgradient_le`, `isWeightedFermatPoint_iff_sum_smul_unitVec_eq_zero_of_ne`:
  global supporting inequality and full equivalence between weighted Fermat minimality and
  weighted balancing away from anchor points.
* `pulleyPotential_R3_eq`, `weightedFermat_R3_char`, `regularTetrahedron_weightedFermat_witness`:
  coordinate formula, specialization to non-coplanar points in `EuclideanSpace ℝ (Fin 3)`, and
  a concrete regular-tetrahedron witness showing joint satisfiability of all hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2307.05737v1`), Section 1:
  - Problem 1: `IsWeightedFermatPoint`,
    `pulleyPotential_R3_eq`.
  - Lemma 1, Part (I) and Part (II)(a)-(b):
    `existsUnique_isWeightedFermatPoint`, `weightedFermatPoint_not_mem_and_balancing`,
    `weightedFermat_R3_char`.

## Formalization Notes

None. The standing positivity `∀ i ∈ s, 0 < b i` of physical weights and pairwise distinctness
`Set.InjOn A s` of the anchor points are stated explicitly as standing hypotheses.
-/

public section

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2307_05737

/-! ### 1. Definition of a Weighted Fermat Point -/

section Definition

variable {E ι : Type*} [NormedAddCommGroup E]

/-- A point `A₀` is a weighted Fermat point for anchor points `A` indexed by `s` with weights `b`
if it globally minimizes the pulley potential `pulleyPotential s b A`. -/
@[nolint defsWithUnderscore]
def IsWeightedFermatPoint (s : Finset ι) (b : ι → ℝ) (A : ι → E) (A₀ : E) : Prop :=
  IsMinOn (pulleyPotential s b A) Set.univ A₀

/-- Definitional unfolding of `IsWeightedFermatPoint`. -/
theorem isWeightedFermatPoint_def (s : Finset ι) (b : ι → ℝ) (A : ι → E) (A₀ : E) :
    IsWeightedFermatPoint s b A A₀ ↔ IsMinOn (pulleyPotential s b A) Set.univ A₀ := by
  rw [IsWeightedFermatPoint]

/-- A point `A₀` is a weighted Fermat point if and only if its pulley potential is at most the
pulley potential at every other point `x`. -/
@[simp]
theorem isWeightedFermatPoint_iff (s : Finset ι) (b : ι → ℝ) (A : ι → E) (A₀ : E) :
    IsWeightedFermatPoint s b A A₀ ↔
      ∀ x : E, pulleyPotential s b A A₀ ≤ pulleyPotential s b A x := by
  simp [isWeightedFermatPoint_def, isMinOn_univ_iff]

end Definition

/-! ### 2. Strict Convexity from Positive Weights and Non-Collinearity -/

section StrictConvexity

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A non-collinear finite image is nonempty. -/
theorem nonempty_of_not_collinear {s : Finset ι} {A : ι → E}
    (hnc : ¬ Collinear ℝ (A '' (s : Set ι))) : s.Nonempty := by
  by_contra hs
  rw [Finset.not_nonempty_iff_eq_empty] at hs
  subst hs
  simp [collinear_empty] at hnc

/-- Strict triangle inequality for a point `z` not lying on the affine line through distinct points
`x` and `y`. -/
theorem strict_norm_comb_of_not_mem_affineSpan {x y z : E} (hxy : x ≠ y)
    (hz : z ∉ affineSpan ℝ ({x, y} : Set E)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    ‖(a • x + b • y) - z‖ < a * ‖x - z‖ + b * ‖y - z‖ := by
  have hcomb : (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  have hle : ‖a • (x - z) + b • (y - z)‖ ≤ a * ‖x - z‖ + b * ‖y - z‖ := by
    calc ‖a • (x - z) + b • (y - z)‖
        ≤ ‖a • (x - z)‖ + ‖b • (y - z)‖ := norm_add_le _ _
      _ = a * ‖x - z‖ + b * ‖y - z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  rw [hcomb]
  refine lt_of_le_of_ne hle fun heq ↦ hz ?_
  have heq' : ‖a • (x - z) + b • (y - z)‖ = ‖a • (x - z)‖ + ‖b • (y - z)‖ := by
    rw [heq, norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have hcol := norm_add_eq_iff_real.mp heq'
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
    smul_smul, smul_smul] at hcol
  have hmul : (a * b) • (‖y - z‖ • (x - z)) = (a * b) • (‖x - z‖ • (y - z)) := by
    rw [smul_smul, smul_smul]
    convert hcol using 2 <;> ring
  have hvec : ‖y - z‖ • (x - z) = ‖x - z‖ • (y - z) :=
    smul_right_injective E (mul_pos ha hb).ne' hmul
  have hxz : x ≠ z := fun h ↦ hz (h ▸ subset_affineSpan ℝ _ (by simp))
  have hnx : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have hne_norm : ‖x - z‖ ≠ ‖y - z‖ := by
    intro hnorm
    rw [← hnorm] at hvec
    have hsub := smul_right_injective E hnx.ne' hvec
    exact hxy (sub_left_injective hsub)
  set d : ℝ := ‖x - z‖ - ‖y - z‖
  have hd : d ≠ 0 := sub_ne_zero.mpr hne_norm
  set t : ℝ := ‖x - z‖ / d
  have hline : z = t • (y -ᵥ x) +ᵥ x := by
    apply smul_right_injective E hd
    dsimp only
    have h1 : d • (t • (y -ᵥ x) +ᵥ x) = ‖x - z‖ • (y - x) + d • x := by
      rw [vsub_eq_sub, vadd_eq_add, smul_add, smul_smul, mul_div_cancel₀ _ hd]
    have h2 : d • z = ‖x - z‖ • y - ‖y - z‖ • x := by
      have hvec' : ‖y - z‖ • x - ‖y - z‖ • z = ‖x - z‖ • y - ‖x - z‖ • z := by
        simpa only [smul_sub] using hvec
      have h0 : (‖x - z‖ • z - ‖y - z‖ • z) - (‖x - z‖ • y - ‖y - z‖ • x) = 0 := by
        calc (‖x - z‖ • z - ‖y - z‖ • z) - (‖x - z‖ • y - ‖y - z‖ • x)
            = (‖y - z‖ • x - ‖y - z‖ • z) - (‖x - z‖ • y - ‖x - z‖ • z) := by abel
          _ = 0 := sub_eq_zero.mpr hvec'
      rw [sub_smul]
      exact sub_eq_zero.mp h0
    rw [h1, h2, smul_sub]
    dsimp only [d]
    rw [sub_smul]
    abel
  rw [hline]
  exact vadd_left_mem_affineSpan_pair.mpr ⟨t, rfl⟩

/-- If `A '' s` is not collinear, then no affine line through `x` and `y` contains all `A i` for
`i ∈ s`. -/
theorem exists_not_mem_affineSpan_of_not_collinear {s : Finset ι} {A : ι → E}
    (hnc : ¬ Collinear ℝ (A '' (s : Set ι))) (x y : E) :
    ∃ i ∈ s, A i ∉ affineSpan ℝ ({x, y} : Set E) := by
  by_contra h
  push Not at h
  have hsub : A '' (s : Set ι) ⊆ (affineSpan ℝ ({x, y} : Set E) : Set E) := by
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  have hspan : affineSpan ℝ (A '' (s : Set ι)) ≤ affineSpan ℝ ({x, y} : Set E) :=
    affineSpan_le.mpr hsub
  have hdir : vectorSpan ℝ (A '' (s : Set ι)) ≤ vectorSpan ℝ ({x, y} : Set E) := by
    rw [← direction_affineSpan, ← direction_affineSpan]
    exact AffineSubspace.direction_le hspan
  have hcol : Collinear ℝ (A '' (s : Set ι)) :=
    (Submodule.rank_mono hdir).trans (collinear_pair ℝ x y)
  exact hnc hcol

/-- For positive weights and non-collinear anchor points, `pulleyPotential s b A` is strictly
convex on all of `E`. -/
theorem strictConvexOn_pulleyPotential {s : Finset ι} {b : ι → ℝ} {A : ι → E}
    (hb : ∀ i ∈ s, 0 < b i) (hnc : ¬ Collinear ℝ (A '' (s : Set ι))) :
    StrictConvexOn ℝ Set.univ (pulleyPotential s b A) := by
  refine ⟨convex_univ, fun x _ y _ hxy a₀ b₀ ha₀ hb₀ hab ↦ ?_⟩
  simp only [pulleyPotential_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  obtain ⟨i₀, hi₀, hi₀_not⟩ := exists_not_mem_affineSpan_of_not_collinear hnc x y
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · have hcomb : (a₀ • x + b₀ • y) - A i = a₀ • (x - A i) + b₀ • (y - A i) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    have htri : ‖(a₀ • x + b₀ • y) - A i‖ ≤ a₀ * ‖x - A i‖ + b₀ * ‖y - A i‖ := by
      rw [hcomb]
      calc ‖a₀ • (x - A i) + b₀ • (y - A i)‖
          ≤ ‖a₀ • (x - A i)‖ + ‖b₀ • (y - A i)‖ := norm_add_le _ _
        _ = a₀ * ‖x - A i‖ + b₀ * ‖y - A i‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₀.le, Real.norm_of_nonneg hb₀.le]
    calc b i * ‖(a₀ • x + b₀ • y) - A i‖
        ≤ b i * (a₀ * ‖x - A i‖ + b₀ * ‖y - A i‖) :=
          mul_le_mul_of_nonneg_left htri (hb i hi).le
      _ = a₀ * (b i * ‖x - A i‖) + b₀ * (b i * ‖y - A i‖) := by ring
  · have hstrict := strict_norm_comb_of_not_mem_affineSpan hxy hi₀_not ha₀ hb₀ hab
    calc b i₀ * ‖(a₀ • x + b₀ • y) - A i₀‖
        < b i₀ * (a₀ * ‖x - A i₀‖ + b₀ * ‖y - A i₀‖) :=
          mul_lt_mul_of_pos_left hstrict (hb i₀ hi₀)
      _ = a₀ * (b i₀ * ‖x - A i₀‖) + b₀ * (b i₀ * ‖y - A i₀‖) := by ring

end StrictConvexity

/-! ### 3. Existence and Uniqueness of the Weighted Fermat Point -/

section ExistenceUniqueness

/-- Existence of a weighted Fermat point in any finite-dimensional real normed space when `s` is
nonempty and all weights are strictly positive. -/
theorem exists_isWeightedFermatPoint {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Finset ι} {b : ι → ℝ} {A : ι → E} (hs : s.Nonempty)
    (hb : ∀ i ∈ s, 0 < b i) :
    ∃ A₀ : E, IsWeightedFermatPoint s b A A₀ := by
  obtain ⟨i₀, hi₀⟩ := hs
  set M : ℝ := pulleyPotential s b A (A i₀)
  set R : ℝ := M / b i₀
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    rw [pulleyPotential_def]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hb i hi).le (norm_nonneg _)
  have hbi₀_pos : 0 < b i₀ := hb i₀ hi₀
  have hR_nonneg : 0 ≤ R := div_nonneg hM_nonneg hbi₀_pos.le
  set K : Set E := Metric.closedBall (A i₀) R
  have hAi₀_mem : A i₀ ∈ K := Metric.mem_closedBall_self hR_nonneg
  have hK_compact : IsCompact K := isCompact_closedBall (A i₀) R
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ :=
    hK_compact.exists_isMinOn ⟨A i₀, hAi₀_mem⟩ (continuous_pulleyPotential s b A).continuousOn
  refine ⟨A₀, (isWeightedFermatPoint_iff s b A A₀).mpr fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact hA₀_min hx
  · have hdist : R < ‖x - A i₀‖ := by
      have hx' : R < dist x (A i₀) := not_le.mp (by simpa [K, Metric.mem_closedBall] using hx)
      rwa [dist_eq_norm] at hx'
    have hmul : M < b i₀ * ‖x - A i₀‖ := by
      calc M = b i₀ * R := (mul_div_cancel₀ M hbi₀_pos.ne').symm
        _ < b i₀ * ‖x - A i₀‖ := mul_lt_mul_of_pos_left hdist hbi₀_pos
    have hsingle : b i₀ * ‖x - A i₀‖ ≤ pulleyPotential s b A x := by
      rw [pulleyPotential_def]
      exact Finset.single_le_sum (f := fun i ↦ b i * ‖x - A i‖)
        (fun i hi ↦ mul_nonneg (hb i hi).le (norm_nonneg _)) hi₀
    have hleM : pulleyPotential s b A A₀ ≤ M := hA₀_min hAi₀_mem
    exact hleM.trans (hmul.le.trans hsingle)

/-- Existence and uniqueness of the weighted Fermat point in a finite-dimensional real inner
product space for positive weights and non-collinear anchor points. -/
theorem existsUnique_isWeightedFermatPoint {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {s : Finset ι} {b : ι → ℝ} {A : ι → E}
    (hb : ∀ i ∈ s, 0 < b i) (hnc : ¬ Collinear ℝ (A '' (s : Set ι))) :
    ∃! A₀ : E, IsWeightedFermatPoint s b A A₀ := by
  obtain ⟨A₀, hA₀⟩ := exists_isWeightedFermatPoint (A := A) (nonempty_of_not_collinear hnc) hb
  refine ⟨A₀, hA₀, fun A₁ hA₁ ↦ ?_⟩
  have hsc := strictConvexOn_pulleyPotential hb hnc
  exact hsc.eq_of_isMinOn ((isWeightedFermatPoint_def _ _ _ _).mp hA₁)
    ((isWeightedFermatPoint_def _ _ _ _).mp hA₀) (Set.mem_univ A₁) (Set.mem_univ A₀)

end ExistenceUniqueness

/-! ### 4. Exteriority, Balancing Characterization, and Converse -/

section Characterization

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under nonnegative weights, pairwise distinct anchor points, and the dominance inequality
`b i < ‖∑ j ∈ s.erase i, b j • unitVec (A j) (A i)‖` at every `i ∈ s`, no weighted Fermat point
can coincide with any anchor point `A i`. -/
theorem weightedFermatPoint_not_mem [DecidableEq ι] {s : Finset ι} {b : ι → ℝ} {A : ι → E}
    {A₀ : E} (hb : ∀ i ∈ s, 0 ≤ b i) (hinj : Set.InjOn A (s : Set ι))
    (hdom : ∀ i ∈ s, b i < ‖∑ j ∈ s.erase i, b j • unitVec (A j) (A i)‖)
    (hmin : IsWeightedFermatPoint s b A A₀) :
    ∀ i ∈ s, A₀ ≠ A i := by
  intro i hi hEq
  subst hEq
  set v : E := ∑ j ∈ s.erase i, b j • unitVec (A j) (A i)
  have hv_gt : b i < ‖v‖ := hdom i hi
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_lt (hb i hi) hv_gt
  set γ : ℝ → E := fun t ↦ A i + t • (-v)
  have hγ : HasDerivAt γ (-v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (-v)).const_add (A i)
  have hγ0 : γ 0 = A i := by simp [γ]
  set h : ℝ → ℝ := fun t ↦ ∑ j ∈ s.erase i, b j * ‖γ t - A j‖
  have hh_deriv : HasDerivAt h (∑ j ∈ s.erase i, b j * ⟪unitVec (A j) (A i), -v⟫) 0 := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
    have hj_ne : j ≠ i := Finset.ne_of_mem_erase hj
    have hAi_ne_Aj : A i ≠ A j := fun h' ↦ hj_ne (hinj hj_mem hi h'.symm)
    have hnorm : HasFDerivAt (fun y : E ↦ ‖y - A j‖) (innerSL ℝ (-unitVec (A i) (A j))) (γ 0) := by
      rw [hγ0]
      exact hasFDerivAt_norm_sub hAi_ne_Aj
    have hcomp := hnorm.comp_hasDerivAt (0 : ℝ) hγ
    have hcomp' : HasDerivAt (fun t : ℝ ↦ ‖γ t - A j‖) ⟪unitVec (A j) (A i), -v⟫ 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply, ← unitVec_swap (A i) (A j)] using hcomp
    exact hcomp'.const_mul (b j)
  have hval : ∑ j ∈ s.erase i, b j * ⟪unitVec (A j) (A i), -v⟫ = -(‖v‖ ^ 2) := by
    calc ∑ j ∈ s.erase i, b j * ⟪unitVec (A j) (A i), -v⟫
        = ∑ j ∈ s.erase i, ⟪b j • unitVec (A j) (A i), -v⟫ := by
            refine Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪v, -v⟫ := (sum_inner _ _ _).symm
      _ = -⟪v, v⟫ := inner_neg_right _ _
      _ = -(‖v‖ ^ 2) := by rw [real_inner_self_eq_norm_sq]
  rw [hval] at hh_deriv
  have htend : Tendsto (slope h 0) (𝓝[>] (0 : ℝ)) (𝓝 (-(‖v‖ ^ 2))) :=
    (hasDerivAt_iff_tendsto_slope.mp hh_deriv).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  have hlt_bound : -(‖v‖ ^ 2) < -(b i * ‖v‖) := by
    have : b i * ‖v‖ < ‖v‖ ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right hv_gt hv_pos
    linarith
  have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope h 0 t < -(b i * ‖v‖) :=
    htend.eventually (gt_mem_nhds hlt_bound)
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  obtain ⟨t, ht_lt, ht_pos⟩ := (hev_lt.and hev_pos).exists
  have hslope_eq : slope h 0 t = (h t - h 0) / t := by
    rw [slope_def_field, sub_zero]
  rw [hslope_eq, div_lt_iff₀ ht_pos] at ht_lt
  have hg_t : pulleyPotential s b A (γ t) = b i * (t * ‖v‖) + h t := by
    rw [pulleyPotential_def, ← Finset.add_sum_erase s _ hi]
    congr 1
    have hdiff : γ t - A i = t • (-v) := by
      dsimp only [γ]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_neg]
  have hg_0 : pulleyPotential s b A (A i) = h 0 := by
    rw [pulleyPotential_def, ← Finset.add_sum_erase s _ hi]
    simp only [sub_self, norm_zero, mul_zero, zero_add, h, hγ0]
  have hlt : pulleyPotential s b A (γ t) < pulleyPotential s b A (A i) := by
    rw [hg_t, hg_0]
    linarith
  exact not_lt_of_ge ((isWeightedFermatPoint_iff s b A (A i)).mp hmin (γ t)) hlt

/-- Any weighted Fermat point avoiding all anchor points satisfies D'Alembert-Lagrange static
equilibrium. -/
theorem isDALEquilibrium_of_isWeightedFermatPoint {s : Finset ι} {b : ι → ℝ} {A : ι → E}
    {A₀ : E} (hsep : ∀ i ∈ s, A₀ ≠ A i) (hmin : IsWeightedFermatPoint s b A A₀) :
    IsDALEquilibrium s b A A₀ := by
  have hloc : IsLocalMin (pulleyPotential s b A) A₀ :=
    ((isWeightedFermatPoint_def s b A A₀).mp hmin).isLocalMin Filter.univ_mem
  rw [isDALEquilibrium_def]
  refine ⟨(hasFDerivAt_pulleyPotential hsep).differentiableAt, fun ξ ↦ ?_⟩
  rw [hloc.fderiv_eq_zero]
  rfl

/-- Any weighted Fermat point avoiding all anchor points satisfies the weighted balancing condition
`∑ i ∈ s, b i • unitVec A₀ (A i) = 0`. -/
theorem sum_smul_unitVec_eq_zero_of_isWeightedFermatPoint {s : Finset ι} {b : ι → ℝ} {A : ι → E}
    {A₀ : E} (hsep : ∀ i ∈ s, A₀ ≠ A i) (hmin : IsWeightedFermatPoint s b A A₀) :
    ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 :=
  sum_smul_unitVec_eq_zero_of_isDALEquilibrium hsep
    (isDALEquilibrium_of_isWeightedFermatPoint hsep hmin)

/-- Under nonnegative weights, pairwise distinct anchor points, and the dominance inequality at
each anchor, any weighted Fermat point avoids every anchor and satisfies the weighted balancing
condition. -/
theorem weightedFermatPoint_not_mem_and_balancing [DecidableEq ι] {s : Finset ι} {b : ι → ℝ}
    {A : ι → E} {A₀ : E} (hb : ∀ i ∈ s, 0 ≤ b i) (hinj : Set.InjOn A (s : Set ι))
    (hdom : ∀ i ∈ s, b i < ‖∑ j ∈ s.erase i, b j • unitVec (A j) (A i)‖)
    (hmin : IsWeightedFermatPoint s b A A₀) :
    (∀ i ∈ s, A₀ ≠ A i) ∧ ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 := by
  have hsep := weightedFermatPoint_not_mem hb hinj hdom hmin
  exact ⟨hsep, sum_smul_unitVec_eq_zero_of_isWeightedFermatPoint hsep hmin⟩

/-- Global supporting (subgradient) inequality for `pulleyPotential` at any point `A₀` avoiding
all anchor points, for nonnegative weights. -/
theorem pulleyPotential_subgradient_le {s : Finset ι} {b : ι → ℝ} {A : ι → E} {A₀ : E}
    (hb : ∀ i ∈ s, 0 ≤ b i) (hsep : ∀ i ∈ s, A₀ ≠ A i) (x : E) :
    pulleyPotential s b A A₀ - ⟪∑ i ∈ s, b i • unitVec A₀ (A i), x - A₀⟫ ≤
      pulleyPotential s b A x := by
  rw [pulleyPotential_def, pulleyPotential_def, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [real_inner_smul_left, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hb i hi)
  have hne : A i ≠ A₀ := (hsep i hi).symm
  have hnorm_pos : 0 < ‖A i - A₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hself : ⟪unitVec A₀ (A i), A i - A₀⟫ = ‖A₀ - A i‖ := by
    rw [unitVec_def, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul, norm_sub_rev]
  have hsplit : A i - x = (A i - A₀) - (x - A₀) := by abel
  have hcs : ⟪unitVec A₀ (A i), A i - x⟫ ≤ ‖x - A i‖ := by
    calc ⟪unitVec A₀ (A i), A i - x⟫
        ≤ ‖unitVec A₀ (A i)‖ * ‖A i - x‖ := real_inner_le_norm _ _
      _ = 1 * ‖A i - x‖ := by rw [norm_unitVec hne]
      _ = ‖x - A i‖ := by rw [one_mul, norm_sub_rev]
  rw [hsplit, inner_sub_right, hself] at hcs
  exact hcs

/-- Away from the anchor points, for nonnegative weights, `A₀` is a weighted Fermat point if and
only if the weighted balancing condition `∑ i ∈ s, b i • unitVec A₀ (A i) = 0` holds. -/
theorem isWeightedFermatPoint_iff_sum_smul_unitVec_eq_zero_of_ne {s : Finset ι} {b : ι → ℝ}
    {A : ι → E} {A₀ : E} (hb : ∀ i ∈ s, 0 ≤ b i) (hsep : ∀ i ∈ s, A₀ ≠ A i) :
    IsWeightedFermatPoint s b A A₀ ↔ ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 := by
  constructor
  · exact sum_smul_unitVec_eq_zero_of_isWeightedFermatPoint hsep
  · intro hsum
    rw [isWeightedFermatPoint_iff]
    intro x
    have hsub := pulleyPotential_subgradient_le hb hsep x
    rw [hsum, inner_zero_left, sub_zero] at hsub
    exact hsub

end Characterization

/-! ### 5. Specialization to `EuclideanSpace ℝ (Fin 3)` and Non-Vacuity Witness -/

section EuclideanR3

/-- Explicit coordinate formula for `pulleyPotential` in three-dimensional Euclidean space. -/
theorem pulleyPotential_R3_eq {m : ℕ} (b : Fin m → ℝ)
    (A : Fin m → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    pulleyPotential Finset.univ b A x =
      ∑ i : Fin m, b i * √((x 0 - A i 0) ^ 2 + (x 1 - A i 1) ^ 2 + (x 2 - A i 2) ^ 2) := by
  rw [pulleyPotential_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Existence, uniqueness, and balancing characterization for the weighted Fermat problem with
non-coplanar anchor points and positive weights in `EuclideanSpace ℝ (Fin 3)`. -/
theorem weightedFermat_R3_char {m : ℕ} {b : Fin m → ℝ}
    {A : Fin m → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ i : Fin m, 0 < b i)
    (hnc : ¬ Coplanar ℝ (Set.range A)) :
    (∃! A₀ : EuclideanSpace ℝ (Fin 3), IsWeightedFermatPoint Finset.univ b A A₀) ∧
    (Function.Injective A →
      (∀ i : Fin m, b i < ‖∑ j ∈ Finset.univ.erase i, b j • unitVec (A j) (A i)‖) →
      ∀ A₀ : EuclideanSpace ℝ (Fin 3), IsWeightedFermatPoint Finset.univ b A A₀ →
        (∀ i : Fin m, A₀ ≠ A i) ∧ ∑ i : Fin m, b i • unitVec A₀ (A i) = 0) := by
  have hnc_col : ¬ Collinear ℝ (A '' ((Finset.univ : Finset (Fin m)) : Set (Fin m))) := by
    rw [Finset.coe_univ, Set.image_univ]
    exact fun hcol ↦ hnc hcol.coplanar
  refine ⟨existsUnique_isWeightedFermatPoint (fun i _ ↦ hb i) hnc_col, ?_⟩
  intro hinj hdom A₀ hmin
  have hres := weightedFermatPoint_not_mem_and_balancing (fun i _ ↦ (hb i).le)
    (fun i _ j _ h ↦ hinj h) (fun i _ ↦ hdom i) hmin
  exact ⟨fun i ↦ hres.1 i (Finset.mem_univ i), hres.2⟩

/-- Vertices of a regular tetrahedron centered at the origin in `ℝ³`:
`(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, and `(-1, -1, 1)`. -/
@[nolint defsWithUnderscore]
def regularTetrahedronVertex : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[1, 1, 1]
  | 1 => !₂[1, -1, -1]
  | 2 => !₂[-1, 1, -1]
  | 3 => !₂[-1, -1, 1]

/-- Evaluation of `regularTetrahedronVertex` at index `0`. -/
@[simp]
theorem regularTetrahedronVertex_zero :
    regularTetrahedronVertex 0 = !₂[(1 : ℝ), 1, 1] := by
  rw [regularTetrahedronVertex]

/-- Evaluation of `regularTetrahedronVertex` at index `1`. -/
@[simp]
theorem regularTetrahedronVertex_one :
    regularTetrahedronVertex 1 = !₂[(1 : ℝ), -1, -1] := by
  rw [regularTetrahedronVertex]

/-- Evaluation of `regularTetrahedronVertex` at index `2`. -/
@[simp]
theorem regularTetrahedronVertex_two :
    regularTetrahedronVertex 2 = !₂[(-1 : ℝ), 1, -1] := by
  rw [regularTetrahedronVertex]

/-- Evaluation of `regularTetrahedronVertex` at index `3`. -/
@[simp]
theorem regularTetrahedronVertex_three :
    regularTetrahedronVertex 3 = !₂[(-1 : ℝ), -1, 1] := by
  rw [regularTetrahedronVertex]

private theorem regularTetrahedronVertex_sum :
    ∑ i : Fin 4, regularTetrahedronVertex i = 0 := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_four]

private theorem regularTetrahedronVertex_norm (i : Fin 4) :
    ‖regularTetrahedronVertex i‖ = √3 := by
  fin_cases i <;>
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three] <;>
    norm_num

private theorem regularTetrahedronVertex_dist {i j : Fin 4} (hij : i ≠ j) :
    ‖regularTetrahedronVertex i - regularTetrahedronVertex j‖ = √8 := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num)

private theorem regularTetrahedronVertex_injective :
    Function.Injective regularTetrahedronVertex := by
  intro i j h
  by_contra hij
  have hnorm := regularTetrahedronVertex_dist hij
  rw [h, sub_self, norm_zero] at hnorm
  have hpos : (0 : ℝ) < √8 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem regularTetrahedronVertex_not_coplanar :
    ¬ Coplanar ℝ (Set.range regularTetrahedronVertex) := by
  intro hcop
  have htop : vectorSpan ℝ (Set.range regularTetrahedronVertex) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hv1 : regularTetrahedronVertex 0 -ᵥ regularTetrahedronVertex 1 ∈
        vectorSpan ℝ (Set.range regularTetrahedronVertex) :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self 0) (Set.mem_range_self 1)
    have hv2 : regularTetrahedronVertex 0 -ᵥ regularTetrahedronVertex 2 ∈
        vectorSpan ℝ (Set.range regularTetrahedronVertex) :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self 0) (Set.mem_range_self 2)
    have hv3 : regularTetrahedronVertex 0 -ᵥ regularTetrahedronVertex 3 ∈
        vectorSpan ℝ (Set.range regularTetrahedronVertex) :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self 0) (Set.mem_range_self 3)
    set c1 : ℝ := (-x 0 + x 1 + x 2) / 4
    set c2 : ℝ := (x 0 - x 1 + x 2) / 4
    set c3 : ℝ := (x 0 + x 1 - x 2) / 4
    have hx : x = c1 • (regularTetrahedronVertex 0 -ᵥ regularTetrahedronVertex 1) +
        c2 • (regularTetrahedronVertex 0 -ᵥ regularTetrahedronVertex 2) +
        c3 • (regularTetrahedronVertex 0 -ᵥ regularTetrahedronVertex 3) := by
      ext k
      fin_cases k <;> simp [c1, c2, c3] <;> ring
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ c1 hv1) (Submodule.smul_mem _ c2 hv2))
      (Submodule.smul_mem _ c3 hv3)
  have hfin : Module.finrank ℝ (vectorSpan ℝ (Set.range regularTetrahedronVertex)) ≤ 2 :=
    hcop.finrank_le_two
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin
  omega

/-- Concrete non-vacuity witness on the regular tetrahedron in `EuclideanSpace ℝ (Fin 3)` with
unit weights: the vertices are non-coplanar, pairwise distinct, satisfy the dominance inequality,
the origin `0` is the unique weighted Fermat point, and the unit vectors from `0` balance to `0`.
-/
theorem regularTetrahedron_weightedFermat_witness :
    let A := regularTetrahedronVertex
    let b : Fin 4 → ℝ := fun _ ↦ 1
    (∀ i : Fin 4, 0 < b i) ∧
    ¬ Coplanar ℝ (Set.range A) ∧
    Function.Injective A ∧
    (∀ i : Fin 4, b i < ‖∑ j ∈ Finset.univ.erase i, b j • unitVec (A j) (A i)‖) ∧
    IsWeightedFermatPoint Finset.univ b A 0 ∧
    (∀ A₀ : EuclideanSpace ℝ (Fin 3), IsWeightedFermatPoint Finset.univ b A A₀ → A₀ = 0) ∧
    ∑ i : Fin 4, b i • unitVec 0 (A i) = 0 := by
  intro A b
  have hb : ∀ i : Fin 4, 0 < b i := fun _ ↦ zero_lt_one
  have hnc : ¬ Coplanar ℝ (Set.range A) := regularTetrahedronVertex_not_coplanar
  have hinj : Function.Injective A := regularTetrahedronVertex_injective
  have hsep0 : ∀ i : Fin 4, (0 : EuclideanSpace ℝ (Fin 3)) ≠ A i := by
    intro i h0
    have hnorm : ‖A i‖ = √3 := regularTetrahedronVertex_norm i
    rw [← h0, norm_zero] at hnorm
    have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hbal : ∑ i : Fin 4, b i • unitVec 0 (A i) = 0 := by
    calc ∑ i : Fin 4, b i • unitVec 0 (A i)
        = ∑ i : Fin 4, (√3)⁻¹ • A i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [A, b]
            simp only [one_smul, unitVec_def, sub_zero, regularTetrahedronVertex_norm]
      _ = (√3)⁻¹ • ∑ i : Fin 4, A i := (Finset.smul_sum).symm
      _ = 0 := by
            dsimp only [A]
            rw [regularTetrahedronVertex_sum, smul_zero]
  have hmin0 : IsWeightedFermatPoint Finset.univ b A 0 :=
    (isWeightedFermatPoint_iff_sum_smul_unitVec_eq_zero_of_ne
      (fun i _ ↦ (hb i).le) (fun i _ ↦ hsep0 i)).mpr hbal
  have huniq : ∀ A₀ : EuclideanSpace ℝ (Fin 3),
      IsWeightedFermatPoint Finset.univ b A A₀ → A₀ = 0 := by
    obtain ⟨A₁, _, hA₁_uniq⟩ := (weightedFermat_R3_char hb hnc).1
    intro A₀ hA₀
    rw [hA₁_uniq A₀ hA₀, hA₁_uniq 0 hmin0]
  have hdom : ∀ i : Fin 4, b i < ‖∑ j ∈ Finset.univ.erase i, b j • unitVec (A j) (A i)‖ := by
    intro i
    have hsum_diff : ∑ j ∈ Finset.univ.erase i, (A i - A j) = (4 : ℝ) • A i := by
      have hsum_erase : ∑ j ∈ Finset.univ.erase i, A j = -A i := by
        have htot : ∑ j : Fin 4, A j = 0 := regularTetrahedronVertex_sum
        rw [← Finset.add_sum_erase Finset.univ A (Finset.mem_univ i)] at htot
        exact eq_neg_of_add_eq_zero_right htot
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, hsum_erase, sub_neg_eq_add]
      norm_num
      module
    have hvec : ∑ j ∈ Finset.univ.erase i, b j • unitVec (A j) (A i) =
        ((√8)⁻¹ * 4) • A i := by
      calc ∑ j ∈ Finset.univ.erase i, b j • unitVec (A j) (A i)
          = ∑ j ∈ Finset.univ.erase i, (√8)⁻¹ • (A i - A j) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
              dsimp only [A, b]
              simp only [one_smul, unitVec_def, regularTetrahedronVertex_dist hij]
        _ = (√8)⁻¹ • ∑ j ∈ Finset.univ.erase i, (A i - A j) := (Finset.smul_sum).symm
        _ = (√8)⁻¹ • ((4 : ℝ) • A i) := by rw [hsum_diff]
        _ = ((√8)⁻¹ * 4) • A i := smul_smul _ _ _
    rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖A i‖ = √3 := regularTetrahedronVertex_norm i
    rw [hnorm]
    have h8_pos : (0 : ℝ) < √8 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (1 : ℝ) ^ 2 < ((√8)⁻¹ * 4 * √3) ^ 2 := by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [sq_nonneg ((√8)⁻¹ * 4 * √3 - 1), mul_pos (inv_pos.mpr h8_pos)
      (Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num))]
  exact ⟨hb, hnc, hinj, hdom, hmin0, huniq, hbal⟩

end EuclideanR3

end Papers.arxiv_2307_05737

end
