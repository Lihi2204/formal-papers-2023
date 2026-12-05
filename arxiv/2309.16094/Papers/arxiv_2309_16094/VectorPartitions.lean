module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import PaperLib.Combinatorics.Enumerative.VectorPartition.VectorPartition
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Vector Partitions, Ray Bijections, and Disjoint Two-Ray Decompositions

This module formalizes the foundational 1D and multivariate vector-partition machinery for
Geoffrey B. Campbell's *Visible Point Vector Partition Identities for Hyperpyramid Lattices*
(`arXiv:2309.16094`) in Lean with standard Lean axioms:

- Section 1 (`\eqref{21.20i}`) and Section 2 (`\eqref{21.28i}`/`\eqref{21.29i}`): formal and
  complex analytic Euler products for unrestricted and distinct integer partitions (`1D`).
- Section 2 (`\eqref{21.24i}`--`\eqref{21.26i}`, `2D`/`3D`/`4D` single-line rays, and two-line
  disjoint counts): multiset vector partitions `VectorPartition S v`, finiteness and bridge to
  `Combinatorics.vectorPartitionCount`, canonical ray bijections to `Nat.Partition`, ray generating
  series substitutions, disjoint union splitting equivalences, and closed-form 2-line counts for
  `2D` unrestricted, `2D` distinct, and `3D` unrestricted rays.

Upper VPV identities (`\eqref{21.27i}`) are in `Papers/arxiv_2309_16094/UpperVPV.lean`, two-line
generating series and `z ≤ 15` tables are in `Papers/arxiv_2309_16094/TwoLineGrids.lean`, and
repaired Section 1 binomial products (`\eqref{21.21i}`--`\eqref{21.23i}`) and Section 3 sequences
`\alpha(k)` and `\beta(k)` (`\eqref{21.05}`--`\eqref{21.06}`) are in
`Papers/arxiv_2309_16094/SequencesAlphaBeta.lean`.

## Main declarations

- **1D unrestricted & distinct generating functions**:
  - `Papers.arxiv_2309_16094.hasProd_pnat_partitionSeries`,
    `Papers.arxiv_2309_16094.tprod_pnat_inv_one_sub_eq_tsum_partition`: formal and complex
    analytic Euler product identities for unrestricted integer partitions.
  - `Papers.arxiv_2309_16094.distinctPartitionSeries`,
    `Papers.arxiv_2309_16094.hasProd_pnat_distinctPartitionSeries`,
    `Papers.arxiv_2309_16094.tprod_pnat_one_add_eq_tsum_distinct`: formal and complex analytic
    generating functions for partitions into distinct parts.
- **Lattice vector partitions & ray bijections**:
  - `Papers.arxiv_2309_16094.VectorPartition`, `Papers.arxiv_2309_16094.raySet`,
    `Papers.arxiv_2309_16094.rayVectorPartitionEquiv`,
    `Papers.arxiv_2309_16094.rayVectorPartitionDistinctEquiv`: multiset vector partitions on a
    cone `S ⊆ ℕ^D`, bridge to `Combinatorics.vectorPartitionCount`, and 2D/3D/4D single-line ray
    partition bijections to `Nat.Partition (gcd ...)`.
  - `Papers.arxiv_2309_16094.rayPartitionSeries`,
    `Papers.arxiv_2309_16094.rayDistinctSeries`,
    `Papers.arxiv_2309_16094.line2D_complex_tprod`,
    `Papers.arxiv_2309_16094.line3D_complex_tprod`,
    `Papers.arxiv_2309_16094.line4D_complex_tprod`: formal substitution formulas and complex
    analytic infinite-product identities along single lattice rays.
  - `Papers.arxiv_2309_16094.vectorPartitionUnionEquiv`,
    `Papers.arxiv_2309_16094.vectorPartitionDistinctUnionEquiv`,
    `Papers.arxiv_2309_16094.natCard_twoLine2D`,
    `Papers.arxiv_2309_16094.natCard_twoLine2D_distinct`,
    `Papers.arxiv_2309_16094.natCard_twoLine3D`: disjoint union splitting equivalences and
    exact 2-line counts for `2D` unrestricted, `2D` distinct, and `3D` unrestricted rays.

## Source correspondence

- Section 1 (`\eqref{21.20i}`): 1D unrestricted partition Euler product and power series.
- Section 2 (`\eqref{21.24i}`--`\eqref{21.26i}`, `\eqref{21.28i}`--`\eqref{21.29i}`, and 2-line
  `2D`/`3D` counts): single-line ray vector partitions, distinct 1D generating function, and 2-line
  counting formulas.

## Formalization Notes

- Section 2 (`\eqref{21.28i}`/`\eqref{21.29i}`): `\eqref{21.28i}` omits the `n = 0` constant term
  `1`, and `\eqref{21.29i}` writes geometric-series factors instead of `1 + (y^a z^b)^n`.
-/

public section

namespace Papers.arxiv_2309_16094

open PaperLib
open scoped BigOperators Finset PowerSeries

/-! ### Section 1: Unrestricted and Distinct 1D Generating Functions -/

section OneDimPart

section FormalOneDim

open scoped PowerSeries.WithPiTopology

/-- Generating power series $\sum_{n=0}^{\infty} \mathcal{D}(n) X^n$ for partitions into
distinct parts. -/
@[expose] noncomputable def distinctPartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (#(Nat.Partition.distincts n) : R)

/-- Definitional unfolding of `distinctPartitionSeries`. -/
theorem distinctPartitionSeries_def (R : Type*) [Semiring R] :
    distinctPartitionSeries R = PowerSeries.mk fun n ↦ (#(Nat.Partition.distincts n) : R) := rfl

/-- Coefficient extraction for `distinctPartitionSeries`. -/
@[simp, grind =]
theorem coeff_distinctPartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (distinctPartitionSeries R).coeff n = (#(Nat.Partition.distincts n) : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `distinctPartitionSeries` is `1`. -/
@[simp]
theorem constantCoeff_distinctPartitionSeries (R : Type*) [Semiring R] :
    (distinctPartitionSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_distinctPartitionSeries]
  have h0 : Nat.Partition.distincts 0 = Finset.univ := by
    ext p; simp [Nat.Partition.distincts]
  rw [h0, Finset.card_univ, Fintype.card_unique, Nat.cast_one]

/-- Positive-index Euler infinite product for `Nat.Partition.partitionSeries` in `R⟦X⟧`. -/
theorem hasProd_pnat_partitionSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] :
    HasProd (fun n : ℕ+ ↦ ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((n : ℕ) * j))
      (Nat.Partition.partitionSeries R) := by
  rw [← (Equiv.pnatEquivNat.symm).hasProd_iff]
  exact (Nat.Partition.hasProd_partitionSeries R).congr_fun fun n ↦ by simp

/-- Positive-index equality form of Euler's infinite product for `Nat.Partition.partitionSeries`. -/
theorem partitionSeries_eq_tprod_pnat (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalSemiring R] :
    Nat.Partition.partitionSeries R =
      ∏' n : ℕ+, ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((n : ℕ) * j) :=
  (hasProd_pnat_partitionSeries R).tprod_eq.symm

/-- Formal infinite product for distinct integer partitions in `R⟦X⟧`:
$\prod_{n \ge 1} (1 + X^n) = \sum_{n \ge 0} \mathcal{D}(n) X^n$. -/
theorem hasProd_pnat_distinctPartitionSeries (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    HasProd (fun n : ℕ+ ↦ (1 : R⟦X⟧) + PowerSeries.X ^ (n : ℕ))
      (distinctPartitionSeries R) := by
  have hc := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted R (m := 2) (by decide)
  have heq : (PowerSeries.mk fun n ↦ (#(Nat.Partition.countRestricted n 2) : R)) =
      distinctPartitionSeries R := by
    ext n; simp [Nat.Partition.countRestricted_two]
  rw [heq] at hc
  rw [← (Equiv.pnatEquivNat.symm).hasProd_iff]
  refine hc.congr_fun fun n ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one, mul_zero, pow_zero, mul_one]
  simp

/-- Equality form of the formal infinite product for `distinctPartitionSeries`. -/
theorem distinctPartitionSeries_eq_tprod_pnat (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] :
    distinctPartitionSeries R = ∏' n : ℕ+, ((1 : R⟦X⟧) + PowerSeries.X ^ (n : ℕ)) :=
  (hasProd_pnat_distinctPartitionSeries R).tprod_eq.symm

end FormalOneDim

/-- Complex analytic Euler infinite product indexed by `ℕ+`:
$\prod_{n=1}^{\infty} (1 - x^n)^{-1} = \sum_{n=0}^{\infty} p(n) x^n$ for $\lVert x \rVert < 1$. -/
theorem hasProd_complex_inv_one_sub_pnat_partition {x : ℂ} (hx : ‖x‖ < 1) :
    HasProd (fun n : ℕ+ ↦ (1 - x ^ (n : ℕ))⁻¹)
      (∑' n : ℕ, (Fintype.card n.Partition : ℂ) * x ^ n) := by
  have hp := Combinatorics.hasProd_complex_weightedPartitionCount
    Combinatorics.hasPolyWeightGrowth_const_one hx
  have hp' : HasProd (fun k : ℕ ↦ (1 - x ^ (k + 1))⁻¹)
      (∑' n : ℕ, (Fintype.card n.Partition : ℂ) * x ^ n) := by
    refine (hp.congr_fun fun k ↦ by simp).trans ?_
    simp [Combinatorics.weightedPartitionCount_const_one]
  rw [← (Equiv.pnatEquivNat.symm).hasProd_iff]
  exact hp'.congr_fun fun k ↦ by simp

/-- Complex analytic Euler product equality for unrestricted integer partitions (`ℕ+` form). -/
theorem tprod_pnat_inv_one_sub_eq_tsum_partition {x : ℂ} (hx : ‖x‖ < 1) :
    (∏' n : ℕ+, (1 - x ^ (n : ℕ))⁻¹) = ∑' n : ℕ, (Fintype.card n.Partition : ℂ) * x ^ n :=
  (hasProd_complex_inv_one_sub_pnat_partition hx).tprod_eq

/-- Expanded geometric-series product form of Euler's unrestricted partition identity on
$\lVert x \rVert < 1$. -/
theorem tprod_pnat_tsum_pow_eq_tsum_partition {x : ℂ} (hx : ‖x‖ < 1) :
    (∏' n : ℕ+, ∑' j : ℕ, x ^ ((n : ℕ) * j)) =
      ∑' n : ℕ, (Fintype.card n.Partition : ℂ) * x ^ n := by
  have hfun : (fun n : ℕ+ ↦ ∑' j : ℕ, x ^ ((n : ℕ) * j)) =
      fun n : ℕ+ ↦ (1 - x ^ (n : ℕ))⁻¹ := by
    ext1 n
    have hxn : ‖x ^ (n : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx n.ne_zero
    simp_rw [pow_mul]
    exact tsum_geometric_of_norm_lt_one hxn
  rw [hfun]
  exact tprod_pnat_inv_one_sub_eq_tsum_partition hx

/-- Separated constant-term form `1 + ∑' n : ℕ+, p(n) x^n` of Euler's partition identity. -/
theorem tprod_pnat_inv_one_sub_eq_one_add_tsum_pnat_partition {x : ℂ} (hx : ‖x‖ < 1) :
    (∏' n : ℕ+, (1 - x ^ (n : ℕ))⁻¹) =
      1 + ∑' n : ℕ+, (Fintype.card (n : ℕ).Partition : ℂ) * x ^ (n : ℕ) := by
  have h := Combinatorics.one_add_tsum_pnat_complex_weightedPartitionCount_eq_tprod
    Combinatorics.hasPolyWeightGrowth_const_one hx
  simp only [Combinatorics.weightedPartitionCount_const_one, pow_one] at h
  exact h.symm

private def distinctsLe (N n : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter fun p ↦ ∀ i ∈ p.parts, i ≤ N

private lemma card_distinctsLe_le (N n : ℕ) : #(distinctsLe N n) ≤ Fintype.card n.Partition := by
  calc #(distinctsLe N n) ≤ #(Finset.univ : Finset n.Partition) :=
        Finset.card_le_univ _
    _ = Fintype.card n.Partition := Finset.card_univ

private lemma distinctsLe_eq_distincts_of_le {N n : ℕ} (hn : n ≤ N) :
    distinctsLe N n = Nat.Partition.distincts n := by
  refine Finset.filter_eq_self.mpr fun p _ i hi ↦ ?_
  exact (Nat.Partition.le_of_mem_parts hi).trans hn

private lemma two_mul_sum_Icc_one (N : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 N, i = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

private lemma distinctsLe_eq_empty_of_gt {N n : ℕ} (hgt : N * (N + 1) / 2 < n) :
    distinctsLe N n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [distinctsLe, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_filter] at hp
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 N := fun i hi ↦ by
    rw [Multiset.mem_toFinset] at hi
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hi, hp.2 i hi⟩
  have hsum : n = ∑ i ∈ p.parts.toFinset, i := by
    have hps : p.parts.sum = n := p.parts_sum
    have hnodup : p.parts.toFinset.val = p.parts := hp.1.2.dedup
    rw [Finset.sum_eq_multiset_sum]
    calc n = p.parts.sum := hps.symm
      _ = p.parts.toFinset.val.sum := congrArg Multiset.sum hnodup.symm
      _ = (p.parts.toFinset.val.map id).sum := by rw [Multiset.map_id]
  have hle : ∑ i ∈ p.parts.toFinset, i ≤ ∑ i ∈ Finset.Icc 1 N, i :=
    Finset.sum_le_sum_of_subset hsub
  have htri := two_mul_sum_Icc_one N
  omega

private lemma prod_pow_eq_pow_sum_nat (t : Finset ℕ) (x : ℂ) :
    (∏ i ∈ t, x ^ i) = x ^ ∑ i ∈ t, i := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

private lemma prod_one_add_Icc_eq_tsum_distinctsLe (N : ℕ) (x : ℂ) :
    (∏ k ∈ Finset.Icc 1 N, (1 + x ^ k)) =
      ∑' n : ℕ, (#(distinctsLe N n) : ℂ) * x ^ n := by
  rw [Finset.prod_one_add]
  have hpow : ∀ t ∈ (Finset.Icc 1 N).powerset, (∏ i ∈ t, x ^ i) = x ^ ∑ i ∈ t, i :=
    fun t _ ↦ prod_pow_eq_pow_sum_nat t x
  rw [Finset.sum_congr rfl hpow]
  let M := N * (N + 1) / 2 + 1
  have htsum : (∑' n : ℕ, (#(distinctsLe N n) : ℂ) * x ^ n) =
      ∑ n ∈ Finset.range M, (#(distinctsLe N n) : ℂ) * x ^ n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [distinctsLe_eq_empty_of_gt (by omega), Finset.card_empty, Nat.cast_zero, zero_mul]
  rw [htsum]
  have hmaps : ∀ s ∈ (Finset.Icc 1 N).powerset, ∑ i ∈ s, i ∈ Finset.range M := fun s hs ↦ by
    rw [Finset.mem_powerset] at hs
    rw [Finset.mem_range]
    have hle : ∑ i ∈ s, i ≤ ∑ i ∈ Finset.Icc 1 N, i := Finset.sum_le_sum_of_subset hs
    have htri := two_mul_sum_Icc_one N
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun s ↦ x ^ ∑ i ∈ s, i)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hconst : ∀ s ∈ ((Finset.Icc 1 N).powerset).filter (fun s ↦ ∑ i ∈ s, i = n),
      x ^ (∑ i ∈ s, i) = x ^ n := fun s hs ↦ by
    rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 2
  refine Finset.card_bij (fun s hs ↦ ⟨s.val, fun {i} hi ↦ ?_, ?_⟩)
    (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_) (fun p hp ↦ ?_)
  · exact (Finset.mem_Icc.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hi)).1
  · calc s.val.sum = (s.val.map id).sum := by rw [Multiset.map_id]
      _ = ∑ i ∈ s, i := (Finset.sum_eq_multiset_sum s id).symm
      _ = n := (Finset.mem_filter.mp hs).2
  · simp only [distinctsLe, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_univ,
      true_and]
    refine ⟨s.nodup, fun i hi ↦ ?_⟩
    exact (Finset.mem_Icc.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hi)).2
  · exact Finset.ext fun i ↦ by
      have h' := congrArg Nat.Partition.parts h
      simpa using congrArg (i ∈ ·) h'
  · simp only [distinctsLe, Finset.mem_filter, Nat.Partition.distincts, Finset.mem_univ,
      true_and] at hp
    refine ⟨⟨p.parts, hp.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun i hi ↦ ?_, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨p.parts_pos hi, hp.2 i hi⟩
    · calc ∑ i ∈ (⟨p.parts, hp.1⟩ : Finset ℕ), i
          = (p.parts.map id).sum := Finset.sum_eq_multiset_sum ⟨p.parts, hp.1⟩ id
        _ = p.parts.sum := by rw [Multiset.map_id]
        _ = n := p.parts_sum
    · ext; rfl

/-- Complex analytic summability of $\sum_{n \ge 0} \mathcal{D}(n) x^n$ on $\lVert x \rVert < 1$. -/
theorem summable_complex_distinct_mul_pow {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ ↦ (#(Nat.Partition.distincts n) : ℂ) * x ^ n) := by
  have hdom := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one hx
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [norm_mul, norm_natCast, norm_mul, norm_natCast,
    Combinatorics.weightedPartitionCount_const_one]
  gcongr
  simpa using (Nat.Partition.distincts n).card_le_univ

/-- Multipliability of $\prod_{n \ge 1} (1 + x^n)$ on $\lVert x \rVert < 1$. -/
theorem multipliable_complex_one_add_pow_pnat {x : ℂ} (hx : ‖x‖ < 1) :
    Multipliable (fun n : ℕ+ ↦ (1 : ℂ) + x ^ (n : ℕ)) := by
  have hm : Multipliable (fun k : ℕ ↦ (1 : ℂ) + x ^ (k + 1)) := by
    simpa [pow_succ'] using Complex.multipliable_one_add_of_summable
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hx))
  obtain ⟨a, ha⟩ := hm
  exact ⟨a, (Equiv.pnatEquivNat.symm).hasProd_iff.mp (ha.congr_fun fun k ↦ by simp)⟩

/-- Complex analytic `HasProd` identity for distinct integer partitions:
$\prod_{n \ge 1} (1 + x^n) = \sum_{n \ge 0} \mathcal{D}(n) x^n$ for $\lVert x \rVert < 1$. -/
theorem hasProd_complex_one_add_pnat_distinct {x : ℂ} (hx : ‖x‖ < 1) :
    HasProd (fun n : ℕ+ ↦ (1 : ℂ) + x ^ (n : ℕ))
      (∑' n : ℕ, (#(Nat.Partition.distincts n) : ℂ) * x ^ n) := by
  have hmult : Multipliable (fun k : ℕ ↦ (1 : ℂ) + x ^ (k + 1)) := by
    simpa [pow_succ'] using Complex.multipliable_one_add_of_summable
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hx))
  have hbound : Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * ‖x‖ ^ n := by
    have hs := Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one hx
    refine hs.congr fun n ↦ ?_
    simp [Combinatorics.weightedPartitionCount_const_one]
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, (#(distinctsLe N n) : ℂ) * x ^ n)
      Filter.atTop (nhds (∑' n : ℕ, (#(Nat.Partition.distincts n) : ℂ) * x ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_)
      (Filter.Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop n] with N hN
      rw [distinctsLe_eq_distincts_of_le hN]
    · intro N n
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_distinctsLe_le N n))
        (pow_nonneg (norm_nonneg x) n)
  have hnat : HasProd (fun k : ℕ ↦ (1 : ℂ) + x ^ (k + 1))
      (∑' n : ℕ, (#(Nat.Partition.distincts n) : ℂ) * x ^ n) := by
    rw [hmult.hasProd_iff_tendsto_nat]
    refine htend.congr fun N ↦ ?_
    rw [← prod_one_add_Icc_eq_tsum_distinctsLe N x]
    refine Finset.prod_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at ha hb; omega
    · rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hk
      have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
      rw [h1]
  rw [← (Equiv.pnatEquivNat.symm).hasProd_iff]
  exact hnat.congr_fun fun k ↦ by simp

/-- Complex analytic infinite product for distinct integer partitions:
$\prod_{n \ge 1} (1 + x^n) = \sum_{n \ge 0} \mathcal{D}(n) x^n$ for $\lVert x \rVert < 1$. -/
theorem tprod_pnat_one_add_eq_tsum_distinct {x : ℂ} (hx : ‖x‖ < 1) :
    (∏' n : ℕ+, ((1 : ℂ) + x ^ (n : ℕ))) =
      ∑' n : ℕ, (#(Nat.Partition.distincts n) : ℂ) * x ^ n :=
  (hasProd_complex_one_add_pnat_distinct hx).tprod_eq

/-- Separated constant-term form `1 + ∑' n : ℕ+, D(n) x^n` for distinct integer partitions on
$\lVert x \rVert < 1$. -/
theorem tprod_pnat_one_add_eq_one_add_tsum_pnat_distinct {x : ℂ} (hx : ‖x‖ < 1) :
    (∏' n : ℕ+, ((1 : ℂ) + x ^ (n : ℕ))) =
      1 + ∑' n : ℕ+, (#(Nat.Partition.distincts (n : ℕ)) : ℂ) * x ^ (n : ℕ) := by
  have h0 := (summable_complex_distinct_mul_pow hx).tsum_eq_zero_add
  have hd0 : #(Nat.Partition.distincts 0) = 1 := by
    have h : Nat.Partition.distincts 0 = Finset.univ := by ext p; simp [Nat.Partition.distincts]
    rw [h, Finset.card_univ, Fintype.card_unique]
  rw [hd0, Nat.cast_one, pow_zero, mul_one, ← tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ ↦ (#(Nat.Partition.distincts n) : ℂ) * x ^ n)] at h0
  rw [tprod_pnat_one_add_eq_tsum_distinct hx, h0]

end OneDimPart

/-! ### Section 2: Vector Partitions, Ray Bijections, Upper VPV, and 2-Line Grids -/

section VectorPartitions

/-- A vector partition of target vector `v : Fin D → ℕ` into parts lying in `S : Set (Fin D → ℕ)`
is a multiset of vectors from `S` whose coordinatewise sum is `v`. -/
@[ext]
structure VectorPartition {D : ℕ} (S : Set (Fin D → ℕ)) (v : Fin D → ℕ) where
  /-- Multiset of lattice vector parts. -/
  parts : Multiset (Fin D → ℕ)
  /-- Proof that every part lies in `S`. -/
  parts_mem : ∀ {p}, p ∈ parts → p ∈ S
  /-- Proof that the parts sum to `v`. -/
  parts_sum : parts.sum = v
  deriving DecidableEq

/-- Definitional equality characterizing equality of `VectorPartition`s via their `parts`. -/
theorem VectorPartition.parts_injective {D : ℕ} {S : Set (Fin D → ℕ)} {v : Fin D → ℕ} :
    Function.Injective (VectorPartition.parts (D := D) (S := S) (v := v)) :=
  fun _ _ h ↦ VectorPartition.ext h

/-- The unique empty vector partition of the zero vector. -/
def VectorPartition.zero {D : ℕ} (S : Set (Fin D → ℕ)) : VectorPartition S 0 where
  parts := 0
  parts_mem h := absurd h (Multiset.notMem_zero _)
  parts_sum := Multiset.sum_zero

/-- Uniqueness of `VectorPartition S 0` whenever `0 ∉ S`. -/
theorem unique_vectorPartition_zero {D : ℕ} {S : Set (Fin D → ℕ)} (h0 : (0 : Fin D → ℕ) ∉ S) :
    Nonempty (Unique (VectorPartition S 0)) := by
  refine ⟨{ default := VectorPartition.zero S, uniq := fun q ↦ VectorPartition.ext ?_ }⟩
  refine Multiset.eq_zero_of_forall_notMem fun p hp ↦ ?_
  have hle : p ≤ q.parts.sum := Multiset.le_sum_of_mem hp
  rw [q.parts_sum] at hle
  have hp0 : p = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hle i)
  exact h0 (hp0 ▸ q.parts_mem hp)

/-- Finiteness of the bounded box `{u : Fin D → ℕ // u ∈ S ∧ ∀ i, u i ≤ v i}`. -/
theorem finite_boxParts {D : ℕ} (S : Set (Fin D → ℕ)) (v : Fin D → ℕ) :
    Finite {u : Fin D → ℕ // u ∈ S ∧ ∀ i, u i ≤ v i} := by
  refine Finite.of_injective
    (fun u ↦ fun i : Fin D ↦ (⟨u.1 i, Nat.lt_succ_of_le (u.2.2 i)⟩ : Fin (v i + 1))) ?_
  intro a b hab
  exact Subtype.ext <| funext fun i ↦ Fin.mk.inj (congrFun hab i)

private lemma sum_replicate_sum_apply {D : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℕ) (f : ι → Fin D → ℕ) (k : Fin D) :
    (∑ u ∈ s, Multiset.replicate (c u) (f u)).sum k = ∑ u ∈ s, c u * f u k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.sum_add, Pi.add_apply, Multiset.sum_replicate,
      Pi.smul_apply, smul_eq_mul, ih, Finset.sum_insert ha]

/-- Equivalence between vector partitions of `v` into parts in `S` and finitely supported
multiplicity assignments `x : {u ∈ S | u ≤ v} →₀ ℕ` summing to `v`. -/
noncomputable def vectorPartitionEquivFinsupp {D : ℕ} (S : Set (Fin D → ℕ)) (v : Fin D → ℕ) :
    VectorPartition S v ≃
      {x : {u : Fin D → ℕ // u ∈ S ∧ ∀ i, u i ≤ v i} →₀ ℕ //
        ∀ k : Fin D, x.sum (fun u n ↦ n * u.1 k) = v k} := by
  classical
  let ι := {u : Fin D → ℕ // u ∈ S ∧ ∀ i, u i ≤ v i}
  have _ : Finite ι := finite_boxParts S v
  let _ : Fintype ι := Fintype.ofFinite ι
  let emb : VectorPartition S v → (ι →₀ ℕ) := fun q ↦
    Finsupp.onFinset Finset.univ (fun u : ι ↦ q.parts.count u.1) (fun _ _ ↦ Finset.mem_univ _)
  have hemb_sum : ∀ q : VectorPartition S v, ∀ k : Fin D,
      (emb q).sum (fun u n ↦ n * u.1 k) = v k := by
    intro q k
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hparts_le : ∀ p ∈ q.parts, p ∈ S ∧ ∀ i, p i ≤ v i := fun p hp ↦
      ⟨q.parts_mem hp, fun i ↦ (Multiset.le_sum_of_mem hp i).trans_eq (congrFun q.parts_sum i)⟩
    let embFin : {x // x ∈ q.parts.toFinset} ↪ ι :=
      ⟨fun p ↦ ⟨p.1, hparts_le p.1 (Multiset.mem_toFinset.mp p.2)⟩,
        fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ι → _) h)⟩
    let s : Finset ι := q.parts.toFinset.attach.map embFin
    have hs_eq : ∑ u ∈ s, q.parts.count u.1 * u.1 k =
        ∑ p ∈ q.parts.toFinset, q.parts.count p * p k := by
      change ∑ u ∈ q.parts.toFinset.attach.map embFin, q.parts.count u.1 * u.1 k = _
      rw [Finset.sum_map]
      exact Finset.sum_attach q.parts.toFinset (fun p ↦ q.parts.count p * p k)
    have hsub : ∑ u : ι, q.parts.count u.1 * u.1 k = ∑ u ∈ s, q.parts.count u.1 * u.1 k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun u _ hu ↦ ?_
      have hnot : u.1 ∉ q.parts := by
        intro hmem
        apply hu
        rw [Finset.mem_map]
        exact ⟨⟨u.1, Multiset.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, rfl⟩
      rw [Multiset.count_eq_zero.mpr hnot, zero_mul]
    simp only [emb, Finsupp.onFinset_apply]
    rw [hsub, hs_eq]
    have hsum_k : (q.parts.map (· k)).sum = v k := by
      have hm := AddMonoidHom.map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Fin D ↦ ℕ) k)
        q.parts
      simpa [q.parts_sum] using hm.symm
    rw [← hsum_k, Finset.sum_multiset_map_count]
    simp [smul_eq_mul]
  let inv : {x : ι →₀ ℕ // ∀ k : Fin D, x.sum (fun u n ↦ n * u.1 k) = v k} →
      VectorPartition S v := fun x ↦
    ⟨∑ u : ι, Multiset.replicate (x.1 u) u.1, by
      intro p hp
      rw [Multiset.mem_sum] at hp
      obtain ⟨u, _, hu⟩ := hp
      rw [Multiset.mem_replicate] at hu
      exact hu.2 ▸ u.2.1,
      funext fun k ↦ by
        rw [sum_replicate_sum_apply, ← x.2 k, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]⟩
  refine
    { toFun := fun q ↦ ⟨emb q, hemb_sum q⟩
      invFun := inv
      left_inv := fun q ↦ VectorPartition.ext <| Multiset.ext.mpr fun p ↦ by
        change (∑ u : ι, Multiset.replicate ((emb q) u) u.1).count p = q.parts.count p
        rw [Multiset.count_sum']
        simp only [Multiset.count_replicate, emb, Finsupp.onFinset_apply]
        by_cases hp : p ∈ q.parts
        · have hmem : p ∈ S ∧ ∀ i, p i ≤ v i :=
            ⟨q.parts_mem hp, fun i ↦ (Multiset.le_sum_of_mem hp i).trans_eq
              (congrFun q.parts_sum i)⟩
          rw [Finset.sum_eq_single (⟨p, hmem⟩ : ι)]
          · simp
          · intro u _ hu
            rw [ite_eq_right]
            intro heq
            exact hu (Subtype.ext heq)
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        · rw [Multiset.count_eq_zero.mpr hp]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          split_ifs with heq
          · rw [heq, Multiset.count_eq_zero.mpr hp]
          · rfl
      right_inv := fun x ↦ Subtype.ext <| Finsupp.ext fun u ↦ by
        change (∑ w : ι, Multiset.replicate (x.1 w) w.1).count u.1 = x.1 u
        rw [Multiset.count_sum']
        simp only [Multiset.count_replicate]
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hw
          rw [ite_eq_right]
          intro heq
          exact hw (Subtype.ext heq)
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot }

/-- Whenever `0 ∉ S`, `VectorPartition S v` is finite. -/
theorem finite_vectorPartition {D : ℕ} {S : Set (Fin D → ℕ)} (h0 : (0 : Fin D → ℕ) ∉ S)
    (v : Fin D → ℕ) : Finite (VectorPartition S v) := by
  classical
  let ι := {u : Fin D → ℕ // u ∈ S ∧ ∀ i, u i ≤ v i}
  have _ : Finite ι := finite_boxParts S v
  let _ : Fintype ι := Fintype.ofFinite ι
  have hc : ∀ u : ι, u.1 ≠ 0 := fun u hu ↦ h0 (hu ▸ u.2.1)
  have hfin : {x : ι →₀ ℕ | ∀ k, ∑ u : ι, x u * u.1 k = v k}.Finite :=
    Combinatorics.finite_vectorWeight_eq hc v
  have _ : Finite ↑{x : ι →₀ ℕ | ∀ k, ∑ u : ι, x u * u.1 k = v k} := hfin.to_subtype
  have hsub : Finite {x : ι →₀ ℕ // ∀ k, x.sum (fun u n ↦ n * u.1 k) = v k} := by
    refine Finite.of_equiv {x : ι →₀ ℕ | ∀ k, ∑ u : ι, x u * u.1 k = v k}
      (Equiv.subtypeEquivRight fun x ↦ ?_)
    exact forall_congr' fun k ↦ by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  exact Finite.of_equiv _ (vectorPartitionEquivFinsupp S v).symm

/-- Bridge to `Combinatorics.vectorPartitionCount`: for `0 ∉ S`, the number of vector partitions
of `v` with parts in `S` equals `Combinatorics.vectorPartitionCount` over the bounded box
`{u ∈ S | u ≤ v}`. -/
theorem natCard_vectorPartition_eq_vectorPartitionCount {D : ℕ} {S : Set (Fin D → ℕ)}
    (h0 : (0 : Fin D → ℕ) ∉ S) (v : Fin D → ℕ) :
    let _ : Fintype {u : Fin D → ℕ // u ∈ S ∧ ∀ i, u i ≤ v i} :=
      @Fintype.ofFinite _ (finite_boxParts S v)
    Nat.card (VectorPartition S v) =
      Combinatorics.vectorPartitionCount
        (fun u : {u : Fin D → ℕ // u ∈ S ∧ ∀ i, u i ≤ v i} ↦ u.1)
        (fun k ↦ (v k : ℤ)) := by
  intro _
  have hc : ∀ u : {u : Fin D → ℕ // u ∈ S ∧ ∀ i, u i ≤ v i}, u.1 ≠ 0 :=
    fun u hu ↦ h0 (hu ▸ u.2.1)
  rw [Combinatorics.vectorPartitionCount_natCast hc]
  refine Nat.card_congr ((vectorPartitionEquivFinsupp S v).trans ?_)
  refine Equiv.subtypeEquivRight fun x ↦ ?_
  exact forall_congr' fun k ↦ by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]

/-- Positive-integer ray `{n • d | n ≥ 1}` spanned by a lattice vector `d : Fin D → ℕ`. -/
@[expose] def raySet {D : ℕ} (d : Fin D → ℕ) : Set (Fin D → ℕ) :=
  {v | ∃ n : ℕ, 1 ≤ n ∧ v = n • d}

/-- Definitional unfolding of `raySet`. -/
theorem raySet_def {D : ℕ} (d : Fin D → ℕ) :
    raySet d = {v | ∃ n : ℕ, 1 ≤ n ∧ v = n • d} := rfl

/-- Membership characterization for `raySet`. -/
@[simp, grind =]
theorem mem_raySet_iff {D : ℕ} {d v : Fin D → ℕ} :
    v ∈ raySet d ↔ ∃ n : ℕ, 1 ≤ n ∧ v = n • d := Iff.rfl

/-- Zero does not belong to `raySet d` when `d ≠ 0`. -/
theorem zero_notMem_raySet {D : ℕ} {d : Fin D → ℕ} (hd : d ≠ 0) :
    (0 : Fin D → ℕ) ∉ raySet d := by
  rintro ⟨n, hn, h0⟩
  apply hd
  funext i
  have hi := congrFun h0 i
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
  exact (Nat.mul_eq_zero.mp hi.symm).resolve_left (by omega)

/-- Scalar multiplication by `n : ℕ` on a nonzero vector `d : Fin D → ℕ` is injective. -/
theorem nsmul_injective_of_ne_zero {D : ℕ} {d : Fin D → ℕ} (hd : d ≠ 0) :
    Function.Injective (fun n : ℕ ↦ n • d) := by
  intro a b hab
  have hne : ∃ i, d i ≠ 0 := by by_contra! h0; exact hd (funext h0)
  obtain ⟨i, hi⟩ := hne
  have h1 := congrFun hab i
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) h1

private def rayCoord {D : ℕ} (d p : Fin D → ℕ) : ℕ :=
  (∑ i : Fin D, p i) / (∑ i : Fin D, d i)

private lemma sum_pos_of_ne_zero {D : ℕ} {d : Fin D → ℕ} (hd : d ≠ 0) :
    0 < ∑ i : Fin D, d i := by
  by_contra! h0
  apply hd
  funext i
  have hle : d i ≤ ∑ j : Fin D, d j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)
  simp only [Pi.zero_apply]
  omega

private lemma rayCoord_nsmul {D : ℕ} {d : Fin D → ℕ} (hd : d ≠ 0) (n : ℕ) :
    rayCoord d (n • d) = n := by
  rw [rayCoord]
  have hsum : (∑ i : Fin D, (n • d) i) = n * ∑ i : Fin D, d i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hsum, Nat.mul_div_cancel _ (sum_pos_of_ne_zero hd)]

private lemma rayCoord_smul_self {D : ℕ} {d p : Fin D → ℕ} (hd : d ≠ 0) (hp : p ∈ raySet d) :
    rayCoord d p • d = p := by
  obtain ⟨n, _, rfl⟩ := hp
  rw [rayCoord_nsmul hd]

private def sumCoordsHom (D : ℕ) : (Fin D → ℕ) →+ ℕ where
  toFun p := ∑ i : Fin D, p i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

private def nsmulHom {D : ℕ} (d : Fin D → ℕ) : ℕ →+ (Fin D → ℕ) where
  toFun m := m • d
  map_zero' := zero_smul ℕ d
  map_add' a b := add_smul a b d

/-- Canonical bijection between vector partitions of `k • d` along the ray `raySet d` (`d ≠ 0`)
and ordinary integer partitions of `k`. -/
def rayVectorPartitionEquiv {D : ℕ} {d : Fin D → ℕ} (hd : d ≠ 0) (k : ℕ) :
    VectorPartition (raySet d) (k • d) ≃ Nat.Partition k where
  toFun q :=
    { parts := q.parts.map (rayCoord d)
      parts_pos := fun {m} hm ↦ by
        obtain ⟨p, hp, hpm⟩ := Multiset.mem_map.mp hm
        obtain ⟨n, hn, hpn⟩ := q.parts_mem hp
        rw [← hpm, hpn, rayCoord_nsmul hd]
        exact hn
      parts_sum := by
        have hpos := sum_pos_of_ne_zero hd
        apply Nat.eq_of_mul_eq_mul_right hpos
        have hm1 : (q.parts.map (rayCoord d)).sum * ∑ i : Fin D, d i =
            (q.parts.map fun p ↦ ∑ i : Fin D, p i).sum := by
          have hm := (AddMonoidHom.mulRight (∑ i : Fin D, d i)).map_multiset_sum
            (q.parts.map (rayCoord d))
          simp only [AddMonoidHom.coe_mulRight, Multiset.map_map, Function.comp_def] at hm
          rw [hm]
          congr 1
          refine Multiset.map_congr rfl fun p hp ↦ ?_
          obtain ⟨n, _, rfl⟩ := q.parts_mem hp
          rw [rayCoord_nsmul hd]
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        have h2 : (q.parts.map fun p ↦ ∑ i : Fin D, p i).sum = ∑ i : Fin D, q.parts.sum i :=
          ((sumCoordsHom D).map_multiset_sum q.parts).symm
        rw [hm1, h2, q.parts_sum]
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] }
  invFun p :=
    { parts := p.parts.map (· • d)
      parts_mem := fun {v} hv ↦ by
        obtain ⟨m, hm, hmv⟩ := Multiset.mem_map.mp hv
        exact ⟨m, p.parts_pos hm, hmv.symm⟩
      parts_sum := by
        have hm := (nsmulHom d).map_multiset_sum p.parts
        simpa [nsmulHom, p.parts_sum] using hm.symm }
  left_inv q := VectorPartition.ext <| by
    change (q.parts.map (rayCoord d)).map (· • d) = q.parts
    rw [Multiset.map_map]
    simpa [Multiset.map_id] using
      Multiset.map_congr rfl fun p hp ↦ rayCoord_smul_self hd (q.parts_mem hp)
  right_inv p := Nat.Partition.ext <| by
    change (p.parts.map (· • d)).map (rayCoord d) = p.parts
    rw [Multiset.map_map]
    simpa [Multiset.map_id] using
      Multiset.map_congr rfl fun m _ ↦ rayCoord_nsmul hd m

/-- Canonical bijection between distinct vector partitions of `k • d` along `raySet d` (`d ≠ 0`)
and distinct integer partitions of `k`. -/
def rayVectorPartitionDistinctEquiv {D : ℕ} {d : Fin D → ℕ} (hd : d ≠ 0) (k : ℕ) :
    {q : VectorPartition (raySet d) (k • d) // q.parts.Nodup} ≃
      {p : Nat.Partition k // p.parts.Nodup} :=
  Equiv.subtypeEquiv (rayVectorPartitionEquiv hd k) fun q ↦ by
    change q.parts.Nodup ↔ (q.parts.map (rayCoord d)).Nodup
    refine ⟨fun h ↦ Multiset.Nodup.map_on (fun a ha b hb hab ↦ ?_) h,
      fun h ↦ Multiset.Nodup.of_map _ h⟩
    rw [← rayCoord_smul_self hd (q.parts_mem ha), ← rayCoord_smul_self hd (q.parts_mem hb), hab]

/-- Number of vector partitions of `k • d` along a nonzero ray `d` equals `p(k)`. -/
theorem natCard_rayVectorPartition {D : ℕ} {d : Fin D → ℕ} (hd : d ≠ 0) (k : ℕ) :
    Nat.card (VectorPartition (raySet d) (k • d)) = Fintype.card k.Partition := by
  rw [Nat.card_congr (rayVectorPartitionEquiv hd k), Nat.card_eq_fintype_card]

/-- Number of distinct vector partitions of `k • d` along a nonzero ray `d` equals `D(k)`. -/
theorem natCard_rayVectorPartition_distinct {D : ℕ} {d : Fin D → ℕ} (hd : d ≠ 0) (k : ℕ) :
    Nat.card {q : VectorPartition (raySet d) (k • d) // q.parts.Nodup} =
      #(Nat.Partition.distincts k) := by
  rw [Nat.card_congr (rayVectorPartitionDistinctEquiv hd k), Nat.card_eq_fintype_card]
  simp only [Nat.Partition.distincts, Fintype.card_subtype]

/-- Vector partitions along `raySet d` vanish off the ray `{k • d | k : ℕ}`. -/
theorem natCard_rayVectorPartition_eq_zero_of_notMem {D : ℕ} {d v : Fin D → ℕ}
    (hd : d ≠ 0) (hv : ∀ k : ℕ, v ≠ k • d) :
    Nat.card (VectorPartition (raySet d) v) = 0 := by
  have hempty : IsEmpty (VectorPartition (raySet d) v) := ⟨fun q ↦ by
    have hk : ∃ k : ℕ, q.parts.sum = k • d := by
      refine ⟨(q.parts.map (rayCoord d)).sum, ?_⟩
      have hm := (nsmulHom d).map_multiset_sum (q.parts.map (rayCoord d))
      change (q.parts.map (rayCoord d)).sum • d =
        (Multiset.map (fun m ↦ m • d) (q.parts.map (rayCoord d))).sum at hm
      rw [Multiset.map_map] at hm
      have hmap : q.parts.map (fun x ↦ rayCoord d x • d) = q.parts := by
        simpa [Multiset.map_id] using
          Multiset.map_congr rfl fun p hp ↦ rayCoord_smul_self hd (q.parts_mem hp)
      change (q.parts.map (rayCoord d)).sum • d =
        (q.parts.map (fun x ↦ rayCoord d x • d)).sum at hm
      rw [hmap] at hm
      exact hm.symm
    obtain ⟨k, hk⟩ := hk
    exact hv k (q.parts_sum.symm.trans hk)⟩
  exact Nat.card_of_isEmpty

/-- 2D single-line lattice bijection: for `0 < a`, coprime `(a, b)`, and `(A, B)` on the line
`a * B = b * A`, vector partitions of `![A, B]` along `raySet ![a, b]` have count `p(gcd A B)`. -/
theorem line2D_card_eq_partition {a b A B : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (hline : a * B = b * A) :
    Nat.card (VectorPartition (raySet ![a, b]) ![A, B]) = Fintype.card (Nat.gcd A B).Partition := by
  have hdvd : a ∣ A := hcop.dvd_of_dvd_mul_left ⟨B, by linarith⟩
  obtain ⟨k, rfl⟩ := hdvd
  have hB : B = b * k := Nat.mul_left_cancel ha (by linarith)
  have hgcd : Nat.gcd (a * k) (b * k) = k := by rw [Nat.gcd_mul_right, hcop, one_mul]
  have hvec : ![a * k, B] = k • ![a, b] := by ext i; fin_cases i <;> simp [hB, mul_comm]
  have hd : (![a, b] : Fin 2 → ℕ) ≠ 0 := fun h ↦
    ha.ne' (by simpa [Pi.zero_apply] using congrFun h (0 : Fin 2))
  rw [hB, hgcd, ← hB, hvec]
  exact natCard_rayVectorPartition hd k

/-- 2D single-line distinct lattice bijection: for `0 < a`, coprime `(a, b)`, and `a * B = b * A`,
distinct vector partitions of `![A, B]` along `raySet ![a, b]` have count `D(gcd A B)`. -/
theorem line2D_distinct_card_eq {a b A B : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b)
    (hline : a * B = b * A) :
    Nat.card {q : VectorPartition (raySet ![a, b]) ![A, B] // q.parts.Nodup} =
      #(Nat.Partition.distincts (Nat.gcd A B)) := by
  have hdvd : a ∣ A := hcop.dvd_of_dvd_mul_left ⟨B, by linarith⟩
  obtain ⟨k, rfl⟩ := hdvd
  have hB : B = b * k := Nat.mul_left_cancel ha (by linarith)
  have hgcd : Nat.gcd (a * k) (b * k) = k := by rw [Nat.gcd_mul_right, hcop, one_mul]
  have hvec : ![a * k, B] = k • ![a, b] := by ext i; fin_cases i <;> simp [hB, mul_comm]
  have hd : (![a, b] : Fin 2 → ℕ) ≠ 0 := fun h ↦
    ha.ne' (by simpa [Pi.zero_apply] using congrFun h (0 : Fin 2))
  rw [hB, hgcd, ← hB, hvec]
  exact natCard_rayVectorPartition_distinct hd k

/-- 3D single-line lattice bijection: for `0 < a` with `gcd(a, gcd(b, c)) = 1` and
`(A, B, C)` on the line `a * B = b * A ∧ a * C = c * A`, vector partitions of `![A, B, C]` along
`raySet ![a, b, c]` have count `p(gcd A (gcd B C))`. -/
theorem line3D_card_eq_partition {a b c A B C : ℕ} (ha : 0 < a)
    (hcop : Nat.gcd a (Nat.gcd b c) = 1) (hB_line : a * B = b * A) (hC_line : a * C = c * A) :
    Nat.card (VectorPartition (raySet ![a, b, c]) ![A, B, C]) =
      Fintype.card (Nat.gcd A (Nat.gcd B C)).Partition := by
  have hdvd_bc : a ∣ Nat.gcd b c * A := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd ⟨B, by linarith⟩ ⟨C, by linarith⟩
  have hdvd : a ∣ A := (Nat.coprime_iff_gcd_eq_one.mpr hcop).dvd_of_dvd_mul_left hdvd_bc
  obtain ⟨k, rfl⟩ := hdvd
  have hB : B = b * k := Nat.mul_left_cancel ha (by linarith)
  have hC : C = c * k := Nat.mul_left_cancel ha (by linarith)
  have hgcd : Nat.gcd (a * k) (Nat.gcd (b * k) (c * k)) = k := by
    rw [Nat.gcd_mul_right, Nat.gcd_mul_right, hcop, one_mul]
  have hvec : ![a * k, B, C] = k • ![a, b, c] := by
    ext i; fin_cases i <;> simp [hB, hC, mul_comm]
  have hd : (![a, b, c] : Fin 3 → ℕ) ≠ 0 := fun h ↦
    ha.ne' (by simpa [Pi.zero_apply] using congrFun h (0 : Fin 3))
  rw [hB, hC, hgcd, ← hB, ← hC, hvec]
  exact natCard_rayVectorPartition hd k

/-- 4D single-line lattice bijection: for `0 < a` with `gcd(a, gcd(b, gcd(c, d))) = 1` and
`(A, B, C, D)` on the line, vector partitions of `![A, B, C, D]` along `raySet ![a, b, c, d]` have
count `p(gcd A (gcd B (gcd C D)))`. -/
theorem line4D_card_eq_partition {a b c d A B C D : ℕ} (ha : 0 < a)
    (hcop : Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1)
    (hB_line : a * B = b * A) (hC_line : a * C = c * A) (hD_line : a * D = d * A) :
    Nat.card (VectorPartition (raySet ![a, b, c, d]) ![A, B, C, D]) =
      Fintype.card (Nat.gcd A (Nat.gcd B (Nat.gcd C D))).Partition := by
  have hdvd_bcd : a ∣ Nat.gcd b (Nat.gcd c d) * A := by
    rw [← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd ⟨B, by linarith⟩ (Nat.dvd_gcd ⟨C, by linarith⟩ ⟨D, by linarith⟩)
  have hdvd : a ∣ A := (Nat.coprime_iff_gcd_eq_one.mpr hcop).dvd_of_dvd_mul_left hdvd_bcd
  obtain ⟨k, rfl⟩ := hdvd
  have hB : B = b * k := Nat.mul_left_cancel ha (by linarith)
  have hC : C = c * k := Nat.mul_left_cancel ha (by linarith)
  have hD : D = d * k := Nat.mul_left_cancel ha (by linarith)
  have hgcd : Nat.gcd (a * k) (Nat.gcd (b * k) (Nat.gcd (c * k) (d * k))) = k := by
    rw [Nat.gcd_mul_right, Nat.gcd_mul_right, Nat.gcd_mul_right, hcop, one_mul]
  have hvec : ![a * k, B, C, D] = k • ![a, b, c, d] := by
    ext i; fin_cases i <;> simp [hB, hC, hD, mul_comm]
  have hd_ne : (![a, b, c, d] : Fin 4 → ℕ) ≠ 0 := fun h ↦
    ha.ne' (by simpa [Pi.zero_apply] using congrFun h (0 : Fin 4))
  rw [hB, hC, hD, hgcd, ← hB, ← hC, ← hD, hvec]
  exact natCard_rayVectorPartition hd_ne k

/-- Convert a finite vector `v : Fin D → ℕ` to a finitely supported exponent `Fin D →₀ ℕ`. -/
@[expose] noncomputable def finsuppOfVec {D : ℕ} (v : Fin D → ℕ) : Fin D →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm v

/-- Definitional unfolding of `finsuppOfVec`. -/
theorem finsuppOfVec_def {D : ℕ} (v : Fin D → ℕ) :
    finsuppOfVec v = Finsupp.equivFunOnFinite.symm v := rfl

/-- Evaluation of `finsuppOfVec` at coordinate `i`. -/
@[simp, grind =]
theorem finsuppOfVec_apply {D : ℕ} (v : Fin D → ℕ) (i : Fin D) :
    finsuppOfVec v i = v i := rfl

/-- `finsuppOfVec` is nonzero iff `v ≠ 0`. -/
@[simp]
theorem finsuppOfVec_ne_zero {D : ℕ} {v : Fin D → ℕ} :
    finsuppOfVec v ≠ 0 ↔ v ≠ 0 := by
  simp [finsuppOfVec, DFunLike.ext_iff, funext_iff]

/-- Multivariate generating power series for unrestricted vector partitions along `raySet d`. -/
@[expose] noncomputable def rayPartitionSeries (R : Type*) [Semiring R] {D : ℕ} (d : Fin D → ℕ) :
    MvPowerSeries (Fin D) R :=
  fun e ↦ (Nat.card (VectorPartition (raySet d) (fun i ↦ e i)) : R)

/-- Multivariate generating power series for distinct vector partitions along `raySet d`. -/
@[expose] noncomputable def rayDistinctSeries (R : Type*) [Semiring R] {D : ℕ} (d : Fin D → ℕ) :
    MvPowerSeries (Fin D) R :=
  fun e ↦ (Nat.card {q : VectorPartition (raySet d) (fun i ↦ e i) // q.parts.Nodup} : R)

private lemma pow_monomial_one {R : Type*} [CommRing R] {D : ℕ} (d : Fin D → ℕ) (k : ℕ) :
    (MvPowerSeries.monomial (finsuppOfVec d) (1 : R)) ^ k =
      MvPowerSeries.monomial (k • finsuppOfVec d) (1 : R) := by
  induction k with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ k ih =>
    rw [pow_succ, ih, MvPowerSeries.monomial_mul_monomial, one_mul, succ_nsmul]

private lemma coeff_subst_monomial_nsmul {R : Type*} [CommRing R] {D : ℕ} {d : Fin D → ℕ}
    (hd : d ≠ 0) (f : R⟦X⟧) (k : ℕ) :
    MvPowerSeries.coeff (k • finsuppOfVec d)
        (PowerSeries.subst (MvPowerSeries.monomial (finsuppOfVec d) (1 : R)) f) = f.coeff k := by
  have hsub : PowerSeries.HasSubst (MvPowerSeries.monomial (finsuppOfVec d) (1 : R)) :=
    PowerSeries.HasSubst.monomial (finsuppOfVec_ne_zero.mpr hd) 1
  rw [PowerSeries.coeff_subst hsub, finsum_eq_single _ k]
  · rw [pow_monomial_one, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
  · intro j hj
    rw [pow_monomial_one, MvPowerSeries.coeff_monomial_ne, smul_zero]
    intro heq'
    exact hj <| (nsmul_injective_of_ne_zero hd (funext fun i ↦ by
      simpa [finsuppOfVec] using DFunLike.congr_fun heq' i)).symm

private lemma coeff_subst_monomial_eq_zero {R : Type*} [CommRing R] {D : ℕ} {d : Fin D → ℕ}
    (hd : d ≠ 0) (f : R⟦X⟧) {e : Fin D →₀ ℕ} (he : ∀ k : ℕ, e ≠ k • finsuppOfVec d) :
    MvPowerSeries.coeff e
        (PowerSeries.subst (MvPowerSeries.monomial (finsuppOfVec d) (1 : R)) f) = 0 := by
  have hsub : PowerSeries.HasSubst (MvPowerSeries.monomial (finsuppOfVec d) (1 : R)) :=
    PowerSeries.HasSubst.monomial (finsuppOfVec_ne_zero.mpr hd) 1
  rw [PowerSeries.coeff_subst hsub, finsum_eq_zero_of_forall_eq_zero]
  intro j
  rw [pow_monomial_one, MvPowerSeries.coeff_monomial,
    ite_eq_right (fun h ↦ absurd h (he j)), smul_zero]

/-- `rayPartitionSeries R d` equals the substitution of the monomial `t^d` into
`Nat.Partition.partitionSeries R`. -/
theorem rayPartitionSeries_eq_subst (R : Type*) [CommRing R] {D : ℕ} {d : Fin D → ℕ}
    (hd : d ≠ 0) :
    rayPartitionSeries R d =
      PowerSeries.subst (MvPowerSeries.monomial (finsuppOfVec d) (1 : R))
        (Nat.Partition.partitionSeries R) := by
  classical
  ext e
  change (Nat.card (VectorPartition (raySet d) (fun i ↦ e i)) : R) = _
  by_cases h : ∃ k : ℕ, e = k • finsuppOfVec d
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_subst_monomial_nsmul hd]
    have hv : (fun i ↦ (k • finsuppOfVec d) i) = k • d := by ext i; simp
    rw [hv, natCard_rayVectorPartition hd k, Nat.Partition.coeff_partitionSeries]
  · push Not at h
    rw [coeff_subst_monomial_eq_zero hd _ h,
      natCard_rayVectorPartition_eq_zero_of_notMem hd fun k hvk ↦
        h k (Finsupp.ext fun i ↦ by simpa [finsuppOfVec] using congrFun hvk i),
      Nat.cast_zero]

/-- `rayDistinctSeries R d` equals the substitution of `t^d` into `distinctPartitionSeries R`. -/
theorem rayDistinctSeries_eq_subst (R : Type*) [CommRing R] {D : ℕ} {d : Fin D → ℕ}
    (hd : d ≠ 0) :
    rayDistinctSeries R d =
      PowerSeries.subst (MvPowerSeries.monomial (finsuppOfVec d) (1 : R))
        (distinctPartitionSeries R) := by
  classical
  ext e
  change (Nat.card {q : VectorPartition (raySet d) (fun i ↦ e i) // q.parts.Nodup} : R) = _
  by_cases h : ∃ k : ℕ, e = k • finsuppOfVec d
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_subst_monomial_nsmul hd]
    have hv : (fun i ↦ (k • finsuppOfVec d) i) = k • d := by ext i; simp
    rw [hv, natCard_rayVectorPartition_distinct hd k, coeff_distinctPartitionSeries]
  · push Not at h
    have hempty : IsEmpty {q : VectorPartition (raySet d) (fun i ↦ e i) // q.parts.Nodup} :=
      ⟨fun q ↦ by
        have hv : ∃ k : ℕ, (fun i ↦ e i) = k • d := by
          refine ⟨(q.1.parts.map (rayCoord d)).sum, ?_⟩
          have hm := (nsmulHom d).map_multiset_sum (q.1.parts.map (rayCoord d))
          change (q.1.parts.map (rayCoord d)).sum • d =
            (Multiset.map (fun m ↦ m • d) (q.1.parts.map (rayCoord d))).sum at hm
          rw [Multiset.map_map] at hm
          have hmap : q.1.parts.map (fun x ↦ rayCoord d x • d) = q.1.parts := by
            simpa [Multiset.map_id] using
              Multiset.map_congr rfl fun p hp ↦ rayCoord_smul_self hd (q.1.parts_mem hp)
          change (q.1.parts.map (rayCoord d)).sum • d =
            (q.1.parts.map (fun x ↦ rayCoord d x • d)).sum at hm
          rw [hmap, q.1.parts_sum] at hm
          exact hm.symm
        obtain ⟨k, hk⟩ := hv
        exact h k (Finsupp.ext fun i ↦ by simpa [finsuppOfVec] using congrFun hk i)⟩
    rw [coeff_subst_monomial_eq_zero hd _ h, Nat.card_of_isEmpty, Nat.cast_zero]

/-- Complex analytic single-line 2D unrestricted generating identity for `m = y ^ a * z ^ b` with
`0 < a` and `‖y ^ a * z ^ b‖ < 1`. -/
theorem line2D_complex_tprod {a b : ℕ} (ha : 0 < a) {y z : ℂ} (hm : ‖y ^ a * z ^ b‖ < 1) :
    (∏' n : ℕ+, (1 - (y ^ a * z ^ b) ^ (n : ℕ))⁻¹) =
      ∑' k : ℕ, (Nat.card (VectorPartition (raySet ![a, b]) ![k * a, k * b]) : ℂ) *
        y ^ (k * a) * z ^ (k * b) := by
  have hd : (![a, b] : Fin 2 → ℕ) ≠ 0 := fun h ↦
    ha.ne' (by simpa [Pi.zero_apply] using congrFun h (0 : Fin 2))
  rw [tprod_pnat_inv_one_sub_eq_tsum_partition hm]
  refine tsum_congr fun k ↦ ?_
  have hvec : ![k * a, k * b] = k • ![a, b] := by
    ext i; fin_cases i <;> simp [mul_comm]
  rw [hvec, natCard_rayVectorPartition hd k]
  ring

/-- Complex analytic single-line 3D unrestricted generating identity for `m = x ^ a * y ^ b * z ^ c`
with `0 < a` and `‖x ^ a * y ^ b * z ^ c‖ < 1`. -/
theorem line3D_complex_tprod {a b c : ℕ} (ha : 0 < a) {x y z : ℂ}
    (hm : ‖x ^ a * y ^ b * z ^ c‖ < 1) :
    (∏' n : ℕ+, (1 - (x ^ a * y ^ b * z ^ c) ^ (n : ℕ))⁻¹) =
      ∑' k : ℕ, (Nat.card (VectorPartition (raySet ![a, b, c]) ![k * a, k * b, k * c]) : ℂ) *
        x ^ (k * a) * y ^ (k * b) * z ^ (k * c) := by
  have hd : (![a, b, c] : Fin 3 → ℕ) ≠ 0 := fun h ↦
    ha.ne' (by simpa [Pi.zero_apply] using congrFun h (0 : Fin 3))
  rw [tprod_pnat_inv_one_sub_eq_tsum_partition hm]
  refine tsum_congr fun k ↦ ?_
  have hvec : ![k * a, k * b, k * c] = k • ![a, b, c] := by
    ext i; fin_cases i <;> simp [mul_comm]
  rw [hvec, natCard_rayVectorPartition hd k]
  ring

/-- Complex analytic single-line 4D unrestricted generating identity for
`m = w ^ a * x ^ b * y ^ c * z ^ d` with `0 < a` and `‖w ^ a * x ^ b * y ^ c * z ^ d‖ < 1`. -/
theorem line4D_complex_tprod {a b c d : ℕ} (ha : 0 < a) {w x y z : ℂ}
    (hm : ‖w ^ a * x ^ b * y ^ c * z ^ d‖ < 1) :
    (∏' n : ℕ+, (1 - (w ^ a * x ^ b * y ^ c * z ^ d) ^ (n : ℕ))⁻¹) =
      ∑' k : ℕ,
        (Nat.card (VectorPartition (raySet ![a, b, c, d]) ![k * a, k * b, k * c, k * d]) : ℂ) *
          w ^ (k * a) * x ^ (k * b) * y ^ (k * c) * z ^ (k * d) := by
  have hd_ne : (![a, b, c, d] : Fin 4 → ℕ) ≠ 0 := fun h ↦
    ha.ne' (by simpa [Pi.zero_apply] using congrFun h (0 : Fin 4))
  rw [tprod_pnat_inv_one_sub_eq_tsum_partition hm]
  refine tsum_congr fun k ↦ ?_
  have hvec : ![k * a, k * b, k * c, k * d] = k • ![a, b, c, d] := by
    ext i; fin_cases i <;> simp [mul_comm]
  rw [hvec, natCard_rayVectorPartition hd_ne k]
  ring

private lemma vectorPartition_heq {D : ℕ} {S : Set (Fin D → ℕ)} {v₁ v₂ : Fin D → ℕ}
    (hv : v₁ = v₂) {q₁ : VectorPartition S v₁} {q₂ : VectorPartition S v₂}
    (hp : q₁.parts = q₂.parts) : HEq q₁ q₂ := by
  subst hv
  exact heq_of_eq (VectorPartition.ext hp)

private lemma prod_heq_of_heq.{u, v} {α₁ α₂ : Type u} {β₁ β₂ : Type v} {a₁ : α₁} {a₂ : α₂}
    {b₁ : β₁} {b₂ : β₂} (ha : α₁ = α₂) (hb : β₁ = β₂) (ha' : HEq a₁ a₂) (hb' : HEq b₁ b₂) :
    HEq (a₁, b₁) (a₂, b₂) := by
  subst ha hb
  exact heq_of_eq (Prod.ext (eq_of_heq ha') (eq_of_heq hb'))

/-- Disjoint union splitting equivalence for `VectorPartition (S₁ ∪ S₂) v`. -/
noncomputable def vectorPartitionUnionEquiv {D : ℕ} {S₁ S₂ : Set (Fin D → ℕ)}
    (hdisj : Disjoint S₁ S₂) (v : Fin D → ℕ) :
    VectorPartition (S₁ ∪ S₂) v ≃
      Σ u : {u : Fin D → ℕ // ∀ i, u i ≤ v i},
        VectorPartition S₁ u.1 × VectorPartition S₂ (v - u.1) := by
  classical
  refine
    { toFun := fun q ↦
        let p₁ := q.parts.filter (· ∈ S₁)
        let p₂ := q.parts.filter (· ∉ S₁)
        have hsum : p₁.sum + p₂.sum = v := by
          rw [← Multiset.sum_add, Multiset.filter_add_not, q.parts_sum]
        have hu : ∀ i, p₁.sum i ≤ v i := fun i ↦ by
          have := congrFun hsum i
          simp only [Pi.add_apply] at this
          omega
        ⟨⟨p₁.sum, hu⟩,
          ⟨p₁, fun {x} hx ↦ (Multiset.mem_filter.mp hx).2, rfl⟩,
          ⟨p₂, fun {x} hx ↦ by
            have hx' := Multiset.mem_filter.mp hx
            exact (q.parts_mem hx'.1).resolve_left hx'.2,
            funext fun i ↦ by
              have := congrFun hsum i
              simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
              omega⟩⟩
      invFun := fun ⟨u, q₁, q₂⟩ ↦
        ⟨q₁.parts + q₂.parts, fun {x} hx ↦ by
          rcases Multiset.mem_add.mp hx with hx₁ | hx₂
          · exact Or.inl (q₁.parts_mem hx₁)
          · exact Or.inr (q₂.parts_mem hx₂),
          funext fun i ↦ by
            simp only [Multiset.sum_add, Pi.add_apply, q₁.parts_sum, q₂.parts_sum, Pi.sub_apply]
            exact Nat.add_sub_cancel' (u.2 i)⟩
      left_inv := fun q ↦ VectorPartition.ext (Multiset.filter_add_not _ _)
      right_inv := fun ⟨u, q₁, q₂⟩ ↦ by
        dsimp only
        have h1 : (q₁.parts + q₂.parts).filter (· ∈ S₁) = q₁.parts := by
          rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun x hx ↦ q₁.parts_mem hx),
            Multiset.filter_eq_nil.mpr (fun x hx ↦
              Set.disjoint_right.mp hdisj (q₂.parts_mem hx)),
            add_zero]
        have h2 : (q₁.parts + q₂.parts).filter (· ∉ S₁) = q₂.parts := by
          rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun x hx ↦
              not_not.mpr (q₁.parts_mem hx)),
            Multiset.filter_eq_self.mpr (fun x hx ↦
              Set.disjoint_right.mp hdisj (q₂.parts_mem hx)),
            zero_add]
        have hu_eq : ((q₁.parts + q₂.parts).filter (· ∈ S₁)).sum = u.1 := by
          rw [h1, q₁.parts_sum]
        refine Sigma.ext (Subtype.ext hu_eq) ?_
        refine prod_heq_of_heq (congrArg (VectorPartition S₁) hu_eq)
          (congrArg (fun x ↦ VectorPartition S₂ (v - x)) hu_eq) ?_ ?_
        · exact vectorPartition_heq hu_eq h1
        · exact vectorPartition_heq (congrArg (v - ·) hu_eq) h2 }

/-- Disjoint union splitting equivalence for distinct `VectorPartition`s. -/
noncomputable def vectorPartitionDistinctUnionEquiv {D : ℕ} {S₁ S₂ : Set (Fin D → ℕ)}
    (hdisj : Disjoint S₁ S₂) (v : Fin D → ℕ) :
    {q : VectorPartition (S₁ ∪ S₂) v // q.parts.Nodup} ≃
      Σ u : {u : Fin D → ℕ // ∀ i, u i ≤ v i},
        {q₁ : VectorPartition S₁ u.1 // q₁.parts.Nodup} ×
          {q₂ : VectorPartition S₂ (v - u.1) // q₂.parts.Nodup} := by
  classical
  let e1 := (vectorPartitionUnionEquiv hdisj v).subtypeEquiv
    (p := fun q ↦ q.parts.Nodup)
    (q := fun x ↦ x.2.1.parts.Nodup ∧ x.2.2.parts.Nodup) fun q ↦ by
      change q.parts.Nodup ↔
        (q.parts.filter (· ∈ S₁)).Nodup ∧ (q.parts.filter (· ∉ S₁)).Nodup
      conv_lhs => rw [← Multiset.filter_add_not (· ∈ S₁) q.parts]
      rw [Multiset.nodup_add]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
      refine Multiset.disjoint_left.mpr fun {x} hx₁ hx₂ ↦ ?_
      exact (Multiset.mem_filter.mp hx₂).2 (Multiset.mem_filter.mp hx₁).2
  let e2 : {x : Σ u : {u : Fin D → ℕ // ∀ i, u i ≤ v i},
        VectorPartition S₁ u.1 × VectorPartition S₂ (v - u.1) //
          x.2.1.parts.Nodup ∧ x.2.2.parts.Nodup} ≃
      Σ u : {u : Fin D → ℕ // ∀ i, u i ≤ v i},
        {q₁ : VectorPartition S₁ u.1 // q₁.parts.Nodup} ×
          {q₂ : VectorPartition S₂ (v - u.1) // q₂.parts.Nodup} :=
    { toFun := fun ⟨⟨u, q⟩, h1, h2⟩ ↦ ⟨u, ⟨q.1, h1⟩, ⟨q.2, h2⟩⟩
      invFun := fun ⟨u, q₁, q₂⟩ ↦ ⟨⟨u, (q₁.1, q₂.1)⟩, q₁.2, q₂.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact e1.trans e2

private lemma finite_sub_le_vec {D : ℕ} (v : Fin D → ℕ) :
    Finite {u : Fin D → ℕ // ∀ i, u i ≤ v i} :=
  let boxU := {u : Fin D → ℕ // u ∈ Set.univ ∧ ∀ i, u i ≤ v i}
  (finite_boxParts Set.univ v).of_injective
    (fun u ↦ (⟨u.1, Set.mem_univ _, u.2⟩ : boxU))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : boxU → _) h))

private lemma ray_sum_eq_of_sub {D : ℕ} {d₁ d₂ v u : Fin D → ℕ} {m' n' : ℕ}
    (hle : ∀ i, u i ≤ v i) (hm' : u = m' • d₁) (hn' : v - u = n' • d₂) :
    m' • d₁ + n' • d₂ = v := funext fun i ↦ by
  have hm_i := congrFun hm' i
  have hn_i := congrFun hn' i
  simp only [Pi.sub_apply] at hn_i
  have hle_i := hle i
  simp only [Pi.add_apply]
  omega

private lemma natCard_twoRayUnion_of_unique {D : ℕ} {d₁ d₂ v : Fin D → ℕ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hdisj : Disjoint (raySet d₁) (raySet d₂))
    {m n : ℕ} (hle : ∀ i, (m • d₁) i ≤ v i) (hsub : v - m • d₁ = n • d₂)
    (huniq : ∀ m' n' : ℕ, (∀ i, (m' • d₁) i ≤ v i) → m' • d₁ + n' • d₂ = v → m' = m) :
    Nat.card (VectorPartition (raySet d₁ ∪ raySet d₂) v) =
      Fintype.card m.Partition * Fintype.card n.Partition := by
  classical
  have _ : Finite {u : Fin D → ℕ // ∀ i, u i ≤ v i} := finite_sub_le_vec v
  let _ : Fintype {u : Fin D → ℕ // ∀ i, u i ≤ v i} := Fintype.ofFinite _
  have _ : ∀ u : {u : Fin D → ℕ // ∀ i, u i ≤ v i},
      Finite (VectorPartition (raySet d₁) u.1 × VectorPartition (raySet d₂) (v - u.1)) := fun u ↦ by
    have _ := finite_vectorPartition (zero_notMem_raySet hd₁) u.1
    have _ := finite_vectorPartition (zero_notMem_raySet hd₂) (v - u.1)
    infer_instance
  rw [Nat.card_congr (vectorPartitionUnionEquiv hdisj v), Nat.card_sigma]
  let u₀ : {u : Fin D → ℕ // ∀ i, u i ≤ v i} := ⟨m • d₁, hle⟩
  rw [Finset.sum_eq_single u₀]
  · rw [Nat.card_prod, hsub, natCard_rayVectorPartition hd₁ m, natCard_rayVectorPartition hd₂ n]
  · intro u _ hu_ne
    by_cases h1 : ∃ m' : ℕ, u.1 = m' • d₁
    · obtain ⟨m', hm'⟩ := h1
      by_cases h2 : ∃ n' : ℕ, v - u.1 = n' • d₂
      · obtain ⟨n', hn'⟩ := h2
        have hsum := ray_sum_eq_of_sub u.2 hm' hn'
        have hm'_eq := huniq m' n' (fun i ↦ by simpa [hm'] using u.2 i) hsum
        exfalso; apply hu_ne; ext i; rw [hm', hm'_eq]
      · push Not at h2
        rw [Nat.card_prod, natCard_rayVectorPartition_eq_zero_of_notMem hd₂ h2, mul_zero]
    · push Not at h1
      rw [Nat.card_prod, natCard_rayVectorPartition_eq_zero_of_notMem hd₁ h1, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma natCard_twoRayUnion_of_empty {D : ℕ} {d₁ d₂ v : Fin D → ℕ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hdisj : Disjoint (raySet d₁) (raySet d₂))
    (hnone : ∀ m' n' : ℕ, (∀ i, (m' • d₁) i ≤ v i) → m' • d₁ + n' • d₂ = v → False) :
    Nat.card (VectorPartition (raySet d₁ ∪ raySet d₂) v) = 0 := by
  classical
  have _ : Finite {u : Fin D → ℕ // ∀ i, u i ≤ v i} := finite_sub_le_vec v
  let _ : Fintype {u : Fin D → ℕ // ∀ i, u i ≤ v i} := Fintype.ofFinite _
  have _ : ∀ u : {u : Fin D → ℕ // ∀ i, u i ≤ v i},
      Finite (VectorPartition (raySet d₁) u.1 × VectorPartition (raySet d₂) (v - u.1)) := fun u ↦ by
    have _ := finite_vectorPartition (zero_notMem_raySet hd₁) u.1
    have _ := finite_vectorPartition (zero_notMem_raySet hd₂) (v - u.1)
    infer_instance
  rw [Nat.card_congr (vectorPartitionUnionEquiv hdisj v), Nat.card_sigma]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases h1 : ∃ m' : ℕ, u.1 = m' • d₁
  · obtain ⟨m', hm'⟩ := h1
    by_cases h2 : ∃ n' : ℕ, v - u.1 = n' • d₂
    · obtain ⟨n', hn'⟩ := h2
      exact absurd (ray_sum_eq_of_sub u.2 hm' hn')
        (hnone m' n' (fun i ↦ by simpa [hm'] using u.2 i))
    · push Not at h2
      rw [Nat.card_prod, natCard_rayVectorPartition_eq_zero_of_notMem hd₂ h2, mul_zero]
  · push Not at h1
    rw [Nat.card_prod, natCard_rayVectorPartition_eq_zero_of_notMem hd₁ h1, zero_mul]

private lemma natCard_rayDistinct_eq_zero_of_notMem {D : ℕ} {d v : Fin D → ℕ}
    (hd : d ≠ 0) (hv : ∀ k : ℕ, v ≠ k • d) :
    Nat.card {q : VectorPartition (raySet d) v // q.parts.Nodup} = 0 := by
  have hempty : IsEmpty {q : VectorPartition (raySet d) v // q.parts.Nodup} := ⟨fun q ↦ by
    have h0 := natCard_rayVectorPartition_eq_zero_of_notMem hd hv
    have _ : Nonempty (VectorPartition (raySet d) v) := ⟨q.1⟩
    have _ : Finite (VectorPartition (raySet d) v) :=
      finite_vectorPartition (zero_notMem_raySet hd) v
    exact (Nat.card_pos (α := VectorPartition (raySet d) v)).ne' h0⟩
  exact Nat.card_of_isEmpty

private lemma natCard_twoRayUnion_distinct_of_unique {D : ℕ} {d₁ d₂ v : Fin D → ℕ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hdisj : Disjoint (raySet d₁) (raySet d₂))
    {m n : ℕ} (hle : ∀ i, (m • d₁) i ≤ v i) (hsub : v - m • d₁ = n • d₂)
    (huniq : ∀ m' n' : ℕ, (∀ i, (m' • d₁) i ≤ v i) → m' • d₁ + n' • d₂ = v → m' = m) :
    Nat.card {q : VectorPartition (raySet d₁ ∪ raySet d₂) v // q.parts.Nodup} =
      #(Nat.Partition.distincts m) * #(Nat.Partition.distincts n) := by
  classical
  have _ : Finite {u : Fin D → ℕ // ∀ i, u i ≤ v i} := finite_sub_le_vec v
  let _ : Fintype {u : Fin D → ℕ // ∀ i, u i ≤ v i} := Fintype.ofFinite _
  have _ : ∀ u : {u : Fin D → ℕ // ∀ i, u i ≤ v i},
      Finite ({q₁ : VectorPartition (raySet d₁) u.1 // q₁.parts.Nodup} ×
        {q₂ : VectorPartition (raySet d₂) (v - u.1) // q₂.parts.Nodup}) := fun u ↦ by
    have _ := finite_vectorPartition (zero_notMem_raySet hd₁) u.1
    have _ := finite_vectorPartition (zero_notMem_raySet hd₂) (v - u.1)
    infer_instance
  rw [Nat.card_congr (vectorPartitionDistinctUnionEquiv hdisj v), Nat.card_sigma]
  let u₀ : {u : Fin D → ℕ // ∀ i, u i ≤ v i} := ⟨m • d₁, hle⟩
  rw [Finset.sum_eq_single u₀]
  · rw [Nat.card_prod, hsub, natCard_rayVectorPartition_distinct hd₁ m,
      natCard_rayVectorPartition_distinct hd₂ n]
  · intro u _ hu_ne
    by_cases h1 : ∃ m' : ℕ, u.1 = m' • d₁
    · obtain ⟨m', hm'⟩ := h1
      by_cases h2 : ∃ n' : ℕ, v - u.1 = n' • d₂
      · obtain ⟨n', hn'⟩ := h2
        have hsum := ray_sum_eq_of_sub u.2 hm' hn'
        have hm'_eq := huniq m' n' (fun i ↦ by simpa [hm'] using u.2 i) hsum
        exfalso; apply hu_ne; ext i; rw [hm', hm'_eq]
      · push Not at h2
        rw [Nat.card_prod, natCard_rayDistinct_eq_zero_of_notMem hd₂ h2, mul_zero]
    · push Not at h1
      rw [Nat.card_prod, natCard_rayDistinct_eq_zero_of_notMem hd₁ h1, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma natCard_twoRayUnion_distinct_of_empty {D : ℕ} {d₁ d₂ v : Fin D → ℕ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hdisj : Disjoint (raySet d₁) (raySet d₂))
    (hnone : ∀ m' n' : ℕ, (∀ i, (m' • d₁) i ≤ v i) → m' • d₁ + n' • d₂ = v → False) :
    Nat.card {q : VectorPartition (raySet d₁ ∪ raySet d₂) v // q.parts.Nodup} = 0 := by
  classical
  have _ : Finite {u : Fin D → ℕ // ∀ i, u i ≤ v i} := finite_sub_le_vec v
  let _ : Fintype {u : Fin D → ℕ // ∀ i, u i ≤ v i} := Fintype.ofFinite _
  have _ : ∀ u : {u : Fin D → ℕ // ∀ i, u i ≤ v i},
      Finite ({q₁ : VectorPartition (raySet d₁) u.1 // q₁.parts.Nodup} ×
        {q₂ : VectorPartition (raySet d₂) (v - u.1) // q₂.parts.Nodup}) := fun u ↦ by
    have _ := finite_vectorPartition (zero_notMem_raySet hd₁) u.1
    have _ := finite_vectorPartition (zero_notMem_raySet hd₂) (v - u.1)
    infer_instance
  rw [Nat.card_congr (vectorPartitionDistinctUnionEquiv hdisj v), Nat.card_sigma]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases h1 : ∃ m' : ℕ, u.1 = m' • d₁
  · obtain ⟨m', hm'⟩ := h1
    by_cases h2 : ∃ n' : ℕ, v - u.1 = n' • d₂
    · obtain ⟨n', hn'⟩ := h2
      exact absurd (ray_sum_eq_of_sub u.2 hm' hn')
        (hnone m' n' (fun i ↦ by simpa [hm'] using u.2 i))
    · push Not at h2
      rw [Nat.card_prod, natCard_rayDistinct_eq_zero_of_notMem hd₂ h2, mul_zero]
  · push Not at h1
    rw [Nat.card_prod, natCard_rayDistinct_eq_zero_of_notMem hd₁ h1, zero_mul]

private lemma disjoint_rays_12_13 : Disjoint (raySet ![1, 2]) (raySet ![1, 3]) := by
  rw [Set.disjoint_left]
  rintro v ⟨m, hm, rfl⟩ ⟨n, hn, heq⟩
  have h0 := congrFun heq 0; have h1 := congrFun heq 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  omega

private lemma twoLine2D_ray_eq {a b m' n' : ℕ}
    (hs : m' • ![1, 2] + n' • ![1, 3] = ![a, b]) :
    2 * a ≤ b ∧ b ≤ 3 * a ∧ m' = 3 * a - b ∧ n' = b - 2 * a := by
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one] at h0 h1
  omega

/-- Exact 2-line unrestricted 2D count formula for `S₁ = raySet ![1, 2]` and
`S₂ = raySet ![1, 3]`. -/
theorem natCard_twoLine2D (a b : ℕ) :
    Nat.card (VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![a, b]) =
      if 2 * a ≤ b ∧ b ≤ 3 * a then
        Fintype.card (3 * a - b).Partition * Fintype.card (b - 2 * a).Partition
      else 0 := by
  have hd₁ : (![1, 2] : Fin 2 → ℕ) ≠ 0 := by decide
  have hd₂ : (![1, 3] : Fin 2 → ℕ) ≠ 0 := by decide
  by_cases hr : 2 * a ≤ b ∧ b ≤ 3 * a
  · rw [ite_eq_left hr]
    exact natCard_twoRayUnion_of_unique hd₁ hd₂ disjoint_rays_12_13
      (fun i ↦ by fin_cases i <;> simp <;> omega)
      (by ext i; fin_cases i <;> simp <;> omega)
      (fun m' n' _ hs ↦ (twoLine2D_ray_eq hs).2.2.1)
  · rw [ite_eq_right hr]
    exact natCard_twoRayUnion_of_empty hd₁ hd₂ disjoint_rays_12_13
      fun m' n' _ hs ↦ hr ⟨(twoLine2D_ray_eq hs).1, (twoLine2D_ray_eq hs).2.1⟩

/-- Exact 2-line distinct 2D count formula for `S₁ = raySet ![1, 2]` and
`S₂ = raySet ![1, 3]`. -/
theorem natCard_twoLine2D_distinct (a b : ℕ) :
    Nat.card {q : VectorPartition (raySet ![1, 2] ∪ raySet ![1, 3]) ![a, b] // q.parts.Nodup} =
      if 2 * a ≤ b ∧ b ≤ 3 * a then
        #(Nat.Partition.distincts (3 * a - b)) * #(Nat.Partition.distincts (b - 2 * a))
      else 0 := by
  have hd₁ : (![1, 2] : Fin 2 → ℕ) ≠ 0 := by decide
  have hd₂ : (![1, 3] : Fin 2 → ℕ) ≠ 0 := by decide
  by_cases hr : 2 * a ≤ b ∧ b ≤ 3 * a
  · rw [ite_eq_left hr]
    exact natCard_twoRayUnion_distinct_of_unique hd₁ hd₂ disjoint_rays_12_13
      (fun i ↦ by fin_cases i <;> simp <;> omega)
      (by ext i; fin_cases i <;> simp <;> omega)
      (fun m' n' _ hs ↦ (twoLine2D_ray_eq hs).2.2.1)
  · rw [ite_eq_right hr]
    exact natCard_twoRayUnion_distinct_of_empty hd₁ hd₂ disjoint_rays_12_13
      fun m' n' _ hs ↦ hr ⟨(twoLine2D_ray_eq hs).1, (twoLine2D_ray_eq hs).2.1⟩

private lemma twoLine3D_ray_eq {a b c m' n' : ℕ}
    (hs : m' • ![1, 2, 3] + n' • ![1, 3, 4] = ![a, b, c]) :
    2 * a ≤ b ∧ b ≤ 3 * a ∧ c = a + b ∧ m' = 3 * a - b := by
  have h0 := congrFun hs 0; have h1 := congrFun hs 1; have h2 := congrFun hs 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_one] at h0 h1 h2
  omega

/-- Exact 2-line unrestricted 3D count formula for `S₃ = raySet ![1, 2, 3]` and
`S₄ = raySet ![1, 3, 4]`. -/
theorem natCard_twoLine3D (a b c : ℕ) :
    Nat.card (VectorPartition (raySet ![1, 2, 3] ∪ raySet ![1, 3, 4]) ![a, b, c]) =
      if 2 * a ≤ b ∧ b ≤ 3 * a ∧ c = a + b then
        Fintype.card (3 * a - b).Partition * Fintype.card (b - 2 * a).Partition
      else 0 := by
  have hd₁ : (![1, 2, 3] : Fin 3 → ℕ) ≠ 0 := by decide
  have hd₂ : (![1, 3, 4] : Fin 3 → ℕ) ≠ 0 := by decide
  have hdisj : Disjoint (raySet ![1, 2, 3]) (raySet ![1, 3, 4]) := by
    rw [Set.disjoint_left]
    rintro v ⟨m, hm, rfl⟩ ⟨n, hn, heq⟩
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    omega
  by_cases hr : 2 * a ≤ b ∧ b ≤ 3 * a ∧ c = a + b
  · rw [ite_eq_left hr]
    exact natCard_twoRayUnion_of_unique hd₁ hd₂ hdisj
      (fun i ↦ by fin_cases i <;> simp <;> omega)
      (by ext i; fin_cases i <;> simp <;> omega)
      (fun m' n' _ hs ↦ (twoLine3D_ray_eq hs).2.2.2)
  · rw [ite_eq_right hr]
    exact natCard_twoRayUnion_of_empty hd₁ hd₂ hdisj
      fun m' n' _ hs ↦ hr ⟨(twoLine3D_ray_eq hs).1, (twoLine3D_ray_eq hs).2.1,
        (twoLine3D_ray_eq hs).2.2.1⟩

end VectorPartitions

end Papers.arxiv_2309_16094
