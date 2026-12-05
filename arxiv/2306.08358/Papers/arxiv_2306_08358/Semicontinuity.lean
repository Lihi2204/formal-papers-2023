module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "On semi-continuity and
   continuity of the smallest and largest minimizing point of real convex functions with
   applications in probability and statistics", arXiv:2306.08358 (v1),
   https://arxiv.org/abs/2306.08358v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.LowerUpperTopology
public import Papers.arxiv_2306_08358.MinimizerLocation

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability, Semi-Continuity, and Continuity of the Argmin Functionals

This module develops the measurability, semi-continuity, order-topological continuity, net
convergence, discontinuity counterexamples, and measurable-selection continuity theory for the
smallest and largest minimizing-point functionals `ConvexFun.smallestMin` ($\sigma$) and
`ConvexFun.largestMin` ($\tau$) on real convex functions:

1. **Measurability and semi-continuity on $S$ and $S'$**: rational countable-intersection formulas
   `ConvexFun.setOf_smallestMin_le_eq_iInter_rat` and
   `ConvexFun.setOf_le_largestMin_eq_iInter_rat`, closedness of sublevel and superlevel sets,
   cylinder-$\sigma$-algebra measurability (`ConvexFun.measurable_smallestMin`,
   `ConvexFun.measurable_largestMin`), and lower/upper semi-continuity
   (`ConvexFun.lowerSemicontinuous_smallestMin`, `ConvexFun.upperSemicontinuous_largestMin`).
2. **Left-order and right-order topologies on $\mathbb{R}$**: exact open-set characterizations of
   `Topology.lower ℝ` ($\mathcal{O}_<$) and `Topology.upper ℝ` ($\mathcal{O}_>$), failure of $T_1$
   and metrizability, Borel $\sigma$-algebra agreement with standard $\mathbb{R}$, extended-real
   $\liminf$/$\limsup$ filter convergence characterizations, and continuity of $\sigma$ into
   `Topology.WithUpper ℝ` and $\tau$ into `Topology.WithLower ℝ`.
3. **Subspace restrictions and filter/net convergence**: measurability and order-topological
   continuity on arbitrary subsets $U \subseteq S$ or $U \subseteq S'$, $\liminf$/$\limsup$ bounds
   under pointwise convergence, convergence of $\sigma$ and $\tau$ when the limit lies in $S_u$,
   and ambient continuity of $\sigma$ on $S$ and $\tau$ on $S'$ at every $f$ with $f \in S_u$.
4. **Discontinuity counterexample**: the sequence `ConvexFun.discontExampleSeq` converging globally
   uniformly to `ConvexFun.flatTube 0 1` while $\tau(f_n) = 0 \ne 1 = \tau(f)$, witnessing that
   neither $\tau$ nor $\sigma$ is continuous in the Euclidean topology on $\mathbb{R}$.
5. **Uniqueness subspace $S_u$ and measurable selections**: Euclidean continuity on $S_u$, the
   measurable argmin-selection predicate `ConvexFun.IsMeasurableArgminSelection` with concrete
   selections ($\sigma$, $\tau$, midpoint), order-topological and Euclidean convergence/continuity
   of selections, and trace measurability of $S_u$ in $S^*$.

## Main declarations

* `isOpen_lower_real_iff`, `isOpen_withLower_real_iff`,
  `isOpen_upper_real_iff`, `isOpen_withUpper_real_iff`.
* `not_t1Space_withLower_real`, `not_metrizableSpace_withLower_real`,
  `not_t1Space_withUpper_real`, `not_metrizableSpace_withUpper_real`.
* `borel_withUpper_real_eq`, `borel_withLower_real_eq`,
  `measurable_toUpper_iff`, `measurable_toLower_iff`.
* `tendsto_toUpper_iff_le_liminf`, `tendsto_toLower_iff_limsup_le`,
  `tendsto_toUpper_and_toLower_iff_tendsto`.
* `ConvexFun.setOf_smallestMin_le_eq_iInter_rat`, `ConvexFun.setOf_le_largestMin_eq_iInter_rat`,
  `ConvexFun.isClosed_setOf_smallestMin_le`, `ConvexFun.isClosed_setOf_le_largestMin`,
  `ConvexFun.measurable_smallestMin`, `ConvexFun.lowerSemicontinuous_smallestMin`,
  `ConvexFun.measurable_largestMin`, `ConvexFun.upperSemicontinuous_largestMin`.
* `ConvexFun.continuous_toUpper_smallestMin`, `ConvexFun.continuous_toLower_largestMin`,
  `ConvexFun.measurable_smallestMin_restrict`, `ConvexFun.continuous_toUpper_smallestMin_restrict`,
  `ConvexFun.measurable_largestMin_restrict`, `ConvexFun.continuous_toLower_largestMin_restrict`.
* `ConvexFun.le_liminf_smallestMin_of_tendsto`, `ConvexFun.limsup_largestMin_le_of_tendsto`,
  `ConvexFun.tendsto_smallestMin_of_uniqueMinSet`, `ConvexFun.tendsto_largestMin_of_uniqueMinSet`,
  `ConvexFun.continuousAt_smallestMin_of_mem_uniqueMinSet`,
  `ConvexFun.continuousAt_largestMin_of_mem_uniqueMinSet`.
* `ConvexFun.discontExampleSeq`, `ConvexFun.tendstoUniformly_discontExampleSeq`,
  `ConvexFun.not_continuousAt_largestMin_flatTube`, `ConvexFun.not_continuous_largestMin`,
  `ConvexFun.not_continuousAt_smallestMin_timeRev_flatTube`, `ConvexFun.not_continuous_smallestMin`.
* `ConvexFun.continuous_smallestMin_uniqueToSmallest`,
  `ConvexFun.continuous_largestMin_uniqueToLargest`, `ConvexFun.IsMeasurableArgminSelection`,
  `ConvexFun.measurableSet_uniqueMinSet_in_compactMinSet`.

## Source correspondence

* Section 2, Proposition `\label{semi}` (lines 293–323):
  `ConvexFun.setOf_smallestMin_le_eq_iInter_rat`, `ConvexFun.setOf_le_largestMin_eq_iInter_rat`,
  `ConvexFun.isClosed_setOf_smallestMin_le`, `ConvexFun.isClosed_setOf_le_largestMin`,
  `ConvexFun.measurable_smallestMin`, `ConvexFun.lowerSemicontinuous_smallestMin`,
  `ConvexFun.measurable_largestMin`, `ConvexFun.upperSemicontinuous_largestMin`.
* Section 2, Corollary `\label{ordertop}` (lines 329–338) and Section 3 order-topology properties
  (lines 372–376, 639): `isOpen_lower_real_iff`, `isOpen_withLower_real_iff`,
  `isOpen_upper_real_iff`, `isOpen_withUpper_real_iff`,
  `not_t1Space_withLower_real`, `not_metrizableSpace_withLower_real`,
  `not_t1Space_withUpper_real`, `not_metrizableSpace_withUpper_real`,
  `borel_withUpper_real_eq`, `borel_withLower_real_eq`,
  `measurable_toUpper_iff`, `measurable_toLower_iff`,
  `tendsto_toUpper_iff_le_liminf`, `tendsto_toLower_iff_limsup_le`,
  `tendsto_toUpper_and_toLower_iff_tendsto`,
  `ConvexFun.continuous_toUpper_smallestMin`, `ConvexFun.continuous_toLower_largestMin`.
* Section 2, Remark `\label{U}` (lines 342–348): `ConvexFun.measurable_smallestMin_restrict`,
  `ConvexFun.continuous_toUpper_smallestMin_restrict`,
  `ConvexFun.lowerSemicontinuous_smallestMin_restrict`,
  `ConvexFun.measurable_largestMin_restrict`, `ConvexFun.continuous_toLower_largestMin_restrict`,
  `ConvexFun.upperSemicontinuous_largestMin_restrict`.
* Section 2, Corollary `\label{netconv}` (lines 358–368) and ambient continuity at $S_u$:
  `ConvexFun.le_liminf_smallestMin_of_tendsto`, `ConvexFun.limsup_largestMin_le_of_tendsto`,
  `ConvexFun.tendsto_smallestMin_of_uniqueMinSet`, `ConvexFun.tendsto_largestMin_of_uniqueMinSet`,
  `ConvexFun.continuousAt_smallestMin_of_mem_uniqueMinSet`,
  `ConvexFun.continuousAt_largestMin_of_mem_uniqueMinSet`.
* Section 2, Example (lines 396–411): `ConvexFun.discontExampleSeq`,
  `ConvexFun.discontExampleSeq_of_lt_zero`, `ConvexFun.discontExampleSeq_of_mem_Icc`,
  `ConvexFun.discontExampleSeq_of_gt`, `ConvexFun.tendstoUniformly_discontExampleSeq`,
  `ConvexFun.argminSet_discontExampleSeq`, `ConvexFun.largestMin_discontExampleSeq`,
  `ConvexFun.not_continuousAt_largestMin_flatTube`, `ConvexFun.not_continuous_largestMin`,
  `ConvexFun.not_continuousAt_smallestMin_timeRev_flatTube`, `ConvexFun.not_continuous_smallestMin`.
* Section 2, Corollary `\label{cont}` (lines 419–424), measurable selections (lines 428–433), and
  Lemma `\label{Sumb}` (lines 435–440): `ConvexFun.continuous_smallestMin_uniqueToSmallest`,
  `ConvexFun.continuous_largestMin_uniqueToLargest`, `ConvexFun.IsMeasurableArgminSelection`,
  `ConvexFun.isMeasurableArgminSelection_smallestMin`,
  `ConvexFun.isMeasurableArgminSelection_largestMin`,
  `ConvexFun.isMeasurableArgminSelection_midpoint`, `ConvexFun.smallestMin_le_of_argminSelection`,
  `ConvexFun.le_largestMin_of_argminSelection`,
  `ConvexFun.tendsto_toUpper_argminSelection_of_tendsto`,
  `ConvexFun.tendsto_toLower_argminSelection_of_tendsto`,
  `ConvexFun.tendsto_argminSelection_of_uniqueMinSet`,
  `ConvexFun.continuousAt_of_argminSelection_of_mem_uniqueMinSet`,
  `ConvexFun.continuous_comp_uniqueToCompact_of_argminSelection`,
  `ConvexFun.measurableSet_uniqueMinSet_in_compactMinSet`.

## Formalization Notes

* In the proof of Proposition `\label{semi}` (line 321 of `arXiv:2306.08358v1`), the displayed
  superlevel intersection for $\tau$ writes $\bigcap_{x < t \in \mathbb{Q}}$ instead of
  $\bigcap_{t < x,\, t \in \mathbb{Q}}$ immediately after citing
  $D^- f(x) = \sup_{t < x} \frac{f(t) - f(x)}{t - x}$; `ConvexFun.setOf_le_largestMin_eq_iInter_rat`
  uses the intended rational range `(q : ℝ) < x`. Similarly, Corollary `\label{netconv}`(2) (line
  364) prints the subscript $\tau(f_n)$ for the net $\tau(f_\alpha)$.
-/

public section

open Filter Set
open scoped Topology MeasureTheory

namespace Papers.arxiv_2306_08358

open Topology

/-! ### Left-order and right-order topologies on `ℝ` -/

section OrderTopologies

/-- Open sets in the left-order topology `Topology.lower ℝ` (`𝒪_<`) are precisely `∅`, `Set.univ`,
and the open left-rays `Set.Iio x = (-∞, x)` for `x : ℝ`. -/
theorem isOpen_lower_real_iff {U : Set ℝ} :
    IsOpen[Topology.lower ℝ] U ↔ U = ∅ ∨ U = Set.univ ∨ ∃ x : ℝ, U = Set.Iio x := by
  rw [← WithLower.isOpen_preimage_ofLower]
  constructor
  · intro hV
    have hU_open : IsOpen U := by
      convert WithLower.continuous_toLower.isOpen_preimage _ hV
      ext x; simp
    have hlow_V : IsLowerSet (WithLower.ofLower ⁻¹' U) := IsLower.isLowerSet_of_isOpen hV
    have hlow : IsLowerSet U := fun a b hba ha ↦ hlow_V (WithLower.toLower_le_toLower.2 hba) ha
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · by_cases hbdd : BddAbove U
      · refine Or.inr (Or.inr ⟨sSup U, Subset.antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)⟩)
        · refine lt_of_le_of_ne (le_csSup hbdd ha) ?_
          rintro rfl
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open (sSup U) ha
          have hmem : sSup U + ε / 2 ∈ U := hball (by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
            linarith)
          linarith [le_csSup hbdd hmem]
        · obtain ⟨b, hbU, hab⟩ := (lt_csSup_iff hbdd hne).1 ha
          exact hlow hab.le hbU
      · refine Or.inr (Or.inl (eq_univ_iff_forall.2 fun a ↦ ?_))
        obtain ⟨b, hbU, hab⟩ := not_bddAbove_iff.1 hbdd a
        exact hlow hab.le hbU
  · rintro (rfl | rfl | ⟨x, rfl⟩)
    · simp
    · simp
    · have heq : WithLower.ofLower ⁻¹' Set.Iio x = Set.Iio (WithLower.toLower x) := rfl
      rw [heq]
      exact isOpen_Iio

/-- Open sets in `WithLower ℝ` (`(ℝ, 𝒪_<)`) are precisely `∅`, `Set.univ`, and `Set.Iio x`. -/
theorem isOpen_withLower_real_iff {U : Set (WithLower ℝ)} :
    IsOpen U ↔ U = ∅ ∨ U = Set.univ ∨ ∃ x : WithLower ℝ, U = Set.Iio x := by
  rw [WithLower.isOpen_def, isOpen_lower_real_iff]
  refine or_congr ((WithLower.toLower.preimage_eq_iff_eq_image _ _).trans (by simp))
    (or_congr ((WithLower.toLower.preimage_eq_iff_eq_image _ _).trans (by simp)) ?_)
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨WithLower.toLower x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨WithLower.ofLower x, ?_⟩⟩
  · ext y; exact Set.ext_iff.1 hx (WithLower.ofLower y)
  · ext y; exact Set.ext_iff.1 hx (WithLower.toLower y)

/-- Open sets in the right-order topology `Topology.upper ℝ` (`𝒪_>`) are precisely `∅`, `Set.univ`,
and the open right-rays `Set.Ioi x = (x, ∞)` for `x : ℝ`. -/
theorem isOpen_upper_real_iff {U : Set ℝ} :
    IsOpen[Topology.upper ℝ] U ↔ U = ∅ ∨ U = Set.univ ∨ ∃ x : ℝ, U = Set.Ioi x := by
  change IsOpen (WithUpper.ofUpper ⁻¹' U) ↔ U = ∅ ∨ U = Set.univ ∨ ∃ x : ℝ, U = Set.Ioi x
  constructor
  · intro hV
    have hU_open : IsOpen U := by
      convert WithUpper.continuous_toUpper.isOpen_preimage _ hV
      ext x; simp
    have hupp_V : IsUpperSet (WithUpper.ofUpper ⁻¹' U) := IsUpper.isUpperSet_of_isOpen hV
    have hupp : IsUpperSet U := fun a b hab ha ↦ hupp_V (WithUpper.toUpper_le_toUpper.2 hab) ha
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · by_cases hbdd : BddBelow U
      · refine Or.inr (Or.inr ⟨sInf U, Subset.antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)⟩)
        · refine lt_of_le_of_ne (csInf_le hbdd ha) ?_
          intro heq
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open a ha
          have hmem : a - ε / 2 ∈ U := hball (by
            rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
              abs_of_pos (half_pos hε)]
            linarith)
          linarith [csInf_le hbdd hmem, heq]
        · obtain ⟨b, hbU, hba⟩ := (csInf_lt_iff hbdd hne).1 ha
          exact hupp hba.le hbU
      · refine Or.inr (Or.inl (eq_univ_iff_forall.2 fun a ↦ ?_))
        obtain ⟨b, hbU, hba⟩ := not_bddBelow_iff.1 hbdd a
        exact hupp hba.le hbU
  · rintro (rfl | rfl | ⟨x, rfl⟩)
    · simp
    · simp
    · have heq : WithUpper.ofUpper ⁻¹' Set.Ioi x = Set.Ioi (WithUpper.toUpper x) := rfl
      rw [heq]
      exact isOpen_Ioi

/-- Open sets in `WithUpper ℝ` (`(ℝ, 𝒪_>)`) are precisely `∅`, `Set.univ`, and `Set.Ioi x`. -/
theorem isOpen_withUpper_real_iff {U : Set (WithUpper ℝ)} :
    IsOpen U ↔ U = ∅ ∨ U = Set.univ ∨ ∃ x : WithUpper ℝ, U = Set.Ioi x := by
  change IsOpen[Topology.upper ℝ] (WithUpper.toUpper ⁻¹' U) ↔ _
  rw [isOpen_upper_real_iff]
  refine or_congr ((WithUpper.toUpper.preimage_eq_iff_eq_image _ _).trans (by simp))
    (or_congr ((WithUpper.toUpper.preimage_eq_iff_eq_image _ _).trans (by simp)) ?_)
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨WithUpper.toUpper x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨WithUpper.ofUpper x, ?_⟩⟩
  · ext y; exact Set.ext_iff.1 hx (WithUpper.ofUpper y)
  · ext y; exact Set.ext_iff.1 hx (WithUpper.toUpper y)

/-- `WithLower ℝ` (`(ℝ, 𝒪_<)`) is not a `T₁` topological space. -/
theorem not_t1Space_withLower_real : ¬ T1Space (WithLower ℝ) := by
  intro h
  have hcl : closure ({WithLower.toLower (0 : ℝ)} : Set (WithLower ℝ)) =
      {WithLower.toLower (0 : ℝ)} := isClosed_singleton.closure_eq
  rw [IsLower.closure_singleton] at hcl
  have hmem : WithLower.toLower (1 : ℝ) ∈ Set.Ici (WithLower.toLower (0 : ℝ)) :=
    WithLower.toLower_le_toLower.2 zero_le_one
  rw [hcl, mem_singleton_iff, WithLower.toLower_inj] at hmem
  norm_num at hmem

/-- `WithLower ℝ` (`(ℝ, 𝒪_<)`) is not metrizable. -/
theorem not_metrizableSpace_withLower_real : ¬ TopologicalSpace.MetrizableSpace (WithLower ℝ) :=
  fun _ ↦ not_t1Space_withLower_real inferInstance

/-- `WithUpper ℝ` (`(ℝ, 𝒪_>)`) is not a `T₁` topological space. -/
theorem not_t1Space_withUpper_real : ¬ T1Space (WithUpper ℝ) := by
  intro h
  have hcl : closure ({WithUpper.toUpper (0 : ℝ)} : Set (WithUpper ℝ)) =
      {WithUpper.toUpper (0 : ℝ)} := isClosed_singleton.closure_eq
  rw [IsUpper.closure_singleton] at hcl
  have hmem : WithUpper.toUpper (-1 : ℝ) ∈ Set.Iic (WithUpper.toUpper (0 : ℝ)) :=
    WithUpper.toUpper_le_toUpper.2 (by norm_num)
  rw [hcl, mem_singleton_iff, WithUpper.toUpper_inj] at hmem
  norm_num at hmem

/-- `WithUpper ℝ` (`(ℝ, 𝒪_>)`) is not metrizable. -/
theorem not_metrizableSpace_withUpper_real : ¬ TopologicalSpace.MetrizableSpace (WithUpper ℝ) :=
  fun _ ↦ not_t1Space_withUpper_real inferInstance

/-- The Borel `σ`-algebra of the right-order topology `WithUpper ℝ` (`(ℝ, 𝒪_>)`) coincides with the
pullback of the standard Borel `σ`-algebra on `ℝ`. -/
theorem borel_withUpper_real_eq :
    borel (WithUpper ℝ) = MeasurableSpace.comap WithUpper.ofUpper inferInstance := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_) ?_
  · exact ⟨WithUpper.toUpper ⁻¹' U,
      (WithUpper.continuous_toUpper.isOpen_preimage _ hU).measurableSet, by ext x; simp⟩
  · have hR : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (Set.range Set.Ioi) :=
      (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ioi ℝ)
    rw [hR, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have heq : WithUpper.ofUpper ⁻¹' Set.Ioi x = Set.Ioi (WithUpper.toUpper x) := rfl
    rw [heq]
    exact MeasurableSpace.measurableSet_generateFrom
      (show IsOpen (Set.Ioi (WithUpper.toUpper x)) from isOpen_Ioi)

/-- The Borel `σ`-algebra of the left-order topology `WithLower ℝ` (`(ℝ, 𝒪_<)`) coincides with the
pullback of the standard Borel `σ`-algebra on `ℝ`. -/
theorem borel_withLower_real_eq :
    borel (WithLower ℝ) = MeasurableSpace.comap WithLower.ofLower inferInstance := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun U hU ↦ ?_) ?_
  · exact ⟨WithLower.toLower ⁻¹' U,
      (WithLower.continuous_toLower.isOpen_preimage _ hU).measurableSet, by ext x; simp⟩
  · have hR : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (Set.range Set.Iio) :=
      (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iio ℝ)
    rw [hR, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have heq : WithLower.ofLower ⁻¹' Set.Iio x = Set.Iio (WithLower.toLower x) := rfl
    rw [heq]
    exact MeasurableSpace.measurableSet_generateFrom
      (show IsOpen (Set.Iio (WithLower.toLower x)) from isOpen_Iio)

/-- A map into `WithUpper ℝ` equipped with its Borel `σ`-algebra is measurable if and only if the
underlying real-valued map is Borel measurable. -/
theorem measurable_toUpper_iff {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ} :
    Measurable[_, borel (WithUpper ℝ)] (fun ω ↦ WithUpper.toUpper (Z ω)) ↔ Measurable Z := by
  rw [borel_withUpper_real_eq, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  have hcomp : WithUpper.ofUpper ∘ (fun ω ↦ WithUpper.toUpper (Z ω)) = Z := rfl
  rw [hcomp, ← measurable_iff_comap_le]

/-- A map into `WithLower ℝ` equipped with its Borel `σ`-algebra is measurable if and only if the
underlying real-valued map is Borel measurable. -/
theorem measurable_toLower_iff {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ} :
    Measurable[_, borel (WithLower ℝ)] (fun ω ↦ WithLower.toLower (Z ω)) ↔ Measurable Z := by
  rw [borel_withLower_real_eq, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  have hcomp : WithLower.ofLower ∘ (fun ω ↦ WithLower.toLower (Z ω)) = Z := rfl
  rw [hcomp, ← measurable_iff_comap_le]

/-- Filter convergence `y α → x` in `WithUpper ℝ` (`(ℝ, 𝒪_>)`) holds if and only if
`(x : EReal) ≤ liminf (y α : EReal)`. -/
theorem tendsto_toUpper_iff_le_liminf {I : Type*} {l : Filter I} {y : I → ℝ} {x : ℝ} :
    Filter.Tendsto (fun α ↦ WithUpper.toUpper (y α)) l (𝓝 (WithUpper.toUpper x)) ↔
      (x : EReal) ≤ Filter.liminf (fun α ↦ (y α : EReal)) l := by
  rw [IsUpper.tendsto_nhds_iff_lt, le_liminf_iff]
  constructor
  · intro h b hb
    induction b using EReal.rec with
    | bot => exact Eventually.of_forall fun α ↦ EReal.bot_lt_coe (y α)
    | coe r =>
      simpa only [EReal.coe_lt_coe_iff, WithUpper.toUpper_lt_toUpper] using
        h (WithUpper.toUpper r) (WithUpper.toUpper_lt_toUpper.2 (EReal.coe_lt_coe_iff.1 hb))
    | top => exact (not_top_lt hb).elim
  · intro h b hb
    have hlt : ((WithUpper.ofUpper b : ℝ) : EReal) < (x : EReal) :=
      EReal.coe_lt_coe_iff.2 hb
    exact (h ((WithUpper.ofUpper b : ℝ) : EReal) hlt).mono fun α hα ↦ by
      simpa [← WithUpper.ofUpper_lt_ofUpper] using EReal.coe_lt_coe_iff.1 hα

/-- Filter convergence `y α → x` in `WithLower ℝ` (`(ℝ, 𝒪_<)`) holds if and only if
`limsup (y α : EReal) ≤ (x : EReal)`. -/
theorem tendsto_toLower_iff_limsup_le {I : Type*} {l : Filter I} {y : I → ℝ} {x : ℝ} :
    Filter.Tendsto (fun α ↦ WithLower.toLower (y α)) l (𝓝 (WithLower.toLower x)) ↔
      Filter.limsup (fun α ↦ (y α : EReal)) l ≤ (x : EReal) := by
  rw [IsLower.tendsto_nhds_iff_lt, limsup_le_iff]
  constructor
  · intro h b hb
    induction b using EReal.rec with
    | bot => exact (not_lt_bot hb).elim
    | coe r =>
      simpa only [EReal.coe_lt_coe_iff, WithLower.toLower_lt_toLower] using
        h (WithLower.toLower r) (WithLower.toLower_lt_toLower.2 (EReal.coe_lt_coe_iff.1 hb))
    | top => exact Eventually.of_forall fun α ↦ EReal.coe_lt_top (y α)
  · intro h b hb
    have hlt : (x : EReal) < ((WithLower.ofLower b : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 hb
    exact (h ((WithLower.ofLower b : ℝ) : EReal) hlt).mono fun α hα ↦ by
      simpa [← WithLower.ofLower_lt_ofLower] using EReal.coe_lt_coe_iff.1 hα

/-- A family `y : I → ℝ` converges along `l` in both `WithUpper ℝ` (`𝒪_>`) and `WithLower ℝ`
(`𝒪_<`) to `x` if and only if it converges to `x` in the standard Euclidean topology on `ℝ`. -/
theorem tendsto_toUpper_and_toLower_iff_tendsto {I : Type*} {l : Filter I} {y : I → ℝ} {x : ℝ} :
    (Filter.Tendsto (fun α ↦ WithUpper.toUpper (y α)) l (𝓝 (WithUpper.toUpper x)) ∧
      Filter.Tendsto (fun α ↦ WithLower.toLower (y α)) l (𝓝 (WithLower.toLower x))) ↔
      Filter.Tendsto y l (𝓝 x) := by
  rw [IsUpper.tendsto_nhds_iff_lt, IsLower.tendsto_nhds_iff_lt, tendsto_order]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun r hr ↦ h₁ (WithUpper.toUpper r) hr,
    fun r hr ↦ h₂ (WithLower.toLower r) hr⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun b hb ↦ h₁ (WithUpper.ofUpper b) hb,
      fun b hb ↦ h₂ (WithLower.ofLower b) hb⟩⟩

end OrderTopologies

namespace ConvexFun

private lemma continuous_subtype_eval {U : Set ConvexFun} (t : ℝ) :
    Continuous (fun f : U ↦ f.1 t) := by
  simpa only [Function.comp_def, eval_apply] using (continuous_eval t).comp continuous_subtype_val

private lemma measurable_subtype_eval {U : Set ConvexFun} (t : ℝ) :
    Measurable (fun f : U ↦ f.1 t) := by
  simpa only [Function.comp_def, eval_apply] using (measurable_eval t).comp measurable_subtype_coe

/-! ### Measurability and semi-continuity of `smallestMin` and `largestMin` -/

/-- Rational countable-intersection representation of the sublevel set `{f ∈ S | σ(f) ≤ x}`:
`σ(f) ≤ x` holds iff `0 ≤ f q - f x` for all `q : ℚ` with `x < q`. -/
theorem setOf_smallestMin_le_eq_iInter_rat (x : ℝ) :
    {f : smallestMinSet | smallestMin f ≤ x} =
      ⋂ (q : ℚ) (_ : x < (q : ℝ)), {f : smallestMinSet | 0 ≤ f.1 (q : ℝ) - f.1 x} := by
  ext f
  simp only [mem_ofPred_eq, mem_iInter, sub_nonneg]
  rw [smallestMin_le_iff_forall_of_dense f Rat.denseRange_cast x, forall_mem_range]

/-- Rational countable-intersection representation of the superlevel set `{f ∈ S' | x ≤ τ(f)}`:
`x ≤ τ(f)` holds iff `0 ≤ f q - f x` for all `q : ℚ` with `q < x`. -/
theorem setOf_le_largestMin_eq_iInter_rat (x : ℝ) :
    {f : largestMinSet | x ≤ largestMin f} =
      ⋂ (q : ℚ) (_ : (q : ℝ) < x), {f : largestMinSet | 0 ≤ f.1 (q : ℝ) - f.1 x} := by
  ext f
  simp only [mem_ofPred_eq, mem_iInter, sub_nonneg]
  rw [le_largestMin_iff_forall_of_dense f Rat.denseRange_cast x, forall_mem_range]

/-- For every `x : ℝ`, `{f ∈ S | σ(f) ≤ x}` is closed in the subspace topology `𝒯_S`. -/
theorem isClosed_setOf_smallestMin_le (x : ℝ) :
    IsClosed {f : smallestMinSet | smallestMin f ≤ x} := by
  rw [setOf_smallestMin_le_eq_iInter_rat x]
  refine isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le continuous_const
    ((continuous_subtype_eval (q : ℝ)).sub (continuous_subtype_eval x))

/-- For every `x : ℝ`, `{f ∈ S' | x ≤ τ(f)}` is closed in the subspace topology `𝒯_{S'}`. -/
theorem isClosed_setOf_le_largestMin (x : ℝ) :
    IsClosed {f : largestMinSet | x ≤ largestMin f} := by
  rw [setOf_le_largestMin_eq_iInter_rat x]
  refine isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le continuous_const
    ((continuous_subtype_eval (q : ℝ)).sub (continuous_subtype_eval x))

/-- The smallest-minimizer functional `σ : S → ℝ` is `(𝒞_S, ℬ(ℝ))`-measurable. -/
@[fun_prop]
theorem measurable_smallestMin : Measurable smallestMin := by
  refine measurable_of_Iic fun x ↦ ?_
  change MeasurableSet {f : smallestMinSet | smallestMin f ≤ x}
  rw [setOf_smallestMin_le_eq_iInter_rat x]
  refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le measurable_const
    ((measurable_subtype_eval (q : ℝ)).sub (measurable_subtype_eval x))

/-- The smallest-minimizer functional `σ : S → ℝ` is lower semicontinuous with respect to `𝒯_S`. -/
theorem lowerSemicontinuous_smallestMin : LowerSemicontinuous smallestMin :=
  lowerSemicontinuous_iff_isClosed_preimage.2 isClosed_setOf_smallestMin_le

/-- The largest-minimizer functional `τ : S' → ℝ` is `(𝒞_{S'}, ℬ(ℝ))`-measurable. -/
@[fun_prop]
theorem measurable_largestMin : Measurable largestMin := by
  refine measurable_of_Ici fun x ↦ ?_
  change MeasurableSet {f : largestMinSet | x ≤ largestMin f}
  rw [setOf_le_largestMin_eq_iInter_rat x]
  refine MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le measurable_const
    ((measurable_subtype_eval (q : ℝ)).sub (measurable_subtype_eval x))

/-- The largest-minimizer functional `τ : S' → ℝ` is upper semicontinuous with respect to
`𝒯_{S'}`. -/
theorem upperSemicontinuous_largestMin : UpperSemicontinuous largestMin :=
  upperSemicontinuous_iff_isClosed_preimage.2 isClosed_setOf_le_largestMin

/-! ### Continuity into the order topologies and subspace restrictions -/

/-- `σ : (S, 𝒯_S) → (ℝ, 𝒪_>)` is continuous into the right-order topology `WithUpper ℝ`. -/
@[continuity, fun_prop]
theorem continuous_toUpper_smallestMin :
    Continuous (fun f : smallestMinSet ↦ WithUpper.toUpper (smallestMin f)) :=
  IsUpper.continuous_iff_Iic.2 fun a ↦ isClosed_setOf_smallestMin_le (WithUpper.ofUpper a)

/-- `τ : (S', 𝒯_{S'}) → (ℝ, 𝒪_<)` is continuous into the left-order topology `WithLower ℝ`. -/
@[continuity, fun_prop]
theorem continuous_toLower_largestMin :
    Continuous (fun f : largestMinSet ↦ WithLower.toLower (largestMin f)) :=
  IsLower.continuous_iff_Ici.2 fun a ↦ isClosed_setOf_le_largestMin (WithLower.ofLower a)

/-- On any subset `U ⊆ S`, the restriction of `σ` to `(U, 𝒞_U)` is Borel measurable. -/
@[fun_prop]
theorem measurable_smallestMin_restrict {U : Set ConvexFun} (hU : U ⊆ smallestMinSet) :
    Measurable (fun f : U ↦ smallestMin ⟨f.1, hU f.2⟩) :=
  measurable_smallestMin.comp (Measurable.subtype_mk measurable_subtype_coe)

/-- On any subset `U ⊆ S`, the restriction of `σ` to `(U, 𝒯_U)` is continuous into `WithUpper ℝ`. -/
@[continuity, fun_prop]
theorem continuous_toUpper_smallestMin_restrict {U : Set ConvexFun} (hU : U ⊆ smallestMinSet) :
    Continuous (fun f : U ↦ WithUpper.toUpper (smallestMin ⟨f.1, hU f.2⟩)) :=
  continuous_toUpper_smallestMin.comp (continuous_subtype_val.subtype_mk _)

/-- On any subset `U ⊆ S`, the restriction of `σ` to `(U, 𝒯_U)` is lower semicontinuous. -/
theorem lowerSemicontinuous_smallestMin_restrict {U : Set ConvexFun} (hU : U ⊆ smallestMinSet) :
    LowerSemicontinuous (fun f : U ↦ smallestMin ⟨f.1, hU f.2⟩) :=
  lowerSemicontinuous_smallestMin.comp (continuous_subtype_val.subtype_mk _)

/-- On any subset `U ⊆ S'`, the restriction of `τ` to `(U, 𝒞_U)` is Borel measurable. -/
@[fun_prop]
theorem measurable_largestMin_restrict {U : Set ConvexFun} (hU : U ⊆ largestMinSet) :
    Measurable (fun f : U ↦ largestMin ⟨f.1, hU f.2⟩) :=
  measurable_largestMin.comp (Measurable.subtype_mk measurable_subtype_coe)

/-- On any subset `U ⊆ S'`, the restriction of `τ` to `(U, 𝒯_U)` is continuous into `WithLower ℝ`.
-/
@[continuity, fun_prop]
theorem continuous_toLower_largestMin_restrict {U : Set ConvexFun} (hU : U ⊆ largestMinSet) :
    Continuous (fun f : U ↦ WithLower.toLower (largestMin ⟨f.1, hU f.2⟩)) :=
  continuous_toLower_largestMin.comp (continuous_subtype_val.subtype_mk _)

/-- On any subset `U ⊆ S'`, the restriction of `τ` to `(U, 𝒯_U)` is upper semicontinuous. -/
theorem upperSemicontinuous_largestMin_restrict {U : Set ConvexFun} (hU : U ⊆ largestMinSet) :
    UpperSemicontinuous (fun f : U ↦ largestMin ⟨f.1, hU f.2⟩) :=
  upperSemicontinuous_largestMin.comp (continuous_subtype_val.subtype_mk _)

/-! ### Filter/net convergence of `smallestMin` and `largestMin` and ambient continuity at `S_u` -/

/-- If `g : I → S` converges pointwise on `ℝ` along `l` to `f ∈ S`, then
`(σ(f) : EReal) ≤ liminf (σ(g α) : EReal)`. -/
theorem le_liminf_smallestMin_of_tendsto {I : Type*} {l : Filter I} {g : I → smallestMinSet}
    {f : smallestMinSet} (hconv : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    (smallestMin f : EReal) ≤ Filter.liminf (fun α ↦ (smallestMin (g α) : EReal)) l := by
  have hgf : Filter.Tendsto g l (𝓝 f) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 (tendsto_iff_forall_eval_tendsto.2 hconv)
  exact tendsto_toUpper_iff_le_liminf.1 ((continuous_toUpper_smallestMin.tendsto f).comp hgf)

/-- If `g : I → S'` converges pointwise on `ℝ` along `l` to `f ∈ S'`, then
`limsup (τ(g α) : EReal) ≤ (τ(f) : EReal)`. -/
theorem limsup_largestMin_le_of_tendsto {I : Type*} {l : Filter I} {g : I → largestMinSet}
    {f : largestMinSet} (hconv : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.limsup (fun α ↦ (largestMin (g α) : EReal)) l ≤ (largestMin f : EReal) := by
  have hgf : Filter.Tendsto g l (𝓝 f) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 (tendsto_iff_forall_eval_tendsto.2 hconv)
  exact tendsto_toLower_iff_limsup_le.1 ((continuous_toLower_largestMin.tendsto f).comp hgf)

/-- If `g : I → S^*` converges pointwise on `ℝ` along `l` to `f ∈ S_u`, then `σ(g α) → σ(f)` in
the Euclidean topology on `ℝ`. -/
theorem tendsto_smallestMin_of_uniqueMinSet {I : Type*} {l : Filter I} {g : I → compactMinSet}
    {f : uniqueMinSet} (hconv : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ smallestMin (compactToSmallest (g α))) l
      (𝓝 (smallestMin (uniqueToSmallest f))) := by
  have hconvS : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (compactToSmallest (g α)).1 t) l
      (𝓝 ((uniqueToSmallest f).1 t)) := by simpa using hconv
  have hconvL : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (compactToLargest (g α)).1 t) l
      (𝓝 ((uniqueToLargest f).1 t)) := by simpa using hconv
  refine tendsto_toUpper_and_toLower_iff_tendsto.1 ⟨?_, ?_⟩
  · exact tendsto_toUpper_iff_le_liminf.2 (le_liminf_smallestMin_of_tendsto hconvS)
  · refine tendsto_toLower_iff_limsup_le.2 ?_
    have hle : Filter.limsup (fun α ↦ (smallestMin (compactToSmallest (g α)) : EReal)) l ≤
        Filter.limsup (fun α ↦ (largestMin (compactToLargest (g α)) : EReal)) l :=
      Filter.limsup_le_limsup (Eventually.of_forall fun α ↦
        EReal.coe_le_coe_iff.2 (smallestMin_le_largestMin (g α)))
    have hsup := limsup_largestMin_le_of_tendsto hconvL
    rw [← smallestMin_uniqueToSmallest_eq_largestMin_uniqueToLargest f] at hsup
    exact hle.trans hsup

/-- If `g : I → S^*` converges pointwise on `ℝ` along `l` to `f ∈ S_u`, then `τ(g α) → τ(f)` in
the Euclidean topology on `ℝ`. -/
theorem tendsto_largestMin_of_uniqueMinSet {I : Type*} {l : Filter I} {g : I → compactMinSet}
    {f : uniqueMinSet} (hconv : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ largestMin (compactToLargest (g α))) l
      (𝓝 (largestMin (uniqueToLargest f))) := by
  have hconvS : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (compactToSmallest (g α)).1 t) l
      (𝓝 ((uniqueToSmallest f).1 t)) := by simpa using hconv
  have hconvL : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (compactToLargest (g α)).1 t) l
      (𝓝 ((uniqueToLargest f).1 t)) := by simpa using hconv
  refine tendsto_toUpper_and_toLower_iff_tendsto.1 ⟨?_, ?_⟩
  · refine tendsto_toUpper_iff_le_liminf.2 ?_
    have hinf := le_liminf_smallestMin_of_tendsto hconvS
    rw [smallestMin_uniqueToSmallest_eq_largestMin_uniqueToLargest f] at hinf
    exact hinf.trans (Filter.liminf_le_liminf (Eventually.of_forall fun α ↦
      EReal.coe_le_coe_iff.2 (smallestMin_le_largestMin (g α))))
  · exact tendsto_toLower_iff_limsup_le.2 (limsup_largestMin_le_of_tendsto hconvL)

/-- Ambient continuity of `σ : S → ℝ` at any `f ∈ S` possessing a unique global minimizer
(`f.1 ∈ S_u`). -/
theorem continuousAt_smallestMin_of_mem_uniqueMinSet {f : smallestMinSet}
    (hf : f.1 ∈ uniqueMinSet) : ContinuousAt smallestMin f := by
  refine continuousAt_iff_lower_upperSemicontinuousAt.2 ⟨lowerSemicontinuous_smallestMin f, ?_⟩
  intro y hy
  have hm₁ : smallestMin f < (smallestMin f + y) / 2 := by linarith
  have hm₂ : (smallestMin f + y) / 2 < y := by linarith
  set m := (smallestMin f + y) / 2
  have hstrict : 0 < f.1 m - f.1 (smallestMin f) := by
    rw [sub_pos]
    by_contra! hle
    have hm_mem : m ∈ f.1.argminSet := mem_argminSet_iff.2 fun s ↦
      hle.trans (mem_argminSet_iff.1 (smallestMin_mem_argminSet f) s)
    obtain ⟨u, _, hu_uniq⟩ := mem_uniqueMinSet_iff.1 hf
    have heq : m = smallestMin f :=
      (hu_uniq m hm_mem).trans (hu_uniq (smallestMin f) (smallestMin_mem_argminSet f)).symm
    exact hm₁.ne' heq
  have hcont : Continuous (fun g : smallestMinSet ↦ g.1 m - g.1 (smallestMin f)) :=
    (continuous_subtype_eval m).sub (continuous_subtype_eval (smallestMin f))
  filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hstrict] with g hg
  refine lt_of_le_of_lt ?_ hm₂
  by_contra! hmg
  have hanti := antitoneOn_Iic_smallestMin g (mem_Iic.2 (hm₁.trans hmg).le) (mem_Iic.2 hmg.le)
    hm₁.le
  linarith

/-- Ambient continuity of `τ : S' → ℝ` at any `f ∈ S'` possessing a unique global minimizer
(`f.1 ∈ S_u`). -/
theorem continuousAt_largestMin_of_mem_uniqueMinSet {f : largestMinSet}
    (hf : f.1 ∈ uniqueMinSet) : ContinuousAt largestMin f := by
  refine continuousAt_iff_lower_upperSemicontinuousAt.2 ⟨?_, upperSemicontinuous_largestMin f⟩
  intro y hy
  have hm₁ : y < (y + largestMin f) / 2 := by linarith
  have hm₂ : (y + largestMin f) / 2 < largestMin f := by linarith
  set m := (y + largestMin f) / 2
  have hstrict : 0 < f.1 m - f.1 (largestMin f) := by
    rw [sub_pos]
    by_contra! hle
    have hm_mem : m ∈ f.1.argminSet := mem_argminSet_iff.2 fun s ↦
      hle.trans (mem_argminSet_iff.1 (largestMin_mem_argminSet f) s)
    obtain ⟨u, _, hu_uniq⟩ := mem_uniqueMinSet_iff.1 hf
    have heq : m = largestMin f :=
      (hu_uniq m hm_mem).trans (hu_uniq (largestMin f) (largestMin_mem_argminSet f)).symm
    exact hm₂.ne heq
  have hcont : Continuous (fun g : largestMinSet ↦ g.1 m - g.1 (largestMin f)) :=
    (continuous_subtype_eval m).sub (continuous_subtype_eval (largestMin f))
  filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hstrict] with g hg
  refine lt_of_lt_of_le hm₁ ?_
  by_contra! hgm
  have hmono := monotoneOn_Ici_largestMin g (mem_Ici.2 hgm.le) (mem_Ici.2 (hgm.trans hm₂).le)
    hm₂.le
  linarith

/-! ### Counterexample to Euclidean continuity of `largestMin` and `smallestMin` -/

/-- Sequence of convex functions `f_n(t) = max (flatTube 0 1 t) (t / (n + 2))` (`n : ℕ`,
representing the 1-indexed sequence `m = n + 1 ≥ 1` with `f_m(t) = t / (m + 1)` on
`[0, 1 + 1 / m]` and `flatTube 0 1 t` elsewhere) converging uniformly on `ℝ` to `flatTube 0 1`
while `τ(f_n) = 0 ≠ 1 = τ(flatTube 0 1)`. -/
noncomputable def discontExampleSeq (n : ℕ) : ConvexFun where
  toFun t := max (flatTube 0 1 t) (((n : ℝ) + 2)⁻¹ * t)
  convexOn_univ := (flatTube 0 1).convexOn.sup
    ((convexOn_id convex_univ).smul (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹))

theorem discontExampleSeq_def (n : ℕ) (t : ℝ) :
    discontExampleSeq n t = max (flatTube 0 1 t) (((n : ℝ) + 2)⁻¹ * t) := by rfl

@[simp, grind =]
theorem discontExampleSeq_apply (n : ℕ) (t : ℝ) :
    discontExampleSeq n t = max (flatTube 0 1 t) (((n : ℝ) + 2)⁻¹ * t) := by rfl

/-- For `t < 0`, `discontExampleSeq n t = flatTube 0 1 t`. -/
theorem discontExampleSeq_of_lt_zero (n : ℕ) {t : ℝ} (ht : t < 0) :
    discontExampleSeq n t = flatTube 0 1 t := by
  rw [discontExampleSeq_apply, max_eq_left_iff, flatTube_apply]
  have hneg : ((n : ℝ) + 2)⁻¹ * t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) ht.le
  exact hneg.trans (le_max_left (0 : ℝ) _)

/-- On `[0, 1 + 1 / (n + 1)]`, `discontExampleSeq n t = t / (n + 2)`. -/
theorem discontExampleSeq_of_mem_Icc (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (1 + ((n : ℝ) + 1)⁻¹)) :
    discontExampleSeq n t = ((n : ℝ) + 2)⁻¹ * t := by
  rw [discontExampleSeq_apply, flatTube_apply, sub_zero, abs_of_nonneg ht.1, max_eq_right_iff,
    max_le_iff]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  refine ⟨mul_nonneg (inv_nonneg.2 hn2.le) ht.1, (le_inv_mul_iff₀ hn2).2 ?_⟩
  have hmul := mul_le_mul_of_nonneg_left ht.2 hn1.le
  have hiden : ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) = (n : ℝ) + 2 := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hn1.ne']; ring
  linarith

/-- For `t > 1 + 1 / (n + 1)`, `discontExampleSeq n t = flatTube 0 1 t`. -/
theorem discontExampleSeq_of_gt (n : ℕ) {t : ℝ} (ht : 1 + ((n : ℝ) + 1)⁻¹ < t) :
    discontExampleSeq n t = flatTube 0 1 t := by
  rw [discontExampleSeq_apply, max_eq_left_iff, flatTube_apply, sub_zero]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have ht_pos : 0 ≤ t := le_trans (add_nonneg zero_le_one (inv_nonneg.2 hn1.le)) ht.le
  rw [abs_of_nonneg ht_pos]
  refine le_trans ?_ (le_max_right (0 : ℝ) (t - 1))
  have hmul : (n : ℝ) + 2 < ((n : ℝ) + 1) * t := by
    have h1 := mul_lt_mul_of_pos_left ht hn1
    have hiden : ((n : ℝ) + 1) * (1 + ((n : ℝ) + 1)⁻¹) = (n : ℝ) + 2 := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hn1.ne']; ring
    linarith
  have hprod : t < ((n : ℝ) + 2) * (t - 1) := by linarith
  exact ((inv_mul_lt_iff₀ hn2).2 hprod).le

/-- Uniform error bound `0 ≤ discontExampleSeq n t - flatTube 0 1 t ≤ (n + 1)⁻¹` for all `t : ℝ`. -/
theorem sub_flatTube_discontExampleSeq_bounds (n : ℕ) (t : ℝ) :
    0 ≤ discontExampleSeq n t - flatTube 0 1 t ∧
      discontExampleSeq n t - flatTube 0 1 t ≤ ((n : ℝ) + 1)⁻¹ := by
  refine ⟨sub_nonneg.2 (le_max_left _ _), ?_⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [discontExampleSeq_of_lt_zero n ht0, sub_self]; positivity
  · rcases le_or_gt t (1 + ((n : ℝ) + 1)⁻¹) with htle | htgt
    · rw [discontExampleSeq_of_mem_Icc n ⟨ht0, htle⟩]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      have hf_nn : 0 ≤ flatTube 0 1 t := by rw [flatTube_apply]; exact le_max_left (0 : ℝ) _
      have hval : ((n : ℝ) + 2)⁻¹ * (1 + ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      calc ((n : ℝ) + 2)⁻¹ * t - flatTube 0 1 t
          ≤ ((n : ℝ) + 2)⁻¹ * t := by linarith
        _ ≤ ((n : ℝ) + 2)⁻¹ * (1 + ((n : ℝ) + 1)⁻¹) :=
            mul_le_mul_of_nonneg_left htle (inv_nonneg.2 hn2.le)
        _ = ((n : ℝ) + 1)⁻¹ := hval
    · rw [discontExampleSeq_of_gt n htgt, sub_self]; positivity

/-- `discontExampleSeq n` converges globally uniformly on `ℝ` to `flatTube 0 1`. -/
theorem tendstoUniformly_discontExampleSeq :
    TendstoUniformly (fun n t ↦ discontExampleSeq n t) (flatTube 0 1) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t
  obtain ⟨hlow, hhigh⟩ := sub_flatTube_discontExampleSeq_bounds n t
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hlow]
  rw [one_div] at hn
  exact hhigh.trans_lt hn

/-- `discontExampleSeq n` converges to `flatTube 0 1` in `(ConvexFun, 𝒯)`. -/
theorem tendsto_discontExampleSeq :
    Filter.Tendsto discontExampleSeq Filter.atTop (𝓝 (flatTube 0 1)) :=
  tendsto_iff_forall_eval_tendsto.2 fun t ↦ tendstoUniformly_discontExampleSeq.tendsto_at t

/-- For every `n : ℕ`, the global minimizer set of `discontExampleSeq n` is `Set.Icc (-1) 0`. -/
@[simp]
theorem argminSet_discontExampleSeq (n : ℕ) :
    (discontExampleSeq n).argminSet = Set.Icc (-1) 0 := by
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hval0 : discontExampleSeq n 0 = 0 := by simp
  ext t
  simp only [mem_argminSet_iff, mem_Icc]
  constructor
  · intro ht
    have hle0 : discontExampleSeq n t ≤ 0 := (ht 0).trans_eq hval0
    have ht_nonpos : t ≤ 0 := by
      have hmul : ((n : ℝ) + 2)⁻¹ * t ≤ 0 := (le_max_right _ _).trans hle0
      exact nonpos_of_mul_nonpos_right hmul (inv_pos.2 hn2)
    have habs : |t| - 1 ≤ 0 := by
      have hf : flatTube 0 1 t ≤ 0 := (le_max_left _ _).trans hle0
      rw [flatTube_apply, sub_zero] at hf
      exact (le_max_right (0 : ℝ) (|t| - 1)).trans hf
    rw [abs_of_nonpos ht_nonpos] at habs
    exact ⟨by linarith, ht_nonpos⟩
  · rintro ⟨ht1, ht0⟩ s
    have hft : flatTube 0 1 t = 0 := by
      rw [flatTube_apply, sub_zero, abs_of_nonpos ht0, max_eq_left_iff]
      linarith
    have hlin : ((n : ℝ) + 2)⁻¹ * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht0
    rw [discontExampleSeq_apply, hft, max_eq_left hlin, discontExampleSeq_apply]
    have hfs : 0 ≤ flatTube 0 1 s := by rw [flatTube_apply]; exact le_max_left (0 : ℝ) _
    exact hfs.trans (le_max_left _ _)

/-- For every `n : ℕ`, `discontExampleSeq n` belongs to `compactMinSet` (`S^*`). -/
theorem discontExampleSeq_mem_compactMinSet (n : ℕ) : discontExampleSeq n ∈ compactMinSet :=
  mem_compactMinSet_iff_exists_Icc.2 ⟨-1, 0, by norm_num, argminSet_discontExampleSeq n⟩

/-- For every `n : ℕ`, `discontExampleSeq n` belongs to `smallestMinSet` (`S`). -/
theorem discontExampleSeq_mem_smallestMinSet (n : ℕ) : discontExampleSeq n ∈ smallestMinSet :=
  compactMinSet_subset_smallestMinSet (discontExampleSeq_mem_compactMinSet n)

/-- For every `n : ℕ`, `discontExampleSeq n` belongs to `largestMinSet` (`S'`). -/
theorem discontExampleSeq_mem_largestMinSet (n : ℕ) : discontExampleSeq n ∈ largestMinSet :=
  compactMinSet_subset_largestMinSet (discontExampleSeq_mem_compactMinSet n)

/-- For every `n : ℕ`, the smallest minimizer of `discontExampleSeq n` is `-1`. -/
@[simp]
theorem smallestMin_discontExampleSeq (n : ℕ) :
    smallestMin ⟨discontExampleSeq n, discontExampleSeq_mem_smallestMinSet n⟩ = -1 :=
  (eq_smallestMin_of_isLeast ⟨discontExampleSeq n, discontExampleSeq_mem_smallestMinSet n⟩
    (by rw [argminSet_discontExampleSeq]; exact isLeast_Icc (by norm_num))).symm

/-- For every `n : ℕ`, the largest minimizer of `discontExampleSeq n` is `0`. -/
@[simp]
theorem largestMin_discontExampleSeq (n : ℕ) :
    largestMin ⟨discontExampleSeq n, discontExampleSeq_mem_largestMinSet n⟩ = 0 :=
  (eq_largestMin_of_isGreatest ⟨discontExampleSeq n, discontExampleSeq_mem_largestMinSet n⟩
    (by rw [argminSet_discontExampleSeq]; exact isGreatest_Icc (by norm_num))).symm

/-- `largestMin` (`τ`) is not continuous at `flatTube 0 1` with respect to the Euclidean topology
on `ℝ`. -/
theorem not_continuousAt_largestMin_flatTube :
    ¬ ContinuousAt largestMin ⟨flatTube 0 1, flatTube_mem_largestMinSet 0 1 zero_le_one⟩ := by
  intro hc
  let u : ℕ → largestMinSet := fun n ↦ ⟨discontExampleSeq n, discontExampleSeq_mem_largestMinSet n⟩
  have hu : Filter.Tendsto u Filter.atTop
      (𝓝 ⟨flatTube 0 1, flatTube_mem_largestMinSet 0 1 zero_le_one⟩) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 tendsto_discontExampleSeq
  have hlim := hc.tendsto.comp hu
  simp only [Function.comp_def, u, largestMin_discontExampleSeq,
    largestMin_flatTube 0 1 zero_le_one, zero_add] at hlim
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h01

/-- `largestMin : S' → ℝ` is not continuous with respect to the Euclidean topology on `ℝ`. -/
theorem not_continuous_largestMin : ¬ Continuous largestMin :=
  fun h ↦ not_continuousAt_largestMin_flatTube h.continuousAt

/-- `smallestMin` (`σ`) is not continuous at `(flatTube 0 1).timeRev` with respect to the Euclidean
topology on `ℝ`. -/
theorem not_continuousAt_smallestMin_timeRev_flatTube :
    ¬ ContinuousAt smallestMin
      ⟨(flatTube 0 1).timeRev,
        timeRev_mem_smallestMinSet_iff.2 (flatTube_mem_largestMinSet 0 1 zero_le_one)⟩ := by
  intro hc
  let revMap : largestMinSet → smallestMinSet :=
    fun g ↦ ⟨g.1.timeRev, timeRev_mem_smallestMinSet_iff.2 g.2⟩
  have hrev_cont : Continuous revMap :=
    (continuous_timeRev.comp continuous_subtype_val).subtype_mk _
  have htau : ContinuousAt (fun g : largestMinSet ↦ -smallestMin (revMap g))
      ⟨flatTube 0 1, flatTube_mem_largestMinSet 0 1 zero_le_one⟩ :=
    continuous_neg.continuousAt.comp (hc.comp hrev_cont.continuousAt)
  have heq : (fun g : largestMinSet ↦ -smallestMin (revMap g)) = largestMin :=
    funext fun g ↦ (largestMin_eq_neg_smallestMin_timeRev g).symm
  rw [heq] at htau
  exact not_continuousAt_largestMin_flatTube htau

/-- `smallestMin : S → ℝ` is not continuous with respect to the Euclidean topology on `ℝ`. -/
theorem not_continuous_smallestMin : ¬ Continuous smallestMin :=
  fun h ↦ not_continuousAt_smallestMin_timeRev_flatTube h.continuousAt

/-! ### Continuity on `S_u`, measurable argmin selections on `S^*`, and measurability of `S_u` -/

/-- On the subspace `S_u` of convex functions with a unique global minimizer, `σ` is continuous
into `(ℝ, 𝒪_n)`. -/
@[continuity, fun_prop]
theorem continuous_smallestMin_uniqueToSmallest :
    Continuous (fun f : uniqueMinSet ↦ smallestMin (uniqueToSmallest f)) := by
  refine continuous_iff_lower_upperSemicontinuous.2
    ⟨lowerSemicontinuous_smallestMin.comp continuous_uniqueToSmallest, ?_⟩
  have heq : (fun f : uniqueMinSet ↦ smallestMin (uniqueToSmallest f)) =
      (fun f : uniqueMinSet ↦ largestMin (uniqueToLargest f)) :=
    funext smallestMin_uniqueToSmallest_eq_largestMin_uniqueToLargest
  rw [heq]
  exact upperSemicontinuous_largestMin.comp continuous_uniqueToLargest

/-- On the subspace `S_u` of convex functions with a unique global minimizer, `τ` is continuous
into `(ℝ, 𝒪_n)`. -/
@[continuity, fun_prop]
theorem continuous_largestMin_uniqueToLargest :
    Continuous (fun f : uniqueMinSet ↦ largestMin (uniqueToLargest f)) := by
  have heq : (fun f : uniqueMinSet ↦ largestMin (uniqueToLargest f)) =
      (fun f : uniqueMinSet ↦ smallestMin (uniqueToSmallest f)) :=
    funext fun f ↦ (smallestMin_uniqueToSmallest_eq_largestMin_uniqueToLargest f).symm
  rw [heq]
  exact continuous_smallestMin_uniqueToSmallest

/-- A measurable selection `ξ : S^* → ℝ` of the minimum-set multifunction `A`, meaning `ξ` is
measurable with respect to the trace `σ`-algebra `𝒞_{S^*}` and `ξ(f) ∈ A(f)` for every `f ∈ S^*`.
-/
def IsMeasurableArgminSelection (ξ : compactMinSet → ℝ) : Prop :=
  Measurable ξ ∧ ∀ f : compactMinSet, ξ f ∈ f.1.argminSet

theorem isMeasurableArgminSelection_def (ξ : compactMinSet → ℝ) :
    IsMeasurableArgminSelection ξ = (Measurable ξ ∧ ∀ f : compactMinSet, ξ f ∈ f.1.argminSet) := by
  rfl

@[simp, grind =]
theorem isMeasurableArgminSelection_iff {ξ : compactMinSet → ℝ} :
    IsMeasurableArgminSelection ξ ↔ Measurable ξ ∧ ∀ f : compactMinSet, ξ f ∈ f.1.argminSet :=
  Iff.rfl

/-- Every measurable argmin selection `ξ : S^* → ℝ` is `(𝒞_{S^*}, ℬ(ℝ))`-measurable. -/
theorem IsMeasurableArgminSelection.measurable {ξ : compactMinSet → ℝ}
    (hξ : IsMeasurableArgminSelection ξ) : Measurable ξ :=
  hξ.1

/-- Every measurable argmin selection `ξ : S^* → ℝ` selects a global minimizer `ξ(f) ∈ A(f)`. -/
theorem IsMeasurableArgminSelection.mem_argminSet {ξ : compactMinSet → ℝ}
    (hξ : IsMeasurableArgminSelection ξ) (f : compactMinSet) : ξ f ∈ f.1.argminSet :=
  hξ.2 f

/-- The smallest-minimizer functional `f ↦ σ(f)` on `S^*` is a measurable argmin selection. -/
theorem isMeasurableArgminSelection_smallestMin :
    IsMeasurableArgminSelection (fun f : compactMinSet ↦ smallestMin (compactToSmallest f)) :=
  ⟨measurable_smallestMin.comp measurable_compactToSmallest,
    fun f ↦ by simpa using smallestMin_mem_argminSet (compactToSmallest f)⟩

/-- The largest-minimizer functional `f ↦ τ(f)` on `S^*` is a measurable argmin selection. -/
theorem isMeasurableArgminSelection_largestMin :
    IsMeasurableArgminSelection (fun f : compactMinSet ↦ largestMin (compactToLargest f)) :=
  ⟨measurable_largestMin.comp measurable_compactToLargest,
    fun f ↦ by simpa using largestMin_mem_argminSet (compactToLargest f)⟩

/-- The midpoint `(σ(f) + τ(f)) / 2` on `S^*` is a measurable argmin selection. -/
theorem isMeasurableArgminSelection_midpoint :
    IsMeasurableArgminSelection
      (fun f : compactMinSet ↦
        (smallestMin (compactToSmallest f) + largestMin (compactToLargest f)) / 2) := by
  refine ⟨((measurable_smallestMin.comp measurable_compactToSmallest).add
    (measurable_largestMin.comp measurable_compactToLargest)).div_const 2, fun f ↦ ?_⟩
  rw [argminSet_eq_Icc_smallestMin_largestMin f, mem_Icc]
  have hle := smallestMin_le_largestMin f
  exact ⟨by linarith, by linarith⟩

/-- Lower bound `σ(f) ≤ ξ(f)` for any measurable argmin selection `ξ` on `S^*`. -/
theorem smallestMin_le_of_argminSelection {ξ : compactMinSet → ℝ}
    (hξ : IsMeasurableArgminSelection ξ) (f : compactMinSet) :
    smallestMin (compactToSmallest f) ≤ ξ f :=
  smallestMin_le_of_mem_argminSet (compactToSmallest f) (by simpa using hξ.mem_argminSet f)

/-- Upper bound `ξ(f) ≤ τ(f)` for any measurable argmin selection `ξ` on `S^*`. -/
theorem le_largestMin_of_argminSelection {ξ : compactMinSet → ℝ}
    (hξ : IsMeasurableArgminSelection ξ) (f : compactMinSet) :
    ξ f ≤ largestMin (compactToLargest f) :=
  le_largestMin_of_mem_argminSet (compactToLargest f) (by simpa using hξ.mem_argminSet f)

/-- On `S_u`, every measurable argmin selection `ξ` agrees with `σ` (`ξ(f) = σ(f)`). -/
theorem argminSelection_uniqueToCompact_eq {ξ : compactMinSet → ℝ}
    (hξ : IsMeasurableArgminSelection ξ) (f : uniqueMinSet) :
    ξ (uniqueToCompact f) = smallestMin (uniqueToSmallest f) := by
  have hcs : compactToSmallest (uniqueToCompact f) = uniqueToSmallest f := Subtype.ext (by simp)
  have hcl : compactToLargest (uniqueToCompact f) = uniqueToLargest f := Subtype.ext (by simp)
  have hlow := smallestMin_le_of_argminSelection hξ (uniqueToCompact f)
  have hhigh := le_largestMin_of_argminSelection hξ (uniqueToCompact f)
  rw [hcs] at hlow
  rw [hcl, ← smallestMin_uniqueToSmallest_eq_largestMin_uniqueToLargest f] at hhigh
  exact le_antisymm hhigh hlow

/-- If `g : I → S^*` converges pointwise on `ℝ` along `l` to `f ∈ S^*`, then any measurable argmin
selection satisfies `ξ(g α) → σ(f)` in `WithUpper ℝ` (`(ℝ, 𝒪_>)`). -/
theorem tendsto_toUpper_argminSelection_of_tendsto {I : Type*} {l : Filter I}
    {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ) {g : I → compactMinSet}
    {f : compactMinSet} (hconv : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ WithUpper.toUpper (ξ (g α))) l
      (𝓝 (WithUpper.toUpper (smallestMin (compactToSmallest f)))) := by
  have hconvS : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (compactToSmallest (g α)).1 t) l
      (𝓝 ((compactToSmallest f).1 t)) := by simpa using hconv
  rw [tendsto_toUpper_iff_le_liminf]
  exact (le_liminf_smallestMin_of_tendsto hconvS).trans (Filter.liminf_le_liminf
    (Eventually.of_forall fun α ↦
      EReal.coe_le_coe_iff.2 (smallestMin_le_of_argminSelection hξ (g α))))

/-- If `g : I → S^*` converges pointwise on `ℝ` along `l` to `f ∈ S^*`, then any measurable argmin
selection satisfies `ξ(g α) → τ(f)` in `WithLower ℝ` (`(ℝ, 𝒪_<)`). -/
theorem tendsto_toLower_argminSelection_of_tendsto {I : Type*} {l : Filter I}
    {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ) {g : I → compactMinSet}
    {f : compactMinSet} (hconv : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ WithLower.toLower (ξ (g α))) l
      (𝓝 (WithLower.toLower (largestMin (compactToLargest f)))) := by
  have hconvL : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (compactToLargest (g α)).1 t) l
      (𝓝 ((compactToLargest f).1 t)) := by simpa using hconv
  rw [tendsto_toLower_iff_limsup_le]
  exact (Filter.limsup_le_limsup (Eventually.of_forall fun α ↦
    EReal.coe_le_coe_iff.2 (le_largestMin_of_argminSelection hξ (g α)))).trans
    (limsup_largestMin_le_of_tendsto hconvL)

/-- Extended-real lower-limit form `(σ(f) : EReal) ≤ liminf (ξ(g α) : EReal)` for any measurable
argmin selection `ξ` along a pointwise-convergent family `g : I → S^*`. -/
theorem le_liminf_argminSelection_of_tendsto {I : Type*} {l : Filter I}
    {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ) {g : I → compactMinSet}
    {f : compactMinSet} (hconv : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    (smallestMin (compactToSmallest f) : EReal) ≤ Filter.liminf (fun α ↦ (ξ (g α) : EReal)) l :=
  tendsto_toUpper_iff_le_liminf.1 (tendsto_toUpper_argminSelection_of_tendsto hξ hconv)

/-- Extended-real upper-limit form `limsup (ξ(g α) : EReal) ≤ (τ(f) : EReal)` for any measurable
argmin selection `ξ` along a pointwise-convergent family `g : I → S^*`. -/
theorem limsup_argminSelection_le_of_tendsto {I : Type*} {l : Filter I}
    {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ) {g : I → compactMinSet}
    {f : compactMinSet} (hconv : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.limsup (fun α ↦ (ξ (g α) : EReal)) l ≤ (largestMin (compactToLargest f) : EReal) :=
  tendsto_toLower_iff_limsup_le.1 (tendsto_toLower_argminSelection_of_tendsto hξ hconv)

/-- If `g : I → S^*` converges pointwise on `ℝ` along `l` to `f ∈ S_u`, then any measurable argmin
selection satisfies `ξ(g α) → σ(f)` in `(ℝ, 𝒪_n)`. -/
theorem tendsto_argminSelection_of_uniqueMinSet {I : Type*} {l : Filter I}
    {ξ : compactMinSet → ℝ} (hξ : IsMeasurableArgminSelection ξ) {g : I → compactMinSet}
    {f : uniqueMinSet} (hconv : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 (f.1 t))) :
    Filter.Tendsto (fun α ↦ ξ (g α)) l (𝓝 (smallestMin (uniqueToSmallest f))) := by
  have hconvC : ∀ t : ℝ, Filter.Tendsto (fun α ↦ (g α).1 t) l (𝓝 ((uniqueToCompact f).1 t)) := by
    simpa using hconv
  have hcs : compactToSmallest (uniqueToCompact f) = uniqueToSmallest f := Subtype.ext (by simp)
  have hcl : compactToLargest (uniqueToCompact f) = uniqueToLargest f := Subtype.ext (by simp)
  refine tendsto_toUpper_and_toLower_iff_tendsto.1 ⟨?_, ?_⟩
  · have hup := tendsto_toUpper_argminSelection_of_tendsto hξ hconvC
    rwa [hcs] at hup
  · have hlow := tendsto_toLower_argminSelection_of_tendsto hξ hconvC
    rwa [hcl, ← smallestMin_uniqueToSmallest_eq_largestMin_uniqueToLargest f] at hlow

/-- Ambient continuity on `S^*` of any measurable argmin selection `ξ` at every `f ∈ S^*` with a
unique global minimizer (`f.1 ∈ S_u`). -/
theorem continuousAt_of_argminSelection_of_mem_uniqueMinSet {ξ : compactMinSet → ℝ}
    (hξ : IsMeasurableArgminSelection ξ) {f : compactMinSet} (hf : f.1 ∈ uniqueMinSet) :
    ContinuousAt ξ f := by
  let fu : uniqueMinSet := ⟨f.1, hf⟩
  have hfu : uniqueToCompact fu = f := Subtype.ext (by simp [fu])
  have hval : ξ f = smallestMin (uniqueToSmallest fu) := by
    rw [← hfu, argminSelection_uniqueToCompact_eq hξ fu]
  change Filter.Tendsto ξ (𝓝 f) (𝓝 (ξ f))
  rw [hval]
  exact tendsto_argminSelection_of_uniqueMinSet hξ fun t ↦
    (continuous_subtype_eval t).tendsto f

/-- Every measurable argmin selection `ξ : S^* → ℝ` is continuous on the uniqueness subspace
`S_u`. -/
theorem continuous_comp_uniqueToCompact_of_argminSelection {ξ : compactMinSet → ℝ}
    (hξ : IsMeasurableArgminSelection ξ) :
    Continuous (fun f : uniqueMinSet ↦ ξ (uniqueToCompact f)) := by
  have heq : (fun f : uniqueMinSet ↦ ξ (uniqueToCompact f)) =
      (fun f : uniqueMinSet ↦ smallestMin (uniqueToSmallest f)) :=
    funext (argminSelection_uniqueToCompact_eq hξ)
  rw [heq]
  exact continuous_smallestMin_uniqueToSmallest

/-- The uniqueness class `S_u` is a measurable subset of `S^*` with respect to the trace cylinder
`σ`-algebra `𝒞_{S^*}`. -/
theorem measurableSet_uniqueMinSet_in_compactMinSet :
    MeasurableSet {f : compactMinSet | f.1 ∈ uniqueMinSet} := by
  have heq : {f : compactMinSet | f.1 ∈ uniqueMinSet} =
      {f : compactMinSet |
        smallestMin (compactToSmallest f) = largestMin (compactToLargest f)} :=
    Set.ext mem_uniqueMinSet_iff_smallestMin_eq_largestMin
  rw [heq]
  exact measurableSet_eq_fun
    (measurable_smallestMin.comp measurable_compactToSmallest)
    (measurable_largestMin.comp measurable_compactToLargest)

end ConvexFun

end Papers.arxiv_2306_08358
