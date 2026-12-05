module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Wesley Pegden, "The Bright
   Side of Simple Heuristics for the TSP", arXiv:2310.03222, https://arxiv.org/abs/2310.03222v2,
   DOI: https://doi.org/10.37236/12651. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.MeasureTheory.Geometric.VitaliPacking
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Ahlfors Regularity, Tour Bridges, and Nearest-Neighbor Heuristic

Foundational definitions, canonical `PaperLib` carrier bridges, and Nearest-Neighbor TSP
heuristic APIs for `arXiv:2310.03222v2` (*"The Bright Side of Simple Heuristics for the TSP"*
by Alan Frieze and Wesley Pegden):

1. **Open-ball `d`-Ahlfors regularity up to diameter (`IsDiamAhlforsRegularWith`,
   `IsDiamAhlforsRegular`)**:
   - Captures `\eqref{e.ahlfors}` (`main.tex:160-164`):
     `C * r ^ d ≤ μ (Metric.ball p r) ≤ D * r ^ d` for `0 < r` and
     `ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M)` (equivalent to `r ≤ Metric.diam univ`
     when `Bornology.IsBounded (Set.univ : Set M)`).
   - Two-way equivalence (`isDiamAhlforsRegular_iff_measureTheory_isAhlforsRegular`) with canonical
     `MeasureTheory.IsAhlforsRegular d μ` on bounded nontrivial finite-measure spaces (`0 < d`),
     plus bridges to `MeasureTheory.IsOpenBallAhlforsRegularWith`, metric boundedness under
     probability measures, disjoint-ball packing bounds, total boundedness,
     `SecondCountableTopology`, and atomlessness.
2. **TSP tours and Nearest-Neighbor heuristic on canonical `ProbabilityTheory.cycleTourLength` /
   `ProbabilityTheory.euclideanTourLength`**:
   - Cyclic successor `cyclicSucc` (`cyclicSuccEquiv`), Hamiltonian-cycle bridge
     `isHamiltonianCycle_of_perm` to `SimpleGraph.Walk.IsHamiltonianCycle`, and
     `IsNearestNeighborTour` (existence and property `(\star)`).

## Main declarations

* `Papers.arxiv_2310_03222.IsDiamAhlforsRegularWith`,
  `Papers.arxiv_2310_03222.IsDiamAhlforsRegular`,
  `Papers.arxiv_2310_03222.isDiamAhlforsRegular_iff_measureTheory_isAhlforsRegular`,
  `Papers.arxiv_2310_03222.IsDiamAhlforsRegularWith.card_le_of_pairwiseDisjoint_ball`,
  `Papers.arxiv_2310_03222.IsDiamAhlforsRegularWith.secondCountableTopology`
* `Papers.arxiv_2310_03222.cyclicSucc`,
  `Papers.arxiv_2310_03222.cyclicSuccEquiv`,
  `Papers.arxiv_2310_03222.isHamiltonianCycle_of_perm`
* `Papers.arxiv_2310_03222.IsNearestNeighborTour`,
  `Papers.arxiv_2310_03222.exists_isNearestNeighborTour`,
  `Papers.arxiv_2310_03222.IsNearestNeighborTour.star_property`

## Source correspondence

* `\eqref{e.ahlfors}` (`main.tex:160-164`): `IsDiamAhlforsRegularWith`, `IsDiamAhlforsRegular`,
  `isDiamAhlforsRegularWith_iff_of_isBounded`,
  `isDiamAhlforsRegular_iff_measureTheory_isAhlforsRegular`.
* `main.tex:154, 168, 173, 219-225`: `ProbabilityTheory.cycleTourLength`,
  `ProbabilityTheory.euclideanTourLength`, `IsNearestNeighborTour`, `exists_isNearestNeighborTour`,
  `IsNearestNeighborTour.star_property`.

## Formalization Notes

None in this foundational module. All results are proved under standard Lean axioms.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_03222

/-! ### 1. Open-Ball `d`-Ahlfors Regularity and Canonical Carrier Bridges -/

section AhlforsDefinitions

variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

/-- A measure `μ` on `(M, dist)` is *open-ball `d`-Ahlfors regular up to diameter with constants
`C, D > 0`* if `C * r ^ d ≤ μ (Metric.ball p r) ≤ D * r ^ d` for all `p : M` and `0 < r` with
`ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M)` (`\eqref{e.ahlfors}`). -/
def IsDiamAhlforsRegularWith (μ : Measure M) (d C D : ℝ) : Prop :=
  0 < C ∧ 0 < D ∧
    ∀ (p : M) (r : ℝ), 0 < r → ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M) →
      ENNReal.ofReal (C * r ^ d) ≤ μ (Metric.ball p r) ∧
        μ (Metric.ball p r) ≤ ENNReal.ofReal (D * r ^ d)

/-- Definitional unfolding of `IsDiamAhlforsRegularWith`. -/
theorem isDiamAhlforsRegularWith_def (μ : Measure M) (d C D : ℝ) :
    IsDiamAhlforsRegularWith μ d C D = (0 < C ∧ 0 < D ∧
      ∀ (p : M) (r : ℝ), 0 < r → ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M) →
        ENNReal.ofReal (C * r ^ d) ≤ μ (Metric.ball p r) ∧
          μ (Metric.ball p r) ≤ ENNReal.ofReal (D * r ^ d)) := by
  rfl

@[simp, grind =]
theorem isDiamAhlforsRegularWith_iff {μ : Measure M} {d C D : ℝ} :
    IsDiamAhlforsRegularWith μ d C D ↔ (0 < C ∧ 0 < D ∧
      ∀ (p : M) (r : ℝ), 0 < r → ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M) →
        ENNReal.ofReal (C * r ^ d) ≤ μ (Metric.ball p r) ∧
          μ (Metric.ball p r) ≤ ENNReal.ofReal (D * r ^ d)) := by
  rfl

/-- Equivalence between `IsDiamAhlforsRegularWith` and the bounded-diameter inequality
`0 < r → r ≤ Metric.diam (Set.univ : Set M)` when `M` is metrically bounded. -/
theorem isDiamAhlforsRegularWith_iff_of_isBounded
    (hbd : Bornology.IsBounded (Set.univ : Set M)) {μ : Measure M} {d C D : ℝ} :
    IsDiamAhlforsRegularWith μ d C D ↔ (0 < C ∧ 0 < D ∧
      ∀ (p : M) (r : ℝ), 0 < r → r ≤ Metric.diam (Set.univ : Set M) →
        ENNReal.ofReal (C * r ^ d) ≤ μ (Metric.ball p r) ∧
          μ (Metric.ball p r) ≤ ENNReal.ofReal (D * r ^ d)) := by
  have hed_ne : Metric.ediam (Set.univ : Set M) ≠ ⊤ :=
    Metric.isBounded_iff_ediam_ne_top.mp hbd
  have hdiam_eq : ENNReal.ofReal (Metric.diam (Set.univ : Set M)) =
      Metric.ediam (Set.univ : Set M) := by
    rw [Metric.diam, ENNReal.ofReal_toReal hed_ne]
  simp only [isDiamAhlforsRegularWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [← hdiam_eq, ENNReal.ofReal_le_ofReal_iff Metric.diam_nonneg]

/-- Existential open-ball `d`-Ahlfors regularity predicate matching `\eqref{e.ahlfors}`. -/
def IsDiamAhlforsRegular (μ : Measure M) (d : ℝ) : Prop :=
  ∃ C D : ℝ, IsDiamAhlforsRegularWith μ d C D

/-- Definitional unfolding of `IsDiamAhlforsRegular`. -/
theorem isDiamAhlforsRegular_def (μ : Measure M) (d : ℝ) :
    IsDiamAhlforsRegular μ d = ∃ C D : ℝ, IsDiamAhlforsRegularWith μ d C D := by
  rfl

@[simp, grind =]
theorem isDiamAhlforsRegular_iff {μ : Measure M} {d : ℝ} :
    IsDiamAhlforsRegular μ d ↔ ∃ C D : ℝ, IsDiamAhlforsRegularWith μ d C D := by
  rfl

section API

variable {μ : Measure M} {d C D : ℝ}

/-- Strict positivity of the lower constant `C` in `IsDiamAhlforsRegularWith`. -/
theorem IsDiamAhlforsRegularWith.C_pos (h : IsDiamAhlforsRegularWith μ d C D) : 0 < C := by
  rw [isDiamAhlforsRegularWith_iff] at h
  exact h.1

/-- Strict positivity of the upper constant `D` in `IsDiamAhlforsRegularWith`. -/
theorem IsDiamAhlforsRegularWith.D_pos (h : IsDiamAhlforsRegularWith μ d C D) : 0 < D := by
  rw [isDiamAhlforsRegularWith_iff] at h
  exact h.2.1

/-- Lower open-ball measure bound from `IsDiamAhlforsRegularWith`. -/
theorem IsDiamAhlforsRegularWith.le_measure_ball (h : IsDiamAhlforsRegularWith μ d C D)
    (p : M) {r : ℝ} (hr : 0 < r) (hrd : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M)) :
    ENNReal.ofReal (C * r ^ d) ≤ μ (Metric.ball p r) := by
  rw [isDiamAhlforsRegularWith_iff] at h
  exact (h.2.2 p r hr hrd).1

/-- Upper open-ball measure bound from `IsDiamAhlforsRegularWith`. -/
theorem IsDiamAhlforsRegularWith.measure_ball_le (h : IsDiamAhlforsRegularWith μ d C D)
    (p : M) {r : ℝ} (hr : 0 < r) (hrd : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M)) :
    μ (Metric.ball p r) ≤ ENNReal.ofReal (D * r ^ d) := by
  rw [isDiamAhlforsRegularWith_iff] at h
  exact (h.2.2 p r hr hrd).2

/-- Real-valued lower open-ball measure bound when `μ` is finite. -/
theorem IsDiamAhlforsRegularWith.le_measureReal_ball [IsFiniteMeasure μ]
    (h : IsDiamAhlforsRegularWith μ d C D) (p : M) {r : ℝ} (hr : 0 < r)
    (hrd : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M)) :
    C * r ^ d ≤ μ.real (Metric.ball p r) := by
  have hnn : 0 ≤ C * r ^ d := mul_nonneg h.C_pos.le (Real.rpow_nonneg hr.le d)
  rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (h.le_measure_ball p hr hrd)

/-- Real-valued upper open-ball measure bound. -/
theorem IsDiamAhlforsRegularWith.measureReal_ball_le
    (h : IsDiamAhlforsRegularWith μ d C D) (p : M) {r : ℝ} (hr : 0 < r)
    (hrd : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M)) :
    μ.real (Metric.ball p r) ≤ D * r ^ d := by
  have hnn : 0 ≤ D * r ^ d := mul_nonneg h.D_pos.le (Real.rpow_nonneg hr.le d)
  rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.measure_ball_le p hr hrd)

/-- Projection from `IsDiamAhlforsRegularWith` to `IsDiamAhlforsRegular`. -/
theorem IsDiamAhlforsRegularWith.isDiamAhlforsRegular
    (h : IsDiamAhlforsRegularWith μ d C D) : IsDiamAhlforsRegular μ d := by
  rw [isDiamAhlforsRegular_iff]
  exact ⟨C, D, h⟩

/-- Bridge to `MeasureTheory.IsOpenBallAhlforsRegularWith` at any scale `0 < r₀` with
`ENNReal.ofReal r₀ ≤ Metric.ediam (Set.univ : Set M)`. -/
theorem IsDiamAhlforsRegularWith.toIsOpenBallAhlforsRegularWith
    (h : IsDiamAhlforsRegularWith μ d C D) (hd : 0 ≤ d) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀_diam : ENNReal.ofReal r₀ ≤ Metric.ediam (Set.univ : Set M)) :
    MeasureTheory.IsOpenBallAhlforsRegularWith μ d (max 1 (max C⁻¹ D)) r₀ := by
  set K : ℝ := max 1 (max C⁻¹ D)
  have hK_ge_Cinv : C⁻¹ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_ge_D : D ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKinv_le_C : K⁻¹ ≤ C := by
    have h1 := inv_anti₀ (inv_pos.mpr h.C_pos) hK_ge_Cinv
    rwa [inv_inv] at h1
  refine ⟨hd, le_max_left _ _, hr₀, fun x r hr hr_lt ↦ ?_⟩
  have hrd : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M) :=
    (ENNReal.ofReal_le_ofReal hr_lt.le).trans hr₀_diam
  have hrpow_nn : 0 ≤ r ^ d := Real.rpow_nonneg hr.le d
  refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKinv_le_C hrpow_nn)).trans
    (h.le_measure_ball x hr hrd), ?_⟩
  exact (h.measure_ball_le x hr hrd).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK_ge_D hrpow_nn))

/-- Canonical `MeasureTheory.IsAhlforsRegularWith` implies `IsDiamAhlforsRegularWith`. -/
theorem isDiamAhlforsRegularWith_of_measureTheory {C₁ C₂ : ℝ≥0}
    (h : MeasureTheory.IsAhlforsRegularWith d C₁ C₂ μ) :
    IsDiamAhlforsRegularWith μ d ((C₁ : ℝ) / 2 ^ d) (C₂ : ℝ) := by
  have h2d_pos : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos zero_lt_two d
  have hC₁_pos : 0 < (C₁ : ℝ) := NNReal.coe_pos.mpr h.left_pos
  have hC₂_pos : 0 < (C₂ : ℝ) := NNReal.coe_pos.mpr h.right_pos
  rw [isDiamAhlforsRegularWith_iff]
  refine ⟨div_pos hC₁_pos h2d_pos, hC₂_pos, fun p r hr hrd ↦ ?_⟩
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hr2_lt : ENNReal.ofReal (r / 2) < Metric.ediam (Set.univ : Set M) := by
    have hlt_real : ENNReal.ofReal (r / 2) < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)
    exact hlt_real.trans_le hrd
  have hlow := h.le_measure_closedBall p hr2_pos hr2_lt
  have hup := h.measure_ball_le p hr
  have hlow_eq : ENNReal.ofReal ((C₁ : ℝ) / 2 ^ d * r ^ d) =
      (C₁ : ℝ≥0∞) * ENNReal.ofReal (r / 2) ^ d := by
    have halg : (C₁ : ℝ) / 2 ^ d * r ^ d = (C₁ : ℝ) * (r / 2) ^ d := by
      rw [Real.div_rpow hr.le zero_le_two]
      ring
    rw [halg, ENNReal.ofReal_mul C₁.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_pos hr2_pos]
  have hup_eq : (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ d = ENNReal.ofReal ((C₂ : ℝ) * r ^ d) := by
    rw [ENNReal.ofReal_mul C₂.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_pos hr]
  refine ⟨?_, hup.trans_eq hup_eq⟩
  rw [hlow_eq]
  exact hlow.trans (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr)))

/-- Canonical `MeasureTheory.IsAhlforsRegular d μ` implies `IsDiamAhlforsRegular μ d`. -/
theorem isDiamAhlforsRegular_of_measureTheory [MeasureTheory.IsAhlforsRegular d μ] :
    IsDiamAhlforsRegular μ d :=
  (isDiamAhlforsRegularWith_of_measureTheory
    (MeasureTheory.isAhlforsRegularWith_constants d μ)).isDiamAhlforsRegular

end API

end AhlforsDefinitions

section MetricTopologicalConsequences

/-- A bounded nontrivial metric space has strictly positive diameter. -/
theorem diam_pos_of_nontrivial_of_isBounded {M : Type*} [MetricSpace M] [Nontrivial M]
    (hbd : Bornology.IsBounded (Set.univ : Set M)) :
    0 < Metric.diam (Set.univ : Set M) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact lt_of_lt_of_le (dist_pos.mpr hxy)
    (Metric.dist_le_diam_of_mem hbd (mem_univ x) (mem_univ y))

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- Any metric space carrying a `d`-Ahlfors regular probability measure with `0 < d` is
automatically metrically bounded (`Bornology.IsBounded (Set.univ : Set M)`). -/
theorem IsDiamAhlforsRegularWith.isBounded_of_isProbabilityMeasure
    {μ : Measure M} [IsProbabilityMeasure μ] {d C D : ℝ} (hd : 0 < d)
    (h : IsDiamAhlforsRegularWith μ d C D) :
    Bornology.IsBounded (Set.univ : Set M) := by
  rw [Metric.isBounded_iff_ediam_ne_top]
  intro htop
  have hne : Nonempty M := nonempty_of_isProbabilityMeasure μ
  obtain ⟨p⟩ := hne
  let r : ℝ := (2 / C) ^ (1 / d)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos two_pos h.C_pos) (1 / d)
  have hrd : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M) := by
    rw [htop]; exact le_top
  have hlow := h.le_measure_ball p hr_pos hrd
  have hpow : r ^ d = 2 / C := by
    dsimp [r]
    rw [← Real.rpow_mul (div_pos two_pos h.C_pos).le, one_div, inv_mul_cancel₀ hd.ne',
      Real.rpow_one]
  rw [hpow, mul_div_cancel₀ 2 h.C_pos.ne'] at hlow
  have hle1 : μ (Metric.ball p r) ≤ 1 := prob_le_one
  have h2le1 : (2 : ℝ≥0∞) ≤ 1 := by simpa using hlow.trans hle1
  norm_num at h2le1

/-- Converse bridge: on a bounded nontrivial space with `[IsFiniteMeasure μ]` and `0 < d`,
`IsDiamAhlforsRegularWith μ d C D` implies canonical `MeasureTheory.IsAhlforsRegular d μ`. -/
theorem IsDiamAhlforsRegularWith.toMeasureTheory_isAhlforsRegular [Nontrivial M]
    {μ : Measure M} [IsFiniteMeasure μ] {d C D : ℝ} (hd : 0 < d)
    (hbd : Bornology.IsBounded (Set.univ : Set M))
    (h : IsDiamAhlforsRegularWith μ d C D) :
    MeasureTheory.IsAhlforsRegular d μ := by
  let Δ : ℝ := Metric.diam (Set.univ : Set M)
  have hΔ_pos : 0 < Δ := diam_pos_of_nontrivial_of_isBounded hbd
  have hed_eq : ENNReal.ofReal Δ = Metric.ediam (Set.univ : Set M) := by
    dsimp [Δ]
    rw [Metric.diam, ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hbd)]
  let C₁ : ℝ≥0 := ⟨C, h.C_pos.le⟩
  have hC₁_coe : (C₁ : ℝ≥0∞) = ENNReal.ofReal C :=
    (ENNReal.ofReal_coe_nnreal (p := C₁)).symm
  have hlow : MeasureTheory.IsLowerAhlforsRegularWith d C₁ μ := by
    refine ⟨NNReal.coe_pos.mp h.C_pos, fun x r hr hlt ↦ ?_⟩
    have heq : (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ d = ENNReal.ofReal (C * r ^ d) := by
      rw [hC₁_coe, ENNReal.ofReal_mul h.C_pos.le, ← ENNReal.ofReal_rpow_of_pos hr]
    rw [heq]
    exact (h.le_measure_ball x hr hlt.le).trans (measure_mono Metric.ball_subset_closedBall)
  let K_big : ℝ := max (D * 2 ^ d) ((μ.real Set.univ + 1) / (Δ / 2) ^ d)
  have hK_pos : 0 < K_big :=
    lt_of_lt_of_le (mul_pos h.D_pos (Real.rpow_pos_of_pos zero_lt_two d)) (le_max_left _ _)
  let C₂ : ℝ≥0 := ⟨K_big, hK_pos.le⟩
  have hC₂_coe : (C₂ : ℝ≥0∞) = ENNReal.ofReal K_big :=
    (ENNReal.ofReal_coe_nnreal (p := C₂)).symm
  have hup : MeasureTheory.IsUpperAhlforsRegularWith d C₂ μ := by
    refine ⟨NNReal.coe_pos.mp hK_pos, fun x r hr ↦ ?_⟩
    have hheq : (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ d = ENNReal.ofReal (K_big * r ^ d) := by
      rw [hC₂_coe, ENNReal.ofReal_mul hK_pos.le, ← ENNReal.ofReal_rpow_of_pos hr]
    rw [hheq]
    by_cases hr_small : r ≤ Δ / 2
    · have h2r_pos : 0 < 2 * r := by positivity
      have h2r_le : ENNReal.ofReal (2 * r) ≤ Metric.ediam (Set.univ : Set M) := by
        rw [← hed_eq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hsub : Metric.closedBall x r ⊆ Metric.ball x (2 * r) :=
        Metric.closedBall_subset_ball (by linarith)
      have h1 : μ (Metric.closedBall x r) ≤ ENNReal.ofReal (D * (2 * r) ^ d) :=
        (measure_mono hsub).trans (h.measure_ball_le x h2r_pos h2r_le)
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have halg : D * (2 * r) ^ d = (D * 2 ^ d) * r ^ d := by
        rw [Real.mul_rpow zero_le_two hr.le]; ring
      rw [halg]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le d)
    · push Not at hr_small
      have h1 : μ (Metric.closedBall x r) ≤ ENNReal.ofReal (μ.real Set.univ + 1) := by
        calc
          μ (Metric.closedBall x r) ≤ μ Set.univ := measure_mono (subset_univ _)
          _ = ENNReal.ofReal (μ.real Set.univ) :=
              (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
          _ ≤ ENNReal.ofReal (μ.real Set.univ + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hrpow_le : (Δ / 2) ^ d ≤ r ^ d :=
        Real.rpow_le_rpow (half_pos hΔ_pos).le hr_small.le hd.le
      have hΔ2_pos : 0 < (Δ / 2) ^ d := Real.rpow_pos_of_pos (half_pos hΔ_pos) d
      calc
        μ.real Set.univ + 1
            = ((μ.real Set.univ + 1) / (Δ / 2) ^ d) * (Δ / 2) ^ d :=
              (div_mul_cancel₀ _ hΔ2_pos.ne').symm
        _ ≤ K_big * (Δ / 2) ^ d := mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ2_pos.le
        _ ≤ K_big * r ^ d := mul_le_mul_of_nonneg_left hrpow_le hK_pos.le
  exact (show MeasureTheory.IsAhlforsRegularWith d C₁ C₂ μ from ⟨hlow, hup⟩).isAhlforsRegular

/-- Two-way equivalence between Frieze–Pegden's `\eqref{e.ahlfors}` (`IsDiamAhlforsRegular μ d`)
and canonical `MeasureTheory.IsAhlforsRegular d μ` on bounded nontrivial finite-measure spaces
with `0 < d`. -/
theorem isDiamAhlforsRegular_iff_measureTheory_isAhlforsRegular [Nontrivial M]
    {μ : Measure M} [IsFiniteMeasure μ] {d : ℝ} (hd : 0 < d)
    (hbd : Bornology.IsBounded (Set.univ : Set M)) :
    IsDiamAhlforsRegular μ d ↔ MeasureTheory.IsAhlforsRegular d μ :=
  ⟨fun ⟨_, _, h⟩ ↦ h.toMeasureTheory_isAhlforsRegular hd hbd,
   fun h ↦ @isDiamAhlforsRegular_of_measureTheory M _ _ μ d h⟩

/-- Any pairwise-disjoint family of `r`-balls (`0 < r ≤ ediam univ`) in a finite-measure
`IsDiamAhlforsRegularWith` Borel space has cardinality at most `μ.real univ / (C * r ^ d)`. -/
theorem IsDiamAhlforsRegularWith.card_le_of_pairwiseDisjoint_ball [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {d C D : ℝ} (h : IsDiamAhlforsRegularWith μ d C D)
    {ι : Type*} (s : Finset ι) (x : ι → M) {r : ℝ} (hr : 0 < r)
    (hrd : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (x i) r)) :
    (s.card : ℝ) ≤ μ.real Set.univ / (C * r ^ d) := by
  have hpos : 0 < C * r ^ d := mul_pos h.C_pos (Real.rpow_pos_of_pos hr d)
  rw [le_div_iff₀ hpos]
  have henn : ENNReal.ofReal ((s.card : ℝ) * (C * r ^ d)) ≤ μ Set.univ := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc
      (s.card : ℝ≥0∞) * ENNReal.ofReal (C * r ^ d)
          = ∑ _i ∈ s, ENNReal.ofReal (C * r ^ d) := by simp
      _ ≤ ∑ i ∈ s, μ (Metric.ball (x i) r) :=
          Finset.sum_le_sum fun i _ ↦ h.le_measure_ball (x i) hr hrd
      _ = μ (⋃ i ∈ s, Metric.ball (x i) r) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
      _ ≤ μ Set.univ := measure_mono (subset_univ _)
  have hnn : 0 ≤ (s.card : ℝ) * (C * r ^ d) := mul_nonneg (Nat.cast_nonneg _) hpos.le
  rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono (measure_ne_top μ _) henn

/-- Any pairwise-disjoint family of `r`-balls contained in a ball `ball y R` (`0 < r, R ≤ ediam`)
has cardinality at most `(D / C) * (R / r) ^ d`. -/
theorem IsDiamAhlforsRegularWith.card_le_of_pairwiseDisjoint_ball_subset_ball [BorelSpace M]
    {μ : Measure M} {d C D : ℝ} (h : IsDiamAhlforsRegularWith μ d C D)
    {ι : Type*} (s : Finset ι) (x : ι → M) {y : M} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrd : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M))
    (hRd : ENNReal.ofReal R ≤ Metric.ediam (Set.univ : Set M))
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (x i) r))
    (hsub : ∀ i ∈ s, Metric.ball (x i) r ⊆ Metric.ball y R) :
    (s.card : ℝ) ≤ (D / C) * (R / r) ^ d := by
  have hpos : 0 < C * r ^ d := mul_pos h.C_pos (Real.rpow_pos_of_pos hr d)
  have henn : ENNReal.ofReal ((s.card : ℝ) * (C * r ^ d)) ≤ ENNReal.ofReal (D * R ^ d) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc
      (s.card : ℝ≥0∞) * ENNReal.ofReal (C * r ^ d)
          = ∑ _i ∈ s, ENNReal.ofReal (C * r ^ d) := by simp
      _ ≤ ∑ i ∈ s, μ (Metric.ball (x i) r) :=
          Finset.sum_le_sum fun i _ ↦ h.le_measure_ball (x i) hr hrd
      _ = μ (⋃ i ∈ s, Metric.ball (x i) r) :=
          (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
      _ ≤ μ (Metric.ball y R) := measure_mono (iUnion₂_subset hsub)
      _ ≤ ENNReal.ofReal (D * R ^ d) := h.measure_ball_le y hR hRd
  have hreal : (s.card : ℝ) * (C * r ^ d) ≤ D * R ^ d :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.D_pos.le (Real.rpow_nonneg hR.le d))).mp henn
  rw [Real.div_rpow hR.le hr.le, div_mul_div_comm, mul_comm C (r ^ d)]
  have hpos' : 0 < r ^ d * C := by linarith
  rw [le_div_iff₀ hpos']
  linarith

/-- A bounded finite-measure `d`-Ahlfors regular Borel metric space (`[Nontrivial M]`)
is totally bounded (`TotallyBounded (Set.univ : Set M)`). -/
theorem IsDiamAhlforsRegularWith.totallyBounded [BorelSpace M] [Nontrivial M]
    {μ : Measure M} [IsFiniteMeasure μ] {d C D : ℝ}
    (hbd : Bornology.IsBounded (Set.univ : Set M))
    (h : IsDiamAhlforsRegularWith μ d C D) :
    TotallyBounded (Set.univ : Set M) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  by_contra hnot
  push Not at hnot
  let Δ := Metric.diam (Set.univ : Set M)
  have hΔ_pos : 0 < Δ := diam_pos_of_nontrivial_of_isBounded hbd
  let r := min (ε / 2) (Δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hΔ_pos)
  have hrd : ENNReal.ofReal r ≤ Metric.ediam (Set.univ : Set M) := by
    have hed_eq : ENNReal.ofReal Δ = Metric.ediam (Set.univ : Set M) := by
      dsimp [Δ]
      rw [Metric.diam, ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hbd)]
    rw [← hed_eq]
    exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (by linarith))
  have hsep : ∀ m : ℕ, ∃ f : Fin m → M, ∀ i j : Fin m, i ≠ j → ε ≤ dist (f i) (f j) := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
    | succ m ih =>
      obtain ⟨f, hf⟩ := ih
      let t : Finset M := Finset.univ.image f
      have hnot_sub : ¬ (Set.univ : Set M) ⊆ ⋃ y ∈ (t : Set M), Metric.ball y ε :=
        hnot (t : Set M) t.finite_toSet
      rw [Set.not_subset] at hnot_sub
      obtain ⟨z, -, hz⟩ := hnot_sub
      simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_ball, not_exists, not_lt] at hz
      let f' : Fin (m + 1) → M := Fin.snoc f z
      refine ⟨f', fun i j hij ↦ ?_⟩
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast j₀ =>
          simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
          exact hz (f j₀) (Finset.mem_image_of_mem f (Finset.mem_univ j₀))
      | cast i₀ =>
        induction j using Fin.lastCases with
        | last =>
          simp only [f', Fin.snoc_last, Fin.snoc_castSucc, dist_comm]
          exact hz (f i₀) (Finset.mem_image_of_mem f (Finset.mem_univ i₀))
        | cast j₀ =>
          simp only [f', Fin.snoc_castSucc]
          exact hf i₀ j₀ fun h0 ↦ hij (congrArg Fin.castSucc h0)
  let B : ℝ := μ.real Set.univ / (C * r ^ d)
  let m : ℕ := Nat.floor (max 0 B) + 1
  obtain ⟨f, hf⟩ := hsep m
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun i ↦ Metric.ball (f i) r) := by
    intro i _ j _ hij
    refine Metric.ball_disjoint_ball ?_
    have hr_le : r + r ≤ ε := by
      have : r ≤ ε / 2 := min_le_left _ _
      linarith
    exact hr_le.trans (hf i j hij)
  have hcard := h.card_le_of_pairwiseDisjoint_ball Finset.univ f hr_pos hrd hdisj
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hm_gt : B < (m : ℝ) := by
    dsimp [m]; push_cast
    exact (le_max_right 0 B).trans_lt (Nat.lt_floor_add_one (max 0 B))
  linarith

/-- A bounded finite-measure `d`-Ahlfors regular Borel metric space (`[Nontrivial M]`)
has a second-countable topology (so `BorelSpace (M × M)` holds). -/
theorem IsDiamAhlforsRegularWith.secondCountableTopology [BorelSpace M] [Nontrivial M]
    {μ : Measure M} [IsFiniteMeasure μ] {d C D : ℝ}
    (hbd : Bornology.IsBounded (Set.univ : Set M))
    (h : IsDiamAhlforsRegularWith μ d C D) :
    SecondCountableTopology M := by
  have hsep_set : TopologicalSpace.IsSeparable (Set.univ : Set M) :=
    (h.totallyBounded hbd).isSeparable
  have : TopologicalSpace.SeparableSpace M := ⟨by
    obtain ⟨s, hs_cnt, hs_dense⟩ := hsep_set
    exact ⟨s, hs_cnt, dense_iff_closure_eq.mpr
      (Set.Subset.antisymm (subset_univ _) hs_dense)⟩⟩
  exact UniformSpace.secondCountable_of_separable M

/-- A `d`-Ahlfors regular measure with `0 < d` on a nontrivial metric space is atomless. -/
theorem IsDiamAhlforsRegularWith.measure_singleton_eq_zero [Nontrivial M]
    {μ : Measure M} {d C D : ℝ} (hd : 0 < d) (h : IsDiamAhlforsRegularWith μ d C D) (p : M) :
    μ {p} = 0 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have hed_pos : 0 < Metric.ediam (Set.univ : Set M) :=
    lt_of_lt_of_le (edist_pos.mpr hxy) (Metric.edist_le_ediam_of_mem (mem_univ x) (mem_univ y))
  obtain ⟨r₀, -, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hed_pos
  have hr₀ : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀_pos
  have htend_real : Tendsto (fun n : ℕ ↦ D * (r₀ / ((n : ℝ) + 1)) ^ d) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ r₀ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Real.zero_rpow hd.ne'] using (hdiv.rpow_const (Or.inr hd.le)).const_mul D
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (D * (r₀ / ((n : ℝ) + 1)) ^ d))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal htend_real
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_) zero_le
  have hrn_pos : 0 < r₀ / ((n : ℝ) + 1) := by positivity
  have hrn_le : ENNReal.ofReal (r₀ / ((n : ℝ) + 1)) ≤ Metric.ediam (Set.univ : Set M) :=
    (ENNReal.ofReal_le_ofReal (div_le_self hr₀.le (by linarith))).trans hr₀_lt.le
  exact (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hrn_pos))).trans
    (h.measure_ball_le p hrn_pos hrn_le)

end MetricTopologicalConsequences

/-! ### 2. Cyclic Successor and Hamiltonian Cycle Bridge -/

section Tours

/-- Cyclic successor `i ↦ (i + 1) mod n` on `Fin n` (valid for all `n : ℕ`, avoiding `[NeZero n]`).
-/
def cyclicSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.2)⟩

@[simp, grind =]
theorem cyclicSucc_val {n : ℕ} (i : Fin n) :
    (cyclicSucc i).1 = (i.1 + 1) % n := by
  rfl

/-- When `i.1 + 1 < n`, `cyclicSucc i` is `⟨i.1 + 1, hi⟩`. -/
theorem cyclicSucc_of_lt {n : ℕ} {i : Fin n} (hi : i.1 + 1 < n) :
    cyclicSucc i = ⟨i.1 + 1, hi⟩ := by
  ext
  simp [Nat.mod_eq_of_lt hi]

/-- `cyclicSucc` as a permutation `Equiv.Perm (Fin n)`. -/
def cyclicSuccEquiv (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := cyclicSucc
  invFun i := ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.2)⟩
  left_inv i := by
    ext
    have hi := i.2
    have h1 : (i.1 + 1) % n + (n - 1) = i.1 + n * (if i.1 + 1 = n then 0 else 1) := by
      by_cases h : i.1 + 1 = n
      · simp [h]; omega
      · have hlt : i.1 + 1 < n := by omega
        simp [h, Nat.mod_eq_of_lt hlt]
        omega
    dsimp only [cyclicSucc]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext
    have hi := i.2
    have h1 : (i.1 + (n - 1)) % n + 1 = i.1 + n * (if i.1 = 0 then 1 else 0) := by
      by_cases h : i.1 = 0
      · have hlt : n - 1 < n := by omega
        simp [h, Nat.mod_eq_of_lt hlt]
        omega
      · have hmod : (i.1 + (n - 1)) % n = i.1 - 1 := by
          have heq : i.1 + (n - 1) = (i.1 - 1) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp [h, hmod]
        omega
    dsimp only [cyclicSucc]
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

@[simp]
theorem cyclicSuccEquiv_apply {n : ℕ} (i : Fin n) : cyclicSuccEquiv n i = cyclicSucc i := by
  rfl

/-- Canonical `ProbabilityTheory.cycleTourLength` written in terms of `cyclicSucc`. -/
theorem cycleTourLength_eq_sum_cyclicSucc {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (pts : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    ProbabilityTheory.cycleTourLength pts σ =
      ∑ i : Fin n, dist (pts (σ i)) (pts (σ (cyclicSucc i))) := by
  rw [ProbabilityTheory.cycleTourLength_def]
  rfl

/-- Upper bound on `ProbabilityTheory.cycleTourLength` in a bounded pseudometric space. -/
theorem cycleTourLength_le_mul_diam {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (hbd : Bornology.IsBounded (Set.univ : Set M)) (pts : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    ProbabilityTheory.cycleTourLength pts σ ≤ (n : ℝ) * Metric.diam (Set.univ : Set M) := by
  rw [cycleTourLength_eq_sum_cyclicSucc]
  calc
    ∑ i : Fin n, dist (pts (σ i)) (pts (σ (cyclicSucc i)))
        ≤ ∑ _i : Fin n, Metric.diam (Set.univ : Set M) :=
      Finset.sum_le_sum fun _ _ ↦ Metric.dist_le_diam_of_mem hbd (mem_univ _) (mem_univ _)
    _ = (n : ℝ) * Metric.diam (Set.univ : Set M) := by simp

/-- On a subsingleton space, every tour has `ProbabilityTheory.cycleTourLength = 0`. -/
theorem cycleTourLength_eq_zero_of_subsingleton {M : Type*} [PseudoMetricSpace M] [Subsingleton M]
    {n : ℕ} (pts : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    ProbabilityTheory.cycleTourLength pts σ = 0 := by
  rw [cycleTourLength_eq_sum_cyclicSucc]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Subsingleton.elim (pts (σ i)) (pts (σ (cyclicSucc i))), dist_self]

/-- Bridge to `SimpleGraph.Walk.IsHamiltonianCycle`: for `n ≥ 3`, every cyclic tour order
`σ : Equiv.Perm (Fin n)` induces a Hamiltonian cycle of length `n` in
`SimpleGraph.completeGraph (Fin n)`. -/
theorem isHamiltonianCycle_of_perm {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ∃ p : (SimpleGraph.completeGraph (Fin n)).Walk (σ ⟨0, by omega⟩) (σ ⟨0, by omega⟩),
      p.IsHamiltonianCycle ∧ p.length = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let f : SimpleGraph.cycleGraph (k + 3) →g SimpleGraph.completeGraph (Fin (k + 3)) :=
    ⟨σ, fun {_ _} h ↦ σ.injective.ne h.ne⟩
  have hbij : Function.Bijective f := σ.bijective
  let w := (SimpleGraph.cycleGraph.cycle k).map f
  have hw_cyc : w.IsHamiltonianCycle :=
    (SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle k).map hbij
  have hw_len : w.length = k + 3 := by
    dsimp [w]
    rw [SimpleGraph.Walk.length_map,
      (SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle k).length_eq, Fintype.card_fin]
  exact ⟨w, hw_cyc, hw_len⟩

end Tours

/-! ### 3. Nearest-Neighbor Heuristic and Property `(\star)` -/

section NearestNeighbor

variable {M : Type*} [PseudoMetricSpace M]

/-- Visit order `σ : Equiv.Perm (Fin n)` is a *Nearest-Neighbor tour* for `pts : Fin n → M` if at
every step `i` with `i.1 + 1 < n`, the next chosen point `σ (cyclicSucc i)` minimizes distance from
`pts (σ i)` among all still-unvisited points `σ j` (`i.1 < j.1`). -/
def IsNearestNeighborTour {n : ℕ} (pts : Fin n → M) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i j : Fin n), i.1 + 1 < n → i.1 < j.1 →
    dist (pts (σ i)) (pts (σ (cyclicSucc i))) ≤ dist (pts (σ i)) (pts (σ j))

/-- Definitional unfolding of `IsNearestNeighborTour`. -/
theorem isNearestNeighborTour_def {n : ℕ} (pts : Fin n → M) (σ : Equiv.Perm (Fin n)) :
    IsNearestNeighborTour pts σ =
      (∀ (i j : Fin n), i.1 + 1 < n → i.1 < j.1 →
        dist (pts (σ i)) (pts (σ (cyclicSucc i))) ≤ dist (pts (σ i)) (pts (σ j))) := by
  rfl

@[simp, grind =]
theorem isNearestNeighborTour_iff {n : ℕ} {pts : Fin n → M} {σ : Equiv.Perm (Fin n)} :
    IsNearestNeighborTour pts σ ↔
      ∀ (i j : Fin n), i.1 + 1 < n → i.1 < j.1 →
        dist (pts (σ i)) (pts (σ (cyclicSucc i))) ≤ dist (pts (σ i)) (pts (σ j)) := by
  rfl

/-- Nearest-Neighbor step inequality: for `i < j` with `i.1 + 1 < n`, `pts (σ j)` does not belong
to the open ball `Metric.ball (pts (σ i)) (dist (pts (σ i)) (pts (σ (cyclicSucc i))))`. -/
theorem IsNearestNeighborTour.notMem_ball_of_lt {n : ℕ} {pts : Fin n → M}
    {σ : Equiv.Perm (Fin n)} (hnn : IsNearestNeighborTour pts σ)
    {i j : Fin n} (hi : i.1 + 1 < n) (hij : i.1 < j.1) :
    pts (σ j) ∉ Metric.ball (pts (σ i)) (dist (pts (σ i)) (pts (σ (cyclicSucc i)))) := by
  rw [isNearestNeighborTour_iff] at hnn
  rw [Metric.mem_ball, dist_comm, not_lt]
  exact hnn i j hi hij

/-- Property `(\star)` (`main.tex:224`) for Nearest-Neighbor tours on the first `n - 1` steps. -/
theorem IsNearestNeighborTour.star_property {n : ℕ} {pts : Fin n → M}
    {σ : Equiv.Perm (Fin n)} (hnn : IsNearestNeighborTour pts σ)
    {i j : Fin (n - 1)} (hij : i ≠ j) :
    let i' : Fin n := ⟨i.1, by omega⟩
    let j' : Fin n := ⟨j.1, by omega⟩
    pts (σ j') ∉ Metric.ball (pts (σ i')) (dist (pts (σ i')) (pts (σ (cyclicSucc i')))) ∨
      pts (σ i') ∉ Metric.ball (pts (σ j')) (dist (pts (σ j')) (pts (σ (cyclicSucc j')))) := by
  have hi2 := i.2
  have hj2 := j.2
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hi_lt : (⟨i.1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
    exact Or.inl (hnn.notMem_ball_of_lt hi_lt hlt)
  · have hj_lt : (⟨j.1, by omega⟩ : Fin n).1 + 1 < n := by dsimp; omega
    exact Or.inr (hnn.notMem_ball_of_lt hj_lt hgt)

/-- Existence of a Nearest-Neighbor tour on any finite point configuration `pts : Fin n → M`. -/
theorem exists_isNearestNeighborTour {n : ℕ} (pts : Fin n → M) :
    ∃ σ : Equiv.Perm (Fin n), IsNearestNeighborTour pts σ := by
  classical
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ f : Fin k ↪ Fin n,
        ∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin n),
          (∀ (a : Fin k), a.1 ≤ i.1 → f a ≠ v) →
            dist (pts (f i)) (pts (f ⟨i.1 + 1, hi⟩)) ≤ dist (pts (f i)) (pts v) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨⟨Fin.elim0, fun a _ _ ↦ a.elim0⟩, fun a _ _ _ ↦ a.elim0⟩
    | succ k ih =>
      intro hk
      cases k with
      | zero =>
        refine ⟨⟨fun _ ↦ ⟨0, hk⟩, fun a b _ ↦ ?_⟩, fun i hi _ _ ↦ by omega⟩
        ext; omega
      | succ m =>
        obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hk)
        let used : Finset (Fin n) := Finset.univ.image f
        let avail : Finset (Fin n) := Finset.univ \ used
        have havail_ne : avail.Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
          simp only [Finset.card_univ, Fintype.card_fin, used,
            Finset.card_image_of_injective _ f.injective]
          omega
        let last : Fin n := f (Fin.last m)
        obtain ⟨w, hw_mem, hw_min⟩ :=
          avail.exists_min_image (fun v ↦ dist (pts last) (pts v)) havail_ne
        have hw_not_used : w ∉ used := (Finset.mem_sdiff.mp hw_mem).2
        have hw_ne : ∀ a : Fin (m + 1), f a ≠ w := fun a ha ↦
          hw_not_used (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
        let f' : Fin (m + 2) → Fin n := Fin.snoc f w
        have hf'_inj : Function.Injective f' := by
          intro a b hab
          induction a using Fin.lastCases with
          | last =>
            induction b using Fin.lastCases with
            | last => rfl
            | cast b₀ =>
              simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hw_ne b₀ hab.symm).elim
          | cast a₀ =>
            induction b using Fin.lastCases with
            | last =>
              simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hw_ne a₀ hab).elim
            | cast b₀ =>
              simp only [f', Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (f.injective hab)
        let emb : Fin (m + 2) ↪ Fin n := ⟨f', hf'_inj⟩
        refine ⟨emb, fun i hi v hv ↦ ?_⟩
        change dist (pts (f' i)) (pts (f' ⟨i.1 + 1, hi⟩)) ≤ dist (pts (f' i)) (pts v)
        by_cases him : i.1 < m
        · have hi0 : i.1 < m + 1 := by omega
          have hi1 : i.1 + 1 < m + 1 := by omega
          let j0 : Fin (m + 1) := ⟨i.1, hi0⟩
          let j1 : Fin (m + 1) := ⟨i.1 + 1, hi1⟩
          have hfi : f' i = f j0 :=
            (congrArg f' (show i = j0.castSucc from rfl)).trans (Fin.snoc_castSucc _ _ _)
          have hfsucc : f' ⟨i.1 + 1, hi⟩ = f j1 :=
            (congrArg f' (show (⟨i.1 + 1, hi⟩ : Fin (m + 2)) = j1.castSucc from rfl)).trans
              (Fin.snoc_castSucc _ _ _)
          rw [hfi, hfsucc]
          exact hf j0 hi1 v fun a ha ↦ by
            simpa only [emb, Function.Embedding.coeFn_mk, f', Fin.snoc_castSucc] using
              hv a.castSucc ha
        · have him_eq : i.1 = m := by omega
          have hfi : f' i = last :=
            (congrArg f' (Fin.ext him_eq : i = (Fin.last m).castSucc)).trans
              (Fin.snoc_castSucc _ _ _)
          have hfsucc : f' ⟨i.1 + 1, hi⟩ = w :=
            (congrArg f' (Fin.ext (by dsimp; omega) :
              (⟨i.1 + 1, hi⟩ : Fin (m + 2)) = Fin.last (m + 1))).trans (Fin.snoc_last _ _)
          have hv_avail : v ∈ avail := by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ v, fun hv_used ↦ ?_⟩
            rcases Finset.mem_image.mp hv_used with ⟨a, _, rfl⟩
            have ha_le : a.castSucc.1 ≤ i.1 := by have := a.2; dsimp; omega
            have hne := hv a.castSucc ha_le
            simp only [emb, Function.Embedding.coeFn_mk, f', Fin.snoc_castSucc] at hne
            exact hne rfl
          rw [hfi, hfsucc]
          exact hw_min v hv_avail
  obtain ⟨f, hf⟩ := hstep n le_rfl
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f f.injective.bijective_of_finite
  refine ⟨σ, ?_⟩
  rw [isNearestNeighborTour_iff]
  intro i j hi hij
  rw [cyclicSucc_of_lt hi]
  change dist (pts (f i)) (pts (f ⟨i.1 + 1, hi⟩)) ≤ dist (pts (f i)) (pts (f j))
  exact hf i hi (f j) fun a ha hfa ↦ by
    have haj := congrArg Fin.val (f.injective hfa)
    omega

end NearestNeighbor

end Papers.arxiv_2310_03222

end
