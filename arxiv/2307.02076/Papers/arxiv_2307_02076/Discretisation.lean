module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth M. Mayer, Laura Cottatellucci,
   Robert Schober, "Optimal Transmit Antenna Deployment and Power Allocation for Wireless Power
   Supply in an Indoor Space", arXiv:2307.02076 (v2), https://arxiv.org/abs/2307.02076, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3407861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02076.Optimization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UniformSpace.Compact

/-!
# System Discretisation, Convergence, Benchmark Schemes, and Channel Sensitivity

Formalizes the discrete convex epigraph optimization problem on finite transmit antenna grids,
uniform 2D `(N + 1)²` and 1D `(N + 1)` midpoint sampling grids, convergence of discrete optimal
values to the continuous optimal worst-case floor power as `N → ∞`, the far-field center (`M-FF`)
and uniform (`M-UNI`) benchmark schemes, exact optimality of `M-FF` (`m = 1/6` at height `L_y = 2`)
for unit-aspect-ratio (`1/1`) square rooms with four-corner floor receiver lattices, and the
Rician small-scale fading channel and spatial correlation matrix.

## Main declarations

* `Papers.arxiv_2307_02076.discreteDist`,
  `Papers.arxiv_2307_02076.IsDiscreteEpigraphFeasible`,
  `Papers.arxiv_2307_02076.discreteOptimalValue`,
  `Papers.arxiv_2307_02076.exists_discrete_optimal`,
  `Papers.arxiv_2307_02076.discrete_epigraph_optimal_iff`,
  `Papers.arxiv_2307_02076.discreteOptimalValue_le_optimalPowerValue`: discrete convex
  epigraph formulation and compactness attainment over `Convexity.StdSimplex`.
* `Papers.arxiv_2307_02076.gridCoord1D`, `Papers.arxiv_2307_02076.cellIdx1D`,
  `Papers.arxiv_2307_02076.uniformGrid2DPoint`, `Papers.arxiv_2307_02076.uniformGrid2D`,
  `Papers.arxiv_2307_02076.uniformGrid1DPoint`, `Papers.arxiv_2307_02076.uniformGrid1DPoints`,
  `Papers.arxiv_2307_02076.tendsto_discreteOptimalValue`,
  `Papers.arxiv_2307_02076.tendsto_discreteOptimalValue_uniformGrid1D`: uniform midpoint
  discretisation grids and convergence of discrete optimal values to the continuous optima.
* `Papers.arxiv_2307_02076.discreteRelativeDiff`,
  `Papers.arxiv_2307_02076.tendsto_discreteRelativeDiff_uniformGrid2D`,
  `Papers.arxiv_2307_02076.tendsto_discreteRelativeDiff_uniformGrid1D`: consecutive-iteration
  relative objective difference and convergence to `0` as `N → ∞`.
* `Papers.arxiv_2307_02076.mFFDist`, `Papers.arxiv_2307_02076.mUniDist`,
  `Papers.arxiv_2307_02076.pruneWeights`, `Papers.arxiv_2307_02076.prunedDist`,
  `Papers.arxiv_2307_02076.mS75Threshold`, `Papers.arxiv_2307_02076.mS75Dist`,
  `Papers.arxiv_2307_02076.unitAspectRatio_mFF_optimal`,
  `Papers.arxiv_2307_02076.unitAspectRatio_mFF_optimal_of_corners`,
  `Papers.arxiv_2307_02076.twoMeterCube_mFF_optimal`,
  `Papers.arxiv_2307_02076.sampleRoom_mFF_optimal`: benchmark schemes `M-FF`, `M-UNI`, and
  `M-S75`, thresholding-and-renormalization loss bounds, and exact `1/1` benchmark room optimality.
* `Papers.arxiv_2307_02076.ricianChannel`,
  `Papers.arxiv_2307_02076.spatialCorrelationMatrix`,
  `Papers.arxiv_2307_02076.spatialCorrelationMatrix_diag_eq_one`,
  `Papers.arxiv_2307_02076.spatialCorrelationMatrix_symm`,
  `Papers.arxiv_2307_02076.isSymm_spatialCorrelationMatrix`: Rician fading channel and spatial
  correlation matrix.

## Source correspondence

* `Text/System_Discretisation.tex` (`arXiv:2307.02076v2`,
  Section IV): discretised epigraph problem eq. `(Problem: Epigraph General Problem Discrete)`,
  uniform `(N + 1)²` / `(N + 1)` level-of-discretisation grids, `10⁻⁶` weight thresholding, and
  consecutive relative objective difference.
* `Text/Performance_Sensitivity_Analysis.tex`
  (`arXiv:2307.02076v2`, Section V.B–C): `1/1` benchmark optimality (`M-OPT = M-FF`), benchmark
  schemes `M-FF`, `M-UNI`, and `M-S75`, Rician fading eq. `(eq: Rician Fading Channel)`, and spatial
  correlation matrix eq. `(eq: Spatial Correlation Matrix)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Convexity

namespace Papers.arxiv_2307_02076

/-! ### Discrete Convex Epigraph Problem -/

/-- Discrete probability distribution on a transmit aperture supported on a finite antenna grid
`txGrid` with simplex weights `w : Convexity.StdSimplex ℝ txGrid`. -/
noncomputable def discreteDist {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (w : Convexity.StdSimplex ℝ txGrid) :
    PowerDist tx.carrier :=
  ⟨∑ i : txGrid, ENNReal.ofReal (w.weights i) • Measure.dirac i.1, by
    refine ⟨?_⟩
    let μ : ↥txGrid → Measure tx.carrier := fun i ↦ ENNReal.ofReal (w.weights i) • Measure.dirac i.1
    change (∑ i : ↥txGrid, μ i) univ = 1
    rw [← Measure.sum_fintype μ, Measure.sum_apply_of_countable, tsum_fintype]
    have hterm : ∀ i : ↥txGrid, μ i univ = ENNReal.ofReal (w.weights i) := fun i ↦ by
      dsimp only [μ]
      simp [measure_univ]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ w.weights_nonneg i), w.total_of_fintype,
      ENNReal.ofReal_one]⟩

@[simp]
theorem toMeasure_discreteDist {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (w : Convexity.StdSimplex ℝ txGrid) :
    (discreteDist txGrid w : Measure tx.carrier) =
      ∑ i : txGrid, ENNReal.ofReal (w.weights i) • Measure.dirac i.1 := by
  rw [discreteDist]; rfl

theorem rxPower_discreteDist_continuousMap {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (w : Convexity.StdSimplex ℝ txGrid) (f : C(tx.carrier, ℝ)) :
    rxPower (discreteDist txGrid w) f = ∑ i : txGrid, w.weights i * f i.1 := by
  rw [rxPower_def, toMeasure_discreteDist]
  let μ : ↥txGrid → Measure tx.carrier := fun i ↦ ENNReal.ofReal (w.weights i) • Measure.dirac i.1
  change ∫ a, f a ∂(∑ i : ↥txGrid, μ i) = ∑ i : ↥txGrid, w.weights i * f i.1
  have hf_i : ∀ i : ↥txGrid, Integrable f (μ i) := fun i ↦
    (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
  rw [← Measure.sum_fintype μ,
    integral_sum_measure (integrable_sum_measure hf_i (hasSum_fintype _).summable), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [μ]
  rw [integral_smul_measure, integral_dirac' (⇑f) i.1 f.continuous.stronglyMeasurable,
    ENNReal.toReal_ofReal (w.weights_nonneg i), smul_eq_mul]

@[simp]
theorem rxPower_discreteDist {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (w : Convexity.StdSimplex ℝ txGrid) (r : ℝ × ℝ) :
    rxPower (discreteDist txGrid w) (floorKernelC tx r) =
      ∑ i : txGrid, w.weights i * floorKernel room r i.1.1 := by
  rw [rxPower_discreteDist_continuousMap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [floorKernelC_apply]

/-- Feasibility of epigraph level `o` and simplex weights `w` on finite antenna grid `txGrid`
for floor receiver grid `rxGrid`. -/
def IsDiscreteEpigraphFeasible {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (txGrid : Finset tx.carrier) (o : ℝ)
    (w : Convexity.StdSimplex ℝ txGrid) : Prop :=
  ∀ r ∈ rxGrid, o ≤ ∑ i : txGrid, w.weights i * floorKernel room r i.1.1

theorem isDiscreteEpigraphFeasible_iff {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (txGrid : Finset tx.carrier) (o : ℝ)
    (w : Convexity.StdSimplex ℝ txGrid) :
    IsDiscreteEpigraphFeasible tx rxGrid txGrid o w ↔
      ∀ r ∈ rxGrid, o ≤ ∑ i : txGrid, w.weights i * floorKernel room r i.1.1 := by
  rw [IsDiscreteEpigraphFeasible]

theorem isDiscreteEpigraphFeasible_iff_isEpigraphFeasible {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (txGrid : Finset tx.carrier)
    (o : ℝ) (w : Convexity.StdSimplex ℝ txGrid) :
    IsDiscreteEpigraphFeasible tx rxGrid txGrid o w ↔
      IsEpigraphFeasible tx rxGrid o (discreteDist txGrid w) := by
  rw [isDiscreteEpigraphFeasible_iff, isEpigraphFeasible_iff]
  simp_rw [rxPower_discreteDist]

theorem isDiscreteEpigraphFeasible_iff_le_worstFloorPower {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (txGrid : Finset tx.carrier) (o : ℝ) (w : Convexity.StdSimplex ℝ txGrid) :
    IsDiscreteEpigraphFeasible tx rxGrid txGrid o w ↔
      o ≤ worstFloorPower tx rxGrid hrx (discreteDist txGrid w) := by
  rw [isDiscreteEpigraphFeasible_iff_isEpigraphFeasible,
    isEpigraphFeasible_iff_le_worstFloorPower]

/-- Optimal worst-case floor channel gain achievable on finite transmit antenna grid `txGrid`. -/
noncomputable def discreteOptimalValue {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (txGrid : Finset tx.carrier)
    (_htx : txGrid.Nonempty) : ℝ :=
  sSup (Set.range fun w : Convexity.StdSimplex ℝ txGrid ↦
    worstFloorPower tx rxGrid hrx (discreteDist txGrid w))

theorem discreteOptimalValue_def {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (txGrid : Finset tx.carrier)
    (htx : txGrid.Nonempty) :
    discreteOptimalValue tx rxGrid hrx txGrid htx =
      sSup (Set.range fun w : Convexity.StdSimplex ℝ txGrid ↦
        worstFloorPower tx rxGrid hrx (discreteDist txGrid w)) := by
  rw [discreteOptimalValue]

private lemma continuous_worstFloorPower_discreteDist {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (txGrid : Finset tx.carrier) :
    Continuous (fun w : Convexity.StdSimplex ℝ txGrid ↦
      worstFloorPower tx rxGrid hrx (discreteDist txGrid w)) := by
  have heq : (fun w : Convexity.StdSimplex ℝ txGrid ↦
      worstFloorPower tx rxGrid hrx (discreteDist txGrid w)) =
      rxGrid.inf' hrx fun r w ↦ ∑ i : txGrid, w.weights i * floorKernel room r i.1.1 := by
    ext w
    rw [Finset.inf'_apply, worstFloorPower_def]
    exact Finset.inf'_congr hrx rfl fun r _ ↦ rxPower_discreteDist txGrid w r
  rw [heq]
  refine Continuous.finset_inf' hrx fun r _ ↦ continuous_finsetSum _ fun i _ ↦ ?_
  have hw : Continuous (fun w : Convexity.StdSimplex ℝ txGrid ↦ w.weights i) :=
    (continuous_apply i).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ↥txGrid).continuous
  exact hw.mul continuous_const

theorem exists_discrete_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (txGrid : Finset tx.carrier)
    (htx : txGrid.Nonempty) :
    ∃ wstar : Convexity.StdSimplex ℝ txGrid,
      IsMaxOn (fun w ↦ worstFloorPower tx rxGrid hrx (discreteDist txGrid w)) Set.univ wstar ∧
        worstFloorPower tx rxGrid hrx (discreteDist txGrid wstar) =
          discreteOptimalValue tx rxGrid hrx txGrid htx := by
  have hne_sub : Nonempty ↥txGrid := htx.to_subtype
  have hne : (Set.univ : Set (Convexity.StdSimplex ℝ txGrid)).Nonempty := Set.univ_nonempty
  obtain ⟨wstar, -, hmax⟩ := isCompact_univ.exists_isMaxOn hne
    (continuous_worstFloorPower_discreteDist tx rxGrid hrx txGrid).continuousOn
  have heq : worstFloorPower tx rxGrid hrx (discreteDist txGrid wstar) =
      discreteOptimalValue tx rxGrid hrx txGrid htx := by
    rw [discreteOptimalValue_def]
    refine le_antisymm (le_csSup ⟨worstFloorPower tx rxGrid hrx (discreteDist txGrid wstar), by
      rintro _ ⟨w, rfl⟩; exact hmax (mem_univ w)⟩ ⟨wstar, rfl⟩) ?_
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hmax (mem_univ w))
  exact ⟨wstar, hmax, heq⟩

private lemma isMaxOn_discrete_eq {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (txGrid : Finset tx.carrier)
    (htx : txGrid.Nonempty) {wstar : Convexity.StdSimplex ℝ txGrid}
    (hmax : IsMaxOn (fun w ↦ worstFloorPower tx rxGrid hrx (discreteDist txGrid w))
      Set.univ wstar) :
    worstFloorPower tx rxGrid hrx (discreteDist txGrid wstar) =
      discreteOptimalValue tx rxGrid hrx txGrid htx := by
  obtain ⟨wopt, hopt_max, hopt_eq⟩ := exists_discrete_optimal tx rxGrid hrx txGrid htx
  rw [← hopt_eq]
  exact le_antisymm (hopt_max (mem_univ wstar)) (hmax (mem_univ wopt))

theorem worstFloorPower_discreteDist_le_discreteOptimalValue {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty)
    (w : Convexity.StdSimplex ℝ txGrid) :
    worstFloorPower tx rxGrid hrx (discreteDist txGrid w) ≤
      discreteOptimalValue tx rxGrid hrx txGrid htx := by
  obtain ⟨wstar, hmax, heq⟩ := exists_discrete_optimal tx rxGrid hrx txGrid htx
  exact (hmax (mem_univ w)).trans_eq heq

theorem discreteOptimalValue_pos {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (txGrid : Finset tx.carrier)
    (htx : txGrid.Nonempty) :
    0 < discreteOptimalValue tx rxGrid hrx txGrid htx := by
  obtain ⟨wstar, -, heq⟩ := exists_discrete_optimal tx rxGrid hrx txGrid htx
  rw [← heq]
  exact worstFloorPower_pos tx rxGrid hrx (discreteDist txGrid wstar)

theorem discrete_epigraph_optimal_iff {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (txGrid : Finset tx.carrier)
    (htx : txGrid.Nonempty) (o : ℝ) (w : Convexity.StdSimplex ℝ txGrid) :
    (IsDiscreteEpigraphFeasible tx rxGrid txGrid o w ∧
      ∀ o' : ℝ, ∀ w' : Convexity.StdSimplex ℝ txGrid,
        IsDiscreteEpigraphFeasible tx rxGrid txGrid o' w' → o' ≤ o) ↔
      (IsMaxOn (fun u ↦ worstFloorPower tx rxGrid hrx (discreteDist txGrid u)) Set.univ w ∧
        o = discreteOptimalValue tx rxGrid hrx txGrid htx) := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    have ho_eq : o = worstFloorPower tx rxGrid hrx (discreteDist txGrid w) := le_antisymm
      ((isDiscreteEpigraphFeasible_iff_le_worstFloorPower tx rxGrid hrx txGrid o w).mp hfeas)
      (hopt _ w ((isDiscreteEpigraphFeasible_iff_le_worstFloorPower
        tx rxGrid hrx txGrid _ w).mpr le_rfl))
    have hmax : IsMaxOn (fun u ↦ worstFloorPower tx rxGrid hrx (discreteDist txGrid u))
        Set.univ w := by
      intro w' _
      change worstFloorPower tx rxGrid hrx (discreteDist txGrid w') ≤
        worstFloorPower tx rxGrid hrx (discreteDist txGrid w)
      rw [← ho_eq]
      exact hopt _ w' ((isDiscreteEpigraphFeasible_iff_le_worstFloorPower
        tx rxGrid hrx txGrid _ w').mpr le_rfl)
    exact ⟨hmax, ho_eq.trans (isMaxOn_discrete_eq tx rxGrid hrx txGrid htx hmax)⟩
  · rintro ⟨hmax, ho⟩
    have hm_eq : worstFloorPower tx rxGrid hrx (discreteDist txGrid w) = o :=
      (isMaxOn_discrete_eq tx rxGrid hrx txGrid htx hmax).trans ho.symm
    refine ⟨(isDiscreteEpigraphFeasible_iff_le_worstFloorPower
      tx rxGrid hrx txGrid o w).mpr hm_eq.ge, ?_⟩
    intro o' w' hfeas'
    exact ((isDiscreteEpigraphFeasible_iff_le_worstFloorPower
      tx rxGrid hrx txGrid o' w').mp hfeas').trans ((hmax (mem_univ w')).trans_eq hm_eq)

theorem discreteOptimalValue_le_optimalPowerValue {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty) :
    discreteOptimalValue tx rxGrid hrx txGrid htx ≤ optimalPowerValue tx rxGrid hrx := by
  obtain ⟨wstar, -, heq⟩ := exists_discrete_optimal tx rxGrid hrx txGrid htx
  rw [← heq]
  exact worstFloorPower_le_optimalPowerValue tx rxGrid hrx (discreteDist txGrid wstar)

/-! ### Uniform Midpoint Sampling Grids and Convergence -/

/-- Midpoint coordinate of the `k`-th subinterval when `[a, b]` is partitioned into `N + 1` equal
subintervals. -/
noncomputable def gridCoord1D (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  a + ((k : ℝ) + 1 / 2) * ((b - a) / ((N : ℝ) + 1))

theorem gridCoord1D_def (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    gridCoord1D a b N k = a + ((k : ℝ) + 1 / 2) * ((b - a) / ((N : ℝ) + 1)) := by
  rw [gridCoord1D]

theorem gridCoord1D_mem_Ioo {a b : ℝ} (hab : a < b) (N : ℕ) (k : Fin (N + 1)) :
    gridCoord1D a b N k ∈ Ioo a b := by
  rw [gridCoord1D_def, mem_Ioo]
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.1
  have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast k.isLt
  have hstep : 0 < (b - a) / ((N : ℝ) + 1) := div_pos (sub_pos.mpr hab) hN
  refine ⟨?_, ?_⟩
  · nlinarith
  · have hlt : (k : ℝ) + 1 / 2 < (N : ℝ) + 1 := by linarith
    have hmul : ((k : ℝ) + 1 / 2) * ((b - a) / ((N : ℝ) + 1)) <
        ((N : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) :=
      mul_lt_mul_of_pos_right hlt hstep
    rw [mul_div_cancel₀ _ hN.ne'] at hmul
    linarith

theorem gridCoord1D_mem_Icc {a b : ℝ} (hab : a < b) (N : ℕ) (k : Fin (N + 1)) :
    gridCoord1D a b N k ∈ Icc a b :=
  Ioo_subset_Icc_self (gridCoord1D_mem_Ioo hab N k)

theorem gridCoord1D_strictMono {a b : ℝ} (hab : a < b) (N : ℕ) :
    StrictMono (gridCoord1D a b N) := by
  intro k₁ k₂ hk
  rw [gridCoord1D_def, gridCoord1D_def]
  have hstep : 0 < (b - a) / ((N : ℝ) + 1) := div_pos (sub_pos.mpr hab) (by positivity)
  have hk_real : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk
  nlinarith

/-- Quantization map sending a real coordinate `t` to the index of its cell in the `(N + 1)`-cell
uniform partition of `[a, b]`. -/
noncomputable def cellIdx1D (a b : ℝ) (N : ℕ) (t : ℝ) : Fin (N + 1) :=
  ⟨min N (Int.toNat (Int.floor ((t - a) / ((b - a) / ((N : ℝ) + 1))))),
    Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem cellIdx1D_def (a b : ℝ) (N : ℕ) (t : ℝ) :
    cellIdx1D a b N t =
      ⟨min N (Int.toNat (Int.floor ((t - a) / ((b - a) / ((N : ℝ) + 1))))),
        Nat.lt_succ_of_le (min_le_left _ _)⟩ := by
  rw [cellIdx1D]

theorem measurable_cellIdx1D (a b : ℝ) (N : ℕ) : Measurable (cellIdx1D a b N) := by
  have hfn : cellIdx1D a b N =
      (fun m : ℤ ↦ (⟨min N m.toNat, Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (N + 1))) ∘
        fun t : ℝ ↦ Int.floor ((t - a) / ((b - a) / ((N : ℝ) + 1))) := by
    ext t
    rw [cellIdx1D_def]
    rfl
  rw [hfn]
  have hfloor : Measurable (fun t : ℝ ↦ Int.floor ((t - a) / ((b - a) / ((N : ℝ) + 1)))) :=
    Int.floor_mono.measurable.comp ((measurable_id.sub_const a).div_const _)
  exact measurable_from_top.comp hfloor

theorem abs_sub_gridCoord1D_cellIdx1D_le_half {a b : ℝ} (hab : a < b) (N : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    |t - gridCoord1D a b N (cellIdx1D a b N t)| ≤ (b - a) / (2 * ((N : ℝ) + 1)) := by
  set h : ℝ := (b - a) / ((N : ℝ) + 1)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hN
  set u : ℝ := (t - a) / h
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hh.le
  have hu1 : u ≤ (N : ℝ) + 1 := by
    rw [show u = (t - a) / h from rfl, div_le_iff₀ hh]
    calc
      t - a ≤ b - a := sub_le_sub_right ht.2 a
      _ = ((N : ℝ) + 1) * h := (mul_div_cancel₀ _ hN.ne').symm
  set m : ℤ := Int.floor u
  have hm0 : 0 ≤ m := Int.floor_nonneg.mpr hu0
  have hm_nat : (Int.toNat m : ℝ) = (m : ℝ) := by
    have hz : ((Int.toNat m : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
    exact_mod_cast hz
  have hdiff_eq : t - gridCoord1D a b N (cellIdx1D a b N t) =
      (u - ((cellIdx1D a b N t : ℝ) + 1 / 2)) * h := by
    rw [gridCoord1D_def]
    have ht_eq : t = a + u * h := by
      dsimp only [u]; rw [div_mul_cancel₀ _ hh.ne']; ring
    rw [ht_eq]; ring
  have hcell_val : (cellIdx1D a b N t : ℝ) = (min N (Int.toNat m) : ℕ) := by
    rw [cellIdx1D_def]
  have hub : |u - ((cellIdx1D a b N t : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    rw [hcell_val]
    by_cases hle : Int.toNat m ≤ N
    · rw [min_eq_right hle, hm_nat]
      have hm_le : (m : ℝ) ≤ u := Int.floor_le u
      have hu_lt : u < (m : ℝ) + 1 := Int.lt_floor_add_one u
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hgt : N < Int.toNat m := lt_of_not_ge hle
      rw [min_eq_left hgt.le]
      have hm_ge : (N : ℝ) + 1 ≤ (m : ℝ) := by
        rw [← hm_nat]
        exact_mod_cast Nat.succ_le_of_lt hgt
      have hm_le : (m : ℝ) ≤ u := Int.floor_le u
      have hu_eq : u = (N : ℝ) + 1 := le_antisymm hu1 (hm_ge.trans hm_le)
      rw [hu_eq, abs_le]
      exact ⟨by norm_num, by norm_num⟩
  rw [hdiff_eq, abs_mul, abs_of_pos hh]
  calc
    |u - ((cellIdx1D a b N t : ℝ) + 1 / 2)| * h ≤ (1 / 2) * h :=
      mul_le_mul_of_nonneg_right hub hh.le
    _ = (b - a) / (2 * ((N : ℝ) + 1)) := by dsimp only [h]; field_simp

theorem abs_sub_gridCoord1D_cellIdx1D_le {a b : ℝ} (hab : a < b) (N : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    |t - gridCoord1D a b N (cellIdx1D a b N t)| ≤ (b - a) / ((N : ℝ) + 1) := by
  refine (abs_sub_gridCoord1D_cellIdx1D_le_half hab N ht).trans ?_
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
  exact div_le_div_of_nonneg_left hba hN (by linarith)

/-- Grid point at index `k = (k_x, k_z)` in the uniform `(N + 1) × (N + 1)` midpoint grid on
`tx.carrier`. -/
noncomputable def uniformGrid2DPoint {room : CuboidRoom} (tx : TransmitRectangle room)
    (N : ℕ) (k : Fin (N + 1) × Fin (N + 1)) : tx.carrier :=
  ⟨(gridCoord1D (-tx.Lax / 2) (tx.Lax / 2) N k.1,
    gridCoord1D (-tx.Laz / 2) (tx.Laz / 2) N k.2), by
    rw [TransmitRectangle.mem_carrier]
    exact ⟨gridCoord1D_mem_Icc (by linarith [tx.hLax_pos]) N k.1,
           gridCoord1D_mem_Icc (by linarith [tx.hLaz_pos]) N k.2⟩⟩

@[simp]
theorem uniformGrid2DPoint_val {room : CuboidRoom} (tx : TransmitRectangle room)
    (N : ℕ) (k : Fin (N + 1) × Fin (N + 1)) :
    (uniformGrid2DPoint tx N k).1 =
      (gridCoord1D (-tx.Lax / 2) (tx.Lax / 2) N k.1,
       gridCoord1D (-tx.Laz / 2) (tx.Laz / 2) N k.2) := by
  rw [uniformGrid2DPoint]

theorem uniformGrid2DPoint_injective {room : CuboidRoom} (tx : TransmitRectangle room)
    (N : ℕ) : Function.Injective (uniformGrid2DPoint tx N) := by
  intro k₁ k₂ h
  have hval := congrArg Subtype.val h
  rw [uniformGrid2DPoint_val, uniformGrid2DPoint_val, Prod.mk.injEq] at hval
  ext : 1
  · exact (gridCoord1D_strictMono (by linarith [tx.hLax_pos]) N).injective hval.1
  · exact (gridCoord1D_strictMono (by linarith [tx.hLaz_pos]) N).injective hval.2

/-- Uniform `(N + 1)²`-element midpoint grid on the 2D ceiling transmit aperture `tx.carrier`. -/
noncomputable def uniformGrid2D {room : CuboidRoom} (tx : TransmitRectangle room)
    (N : ℕ) : Finset tx.carrier := by
  classical exact Finset.univ.image (uniformGrid2DPoint tx N)

theorem uniformGrid2D_def {room : CuboidRoom} (tx : TransmitRectangle room) (N : ℕ) :
    uniformGrid2D tx N = by classical exact Finset.univ.image (uniformGrid2DPoint tx N) := by
  rw [uniformGrid2D]

theorem uniformGrid2D_nonempty {room : CuboidRoom} (tx : TransmitRectangle room) (N : ℕ) :
    (uniformGrid2D tx N).Nonempty := by
  classical
  rw [uniformGrid2D_def]
  exact ⟨uniformGrid2DPoint tx N (0, 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem card_uniformGrid2D {room : CuboidRoom} (tx : TransmitRectangle room) (N : ℕ) :
    (uniformGrid2D tx N).card = (N + 1) ^ 2 := by
  classical
  rw [uniformGrid2D_def, Finset.card_image_of_injective _ (uniformGrid2DPoint_injective tx N),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

theorem card_uniformGrid2D_le {room : CuboidRoom} (tx : TransmitRectangle room) (N : ℕ) :
    (uniformGrid2D tx N).card ≤ (N + 1) ^ 2 :=
  (card_uniformGrid2D tx N).le

private noncomputable def pushSimplex {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι]
    (μ : ProbabilityMeasure α) (π : α → ι) (hπ : Measurable π) :
    Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦ (μ : Measure α).real (π ⁻¹' {k})
  nonneg k := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have hwt : ∀ k : ι,
        (Finsupp.equivFunOnFinite.symm fun k ↦ (μ : Measure α).real (π ⁻¹' {k})) k =
          (μ : Measure α).real (π ⁻¹' {k}) := fun _ ↦ rfl
    simp_rw [hwt]
    have hdisj : Set.Pairwise (Finset.univ : Finset ι)
        (fun k₁ k₂ ↦ Disjoint (π ⁻¹' {k₁}) (π ⁻¹' {k₂})) := by
      intro k₁ _ k₂ _ hne
      rw [Set.disjoint_iff]
      intro a ⟨h1, h2⟩
      exact hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
    have hmeas : ∀ k ∈ (Finset.univ : Finset ι), MeasurableSet (π ⁻¹' ({k} : Set ι)) :=
      fun k _ ↦ hπ (MeasurableSet.singleton k)
    have hunion : (⋃ k ∈ (Finset.univ : Finset ι), π ⁻¹' {k}) = Set.univ := by
      ext a
      simp
    rw [← measureReal_biUnion_finset hdisj hmeas, hunion]
    simp

private lemma pushSimplex_weights_apply {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι]
    (μ : ProbabilityMeasure α) (π : α → ι) (hπ : Measurable π) (k : ι) :
    (pushSimplex μ π hπ).weights k = (μ : Measure α).real (π ⁻¹' {k}) := rfl

private lemma integral_comp_pushSimplex {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι]
    (μ : ProbabilityMeasure α) (π : α → ι) (hπ : Measurable π) (g : ι → ℝ) :
    ∑ k : ι, (pushSimplex μ π hπ).weights k * g k = ∫ a, g (π a) ∂(μ : Measure α) := by
  have hfun : (fun a ↦ g (π a)) =
      fun a ↦ ∑ k : ι, (π ⁻¹' {k}).indicator (fun _ ↦ g k) a := by
    ext a
    symm
    rw [Finset.sum_eq_single_of_mem (π a) (Finset.mem_univ _)]
    · simp
    · intro k _ hne
      rw [Set.indicator_of_notMem]
      simp [hne.symm]
  rw [hfun, integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const (g k) (hπ (MeasurableSet.singleton k)), smul_eq_mul,
      pushSimplex_weights_apply]
  · intro k _
    exact (integrable_const (g k)).indicator (hπ (MeasurableSet.singleton k))

private lemma rxPower_discreteDist_map {room : CuboidRoom} {tx : TransmitRectangle room}
    {ι : Type*} [Fintype ι] (grid : Finset tx.carrier) (u : Convexity.StdSimplex ℝ ι)
    (pt : ι → tx.carrier) (hpt : ∀ k : ι, pt k ∈ grid) (r : ℝ × ℝ) :
    rxPower (discreteDist grid (u.map fun k ↦ ⟨pt k, hpt k⟩)) (floorKernelC tx r) =
      ∑ k : ι, u.weights k * floorKernel room r (pt k).1 := by
  rw [rxPower_discreteDist]
  let q : ι → ↥grid := fun k ↦ ⟨pt k, hpt k⟩
  have h1 : ∑ i : ↥grid, (u.map q).weights i * floorKernel room r i.1.1 =
      (u.map q).weights.sum fun i c ↦ c * floorKernel room r i.1.1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  have h2 : ∑ k : ι, u.weights k * floorKernel room r (pt k).1 =
      u.weights.sum fun k c ↦ c * floorKernel room r (q k).1.1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  rw [h1, h2, Convexity.StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]

private lemma exists_uniform_delta_rxGrid {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ rxGrid, ∀ a b : tx.carrier, dist a b < δ →
      |floorKernel room r a.1 - floorKernel room r b.1| < ε := by
  have huc : ∀ r : ↥rxGrid, ∃ δ > 0, ∀ a b : tx.carrier, dist a b < δ →
      |floorKernel room r.1 a.1 - floorKernel room r.1 b.1| < ε := fun r ↦ by
    have hunif : UniformContinuous (floorKernelC tx r.1) :=
      CompactSpace.uniformContinuous_of_continuous (floorKernelC tx r.1).continuous
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
    refine ⟨δ, hδ, fun a b hab ↦ ?_⟩
    simpa [Real.dist_eq, floorKernelC_apply] using hdist hab
  choose δ_r hδ_r_pos hδ_r using huc
  have hne : (Finset.univ : Finset ↥rxGrid).Nonempty := by
    have : Nonempty ↥rxGrid := hrx.to_subtype
    exact Finset.univ_nonempty
  refine ⟨Finset.univ.inf' hne δ_r, (Finset.lt_inf'_iff hne).mpr fun r _ ↦ hδ_r_pos r,
    fun r hr a b hab ↦ ?_⟩
  exact hδ_r ⟨r, hr⟩ a b (lt_of_lt_of_le hab (Finset.inf'_le δ_r (Finset.mem_univ _)))

theorem tendsto_discreteOptimalValue {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    Tendsto (fun N : ℕ ↦
      discreteOptimalValue tx rxGrid hrx (uniformGrid2D tx N) (uniformGrid2D_nonempty tx N))
      atTop (𝓝 (optimalPowerValue tx rxGrid hrx)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Pstar, -, hPstar_eq⟩ := exists_optimal_power_dist tx rxGrid hrx
  obtain ⟨δ, hδ, huc⟩ := exists_uniform_delta_rxGrid tx rxGrid hrx (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max tx.Lax tx.Laz / δ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN_gt : max tx.Lax tx.Laz / δ < (N : ℝ) + 1 := by
    have hN₀N : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hstep_lt : max tx.Lax tx.Laz / ((N : ℝ) + 1) < δ := by
    rwa [div_lt_iff₀ hN_pos, ← div_lt_iff₀' hδ]
  let π : tx.carrier → Fin (N + 1) × Fin (N + 1) := fun a ↦
    (cellIdx1D (-tx.Lax / 2) (tx.Lax / 2) N a.1.1,
     cellIdx1D (-tx.Laz / 2) (tx.Laz / 2) N a.1.2)
  have hπ : Measurable π :=
    (measurable_cellIdx1D (-tx.Lax / 2) (tx.Lax / 2) N).comp (continuous_fst.comp
      continuous_subtype_val).measurable |>.prodMk
      ((measurable_cellIdx1D (-tx.Laz / 2) (tx.Laz / 2) N).comp (continuous_snd.comp
        continuous_subtype_val).measurable)
  have hmem_grid : ∀ k : Fin (N + 1) × Fin (N + 1),
      uniformGrid2DPoint tx N k ∈ uniformGrid2D tx N := fun k ↦ by
    classical
    rw [uniformGrid2D_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  let w : Convexity.StdSimplex ℝ ↥(uniformGrid2D tx N) :=
    (pushSimplex Pstar π hπ).map fun k ↦ ⟨uniformGrid2DPoint tx N k, hmem_grid k⟩
  have hclose : ∀ a : tx.carrier, dist a (uniformGrid2DPoint tx N (π a)) < δ := fun a ↦ by
    have ha := (TransmitRectangle.mem_carrier tx a.1).mp a.2
    have hx : |a.1.1 - (uniformGrid2DPoint tx N (π a)).1.1| ≤ tx.Lax / ((N : ℝ) + 1) := by
      rw [uniformGrid2DPoint_val]
      have hsub := abs_sub_gridCoord1D_cellIdx1D_le (by linarith [tx.hLax_pos]) N ha.1
      rwa [show tx.Lax / 2 - -tx.Lax / 2 = tx.Lax by ring] at hsub
    have hz : |a.1.2 - (uniformGrid2DPoint tx N (π a)).1.2| ≤ tx.Laz / ((N : ℝ) + 1) := by
      rw [uniformGrid2DPoint_val]
      have hsub := abs_sub_gridCoord1D_cellIdx1D_le (by linarith [tx.hLaz_pos]) N ha.2
      rwa [show tx.Laz / 2 - -tx.Laz / 2 = tx.Laz by ring] at hsub
    have hmax_x : tx.Lax / ((N : ℝ) + 1) ≤ max tx.Lax tx.Laz / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hN_pos.le
    have hmax_z : tx.Laz / ((N : ℝ) + 1) ≤ max tx.Lax tx.Laz / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_right (le_max_right _ _) hN_pos.le
    rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le (hx.trans hmax_x) (hz.trans hmax_z)).trans_lt hstep_lt
  have hrx_ge : ∀ r ∈ rxGrid, optimalPowerValue tx rxGrid hrx - ε / 2 ≤
      rxPower (discreteDist (uniformGrid2D tx N) w) (floorKernelC tx r) := fun r hr ↦ by
    have hPstar_r : optimalPowerValue tx rxGrid hrx ≤ rxPower Pstar (floorKernelC tx r) := by
      rw [← hPstar_eq]; exact worstFloorPower_le tx rxGrid hrx Pstar hr
    have hr_disc : rxPower (discreteDist (uniformGrid2D tx N) w) (floorKernelC tx r) =
        ∫ a : tx.carrier, floorKernel room r (uniformGrid2DPoint tx N (π a)).1
          ∂(Pstar : Measure tx.carrier) := by
      rw [rxPower_discreteDist_map _ _ _ hmem_grid]
      exact integral_comp_pushSimplex Pstar π hπ
        (fun k ↦ floorKernel room r (uniformGrid2DPoint tx N k).1)
    have hpt : ∀ a : tx.carrier, floorKernel room r a.1 - ε / 2 ≤
        floorKernel room r (uniformGrid2DPoint tx N (π a)).1 := fun a ↦ by
      have hlt := huc r hr a (uniformGrid2DPoint tx N (π a)) (hclose a)
      linarith [(abs_lt.mp hlt).2]
    have hf_int : Integrable (fun a : tx.carrier ↦ floorKernel room r a.1)
        (Pstar : Measure tx.carrier) :=
      ((floorKernelC tx r).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).congr
        (Filter.Eventually.of_forall fun a ↦ floorKernelC_apply tx r a)
    have hg_int : Integrable
        (fun a : tx.carrier ↦ floorKernel room r (uniformGrid2DPoint tx N (π a)).1)
        (Pstar : Measure tx.carrier) := by
      have hmeas : Measurable
          (fun a : tx.carrier ↦ floorKernel room r (uniformGrid2DPoint tx N (π a)).1) :=
        (measurable_of_countable (fun k : Fin (N + 1) × Fin (N + 1) ↦
          floorKernel room r (uniformGrid2DPoint tx N k).1)).comp hπ
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((room.Ly ^ 2)⁻¹) ?_
      exact Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (floorKernel_pos room r _)]
        exact floorKernel_le_inv_sq room r _
    have hint_le : rxPower Pstar (floorKernelC tx r) - ε / 2 ≤
        rxPower (discreteDist (uniformGrid2D tx N) w) (floorKernelC tx r) := by
      rw [hr_disc, rxPower_def]
      have hcongr : ∫ a : tx.carrier, floorKernelC tx r a ∂(Pstar : Measure tx.carrier) =
          ∫ a : tx.carrier, floorKernel room r a.1 ∂(Pstar : Measure tx.carrier) :=
        integral_congr_ae (Filter.Eventually.of_forall fun a ↦ floorKernelC_apply tx r a)
      have hconst : ∫ _ : tx.carrier, (ε / 2) ∂(Pstar : Measure tx.carrier) = ε / 2 := by simp
      rw [hcongr, ← hconst, ← integral_sub hf_int (integrable_const (ε / 2))]
      exact integral_mono (hf_int.sub (integrable_const (ε / 2))) hg_int hpt
    linarith
  have hw_ge : optimalPowerValue tx rxGrid hrx - ε / 2 ≤
      worstFloorPower tx rxGrid hrx (discreteDist (uniformGrid2D tx N) w) :=
    (le_worstFloorPower_iff tx rxGrid hrx _ _).mpr hrx_ge
  have hval_ge : optimalPowerValue tx rxGrid hrx - ε / 2 ≤
      discreteOptimalValue tx rxGrid hrx (uniformGrid2D tx N) (uniformGrid2D_nonempty tx N) :=
    hw_ge.trans (worstFloorPower_discreteDist_le_discreteOptimalValue
      tx rxGrid hrx (uniformGrid2D tx N) (uniformGrid2D_nonempty tx N) w)
  have hval_le :
      discreteOptimalValue tx rxGrid hrx (uniformGrid2D tx N) (uniformGrid2D_nonempty tx N) ≤
        optimalPowerValue tx rxGrid hrx :=
    discreteOptimalValue_le_optimalPowerValue tx rxGrid hrx _ _
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-! ### Uniform 1D Midpoint Sampling Grids and Convergence -/

/-- Grid point at index `k` in the uniform `(N + 1)`-point midpoint sampling of `seg`. -/
noncomputable def uniformGrid1DPoint {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (N : ℕ) (k : Fin (N + 1)) : tx.carrier :=
  seg.toCarrier ⟨gridCoord1D seg.a seg.b N k, gridCoord1D_mem_Icc seg.hab N k⟩

@[simp]
theorem uniformGrid1DPoint_val {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (N : ℕ) (k : Fin (N + 1)) :
    (uniformGrid1DPoint seg N k).1 = seg.point (gridCoord1D seg.a seg.b N k) := by
  rw [uniformGrid1DPoint, seg.toCarrier_val]

theorem uniformGrid1DPoint_injective {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (N : ℕ) :
    Function.Injective (uniformGrid1DPoint seg N) := by
  intro k₁ k₂ h
  have hval := congrArg Subtype.val h
  rw [uniformGrid1DPoint_val, uniformGrid1DPoint_val] at hval
  exact (gridCoord1D_strictMono seg.hab N).injective (seg.injective_point hval)

/-- Uniform `(N + 1)`-element midpoint grid along the 1D continuous transmit segment `seg`. -/
noncomputable def uniformGrid1DPoints {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (N : ℕ) : Finset tx.carrier := by
  classical exact Finset.univ.image (uniformGrid1DPoint seg N)

theorem uniformGrid1DPoints_def {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (N : ℕ) :
    uniformGrid1DPoints seg N =
      by classical exact Finset.univ.image (uniformGrid1DPoint seg N) := by
  rw [uniformGrid1DPoints]

theorem uniformGrid1DPoints_nonempty {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (N : ℕ) :
    (uniformGrid1DPoints seg N).Nonempty := by
  classical
  rw [uniformGrid1DPoints_def]
  exact ⟨uniformGrid1DPoint seg N 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem card_uniformGrid1DPoints {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (N : ℕ) :
    (uniformGrid1DPoints seg N).card = N + 1 := by
  classical
  rw [uniformGrid1DPoints_def, Finset.card_image_of_injective _
    (uniformGrid1DPoint_injective seg N), Finset.card_univ, Fintype.card_fin]

private lemma discreteDist_uniformGrid1D_eq_map {room : CuboidRoom} {tx : TransmitRectangle room}
    (seg : LineSegmentAperture tx) (N : ℕ)
    (w : Convexity.StdSimplex ℝ ↥(uniformGrid1DPoints seg N)) :
    ∃ Ptilde : PowerDist (Icc seg.a seg.b),
      Ptilde.map seg.toCarrier = discreteDist (uniformGrid1DPoints seg N) w := by
  have hk : ∀ i : ↥(uniformGrid1DPoints seg N),
      ∃ k : Fin (N + 1), uniformGrid1DPoint seg N k = i.1 := fun i ↦ by
    classical
    simpa [uniformGrid1DPoints_def] using i.2
  choose k_of hk_of using hk
  let t_of : ↥(uniformGrid1DPoints seg N) → Icc seg.a seg.b := fun i ↦
    ⟨gridCoord1D seg.a seg.b N (k_of i), gridCoord1D_mem_Icc seg.hab N (k_of i)⟩
  let Ptilde : PowerDist (Icc seg.a seg.b) :=
    ⟨∑ i : ↥(uniformGrid1DPoints seg N),
      ENNReal.ofReal (w.weights i) • Measure.dirac (t_of i), by
      refine ⟨?_⟩
      let μ : ↥(uniformGrid1DPoints seg N) → Measure (Icc seg.a seg.b) := fun i ↦
        ENNReal.ofReal (w.weights i) • Measure.dirac (t_of i)
      change (∑ i, μ i) univ = 1
      rw [← Measure.sum_fintype μ, Measure.sum_apply_of_countable, tsum_fintype]
      have hterm : ∀ i, μ i univ = ENNReal.ofReal (w.weights i) := fun i ↦ by
        dsimp only [μ]
        simp [measure_univ]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ w.weights_nonneg i), w.total_of_fintype,
        ENNReal.ofReal_one]⟩
  refine ⟨Ptilde, ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun s hs ↦ ?_⟩
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply seg.continuous_toCarrier.measurable hs, toMeasure_discreteDist]
  let μ₁ : ↥(uniformGrid1DPoints seg N) → Measure (Icc seg.a seg.b) := fun i ↦
    ENNReal.ofReal (w.weights i) • Measure.dirac (t_of i)
  let μ₂ : ↥(uniformGrid1DPoints seg N) → Measure tx.carrier := fun i ↦
    ENNReal.ofReal (w.weights i) • Measure.dirac i.1
  change (∑ i, μ₁ i) (seg.toCarrier ⁻¹' s) = (∑ i, μ₂ i) s
  rw [← Measure.sum_fintype μ₁, ← Measure.sum_fintype μ₂,
    Measure.sum_apply_of_countable, Measure.sum_apply_of_countable,
    tsum_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [μ₁, μ₂]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ (hs.preimage seg.continuous_toCarrier.measurable),
    Measure.dirac_apply' _ hs]
  have hseg : seg.toCarrier (t_of i) = i.1 := hk_of i
  rw [← hseg]
  by_cases h : seg.toCarrier (t_of i) ∈ s <;> simp [h]

theorem discreteOptimalValue_uniformGrid1D_le_pushforward {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (seg : LineSegmentAperture tx) (N : ℕ) :
    discreteOptimalValue tx rxGrid hrx (uniformGrid1DPoints seg N)
        (uniformGrid1DPoints_nonempty seg N) ≤
      sSup (Set.range fun Ptilde : PowerDist (Icc seg.a seg.b) ↦
        worstFloorPower tx rxGrid hrx (Ptilde.map seg.toCarrier)) := by
  obtain ⟨wstar, -, heq⟩ := exists_discrete_optimal tx rxGrid hrx (uniformGrid1DPoints seg N)
    (uniformGrid1DPoints_nonempty seg N)
  obtain ⟨Ptilde, hmap⟩ := discreteDist_uniformGrid1D_eq_map seg N wstar
  rw [← heq, ← hmap]
  have hbdd : BddAbove (Set.range fun Ptilde : PowerDist (Icc seg.a seg.b) ↦
      worstFloorPower tx rxGrid hrx (Ptilde.map seg.toCarrier)) :=
    ⟨optimalPowerValue tx rxGrid hrx, by
      rintro _ ⟨P, rfl⟩
      exact worstFloorPower_le_optimalPowerValue tx rxGrid hrx (P.map seg.toCarrier)⟩
  exact le_csSup hbdd ⟨Ptilde, rfl⟩

theorem tendsto_discreteOptimalValue_uniformGrid1D {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (seg : LineSegmentAperture tx) :
    Tendsto (fun N : ℕ ↦
      discreteOptimalValue tx rxGrid hrx (uniformGrid1DPoints seg N)
        (uniformGrid1DPoints_nonempty seg N))
      atTop (𝓝 (sSup (Set.range fun Ptilde : PowerDist (Icc seg.a seg.b) ↦
        worstFloorPower tx rxGrid hrx (Ptilde.map seg.toCarrier)))) := by
  have hcomp : CompactSpace (Icc seg.a seg.b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hne_sub : Nonempty (Icc seg.a seg.b) := ⟨⟨seg.a, left_mem_Icc.mpr seg.hab.le⟩⟩
  have hne_pow : Nonempty (PowerDist (Icc seg.a seg.b)) :=
    ⟨diracDist ⟨seg.a, left_mem_Icc.mpr seg.hab.le⟩⟩
  have hne : (Set.univ : Set (PowerDist (Icc seg.a seg.b))).Nonempty := Set.univ_nonempty
  have hcont : Continuous (fun Ptilde : PowerDist (Icc seg.a seg.b) ↦
      worstFloorPower tx rxGrid hrx (Ptilde.map seg.toCarrier)) :=
    (continuous_worstFloorPower tx rxGrid hrx).comp
      (ProbabilityMeasure.continuous_map seg.continuous_toCarrier)
  obtain ⟨Pstar, -, hmax⟩ := isCompact_univ.exists_isMaxOn hne hcont.continuousOn
  set m1D : ℝ := sSup (Set.range fun Ptilde : PowerDist (Icc seg.a seg.b) ↦
    worstFloorPower tx rxGrid hrx (Ptilde.map seg.toCarrier))
  have hm1D_eq : worstFloorPower tx rxGrid hrx (Pstar.map seg.toCarrier) = m1D := by
    refine le_antisymm (le_csSup ⟨worstFloorPower tx rxGrid hrx (Pstar.map seg.toCarrier), by
      rintro _ ⟨P, rfl⟩; exact hmax (mem_univ P)⟩ ⟨Pstar, rfl⟩) ?_
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨P, rfl⟩; exact hmax (mem_univ P))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := exists_uniform_delta_rxGrid tx rxGrid hrx (half_pos hε)
  set D : ℝ := (seg.b - seg.a) * max |seg.dir.1| |seg.dir.2|
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (D / δ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN_gt : D / δ < (N : ℝ) + 1 := by
    have hN₀N : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hstep_lt : D / ((N : ℝ) + 1) < δ := by
    rwa [div_lt_iff₀ hN_pos, ← div_lt_iff₀' hδ]
  let π : Icc seg.a seg.b → Fin (N + 1) := fun t ↦ cellIdx1D seg.a seg.b N t.1
  have hπ : Measurable π :=
    (measurable_cellIdx1D seg.a seg.b N).comp continuous_subtype_val.measurable
  have hmem_grid : ∀ k : Fin (N + 1),
      uniformGrid1DPoint seg N k ∈ uniformGrid1DPoints seg N := fun k ↦ by
    classical
    rw [uniformGrid1DPoints_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  let w : Convexity.StdSimplex ℝ ↥(uniformGrid1DPoints seg N) :=
    (pushSimplex Pstar π hπ).map fun k ↦ ⟨uniformGrid1DPoint seg N k, hmem_grid k⟩
  have hba : 0 ≤ seg.b - seg.a := (sub_pos.mpr seg.hab).le
  have hclose : ∀ t : Icc seg.a seg.b,
      dist (seg.toCarrier t) (uniformGrid1DPoint seg N (π t)) < δ := fun t ↦ by
    have hsub := abs_sub_gridCoord1D_cellIdx1D_le seg.hab N t.2
    have hdiv_nonneg : 0 ≤ (seg.b - seg.a) / ((N : ℝ) + 1) := div_nonneg hba hN_pos.le
    have hx : |(seg.toCarrier t).1.1 - (uniformGrid1DPoint seg N (π t)).1.1| ≤
        D / ((N : ℝ) + 1) := by
      rw [seg.toCarrier_val, uniformGrid1DPoint_val, LineSegmentAperture.point_apply,
        LineSegmentAperture.point_apply]
      have heq : (seg.base.1 + t.1 * seg.dir.1) -
          (seg.base.1 + gridCoord1D seg.a seg.b N (π t) * seg.dir.1) =
          (t.1 - gridCoord1D seg.a seg.b N (π t)) * seg.dir.1 := by ring
      rw [heq, abs_mul]
      calc
        |t.1 - gridCoord1D seg.a seg.b N (π t)| * |seg.dir.1|
            ≤ ((seg.b - seg.a) / ((N : ℝ) + 1)) * max |seg.dir.1| |seg.dir.2| :=
          mul_le_mul hsub (le_max_left _ _) (abs_nonneg _) hdiv_nonneg
        _ = D / ((N : ℝ) + 1) := by dsimp only [D]; ring
    have hz : |(seg.toCarrier t).1.2 - (uniformGrid1DPoint seg N (π t)).1.2| ≤
        D / ((N : ℝ) + 1) := by
      rw [seg.toCarrier_val, uniformGrid1DPoint_val, LineSegmentAperture.point_apply,
        LineSegmentAperture.point_apply]
      have heq : (seg.base.2 + t.1 * seg.dir.2) -
          (seg.base.2 + gridCoord1D seg.a seg.b N (π t) * seg.dir.2) =
          (t.1 - gridCoord1D seg.a seg.b N (π t)) * seg.dir.2 := by ring
      rw [heq, abs_mul]
      calc
        |t.1 - gridCoord1D seg.a seg.b N (π t)| * |seg.dir.2|
            ≤ ((seg.b - seg.a) / ((N : ℝ) + 1)) * max |seg.dir.1| |seg.dir.2| :=
          mul_le_mul hsub (le_max_right _ _) (abs_nonneg _) hdiv_nonneg
        _ = D / ((N : ℝ) + 1) := by dsimp only [D]; ring
    rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le hx hz).trans_lt hstep_lt
  have hrx_ge : ∀ r ∈ rxGrid, m1D - ε / 2 ≤
      rxPower (discreteDist (uniformGrid1DPoints seg N) w) (floorKernelC tx r) := fun r hr ↦ by
    have hPstar_r : m1D ≤ rxPower (Pstar.map seg.toCarrier) (floorKernelC tx r) := by
      rw [← hm1D_eq]; exact worstFloorPower_le tx rxGrid hrx (Pstar.map seg.toCarrier) hr
    have hr_disc : rxPower (discreteDist (uniformGrid1DPoints seg N) w) (floorKernelC tx r) =
        ∫ t : Icc seg.a seg.b, floorKernel room r (uniformGrid1DPoint seg N (π t)).1
          ∂(Pstar : Measure (Icc seg.a seg.b)) := by
      rw [rxPower_discreteDist_map _ _ _ hmem_grid]
      exact integral_comp_pushSimplex Pstar π hπ
        (fun k ↦ floorKernel room r (uniformGrid1DPoint seg N k).1)
    have hr_map : rxPower (Pstar.map seg.toCarrier) (floorKernelC tx r) =
        ∫ t : Icc seg.a seg.b, floorKernel room r (seg.toCarrier t).1
          ∂(Pstar : Measure (Icc seg.a seg.b)) := by
      rw [rxPower_def, ProbabilityMeasure.toMeasure_map,
        integral_map seg.continuous_toCarrier.measurable.aemeasurable
          (floorKernelC tx r).continuous.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      exact floorKernelC_apply tx r (seg.toCarrier t)
    have hpt : ∀ t : Icc seg.a seg.b, floorKernel room r (seg.toCarrier t).1 - ε / 2 ≤
        floorKernel room r (uniformGrid1DPoint seg N (π t)).1 := fun t ↦ by
      have hlt := huc r hr (seg.toCarrier t) (uniformGrid1DPoint seg N (π t)) (hclose t)
      linarith [(abs_lt.mp hlt).2]
    have hf_int : Integrable (fun t : Icc seg.a seg.b ↦ floorKernel room r (seg.toCarrier t).1)
        (Pstar : Measure (Icc seg.a seg.b)) := by
      have hcont_f : Continuous
          (fun t : Icc seg.a seg.b ↦ floorKernel room r (seg.toCarrier t).1) :=
        (continuous_floorKernel room r).comp
          (continuous_subtype_val.comp seg.continuous_toCarrier)
      exact hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable
        (fun t : Icc seg.a seg.b ↦ floorKernel room r (uniformGrid1DPoint seg N (π t)).1)
        (Pstar : Measure (Icc seg.a seg.b)) := by
      have hmeas : Measurable
          (fun t : Icc seg.a seg.b ↦ floorKernel room r (uniformGrid1DPoint seg N (π t)).1) :=
        (measurable_from_top (f := fun k : Fin (N + 1) ↦
          floorKernel room r (uniformGrid1DPoint seg N k).1)).comp hπ
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((room.Ly ^ 2)⁻¹) ?_
      exact Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (floorKernel_pos room r _)]
        exact floorKernel_le_inv_sq room r _
    have hint_le : rxPower (Pstar.map seg.toCarrier) (floorKernelC tx r) - ε / 2 ≤
        rxPower (discreteDist (uniformGrid1DPoints seg N) w) (floorKernelC tx r) := by
      rw [hr_disc, hr_map]
      have hconst : ∫ _ : Icc seg.a seg.b, (ε / 2) ∂(Pstar : Measure (Icc seg.a seg.b)) =
          ε / 2 := by simp
      rw [← hconst, ← integral_sub hf_int (integrable_const (ε / 2))]
      exact integral_mono (hf_int.sub (integrable_const (ε / 2))) hg_int hpt
    linarith
  have hw_ge : m1D - ε / 2 ≤
      worstFloorPower tx rxGrid hrx (discreteDist (uniformGrid1DPoints seg N) w) :=
    (le_worstFloorPower_iff tx rxGrid hrx _ _).mpr hrx_ge
  have hval_ge : m1D - ε / 2 ≤
      discreteOptimalValue tx rxGrid hrx (uniformGrid1DPoints seg N)
        (uniformGrid1DPoints_nonempty seg N) :=
    hw_ge.trans (worstFloorPower_discreteDist_le_discreteOptimalValue
      tx rxGrid hrx (uniformGrid1DPoints seg N) (uniformGrid1DPoints_nonempty seg N) w)
  have hval_le :
      discreteOptimalValue tx rxGrid hrx (uniformGrid1DPoints seg N)
        (uniformGrid1DPoints_nonempty seg N) ≤ m1D :=
    discreteOptimalValue_uniformGrid1D_le_pushforward tx rxGrid hrx seg N
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Relative objective difference `|v_curr - v_prev| / |v_curr|` between consecutive
discretisation levels (Section IV-B). -/
noncomputable def discreteRelativeDiff (vPrev vCurr : ℝ) : ℝ :=
  |vCurr - vPrev| / |vCurr|

theorem discreteRelativeDiff_def (vPrev vCurr : ℝ) :
    discreteRelativeDiff vPrev vCurr = |vCurr - vPrev| / |vCurr| := by
  rw [discreteRelativeDiff]

private lemma tendsto_relativeDiff_of_tendsto {v : ℕ → ℝ} {m : ℝ} (hm : m ≠ 0)
    (hv : Tendsto v atTop (𝓝 m)) :
    Tendsto (fun N : ℕ ↦ discreteRelativeDiff (v N) (v (N + 1))) atTop (𝓝 0) := by
  have hv1 : Tendsto (fun N : ℕ ↦ v (N + 1)) atTop (𝓝 m) :=
    (tendsto_add_atTop_iff_nat 1).mpr hv
  have hnum : Tendsto (fun N : ℕ ↦ |v (N + 1) - v N|) atTop (𝓝 0) := by
    simpa [sub_self, abs_zero] using (hv1.sub hv).abs
  have hden : Tendsto (fun N : ℕ ↦ |v (N + 1)|) atTop (𝓝 |m|) := hv1.abs
  have hdiv : Tendsto (fun N : ℕ ↦ |v (N + 1) - v N| / |v (N + 1)|) atTop (𝓝 (0 / |m|)) :=
    hnum.div hden (abs_ne_zero.mpr hm)
  simpa [discreteRelativeDiff_def, zero_div] using hdiv

/-- Consecutive relative objective differences along the 2D uniform midpoint grids vanish as
`N → ∞`. -/
theorem tendsto_discreteRelativeDiff_uniformGrid2D {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    Tendsto (fun N : ℕ ↦
      discreteRelativeDiff
        (discreteOptimalValue tx rxGrid hrx (uniformGrid2D tx N) (uniformGrid2D_nonempty tx N))
        (discreteOptimalValue tx rxGrid hrx (uniformGrid2D tx (N + 1))
          (uniformGrid2D_nonempty tx (N + 1))))
      atTop (𝓝 0) :=
  tendsto_relativeDiff_of_tendsto (optimalPowerValue_pos tx rxGrid hrx).ne'
    (tendsto_discreteOptimalValue tx rxGrid hrx)

/-- Consecutive relative objective differences along the 1D uniform midpoint grids vanish as
`N → ∞`. -/
theorem tendsto_discreteRelativeDiff_uniformGrid1D {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (seg : LineSegmentAperture tx) :
    Tendsto (fun N : ℕ ↦
      discreteRelativeDiff
        (discreteOptimalValue tx rxGrid hrx (uniformGrid1DPoints seg N)
          (uniformGrid1DPoints_nonempty seg N))
        (discreteOptimalValue tx rxGrid hrx (uniformGrid1DPoints seg (N + 1))
          (uniformGrid1DPoints_nonempty seg (N + 1))))
      atTop (𝓝 0) := by
  refine tendsto_relativeDiff_of_tendsto (ne_of_gt ?_)
    (tendsto_discreteOptimalValue_uniformGrid1D tx rxGrid hrx seg)
  let P₀ : PowerDist (Icc seg.a seg.b) := diracDist ⟨seg.a, left_mem_Icc.mpr seg.hab.le⟩
  exact (worstFloorPower_pos tx rxGrid hrx (P₀.map seg.toCarrier)).trans_le
    (le_csSup ⟨optimalPowerValue tx rxGrid hrx, fun _ ⟨P, hP⟩ ↦
      hP ▸ worstFloorPower_le_optimalPowerValue tx rxGrid hrx _⟩ ⟨P₀, rfl⟩)

/-! ### Benchmark Schemes, Pruning (`M-S75`), and Exact 1/1 Room Optimality -/

/-- Far-field benchmark power distribution (`M-FF`) placing all transmit power at the ceiling
center `(0, 0)`. -/
noncomputable def mFFDist {room : CuboidRoom} (tx : TransmitRectangle room) :
    PowerDist tx.carrier :=
  diracDist ⟨(0, 0), tx.zero_mem_carrier⟩

theorem mFFDist_def {room : CuboidRoom} (tx : TransmitRectangle room) :
    mFFDist tx = diracDist ⟨(0, 0), tx.zero_mem_carrier⟩ := by
  rw [mFFDist]

@[simp]
theorem rxPower_mFFDist {room : CuboidRoom} (tx : TransmitRectangle room) (r : ℝ × ℝ) :
    rxPower (mFFDist tx) (floorKernelC tx r) = floorKernel room r (0, 0) := by
  rw [mFFDist_def, rxPower_diracDist, floorKernelC_apply]

/-- Uniform benchmark weights (`M-UNI`) splitting total power equally across a nonempty finite
antenna grid `txGrid`. -/
noncomputable def mUniWeights {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty) :
    Convexity.StdSimplex ℝ txGrid :=
  have : Nonempty ↥txGrid := htx.to_subtype
  Convexity.StdSimplex.barycenter

/-- Uniform benchmark power distribution (`M-UNI`) splitting total power equally across `txGrid`. -/
noncomputable def mUniDist {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty) : PowerDist tx.carrier :=
  discreteDist txGrid (mUniWeights txGrid htx)

theorem mUniDist_def {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty) :
    mUniDist txGrid htx = discreteDist txGrid (mUniWeights txGrid htx) := by
  rw [mUniDist]

theorem rxPower_mUniDist {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty) (r : ℝ × ℝ) :
    rxPower (mUniDist txGrid htx) (floorKernelC tx r) =
      (∑ a ∈ txGrid, floorKernel room r a.1) / (txGrid.card : ℝ) := by
  rw [mUniDist_def, rxPower_discreteDist]
  have hne : Nonempty ↥txGrid := htx.to_subtype
  have hwt : ∀ i : ↥txGrid, (mUniWeights txGrid htx).weights i = (txGrid.card : ℝ)⁻¹ := fun i ↦ by
    rw [mUniWeights, Convexity.StdSimplex.weights_barycenter_apply, Fintype.card_coe]
  simp_rw [hwt, ← Finset.mul_sum, Finset.sum_coe_sort txGrid (fun a : tx.carrier ↦
    floorKernel room r a.1), inv_mul_eq_div]

theorem worstFloorPower_mFF_le_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    worstFloorPower tx rxGrid hrx (mFFDist tx) ≤ optimalPowerValue tx rxGrid hrx :=
  worstFloorPower_le_optimalPowerValue tx rxGrid hrx (mFFDist tx)

theorem worstFloorPower_mUni_le_discreteOptimal {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty) :
    worstFloorPower tx rxGrid hrx (mUniDist txGrid htx) ≤
      discreteOptimalValue tx rxGrid hrx txGrid htx := by
  rw [mUniDist_def]
  exact worstFloorPower_discreteDist_le_discreteOptimalValue
    tx rxGrid hrx txGrid htx (mUniWeights txGrid htx)

/-- Total weight retained after removing antenna weights strictly below `τ`. -/
noncomputable def keptWeightSum {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) (τ : ℝ) : ℝ :=
  ∑ i : ↥txGrid, if τ ≤ w.weights i then w.weights i else 0

theorem keptWeightSum_def {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) (τ : ℝ) :
    keptWeightSum w τ = ∑ i : ↥txGrid, if τ ≤ w.weights i then w.weights i else 0 := by
  rw [keptWeightSum]

theorem keptWeightSum_le_one {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) (τ : ℝ) :
    keptWeightSum w τ ≤ 1 := by
  rw [keptWeightSum_def, ← w.total_of_fintype]
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact w.weights_nonneg i]

theorem keptWeightSum_pos_of_exists {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) {τ : ℝ}
    (hex : ∃ i : ↥txGrid, τ ≤ w.weights i ∧ 0 < w.weights i) :
    0 < keptWeightSum w τ := by
  obtain ⟨i₀, hτ, hpos⟩ := hex
  rw [keptWeightSum_def]
  have hterm : 0 < if τ ≤ w.weights i₀ then w.weights i₀ else 0 := by
    by_cases h : τ ≤ w.weights i₀
    · simp [h, hpos]
    · exact absurd hτ h
  refine lt_of_lt_of_le hterm ?_
  exact Finset.single_le_sum (f := fun i : ↥txGrid ↦ if τ ≤ w.weights i then w.weights i else 0)
    (fun i _ ↦ by split_ifs <;> [exact w.weights_nonneg i; exact le_rfl]) (Finset.mem_univ i₀)

/-- Thresholded and renormalized simplex weights setting weights strictly below `τ` to zero. -/
noncomputable def pruneWeights {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) (τ : ℝ)
    (hkeep : 0 < keptWeightSum w τ) : Convexity.StdSimplex ℝ txGrid where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    (if τ ≤ w.weights i then w.weights i else 0) / keptWeightSum w τ
  nonneg i := div_nonneg (by split_ifs <;> [exact w.weights_nonneg i; exact le_rfl]) hkeep.le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have hwt : ∀ i : ↥txGrid, (Finsupp.equivFunOnFinite.symm fun i ↦
        (if τ ≤ w.weights i then w.weights i else 0) / keptWeightSum w τ) i =
        (if τ ≤ w.weights i then w.weights i else 0) / keptWeightSum w τ := fun _ ↦ rfl
    simp_rw [hwt, ← Finset.sum_div, ← keptWeightSum_def]
    exact div_self hkeep.ne'

theorem pruneWeights_apply {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) (τ : ℝ)
    (hkeep : 0 < keptWeightSum w τ) (i : ↥txGrid) :
    (pruneWeights w τ hkeep).weights i =
      (if τ ≤ w.weights i then w.weights i else 0) / keptWeightSum w τ := by
  rw [pruneWeights]; rfl

theorem pruneWeights_eq_zero_of_lt {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) {τ : ℝ}
    (hkeep : 0 < keptWeightSum w τ) {i : ↥txGrid} (hlt : w.weights i < τ) :
    (pruneWeights w τ hkeep).weights i = 0 := by
  rw [pruneWeights_apply]
  split_ifs with h
  · exact absurd h (not_le_of_gt hlt)
  · exact zero_div _

/-- Pruned and renormalized discrete transmit power distribution eliminating weights below `τ`. -/
noncomputable def prunedDist {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (w : Convexity.StdSimplex ℝ txGrid) (τ : ℝ)
    (hkeep : 0 < keptWeightSum w τ) : PowerDist tx.carrier :=
  discreteDist txGrid (pruneWeights w τ hkeep)

theorem worstFloorPower_prunedDist_le_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (txGrid : Finset tx.carrier)
    (htx : txGrid.Nonempty) (w : Convexity.StdSimplex ℝ txGrid) (τ : ℝ)
    (hkeep : 0 < keptWeightSum w τ) :
    worstFloorPower tx rxGrid hrx (prunedDist txGrid w τ hkeep) ≤
      discreteOptimalValue tx rxGrid hrx txGrid htx :=
  worstFloorPower_discreteDist_le_discreteOptimalValue
    tx rxGrid hrx txGrid htx (pruneWeights w τ hkeep)

/-- Pruning transmit weights below `τ` reduces `worstFloorPower` by at most the discarded weight
mass `(1 - keptWeightSum w τ)` times the peak floor gain `(room.Ly ^ 2)⁻¹`. -/
theorem worstFloorPower_prunedDist_ge {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (txGrid : Finset tx.carrier)
    (w : Convexity.StdSimplex ℝ txGrid) (τ : ℝ) (hkeep : 0 < keptWeightSum w τ) :
    worstFloorPower tx rxGrid hrx (discreteDist txGrid w) -
        (1 - keptWeightSum w τ) * (room.Ly ^ 2)⁻¹ ≤
      worstFloorPower tx rxGrid hrx (prunedDist txGrid w τ hkeep) := by
  rw [le_worstFloorPower_iff]
  intro r hr
  rw [prunedDist, rxPower_discreteDist]
  have hS_le : keptWeightSum w τ ≤ 1 := keptWeightSum_le_one w τ
  have hterm : ∀ i : ↥txGrid,
      (if τ ≤ w.weights i then w.weights i else 0) * floorKernel room r i.1.1 ≤
        (pruneWeights w τ hkeep).weights i * floorKernel room r i.1.1 := fun i ↦ by
    rw [pruneWeights_apply, div_eq_mul_inv, mul_right_comm]
    have hnn : 0 ≤ (if τ ≤ w.weights i then w.weights i else 0) * floorKernel room r i.1.1 :=
      mul_nonneg (by split_ifs <;> [exact w.weights_nonneg i; exact le_rfl])
        (floorKernel_pos room r i.1.1).le
    have hinv : 1 ≤ (keptWeightSum w τ)⁻¹ := (one_le_inv₀ hkeep).mpr hS_le
    simpa using mul_le_mul_of_nonneg_left hinv hnn
  have hkept_le : ∑ i : ↥txGrid,
      (if τ ≤ w.weights i then w.weights i else 0) * floorKernel room r i.1.1 ≤
      ∑ i : ↥txGrid, (pruneWeights w τ hkeep).weights i * floorKernel room r i.1.1 :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  have hrem_bound : ∑ i : ↥txGrid,
      (if w.weights i < τ then w.weights i else 0) * floorKernel room r i.1.1 ≤
      (1 - keptWeightSum w τ) * (room.Ly ^ 2)⁻¹ := by
    have hrem_sum : ∑ i : ↥txGrid, (if w.weights i < τ then w.weights i else 0) =
        1 - keptWeightSum w τ := by
      rw [← w.total_of_fintype, keptWeightSum_def, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : τ ≤ w.weights i
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
    rw [← hrem_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (floorKernel_le_inv_sq room r i.1.1)
        (by split_ifs <;> [exact w.weights_nonneg i; exact le_rfl])
  have hsplit : rxPower (discreteDist txGrid w) (floorKernelC tx r) =
      ∑ i : ↥txGrid, (if τ ≤ w.weights i then w.weights i else 0) * floorKernel room r i.1.1 +
      ∑ i : ↥txGrid, (if w.weights i < τ then w.weights i else 0) * floorKernel room r i.1.1 := by
    rw [rxPower_discreteDist, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : τ ≤ w.weights i
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  have hrx_le : worstFloorPower tx rxGrid hrx (discreteDist txGrid w) ≤
      rxPower (discreteDist txGrid w) (floorKernelC tx r) :=
    worstFloorPower_le tx rxGrid hrx (discreteDist txGrid w) hr
  linarith

/-- Sorted ascending list of strictly positive weights in `w : Convexity.StdSimplex ℝ txGrid`. -/
noncomputable def positiveWeightsSorted {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) : List ℝ := by
  classical
  exact ((Finset.univ : Finset ↥txGrid).val.filterMap
    fun i ↦ if 0 < w.weights i then some (w.weights i) else none).sort (· ≤ ·)

private lemma mem_positiveWeightsSorted_iff {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) (x : ℝ) :
    x ∈ positiveWeightsSorted w ↔ ∃ i : ↥txGrid, 0 < w.weights i ∧ w.weights i = x := by
  classical
  rw [positiveWeightsSorted, Multiset.mem_sort, Multiset.mem_filterMap]
  constructor
  · rintro ⟨i, _, hsome⟩
    split_ifs at hsome with hpos
    exact ⟨i, hpos, Option.some.inj hsome⟩
  · rintro ⟨i, hpos, rfl⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simp [hpos]

private lemma exists_pos_weight {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) :
    ∃ i : ↥txGrid, 0 < w.weights i := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ i : ↥txGrid, w.weights i = 0 := fun i ↦
    le_antisymm (hnone i) (w.weights_nonneg i)
  have hsum : ∑ i : ↥txGrid, w.weights i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
  have h1 := w.total_of_fintype
  rw [hsum] at h1
  exact zero_ne_one h1

private lemma positiveWeightsSorted_length_pos {room : CuboidRoom} {tx : TransmitRectangle room}
    {txGrid : Finset tx.carrier} (w : Convexity.StdSimplex ℝ txGrid) :
    0 < (positiveWeightsSorted w).length := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_weight w
  exact List.length_pos_of_mem ((mem_positiveWeightsSorted_iff w (w.weights i₀)).mpr ⟨i₀, hi₀, rfl⟩)

/-- Empirical `75`-th percentile threshold of positive transmit weights for the suboptimal pruned
scheme `M-S75` (linear interpolation on `positiveWeightsSorted w`). -/
noncomputable def mS75Threshold {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (_htx : txGrid.Nonempty)
    (w : Convexity.StdSimplex ℝ txGrid) : ℝ :=
  let L := positiveWeightsSorted w
  let hlen : 0 < L.length := positiveWeightsSorted_length_pos w
  let pos : ℝ := (3 / 4 : ℝ) * ((L.length - 1 : ℕ) : ℝ)
  let k₁ : ℕ := min (L.length - 1) (Nat.floor pos)
  let k₂ : ℕ := min (L.length - 1) (k₁ + 1)
  let α : ℝ := pos - (Nat.floor pos : ℝ)
  have hk₁ : k₁ < L.length := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hlen Nat.one_pos)
  have hk₂ : k₂ < L.length := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hlen Nat.one_pos)
  (1 - α) * L[k₁] + α * L[k₂]

theorem mS75Threshold_pos {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty)
    (w : Convexity.StdSimplex ℝ txGrid) : 0 < mS75Threshold txGrid htx w := by
  dsimp only [mS75Threshold]
  set L := positiveWeightsSorted w
  have hlen : 0 < L.length := positiveWeightsSorted_length_pos w
  set pos : ℝ := (3 / 4 : ℝ) * ((L.length - 1 : ℕ) : ℝ)
  set k₁ : ℕ := min (L.length - 1) (Nat.floor pos)
  set k₂ : ℕ := min (L.length - 1) (k₁ + 1)
  set α : ℝ := pos - (Nat.floor pos : ℝ)
  have hk₁ : k₁ < L.length := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hlen Nat.one_pos)
  have hk₂ : k₂ < L.length := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hlen Nat.one_pos)
  obtain ⟨i₁, hi₁, hL₁⟩ := (mem_positiveWeightsSorted_iff w L[k₁]).mp (List.getElem_mem hk₁)
  obtain ⟨i₂, hi₂, hL₂⟩ := (mem_positiveWeightsSorted_iff w L[k₂]).mp (List.getElem_mem hk₂)
  have hpos_nn : 0 ≤ pos := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le hpos_nn)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one pos)
  nlinarith [hL₁, hL₂]

theorem exists_ge_mS75Threshold {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty)
    (w : Convexity.StdSimplex ℝ txGrid) :
    ∃ i : ↥txGrid, mS75Threshold txGrid htx w ≤ w.weights i ∧ 0 < w.weights i := by
  have hne : (Finset.univ : Finset ↥txGrid).Nonempty := by
    have : Nonempty ↥txGrid := htx.to_subtype
    exact Finset.univ_nonempty
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' hne w.weights
  have hMax_pos : 0 < w.weights iMax := by
    obtain ⟨i₀, hi₀⟩ := exists_pos_weight w
    exact lt_of_lt_of_le hi₀ (by rw [← hiMax]; exact Finset.le_sup' w.weights (Finset.mem_univ i₀))
  refine ⟨iMax, ?_, hMax_pos⟩
  dsimp only [mS75Threshold]
  set L := positiveWeightsSorted w
  have hlen : 0 < L.length := positiveWeightsSorted_length_pos w
  set pos : ℝ := (3 / 4 : ℝ) * ((L.length - 1 : ℕ) : ℝ)
  set k₁ : ℕ := min (L.length - 1) (Nat.floor pos)
  set k₂ : ℕ := min (L.length - 1) (k₁ + 1)
  set α : ℝ := pos - (Nat.floor pos : ℝ)
  have hk₁ : k₁ < L.length := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hlen Nat.one_pos)
  have hk₂ : k₂ < L.length := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hlen Nat.one_pos)
  obtain ⟨i₁, -, hL₁⟩ := (mem_positiveWeightsSorted_iff w L[k₁]).mp (List.getElem_mem hk₁)
  obtain ⟨i₂, -, hL₂⟩ := (mem_positiveWeightsSorted_iff w L[k₂]).mp (List.getElem_mem hk₂)
  have hle₁ : L[k₁] ≤ w.weights iMax := by
    rw [← hL₁, ← hiMax]; exact Finset.le_sup' w.weights (Finset.mem_univ i₁)
  have hle₂ : L[k₂] ≤ w.weights iMax := by
    rw [← hL₂, ← hiMax]; exact Finset.le_sup' w.weights (Finset.mem_univ i₂)
  have hpos_nn : 0 ≤ pos := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le hpos_nn)
  have hα1 : α ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one pos)).le
  calc
    (1 - α) * L[k₁] + α * L[k₂]
        ≤ (1 - α) * w.weights iMax + α * w.weights iMax := by
      exact add_le_add (mul_le_mul_of_nonneg_left hle₁ (by linarith))
        (mul_le_mul_of_nonneg_left hle₂ hα0)
    _ = w.weights iMax := by ring

/-- Suboptimal `M-S75` power distribution obtained by pruning transmit antennas with power strictly
below the 75th percentile of nonzero weights and renormalizing. -/
noncomputable def mS75Dist {room : CuboidRoom} {tx : TransmitRectangle room}
    (txGrid : Finset tx.carrier) (htx : txGrid.Nonempty)
    (w : Convexity.StdSimplex ℝ txGrid) : PowerDist tx.carrier :=
  prunedDist txGrid w (mS75Threshold txGrid htx w)
    (keptWeightSum_pos_of_exists w (exists_ge_mS75Threshold txGrid htx w))

theorem worstFloorPower_mS75Dist_le_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (txGrid : Finset tx.carrier)
    (htx : txGrid.Nonempty) (w : Convexity.StdSimplex ℝ txGrid) :
    worstFloorPower tx rxGrid hrx (mS75Dist txGrid htx w) ≤
      discreteOptimalValue tx rxGrid hrx txGrid htx :=
  worstFloorPower_prunedDist_le_optimal tx rxGrid hrx txGrid htx w
    (mS75Threshold txGrid htx w)
    (keptWeightSum_pos_of_exists w (exists_ge_mS75Threshold txGrid htx w))

private lemma floorKernel_fourCorners_sum_le {room : CuboidRoom} {s : ℝ} (hs : 0 < s)
    (hLy : room.Ly = 2 * s) (a : ℝ × ℝ) :
    floorKernel room (-s, -s) a + floorKernel room (-s, s) a +
        floorKernel room (s, -s) a + floorKernel room (s, s) a ≤
      2 / (3 * s ^ 2) := by
  set d1 : ℝ := (-s - a.1) ^ 2 + (2 * s) ^ 2 + (-s - a.2) ^ 2
  set d2 : ℝ := (-s - a.1) ^ 2 + (2 * s) ^ 2 + (s - a.2) ^ 2
  set d3 : ℝ := (s - a.1) ^ 2 + (2 * s) ^ 2 + (-s - a.2) ^ 2
  set d4 : ℝ := (s - a.1) ^ 2 + (2 * s) ^ 2 + (s - a.2) ^ 2
  have hd1 : 0 < d1 := by positivity
  have hd2 : 0 < d2 := by positivity
  have hd3 : 0 < d3 := by positivity
  have hd4 : 0 < d4 := by positivity
  have hfk1 : floorKernel room (-s, -s) a = d1⁻¹ := by rw [floorKernel_def, hLy]
  have hfk2 : floorKernel room (-s, s) a = d2⁻¹ := by rw [floorKernel_def, hLy]
  have hfk3 : floorKernel room (s, -s) a = d3⁻¹ := by rw [floorKernel_def, hLy]
  have hfk4 : floorKernel room (s, s) a = d4⁻¹ := by rw [floorKernel_def, hLy]
  rw [hfk1, hfk2, hfk3, hfk4]
  set T : ℝ := a.1 ^ 2 + a.2 ^ 2
  set S2 : ℝ := s ^ 2
  have hid : 2 / (3 * s ^ 2) - (d1⁻¹ + d2⁻¹ + d3⁻¹ + d4⁻¹) =
      2 * ((6 * S2 + T) * T * (T ^ 2 + 4 * S2 * T + 12 * S2 ^ 2) +
          16 * S2 ^ 2 * (a.1 ^ 2 - a.2 ^ 2) ^ 2) /
        (3 * s ^ 2 * d1 * d2 * d3 * d4) := by
    field_simp
    dsimp only [d1, d2, d3, d4, T, S2]
    ring
  have hnonneg : 0 ≤ 2 * ((6 * S2 + T) * T * (T ^ 2 + 4 * S2 * T + 12 * S2 ^ 2) +
        16 * S2 ^ 2 * (a.1 ^ 2 - a.2 ^ 2) ^ 2) /
      (3 * s ^ 2 * d1 * d2 * d3 * d4) := by
    positivity
  linarith

/-- For any `1/1` aspect-ratio square floor lattice `rxGrid ⊆ [-s, s]²` containing the four
corners `(±s, ±s)` with room height `L_y = 2s`, the far-field center point mass `mFFDist tx`
attains the exact continuous optimal power `(6s²)⁻¹` (`M-OPT = M-FF`). -/
theorem unitAspectRatio_mFF_optimal_of_corners {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) {s : ℝ} (hs : 0 < s)
    (hLy : room.Ly = 2 * s)
    (hsub : ∀ r ∈ rxGrid, r ∈ Icc (-s) s ×ˢ Icc (-s) s)
    (hc1 : (-s, -s) ∈ rxGrid) (hc2 : (-s, s) ∈ rxGrid)
    (hc3 : (s, -s) ∈ rxGrid) (hc4 : (s, s) ∈ rxGrid) :
    optimalPowerValue tx rxGrid hrx = (6 * s ^ 2)⁻¹ ∧
      worstFloorPower tx rxGrid hrx (mFFDist tx) = (6 * s ^ 2)⁻¹ ∧
        IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ (mFFDist tx) := by
  let corners : Finset (ℝ × ℝ) := by classical exact {(-s, -s), (-s, s), (s, -s), (s, s)}
  have hcorners_sub : corners ⊆ rxGrid := fun r hr ↦ by
    classical
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hfeas : IsEpigraphFeasible tx rxGrid ((6 * s ^ 2)⁻¹) (mFFDist tx) := by
    rw [isEpigraphFeasible_iff]
    intro r hr
    rw [rxPower_mFFDist, floorKernel_def, hLy]
    have hbox := hsub r hr
    rw [mem_prod, mem_Icc, mem_Icc] at hbox
    have hr1_sq : r.1 ^ 2 ≤ s ^ 2 := by nlinarith [hbox.1.1, hbox.1.2]
    have hr2_sq : r.2 ^ 2 ≤ s ^ 2 := by nlinarith [hbox.2.1, hbox.2.2]
    have hden : (r.1 - 0) ^ 2 + (2 * s) ^ 2 + (r.2 - 0) ^ 2 ≤ 6 * s ^ 2 := by linarith
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hden
  have hne1 : (-s, -s) ≠ (-s, s) := by
    intro h; have := congrArg Prod.snd h; linarith
  have hne2 : (-s, -s) ≠ (s, -s) := by
    intro h; have := congrArg Prod.fst h; linarith
  have hne3 : (-s, -s) ≠ (s, s) := by
    intro h; have := congrArg Prod.fst h; linarith
  have hne4 : (-s, s) ≠ (s, -s) := by
    intro h; have := congrArg Prod.fst h; linarith
  have hne5 : (-s, s) ≠ (s, s) := by
    intro h; have := congrArg Prod.fst h; linarith
  have hne6 : (s, -s) ≠ (s, s) := by
    intro h; have := congrArg Prod.snd h; linarith
  have hcard : (corners.card : ℝ) = 4 := by
    classical
    have h4 : corners.card = 4 := by
      dsimp only [corners]
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2, hne3]),
        Finset.card_insert_of_notMem (by simp [hne4, hne5]),
        Finset.card_insert_of_notMem (by simp [hne6]), Finset.card_singleton]
    exact_mod_cast h4
  let lam : ℝ × ℝ → ℝ := fun _ ↦ 1 / 4
  have hsum_lam : ∑ r ∈ corners, lam r = 1 := by
    simp only [lam, Finset.sum_const, nsmul_eq_mul, hcard]
    norm_num
  have hle : ∀ a ∈ tx.carrier, fBar room corners lam a ≤ (6 * s ^ 2)⁻¹ := by
    intro a _
    rw [fBar_def, hsum_lam, div_one]
    have hsum_eq : ∑ r ∈ corners, floorKernel room r a =
        floorKernel room (-s, -s) a + floorKernel room (-s, s) a +
          floorKernel room (s, -s) a + floorKernel room (s, s) a := by
      classical
      dsimp only [corners]
      rw [Finset.sum_insert (by simp [hne1, hne2, hne3]),
        Finset.sum_insert (by simp [hne4, hne5]),
        Finset.sum_insert (by simp [hne6]), Finset.sum_singleton]
      ring
    have hmul : ∑ r ∈ corners, lam r * floorKernel room r a =
        (1 / 4) * ∑ r ∈ corners, floorKernel room r a := by
      rw [Finset.mul_sum]
    rw [hmul, hsum_eq]
    have hbound := floorKernel_fourCorners_sum_le hs hLy a
    calc
      (1 / 4) * (floorKernel room (-s, -s) a + floorKernel room (-s, s) a +
          floorKernel room (s, -s) a + floorKernel room (s, s) a)
          ≤ (1 / 4) * (2 / (3 * s ^ 2)) := by linarith
      _ = (6 * s ^ 2)⁻¹ := by ring
  obtain ⟨hmax, hmff_eq, hm_opt, -⟩ :=
    cor1_sufficiency_of_feasible tx rxGrid hrx corners hcorners_sub lam
      (fun _ _ ↦ by norm_num [lam]) (by rw [hsum_lam]; norm_num)
      ((6 * s ^ 2)⁻¹) (mFFDist tx) hfeas hle
  exact ⟨hm_opt.symm, hmff_eq, hmax⟩

theorem unitAspectRatio_mFF_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) {s : ℝ} (hs : 0 < s)
    (hLy : room.Ly = 2 * s)
    (hrx_eq : rxGrid = by classical exact {(-s, -s), (-s, s), (s, -s), (s, s)}) :
    optimalPowerValue tx rxGrid hrx = (6 * s ^ 2)⁻¹ ∧
      worstFloorPower tx rxGrid hrx (mFFDist tx) = (6 * s ^ 2)⁻¹ ∧
        IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ (mFFDist tx) := by
  have hmem_iff : ∀ r : ℝ × ℝ,
      r ∈ rxGrid ↔ r = (-s, -s) ∨ r = (-s, s) ∨ r = (s, -s) ∨ r = (s, s) := fun r ↦ by
    classical
    rw [hrx_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  refine unitAspectRatio_mFF_optimal_of_corners tx rxGrid hrx hs hLy (fun r hr ↦ ?_)
    ((hmem_iff _).mpr (Or.inl rfl)) ((hmem_iff _).mpr (Or.inr (Or.inl rfl)))
    ((hmem_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    ((hmem_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))))
  rw [mem_prod, mem_Icc, mem_Icc]
  rcases (hmem_iff r).mp hr with rfl | rfl | rfl | rfl <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem twoMeterCube_mFF_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (hLy : room.Ly = 2)
    (hrx_eq : rxGrid = by classical exact {(-1, -1), (-1, 1), (1, -1), (1, 1)}) :
    optimalPowerValue tx rxGrid hrx = 1 / 6 ∧
      worstFloorPower tx rxGrid hrx (mFFDist tx) = 1 / 6 ∧
        IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ (mFFDist tx) := by
  have h := unitAspectRatio_mFF_optimal tx rxGrid hrx zero_lt_one (by linarith) hrx_eq
  simpa [show ((6 * (1 : ℝ) ^ 2)⁻¹ : ℝ) = 1 / 6 by norm_num] using h

/-- Concrete specialization of `1/1` benchmark room optimality to `sampleRoom`, `sampleAperture`,
and `sampleRxGrid`. -/
theorem sampleRoom_mFF_optimal :
    optimalPowerValue sampleAperture sampleRxGrid sampleRxGrid_nonempty = 1 / 6 ∧
      worstFloorPower sampleAperture sampleRxGrid sampleRxGrid_nonempty
        (mFFDist sampleAperture) = 1 / 6 ∧
        IsMaxOn (worstFloorPower sampleAperture sampleRxGrid sampleRxGrid_nonempty)
          Set.univ (mFFDist sampleAperture) := by
  have h := unitAspectRatio_mFF_optimal_of_corners sampleAperture sampleRxGrid sampleRxGrid_nonempty
    zero_lt_one (by rw [sampleRoom_Ly]; norm_num)
    (fun r hr ↦ by
      rw [mem_sampleRxGrid] at hr
      rw [mem_prod, mem_Icc, mem_Icc]
      rcases hr with rfl | rfl | rfl | rfl <;> norm_num)
    ((mem_sampleRxGrid _).mpr (Or.inl rfl))
    ((mem_sampleRxGrid _).mpr (Or.inr (Or.inl rfl)))
    ((mem_sampleRxGrid _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    ((mem_sampleRxGrid _).mpr (Or.inr (Or.inr (Or.inr rfl))))
  simpa [show ((6 * (1 : ℝ) ^ 2)⁻¹ : ℝ) = 1 / 6 by norm_num] using h

/-! ### Rician Fading Channel and Spatial Correlation Matrix -/

/-- Rician fading complex baseband channel `g̃_{xz}(a)` combining the free-space LoS component
`losChannel` with NLoS realization `h` under Rician factor `κ`. -/
noncomputable def ricianChannel (room : CuboidRoom) (c lam kappa : ℝ) (h : ℝ × ℝ → ℂ)
    (r a : ℝ × ℝ) : ℂ :=
  ((Real.sqrt (kappa / (kappa + 1)) : ℝ) : ℂ) * losChannel c lam r.1 room.Ly r.2 a +
    ((Real.sqrt (1 / (kappa + 1)) : ℝ) : ℂ) * h a

theorem ricianChannel_def (room : CuboidRoom) (c lam kappa : ℝ) (h : ℝ × ℝ → ℂ)
    (r a : ℝ × ℝ) :
    ricianChannel room c lam kappa h r a =
      ((Real.sqrt (kappa / (kappa + 1)) : ℝ) : ℂ) * losChannel c lam r.1 room.Ly r.2 a +
        ((Real.sqrt (1 / (kappa + 1)) : ℝ) : ℂ) * h a := by
  rw [ricianChannel]

theorem norm_sq_ricianChannel_zero (room : CuboidRoom) {c kappa : ℝ} (hc : 0 ≤ c)
    (hk : 0 ≤ kappa) (lam : ℝ) (r a : ℝ × ℝ) :
    ‖ricianChannel room c lam kappa 0 r a‖ ^ 2 =
      (kappa / (kappa + 1)) * (c * floorKernel room r a) := by
  rw [ricianChannel_def, Pi.zero_apply, mul_zero, add_zero, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity),
    norm_sq_losChannel hc, floorKernel_apply]

/-- Spatial correlation matrix `R_{ij} = sinc(π * (2 / λ) * ‖a_i - a_j‖₂)` for antenna array
positions `pos : ι → ℝ × ℝ` and wavelength `lam`. -/
noncomputable def spatialCorrelationMatrix {ι : Type*} (pos : ι → ℝ × ℝ) (lam : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    Real.sinc
      (Real.pi *
        ((2 / lam) * Real.sqrt (((pos i).1 - (pos j).1) ^ 2 + ((pos i).2 - (pos j).2) ^ 2)))

theorem spatialCorrelationMatrix_def {ι : Type*} (pos : ι → ℝ × ℝ) (lam : ℝ) (i j : ι) :
    spatialCorrelationMatrix pos lam i j =
      Real.sinc (Real.pi * ((2 / lam) *
        Real.sqrt (((pos i).1 - (pos j).1) ^ 2 + ((pos i).2 - (pos j).2) ^ 2))) := by
  rw [spatialCorrelationMatrix, Matrix.of_apply]

@[simp]
theorem spatialCorrelationMatrix_diag_eq_one {ι : Type*} (pos : ι → ℝ × ℝ) (lam : ℝ) (i : ι) :
    spatialCorrelationMatrix pos lam i i = 1 := by
  rw [spatialCorrelationMatrix_def]
  simp

theorem spatialCorrelationMatrix_symm {ι : Type*} (pos : ι → ℝ × ℝ) (lam : ℝ) (i j : ι) :
    spatialCorrelationMatrix pos lam i j = spatialCorrelationMatrix pos lam j i := by
  rw [spatialCorrelationMatrix_def, spatialCorrelationMatrix_def]
  have hsq : ((pos i).1 - (pos j).1) ^ 2 + ((pos i).2 - (pos j).2) ^ 2 =
      ((pos j).1 - (pos i).1) ^ 2 + ((pos j).2 - (pos i).2) ^ 2 := by ring
  rw [hsq]

theorem isSymm_spatialCorrelationMatrix {ι : Type*} (pos : ι → ℝ × ℝ) (lam : ℝ) :
    (spatialCorrelationMatrix pos lam).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  exact spatialCorrelationMatrix_symm pos lam j i

theorem abs_spatialCorrelationMatrix_le_one {ι : Type*} (pos : ι → ℝ × ℝ) (lam : ℝ) (i j : ι) :
    |spatialCorrelationMatrix pos lam i j| ≤ 1 := by
  rw [spatialCorrelationMatrix_def]
  exact Real.abs_sinc_le_one _

end Papers.arxiv_2307_02076
