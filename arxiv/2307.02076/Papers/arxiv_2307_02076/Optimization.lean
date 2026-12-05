module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth M. Mayer, Laura Cottatellucci,
   Robert Schober, "Optimal Transmit Antenna Deployment and Power Allocation for Wireless Power
   Supply in an Indoor Space", arXiv:2307.02076 (v1), https://arxiv.org/abs/2307.02076, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3407861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02076.SystemModel
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Max-Min Power Optimization, Minimax Duality, and Optimality Conditions

Formalizes the worst-case received-power max-min optimization problem on the ceiling transmit
aperture, reduction to the floor plane `y = L_y`, epigraph reformulation, saddle-point multiplier
existence via noncompact--compact Sion minimax duality, the one-sided Gâteaux derivative of the
Lagrangian functional, necessary and sufficient optimality conditions in integral and pointwise
support form, and existence of reflection-symmetric optimal transmit power distributions.

## Main declarations

* `Papers.arxiv_2307_02076.worstFloorPower`,
  `Papers.arxiv_2307_02076.worstRoomPower`,
  `Papers.arxiv_2307_02076.worstRoomPower_eq_worstFloorPower`,
  `Papers.arxiv_2307_02076.critical_height_eq_Ly`: worst-case floor and room received power,
  equivalence with the floor plane `y = L_y`, and vertical criticality.
* `Papers.arxiv_2307_02076.optimalPowerValue`,
  `Papers.arxiv_2307_02076.exists_optimal_power_dist`,
  `Papers.arxiv_2307_02076.optimalPowerValue_pos`: compactness attainment and positivity of the
  optimal worst-case floor power value `m`.
* `Papers.arxiv_2307_02076.IsEpigraphFeasible`,
  `Papers.arxiv_2307_02076.epigraph_optimal_iff`: epigraph feasibility and equivalence.
* `Papers.arxiv_2307_02076.criticalSet`, `Papers.arxiv_2307_02076.fBar`,
  `Papers.arxiv_2307_02076.fBarC`, `Papers.arxiv_2307_02076.lagrangianObj`,
  `Papers.arxiv_2307_02076.continuous_lagrangianObj`,
  `Papers.arxiv_2307_02076.exists_saddle_multiplier`,
  `Papers.arxiv_2307_02076.complementary_slackness_of_saddle`: critical receiver set, weighted
  average kernel, Lagrangian objective and continuity, normalized saddle-point multiplier
  existence, and complementary slackness.
* `Papers.arxiv_2307_02076.HasGateauxDerivOmega`,
  `Papers.arxiv_2307_02076.hasGateauxDerivOmega_lagrangian`,
  `Papers.arxiv_2307_02076.prop1_lagrangian_iff`,
  `Papers.arxiv_2307_02076.prop1_necessity_of_optimal`,
  `Papers.arxiv_2307_02076.prop1_sufficiency_of_feasible`: Gâteaux derivative and first-order
  integral optimality conditions.
* `Papers.arxiv_2307_02076.txSupport`,
  `Papers.arxiv_2307_02076.cor1_lagrangian_iff`,
  `Papers.arxiv_2307_02076.cor1_necessity_of_optimal`,
  `Papers.arxiv_2307_02076.cor1_sufficiency_of_feasible`: transmit support characterization and
  pointwise optimality conditions.
* `Papers.arxiv_2307_02076.reflectX`, `Papers.arxiv_2307_02076.reflectZ`,
  `Papers.arxiv_2307_02076.exists_symmetric_optimal_power_dist`: reflection symmetry of optimal
  power distributions for reflection-invariant receiver lattices.

## Source correspondence

* `Text/Methods.tex` (`arXiv:2307.02076v1`, Section III):
  Problem `\eqref{Problem: General Problem}`, optimal value `\eqref{Problem: Optimiser P}`, Key
  Observation `\label{lemma: Restriction to necessary Locations}`, Lemma
  `\label{lemma: Lagrangian General Problem}` (repaired with normalized nonnegative multipliers on
  `criticalSet`), Proposition `\label{proposition: Necessary and Sufficient Constraints}`,
  support properties, Corollary `\label{corollary: Optimality of distribution iff two equations
  hold}`, and symmetry discussion.
* `Text/Appendix.tex`: Appendix B,
  Appendix C, Lemma
  `\label{lemma: continuous J}`, Definition `\label{definition : Gâteaux derivative}`, and
  Appendix D.

## Formalization Notes

* Lemma `\label{lemma: Lagrangian General Problem}` omits normalization of the dual multipliers
  and requires strict positivity `\lambda_{xz} > 0` on all critical points; here
  `exists_saddle_multiplier` establishes normalized nonnegative multipliers `0 ≤ λ_r` with
  `∑ λ_r = 1` on `criticalSet` via Sion's minimax theorem, and
  `prop1_sufficiency_of_feasible`/`cor1_sufficiency_of_feasible` require primal feasibility
  `IsEpigraphFeasible` (see `Errata.lean` and `README.md#formalization-notes`).
* `Text/Methods.tex:167` (`Text/Performance_Sensitivity_Analysis.tex:36`) claims that every
  optimal power distribution must be `x`- and `z`-reflection symmetric and that asymmetry strictly
  reduces the objective value, without stating receiver-lattice symmetry. Here
  `exists_symmetric_optimal_power_dist` adds receiver-lattice invariance (`hrx_x`, `hrx_z`) and
  proves existence of an `x`- and `z`-symmetric optimal distribution, while
  `errata_asymmetric_optimal_dist` (`Errata.lean`) refutes the universal and strict-decrease
  claim even on a symmetric room and symmetric receiver lattice.
* Definition `\label{definition : Gâteaux derivative}` writes a two-sided limit `θ → 0`, whereas
  convex combinations `(1 - θ) P + θ Q` require `θ ∈ [0, 1]` and the one-sided limit `θ → 0⁺`
  formalized by `HasGateauxDerivOmega`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Convexity

namespace Papers.arxiv_2307_02076

/-! ### Worst-Case Floor Power and Vertical Criticality -/

/-- Minimum expected floor channel gain over a nonempty finite receiver lattice `rxGrid` at
floor height `y = L_y`. -/
noncomputable def worstFloorPower {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier) : ℝ :=
  rxGrid.inf' hrx fun r ↦ rxPower P (floorKernelC tx r)

theorem worstFloorPower_def {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier) :
    worstFloorPower tx rxGrid hrx P = rxGrid.inf' hrx fun r ↦ rxPower P (floorKernelC tx r) := by
  rw [worstFloorPower]

theorem worstFloorPower_le {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier)
    {r : ℝ × ℝ} (hr : r ∈ rxGrid) :
    worstFloorPower tx rxGrid hrx P ≤ rxPower P (floorKernelC tx r) := by
  rw [worstFloorPower_def]
  exact Finset.inf'_le (fun r ↦ rxPower P (floorKernelC tx r)) hr

theorem le_worstFloorPower_iff {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier) (c : ℝ) :
    c ≤ worstFloorPower tx rxGrid hrx P ↔ ∀ r ∈ rxGrid, c ≤ rxPower P (floorKernelC tx r) := by
  rw [worstFloorPower_def, Finset.le_inf'_iff]

theorem exists_worstFloorPower_eq {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier) :
    ∃ r ∈ rxGrid, rxPower P (floorKernelC tx r) = worstFloorPower tx rxGrid hrx P := by
  obtain ⟨r, hr, hmin⟩ := Finset.exists_mem_eq_inf' hrx fun r ↦ rxPower P (floorKernelC tx r)
  exact ⟨r, hr, by rw [worstFloorPower_def, hmin]⟩

theorem rxPower_floorKernelC_pos {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) (r : ℝ × ℝ) : 0 < rxPower P (floorKernelC tx r) := by
  obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (floorKernelC tx r).continuous.continuousOn
  have hpos : 0 < floorKernelC tx r a₀ := by
    rw [floorKernelC_apply]; exact floorKernel_pos room r a₀.1
  have hf_int : Integrable (floorKernelC tx r) (P : Measure tx.carrier) :=
    (floorKernelC tx r).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : floorKernelC tx r a₀ ≤ rxPower P (floorKernelC tx r) := by
    calc
      floorKernelC tx r a₀ =
          ∫ _ : tx.carrier, floorKernelC tx r a₀ ∂(P : Measure tx.carrier) := by
        simp
      _ ≤ ∫ a : tx.carrier, floorKernelC tx r a ∂(P : Measure tx.carrier) :=
        integral_mono (integrable_const _) hf_int fun a ↦ ha₀ (mem_univ a)
      _ = rxPower P (floorKernelC tx r) := (rxPower_def P _).symm
  exact lt_of_lt_of_le hpos hle

theorem worstFloorPower_pos {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier) :
    0 < worstFloorPower tx rxGrid hrx P := by
  obtain ⟨r, -, hr⟩ := exists_worstFloorPower_eq tx rxGrid hrx P
  rw [← hr]
  exact rxPower_floorKernelC_pos tx P r

theorem continuous_worstFloorPower {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    Continuous (worstFloorPower tx rxGrid hrx) := by
  have hcont : Continuous (rxGrid.inf' hrx fun r P ↦ rxPower P (floorKernelC tx r)) :=
    Continuous.finset_inf' hrx fun r _ ↦ continuous_rxPower (floorKernelC tx r)
  convert hcont using 1
  ext P
  rw [worstFloorPower_def, Finset.inf'_apply]

/-- Worst-case expected received channel gain over the horizontal receiver lattice `rxGrid` and
vertical height set `Y` of positive heights. -/
noncomputable def worstRoomPower {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Y : Set ℝ)
    (hY_pos : ∀ y ∈ Y, 0 < y) (P : PowerDist tx.carrier) : ℝ :=
  rxGrid.inf' hrx fun r ↦
    sInf {v | ∃ (y : ℝ) (hy : y ∈ Y), v = rxPower P (channelGainSqC tx r.1 r.2 (hY_pos y hy))}

private lemma rxPower_floorKernelC_eq {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) (r : ℝ × ℝ) :
    rxPower P (floorKernelC tx r) = rxPower P (fun a ↦ floorKernel room r a.1) := by
  rw [rxPower_def, rxPower_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ floorKernelC_apply tx r a)

private lemma rxPower_channelGainSqC_eq {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) (x z : ℝ) {y : ℝ} (hy : 0 < y) :
    rxPower P (channelGainSqC tx x z hy) = rxPower P (fun a ↦ channelGainSq x y z a.1) := by
  rw [rxPower_def, rxPower_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ channelGainSqC_apply tx x z hy a)

private lemma rxPower_channelGainSqC_nonneg {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) (x z : ℝ) {y : ℝ} (hy : 0 < y) :
    0 ≤ rxPower P (channelGainSqC tx x z hy) := by
  rw [rxPower_def]
  exact integral_nonneg fun a ↦ by rw [channelGainSqC_apply]; exact (channelGainSq_pos hy a.1).le

theorem worstRoomPower_def {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Y : Set ℝ)
    (hY_pos : ∀ y ∈ Y, 0 < y) (P : PowerDist tx.carrier) :
    worstRoomPower tx rxGrid hrx Y hY_pos P =
      sInf {v | ∃ r ∈ rxGrid, ∃ y ∈ Y, ∃ hy : 0 < y,
        v = rxPower P (channelGainSqC tx r.1 r.2 hy)} := by
  rw [worstRoomPower]
  let S : Set ℝ := {v | ∃ r ∈ rxGrid, ∃ y ∈ Y, ∃ hy : 0 < y,
    v = rxPower P (channelGainSqC tx r.1 r.2 hy)}
  change (rxGrid.inf' hrx fun r ↦ sInf {v | ∃ (y : ℝ) (hy : y ∈ Y),
    v = rxPower P (channelGainSqC tx r.1 r.2 (hY_pos y hy))}) = sInf S
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · have hS : S = ∅ := by ext v; simp [S]
    have hconst : ∀ r ∈ rxGrid, sInf {v | ∃ (y : ℝ) (hy : y ∈ (∅ : Set ℝ)),
        v = rxPower P (channelGainSqC tx r.1 r.2 (hY_pos y hy))} = 0 := fun r _ ↦ by
      have he : {v | ∃ (y : ℝ) (hy : y ∈ (∅ : Set ℝ)),
        v = rxPower P (channelGainSqC tx r.1 r.2 (hY_pos y hy))} = ∅ := by ext; simp
      rw [he, Real.sInf_empty]
    rw [hS, Real.sInf_empty]
    exact (Finset.inf'_congr hrx rfl hconst).trans (Finset.inf'_const hrx 0)
  · obtain ⟨r₁, hr₁⟩ := id hrx
    have hS_ne : S.Nonempty := ⟨_, r₁, hr₁, y₀, hy₀, hY_pos y₀ hy₀, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, by
      rintro v ⟨r, -, y, -, hy, rfl⟩; exact rxPower_channelGainSqC_nonneg tx P r.1 r.2 hy⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf hS_ne ?_
      rintro v ⟨r, hr, y, hy, _, rfl⟩
      refine (Finset.inf'_le (fun r ↦ sInf {v | ∃ (y : ℝ) (hy : y ∈ Y),
        v = rxPower P (channelGainSqC tx r.1 r.2 (hY_pos y hy))}) hr).trans ?_
      exact csInf_le
        ⟨0, by rintro _ ⟨y', hy', rfl⟩; exact rxPower_channelGainSqC_nonneg tx _ _ _ _⟩
        ⟨y, hy, rfl⟩
    · obtain ⟨r₀, hr₀, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hrx fun (r : ℝ × ℝ) ↦ sInf
        {v | ∃ (y : ℝ) (hy : y ∈ Y), v = rxPower P (channelGainSqC tx r.1 r.2 (hY_pos y hy))}
      rw [hr₀_eq]
      refine le_csInf ⟨_, y₀, hy₀, rfl⟩ ?_
      rintro v ⟨y, hy, rfl⟩
      exact csInf_le hS_bdd ⟨r₀, hr₀, y, hy, hY_pos y hy, rfl⟩

theorem worstRoomPower_eq_worstFloorPower {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Y : Set ℝ)
    (hY_pos : ∀ y ∈ Y, 0 < y) (hY_sub : Y ⊆ Set.Ioc 0 room.Ly) (hY_top : room.Ly ∈ Y)
    (P : PowerDist tx.carrier) :
    worstRoomPower tx rxGrid hrx Y hY_pos P = worstFloorPower tx rxGrid hrx P := by
  rw [worstRoomPower_def]
  let S : Set ℝ := {v | ∃ r ∈ rxGrid, ∃ y ∈ Y, ∃ hy : 0 < y,
    v = rxPower P (channelGainSqC tx r.1 r.2 hy)}
  change sInf S = worstFloorPower tx rxGrid hrx P
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := exists_worstFloorPower_eq tx rxGrid hrx P
  have hmem : worstFloorPower tx rxGrid hrx P ∈ S := by
    refine ⟨r₀, hr₀, room.Ly, hY_top, room.hLy, ?_⟩
    rw [← hr₀_eq]
    exact congrArg (rxPower P) (by ext a; rw [channelGainSqC_apply, floorKernelC_apply,
      floorKernel_apply])
  have hle : ∀ v ∈ S, worstFloorPower tx rxGrid hrx P ≤ v := by
    rintro v ⟨r, hr, y, hy, hy', rfl⟩
    have hfloor := worstFloorPower_le tx rxGrid hrx P hr
    have hmono := rxPower_floor_le_rxPower tx P r hy' (hY_sub hy).2
    rw [← rxPower_floorKernelC_eq, ← rxPower_channelGainSqC_eq tx P r.1 r.2 hy'] at hmono
    exact hfloor.trans hmono
  exact le_antisymm (csInf_le ⟨worstFloorPower tx rxGrid hrx P, hle⟩ hmem)
    (le_csInf ⟨_, hmem⟩ hle)

theorem critical_height_eq_Ly {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Y : Set ℝ)
    (hY_pos : ∀ y ∈ Y, 0 < y) (hY_sub : Y ⊆ Set.Ioc 0 room.Ly) (hY_top : room.Ly ∈ Y)
    (P : PowerDist tx.carrier) {r : ℝ × ℝ} (hr : r ∈ rxGrid) {y : ℝ} (hy : y ∈ Y)
    (hatt : rxPower P (channelGainSqC tx r.1 r.2 (hY_pos y hy)) =
      worstRoomPower tx rxGrid hrx Y hY_pos P) :
    y = room.Ly := by
  by_contra hne
  have hlt := rxPower_floor_lt_rxPower tx P r (hY_pos y hy) (lt_of_le_of_ne (hY_sub hy).2 hne)
  rw [← rxPower_floorKernelC_eq, ← rxPower_channelGainSqC_eq tx P r.1 r.2 (hY_pos y hy)] at hlt
  have hle : worstRoomPower tx rxGrid hrx Y hY_pos P ≤ rxPower P (floorKernelC tx r) := by
    rw [worstRoomPower_eq_worstFloorPower tx rxGrid hrx Y hY_pos hY_sub hY_top P]
    exact worstFloorPower_le tx rxGrid hrx P hr
  linarith

/-- Optimal worst-case floor channel gain `m = sup_{P ∈ Ω} min_{r ∈ rxGrid} Φ_P{f_r}`. -/
noncomputable def optimalPowerValue {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) : ℝ :=
  sSup (Set.range (worstFloorPower tx rxGrid hrx))

theorem optimalPowerValue_def {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    optimalPowerValue tx rxGrid hrx = sSup (Set.range (worstFloorPower tx rxGrid hrx)) := by
  rw [optimalPowerValue]

theorem exists_optimal_power_dist {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    ∃ Pstar : PowerDist tx.carrier,
      IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar ∧
        worstFloorPower tx rxGrid hrx Pstar = optimalPowerValue tx rxGrid hrx := by
  have : Nonempty (PowerDist tx.carrier) := ⟨diracDist ⟨(0, 0), tx.zero_mem_carrier⟩⟩
  obtain ⟨Pstar, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_worstFloorPower tx rxGrid hrx).continuousOn
  have heq : worstFloorPower tx rxGrid hrx Pstar = optimalPowerValue tx rxGrid hrx := by
    rw [optimalPowerValue_def]
    refine le_antisymm (le_csSup ⟨worstFloorPower tx rxGrid hrx Pstar, by
      rintro _ ⟨P, rfl⟩; exact hmax (mem_univ P)⟩ ⟨Pstar, rfl⟩) ?_
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨P, rfl⟩; exact hmax (mem_univ P))
  exact ⟨Pstar, hmax, heq⟩

private lemma isMaxOn_worstFloorPower_eq {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) {Pstar : PowerDist tx.carrier}
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar) :
    worstFloorPower tx rxGrid hrx Pstar = optimalPowerValue tx rxGrid hrx := by
  obtain ⟨Popt, hopt_max, hopt_eq⟩ := exists_optimal_power_dist tx rxGrid hrx
  rw [← hopt_eq]
  exact le_antisymm (hopt_max (mem_univ Pstar)) (hmax (mem_univ Popt))

theorem worstFloorPower_le_optimalPowerValue {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (P : PowerDist tx.carrier) :
    worstFloorPower tx rxGrid hrx P ≤ optimalPowerValue tx rxGrid hrx := by
  obtain ⟨Pstar, hmax, heq⟩ := exists_optimal_power_dist tx rxGrid hrx
  exact (hmax (mem_univ P)).trans_eq heq

theorem optimalPowerValue_pos {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) :
    0 < optimalPowerValue tx rxGrid hrx := by
  obtain ⟨Pstar, -, heq⟩ := exists_optimal_power_dist tx rxGrid hrx
  rw [← heq]
  exact worstFloorPower_pos tx rxGrid hrx Pstar

/-! ### Epigraph Reformulation -/

/-- Epigraph feasibility predicate `o ≤ Φ_P{f_r}` for every receiver `r ∈ rxGrid`. -/
def IsEpigraphFeasible {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (o : ℝ) (P : PowerDist tx.carrier) : Prop :=
  ∀ r ∈ rxGrid, o ≤ rxPower P (floorKernelC tx r)

theorem isEpigraphFeasible_iff {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (o : ℝ) (P : PowerDist tx.carrier) :
    IsEpigraphFeasible tx rxGrid o P ↔ ∀ r ∈ rxGrid, o ≤ rxPower P (floorKernelC tx r) := by
  rw [IsEpigraphFeasible]

theorem isEpigraphFeasible_iff_le_worstFloorPower {room : CuboidRoom}
    (tx : TransmitRectangle room) (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (o : ℝ) (P : PowerDist tx.carrier) :
    IsEpigraphFeasible tx rxGrid o P ↔ o ≤ worstFloorPower tx rxGrid hrx P := by
  rw [isEpigraphFeasible_iff, le_worstFloorPower_iff]

theorem epigraph_optimal_iff {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (o : ℝ) (P : PowerDist tx.carrier) :
    (IsEpigraphFeasible tx rxGrid o P ∧
      ∀ o' : ℝ, ∀ P' : PowerDist tx.carrier, IsEpigraphFeasible tx rxGrid o' P' → o' ≤ o) ↔
      (IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ P ∧
        o = optimalPowerValue tx rxGrid hrx) := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    have ho_eq : o = worstFloorPower tx rxGrid hrx P := le_antisymm
      ((isEpigraphFeasible_iff_le_worstFloorPower tx rxGrid hrx o P).mp hfeas)
      (hopt _ P ((isEpigraphFeasible_iff_le_worstFloorPower tx rxGrid hrx _ P).mpr le_rfl))
    have hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ P := fun P' _ ↦ by
      rw [← ho_eq]
      exact hopt _ P' ((isEpigraphFeasible_iff_le_worstFloorPower tx rxGrid hrx _ P').mpr le_rfl)
    exact ⟨hmax, ho_eq.trans (isMaxOn_worstFloorPower_eq tx rxGrid hrx hmax)⟩
  · rintro ⟨hmax, ho⟩
    have hm_eq : worstFloorPower tx rxGrid hrx P = o :=
      (isMaxOn_worstFloorPower_eq tx rxGrid hrx hmax).trans ho.symm
    refine ⟨(isEpigraphFeasible_iff_le_worstFloorPower tx rxGrid hrx o P).mpr hm_eq.ge, ?_⟩
    intro o' P' hfeas'
    exact ((isEpigraphFeasible_iff_le_worstFloorPower tx rxGrid hrx o' P').mp hfeas').trans
      ((hmax (mem_univ P')).trans_eq hm_eq)

/-! ### Critical Set, Weighted Average Kernel, Lagrangian, and Sion Saddle Multipliers -/

/-- Critical floor receiver subset where expected received power attains `worstFloorPower`. -/
noncomputable def criticalSet {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier) :
    Finset (ℝ × ℝ) := by
  classical
  exact rxGrid.filter fun r ↦ rxPower P (floorKernelC tx r) = worstFloorPower tx rxGrid hrx P

theorem mem_criticalSet_iff {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier)
    {r : ℝ × ℝ} :
    r ∈ criticalSet tx rxGrid hrx P ↔
      r ∈ rxGrid ∧ rxPower P (floorKernelC tx r) = worstFloorPower tx rxGrid hrx P := by
  classical
  rw [criticalSet, Finset.mem_filter]

theorem criticalSet_subset {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier) :
    criticalSet tx rxGrid hrx P ⊆ rxGrid := fun _ hr ↦
  ((mem_criticalSet_iff tx rxGrid hrx P).mp hr).1

theorem criticalSet_nonempty {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (P : PowerDist tx.carrier) :
    (criticalSet tx rxGrid hrx P).Nonempty := by
  obtain ⟨r, hr, heq⟩ := exists_worstFloorPower_eq tx rxGrid hrx P
  exact ⟨r, (mem_criticalSet_iff tx rxGrid hrx P).mpr ⟨hr, heq⟩⟩

/-- Weighted average floor kernel `\bar{f}(a)` with weights `lam` over `rcrit`. -/
noncomputable def fBar (room : CuboidRoom) (rcrit : Finset (ℝ × ℝ))
    (lam : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  (∑ r ∈ rcrit, lam r * floorKernel room r a) / ∑ r ∈ rcrit, lam r

theorem fBar_def (room : CuboidRoom) (rcrit : Finset (ℝ × ℝ))
    (lam : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    fBar room rcrit lam a = (∑ r ∈ rcrit, lam r * floorKernel room r a) / ∑ r ∈ rcrit, lam r := by
  rw [fBar]

theorem continuous_fBar (room : CuboidRoom) (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) :
    Continuous (fBar room rcrit lam) := by
  have hfn : fBar room rcrit lam =
      fun a ↦ (∑ r ∈ rcrit, lam r * floorKernel room r a) / ∑ r ∈ rcrit, lam r :=
    funext (fBar_def room rcrit lam)
  rw [hfn]
  exact (continuous_finsetSum rcrit fun r _ ↦
    continuous_const.mul (continuous_floorKernel room r)).div_const _

/-- Bundled continuous weighted average floor kernel `\bar{f}` on `tx.carrier`. -/
noncomputable def fBarC {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) : C(tx.carrier, ℝ) :=
  ⟨fun a ↦ fBar room rcrit lam a.1, (continuous_fBar room rcrit lam).comp continuous_subtype_val⟩

@[simp]
theorem fBarC_apply {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (a : tx.carrier) :
    fBarC tx rcrit lam a = fBar room rcrit lam a.1 := by
  rw [fBarC]; rfl

theorem rxPower_fBarC {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (P : PowerDist tx.carrier) :
    rxPower P (fBarC tx rcrit lam) =
      (∑ r ∈ rcrit, lam r * rxPower P (floorKernelC tx r)) / ∑ r ∈ rcrit, lam r := by
  rw [rxPower_def]
  have hf_eq : (fun a : tx.carrier ↦ fBarC tx rcrit lam a) =
      fun a ↦ (∑ r ∈ rcrit, lam r * floorKernelC tx r a) / ∑ r ∈ rcrit, lam r := by
    ext a; rw [fBarC_apply, fBar_def]
    exact congrArg (· / ∑ r ∈ rcrit, lam r)
      (Finset.sum_congr rfl fun r _ ↦ by rw [floorKernelC_apply])
  rw [hf_eq, integral_div, integral_finsetSum (f := fun r a ↦ lam r * floorKernelC tx r a) rcrit
    fun r _ ↦ (continuous_const.mul
      (floorKernelC tx r).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by rw [integral_const_mul, ← rxPower_def]

/-- Augmented Lagrangian objective `J(P) = o - ∑ r ∈ rcrit, (o - Φ_P{f_r}) λ_r`. -/
noncomputable def lagrangianObj {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (o : ℝ) (P : PowerDist tx.carrier) : ℝ :=
  o - ∑ r ∈ rcrit, (o - rxPower P (floorKernelC tx r)) * lam r

theorem lagrangianObj_def {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (o : ℝ) (P : PowerDist tx.carrier) :
    lagrangianObj tx rcrit lam o P =
      o - ∑ r ∈ rcrit, (o - rxPower P (floorKernelC tx r)) * lam r := by
  rw [lagrangianObj]

theorem lagrangianObj_sub_eq {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (o : ℝ) (P Q : PowerDist tx.carrier) :
    lagrangianObj tx rcrit lam o Q - lagrangianObj tx rcrit lam o P =
      ∑ r ∈ rcrit, lam r * rxPower Q (floorKernelC tx r) -
        ∑ r ∈ rcrit, lam r * rxPower P (floorKernelC tx r) := by
  rw [lagrangianObj_def, lagrangianObj_def]
  have hexpand : ∀ R : PowerDist tx.carrier,
      ∑ r ∈ rcrit, (o - rxPower R (floorKernelC tx r)) * lam r =
        ∑ r ∈ rcrit, o * lam r - ∑ r ∈ rcrit, lam r * rxPower R (floorKernelC tx r) := fun R ↦ by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm (rxPower R _)]
  rw [hexpand Q, hexpand P]
  ring

theorem lagrangianObj_convexComb {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (o t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (P Q : PowerDist tx.carrier) :
    lagrangianObj tx rcrit lam o (convexComb t ht0 ht1 P Q) =
      (1 - t) * lagrangianObj tx rcrit lam o P + t * lagrangianObj tx rcrit lam o Q := by
  rw [lagrangianObj_def, lagrangianObj_def, lagrangianObj_def]
  have hlin : ∀ r ∈ rcrit, (o - rxPower (convexComb t ht0 ht1 P Q) (floorKernelC tx r)) * lam r =
      (1 - t) * ((o - rxPower P (floorKernelC tx r)) * lam r) +
        t * ((o - rxPower Q (floorKernelC tx r)) * lam r) := fun r _ ↦ by
    rw [rxPower_convexComb t ht0 ht1 P Q (floorKernelC tx r)]
    ring
  rw [Finset.sum_congr rfl hlin, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem continuous_lagrangianObj {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (o : ℝ) :
    Continuous (lagrangianObj tx rcrit lam o) := by
  have hfn : lagrangianObj tx rcrit lam o =
      fun P ↦ o - ∑ r ∈ rcrit, (o - rxPower P (floorKernelC tx r)) * lam r :=
    funext (lagrangianObj_def tx rcrit lam o)
  rw [hfn]
  exact continuous_const.sub (continuous_finsetSum rcrit fun r _ ↦
    (continuous_const.sub (continuous_rxPower (floorKernelC tx r))).mul continuous_const)

private lemma exists_critical_le_of_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) {Pstar : PowerDist tx.carrier}
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar)
    (P : PowerDist tx.carrier) :
    ∃ r ∈ criticalSet tx rxGrid hrx Pstar,
      rxPower P (floorKernelC tx r) ≤ worstFloorPower tx rxGrid hrx Pstar := by
  by_contra! hgt
  let rcrit := criticalSet tx rxGrid hrx Pstar
  let m := worstFloorPower tx rxGrid hrx Pstar
  let S := by classical exact rxGrid.filter (· ∉ rcrit)
  have hstep : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ r ∈ S, m < (1 - t) * rxPower Pstar (floorKernelC tx r) +
      t * rxPower P (floorKernelC tx r) := by
    by_cases hS : S.Nonempty
    · have hpos_S : ∀ r ∈ S, 0 < rxPower Pstar (floorKernelC tx r) - m := fun r hr ↦ by
        have hmem : r ∈ rxGrid ∧ r ∉ rcrit := by classical simpa [S] using hr
        have hne : rxPower Pstar (floorKernelC tx r) ≠ m := fun heq ↦
          hmem.2 ((mem_criticalSet_iff tx rxGrid hrx Pstar).mpr ⟨hmem.1, heq⟩)
        exact sub_pos.mpr
          (lt_of_le_of_ne (worstFloorPower_le tx rxGrid hrx Pstar hmem.1) hne.symm)
      let δ : ℝ := S.inf' hS fun r ↦ rxPower Pstar (floorKernelC tx r) - m
      have hδ : 0 < δ := by
        obtain ⟨r₁, hr₁, hr₁_eq⟩ := Finset.exists_mem_eq_inf' hS
          fun r ↦ rxPower Pstar (floorKernelC tx r) - m
        dsimp only [δ]; rw [hr₁_eq]; exact hpos_S r₁ hr₁
      let M : ℝ := S.sup' hS fun r ↦
        |rxPower Pstar (floorKernelC tx r) - rxPower P (floorKernelC tx r)|
      have hM : 0 ≤ M := (abs_nonneg _).trans
        (Finset.le_sup' (fun r ↦
          |rxPower Pstar (floorKernelC tx r) - rxPower P (floorKernelC tx r)|) hS.choose_spec)
      let t : ℝ := min 1 (δ / (2 * (M + 1)))
      refine ⟨t, lt_min zero_lt_one (by positivity), min_le_left _ _, fun r hr ↦ ?_⟩
      have hδr : δ ≤ rxPower Pstar (floorKernelC tx r) - m :=
        Finset.inf'_le (fun r ↦ rxPower Pstar (floorKernelC tx r) - m) hr
      have hMr : |rxPower Pstar (floorKernelC tx r) - rxPower P (floorKernelC tx r)| ≤ M :=
        Finset.le_sup' (fun r ↦
          |rxPower Pstar (floorKernelC tx r) - rxPower P (floorKernelC tx r)|) hr
      have ht_mul : t * (rxPower Pstar (floorKernelC tx r) - rxPower P (floorKernelC tx r)) ≤
          t * |rxPower Pstar (floorKernelC tx r) - rxPower P (floorKernelC tx r)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (lt_min zero_lt_one (by positivity)).le
      have hbound : t * |rxPower Pstar (floorKernelC tx r) - rxPower P (floorKernelC tx r)| ≤
          δ / 2 := calc
        t * |rxPower Pstar (floorKernelC tx r) - rxPower P (floorKernelC tx r)|
            ≤ (δ / (2 * (M + 1))) * M :=
          mul_le_mul (min_le_right _ _) hMr (abs_nonneg _) (by positivity)
        _ = δ / 2 * (M / (M + 1)) := by field_simp
        _ ≤ δ / 2 * 1 := by gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
        _ = δ / 2 := mul_one _
      linarith
    · exact ⟨1, zero_lt_one, le_rfl, fun r hr ↦ False.elim (hS ⟨r, hr⟩)⟩
  obtain ⟨t, ht0, ht1, ht_S⟩ := hstep
  let Pt := convexComb t ht0.le ht1 Pstar P
  have hPt_gt : ∀ r ∈ rxGrid, m < rxPower Pt (floorKernelC tx r) := fun r hr ↦ by
    rw [rxPower_convexComb t ht0.le ht1 Pstar P (floorKernelC tx r)]
    by_cases hrc : r ∈ rcrit
    · have hrc_eq := ((mem_criticalSet_iff tx rxGrid hrx Pstar).mp hrc).2
      have hgt_r := hgt r hrc; rw [hrc_eq]; nlinarith
    · exact ht_S r (by classical simpa [S] using ⟨hr, hrc⟩)
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := exists_worstFloorPower_eq tx rxGrid hrx Pt
  have hlt := hPt_gt r₀ hr₀
  rw [hr₀_eq] at hlt
  exact absurd (hmax (mem_univ Pt)) (not_le_of_gt hlt)

theorem exists_saddle_multiplier {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Pstar : PowerDist tx.carrier)
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar) :
    ∃ lam : ℝ × ℝ → ℝ,
      (∀ r, 0 ≤ lam r) ∧
        (∀ r ∉ criticalSet tx rxGrid hrx Pstar, lam r = 0) ∧
        (∑ r ∈ criticalSet tx rxGrid hrx Pstar, lam r = 1) ∧
        (∀ P : PowerDist tx.carrier,
          ∑ r ∈ criticalSet tx rxGrid hrx Pstar, lam r * rxPower P (floorKernelC tx r) ≤
            optimalPowerValue tx rxGrid hrx) ∧
        (∑ r ∈ criticalSet tx rxGrid hrx Pstar, lam r * rxPower Pstar (floorKernelC tx r) =
          optimalPowerValue tx rxGrid hrx) := by
  let rcrit := criticalSet tx rxGrid hrx Pstar
  have hm_eq := isMaxOn_worstFloorPower_eq tx rxGrid hrx hmax
  let m := optimalPowerValue tx rxGrid hrx
  have hcrit_ne : rcrit.Nonempty := criticalSet_nonempty tx rxGrid hrx Pstar
  have : Nonempty ↥rcrit := ⟨⟨hcrit_ne.choose, hcrit_ne.choose_spec⟩⟩
  let X : Set (↥rcrit → ℝ) :=
    {v | ∃ P : PowerDist tx.carrier, ∀ r : ↥rcrit, v r = rxPower P (floorKernelC tx r.1)}
  let Y : Set (↥rcrit → ℝ) :=
    Set.range (fun (w : Convexity.StdSimplex ℝ ↥rcrit) ↦ ⇑w.weights)
  have hX_conv : Convex ℝ X := by
    rintro v₁ ⟨P₁, hP₁⟩ v₂ ⟨P₂, hP₂⟩ a b ha hb hab
    refine ⟨convexComb b hb (by linarith) P₁ P₂, fun r ↦ ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hP₁ r, hP₂ r,
      rxPower_convexComb, show a = 1 - b by linarith]
  have hY_ne : Y.Nonempty := ⟨_, ⟨Convexity.StdSimplex.single (Classical.arbitrary _), rfl⟩⟩
  have hY_conv : Convex ℝ Y := by
    dsimp only [Y]; rw [Convexity.StdSimplex.range_toFun_comp_weights]
    refine (convex_iInter fun i w₁ hw₁ w₂ hw₂ a b ha hb _ ↦
      add_nonneg (mul_nonneg ha hw₁) (mul_nonneg hb hw₂)).inter ?_
    intro w₁ hw₁ w₂ hw₂ a b _ _ hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw₁ hw₂ ⊢
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁, hw₂, mul_one, mul_one,
      hab]
  have hY_comp : IsCompact Y :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ↥rcrit).continuous
  let L : (↥rcrit → ℝ) → (↥rcrit → ℝ) → ℝ := fun v w ↦ -∑ r : ↥rcrit, w r * v r
  have hconv : ∀ w ∈ Y, ConvexOn ℝ X (fun v ↦ L v w) := fun w _ ↦ by
    let fL : (↥rcrit → ℝ) →ₗ[ℝ] ℝ := ∑ r : ↥rcrit, (-w r) • LinearMap.proj r
    have hfL : (fun v ↦ L v w) = fL := by
      ext v
      simp only [L, fL, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
    rw [hfL]; exact fL.convexOn hX_conv
  have hconc : ∀ v ∈ X, ConcaveOn ℝ Y (fun w ↦ L v w) := fun v _ ↦ by
    let fR : (↥rcrit → ℝ) →ₗ[ℝ] ℝ := ∑ r : ↥rcrit, (-v r) • LinearMap.proj r
    have hfR : (fun w ↦ L v w) = fR := by
      ext w
      simp only [L, fR, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hfR]; exact fR.concaveOn hY_conv
  have hminimax : ∃ w ∈ Y, ∀ v ∈ X, -m ≤ L v w := by
    refine (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
      hY_ne hY_conv hY_comp (fun w _ ↦ by dsimp only [L]; fun_prop) hconv
      (fun v _ ↦ by dsimp only [L]; fun_prop) hconc).mp ?_
    rintro v ⟨P, hP⟩
    obtain ⟨r₀, hr₀, hr₀_le⟩ := exists_critical_le_of_optimal tx rxGrid hrx hmax P
    refine ⟨⇑(Convexity.StdSimplex.single (R := ℝ) (⟨r₀, hr₀⟩ : ↥rcrit)).weights,
      ⟨_, rfl⟩, ?_⟩
    dsimp only [L, m]; rw [neg_le_neg_iff]
    have hsum : ∑ r : ↥rcrit,
        (Convexity.StdSimplex.single (R := ℝ) (⟨r₀, hr₀⟩ : ↥rcrit)).weights r * v r =
          v ⟨r₀, hr₀⟩ := by
      classical
      rw [Finset.sum_eq_single ⟨r₀, hr₀⟩]
      · simp
      · intro r _ hne; simp [Convexity.StdSimplex.single, hne.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsum, hP ⟨r₀, hr₀⟩, ← hm_eq]; exact hr₀_le
  obtain ⟨w, ⟨w0, hw0⟩, hw_le⟩ := hminimax
  let lam : ℝ × ℝ → ℝ := fun r ↦ if h : r ∈ rcrit then w ⟨r, h⟩ else 0
  have hlam_sum : ∑ r ∈ rcrit, lam r = 1 := by
    have h1 : ∑ r ∈ rcrit, lam r = ∑ r : ↥rcrit, w r := by
      rw [← Finset.sum_coe_sort rcrit]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [lam]; rw [dite_eq_left r.2]
    rw [h1, ← hw0]; exact w0.total_of_fintype
  refine ⟨lam, fun r ↦ ?_, fun r hr ↦ ?_, hlam_sum, fun P ↦ ?_, ?_⟩
  · dsimp only [lam]; split_ifs with h
    · rw [← hw0]; exact w0.weights_nonneg ⟨r, h⟩
    · exact le_rfl
  · dsimp only [lam]; rw [dite_eq_right hr]
  · have hL := hw_le (fun r : ↥rcrit ↦ rxPower P (floorKernelC tx r.1)) ⟨P, fun _ ↦ rfl⟩
    dsimp only [L] at hL; rw [neg_le_neg_iff] at hL
    have h1 : ∑ r ∈ rcrit, lam r * rxPower P (floorKernelC tx r) =
        ∑ r : ↥rcrit, w r * rxPower P (floorKernelC tx r.1) := by
      rw [← Finset.sum_coe_sort rcrit]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [lam]; rw [dite_eq_left r.2]
    rw [h1]; exact hL
  · have hcongr : ∀ r ∈ rcrit, lam r * rxPower Pstar (floorKernelC tx r) = lam r * m :=
      fun r hr ↦ by rw [((mem_criticalSet_iff tx rxGrid hrx Pstar).mp hr).2, hm_eq]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hlam_sum, one_mul]

theorem complementary_slackness_of_saddle {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Pstar : PowerDist tx.carrier)
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar) (lam : ℝ × ℝ → ℝ)
    (hnonneg : ∀ r ∈ rxGrid, 0 ≤ lam r) (hsum : ∑ r ∈ rxGrid, lam r = 1)
    (hsaddle_eq : ∑ r ∈ rxGrid, lam r * rxPower Pstar (floorKernelC tx r) =
      optimalPowerValue tx rxGrid hrx) :
    ∀ r ∈ rxGrid,
      lam r * (optimalPowerValue tx rxGrid hrx - rxPower Pstar (floorKernelC tx r)) = 0 ∧
        (0 < lam r → rxPower Pstar (floorKernelC tx r) = optimalPowerValue tx rxGrid hrx) ∧
        (optimalPowerValue tx rxGrid hrx < rxPower Pstar (floorKernelC tx r) → lam r = 0) := by
  have hm_eq := isMaxOn_worstFloorPower_eq tx rxGrid hrx hmax
  let m := optimalPowerValue tx rxGrid hrx
  have hterm_nonneg : ∀ r ∈ rxGrid, 0 ≤ lam r * (rxPower Pstar (floorKernelC tx r) - m) :=
    fun r hr ↦ mul_nonneg (hnonneg r hr) (by
      have hle := worstFloorPower_le tx rxGrid hrx Pstar hr; rw [hm_eq] at hle; linarith)
  have hsum_zero : ∑ r ∈ rxGrid, lam r * (rxPower Pstar (floorKernelC tx r) - m) = 0 := by
    dsimp only [m]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsaddle_eq, ← Finset.sum_mul, hsum, one_mul,
      sub_self]
  have heach := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  intro r hr
  have hzero := heach r hr
  refine ⟨by linarith, fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · rcases mul_eq_zero.mp hzero with hlam0 | hdiff0
    · exact absurd hlam0 hpos.ne'
    · exact sub_eq_zero.mp hdiff0
  · rcases mul_eq_zero.mp hzero with hlam0 | hdiff0
    · exact hlam0
    · linarith

/-! ### Gâteaux Derivative and First-Order Integral Optimality Conditions -/

/-- One-sided directional Gâteaux derivative of `J : PowerDist K → ℝ` at `P` in the direction of
`Q` along convex combinations `(1 - θ) P + θ Q` as `θ → 0⁺`. -/
def HasGateauxDerivOmega {K : Type*} [MeasurableSpace K]
    (J : PowerDist K → ℝ) (P Q : PowerDist K) (d : ℝ) : Prop :=
  HasDerivWithinAt
    (fun θ : ℝ ↦ if h : 0 ≤ θ ∧ θ ≤ 1 then J (convexComb θ h.1 h.2 P Q) else J P)
    d (Icc 0 1) 0

private lemma convexComb_zero {K : Type*} [MeasurableSpace K] (P Q : PowerDist K) :
    convexComb 0 le_rfl zero_le_one P Q = P := by
  apply ProbabilityMeasure.toMeasure_injective; rw [toMeasure_convexComb]; simp

theorem hasGateauxDerivOmega_iff {K : Type*} [MeasurableSpace K]
    (J : PowerDist K → ℝ) (P Q : PowerDist K) (d : ℝ) :
    HasGateauxDerivOmega J P Q d ↔
      Tendsto (fun θ : ℝ ↦
        if h : 0 ≤ θ ∧ θ ≤ 1 then (J (convexComb θ h.1 h.2 P Q) - J P) / θ else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  let g : ℝ → ℝ := fun θ ↦ if h : 0 ≤ θ ∧ θ ≤ 1 then J (convexComb θ h.1 h.2 P Q) else J P
  have hg0 : g 0 = J P := by
    dsimp only [g]; rw [dite_eq_left ⟨le_rfl, zero_le_one⟩, convexComb_zero]
  have hs : Icc (0 : ℝ) 1 \ {0} = Ioc (0 : ℝ) 1 := by
    ext θ; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
    exact ⟨fun ⟨⟨h0, h1⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨⟨h0.le, h1⟩, h0.ne'⟩⟩
  have hiff1 : HasGateauxDerivOmega J P Q d ↔ HasDerivWithinAt g d (Ioc 0 1) 0 := by
    rw [HasGateauxDerivOmega,
      ← hasDerivWithinAt_sdiff_singleton (s := Icc (0 : ℝ) 1) (x := 0), hs]
  have hnhds : 𝓝[Ioc (0 : ℝ) 1] 0 = 𝓝[>] (0 : ℝ) := by
    rw [← Ioi_inter_Iic]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
  rw [hiff1, hasDerivWithinAt_iff_tendsto, hnhds]
  have hcongr : (fun θ : ℝ ↦ ‖θ - 0‖⁻¹ * ‖g θ - g 0 - (θ - 0) • d‖) =ᶠ[𝓝[>] (0 : ℝ)]
      fun θ : ℝ ↦ ‖(if h : 0 ≤ θ ∧ θ ≤ 1 then
        (J (convexComb θ h.1 h.2 P Q) - J P) / θ else 0) - d‖ := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with θ hθ
    have h01 : 0 ≤ θ ∧ θ ≤ 1 := ⟨hθ.1.le, hθ.2⟩
    have hθpos : 0 < θ := hθ.1
    rw [dite_eq_left h01, hg0]; dsimp only [g]
    rw [dite_eq_left h01, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hθpos]
    have heq : (J (convexComb θ h01.1 h01.2 P Q) - J P) / θ - d =
        θ⁻¹ * (J (convexComb θ h01.1 h01.2 P Q) - J P - θ * d) := by field_simp [hθpos.ne']
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hθpos)]
  rw [tendsto_congr' hcongr, ← tendsto_iff_norm_sub_tendsto_zero]

theorem hasGateauxDerivOmega_lagrangian {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (o : ℝ) (P Q : PowerDist tx.carrier) :
    HasGateauxDerivOmega (lagrangianObj tx rcrit lam o) P Q
      (lagrangianObj tx rcrit lam o Q - lagrangianObj tx rcrit lam o P) := by
  rw [hasGateauxDerivOmega_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with θ hθ
  have h01 : 0 ≤ θ ∧ θ ≤ 1 := ⟨hθ.1.le, hθ.2⟩
  rw [dite_eq_left h01, lagrangianObj_convexComb tx rcrit lam o θ h01.1 h01.2 P Q]
  have hne : θ ≠ 0 := hθ.1.ne'
  field_simp [hne]; ring

theorem prop1_lagrangian_iff {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (o m : ℝ) (Pstar : PowerDist tx.carrier)
    (hsum : 0 < ∑ r ∈ rcrit, lam r)
    (hcs : ∀ r ∈ rcrit, lam r ≠ 0 → rxPower Pstar (floorKernelC tx r) = m) :
    IsMaxOn (lagrangianObj tx rcrit lam o) Set.univ Pstar ↔
      (∀ P : PowerDist tx.carrier, rxPower P (fBarC tx rcrit lam) ≤ m) ∧
        rxPower Pstar (fBarC tx rcrit lam) = m := by
  have hm_star : rxPower Pstar (fBarC tx rcrit lam) = m := by
    rw [rxPower_fBarC]
    have hnum : ∑ r ∈ rcrit, lam r * rxPower Pstar (floorKernelC tx r) =
        ∑ r ∈ rcrit, lam r * m := Finset.sum_congr rfl fun r hr ↦ by
      by_cases h0 : lam r = 0
      · simp [h0]
      · rw [hcs r hr h0]
    rw [hnum, ← Finset.sum_mul, mul_div_cancel_left₀ _ hsum.ne']
  have hsum_star : ∑ r ∈ rcrit, lam r * rxPower Pstar (floorKernelC tx r) =
      (∑ r ∈ rcrit, lam r) * m := by
    have h := congrArg (fun x ↦ (∑ r ∈ rcrit, lam r) * x) hm_star
    rwa [rxPower_fBarC, mul_div_cancel₀ _ hsum.ne'] at h
  constructor
  · intro hmax
    refine ⟨fun P ↦ ?_, hm_star⟩
    have hle := sub_nonpos.mpr (hmax (mem_univ P))
    rw [lagrangianObj_sub_eq, hsum_star, sub_nonpos] at hle
    rw [rxPower_fBarC, div_le_iff₀ hsum]; linarith
  · rintro ⟨hle, -⟩ P _
    have hP := mul_le_mul_of_nonneg_left (hle P) hsum.le
    rw [rxPower_fBarC, mul_div_cancel₀ _ hsum.ne'] at hP
    change lagrangianObj tx rcrit lam o P ≤ lagrangianObj tx rcrit lam o Pstar
    rw [← sub_nonpos, lagrangianObj_sub_eq, hsum_star, sub_nonpos]; linarith

theorem prop1_necessity_of_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Pstar : PowerDist tx.carrier)
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar) :
    ∃ lam : ℝ × ℝ → ℝ,
      (∀ r, 0 ≤ lam r) ∧
        (∀ r ∉ criticalSet tx rxGrid hrx Pstar, lam r = 0) ∧
        (∑ r ∈ criticalSet tx rxGrid hrx Pstar, lam r = 1) ∧
        (∀ P : PowerDist tx.carrier,
          rxPower P (fBarC tx (criticalSet tx rxGrid hrx Pstar) lam) ≤
            optimalPowerValue tx rxGrid hrx) ∧
        rxPower Pstar (fBarC tx (criticalSet tx rxGrid hrx Pstar) lam) =
          optimalPowerValue tx rxGrid hrx := by
  obtain ⟨lam, hnonneg, hout, hsum, hub, heq⟩ :=
    exists_saddle_multiplier tx rxGrid hrx Pstar hmax
  exact ⟨lam, hnonneg, hout, hsum,
    fun P ↦ by rw [rxPower_fBarC, hsum, div_one]; exact hub P,
    by rw [rxPower_fBarC, hsum, div_one]; exact heq⟩

theorem prop1_sufficiency_of_feasible {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (rcrit : Finset (ℝ × ℝ))
    (hsub : rcrit ⊆ rxGrid) (lam : ℝ × ℝ → ℝ) (hnonneg : ∀ r ∈ rcrit, 0 ≤ lam r)
    (hsum : 0 < ∑ r ∈ rcrit, lam r) (m : ℝ) (Pstar : PowerDist tx.carrier)
    (hfeas : IsEpigraphFeasible tx rxGrid m Pstar)
    (hle : ∀ P : PowerDist tx.carrier, rxPower P (fBarC tx rcrit lam) ≤ m) :
    IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar ∧
      worstFloorPower tx rxGrid hrx Pstar = m ∧
      m = optimalPowerValue tx rxGrid hrx ∧
      rxPower Pstar (fBarC tx rcrit lam) = m := by
  have hub : ∀ P : PowerDist tx.carrier, worstFloorPower tx rxGrid hrx P ≤ m := fun P ↦ by
    have h1 : (∑ r ∈ rcrit, lam r) * worstFloorPower tx rxGrid hrx P ≤
        ∑ r ∈ rcrit, lam r * rxPower P (floorKernelC tx r) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r hr ↦
        mul_le_mul_of_nonneg_left (worstFloorPower_le tx rxGrid hrx P (hsub hr)) (hnonneg r hr)
    have h2 : ∑ r ∈ rcrit, lam r * rxPower P (floorKernelC tx r) ≤ (∑ r ∈ rcrit, lam r) * m := by
      have hmul := mul_le_mul_of_nonneg_left (hle P) hsum.le
      rwa [rxPower_fBarC, mul_div_cancel₀ _ hsum.ne'] at hmul
    exact le_of_mul_le_mul_left (h1.trans h2) hsum
  have hstar_eq : worstFloorPower tx rxGrid hrx Pstar = m := le_antisymm (hub Pstar)
    ((isEpigraphFeasible_iff_le_worstFloorPower tx rxGrid hrx m Pstar).mp hfeas)
  have hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar := fun P _ ↦
    (hub P).trans_eq hstar_eq.symm
  have hstar_fbar : rxPower Pstar (fBarC tx rcrit lam) = m := by
    refine le_antisymm (hle Pstar) ?_
    have hge : (∑ r ∈ rcrit, lam r) * m ≤
        ∑ r ∈ rcrit, lam r * rxPower Pstar (floorKernelC tx r) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r hr ↦
        mul_le_mul_of_nonneg_left (hfeas r (hsub hr)) (hnonneg r hr)
    rw [rxPower_fBarC, le_div_iff₀ hsum]; linarith
  exact ⟨hmax, hstar_eq, hstar_eq.symm.trans (isMaxOn_worstFloorPower_eq tx rxGrid hrx hmax),
    hstar_fbar⟩

/-! ### Transmit Support and Pointwise Optimality Conditions -/

/-- Support `E(P)` of transmit power distribution `P` embedded in the ceiling plane `ℝ × ℝ`. -/
noncomputable def txSupport {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) : Set (ℝ × ℝ) :=
  Subtype.val '' (P : Measure tx.carrier).support

theorem txSupport_def {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) :
    txSupport tx P = Subtype.val '' (P : Measure tx.carrier).support := by
  rw [txSupport]

theorem txSupport_subset_carrier {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) : txSupport tx P ⊆ tx.carrier := by
  rw [txSupport_def]; exact Subtype.coe_image_subset tx.carrier _

theorem isClosed_txSupport {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) : IsClosed (txSupport tx P) := by
  rw [txSupport_def]
  exact (tx.isClosed_carrier.isClosedEmbedding_subtypeVal).isClosed_iff_image_isClosed.mp
    Measure.isClosed_support

theorem measure_support_eq_one {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) :
    (P : Measure tx.carrier) (P : Measure tx.carrier).support = 1 :=
  (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp Measure.measure_compl_support

theorem measure_txSupport_eq_one {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) :
    (P : Measure tx.carrier) (Subtype.val ⁻¹' txSupport tx P) = 1 := by
  rw [txSupport_def, Subtype.val_injective.preimage_image]; exact measure_support_eq_one tx P

theorem txSupport_smallest_closed {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    (hP : (P : Measure tx.carrier) (Subtype.val ⁻¹' S) = 1) :
    txSupport tx P ⊆ S := by
  have hclosed : IsClosed (Subtype.val ⁻¹' S : Set tx.carrier) :=
    hS.preimage continuous_subtype_val
  have hae : (Subtype.val ⁻¹' S : Set tx.carrier) ∈ ae (P : Measure tx.carrier) := by
    rw [mem_ae_iff]; exact (prob_compl_eq_zero_iff hclosed.measurableSet).mpr hP
  rw [txSupport_def, image_subset_iff]
  exact Measure.support_subset_of_isClosed hclosed hae

theorem mem_txSupport_iff_forall_isOpen {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) {a : ℝ × ℝ} :
    a ∈ txSupport tx P ↔
      ∀ U : Set (ℝ × ℝ), IsOpen U → a ∈ U → 0 < (P : Measure tx.carrier) (Subtype.val ⁻¹' U) := by
  constructor
  · rintro ha U hU haU
    rw [txSupport_def] at ha; rcases ha with ⟨a', ha', rfl⟩
    rw [Measure.support_eq_forall_isOpen, mem_ofPred_eq] at ha'
    exact ha' (Subtype.val ⁻¹' U) haU (hU.preimage continuous_subtype_val)
  · intro hall
    have ha_car : a ∈ tx.carrier := by
      by_contra hnot
      have h0 := hall tx.carrierᶜ tx.isClosed_carrier.isOpen_compl hnot
      have hempty : (Subtype.val ⁻¹' tx.carrierᶜ : Set tx.carrier) = ∅ := by ext x; simp
      rw [hempty, measure_empty] at h0; exact lt_irrefl 0 h0
    rw [txSupport_def]
    refine ⟨⟨a, ha_car⟩, ?_, rfl⟩
    rw [Measure.support_eq_forall_isOpen, mem_ofPred_eq]
    intro V haV hV
    rw [isOpen_induced_iff] at hV; obtain ⟨U, hU, rfl⟩ := hV; exact hall U hU haV

private lemma rxPower_fBarC_le_of_pointwise {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (m : ℝ)
    (hpt : ∀ a ∈ tx.carrier, fBar room rcrit lam a ≤ m) (P : PowerDist tx.carrier) :
    rxPower P (fBarC tx rcrit lam) ≤ m := by
  rw [rxPower_def]
  have hf_int : Integrable (fBarC tx rcrit lam) (P : Measure tx.carrier) :=
    (fBarC tx rcrit lam).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    ∫ x : tx.carrier, fBarC tx rcrit lam x ∂(P : Measure tx.carrier)
        ≤ ∫ _ : tx.carrier, m ∂(P : Measure tx.carrier) :=
      integral_mono hf_int (integrable_const m) fun x ↦ by rw [fBarC_apply]; exact hpt x.1 x.2
    _ = m := by simp

private lemma integral_fBarC_iff_pointwise {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (m : ℝ) (Pstar : PowerDist tx.carrier) :
    ((∀ P : PowerDist tx.carrier, rxPower P (fBarC tx rcrit lam) ≤ m) ∧
      rxPower Pstar (fBarC tx rcrit lam) = m) ↔
      ((∀ a ∈ tx.carrier, fBar room rcrit lam a ≤ m) ∧
        ∀ a ∈ txSupport tx Pstar, fBar room rcrit lam a = m) := by
  constructor
  · rintro ⟨hle, heq⟩
    have hpt : ∀ a ∈ tx.carrier, fBar room rcrit lam a ≤ m := fun a ha ↦ by
      have hdir := hle (diracDist ⟨a, ha⟩)
      rwa [rxPower_diracDist, fBarC_apply] at hdir
    refine ⟨hpt, fun a ha ↦ ?_⟩
    rw [txSupport_def] at ha; obtain ⟨a', ha'_sup, rfl⟩ := ha
    by_contra hne
    have hlt_a' : fBar room rcrit lam a'.1 < m := lt_of_le_of_ne (hpt a'.1 a'.2) hne
    let ε : ℝ := (m - fBar room rcrit lam a'.1) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let V : Set tx.carrier := {x : tx.carrier | fBarC tx rcrit lam x < m - ε}
    have hV_open : IsOpen V := isOpen_lt (fBarC tx rcrit lam).continuous continuous_const
    have ha'_V : a' ∈ V := by
      change fBarC tx rcrit lam a' < m - ε; rw [fBarC_apply]; dsimp only [ε]; linarith
    have hV_pos : 0 < (Pstar : Measure tx.carrier) V := by
      rw [Measure.support_eq_forall_isOpen, mem_ofPred_eq] at ha'_sup
      exact ha'_sup V ha'_V hV_open
    have hV_real_pos : 0 < (Pstar : Measure tx.carrier).real V :=
      ENNReal.toReal_pos hV_pos.ne' (measure_ne_top _ _)
    have hg_int : Integrable (fun x : tx.carrier ↦ m - fBarC tx rcrit lam x)
        (Pstar : Measure tx.carrier) :=
      (continuous_const.sub (fBarC tx rcrit lam).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono : ε * (Pstar : Measure tx.carrier).real V ≤
        ∫ x : tx.carrier, (m - fBarC tx rcrit lam x) ∂(Pstar : Measure tx.carrier) := by
      calc
        ε * (Pstar : Measure tx.carrier).real V
            = ∫ x : tx.carrier, V.indicator (fun _ ↦ ε) x ∂(Pstar : Measure tx.carrier) := by
          rw [integral_indicator_const ε hV_open.measurableSet, smul_eq_mul, mul_comm]
        _ ≤ ∫ x : tx.carrier, (m - fBarC tx rcrit lam x) ∂(Pstar : Measure tx.carrier) := by
          refine integral_mono ((integrable_const ε).indicator hV_open.measurableSet) hg_int
            fun x ↦ ?_
          by_cases hx : x ∈ V
          · rw [indicator_of_mem hx]; have hx_lt : fBarC tx rcrit lam x < m - ε := hx; linarith
          · rw [indicator_of_notMem hx]; have := hpt x.1 x.2; rw [fBarC_apply]; linarith
    have hint_eq :
        ∫ x : tx.carrier, (m - fBarC tx rcrit lam x) ∂(Pstar : Measure tx.carrier) = 0 := by
      have hf_int : Integrable (fBarC tx rcrit lam) (Pstar : Measure tx.carrier) :=
        (fBarC tx rcrit lam).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sub (integrable_const m) hf_int, integral_const, smul_eq_mul, ← rxPower_def,
        heq]
      simp
    have hpos_prod : 0 < ε * (Pstar : Measure tx.carrier).real V := mul_pos hε hV_real_pos
    linarith
  · rintro ⟨hpt, hsup⟩
    refine ⟨rxPower_fBarC_le_of_pointwise tx rcrit lam m hpt, ?_⟩
    rw [rxPower_def]
    have hae : fBarC tx rcrit lam =ᵐ[(Pstar : Measure tx.carrier)] fun _ ↦ m := by
      filter_upwards [Measure.support_mem_ae (μ := (Pstar : Measure tx.carrier))] with x hx
      rw [fBarC_apply]
      exact hsup x.1 (by rw [txSupport_def]; exact ⟨x, hx, rfl⟩)
    rw [integral_congr_ae hae]; simp

theorem cor1_lagrangian_iff {room : CuboidRoom} (tx : TransmitRectangle room)
    (rcrit : Finset (ℝ × ℝ)) (lam : ℝ × ℝ → ℝ) (o m : ℝ) (Pstar : PowerDist tx.carrier)
    (hsum : 0 < ∑ r ∈ rcrit, lam r)
    (hcs : ∀ r ∈ rcrit, lam r ≠ 0 → rxPower Pstar (floorKernelC tx r) = m) :
    IsMaxOn (lagrangianObj tx rcrit lam o) Set.univ Pstar ↔
      (∀ a ∈ tx.carrier, fBar room rcrit lam a ≤ m) ∧
        ∀ a ∈ txSupport tx Pstar, fBar room rcrit lam a = m :=
  (prop1_lagrangian_iff tx rcrit lam o m Pstar hsum hcs).trans
    (integral_fBarC_iff_pointwise tx rcrit lam m Pstar)

theorem cor1_necessity_of_optimal {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (Pstar : PowerDist tx.carrier)
    (hmax : IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar) :
    ∃ lam : ℝ × ℝ → ℝ,
      (∀ r, 0 ≤ lam r) ∧
        (∀ r ∉ criticalSet tx rxGrid hrx Pstar, lam r = 0) ∧
        (∑ r ∈ criticalSet tx rxGrid hrx Pstar, lam r = 1) ∧
        (∀ a ∈ tx.carrier,
          fBar room (criticalSet tx rxGrid hrx Pstar) lam a ≤ optimalPowerValue tx rxGrid hrx) ∧
        ∀ a ∈ txSupport tx Pstar,
          fBar room (criticalSet tx rxGrid hrx Pstar) lam a =
            optimalPowerValue tx rxGrid hrx := by
  obtain ⟨lam, hnonneg, hout, hsum, hle, heq⟩ :=
    prop1_necessity_of_optimal tx rxGrid hrx Pstar hmax
  have hpt := (integral_fBarC_iff_pointwise tx (criticalSet tx rxGrid hrx Pstar) lam
    (optimalPowerValue tx rxGrid hrx) Pstar).mp ⟨hle, heq⟩
  exact ⟨lam, hnonneg, hout, hsum, hpt.1, hpt.2⟩

theorem cor1_sufficiency_of_feasible {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty) (rcrit : Finset (ℝ × ℝ))
    (hsub : rcrit ⊆ rxGrid) (lam : ℝ × ℝ → ℝ) (hnonneg : ∀ r ∈ rcrit, 0 ≤ lam r)
    (hsum : 0 < ∑ r ∈ rcrit, lam r) (m : ℝ) (Pstar : PowerDist tx.carrier)
    (hfeas : IsEpigraphFeasible tx rxGrid m Pstar)
    (hle : ∀ a ∈ tx.carrier, fBar room rcrit lam a ≤ m) :
    IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar ∧
      worstFloorPower tx rxGrid hrx Pstar = m ∧
      m = optimalPowerValue tx rxGrid hrx ∧
      ∀ a ∈ txSupport tx Pstar, fBar room rcrit lam a = m := by
  have hP := rxPower_fBarC_le_of_pointwise tx rcrit lam m hle
  obtain ⟨hmax, hstar_eq, hm_opt, heq⟩ :=
    prop1_sufficiency_of_feasible tx rxGrid hrx rcrit hsub lam hnonneg hsum m Pstar hfeas hP
  have hpt := (integral_fBarC_iff_pointwise tx rcrit lam m Pstar).mp ⟨hP, heq⟩
  exact ⟨hmax, hstar_eq, hm_opt, hpt.2⟩

/-! ### Reflection Symmetry of Optimal Power Distributions -/

/-- Reflection `(a_x, a_z) ↦ (-a_x, a_z)` across the `z`-axis on the transmit aperture. -/
def reflectX {room : CuboidRoom} (tx : TransmitRectangle room) (a : tx.carrier) : tx.carrier :=
  ⟨(-a.1.1, a.1.2), by
    have ha := a.2; rw [TransmitRectangle.mem_carrier] at ha ⊢
    exact ⟨⟨by linarith [ha.1.2], by linarith [ha.1.1]⟩, ha.2⟩⟩

@[simp]
theorem reflectX_apply {room : CuboidRoom} (tx : TransmitRectangle room) (a : tx.carrier) :
    (reflectX tx a).1 = (-a.1.1, a.1.2) := by
  rw [reflectX]

/-- Reflection `(a_x, a_z) ↦ (a_x, -a_z)` across the `x`-axis on the transmit aperture. -/
def reflectZ {room : CuboidRoom} (tx : TransmitRectangle room) (a : tx.carrier) : tx.carrier :=
  ⟨(a.1.1, -a.1.2), by
    have ha := a.2; rw [TransmitRectangle.mem_carrier] at ha ⊢
    exact ⟨ha.1, ⟨by linarith [ha.2.2], by linarith [ha.2.1]⟩⟩⟩

@[simp]
theorem reflectZ_apply {room : CuboidRoom} (tx : TransmitRectangle room) (a : tx.carrier) :
    (reflectZ tx a).1 = (a.1.1, -a.1.2) := by
  rw [reflectZ]

private lemma continuous_reflectX {room : CuboidRoom} (tx : TransmitRectangle room) :
    Continuous (reflectX tx) :=
  Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).neg.prodMk
    (continuous_snd.comp continuous_subtype_val)) _

private lemma continuous_reflectZ {room : CuboidRoom} (tx : TransmitRectangle room) :
    Continuous (reflectZ tx) :=
  Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg) _

private lemma map_convexComb {K : Type*} [MeasurableSpace K] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (P Q : PowerDist K) {f : K → K} (hf : Measurable f) :
    (convexComb t ht0 ht1 P Q).map f = convexComb t ht0 ht1 (P.map f) (Q.map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_convexComb, toMeasure_convexComb,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable]

private lemma convexComb_half_comm {K : Type*} [MeasurableSpace K] (P Q : PowerDist K) :
    convexComb (1 / 2) (by norm_num) (by norm_num) P Q =
      convexComb (1 / 2) (by norm_num) (by norm_num) Q P := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_convexComb, toMeasure_convexComb]; norm_num [add_comm]

private lemma map_map_eq {K : Type*} [MeasurableSpace K] (P : PowerDist K) {f g : K → K}
    (hf : Measurable f) (hg : Measurable g) : (P.map f).map g = P.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

private lemma map_id_eq {K : Type*} [MeasurableSpace K] (P : PowerDist K) : P.map id = P := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]

private lemma rxPower_map_reflectX {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) (r : ℝ × ℝ) :
    rxPower (P.map (reflectX tx)) (floorKernelC tx r) =
      rxPower P (floorKernelC tx (-r.1, r.2)) := by
  rw [rxPower_def, rxPower_def, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_reflectX tx).measurable.aemeasurable
      (floorKernelC tx r).continuous.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only; rw [floorKernelC_apply, floorKernelC_apply, floorKernel_def, floorKernel_def,
    reflectX_apply]
  congr 1; ring

private lemma rxPower_map_reflectZ {room : CuboidRoom} (tx : TransmitRectangle room)
    (P : PowerDist tx.carrier) (r : ℝ × ℝ) :
    rxPower (P.map (reflectZ tx)) (floorKernelC tx r) =
      rxPower P (floorKernelC tx (r.1, -r.2)) := by
  rw [rxPower_def, rxPower_def, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_reflectZ tx).measurable.aemeasurable
      (floorKernelC tx r).continuous.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only; rw [floorKernelC_apply, floorKernelC_apply, floorKernel_def, floorKernel_def,
    reflectZ_apply]
  congr 1; ring

theorem exists_symmetric_optimal_power_dist {room : CuboidRoom} (tx : TransmitRectangle room)
    (rxGrid : Finset (ℝ × ℝ)) (hrx : rxGrid.Nonempty)
    (hrx_x : ∀ r ∈ rxGrid, (-r.1, r.2) ∈ rxGrid)
    (hrx_z : ∀ r ∈ rxGrid, (r.1, -r.2) ∈ rxGrid) :
    ∃ Pstar : PowerDist tx.carrier,
      IsMaxOn (worstFloorPower tx rxGrid hrx) Set.univ Pstar ∧
        worstFloorPower tx rxGrid hrx Pstar = optimalPowerValue tx rxGrid hrx ∧
        Pstar.map (reflectX tx) = Pstar ∧
        Pstar.map (reflectZ tx) = Pstar := by
  obtain ⟨P₀, _, hval₀⟩ := exists_optimal_power_dist tx rxGrid hrx
  let Px := convexComb (1 / 2) (by norm_num) (by norm_num) P₀ (P₀.map (reflectX tx))
  let Pstar := convexComb (1 / 2) (by norm_num) (by norm_num) Px (Px.map (reflectZ tx))
  have hx_meas : Measurable (reflectX tx) := (continuous_reflectX tx).measurable
  have hz_meas : Measurable (reflectZ tx) := (continuous_reflectZ tx).measurable
  have hxx : reflectX tx ∘ reflectX tx = id := by ext a <;> simp
  have hzz : reflectZ tx ∘ reflectZ tx = id := by ext a <;> simp
  have hzx : reflectZ tx ∘ reflectX tx = reflectX tx ∘ reflectZ tx := by ext a <;> simp
  have hPx_inv : Px.map (reflectX tx) = Px := by
    dsimp only [Px]
    rw [map_convexComb _ _ _ _ _ hx_meas, map_map_eq _ hx_meas hx_meas, hxx, map_id_eq,
      convexComb_half_comm]
  have hPstar_x : Pstar.map (reflectX tx) = Pstar := by
    dsimp only [Pstar]
    rw [map_convexComb _ _ _ _ _ hx_meas, hPx_inv, map_map_eq _ hz_meas hx_meas, ← hzx,
      ← map_map_eq _ hx_meas hz_meas, hPx_inv]
  have hPstar_z : Pstar.map (reflectZ tx) = Pstar := by
    dsimp only [Pstar]
    rw [map_convexComb _ _ _ _ _ hz_meas, map_map_eq _ hz_meas hz_meas, hzz, map_id_eq,
      convexComb_half_comm]
  have hPx_ge : ∀ r ∈ rxGrid, optimalPowerValue tx rxGrid hrx ≤ rxPower Px (floorKernelC tx r) :=
    fun r hr ↦ by
      dsimp only [Px]; rw [rxPower_convexComb, rxPower_map_reflectX]
      have h1 : optimalPowerValue tx rxGrid hrx ≤ rxPower P₀ (floorKernelC tx r) := by
        rw [← hval₀]; exact worstFloorPower_le tx rxGrid hrx P₀ hr
      have h2 : optimalPowerValue tx rxGrid hrx ≤ rxPower P₀ (floorKernelC tx (-r.1, r.2)) := by
        rw [← hval₀]; exact worstFloorPower_le tx rxGrid hrx P₀ (hrx_x r hr)
      linarith
  have hPstar_ge : optimalPowerValue tx rxGrid hrx ≤ worstFloorPower tx rxGrid hrx Pstar := by
    rw [le_worstFloorPower_iff]
    intro r hr
    dsimp only [Pstar]; rw [rxPower_convexComb, rxPower_map_reflectZ]
    have h1 := hPx_ge r hr
    have h2 := hPx_ge (r.1, -r.2) (hrx_z r hr)
    linarith
  have hPstar_eq :=
    le_antisymm (worstFloorPower_le_optimalPowerValue tx rxGrid hrx Pstar) hPstar_ge
  exact ⟨Pstar, fun P _ ↦ (worstFloorPower_le_optimalPowerValue tx rxGrid hrx P).trans_eq
    hPstar_eq.symm, hPstar_eq, hPstar_x, hPstar_z⟩

end Papers.arxiv_2307_02076
