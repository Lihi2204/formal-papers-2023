/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15375.CornerBalanceMesh
public import Papers.arxiv_2308_15375.MomentHierarchy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fleck–Cummings Parameters, ROM Saturation Bounds, and Radiation Wavefront Diagnostics

Formalization in Lean with standard Lean axioms of the numerical test-problem laws, discrete
space-time
error norms, single-outer-iteration saturation bounds, right-boundary wavefront averages, radiation
breakout time, and multigroup spectral energy density diagnostics from Joseph M. Coale and Dmitriy
Y. Anistratov, *A Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment
Equations and POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation*
(`arXiv:2308.15375v1`, Section 9, lines 1394–1671, and Section 5, lines 841–843):

1. **Fleck–Cummings Heat Capacity, 17-Group Grid & 2D Mesh**: material heat capacity
   `fleckCummingsHeatCapacity` ($c_v = 0.5917 a_R (T^{\mathrm{in}})^3$), derivative and strict
   temperature monotonicity of `fleckCummingsEnergy`, group midpoints `groupMidpointFreq`, strict
   opacity anti-monotonicity and `planckGroup` partition additivity on general grids and on the
   exact 17-group Fleck–Cummings frequency grid `fcFreqGrid` (Table 1), plus the well-formed
   $10 \times 10$ rectangular SCB mesh `fcTestMesh` ($\Delta x = \Delta y = 0.6\,\mathrm{cm}$).
2. **Relative Spatial 2-Norm Error & Single-Iteration Saturation Decomposition**: discrete relative
   Euclidean error `relEuclideanError` ($\vartheta(X) = \|X_{\mathrm{FOM}} - X_{\mathrm{ROM}}\|_2 /
   \|X_{\mathrm{FOM}}\|_2$) and array wrapper `relPiL2Error`, faithfulness and scale invariance, and
   upper and reverse-triangle lower bounds decomposing model $(\infty \mid 1)$ and $(1 \mid 1)$
   errors against the fully converged FOM via the single-sweep FOM floor.
3. **Right-Boundary Wavefront Averages & Radiation Breakout Time**: planar map `planarPoint3D`, unit
   normal `unitDir3DX`, boundary-averaged flux `rightBoundaryAvgFlux` ($\bar{F}_R$), energy density
   `rightBoundaryAvgEnergy` ($\bar{E}_R$), and material temperature `rightBoundaryAvgTemp`
   ($\bar{T}_R$), relative boundary energy error `relRightBoundaryAvgEnergyError` and its
   triangle-inequality saturation bound `relRightBoundaryAvgEnergyError_le_saturation_add`, vacuum
   Miften–Larsen outflow identity, uniform-to-average perturbation bounds, and
   `radiationBreakoutTime` with attainment, exact threshold crossing, strict interiority, and
   threshold monotonicity.
4. **Group Spectral Energy Density & Temporal $L^2$ Norm**: bandwidth-averaged spectral energy
   density `groupSpectralEnergyDensity` ($\bar{E}_g = E_g / (\nu_g - \nu_{g-1})$), exact quadrature
   recovery of `totalRadEnergy`, temporal $L^2$ norm `temporalL2Norm` ($\|\cdot\|_2^t$) and relative
   error `relTemporalL2Error`, faithfulness on continuous trajectories, Cauchy–Schwarz and Minkowski
   inequalities, and bandwidth scale invariance.
5. **Intended-Domain Wavefront & Breakout Witness**: explicit two-group (`G = 2`) radiative transfer
   wavefront on the $6\,\mathrm{cm} \times 6\,\mathrm{cm}$, $t \in [0, 3]$ Fleck–Cummings geometry
   satisfying the BTE, MEB, and two-stage LOQD hierarchy with strictly increasing boundary
   diagnostics and strictly interior breakout time.

## Main declarations

- Fleck–Cummings parameters, 17-group frequency partition & 2D spatial mesh:
  `Papers.arxiv_2308_15375.fleckCummingsHeatCapacity`,
  `Papers.arxiv_2308_15375.fleckCummingsHeatCapacity_pos`,
  `Papers.arxiv_2308_15375.fleckCummingsHeatCapacity_strictMono_temp`,
  `Papers.arxiv_2308_15375.deriv_fleckCummingsEnergy_heatCapacity`,
  `Papers.arxiv_2308_15375.groupMidpointFreq`,
  `Papers.arxiv_2308_15375.fleckCummingsOpacity_group_strictAnti`,
  `Papers.arxiv_2308_15375.fleckCummingsOpacity_group_upper_strictAnti`,
  `Papers.arxiv_2308_15375.planckGroup_partition_pos`,
  `Papers.arxiv_2308_15375.sum_fin_planckGroup_eq`,
  `Papers.arxiv_2308_15375.fcFreqGrid`, `Papers.arxiv_2308_15375.strictMono_fcFreqGrid`,
  `Papers.arxiv_2308_15375.fcFreqGrid_nonneg`,
  `Papers.arxiv_2308_15375.fleckCummingsOpacity_fcFreqGrid_strictAnti`,
  `Papers.arxiv_2308_15375.sum_fin_planckGroup_fcFreqGrid`,
  `Papers.arxiv_2308_15375.fcTestMesh`, `Papers.arxiv_2308_15375.isWellFormed_fcTestMesh`,
  `Papers.arxiv_2308_15375.cellArea_fcTestMesh`.
- Relative spatial 2-norm error & single-iteration saturation:
  `Papers.arxiv_2308_15375.relEuclideanError`, `Papers.arxiv_2308_15375.relPiL2Error`,
  `Papers.arxiv_2308_15375.relEuclideanError_eq_zero_iff`,
  `Papers.arxiv_2308_15375.relEuclideanError_smul`,
  `Papers.arxiv_2308_15375.relEuclideanError_le_saturation_add`,
  `Papers.arxiv_2308_15375.saturation_sub_le_relEuclideanError`,
  `Papers.arxiv_2308_15375.abs_relEuclideanError_sub_saturation_le`.
- Right-boundary averages & radiation breakout time: `Papers.arxiv_2308_15375.planarPoint3D`,
  `Papers.arxiv_2308_15375.unitDir3DX`, `Papers.arxiv_2308_15375.rightBoundaryAvgFlux`,
  `Papers.arxiv_2308_15375.rightBoundaryAvgEnergy`,
  `Papers.arxiv_2308_15375.rightBoundaryAvgTemp`,
  `Papers.arxiv_2308_15375.relRightBoundaryAvgEnergyError`,
  `Papers.arxiv_2308_15375.relRightBoundaryAvgEnergyError_nonneg`,
  `Papers.arxiv_2308_15375.relRightBoundaryAvgEnergyError_self`,
  `Papers.arxiv_2308_15375.relRightBoundaryAvgEnergyError_le_saturation_add`,
  `Papers.arxiv_2308_15375.rightBoundaryAvgFlux_eq_miftenLarsen_vacuum`,
  `Papers.arxiv_2308_15375.abs_rightBoundaryAvgEnergy_sub_le`,
  `Papers.arxiv_2308_15375.radiationBreakoutTime`,
  `Papers.arxiv_2308_15375.radiationBreakoutTime_mem_and_attains`,
  `Papers.arxiv_2308_15375.radiationBreakoutTime_mono_threshold`.
- Spectral energy density, temporal $L^2$ norm & wavefront witness:
  `Papers.arxiv_2308_15375.groupSpectralEnergyDensity`,
  `Papers.arxiv_2308_15375.sum_bandwidth_mul_groupSpectralEnergyDensity`,
  `Papers.arxiv_2308_15375.temporalL2Norm`, `Papers.arxiv_2308_15375.relTemporalL2Error`,
  `Papers.arxiv_2308_15375.temporalL2Norm_eq_zero_iff_of_continuousOn`,
  `Papers.arxiv_2308_15375.abs_integral_mul_le_temporalL2Norm_mul`,
  `Papers.arxiv_2308_15375.temporalL2Norm_add_le_of_continuousOn`,
  `Papers.arxiv_2308_15375.relTemporalL2Error_groupSpectralEnergyDensity`,
  `Papers.arxiv_2308_15375.exists_nontrivial_wavefront_diagnostics_witness`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 5 (lines 841–843) and Section 9.1 (lines 1398–1468): `fleckCummingsHeatCapacity`,
    `deriv_fleckCummingsEnergy_heatCapacity`, `groupMidpointFreq`,
    `fleckCummingsOpacity_group_strictAnti`, `planckGroup_partition_pos`, `sum_fin_planckGroup_eq`,
    `fcFreqGrid`, `strictMono_fcFreqGrid`, `fcFreqGrid_nonneg`,
    `fleckCummingsOpacity_fcFreqGrid_strictAnti`, `sum_fin_planckGroup_fcFreqGrid`,
    `fcTestMesh`, `isWellFormed_fcTestMesh`, `cellArea_fcTestMesh`.
  - Sections 9.3–9.4 (lines 1535–1597): `relEuclideanError`, `relPiL2Error`,
    `relEuclideanError_le_saturation_add`, `saturation_sub_le_relEuclideanError`,
    `abs_relEuclideanError_sub_saturation_le`.
  - Section 9.5 (lines 1602–1671, lines 1615 and 1661): `planarPoint3D`, `unitDir3DX`,
    `rightBoundaryAvgFlux`, `rightBoundaryAvgEnergy`, `rightBoundaryAvgTemp`,
    `relRightBoundaryAvgEnergyError`, `relRightBoundaryAvgEnergyError_le_saturation_add`,
    `rightBoundaryAvgFlux_eq_miftenLarsen_vacuum`, `radiationBreakoutTime`,
    `radiationBreakoutTime_mem_and_attains`, `groupSpectralEnergyDensity`,
    `sum_bandwidth_mul_groupSpectralEnergyDensity`, `temporalL2Norm`, `relTemporalL2Error`,
    `relTemporalL2Error_groupSpectralEnergyDensity`,
    `exists_nontrivial_wavefront_diagnostics_witness`.

## Source notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Interval

/-! ### 1. Fleck–Cummings heat capacity and multigroup frequency partition laws -/

section FleckCummingsPartition

/-- Fleck–Cummings material heat capacity `c_v = 0.5917 * a_R * (T^{in})³` (Section 9.1). -/
def fleckCummingsHeatCapacity (aR Tin : ℝ) : ℝ := (5917 / 10000 : ℝ) * aR * Tin ^ 3

/-- Unfolding lemma for `fleckCummingsHeatCapacity`. -/
theorem fleckCummingsHeatCapacity_def (aR Tin : ℝ) :
    fleckCummingsHeatCapacity aR Tin = (5917 / 10000 : ℝ) * aR * Tin ^ 3 := by rfl
@[simp, grind =] theorem fleckCummingsHeatCapacity_zero_right (aR : ℝ) :
    fleckCummingsHeatCapacity aR 0 = 0 := by simp [fleckCummingsHeatCapacity_def]
@[simp, grind =] theorem fleckCummingsHeatCapacity_zero_left (Tin : ℝ) :
    fleckCummingsHeatCapacity 0 Tin = 0 := by simp [fleckCummingsHeatCapacity_def]

/-- Nonnegativity of `fleckCummingsHeatCapacity` for `0 ≤ aR` and `0 ≤ Tin`. -/
theorem fleckCummingsHeatCapacity_nonneg {aR Tin : ℝ} (haR : 0 ≤ aR) (hTin : 0 ≤ Tin) :
    0 ≤ fleckCummingsHeatCapacity aR Tin := by rw [fleckCummingsHeatCapacity_def]; positivity

/-- Strict positivity of `fleckCummingsHeatCapacity` for `0 < aR` and `0 < Tin`. -/
theorem fleckCummingsHeatCapacity_pos {aR Tin : ℝ} (haR : 0 < aR) (hTin : 0 < Tin) :
    0 < fleckCummingsHeatCapacity aR Tin := by rw [fleckCummingsHeatCapacity_def]; positivity

/-- Strict monotonicity of `fleckCummingsHeatCapacity` in `Tin` on `[0, ∞)` when `0 < aR`. -/
theorem fleckCummingsHeatCapacity_strictMono_temp {aR Tin₁ Tin₂ : ℝ}
    (haR : 0 < aR) (hTin₁ : 0 ≤ Tin₁) (hTin : Tin₁ < Tin₂) :
    fleckCummingsHeatCapacity aR Tin₁ < fleckCummingsHeatCapacity aR Tin₂ := by
  rw [fleckCummingsHeatCapacity_def, fleckCummingsHeatCapacity_def]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hTin hTin₁ (by norm_num)) (by positivity)

/-- Exact derivative identity `dε/dT = c_v` for Fleck–Cummings material energy density. -/
theorem deriv_fleckCummingsEnergy_heatCapacity (aR Tin T : ℝ) :
    deriv (fleckCummingsEnergy (fleckCummingsHeatCapacity aR Tin)) T =
      fleckCummingsHeatCapacity aR Tin :=
  deriv_fleckCummingsEnergy (fleckCummingsHeatCapacity aR Tin) T

/-- Strict monotonicity of `T ↦ fleckCummingsEnergy (fleckCummingsHeatCapacity aR Tin) T`. -/
theorem fleckCummingsEnergy_heatCapacity_strictMono {aR Tin : ℝ} (haR : 0 < aR) (hTin : 0 < Tin) :
    StrictMono (fleckCummingsEnergy (fleckCummingsHeatCapacity aR Tin)) := fun _ _ hlt ↦ by
  rw [fleckCummingsEnergy_def, fleckCummingsEnergy_def]
  exact mul_lt_mul_of_pos_left hlt (fleckCummingsHeatCapacity_pos haR hTin)

/-- Midpoint photon frequency `(ν_{g-1} + ν_g) / 2` of group `g` (Section 9.1 Table 1). -/
def groupMidpointFreq {G : ℕ} (ν : Fin (G + 1) → ℝ) (g : Fin G) : ℝ :=
  (ν g.castSucc + ν g.succ) / 2

/-- Unfolding lemma for `groupMidpointFreq`. -/
theorem groupMidpointFreq_def {G : ℕ} (ν : Fin (G + 1) → ℝ) (g : Fin G) :
    groupMidpointFreq ν g = (ν g.castSucc + ν g.succ) / 2 := by rfl
@[simp, grind =] theorem groupMidpointFreq_apply {G : ℕ} (ν : Fin (G + 1) → ℝ) (g : Fin G) :
    groupMidpointFreq ν g = (ν g.castSucc + ν g.succ) / 2 := by rfl

/-- Each group midpoint frequency lies strictly inside `(ν_{g-1}, ν_g)` when `StrictMono ν`. -/
theorem groupMidpointFreq_mem_Ioo {G : ℕ} {ν : Fin (G + 1) → ℝ} (hν : StrictMono ν) (g : Fin G) :
    groupMidpointFreq ν g ∈ Set.Ioo (ν g.castSucc) (ν g.succ) := by
  have hlt := hν (Fin.castSucc_lt_succ (i := g))
  rw [groupMidpointFreq_def, Set.mem_Ioo]; constructor <;> linarith

/-- Strict monotonicity of `groupMidpointFreq ν` across groups when `StrictMono ν`. -/
theorem groupMidpointFreq_strictMono {G : ℕ} {ν : Fin (G + 1) → ℝ} (hν : StrictMono ν) :
    StrictMono (groupMidpointFreq ν) := fun _ _ hg ↦ by
  have h1 := hν (Fin.castSucc_lt_castSucc_iff.mpr hg)
  have h2 := hν (Fin.succ_lt_succ_iff.mpr hg)
  rw [groupMidpointFreq_def, groupMidpointFreq_def]; linarith

/-- Strict decrease of Fleck–Cummings opacities across upper group boundaries `ν g.succ`. -/
theorem fleckCummingsOpacity_group_upper_strictAnti {G : ℕ} {ν : Fin (G + 1) → ℝ} {T : ℝ}
    (hν0 : 0 ≤ ν 0) (hν : StrictMono ν) (hT : 0 < T) {g₁ g₂ : Fin G} (hg : g₁ < g₂) :
    fleckCummingsOpacity (ν g₂.succ) T < fleckCummingsOpacity (ν g₁.succ) T :=
  fleckCummingsOpacity_strictAnti_freq hT (hν0.trans_lt (hν (Fin.succ_pos g₁)))
    (hν (Fin.succ_lt_succ_iff.mpr hg))

/-- **High- vs Low-Frequency Group Opacity Law** (Section 5, lines 841–843; Section 9.1, Fig. 4):
higher-frequency groups have strictly smaller Fleck–Cummings opacity at group midpoints than
lower-frequency groups across any strictly increasing partition `ν` with `0 ≤ ν 0` and `0 < T`. -/
theorem fleckCummingsOpacity_group_strictAnti {G : ℕ} {ν : Fin (G + 1) → ℝ} {T : ℝ}
    (hν0 : 0 ≤ ν 0) (hν : StrictMono ν) (hT : 0 < T) {g₁ g₂ : Fin G} (hg : g₁ < g₂) :
    fleckCummingsOpacity (groupMidpointFreq ν g₂) T <
      fleckCummingsOpacity (groupMidpointFreq ν g₁) T := by
  have h0_le : ν 0 ≤ ν g₁.castSucc := if h : (0 : Fin (G + 1)) = g₁.castSucc then h ▸ le_rfl
    else (hν (lt_of_le_of_ne (Fin.zero_le _) h)).le
  exact fleckCummingsOpacity_strictAnti_freq hT
    ((hν0.trans h0_le).trans_lt (groupMidpointFreq_mem_Ioo hν g₁).1)
    (groupMidpointFreq_strictMono hν hg)

/-- Within each frequency group `(ν_{g-1}, ν_g)` with `0 < ν 0`, `fleckCummingsOpacity ν' T` is
strictly bracketed between the upper-boundary opacity and the lower-boundary opacity. -/
theorem fleckCummingsOpacity_group_bounds {G : ℕ} {ν : Fin (G + 1) → ℝ} {T ν' : ℝ}
    (hν0 : 0 < ν 0) (hν : StrictMono ν) (hT : 0 < T) (g : Fin G)
    (hν' : ν' ∈ Set.Ioo (ν g.castSucc) (ν g.succ)) :
    fleckCummingsOpacity (ν g.succ) T < fleckCummingsOpacity ν' T ∧
      fleckCummingsOpacity ν' T < fleckCummingsOpacity (ν g.castSucc) T := by
  have hlo_pos : 0 < ν g.castSucc := if h : (0 : Fin (G + 1)) = g.castSucc then h ▸ hν0
    else hν0.trans (hν (lt_of_le_of_ne (Fin.zero_le _) h))
  exact ⟨fleckCummingsOpacity_strictAnti_freq hT (hlo_pos.trans hν'.1) hν'.2,
    fleckCummingsOpacity_strictAnti_freq hT hlo_pos hν'.1⟩

/-- Strict positivity of every `planckGroup h c kB (ν g.castSucc) (ν g.succ) T` across a strictly
increasing frequency partition with `0 ≤ ν 0`. -/
theorem planckGroup_partition_pos {G : ℕ} {h c kB T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T)
    {ν : Fin (G + 1) → ℝ} (hν0 : 0 ≤ ν 0) (hν : StrictMono ν) (g : Fin G) :
    0 < planckGroup h c kB (ν g.castSucc) (ν g.succ) T := by
  have hlo : 0 ≤ ν g.castSucc := if h0 : (0 : Fin (G + 1)) = g.castSucc then h0 ▸ hν0
    else hν0.trans (hν (lt_of_le_of_ne (Fin.zero_le _) h0)).le
  exact planckGroup_pos hh hc hkB hT hlo (hν Fin.castSucc_lt_succ)

/-- Telescoping partition sum of `planckGroup` indexed over `Fin G` for `Monotone ν`. -/
theorem sum_fin_planckGroup_eq {G : ℕ} {h c kB T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T)
    {ν : Fin (G + 1) → ℝ} (hν0 : 0 ≤ ν 0) (hν : Monotone ν) :
    ∑ g : Fin G, planckGroup h c kB (ν g.castSucc) (ν g.succ) T =
      planckGroup h c kB (ν 0) (ν (Fin.last G)) T := by
  let νNat : ℕ → ℝ := fun k ↦ if hk : k < G + 1 then ν ⟨k, hk⟩ else ν (Fin.last G)
  have h0 : 0 ≤ νNat 0 := by simp only [νNat, Nat.zero_lt_succ, ↓reduceDIte]; exact hν0
  have hmono : ∀ g, g < G → νNat g ≤ νNat (g + 1) := fun g hg ↦ by
    simp only [νNat, Nat.lt_succ_of_lt hg, Nat.succ_lt_succ hg, ↓reduceDIte]
    exact hν (Fin.mk_le_mk.mpr (Nat.le_succ g))
  have hlhs : (∑ g : Fin G, planckGroup h c kB (ν g.castSucc) (ν g.succ) T) =
      ∑ g ∈ Finset.range G, planckGroup h c kB (νNat g) (νNat (g + 1)) T := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [νNat, Nat.lt_succ_of_lt g.isLt, Nat.succ_lt_succ g.isLt, ↓reduceDIte]; rfl
  have hrhs : planckGroup h c kB (νNat 0) (νNat G) T =
      planckGroup h c kB (ν 0) (ν (Fin.last G)) T := by
    simp only [νNat, Nat.zero_lt_succ, Nat.lt_succ_self G, ↓reduceDIte]; rfl
  exact hlhs.trans ((sum_planckGroup_eq hh hc hkB hT G νNat h0 hmono).trans hrhs)

/-- Exact 17-group photon frequency boundaries `ν_0, ν_1, ..., ν_{17}` in KeV from Section 9.1,
Table 1, with `ν_0 = 0` and `ν_{17} = 10^7`. -/
def fcFreqGrid : Fin 18 → ℝ :=
  ![0, 7075 / 10000, 1415 / 1000, 2123 / 1000, 2830 / 1000, 3538 / 1000,
    4245 / 1000, 5129 / 1000, 6014 / 1000, 6898 / 1000, 7783 / 1000, 8667 / 1000,
    9551 / 1000, 1044 / 100, 1132 / 100, 1220 / 100, 1309 / 100, 10000000]

/-- Unfolding lemma for `fcFreqGrid`. -/
theorem fcFreqGrid_def : fcFreqGrid =
    ![0, 7075 / 10000, 1415 / 1000, 2123 / 1000, 2830 / 1000, 3538 / 1000,
      4245 / 1000, 5129 / 1000, 6014 / 1000, 6898 / 1000, 7783 / 1000, 8667 / 1000,
      9551 / 1000, 1044 / 100, 1132 / 100, 1220 / 100, 1309 / 100, 10000000] := by rfl

/-- Strict monotonicity of the 17-group Fleck–Cummings frequency grid `fcFreqGrid`. -/
theorem strictMono_fcFreqGrid : StrictMono fcFreqGrid := by
  refine Fin.strictMono_iff_lt_succ.mpr fun g ↦ ?_
  rw [fcFreqGrid_def]
  fin_cases g <;>
    simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ] <;>
    norm_num

/-- Nonnegativity of all 18 boundaries in `fcFreqGrid`. -/
theorem fcFreqGrid_nonneg : ∀ j : Fin 18, 0 ≤ fcFreqGrid j := fun j ↦ by
  have h0 : fcFreqGrid 0 = 0 := by simp only [fcFreqGrid_def, Matrix.cons_val_zero]
  rcases eq_or_ne j 0 with rfl | hj
  · exact h0.le
  · exact h0.le.trans (strictMono_fcFreqGrid (Fin.pos_iff_ne_zero.mpr hj)).le

/-- Strict decrease of Fleck–Cummings midpoint opacities across the 17-group grid `fcFreqGrid`. -/
theorem fleckCummingsOpacity_fcFreqGrid_strictAnti {T : ℝ} (hT : 0 < T) :
    StrictAnti (fun g : Fin 17 ↦ fleckCummingsOpacity (groupMidpointFreq fcFreqGrid g) T) :=
  fun _ _ hg ↦ fleckCummingsOpacity_group_strictAnti (fcFreqGrid_nonneg 0)
    strictMono_fcFreqGrid hT hg

/-- Exact telescoping partition sum of `planckGroup` across the 17-group grid `fcFreqGrid`. -/
theorem sum_fin_planckGroup_fcFreqGrid {h c kB T : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hkB : 0 < kB) (hT : 0 < T) :
    ∑ g : Fin 17, planckGroup h c kB (fcFreqGrid g.castSucc) (fcFreqGrid g.succ) T =
      planckGroup h c kB (fcFreqGrid 0) (fcFreqGrid 17) T :=
  sum_fin_planckGroup_eq hh hc hkB hT (fcFreqGrid_nonneg 0) strictMono_fcFreqGrid.monotone

/-- Uniform `10 × 10` rectangular SCB spatial mesh (`X = 100` cells with `Δx = Δy = 0.6 cm` on
the `6 cm × 6 cm` slab) for the 2D Fleck–Cummings test problem (Section 9.1, line 1467). -/
def fcTestMesh : CornerCellMesh (10 * 10) 4 :=
  rectCornerCellMesh 10 10 (6 / 10) (6 / 10)

/-- Unfolding lemma for `fcTestMesh`. -/
theorem fcTestMesh_def : fcTestMesh = rectCornerCellMesh 10 10 (6 / 10) (6 / 10) := by rfl

/-- Geometric well-formedness of the `10 × 10` Fleck–Cummings spatial mesh `fcTestMesh`. -/
theorem isWellFormed_fcTestMesh : fcTestMesh.IsWellFormed :=
  isWellFormed_rectCornerCellMesh 10 10 (by norm_num) (by norm_num)

/-- Inter-cell interface conformity of the `10 × 10` Fleck–Cummings spatial mesh `fcTestMesh`. -/
theorem hasConformingInterfaces_fcTestMesh : fcTestMesh.HasConformingInterfaces :=
  hasConformingInterfaces_rectCornerCellMesh 10 10 (6 / 10) (6 / 10)

/-- Every cell of `fcTestMesh` has area `Δx · Δy = 0.36 cm² = 9 / 25`. -/
theorem cellArea_fcTestMesh (i : Fin (10 * 10)) : fcTestMesh.cellArea i = 9 / 25 := by
  rw [fcTestMesh_def, rectCornerCellMesh_cellArea]; norm_num

end FleckCummingsPartition

/-! ### 2. Relative spatial 2-norm error `ϑ(X)` and single-iteration saturation bounds -/

section RelativeEuclideanError

variable {ι : Type*} [Fintype ι]

/-- Relative discrete Euclidean 2-norm error `ϑ(X) = ‖xFOM - xROM‖₂ / ‖xFOM‖₂` (Section 9.3). -/
def relEuclideanError (xFOM xROM : EuclideanSpace ℝ ι) : ℝ := ‖xFOM - xROM‖ / ‖xFOM‖

/-- Unfolding lemma for `relEuclideanError`. -/
theorem relEuclideanError_def (xFOM xROM : EuclideanSpace ℝ ι) :
    relEuclideanError xFOM xROM = ‖xFOM - xROM‖ / ‖xFOM‖ := by rfl

/-- Relative discrete 2-norm error on coordinate arrays `ι → ℝ` (Section 9.3, line 1556). -/
def relPiL2Error (uFOM uROM : ι → ℝ) : ℝ :=
  relEuclideanError (WithLp.toLp 2 uFOM) (WithLp.toLp 2 uROM)

/-- Unfolding lemma for `relPiL2Error`. -/
theorem relPiL2Error_def (uFOM uROM : ι → ℝ) :
    relPiL2Error uFOM uROM = relEuclideanError (WithLp.toLp 2 uFOM) (WithLp.toLp 2 uROM) := by rfl

/-- Nonnegativity of `relEuclideanError`. -/
theorem relEuclideanError_nonneg (xFOM xROM : EuclideanSpace ℝ ι) :
    0 ≤ relEuclideanError xFOM xROM := div_nonneg (norm_nonneg _) (norm_nonneg _)
@[simp, grind =] theorem relEuclideanError_self (x : EuclideanSpace ℝ ι) :
    relEuclideanError x x = 0 := by simp [relEuclideanError_def]

/-- Exact error reconstruction `‖xFOM - xROM‖ = ‖xFOM‖ * relEuclideanError xFOM xROM`. -/
theorem norm_sub_eq_mul_relEuclideanError {xFOM xROM : EuclideanSpace ℝ ι} (hx : xFOM ≠ 0) :
    ‖xFOM - xROM‖ = ‖xFOM‖ * relEuclideanError xFOM xROM :=
  (mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hx)).symm

/-- Faithfulness of `relEuclideanError` for nonzero reference `xFOM ≠ 0`. -/
theorem relEuclideanError_eq_zero_iff {xFOM xROM : EuclideanSpace ℝ ι} (hx : xFOM ≠ 0) :
    relEuclideanError xFOM xROM = 0 ↔ xROM = xFOM := by
  rw [relEuclideanError_def, div_eq_zero_iff]
  simp only [norm_ne_zero_iff.mpr hx, or_false, norm_eq_zero, sub_eq_zero]; exact eq_comm

/-- Scale invariance `ϑ(c • X) = ϑ(X)` of `relEuclideanError` for `c ≠ 0`. -/
theorem relEuclideanError_smul {c : ℝ} (hc : c ≠ 0) (xFOM xROM : EuclideanSpace ℝ ι) :
    relEuclideanError (c • xFOM) (c • xROM) = relEuclideanError xFOM xROM := by
  rw [relEuclideanError_def, relEuclideanError_def, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Nonnegativity of `relPiL2Error`. -/
theorem relPiL2Error_nonneg (uFOM uROM : ι → ℝ) : 0 ≤ relPiL2Error uFOM uROM :=
  relEuclideanError_nonneg _ _
@[simp, grind =] theorem relPiL2Error_self (u : ι → ℝ) : relPiL2Error u u = 0 := by
  simp [relPiL2Error_def]

/-- Faithfulness of `relPiL2Error` for nonzero FOM grid array `uFOM ≠ 0`. -/
theorem relPiL2Error_eq_zero_iff {uFOM uROM : ι → ℝ} (hu : uFOM ≠ 0) :
    relPiL2Error uFOM uROM = 0 ↔ uROM = uFOM := by
  have hlp : (WithLp.toLp 2 uFOM : EuclideanSpace ℝ ι) ≠ 0 := fun h0 ↦
    hu (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) h0)
  rw [relPiL2Error_def, relEuclideanError_eq_zero_iff hlp]
  exact ⟨fun h ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) h,
    fun h ↦ by rw [h]⟩

/-- Scale invariance of `relPiL2Error` under nonzero scalar multiplication. -/
theorem relPiL2Error_smul {c : ℝ} (hc : c ≠ 0) (uFOM uROM : ι → ℝ) :
    relPiL2Error (c • uFOM) (c • uROM) = relPiL2Error uFOM uROM :=
  relEuclideanError_smul hc (WithLp.toLp 2 uFOM) (WithLp.toLp 2 uROM)

/-- Explicit sum-of-squares formula for `(relPiL2Error uFOM uROM)²`. -/
theorem relPiL2Error_sq (uFOM uROM : ι → ℝ) :
    relPiL2Error uFOM uROM ^ 2 = (∑ i : ι, (uFOM i - uROM i) ^ 2) / ∑ i : ι, uFOM i ^ 2 := by
  rw [relPiL2Error_def, relEuclideanError_def, div_pow, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Unnormalized triangle decomposition splitting `‖xFOM_inf - xROM‖` through `xFOM_one`. -/
theorem norm_sub_le_saturation_add (xFOM_inf xFOM_one xROM : EuclideanSpace ℝ ι) :
    ‖xFOM_inf - xROM‖ ≤ ‖xFOM_inf - xFOM_one‖ + ‖xFOM_one - xROM‖ :=
  norm_sub_le_norm_sub_add_norm_sub xFOM_inf xFOM_one xROM

/-- **Single-Outer-Iteration Saturation Upper Bound** (Section 9.4, lines 1581–1585):
for `xFOM_one ≠ 0`, `relEuclideanError xFOM_inf xROM` is bounded by the single-sweep FOM floor
`relEuclideanError xFOM_inf xFOM_one` plus `(‖xFOM_one‖ / ‖xFOM_inf‖) *
relEuclideanError xFOM_one xROM`. -/
theorem relEuclideanError_le_saturation_add {xFOM_inf xFOM_one xROM : EuclideanSpace ℝ ι}
    (hx1 : xFOM_one ≠ 0) :
    relEuclideanError xFOM_inf xROM ≤ relEuclideanError xFOM_inf xFOM_one +
      (‖xFOM_one‖ / ‖xFOM_inf‖) * relEuclideanError xFOM_one xROM := by
  have hdiv := div_le_div_of_nonneg_right
    (norm_sub_le_saturation_add xFOM_inf xFOM_one xROM) (norm_nonneg ‖xFOM_inf‖)
  have hrhs : (‖xFOM_inf - xFOM_one‖ + ‖xFOM_one - xROM‖) / ‖xFOM_inf‖ =
      relEuclideanError xFOM_inf xFOM_one +
        (‖xFOM_one‖ / ‖xFOM_inf‖) * relEuclideanError xFOM_one xROM := by
    rw [add_div, ← relEuclideanError_def, norm_sub_eq_mul_relEuclideanError hx1]; ring
  rw [norm_norm] at hdiv; rwa [← relEuclideanError_def, hrhs] at hdiv

/-- **Single-Outer-Iteration Saturation Reverse-Triangle Lower Bound** (Section 9.4, lines
1581–1585): when `xFOM_inf ≠ 0` and `xFOM_one ≠ 0`, `relEuclideanError xFOM_inf xROM` cannot drop
below `relEuclideanError xFOM_inf xFOM_one - (‖xFOM_one‖ / ‖xFOM_inf‖) *
relEuclideanError xFOM_one xROM`. -/
theorem saturation_sub_le_relEuclideanError {xFOM_inf xFOM_one xROM : EuclideanSpace ℝ ι}
    (hx_inf : xFOM_inf ≠ 0) (hx1 : xFOM_one ≠ 0) :
    relEuclideanError xFOM_inf xFOM_one -
        (‖xFOM_one‖ / ‖xFOM_inf‖) * relEuclideanError xFOM_one xROM ≤
      relEuclideanError xFOM_inf xROM := by
  have hrev : ‖xFOM_inf - xFOM_one‖ - ‖xFOM_one - xROM‖ ≤ ‖xFOM_inf - xROM‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub xFOM_inf xROM xFOM_one
    rw [norm_sub_rev xROM xFOM_one] at htri; linarith
  have hdiv := div_le_div_of_nonneg_right hrev (norm_pos_iff.mpr hx_inf).le
  have hlhs : (‖xFOM_inf - xFOM_one‖ - ‖xFOM_one - xROM‖) / ‖xFOM_inf‖ =
      relEuclideanError xFOM_inf xFOM_one -
        (‖xFOM_one‖ / ‖xFOM_inf‖) * relEuclideanError xFOM_one xROM := by
    rw [sub_div, ← relEuclideanError_def, norm_sub_eq_mul_relEuclideanError hx1]; ring
  rwa [hlhs, ← relEuclideanError_def] at hdiv

/-- Two-sided saturation floor estimate for model `(1 | 1)` and model `(∞ | 1)`. -/
theorem abs_relEuclideanError_sub_saturation_le {xFOM_inf xFOM_one xROM : EuclideanSpace ℝ ι}
    (hx_inf : xFOM_inf ≠ 0) (hx1 : xFOM_one ≠ 0) :
    |relEuclideanError xFOM_inf xROM - relEuclideanError xFOM_inf xFOM_one| ≤
      (‖xFOM_one‖ / ‖xFOM_inf‖) * relEuclideanError xFOM_one xROM := by
  have hup := relEuclideanError_le_saturation_add (xFOM_inf := xFOM_inf) hx1 (xROM := xROM)
  have hlo := saturation_sub_le_relEuclideanError hx_inf hx1 (xROM := xROM)
  rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

end RelativeEuclideanError

/-! ### 3. Right-boundary spatial averages and radiation breakout time -/

section BoundaryAveragesAndBreakout

/-- Embedding `(x, y) ↦ (x, y, 0)` of the 2D `x`–`y` slab plane into `EuclideanSpace ℝ (Fin 3)`. -/
def planarPoint3D (x y : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, 0]

/-- Unfolding lemma for `planarPoint3D`. -/
theorem planarPoint3D_def (x y : ℝ) : planarPoint3D x y = WithLp.toLp 2 ![x, y, 0] := by rfl
@[simp, grind =] theorem planarPoint3D_ofLp_zero (x y : ℝ) : (planarPoint3D x y).ofLp 0 = x := by
  rfl
@[simp, grind =] theorem planarPoint3D_ofLp_one (x y : ℝ) : (planarPoint3D x y).ofLp 1 = y := by rfl
@[simp, grind =] theorem planarPoint3D_ofLp_two (x y : ℝ) : (planarPoint3D x y).ofLp 2 = 0 := by rfl

/-- Basis decomposition `planarPoint3D x y = x • e_x + y • e_y`. -/
theorem planarPoint3D_eq_smul_single (x y : ℝ) : planarPoint3D x y =
    x • EuclideanSpace.single 0 (1 : ℝ) + y • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [planarPoint3D_def]

/-- Continuity of `y ↦ planarPoint3D x y` for fixed `x`. -/
theorem continuous_planarPoint3D_right (x : ℝ) : Continuous (planarPoint3D x) := by
  rw [show planarPoint3D x = fun y ↦
    x • EuclideanSpace.single 0 (1 : ℝ) + y • EuclideanSpace.single 1 (1 : ℝ) from
      funext (planarPoint3D_eq_smul_single x)]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Outward right-boundary unit direction vector `e_x = (1, 0, 0)` (Section 9.5, line 1615). -/
def unitDir3DX : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Unfolding lemma for `unitDir3DX`. -/
theorem unitDir3DX_def : unitDir3DX = EuclideanSpace.single 0 1 := by rfl
@[simp, grind =] theorem norm_unitDir3DX : ‖unitDir3DX‖ = 1 := by simp [unitDir3DX_def]
@[simp, grind =] theorem inner_unitDir3DX (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪unitDir3DX, v⟫_ℝ = v.ofLp 0 := by simp [unitDir3DX_def, EuclideanSpace.inner_single_left]

/-- `unitDir3DX` is nonzero. -/
theorem unitDir3DX_ne_zero : unitDir3DX ≠ 0 := fun h ↦ by
  have hn := norm_unitDir3DX; rw [h, norm_zero] at hn; norm_num at hn

/-- Right-boundary spatial average of normal radiation flux
`F̄_R(t) = (1 / L_R) ∫_0^{L_R} e_x · F(x_R, y, t) dy` (Section 9.5, line 1615). -/
def rightBoundaryAvgFlux (F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (xR LR t : ℝ) : ℝ := (1 / LR) * ∫ y in (0 : ℝ)..LR, ⟪unitDir3DX, F (planarPoint3D xR y) t⟫_ℝ

/-- Unfolding lemma for `rightBoundaryAvgFlux`. -/
theorem rightBoundaryAvgFlux_def (F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (xR LR t : ℝ) : rightBoundaryAvgFlux F xR LR t =
      (1 / LR) * ∫ y in (0 : ℝ)..LR, ⟪unitDir3DX, F (planarPoint3D xR y) t⟫_ℝ := by rfl

/-- Right-boundary spatial average of radiation energy density
`Ē_R(t) = (1 / L_R) ∫_0^{L_R} E(x_R, y, t) dy` (Section 9.5, line 1615). -/
def rightBoundaryAvgEnergy (E : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (xR LR t : ℝ) : ℝ :=
  (1 / LR) * ∫ y in (0 : ℝ)..LR, E (planarPoint3D xR y) t

/-- Unfolding lemma for `rightBoundaryAvgEnergy`. -/
theorem rightBoundaryAvgEnergy_def (E : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (xR LR t : ℝ) :
    rightBoundaryAvgEnergy E xR LR t = (1 / LR) * ∫ y in (0 : ℝ)..LR, E (planarPoint3D xR y) t :=
  by rfl

/-- Right-boundary spatial average of material temperature
`T̄_R(t) = (1 / L_R) ∫_0^{L_R} T(x_R, y, t) dy` (Section 9.5, line 1615). -/
def rightBoundaryAvgTemp (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (xR LR t : ℝ) : ℝ :=
  (1 / LR) * ∫ y in (0 : ℝ)..LR, T (planarPoint3D xR y) t

/-- Unfolding lemma for `rightBoundaryAvgTemp`. -/
theorem rightBoundaryAvgTemp_def (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (xR LR t : ℝ) :
    rightBoundaryAvgTemp T xR LR t = (1 / LR) * ∫ y in (0 : ℝ)..LR, T (planarPoint3D xR y) t := by
  rfl

/-- Constant-profile evaluation for `rightBoundaryAvgEnergy` when `0 < LR`. -/
theorem rightBoundaryAvgEnergy_const (xR : ℝ) {LR : ℝ} (hLR : 0 < LR) (t a : ℝ) :
    rightBoundaryAvgEnergy (fun _ _ ↦ a) xR LR t = a := by
  rw [rightBoundaryAvgEnergy_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hne : LR ≠ 0 := hLR.ne'; field_simp

/-- Constant-profile evaluation for `rightBoundaryAvgTemp` when `0 < LR`. -/
theorem rightBoundaryAvgTemp_const (xR : ℝ) {LR : ℝ} (hLR : 0 < LR) (t a : ℝ) :
    rightBoundaryAvgTemp (fun _ _ ↦ a) xR LR t = a := rightBoundaryAvgEnergy_const xR hLR t a

/-- Constant-profile evaluation for `rightBoundaryAvgFlux` when `0 < LR`. -/
theorem rightBoundaryAvgFlux_const (xR : ℝ) {LR : ℝ} (hLR : 0 < LR) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rightBoundaryAvgFlux (fun _ _ ↦ v) xR LR t = ⟪unitDir3DX, v⟫_ℝ := by
  rw [rightBoundaryAvgFlux_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hne : LR ≠ 0 := hLR.ne'; field_simp

/-- Homogeneity of `rightBoundaryAvgEnergy` under scalar multiplication. -/
theorem rightBoundaryAvgEnergy_smul (a : ℝ) (E : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (xR LR t : ℝ) :
    rightBoundaryAvgEnergy (fun r s ↦ a * E r s) xR LR t = a * rightBoundaryAvgEnergy E xR LR t :=
  by rw [rightBoundaryAvgEnergy_def, rightBoundaryAvgEnergy_def,
      intervalIntegral.integral_const_mul]; ring

/-- Additivity of `rightBoundaryAvgEnergy` for interval-integrable boundary profiles. -/
theorem rightBoundaryAvgEnergy_add {E₁ E₂ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {xR LR t : ℝ}
    (h₁ : IntervalIntegrable (fun y ↦ E₁ (planarPoint3D xR y) t) volume 0 LR)
    (h₂ : IntervalIntegrable (fun y ↦ E₂ (planarPoint3D xR y) t) volume 0 LR) :
    rightBoundaryAvgEnergy (fun r s ↦ E₁ r s + E₂ r s) xR LR t =
      rightBoundaryAvgEnergy E₁ xR LR t + rightBoundaryAvgEnergy E₂ xR LR t := by
  rw [rightBoundaryAvgEnergy_def, rightBoundaryAvgEnergy_def, rightBoundaryAvgEnergy_def,
    intervalIntegral.integral_add h₁ h₂, mul_add]

/-- Subtractivity of `rightBoundaryAvgEnergy` for interval-integrable boundary profiles. -/
theorem rightBoundaryAvgEnergy_sub {E₁ E₂ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {xR LR t : ℝ}
    (h₁ : IntervalIntegrable (fun y ↦ E₁ (planarPoint3D xR y) t) volume 0 LR)
    (h₂ : IntervalIntegrable (fun y ↦ E₂ (planarPoint3D xR y) t) volume 0 LR) :
    rightBoundaryAvgEnergy (fun r s ↦ E₁ r s - E₂ r s) xR LR t =
      rightBoundaryAvgEnergy E₁ xR LR t - rightBoundaryAvgEnergy E₂ xR LR t := by
  rw [rightBoundaryAvgEnergy_def, rightBoundaryAvgEnergy_def, rightBoundaryAvgEnergy_def,
    intervalIntegral.integral_sub h₁ h₂, mul_sub]

/-- Additivity of `rightBoundaryAvgFlux` for interval-integrable normal flux profiles. -/
theorem rightBoundaryAvgFlux_add
    {F₁ F₂ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)} {xR LR t : ℝ}
    (h₁ : IntervalIntegrable (fun y ↦ ⟪unitDir3DX, F₁ (planarPoint3D xR y) t⟫_ℝ) volume 0 LR)
    (h₂ : IntervalIntegrable (fun y ↦ ⟪unitDir3DX, F₂ (planarPoint3D xR y) t⟫_ℝ) volume 0 LR) :
    rightBoundaryAvgFlux (fun r s ↦ F₁ r s + F₂ r s) xR LR t =
      rightBoundaryAvgFlux F₁ xR LR t + rightBoundaryAvgFlux F₂ xR LR t := by
  rw [rightBoundaryAvgFlux_def, rightBoundaryAvgFlux_def, rightBoundaryAvgFlux_def]
  simp_rw [inner_add_right]; rw [intervalIntegral.integral_add h₁ h₂, mul_add]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun y ↦ ∑ i ∈ s, f i y) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ y in a..b, ∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y in a..b, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Multigroup additivity of `rightBoundaryAvgEnergy` across `totalRadEnergy`. -/
theorem rightBoundaryAvgEnergy_totalRadEnergy {G : ℕ}
    {E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {xR LR t : ℝ}
    (hE : ∀ g : Fin G, IntervalIntegrable (fun y ↦ E g (planarPoint3D xR y) t) volume 0 LR) :
    rightBoundaryAvgEnergy (totalRadEnergy E) xR LR t =
      ∑ g : Fin G, rightBoundaryAvgEnergy (E g) xR LR t := by
  simp only [rightBoundaryAvgEnergy_def, totalRadEnergy_def, ← Finset.mul_sum]
  congr 1; exact intervalIntegral_finset_sum Finset.univ fun g _ ↦ hE g

/-- Nonnegativity preservation of `rightBoundaryAvgEnergy` on `Set.Icc 0 LR` when `0 < LR`. -/
theorem rightBoundaryAvgEnergy_nonneg {E : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {xR LR t : ℝ}
    (hLR : 0 < LR) (hnn : ∀ y ∈ Set.Icc (0 : ℝ) LR, 0 ≤ E (planarPoint3D xR y) t) :
    0 ≤ rightBoundaryAvgEnergy E xR LR t :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hLR.le hnn)

private lemma intervalIntegral_pos_of_continuousOn {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn f (Set.Icc 0 b)) (hnn : ∀ y ∈ Set.Icc (0 : ℝ) b, 0 ≤ f y)
    (hex : ∃ y₀ ∈ Set.Icc (0 : ℝ) b, 0 < f y₀) : 0 < ∫ y in (0 : ℝ)..b, f y := by
  rcases hex with ⟨y₀, hy₀, hfy₀⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont y₀ hy₀) (f y₀ / 2) (half_pos hfy₀)
  let a₁ : ℝ := max 0 (y₀ - δ / 2)
  let b₁ : ℝ := min b (y₀ + δ / 2)
  have ha₁_ge : 0 ≤ a₁ := le_max_left _ _
  have hb₁_le : b₁ ≤ b := min_le_left _ _
  have ha₁_lt_b₁ : a₁ < b₁ := by
    simp only [a₁, b₁, lt_min_iff, max_lt_iff]
    exact ⟨⟨hb, by linarith [hy₀.2]⟩, ⟨by linarith [hy₀.1], by linarith⟩⟩
  have hlow_sub : ∀ y ∈ Set.Icc a₁ b₁, f y₀ / 2 ≤ f y := fun y hy ↦ by
    have hdist : dist y y₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 (y₀ - δ / 2)).trans hy.1],
        by linarith [hy.2.trans (min_le_right b (y₀ + δ / 2))]⟩
    linarith [(abs_lt.mp (Real.dist_eq (f y) (f y₀) ▸
      hball ⟨ha₁_ge.trans hy.1, hy.2.trans hb₁_le⟩ hdist)).1]
  have hint : ∀ u v, 0 ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v := fun u v hu huv hv ↦
    (hcont.mono (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Icc hu hv)).intervalIntegrable
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint 0 a₁ le_rfl ha₁_ge (ha₁_lt_b₁.le.trans hb₁_le))
    (hint a₁ b ha₁_ge (ha₁_lt_b₁.le.trans hb₁_le) le_rfl)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint a₁ b₁ ha₁_ge ha₁_lt_b₁.le hb₁_le)
    (hint b₁ b (ha₁_ge.trans ha₁_lt_b₁.le) hb₁_le le_rfl)).symm
  have hI1 : 0 ≤ ∫ y in (0 : ℝ)..a₁, f y := intervalIntegral.integral_nonneg ha₁_ge fun y hy ↦
    hnn y ⟨hy.1, hy.2.trans (ha₁_lt_b₁.le.trans hb₁_le)⟩
  have hI3 : 0 ≤ ∫ y in b₁..b, f y := intervalIntegral.integral_nonneg hb₁_le fun y hy ↦
    hnn y ⟨(ha₁_ge.trans ha₁_lt_b₁.le).trans hy.1, hy.2⟩
  have hI2 : (b₁ - a₁) * (f y₀ / 2) ≤ ∫ y in a₁..b₁, f y := by
    have hc : (b₁ - a₁) * (f y₀ / 2) = ∫ _ in a₁..b₁, f y₀ / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hc]; exact intervalIntegral.integral_mono_on ha₁_lt_b₁.le
      intervalIntegrable_const (hint a₁ b₁ ha₁_ge ha₁_lt_b₁.le hb₁_le) hlow_sub
  linarith [mul_pos (sub_pos.mpr ha₁_lt_b₁) (half_pos hfy₀)]

/-- Strict positivity preservation of `rightBoundaryAvgEnergy` for continuous nonnegative boundary
profiles that are strictly positive at some point of `Set.Icc 0 LR`. -/
theorem rightBoundaryAvgEnergy_pos_of_continuousOn {E : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {xR LR t : ℝ} (hLR : 0 < LR)
    (hcont : ContinuousOn (fun y ↦ E (planarPoint3D xR y) t) (Set.Icc 0 LR))
    (hnn : ∀ y ∈ Set.Icc (0 : ℝ) LR, 0 ≤ E (planarPoint3D xR y) t)
    (hex : ∃ y₀ ∈ Set.Icc (0 : ℝ) LR, 0 < E (planarPoint3D xR y₀) t) :
    0 < rightBoundaryAvgEnergy E xR LR t :=
  mul_pos (by positivity) (intervalIntegral_pos_of_continuousOn hLR hcont hnn hex)

/-- **Miften–Larsen Right-Boundary Vacuum Outflow Identity** (Section 9.1, line 1399; line 1615):
if `(E, F)` satisfies `SatisfiesEffectiveGreyBC` on `{planarPoint3D xR y | y ∈ Set.Icc 0 LR}` with
outward normal `unitDir3DX` and vacuum inflow `fluxIn = 0`, then for `0 < LR` and
`t ∈ Set.Icc 0 tEnd`, `rightBoundaryAvgFlux F xR LR t = (c / LR) * ∫_0^{LR} βGrey E dy`. -/
theorem rightBoundaryAvgFlux_eq_miftenLarsen_vacuum {c xR LR t tEnd : ℝ}
    {E βGrey fluxIn : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {dGamma : Set (EuclideanSpace ℝ (Fin 3))}
    {nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hbc : SatisfiesEffectiveGreyBC c E F βGrey fluxIn dGamma nGamma tEnd)
    (hGamma : ∀ y ∈ Set.Icc (0 : ℝ) LR, planarPoint3D xR y ∈ dGamma)
    (hn : ∀ y ∈ Set.Icc (0 : ℝ) LR, nGamma (planarPoint3D xR y) = unitDir3DX)
    (hvac : ∀ y ∈ Set.Icc (0 : ℝ) LR, fluxIn (planarPoint3D xR y) t = 0)
    (hLR : 0 < LR) (ht : t ∈ Set.Icc (0 : ℝ) tEnd) :
    rightBoundaryAvgFlux F xR LR t =
      (c / LR) * ∫ y in (0 : ℝ)..LR, βGrey (planarPoint3D xR y) t * E (planarPoint3D xR y) t := by
  rw [rightBoundaryAvgFlux_def]
  have hcongr : (∫ y in (0 : ℝ)..LR, ⟪unitDir3DX, F (planarPoint3D xR y) t⟫_ℝ) =
      ∫ y in (0 : ℝ)..LR, c * (βGrey (planarPoint3D xR y) t * E (planarPoint3D xR y) t) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hLR.le] at hy
    have hpt := (satisfiesEffectiveGreyBC_iff c E F βGrey fluxIn dGamma nGamma tEnd).mp hbc
      (planarPoint3D xR y) (hGamma y hy) t ht
    rw [hn y hy, hvac y hy] at hpt; linarith
  rw [hcongr, intervalIntegral.integral_const_mul]; ring

/-- Uniform-to-boundary-average perturbation bound for `rightBoundaryAvgEnergy` when `0 < LR`. -/
theorem abs_rightBoundaryAvgEnergy_sub_le {E₁ E₂ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {xR LR t M : ℝ} (hLR : 0 < LR)
    (h₁ : IntervalIntegrable (fun y ↦ E₁ (planarPoint3D xR y) t) volume 0 LR)
    (h₂ : IntervalIntegrable (fun y ↦ E₂ (planarPoint3D xR y) t) volume 0 LR)
    (hM : ∀ y ∈ Set.Icc (0 : ℝ) LR,
      |E₁ (planarPoint3D xR y) t - E₂ (planarPoint3D xR y) t| ≤ M) :
    |rightBoundaryAvgEnergy E₁ xR LR t - rightBoundaryAvgEnergy E₂ xR LR t| ≤ M := by
  rw [← rightBoundaryAvgEnergy_sub h₁ h₂, rightBoundaryAvgEnergy_def, abs_mul,
    abs_of_pos (one_div_pos.mpr hLR)]
  have hbound : ‖∫ y in (0 : ℝ)..LR,
      (E₁ (planarPoint3D xR y) t - E₂ (planarPoint3D xR y) t)‖ ≤ M * |LR - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [Set.uIoc_of_le hLR.le] at hy; simpa [Real.norm_eq_abs] using hM y ⟨hy.1.le, hy.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hLR] at hbound
  have hne : LR ≠ 0 := hLR.ne'
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by field_simp)

/-- Uniform-to-boundary-average perturbation bound for `rightBoundaryAvgTemp` when `0 < LR`. -/
theorem abs_rightBoundaryAvgTemp_sub_le {T₁ T₂ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {xR LR t M : ℝ} (hLR : 0 < LR)
    (h₁ : IntervalIntegrable (fun y ↦ T₁ (planarPoint3D xR y) t) volume 0 LR)
    (h₂ : IntervalIntegrable (fun y ↦ T₂ (planarPoint3D xR y) t) volume 0 LR)
    (hM : ∀ y ∈ Set.Icc (0 : ℝ) LR,
      |T₁ (planarPoint3D xR y) t - T₂ (planarPoint3D xR y) t| ≤ M) :
    |rightBoundaryAvgTemp T₁ xR LR t - rightBoundaryAvgTemp T₂ xR LR t| ≤ M :=
  abs_rightBoundaryAvgEnergy_sub_le hLR h₁ h₂ hM

/-- Uniform-to-boundary-average perturbation bound for `rightBoundaryAvgFlux` when `0 < LR`. -/
theorem abs_rightBoundaryAvgFlux_sub_le
    {F₁ F₂ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)} {xR LR t M : ℝ}
    (hLR : 0 < LR)
    (h₁ : IntervalIntegrable (fun y ↦ ⟪unitDir3DX, F₁ (planarPoint3D xR y) t⟫_ℝ) volume 0 LR)
    (h₂ : IntervalIntegrable (fun y ↦ ⟪unitDir3DX, F₂ (planarPoint3D xR y) t⟫_ℝ) volume 0 LR)
    (hM : ∀ y ∈ Set.Icc (0 : ℝ) LR,
      ‖F₁ (planarPoint3D xR y) t - F₂ (planarPoint3D xR y) t‖ ≤ M) :
    |rightBoundaryAvgFlux F₁ xR LR t - rightBoundaryAvgFlux F₂ xR LR t| ≤ M := by
  change |rightBoundaryAvgEnergy (fun r s ↦ ⟪unitDir3DX, F₁ r s⟫_ℝ) xR LR t -
    rightBoundaryAvgEnergy (fun r s ↦ ⟪unitDir3DX, F₂ r s⟫_ℝ) xR LR t| ≤ M
  refine abs_rightBoundaryAvgEnergy_sub_le hLR h₁ h₂ fun y hy ↦ ?_
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_unitDir3DX, one_mul]; exact hM y hy)

/-- Relative error at time `t` of the right-boundary-averaged radiation energy density `Ē_R`
between `EFOM` and `EROM`: `|Ē_R(EFOM) - Ē_R(EROM)| / |Ē_R(EFOM)|` (Section 9.5, Fig. 11). -/
def relRightBoundaryAvgEnergyError (EFOM EROM : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (xR LR t : ℝ) : ℝ :=
  |rightBoundaryAvgEnergy EFOM xR LR t - rightBoundaryAvgEnergy EROM xR LR t| /
    |rightBoundaryAvgEnergy EFOM xR LR t|

/-- Unfolding lemma for `relRightBoundaryAvgEnergyError`. -/
theorem relRightBoundaryAvgEnergyError_def (EFOM EROM : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (xR LR t : ℝ) :
    relRightBoundaryAvgEnergyError EFOM EROM xR LR t =
      |rightBoundaryAvgEnergy EFOM xR LR t - rightBoundaryAvgEnergy EROM xR LR t| /
        |rightBoundaryAvgEnergy EFOM xR LR t| := by rfl

/-- Nonnegativity of `relRightBoundaryAvgEnergyError`. -/
theorem relRightBoundaryAvgEnergyError_nonneg (EFOM EROM : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (xR LR t : ℝ) : 0 ≤ relRightBoundaryAvgEnergyError EFOM EROM xR LR t :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Zero self-error of `relRightBoundaryAvgEnergyError`. -/
theorem relRightBoundaryAvgEnergyError_self (E : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (xR LR t : ℝ) : relRightBoundaryAvgEnergyError E E xR LR t = 0 := by
  simp only [relRightBoundaryAvgEnergyError_def, sub_self, abs_zero, zero_div]

/-- Faithfulness of `relRightBoundaryAvgEnergyError` when
`rightBoundaryAvgEnergy EFOM xR LR t ≠ 0`. -/
theorem relRightBoundaryAvgEnergyError_eq_zero_iff
    {EFOM EROM : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {xR LR t : ℝ}
    (hFOM : rightBoundaryAvgEnergy EFOM xR LR t ≠ 0) :
    relRightBoundaryAvgEnergyError EFOM EROM xR LR t = 0 ↔
      rightBoundaryAvgEnergy EROM xR LR t = rightBoundaryAvgEnergy EFOM xR LR t := by
  rw [relRightBoundaryAvgEnergyError_def, div_eq_zero_iff]
  simp only [abs_ne_zero.mpr hFOM, or_false, abs_eq_zero, sub_eq_zero]
  exact eq_comm

/-- **Right-Boundary Average Energy Triangle-Inequality Saturation Bound** (Section 9.5):
decomposing the relative right-boundary energy error between `EFOM_inf` and `EROM` via an
intermediate FOM solution `EFOM_h` (`rightBoundaryAvgEnergy EFOM_h xR LR t ≠ 0`) into the spatial
discretization/FOM error plus the rescaled ROM reduction error. -/
theorem relRightBoundaryAvgEnergyError_le_saturation_add
    {EFOM_inf EFOM_h EROM : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {xR LR t : ℝ}
    (hFh : rightBoundaryAvgEnergy EFOM_h xR LR t ≠ 0) :
    relRightBoundaryAvgEnergyError EFOM_inf EROM xR LR t ≤
      relRightBoundaryAvgEnergyError EFOM_inf EFOM_h xR LR t +
        (|rightBoundaryAvgEnergy EFOM_h xR LR t| / |rightBoundaryAvgEnergy EFOM_inf xR LR t|) *
          relRightBoundaryAvgEnergyError EFOM_h EROM xR LR t := by
  let a := rightBoundaryAvgEnergy EFOM_inf xR LR t
  let b := rightBoundaryAvgEnergy EFOM_h xR LR t
  let c := rightBoundaryAvgEnergy EROM xR LR t
  change |a - c| / |a| ≤ |a - b| / |a| + (|b| / |a|) * (|b - c| / |b|)
  have hdiv := div_le_div_of_nonneg_right (abs_sub_le a b c) (abs_nonneg a)
  have hrhs : (|a - b| + |b - c|) / |a| = |a - b| / |a| + (|b| / |a|) * (|b - c| / |b|) := by
    rw [add_div, div_mul_div_comm, mul_comm |b| _, mul_div_mul_right _ _ (abs_ne_zero.mpr hFh)]
  exact hdiv.trans_eq hrhs

/-- Radiation breakout time `t_break = inf {t ∈ [0, tEnd] | threshold ≤ fluxAvg(t)}`
(Section 9.5, lines 1608–1612). -/
def radiationBreakoutTime (fluxAvg : ℝ → ℝ) (tEnd threshold : ℝ) : ℝ :=
  sInf {t ∈ Set.Icc 0 tEnd | threshold ≤ fluxAvg t}

/-- Unfolding lemma for `radiationBreakoutTime`. -/
theorem radiationBreakoutTime_def (fluxAvg : ℝ → ℝ) (tEnd threshold : ℝ) :
    radiationBreakoutTime fluxAvg tEnd threshold =
      sInf {t ∈ Set.Icc 0 tEnd | threshold ≤ fluxAvg t} := by rfl

private lemma isCompact_breakoutSet {fluxAvg : ℝ → ℝ} {tEnd threshold : ℝ}
    (hcont : ContinuousOn fluxAvg (Set.Icc 0 tEnd)) :
    IsCompact {t ∈ Set.Icc 0 tEnd | threshold ≤ fluxAvg t} := by
  let K : Set (Set.Icc (0 : ℝ) tEnd) := {x | threshold ≤ fluxAvg x.1}
  have hg := continuousOn_iff_continuous_domRestrict.mp hcont
  have himg : Subtype.val '' K = {t ∈ Set.Icc 0 tEnd | threshold ≤ fluxAvg t} := by
    ext t; simp [K]; tauto
  rw [← himg]; exact (isClosed_le continuous_const hg).isCompact.image continuous_subtype_val

/-- **Guarded Radiation Breakout Attainment & Exact Threshold Crossing Theorem**
(Section 9.5, lines 1608–1612): when `0 ≤ tEnd`, `fluxAvg` is continuous on `[0, tEnd]`,
`fluxAvg 0 ≤ threshold`, and `threshold ≤ fluxAvg tEnd`, the breakout set is nonempty and compact,
`radiationBreakoutTime fluxAvg tEnd threshold ∈ Set.Icc 0 tEnd`, `fluxAvg` attains `threshold`
exactly at breakout time, and `fluxAvg t < threshold` at every earlier time `t ∈ [0, t_break)`. -/
theorem radiationBreakoutTime_mem_and_attains {fluxAvg : ℝ → ℝ} {tEnd threshold : ℝ}
    (htEnd : 0 ≤ tEnd) (hcont : ContinuousOn fluxAvg (Set.Icc 0 tEnd))
    (h0 : fluxAvg 0 ≤ threshold) (hend : threshold ≤ fluxAvg tEnd) :
    let S := {t ∈ Set.Icc (0 : ℝ) tEnd | threshold ≤ fluxAvg t}
    let tb := radiationBreakoutTime fluxAvg tEnd threshold
    S.Nonempty ∧ IsCompact S ∧ tb ∈ Set.Icc (0 : ℝ) tEnd ∧
      fluxAvg tb = threshold ∧ ∀ t ∈ Set.Icc (0 : ℝ) tEnd, t < tb → fluxAvg t < threshold := by
  let S := {t ∈ Set.Icc (0 : ℝ) tEnd | threshold ≤ fluxAvg t}
  let tb := radiationBreakoutTime fluxAvg tEnd threshold
  have hS_ne : S.Nonempty := ⟨tEnd, ⟨htEnd, le_rfl⟩, hend⟩
  have hS_compact : IsCompact S := isCompact_breakoutSet hcont
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have htb_mem_S : tb ∈ S := hS_compact.isClosed.csInf_mem hS_ne hS_bdd
  have hbefore : ∀ t ∈ Set.Icc (0 : ℝ) tEnd, t < tb → fluxAvg t < threshold := fun t ht_Icc hlt ↦
    by by_contra hge; push Not at hge; exact not_le_of_gt hlt (csInf_le hS_bdd ⟨ht_Icc, hge⟩)
  have hle_thresh : fluxAvg tb ≤ threshold := by
    by_contra hgt; push Not at hgt
    have htb_pos : 0 < tb := lt_of_le_of_ne htb_mem_S.1.1 fun htb0 ↦ by
      rw [← htb0] at hgt; linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont tb htb_mem_S.1)
      ((fluxAvg tb - threshold) / 2) (by linarith)
    let s : ℝ := max 0 (tb - δ / 2)
    have hs_lt_tb : s < tb := max_lt htb_pos (by linarith)
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) tEnd := ⟨le_max_left _ _, hs_lt_tb.le.trans htb_mem_S.1.2⟩
    have hdist : dist s tb < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right 0 (tb - δ / 2)], by linarith⟩
    have hf_close := abs_lt.mp (Real.dist_eq (fluxAvg s) (fluxAvg tb) ▸ hball hs_Icc hdist)
    linarith [hbefore s hs_Icc hs_lt_tb]
  exact ⟨hS_ne, hS_compact, htb_mem_S.1, le_antisymm hle_thresh htb_mem_S.2, hbefore⟩

/-- If `threshold ≤ fluxAvg 0` and `0 ≤ tEnd`, breakout occurs immediately at `t = 0`. -/
theorem radiationBreakoutTime_eq_zero_of_le {fluxAvg : ℝ → ℝ} {tEnd threshold : ℝ}
    (htEnd : 0 ≤ tEnd) (h0 : threshold ≤ fluxAvg 0) :
    radiationBreakoutTime fluxAvg tEnd threshold = 0 := by
  have hmem : (0 : ℝ) ∈ {t ∈ Set.Icc (0 : ℝ) tEnd | threshold ≤ fluxAvg t} := ⟨⟨le_rfl, htEnd⟩, h0⟩
  exact le_antisymm (csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩ hmem) (le_csInf ⟨0, hmem⟩ fun _ ht ↦ ht.1.1)

/-- Strict interiority of `radiationBreakoutTime` in `(0, tEnd)` when `fluxAvg` is continuous on
`[0, tEnd]` and `fluxAvg 0 < threshold < fluxAvg tEnd`. -/
theorem radiationBreakoutTime_mem_Ioo {fluxAvg : ℝ → ℝ} {tEnd threshold : ℝ}
    (htEnd : 0 ≤ tEnd) (hcont : ContinuousOn fluxAvg (Set.Icc 0 tEnd))
    (h0 : fluxAvg 0 < threshold) (hend : threshold < fluxAvg tEnd) :
    radiationBreakoutTime fluxAvg tEnd threshold ∈ Set.Ioo (0 : ℝ) tEnd := by
  rcases radiationBreakoutTime_mem_and_attains htEnd hcont h0.le hend.le with ⟨_, _, hIcc, heq, _⟩
  exact ⟨lt_of_le_of_ne hIcc.1 fun hzero ↦ by rw [← hzero] at heq; linarith,
    lt_of_le_of_ne hIcc.2 fun hlast ↦ by rw [hlast] at heq; linarith⟩

/-- Monotonicity of `radiationBreakoutTime` in the detection threshold `θ₁ ≤ θ₂` whenever `θ₂` is
attained on `[0, tEnd]`. -/
theorem radiationBreakoutTime_mono_threshold {fluxAvg : ℝ → ℝ} {tEnd θ₁ θ₂ : ℝ}
    (hθ : θ₁ ≤ θ₂) (hne₂ : ∃ t ∈ Set.Icc (0 : ℝ) tEnd, θ₂ ≤ fluxAvg t) :
    radiationBreakoutTime fluxAvg tEnd θ₁ ≤ radiationBreakoutTime fluxAvg tEnd θ₂ := by
  rcases hne₂ with ⟨t₂, ht₂_Icc, ht₂⟩
  exact csInf_le_csInf ⟨0, fun _ ht ↦ ht.1.1⟩ ⟨t₂, ht₂_Icc, ht₂⟩ fun _ ht ↦ ⟨ht.1, hθ.trans ht.2⟩

end BoundaryAveragesAndBreakout

/-! ### 4. Group spectral energy density `Ē_g` and temporal `L²` norm `‖·‖₂ᵗ` -/

section SpectralDensityAndTemporalL2

/-- Frequency-averaged group radiation energy density `Ē_g = E_g / (ν_g - ν_{g-1})`
(Section 9.5, line 1643). -/
def groupSpectralEnergyDensity (νLo νHi Eg : ℝ) : ℝ := Eg / (νHi - νLo)

/-- Unfolding lemma for `groupSpectralEnergyDensity`. -/
theorem groupSpectralEnergyDensity_def (νLo νHi Eg : ℝ) :
    groupSpectralEnergyDensity νLo νHi Eg = Eg / (νHi - νLo) := by rfl
@[simp, grind =] theorem groupSpectralEnergyDensity_zero (νLo νHi : ℝ) :
    groupSpectralEnergyDensity νLo νHi 0 = 0 := by simp [groupSpectralEnergyDensity_def]

/-- Nonnegativity of `groupSpectralEnergyDensity` for `νLo ≤ νHi` and `0 ≤ Eg`. -/
theorem groupSpectralEnergyDensity_nonneg {νLo νHi Eg : ℝ} (hν : νLo ≤ νHi) (hE : 0 ≤ Eg) :
    0 ≤ groupSpectralEnergyDensity νLo νHi Eg := div_nonneg hE (sub_nonneg.mpr hν)

/-- Strict positivity of `groupSpectralEnergyDensity` for `νLo < νHi` and `0 < Eg`. -/
theorem groupSpectralEnergyDensity_pos {νLo νHi Eg : ℝ} (hν : νLo < νHi) (hE : 0 < Eg) :
    0 < groupSpectralEnergyDensity νLo νHi Eg := div_pos hE (sub_pos.mpr hν)

/-- Exact quadrature recovery of `totalRadEnergy` from `groupSpectralEnergyDensity`. -/
theorem sum_bandwidth_mul_groupSpectralEnergyDensity {G : ℕ}
    {νLo νHi : Fin G → ℝ} (hν : ∀ g : Fin G, νLo g < νHi g)
    (E : Fin G → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ∑ g : Fin G, (νHi g - νLo g) * groupSpectralEnergyDensity (νLo g) (νHi g) (E g r t) =
      totalRadEnergy E r t := by
  rw [totalRadEnergy_def]
  exact Finset.sum_congr rfl fun g _ ↦ mul_div_cancel₀ _ (sub_pos.mpr (hν g)).ne'

/-- Pointwise relative error invariance under division by positive bandwidth `νHi - νLo > 0`. -/
theorem abs_sub_div_groupSpectralEnergyDensity {νLo νHi eFOM eROM : ℝ} (hν : νLo < νHi) :
    |groupSpectralEnergyDensity νLo νHi eFOM - groupSpectralEnergyDensity νLo νHi eROM| /
        |groupSpectralEnergyDensity νLo νHi eFOM| = |eFOM - eROM| / |eFOM| := by
  have hd : 0 < νHi - νLo := sub_pos.mpr hν
  rw [groupSpectralEnergyDensity_def, groupSpectralEnergyDensity_def, ← sub_div,
    abs_div, abs_div, abs_of_pos hd, div_div_div_cancel_right₀ hd.ne']

/-- Continuous temporal `L²` norm `‖x‖₂ᵗ = (∫_0^{tEnd} x(t)² dt)^{1/2}` (Section 9.5, line 1661). -/
def temporalL2Norm (tEnd : ℝ) (x : ℝ → ℝ) : ℝ := Real.sqrt (∫ t in (0 : ℝ)..tEnd, x t ^ 2)

/-- Unfolding lemma for `temporalL2Norm`. -/
theorem temporalL2Norm_def (tEnd : ℝ) (x : ℝ → ℝ) :
    temporalL2Norm tEnd x = Real.sqrt (∫ t in (0 : ℝ)..tEnd, x t ^ 2) := by rfl

/-- Relative temporal `L²` error `‖xFOM - xROM‖₂ᵗ / ‖xFOM‖₂ᵗ` (Section 9.5, Fig. 13). -/
def relTemporalL2Error (tEnd : ℝ) (xFOM xROM : ℝ → ℝ) : ℝ :=
  temporalL2Norm tEnd (fun t ↦ xFOM t - xROM t) / temporalL2Norm tEnd xFOM

/-- Unfolding lemma for `relTemporalL2Error`. -/
theorem relTemporalL2Error_def (tEnd : ℝ) (xFOM xROM : ℝ → ℝ) :
    relTemporalL2Error tEnd xFOM xROM =
      temporalL2Norm tEnd (fun t ↦ xFOM t - xROM t) / temporalL2Norm tEnd xFOM := by rfl

/-- Nonnegativity of `temporalL2Norm`. -/
theorem temporalL2Norm_nonneg (tEnd : ℝ) (x : ℝ → ℝ) : 0 ≤ temporalL2Norm tEnd x :=
  Real.sqrt_nonneg _
@[simp, grind =] theorem temporalL2Norm_zero (tEnd : ℝ) : temporalL2Norm tEnd (fun _ ↦ 0) = 0 := by
  simp [temporalL2Norm_def]
@[simp, grind =] theorem temporalL2Norm_zero_time (x : ℝ → ℝ) : temporalL2Norm 0 x = 0 := by
  simp [temporalL2Norm_def]

/-- Squared temporal `L²` norm identity `(‖x‖₂ᵗ)² = ∫_0^{tEnd} x(t)² dt` when `0 ≤ tEnd`. -/
theorem temporalL2Norm_sq {tEnd : ℝ} (htEnd : 0 ≤ tEnd) (x : ℝ → ℝ) :
    temporalL2Norm tEnd x ^ 2 = ∫ t in (0 : ℝ)..tEnd, x t ^ 2 :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg htEnd fun _ _ ↦ sq_nonneg _)

/-- Evaluation of `temporalL2Norm` on a constant signal `a` over `[0, tEnd]` for `0 ≤ tEnd`. -/
theorem temporalL2Norm_const {tEnd : ℝ} (htEnd : 0 ≤ tEnd) (a : ℝ) :
    temporalL2Norm tEnd (fun _ ↦ a) = |a| * Real.sqrt tEnd := by
  rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg a) (Real.sqrt_nonneg tEnd)), mul_pow, sq_abs,
    Real.sq_sqrt htEnd, temporalL2Norm_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm]

/-- Sign symmetry `‖-x‖₂ᵗ = ‖x‖₂ᵗ`. -/
theorem temporalL2Norm_neg (tEnd : ℝ) (x : ℝ → ℝ) :
    temporalL2Norm tEnd (fun t ↦ -x t) = temporalL2Norm tEnd x := by simp [temporalL2Norm_def]

/-- Absolute homogeneity `‖c • x‖₂ᵗ = |c| * ‖x‖₂ᵗ` of `temporalL2Norm` for `0 ≤ tEnd`. -/
theorem temporalL2Norm_smul {tEnd : ℝ} (htEnd : 0 ≤ tEnd) (c : ℝ) (x : ℝ → ℝ) :
    temporalL2Norm tEnd (fun t ↦ c * x t) = |c| * temporalL2Norm tEnd x := by
  have hrhs_nn := mul_nonneg (abs_nonneg c) (temporalL2Norm_nonneg tEnd x)
  rw [← Real.sqrt_sq hrhs_nn, mul_pow, sq_abs, temporalL2Norm_sq htEnd x, temporalL2Norm_def,
    show (fun t ↦ (c * x t) ^ 2) = fun t ↦ c ^ 2 * x t ^ 2 from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul]

/-- Faithfulness of `temporalL2Norm` on continuous trajectories over `[0, tEnd]` (`0 < tEnd`). -/
theorem temporalL2Norm_eq_zero_iff_of_continuousOn {tEnd : ℝ} (htEnd : 0 < tEnd)
    {x : ℝ → ℝ} (hx : ContinuousOn x (Set.Icc 0 tEnd)) :
    temporalL2Norm tEnd x = 0 ↔ ∀ t ∈ Set.Icc (0 : ℝ) tEnd, x t = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hall ↦ ?_⟩
  · have hsq0 : ∫ t in (0 : ℝ)..tEnd, x t ^ 2 = 0 := by
      have h := temporalL2Norm_sq htEnd.le x; rw [h0, zero_pow (by norm_num)] at h; exact h.symm
    by_contra hne; push Not at hne; rcases hne with ⟨t₀, ht₀, hxt₀⟩
    have hxsq : ContinuousOn (fun t ↦ x t ^ 2) (Set.Icc 0 tEnd) := hx.pow 2
    linarith [intervalIntegral_pos_of_continuousOn htEnd hxsq
      (fun _ _ ↦ sq_nonneg _) ⟨t₀, ht₀, sq_pos_of_ne_zero hxt₀⟩]
  · have hcongr : (∫ t in (0 : ℝ)..tEnd, x t ^ 2) = ∫ _ in (0 : ℝ)..tEnd, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le htEnd.le] at ht; simp [hall t ht]
    rw [temporalL2Norm_def, hcongr, intervalIntegral.integral_zero, Real.sqrt_zero]

/-- Strict positivity of `temporalL2Norm` for continuous trajectories nonzero somewhere on
`[0, tEnd]` (`0 < tEnd`). -/
theorem temporalL2Norm_pos_of_continuousOn {tEnd : ℝ} (htEnd : 0 < tEnd)
    {x : ℝ → ℝ} (hx : ContinuousOn x (Set.Icc 0 tEnd))
    (hne : ∃ t₀ ∈ Set.Icc (0 : ℝ) tEnd, x t₀ ≠ 0) : 0 < temporalL2Norm tEnd x := by
  refine lt_of_le_of_ne (temporalL2Norm_nonneg tEnd x) fun h0 ↦ ?_
  rcases hne with ⟨t₀, ht₀, hxt₀⟩
  exact hxt₀ ((temporalL2Norm_eq_zero_iff_of_continuousOn htEnd hx).mp h0.symm t₀ ht₀)

/-- **Temporal Cauchy–Schwarz Inequality** on `[0, tEnd]` for `0 ≤ tEnd` and continuous `x, y`. -/
theorem abs_integral_mul_le_temporalL2Norm_mul {tEnd : ℝ} (htEnd : 0 ≤ tEnd)
    {x y : ℝ → ℝ} (hx : ContinuousOn x (Set.Icc 0 tEnd)) (hy : ContinuousOn y (Set.Icc 0 tEnd)) :
    |∫ t in (0 : ℝ)..tEnd, x t * y t| ≤ temporalL2Norm tEnd x * temporalL2Norm tEnd y := by
  have hu : Set.uIcc (0 : ℝ) tEnd = Set.Icc 0 tEnd := Set.uIcc_of_le htEnd
  have hx2 : IntervalIntegrable (fun t ↦ x t ^ 2) volume 0 tEnd :=
    (show ContinuousOn (fun t ↦ x t ^ 2) (Set.uIcc 0 tEnd) from hu ▸ hx.pow 2).intervalIntegrable
  have hy2 : IntervalIntegrable (fun t ↦ y t ^ 2) volume 0 tEnd :=
    (show ContinuousOn (fun t ↦ y t ^ 2) (Set.uIcc 0 tEnd) from hu ▸ hy.pow 2).intervalIntegrable
  have hxy : IntervalIntegrable (fun t ↦ x t * y t) volume 0 tEnd :=
    (show ContinuousOn (fun t ↦ x t * y t) (Set.uIcc 0 tEnd) from hu ▸ hx.mul hy).intervalIntegrable
  let A : ℝ := ∫ t in (0 : ℝ)..tEnd, x t ^ 2
  let B : ℝ := ∫ t in (0 : ℝ)..tEnd, x t * y t
  let C : ℝ := ∫ t in (0 : ℝ)..tEnd, y t ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg htEnd fun _ _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg htEnd fun _ _ ↦ sq_nonneg _
  have hquad : ∀ a : ℝ, 0 ≤ A - 2 * a * B + a ^ 2 * C := fun a ↦ by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..tEnd, (x t - a * y t) ^ 2 :=
      intervalIntegral.integral_nonneg htEnd fun _ _ ↦ sq_nonneg _
    rw [show (fun t ↦ (x t - a * y t) ^ 2) =
        fun t ↦ (x t ^ 2 - (2 * a) * (x t * y t)) + a ^ 2 * y t ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (hx2.sub (hxy.const_mul (2 * a))) (hy2.const_mul (a ^ 2)),
      intervalIntegral.integral_sub hx2 (hxy.const_mul (2 * a)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    dsimp [A, B, C]; linarith
  have hB2_le : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
    · rw [← hC0, mul_zero]
      have hB0 : B = 0 := by
        by_contra hBne; have hspec := hquad ((A + 1) / (2 * B))
        rw [← hC0, mul_zero, add_zero] at hspec
        linarith [show 2 * ((A + 1) / (2 * B)) * B = A + 1 by field_simp]
      rw [hB0]; norm_num
    · have hspec := hquad (B / C); have hne : C ≠ 0 := hC_pos.ne'
      rw [show A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C by field_simp; ring,
        div_nonneg_iff] at hspec
      rcases hspec with ⟨hnum, _⟩ | ⟨_, hCneg⟩ <;> linarith
  calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2_le
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA_nn C

/-- **Temporal Minkowski Triangle Inequality** on `[0, tEnd]` for `0 ≤ tEnd` and continuous
`x, y`. -/
theorem temporalL2Norm_add_le_of_continuousOn {tEnd : ℝ} (htEnd : 0 ≤ tEnd)
    {x y : ℝ → ℝ} (hx : ContinuousOn x (Set.Icc 0 tEnd)) (hy : ContinuousOn y (Set.Icc 0 tEnd)) :
    temporalL2Norm tEnd (fun t ↦ x t + y t) ≤ temporalL2Norm tEnd x + temporalL2Norm tEnd y := by
  have hu : Set.uIcc (0 : ℝ) tEnd = Set.Icc 0 tEnd := Set.uIcc_of_le htEnd
  have hx2 : IntervalIntegrable (fun t ↦ x t ^ 2) volume 0 tEnd :=
    (show ContinuousOn (fun t ↦ x t ^ 2) (Set.uIcc 0 tEnd) from hu ▸ hx.pow 2).intervalIntegrable
  have hy2 : IntervalIntegrable (fun t ↦ y t ^ 2) volume 0 tEnd :=
    (show ContinuousOn (fun t ↦ y t ^ 2) (Set.uIcc 0 tEnd) from hu ▸ hy.pow 2).intervalIntegrable
  have hxy : IntervalIntegrable (fun t ↦ x t * y t) volume 0 tEnd :=
    (show ContinuousOn (fun t ↦ x t * y t) (Set.uIcc 0 tEnd) from hu ▸ hx.mul hy).intervalIntegrable
  have hcs := le_trans (le_abs_self _) (abs_integral_mul_le_temporalL2Norm_mul htEnd hx hy)
  have hsq : temporalL2Norm tEnd (fun t ↦ x t + y t) ^ 2 ≤
      (temporalL2Norm tEnd x + temporalL2Norm tEnd y) ^ 2 := by
    rw [temporalL2Norm_sq htEnd,
      show (fun t ↦ (x t + y t) ^ 2) = fun t ↦ (x t ^ 2 + 2 * (x t * y t)) + y t ^ 2 from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_add (hx2.add (hxy.const_mul 2)) hy2,
      intervalIntegral.integral_add hx2 (hxy.const_mul 2),
      intervalIntegral.integral_const_mul, ← temporalL2Norm_sq htEnd x, ← temporalL2Norm_sq htEnd y]
    nlinarith
  have hrhs_nn := add_nonneg (temporalL2Norm_nonneg tEnd x) (temporalL2Norm_nonneg tEnd y)
  simpa [Real.sqrt_sq (temporalL2Norm_nonneg _ _), Real.sqrt_sq hrhs_nn] using Real.sqrt_le_sqrt hsq

/-- Nonnegativity of `relTemporalL2Error`. -/
theorem relTemporalL2Error_nonneg (tEnd : ℝ) (xFOM xROM : ℝ → ℝ) :
    0 ≤ relTemporalL2Error tEnd xFOM xROM :=
  div_nonneg (temporalL2Norm_nonneg _ _) (temporalL2Norm_nonneg _ _)
@[simp, grind =] theorem relTemporalL2Error_self (tEnd : ℝ) (x : ℝ → ℝ) :
    relTemporalL2Error tEnd x x = 0 := by simp [relTemporalL2Error_def]

/-- Faithfulness of `relTemporalL2Error` for continuous signals on `[0, tEnd]` (`0 < tEnd`). -/
theorem relTemporalL2Error_eq_zero_iff_of_continuousOn {tEnd : ℝ} (htEnd : 0 < tEnd)
    {xFOM xROM : ℝ → ℝ}
    (hFOM : ContinuousOn xFOM (Set.Icc 0 tEnd)) (hROM : ContinuousOn xROM (Set.Icc 0 tEnd))
    (hne : ∃ t₀ ∈ Set.Icc (0 : ℝ) tEnd, xFOM t₀ ≠ 0) :
    relTemporalL2Error tEnd xFOM xROM = 0 ↔ ∀ t ∈ Set.Icc (0 : ℝ) tEnd, xROM t = xFOM t := by
  have hpos := temporalL2Norm_pos_of_continuousOn htEnd hFOM hne
  have hsub : ContinuousOn (fun t ↦ xFOM t - xROM t) (Set.Icc 0 tEnd) := hFOM.sub hROM
  rw [relTemporalL2Error_def, div_eq_zero_iff]
  simp only [hpos.ne', or_false, temporalL2Norm_eq_zero_iff_of_continuousOn htEnd hsub, sub_eq_zero]
  exact ⟨fun h t ht ↦ (h t ht).symm, fun h t ht ↦ (h t ht).symm⟩

/-- **Bandwidth Scale Invariance of `relTemporalL2Error`** (Section 9.5, lines 1643–1670):
for `0 ≤ tEnd` and `νLo < νHi`, normalizing `Eg_FOM` and `Eg_ROM` via `groupSpectralEnergyDensity`
leaves `relTemporalL2Error` invariant. -/
theorem relTemporalL2Error_groupSpectralEnergyDensity {tEnd : ℝ} (htEnd : 0 ≤ tEnd) {νLo νHi : ℝ}
    (hν : νLo < νHi) (Eg_FOM Eg_ROM : ℝ → ℝ) :
    relTemporalL2Error tEnd (fun t ↦ groupSpectralEnergyDensity νLo νHi (Eg_FOM t))
      (fun t ↦ groupSpectralEnergyDensity νLo νHi (Eg_ROM t)) =
      relTemporalL2Error tEnd Eg_FOM Eg_ROM := by
  have hd : 0 < (νHi - νLo)⁻¹ := inv_pos.mpr (sub_pos.mpr hν)
  have hsub : (fun t ↦ groupSpectralEnergyDensity νLo νHi (Eg_FOM t) -
        groupSpectralEnergyDensity νLo νHi (Eg_ROM t)) =
      fun t ↦ (νHi - νLo)⁻¹ * (Eg_FOM t - Eg_ROM t) :=
    funext fun _ ↦ by simp only [groupSpectralEnergyDensity_def]; ring
  have hfom : (fun t ↦ groupSpectralEnergyDensity νLo νHi (Eg_FOM t)) =
      fun t ↦ (νHi - νLo)⁻¹ * Eg_FOM t :=
    funext fun _ ↦ by simp only [groupSpectralEnergyDensity_def, div_eq_mul_inv, mul_comm]
  rw [relTemporalL2Error_def, relTemporalL2Error_def, hsub, hfom,
    temporalL2Norm_smul htEnd, temporalL2Norm_smul htEnd, abs_of_pos hd,
    mul_div_mul_left _ _ hd.ne']

end SpectralDensityAndTemporalL2

/-! ### 5. Non-degenerate intended-domain wavefront and breakout witness -/

section WavefrontWitness

private def waveOpac (g : Fin 2) : ℝ := if g = 0 then 2 else 3 / 2
private def wavePole (g : Fin 2) : ℝ := 1 / 20 + waveOpac g
private def waveAngShape (g : Fin 2) (Ω : KineticTransport.UnitSphere 3) : ℝ :=
  wavePole g * (wavePole g - Ω.1.ofLp 0)⁻¹
private def waveIntensity (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) (t : ℝ) : ℝ :=
  waveAngShape g Ω * Real.exp (t / 20 - r.ofLp 0)

private lemma wavePole_sub_coord_pos (g : Fin 2) (Ω : KineticTransport.UnitSphere 3) :
    0 < wavePole g - Ω.1.ofLp 0 := by
  have hle := (abs_le.mp ((PiLp.norm_apply_le Ω.1 0).trans_eq (mem_sphere_zero_iff_norm.mp Ω.2))).2
  have hp : (31 / 20 : ℝ) ≤ wavePole g := by dsimp [wavePole, waveOpac]; fin_cases g <;> norm_num
  linarith

private lemma continuous_waveAngShape (g : Fin 2) : Continuous (waveAngShape g) :=
  continuous_const.mul ((continuous_const.sub
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val)).inv₀
    fun Ω ↦ (wavePole_sub_coord_pos g Ω).ne')

private lemma waveIntensity_hasDerivAt_time (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) (t : ℝ) :
    HasDerivAt (fun s ↦ waveIntensity g r Ω s) ((1 / 20) * waveIntensity g r Ω t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / 20 - r.ofLp 0) (1 / 20) t := by
    simpa using ((hasDerivAt_id t).div_const (20 : ℝ)).sub_const (r.ofLp 0)
  convert (hlin.exp).const_mul (waveAngShape g Ω) using 1 <;> [rfl; (dsimp [waveIntensity]; ring)]

private lemma waveIntensity_hasFDerivAt_space (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3))
    (Ω : KineticTransport.UnitSphere 3) (t : ℝ) :
    HasFDerivAt (fun x ↦ waveIntensity g x Ω t) ((-waveIntensity g r Ω t) •
      (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) r := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  have harg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ t / 20 - x.ofLp 0) (-L) r := by
    convert (L.hasFDerivAt (x := r)).neg.add_const (t / 20) using 1; ext x; dsimp [L]; ring
  have hexp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (t / 20 - x.ofLp 0))
      (Real.exp (t / 20 - r.ofLp 0) • (-L)) r := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_exp (t / 20 - r.ofLp 0)).comp_hasFDerivAt r harg
  convert hexp.const_smul (waveAngShape g Ω) using 1
  · rfl
  · ext v; simp only [smul_apply, neg_apply, smul_eq_mul]; dsimp [L, waveIntensity]; ring

private lemma integral_waveAngShape_pos (g : Fin 2) :
    0 < ∫ Ω, waveAngShape g Ω ∂(KineticTransport.sphereMeasure 3) := by
  have hpole : 0 < wavePole g := by dsimp [wavePole, waveOpac]; fin_cases g <;> norm_num
  have hupp : ∀ Ω : KineticTransport.UnitSphere 3,
      wavePole g / (wavePole g + 1) ≤ waveAngShape g Ω := fun Ω ↦ by
    have hc := (abs_le.mp ((PiLp.norm_apply_le Ω.1 0).trans_eq (mem_sphere_zero_iff_norm.mp Ω.2))).1
    dsimp [waveAngShape]; rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (wavePole_sub_coord_pos g Ω) (by linarith)) hpole.le
  have hint : Integrable (waveAngShape g) (KineticTransport.sphereMeasure 3) :=
    (continuous_waveAngShape g).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle := integral_mono (integrable_const (wavePole g / (wavePole g + 1))) hint hupp
  rw [integral_const, smul_eq_mul, ← KineticTransport.sphereArea_def,
    KineticTransport.sphereArea_three] at hle
  have h1 : 0 < wavePole g + 1 := by linarith
  exact lt_of_lt_of_le (by positivity) hle

private lemma integral_coord0_mul_waveAngShape_pos (g : Fin 2) :
    0 < ∫ Ω, Ω.1.ofLp 0 * waveAngShape g Ω ∂(KineticTransport.sphereMeasure 3) := by
  let a := wavePole g
  have ha : 0 < a := by dsimp [a, wavePole, waveOpac]; fin_cases g <;> norm_num
  have hc0 : Continuous fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
  have hint_lhs : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦
      Ω.1.ofLp 0 * waveAngShape g Ω) (KineticTransport.sphereMeasure 3) :=
    (hc0.mul (continuous_waveAngShape g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_c0 : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 0)
      (KineticTransport.sphereMeasure 3) :=
    hc0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sq : Integrable (fun Ω : KineticTransport.UnitSphere 3 ↦
      (1 / (a + 1)) * (Ω.1.ofLp 0 * Ω.1.ofLp 0)) (KineticTransport.sphereMeasure 3) :=
    ((hc0.mul hc0).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlow : ∀ Ω : KineticTransport.UnitSphere 3,
      Ω.1.ofLp 0 + (1 / (a + 1)) * (Ω.1.ofLp 0 * Ω.1.ofLp 0) ≤
        Ω.1.ofLp 0 * waveAngShape g Ω := fun Ω ↦ by
    have hden : 0 < a - Ω.1.ofLp 0 := wavePole_sub_coord_pos g Ω
    have hc := (abs_le.mp ((PiLp.norm_apply_le Ω.1 0).trans_eq (mem_sphere_zero_iff_norm.mp Ω.2))).1
    have hid : Ω.1.ofLp 0 * waveAngShape g Ω =
        Ω.1.ofLp 0 + (Ω.1.ofLp 0 * Ω.1.ofLp 0) * (a - Ω.1.ofLp 0)⁻¹ := by
      dsimp [waveAngShape, a]
      rw [← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_iff hden.ne',
        add_mul, div_mul_cancel₀ _ hden.ne']; ring
    rw [hid, one_div, mul_comm (a + 1)⁻¹]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (inv_anti₀ hden (by linarith)) (mul_self_nonneg _)) _
  have hle := integral_mono (hint_c0.fun_add hint_sq) hint_lhs hlow
  have hsq := KineticTransport.integral_sphere_coord_mul_coord (by omega : 1 ≤ 3) 0 0
  simp only [↓reduceIte, KineticTransport.sphereArea_three] at hsq
  rw [integral_add hint_c0 hint_sq, KineticTransport.integral_sphere_coord_eq_zero 0,
    zero_add, integral_const_mul, hsq] at hle
  have h1 : 0 < a + 1 := by linarith
  exact lt_of_lt_of_le (by positivity) hle

private lemma waveIntensity_satisfiesBTE :
    let ϰ : Fin 2 → ℝ → ℝ := fun g _ ↦ waveOpac g
    let B : Fin 2 → ℝ → ℝ := fun g θ ↦ (wavePole g / waveOpac g) * θ ^ 4
    let T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun r t ↦ Real.exp ((t / 20 - r.ofLp 0) / 4)
    SatisfiesMultigroupBTE 1 waveIntensity T ϰ B Set.univ 3 := by
  rw [satisfiesMultigroupBTE_iff]; intro g r _ Ω t _
  have hT4 : (Real.exp ((t / 20 - r.ofLp 0) / 4)) ^ 4 = Real.exp (t / 20 - r.ofLp 0) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hdr : advectiveDeriv (fun x ↦ waveIntensity g x Ω t) r Ω =
      -waveIntensity g r Ω t * Ω.1.ofLp 0 := by
    rw [advectiveDeriv_def, (waveIntensity_hasFDerivAt_space g r Ω t).fderiv,
      smul_apply, smul_eq_mul]; rfl
  rw [(waveIntensity_hasDerivAt_time g r Ω t).deriv, hdr]
  dsimp [waveIntensity, waveAngShape]; rw [hT4]
  have hden_ne : wavePole g - Ω.1.ofLp 0 ≠ 0 := (wavePole_sub_coord_pos g Ω).ne'
  have hop_ne : waveOpac g ≠ 0 := by dsimp [waveOpac]; fin_cases g <;> norm_num
  have hcomb : 1 / 1 * (1 / 20 * (wavePole g * (wavePole g - Ω.1.ofLp 0)⁻¹ *
        Real.exp (t / 20 - r.ofLp 0))) +
      -(wavePole g * (wavePole g - Ω.1.ofLp 0)⁻¹ * Real.exp (t / 20 - r.ofLp 0)) * Ω.1.ofLp 0 +
      waveOpac g * (wavePole g * (wavePole g - Ω.1.ofLp 0)⁻¹ * Real.exp (t / 20 - r.ofLp 0)) =
      ((1 / 20 + waveOpac g - Ω.1.ofLp 0) * (wavePole g - Ω.1.ofLp 0)⁻¹) *
        (wavePole g * Real.exp (t / 20 - r.ofLp 0)) := by ring
  rw [hcomb, show 1 / 20 + waveOpac g = wavePole g from rfl, mul_inv_cancel₀ hden_ne,
    one_mul, ← mul_assoc (waveOpac g), mul_div_cancel₀ _ hop_ne]

private lemma waveIntensity_dt_cont (g : Fin 2) (r : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun p : ℝ × KineticTransport.UnitSphere 3 ↦
      deriv (fun τ ↦ waveIntensity g r p.2 τ) p.1) := by
  rw [show (fun p : ℝ × KineticTransport.UnitSphere 3 ↦
      deriv (fun τ ↦ waveIntensity g r p.2 τ) p.1) =
      fun p ↦ (1 / 20) * (waveAngShape g p.2 * Real.exp (p.1 / 20 - r.ofLp 0)) from
    funext fun p ↦ (waveIntensity_hasDerivAt_time g r p.2 p.1).deriv]
  exact continuous_const.mul (((continuous_waveAngShape g).comp continuous_snd).mul
    (Real.continuous_exp.comp ((continuous_fst.div_const 20).sub continuous_const)))

private lemma waveIntensity_dr_cont (g : Fin 2) (t : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
      fderiv ℝ (fun y ↦ waveIntensity g y p.2 t) p.1) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin 3) × KineticTransport.UnitSphere 3 ↦
      fderiv ℝ (fun y ↦ waveIntensity g y p.2 t) p.1) =
      fun p ↦ (-(waveAngShape g p.2 * Real.exp (t / 20 - p.1.ofLp 0))) •
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) from
    funext fun p ↦ (waveIntensity_hasFDerivAt_space g p.1 p.2 t).fderiv]
  exact ((((continuous_waveAngShape g).comp continuous_snd).mul (Real.continuous_exp.comp
    (continuous_const.sub ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
      continuous_fst)))).neg).smul continuous_const

/-- **Non-Degenerate Intended-Domain Wavefront & Breakout Witness (`G = 2`, `6 cm × 6 cm`,
`t ∈ [0, 3]`)**:
there exist a strictly increasing positive two-group frequency grid `ν : Fin 3 → ℝ`, distinct group
opacities `ϰ 1 < ϰ 0`, radiation constant `aR > 0`, Planckians `B`, material energy `ε`,
right-propagating anisotropic intensities `I`, and material temperature `T` on the Fleck–Cummings
geometry (`xR = 6`, `LR = 6`, `tEnd = 3`) simultaneously satisfying `SatisfiesMultigroupBTE`,
`SatisfiesMEB`, `SatisfiesMultigroupLOQD`, `SatisfiesEffectiveGreyLOQD`,
`SatisfiesEffectiveGreyMEB`, and right-boundary `SatisfiesEffectiveGreyBC` with outward normal
`unitDir3DX`, strict temporal increase of `rightBoundaryAvgFlux`, `rightBoundaryAvgEnergy`, and
`rightBoundaryAvgTemp`, strictly interior `radiationBreakoutTime ∈ Set.Ioo 0 3` attaining the
detection threshold, exact `totalRadEnergy` recovery from `groupSpectralEnergyDensity`, and strictly
positive `temporalL2Norm` on `[0, 3]`. -/
theorem exists_nontrivial_wavefront_diagnostics_witness :
    ∃ (ν : Fin 3 → ℝ) (aR threshold : ℝ)
      (I : Fin 2 → EuclideanSpace ℝ (Fin 3) → KineticTransport.UnitSphere 3 → ℝ → ℝ)
      (T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (ϰ B : Fin 2 → ℝ → ℝ) (ε : ℝ → ℝ)
      (dGamma : Set (EuclideanSpace ℝ (Fin 3)))
      (nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      let E := fun g ↦ radEnergyDensity 1 (I g)
      let F := fun g ↦ radFlux (I g)
      let f := fun g ↦ eddingtonTensor (I g)
      let β := fun g r t ↦ boundaryFactor (nGamma r) (I g) r t
      let fluxIn := fun g r t ↦ inflowHalfFlux (nGamma r) (I g) r t
      let fluxAvg := rightBoundaryAvgFlux (totalRadFlux F) 6 6
      let energyAvg := rightBoundaryAvgEnergy (totalRadEnergy E) 6 6
      let tempAvg := rightBoundaryAvgTemp T 6 6
      0 < ν 0 ∧ StrictMono ν ∧ 0 < aR ∧ ϰ 1 0 < ϰ 0 0 ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 6, planarPoint3D 6 y ∈ dGamma ∧
        nGamma (planarPoint3D 6 y) = unitDir3DX) ∧
      SatisfiesMultigroupBTE 1 I T ϰ B Set.univ 3 ∧ SatisfiesMEB I T ε ϰ B Set.univ 3 ∧
      SatisfiesMultigroupLOQD 1 E F f T ϰ B Set.univ 3 ∧
      SatisfiesEffectiveGreyLOQD 1 aR (totalRadEnergy E) (totalRadFlux F)
        (greyEddingtonTensor E f) (greyOpacityE ϰ T E) (greyOpacityB ϰ B T)
        (greyOpacityFluxDiag ϰ T F) (greyCompensationVec ϰ T E F) T Set.univ 3 ∧
      SatisfiesEffectiveGreyBC 1 (totalRadEnergy E) (totalRadFlux F)
        (greyBoundaryFactor β E) (totalInflowHalfFlux fluxIn) dGamma nGamma 3 ∧
      SatisfiesEffectiveGreyMEB 1 aR (totalRadEnergy E)
        (greyOpacityE ϰ T E) (greyOpacityB ϰ B T) T ε Set.univ 3 ∧
      StrictMonoOn fluxAvg (Set.Icc 0 3) ∧ StrictMonoOn energyAvg (Set.Icc 0 3) ∧
      StrictMonoOn tempAvg (Set.Icc 0 3) ∧
      radiationBreakoutTime fluxAvg 3 threshold ∈ Set.Ioo (0 : ℝ) 3 ∧
      fluxAvg (radiationBreakoutTime fluxAvg 3 threshold) = threshold ∧
      (∀ r t, ∑ g : Fin 2, (ν g.succ - ν g.castSucc) *
        groupSpectralEnergyDensity (ν g.castSucc) (ν g.succ) (E g r t) = totalRadEnergy E r t) ∧
      (∀ g : Fin 2, 0 < temporalL2Norm 3 (fun t ↦
        groupSpectralEnergyDensity (ν g.castSucc) (ν g.succ) (E g (planarPoint3D 6 0) t))) := by
  let ν : Fin 3 → ℝ := ![1, 2, 4]
  let ϰ : Fin 2 → ℝ → ℝ := fun g _ ↦ waveOpac g
  let B : Fin 2 → ℝ → ℝ := fun g θ ↦ (wavePole g / waveOpac g) * θ ^ 4
  let aR : ℝ := 4 * Real.pi * (wavePole 0 / waveOpac 0 + wavePole 1 / waveOpac 1)
  let I := waveIntensity
  let T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun r t ↦ Real.exp ((t / 20 - r.ofLp 0) / 4)
  let J : Fin 2 → ℝ := fun g ↦ ∫ Ω, waveAngShape g Ω ∂(KineticTransport.sphereMeasure 3)
  let K : Fin 2 → ℝ := fun g ↦
    ∫ Ω, Ω.1.ofLp 0 * waveAngShape g Ω ∂(KineticTransport.sphereMeasure 3)
  let cMEB : ℝ := ∑ g : Fin 2, waveOpac g * (J g - 4 * Real.pi * (wavePole g / waveOpac g))
  let ε : ℝ → ℝ := fun θ ↦ 20 * cMEB * θ ^ 4
  let dGamma : Set (EuclideanSpace ℝ (Fin 3)) := {r | r.ofLp 0 = 6}
  let nGamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ unitDir3DX
  let fluxAvg := rightBoundaryAvgFlux (totalRadFlux fun g ↦ radFlux (I g)) 6 6
  let threshold : ℝ := (fluxAvg 0 + fluxAvg 3) / 2
  have hν_mono : StrictMono ν := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [ν] at hij ⊢; norm_num
  have hT_pow4 : ∀ r t, (T r t) ^ 4 = Real.exp (t / 20 - r.ofLp 0) := fun r t ↦ by
    dsimp [T]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hI_cont : ∀ g r s, Continuous (fun Ω ↦ I g r Ω s) :=
    fun g _ _ ↦ (continuous_waveAngShape g).mul continuous_const
  have hI_int : ∀ g r s, Integrable (fun Ω ↦ I g r Ω s) (KineticTransport.sphereMeasure 3) :=
    fun g r s ↦ (hI_cont g r s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hφ_eval : ∀ g r t, zerothMoment (I g) r t = J g * Real.exp (t / 20 - r.ofLp 0) :=
    fun g r t ↦ by rw [zerothMoment_def]; dsimp [I, waveIntensity, J]; exact integral_mul_const _ _
  have hφ_pos : ∀ g r t, 0 < zerothMoment (I g) r t := fun g r t ↦ by
    rw [hφ_eval]; exact mul_pos (integral_waveAngShape_pos g) (Real.exp_pos _)
  have hE_eval : ∀ g r t, radEnergyDensity 1 (I g) r t = J g * Real.exp (t / 20 - r.ofLp 0) :=
    fun g r t ↦ by rw [radEnergyDensity_eq_inv_mul_zerothMoment, hφ_eval, div_one, one_mul]
  have hEtot_pos : ∀ r t, 0 < totalRadEnergy (fun g ↦ radEnergyDensity 1 (I g)) r t :=
    fun r t ↦ totalRadEnergy_pos fun g ↦ radEnergyDensity_pos zero_lt_one (hφ_pos g r t)
  have hFx_eval : ∀ g r t, ⟪unitDir3DX, radFlux (I g) r t⟫_ℝ =
      K g * Real.exp (t / 20 - r.ofLp 0) := fun g r t ↦ by
    rw [inner_unitDir3DX, radFlux_ofLp (hI_int g r t) 0,
      show (fun Ω : KineticTransport.UnitSphere 3 ↦ Ω.1.ofLp 0 * I g r Ω t) =
        fun Ω ↦ (Ω.1.ofLp 0 * waveAngShape g Ω) * Real.exp (t / 20 - r.ofLp 0) from
        funext fun _ ↦ by dsimp [I, waveIntensity]; ring,
      integral_mul_const]
  have hB_sum_ne : ∀ r ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ t ∈ Set.Icc (0 : ℝ) 3, ∑ g : Fin 2, B g (T r t) ≠ 0 := fun r _ t _ ↦ by
    rw [Fin.sum_univ_two]; dsimp [B, wavePole, waveOpac]
    have h4 : 0 < (T r t) ^ 4 := by rw [hT_pow4]; exact Real.exp_pos _
    positivity
  have hPlanck_sum : ∀ r ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ t ∈ Set.Icc (0 : ℝ) 3, 4 * Real.pi * ∑ g : Fin 2, B g (T r t) = 1 * aR * (T r t) ^ 4 :=
    fun _ _ _ _ ↦ by rw [Fin.sum_univ_two]; dsimp [B, aR]; ring
  have hBTE : SatisfiesMultigroupBTE 1 I T ϰ B Set.univ 3 := waveIntensity_satisfiesBTE
  have hMEB : SatisfiesMEB I T ε ϰ B Set.univ 3 := by
    rw [satisfiesMEB_iff]; intro r _ t _
    have hlin : HasDerivAt (fun s : ℝ ↦ s / 20 - r.ofLp 0) (1 / 20) t := by
      simpa using ((hasDerivAt_id t).div_const (20 : ℝ)).sub_const (r.ofLp 0)
    have hd : HasDerivAt (fun s : ℝ ↦ 20 * cMEB * Real.exp (s / 20 - r.ofLp 0))
        (cMEB * Real.exp (t / 20 - r.ofLp 0)) t := by
      convert (hlin.exp).const_mul (20 * cMEB) using 1; ring
    have harea : (KineticTransport.sphereMeasure 3).real Set.univ = 4 * Real.pi := by
      rw [← KineticTransport.sphereArea_def, KineticTransport.sphereArea_three]
    rw [show (fun s ↦ ε (T r s)) = fun s ↦ 20 * cMEB * Real.exp (s / 20 - r.ofLp 0) from
      funext fun s ↦ by dsimp [ε]; rw [hT_pow4 r s], hd.deriv]
    dsimp [cMEB]; rw [Finset.sum_mul]; symm
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [integral_const_mul, integral_sub (hI_int g r t) (integrable_const _),
      integral_const, smul_eq_mul, harea, ← zerothMoment_def, hφ_eval]
    dsimp [ϰ, B]; rw [hT_pow4 r t]; ring
  have hLOQD := satisfiesMultigroupLOQD_of_satisfiesMultigroupBTE one_ne_zero hBTE
    (fun g r _ t _ ↦ (hφ_pos g r t).ne')
    (fun g r _ _ _ ↦ Eventually.of_forall fun s ↦ hI_cont g r s)
    (fun g r _ _ _ ↦ Eventually.of_forall fun s Ω ↦
      (waveIntensity_hasDerivAt_time g r Ω s).differentiableAt)
    (fun g r _ _ _ _ ↦ (waveIntensity_dt_cont g r).continuousAt)
    (fun g _ _ t _ ↦ Eventually.of_forall fun x ↦ hI_cont g x t)
    (fun g _ _ t _ ↦ Eventually.of_forall fun x Ω ↦
      (waveIntensity_hasFDerivAt_space g x Ω t).differentiableAt)
    (fun g _ _ t _ _ ↦ (waveIntensity_dr_cont g t).continuousAt)
  have hGreyLOQD := satisfiesEffectiveGreyLOQD_of_satisfiesMultigroupBTE one_ne_zero hBTE
    (fun g r _ t _ ↦ (hφ_pos g r t).ne') (fun r _ t _ ↦ (hEtot_pos r t).ne') hB_sum_ne hPlanck_sum
    (fun g r _ _ _ ↦ Eventually.of_forall fun s ↦ hI_cont g r s)
    (fun g r _ _ _ ↦ Eventually.of_forall fun s Ω ↦
      (waveIntensity_hasDerivAt_time g r Ω s).differentiableAt)
    (fun g r _ _ _ _ ↦ (waveIntensity_dt_cont g r).continuousAt)
    (fun g _ _ t _ ↦ Eventually.of_forall fun x ↦ hI_cont g x t)
    (fun g _ _ t _ ↦ Eventually.of_forall fun x Ω ↦
      (waveIntensity_hasFDerivAt_space g x Ω t).differentiableAt)
    (fun g _ _ t _ _ ↦ (waveIntensity_dr_cont g t).continuousAt)
  have hGreyMEB := satisfiesEffectiveGreyMEB_of_satisfiesMEB one_ne_zero hMEB
    (fun g r _ t _ ↦ hI_int g r t) (fun r _ t _ ↦ (hEtot_pos r t).ne') hB_sum_ne hPlanck_sum
  have hLOQDBC := satisfiesMultigroupLOQDBC_of_miftenLarsen one_ne_zero
    (Iin := I) (dGamma := dGamma) (nGamma := nGamma) (tEnd := 3)
    (by rw [satisfiesBTEInflowBC_iff]; intro _ _ _ _ _ _ _; rfl) (fun _ _ ↦ unitDir3DX_ne_zero)
    (fun g r _ t _ ↦ hI_int g r t) (fun g r _ t _ ↦ (hφ_pos g r t).ne')
  have hGreyBC := satisfiesEffectiveGreyBC_of_satisfiesMultigroupLOQDBC hLOQDBC
    (fun r _ t _ ↦ (hEtot_pos r t).ne')
  have hfluxAvg_eq : fluxAvg = fun t ↦ (K 0 + K 1) * Real.exp (t / 20 - 6) := funext fun t ↦ by
    dsimp [fluxAvg]; rw [rightBoundaryAvgFlux_def,
      show (fun y ↦ ⟪unitDir3DX, totalRadFlux (fun g ↦ radFlux (I g)) (planarPoint3D 6 y) t⟫_ℝ) =
        fun _ ↦ (K 0 + K 1) * Real.exp (t / 20 - 6) from funext fun y ↦ by
        rw [totalRadFlux_def, Fin.sum_univ_two, inner_add_right, hFx_eval 0, hFx_eval 1,
          planarPoint3D_ofLp_zero]; ring,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have henergyAvg_eq : rightBoundaryAvgEnergy
      (totalRadEnergy fun g ↦ radEnergyDensity 1 (I g)) 6 6 =
      fun t ↦ (J 0 + J 1) * Real.exp (t / 20 - 6) := funext fun t ↦ by
    rw [rightBoundaryAvgEnergy_def,
      show (fun y ↦ totalRadEnergy (fun g ↦ radEnergyDensity 1 (I g)) (planarPoint3D 6 y) t) =
        fun _ ↦ (J 0 + J 1) * Real.exp (t / 20 - 6) from funext fun y ↦ by
        rw [totalRadEnergy_def, Fin.sum_univ_two, hE_eval 0, hE_eval 1,
          planarPoint3D_ofLp_zero]; ring,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have htempAvg_eq : rightBoundaryAvgTemp T 6 6 = fun t ↦ Real.exp ((t / 20 - 6) / 4) :=
    funext fun t ↦ by
      rw [rightBoundaryAvgTemp_def, show (fun y ↦ T (planarPoint3D 6 y) t) =
        fun _ ↦ Real.exp ((t / 20 - 6) / 4) from rfl,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hflux_mono : StrictMono fluxAvg := fun _ _ ht ↦ by
    rw [hfluxAvg_eq]; exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith))
      (add_pos (integral_coord0_mul_waveAngShape_pos 0) (integral_coord0_mul_waveAngShape_pos 1))
  have henergy_mono : StrictMono
      (rightBoundaryAvgEnergy (totalRadEnergy fun g ↦ radEnergyDensity 1 (I g)) 6 6) :=
    fun _ _ ht ↦ by
      rw [henergyAvg_eq]; exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith))
        (add_pos (integral_waveAngShape_pos 0) (integral_waveAngShape_pos 1))
  have htemp_mono : StrictMono (rightBoundaryAvgTemp T 6 6) := fun _ _ ht ↦ by
    rw [htempAvg_eq]; exact Real.exp_lt_exp.mpr (by linarith)
  have hflux_cont : ContinuousOn fluxAvg (Set.Icc 0 3) := by
    rw [hfluxAvg_eq]; exact (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.div_const 20).sub continuous_const))).continuousOn
  have h03 : fluxAvg 0 < fluxAvg 3 := hflux_mono (by norm_num)
  have htb_bds : fluxAvg 0 < threshold ∧ threshold < fluxAvg 3 := by
    dsimp [threshold]; constructor <;> linarith
  refine ⟨ν, aR, threshold, I, T, ϰ, B, ε, dGamma, nGamma, by simp [ν], hν_mono,
    by dsimp [aR, wavePole, waveOpac]; positivity, by dsimp [ϰ, waveOpac]; norm_num,
    fun _ _ ↦ ⟨rfl, rfl⟩, hBTE, hMEB, hLOQD, hGreyLOQD, hGreyBC, hGreyMEB,
    hflux_mono.strictMonoOn _, henergy_mono.strictMonoOn _, htemp_mono.strictMonoOn _,
    radiationBreakoutTime_mem_Ioo (by norm_num) hflux_cont htb_bds.1 htb_bds.2,
    (radiationBreakoutTime_mem_and_attains (by norm_num) hflux_cont
      htb_bds.1.le htb_bds.2.le).2.2.2.1,
    fun r t ↦ sum_bandwidth_mul_groupSpectralEnergyDensity
      (fun g ↦ hν_mono Fin.castSucc_lt_succ) _ r t,
    fun g ↦ ?_⟩
  have hg_cont : ContinuousOn (fun t ↦ groupSpectralEnergyDensity (ν g.castSucc) (ν g.succ)
      (radEnergyDensity 1 (I g) (planarPoint3D 6 0) t)) (Set.Icc 0 3) := by
    have hfn : (fun t ↦ groupSpectralEnergyDensity (ν g.castSucc) (ν g.succ)
        (radEnergyDensity 1 (I g) (planarPoint3D 6 0) t)) =
        fun t ↦ (J g * Real.exp (t / 20 - 6)) / (ν g.succ - ν g.castSucc) := funext fun t ↦ by
      rw [groupSpectralEnergyDensity_def, hE_eval, planarPoint3D_ofLp_zero]
    rw [hfn]
    exact ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.div_const 20).sub continuous_const))).div_const _).continuousOn
  exact temporalL2Norm_pos_of_continuousOn (by norm_num) hg_cont
    ⟨0, ⟨le_rfl, by norm_num⟩, (groupSpectralEnergyDensity_pos (hν_mono Fin.castSucc_lt_succ)
      (radEnergyDensity_pos zero_lt_one (hφ_pos g (planarPoint3D 6 0) 0))).ne'⟩

end WavefrontWitness

attribute [nolint defsWithUnderscore] fleckCummingsHeatCapacity groupMidpointFreq fcFreqGrid
  fcTestMesh relEuclideanError relPiL2Error planarPoint3D unitDir3DX rightBoundaryAvgFlux
  rightBoundaryAvgEnergy rightBoundaryAvgTemp relRightBoundaryAvgEnergyError radiationBreakoutTime
  groupSpectralEnergyDensity temporalL2Norm relTemporalL2Error

end Papers.arxiv_2308_15375
