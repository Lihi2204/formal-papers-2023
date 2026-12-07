module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braulio Mora, Alexander Von Moll, Isaac
   Weintraub, David W. Casbeer, and Animesh Chakravarthy, "Escape from an Orbiting Pursuer with a
   Nonzero Capture Radius", arXiv:2310.01203 (v1), https://arxiv.org/abs/2310.01203v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01203.CaptureTypes
public import Papers.arxiv_2310_01203.WorstCaseCapture

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Unified Capture-Range Comparisons and Parametric Sensitivity Study

Unified range comparisons across point, exit-point, tangent, and touch-and-go capture together
with the parametric sensitivity laws for speed ratio, capture radius, and initial evader location
in `arXiv:2310.01203v1`, proved in Lean with standard axioms on `EuclideanSpace ℝ (Fin 2)`:

* **Unified worst-case capture comparisons**: bridges connecting `aimAngle`, `pcRange`, `excRange`,
  `tacRange`, and `excTerminalDistRate` to `worstCaseRange`, `worstCaseInitialAngle`, and
  `IsTouchAndGoCapture`, culminating in the three-way strict ordering
  `tacRange < excRange < worstCaseRange` at the benchmark configuration.
* **Radial and endpoint exit-point capture optimality**: exact characterization of global
  exit-point capture optimality at the origin (`worstCaseRange = excRange` if and only if
  `ρ ^ 2 * (vE ^ 2 + vP ^ 2) ≤ 4 * R ^ 2 * vP ^ 2`), exact optimality along the horizontal axis at
  both `ψE = 0` and `ψE = π`, and open-neighborhood stability of exit-point capture around `ψE = 0`
  and `ψE = π`.
* **Parametric study — speed ratio**: Topkis supermodularity of
  optimal capture times (`t₁* ≤ t₂*`) and radial evader norms
  (`‖evaderPos ... t₁*‖ ≤ ‖evaderPos ... t₂*‖`), showing capture approaches `containmentRing R` as
  the speed ratio increases.
* **Parametric study — capture radius**: boundary-annulus confinement
  `R - ρ ≤ ‖evaderPos ... t*‖ ≤ R`, right-hand continuity `worstCaseRange → pcRange` as `ρ → 0+`,
  and existence of a positive threshold `ρ₀ > 0` whenever `‖pE0‖ < (vP / vE) * R` below which every
  heading realizes pure exit-point capture.
* **Parametric study — initial evader location**: uniform small-norm threshold `r₀ > 0` whenever
  `ρ ^ 2 * (vE ^ 2 + vP ^ 2) < 4 * R ^ 2 * vP ^ 2` inside which every initial location `‖pE0‖ < r₀`
  and every heading `ψE` realizes pure exit-point capture on `containmentRing R`.

## Main declarations

* `Papers.arxiv_2310_01203.worstCaseInitialAngle_eq_aimAngle_sub`,
  `Papers.arxiv_2310_01203.excRange_le_worstCaseRange`,
  `Papers.arxiv_2310_01203.tacRange_le_worstCaseRange`,
  `Papers.arxiv_2310_01203.strict_tgc_of_excTerminalDistRate_pos`,
  `Papers.arxiv_2310_01203.benchmark_tac_lt_exc_lt_worstCase`.
* `Papers.arxiv_2310_01203.worstCaseRange_eq_excRange_of_radial_exit`,
  `Papers.arxiv_2310_01203.worstCaseRange_zero_eq_excRange_iff`,
  `Papers.arxiv_2310_01203.worstCaseRange_evaderAxisInit_zero_eq_excRange`,
  `Papers.arxiv_2310_01203.worstCaseRange_evaderAxisInit_pi_eq_excRange`,
  `Papers.arxiv_2310_01203.eventually_worstCaseRange_eq_excRange_nhds`,
  `Papers.arxiv_2310_01203.exists_nhds_zero_and_pi_pure_exc`,
  `Papers.arxiv_2310_01203.benchmark_heading_regime_exc_and_tgc`.
* `Papers.arxiv_2310_01203.norm_evaderPos_mem_Icc_of_mem_captureConfigSet`,
  `Papers.arxiv_2310_01203.optimal_captureTime_and_norm_mono_vP`.
* `Papers.arxiv_2310_01203.worstCaseRange_tendsto_pcRange_as_rho_zero`,
  `Papers.arxiv_2310_01203.exists_pos_rho_pure_exc_of_norm_lt`.
* `Papers.arxiv_2310_01203.exists_pos_radius_pure_exc_all_headings`.

## Source correspondence

* `ContainmentRingMoraACC24.tex`
  (Section III-B, lines 391–406):
  `worstCaseInitialAngle_eq_aimAngle_sub`, `excRange_le_worstCaseRange`,
  `tacRange_le_worstCaseRange`, `strict_tgc_of_excTerminalDistRate_pos`,
  `benchmark_tac_lt_exc_lt_worstCase`, `worstCaseRange_eq_excRange_of_radial_exit`,
  `worstCaseRange_evaderAxisInit_zero_eq_excRange`,
  `worstCaseRange_evaderAxisInit_pi_eq_excRange`, `eventually_worstCaseRange_eq_excRange_nhds`,
  `exists_nhds_zero_and_pi_pure_exc`, `benchmark_heading_regime_exc_and_tgc`.
* `ContainmentRingMoraACC24.tex`
  (Section IV, lines 407–431): `worstCaseRange_mono_pursuerSpeed`,
  `norm_evaderPos_mem_Icc_of_mem_captureConfigSet`, `optimal_captureTime_and_norm_mono_vP`,
  `worstCaseRange_tendsto_pcRange_as_rho_zero`, `exists_pos_rho_pure_exc_of_norm_lt`,
  `worstCaseRange_zero_eq_excRange_iff`, `exists_pos_radius_pure_exc_all_headings`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_01203

open Filter Metric Set
open scoped EuclideanGeometry InnerProductSpace Real Topology

/-! ### Private Planar Helpers -/

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-! ### Section 1: Unified Capture-Range Bridges and Three-Way Comparison -/

/-- Expressing `worstCaseInitialAngle` as `aimAngle` minus `a * worstCaseRange`. -/
theorem worstCaseInitialAngle_eq_aimAngle_sub (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a ψE : ℝ) :
    worstCaseInitialAngle pE0 R ρ vP vE a ψE =
      aimAngle pE0 R ψE - a * worstCaseRange pE0 R ρ vP vE a ψE := by
  rw [worstCaseInitialAngle_def, aimAngle_def]

/-- Exit-point capture range never exceeds `worstCaseRange` when `‖pE0‖ + ρ < R`, `0 ≤ ρ`,
`0 < vE`, and `a ^ 2 = 1`. -/
theorem excRange_le_worstCaseRange {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE : ℝ}
    (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    excRange pE0 R ρ vP vE ψE ≤ worstCaseRange pE0 R ρ vP vE a ψE := by
  have hge := worstCaseRange_ge_exit_chord (vP := vP) (a := a) (ψE := ψE) h_init hρ hvE ha
  rw [excRange_def, excOffsetAngle_def, speedRatio_def]
  linarith [show vP / vE * exitDist pE0 R ψE / R = (vP / vE) * (exitDist pE0 R ψE / R) by ring]

/-- Tangent capture range never exceeds `worstCaseRange` along the horizontal axis whenever
`0 ≤ r`, `0 ≤ ρ`, `r + ρ < R`, `0 ≤ vP`, `vP < vE`, `a ^ 2 = 1`, and
`tacDist r R ρ a ψE ≤ exitDist (evaderAxisInit r) R ψE`. -/
theorem tacRange_le_worstCaseRange {r R ρ vP vE a ψE : ℝ} (hr0 : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hrR : r + ρ < R) (hvP0 : 0 ≤ vP) (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hle : tacDist r R ρ a ψE ≤ exitDist (evaderAxisInit r) R ψE) :
    tacRange r R ρ vP vE a ψE ≤ worstCaseRange (evaderAxisInit r) R ρ vP vE a ψE := by
  have hvE : 0 < vE := lt_of_le_of_lt hvP0 hvP
  have hR : 0 < R := by linarith
  have hr_abs : |r| < R := by rw [abs_of_nonneg hr0]; linarith
  have h_init : ‖evaderAxisInit r‖ + ρ < R := by
    rw [norm_evaderAxisInit, abs_of_nonneg hr0]; exact hrR
  have hp : ‖evaderAxisInit r‖ < R := by linarith
  have hdisc : 0 ≤ tacDiscriminant r R ρ a ψE :=
    (tacDiscriminant_pos_of_add_lt hr0 hρ hrR ha ψE).le
  have hcap_at :=
    capturesAt_iff.mp (capturesAt_tacInitialAngle (vP := vP) hr0 hρ hrR hvE ha hle)
  have hlos : losDist (tacPursuerPoint r R ρ a ψE)
      (evaderPos (evaderAxisInit r) vE ψE (tacDist r R ρ a ψE / vE)) ≤ ρ := by
    rw [← pursuerPos_tacInitialAngle hr_abs hρ hvE ha hdisc]; exact hcap_at.2
  have hinner_pos := inner_exitPoint_pos_of_capture h_init hρ hvE hcap_at.1
    (tacPursuerPoint_mem_containmentRing hR.le hdisc ha) hlos
  rw [exitPoint_eq_smul_unitDir_aimAngle hp ψE,
    tacPursuerPoint_eq_smul_unitDir_tacFinalAngle hr_abs hρ ha hdisc,
    inner_smul_left, inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir] at hinner_pos
  simp only [conj_trivial] at hinner_pos
  have hcos_pos : 0 < Real.cos (tacOffsetAngle r R ρ a ψE) := by
    rw [show aimAngle (evaderAxisInit r) R ψE - tacFinalAngle r R ρ a ψE =
      a * tacOffsetAngle r R ρ a ψE by rw [tacFinalAngle_def]; ring] at hinner_pos
    have hcos_a : Real.cos (a * tacOffsetAngle r R ρ a ψE) =
        Real.cos (tacOffsetAngle r R ρ a ψE) := by
      rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp
    rw [hcos_a] at hinner_pos; nlinarith [mul_pos hR hR]
  have hφ_pi : tacOffsetAngle r R ρ a ψE ≤ Real.pi := by
    rw [tacOffsetAngle_def]
    exact chordOffsetAngle_le_pi hR (tacChordLen_nonneg _ _ _ _ _)
      (tacChordLen_le_two_mul hr_abs ha hdisc)
  have hφ_lt : tacOffsetAngle r R ρ a ψE < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hle_cos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hφ_pi hge
    rw [Real.cos_pi_div_two] at hle_cos; linarith
  have hterm_le : speedRatio vP vE * tacDist r R ρ a ψE / R ≤ 2 := by
    have hsr_le : speedRatio vP vE ≤ 1 := by rw [speedRatio_def]; exact (div_le_one hvE).mpr hvP.le
    have h1 := exitDist_le_add_norm hp ψE
    rw [norm_evaderAxisInit, abs_of_nonneg hr0] at h1
    have hprod := (mul_le_mul hsr_le hle (tacDist_pos_of_add_lt hr0 hρ hrR ha ψE).le
      zero_le_one).trans (by linarith : 1 * exitDist (evaderAxisInit r) R ψE ≤ 2 * R)
    exact (div_le_iff₀ hR).mpr hprod
  have hδ_lt : tacRange r R ρ vP vE a ψE < 3 * Real.pi / 2 := by
    rw [tacRange_def]; linarith [Real.two_le_pi]
  have hcap : CapturesBeforeEscape (evaderAxisInit r) R ρ vP vE a ψE
      (Real.arctan2 (exitPoint (evaderAxisInit r) R ψE 1)
        (exitPoint (evaderAxisInit r) R ψE 0) - a * tacRange r R ρ vP vE a ψE) := by
    rw [← aimAngle_def, ← tacInitialAngle_eq_sub_mul_tacRange]
    exact capturesBeforeEscape_tacInitialAngle hr0 hρ hrR hvE ha hle
  exact le_worstCaseRange_of_capturesBeforeEscape h_init hρ hvP0 hvE ha hδ_lt hcap

/-- Strictly positive terminal distance rate `0 < excTerminalDistRate R ρ vP vE a pE0 ψE` implies
`excRange < worstCaseRange` and interior `IsTouchAndGoCapture` along `worstCaseInitialAngle`. -/
theorem strict_tgc_of_excTerminalDistRate_pos {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hrate : 0 < excTerminalDistRate R ρ vP vE a pE0 ψE) :
    excRange pE0 R ρ vP vE ψE < worstCaseRange pE0 R ρ vP vE a ψE ∧
      ∃ t ∈ Set.Ioo 0 (exitTime pE0 R vE ψE),
        IsTouchAndGoCapture pE0 R ρ vP vE a ψE
          (worstCaseInitialAngle pE0 R ρ vP vE a ψE) t := by
  have hvE : 0 < vE := lt_of_le_of_lt hvP0 hvP
  obtain ⟨t₁, t₂, ht₁_pos, ht₁_lt_t₂, ht₂_lt, _, hlos_lt⟩ :=
    exists_earlier_strict_capture_of_excTerminalDistRate_pos (by linarith) hρ
      (by linarith [norm_nonneg pE0]) hvE ha h_init hrate
  have hlt : excRange pE0 R ρ vP vE ψE < worstCaseRange pE0 R ρ vP vE a ψE := by
    refine lt_of_le_of_ne (excRange_le_worstCaseRange h_init hρ.le hvE ha) fun heq ↦ ?_
    have hge := losDist_ge_rho_of_worstCaseInitialAngle (vP := vP) (a := a) (ψE := ψE) (s := t₂)
      h_init hρ.le hvP0 hvP ha ⟨by linarith, ht₂_lt.le⟩
    rw [worstCaseInitialAngle_eq_aimAngle_sub, ← heq, ← excInitialAngle_eq_sub_mul_excRange] at hge
    linarith
  have hlt_chord : chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R) <
      worstCaseRange pE0 R ρ vP vE a ψE := by
    linarith [show excRange pE0 R ρ vP vE ψE =
      chordOffsetAngle R ρ + (vP / vE) * (exitDist pE0 R ψE / R) by
      rw [excRange_def, excOffsetAngle_def, speedRatio_def]; ring]
  exact ⟨hlt, exists_touchAndGo_of_exit_chord_lt_worstCaseRange h_init hρ hvP0 hvP ha hlt_chord⟩

/-- Complete three-way strict capture-range ordering on the benchmark scenario `R = 1`,
`r = 2 / 5`, `ρ = 1 / 2`, `vP = 1 / 2`, `vE = 1`, `a = -1`, `ψE = 8 * π / 5`:
`tacRange < excRange < worstCaseRange`, realized by an interior `IsTouchAndGoCapture`. -/
theorem benchmark_tac_lt_exc_lt_worstCase :
    tacRange (2 / 5) 1 (1 / 2) (1 / 2) 1 (-1) (8 * Real.pi / 5) <
        excRange (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (8 * Real.pi / 5) ∧
      excRange (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (8 * Real.pi / 5) <
        worstCaseRange (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) (8 * Real.pi / 5) ∧
      ∃ t ∈ Set.Ioo 0 (exitTime (evaderAxisInit (2 / 5)) 1 1 (8 * Real.pi / 5)),
        IsTouchAndGoCapture (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) (8 * Real.pi / 5)
          (worstCaseInitialAngle (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1)
            (8 * Real.pi / 5)) t := by
  have h_init : ‖evaderAxisInit (2 / 5)‖ + 1 / 2 < 1 := by rw [norm_evaderAxisInit]; norm_num
  obtain ⟨hlt_exc, htgc⟩ := strict_tgc_of_excTerminalDistRate_pos (pE0 := evaderAxisInit (2 / 5))
    (R := 1) (ρ := 1 / 2) (vP := 1 / 2) (vE := 1) (a := -1) (ψE := 8 * Real.pi / 5)
    h_init (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    benchmark_exc_earlier_capture.1
  exact ⟨benchmark_tac_vs_exc_comparison.2, hlt_exc, htgc⟩

/-! ### Section 2: Radial Exit-Point Optimality, Center Characterization, and Endpoint Stability -/

private noncomputable def rotVec (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint (Real.cos α * v 0 - Real.sin α * v 1)
    (Real.sin α * v 0 + Real.cos α * v 1)

private noncomputable def perpVec (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.planarPoint (-v 1) (v 0)

private lemma exitPoint_eq_smul_arctan2 {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (ψE : ℝ) :
    exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir
      (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)) := by
  rw [← aimAngle_def]; exact exitPoint_eq_smul_unitDir_aimAngle hp ψE

private lemma evaderPos_eq_exitPoint_sub (pE0 : EuclideanSpace ℝ (Fin 2)) (R : ℝ) {vE : ℝ}
    (hvE : vE ≠ 0) (ψE t : ℝ) :
    evaderPos pE0 vE ψE t =
      exitPoint pE0 R ψE - (vE * (exitTime pE0 R vE ψE - t)) • EuclideanGeometry.unitDir ψE := by
  rw [evaderPos_def, exitPoint_def, exitTime_def, mul_sub, mul_div_cancel₀ _ hvE, sub_smul]; abel

private lemma worstCaseRange_eq_excRange_of_strict {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE) (ha : a ^ 2 = 1)
    (hstrict : ∀ q ∈ captureConfigSet pE0 R ρ vE a ψE,
      q ≠ (exitTime pE0 R vE ψE, chordOffsetAngle R ρ) →
        captureConfigObjective R vP q < excRange pE0 R ρ vP vE ψE) :
    worstCaseRange pE0 R ρ vP vE a ψE = excRange pE0 R ρ vP vE ψE := by
  obtain ⟨q, hq, hmax, _⟩ := exists_maximizer_captureConfigSet (vP := vP) (ψE := ψE)
    h_init hρ hvE ha
  have hge := excRange_le_worstCaseRange (vP := vP) (a := a) (ψE := ψE) h_init hρ hvE ha
  by_cases hq_eq : q = (exitTime pE0 R vE ψE, chordOffsetAngle R ρ)
  · rw [← hmax, hq_eq, captureConfigObjective_mk, excRange_def, excOffsetAngle_def,
      speedRatio_def, exitTime_def]; ring
  · linarith [hstrict q hq hq_eq]

private lemma rotVec_exitPoint_eq {pE0 : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hp : ‖pE0‖ < R) (a ψE φ : ℝ) :
    rotVec (-a * φ) (exitPoint pE0 R ψE) =
      R • EuclideanGeometry.unitDir
        (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * φ) := by
  conv_lhs => rw [exitPoint_eq_smul_arctan2 hp ψE]
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  apply planar_ext <;>
    simp only [rotVec, EuclideanGeometry.planarPoint_apply_zero,
      EuclideanGeometry.planarPoint_apply_one, PiLp.smul_apply, smul_eq_mul,
      EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one]
  · rw [show θF - a * φ = θF + (-a * φ) by ring, Real.cos_add]; ring
  · rw [show θF - a * φ = θF + (-a * φ) by ring, Real.sin_add]; ring

private lemma exitDist_eq_coords (p : EuclideanSpace ℝ (Fin 2)) (R ψ : ℝ) :
    exitDist p R ψ = -(p 0 * Real.cos ψ + p 1 * Real.sin ψ) +
      Real.sqrt (R ^ 2 - (p 0 ^ 2 + p 1 ^ 2) + (p 0 * Real.cos ψ + p 1 * Real.sin ψ) ^ 2) := by
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring
  rw [exitDist_def, inner_fin2, hnorm, EuclideanGeometry.unitDir_apply_zero,
    EuclideanGeometry.unitDir_apply_one]

private lemma hasDerivAt_losDist_sq_perpVec {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R vP vE a ψE θP0 t : ℝ} (hR : R ≠ 0) (ha : a ^ 2 = 1) :
    HasDerivAt (fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s) ^ 2)
      (2 * ⟪evaderPos pE0 vE ψE t - pursuerPos R vP a θP0 t,
        vE • EuclideanGeometry.unitDir ψE -
          (a * (vP / R)) • perpVec (pursuerPos R vP a θP0 t)⟫_ℝ) t := by
  have hfun : (fun s ↦ losDist (pursuerPos R vP a θP0 s) (evaderPos pE0 vE ψE s) ^ 2) =
      fun s ↦ (evaderPos pE0 vE ψE s 0 - pursuerPos R vP a θP0 s 0) ^ 2 +
        (evaderPos pE0 vE ψE s 1 - pursuerPos R vP a θP0 s 1) ^ 2 := by
    ext s; rw [losDist_def, EuclideanGeometry.dist_sq_eq]
  rw [hfun]
  have hdx : HasDerivAt (fun s ↦ evaderPos pE0 vE ψE s 0 - pursuerPos R vP a θP0 s 0)
      (vE * Real.cos ψE - vP * Real.cos (pursuerHeading (pursuerAngle R vP a θP0 t) a)) t :=
    (hasDerivAt_evaderPos_zero pE0 vE ψE t).sub
      (hasDerivAt_pursuerPos_zero (vP := vP) (θP0 := θP0) (t := t) hR ha)
  have hdy : HasDerivAt (fun s ↦ evaderPos pE0 vE ψE s 1 - pursuerPos R vP a θP0 s 1)
      (vE * Real.sin ψE - vP * Real.sin (pursuerHeading (pursuerAngle R vP a θP0 t) a)) t :=
    (hasDerivAt_evaderPos_one pE0 vE ψE t).sub
      (hasDerivAt_pursuerPos_one (vP := vP) (θP0 := θP0) (t := t) hR ha)
  convert (hdx.pow 2).add (hdy.pow 2) using 1
  rw [inner_fin2, cos_pursuerHeading ha, sin_pursuerHeading ha]
  simp only [perpVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
    EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
    pursuerPos_apply_zero, pursuerPos_apply_one]
  field_simp [hR]; ring

private lemma radial_chord_deriv_neg_algebra {R ρ γ φ₀ x S₀ S : ℝ}
    (hR : 0 < R) (hρ0 : 0 < ρ) (hρR : ρ < R) (hγ0 : 0 < γ)
    (hsin_φ₀_pos : 0 < Real.sin φ₀) (hcos_φ₀_pos : 0 < Real.cos φ₀)
    (hsin_x_pos : 0 < Real.sin x) (hcos_x_pos : 0 < Real.cos x)
    (hsin_φ₀_lt : Real.sin φ₀ < Real.sin x) (hS₀_pos : 0 < S₀) (hS_pos : 0 < S)
    (hS₀_sq : S₀ ^ 2 = ρ ^ 2 - R ^ 2 * Real.sin φ₀ ^ 2)
    (hS_sq : S ^ 2 = ρ ^ 2 - R ^ 2 * Real.sin x ^ 2)
    (hsum_φ₀ : S₀ + R * Real.cos φ₀ = R) (hγ_sin₀ : S₀ ≤ γ * R * Real.sin φ₀) :
    1 + (γ / R) * (R * (-Real.sin x) +
      (0 - R ^ 2 * (2 * Real.sin x ^ (2 - 1) * Real.cos x)) / (2 * S)) < 0 := by
  have hdiff_sq : (R * Real.cos x) ^ 2 * S₀ ^ 2 - (R * Real.cos φ₀) ^ 2 * S ^ 2 =
      R ^ 2 * (R ^ 2 - ρ ^ 2) * (Real.sin x ^ 2 - Real.sin φ₀ ^ 2) := by
    rw [hS₀_sq, hS_sq]
    linear_combination
      R ^ 2 * (ρ ^ 2 - R ^ 2 * Real.sin φ₀ ^ 2) * Real.cos_sq_add_sin_sq x -
      R ^ 2 * (ρ ^ 2 - R ^ 2 * Real.sin x ^ 2) * Real.cos_sq_add_sin_sq φ₀
  have hpos_rhs : 0 < R ^ 2 * (R ^ 2 - ρ ^ 2) * (Real.sin x ^ 2 - Real.sin φ₀ ^ 2) :=
    mul_pos (mul_pos (sq_pos_of_pos hR) (sub_pos.mpr (pow_lt_pow_left₀ hρR hρ0.le two_ne_zero)))
      (sub_pos.mpr (pow_lt_pow_left₀ hsin_φ₀_lt hsin_φ₀_pos.le two_ne_zero))
  have hsq_gt : (R * Real.cos φ₀ * S) ^ 2 < (R * Real.cos x * S₀) ^ 2 := by
    linarith [show (R * Real.cos x * S₀) ^ 2 - (R * Real.cos φ₀ * S) ^ 2 =
      (R * Real.cos x) ^ 2 * S₀ ^ 2 - (R * Real.cos φ₀) ^ 2 * S ^ 2 by ring]
  have hcross : R * Real.cos φ₀ * S < R * Real.cos x * S₀ := by
    nlinarith [mul_pos (mul_pos hR hcos_φ₀_pos) hS_pos, mul_pos (mul_pos hR hcos_x_pos) hS₀_pos]
  have hstep1 : S * R < S₀ * (S + R * Real.cos x) := calc
    S * R = S * (S₀ + R * Real.cos φ₀) := by rw [hsum_φ₀]
    _ = S * S₀ + R * Real.cos φ₀ * S := by ring
    _ < S * S₀ + R * Real.cos x * S₀ := by linarith
    _ = S₀ * (S + R * Real.cos x) := by ring
  have hstep2 : S * S₀ < γ * S₀ * Real.sin x * (S + R * Real.cos x) := calc
    S * S₀ ≤ S * (γ * R * Real.sin φ₀) := mul_le_mul_of_nonneg_left hγ_sin₀ hS_pos.le
    _ < S * (γ * R * Real.sin x) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsin_φ₀_lt (mul_pos hγ0 hR)) hS_pos
    _ = γ * Real.sin x * (S * R) := by ring
    _ < γ * Real.sin x * (S₀ * (S + R * Real.cos x)) :=
      mul_lt_mul_of_pos_left hstep1 (mul_pos hγ0 hsin_x_pos)
    _ = γ * S₀ * Real.sin x * (S + R * Real.cos x) := by ring
  have hstep3 : S < γ * Real.sin x * (S + R * Real.cos x) :=
    lt_of_mul_lt_mul_left (by linarith) hS₀_pos.le
  rw [show 1 + (γ / R) * (R * (-Real.sin x) +
      (0 - R ^ 2 * (2 * Real.sin x ^ (2 - 1) * Real.cos x)) / (2 * S)) =
      (S - γ * Real.sin x * (S + R * Real.cos x)) / S by field_simp [hR.ne', hS_pos.ne']; ring]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hstep3) hS_pos

private lemma radial_chord_strict_anti {R ρ γ φ : ℝ} (hR : 0 < R) (hρ0 : 0 < ρ) (hρR : ρ < R)
    (hγ0 : 0 < γ) (hcond : ρ ^ 2 * (1 + γ ^ 2) ≤ 4 * R ^ 2 * γ ^ 2)
    (hφ_gt : chordOffsetAngle R ρ < φ) (hφ_hi : φ ≤ Real.pi / 2)
    (hsin_le : R ^ 2 * Real.sin φ ^ 2 ≤ ρ ^ 2) :
    φ + (γ / R) * (R * Real.cos φ + Real.sqrt (ρ ^ 2 - R ^ 2 * Real.sin φ ^ 2)) <
      chordOffsetAngle R ρ + γ := by
  set φ₀ := chordOffsetAngle R ρ
  have hφ₀_eq : φ₀ = 2 * Real.arcsin (ρ / (2 * R)) := by
    dsimp only [φ₀]; rw [chordOffsetAngle_def]
  generalize hu_def : ρ / (2 * R) = u at hφ₀_eq
  have h2R : 0 < 2 * R := by positivity
  have hu_pos : 0 < u := by rw [← hu_def]; exact div_pos hρ0 h2R
  have hu_lt : u < 1 / 2 := by rw [← hu_def, div_lt_div_iff₀ h2R zero_lt_two]; linarith
  have hu2_lt : u ^ 2 < 1 / 4 := by
    have h1 := pow_lt_pow_left₀ hu_lt hu_pos.le two_ne_zero; norm_num at h1; exact h1
  have hρ_eq : ρ = 2 * R * u := by rw [← hu_def]; field_simp [hR.ne']
  have harc_pos : 0 < Real.arcsin u := Real.arcsin_pos.mpr hu_pos
  have hφ₀_pos : 0 < φ₀ := by linarith
  have hsin_half : Real.sin (Real.arcsin u) = u := Real.sin_arcsin (by linarith) (by linarith)
  have hcu_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hcu_sq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have hsin_φ₀ : Real.sin φ₀ = 2 * u * Real.sqrt (1 - u ^ 2) := by
    rw [hφ₀_eq, Real.sin_two_mul, hsin_half, Real.cos_arcsin]
  have hcos_φ₀ : Real.cos φ₀ = 1 - 2 * u ^ 2 := by
    rw [hφ₀_eq, Real.cos_two_mul', hsin_half, Real.cos_arcsin, hcu_sq]; ring
  have hsin_φ₀_pos : 0 < Real.sin φ₀ := by rw [hsin_φ₀]; positivity
  have hcos_φ₀_pos : 0 < Real.cos φ₀ := by rw [hcos_φ₀]; linarith
  have hS₀_sq : ρ ^ 2 - R ^ 2 * Real.sin φ₀ ^ 2 = (2 * R * u ^ 2) ^ 2 := by
    rw [hsin_φ₀, hρ_eq]; linear_combination -4 * R ^ 2 * u ^ 2 * hcu_sq
  set S₀ := Real.sqrt (ρ ^ 2 - R ^ 2 * Real.sin φ₀ ^ 2)
  have hS₀_val : S₀ = 2 * R * u ^ 2 := by dsimp only [S₀]; rw [hS₀_sq, Real.sqrt_sq (by positivity)]
  have hS₀_pos : 0 < S₀ := by rw [hS₀_val]; positivity
  have hsum_φ₀ : S₀ + R * Real.cos φ₀ = R := by rw [hS₀_val, hcos_φ₀]; ring
  have hγ_sin₀ : S₀ ≤ γ * R * Real.sin φ₀ := by
    rw [hS₀_val, hsin_φ₀]
    have h1 : u ^ 2 ≤ (γ * Real.sqrt (1 - u ^ 2)) ^ 2 := by
      rw [mul_pow, hcu_sq]
      have hcond' : 4 * R ^ 2 * u ^ 2 * (1 + γ ^ 2) ≤ 4 * R ^ 2 * γ ^ 2 := by
        rw [show 4 * R ^ 2 * u ^ 2 * (1 + γ ^ 2) = ρ ^ 2 * (1 + γ ^ 2) by rw [hρ_eq]; ring]
        exact hcond
      nlinarith [sq_pos_of_pos hR]
    have h2 : u ≤ γ * Real.sqrt (1 - u ^ 2) := by nlinarith [mul_pos hγ0 hcu_pos]
    nlinarith [mul_pos hR hu_pos]
  let g : ℝ → ℝ := fun x ↦
    x + (γ / R) * (R * Real.cos x + Real.sqrt (ρ ^ 2 - R ^ 2 * Real.sin x ^ 2))
  have hg_φ₀ : g φ₀ = φ₀ + γ := by
    change φ₀ + (γ / R) * (R * Real.cos φ₀ + S₀) = φ₀ + γ
    rw [hcos_φ₀, hS₀_val]; field_simp [hR.ne']; ring
  have hg_cont : ContinuousOn g (Set.Icc φ₀ φ) :=
    (continuous_id.add (((Real.continuous_cos.const_mul R).add (Real.continuous_sqrt.comp
      (continuous_const.sub ((Real.continuous_sin.pow 2).const_mul (R ^ 2))))).const_mul
        (γ / R))).continuousOn
  have hanti : StrictAntiOn g (Set.Icc φ₀ φ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc φ₀ φ) hg_cont ?_
    rw [interior_Icc]; intro x hx
    have hx_pos : 0 < x := hφ₀_pos.trans hx.1
    have hx_lt_pi2 : x < Real.pi / 2 := hx.2.trans_le hφ_hi
    have hsin_x_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_pos])
    have hcos_x_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_lt_pi2⟩
    have hsin_φ₀_lt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      hx_lt_pi2.le hx.1
    have hsin_x_lt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hφ_hi hx.2
    have hrad_pos : 0 < ρ ^ 2 - R ^ 2 * Real.sin x ^ 2 := by
      linarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsin_x_lt hsin_x_pos.le two_ne_zero)
        (sq_pos_of_pos hR)]
    set S := Real.sqrt (ρ ^ 2 - R ^ 2 * Real.sin x ^ 2)
    have hd_rad : HasDerivAt (fun z ↦ ρ ^ 2 - R ^ 2 * Real.sin z ^ 2)
        (0 - R ^ 2 * (2 * Real.sin x ^ (2 - 1) * Real.cos x)) x :=
      (hasDerivAt_const x (ρ ^ 2)).sub (((Real.hasDerivAt_sin x).pow 2).const_mul (R ^ 2))
    have hd_g : HasDerivAt g (1 + (γ / R) * (R * (-Real.sin x) +
        (0 - R ^ 2 * (2 * Real.sin x ^ (2 - 1) * Real.cos x)) / (2 * S))) x :=
      (hasDerivAt_id x).add ((((Real.hasDerivAt_cos x).const_mul R).add
        (hd_rad.sqrt hrad_pos.ne')).const_mul (γ / R))
    rw [hd_g.deriv]
    exact radial_chord_deriv_neg_algebra hR hρ0 hρR hγ0 hsin_φ₀_pos hcos_φ₀_pos
      hsin_x_pos hcos_x_pos hsin_φ₀_lt hS₀_pos (Real.sqrt_pos.mpr hrad_pos)
      (by dsimp only [S₀]; exact Real.sq_sqrt (by rw [hS₀_sq]; positivity))
      (Real.sq_sqrt hrad_pos.le) hsum_φ₀ hγ_sin₀
  rw [← hg_φ₀]
  exact hanti ⟨le_rfl, hφ_gt.le⟩ ⟨hφ_gt.le, le_rfl⟩ hφ_gt

/-- **Radial exit-point capture optimality and strict uniqueness**: whenever `‖pE0‖ + ρ < R`,
`0 < ρ`, `0 < vP`, `vP < vE`, `a ^ 2 = 1`, `exitPoint pE0 R ψE = R • unitDir ψE` (so the evader
travels outward along the exit ray), and `ρ ^ 2 * (vE ^ 2 + vP ^ 2) ≤ 4 * R ^ 2 * vP ^ 2`, the
exit-point chord configuration `(exitTime pE0 R vE ψE, chordOffsetAngle R ρ)` is the strict unique
maximizer of `captureConfigObjective R vP` on `captureConfigSet pE0 R ρ vE a ψE`, and
`worstCaseRange pE0 R ρ vP vE a ψE = excRange pE0 R ρ vP vE ψE`. -/
theorem worstCaseRange_eq_excRange_of_radial_exit {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 < vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hradial : exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir ψE)
    (hcond : ρ ^ 2 * (vE ^ 2 + vP ^ 2) ≤ 4 * R ^ 2 * vP ^ 2) :
    (∀ q ∈ captureConfigSet pE0 R ρ vE a ψE,
        q ≠ (exitTime pE0 R vE ψE, chordOffsetAngle R ρ) →
          captureConfigObjective R vP q < excRange pE0 R ρ vP vE ψE) ∧
      worstCaseRange pE0 R ρ vP vE a ψE = excRange pE0 R ρ vP vE ψE := by
  have hvE : 0 < vE := hvP0.trans hvP
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hρR : ρ < R := by linarith [norm_nonneg pE0]
  set θF := Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0)
  have hF_θF : exitPoint pE0 R ψE = R • EuclideanGeometry.unitDir θF :=
    exitPoint_eq_smul_arctan2 hp ψE
  have hu_eq : EuclideanGeometry.unitDir ψE = EuclideanGeometry.unitDir θF :=
    (smul_right_inj hR.ne').mp (hradial.symm.trans hF_θF)
  set γ := vP / vE
  have hγ0 : 0 < γ := div_pos hvP0 hvE
  have hcond_γ : ρ ^ 2 * (1 + γ ^ 2) ≤ 4 * R ^ 2 * γ ^ 2 := by
    dsimp only [γ]
    have hmul : (ρ ^ 2 * (1 + (vP / vE) ^ 2)) * vE ^ 2 = ρ ^ 2 * (vE ^ 2 + vP ^ 2) := by
      field_simp [hvE.ne']
    have hrhs : (4 * R ^ 2 * (vP / vE) ^ 2) * vE ^ 2 = 4 * R ^ 2 * vP ^ 2 := by
      field_simp [hvE.ne']
    nlinarith [sq_pos_of_pos hvE]
  have hstrict : ∀ q ∈ captureConfigSet pE0 R ρ vE a ψE,
      q ≠ (exitTime pE0 R vE ψE, chordOffsetAngle R ρ) →
        captureConfigObjective R vP q < excRange pE0 R ρ vP vE ψE := by
    rintro ⟨t, φ⟩ hq hne
    rw [mem_captureConfigSet_iff] at hq
    rcases hq with ⟨ht, hφ, hlos⟩
    dsimp only at ht hφ hlos
    let q_rad := R - vE * (exitTime pE0 R vE ψE - t)
    have hq_le_R : q_rad ≤ R := by
      dsimp only [q_rad]; linarith [mul_nonneg hvE.le (sub_nonneg.mpr ht.2)]
    have hev_eq : evaderPos pE0 vE ψE t = q_rad • EuclideanGeometry.unitDir θF := by
      rw [evaderPos_eq_exitPoint_sub pE0 R hvE.ne' ψE t, hF_θF, hu_eq, ← sub_smul]
    have hquad : (q_rad - R * Real.cos φ) ^ 2 + R ^ 2 * Real.sin φ ^ 2 ≤ ρ ^ 2 := by
      have hd_sq : ‖q_rad • EuclideanGeometry.unitDir θF -
          R • EuclideanGeometry.unitDir (θF - a * φ)‖ ^ 2 ≤ ρ ^ 2 := by
        rw [← dist_eq_norm, ← losDist_def, ← hev_eq]
        nlinarith [losDist_nonneg (R • EuclideanGeometry.unitDir (θF - a * φ))
          (evaderPos pE0 vE ψE t)]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hR.le,
        inner_smul_left, inner_smul_right, EuclideanGeometry.inner_unitDir_unitDir] at hd_sq
      simp only [EuclideanGeometry.norm_unitDir, mul_one, sq_abs, conj_trivial] at hd_sq
      have hcos_a : Real.cos (θF - (θF - a * φ)) = Real.cos φ := by
        rw [show θF - (θF - a * φ) = a * φ by ring]
        rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp
      rw [hcos_a] at hd_sq
      linarith [show (q_rad - R * Real.cos φ) ^ 2 + R ^ 2 * Real.sin φ ^ 2 =
        q_rad ^ 2 - 2 * (q_rad * (R * Real.cos φ)) + R ^ 2 by
        linear_combination R ^ 2 * Real.cos_sq_add_sin_sq φ]
    have hobj_diff : captureConfigObjective R vP (t, φ) - excRange pE0 R ρ vP vE ψE =
        φ - chordOffsetAngle R ρ + (γ / R) * (q_rad - R) := by
      rw [captureConfigObjective_mk, excRange_def, excOffsetAngle_def, speedRatio_def]
      dsimp only [γ, q_rad]; rw [exitTime_def]; field_simp [hR.ne', hvE.ne']; ring
    suffices hneg : φ - chordOffsetAngle R ρ + (γ / R) * (q_rad - R) < 0 by linarith
    rcases lt_trichotomy φ (chordOffsetAngle R ρ) with hlt | rfl | hgt
    · linarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg hγ0.le hR.le)
        (by linarith : q_rad - R ≤ 0)]
    · have ht_lt := lt_of_le_of_ne ht.2 (fun ht_eq ↦ hne (Prod.ext ht_eq rfl))
      have hq_lt_R : q_rad < R := by dsimp only [q_rad]; linarith [mul_pos hvE (sub_pos.mpr ht_lt)]
      linarith [mul_neg_of_pos_of_neg (div_pos hγ0 hR) (sub_neg.mpr hq_lt_R)]
    · have hsin_le : R ^ 2 * Real.sin φ ^ 2 ≤ ρ ^ 2 := by
        nlinarith [sq_nonneg (q_rad - R * Real.cos φ)]
      have hq_le_sqrt : q_rad ≤ R * Real.cos φ + Real.sqrt (ρ ^ 2 - R ^ 2 * Real.sin φ ^ 2) := by
        have habs : |q_rad - R * Real.cos φ| ≤ Real.sqrt (ρ ^ 2 - R ^ 2 * Real.sin φ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        linarith [le_abs_self (q_rad - R * Real.cos φ)]
      have hanti := radial_chord_strict_anti hR hρ hρR hγ0 hcond_γ hgt hφ.2 hsin_le
      have hmul_le := mul_le_mul_of_nonneg_left hq_le_sqrt (div_nonneg hγ0.le hR.le)
      linarith [show (γ / R) * (q_rad - R) = (γ / R) * q_rad - γ by field_simp [hR.ne']]
  exact ⟨hstrict, worstCaseRange_eq_excRange_of_strict h_init hρ.le hvE ha hstrict⟩

private lemma radial_rate_sign_lt {R ρ vP vE : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hvP0 : 0 < vP) (hvE : 0 < vE) :
    (ρ / (2 * R) * vE < Real.sqrt (1 - (ρ / (2 * R)) ^ 2) * vP ↔
        ρ ^ 2 * (vE ^ 2 + vP ^ 2) < 4 * R ^ 2 * vP ^ 2) ∧
      (Real.sqrt (1 - (ρ / (2 * R)) ^ 2) * vP < ρ / (2 * R) * vE ↔
        4 * R ^ 2 * vP ^ 2 < ρ ^ 2 * (vE ^ 2 + vP ^ 2)) := by
  have hR : 0 < R := hρ.trans hρR
  have hρ2_lt : ρ ^ 2 < (2 * R) ^ 2 := pow_lt_pow_left₀ (by linarith) hρ.le two_ne_zero
  have hu_lt : (ρ / (2 * R)) ^ 2 < 1 := by
    rw [div_pow]; exact (div_lt_one (by positivity)).mpr hρ2_lt
  have hrad_pos : 0 < 1 - (ρ / (2 * R)) ^ 2 := sub_pos.mpr hu_lt
  set A := ρ / (2 * R) * vE
  set B := Real.sqrt (1 - (ρ / (2 * R)) ^ 2) * vP
  have hA_pos : 0 < A := mul_pos (div_pos hρ (by positivity)) hvE
  have hB_pos : 0 < B := mul_pos (Real.sqrt_pos.mpr hrad_pos) hvP0
  have hA2 : A ^ 2 * (4 * R ^ 2) = ρ ^ 2 * vE ^ 2 := by dsimp only [A]; field_simp [hR.ne']; ring
  have hB2 : B ^ 2 * (4 * R ^ 2) = (4 * R ^ 2 - ρ ^ 2) * vP ^ 2 := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt hrad_pos.le]; field_simp [hR.ne']; ring
  have h4R2 : 0 < 4 * R ^ 2 := by positivity
  exact ⟨⟨fun h ↦ by have := pow_lt_pow_left₀ h hA_pos.le two_ne_zero; nlinarith,
      fun h ↦ by have hsq : A ^ 2 < B ^ 2 := by nlinarith
                 nlinarith⟩,
    ⟨fun h ↦ by have := pow_lt_pow_left₀ h hB_pos.le two_ne_zero; nlinarith,
      fun h ↦ by have hsq : B ^ 2 < A ^ 2 := by nlinarith
                 nlinarith⟩⟩

private lemma excTerminalDistRate_eq_radial {r R ρ vP vE a ψE : ℝ} (hR : 0 < R)
    (hr0 : r = 0 ∨ Real.sin ψE = 0) :
    excTerminalDistRate R ρ vP vE a (evaderAxisInit r) ψE =
      (ρ / (2 * R)) * vE - Real.sqrt (1 - (ρ / (2 * R)) ^ 2) * vP := by
  rw [excTerminalDistRate_evaderAxisInit]
  rcases hr0 with rfl | hs0 <;> simp [*, Real.sqrt_sq hR.le, div_self hR.ne'] <;> ring

/-- **Exact center pure-EXC characterization**: for an evader starting at the center `pE0 = 0` with
`0 < ρ`, `ρ < R`, `0 < vP`, `vP < vE`, and `a ^ 2 = 1`, exit-point capture is the global
worst-case capture (`worstCaseRange = excRange`) if and only if
`ρ ^ 2 * (vE ^ 2 + vP ^ 2) ≤ 4 * R ^ 2 * vP ^ 2`. -/
theorem worstCaseRange_zero_eq_excRange_iff {R ρ vP vE a : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hvP0 : 0 < vP) (hvP : vP < vE) (ha : a ^ 2 = 1) (ψE : ℝ) :
    worstCaseRange 0 R ρ vP vE a ψE = excRange 0 R ρ vP vE ψE ↔
      ρ ^ 2 * (vE ^ 2 + vP ^ 2) ≤ 4 * R ^ 2 * vP ^ 2 := by
  have hvE : 0 < vE := hvP0.trans hvP
  have hR : 0 < R := hρ.trans hρR
  have h_init : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ + ρ < R := by simp [hρR]
  have hradial : exitPoint 0 R ψE = R • EuclideanGeometry.unitDir ψE := by
    rw [exitPoint_def, zero_add, exitDist_def]; simp [Real.sqrt_sq hR.le]
  constructor
  · intro heq
    by_contra hgt; push Not at hgt
    have hrate_pos : 0 < excTerminalDistRate R ρ vP vE a 0 ψE := by
      rw [← evaderAxisInit_zero, excTerminalDistRate_eq_radial hR (Or.inl rfl)]
      linarith [(radial_rate_sign_lt hρ hρR hvP0 hvE).2.mpr hgt]
    linarith [(strict_tgc_of_excTerminalDistRate_pos h_init hρ hvP0.le hvP ha hrate_pos).1]
  · exact fun hcond ↦
      (worstCaseRange_eq_excRange_of_radial_exit h_init hρ hvP0 hvP ha hradial hcond).2

private lemma exitPoint_evaderAxisInit_zero_pi {r R : ℝ} (hR : 0 < R) :
    exitPoint (evaderAxisInit r) R 0 = R • EuclideanGeometry.unitDir 0 ∧
      exitPoint (evaderAxisInit r) R Real.pi = R • EuclideanGeometry.unitDir Real.pi := by
  have hd0 : exitDist (evaderAxisInit r) R 0 = R - r := by
    rw [exitDist_evaderAxisInit]; simp [Real.sqrt_sq hR.le]; ring
  have hdpi : exitDist (evaderAxisInit r) R Real.pi = R + r := by
    rw [exitDist_evaderAxisInit]; simp [Real.sqrt_sq hR.le]; ring
  refine ⟨by apply planar_ext <;> simp [hd0], ?_⟩
  apply planar_ext
  · simp [hdpi]
  · simp

/-- Horizontal-axis `ψE = 0` endpoint optimality: whenever `|r| + ρ < R`, `0 < ρ`, `0 < vP`,
`vP < vE`, `a ^ 2 = 1`, and `ρ ^ 2 * (vE ^ 2 + vP ^ 2) ≤ 4 * R ^ 2 * vP ^ 2`, exit-point capture is
globally optimal at `ψE = 0`. -/
theorem worstCaseRange_evaderAxisInit_zero_eq_excRange {r R ρ vP vE a : ℝ}
    (hrR : |r| + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 < vP) (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hcond : ρ ^ 2 * (vE ^ 2 + vP ^ 2) ≤ 4 * R ^ 2 * vP ^ 2) :
    worstCaseRange (evaderAxisInit r) R ρ vP vE a 0 =
      excRange (evaderAxisInit r) R ρ vP vE 0 := by
  have hR : 0 < R := by linarith [abs_nonneg r]
  have h_init : ‖evaderAxisInit r‖ + ρ < R := by rwa [norm_evaderAxisInit]
  exact (worstCaseRange_eq_excRange_of_radial_exit h_init hρ hvP0 hvP ha
    (exitPoint_evaderAxisInit_zero_pi hR).1 hcond).2

/-- Horizontal-axis `ψE = π` endpoint optimality: whenever `|r| + ρ < R`, `0 < ρ`, `0 < vP`,
`vP < vE`, `a ^ 2 = 1`, and `ρ ^ 2 * (vE ^ 2 + vP ^ 2) ≤ 4 * R ^ 2 * vP ^ 2`, exit-point capture is
globally optimal at `ψE = π`. -/
theorem worstCaseRange_evaderAxisInit_pi_eq_excRange {r R ρ vP vE a : ℝ}
    (hrR : |r| + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 < vP) (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hcond : ρ ^ 2 * (vE ^ 2 + vP ^ 2) ≤ 4 * R ^ 2 * vP ^ 2) :
    worstCaseRange (evaderAxisInit r) R ρ vP vE a Real.pi =
      excRange (evaderAxisInit r) R ρ vP vE Real.pi := by
  have hR : 0 < R := by linarith [abs_nonneg r]
  have h_init : ‖evaderAxisInit r‖ + ρ < R := by rwa [norm_evaderAxisInit]
  exact (worstCaseRange_eq_excRange_of_radial_exit h_init hρ hvP0 hvP ha
    (exitPoint_evaderAxisInit_zero_pi hR).2 hcond).2

private lemma tendsto_of_dist_lt_inv_succ {α : Type*} [PseudoMetricSpace α] {u : ℕ → α} {x : α}
    (h : ∀ n : ℕ, dist (u n) x < 1 / ((n : ℝ) + 1)) : Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ (h n).trans_le ?_⟩
  have hN_pos : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hn_ge : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
  exact (one_div_le_one_div (by positivity) hN_pos).mpr hn_ge |>.trans
    ((one_div_lt hN_pos hε).mpr hN).le

private lemma inner_exit_perpVec_eq_mul_excTerminalDistRate {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE : ℝ} (hp : ‖pE0‖ < R) (hρ : 0 < ρ) (hρ2 : ρ ≤ 2 * R)
    (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    ⟪evaderPos pE0 vE ψE (exitTime pE0 R vE ψE) -
        rotVec (-a * chordOffsetAngle R ρ) (exitPoint pE0 R ψE),
      vE • EuclideanGeometry.unitDir ψE -
        (a * (vP / R)) • perpVec (rotVec (-a * chordOffsetAngle R ρ) (exitPoint pE0 R ψE))⟫_ℝ =
      ρ * excTerminalDistRate R ρ vP vE a pE0 ψE := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  let θ_exc := excInitialAngle pE0 R ρ vP vE a ψE
  let tc := exitTime pE0 R vE ψE
  have hd_exc := hasDerivAt_losDist_excInitialAngle_exitTime (vP := vP) (ψE := ψE)
    hp hρ hρ2 hvE ha
  have hlos_exc := losDist_excInitialAngle_exitTime vP ψE hp hρ.le hρ2 hvE ha
  have hd_exc_sq : HasDerivAt
      (fun s ↦ losDist (pursuerPos R vP a θ_exc s) (evaderPos pE0 vE ψE s) ^ 2)
      (2 * ρ * excTerminalDistRate R ρ vP vE a pE0 ψE) tc := by
    convert hd_exc.pow 2 using 1; rw [hlos_exc]; ring
  have hd_perp := hasDerivAt_losDist_sq_perpVec (pE0 := pE0) (vE := vE) (ψE := ψE)
    (vP := vP) (θP0 := θ_exc) (t := tc) hR.ne' ha
  have hP_exc : pursuerPos R vP a θ_exc tc =
      rotVec (-a * chordOffsetAngle R ρ) (exitPoint pE0 R ψE) := by
    rw [rotVec_exitPoint_eq hp, pursuerPos_def,
      pursuerAngle_excInitialAngle_exitTime pE0 ρ vP a ψE hR hvE, excFinalAngle_def,
      excOffsetAngle_def, aimAngle_def]
  have heq := hd_perp.unique hd_exc_sq
  rw [hP_exc] at heq; linarith

private lemma limit_contradiction_of_tgc_seq {pE0₀ : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE₀ : ℝ} (hp₀ : ‖pE0₀‖ < R) (hρ : 0 < ρ) (hρ2₀ : ρ ≤ 2 * R)
    (hvE : 0 < vE) (ha : a ^ 2 = 1)
    (huniq : ∀ q ∈ captureConfigSet pE0₀ R ρ vE a ψE₀,
      q ≠ (exitTime pE0₀ R vE ψE₀, chordOffsetAngle R ρ) →
        captureConfigObjective R vP q < excRange pE0₀ R ρ vP vE ψE₀)
    (hrate : excTerminalDistRate R ρ vP vE a pE0₀ ψE₀ < 0)
    (pSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (ψSeq : ℕ → ℝ) (qSeq : ℕ → ℝ × ℝ)
    (hp_init : ∀ n, ‖pSeq n‖ + ρ < R) (hp_lt_R : ∀ n, ‖pSeq n‖ < R)
    (hp_tendsto : Tendsto pSeq atTop (𝓝 pE0₀)) (hψ_tendsto : Tendsto ψSeq atTop (𝓝 ψE₀))
    (hq_mem : ∀ n, qSeq n ∈ captureConfigSet (pSeq n) R ρ vE a (ψSeq n))
    (hq_max : ∀ n,
      captureConfigObjective R vP (qSeq n) = worstCaseRange (pSeq n) R ρ vP vE a (ψSeq n))
    (hq_box : ∀ n, qSeq n ∈ Set.Icc 0 (2 * R / vE) ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hderiv_zero_seq : ∀ n,
      ⟪evaderPos (pSeq n) vE (ψSeq n) (qSeq n).1 -
          rotVec (-a * (qSeq n).2) (exitPoint (pSeq n) R (ψSeq n)),
        vE • EuclideanGeometry.unitDir (ψSeq n) -
          (a * (vP / R)) • perpVec (rotVec (-a * (qSeq n).2)
            (exitPoint (pSeq n) R (ψSeq n)))⟫_ℝ = 0) : False := by
  obtain ⟨q₀, _, ns, hns_mono, hq_sub⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hq_box
  have hp_sub := hp_tendsto.comp hns_mono.tendsto_atTop
  have hp0_sub : Tendsto (fun k ↦ pSeq (ns k) 0) atTop (𝓝 (pE0₀ 0)) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto pE0₀).comp hp_sub
  have hp1_sub : Tendsto (fun k ↦ pSeq (ns k) 1) atTop (𝓝 (pE0₀ 1)) :=
    ((PiLp.continuous_apply 2 _ 1).tendsto pE0₀).comp hp_sub
  have hψ_sub : Tendsto (fun k ↦ ψSeq (ns k)) atTop (𝓝 ψE₀) :=
    hψ_tendsto.comp hns_mono.tendsto_atTop
  have ht_sub : Tendsto (fun k ↦ (qSeq (ns k)).1) atTop (𝓝 q₀.1) :=
    (continuous_fst.tendsto q₀).comp hq_sub
  have hφ_sub : Tendsto (fun k ↦ (qSeq (ns k)).2) atTop (𝓝 q₀.2) :=
    (continuous_snd.tendsto q₀).comp hq_sub
  have hcψ_sub : Tendsto (fun k ↦ Real.cos (ψSeq (ns k))) atTop (𝓝 (Real.cos ψE₀)) :=
    (Real.continuous_cos.tendsto ψE₀).comp hψ_sub
  have hsψ_sub : Tendsto (fun k ↦ Real.sin (ψSeq (ns k))) atTop (𝓝 (Real.sin ψE₀)) :=
    (Real.continuous_sin.tendsto ψE₀).comp hψ_sub
  have hexitDist_sub : Tendsto (fun k ↦ exitDist (pSeq (ns k)) R (ψSeq (ns k)))
      atTop (𝓝 (exitDist pE0₀ R ψE₀)) := by
    have hdot := (hp0_sub.mul hcψ_sub).add (hp1_sub.mul hsψ_sub)
    have hnorm2 := (hp0_sub.pow 2).add (hp1_sub.pow 2)
    have hrad := (((tendsto_const_nhds (x := R ^ 2)).sub hnorm2).add (hdot.pow 2)).sqrt
    simpa only [← exitDist_eq_coords] using hdot.neg.add hrad
  have hexitTime_sub : Tendsto (fun k ↦ exitTime (pSeq (ns k)) R vE (ψSeq (ns k)))
      atTop (𝓝 (exitTime pE0₀ R vE ψE₀)) := by
    simpa only [exitTime_def] using hexitDist_sub.div_const vE
  have hF0_sub : Tendsto (fun k ↦ exitPoint (pSeq (ns k)) R (ψSeq (ns k)) 0)
      atTop (𝓝 (exitPoint pE0₀ R ψE₀ 0)) := by
    simpa only [exitPoint_apply_zero] using hp0_sub.add (hexitDist_sub.mul hcψ_sub)
  have hF1_sub : Tendsto (fun k ↦ exitPoint (pSeq (ns k)) R (ψSeq (ns k)) 1)
      atTop (𝓝 (exitPoint pE0₀ R ψE₀ 1)) := by
    simpa only [exitPoint_apply_one] using hp1_sub.add (hexitDist_sub.mul hsψ_sub)
  have hcφ_sub : Tendsto (fun k ↦ Real.cos (-a * (qSeq (ns k)).2))
      atTop (𝓝 (Real.cos (-a * q₀.2))) :=
    (Real.continuous_cos.tendsto (-a * q₀.2)).comp (hφ_sub.const_mul (-a))
  have hsφ_sub : Tendsto (fun k ↦ Real.sin (-a * (qSeq (ns k)).2))
      atTop (𝓝 (Real.sin (-a * q₀.2))) :=
    (Real.continuous_sin.tendsto (-a * q₀.2)).comp (hφ_sub.const_mul (-a))
  have hrot0_sub : Tendsto
      (fun k ↦ rotVec (-a * (qSeq (ns k)).2) (exitPoint (pSeq (ns k)) R (ψSeq (ns k))) 0)
      atTop (𝓝 (rotVec (-a * q₀.2) (exitPoint pE0₀ R ψE₀) 0)) := by
    simpa only [rotVec, EuclideanGeometry.planarPoint_apply_zero] using
      (hcφ_sub.mul hF0_sub).sub (hsφ_sub.mul hF1_sub)
  have hrot1_sub : Tendsto
      (fun k ↦ rotVec (-a * (qSeq (ns k)).2) (exitPoint (pSeq (ns k)) R (ψSeq (ns k))) 1)
      atTop (𝓝 (rotVec (-a * q₀.2) (exitPoint pE0₀ R ψE₀) 1)) := by
    simpa only [rotVec, EuclideanGeometry.planarPoint_apply_one] using
      (hsφ_sub.mul hF0_sub).add (hcφ_sub.mul hF1_sub)
  have hev0_sub : Tendsto (fun k ↦ evaderPos (pSeq (ns k)) vE (ψSeq (ns k)) (qSeq (ns k)).1 0)
      atTop (𝓝 (evaderPos pE0₀ vE ψE₀ q₀.1 0)) := by
    simpa only [evaderPos_apply_zero] using hp0_sub.add ((ht_sub.const_mul vE).mul hcψ_sub)
  have hev1_sub : Tendsto (fun k ↦ evaderPos (pSeq (ns k)) vE (ψSeq (ns k)) (qSeq (ns k)).1 1)
      atTop (𝓝 (evaderPos pE0₀ vE ψE₀ q₀.1 1)) := by
    simpa only [evaderPos_apply_one] using hp1_sub.add ((ht_sub.const_mul vE).mul hsψ_sub)
  have hlos_sub : Tendsto
      (fun k ↦ losDist (rotVec (-a * (qSeq (ns k)).2) (exitPoint (pSeq (ns k)) R (ψSeq (ns k))))
        (evaderPos (pSeq (ns k)) vE (ψSeq (ns k)) (qSeq (ns k)).1))
      atTop (𝓝 (losDist (rotVec (-a * q₀.2) (exitPoint pE0₀ R ψE₀))
        (evaderPos pE0₀ vE ψE₀ q₀.1))) := by
    simpa only [← losDist_eq_sqrt] using
      (((hev0_sub.sub hrot0_sub).pow 2).add ((hev1_sub.sub hrot1_sub).pow 2)).sqrt
  have hq₀_mem : q₀ ∈ captureConfigSet pE0₀ R ρ vE a ψE₀ := by
    have hqm : ∀ m, (qSeq m).1 ∈ Set.Icc 0 (exitTime (pSeq m) R vE (ψSeq m)) ∧
        (qSeq m).2 ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧
        losDist (R • EuclideanGeometry.unitDir
          (Real.arctan2 (exitPoint (pSeq m) R (ψSeq m) 1)
            (exitPoint (pSeq m) R (ψSeq m) 0) - a * (qSeq m).2))
          (evaderPos (pSeq m) vE (ψSeq m) (qSeq m).1) ≤ ρ :=
      fun m ↦ mem_captureConfigSet_iff.mp (hq_mem m)
    rw [mem_captureConfigSet_iff]
    refine ⟨⟨le_of_tendsto_of_tendsto tendsto_const_nhds ht_sub
        (Eventually.of_forall fun k ↦ (hqm (ns k)).1.1),
      le_of_tendsto_of_tendsto ht_sub hexitTime_sub
        (Eventually.of_forall fun k ↦ (hqm (ns k)).1.2)⟩,
      ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hφ_sub
        (Eventually.of_forall fun k ↦ (hqm (ns k)).2.1.1),
      le_of_tendsto_of_tendsto hφ_sub tendsto_const_nhds
        (Eventually.of_forall fun k ↦ (hqm (ns k)).2.1.2)⟩, ?_⟩
    rw [← rotVec_exitPoint_eq hp₀]
    exact le_of_tendsto_of_tendsto hlos_sub tendsto_const_nhds
      (Eventually.of_forall fun k ↦ by
        have h := (hqm (ns k)).2.2; rwa [← rotVec_exitPoint_eq (hp_lt_R (ns k))] at h)
  have hobj_ge : excRange pE0₀ R ρ vP vE ψE₀ ≤ captureConfigObjective R vP q₀ := by
    have hobj_sub : Tendsto (fun k ↦ captureConfigObjective R vP (qSeq (ns k)))
        atTop (𝓝 (captureConfigObjective R vP q₀)) :=
      ((continuous_captureConfigObjective R vP).tendsto q₀).comp hq_sub
    have hexc_sub : Tendsto (fun k ↦ excRange (pSeq (ns k)) R ρ vP vE (ψSeq (ns k)))
        atTop (𝓝 (excRange pE0₀ R ρ vP vE ψE₀)) := by
      simpa only [excRange_def] using
        ((hexitDist_sub.const_mul (speedRatio vP vE)).div_const R).add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hexc_sub hobj_sub (Eventually.of_forall fun k ↦ ?_)
    change excRange (pSeq (ns k)) R ρ vP vE (ψSeq (ns k)) ≤
      captureConfigObjective R vP (qSeq (ns k))
    rw [hq_max (ns k)]
    exact excRange_le_worstCaseRange (hp_init (ns k)) hρ.le hvE ha
  have hq₀_eq : q₀ = (exitTime pE0₀ R vE ψE₀, chordOffsetAngle R ρ) := by
    by_contra hne_q₀; exact (not_lt_of_ge hobj_ge) (huniq q₀ hq₀_mem hne_q₀)
  have hinner_coord : ∀ (p : EuclideanSpace ℝ (Fin 2)) (ψ t φ : ℝ),
      ⟪evaderPos p vE ψ t - rotVec (-a * φ) (exitPoint p R ψ),
        vE • EuclideanGeometry.unitDir ψ -
          (a * (vP / R)) • perpVec (rotVec (-a * φ) (exitPoint p R ψ))⟫_ℝ =
      (evaderPos p vE ψ t 0 - rotVec (-a * φ) (exitPoint p R ψ) 0) *
        (vE * Real.cos ψ - (a * (vP / R)) * (-rotVec (-a * φ) (exitPoint p R ψ) 1)) +
      (evaderPos p vE ψ t 1 - rotVec (-a * φ) (exitPoint p R ψ) 1) *
        (vE * Real.sin ψ - (a * (vP / R)) * rotVec (-a * φ) (exitPoint p R ψ) 0) := fun p ψ t φ ↦ by
    rw [inner_fin2]; simp [perpVec]
  have hinner_sub : Tendsto
      (fun k ↦ ⟪evaderPos (pSeq (ns k)) vE (ψSeq (ns k)) (qSeq (ns k)).1 -
          rotVec (-a * (qSeq (ns k)).2) (exitPoint (pSeq (ns k)) R (ψSeq (ns k))),
        vE • EuclideanGeometry.unitDir (ψSeq (ns k)) -
          (a * (vP / R)) • perpVec (rotVec (-a * (qSeq (ns k)).2)
            (exitPoint (pSeq (ns k)) R (ψSeq (ns k))))⟫_ℝ)
      atTop (𝓝 ⟪evaderPos pE0₀ vE ψE₀ q₀.1 - rotVec (-a * q₀.2) (exitPoint pE0₀ R ψE₀),
        vE • EuclideanGeometry.unitDir ψE₀ -
          (a * (vP / R)) • perpVec (rotVec (-a * q₀.2) (exitPoint pE0₀ R ψE₀))⟫_ℝ) := by
    simp only [hinner_coord]
    exact ((hev0_sub.sub hrot0_sub).mul
        ((hcψ_sub.const_mul vE).sub (hrot1_sub.neg.const_mul (a * (vP / R))))).add
      ((hev1_sub.sub hrot1_sub).mul
        ((hsψ_sub.const_mul vE).sub (hrot0_sub.const_mul (a * (vP / R)))))
  have hinner_lim_zero :
      ⟪evaderPos pE0₀ vE ψE₀ q₀.1 - rotVec (-a * q₀.2) (exitPoint pE0₀ R ψE₀),
        vE • EuclideanGeometry.unitDir ψE₀ -
          (a * (vP / R)) • perpVec (rotVec (-a * q₀.2) (exitPoint pE0₀ R ψE₀))⟫_ℝ = 0 := by
    refine tendsto_nhds_unique hinner_sub ?_
    simpa only [hderiv_zero_seq] using (tendsto_const_nhds (x := (0 : ℝ)))
  rw [hq₀_eq] at hinner_lim_zero; dsimp only at hinner_lim_zero
  have heq_rate := inner_exit_perpVec_eq_mul_excTerminalDistRate (vP := vP) (ψE := ψE₀)
    hp₀ hρ hρ2₀ hvE ha
  rw [hinner_lim_zero] at heq_rate
  exact (ne_of_lt (mul_neg_of_pos_of_neg hρ hrate)) heq_rate.symm

/-- **Open-neighborhood stability of pure exit-point capture**: if `(pE0₀, ψE₀)` satisfies
`‖pE0₀‖ + ρ < R`, `0 < ρ`, `0 ≤ vP`, `vP < vE`, `a ^ 2 = 1`, `(exitTime, chordOffsetAngle R ρ)` is
the strict unique maximizer of `captureConfigObjective R vP` on `captureConfigSet`, and
`excTerminalDistRate R ρ vP vE a pE0₀ ψE₀ < 0`, then `worstCaseRange = excRange` holds on an open
neighborhood of `(pE0₀, ψE₀)` (including across the negative horizontal `arctan2` branch cut). -/
theorem eventually_worstCaseRange_eq_excRange_nhds {pE0₀ : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP vE a ψE₀ : ℝ} (h_init₀ : ‖pE0₀‖ + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 ≤ vP)
    (hvP : vP < vE) (ha : a ^ 2 = 1)
    (huniq : ∀ q ∈ captureConfigSet pE0₀ R ρ vE a ψE₀,
      q ≠ (exitTime pE0₀ R vE ψE₀, chordOffsetAngle R ρ) →
        captureConfigObjective R vP q < excRange pE0₀ R ρ vP vE ψE₀)
    (hrate : excTerminalDistRate R ρ vP vE a pE0₀ ψE₀ < 0) :
    ∃ δ > 0, ∀ (pE0 : EuclideanSpace ℝ (Fin 2)) (ψE : ℝ),
      dist pE0 pE0₀ < δ → |ψE - ψE₀| < δ →
        worstCaseRange pE0 R ρ vP vE a ψE = excRange pE0 R ρ vP vE ψE := by
  have hvE : 0 < vE := lt_of_le_of_lt hvP0 hvP
  have hp₀ : ‖pE0₀‖ < R := by linarith
  have hρ2₀ : ρ ≤ 2 * R := by linarith [norm_nonneg pE0₀]
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0₀) hp₀
  by_contra hnot; push Not at hnot
  let gap := R - (‖pE0₀‖ + ρ)
  have hgap_pos : 0 < gap := sub_pos.mpr h_init₀
  obtain ⟨pΨ, hpΨ⟩ := Classical.axiomOfChoice fun n : ℕ ↦
    show ∃ x : EuclideanSpace ℝ (Fin 2) × ℝ,
        dist x.1 pE0₀ < min (gap / 2) (1 / ((n : ℝ) + 1)) ∧
          |x.2 - ψE₀| < min (gap / 2) (1 / ((n : ℝ) + 1)) ∧
          worstCaseRange x.1 R ρ vP vE a x.2 ≠ excRange x.1 R ρ vP vE x.2 by
      obtain ⟨p, ψ, h1, h2, h3⟩ := hnot (min (gap / 2) (1 / ((n : ℝ) + 1)))
        (lt_min (half_pos hgap_pos) (by positivity))
      exact ⟨(p, ψ), h1, h2, h3⟩
  have hp_init : ∀ n, ‖(pΨ n).1‖ + ρ < R := fun n ↦ by
    have hd : ‖(pΨ n).1 - pE0₀‖ < gap / 2 := by
      rw [← dist_eq_norm]; exact (hpΨ n).1.trans_le (min_le_left _ _)
    have htri : ‖(pΨ n).1‖ ≤ ‖pE0₀‖ + ‖(pΨ n).1 - pE0₀‖ := by
      simpa using norm_add_le pE0₀ ((pΨ n).1 - pE0₀)
    dsimp only [gap] at hd; linarith
  have hp_lt_R : ∀ n, ‖(pΨ n).1‖ < R := fun n ↦ by linarith [hp_init n]
  obtain ⟨qSeq, hqSeq⟩ := Classical.axiomOfChoice fun n : ℕ ↦
    show ∃ q : ℝ × ℝ, q ∈ captureConfigSet (pΨ n).1 R ρ vE a (pΨ n).2 ∧
        captureConfigObjective R vP q = worstCaseRange (pΨ n).1 R ρ vP vE a (pΨ n).2 by
      obtain ⟨q, hq, hmax, _⟩ := exists_maximizer_captureConfigSet (vP := vP) (ψE := (pΨ n).2)
        (hp_init n) hρ.le hvE ha
      exact ⟨q, hq, hmax⟩
  have htgc_seq : ∀ n, qSeq n ∈ Set.Icc 0 (2 * R / vE) ×ˢ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧
      IsTouchAndGoCapture (pΨ n).1 R ρ vP vE a (pΨ n).2
        (worstCaseInitialAngle (pΨ n).1 R ρ vP vE a (pΨ n).2) (qSeq n).1 := fun n ↦ by
    have hlt_exc := lt_of_le_of_ne
      (excRange_le_worstCaseRange (hp_init n) hρ.le hvE ha) (hpΨ n).2.2.symm
    rcases worstCase_exc_or_touchAndGo (hp_init n) hρ hvP0 hvP ha (hqSeq n).1 (hqSeq n).2 with
      ⟨_, _, hwc_eq⟩ | ⟨_, htgc⟩
    · exfalso
      rw [excRange_def, excOffsetAngle_def, speedRatio_def] at hlt_exc
      linarith [show vP / vE * exitDist (pΨ n).1 R (pΨ n).2 / R =
        (vP / vE) * (exitDist (pΨ n).1 R (pΨ n).2 / R) by ring]
    · have hqn1 := mem_captureConfigSet_iff.mp (hqSeq n).1
      refine ⟨⟨⟨hqn1.1.1, ?_⟩, hqn1.2.1⟩, htgc⟩
      calc
        (qSeq n).1 ≤ exitTime (pΨ n).1 R vE (pΨ n).2 := hqn1.1.2
        _ = exitDist (pΨ n).1 R (pΨ n).2 / vE := exitTime_def _ _ _ _
        _ ≤ (2 * R) / vE := div_le_div_of_nonneg_right
          (by linarith [exitDist_le_add_norm (hp_lt_R n) (pΨ n).2, hp_lt_R n]) hvE.le
  have hderiv_zero_seq : ∀ n,
      ⟪evaderPos (pΨ n).1 vE (pΨ n).2 (qSeq n).1 -
          rotVec (-a * (qSeq n).2) (exitPoint (pΨ n).1 R (pΨ n).2),
        vE • EuclideanGeometry.unitDir (pΨ n).2 -
          (a * (vP / R)) • perpVec (rotVec (-a * (qSeq n).2)
            (exitPoint (pΨ n).1 R (pΨ n).2))⟫_ℝ = 0 := fun n ↦ by
    let θn := worstCaseInitialAngle (pΨ n).1 R ρ vP vE a (pΨ n).2
    have hd0 : HasDerivAt
        (fun s ↦ losDist (pursuerPos R vP a θn s) (evaderPos (pΨ n).1 vE (pΨ n).2 s) ^ 2)
        0 (qSeq n).1 := by
      convert (isTouchAndGoCapture_iff.mp (htgc_seq n).2).2.2.1.pow 2 using 1; ring
    have hd_perp := hasDerivAt_losDist_sq_perpVec (pE0 := (pΨ n).1) (vE := vE) (ψE := (pΨ n).2)
      (vP := vP) (θP0 := θn) (t := (qSeq n).1) hR.ne' ha
    have hP_eq : pursuerPos R vP a θn (qSeq n).1 =
        rotVec (-a * (qSeq n).2) (exitPoint (pΨ n).1 R (pΨ n).2) := by
      rw [rotVec_exitPoint_eq (hp_lt_R n), pursuerPos_def,
        pursuerAngle_worstCaseInitialAngle, ← (hqSeq n).2, captureConfigObjective_def]
      congr 2; ring
    have heq0 := hd_perp.unique hd0
    rw [hP_eq] at heq0; linarith
  exact limit_contradiction_of_tgc_seq hp₀ hρ hρ2₀ hvE ha huniq hrate
    (fun n ↦ (pΨ n).1) (fun n ↦ (pΨ n).2) qSeq hp_init hp_lt_R
    (tendsto_of_dist_lt_inv_succ fun n ↦ (hpΨ n).1.trans_le (min_le_right _ _))
    (tendsto_of_dist_lt_inv_succ fun n ↦ by
      rw [Real.dist_eq]; exact (hpΨ n).2.1.trans_le (min_le_right _ _))
    (fun n ↦ (hqSeq n).1) (fun n ↦ (hqSeq n).2) (fun n ↦ (htgc_seq n).1) hderiv_zero_seq

/-- **Horizontal-axis open-neighborhood pure-EXC theorem around `0` and `π`**: whenever
`|r| + ρ < R`, `0 < ρ`, `0 < vP`, `vP < vE`, `a ^ 2 = 1`, and
`ρ ^ 2 * (vE ^ 2 + vP ^ 2) < 4 * R ^ 2 * vP ^ 2`, there exists `δ > 0` such that every heading
`ψE` within `δ` of `0` or `π` has `worstCaseRange = excRange`. -/
theorem exists_nhds_zero_and_pi_pure_exc {r R ρ vP vE a : ℝ}
    (hrR : |r| + ρ < R) (hρ : 0 < ρ) (hvP0 : 0 < vP) (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hcond : ρ ^ 2 * (vE ^ 2 + vP ^ 2) < 4 * R ^ 2 * vP ^ 2) :
    ∃ δ > 0, ∀ ψE : ℝ, (|ψE| < δ ∨ |ψE - Real.pi| < δ) →
      worstCaseRange (evaderAxisInit r) R ρ vP vE a ψE =
        excRange (evaderAxisInit r) R ρ vP vE ψE := by
  have hvE : 0 < vE := hvP0.trans hvP
  have hρR : ρ < R := by linarith [abs_nonneg r]
  have hR : 0 < R := hρ.trans hρR
  have h_init : ‖evaderAxisInit r‖ + ρ < R := by rwa [norm_evaderAxisInit]
  have hrate_neg : ∀ ψE₀ : ℝ, Real.sin ψE₀ = 0 →
      excTerminalDistRate R ρ vP vE a (evaderAxisInit r) ψE₀ < 0 := fun ψE₀ hsin0 ↦ by
    rw [excTerminalDistRate_eq_radial hR (Or.inr hsin0)]
    linarith [(radial_rate_sign_lt hρ hρR hvP0 hvE).1.mpr hcond]
  obtain ⟨hrad0, hrad_pi⟩ := exitPoint_evaderAxisInit_zero_pi (r := r) hR
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := eventually_worstCaseRange_eq_excRange_nhds h_init hρ hvP0.le hvP ha
    (worstCaseRange_eq_excRange_of_radial_exit h_init hρ hvP0 hvP ha hrad0 hcond.le).1
    (hrate_neg 0 Real.sin_zero)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := eventually_worstCaseRange_eq_excRange_nhds h_init hρ hvP0.le hvP ha
    (worstCaseRange_eq_excRange_of_radial_exit h_init hρ hvP0 hvP ha hrad_pi hcond.le).1
    (hrate_neg Real.pi Real.sin_pi)
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, fun ψE hψ ↦ ?_⟩
  rcases hψ with h0 | hpi
  · exact hδ₀ (evaderAxisInit r) ψE (by simp [hδ₀_pos])
      (by rw [sub_zero]; exact h0.trans_le (min_le_left _ _))
  · exact hδ₁ (evaderAxisInit r) ψE (by simp [hδ₁_pos]) (hpi.trans_le (min_le_right _ _))

/-- Benchmark heading-regime synthesis on `R = 1`, `r = 2 / 5`, `ρ = 1 / 2`, `vP = 1 / 2`,
`vE = 1`, `a = -1`: worst-case capture is pure exit-point capture on open intervals around `0` and
`π`, while achieving interior `IsTouchAndGoCapture` with `excRange < worstCaseRange` at
intermediate headings `3 * π / 2` and `8 * π / 5`. -/
theorem benchmark_heading_regime_exc_and_tgc :
    (∃ δ > 0, ∀ ψE : ℝ, (|ψE| < δ ∨ |ψE - Real.pi| < δ) →
      worstCaseRange (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) ψE =
        excRange (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 ψE) ∧
    (∃ t ∈ Set.Ioo 0 (exitTime (evaderAxisInit (2 / 5)) 1 1 (3 * Real.pi / 2)),
      IsTouchAndGoCapture (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) (3 * Real.pi / 2)
        (worstCaseInitialAngle (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1)
          (3 * Real.pi / 2)) t) ∧
    (∃ t ∈ Set.Ioo 0 (exitTime (evaderAxisInit (2 / 5)) 1 1 (8 * Real.pi / 5)),
      IsTouchAndGoCapture (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1) (8 * Real.pi / 5)
        (worstCaseInitialAngle (evaderAxisInit (2 / 5)) 1 (1 / 2) (1 / 2) 1 (-1)
          (8 * Real.pi / 5)) t) :=
  ⟨exists_nhds_zero_and_pi_pure_exc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
   benchmark_worstCase_touchAndGo_witness.2,
   benchmark_tac_lt_exc_lt_worstCase.2.2⟩

/-! ### Section 3: Parametric Study — Speed Ratio Sensitivity -/

private lemma le_worstCaseRange_of_mem {pE0 : EuclideanSpace ℝ (Fin 2)} {R ρ vP vE a ψE : ℝ}
    {q : ℝ × ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE) (ha : a ^ 2 = 1)
    (hq : q ∈ captureConfigSet pE0 R ρ vE a ψE) :
    captureConfigObjective R vP q ≤ worstCaseRange pE0 R ρ vP vE a ψE := by
  obtain ⟨q_max, _, hmax, hle_all⟩ :=
    exists_maximizer_captureConfigSet (vP := vP) (ψE := ψE) h_init hρ hvE ha
  rw [← hmax]; exact hle_all q hq

/-- Every feasible capture configuration `(t, φ) ∈ captureConfigSet pE0 R ρ vE a ψE` lies in the
boundary annulus `R - ρ ≤ ‖evaderPos pE0 vE ψE t‖ ≤ R` and occurs strictly after the evader's
closest approach to the origin (`0 < vE * t + ⟪pE0, unitDir ψE⟫_ℝ`). -/
theorem norm_evaderPos_mem_Icc_of_mem_captureConfigSet {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vE a ψE : ℝ} {q : ℝ × ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE)
    (hq : q ∈ captureConfigSet pE0 R ρ vE a ψE) :
    ‖evaderPos pE0 vE ψE q.1‖ ∈ Set.Icc (R - ρ) R ∧
      0 < vE * q.1 + ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ := by
  rw [mem_captureConfigSet_iff] at hq
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  let P := R • EuclideanGeometry.unitDir
    (Real.arctan2 (exitPoint pE0 R ψE 1) (exitPoint pE0 R ψE 0) - a * q.2)
  have hP_norm : ‖P‖ = R := by
    dsimp only [P]
    rw [norm_smul, Real.norm_of_nonneg hR.le, EuclideanGeometry.norm_unitDir, mul_one]
  have hdist : ‖P - evaderPos pE0 vE ψE q.1‖ ≤ ρ := by
    rw [← dist_eq_norm, dist_comm, ← losDist_def]; exact hq.2.2
  have htri : ‖P‖ ≤ ‖evaderPos pE0 vE ψE q.1‖ + ‖P - evaderPos pE0 vE ψE q.1‖ := by
    simpa using norm_add_le (evaderPos pE0 vE ψE q.1) (P - evaderPos pE0 vE ψE q.1)
  have hlo : R - ρ ≤ ‖evaderPos pE0 vE ψE q.1‖ := by linarith
  have hhi : ‖evaderPos pE0 vE ψE q.1‖ ≤ R :=
    mem_containmentRegion_iff.mp ((evaderPos_mem_containmentRegion_iff hp hvE hq.1.1).mpr hq.1.2)
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  by_contra hle; push Not at hle
  have hsq_ev : ‖evaderPos pE0 vE ψE q.1‖ ^ 2 =
      ‖pE0‖ ^ 2 + vE * q.1 * (vE * q.1 + 2 * ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ) := by
    rw [evaderPos_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
    simp only [EuclideanGeometry.norm_unitDir, mul_one, sq_abs]; ring
  have hprod_np : vE * q.1 * (vE * q.1 + 2 * ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hvE.le hq.1.1)
      (by linarith [mul_nonneg hvE.le hq.1.1])
  linarith [pow_lt_pow_left₀ (by linarith : ‖pE0‖ < R - ρ) (norm_nonneg pE0) two_ne_zero,
    pow_le_pow_left₀ (by linarith [norm_nonneg pE0] : 0 ≤ R - ρ) hlo 2]

/-- **Speed-ratio supermodularity of optimal capture time and radial evader position**: for
`‖pE0‖ + ρ < R`, `0 ≤ ρ`, `0 < vE`, `a ^ 2 = 1`, and `vP₁ < vP₂`, if `q₁ = (t₁, φ₁)` and
`q₂ = (t₂, φ₂)` maximize `captureConfigObjective` on `captureConfigSet` at `vP₁` and `vP₂`, then
`t₁ ≤ t₂` and `‖evaderPos pE0 vE ψE t₁‖ ≤ ‖evaderPos pE0 vE ψE t₂‖` (capture occurs later and
closer to `containmentRing R` as the speed ratio increases). -/
theorem optimal_captureTime_and_norm_mono_vP {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vP₁ vP₂ vE a ψE : ℝ} {q₁ q₂ : ℝ × ℝ}
    (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ) (hvE : 0 < vE) (ha : a ^ 2 = 1) (hvP : vP₁ < vP₂)
    (hq₁ : q₁ ∈ captureConfigSet pE0 R ρ vE a ψE)
    (hmax₁ : captureConfigObjective R vP₁ q₁ = worstCaseRange pE0 R ρ vP₁ vE a ψE)
    (hq₂ : q₂ ∈ captureConfigSet pE0 R ρ vE a ψE)
    (hmax₂ : captureConfigObjective R vP₂ q₂ = worstCaseRange pE0 R ρ vP₂ vE a ψE) :
    q₁.1 ≤ q₂.1 ∧ ‖evaderPos pE0 vE ψE q₁.1‖ ≤ ‖evaderPos pE0 vE ψE q₂.1‖ := by
  have hR : 0 < R := by linarith [norm_nonneg pE0]
  have hle₁ : captureConfigObjective R vP₁ q₂ ≤ captureConfigObjective R vP₁ q₁ := by
    rw [hmax₁]; exact le_worstCaseRange_of_mem h_init hρ hvE ha hq₂
  have hle₂ : captureConfigObjective R vP₂ q₁ ≤ captureConfigObjective R vP₂ q₂ := by
    rw [hmax₂]; exact le_worstCaseRange_of_mem h_init hρ hvE ha hq₁
  rw [captureConfigObjective_def, captureConfigObjective_def] at hle₁ hle₂
  have hdiff : ((vP₂ - vP₁) / R) * (q₁.1 - q₂.1) ≤ 0 := by
    have hsum := add_le_add hle₁ hle₂
    linarith [show ((vP₂ - vP₁) / R) * (q₁.1 - q₂.1) =
      ((q₂.2 + vP₁ / R * q₂.1) + (q₁.2 + vP₂ / R * q₁.1)) -
        ((q₁.2 + vP₁ / R * q₁.1) + (q₂.2 + vP₂ / R * q₂.1)) by field_simp [hR.ne']; ring]
  have ht_le : q₁.1 ≤ q₂.1 := by
    by_contra hgt; push Not at hgt
    linarith [mul_pos (div_pos (sub_pos.mpr hvP) hR) (sub_pos.mpr hgt)]
  refine ⟨ht_le, ?_⟩
  have hafter₁ := (norm_evaderPos_mem_Icc_of_mem_captureConfigSet h_init hρ hvE hq₁).2
  have hsq_diff : ‖evaderPos pE0 vE ψE q₂.1‖ ^ 2 - ‖evaderPos pE0 vE ψE q₁.1‖ ^ 2 =
      vE * (q₂.1 - q₁.1) * ((vE * q₁.1 + ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ) +
        (vE * q₂.1 + ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ)) := by
    rw [evaderPos_def, evaderPos_def, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_right, inner_smul_right]
    simp only [EuclideanGeometry.norm_unitDir, mul_one, sq_abs]; ring
  have hafter₂ : 0 < vE * q₂.1 + ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ := by
    linarith [mul_le_mul_of_nonneg_left ht_le hvE.le]
  have hprod_nn := mul_nonneg (mul_nonneg hvE.le (sub_nonneg.mpr ht_le))
    (by linarith : 0 ≤ (vE * q₁.1 + ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ) +
      (vE * q₂.1 + ⟪pE0, EuclideanGeometry.unitDir ψE⟫_ℝ))
  nlinarith [norm_nonneg (evaderPos pE0 vE ψE q₁.1), norm_nonneg (evaderPos pE0 vE ψE q₂.1)]

/-! ### Section 4: Parametric Study — Capture-Radius Sensitivity -/

private lemma exit_chord_time_gap_bounds {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R ρ vE a ψE : ℝ} {q : ℝ × ℝ} (h_init : ‖pE0‖ + ρ < R) (hρ : 0 ≤ ρ)
    (hvE : 0 < vE) (ha : a ^ 2 = 1) (hq : q ∈ captureConfigSet pE0 R ρ vE a ψE) :
    vE * (exitTime pE0 R vE ψE - q.1) ≤ (4 * R ^ 2 / (R ^ 2 - ‖pE0‖ ^ 2)) * ρ ∧
      2 * R * |Real.sin (q.2 / 2)| ≤ (1 + 4 * R ^ 2 / (R ^ 2 - ‖pE0‖ ^ 2)) * ρ := by
  have hq_orig := hq; rw [mem_captureConfigSet_iff] at hq
  have hp : ‖pE0‖ < R := by linarith
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hgap_pos : 0 < R ^ 2 - ‖pE0‖ ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hp (norm_nonneg pE0) two_ne_zero)
  set d := exitDist pE0 R ψE
  set s := vE * (exitTime pE0 R vE ψE - q.1)
  set F := exitPoint pE0 R ψE
  set u := EuclideanGeometry.unitDir ψE
  have hs_nn : 0 ≤ s := mul_nonneg hvE.le (sub_nonneg.mpr hq.1.2)
  have hd_pos : 0 < d := exitDist_pos hp ψE
  have hs_le_d : s ≤ d := by
    dsimp only [s, d]; rw [exitTime_def, mul_sub, mul_div_cancel₀ _ hvE.ne']
    linarith [mul_nonneg hvE.le hq.1.1]
  have hF_norm : ‖F‖ = R := mem_containmentRing_iff.mp (exitPoint_mem_containmentRing hp ψE)
  have hev_eq : evaderPos pE0 vE ψE q.1 = F - s • u :=
    evaderPos_eq_exitPoint_sub pE0 R hvE.ne' ψE q.1
  have hpE0_sq : ‖pE0‖ ^ 2 = R ^ 2 - 2 * d * ⟪F, u⟫_ℝ + d ^ 2 := by
    conv_lhs => rw [show pE0 = F - d • u by dsimp only [F, d, u]; rw [exitPoint_def]; abel]
    rw [norm_sub_sq_real, hF_norm, inner_smul_right, norm_smul, Real.norm_of_nonneg hd_pos.le,
      EuclideanGeometry.norm_unitDir, mul_one]; ring
  have hev_sq : ‖evaderPos pE0 vE ψE q.1‖ ^ 2 = R ^ 2 - 2 * s * ⟪F, u⟫_ℝ + s ^ 2 := by
    rw [hev_eq, norm_sub_sq_real, hF_norm, inner_smul_right, norm_smul, Real.norm_of_nonneg hs_nn,
      EuclideanGeometry.norm_unitDir, mul_one]; ring
  have hlo := (norm_evaderPos_mem_Icc_of_mem_captureConfigSet h_init hρ hvE hq_orig).1.1
  have hev_gap : R ^ 2 - ‖evaderPos pE0 vE ψE q.1‖ ^ 2 ≤ 2 * R * ρ := by
    have := pow_le_pow_left₀ (by linarith [norm_nonneg pE0]) hlo 2; nlinarith [sq_nonneg ρ]
  have hid : s * (R ^ 2 - ‖pE0‖ ^ 2) + s * d * (d - s) =
      d * (R ^ 2 - ‖evaderPos pE0 vE ψE q.1‖ ^ 2) := by rw [hpE0_sq, hev_sq]; ring
  have hs_mul_le : s * (R ^ 2 - ‖pE0‖ ^ 2) ≤ 4 * R ^ 2 * ρ := by
    have hnn1 := mul_nonneg (mul_nonneg hs_nn hd_pos.le) (sub_nonneg.mpr hs_le_d)
    have hle1 := mul_le_mul_of_nonneg_left hev_gap hd_pos.le
    have hle2 := mul_le_mul_of_nonneg_right
      (by linarith [exitDist_le_add_norm hp ψE] : d ≤ 2 * R) (by positivity : 0 ≤ 2 * R * ρ)
    linarith
  have hs_bound : s ≤ (4 * R ^ 2 / (R ^ 2 - ‖pE0‖ ^ 2)) * ρ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hgap_pos]; linarith
  refine ⟨hs_bound, ?_⟩
  set θF := Real.arctan2 (F 1) (F 0)
  let P := R • EuclideanGeometry.unitDir (θF - a * q.2)
  have hchord : dist F P = 2 * R * |Real.sin (q.2 / 2)| := by
    have hF_θF : F = R • EuclideanGeometry.unitDir θF := exitPoint_eq_smul_arctan2 hp ψE
    rw [hF_θF, dist_smul_unitDir hR.le, show (θF - (θF - a * q.2)) / 2 = a * (q.2 / 2) by ring]
    rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp
  have hFE : dist F (evaderPos pE0 vE ψE q.1) = s := by
    rw [hev_eq, dist_eq_norm, show F - (F - s • u) = s • u by abel,
      norm_smul, Real.norm_of_nonneg hs_nn, EuclideanGeometry.norm_unitDir, mul_one]
  linarith [dist_triangle F (evaderPos pE0 vE ψE q.1) P,
    show dist (evaderPos pE0 vE ψE q.1) P ≤ ρ by rw [← losDist_def]; exact hq.2.2]

/-- **Zero-capture-radius limit (`ρ → 0+`)**: as the capture radius `ρ → 0+`, the worst-case
capture range `worstCaseRange pE0 R ρ vP vE a ψE` converges to the point-capture range
`pcRange pE0 R vP vE ψE`. -/
theorem worstCaseRange_tendsto_pcRange_as_rho_zero {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R vP vE a ψE : ℝ} (hp : ‖pE0‖ < R) (hvP0 : 0 ≤ vP) (hvE : 0 < vE) (ha : a ^ 2 = 1) :
    Tendsto (fun ρ ↦ worstCaseRange pE0 R ρ vP vE a ψE)
      (𝓝[≥] 0) (𝓝 (pcRange pE0 R vP vE ψE)) := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg pE0) hp
  have hgap_pos : 0 < R ^ 2 - ‖pE0‖ ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hp (norm_nonneg pE0) two_ne_zero)
  let M := 1 + 4 * R ^ 2 / (R ^ 2 - ‖pE0‖ ^ 2)
  have hM_pos : 0 < M := by positivity
  let ρ_max := min (R - ‖pE0‖) (2 * R / M)
  have hmem_nhds : Set.Ico (0 : ℝ) ρ_max ∈ 𝓝[≥] (0 : ℝ) :=
    Ico_mem_nhdsGE (lt_min (sub_pos.mpr hp) (div_pos (by positivity) hM_pos))
  have hlo_ev : ∀ᶠ ρ in 𝓝[≥] (0 : ℝ),
      pcRange pE0 R vP vE ψE ≤ worstCaseRange pE0 R ρ vP vE a ψE := by
    refine Filter.mem_of_superset hmem_nhds fun ρ hρ ↦ ?_
    change pcRange pE0 R vP vE ψE ≤ worstCaseRange pE0 R ρ vP vE a ψE
    have h_init : ‖pE0‖ + ρ < R := by linarith [hρ.2.trans_le (min_le_left _ _)]
    have hge := excRange_le_worstCaseRange (vP := vP) (a := a) (ψE := ψE) h_init hρ.1 hvE ha
    have hchord_nn : 0 ≤ chordOffsetAngle R ρ :=
      chordOffsetAngle_nonneg hR hρ.1 (by linarith [norm_nonneg pE0])
    rw [excRange_def, excOffsetAngle_def] at hge; rw [pcRange_def]; linarith
  have hhi_ev : ∀ᶠ ρ in 𝓝[≥] (0 : ℝ),
      worstCaseRange pE0 R ρ vP vE a ψE ≤
        chordOffsetAngle R (M * ρ) + pcRange pE0 R vP vE ψE := by
    refine Filter.mem_of_superset hmem_nhds fun ρ hρ ↦ ?_
    change worstCaseRange pE0 R ρ vP vE a ψE ≤
      chordOffsetAngle R (M * ρ) + pcRange pE0 R vP vE ψE
    have h_init : ‖pE0‖ + ρ < R := by linarith [hρ.2.trans_le (min_le_left _ _)]
    obtain ⟨q, hq, hmax, _⟩ :=
      exists_maximizer_captureConfigSet (vP := vP) (ψE := ψE) h_init hρ.1 hvE ha
    have hw_le := (exit_chord_time_gap_bounds h_init hρ.1 hvE ha hq).2
    rw [mem_captureConfigSet_iff] at hq
    have hsin_le : Real.sin (q.2 / 2) ≤ (M * ρ) / (2 * R) := by
      have h2R : 0 < 2 * R := by positivity
      rw [le_div_iff₀ h2R, mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) h2R.le).trans hw_le
    have hφ_le : q.2 ≤ chordOffsetAngle R (M * ρ) := by
      have harc := Real.monotone_arcsin hsin_le
      rw [Real.arcsin_sin (by linarith [hq.2.1.1, Real.pi_pos])
        (by linarith [hq.2.1.2, Real.pi_pos])] at harc
      rw [chordOffsetAngle_def]; linarith
    have ht_le : (vP / R) * q.1 ≤ pcRange pE0 R vP vE ψE := by
      have h1 := mul_le_mul_of_nonneg_left hq.1.2 (div_nonneg hvP0 hR.le)
      have h2 : (vP / R) * exitTime pE0 R vE ψE = pcRange pE0 R vP vE ψE := by
        rw [pcRange_def, speedRatio_def, exitTime_def]; ring
      linarith
    rw [← hmax, captureConfigObjective_def]; linarith
  have hupper_tendsto : Tendsto (fun ρ ↦ chordOffsetAngle R (M * ρ) + pcRange pE0 R vP vE ψE)
      (𝓝[≥] 0) (𝓝 (pcRange pE0 R vP vE ψE)) := by
    have hc : Continuous (fun ρ : ℝ ↦
        2 * Real.arcsin ((M * ρ) / (2 * R)) + pcRange pE0 R vP vE ψE) :=
      ((Real.continuous_arcsin.comp
        ((continuous_id.const_mul M).div_const (2 * R))).const_mul 2).add continuous_const
    have ht0 := hc.tendsto 0
    simp only [mul_zero, zero_div, Real.arcsin_zero, zero_add] at ht0
    simpa only [chordOffsetAngle_def] using ht0.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto hlo_ev hhi_ev

private lemma exitPoint_sub_chord_decomp {R a θF φ : ℝ} (ha : a ^ 2 = 1) :
    R • EuclideanGeometry.unitDir θF - R • EuclideanGeometry.unitDir (θF - a * φ) =
      (1 - Real.cos φ) • (R • EuclideanGeometry.unitDir θF) +
        (a * Real.sin φ) • perpVec (R • EuclideanGeometry.unitDir θF) := by
  have hca : Real.cos (a * φ) = Real.cos φ := by rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp
  have hsa : Real.sin (a * φ) = a * Real.sin φ := by
    rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp
  apply planar_ext <;>
    simp only [perpVec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  · rw [Real.cos_sub, hca, hsa]; ring
  · rw [Real.sin_sub, hca, hsa]; ring

private lemma abs_inner_perpVec_exitPoint_le {pE0 : EuclideanSpace ℝ (Fin 2)} (R ψE : ℝ) :
    |⟪perpVec (exitPoint pE0 R ψE), EuclideanGeometry.unitDir ψE⟫_ℝ| ≤ ‖pE0‖ := by
  have heq : ⟪perpVec (exitPoint pE0 R ψE), EuclideanGeometry.unitDir ψE⟫_ℝ =
      ⟪perpVec pE0, EuclideanGeometry.unitDir ψE⟫_ℝ := by
    rw [exitPoint_def, inner_fin2, inner_fin2]
    simp only [perpVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
      EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]; ring
  have hnorm_perp : ‖perpVec pE0‖ = ‖pE0‖ := by
    have hsq : ‖perpVec pE0‖ ^ 2 = ‖pE0‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_fin2, inner_fin2]
      simp only [perpVec, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one]; ring
    nlinarith [norm_nonneg (perpVec pE0), norm_nonneg pE0]
  rw [heq]
  exact (abs_real_inner_le_norm _ _).trans_eq
    (by rw [hnorm_perp, EuclideanGeometry.norm_unitDir, mul_one])

private lemma half_angle_sub_le_div_cos {α β : ℝ} (h0 : 0 ≤ α) (hlt : α < β)
    (hhi : β ≤ Real.pi / 4) :
    β - α ≤ (Real.sin β - Real.sin α) / Real.cos β := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
    Real.continuous_sin.continuousOn (fun z _ ↦ Real.hasDerivAt_sin z)
  have hcos_β_pos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_le : Real.cos β ≤ Real.cos ξ :=
    Real.cos_le_cos_of_nonneg_of_le_pi (h0.trans hξ.1.le) (by linarith [Real.pi_pos]) hξ.2.le
  have hdiff_pos : 0 < β - α := sub_pos.mpr hlt
  rw [le_div_iff₀ hcos_β_pos, ((eq_div_iff hdiff_pos.ne').mp hslope).symm, mul_comm]
  exact mul_le_mul_of_nonneg_right hcos_le hdiff_pos.le

private lemma small_rho_chord_strict_algebra {R ρ γ r_bar ε s φ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hρ2 : ρ ≤ 2 * R) (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hr_nn : 0 ≤ r_bar) (hr_add_lt : r_bar + ε < γ) (hs_nn : 0 ≤ s)
    (hφ₀_lt : chordOffsetAngle R ρ < φ) (hφ_hi : φ ≤ Real.pi / 2)
    (hsin₀ : 2 * R * Real.sin (chordOffsetAngle R ρ / 2) = ρ)
    (hx₁_lt_eps : Real.sin (φ / 2) < ε) (hx₁_lt_gap : Real.sin (φ / 2) < 1 - (r_bar + ε) / γ)
    (hquad : (2 * R * Real.sin (φ / 2)) ^ 2 -
      2 * s * ((2 * R * Real.sin (φ / 2)) * (r_bar + Real.sin (φ / 2))) + s ^ 2 ≤ ρ ^ 2) :
    φ - chordOffsetAngle R ρ - γ * (s / R) < 0 := by
  have hφ₀_nn : 0 ≤ chordOffsetAngle R ρ := chordOffsetAngle_nonneg hR hρ.le hρ2
  have hsin_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set x₁ := Real.sin (φ / 2)
  set w := 2 * R * x₁
  set A := r_bar + x₁
  have hA_lt_re : A < r_bar + ε := by dsimp only [A]; linarith
  have hA_lt1 : A < 1 := hA_lt_re.trans (hr_add_lt.trans hγ_lt1)
  have hA_nn : 0 ≤ A := add_nonneg hr_nn hsin_pos.le
  have hw_sub_ρ : w - ρ ≤ A * s := by
    have hsq_A : (w - A * s) ^ 2 ≤ ρ ^ 2 := by
      have hA2_le := mul_le_of_le_one_left (sq_nonneg s) (by nlinarith : A ^ 2 ≤ 1)
      nlinarith
    have habs : |w - A * s| ≤ ρ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hρ.le]; exact Real.sqrt_le_sqrt hsq_A
    linarith [le_abs_self (w - A * s)]
  have hw_gt_ρ : ρ < w := by
    have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith : chordOffsetAngle R ρ / 2 < φ / 2)
    rw [← hsin₀]; exact mul_lt_mul_of_pos_left hlt (by positivity)
  have hs_pos : 0 < s := by
    by_contra hs0; rw [le_antisymm (not_lt.mp hs0) hs_nn, mul_zero] at hw_sub_ρ; linarith
  have hmvt_le : φ - chordOffsetAngle R ρ ≤ (w - ρ) / (R * Real.cos (φ / 2)) := by
    have hhalf := half_angle_sub_le_div_cos (by linarith : 0 ≤ chordOffsetAngle R ρ / 2)
      (by linarith : chordOffsetAngle R ρ / 2 < φ / 2) (by linarith)
    have hdiff_sin : x₁ - Real.sin (chordOffsetAngle R ρ / 2) = (w - ρ) / (2 * R) := by
      have hw_eq : 2 * R * x₁ = w := rfl
      field_simp [hR.ne']; linarith
    rw [hdiff_sin] at hhalf
    linarith [show 2 * (((w - ρ) / (2 * R)) / Real.cos (φ / 2)) =
      (w - ρ) / (R * Real.cos (φ / 2)) by field_simp [hR.ne', hcos_pos.ne']]
  have hA_lt_γcos : A < γ * Real.cos (φ / 2) := by
    have hx₁_lt1 : x₁ < 1 := hx₁_lt_gap.trans
      (sub_lt_self 1 (div_pos (by linarith) hγ_pos))
    have hx₁_sq_le : x₁ ^ 2 ≤ x₁ := by nlinarith
    have hcos_sq : Real.cos (φ / 2) ^ 2 = 1 - x₁ ^ 2 := by
      dsimp only [x₁]; linear_combination Real.cos_sq_add_sin_sq (φ / 2)
    have h1_sub_le_cos : 1 - x₁ ^ 2 ≤ Real.cos (φ / 2) := by
      have hsq_le : (1 - x₁ ^ 2) ^ 2 ≤ Real.cos (φ / 2) ^ 2 := by
        rw [hcos_sq]; nlinarith [sq_nonneg x₁]
      nlinarith
    have hmul := (div_lt_iff₀ hγ_pos).mp
      ((by linarith : (r_bar + ε) / γ < 1 - x₁ ^ 2).trans_le h1_sub_le_cos)
    linarith
  have hstep_div : (w - ρ) / (R * Real.cos (φ / 2)) < γ * (s / R) := by
    rw [div_lt_iff₀ (mul_pos hR hcos_pos)]
    calc
      w - ρ ≤ A * s := hw_sub_ρ
      _ < (γ * Real.cos (φ / 2)) * s := mul_lt_mul_of_pos_right hA_lt_γcos hs_pos
      _ = γ * (s / R) * (R * Real.cos (φ / 2)) := by field_simp [hR.ne']
  linarith

/-- **Small-capture-radius uniform pure-EXC theorem**: whenever `0 < R`, `0 < vP`, `vP < vE`,
`a ^ 2 = 1`, and `‖pE0‖ < (vP / vE) * R`, there exists an explicit threshold `ρ₀ > 0` such that
for every capture radius `ρ ∈ (0, ρ₀)` and every evader heading `ψE : ℝ`, worst-case capture is
purely exit-point capture (`worstCaseRange pE0 R ρ vP vE a ψE = excRange pE0 R ρ vP vE ψE`). -/
theorem exists_pos_rho_pure_exc_of_norm_lt {pE0 : EuclideanSpace ℝ (Fin 2)}
    {R vP vE a : ℝ} (hR : 0 < R) (hvP0 : 0 < vP) (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hp_lt : ‖pE0‖ < (vP / vE) * R) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, ∀ ψE : ℝ,
      worstCaseRange pE0 R ρ vP vE a ψE = excRange pE0 R ρ vP vE ψE := by
  have hvE : 0 < vE := hvP0.trans hvP
  set γ := vP / vE
  have hγ_pos : 0 < γ := div_pos hvP0 hvE
  have hγ_lt1 : γ < 1 := (div_lt_one hvE).mpr hvP
  have hp : ‖pE0‖ < R := hp_lt.trans (by nlinarith)
  set r_bar := ‖pE0‖ / R
  have hr_bar_lt : r_bar < γ := (div_lt_iff₀ hR).mpr hp_lt
  let M := 1 + 4 * R ^ 2 / (R ^ 2 - ‖pE0‖ ^ 2)
  have hM_pos : 0 < M := by
    have : 0 < R ^ 2 - ‖pE0‖ ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hp (norm_nonneg pE0) two_ne_zero)
    positivity
  let ε := (γ - r_bar) / 2
  have hr_add_lt : r_bar + ε < γ := by dsimp only [ε]; linarith
  let δ_u := min ε (1 - (r_bar + ε) / γ)
  have hδ_u_pos : 0 < δ_u := lt_min (half_pos (sub_pos.mpr hr_bar_lt))
    (sub_pos.mpr ((div_lt_one hγ_pos).mpr hr_add_lt))
  let ρ₀ := min (R - ‖pE0‖) (2 * R * δ_u / M)
  refine ⟨ρ₀, lt_min (sub_pos.mpr hp) (div_pos (by positivity) hM_pos), fun ρ hρ ψE ↦ ?_⟩
  have h_init : ‖pE0‖ + ρ < R := by linarith [hρ.2.trans_le (min_le_left _ _)]
  have hρ_le_2R : ρ ≤ 2 * R := by linarith [norm_nonneg pE0]
  refine worstCaseRange_eq_excRange_of_strict h_init hρ.1.le hvE ha ?_
  rintro ⟨t, φ⟩ hq hne
  have hq_orig := hq
  rw [mem_captureConfigSet_iff] at hq
  set s := vE * (exitTime pE0 R vE ψE - t)
  have hs_nn : 0 ≤ s := mul_nonneg hvE.le (sub_nonneg.mpr hq.1.2)
  have hobj_diff : captureConfigObjective R vP (t, φ) - excRange pE0 R ρ vP vE ψE =
      φ - chordOffsetAngle R ρ - γ * (s / R) := by
    rw [captureConfigObjective_mk, excRange_def, excOffsetAngle_def, speedRatio_def]
    dsimp only [γ, s]; rw [exitTime_def]; field_simp [hR.ne', hvE.ne']; ring
  suffices hneg : φ - chordOffsetAngle R ρ - γ * (s / R) < 0 by linarith
  rcases lt_trichotomy φ (chordOffsetAngle R ρ) with hlt | rfl | hgt
  · linarith [mul_nonneg hγ_pos.le (div_nonneg hs_nn hR.le)]
  · have hs_pos : 0 < s :=
      mul_pos hvE (sub_pos.mpr (lt_of_le_of_ne hq.1.2 (fun ht_eq ↦ hne (Prod.ext ht_eq rfl))))
    linarith [mul_pos hγ_pos (div_pos hs_pos hR)]
  · have hφ₀_nn : 0 ≤ chordOffsetAngle R ρ := chordOffsetAngle_nonneg hR hρ.1.le hρ_le_2R
    have hsin_half_pos : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hq.2.1.2, Real.pi_pos])
    set w := 2 * R * Real.sin (φ / 2)
    have hw_abs : 2 * R * |Real.sin (φ / 2)| = w := by rw [abs_of_pos hsin_half_pos]
    have hw_le_Mρ : w ≤ M * ρ := by
      rw [← hw_abs]; exact (exit_chord_time_gap_bounds h_init hρ.1.le hvE ha hq_orig).2
    have hw_div_lt : Real.sin (φ / 2) < δ_u := by
      have hMρ_lt : M * ρ < 2 * R * δ_u := by
        linarith [(lt_div_iff₀ hM_pos).mp (hρ.2.trans_le (min_le_right _ _))]
      have hlt : 2 * R * Real.sin (φ / 2) < 2 * R * δ_u := hw_le_Mρ.trans_lt hMρ_lt
      exact lt_of_mul_lt_mul_left hlt (by positivity)
    have hsin₀ : 2 * R * Real.sin (chordOffsetAngle R ρ / 2) = ρ := by
      rw [chordOffsetAngle_def, mul_div_cancel_left₀ _ two_ne_zero,
        Real.sin_arcsin (by linarith [div_nonneg hρ.1.le (by positivity : (0 : ℝ) ≤ 2 * R)])
          ((div_le_one (by positivity)).mpr hρ_le_2R)]
      field_simp [hR.ne']
    set F := exitPoint pE0 R ψE
    set u := EuclideanGeometry.unitDir ψE
    set θF := Real.arctan2 (F 1) (F 0)
    let P := R • EuclideanGeometry.unitDir (θF - a * φ)
    have hF_θF : F = R • EuclideanGeometry.unitDir θF := exitPoint_eq_smul_arctan2 hp ψE
    have hev_eq : evaderPos pE0 vE ψE t = F - s • u := evaderPos_eq_exitPoint_sub pE0 R hvE.ne' ψE t
    have hFP_norm : ‖F - P‖ = w := by
      rw [← dist_eq_norm, hF_θF, dist_smul_unitDir hR.le,
        show (θF - (θF - a * φ)) / 2 = a * (φ / 2) by ring]
      rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp [hw_abs]
    have hquad_raw : w ^ 2 - 2 * s * ⟪F - P, u⟫_ℝ + s ^ 2 ≤ ρ ^ 2 := by
      have hd_le : ‖(F - P) - s • u‖ ^ 2 ≤ ρ ^ 2 := by
        rw [show (F - P) - s • u = evaderPos pE0 vE ψE t - P by rw [hev_eq]; abel,
          ← dist_eq_norm, ← losDist_def]
        exact pow_le_pow_left₀ (losDist_nonneg _ _) hq.2.2 2
      rw [norm_sub_sq_real, hFP_norm, inner_smul_right, norm_smul, Real.norm_of_nonneg hs_nn,
        EuclideanGeometry.norm_unitDir, mul_one] at hd_le; linarith
    have hcos_half_pos : 0 < Real.cos (φ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hq.2.1.2, Real.pi_pos]⟩
    have hinner_FP : ⟪F - P, u⟫_ℝ ≤ w * (r_bar + Real.sin (φ / 2)) := by
      have hdecomp : F - P = (1 - Real.cos φ) • F + (a * Real.sin φ) • perpVec F := by
        conv_lhs => rw [hF_θF]
        rw [exitPoint_sub_chord_decomp ha, ← hF_θF]
      rw [hdecomp, inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]
      have h1_cos : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
        have hc2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
          conv_lhs => rw [show φ = 2 * (φ / 2) by ring, Real.cos_two_mul']
          linear_combination Real.cos_sq_add_sin_sq (φ / 2)
        linarith
      have hFu : ⟪F, u⟫_ℝ ≤ R := (le_abs_self _).trans ((abs_real_inner_le_norm F u).trans (by
        rw [mem_containmentRing_iff.mp (exitPoint_mem_containmentRing hp ψE),
          EuclideanGeometry.norm_unitDir, mul_one]))
      have hsin_le_wR : |a * Real.sin φ| ≤ w / R := by
        have habs_a : |a| = 1 := by rcases sq_eq_one_iff.mp ha with rfl | rfl <;> simp
        have hsin2 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
          conv_lhs => rw [show φ = 2 * (φ / 2) by ring, Real.sin_two_mul]
        rw [abs_mul, habs_a, one_mul, hsin2,
          abs_of_nonneg (mul_nonneg (by positivity) hcos_half_pos.le)]
        have hle1 := mul_le_mul_of_nonneg_left (Real.cos_le_one (φ / 2))
          (by positivity : 0 ≤ 2 * Real.sin (φ / 2))
        linarith [show w / R = 2 * Real.sin (φ / 2) by dsimp only [w]; field_simp [hR.ne']]
      have hterm1 : (1 - Real.cos φ) * ⟪F, u⟫_ℝ ≤ w * Real.sin (φ / 2) := by
        rw [h1_cos]
        have hle := mul_le_mul_of_nonneg_left hFu (by positivity : 0 ≤ 2 * Real.sin (φ / 2) ^ 2)
        linarith [show 2 * Real.sin (φ / 2) ^ 2 * R = w * Real.sin (φ / 2) by dsimp only [w]; ring]
      have hterm2 : a * Real.sin φ * ⟪perpVec F, u⟫_ℝ ≤ w * r_bar := calc
        a * Real.sin φ * ⟪perpVec F, u⟫_ℝ ≤ |a * Real.sin φ| * |⟪perpVec F, u⟫_ℝ| := by
          rw [← abs_mul]; exact le_abs_self _
        _ ≤ (w / R) * ‖pE0‖ := mul_le_mul hsin_le_wR (abs_inner_perpVec_exitPoint_le R ψE)
          (abs_nonneg _) (by positivity)
        _ = w * r_bar := by dsimp only [r_bar]; ring
      linarith
    have hquad_A : w ^ 2 - 2 * s * (w * (r_bar + Real.sin (φ / 2))) + s ^ 2 ≤ ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hinner_FP (by positivity : 0 ≤ 2 * s)
      linarith
    exact small_rho_chord_strict_algebra hR hρ.1 hρ_le_2R hγ_pos hγ_lt1
      (div_nonneg (norm_nonneg pE0) hR.le) hr_add_lt hs_nn hgt hq.2.1.2 hsin₀
      (hw_div_lt.trans_le (min_le_left _ _)) (hw_div_lt.trans_le (min_le_right _ _)) hquad_A

/-! ### Section 5: Parametric Study — Initial Evader Location Sensitivity -/

private lemma exitDist_periodic_two_pi (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) :
    exitDist pE0 R (ψE + 2 * Real.pi) = exitDist pE0 R ψE := by
  rw [exitDist_def, exitDist_def, EuclideanGeometry.unitDir_add_two_pi]

private lemma exitPoint_periodic_two_pi (pE0 : EuclideanSpace ℝ (Fin 2)) (R ψE : ℝ) :
    exitPoint pE0 R (ψE + 2 * Real.pi) = exitPoint pE0 R ψE := by
  rw [exitPoint_def, exitPoint_def, exitDist_periodic_two_pi, EuclideanGeometry.unitDir_add_two_pi]

private lemma worstCaseRange_periodic_two_pi (pE0 : EuclideanSpace ℝ (Fin 2))
    (R ρ vP vE a ψE : ℝ) :
    worstCaseRange pE0 R ρ vP vE a (ψE + 2 * Real.pi) = worstCaseRange pE0 R ρ vP vE a ψE := by
  have hset : captureConfigSet pE0 R ρ vE a (ψE + 2 * Real.pi) =
      captureConfigSet pE0 R ρ vE a ψE := by
    ext ⟨t, φ⟩
    simp only [captureConfigSet_def, Set.mem_ofPred_eq, exitTime_def, exitDist_periodic_two_pi,
      exitPoint_periodic_two_pi, evaderPos_periodic_heading]
  rw [worstCaseRange_def, worstCaseRange_def, hset]

private lemma excRange_periodic_two_pi (pE0 : EuclideanSpace ℝ (Fin 2)) (R ρ vP vE ψE : ℝ) :
    excRange pE0 R ρ vP vE (ψE + 2 * Real.pi) = excRange pE0 R ρ vP vE ψE := by
  rw [excRange_def, excRange_def, exitDist_periodic_two_pi]

/-- **Uniform small-radius initial-location pure-EXC theorem**: whenever `0 < ρ`, `ρ < R`,
`0 < vP`, `vP < vE`, `a ^ 2 = 1`, and `ρ ^ 2 * (vE ^ 2 + vP ^ 2) < 4 * R ^ 2 * vP ^ 2`, there
exists `r₀ > 0` such that every initial evader position with `‖pE0‖ < r₀` and every heading `ψE`
realizes pure exit-point capture (`worstCaseRange pE0 R ρ vP vE a ψE = excRange pE0 R ρ vP vE ψE`).
-/
theorem exists_pos_radius_pure_exc_all_headings {R ρ vP vE a : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hvP0 : 0 < vP) (hvP : vP < vE) (ha : a ^ 2 = 1)
    (hcond : ρ ^ 2 * (vE ^ 2 + vP ^ 2) < 4 * R ^ 2 * vP ^ 2) :
    ∃ r₀ > 0, ∀ (pE0 : EuclideanSpace ℝ (Fin 2)) (ψE : ℝ),
      ‖pE0‖ < r₀ →
        worstCaseRange pE0 R ρ vP vE a ψE = excRange pE0 R ρ vP vE ψE := by
  have hvE : 0 < vE := hvP0.trans hvP
  have hR : 0 < R := hρ.trans hρR
  have h_init0 : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ + ρ < R := by simp [hρR]
  have hlocal : ∀ ψ₀ : ℝ,
      ∃ δ > 0, ∀ (pE0 : EuclideanSpace ℝ (Fin 2)) (ψE : ℝ),
        ‖pE0‖ < δ → ψE ∈ Metric.ball ψ₀ δ →
          worstCaseRange pE0 R ρ vP vE a ψE = excRange pE0 R ρ vP vE ψE := fun ψ₀ ↦ by
    have hrad0 : exitPoint 0 R ψ₀ = R • EuclideanGeometry.unitDir ψ₀ := by
      rw [exitPoint_def, zero_add, exitDist_def]; simp [Real.sqrt_sq hR.le]
    have hrate0 : excTerminalDistRate R ρ vP vE a 0 ψ₀ < 0 := by
      rw [← evaderAxisInit_zero, excTerminalDistRate_eq_radial hR (Or.inl rfl)]
      linarith [(radial_rate_sign_lt hρ hρR hvP0 hvE).1.mpr hcond]
    obtain ⟨δ, hδ_pos, hδ⟩ := eventually_worstCaseRange_eq_excRange_nhds h_init0 hρ hvP0.le hvP ha
      (worstCaseRange_eq_excRange_of_radial_exit h_init0 hρ hvP0 hvP ha hrad0 hcond.le).1 hrate0
    refine ⟨δ, hδ_pos, fun pE0 ψE hp hψ ↦ hδ pE0 ψE (by simpa using hp) ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hψ
  obtain ⟨δ, hδ_spec⟩ := Classical.axiomOfChoice hlocal
  obtain ⟨t_fin, _, hcover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).elim_nhds_subcover
    (fun ψ₀ : ℝ ↦ Metric.ball ψ₀ (δ ψ₀))
    (fun ψ₀ _ ↦ Metric.ball_mem_nhds ψ₀ (hδ_spec ψ₀).1)
  have ht_nonempty : t_fin.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hcover ⟨le_rfl, by positivity⟩) with ⟨ψ₀, hψ₀_t, _⟩
    exact ⟨ψ₀, hψ₀_t⟩
  let r₀ := t_fin.inf' ht_nonempty δ
  refine ⟨r₀, (Finset.lt_inf'_iff ht_nonempty).mpr fun ψ₀ _ ↦ (hδ_spec ψ₀).1, fun pE0 ψE hp ↦ ?_⟩
  have hperiod : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊ψE / (2 * Real.pi)⌋
  let ψ_red : ℝ := ψE - k * (2 * Real.pi)
  have hψ_red_mem : ψ_red ∈ Set.Icc 0 (2 * Real.pi) := by
    dsimp only [ψ_red, k]
    exact ⟨by linarith [(le_div_iff₀ hperiod).mp (Int.floor_le (ψE / (2 * Real.pi)))],
      by linarith [(div_lt_iff₀ hperiod).mp (Int.lt_floor_add_one (ψE / (2 * Real.pi)))]⟩
  have hper_eq : ∀ z : ℤ,
      worstCaseRange pE0 R ρ vP vE a (ψ_red + (z : ℝ) * (2 * Real.pi)) =
        worstCaseRange pE0 R ρ vP vE a ψ_red ∧
      excRange pE0 R ρ vP vE (ψ_red + (z : ℝ) * (2 * Real.pi)) =
        excRange pE0 R ρ vP vE ψ_red := by
    intro z
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [show ψ_red + ((n : ℝ) + 1) * (2 * Real.pi) =
          (ψ_red + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
        worstCaseRange_periodic_two_pi, excRange_periodic_two_pi]
      exact ih
    | pred n ih =>
      push_cast at ih ⊢
      have h1 := worstCaseRange_periodic_two_pi pE0 R ρ vP vE a
        (ψ_red + (-(n : ℝ) - 1) * (2 * Real.pi))
      have h2 := excRange_periodic_two_pi pE0 R ρ vP vE
        (ψ_red + (-(n : ℝ) - 1) * (2 * Real.pi))
      rw [show (ψ_red + (-(n : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
          ψ_red + -(n : ℝ) * (2 * Real.pi) by ring] at h1 h2
      exact ⟨h1.symm.trans ih.1, h2.symm.trans ih.2⟩
  rw [show ψE = ψ_red + (k : ℝ) * (2 * Real.pi) by dsimp only [ψ_red]; ring,
    (hper_eq k).1, (hper_eq k).2]
  rcases Set.mem_iUnion₂.mp (hcover hψ_red_mem) with ⟨ψ₀, hψ₀_t, hψ_in⟩
  exact (hδ_spec ψ₀).2 pE0 ψ_red (hp.trans_le (Finset.inf'_le δ hψ₀_t)) hψ_in

end Papers.arxiv_2310_01203
