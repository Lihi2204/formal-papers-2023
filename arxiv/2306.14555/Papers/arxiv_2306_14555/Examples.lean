module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application and analysis
   of MUSIC algorithm for anomaly detection in microwave imaging without a switching device",
   arXiv:2306.14555, https://arxiv.org/abs/2306.14555, DOI:
   https://doi.org/10.1016/j.ymssp.2025.113705. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14555.AntennaOptimization

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Card

/-!
# Synthetic and Experimental Setups, Jaccard Index, Multi-Anomaly Clusters, and Joint Non-Vacuity

Formalizes Sections 4–5 of `arXiv:2306.14555`:

1. **Physical background media, anomalies, and small-anomaly verification**: exact
parameterizations for the `1 GHz` synthetic matching-liquid background
   (`20 ε_0`, `0.2 S/m`), lossless counterpart (`σ_b = 0`), single anomaly `Σ` at `(0.01, 0.03)` of
   radius `0.01 m` (`55 ε_0`, `1.2 S/m`), `925 MHz` ETRI experimental water background (`78 ε_0`,
   `0.2 S/m`), and two-anomaly cluster `Σ_1, Σ_2`, including proofs of
   `IsPhysical`, `IsSmall`, contrast non-vanishing, disjointness, and Born-weight monotonicity.
2. **16-antenna circular array and synthetic sub-array setups**: the uniform `S = 16` ring
   `d_s = 0.09 (cos θ_s, sin θ_s)` (`θ_s = 3π/2 - 2(s - 1)π/16`), concrete subsets `B_1, B_2, B_5,
   B_★` and `A_1..A_7, A_★`, injectivity of `fullArrayPos16`, pairwise disjointness (`AreDisjoint`),
   equivalence of `A_★, B_★` with uniform `8`-gons, and `M = 1` transmitter-side
   noise-projector collapse.
3. **Joint intended-domain non-vacuity witness**: verifies that every hypothesis of the main Born
   SVD, MUSIC localization, `StructureImaging`, and global `8`-gon unique identification theorems is
   simultaneously satisfied on the Section 4 configuration
   `(syntheticLosslessBackground, syntheticAnomaly, syntheticOptimalArray)`.
4. **Jaccard similarity index and multi-anomaly Born matrices**: `jaccardIndex`, `jaccardPercent`,
   `thresholdLevelSet`, and `clusterBornScatteringMatrix` with rank bound `≤ L`.

## Main declarations

* `Papers.arxiv_2306_14555.syntheticBackground`,
  `Papers.arxiv_2306_14555.syntheticLosslessBackground`,
  `Papers.arxiv_2306_14555.syntheticAnomaly`,
  `Papers.arxiv_2306_14555.experimentalBackground`,
  `Papers.arxiv_2306_14555.ex4Anom2`,
  `Papers.arxiv_2306_14555.syntheticCluster`: concrete media and anomalies.
* `Papers.arxiv_2306_14555.fullArrayAngle16`, `Papers.arxiv_2306_14555.fullArrayPos16`,
  `Papers.arxiv_2306_14555.subBistaticArray`,
  `Papers.arxiv_2306_14555.syntheticOptimalArray`: `S = 16` circular ring and sub-array
  constructors.
* `Papers.arxiv_2306_14555.synthetic_main_hypotheses_joint_witness`: joint satisfiability
  witness on the intended microwave imaging domain.
* `Papers.arxiv_2306_14555.ex4_disjoint_regions`,
  `Papers.arxiv_2306_14555.ex4_norm_bornFactor_lt`,
  `Papers.arxiv_2306_14555.syntheticCluster_finrank_le`,
  `Papers.arxiv_2306_14555.syntheticCluster_disjoint`: properties of the two-anomaly synthetic
  cluster.
* `Papers.arxiv_2306_14555.ex6_arrays_areDisjoint`,
  `Papers.arxiv_2306_14555.noiseProjRight_eq_zero_of_one_tx`,
  `Papers.arxiv_2306_14555.ex6_one_tx_noiseProjRight_eq_zero`: `M = 1` right noise-projector
  collapse.
* `Papers.arxiv_2306_14555.jaccardIndex`, `Papers.arxiv_2306_14555.jaccardPercent`,
  `Papers.arxiv_2306_14555.thresholdLevelSet`,
  `Papers.arxiv_2306_14555.thresholdLevelSet_antitone`,
  `Papers.arxiv_2306_14555.clusterBornScatteringMatrix`.

## Source correspondence

* `MUSIC_Switching.tex`:
  synthetic setup (`lines 517–564`), Jaccard index (`lines 521–530`), Examples `\label{ex1}`–
  `\label{ex6}` (`lines 588–740`), and ETRI experimental setup (`lines 776–799`).

## Formalization Notes

* None. (Note that empirical CST STUDIO SUITE and ETRI hardware field measurements and plotted maps
  in Sections 4–5 are out of scope; this module formalizes the exact mathematical configurations,
  disjointness, contrast/Born monotonicity, Jaccard index properties, and structural guarantees.)
-/

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped InnerProductSpace Real RealInnerProductSpace

namespace Papers.arxiv_2306_14555

/-! ### Concrete synthetic and experimental media and anomalies (Sections 4–5) -/

/-- Synthetic operating frequency `f = 1 GHz`. -/
def syntheticFreq : ℝ := 1e9

/-- Synthetic region-of-interest radius `0.08 m`. -/
def syntheticRoiRadius : ℝ := 0.08

/-- Synthetic circular antenna array radius `R = 0.09 m`. -/
def syntheticArrayRadius : ℝ := 0.09

/-- Synthetic matching-liquid background `(ε_b, σ_b) = (20 ε_0, 0.2 S/m)` at `1 GHz`. -/
def syntheticBackground : BackgroundMedium where
  freq := syntheticFreq
  epsBg := 20 * vacuumPermittivity
  sigmaBg := 0.2
  muBg := vacuumPermeability

/-- Lossless counterpart of `syntheticBackground` (`σ_b = 0`). -/
def syntheticLosslessBackground : BackgroundMedium where
  freq := syntheticFreq
  epsBg := 20 * vacuumPermittivity
  sigmaBg := 0
  muBg := vacuumPermeability

/-- Synthetic single anomaly `Σ` with center `(0.01, 0.03)`, radius `0.01`, and
`(ε_★, σ_★) = (55 ε_0, 1.2 S/m)`. -/
def syntheticAnomaly : CircularAnomaly where
  center := WithLp.toLp 2 ![0.01, 0.03]
  radius := 0.01
  eps := 55 * vacuumPermittivity
  sigma := 1.2

/-- Second synthetic anomaly `Σ_2` with center `(-0.04, -0.02)`, radius `0.01`, and
`(ε_2, σ_2) = (45 ε_0, 1.0 S/m)`. -/
def ex4Anom2 : CircularAnomaly where
  center := WithLp.toLp 2 ![-0.04, -0.02]
  radius := 0.01
  eps := 45 * vacuumPermittivity
  sigma := 1.0

/-- Two-anomaly synthetic cluster `{Σ_1, Σ_2}` combining `syntheticAnomaly` and `ex4Anom2`. -/
def syntheticCluster : AnomalyCluster 2 where
  anomalies := ![syntheticAnomaly, ex4Anom2]

/-- ETRI experimental water background `(ε_b, σ_b) = (78 ε_0, 0.2 S/m)` at `f = 925 MHz`. -/
def experimentalBackground : BackgroundMedium where
  freq := 9.25e8
  epsBg := 78 * vacuumPermittivity
  sigmaBg := 0.2
  muBg := vacuumPermeability

/-- Physical validity of `syntheticBackground` (`f = 1 GHz`, `ε_b = 20 ε_0`, `σ_b = 0.2`). -/
theorem syntheticBackground_isPhysical : syntheticBackground.IsPhysical :=
  ⟨by change (0 : ℝ) < 1e9; norm_num, mul_pos (by norm_num) vacuumPermittivity_pos,
    by change (0 : ℝ) ≤ 0.2; norm_num, vacuumPermeability_pos⟩

/-- Physical validity of `syntheticLosslessBackground`. -/
theorem syntheticLosslessBackground_isPhysical : syntheticLosslessBackground.IsPhysical :=
  ⟨by change (0 : ℝ) < 1e9; norm_num, mul_pos (by norm_num) vacuumPermittivity_pos,
    le_rfl, vacuumPermeability_pos⟩

/-- Losslessness (`σ_b = 0`) of `syntheticLosslessBackground`. -/
theorem syntheticLosslessBackground_isLossless : syntheticLosslessBackground.IsLossless := rfl

/-- The synthetic background (`σ_b = 0.2 S/m`) is lossy (`¬ IsLossless`). -/
theorem syntheticBackground_not_isLossless : ¬ syntheticBackground.IsLossless := by
  rw [BackgroundMedium.isLossless_iff]
  change (0.2 : ℝ) ≠ 0; norm_num

/-- Physical validity of the ETRI water matching-liquid background (`f = 925 MHz`). -/
theorem experimentalBackground_isPhysical : experimentalBackground.IsPhysical :=
  ⟨by change (0 : ℝ) < 9.25e8; norm_num, mul_pos (by norm_num) vacuumPermittivity_pos,
    by change (0 : ℝ) ≤ 0.2; norm_num, vacuumPermeability_pos⟩

/-- The ETRI water background (`σ_b = 0.2 S/m`) is lossy (`¬ IsLossless`). -/
theorem experimentalBackground_not_isLossless : ¬ experimentalBackground.IsLossless := by
  rw [BackgroundMedium.isLossless_iff]
  change (0.2 : ℝ) ≠ 0; norm_num

/-- Physical validity of `syntheticAnomaly`. -/
theorem syntheticAnomaly_isPhysical : syntheticAnomaly.IsPhysical :=
  ⟨by change (0 : ℝ) < 0.01; norm_num, mul_pos (by norm_num) vacuumPermittivity_pos,
    by change (0 : ℝ) ≤ 1.2; norm_num⟩

/-- Physical validity of `ex4Anom2`. -/
theorem ex4Anom2_isPhysical : ex4Anom2.IsPhysical :=
  ⟨by change (0 : ℝ) < 0.01; norm_num, mul_pos (by norm_num) vacuumPermittivity_pos,
    by change (0 : ℝ) ≤ 1.0; norm_num⟩

/-- Center of `syntheticAnomaly` lies inside the synthetic ROI disk of radius `0.08 m`. -/
theorem syntheticAnomaly_mem_roi :
    syntheticAnomaly.center ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) syntheticRoiRadius := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [syntheticAnomaly, syntheticRoiRadius, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hlt : (0.01 : ℝ) ^ 2 + (0.03 : ℝ) ^ 2 ≤ (0.08 : ℝ) ^ 2 := by norm_num
  simpa using Real.sqrt_le_iff.mpr ⟨by norm_num, hlt⟩

/-- Center of `ex4Anom2` lies inside the synthetic ROI disk of radius `0.08 m`. -/
theorem ex4Anom2_mem_roi :
    ex4Anom2.center ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) syntheticRoiRadius := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [ex4Anom2, syntheticRoiRadius, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hlt : (-0.04 : ℝ) ^ 2 + (-0.02 : ℝ) ^ 2 ≤ (0.08 : ℝ) ^ 2 := by norm_num
  simpa using Real.sqrt_le_iff.mpr ⟨by norm_num, hlt⟩

private lemma synthetic_small_lhs_lt (epsVal : ℝ) (heps : epsVal ≤ 55) :
    4 * (0.01 : ℝ) * (Real.sqrt ((epsVal * vacuumPermittivity) / (20 * vacuumPermittivity)) - 1) <
      0.04 := by
  have heps0 : 0 < vacuumPermittivity := vacuumPermittivity_pos
  have hratio : (epsVal * vacuumPermittivity) / (20 * vacuumPermittivity) ≤ 55 / 20 := by
    rw [mul_div_mul_right _ _ heps0.ne']
    linarith
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt : Real.sqrt ((epsVal * vacuumPermittivity) / (20 * vacuumPermittivity)) < 2 := by
    calc Real.sqrt ((epsVal * vacuumPermittivity) / (20 * vacuumPermittivity))
        ≤ Real.sqrt (55 / 20) := Real.sqrt_le_sqrt hratio
      _ < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := h4
  nlinarith

/-- `syntheticAnomaly` satisfies the small-anomaly wavelength bound against
`syntheticLosslessBackground`. -/
theorem syntheticAnomaly_isSmall_lossless :
    syntheticAnomaly.IsSmall syntheticLosslessBackground := by
  rw [CircularAnomaly.isSmall_iff]
  have hbg := syntheticLosslessBackground_isPhysical
  have hloss := syntheticLosslessBackground_isLossless
  have hk_eq : syntheticLosslessBackground.wavenumber =
      (syntheticLosslessBackground.realWavenumber : ℂ) :=
    syntheticLosslessBackground.wavenumber_eq_realWavenumber hbg hloss
  have hre_k : syntheticLosslessBackground.wavenumber.re =
      syntheticLosslessBackground.realWavenumber := by
    rw [hk_eq, Complex.ofReal_re]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hmu_eps : syntheticLosslessBackground.muBg * syntheticLosslessBackground.epsBg <
      (1.5e-8 : ℝ) ^ 2 := by
    dsimp only [syntheticLosslessBackground]
    rw [vacuumPermeability_def, vacuumPermittivity_def]
    nlinarith [Real.pi_pos]
  have hsqrt_lt :
      Real.sqrt (syntheticLosslessBackground.muBg * syntheticLosslessBackground.epsBg) <
        1.5e-8 := by
    calc Real.sqrt (syntheticLosslessBackground.muBg * syntheticLosslessBackground.epsBg)
        < Real.sqrt ((1.5e-8 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (mul_nonneg hbg.2.2.2.le hbg.2.1.le) hmu_eps
      _ = 1.5e-8 := Real.sqrt_sq (by norm_num)
  have hlam : (0.04 : ℝ) < syntheticLosslessBackground.wavelength := by
    rw [BackgroundMedium.wavelength_def, hre_k, BackgroundMedium.realWavenumber_def,
      BackgroundMedium.angularFreq_def]
    have hfreq : syntheticLosslessBackground.freq = 1e9 := rfl
    have hpos_r : 0 < 2 * Real.pi * 1e9 *
        Real.sqrt (syntheticLosslessBackground.muBg * syntheticLosslessBackground.epsBg) :=
      mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (by norm_num))
        (Real.sqrt_pos.mpr (mul_pos hbg.2.2.2 hbg.2.1))
    rw [hfreq, lt_div_iff₀ hpos_r]
    calc 0.04 * (2 * Real.pi * 1e9 *
          Real.sqrt (syntheticLosslessBackground.muBg * syntheticLosslessBackground.epsBg))
        < 0.04 * (2 * Real.pi * 1e9 * 1.5e-8) := by
          gcongr
      _ = 1.2 * Real.pi := by ring
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  exact (synthetic_small_lhs_lt 55 le_rfl).trans hlam

/-- `syntheticAnomaly` satisfies the small-anomaly wavelength bound against the lossy
`syntheticBackground`. -/
theorem syntheticAnomaly_isSmall_synthetic :
    syntheticAnomaly.IsSmall syntheticBackground := by
  rw [CircularAnomaly.isSmall_iff]
  have hbg := syntheticBackground_isPhysical
  let z : ℂ := (syntheticBackground.muBg : ℂ) * syntheticBackground.complexPermittivity
  have hre_k_pos : 0 < syntheticBackground.wavenumber.re :=
    syntheticBackground.wavenumber_re_pos hbg
  have hnorm_k_sq : ‖syntheticBackground.wavenumber‖ ^ 2 =
      syntheticBackground.angularFreq ^ 2 * ‖z‖ := by
    have hsq := syntheticBackground.wavenumber_sq
    have hn := congrArg norm hsq
    rw [norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (syntheticBackground.angularFreq_pos hbg)] at hn
    exact hn
  have hnorm_z_le : ‖z‖ ≤ syntheticBackground.muBg *
      (syntheticBackground.epsBg +
        syntheticBackground.sigmaBg / syntheticBackground.angularFreq) := by
    have htri : ‖syntheticBackground.complexPermittivity‖ ≤
        syntheticBackground.epsBg +
          syntheticBackground.sigmaBg / syntheticBackground.angularFreq := by
      rw [BackgroundMedium.complexPermittivity_def]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hbg.2.1.le,
        Real.norm_of_nonneg (div_nonneg hbg.2.2.1 (syntheticBackground.angularFreq_pos hbg).le)]
    calc ‖z‖ = ‖(syntheticBackground.muBg : ℂ)‖ * ‖syntheticBackground.complexPermittivity‖ :=
          norm_mul _ _
      _ = syntheticBackground.muBg * ‖syntheticBackground.complexPermittivity‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hbg.2.2.2.le]
      _ ≤ syntheticBackground.muBg *
            (syntheticBackground.epsBg +
              syntheticBackground.sigmaBg / syntheticBackground.angularFreq) :=
          mul_le_mul_of_nonneg_left htri hbg.2.2.2.le
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hbd_perm : syntheticBackground.muBg *
      (syntheticBackground.epsBg + syntheticBackground.sigmaBg / syntheticBackground.angularFreq) <
      (1.65e-8 : ℝ) ^ 2 := by
    have hom_lo : 6.28e9 < syntheticBackground.angularFreq := by
      rw [BackgroundMedium.angularFreq_def]
      change 6.28e9 < 2 * Real.pi * 1e9
      linarith
    have hsig_div : syntheticBackground.sigmaBg / syntheticBackground.angularFreq < 3.2e-11 := by
      have h02 : syntheticBackground.sigmaBg = 0.2 := rfl
      rw [h02, div_lt_iff₀ (syntheticBackground.angularFreq_pos hbg)]
      linarith
    have heps : syntheticBackground.epsBg = 20 * 8.854e-12 := by
      dsimp only [syntheticBackground]
      rw [vacuumPermittivity_def]
    have hmu : syntheticBackground.muBg < 4 * 3.15 * 1e-7 := by
      dsimp only [syntheticBackground]
      rw [vacuumPermeability_def]
      linarith
    have heps_pos : 0 < syntheticBackground.epsBg +
        syntheticBackground.sigmaBg / syntheticBackground.angularFreq :=
      add_pos_of_pos_of_nonneg hbg.2.1
        (div_nonneg hbg.2.2.1 (syntheticBackground.angularFreq_pos hbg).le)
    calc syntheticBackground.muBg *
          (syntheticBackground.epsBg +
            syntheticBackground.sigmaBg / syntheticBackground.angularFreq)
        < (4 * 3.15 * 1e-7) * (20 * 8.854e-12 + 3.2e-11) :=
          mul_lt_mul hmu (by linarith [heps]) heps_pos (by norm_num)
      _ < (1.65e-8 : ℝ) ^ 2 := by norm_num
  have hnorm_k_lt : ‖syntheticBackground.wavenumber‖ <
      syntheticBackground.angularFreq * 1.65e-8 := by
    have hsq_lt : ‖syntheticBackground.wavenumber‖ ^ 2 <
        (syntheticBackground.angularFreq * 1.65e-8) ^ 2 := by
      rw [hnorm_k_sq, mul_pow]
      exact mul_lt_mul_of_pos_left (hnorm_z_le.trans_lt hbd_perm)
        (pow_pos (syntheticBackground.angularFreq_pos hbg) 2)
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rw [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (syntheticBackground.angularFreq_pos hbg).le (by norm_num))] at h1
    exact h1
  have hlam : (0.04 : ℝ) < syntheticBackground.wavelength := by
    rw [BackgroundMedium.wavelength_def, lt_div_iff₀ hre_k_pos]
    calc 0.04 * syntheticBackground.wavenumber.re
        ≤ 0.04 * ‖syntheticBackground.wavenumber‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)
      _ < 0.04 * (syntheticBackground.angularFreq * 1.65e-8) :=
          mul_lt_mul_of_pos_left hnorm_k_lt (by norm_num)
      _ = 0.04 * ((2 * Real.pi * 1e9) * 1.65e-8) := by
          rw [BackgroundMedium.angularFreq_def]; rfl
      _ = 1.32 * Real.pi := by ring
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  exact (synthetic_small_lhs_lt 55 le_rfl).trans hlam

/-- Non-vanishing of `syntheticAnomaly.contrastConst bg` whenever `bg.epsBg = 20 ε₀`. -/
theorem syntheticAnomaly_contrastConst_ne_zero (bg : BackgroundMedium)
    (hbg : bg.IsPhysical) (heps : bg.epsBg = 20 * vacuumPermittivity) :
    syntheticAnomaly.contrastConst bg ≠ 0 := by
  rw [CircularAnomaly.contrastConst_ne_zero_iff hbg]
  left
  rw [heps]
  change 55 * vacuumPermittivity ≠ 20 * vacuumPermittivity
  have h0 : vacuumPermittivity ≠ 0 := vacuumPermittivity_pos.ne'
  intro h
  have h55 : (55 : ℝ) = 20 := mul_right_cancel₀ h0 h
  norm_num at h55

/-! ### `S = 16` antenna ring and concrete synthetic sub-array arrangements -/

/-- Angles `θ_s = 3π/2 - 2(s - 1)π/16` (`s : Fin 16`, 0-indexed) on the uniform `16`-antenna
circular ring. -/
def fullArrayAngle16 (s : Fin 16) : ℝ :=
  uniformCircleAngles 16 (3 * Real.pi / 2) (-1) s

/-- Spatial antenna locations `d_s = R (cos θ_s, sin θ_s)` on the uniform `16`-antenna circular
ring. -/
def fullArrayPos16 (R : ℝ) (s : Fin 16) : EuclideanSpace ℝ (Fin 2) :=
  R • unitCircleVec (fullArrayAngle16 s)

/-- Build a `BistaticArray N M` of radius `R` from `Fin 16` receiver and transmitter index maps.
-/
def subBistaticArray {N M : ℕ} (R : ℝ) (rxIdx : Fin N → Fin 16)
    (txIdx : Fin M → Fin 16) : BistaticArray N M :=
  circularArray R (fullArrayAngle16 ∘ rxIdx) (fullArrayAngle16 ∘ txIdx)

theorem fullArrayAngle16_def (s : Fin 16) :
    fullArrayAngle16 s = uniformCircleAngles 16 (3 * Real.pi / 2) (-1) s := rfl

theorem fullArrayPos16_def (R : ℝ) (s : Fin 16) :
    fullArrayPos16 R s = R • unitCircleVec (fullArrayAngle16 s) := rfl

theorem subBistaticArray_def {N M : ℕ} (R : ℝ) (rxIdx : Fin N → Fin 16)
    (txIdx : Fin M → Fin 16) :
    subBistaticArray R rxIdx txIdx =
      circularArray R (fullArrayAngle16 ∘ rxIdx) (fullArrayAngle16 ∘ txIdx) := rfl

@[simp, grind =]
theorem subBistaticArray_rxPos {N M : ℕ} (R : ℝ) (rxIdx : Fin N → Fin 16)
    (txIdx : Fin M → Fin 16) (n : Fin N) :
    (subBistaticArray R rxIdx txIdx).rxPos n = R • unitCircleVec (fullArrayAngle16 (rxIdx n)) := rfl

@[simp, grind =]
theorem subBistaticArray_txPos {N M : ℕ} (R : ℝ) (rxIdx : Fin N → Fin 16)
    (txIdx : Fin M → Fin 16) (m : Fin M) :
    (subBistaticArray R rxIdx txIdx).txPos m = R • unitCircleVec (fullArrayAngle16 (txIdx m)) := rfl

/-- Distinct indices on the `16`-antenna circular ring map to distinct positions whenever `0 < R`.
-/
theorem fullArrayPos16_inj {R : ℝ} (hR : 0 < R) : Function.Injective (fullArrayPos16 R) := by
  intro s₁ s₂ hs
  rw [fullArrayPos16_def, fullArrayPos16_def] at hs
  have hu : unitCircleVec (fullArrayAngle16 s₁) = unitCircleVec (fullArrayAngle16 s₂) :=
    smul_right_injective (EuclideanSpace ℝ (Fin 2)) hR.ne' hs
  have hcos : Real.cos (fullArrayAngle16 s₁ - fullArrayAngle16 s₂) = 1 := by
    have hin :
        ⟪unitCircleVec (fullArrayAngle16 s₁), unitCircleVec (fullArrayAngle16 s₂)⟫_ℝ = 1 := by
      rw [hu, real_inner_self_eq_norm_sq, norm_unitCircleVec, one_pow]
    simpa [inner_unitCircleVec] using hin
  rw [Real.cos_eq_one_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hdiff :
      fullArrayAngle16 s₁ - fullArrayAngle16 s₂ =
        (((s₂ : ℤ) - (s₁ : ℤ) : ℤ) : ℝ) * (2 * Real.pi / 16) := by
    rw [fullArrayAngle16_def, fullArrayAngle16_def, uniformCircleAngles_def,
      uniformCircleAngles_def]
    push_cast; ring
  have hmul : (((s₂ : ℤ) - (s₁ : ℤ) : ℤ) : ℝ) = ((16 * k : ℤ) : ℝ) := by
    have h1 : (((s₂ : ℤ) - (s₁ : ℤ) : ℤ) : ℝ) * (2 * Real.pi / 16) =
        (k : ℝ) * (2 * Real.pi) := hdiff.symm.trans hk.symm
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast at h1 ⊢
    field_simp [hpi] at h1
    linarith
  have hz : (s₂ : ℤ) - (s₁ : ℤ) = 16 * k := by exact_mod_cast hmul
  ext
  omega

/-- Disjoint `Fin 16` receiver/transmitter index sets produce disjoint spatial arrays for `0 < R`.
-/
theorem subBistaticArray_areDisjoint {N M : ℕ} {R : ℝ} (hR : 0 < R)
    {rxIdx : Fin N → Fin 16} {txIdx : Fin M → Fin 16}
    (hdisj : Disjoint (Finset.image rxIdx Finset.univ) (Finset.image txIdx Finset.univ)) :
    (subBistaticArray R rxIdx txIdx).AreDisjoint := by
  rw [BistaticArray.areDisjoint_iff, Set.disjoint_left]
  rintro x ⟨n, rfl⟩ ⟨m, hm⟩
  rw [subBistaticArray_rxPos, subBistaticArray_txPos] at hm
  have hinj := fullArrayPos16_inj hR (by simpa only [fullArrayPos16_def] using hm.symm)
  have hmem1 : rxIdx n ∈ Finset.image rxIdx Finset.univ :=
    Finset.mem_image_of_mem _ (Finset.mem_univ n)
  have hmem2 : rxIdx n ∈ Finset.image txIdx Finset.univ := by
    rw [hinj]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
  exact Finset.disjoint_left.mp hdisj hmem1 hmem2

/-- Transmitter arrangement `B_1 = {D_12, D_13, D_14}`. -/
def txIdxB1 : Fin 3 → Fin 16 := ![11, 12, 13]

/-- Transmitter arrangement `B_2 = {D_10, ..., D_16}`. -/
def txIdxB2 : Fin 7 → Fin 16 := ![9, 10, 11, 12, 13, 14, 15]

/-- Transmitter arrangement `B_5 = {D_1, D_5, D_9, D_13}`. -/
def txIdxB5 : Fin 4 → Fin 16 := ![0, 4, 8, 12]

/-- Optimal transmitter arrangement `B_★ = {D_1, D_3, ..., D_15}`. -/
def txIdxBStar : Fin 8 → Fin 16 := ![0, 2, 4, 6, 8, 10, 12, 14]

/-- Receiver arrangement `A_1 = {D_4, D_5, D_6}`. -/
def rxIdxA1 : Fin 3 → Fin 16 := ![3, 4, 5]

/-- Receiver arrangement `A_2 = {D_3, ..., D_7}`. -/
def rxIdxA2 : Fin 5 → Fin 16 := ![2, 3, 4, 5, 6]

/-- Receiver arrangement `A_3 = {D_2, ..., D_8}`. -/
def rxIdxA3 : Fin 7 → Fin 16 := ![1, 2, 3, 4, 5, 6, 7]

/-- Receiver arrangement `A_4 = {D_1, ..., D_9}`. -/
def rxIdxA4 : Fin 9 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- Receiver arrangement `A_5 = {D_2, D_7, D_11, D_15}`. -/
def rxIdxA5 : Fin 4 → Fin 16 := ![1, 6, 10, 14]

/-- Receiver arrangement `A_6 = {D_2, D_4, ..., D_14}`. -/
def rxIdxA6 : Fin 7 → Fin 16 := ![1, 3, 5, 7, 9, 11, 13]

/-- Receiver arrangement `A_7 = {D_2, D_3, D_4, D_6, D_7, D_8, D_10, D_11, D_12, D_14, D_15, D_16}`.
-/
def rxIdxA7 : Fin 12 → Fin 16 := ![1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15]

/-- Optimal receiver arrangement `A_★ = {D_2, D_4, ..., D_16}`. -/
def rxIdxAStar : Fin 8 → Fin 16 := ![1, 3, 5, 7, 9, 11, 13, 15]

/-- Single transmitter subset `{D_1}`. -/
def txIdxOne : Fin 1 → Fin 16 := ![0]

/-- Two-transmitter subset `{D_1, D_9}`. -/
def txIdxTwo : Fin 2 → Fin 16 := ![0, 8]

/-- Three-transmitter subset `{D_1, D_5, D_9}`. -/
def txIdxThree : Fin 3 → Fin 16 := ![0, 4, 8]

/-- Optimal non-switching `8 × 8` circular array `A_★ ∪ B_★` at `R = 0.09 m`. -/
def syntheticOptimalArray : BistaticArray 8 8 :=
  subBistaticArray syntheticArrayRadius rxIdxAStar txIdxBStar

/-- Angles of `A_★` match the uniform `8`-gon `uniformCircleAngles 8 (3π/2 - π/8) (-1)`. -/
theorem rxAnglesAStar_eq :
    fullArrayAngle16 ∘ rxIdxAStar = uniformCircleAngles 8 (3 * Real.pi / 2 - Real.pi / 8) (-1) := by
  ext n
  have hval : ((rxIdxAStar n : Fin 16) : ℝ) = 2 * (n : ℝ) + 1 := by
    fin_cases n <;> norm_num [rxIdxAStar]
  dsimp only [Function.comp_apply]
  rw [fullArrayAngle16_def, uniformCircleAngles_def, uniformCircleAngles_def, hval]
  ring

/-- Angles of `B_★` match the uniform `8`-gon `uniformCircleAngles 8 (3π/2) (-1)`. -/
theorem txAnglesBStar_eq :
    fullArrayAngle16 ∘ txIdxBStar = uniformCircleAngles 8 (3 * Real.pi / 2) (-1) := by
  ext n
  have hval : ((txIdxBStar n : Fin 16) : ℝ) = 2 * (n : ℝ) := by
    fin_cases n <;> norm_num [txIdxBStar]
  dsimp only [Function.comp_apply]
  rw [fullArrayAngle16_def, uniformCircleAngles_def, uniformCircleAngles_def, hval]
  ring

/-- Angles of `B_5` match the uniform `4`-gon `uniformCircleAngles 4 (3π/2) (-1)`. -/
theorem txAnglesB5_eq :
    fullArrayAngle16 ∘ txIdxB5 = uniformCircleAngles 4 (3 * Real.pi / 2) (-1) := by
  ext n
  have hval : ((txIdxB5 n : Fin 16) : ℝ) = 4 * (n : ℝ) := by
    fin_cases n <;> norm_num [txIdxB5]
  dsimp only [Function.comp_apply]
  rw [fullArrayAngle16_def, uniformCircleAngles_def, uniformCircleAngles_def, hval]
  ring

/-- Pairwise disjointness (`AreDisjoint`) across all receiver/transmitter combinations `A₁..A_★`
and `B₁, B₂, B₅, B_★` for every positive radius `R > 0`. -/
theorem examples_arrays_areDisjoint {R : ℝ} (hR : 0 < R) :
    (subBistaticArray R rxIdxA1 txIdxB1).AreDisjoint ∧
      (subBistaticArray R rxIdxA2 txIdxB1).AreDisjoint ∧
      (subBistaticArray R rxIdxA3 txIdxB1).AreDisjoint ∧
      (subBistaticArray R rxIdxA4 txIdxB1).AreDisjoint ∧
      (subBistaticArray R rxIdxA1 txIdxB2).AreDisjoint ∧
      (subBistaticArray R rxIdxA2 txIdxB2).AreDisjoint ∧
      (subBistaticArray R rxIdxA3 txIdxB2).AreDisjoint ∧
      (subBistaticArray R rxIdxA4 txIdxB2).AreDisjoint ∧
      (subBistaticArray R rxIdxA5 txIdxB5).AreDisjoint ∧
      (subBistaticArray R rxIdxA6 txIdxB5).AreDisjoint ∧
      (subBistaticArray R rxIdxA7 txIdxB5).AreDisjoint ∧
      (subBistaticArray R rxIdxAStar txIdxBStar).AreDisjoint := by
  refine ⟨subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide)⟩

/-! ### Joint intended-domain non-vacuity check on `syntheticLosslessBackground` & `A_★ ∪ B_★` -/

/-- **Joint intended-domain non-vacuity check**: verifies simultaneously that all physical,
smallness, contrast, Born rank-one, disjoint circular `8`-gon, MUSIC zero-at-center,
far-field Bessel asymptotic, and global `ℝ²` unique-identification hypotheses are satisfied on the
concrete synthetic configuration
`(syntheticLosslessBackground, syntheticAnomaly, syntheticOptimalArray)`. -/
theorem synthetic_main_hypotheses_joint_witness :
    let bg := syntheticLosslessBackground
    let anom := syntheticAnomaly
    let arr := syntheticOptimalArray
    bg.IsPhysical ∧ bg.IsLossless ∧ anom.IsPhysical ∧ anom.IsSmall bg ∧
      anom.contrastConst bg ≠ 0 ∧ bornFactor bg anom ≠ 0 ∧ arr.AreDisjoint ∧
      arr.OnCircle syntheticArrayRadius
        (uniformCircleAngles 8 (3 * Real.pi / 2 - Real.pi / 8) (-1))
        (uniformCircleAngles 8 (3 * Real.pi / 2) (-1)) ∧
      anom.center ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) syntheticRoiRadius ∧
      rxFieldVec bg.wavenumber arr anom.center ≠ 0 ∧
      txFieldConjVec bg.wavenumber arr anom.center ≠ 0 ∧
      Module.finrank ℂ (LinearMap.range (bornScatteringMatrix bg anom arr).toEuclideanLin) = 1 ∧
      noiseProjLeft (bornScatteringMatrix bg anom arr)
        (rxTestVec bg.wavenumber arr anom.center) = 0 ∧
      noiseProjRight (bornScatteringMatrix bg anom arr)
        (txTestVec bg.wavenumber arr anom.center) = 0 ∧
      (∀ r : EuclideanSpace ℝ (Fin 2),
        (noiseProjLeft (farFieldMatrix (1 : ℂ) (bg.realWavenumber : ℂ)
            (uniformCircleAngles 8 (3 * Real.pi / 2 - Real.pi / 8) (-1))
            (uniformCircleAngles 8 (3 * Real.pi / 2) (-1)) anom.center)
          (farFieldRxTestVec (bg.realWavenumber : ℂ)
            (uniformCircleAngles 8 (3 * Real.pi / 2 - Real.pi / 8) (-1)) r) = 0 ↔
          r = anom.center) ∧
        (noiseProjRight (farFieldMatrix (1 : ℂ) (bg.realWavenumber : ℂ)
            (uniformCircleAngles 8 (3 * Real.pi / 2 - Real.pi / 8) (-1))
            (uniformCircleAngles 8 (3 * Real.pi / 2) (-1)) anom.center)
          (farFieldTxTestVec (bg.realWavenumber : ℂ)
            (uniformCircleAngles 8 (3 * Real.pi / 2) (-1)) r) = 0 ↔
          r = anom.center)) := by
  intro bg anom arr
  have hbg := syntheticLosslessBackground_isPhysical
  have hloss := syntheticLosslessBackground_isLossless
  have hanom := syntheticAnomaly_isPhysical
  have hsmall := syntheticAnomaly_isSmall_lossless
  have hcon : anom.contrastConst bg ≠ 0 :=
    syntheticAnomaly_contrastConst_ne_zero bg hbg rfl
  have hbf : bornFactor bg anom ≠ 0 := bornFactor_ne_zero hbg hanom hcon
  have hR : 0 < syntheticArrayRadius := by simp only [syntheticArrayRadius]; norm_num
  have hdisj : arr.AreDisjoint := subBistaticArray_areDisjoint hR (by decide)
  have hon : arr.OnCircle syntheticArrayRadius
      (uniformCircleAngles 8 (3 * Real.pi / 2 - Real.pi / 8) (-1))
      (uniformCircleAngles 8 (3 * Real.pi / 2) (-1)) := by
    rw [BistaticArray.onCircle_iff]
    refine ⟨hR, fun n ↦ ?_, fun m ↦ ?_⟩
    · simp only [arr, syntheticOptimalArray, subBistaticArray_rxPos]
      rw [← Function.comp_apply (f := fullArrayAngle16) (g := rxIdxAStar), rxAnglesAStar_eq]
    · simp only [arr, syntheticOptimalArray, subBistaticArray_txPos]
      rw [← Function.comp_apply (f := fullArrayAngle16) (g := txIdxBStar), txAnglesBStar_eq]
  have hmem := syntheticAnomaly_mem_roi
  have hdist_ne : ∀ (θ : ℝ), syntheticArrayRadius • unitCircleVec θ ≠ anom.center := by
    intro θ heq
    have hnorm := congrArg norm heq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_unitCircleVec, mul_one] at hnorm
    have hsq : ‖anom.center‖ ^ 2 = (0.01 : ℝ) ^ 2 + (0.03 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [anom, syntheticAnomaly, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [← hnorm, show syntheticArrayRadius = 0.09 by rfl] at hsq
    norm_num at hsq
  have hk_eq : bg.wavenumber = (bg.realWavenumber : ℂ) :=
    bg.wavenumber_eq_realWavenumber hbg hloss
  have hrx_ne : rxFieldVec bg.wavenumber arr anom.center ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℂ (Fin 8) ↦ v 0) h0
    simp only [rxFieldVec_apply, PiLp.zero_apply, hk_eq] at h0'
    have hpos_ne : arr.rxPos 0 ≠ anom.center := by
      rw [((BistaticArray.onCircle_iff _ _ _ _).mp hon).2.1 0]
      exact hdist_ne _
    exact incidentField_ne_zero (bg.realWavenumber_pos hbg) hpos_ne h0'
  have htx_ne : txFieldConjVec bg.wavenumber arr anom.center ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℂ (Fin 8) ↦ v 0) h0
    simp only [txFieldConjVec_apply, PiLp.zero_apply, star_eq_zero, hk_eq] at h0'
    have hpos_ne : arr.txPos 0 ≠ anom.center := by
      rw [((BistaticArray.onCircle_iff _ _ _ _).mp hon).2.2 0]
      exact hdist_ne _
    exact incidentField_ne_zero (bg.realWavenumber_pos hbg) hpos_ne h0'
  refine ⟨hbg, hloss, hanom, hsmall, hcon, hbf, hdisj, hon, hmem, hrx_ne, htx_ne,
    finrank_range_bornScatteringMatrix_eq_one bg anom arr hbf hrx_ne htx_ne,
    noiseProjLeft_born_center_eq_zero hbf hrx_ne htx_ne,
    noiseProjRight_born_center_eq_zero hbf hrx_ne htx_ne, fun r ↦ ?_⟩
  exact farField_unique_peak_of_eight_gon one_ne_zero (bg.realWavenumber_pos hbg).ne'
    (3 * Real.pi / 2 - Real.pi / 8) (3 * Real.pi / 2) (Or.inr rfl) (Or.inr rfl) anom.center r

/-! ### Jaccard index (`lines 521–530`), multi-anomaly clusters (`ex4`), and `M = 1` (`ex6`) -/

/-- Jaccard similarity index `|A ∩ B| / |A ∪ B| ∈ [0, 1]` between finite sets (totalized to `0` on
empty union). -/
def jaccardIndex {α : Type*} [DecidableEq α] (A B : Finset α) : ℝ :=
  if (A ∪ B).card = 0 then 0 else ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ)

/-- Percentage Jaccard index `100 * jaccardIndex A B`. -/
def jaccardPercent {α : Type*} [DecidableEq α] (A B : Finset α) : ℝ :=
  100 * jaccardIndex A B

/-- Thresholded level set `{r ∈ grid : ζ ≤ normalizedMap r}` used for binary Jaccard comparison.
-/
def thresholdLevelSet {α : Type*} (grid : Finset α) (normalizedMap : α → ℝ) (ζ : ℝ) : Finset α :=
  grid.filter fun r ↦ ζ ≤ normalizedMap r

theorem jaccardIndex_def {α : Type*} [DecidableEq α] (A B : Finset α) :
    jaccardIndex A B =
      if (A ∪ B).card = 0 then 0 else ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) := rfl

theorem jaccardPercent_def {α : Type*} [DecidableEq α] (A B : Finset α) :
    jaccardPercent A B = 100 * jaccardIndex A B := rfl

theorem thresholdLevelSet_def {α : Type*} (grid : Finset α) (normalizedMap : α → ℝ) (ζ : ℝ) :
    thresholdLevelSet grid normalizedMap ζ = grid.filter fun r ↦ ζ ≤ normalizedMap r := rfl

@[simp, grind =]
theorem mem_thresholdLevelSet_iff {α : Type*} (grid : Finset α) (normalizedMap : α → ℝ)
    (ζ : ℝ) (r : α) :
    r ∈ thresholdLevelSet grid normalizedMap ζ ↔ r ∈ grid ∧ ζ ≤ normalizedMap r := by
  rw [thresholdLevelSet_def, Finset.mem_filter]

/-- Nonnegativity `0 ≤ jaccardIndex A B`. -/
theorem jaccardIndex_nonneg {α : Type*} [DecidableEq α] (A B : Finset α) :
    0 ≤ jaccardIndex A B := by
  rw [jaccardIndex_def]
  split_ifs <;> positivity

/-- Upper bound `jaccardIndex A B ≤ 1`. -/
theorem jaccardIndex_le_one {α : Type*} [DecidableEq α] (A B : Finset α) :
    jaccardIndex A B ≤ 1 := by
  rw [jaccardIndex_def]
  split_ifs with h0
  · exact zero_le_one
  · have hpos : (0 : ℝ) < (A ∪ B).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_union)

/-- Symmetry `jaccardIndex A B = jaccardIndex B A`. -/
theorem jaccardIndex_comm {α : Type*} [DecidableEq α] (A B : Finset α) :
    jaccardIndex A B = jaccardIndex B A := by
  simp only [jaccardIndex_def, Finset.inter_comm, Finset.union_comm]

/-- Self-similarity `jaccardIndex A A = 1` for every nonempty finite set `A`. -/
theorem jaccardIndex_self {α : Type*} [DecidableEq α] {A : Finset α} (hA : A.Nonempty) :
    jaccardIndex A A = 1 := by
  rw [jaccardIndex_def, Finset.inter_self, Finset.union_self]
  have hne : A.card ≠ 0 := hA.card_pos.ne'
  rw [ite_eq_right hne]
  exact div_self (Nat.cast_ne_zero.mpr hne)

/-- On nonempty unions, `jaccardIndex A B = 0` iff `A` and `B` are disjoint. -/
theorem jaccardIndex_eq_zero_iff {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : (A ∪ B).Nonempty) :
    jaccardIndex A B = 0 ↔ Disjoint A B := by
  rw [jaccardIndex_def]
  have hne : (A ∪ B).card ≠ 0 := hAB.card_pos.ne'
  rw [ite_eq_right hne, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero,
    or_iff_left hne, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]

/-- Percentage range `0 ≤ jaccardPercent A B ≤ 100`. -/
theorem jaccardPercent_range {α : Type*} [DecidableEq α] (A B : Finset α) :
    0 ≤ jaccardPercent A B ∧ jaccardPercent A B ≤ 100 := by
  refine ⟨mul_nonneg (by norm_num) (jaccardIndex_nonneg A B), ?_⟩
  simpa only [jaccardPercent_def, mul_one] using
    mul_le_mul_of_nonneg_left (jaccardIndex_le_one A B) (by norm_num : (0 : ℝ) ≤ 100)

/-- Multi-anomaly Born scattering matrix `∑_l K_l` for a cluster of `L` circular anomalies. -/
def clusterBornScatteringMatrix {L N M : ℕ} (bg : BackgroundMedium)
    (cluster : AnomalyCluster L) (arr : BistaticArray N M) : Matrix (Fin N) (Fin M) ℂ :=
  ∑ l : Fin L, bornScatteringMatrix bg (cluster.anomalies l) arr

theorem clusterBornScatteringMatrix_def {L N M : ℕ} (bg : BackgroundMedium)
    (cluster : AnomalyCluster L) (arr : BistaticArray N M) :
    clusterBornScatteringMatrix bg cluster arr =
      ∑ l : Fin L, bornScatteringMatrix bg (cluster.anomalies l) arr := rfl

@[simp, grind =]
theorem clusterBornScatteringMatrix_apply {L N M : ℕ} (bg : BackgroundMedium)
    (cluster : AnomalyCluster L) (arr : BistaticArray N M) (n : Fin N) (m : Fin M) :
    clusterBornScatteringMatrix bg cluster arr n m =
      ∑ l : Fin L, bornScatteringMatrix bg (cluster.anomalies l) arr n m := by
  rw [clusterBornScatteringMatrix_def, Matrix.sum_apply]

/-- The multi-anomaly Born scattering matrix has rank at most `L`. -/
theorem finrank_range_clusterBornScatteringMatrix_le {L N M : ℕ} (bg : BackgroundMedium)
    (cluster : AnomalyCluster L) (arr : BistaticArray N M) :
    Module.finrank ℂ
        (LinearMap.range (clusterBornScatteringMatrix bg cluster arr).toEuclideanLin) ≤
      L := by
  let T : Fin L → (EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) := fun l ↦
    (bornScatteringMatrix bg (cluster.anomalies l) arr).toEuclideanLin
  have hlin : (clusterBornScatteringMatrix bg cluster arr).toEuclideanLin = ∑ l : Fin L, T l := by
    rw [clusterBornScatteringMatrix_def, map_sum]
  rw [hlin]
  have hsum : ∀ s : Finset (Fin L),
      Module.finrank ℂ (LinearMap.range (∑ l ∈ s, T l)) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, LinearMap.range_zero, finrank_bot, Finset.card_empty]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hsup : LinearMap.range (T a + ∑ l ∈ s, T l) ≤
          LinearMap.range (T a) ⊔ LinearMap.range (∑ l ∈ s, T l) :=
        LinearMap.range_add_le (T a) (∑ l ∈ s, T l)
      have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (T a)) (LinearMap.range (∑ l ∈ s, T l))
      have h1 : Module.finrank ℂ (LinearMap.range (T a)) ≤ 1 :=
        finrank_range_bornScatteringMatrix_le_one bg (cluster.anomalies a) arr
      exact (Submodule.finrank_mono hsup).trans (by omega)
  simpa using hsum Finset.univ

/-- The two synthetic anomalies `syntheticAnomaly` and `ex4Anom2` occupy disjoint closed disks.
-/
theorem ex4_disjoint_regions : Disjoint syntheticAnomaly.region ex4Anom2.region := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [CircularAnomaly.mem_region_iff] at hx1 hx2
  have hdist : dist syntheticAnomaly.center ex4Anom2.center ≤ 0.02 := by
    calc dist syntheticAnomaly.center ex4Anom2.center
        ≤ dist syntheticAnomaly.center x + dist x ex4Anom2.center := dist_triangle _ _ _
      _ = dist x syntheticAnomaly.center + dist x ex4Anom2.center := by rw [dist_comm]
      _ ≤ syntheticAnomaly.radius + ex4Anom2.radius := add_le_add hx1 hx2
      _ = 0.02 := by simp [syntheticAnomaly, ex4Anom2]; norm_num
  have hsq :
      dist syntheticAnomaly.center ex4Anom2.center ^ 2 = (0.05 : ℝ) ^ 2 + (0.05 : ℝ) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [syntheticAnomaly, ex4Anom2, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num
  have hle : dist syntheticAnomaly.center ex4Anom2.center ^ 2 ≤ (0.02 : ℝ) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hdist 2
  linarith

/-- Contrast and Born-factor monotonicity: `ex4Anom2` has strictly smaller contrast norm and Born
factor norm than `syntheticAnomaly` whenever `bg.IsPhysical`, `bg.epsBg = 20 * vacuumPermittivity`,
and `bg.sigmaBg ≤ 1.0`. -/
theorem ex4_norm_bornFactor_lt {bg : BackgroundMedium} (hbg : bg.IsPhysical)
    (heps : bg.epsBg = 20 * vacuumPermittivity) (hsig : bg.sigmaBg ≤ 1.0) :
    ‖ex4Anom2.contrastConst bg‖ < ‖syntheticAnomaly.contrastConst bg‖ ∧
      ‖bornFactor bg ex4Anom2‖ < ‖bornFactor bg syntheticAnomaly‖ := by
  have heps0 : 0 < vacuumPermittivity := vacuumPermittivity_pos
  have hom_pos : 0 < bg.angularFreq := bg.angularFreq_pos hbg
  have hre_lt : (ex4Anom2.contrastConst bg).re < (syntheticAnomaly.contrastConst bg).re := by
    rw [CircularAnomaly.contrastConst_def, CircularAnomaly.contrastConst_def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero, ex4Anom2,
      syntheticAnomaly, heps]
    rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 20 * vacuumPermittivity)]
    nlinarith
  have hre_nonneg : 0 ≤ (ex4Anom2.contrastConst bg).re := by
    rw [CircularAnomaly.contrastConst_def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero, ex4Anom2, heps]
    exact div_nonneg (by nlinarith) (by positivity)
  have him_lt : (ex4Anom2.contrastConst bg).im < (syntheticAnomaly.contrastConst bg).im := by
    rw [CircularAnomaly.contrastConst_def, CircularAnomaly.contrastConst_def]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, mul_zero, zero_add, ex4Anom2, syntheticAnomaly]
    exact div_lt_div_of_pos_right (by norm_num) (mul_pos hom_pos hbg.2.1)
  have him_nonneg : 0 ≤ (ex4Anom2.contrastConst bg).im := by
    rw [CircularAnomaly.contrastConst_def]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, one_mul, mul_zero, zero_add, ex4Anom2]
    exact div_nonneg (by linarith) (mul_pos hom_pos hbg.2.1).le
  have hsq : ‖ex4Anom2.contrastConst bg‖ ^ 2 < ‖syntheticAnomaly.contrastConst bg‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    nlinarith
  have hcon_lt : ‖ex4Anom2.contrastConst bg‖ < ‖syntheticAnomaly.contrastConst bg‖ := by
    nlinarith [norm_nonneg (ex4Anom2.contrastConst bg),
      norm_nonneg (syntheticAnomaly.contrastConst bg)]
  refine ⟨hcon_lt, ?_⟩
  rw [bornFactor_def, bornFactor_def, norm_mul, norm_mul,
    show ex4Anom2.radius = syntheticAnomaly.radius from rfl]
  have hpref_pos :
      0 < ‖I * bg.wavenumber ^ 2 * ((syntheticAnomaly.radius ^ 2 * Real.pi : ℝ) : ℂ) /
          (4 * (bg.angularFreq : ℂ) * (bg.muBg : ℂ))‖ := by
    rw [norm_pos_iff]
    refine div_ne_zero
      (mul_ne_zero (mul_ne_zero I_ne_zero (pow_ne_zero 2 (bg.wavenumber_ne_zero hbg))) ?_) ?_
    · exact_mod_cast mul_ne_zero (by change (0.01 : ℝ) ^ 2 ≠ 0; norm_num) Real.pi_pos.ne'
    · refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
      · exact_mod_cast (bg.angularFreq_pos hbg).ne'
      · exact_mod_cast hbg.2.2.2.ne'
  exact mul_lt_mul_of_pos_left hcon_lt hpref_pos

/-- For a single transmitter (`M = 1`), the right noise subspace has dimension `0`, so
`noiseProjRight` vanishes identically across all test vectors. -/
theorem noiseProjRight_eq_zero_of_one_tx {N : ℕ} {K : Matrix (Fin N) (Fin 1) ℂ}
    {c : ℂ} {u : EuclideanSpace ℂ (Fin N)} {v : EuclideanSpace ℂ (Fin 1)}
    (hK : K.toEuclideanLin = c • (InnerProductSpace.rankOne ℂ u v).toLinearMap)
    (hc : c ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    noiseProjRight K = 0 := by
  have hdim : Module.finrank ℂ
      (LinearMap.range (LinearMap.adjoint K.toEuclideanLin ∘ₗ K.toEuclideanLin))ᗮ = 0 := by
    simpa using finrank_noiseSubspace_right hK hc hu hv
  have hbot : (LinearMap.range (LinearMap.adjoint K.toEuclideanLin ∘ₗ K.toEuclideanLin))ᗮ = ⊥ :=
    Submodule.finrank_eq_zero.mp hdim
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [noiseProjRight_def, zero_apply,
    Submodule.starProjection_apply_eq_zero_iff, hbot, Submodule.mem_orthogonal']
  intro w hw
  rw [Submodule.mem_bot] at hw
  subst hw
  simp

/-- Thresholded level sets are antitone in the threshold parameter `ζ`. -/
theorem thresholdLevelSet_antitone {α : Type*} (grid : Finset α) (m : α → ℝ) {ζ₁ ζ₂ : ℝ}
    (hζ : ζ₁ ≤ ζ₂) : thresholdLevelSet grid m ζ₂ ⊆ thresholdLevelSet grid m ζ₁ := by
  intro r hr
  rw [mem_thresholdLevelSet_iff] at hr ⊢
  exact ⟨hr.1, hζ.trans hr.2⟩

/-- Both anomalies in `syntheticCluster` occupy disjoint regions. -/
theorem syntheticCluster_disjoint :
    Disjoint (syntheticCluster.anomalies 0).region (syntheticCluster.anomalies 1).region := by
  simpa [syntheticCluster] using ex4_disjoint_regions

/-- For any background and bistatic array, the Born matrix of `syntheticCluster` has rank `≤ 2`. -/
theorem syntheticCluster_finrank_le {N M : ℕ} (bg : BackgroundMedium) (arr : BistaticArray N M) :
    Module.finrank ℂ
        (LinearMap.range (clusterBornScatteringMatrix bg syntheticCluster arr).toEuclideanLin) ≤
      2 :=
  finrank_range_clusterBornScatteringMatrix_le bg syntheticCluster arr

/-- Disjointness of `A_★` from `{D₁}`, `{D₁, D₉}`, and `{D₁, D₅, D₉}`, and of `A₁` from `{D₁}`,
for every positive radius `R > 0`. -/
theorem ex6_arrays_areDisjoint {R : ℝ} (hR : 0 < R) :
    (subBistaticArray R rxIdxAStar txIdxOne).AreDisjoint ∧
      (subBistaticArray R rxIdxAStar txIdxTwo).AreDisjoint ∧
      (subBistaticArray R rxIdxAStar txIdxThree).AreDisjoint ∧
      (subBistaticArray R rxIdxA1 txIdxOne).AreDisjoint :=
  ⟨subBistaticArray_areDisjoint hR (by decide), subBistaticArray_areDisjoint hR (by decide),
    subBistaticArray_areDisjoint hR (by decide), subBistaticArray_areDisjoint hR (by decide)⟩

/-- Single-transmitter collapse (`M = 1`): for any lossless physical background, physical anomaly
with nonzero contrast, and radius `R > ‖r_★‖`, the right noise projector of the Born scattering
matrix on `(A_★, txIdxOne)` vanishes identically. -/
theorem ex6_one_tx_noiseProjRight_eq_zero {bg : BackgroundMedium} (hbg : bg.IsPhysical)
    (hloss : bg.IsLossless) {anom : CircularAnomaly} (hanom : anom.IsPhysical)
    (hcon : anom.contrastConst bg ≠ 0) {R : ℝ} (hR : ‖anom.center‖ < R) :
    noiseProjRight (bornScatteringMatrix bg anom (subBistaticArray R rxIdxAStar txIdxOne)) = 0 := by
  have hk_pos : 0 < bg.realWavenumber := bg.realWavenumber_pos hbg
  have hk_eq : bg.wavenumber = (bg.realWavenumber : ℂ) :=
    bg.wavenumber_eq_realWavenumber hbg hloss
  have hR_pos : 0 < R := (norm_nonneg anom.center).trans_lt hR
  have hneq : ∀ α : ℝ, R • unitCircleVec α ≠ anom.center := fun α heq ↦ by
    have hn := congrArg norm heq
    rw [norm_smul, Real.norm_of_nonneg hR_pos.le, norm_unitCircleVec, mul_one] at hn
    linarith
  have hrx :
      rxFieldVec bg.wavenumber (subBistaticArray R rxIdxAStar txIdxOne) anom.center ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℂ (Fin 8) ↦ v 0) h0
    simp only [rxFieldVec_apply, PiLp.zero_apply, subBistaticArray_rxPos, hk_eq] at h0'
    exact incidentField_ne_zero hk_pos (hneq _) h0'
  have htx :
      txFieldConjVec bg.wavenumber (subBistaticArray R rxIdxAStar txIdxOne) anom.center ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) h0
    simp only [txFieldConjVec_apply, PiLp.zero_apply, star_eq_zero, subBistaticArray_txPos,
      hk_eq] at h0'
    exact incidentField_ne_zero hk_pos (hneq _) h0'
  exact noiseProjRight_eq_zero_of_one_tx (toEuclideanLin_bornScatteringMatrix bg anom _)
    (bornFactor_ne_zero hbg hanom hcon) hrx htx

end Papers.arxiv_2306_14555

end

end
