module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Mastropietro, Georgios Korpas,
   Vyacheslav Kungurtsev, Jakub Marecek, "Parallel variational quantum algorithms with
   gradient-informed restart to speed up optimisation in the presence of barren plateaus",
   arXiv:2311.18090 (v3), https://arxiv.org/abs/2311.18090, DOI:
   https://doi.org/10.1109/TQE.2026.3663507. Original paper copyright (c) 2024 the author(s);
   Copyright HSBC Group 2023, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or HSBC
   is implied. See README.md.
-/

public import Papers.arxiv_2311_18090.BarrenPlateau
public import Papers.arxiv_2311_18090.RegenerativeModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hitting-Time Analysis, Disjoint-Ball Geometry, and 2D Multi-Critical Witness

Formalization of Theorem 1, Corollary 1, the disjoint barren-plateau Euclidean geometry bridge,
a joint non-vacuity landscape witness, and the source-discrepancy counterexample from Section 3
(Assumptions 1–2, Theorem 1, and Corollary 1) of Mastropietro, Korpas,
Kungurtsev, and Marecek (`arXiv:2311.18090` v3), in Lean with standard Lean axioms:

1. **Repaired Theorem 1 and Corollary 1**: expected hitting-time formulas
   `saFVExpectedHittingTime` and `saExpectedHittingTime`, conditional `(s - 1)` reformulations,
   general and canonical regenerative hitting-time theorems (`integral_totalHittingTime_saFV`,
   `integral_totalHittingTime_sa`, `saFV_hittingTime_theorem`, `sa_hittingTime_theorem`), and
   exact additive speedup theorems (`saFV_speedup_eq`, `saFV_speedup_pos`,
   `saFV_speedup_linear_B`, `saFV_speedup_linear_D`, `saFV_speedup_indep_b`,
   `saFV_speedup_fixed_radius`, `saFV_speedup_theorem`), built on `RegenerativeModel` and
   `BarrenPlateau`.
2. **Disjoint barren-plateau ball geometry bridge**: additive Lebesgue volume identity
   `volume_iUnion_disjoint_balls_toReal` and the direct geometric hitting-time theorem
   `sa_hittingTime_of_disjoint_barrenPlateaus` connecting pairwise-disjoint `IsBarrenPlateau`
   balls inside a finite-volume `TauCeti.HasLipschitzGrad` domain to `sa_hittingTime_theorem`.
3. **2D smooth multi-critical landscape witness**: `multiCriticalLandscape` on
   `EuclideanSpace ℝ (Fin 2)` with exact Fréchet derivative and gradient, global `3`-Lipschitz
   gradient, global minimizer, suboptimal local minimizer, strict saddle point, two
   pairwise-disjoint `1`-barren plateau balls in `domainBox ![-4, -2] ![4, 8]`, and the joint
   non-vacuity theorem `joint_hittingTime_landscape_witness`.
4. **Formal counterexample witness**: `theorem1_corollary1_counterexample` in `ℝ²` with
   `a = 1, l = 2, b = 1` (`s = 4`, `l - 1 = 1`), demonstrating the discrepancies in raw
   Theorem 1 and Corollary 1.

## Main declarations

* `Papers.«arxiv-2311.18090».saFVExpectedHittingTime`,
  `Papers.«arxiv-2311.18090».saExpectedHittingTime`,
  `Papers.«arxiv-2311.18090».saFVExpectedHittingTime_eq_conditional`,
  `Papers.«arxiv-2311.18090».saExpectedHittingTime_eq_conditional`,
  `Papers.«arxiv-2311.18090».integral_totalHittingTime_saFV`,
  `Papers.«arxiv-2311.18090».integral_totalHittingTime_sa`,
  `Papers.«arxiv-2311.18090».saFV_hittingTime_theorem`,
  `Papers.«arxiv-2311.18090».sa_hittingTime_theorem`, `Papers.«arxiv-2311.18090».saFV_speedup_eq`,
  `Papers.«arxiv-2311.18090».saFV_speedup_pos`, `Papers.«arxiv-2311.18090».saFV_speedup_linear_B`,
  `Papers.«arxiv-2311.18090».saFV_speedup_linear_D`,
  `Papers.«arxiv-2311.18090».saFV_speedup_indep_b`,
  `Papers.«arxiv-2311.18090».saFV_speedup_fixed_radius`,
  `Papers.«arxiv-2311.18090».saFV_speedup_theorem`.
* `Papers.«arxiv-2311.18090».volume_iUnion_disjoint_balls_toReal`,
  `Papers.«arxiv-2311.18090».sa_hittingTime_of_disjoint_barrenPlateaus`.
* `Papers.«arxiv-2311.18090».multiCriticalLandscape`,
  `Papers.«arxiv-2311.18090».hasFDerivAt_multiCriticalLandscape`,
  `Papers.«arxiv-2311.18090».gradient_multiCriticalLandscape`,
  `Papers.«arxiv-2311.18090».hasLipschitzGrad_multiCriticalLandscape`,
  `Papers.«arxiv-2311.18090».multiCriticalLandscape_globalMin`,
  `Papers.«arxiv-2311.18090».multiCriticalLandscape_localMin`,
  `Papers.«arxiv-2311.18090».multiCriticalLandscape_saddle`,
  `Papers.«arxiv-2311.18090».joint_hittingTime_landscape_witness`.
* `Papers.«arxiv-2311.18090».theorem1_corollary1_counterexample`.

## Source correspondence

Anchored to `IEEETQE.tex` (`arXiv:2311.18090` v3), Section 3 (Theoretical Analysis):
* Assumption 1 and Definition 1: `volume_iUnion_disjoint_balls_toReal`,
  `sa_hittingTime_of_disjoint_barrenPlateaus`, `joint_hittingTime_landscape_witness`.
* Theorem 1: `saFVExpectedHittingTime`, `saExpectedHittingTime`,
  `saFVExpectedHittingTime_eq_conditional`, `saExpectedHittingTime_eq_conditional`,
  `integral_totalHittingTime_saFV`, `integral_totalHittingTime_sa`,
  `saFV_hittingTime_theorem`, `sa_hittingTime_theorem`.
* Corollary 1: `saFV_speedup_eq`, `saFV_speedup_pos`, `saFV_speedup_linear_B`,
  `saFV_speedup_linear_D`, `saFV_speedup_indep_b`, `saFV_speedup_fixed_radius`,
  `saFV_speedup_theorem`.

See `README.md` under `Formalization Notes` for details on the conditioning denominator,
`unitBallVol` normalization, and `b`-dependence in Theorem 1 and Corollary 1, witnessed by
`theorem1_corollary1_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_18090

open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Part A: Repaired Theorem 1 and Corollary 1 -/

section Theorem1AndCorollary1

/-- Expected hitting-time formula for simulated annealing with Fleming-Viot restart (`SA+FV`),
where barren-plateau escape time vanishes (`τ_bar = 0`):
`s * (C_s * D * α ^ (-4)) + a * (C_a * α⁻¹) + (l - 1) * (C_l * α⁻¹)`. -/
def saFVExpectedHittingTime (a l b : ℕ) (α D C_s C_a C_l : ℝ) : ℝ :=
  ((l + b + a : ℕ) : ℝ) * (C_s * D * α ^ (-4 : ℤ)) +
    (a : ℝ) * (C_a * α⁻¹) + ((l - 1 : ℕ) : ℝ) * (C_l * α⁻¹)

/-- Unfolding lemma for `saFVExpectedHittingTime`. -/
theorem saFVExpectedHittingTime_def (a l b : ℕ) (α D C_s C_a C_l : ℝ) :
    saFVExpectedHittingTime a l b α D C_s C_a C_l =
      ((l + b + a : ℕ) : ℝ) * (C_s * D * α ^ (-4 : ℤ)) +
        (a : ℝ) * (C_a * α⁻¹) + ((l - 1 : ℕ) : ℝ) * (C_l * α⁻¹) := by
  rfl

/-- Expected hitting-time formula for vanilla simulated annealing (`SA`) in dimension `d`, adding
the total barren-plateau sojourn penalty `(C_f / unitBallVol d) * (B * D)`. -/
def saExpectedHittingTime (d a l b : ℕ) (α D B C_s C_a C_l C_f : ℝ) : ℝ :=
  saFVExpectedHittingTime a l b α D C_s C_a C_l + (C_f / unitBallVol d) * (B * D)

/-- Unfolding lemma for `saExpectedHittingTime`. -/
theorem saExpectedHittingTime_def (d a l b : ℕ) (α D B C_s C_a C_l C_f : ℝ) :
    saExpectedHittingTime d a l b α D B C_s C_a C_l C_f =
      saFVExpectedHittingTime a l b α D C_s C_a C_l + (C_f / unitBallVol d) * (B * D) := by
  rfl

/-- Conditional `(s - 1)` reformulation of `saFVExpectedHittingTime` for `1 < s = l + b + a`. -/
theorem saFVExpectedHittingTime_eq_conditional (a l b : ℕ) (hs : 1 < l + b + a)
    (α D C_s C_a C_l : ℝ) :
    saFVExpectedHittingTime a l b α D C_s C_a C_l =
      C_s * D * α ^ (-4 : ℤ) +
        ((l + b + a - 1 : ℕ) : ℝ) *
          (C_s * D * α ^ (-4 : ℤ) +
            (a : ℝ) * C_a / (((l + b + a - 1 : ℕ) : ℝ) * α) +
            ((l - 1 : ℕ) : ℝ) * C_l / (((l + b + a - 1 : ℕ) : ℝ) * α)) := by
  rw [saFVExpectedHittingTime_def]
  by_cases hα : α = 0
  · subst hα
    simp
  · have hs1 : ((l + b + a - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ((l + b + a : ℕ) : ℝ) = 1 + ((l + b + a - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : l + b + a = 1 + (l + b + a - 1))
    rw [hsum]
    field_simp [hs1, hα]
    ring

/-- Conditional `(s - 1)` reformulation of `saExpectedHittingTime` under equal-volume Euclidean
ball partitioning `(b : ℝ) * vol(B(xHat, R)) = B * D`, connecting `barrenPlateau_sojourn_eq`
directly to the `(s - 1)` conditional decomposition. -/
theorem saExpectedHittingTime_eq_conditional (d a l b : ℕ) (hs : 1 < l + b + a) (hb : 0 < b)
    (xHat : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (α D B C_s C_a C_l C_f : ℝ)
    (hvol : (b : ℝ) * (MeasureTheory.volume (Metric.ball xHat R)).toReal = B * D) :
    saExpectedHittingTime d a l b α D B C_s C_a C_l C_f =
      C_s * D * α ^ (-4 : ℤ) +
        ((l + b + a - 1 : ℕ) : ℝ) *
          (C_s * D * α ^ (-4 : ℤ) +
            (a : ℝ) * C_a / (((l + b + a - 1 : ℕ) : ℝ) * α) +
            ((l - 1 : ℕ) : ℝ) * C_l / (((l + b + a - 1 : ℕ) : ℝ) * α) +
            (b : ℝ) * (C_f * R ^ d) / ((l + b + a - 1 : ℕ) : ℝ)) := by
  have hsoj := barrenPlateau_sojourn_eq d hb xHat hR C_f B D hvol
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hs1 : ((l + b + a - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbar_eq : (C_f / unitBallVol d) * (B * D) = (b : ℝ) * (C_f * R ^ d) := by
    rw [hsoj]
    field_simp [hb0]
  rw [saExpectedHittingTime_def, saFVExpectedHittingTime_eq_conditional a l b hs α D C_s C_a C_l,
    hbar_eq]
  field_simp [hs1]
  ring

/-- **SA+FV expected hitting time (general regenerative law)**: any regenerative process with
vanishing barren-plateau escape expectation (`τ_bar = 0`) and prescribed epoch-region search and
escape expectations has expected total hitting time `saFVExpectedHittingTime`. -/
theorem integral_totalHittingTime_saFV (a l b : ℕ) (hl : 1 ≤ l)
    {α D C_s C_a C_l : ℝ} (hα : 0 < α) (hD : 0 ≤ D)
    (hCs : 0 ≤ C_s) (hCa : 0 ≤ C_a) (hCl : 0 ≤ C_l)
    (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch]
    (h_fst : μEpoch.map Prod.fst = (regionPMF a l b hl).toMeasure)
    (h_search : ∫⁻ e, e.2.1 ∂μEpoch = ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ)))
    (h_global : ∫⁻ e in {e : EpochSample | e.1 = .globalMin}, e.2.2 ∂μEpoch = 0)
    (h_saddle : ∫⁻ e in {e : EpochSample | e.1 = .saddle}, e.2.2 ∂μEpoch =
      ((a : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (C_a * α⁻¹))
    (h_local : ∫⁻ e in {e : EpochSample | e.1 = .localMin}, e.2.2 ∂μEpoch =
      (((l - 1 : ℕ) : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (C_l * α⁻¹))
    (h_barren : ∫⁻ e in {e : EpochSample | e.1 = .barren}, e.2.2 ∂μEpoch = 0) :
    ∫ ω, (totalHittingTime ω).toReal ∂regenMeasure μEpoch =
      saFVExpectedHittingTime a l b α D C_s C_a C_l := by
  have hτ_search : 0 ≤ C_s * D * α ^ (-4 : ℤ) := by positivity
  have hτ_sad : 0 ≤ C_a * α⁻¹ := by positivity
  have hτ_loc : 0 ≤ C_l * α⁻¹ := by positivity
  have hbar' : ∫⁻ e in {e : EpochSample | e.1 = .barren}, e.2.2 ∂μEpoch =
      ((b : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal 0 := by
    simpa using h_barren
  rw [integral_totalHittingTime_eq a l b hl hτ_search hτ_sad hτ_loc le_rfl μEpoch h_fst h_search
    h_global h_saddle h_local hbar', saFVExpectedHittingTime_def]
  ring

/-- **SA expected hitting time (general regenerative law)**: any regenerative process in
`EuclideanSpace ℝ (Fin d)` with `b` equal-radius barren balls `Metric.ball xHat R` (`0 < b`,
`0 < R`) of total volume `B * D` and sojourn time `C_f * R ^ d` has expected total hitting time
`saExpectedHittingTime`. -/
theorem integral_totalHittingTime_sa (d a l b : ℕ) (hl : 1 ≤ l) (hb : 0 < b)
    (xHat : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {α D B C_s C_a C_l C_f : ℝ} (hα : 0 < α) (hD : 0 ≤ D)
    (hCs : 0 ≤ C_s) (hCa : 0 ≤ C_a) (hCl : 0 ≤ C_l) (hCf : 0 ≤ C_f)
    (hvol : (b : ℝ) * (MeasureTheory.volume (Metric.ball xHat R)).toReal = B * D)
    (μEpoch : MeasureTheory.Measure EpochSample)
    [MeasureTheory.IsProbabilityMeasure μEpoch]
    (h_fst : μEpoch.map Prod.fst = (regionPMF a l b hl).toMeasure)
    (h_search : ∫⁻ e, e.2.1 ∂μEpoch = ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ)))
    (h_global : ∫⁻ e in {e : EpochSample | e.1 = .globalMin}, e.2.2 ∂μEpoch = 0)
    (h_saddle : ∫⁻ e in {e : EpochSample | e.1 = .saddle}, e.2.2 ∂μEpoch =
      ((a : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (C_a * α⁻¹))
    (h_local : ∫⁻ e in {e : EpochSample | e.1 = .localMin}, e.2.2 ∂μEpoch =
      (((l - 1 : ℕ) : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (C_l * α⁻¹))
    (h_barren : ∫⁻ e in {e : EpochSample | e.1 = .barren}, e.2.2 ∂μEpoch =
      ((b : ℝ≥0∞) / ((l + b + a : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (C_f * R ^ d)) :
    ∫ ω, (totalHittingTime ω).toReal ∂regenMeasure μEpoch =
      saExpectedHittingTime d a l b α D B C_s C_a C_l C_f := by
  have hτ_search : 0 ≤ C_s * D * α ^ (-4 : ℤ) := by positivity
  have hτ_sad : 0 ≤ C_a * α⁻¹ := by positivity
  have hτ_loc : 0 ≤ C_l * α⁻¹ := by positivity
  have hτ_bar : 0 ≤ C_f * R ^ d := by positivity
  rw [integral_totalHittingTime_eq a l b hl hτ_search hτ_sad hτ_loc hτ_bar μEpoch h_fst h_search
    h_global h_saddle h_local h_barren]
  have hsoj := barrenPlateau_sojourn_eq d hb xHat hR C_f B D hvol
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hbar_eq : (b : ℝ) * (C_f * R ^ d) = (C_f / unitBallVol d) * (B * D) := by
    rw [hsoj]
    field_simp [hb0]
  rw [hbar_eq, saExpectedHittingTime_def, saFVExpectedHittingTime_def]

/-- **SA+FV expected hitting time (canonical regenerative realization)**: instantiated on
`canonicalEpochMeasure`. -/
theorem saFV_hittingTime_theorem (a l b : ℕ) (hl : 1 ≤ l)
    {α D C_s C_a C_l : ℝ} (hα : 0 < α) (hD : 0 ≤ D)
    (hCs : 0 ≤ C_s) (hCa : 0 ≤ C_a) (hCl : 0 ≤ C_l) :
    ∫ ω, (totalHittingTime ω).toReal
        ∂regenMeasure (canonicalEpochMeasure a l b hl
          (ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ)))
          (ENNReal.ofReal (C_a * α⁻¹))
          (ENNReal.ofReal (C_l * α⁻¹)) 0) =
      saFVExpectedHittingTime a l b α D C_s C_a C_l := by
  let τs := ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ))
  let τa := ENNReal.ofReal (C_a * α⁻¹)
  let τl := ENNReal.ofReal (C_l * α⁻¹)
  exact integral_totalHittingTime_saFV a l b hl hα hD hCs hCa hCl
    (canonicalEpochMeasure a l b hl τs τa τl 0)
    (canonicalEpochMeasure_fst a l b hl τs τa τl 0)
    (lintegral_search_canonicalEpochMeasure a l b hl τs τa τl 0)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl 0 .globalMin)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl 0 .saddle)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl 0 .localMin)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl 0 .barren)

/-- **SA expected hitting time (canonical regenerative realization)**: instantiated on
`canonicalEpochMeasure` with Euclidean barren-plateau ball volume
`(b : ℝ) * vol(B(xHat, R)) = B * D`. -/
theorem sa_hittingTime_theorem (d a l b : ℕ) (hl : 1 ≤ l) (hb : 0 < b)
    (xHat : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {α D B C_s C_a C_l C_f : ℝ} (hα : 0 < α) (hD : 0 ≤ D)
    (hCs : 0 ≤ C_s) (hCa : 0 ≤ C_a) (hCl : 0 ≤ C_l) (hCf : 0 ≤ C_f)
    (hvol : (b : ℝ) * (MeasureTheory.volume (Metric.ball xHat R)).toReal = B * D) :
    ∫ ω, (totalHittingTime ω).toReal
        ∂regenMeasure (canonicalEpochMeasure a l b hl
          (ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ)))
          (ENNReal.ofReal (C_a * α⁻¹))
          (ENNReal.ofReal (C_l * α⁻¹))
          (ENNReal.ofReal (C_f * R ^ d))) =
      saExpectedHittingTime d a l b α D B C_s C_a C_l C_f := by
  let τs := ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ))
  let τa := ENNReal.ofReal (C_a * α⁻¹)
  let τl := ENNReal.ofReal (C_l * α⁻¹)
  let τb := ENNReal.ofReal (C_f * R ^ d)
  exact integral_totalHittingTime_sa d a l b hl hb xHat hR hα hD hCs hCa hCl hCf hvol
    (canonicalEpochMeasure a l b hl τs τa τl τb)
    (canonicalEpochMeasure_fst a l b hl τs τa τl τb)
    (lintegral_search_canonicalEpochMeasure a l b hl τs τa τl τb)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl τb .globalMin)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl τb .saddle)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl τb .localMin)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl τb .barren)

/-- **Exact additive speedup**: under equal-volume partitioning of total barren volume `B * D`,
the expected hitting-time reduction `SA - SA+FV` equals `(C_f / unitBallVol d) * (B * D)`. -/
theorem saFV_speedup_eq (d a l b : ℕ) (α D B C_s C_a C_l C_f : ℝ) :
    saExpectedHittingTime d a l b α D B C_s C_a C_l C_f -
      saFVExpectedHittingTime a l b α D C_s C_a C_l =
      (C_f / unitBallVol d) * (B * D) := by
  rw [saExpectedHittingTime_def]
  ring

/-- **Strict speedup positivity**: whenever `0 < C_f`, `0 < B`, and `0 < D`, SA+FV strictly
reduces the expected hitting time compared to vanilla SA. -/
theorem saFV_speedup_pos (d a l b : ℕ) (α D B C_s C_a C_l C_f : ℝ)
    (hCf : 0 < C_f) (hB : 0 < B) (hD : 0 < D) :
    0 < saExpectedHittingTime d a l b α D B C_s C_a C_l C_f -
      saFVExpectedHittingTime a l b α D C_s C_a C_l := by
  rw [saFV_speedup_eq]
  have hv := unitBallVol_pos d
  positivity

/-- **Speedup linearity in `B`**: for fixed domain volume `D`, the additive speedup `SA - SA+FV`
is linear in the barren fraction `B`. -/
theorem saFV_speedup_linear_B (d a l b : ℕ) (α D c B₁ B₂ C_s C_a C_l C_f : ℝ) :
    (saExpectedHittingTime d a l b α D (c * B₁ + B₂) C_s C_a C_l C_f -
      saFVExpectedHittingTime a l b α D C_s C_a C_l) =
      c * (saExpectedHittingTime d a l b α D B₁ C_s C_a C_l C_f -
        saFVExpectedHittingTime a l b α D C_s C_a C_l) +
      (saExpectedHittingTime d a l b α D B₂ C_s C_a C_l C_f -
        saFVExpectedHittingTime a l b α D C_s C_a C_l) := by
  simp only [saFV_speedup_eq]
  ring

/-- **Speedup linearity in `D`**: for fixed barren fraction `B`, the additive speedup `SA - SA+FV`
is linear in the domain volume `D`. -/
theorem saFV_speedup_linear_D (d a l b : ℕ) (α c D₁ D₂ B C_s C_a C_l C_f : ℝ) :
    (saExpectedHittingTime d a l b α (c * D₁ + D₂) B C_s C_a C_l C_f -
      saFVExpectedHittingTime a l b α (c * D₁ + D₂) C_s C_a C_l) =
      c * (saExpectedHittingTime d a l b α D₁ B C_s C_a C_l C_f -
        saFVExpectedHittingTime a l b α D₁ C_s C_a C_l) +
      (saExpectedHittingTime d a l b α D₂ B C_s C_a C_l C_f -
        saFVExpectedHittingTime a l b α D₂ C_s C_a C_l) := by
  simp only [saFV_speedup_eq]
  ring

/-- **Speedup independence of `b` under equal-volume partitioning**: when total barren volume
`B * D` is held fixed and partitioned equally among `b` balls, the additive speedup `SA - SA+FV`
does not depend on `b`. -/
theorem saFV_speedup_indep_b (d a l b₁ b₂ : ℕ) (α D B C_s C_a C_l C_f : ℝ) :
    (saExpectedHittingTime d a l b₁ α D B C_s C_a C_l C_f -
      saFVExpectedHittingTime a l b₁ α D C_s C_a C_l) =
    (saExpectedHittingTime d a l b₂ α D B C_s C_a C_l C_f -
      saFVExpectedHittingTime a l b₂ α D C_s C_a C_l) := by
  rw [saFV_speedup_eq, saFV_speedup_eq]

/-- **Fixed-radius speedup variant**: when each of `b` barren plateaus has fixed radius `R`
(`τ_bar = C_f * R ^ d`), the expected hitting-time reduction of SA+FV over SA is
`(b : ℝ) * (C_f * R ^ d)`, which is linear in `b`. -/
theorem saFV_speedup_fixed_radius (d a l b : ℕ) (hl : 1 ≤ l)
    {R α D C_s C_a C_l C_f : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hD : 0 ≤ D)
    (hCs : 0 ≤ C_s) (hCa : 0 ≤ C_a) (hCl : 0 ≤ C_l) (hCf : 0 ≤ C_f) :
    ∫ ω, (totalHittingTime ω).toReal
        ∂regenMeasure (canonicalEpochMeasure a l b hl
          (ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ)))
          (ENNReal.ofReal (C_a * α⁻¹))
          (ENNReal.ofReal (C_l * α⁻¹))
          (ENNReal.ofReal (C_f * R ^ d))) -
      ∫ ω, (totalHittingTime ω).toReal
        ∂regenMeasure (canonicalEpochMeasure a l b hl
          (ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ)))
          (ENNReal.ofReal (C_a * α⁻¹))
          (ENNReal.ofReal (C_l * α⁻¹)) 0) =
      (b : ℝ) * (C_f * R ^ d) := by
  have hτ_search : 0 ≤ C_s * D * α ^ (-4 : ℤ) := by positivity
  have hτ_sad : 0 ≤ C_a * α⁻¹ := by positivity
  have hτ_loc : 0 ≤ C_l * α⁻¹ := by positivity
  have hτ_bar : 0 ≤ C_f * R ^ d := by positivity
  let τs := ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ))
  let τa := ENNReal.ofReal (C_a * α⁻¹)
  let τl := ENNReal.ofReal (C_l * α⁻¹)
  let τb := ENNReal.ofReal (C_f * R ^ d)
  have hSA := integral_totalHittingTime_eq a l b hl hτ_search hτ_sad hτ_loc hτ_bar
    (canonicalEpochMeasure a l b hl τs τa τl τb)
    (canonicalEpochMeasure_fst a l b hl τs τa τl τb)
    (lintegral_search_canonicalEpochMeasure a l b hl τs τa τl τb)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl τb .globalMin)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl τb .saddle)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl τb .localMin)
    (by simpa using lintegral_escape_canonicalEpochMeasure_region a l b hl τs τa τl τb .barren)
  have hFV := saFV_hittingTime_theorem a l b hl hα hD hCs hCa hCl
  rw [hSA, hFV, saFVExpectedHittingTime_def]
  ring

/-- Packaged summary of the additive `SA - SA+FV` speedup properties (exact formula, strict
positivity, and `b`-invariance under equal-volume partitioning). -/
theorem saFV_speedup_theorem (d a l b : ℕ) (α D B C_s C_a C_l C_f : ℝ) :
    (saExpectedHittingTime d a l b α D B C_s C_a C_l C_f -
      saFVExpectedHittingTime a l b α D C_s C_a C_l =
      (C_f / unitBallVol d) * (B * D)) ∧
    (0 < C_f → 0 < B → 0 < D →
      0 < saExpectedHittingTime d a l b α D B C_s C_a C_l C_f -
        saFVExpectedHittingTime a l b α D C_s C_a C_l) ∧
    (∀ b' : ℕ,
      saExpectedHittingTime d a l b α D B C_s C_a C_l C_f -
        saFVExpectedHittingTime a l b α D C_s C_a C_l =
      saExpectedHittingTime d a l b' α D B C_s C_a C_l C_f -
        saFVExpectedHittingTime a l b' α D C_s C_a C_l) :=
  ⟨saFV_speedup_eq d a l b α D B C_s C_a C_l C_f,
    saFV_speedup_pos d a l b α D B C_s C_a C_l C_f,
    fun b' ↦ saFV_speedup_indep_b d a l b b' α D B C_s C_a C_l C_f⟩

end Theorem1AndCorollary1

/-! ### Part B: Disjoint Barren-Plateau Ball Geometry Bridge -/

section BarrenPlateauGeometryBridge

/-- Real-valued Lebesgue measure of a pairwise-disjoint union of `b` equal-radius open Euclidean
balls `Metric.ball (centers i) R` (`0 < R`) equals `(b : ℝ) * (R ^ d * unitBallVol d)`. -/
theorem volume_iUnion_disjoint_balls_toReal {d b : ℕ}
    (centers : Fin b → EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hdisj : Pairwise (Function.onFun Disjoint fun i : Fin b ↦ Metric.ball (centers i) R)) :
    (MeasureTheory.volume (⋃ i : Fin b, Metric.ball (centers i) R)).toReal =
      (b : ℝ) * (R ^ d * unitBallVol d) := by
  rw [MeasureTheory.measure_iUnion hdisj (fun _ ↦ measurableSet_ball), tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ (MeasureTheory.measure_ball_lt_top).ne)]
  simp_rw [volume_ball_toReal_eq d _ hR, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Disjoint barren-plateau geometric bridge**: given a globally `L`-smooth objective
`f : EuclideanSpace ℝ (Fin d) → ℝ` (`TauCeti.HasLipschitzGrad L f (gradient f)`), a finite-volume
domain `Ω` with `D = (MeasureTheory.volume Ω).toReal`, and `b` pairwise-disjoint `α`-barren
plateau balls `Metric.ball (centers i) R ⊆ Ω` (`0 < b`, `0 < R`) whose union has Lebesgue measure
`B * D`, the canonical SA regenerative process satisfies `saExpectedHittingTime`, `0 < D`,
`0 < B ≤ 1`, and each plateau extends to `IsBarrenPlateauClosed`. -/
theorem sa_hittingTime_of_disjoint_barrenPlateaus (d a l b : ℕ) (hl : 1 ≤ l) (hb : 0 < b)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_fin : MeasureTheory.volume Ω ≠ ⊤)
    (centers : Fin b → EuclideanSpace ℝ (Fin d)) {R α D B C_s C_a C_l C_f : ℝ}
    (hD_eq : D = (MeasureTheory.volume Ω).toReal) (hR : 0 < R) (hα : 0 < α)
    (hCs : 0 ≤ C_s) (hCa : 0 ≤ C_a) (hCl : 0 ≤ C_l) (hCf : 0 ≤ C_f)
    (hbp : ∀ i : Fin b, IsBarrenPlateau f α (centers i) R)
    (hsub : ∀ i : Fin b, Metric.ball (centers i) R ⊆ Ω)
    (hdisj : Pairwise (Function.onFun Disjoint fun i : Fin b ↦ Metric.ball (centers i) R))
    (hunion : (MeasureTheory.volume (⋃ i : Fin b, Metric.ball (centers i) R)).toReal = B * D) :
    (∫ ω, (totalHittingTime ω).toReal
        ∂regenMeasure (canonicalEpochMeasure a l b hl
          (ENNReal.ofReal (C_s * D * α ^ (-4 : ℤ)))
          (ENNReal.ofReal (C_a * α⁻¹))
          (ENNReal.ofReal (C_l * α⁻¹))
          (ENNReal.ofReal (C_f * R ^ d))) =
      saExpectedHittingTime d a l b α D B C_s C_a C_l C_f) ∧
    (0 < D ∧ 0 < B ∧ B ≤ 1) ∧
    (∀ i : Fin b, IsBarrenPlateauClosed f α (centers i) R) := by
  let i₀ : Fin b := ⟨0, hb⟩
  have hD : 0 ≤ D := hD_eq ▸ ENNReal.toReal_nonneg
  have hballs := volume_iUnion_disjoint_balls_toReal centers hR hdisj
  have hball0 : (MeasureTheory.volume (Metric.ball (centers i₀) R)).toReal =
      R ^ d * unitBallVol d :=
    volume_ball_toReal_eq d (centers i₀) hR
  have hvol : (b : ℝ) * (MeasureTheory.volume (Metric.ball (centers i₀) R)).toReal = B * D := by
    rw [hball0, ← hballs, hunion]
  have hSA := sa_hittingTime_theorem d a l b hl hb (centers i₀) hR hα hD hCs hCa hCl hCf hvol
  have hBD_pos : 0 < B * D := by
    rw [← hunion, hballs]
    have hv := unitBallVol_pos d
    positivity
  have hBD_le : B * D ≤ D := by
    rw [← hunion, hD_eq]
    exact ENNReal.toReal_mono hΩ_fin (MeasureTheory.measure_mono (Set.iUnion_subset hsub))
  have hD_pos : 0 < D := lt_of_le_of_ne hD fun h0 ↦ by
    rw [← h0, mul_zero] at hBD_pos
    exact lt_irrefl 0 hBD_pos
  have hB_pos : 0 < B := (mul_pos_iff_of_pos_right hD_pos).mp hBD_pos
  have hB_le : B ≤ 1 := by
    nlinarith
  have hclosed : ∀ i : Fin b, IsBarrenPlateauClosed f α (centers i) R := fun i ↦
    (isBarrenPlateau_iff_closed_of_hasLipschitzGrad hf α (centers i) R).mp (hbp i)
  exact ⟨hSA, ⟨hD_pos, hB_pos, hB_le⟩, hclosed⟩

end BarrenPlateauGeometryBridge

/-! ### Part C: 2D Smooth Multi-Critical Landscape Joint Non-Vacuity Witness -/

section MultiCriticalLandscapeWitness

/-- Smooth 2D multi-critical landscape
`f(x₀, x₁) = cos x₀ - (1 / 2) * cos (2 x₀) + (1 - cos x₁)` on `EuclideanSpace ℝ (Fin 2)`
possessing a global minimizer, a strictly suboptimal local minimizer, a strict saddle point, and
two disjoint `1`-barren plateau balls inside `[-4, 4] × [-2, 8]`. -/
def multiCriticalLandscape (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (x 0) - (1 / 2 : ℝ) * Real.cos (2 * x 0) + (1 - Real.cos (x 1))

/-- Unfolding lemma for `multiCriticalLandscape`. -/
theorem multiCriticalLandscape_def (x : EuclideanSpace ℝ (Fin 2)) :
    multiCriticalLandscape x =
      Real.cos (x 0) - (1 / 2 : ℝ) * Real.cos (2 * x 0) + (1 - Real.cos (x 1)) := by
  rfl

private lemma hasDerivAt_phi1 (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos u - (1 / 2 : ℝ) * Real.cos (2 * u))
      (-Real.sin t + Real.sin (2 * t)) t := by
  have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.cos (2 * u)) (-Real.sin (2 * t) * 2) t := by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))
  have h3 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * u))
      ((1 / 2 : ℝ) * (-Real.sin (2 * t) * 2)) t := h2.const_mul (1 / 2 : ℝ)
  simpa [Pi.sub_def] using (h1.sub h3).congr_deriv (by ring)

private lemma hasDerivAt_phi2 (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin t) t := by
  simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)

private lemma multiCriticalLandscape_eq_quadratic (x : EuclideanSpace ℝ (Fin 2)) :
    multiCriticalLandscape x =
      (3 / 4 : ℝ) - (Real.cos (x 0) - 1 / 2) ^ 2 + (1 - Real.cos (x 1)) := by
  rw [multiCriticalLandscape_def, Real.cos_two_mul]
  ring

/-- Exact Fréchet derivative of `multiCriticalLandscape` at every
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_multiCriticalLandscape (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt multiCriticalLandscape
      (innerSL ℝ (WithLp.toLp 2 ![-Real.sin (x 0) + Real.sin (2 * x 0), Real.sin (x 1)])) x := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (y 0) - (1 / 2 : ℝ) * Real.cos (2 * y 0))
      ((-Real.sin (x 0) + Real.sin (2 * x 0)) • p₀) x := by
    simpa [Function.comp_def, p₀] using (hasDerivAt_phi1 (x 0)).comp_hasFDerivAt x p₀.hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.cos (y 1))
      (Real.sin (x 1) • p₁) x := by
    simpa [Function.comp_def, p₁] using (hasDerivAt_phi2 (x 1)).comp_hasFDerivAt x p₁.hasFDerivAt
  have hsum : HasFDerivAt multiCriticalLandscape
      ((-Real.sin (x 0) + Real.sin (2 * x 0)) • p₀ + Real.sin (x 1) • p₁) x :=
    (h0.add h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ multiCriticalLandscape_def y)
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, p₀, p₁]
  change (-Real.sin (x 0) + Real.sin (2 * x 0)) * v 0 + Real.sin (x 1) * v 1 =
    v 0 * (-Real.sin (x 0) + Real.sin (2 * x 0)) + v 1 * Real.sin (x 1)
  ring

/-- Exact gradient formula for `multiCriticalLandscape` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem gradient_multiCriticalLandscape (x : EuclideanSpace ℝ (Fin 2)) :
    gradient multiCriticalLandscape x =
      WithLp.toLp 2 ![-Real.sin (x 0) + Real.sin (2 * x 0), Real.sin (x 1)] :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_multiCriticalLandscape x)).gradient

/-- `multiCriticalLandscape` has globally `3`-Lipschitz gradient on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasLipschitzGrad_multiCriticalLandscape :
    TauCeti.HasLipschitzGrad 3 multiCriticalLandscape (gradient multiCriticalLandscape) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_multiCriticalLandscape]
    exact hasFDerivAt_multiCriticalLandscape x
  · let g₁ : ℝ → ℝ := fun t ↦ -Real.sin t + Real.sin (2 * t)
    have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (-Real.cos t + 2 * Real.cos (2 * t)) t := by
      intro t
      have ha : HasDerivAt (fun u : ℝ ↦ -Real.sin u) (-Real.cos t) t :=
        (Real.hasDerivAt_sin t).neg
      have hb : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * u)) (Real.cos (2 * t) * 2) t := by
        simpa [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))
      simpa [Pi.add_def, g₁] using (ha.add hb).congr_deriv (by ring)
    have hg₁_lip : |g₁ (x 0) - g₁ (y 0)| ≤ 3 * |x 0 - y 0| := by
      have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv g₁ t‖ ≤ 3 := by
        intro t _
        rw [(hg₁_deriv t).deriv, Real.norm_eq_abs]
        calc |-Real.cos t + 2 * Real.cos (2 * t)|
            ≤ |-Real.cos t| + |2 * Real.cos (2 * t)| := abs_add_le _ _
          _ = |Real.cos t| + 2 * |Real.cos (2 * t)| := by
                rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 1 + 2 * 1 :=
                add_le_add (Real.abs_cos_le_one t)
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * t)) (by norm_num))
          _ = 3 := by norm_num
      simpa [Real.norm_eq_abs] using
        (convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun t _ ↦ (hg₁_deriv t).differentiableAt) hbound trivial trivial).trans_eq rfl
    have hsin_lip : |Real.sin (x 1) - Real.sin (y 1)| ≤ 3 * |x 1 - y 1| := by
      have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖deriv Real.sin t‖ ≤ 3 := by
        intro t _
        rw [(Real.hasDerivAt_sin t).deriv, Real.norm_eq_abs]
        exact (Real.abs_cos_le_one t).trans (by norm_num)
      simpa [Real.norm_eq_abs] using
        (convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun t _ ↦ (Real.hasDerivAt_sin t).differentiableAt)
          hbound trivial trivial).trans_eq rfl
    have hsq1 : (g₁ (x 0) - g₁ (y 0)) ^ 2 ≤ (3 * |x 0 - y 0|) ^ 2 := by
      nlinarith [abs_nonneg (g₁ (x 0) - g₁ (y 0)), sq_abs (g₁ (x 0) - g₁ (y 0))]
    have hsq2 : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (3 * |x 1 - y 1|) ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (x 1) - Real.sin (y 1)),
        sq_abs (Real.sin (x 1) - Real.sin (y 1))]
    have hnorm_sq :
        ‖gradient multiCriticalLandscape x - gradient multiCriticalLandscape y‖ ^ 2 ≤
          (3 * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [gradient_multiCriticalLandscape, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hc0 : (![-Real.sin (x 0) + Real.sin (2 * x 0), Real.sin (x 1)] 0 -
          ![-Real.sin (y 0) + Real.sin (2 * y 0), Real.sin (y 1)] 0) =
          g₁ (x 0) - g₁ (y 0) := rfl
      have hc1 : (![-Real.sin (x 0) + Real.sin (2 * x 0), Real.sin (x 1)] 1 -
          ![-Real.sin (y 0) + Real.sin (2 * y 0), Real.sin (y 1)] 1) =
          Real.sin (x 1) - Real.sin (y 1) := rfl
      rw [hc0, hc1]
      calc (g₁ (x 0) - g₁ (y 0)) ^ 2 + (Real.sin (x 1) - Real.sin (y 1)) ^ 2
          ≤ (3 * |x 0 - y 0|) ^ 2 + (3 * |x 1 - y 1|) ^ 2 := add_le_add hsq1 hsq2
        _ = 3 ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
              rw [mul_pow, mul_pow, sq_abs, sq_abs]
              ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hnorm_sq

/-- Global minimizer witness for `multiCriticalLandscape` at `x_glob = ![Real.pi, 0]`, attaining
value `-3 / 2`. -/
theorem multiCriticalLandscape_globalMin :
    let x_glob : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
    gradient multiCriticalLandscape x_glob = 0 ∧
      multiCriticalLandscape x_glob = -(3 / 2 : ℝ) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        multiCriticalLandscape x_glob ≤ multiCriticalLandscape x := by
  intro x_glob
  have hx0 : x_glob 0 = Real.pi := rfl
  have hx1 : x_glob 1 = 0 := rfl
  have hgrad : gradient multiCriticalLandscape x_glob = 0 := by
    rw [gradient_multiCriticalLandscape]
    ext i
    fin_cases i
    · change -Real.sin (x_glob 0) + Real.sin (2 * x_glob 0) = 0
      rw [hx0, Real.sin_pi, Real.sin_two_pi]
      ring
    · change Real.sin (x_glob 1) = 0
      rw [hx1, Real.sin_zero]
  have hval : multiCriticalLandscape x_glob = -(3 / 2 : ℝ) := by
    rw [multiCriticalLandscape_def, hx0, hx1, Real.cos_pi, Real.cos_two_pi, Real.cos_zero]
    norm_num
  refine ⟨hgrad, hval, fun x ↦ ?_⟩
  rw [hval, multiCriticalLandscape_eq_quadratic]
  have hcos0 := Real.neg_one_le_cos (x 0)
  have hcos0' := Real.cos_le_one (x 0)
  have hcos1 := Real.cos_le_one (x 1)
  have hsq : (Real.cos (x 0) - 1 / 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
  linarith

/-- Strictly suboptimal local minimizer witness for `multiCriticalLandscape` at `x_loc = 0`,
attaining value `1 / 2` on `Metric.ball 0 (Real.pi / 3)`. -/
theorem multiCriticalLandscape_localMin :
    let x_loc : EuclideanSpace ℝ (Fin 2) := 0
    gradient multiCriticalLandscape x_loc = 0 ∧
      multiCriticalLandscape x_loc = (1 / 2 : ℝ) ∧
      multiCriticalLandscape (WithLp.toLp 2 ![Real.pi, 0]) < multiCriticalLandscape x_loc ∧
      ∀ x ∈ Metric.ball x_loc (Real.pi / 3),
        multiCriticalLandscape x_loc ≤ multiCriticalLandscape x := by
  intro x_loc
  have hgrad : gradient multiCriticalLandscape x_loc = 0 := by
    rw [gradient_multiCriticalLandscape]
    ext i
    fin_cases i <;> simp [x_loc]
  have hval : multiCriticalLandscape x_loc = (1 / 2 : ℝ) := by
    rw [multiCriticalLandscape_def]
    simp [x_loc]
    norm_num
  have hglob_lt : multiCriticalLandscape (WithLp.toLp 2 ![Real.pi, 0]) <
      multiCriticalLandscape x_loc := by
    rw [multiCriticalLandscape_globalMin.2.1, hval]
    norm_num
  refine ⟨hgrad, hval, hglob_lt, fun x hx ↦ ?_⟩
  rw [hval, multiCriticalLandscape_eq_quadratic]
  rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hx
  have hx0_abs : |x 0| < Real.pi / 3 := by
    have hle : |x 0| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
    exact lt_of_le_of_lt hle hx
  have hcos_gt : (1 / 2 : ℝ) < Real.cos (x 0) := by
    have habs_mem : |x 0| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg _, le_trans hx0_abs.le (by linarith [Real.pi_pos])⟩
    have hpi3_mem : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hlt := Real.strictAntiOn_cos habs_mem hpi3_mem hx0_abs
    rw [Real.cos_abs, Real.cos_pi_div_three] at hlt
    exact hlt
  have hcos0_le : Real.cos (x 0) ≤ 1 := Real.cos_le_one (x 0)
  have hcos1_le : Real.cos (x 1) ≤ 1 := Real.cos_le_one (x 1)
  have h1 : 0 ≤ (3 / 4 : ℝ) - (Real.cos (x 0) - 1 / 2) ^ 2 - 1 / 2 := by
    have heq : (3 / 4 : ℝ) - (Real.cos (x 0) - 1 / 2) ^ 2 - 1 / 2 =
        Real.cos (x 0) * (1 - Real.cos (x 0)) := by ring
    rw [heq]
    exact mul_nonneg (by linarith) (by linarith)
  linarith

/-- Strict saddle point witness for `multiCriticalLandscape` at `x_sad = ![Real.pi / 3, 0]`,
attaining value `3 / 4` with strictly lower and higher values in every open neighborhood. -/
theorem multiCriticalLandscape_saddle :
    let x_sad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 3, 0]
    gradient multiCriticalLandscape x_sad = 0 ∧
      multiCriticalLandscape x_sad = (3 / 4 : ℝ) ∧
      ∀ ε : ℝ, 0 < ε →
        (∃ y₁ ∈ Metric.ball x_sad ε, multiCriticalLandscape y₁ < multiCriticalLandscape x_sad) ∧
        (∃ y₂ ∈ Metric.ball x_sad ε,
          multiCriticalLandscape x_sad < multiCriticalLandscape y₂) := by
  intro x_sad
  have hx0 : x_sad 0 = Real.pi / 3 := rfl
  have hx1 : x_sad 1 = 0 := rfl
  have hgrad : gradient multiCriticalLandscape x_sad = 0 := by
    rw [gradient_multiCriticalLandscape]
    ext i
    fin_cases i
    · change -Real.sin (x_sad 0) + Real.sin (2 * x_sad 0) = 0
      rw [hx0, Real.sin_two_mul, Real.cos_pi_div_three]
      ring
    · change Real.sin (x_sad 1) = 0
      rw [hx1, Real.sin_zero]
  have hval : multiCriticalLandscape x_sad = (3 / 4 : ℝ) := by
    rw [multiCriticalLandscape_eq_quadratic, hx0, hx1, Real.cos_pi_div_three, Real.cos_zero]
    norm_num
  refine ⟨hgrad, hval, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (ε / 2) (Real.pi / 6)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith [Real.pi_pos])
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_le_pi6 : δ ≤ Real.pi / 6 := min_le_right _ _
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 3 + δ, 0]
  let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 3, δ]
  have hy₁_mem : y₁ ∈ Metric.ball x_sad ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖y₁ - x_sad‖ = δ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hd0 : (y₁ - x_sad) 0 = δ := by
        change (Real.pi / 3 + δ) - Real.pi / 3 = δ
        ring
      have hd1 : (y₁ - x_sad) 1 = 0 := by
        change (0 : ℝ) - 0 = 0
        ring
      change √(‖(y₁ - x_sad) 0‖ ^ 2 + ‖(y₁ - x_sad) 1‖ ^ 2) = δ
      rw [hd0, hd1, Real.norm_eq_abs, norm_zero, sq_abs]
      norm_num
      exact Real.sqrt_sq hδ_pos.le
    rwa [hnorm]
  have hy₂_mem : y₂ ∈ Metric.ball x_sad ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖y₂ - x_sad‖ = δ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hd0 : (y₂ - x_sad) 0 = 0 := by
        change Real.pi / 3 - Real.pi / 3 = 0
        ring
      have hd1 : (y₂ - x_sad) 1 = δ := by
        change δ - 0 = δ
        ring
      change √(‖(y₂ - x_sad) 0‖ ^ 2 + ‖(y₂ - x_sad) 1‖ ^ 2) = δ
      rw [hd0, hd1, norm_zero, Real.norm_eq_abs, sq_abs]
      norm_num
      exact Real.sqrt_sq hδ_pos.le
    rwa [hnorm]
  have hy₁_lt : multiCriticalLandscape y₁ < multiCriticalLandscape x_sad := by
    rw [hval, multiCriticalLandscape_eq_quadratic]
    have hy10 : y₁ 0 = Real.pi / 3 + δ := rfl
    have hy11 : y₁ 1 = 0 := rfl
    rw [hy10, hy11, Real.cos_zero, sub_self, add_zero]
    have hmem1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmem2 : Real.pi / 3 + δ ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_lt : Real.cos (Real.pi / 3 + δ) < 1 / 2 := by
      simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos hmem1 hmem2 (by linarith)
    have hsq_pos : 0 < (Real.cos (Real.pi / 3 + δ) - 1 / 2) ^ 2 :=
      sq_pos_of_neg (by linarith)
    linarith
  have hy₂_gt : multiCriticalLandscape x_sad < multiCriticalLandscape y₂ := by
    rw [hval, multiCriticalLandscape_eq_quadratic]
    have hy20 : y₂ 0 = Real.pi / 3 := rfl
    have hy21 : y₂ 1 = δ := rfl
    rw [hy20, hy21, Real.cos_pi_div_three, sub_self, zero_pow (by norm_num), sub_zero]
    have hmem1 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hmem2 : δ ∈ Set.Icc 0 Real.pi := ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩
    have hcos_lt : Real.cos δ < 1 := by
      simpa [Real.cos_zero] using Real.strictAntiOn_cos hmem1 hmem2 hδ_pos
    linarith
  exact ⟨⟨y₁, hy₁_mem, hy₁_lt⟩, ⟨y₂, hy₂_mem, hy₂_gt⟩⟩

/-- **Joint non-vacuity landscape witness**: on `EuclideanSpace ℝ (Fin 2)` with `d = 2`, `a = 1`,
`l = 2`, `b = 2`, `α = 1`, `R = 1 / 3`, `Ω = domainBox ![-4, -2] ![4, 8]` (`D = 80`), and
`B = Real.pi / 360 ∈ (0, 1)`, `multiCriticalLandscape` simultaneously satisfies global
`3`-smoothness, exhibits a global minimizer, suboptimal local minimizer, and strict saddle point
inside `Ω`, contains `b = 2` pairwise-disjoint `1`-barren plateau balls inside `Ω` covering
fraction `B`, and instantiates both `sa_hittingTime_of_disjoint_barrenPlateaus` and
`saFV_hittingTime_theorem` with strictly positive speedup `0 < SA - SA+FV`. -/
theorem joint_hittingTime_landscape_witness (C_s C_a C_l C_f : ℝ)
    (hCs : 0 ≤ C_s) (hCa : 0 ≤ C_a) (hCl : 0 ≤ C_l) (hCf : 0 < C_f) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := multiCriticalLandscape
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := domainBox ![-4, -2] ![4, 8]
    let centers : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-Real.pi / 3, 0], WithLp.toLp 2 ![Real.pi / 3, 2 * Real.pi]]
    let x_glob : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi, 0]
    let x_loc : EuclideanSpace ℝ (Fin 2) := 0
    let x_sad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 3, 0]
    let D : ℝ := 80
    let B : ℝ := Real.pi / 360
    let R : ℝ := 1 / 3
    TauCeti.HasLipschitzGrad 3 f (gradient f) ∧
    (x_glob ∈ Ω ∧ gradient f x_glob = 0 ∧ ∀ x, f x_glob ≤ f x) ∧
    (x_loc ∈ Ω ∧ gradient f x_loc = 0 ∧ f x_glob < f x_loc ∧
      ∀ x ∈ Metric.ball x_loc (Real.pi / 3), f x_loc ≤ f x) ∧
    (x_sad ∈ Ω ∧ gradient f x_sad = 0 ∧
      ∀ ε : ℝ, 0 < ε →
        (∃ y₁ ∈ Metric.ball x_sad ε, f y₁ < f x_sad) ∧
        (∃ y₂ ∈ Metric.ball x_sad ε, f x_sad < f y₂)) ∧
    (MeasurableSet Ω ∧ MeasureTheory.volume Ω ≠ ⊤ ∧ (MeasureTheory.volume Ω).toReal = D) ∧
    (∀ i : Fin 2, IsBarrenPlateau f 1 (centers i) R ∧ Metric.ball (centers i) R ⊆ Ω) ∧
    Pairwise (Function.onFun Disjoint fun i : Fin 2 ↦ Metric.ball (centers i) R) ∧
    (0 < B ∧ B < 1) ∧
    (MeasureTheory.volume (⋃ i : Fin 2, Metric.ball (centers i) R)).toReal = B * D ∧
    (∫ ω, (totalHittingTime ω).toReal
        ∂regenMeasure (canonicalEpochMeasure 1 2 2 (Nat.le_succ 1)
          (ENNReal.ofReal (C_s * D * (1 : ℝ) ^ (-4 : ℤ)))
          (ENNReal.ofReal (C_a * (1 : ℝ)⁻¹))
          (ENNReal.ofReal (C_l * (1 : ℝ)⁻¹))
          (ENNReal.ofReal (C_f * R ^ 2))) =
      saExpectedHittingTime 2 1 2 2 1 D B C_s C_a C_l C_f) ∧
    (∫ ω, (totalHittingTime ω).toReal
        ∂regenMeasure (canonicalEpochMeasure 1 2 2 (Nat.le_succ 1)
          (ENNReal.ofReal (C_s * D * (1 : ℝ) ^ (-4 : ℤ)))
          (ENNReal.ofReal (C_a * (1 : ℝ)⁻¹))
          (ENNReal.ofReal (C_l * (1 : ℝ)⁻¹)) 0) =
      saFVExpectedHittingTime 1 2 2 1 D C_s C_a C_l) ∧
    0 < saExpectedHittingTime 2 1 2 2 1 D B C_s C_a C_l C_f -
      saFVExpectedHittingTime 1 2 2 1 D C_s C_a C_l := by
  intro f Ω centers x_glob x_loc x_sad D B R
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsmooth := hasLipschitzGrad_multiCriticalLandscape
  have hglob := multiCriticalLandscape_globalMin
  have hloc := multiCriticalLandscape_localMin
  have hsad := multiCriticalLandscape_saddle
  have hx_glob_mem : x_glob ∈ Ω := by
    rw [mem_domainBox_iff]
    intro i
    fin_cases i
    · change (-4 : ℝ) ≤ Real.pi ∧ Real.pi ≤ 4
      constructor <;> linarith
    · change (-2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 8
      norm_num
  have hx_loc_mem : x_loc ∈ Ω := by
    rw [mem_domainBox_iff]
    intro i
    fin_cases i <;> norm_num [x_loc]
  have hx_sad_mem : x_sad ∈ Ω := by
    rw [mem_domainBox_iff]
    intro i
    fin_cases i
    · change (-4 : ℝ) ≤ Real.pi / 3 ∧ Real.pi / 3 ≤ 4
      constructor <;> linarith
    · change (-2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 8
      norm_num
  have hΩ_meas : MeasurableSet Ω := measurableSet_domainBox ![-4, -2] ![4, 8]
  have hΩ_fin : MeasureTheory.volume Ω ≠ ⊤ := volume_domainBox_ne_top ![-4, -2] ![4, 8]
  have hΩ_vol : (MeasureTheory.volume Ω).toReal = D := by
    rw [volume_domainBox_toReal (fun i ↦ by fin_cases i <;> norm_num), Fin.prod_univ_two]
    norm_num [D]
  have hgrad_centers : ∀ i : Fin 2, gradient f (centers i) = 0 := by
    intro i
    fin_cases i
    · rw [gradient_multiCriticalLandscape]
      ext j
      fin_cases j
      · change -Real.sin (-Real.pi / 3) + Real.sin (2 * (-Real.pi / 3)) = 0
        have h1 : -Real.pi / 3 = -(Real.pi / 3) := by ring
        rw [h1, mul_neg, Real.sin_neg, Real.sin_neg, Real.sin_two_mul, Real.cos_pi_div_three]
        ring
      · change Real.sin 0 = 0
        exact Real.sin_zero
    · rw [gradient_multiCriticalLandscape]
      ext j
      fin_cases j
      · change -Real.sin (Real.pi / 3) + Real.sin (2 * (Real.pi / 3)) = 0
        rw [Real.sin_two_mul, Real.cos_pi_div_three]
        ring
      · change Real.sin (2 * Real.pi) = 0
        exact Real.sin_two_pi
  have hbp : ∀ i : Fin 2, IsBarrenPlateau f 1 (centers i) R ∧ Metric.ball (centers i) R ⊆ Ω := by
    intro i
    refine ⟨(isBarrenPlateau_iff_of_hasLipschitzGrad hsmooth 1 (centers i) R).2
      ⟨by norm_num [R], fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hx
      calc ‖gradient f x‖ = ‖gradient f x - gradient f (centers i)‖ := by
            rw [hgrad_centers i, sub_zero]
        _ ≤ 3 * ‖x - centers i‖ := hsmooth.lipschitz x (centers i)
        _ ≤ 3 * R := mul_le_mul_of_nonneg_left hx.le (by norm_num)
        _ = 1 := by norm_num [R]
    · rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord : ∀ j : Fin 2, |x j - centers i j| < R := fun j ↦ by
        have hle : |x j - centers i j| ≤ ‖x - centers i‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - centers i) j
        exact lt_of_le_of_lt hle hx
      rw [mem_domainBox_iff]
      intro j
      have hc0 := abs_lt.mp (hcoord 0)
      have hc1 := abs_lt.mp (hcoord 1)
      fin_cases i <;> fin_cases j <;> dsimp [centers, R] at hc0 hc1
      · change (-4 : ℝ) ≤ x 0 ∧ x 0 ≤ 4
        constructor <;> linarith
      · change (-2 : ℝ) ≤ x 1 ∧ x 1 ≤ 8
        constructor <;> linarith
      · change (-4 : ℝ) ≤ x 0 ∧ x 0 ≤ 4
        constructor <;> linarith
      · change (-2 : ℝ) ≤ x 1 ∧ x 1 ≤ 8
        constructor <;> linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin 2 ↦ Metric.ball (centers i) R) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rw [Metric.mem_ball, dist_eq_norm] at hxi hxj
    have h1i : |x 1 - centers i 1| < R :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - centers i) 1) hxi
    have h1j : |x 1 - centers j 1| < R :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - centers j) 1) hxj
    fin_cases i <;> fin_cases j <;> dsimp [centers, R] at h1i h1j
    · exact hij rfl
    · linarith [(abs_lt.mp h1i).2, (abs_lt.mp h1j).1]
    · linarith [(abs_lt.mp h1i).1, (abs_lt.mp h1j).2]
    · exact hij rfl
  have hvol2 : unitBallVol 2 = Real.pi := by
    rw [unitBallVol_def, EuclideanSpace.volume_ball (Fin 2) 0 1, Fintype.card_fin]
    norm_num [ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt Real.pi_pos.le]
  have hunion :
      (MeasureTheory.volume (⋃ i : Fin 2, Metric.ball (centers i) R)).toReal = B * D := by
    rw [volume_iUnion_disjoint_balls_toReal centers (by norm_num [R]) hdisj, hvol2]
    dsimp only [B, D, R]
    ring
  have hB_bounds : 0 < B ∧ B < 1 := ⟨by positivity, by dsimp only [B]; linarith⟩
  have hSA := (sa_hittingTime_of_disjoint_barrenPlateaus 2 1 2 2 (Nat.le_succ 1) (by decide)
    hsmooth hΩ_fin centers (R := R) (α := 1) (D := D) (B := B)
    hΩ_vol.symm (by norm_num [R]) zero_lt_one hCs hCa hCl hCf.le
    (fun i ↦ (hbp i).1) (fun i ↦ (hbp i).2) hdisj hunion).1
  have hFV := saFV_hittingTime_theorem 1 2 2 (Nat.le_succ 1) (α := 1) (D := D)
    zero_lt_one (by norm_num [D]) hCs hCa hCl
  have hspeed := saFV_speedup_pos 2 1 2 2 1 D B C_s C_a C_l C_f hCf hB_bounds.1 (by norm_num [D])
  exact ⟨hsmooth, ⟨hx_glob_mem, hglob.1, hglob.2.2⟩,
    ⟨hx_loc_mem, hloc.1, hloc.2.2.1, hloc.2.2.2⟩,
    ⟨hx_sad_mem, hsad.1, hsad.2.2⟩,
    ⟨hΩ_meas, hΩ_fin, hΩ_vol⟩, hbp, hdisj, hB_bounds, hunion, hSA, hFV, hspeed⟩

end MultiCriticalLandscapeWitness

/-! ### Part D: Source Discrepancy Counterexample Witness -/

section ErrataWitness

/-- Concrete `ℝ²` counterexample demonstrating why the conditional `(s - 1)` expressions using
denominator `s` inside `(s - 1)[...]` and omitting the `unitBallVol 2` normalization disagree with
the canonical regenerative hitting times (`d = 2`, `a = 1`, `l = 2`, `b = 1`, `s = 4`, `α = 1`,
`D = 2 * π`, `B = 1 / 2 ∈ (0, 1)`, `R = 1`, `C_s = C_a = C_l = C_f = 1`):
1. Under the canonical SA+FV regenerative process, the true expected hitting time is `8 * π + 2`,
   whereas `C_s D α⁻⁴ + (s - 1)[C_s D α⁻⁴ + a C_a / (s α) + (l - 1) C_l / (s α)]` equals
   `8 * π + 3 / 2 ≠ 8 * π + 2`.
2. Under the canonical SA regenerative process, the true expected hitting time is `8 * π + 3`,
   whereas `C_s D α⁻⁴ + (s - 1)[C_s D α⁻⁴ + a C_a / (s α) + (l - 1) C_l / (s α) + C_f B D / (s b)]`
   equals `35 * π / 4 + 3 / 2 ≠ 8 * π + 3`.
3. The true additive speedup `SA - SA+FV` is `1`, whereas `C_f B D (s - 1) / (b s)` equals
   `(3 / 4) * π ≠ 1`, and at `b₂ = 2` (`s = 5`, equal-volume partitioning) it strictly decreases to
   `(4 / 10) * π < (3 / 4) * π` rather than being linear in `b` or `b`-invariant. -/
theorem theorem1_corollary1_counterexample :
    let D : ℝ := 2 * Real.pi
    let B : ℝ := 1 / 2
    let xHat : EuclideanSpace ℝ (Fin 2) := 0
    (0 < B ∧ B < 1) ∧
    ((1 : ℝ) * (MeasureTheory.volume (Metric.ball xHat 1)).toReal = B * D) ∧
    (∫ ω, (totalHittingTime ω).toReal
        ∂regenMeasure (canonicalEpochMeasure 1 2 1 (Nat.le_succ 1)
          (ENNReal.ofReal (1 * D * (1 : ℝ) ^ (-4 : ℤ)))
          (ENNReal.ofReal (1 * (1 : ℝ)⁻¹))
          (ENNReal.ofReal (1 * (1 : ℝ)⁻¹)) 0) = 8 * Real.pi + 2) ∧
    ((1 * D * (1 : ℝ) ^ (-4 : ℤ) +
      ((4 - 1 : ℕ) : ℝ) *
        (1 * D * (1 : ℝ) ^ (-4 : ℤ) + 1 * 1 / (4 * 1) + ((2 - 1 : ℕ) : ℝ) * 1 / (4 * 1)) =
        8 * Real.pi + 3 / 2) ∧
      (1 * D * (1 : ℝ) ^ (-4 : ℤ) +
        ((4 - 1 : ℕ) : ℝ) *
          (1 * D * (1 : ℝ) ^ (-4 : ℤ) + 1 * 1 / (4 * 1) + ((2 - 1 : ℕ) : ℝ) * 1 / (4 * 1)) ≠
        8 * Real.pi + 2)) ∧
    (∫ ω, (totalHittingTime ω).toReal
        ∂regenMeasure (canonicalEpochMeasure 1 2 1 (Nat.le_succ 1)
          (ENNReal.ofReal (1 * D * (1 : ℝ) ^ (-4 : ℤ)))
          (ENNReal.ofReal (1 * (1 : ℝ)⁻¹))
          (ENNReal.ofReal (1 * (1 : ℝ)⁻¹))
          (ENNReal.ofReal (1 * (1 : ℝ) ^ 2))) = 8 * Real.pi + 3) ∧
    ((1 * D * (1 : ℝ) ^ (-4 : ℤ) +
      ((4 - 1 : ℕ) : ℝ) *
        (1 * D * (1 : ℝ) ^ (-4 : ℤ) + 1 * 1 / (4 * 1) + ((2 - 1 : ℕ) : ℝ) * 1 / (4 * 1) +
          1 * B * D / (4 * 1)) = 35 * Real.pi / 4 + 3 / 2) ∧
      (1 * D * (1 : ℝ) ^ (-4 : ℤ) +
        ((4 - 1 : ℕ) : ℝ) *
          (1 * D * (1 : ℝ) ^ (-4 : ℤ) + 1 * 1 / (4 * 1) + ((2 - 1 : ℕ) : ℝ) * 1 / (4 * 1) +
            1 * B * D / (4 * 1)) ≠ 8 * Real.pi + 3)) ∧
    ((saExpectedHittingTime 2 1 2 1 1 D B 1 1 1 1 -
      saFVExpectedHittingTime 1 2 1 1 D 1 1 1) = 1) ∧
    ((1 * B * D * ((4 - 1 : ℕ) : ℝ)) / (1 * 4) = (3 / 4 : ℝ) * Real.pi ∧
      (1 * B * D * ((4 - 1 : ℕ) : ℝ)) / (1 * 4) ≠ 1) ∧
    ((1 * B * D * ((5 - 1 : ℕ) : ℝ)) / (2 * 5) = (4 / 10 : ℝ) * Real.pi ∧
      (1 * B * D * ((5 - 1 : ℕ) : ℝ)) / (2 * 5) <
        (1 * B * D * ((4 - 1 : ℕ) : ℝ)) / (1 * 4)) := by
  intro D B xHat
  have hB : 0 < B ∧ B < 1 := by norm_num [B]
  have hvol2 : unitBallVol 2 = Real.pi := by
    rw [unitBallVol_def, EuclideanSpace.volume_ball (Fin 2) 0 1, Fintype.card_fin]
    norm_num [ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt Real.pi_pos.le]
  have hball : (MeasureTheory.volume (Metric.ball xHat 1)).toReal = Real.pi := by
    rw [volume_ball_toReal_eq 2 xHat zero_lt_one, hvol2]
    ring
  have hvol_eq : (1 : ℝ) * (MeasureTheory.volume (Metric.ball xHat 1)).toReal = B * D := by
    rw [hball]
    ring
  have hvol_nat : ((1 : ℕ) : ℝ) * (MeasureTheory.volume (Metric.ball xHat 1)).toReal = B * D := by
    simpa using hvol_eq
  have hFV_int := saFV_hittingTime_theorem 1 2 1 (Nat.le_succ 1)
    (α := 1) (D := D) (C_s := 1) (C_a := 1) (C_l := 1)
    zero_lt_one (by positivity) zero_le_one zero_le_one zero_le_one
  have hFV_val : saFVExpectedHittingTime 1 2 1 1 D 1 1 1 = 8 * Real.pi + 2 := by
    rw [saFVExpectedHittingTime_def]
    norm_num [D]
    ring
  have hSA_int := sa_hittingTime_theorem 2 1 2 1 (Nat.le_succ 1) Nat.one_pos xHat (R := 1)
    zero_lt_one (α := 1) (D := D) (B := B) (C_s := 1) (C_a := 1) (C_l := 1) (C_f := 1)
    zero_lt_one (by positivity) zero_le_one zero_le_one zero_le_one zero_le_one hvol_nat
  have hSA_val : saExpectedHittingTime 2 1 2 1 1 D B 1 1 1 1 = 8 * Real.pi + 3 := by
    rw [saExpectedHittingTime_def, hFV_val, hvol2]
    dsimp only [B, D]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨hB, hvol_eq, hFV_int.trans hFV_val, ⟨?_, ?_⟩, hSA_int.trans hSA_val, ⟨?_, ?_⟩, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · norm_num [D]
    ring
  · norm_num [D]
    linarith [Real.pi_pos]
  · norm_num [B, D]
    ring
  · intro h
    dsimp only [B, D] at h
    ring_nf at h
    linarith [Real.pi_gt_three]
  · rw [hSA_val, hFV_val]
    ring
  · norm_num [B, D]
    ring
  · norm_num [B, D]
    intro h
    linarith [Real.pi_gt_three]
  · norm_num [B, D]
    ring
  · norm_num [B, D]
    linarith [Real.pi_pos]

end ErrataWitness

end Papers.arxiv_2311_18090

end
