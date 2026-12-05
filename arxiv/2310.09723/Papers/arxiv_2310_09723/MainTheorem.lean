module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A generalization of
   the achievable rate of a MISO system using Bode-Fano wideband matching theory",
   arXiv:2310.09723 (v1), https://arxiv.org/abs/2310.09723v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09723.BodeFanoKernels
public import Papers.arxiv_2310_09723.BoxCar
public import Papers.arxiv_2310_09723.ChuAntenna
public import Papers.arxiv_2310_09723.NetworkModel
public import Papers.arxiv_2310_09723.OptimizationConvexity
public import Papers.arxiv_2310_09723.OptimizationDefs
public import Papers.arxiv_2310_09723.OptimizationKKT

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# End-to-End MISO Achievable Rate Optimization Theorems and Circuit Instances

Bridges the circuit-theoretic MISO scattering cascade (`NetworkModel`), convex Bode-Fano KKT
theory (`OptimizationDefs`, `OptimizationConvexity`, `OptimizationKKT`), frequency-flat box-car
policies (`BoxCar`), Bode-Fano kernel tables (`BodeFanoKernels`), and single/two-element Chu
antenna physical models (`ChuAntenna`), culminating in a joint-satisfiability non-vacuity witness.
All theorems are proved under standard Lean axioms.

## Main declarations

* `misoBodeFanoProblem`, `miso_snrIdeal_nonneg`, `miso_passbandRate_eq_achievableRate`,
  `miso_achievableRate_lt_ideal_of_admissible`, `miso_noMatchRate_eq`:
  end-to-end MISO cascade reduction to `BodeFanoProblem`, strict Shannon-vs-Bode-Fano gap,
  and unmatched rate formula.
* `singleChuBodeFanoProblem`, `singleChuBodeFanoProblem_eq_miso`, `singleChu_boxCarCoeff_eq`,
  `singleChu_boxCar_feasible`, `singleChu_boxCar_maximal`, `singleChu_snrIdeal_nonneg`,
  `singleChu_snrIdeal_pos`, `singleChu_integrableOn_logb_snrIdeal`, `singleChu_kkt_necessity`,
  `singleChu_kkt_pos_multiplier`: Section IV.B single-Chu antenna specialization and Theorem 1
  KKT characterization with unconditional a.e. waterfilling stationarity.
* `twoElementChuBodeFanoProblem`, `twoElementChuBodeFanoProblem_eq_miso`,
  `twoElementChu_boxCarCoeff_eq`, `twoElementChu_boxCar_feasible`,
  `twoElementChu_boxCar_maximal`, `twoElementChu_snrIdeal_nonneg_of_strict_array`,
  `twoElementChu_kkt_pos_multiplier`: Section IV.C two-element Chu array specialization with
  even/odd analog beamforming, Eq. `(25)` box-car relation, and Theorem 1 characterization.
* `singleChu_joint_nonvacuity_witness`: concrete unit-parameter witness proving joint
  satisfiability of all optimality, KKT, box-car, and standing problem regularity hypotheses.

## Source correspondence

Read against `main_Nitish_TWC_preprint.tex` (`arXiv:2310.09723v1`):

* Section II.C–III.B (`\label{problem1}`, Eqs. `(18a)`–`(18c)`) and Section V:
  `misoBodeFanoProblem` and MISO rate bridge theorems.
* Section III.C (`\label{thm: t and mu}`, Eqs. `(21a)`–`(21c)`), Section IV.B (Eqs.
  `(22a)`–`(22b)`, inline box-car at L1515–1524), and Section IV.C (Eqs. `(23)`–`(25)`):
  single-Chu and two-element Chu array theorems.
-/

public section
noncomputable section

namespace Papers.arxiv_2310_09723

open MeasureTheory Set Filter Topology BigOperators
open scoped Matrix

/-! ### Section 1: MISO Cascade to `BodeFanoProblem` Bridge -/

/-- Bode-Fano achievable rate optimization problem induced by a frequency-dependent `N`-antenna
MISO circuit cascade with transmit array scattering `S_T`, forward wireless channel `s_RT`,
analog beamformer blocks `(S_F11, s_F12, s_F21, S_F22)`, available transmit PSD `eS`, noise PSD
`n0`, passband `[fMin, fMax]`, and `N_BF` Bode-Fano constraints `(xiBF, bBF)`. -/
def misoBodeFanoProblem {N N_BF : ℕ} (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ) (s_F12 s_F21 : ℝ → Fin N → ℂ)
    (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ) : BodeFanoProblem N_BF where
  fMin := fMin
  fMax := fMax
  snrIdeal f :=
    idealSNR (idealChannelGain (s_RT f) (S_T f) (S_F22 f) (s_F21 f))
      (equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f) (S_F22 f)) eS n0
  xiBF := xiBF
  bBF := bBF

/-- Defining formula for `misoBodeFanoProblem`. -/
theorem misoBodeFanoProblem_def {N N_BF : ℕ} :
    @misoBodeFanoProblem N N_BF = fun S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF
        bBF ↦
      { fMin := fMin
        fMax := fMax
        snrIdeal := fun f ↦
          idealSNR (idealChannelGain (s_RT f) (S_T f) (S_F22 f) (s_F21 f))
            (equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f) (S_F22 f)) eS n0
        xiBF := xiBF
        bBF := bBF } := by rfl

/-- Lower passband endpoint of `misoBodeFanoProblem`. -/
@[simp]
theorem misoBodeFanoProblem_fMin {N N_BF : ℕ} (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ) (s_F12 s_F21 : ℝ → Fin N → ℂ)
    (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ) :
    (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF bBF).fMin =
      fMin := by rfl

/-- Upper passband endpoint of `misoBodeFanoProblem`. -/
@[simp]
theorem misoBodeFanoProblem_fMax {N N_BF : ℕ} (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ) (s_F12 s_F21 : ℝ → Fin N → ℂ)
    (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ) :
    (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF bBF).fMax =
      fMax := by rfl

/-- Defining formula for `(misoBodeFanoProblem ...).snrIdeal`. -/
theorem misoBodeFanoProblem_snrIdeal_def {N N_BF : ℕ} (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ) (s_F12 s_F21 : ℝ → Fin N → ℂ)
    (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ) :
    (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF bBF).snrIdeal =
      fun f ↦
        idealSNR (idealChannelGain (s_RT f) (S_T f) (S_F22 f) (s_F21 f))
          (equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f) (S_F22 f)) eS n0 := by
  rfl

/-- Pointwise ideal SNR evaluation of `misoBodeFanoProblem`. -/
@[simp]
theorem misoBodeFanoProblem_snrIdeal {N N_BF : ℕ} (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ) (s_F12 s_F21 : ℝ → Fin N → ℂ)
    (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ) (f : ℝ) :
    (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF bBF).snrIdeal
        f =
      idealSNR (idealChannelGain (s_RT f) (S_T f) (S_F22 f) (s_F21 f))
        (equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f) (S_F22 f)) eS n0 := by
  rfl

/-- Bode-Fano kernel weights of `misoBodeFanoProblem`. -/
@[simp]
theorem misoBodeFanoProblem_xiBF {N N_BF : ℕ} (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ) (s_F12 s_F21 : ℝ → Fin N → ℂ)
    (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ) :
    (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF bBF).xiBF =
      xiBF := by rfl

/-- Bode-Fano upper bounds of `misoBodeFanoProblem`. -/
@[simp]
theorem misoBodeFanoProblem_bBF {N N_BF : ℕ} (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ) (s_F12 s_F21 : ℝ → Fin N → ℂ)
    (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ) :
    (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF bBF).bBF =
      bBF := by rfl

private theorem idealSNR_nonneg_of_norm_lt_one (hGain S_eq : ℂ) {eS n0 : ℝ}
    (heS : 0 ≤ eS) (hn0 : 0 < n0) (hSeq : ‖S_eq‖ < 1) :
    0 ≤ idealSNR hGain S_eq eS n0 := by
  rw [idealSNR_apply]
  have hsq : ‖S_eq‖ ^ 2 < 1 := by nlinarith [norm_nonneg S_eq]
  have hden : 0 < 1 - ‖S_eq‖ ^ 2 := sub_pos.mpr hsq
  positivity

/-- Nonnegativity of `snrIdeal` for `misoBodeFanoProblem` whenever `0 ≤ eS`, `0 < n0`, and the
equivalent load satisfies `‖S_eq f‖ < 1` across `[fMin, fMax]`. -/
theorem miso_snrIdeal_nonneg {N N_BF : ℕ} (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ) (s_F12 s_F21 : ℝ → Fin N → ℂ)
    (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ) (heS : 0 ≤ eS) (hn0 : 0 < n0)
    (hSeq : ∀ f ∈ Set.Icc fMin fMax,
      ‖equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f) (S_F22 f)‖ < 1) :
    ∀ f ∈ Set.Icc fMin fMax,
      0 ≤ (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax
        xiBF bBF).snrIdeal f := fun f hf ↦ by
  rw [misoBodeFanoProblem_snrIdeal]
  exact idealSNR_nonneg_of_norm_lt_one _ _ heS hn0 (hSeq f hf)

/-- Equivalence between the cascaded MISO passband rate and `BodeFanoProblem.achievableRate`
evaluated at the physical matching transmission coefficient (Eqs. `(16)`, `(18a)`). -/
theorem miso_passbandRate_eq_achievableRate {N N_BF : ℕ}
    (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ) (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ)
    (s_F12 s_F21 : ℝ → Fin N → ℂ) (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (S_M21 S_M22 : ℝ → ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ)
    (hSeq : ∀ f ∈ Set.Icc fMin fMax,
      ‖equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f) (S_F22 f)‖ ≠ 1) :
    passbandRate (fun f ↦
      spectralSNR (‖equivalentSISOChannel (s_RT f) (S_T f) (S_F11 f) (s_F12 f) (s_F21 f)
        (S_F22 f) (S_M21 f) (S_M22 f)‖ ^ 2 * eS) n0) fMin fMax =
      (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF
        bBF).achievableRate (fun f ↦
          transmissionCoeff (S_M21 f) (S_M22 f)
            (equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f) (S_F22 f))) := by
  rw [passbandRate_apply, BodeFanoProblem.achievableRate_def,
    misoBodeFanoProblem_fMin, misoBodeFanoProblem_fMax]
  refine setIntegral_congr_fun measurableSet_Icc fun f hf ↦ ?_
  rw [misoBodeFanoProblem_snrIdeal,
    snr_eq_idealSNR_mul_transmissionCoeff (s_RT f) (S_T f) (S_F11 f) (s_F12 f) (s_F21 f)
      (S_F22 f) (S_M21 f) (S_M22 f) eS n0 (hSeq f hf)]

/-- Strict rate penalty relative to the ideal lossless bound: any admissible transmission policy
achieves strictly less rate than `passbandRate P.snrIdeal fMin fMax` whenever the ideal SNR
overlaps positively with some Bode-Fano kernel. -/
theorem miso_achievableRate_lt_ideal_of_admissible {N N_BF : ℕ}
    (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ) (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ)
    (s_F12 s_F21 : ℝ → Fin N → ℂ) (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (eS n0 fMin fMax : ℝ) (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ)
    (heS : 0 ≤ eS) (hn0 : 0 < n0)
    (hSeq : ∀ f ∈ Set.Icc fMin fMax,
      ‖equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f) (S_F22 f)‖ < 1)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 +
      (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax
        xiBF bBF).snrIdeal f)) (Set.Icc fMin fMax))
    (hpos : ∃ i₀ : Fin N_BF, 0 < ∫ f in Set.Icc fMin fMax,
      if 0 < (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax
        xiBF bBF).snrIdeal f then xiBF i₀ f else 0)
    {T : ℝ → ℝ}
    (hT : T ∈ (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax
      xiBF bBF).admissibleSet) :
    (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax
        xiBF bBF).achievableRate T <
      passbandRate (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax
        xiBF bBF).snrIdeal fMin fMax := by
  rw [passbandRate_apply]
  exact BodeFanoProblem.achievableRate_lt_ideal _
    (miso_snrIdeal_nonneg S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF bBF
      heS hn0 hSeq)
    hsnr_int hpos hT

/-- Equivalence between the unmatched MISO passband rate (direct source-to-load connection without
a matching network) and `BodeFanoProblem.achievableRate` evaluated at `1 - ‖S_eq f‖ ^ 2`. -/
theorem miso_noMatchRate_eq {N N_BF : ℕ} (S_T : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (s_RT : ℝ → Fin N → ℂ) (S_F11 : ℝ → ℂ) (s_F12 s_F21 : ℝ → Fin N → ℂ)
    (S_F22 : ℝ → Matrix (Fin N) (Fin N) ℂ) (eS n0 fMin fMax : ℝ)
    (xiBF : Fin N_BF → ℝ → ℝ) (bBF : Fin N_BF → ℝ)
    (hSeq : ∀ f ∈ Set.Icc fMin fMax,
      ‖equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f) (S_F22 f)‖ ≠ 1) :
    passbandRate (fun f ↦
      noMatchSNR (idealChannelGain (s_RT f) (S_T f) (S_F22 f) (s_F21 f)) eS n0) fMin fMax =
      (misoBodeFanoProblem S_T s_RT S_F11 s_F12 s_F21 S_F22 eS n0 fMin fMax xiBF
        bBF).achievableRate (fun f ↦
          1 - ‖equivalentLoadScattering (S_T f) (S_F11 f) (s_F12 f) (s_F21 f)
            (S_F22 f)‖ ^ 2) := by
  rw [passbandRate_apply, BodeFanoProblem.achievableRate_def,
    misoBodeFanoProblem_fMin, misoBodeFanoProblem_fMax]
  refine setIntegral_congr_fun measurableSet_Icc fun f hf ↦ ?_
  rw [misoBodeFanoProblem_snrIdeal,
    noMatchSNR_eq_idealSNR_mul _ _ eS n0 (hSeq f hf)]

/-! ### Section 2: Single Chu Antenna Optimization Theorems (Sec IV.B + Thm 1) -/

/-- Two-constraint Bode-Fano achievable rate optimization problem for a single Chu electric
antenna (Section IV.B, Eqs. `(22a)`–`(22b)`). -/
def singleChuBodeFanoProblem (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (dTxRx G eS n0 fMin fMax : ℝ) : BodeFanoProblem 2 where
  fMin := fMin
  fMax := fMax
  snrIdeal f :=
    idealSNR (chuSingleChannel a c R Z₀ Z_R dTxRx G f)
      (chuScattering a c (Complex.I * (2 * Real.pi * f))) eS n0
  xiBF := ![chuXi1, chuXi2]
  bBF := ![chuB1 a c, chuB2 a c]

/-- Defining formula for `singleChuBodeFanoProblem`. -/
theorem singleChuBodeFanoProblem_def :
    singleChuBodeFanoProblem = fun (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
        (dTxRx G eS n0 fMin fMax : ℝ) ↦
      { fMin := fMin
        fMax := fMax
        snrIdeal := fun f ↦
          idealSNR (chuSingleChannel a c R Z₀ Z_R dTxRx G f)
            (chuScattering a c (Complex.I * (2 * Real.pi * f))) eS n0
        xiBF := ![chuXi1, chuXi2]
        bBF := ![chuB1 a c, chuB2 a c] } := by rfl

/-- Lower passband endpoint of `singleChuBodeFanoProblem`. -/
@[simp]
theorem singleChuBodeFanoProblem_fMin (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (dTxRx G eS n0 fMin fMax : ℝ) :
    (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).fMin = fMin := by rfl

/-- Upper passband endpoint of `singleChuBodeFanoProblem`. -/
@[simp]
theorem singleChuBodeFanoProblem_fMax (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (dTxRx G eS n0 fMin fMax : ℝ) :
    (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).fMax = fMax := by rfl

/-- Defining formula for `(singleChuBodeFanoProblem ...).snrIdeal`. -/
theorem singleChuBodeFanoProblem_snrIdeal_def (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (dTxRx G eS n0 fMin fMax : ℝ) :
    (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal =
      fun f ↦
        idealSNR (chuSingleChannel a c R Z₀ Z_R dTxRx G f)
          (chuScattering a c (Complex.I * (2 * Real.pi * f))) eS n0 := by rfl

/-- Pointwise ideal SNR evaluation of `singleChuBodeFanoProblem`. -/
@[simp]
theorem singleChuBodeFanoProblem_snrIdeal (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (dTxRx G eS n0 fMin fMax f : ℝ) :
    (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f =
      idealSNR (chuSingleChannel a c R Z₀ Z_R dTxRx G f)
        (chuScattering a c (Complex.I * (2 * Real.pi * f))) eS n0 := by rfl

/-- Bode-Fano kernel weights of `singleChuBodeFanoProblem`. -/
@[simp]
theorem singleChuBodeFanoProblem_xiBF (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (dTxRx G eS n0 fMin fMax : ℝ) :
    (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).xiBF =
      ![chuXi1, chuXi2] := by rfl

/-- Bode-Fano upper bounds of `singleChuBodeFanoProblem`. -/
@[simp]
theorem singleChuBodeFanoProblem_bBF (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (dTxRx G eS n0 fMin fMax : ℝ) :
    (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).bBF =
      ![chuB1 a c, chuB2 a c] := by rfl

/-- `singleChuBodeFanoProblem` equals `misoBodeFanoProblem` specialized to `N = 1` with no
analog beamforming network (`S_F11 = 0`, `S_F22 = 0`, `s_F12 = s_F21 = 1`). -/
theorem singleChuBodeFanoProblem_eq_miso (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (dTxRx G eS n0 fMin fMax : ℝ) :
    singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax =
      misoBodeFanoProblem (N := 1)
        (fun f ↦ Matrix.of fun _ _ ↦ chuScattering a c (Complex.I * (2 * Real.pi * f)))
        (fun f _ ↦ chuSingleChannel a c R Z₀ Z_R dTxRx G f)
        0 1 1 0 eS n0 fMin fMax ![chuXi1, chuXi2] ![chuB1 a c, chuB2 a c] := by
  refine BodeFanoProblem.ext rfl rfl (funext fun f ↦ ?_) rfl rfl
  rw [singleChuBodeFanoProblem_snrIdeal, misoBodeFanoProblem_snrIdeal]
  congr 1
  · simp [idealChannelGain_apply, Matrix.mulVec, dotProduct]
  · simp only [Pi.zero_apply, Pi.one_apply, equivalentLoadScattering_single, Matrix.of_apply]

/-- The box-car coefficient of `singleChuBodeFanoProblem` equals `chuSingleBoxCar`. -/
theorem singleChu_boxCarCoeff_eq (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (dTxRx G eS n0 fMin fMax : ℝ) :
    (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).boxCarCoeff =
      chuSingleBoxCar a c fMin fMax :=
  (chuSingleBoxCar_eq_boxCarCoeff a c fMin fMax _).symm

private theorem singleChu_bBF_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ i : Fin 2, 0 < (![chuB1 a c, chuB2 a c] : Fin 2 → ℝ) i :=
  Fin.forall_fin_two.mpr
    ⟨by dsimp; rw [chuB1_apply]; positivity, by dsimp; rw [chuB2_apply]; positivity⟩

private theorem singleChu_xiBF_nonneg :
    ∀ (i : Fin 2) (f : ℝ), 0 ≤ (![chuXi1, chuXi2] : Fin 2 → ℝ → ℝ) i f :=
  fun i f ↦ by fin_cases i <;> [exact chuXi1_nonneg f; exact chuXi2_nonneg f]

private theorem singleChu_xiBF_pos {f : ℝ} (hf : f ≠ 0) :
    ∀ i : Fin 2, 0 < (![chuXi1, chuXi2] : Fin 2 → ℝ → ℝ) i f :=
  Fin.forall_fin_two.mpr ⟨chuXi1_pos hf, chuXi2_pos hf⟩

private theorem singleChu_xiBF_integrableOn {fMin fMax : ℝ} (hfMin : 0 < fMin) :
    ∀ i : Fin 2, IntegrableOn ((![chuXi1, chuXi2] : Fin 2 → ℝ → ℝ) i) (Set.Icc fMin fMax) :=
  Fin.forall_fin_two.mpr ⟨integrableOn_chuXi1 hfMin, integrableOn_chuXi2 hfMin⟩

private theorem singleChu_xiBF_integral_pos {fMin fMax : ℝ} (hfMin : 0 < fMin)
    (hlt : fMin < fMax) :
    ∀ i : Fin 2,
      0 < ∫ f in Set.Icc fMin fMax, (![chuXi1, chuXi2] : Fin 2 → ℝ → ℝ) i f :=
  Fin.forall_fin_two.mpr ⟨integral_chuXi1_pos hfMin hlt, integral_chuXi2_pos hfMin hlt⟩

/-- Feasibility of the frequency-flat box-car transmission policy on `singleChuBodeFanoProblem`. -/
theorem singleChu_boxCar_feasible {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {dTxRx G eS n0 fMin fMax : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hfMin : 0 < fMin) (hlt : fMin < fMax) :
    (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).IsFeasible
      (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).boxCarTransmission :=
  BodeFanoProblem.boxCarCoeff_feasible _ hfMin.le
    (fun i ↦ (singleChu_bBF_pos ha hc i).le)
    (singleChu_xiBF_integral_pos hfMin hlt)
    (singleChu_xiBF_integrableOn hfMin)

/-- Maximality of `boxCarCoeff` among all constant in-band feasible policies for
`singleChuBodeFanoProblem`. -/
theorem singleChu_boxCar_maximal {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {dTxRx G eS n0 fMin fMax κ : ℝ} (hfMin : 0 < fMin) (hlt : fMin < fMax)
    (hκ : (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).IsFeasible
      (fun f ↦ if f ∈ Set.Icc fMin fMax then κ else 0)) :
    κ ≤ (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).boxCarCoeff :=
  BodeFanoProblem.boxCarCoeff_maximal _ hfMin.le (singleChu_xiBF_integral_pos hfMin hlt) hκ

/-- Nonnegativity of `snrIdeal` on `[fMin, fMax]` for `singleChuBodeFanoProblem` when
`a, c, n0, fMin > 0` and `0 ≤ eS`. -/
theorem singleChu_snrIdeal_nonneg {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {dTxRx G eS n0 fMin fMax : ℝ} (ha : 0 < a) (hc : 0 < c)
    (heS : 0 ≤ eS) (hn0 : 0 < n0) (hfMin : 0 < fMin) :
    ∀ f ∈ Set.Icc fMin fMax,
      0 ≤ (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f := by
  intro f hf
  rw [singleChuBodeFanoProblem_snrIdeal]
  exact idealSNR_nonneg_of_norm_lt_one _ _ heS hn0
    (chuScattering_norm_lt_one ha hc (lt_of_lt_of_le hfMin hf.1).ne')

/-- Strict positivity of `snrIdeal` on `[fMin, fMax]` for `singleChuBodeFanoProblem` under
positive physical circuit parameters and nonvanishing load-plus-source impedance. -/
theorem singleChu_snrIdeal_pos {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {dTxRx G eS n0 fMin fMax : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R)
    (heS : 0 < eS) (hn0 : 0 < n0) (hfMin : 0 < fMin) (hd : dTxRx ≠ 0) (hG : G ≠ 0)
    (hZ : ∀ f ∈ Set.Icc fMin fMax,
      Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f)) ≠ 0) :
    ∀ f ∈ Set.Icc fMin fMax,
      0 < (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f := by
  intro f hf
  have hf_pos : 0 < f := lt_of_lt_of_le hfMin hf.1
  have hS_lt : ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ < 1 :=
    chuScattering_norm_lt_one ha hc hf_pos.ne'
  have h1S : 1 - chuScattering a c (Complex.I * (2 * Real.pi * f)) ≠ 0 := by
    intro h0
    have h1 : chuScattering a c (Complex.I * (2 * Real.pi * f)) = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hS_lt
    exact lt_irrefl 1 hS_lt
  have hre_pos : 0 < (chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re :=
    chuImpedance_re_jw_pos ha hc hR hf_pos.ne'
  have hch_ne : chuSingleChannel a c R Z₀ Z_R dTxRx G f ≠ 0 := by
    rw [chuSingleChannel_apply]
    have hden_ne : (2 : ℂ) * Real.pi * f * dTxRx ≠ 0 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      simp [hpi, hf_pos.ne', hd]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero h1S (hZ f hf))
      (div_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hden_ne))
      (Complex.ofReal_ne_zero.mpr hG)) (Complex.ofReal_ne_zero.mpr hre_pos.ne')
  have hnorm_pos : 0 < ‖chuSingleChannel a c R Z₀ Z_R dTxRx G f‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hch_ne)
  have hden_pos : 0 < 1 - ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ ^ 2 := by
    have : ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (chuScattering a c (Complex.I * (2 * Real.pi * f)))]
    linarith
  rw [singleChuBodeFanoProblem_snrIdeal, idealSNR_apply]
  positivity

private lemma continuous_chuScattering_jw (a c : ℝ) :
    Continuous fun f : ℝ ↦ chuScattering a c (Complex.I * (2 * Real.pi * f)) := by
  have heq : (fun f : ℝ ↦ chuScattering a c (Complex.I * (2 * Real.pi * f))) =
      fun f : ℝ ↦ (((1 - 2 * (2 * Real.pi * f * a / c) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * (2 * Real.pi * f * a / c) : ℝ) : ℂ))⁻¹ := by
    ext f
    rw [chuScattering_apply]
    congr 1
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_div]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [heq]
  refine Continuous.inv₀ (by fun_prop) fun f h0 ↦ ?_
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
  have hx : 2 * Real.pi * f * a / c = 0 := by linarith
  have : (1 : ℝ) = 0 := by
    rw [hx] at hre
    linarith
  norm_num at this

/-- Continuity of `snrIdeal` on `[fMin, fMax]` for `singleChuBodeFanoProblem`. -/
theorem singleChu_continuousOn_snrIdeal {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {dTxRx G eS n0 fMin fMax : ℝ} (ha : 0 < a) (hc : 0 < c) (hfMin : 0 < fMin)
    (hd : dTxRx ≠ 0)
    (hZ : ∀ f ∈ Set.Icc fMin fMax,
      Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f)) ≠ 0)
    (hZ_cont : ContinuousOn
      (fun f : ℝ ↦ Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f)))
      (Set.Icc fMin fMax)) :
    ContinuousOn
      (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal
      (Set.Icc fMin fMax) := by
  have hS_cont : Continuous fun f : ℝ ↦ chuScattering a c (Complex.I * (2 * Real.pi * f)) :=
    continuous_chuScattering_jw a c
  have hre_cont : ContinuousOn
      (fun f : ℝ ↦ (chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re)
      (Set.Icc fMin fMax) := by
    have hg : Continuous fun f : ℝ ↦
        R * (2 * Real.pi * f * a / c) ^ 2 / (1 + (2 * Real.pi * f * a / c) ^ 2) :=
      (by fun_prop : Continuous fun f : ℝ ↦ R * (2 * Real.pi * f * a / c) ^ 2).div
        (by fun_prop) fun _ ↦ by positivity
    refine hg.continuousOn.congr fun f hf ↦ ?_
    exact chuImpedance_re_jw ha.ne' hc.ne' (lt_of_lt_of_le hfMin hf.1).ne'
  have hch_cont : ContinuousOn (chuSingleChannel a c R Z₀ Z_R dTxRx G) (Set.Icc fMin fMax) := by
    have h1 : ContinuousOn
        (fun f : ℝ ↦ (1 - chuScattering a c (Complex.I * (2 * Real.pi * f))) /
          (Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f))))
        (Set.Icc fMin fMax) :=
      (continuous_const.sub hS_cont).continuousOn.div hZ_cont hZ
    have h2 : ContinuousOn (fun f : ℝ ↦ (c : ℂ) / (2 * Real.pi * f * dTxRx))
        (Set.Icc fMin fMax) := by
      refine continuousOn_const.div (by fun_prop) fun f hf ↦ ?_
      have hf0 : f ≠ 0 := (lt_of_lt_of_le hfMin hf.1).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      simp [hpi, hf0, hd]
    have h3 : ContinuousOn
        (fun f : ℝ ↦ ((chuImpedance a c R (Complex.I * (2 * Real.pi * f))).re : ℂ))
        (Set.Icc fMin fMax) :=
      Complex.continuous_ofReal.comp_continuousOn hre_cont
    rw [chuSingleChannel_def]
    exact ((h1.mul h2).mul continuousOn_const).mul h3
  have hden_cont : ContinuousOn
      (fun f : ℝ ↦ 1 - ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ ^ 2)
      (Set.Icc fMin fMax) :=
    (continuous_const.sub (hS_cont.norm.pow 2)).continuousOn
  have hden_ne : ∀ f ∈ Set.Icc fMin fMax,
      1 - ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ ^ 2 ≠ 0 := by
    intro f hf
    have hlt := chuScattering_norm_lt_one ha hc (lt_of_lt_of_le hfMin hf.1).ne'
    have hsq : ‖chuScattering a c (Complex.I * (2 * Real.pi * f))‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (chuScattering a c (Complex.I * (2 * Real.pi * f)))]
    linarith
  rw [singleChuBodeFanoProblem_snrIdeal_def]
  simp only [idealSNR_def]
  exact ((hch_cont.norm.pow 2).div hden_cont hden_ne).mul continuousOn_const

/-- Integrability of `log₂(1 + snrIdeal f)` on `[fMin, fMax]` for `singleChuBodeFanoProblem`. -/
theorem singleChu_integrableOn_logb_snrIdeal {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {dTxRx G eS n0 fMin fMax : ℝ} (ha : 0 < a) (hc : 0 < c) (heS : 0 ≤ eS) (hn0 : 0 < n0)
    (hfMin : 0 < fMin) (hd : dTxRx ≠ 0)
    (hZ : ∀ f ∈ Set.Icc fMin fMax,
      Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f)) ≠ 0)
    (hZ_cont : ContinuousOn
      (fun f : ℝ ↦ Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f)))
      (Set.Icc fMin fMax)) :
    IntegrableOn (fun f ↦ Real.logb 2 (1 +
      (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f))
      (Set.Icc fMin fMax) := by
  have hcont : ContinuousOn
      (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal
      (Set.Icc fMin fMax) :=
    singleChu_continuousOn_snrIdeal Z₀ Z_R ha hc hfMin hd hZ hZ_cont
  have hnn : ∀ f ∈ Set.Icc fMin fMax,
      0 ≤ (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f :=
    singleChu_snrIdeal_nonneg Z₀ Z_R ha hc heS hn0 hfMin
  have hlog : ContinuousOn (fun f ↦ Real.log (1 +
      (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f) / Real.log 2)
      (Set.Icc fMin fMax) := by
    refine ContinuousOn.div_const ?_ _
    exact (continuousOn_const.add hcont).log fun f hf ↦ by dsimp; linarith [hnn f hf]
  exact hlog.integrableOn_Icc

/-- Kernel-SNR overlap positivity on `[fMin, fMax]` for `singleChuBodeFanoProblem`. -/
theorem singleChu_overlap_pos {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {dTxRx G eS n0 fMin fMax : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R)
    (heS : 0 < eS) (hn0 : 0 < n0) (hfMin : 0 < fMin) (hlt : fMin < fMax)
    (hd : dTxRx ≠ 0) (hG : G ≠ 0)
    (hZ : ∀ f ∈ Set.Icc fMin fMax,
      Z₀ (Complex.I * (2 * Real.pi * f)) + Z_R (Complex.I * (2 * Real.pi * f)) ≠ 0) :
    ∃ i₀ : Fin 2, 0 < ∫ f in Set.Icc fMin fMax,
      if 0 < (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f
      then (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).xiBF i₀ f else 0 := by
  refine ⟨0, ?_⟩
  have hpos := singleChu_snrIdeal_pos Z₀ Z_R ha hc hR heS hn0 hfMin hd hG hZ
  have hcongr : EqOn (fun f ↦ if 0 < (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0
      fMin fMax).snrIdeal f then chuXi1 f else 0) chuXi1 (Set.Icc fMin fMax) :=
    fun f hf ↦ ite_eq_left_iff.mpr fun hn ↦ absurd (hpos f hf) hn
  rw [singleChuBodeFanoProblem_xiBF, Matrix.cons_val_zero,
    setIntegral_congr_fun measurableSet_Icc hcongr]
  exact integral_chuXi1_pos hfMin hlt

/-- **Theorem 1 KKT Necessity** specialized to `singleChuBodeFanoProblem`. -/
theorem singleChu_kkt_necessity {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {dTxRx G eS n0 fMin fMax : ℝ} (ha : 0 < a) (hc : 0 < c)
    (heS : 0 ≤ eS) (hn0 : 0 < n0) (hfMin : 0 < fMin)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 +
      (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f))
      (Set.Icc fMin fMax))
    {TStar : ℝ → ℝ}
    (hopt : (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).IsOptimal TStar) :
    ∃ μStar : Fin 2 → ℝ, (∀ i, 0 ≤ μStar i) ∧
      (∀ i, (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin
        fMax).bodeFanoConstraint TStar i ≤ 0) ∧
      (∀ i, μStar i * (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin
        fMax).bodeFanoConstraint TStar i = 0) ∧
      (∀ᵐ f ∂(volume.restrict (Set.Icc fMin fMax)),
        0 < ∑ i, μStar i * (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin
          fMax).xiBF i f →
          TStar f = (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin
            fMax).optimalTransmission μStar f) :=
  BodeFanoProblem.theorem_1_kkt_necessity _ hfMin.le (singleChu_bBF_pos ha hc)
    singleChu_xiBF_nonneg (singleChu_xiBF_integrableOn hfMin)
    (singleChu_snrIdeal_nonneg Z₀ Z_R ha hc heS hn0 hfMin) hsnr_int hopt

/-- **Theorem 1 KKT Necessity with Positive Multiplier** specialized to
`singleChuBodeFanoProblem`. Because `chuXi1` and `chuXi2` are strictly positive across `[fMin,
fMax]` (`0 < fMin`), the waterfilling stationarity equation holds a.e. unconditionally. -/
theorem singleChu_kkt_pos_multiplier {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {dTxRx G eS n0 fMin fMax : ℝ} (ha : 0 < a) (hc : 0 < c)
    (heS : 0 ≤ eS) (hn0 : 0 < n0) (hfMin : 0 < fMin)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 +
      (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f))
      (Set.Icc fMin fMax))
    (hpos : ∃ i₀ : Fin 2, 0 < ∫ f in Set.Icc fMin fMax,
      if 0 < (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).snrIdeal f
      then (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).xiBF i₀ f else 0)
    {TStar : ℝ → ℝ}
    (hopt : (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).IsOptimal TStar) :
    ∃ μStar : Fin 2 → ℝ, (∀ i, 0 ≤ μStar i) ∧ (∃ i, 0 < μStar i) ∧
      (∀ i, (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin
        fMax).bodeFanoConstraint TStar i ≤ 0) ∧
      (∀ i, μStar i * (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin
        fMax).bodeFanoConstraint TStar i = 0) ∧
      (∀ᵐ f ∂(volume.restrict (Set.Icc fMin fMax)),
        TStar f = (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin
          fMax).optimalTransmission μStar f) := by
  obtain ⟨μStar, hμ_nn, hμ_pos, hfeas, hcompl, hstat_cond⟩ :=
    BodeFanoProblem.theorem_1_pos_multiplier _ hfMin.le (singleChu_bBF_pos ha hc)
      singleChu_xiBF_nonneg (singleChu_xiBF_integrableOn hfMin)
      (singleChu_snrIdeal_nonneg Z₀ Z_R ha hc heS hn0 hfMin) hsnr_int hpos hopt
  refine ⟨μStar, hμ_nn, hμ_pos, hfeas, hcompl, ?_⟩
  obtain ⟨i₀, hi₀⟩ := hμ_pos
  filter_upwards [ae_restrict_mem measurableSet_Icc, hstat_cond] with f hf hstat_f
  refine hstat_f ?_
  have hxi_pos := singleChu_xiBF_pos (lt_of_lt_of_le hfMin hf.1).ne' i₀
  have hterm : 0 < μStar i₀ *
      (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).xiBF i₀ f :=
    mul_pos hi₀ hxi_pos
  have hle : μStar i₀ *
      (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).xiBF i₀ f ≤
      ∑ i, μStar i *
        (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).xiBF i f :=
    Finset.single_le_sum (f := fun i ↦ μStar i *
        (singleChuBodeFanoProblem a c R Z₀ Z_R dTxRx G eS n0 fMin fMax).xiBF i f)
      (fun i _ ↦ mul_nonneg (hμ_nn i) (singleChu_xiBF_nonneg i f)) (Finset.mem_univ i₀)
  linarith

/-! ### Section 3: Two-Element Chu Array Optimization Theorems (Sec IV.C + Thm 1 + Eq. (25)) -/

/-- Two-constraint Bode-Fano achievable rate optimization problem for a two-element Chu antenna
array with analog beamforming vector `v` and two open right half-plane Bode-Fano roots
`(s₀, s₁)` (Section IV.C, Eqs. `(24)`–`(25)`). -/
def twoElementChuBodeFanoProblem (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) : BodeFanoProblem 2 where
  fMin := fMin
  fMax := fMax
  snrIdeal f :=
    idealSNR
      (idealChannelGain (chuArrayChannel a c R Z₀ Z_R d dTxRx G θ f)
        (chuArrayScattering a c R R d f) 0 v)
      (equivalentLoadScattering (chuArrayScattering a c R R d f) 0 v v 0) eS n0
  xiBF := ![rhpRootXi s₀, rhpRootXi s₁]
  bBF := ![table1RHPBound S_eq_rat z_eq s₀, table1RHPBound S_eq_rat z_eq s₁]

/-- Defining formula for `twoElementChuBodeFanoProblem`. -/
theorem twoElementChuBodeFanoProblem_def {Nz : ℕ} :
    twoElementChuBodeFanoProblem (Nz := Nz) = fun (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
        (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ)
        (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) ↦
      { fMin := fMin
        fMax := fMax
        snrIdeal := fun f ↦
          idealSNR
            (idealChannelGain (chuArrayChannel a c R Z₀ Z_R d dTxRx G θ f)
              (chuArrayScattering a c R R d f) 0 v)
            (equivalentLoadScattering (chuArrayScattering a c R R d f) 0 v v 0) eS n0
        xiBF := ![rhpRootXi s₀, rhpRootXi s₁]
        bBF := ![table1RHPBound S_eq_rat z_eq s₀, table1RHPBound S_eq_rat z_eq s₁] } := by rfl

/-- Lower passband endpoint of `twoElementChuBodeFanoProblem`. -/
@[simp]
theorem twoElementChuBodeFanoProblem_fMin (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) :
    (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).fMin = fMin := by rfl

/-- Upper passband endpoint of `twoElementChuBodeFanoProblem`. -/
@[simp]
theorem twoElementChuBodeFanoProblem_fMax (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) :
    (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).fMax = fMax := by rfl

/-- Defining formula for `(twoElementChuBodeFanoProblem ...).snrIdeal`. -/
theorem twoElementChuBodeFanoProblem_snrIdeal_def (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) :
    (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).snrIdeal =
      fun f ↦
        idealSNR
          (idealChannelGain (chuArrayChannel a c R Z₀ Z_R d dTxRx G θ f)
            (chuArrayScattering a c R R d f) 0 v)
          (equivalentLoadScattering (chuArrayScattering a c R R d f) 0 v v 0) eS n0 := by rfl

/-- Pointwise ideal SNR evaluation of `twoElementChuBodeFanoProblem`. -/
@[simp]
theorem twoElementChuBodeFanoProblem_snrIdeal (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) (f : ℝ) :
    (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).snrIdeal f =
      idealSNR
        (idealChannelGain (chuArrayChannel a c R Z₀ Z_R d dTxRx G θ f)
          (chuArrayScattering a c R R d f) 0 v)
        (equivalentLoadScattering (chuArrayScattering a c R R d f) 0 v v 0) eS n0 := by rfl

/-- Bode-Fano kernel weights of `twoElementChuBodeFanoProblem`. -/
@[simp]
theorem twoElementChuBodeFanoProblem_xiBF (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) :
    (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).xiBF =
      ![rhpRootXi s₀, rhpRootXi s₁] := by rfl

/-- Bode-Fano upper bounds of `twoElementChuBodeFanoProblem`. -/
@[simp]
theorem twoElementChuBodeFanoProblem_bBF (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) :
    (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).bBF =
      ![table1RHPBound S_eq_rat z_eq s₀, table1RHPBound S_eq_rat z_eq s₁] := by rfl

/-- `twoElementChuBodeFanoProblem` coincides identically with `misoBodeFanoProblem` specialized
to the two-element Chu array and matched reciprocal analog beamformer `v`. -/
theorem twoElementChuBodeFanoProblem_eq_miso (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) :
    twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁ =
      misoBodeFanoProblem (N := 2)
        (fun f ↦ chuArrayScattering a c R R d f)
        (fun f ↦ chuArrayChannel a c R Z₀ Z_R d dTxRx G θ f)
        0 (fun _ ↦ v) (fun _ ↦ v) 0 eS n0 fMin fMax
        ![rhpRootXi s₀, rhpRootXi s₁]
        ![table1RHPBound S_eq_rat z_eq s₀, table1RHPBound S_eq_rat z_eq s₁] := by rfl

/-- Strict positivity of `table1RHPBound` whenever the Blaschke-adjusted norm lies in `(0, 1)`. -/
theorem table1RHPBound_pos {Nz : ℕ} {S_eq : ℂ → ℂ} {z_eq : Fin Nz → ℂ} {s_i : ℂ}
    (hpos : 0 < ‖S_eq s_i * (∏ m, (s_i + z_eq m)) / (∏ m, (s_i - z_eq m))‖)
    (hlt : ‖S_eq s_i * (∏ m, (s_i + z_eq m)) / (∏ m, (s_i - z_eq m))‖ < 1) :
    0 < table1RHPBound S_eq z_eq s_i := by
  rw [table1RHPBound_apply, neg_pos]
  exact Real.log_neg hpos hlt

/-- Exact identification of the two-element Chu array box-car coefficient with Eq. `(25)`:
`1 - max (chuArrayBoxCarR ... s₀ ...) (chuArrayBoxCarR ... s₁ ...)`. -/
theorem twoElementChu_boxCarCoeff_eq (a c R : ℝ) (Z₀ Z_R : ℂ → ℂ)
    (d dTxRx G θ eS n0 fMin fMax : ℝ) (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) :
    (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).boxCarCoeff =
      1 - max (chuArrayBoxCarR S_eq_rat z_eq s₀ fMin fMax)
        (chuArrayBoxCarR S_eq_rat z_eq s₁ fMin fMax) := by
  rw [BodeFanoProblem.boxCarCoeff_def,
    twoElementChuBodeFanoProblem_fMin, twoElementChuBodeFanoProblem_fMax,
    twoElementChuBodeFanoProblem_xiBF, twoElementChuBodeFanoProblem_bBF,
    chuArrayBoxCarR_eq_exp_neg_bound, chuArrayBoxCarR_eq_exp_neg_bound]
  congr 1

private theorem twoElement_xiBF_nonneg {s₀ s₁ : ℂ} (hs0 : 0 < s₀.re) (hs1 : 0 < s₁.re) :
    ∀ (i : Fin 2) (f : ℝ), 0 ≤ (![rhpRootXi s₀, rhpRootXi s₁] : Fin 2 → ℝ → ℝ) i f :=
  fun i f ↦ by
    fin_cases i <;> [exact (rhpRootXi_pos hs0 f).le; exact (rhpRootXi_pos hs1 f).le]

private theorem twoElement_xiBF_pos {s₀ s₁ : ℂ} (hs0 : 0 < s₀.re) (hs1 : 0 < s₁.re) (f : ℝ) :
    ∀ i : Fin 2, 0 < (![rhpRootXi s₀, rhpRootXi s₁] : Fin 2 → ℝ → ℝ) i f :=
  Fin.forall_fin_two.mpr ⟨rhpRootXi_pos hs0 f, rhpRootXi_pos hs1 f⟩

private theorem twoElement_xiBF_integrableOn {s₀ s₁ : ℂ} (hs0 : 0 < s₀.re) (hs1 : 0 < s₁.re)
    (fMin fMax : ℝ) :
    ∀ i : Fin 2,
      IntegrableOn ((![rhpRootXi s₀, rhpRootXi s₁] : Fin 2 → ℝ → ℝ) i) (Set.Icc fMin fMax) :=
  Fin.forall_fin_two.mpr
    ⟨integrableOn_rhpRootXi hs0 fMin fMax, integrableOn_rhpRootXi hs1 fMin fMax⟩

private theorem twoElement_xiBF_integral_pos {s₀ s₁ : ℂ} (hs0 : 0 < s₀.re) (hs1 : 0 < s₁.re)
    {fMin fMax : ℝ} (hlt : fMin < fMax) :
    ∀ i : Fin 2,
      0 < ∫ f in Set.Icc fMin fMax, (![rhpRootXi s₀, rhpRootXi s₁] : Fin 2 → ℝ → ℝ) i f :=
  Fin.forall_fin_two.mpr ⟨integral_rhpRootXi_pos hs0 hlt, integral_rhpRootXi_pos hs1 hlt⟩

/-- Feasibility of the frequency-flat box-car policy on `twoElementChuBodeFanoProblem`. -/
theorem twoElementChu_boxCar_feasible {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {d dTxRx G θ eS n0 fMin fMax : ℝ} (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) {s₀ s₁ : ℂ} (hs0 : 0 < s₀.re) (hs1 : 0 < s₁.re)
    (hfMin : 0 ≤ fMin) (hlt : fMin < fMax)
    (hb₀ : 0 ≤ table1RHPBound S_eq_rat z_eq s₀)
    (hb₁ : 0 ≤ table1RHPBound S_eq_rat z_eq s₁) :
    (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).IsFeasible
      (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).boxCarTransmission := by
  have hb_nn : ∀ i : Fin 2, 0 ≤ (![table1RHPBound S_eq_rat z_eq s₀,
      table1RHPBound S_eq_rat z_eq s₁] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> simpa using ‹_›
  exact BodeFanoProblem.boxCarCoeff_feasible _ hfMin hb_nn
    (twoElement_xiBF_integral_pos hs0 hs1 hlt)
    (twoElement_xiBF_integrableOn hs0 hs1 fMin fMax)

/-- Maximality of `boxCarCoeff` among all constant in-band feasible policies for
`twoElementChuBodeFanoProblem`. -/
theorem twoElementChu_boxCar_maximal {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {d dTxRx G θ eS n0 fMin fMax κ : ℝ} (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) {s₀ s₁ : ℂ} (hs0 : 0 < s₀.re) (hs1 : 0 < s₁.re)
    (hfMin : 0 ≤ fMin) (hlt : fMin < fMax)
    (hκ : (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).IsFeasible (fun f ↦ if f ∈ Set.Icc fMin fMax then κ else 0)) :
    κ ≤ (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).boxCarCoeff :=
  BodeFanoProblem.boxCarCoeff_maximal _ hfMin (twoElement_xiBF_integral_pos hs0 hs1 hlt) hκ

/-- Nonnegativity of `snrIdeal` on `[fMin, fMax]` for `twoElementChuBodeFanoProblem` under
even or odd analog beamforming whenever `chuArrayScattering` is strictly passive. -/
theorem twoElementChu_snrIdeal_nonneg_of_strict_array {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {d dTxRx G θ eS n0 fMin fMax : ℝ} {v : Fin 2 → ℂ} (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) (s₀ s₁ : ℂ) (heS : 0 ≤ eS) (hn0 : 0 < n0)
    (hv : v = chuEvenBeamformer ∨ v = chuOddBeamformer)
    (hT_strict : ∀ f ∈ Set.Icc fMin fMax,
      IsStrictlyPassiveScattering (chuArrayScattering a c R R d f)) :
    ∀ f ∈ Set.Icc fMin fMax,
      0 ≤ (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).snrIdeal f := by
  intro f hf
  have hF : IsPassiveScattering (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (beamformerMatrix 0 v v 0)) := by
    rcases hv with rfl | rfl
    · exact isPassiveScattering_chuEvenBeamformer
    · exact isPassiveScattering_chuOddBeamformer
  have hv_ne : v ≠ 0 := by
    intro hv0
    rcases hv with rfl | rfl
    · have h1 := chuEvenBeamformer_normSq
      simp [hv0] at h1
    · have h1 := chuOddBeamformer_normSq
      simp [hv0] at h1
  have hU : IsUnit (1 - (0 : Matrix (Fin 2) (Fin 2) ℂ) * chuArrayScattering a c R R d f) := by
    simp
  have ha_ne : (1 - (0 : Matrix (Fin 2) (Fin 2) ℂ) * chuArrayScattering a c R R d f)⁻¹ *ᵥ v ≠
      0 := by
    simpa using hv_ne
  have hSeq := equivalentLoadScattering_norm_lt_one_of_strict_array
    (chuArrayScattering a c R R d f) 0 v v 0 hF (hT_strict f hf) hU ha_ne
  rw [twoElementChuBodeFanoProblem_snrIdeal]
  exact idealSNR_nonneg_of_norm_lt_one _ _ heS hn0 hSeq

/-- **Theorem 1 KKT Necessity with Positive Multiplier** specialized to
`twoElementChuBodeFanoProblem`. Because `rhpRootXi s₀` and `rhpRootXi s₁` are everywhere
strictly positive for `0 < s₀.re, 0 < s₁.re`, stationarity holds a.e. unconditionally. -/
theorem twoElementChu_kkt_pos_multiplier {a c R : ℝ} (Z₀ Z_R : ℂ → ℂ)
    {d dTxRx G θ eS n0 fMin fMax : ℝ} (v : Fin 2 → ℂ) (S_eq_rat : ℂ → ℂ) {Nz : ℕ}
    (z_eq : Fin Nz → ℂ) {s₀ s₁ : ℂ} (hs0 : 0 < s₀.re) (hs1 : 0 < s₁.re)
    (hfMin : 0 ≤ fMin)
    (hb₀ : 0 < table1RHPBound S_eq_rat z_eq s₀)
    (hb₁ : 0 < table1RHPBound S_eq_rat z_eq s₁)
    (hsnr_nn : ∀ f ∈ Set.Icc fMin fMax,
      0 ≤ (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).snrIdeal f)
    (hsnr_int : IntegrableOn (fun f ↦ Real.logb 2 (1 +
      (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).snrIdeal f)) (Set.Icc fMin fMax))
    (hpos : ∃ i₀ : Fin 2, 0 < ∫ f in Set.Icc fMin fMax,
      if 0 < (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).snrIdeal f
      then (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).xiBF i₀ f else 0)
    {TStar : ℝ → ℝ}
    (hopt : (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
      S_eq_rat z_eq s₀ s₁).IsOptimal TStar) :
    ∃ μStar : Fin 2 → ℝ, (∀ i, 0 ≤ μStar i) ∧ (∃ i, 0 < μStar i) ∧
      (∀ i, (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).bodeFanoConstraint TStar i ≤ 0) ∧
      (∀ i, μStar i * (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).bodeFanoConstraint TStar i = 0) ∧
      (∀ᵐ f ∂(volume.restrict (Set.Icc fMin fMax)),
        TStar f = (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
          S_eq_rat z_eq s₀ s₁).optimalTransmission μStar f) := by
  have hb_pos : ∀ i : Fin 2, 0 < (![table1RHPBound S_eq_rat z_eq s₀,
      table1RHPBound S_eq_rat z_eq s₁] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> simpa using ‹_›
  obtain ⟨μStar, hμ_nn, hμ_pos, hfeas, hcompl, hstat_cond⟩ :=
    BodeFanoProblem.theorem_1_pos_multiplier _ hfMin hb_pos
      (twoElement_xiBF_nonneg hs0 hs1)
      (twoElement_xiBF_integrableOn hs0 hs1 fMin fMax)
      hsnr_nn hsnr_int hpos hopt
  refine ⟨μStar, hμ_nn, hμ_pos, hfeas, hcompl, ?_⟩
  obtain ⟨i₀, hi₀⟩ := hμ_pos
  filter_upwards [hstat_cond] with f hstat_f
  refine hstat_f ?_
  have hxi_pos := twoElement_xiBF_pos hs0 hs1 f i₀
  have hterm : 0 < μStar i₀ *
      (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).xiBF i₀ f :=
    mul_pos hi₀ hxi_pos
  have hle : μStar i₀ *
      (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
        S_eq_rat z_eq s₀ s₁).xiBF i₀ f ≤
      ∑ i, μStar i *
        (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
          S_eq_rat z_eq s₀ s₁).xiBF i f :=
    Finset.single_le_sum (f := fun i ↦ μStar i *
        (twoElementChuBodeFanoProblem a c R Z₀ Z_R d dTxRx G θ eS n0 fMin fMax v
          S_eq_rat z_eq s₀ s₁).xiBF i f)
      (fun i _ ↦ mul_nonneg (hμ_nn i) (twoElement_xiBF_nonneg hs0 hs1 i f)) (Finset.mem_univ i₀)
  linarith

/-! ### Section 4: Joint-Satisfiability Non-Vacuity Witness -/

private theorem witness_snrIdeal_eq (f : ℝ) (hf : f ∈ Set.Icc (1 : ℝ) 2) :
    (singleChuBodeFanoProblem 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1 2).snrIdeal f =
      1 / (4 * (1 + (2 * Real.pi * f) ^ 2)) := by
  have hf_pos : 0 < f := lt_of_lt_of_le zero_lt_one hf.1
  set x : ℝ := 2 * Real.pi * f
  have hx_pos : 0 < x := by positivity
  set D : ℂ := ((1 - 2 * x ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * x : ℝ) : ℂ)
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [D, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, Complex.zero_im] at him
    linarith
  have hS_eq : chuScattering 1 1 (Complex.I * (2 * Real.pi * f)) = D⁻¹ := by
    rw [chuScattering_apply]; congr 1
    simp only [D, x, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow]
    ring_nf; rw [Complex.I_sq]; ring
  have hD_re : D.re = 1 - 2 * x ^ 2 := by
    simp only [D, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]; ring
  have hD_im : D.im = 2 * x := by
    simp only [D, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]; ring
  have hD_normSq : ‖D‖ ^ 2 = 1 + 4 * x ^ 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hD_re, hD_im]; ring
  have h1S_normSq : ‖1 - chuScattering 1 1 (Complex.I * (2 * Real.pi * f))‖ ^ 2 =
      4 * x ^ 2 * (x ^ 2 + 1) / (1 + 4 * x ^ 4) := by
    have hsub : 1 - D⁻¹ = (D - 1) / D := by field_simp [hD_ne]
    rw [hS_eq, hsub, norm_div, div_pow, hD_normSq]
    have hnum_eq : D - 1 = ((-2 * x ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * x : ℝ) : ℂ) := by
      simp only [D, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]; ring
    have hnum_re : (D - 1).re = -2 * x ^ 2 := by
      rw [hnum_eq]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]; ring
    have hnum_im : (D - 1).im = 2 * x := by
      rw [hnum_eq]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hnum_re, hnum_im]; congr 1; ring
  have hZre : (chuImpedance 1 1 1 (Complex.I * (2 * Real.pi * f))).re =
      x ^ 2 / (1 + x ^ 2) := by
    have h := chuImpedance_re_jw (a := 1) (c := 1) (R := 1) one_ne_zero one_ne_zero hf_pos.ne'
    simpa only [x, one_mul, mul_one, div_one] using h
  have hch_normSq : ‖chuSingleChannel 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 f‖ ^ 2 =
      x ^ 4 / ((1 + 4 * x ^ 4) * (1 + x ^ 2)) := by
    rw [chuSingleChannel_apply]
    have hden_norm : ‖(2 : ℂ) * Real.pi * f * 1‖ = x := by
      rw [show (2 : ℂ) * Real.pi * f * 1 = (x : ℂ) by simp [x, Complex.ofReal_mul],
        Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_div, Complex.ofReal_one, one_add_one_eq_two,
      Complex.norm_ofNat, norm_one, hden_norm, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, div_pow, div_pow, one_pow, mul_one, sq_abs, h1S_normSq, hZre]
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    have h1x4 : 1 + 4 * x ^ 4 ≠ 0 := by positivity
    field_simp [hx_pos.ne', h1x, h1x4]; ring
  have h1S_sub : 1 - ‖chuScattering 1 1 (Complex.I * (2 * Real.pi * f))‖ ^ 2 =
      4 * x ^ 4 / (1 + 4 * x ^ 4) := by
    have hS_sq : ‖chuScattering 1 1 (Complex.I * (2 * Real.pi * f))‖ ^ 2 = (1 + 4 * x ^ 4)⁻¹ := by
      simpa only [x, mul_one, div_one] using chuScattering_norm_sq_jw 1 1 f
    rw [hS_sq]
    have h1x4 : 1 + 4 * x ^ 4 ≠ 0 := by positivity
    field_simp [h1x4]; ring
  rw [singleChuBodeFanoProblem_snrIdeal, idealSNR_apply, hch_normSq, h1S_sub]
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  have h1x4 : 1 + 4 * x ^ 4 ≠ 0 := by positivity
  field_simp [hx_pos.ne', h1x, h1x4]

private theorem witness_measurable_snrIdeal :
    Measurable (singleChuBodeFanoProblem 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1 2).snrIdeal := by
  have hm_jw : Measurable fun f : ℝ ↦ Complex.I * (2 * (Real.pi : ℂ) * (f : ℂ)) :=
    measurable_const.mul (measurable_const.mul Complex.continuous_ofReal.measurable)
  have hm_S : Measurable fun f : ℝ ↦ chuScattering 1 1 (Complex.I * (2 * Real.pi * f)) := by
    rw [chuScattering_def]
    exact ((((hm_jw.pow_const 2).const_mul 2).mul measurable_const).add
      ((hm_jw.const_mul 2).mul measurable_const) |>.add measurable_const).inv
  have hm_Zre : Measurable fun f : ℝ ↦
      (chuImpedance 1 1 1 (Complex.I * (2 * Real.pi * f))).re := by
    rw [chuImpedance_def]
    exact Complex.measurable_re.comp
      ((measurable_const.div (hm_jw.mul measurable_const)).add
        (measurable_const.div (measurable_const.add (hm_jw.mul measurable_const).inv)))
  have hm_ch : Measurable (chuSingleChannel 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1) := by
    rw [chuSingleChannel_def]
    have h1 : Measurable fun f : ℝ ↦
        (1 - chuScattering 1 1 (Complex.I * (2 * Real.pi * f))) / ((1 : ℂ) + (1 : ℂ)) :=
      (measurable_const.sub hm_S).div measurable_const
    have h2 : Measurable fun f : ℝ ↦
        ((1 : ℝ) : ℂ) / (2 * Real.pi * (f : ℂ) * ((1 : ℝ) : ℂ)) :=
      measurable_const.div
        ((Complex.continuous_ofReal.measurable.const_mul (2 * (Real.pi : ℂ))).mul measurable_const)
    exact ((h1.mul h2).mul measurable_const).mul (Complex.measurable_ofReal.comp hm_Zre)
  rw [singleChuBodeFanoProblem_snrIdeal_def]
  simp only [idealSNR_def]
  exact ((hm_ch.norm.pow_const 2).div
    (measurable_const.sub (hm_S.norm.pow_const 2))).mul measurable_const

private theorem witness_chuXi1_ge {f : ℝ} (hf : f ∈ Set.Icc (1 : ℝ) 2) :
    1 / (8 * Real.pi ^ 2) ≤ chuXi1 f := by
  rw [chuXi1_apply]
  have hpi := Real.pi_pos
  have hf_pos : 0 < f := by linarith [hf.1]
  have hf2 : f ^ 2 ≤ 4 := by nlinarith [hf.1, hf.2]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_pos_of_pos hpi])

private theorem witness_log_waterfilling_le {S M₀ M : ℝ} (hM₀ : 0 < M₀) (hM : M₀ ≤ M) :
    Real.log (1 / (1 - waterfillingCoeff S M)) ≤ Real.log (1 + 1 / (Real.log 2 * M₀)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hMpos : 0 < M := lt_of_lt_of_le hM₀ hM
  have hlt1 : waterfillingCoeff S M < 1 := waterfillingCoeff_lt_one hMpos
  have hden : 0 < 1 + Real.log 2 * M := by positivity
  have h1sub : Real.log 2 * M / (1 + Real.log 2 * M) ≤ 1 - waterfillingCoeff S M := by
    by_cases hS : S ≤ 0
    · rw [waterfillingCoeff_of_nonpos hS, sub_zero, div_le_one hden]; linarith
    · have hSpos : 0 < S := lt_of_not_ge hS
      rw [waterfillingCoeff_of_pos hSpos]
      by_cases hnum : (1 - Real.log 2 * M / S) / (1 + Real.log 2 * M) ≤ 0
      · rw [max_eq_left hnum, sub_zero, div_le_one hden]; linarith
      · push Not at hnum
        rw [max_eq_right hnum.le, one_sub_div hden.ne']
        refine div_le_div_of_nonneg_right ?_ hden.le
        have : 0 ≤ Real.log 2 * M / S := by positivity
        linarith
  have hinv_le : 1 / (1 - waterfillingCoeff S M) ≤ 1 + 1 / (Real.log 2 * M₀) := by
    have h1 : 1 / (1 - waterfillingCoeff S M) ≤ (1 + Real.log 2 * M) / (Real.log 2 * M) := by
      rw [one_div_le (sub_pos.mpr hlt1) (by positivity), one_div_div]; exact h1sub
    have h2 : (1 + Real.log 2 * M) / (Real.log 2 * M) = 1 + 1 / (Real.log 2 * M) := by
      have hm0 : Real.log 2 * M ≠ 0 := by positivity
      field_simp [hm0]; ring
    have h3 : 1 + 1 / (Real.log 2 * M) ≤ 1 + 1 / (Real.log 2 * M₀) :=
      add_le_add_right (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hM hlog2.le)) 1
    exact h1.trans (h2 ▸ h3)
  exact Real.log_le_log (one_div_pos.mpr (sub_pos.mpr hlt1)) hinv_le

private theorem witness_admissible (μ : ℝ) (hμ : 0 < μ) :
    (singleChuBodeFanoProblem 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1 2).optimalTransmission
        ![μ, 0] ∈
      (singleChuBodeFanoProblem 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1 2).admissibleSet := by
  let P := singleChuBodeFanoProblem 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1 2
  have hm_S := witness_measurable_snrIdeal
  have hm_xi0 : Measurable (P.xiBF 0) := by
    simp only [P, singleChuBodeFanoProblem_xiBF, Matrix.cons_val_zero, chuXi1_def]
    exact measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))
  have hm_xi1 : Measurable (P.xiBF 1) := by
    simp only [P, singleChuBodeFanoProblem_xiBF, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      chuXi2_def]
    exact measurable_const.div (measurable_const.mul (measurable_id.pow_const 4))
  have hm_M : Measurable fun f : ℝ ↦ ∑ i : Fin 2, ![μ, 0] i * P.xiBF i f := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero]
    exact hm_xi0.const_mul μ
  have hm_wf : Measurable fun f ↦
      waterfillingCoeff (P.snrIdeal f) (∑ i : Fin 2, ![μ, 0] i * P.xiBF i f) := by
    simp only [waterfillingCoeff_def]
    exact Measurable.ite (hm_S measurableSet_Iic) measurable_const
      (measurable_const.max ((measurable_const.sub ((hm_M.const_mul _).div hm_S)).div
        (measurable_const.add (hm_M.const_mul _))))
  have hm_T : Measurable (P.optimalTransmission ![μ, 0]) := by
    have h_eq : P.optimalTransmission ![μ, 0] = fun f ↦
        if f ∈ Set.Icc (1 : ℝ) 2 then
          waterfillingCoeff (P.snrIdeal f) (∑ i : Fin 2, ![μ, 0] i * P.xiBF i f)
        else 0 := funext fun f ↦ P.optimalTransmission_def ![μ, 0] f
    rw [h_eq]
    exact Measurable.ite measurableSet_Icc hm_wf measurable_const
  refine P.mem_admissibleSet_iff.mpr ⟨hm_T, fun f ↦ P.optimalTransmission_nonneg _ _,
    fun f ↦ ?_, fun f hf ↦ P.optimalTransmission_of_notMem hf, fun i ↦ ?_⟩
  · by_cases hf : f ∈ Set.Icc P.fMin P.fMax
    · rw [P.optimalTransmission_of_mem hf]
      have hf12 : f ∈ Set.Icc (1 : ℝ) 2 := hf
      have hf0 : f ≠ 0 := (lt_of_lt_of_le zero_lt_one hf12.1).ne'
      refine waterfillingCoeff_lt_one ?_
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, P, singleChuBodeFanoProblem_xiBF]
      exact mul_pos hμ (chuXi1_pos hf0)
    · rw [P.optimalTransmission_of_notMem hf]; exact zero_lt_one
  · have hpi := Real.pi_pos
    have hm_min : 0 < μ * (1 / (8 * Real.pi ^ 2)) := by positivity
    let C : ℝ := Real.log (1 + 1 / (Real.log 2 * (μ * (1 / (8 * Real.pi ^ 2)))))
    let g : ℝ → ℝ := fun f ↦ P.xiBF i f * Real.log (1 / (1 - P.optimalTransmission ![μ, 0] f))
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := by
      have hm_xi : Measurable (P.xiBF i) := by fin_cases i <;> assumption
      exact (hm_xi.mul (Real.measurable_log.comp
        (measurable_const.div (measurable_const.sub hm_T)))).aestronglyMeasurable
    have hdom_int : IntegrableOn
        (Set.Icc (1 : ℝ) 2 |>.indicator fun f ↦ C * P.xiBF i f) (Set.Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
        Measure.restrict_restrict measurableSet_Icc, inter_comm]
      have hint_xi : IntegrableOn (fun f ↦ C * P.xiBF i f) (Set.Icc (1 : ℝ) 2) :=
        (singleChu_xiBF_integrableOn (fMax := 2) zero_lt_one i).const_mul C
      exact hint_xi.mono_set inter_subset_right
    refine hdom_int.mono' hg_meas ?_
    filter_upwards with f
    by_cases hf : f ∈ Set.Icc (1 : ℝ) 2
    · have hf12 : f ∈ Set.Icc P.fMin P.fMax := hf
      have hM_ge : μ * (1 / (8 * Real.pi ^ 2)) ≤ ∑ i : Fin 2, ![μ, 0] i * P.xiBF i f := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, zero_mul, add_zero, P, singleChuBodeFanoProblem_xiBF]
        exact mul_le_mul_of_nonneg_left (witness_chuXi1_ge hf) hμ.le
      have hM_pos : 0 < ∑ i : Fin 2, ![μ, 0] i * P.xiBF i f := lt_of_lt_of_le hm_min hM_ge
      have hT_lt1 : P.optimalTransmission ![μ, 0] f < 1 := by
        rw [P.optimalTransmission_of_mem hf12]; exact waterfillingCoeff_lt_one hM_pos
      have hlog_nn : 0 ≤ Real.log (1 / (1 - P.optimalTransmission ![μ, 0] f)) :=
        Real.log_nonneg (one_le_one_div (sub_pos.mpr hT_lt1)
          (by linarith [P.optimalTransmission_nonneg ![μ, 0] f]))
      have hbound : Real.log (1 / (1 - P.optimalTransmission ![μ, 0] f)) ≤ C := by
        rw [P.optimalTransmission_of_mem hf12]
        exact witness_log_waterfilling_le hm_min hM_ge
      have hxi_nn : 0 ≤ P.xiBF i f := singleChu_xiBF_nonneg i f
      rw [Real.norm_of_nonneg (mul_nonneg hxi_nn hlog_nn), Set.indicator_of_mem hf]
      calc g f ≤ P.xiBF i f * C := mul_le_mul_of_nonneg_left hbound hxi_nn
        _ = C * P.xiBF i f := mul_comm _ _
    · have h0 : P.optimalTransmission ![μ, 0] f = 0 := P.optimalTransmission_of_notMem hf
      rw [h0, Set.indicator_of_notMem hf]
      simp only [sub_zero, div_one, Real.log_one, mul_zero, norm_zero, le_rfl]

private theorem witness_continuousOn_constraint (μLo μHi : ℝ) (hLo : 0 < μLo) :
    let P := singleChuBodeFanoProblem 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1 2
    ContinuousOn
      (fun μ ↦ P.bodeFanoConstraint (P.optimalTransmission ![μ, 0]) 0)
      (Set.Icc μLo μHi) := by
  intro P
  have hm_S := witness_measurable_snrIdeal
  have hm_xi0 : Measurable (P.xiBF 0) := by
    simp only [P, singleChuBodeFanoProblem_xiBF, Matrix.cons_val_zero, chuXi1_def]
    exact measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))
  let F : ℝ → ℝ → ℝ := fun μ f ↦
    chuXi1 f * Real.log (1 / (1 - waterfillingCoeff (P.snrIdeal f) (μ * chuXi1 f)))
  have hpi := Real.pi_pos
  have hm_min : 0 < μLo * (1 / (8 * Real.pi ^ 2)) := by positivity
  let C : ℝ := Real.log (1 + 1 / (Real.log 2 * (μLo * (1 / (8 * Real.pi ^ 2)))))
  have hcont_int : ContinuousOn (fun μ ↦ ∫ f in Set.Icc (1 : ℝ) 2, F μ f) (Set.Icc μLo μHi) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun f ↦ C * chuXi1 f) (fun μ _ ↦ ?_) (fun μ hμ ↦ ?_)
      ((integrableOn_chuXi1 zero_lt_one).const_mul C) ?_
    · have hm_wf : Measurable fun f ↦ waterfillingCoeff (P.snrIdeal f) (μ * chuXi1 f) := by
        simp only [waterfillingCoeff_def]
        exact Measurable.ite (hm_S measurableSet_Iic) measurable_const
          (measurable_const.max ((measurable_const.sub
            (((hm_xi0.const_mul μ).const_mul _).div hm_S)).div
            (measurable_const.add ((hm_xi0.const_mul μ).const_mul _))))
      exact (hm_xi0.mul (Real.measurable_log.comp
        (measurable_const.div (measurable_const.sub hm_wf)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with f hf
      have hμ_pos : 0 < μ := lt_of_lt_of_le hLo hμ.1
      have hM_ge : μLo * (1 / (8 * Real.pi ^ 2)) ≤ μ * chuXi1 f :=
        mul_le_mul hμ.1 (witness_chuXi1_ge hf) (by positivity) hμ_pos.le
      have hM_pos : 0 < μ * chuXi1 f := lt_of_lt_of_le hm_min hM_ge
      have hwf_lt1 : waterfillingCoeff (P.snrIdeal f) (μ * chuXi1 f) < 1 :=
        waterfillingCoeff_lt_one hM_pos
      have hlog_nn : 0 ≤ Real.log (1 / (1 - waterfillingCoeff (P.snrIdeal f) (μ * chuXi1 f))) :=
        Real.log_nonneg (one_le_one_div (sub_pos.mpr hwf_lt1)
          (by linarith [waterfillingCoeff_nonneg (P.snrIdeal f) (μ * chuXi1 f)]))
      rw [Real.norm_of_nonneg (mul_nonneg (chuXi1_nonneg f) hlog_nn)]
      calc F μ f ≤ chuXi1 f * C :=
            mul_le_mul_of_nonneg_left (witness_log_waterfilling_le hm_min hM_ge) (chuXi1_nonneg f)
        _ = C * chuXi1 f := mul_comm _ _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with f hf
      have hS_pos : 0 < P.snrIdeal f := by rw [witness_snrIdeal_eq f hf]; positivity
      have hwf_cont : ContinuousOn
          (fun μ ↦ waterfillingCoeff (P.snrIdeal f) (μ * chuXi1 f)) (Set.Icc μLo μHi) := by
        have h_eq : EqOn (fun μ ↦ waterfillingCoeff (P.snrIdeal f) (μ * chuXi1 f))
            (fun μ ↦ max 0 ((1 - Real.log 2 * (μ * chuXi1 f) / P.snrIdeal f) /
              (1 + Real.log 2 * (μ * chuXi1 f)))) (Set.Icc μLo μHi) :=
          fun μ _ ↦ waterfillingCoeff_of_pos hS_pos
        refine ContinuousOn.congr ?_ h_eq
        refine (continuous_const.max continuous_id).comp_continuousOn
          ((continuousOn_const.sub (by fun_prop)).div (by fun_prop) fun μ hμ ↦ ?_)
        have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
        have hμ_nn : 0 ≤ μ := hLo.le.trans hμ.1
        have hxi_nn : 0 ≤ chuXi1 f := chuXi1_nonneg f
        positivity
      refine continuousOn_const.mul (ContinuousOn.log ?_ fun μ hμ ↦ ?_)
      · refine continuousOn_const.div (continuousOn_const.sub hwf_cont) fun μ hμ ↦ ?_
        have hM_pos : 0 < μ * chuXi1 f :=
          mul_pos (lt_of_lt_of_le hLo hμ.1) (chuXi1_pos (lt_of_lt_of_le zero_lt_one hf.1).ne')
        exact (sub_pos.mpr (waterfillingCoeff_lt_one hM_pos)).ne'
      · have hM_pos : 0 < μ * chuXi1 f :=
          mul_pos (lt_of_lt_of_le hLo hμ.1) (chuXi1_pos (lt_of_lt_of_le zero_lt_one hf.1).ne')
        exact (one_div_pos.mpr (sub_pos.mpr (waterfillingCoeff_lt_one hM_pos))).ne'
  have hcongr : EqOn (fun μ ↦ P.bodeFanoConstraint (P.optimalTransmission ![μ, 0]) 0)
      (fun μ ↦ (∫ f in Set.Icc (1 : ℝ) 2, F μ f) - P.bBF 0) (Set.Icc μLo μHi) := by
    intro μ hμ; dsimp only
    rw [BodeFanoProblem.bodeFanoConstraint_def,
      P.bodeFanoIntegral_eq_Icc (by simp [P]) (witness_admissible μ (lt_of_lt_of_le hLo hμ.1)) 0]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun f hf ↦ ?_
    have hf12 : f ∈ Set.Icc P.fMin P.fMax := hf
    simp [F, P.optimalTransmission_of_mem hf12, P, Fin.sum_univ_two]
  exact (hcont_int.sub continuousOn_const).congr hcongr

/-- Joint-satisfiability non-vacuity witness for the single Chu antenna Bode-Fano optimization
problem at unit parameters (`a = c = R = Z₀ = Z_R = dTxRx = G = eS = n0 = 1`, `[fMin, fMax] =
[1, 2]`): exhibits an explicit Lagrange multiplier pair `μStar = ![μ₀, 0]` (`0 < μ₀`) and
waterfilling optimal transmission `TStar = P.optimalTransmission μStar` simultaneously satisfying
all KKT necessity, KKT sufficiency, strict-multiplier, box-car feasibility, and standing
problem regularity hypotheses. -/
theorem singleChu_joint_nonvacuity_witness :
    let P := singleChuBodeFanoProblem 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 1 2
    ∃ μStar : Fin 2 → ℝ, ∃ TStar : ℝ → ℝ,
      TStar = P.optimalTransmission μStar ∧ TStar ∈ P.admissibleSet ∧
      (∀ i, 0 ≤ μStar i) ∧ (∃ i, 0 < μStar i) ∧
      (∀ i, P.bodeFanoConstraint TStar i ≤ 0) ∧
      (∀ i, μStar i * P.bodeFanoConstraint TStar i = 0) ∧
      (∀ᵐ f ∂(volume.restrict (Set.Icc P.fMin P.fMax)),
        TStar f = P.optimalTransmission μStar f) ∧
      P.IsOptimal TStar ∧
      P.IsFeasible P.boxCarTransmission ∧ 0 ≤ P.boxCarCoeff ∧ P.boxCarCoeff < 1 ∧
      0 ≤ P.fMin ∧ (∀ i, 0 < P.bBF i) ∧ (∀ i f, 0 ≤ P.xiBF i f) ∧
      (∀ i, IntegrableOn (P.xiBF i) (Set.Icc P.fMin P.fMax)) ∧
      (∀ f ∈ Set.Icc P.fMin P.fMax, 0 < P.snrIdeal f) ∧
      IntegrableOn (fun f ↦ Real.logb 2 (1 + P.snrIdeal f)) (Set.Icc P.fMin P.fMax) ∧
      (∃ i₀ : Fin 2, 0 < ∫ f in Set.Icc P.fMin P.fMax,
        if 0 < P.snrIdeal f then P.xiBF i₀ f else 0) := by
  intro P
  let μLo : ℝ := Real.exp (-140)
  let μHi : ℝ := 1000
  have hLo_pos : 0 < μLo := Real.exp_pos _
  have hexp134_gt : (2 : ℝ) < Real.exp 134 := by linarith [Real.add_one_le_exp (134 : ℝ)]
  have hexp6_gt : (64 : ℝ) < Real.exp 6 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h6 : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    rw [← Real.exp_nat_mul] at h6; norm_num at h6; exact h6
  have hLo_lt_one : μLo < 1 := by
    rw [show μLo = Real.exp (-140) from rfl, Real.exp_lt_one_iff]; norm_num
  have hLoHi : μLo ≤ μHi := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.add_one_lt_exp one_ne_zero]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_hi : P.bodeFanoConstraint (P.optimalTransmission ![μHi, 0]) 0 ≤ 0 := by
    have hT0 : ∀ f ∈ Set.Icc (1 : ℝ) 2, P.optimalTransmission ![μHi, 0] f = 0 := by
      intro f hf
      have hf12 : f ∈ Set.Icc P.fMin P.fMax := hf
      rw [P.optimalTransmission_of_mem hf12]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, P, singleChuBodeFanoProblem_xiBF]
      rw [waterfillingCoeff_eq_zero_iff (mul_nonneg (by positivity) (chuXi1_nonneg f)),
        witness_snrIdeal_eq f hf]
      have hS_le : 1 / (4 * (1 + (2 * Real.pi * f) ^ 2)) ≤ (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by nlinarith [sq_nonneg (2 * Real.pi * f)])
      have hxi_lb : 1 / (8 * (4 : ℝ) ^ 2) ≤ chuXi1 f := by
        rw [chuXi1_apply]
        have hpi_lt := Real.pi_lt_four; have hpi_pos := Real.pi_pos
        have hf_pos : 0 < f := by linarith [hf.1]
        have hf2 : f ^ 2 ≤ 4 := by nlinarith [hf.1, hf.2]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_pos_of_pos hpi_pos])
      have h1 : (1 / 2 : ℝ) * (μHi * (1 / (8 * 4 ^ 2))) ≤ Real.log 2 * (μHi * chuXi1 f) :=
        mul_le_mul hlog2_gt.le (mul_le_mul_of_nonneg_left hxi_lb (by positivity))
          (by positivity) (by positivity)
      linarith
    rw [BodeFanoProblem.bodeFanoConstraint_def,
      P.bodeFanoIntegral_eq_Icc (by simp [P]) (witness_admissible μHi (by positivity)) 0]
    have hint0 : ∫ f in Set.Icc P.fMin P.fMax,
        P.xiBF 0 f * Real.log (1 / (1 - P.optimalTransmission ![μHi, 0] f)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun f hf ↦ ?_
      have hf12 : f ∈ Set.Icc (1 : ℝ) 2 := hf
      rw [hT0 f hf12]; simp
    rw [hint0, zero_sub, neg_nonpos]
    simp only [P, singleChuBodeFanoProblem_bBF, Matrix.cons_val_zero, chuB1_apply]; norm_num
  have h_lo : 0 ≤ P.bodeFanoConstraint (P.optimalTransmission ![μLo, 0]) 0 := by
    have h_alg (b c : ℝ) (hb : 0 ≤ b) (hc : 0 < c) :
        1 - (1 - b / c) / (1 + b) = b * (1 + 1 / c) / (1 + b) := by
      field_simp [hc.ne', (by linarith : 1 + b ≠ 0)]; ring
    have hlog_lb : ∀ f ∈ Set.Icc (1 : ℝ) 2,
        134 ≤ Real.log (1 / (1 - P.optimalTransmission ![μLo, 0] f)) := by
      intro f hf
      have hf12 : f ∈ Set.Icc P.fMin P.fMax := hf
      have hxi1_nn : 0 ≤ chuXi1 f := chuXi1_nonneg f
      rw [P.optimalTransmission_of_mem hf12]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, P, singleChuBodeFanoProblem_xiBF]
      have hS_lb : (1 / 1100 : ℝ) < P.snrIdeal f := by
        rw [witness_snrIdeal_eq f hf]
        have hpi_lt := Real.pi_lt_four; have hpi_pos := Real.pi_pos
        have hf_pos : 0 < f := by linarith [hf.1]
        have hx_pos : 0 < 2 * Real.pi * f := by positivity
        have hx_lt : 2 * Real.pi * f < 16 := by nlinarith [hf.2]
        have hx2_lt : (2 * Real.pi * f) ^ 2 < 256 := by nlinarith [hx_lt, hx_pos]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hS_pos : 0 < P.snrIdeal f := lt_trans (by positivity) hS_lb
      have hxi_ub : chuXi1 f ≤ (1 / 18 : ℝ) := by
        rw [chuXi1_apply]
        have hpi_gt := Real.pi_gt_three; have hpi_pos := Real.pi_pos
        have hf2 : 1 ≤ f ^ 2 := by nlinarith [hf.1]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_pos_of_pos hpi_pos])
      have hM_ub : μLo * chuXi1 f ≤ μLo * (1 / 18 : ℝ) :=
        mul_le_mul_of_nonneg_left hxi_ub hLo_pos.le
      have hμ64 : μLo * 64 < Real.exp (-134) := by
        calc μLo * 64 < Real.exp (-140) * Real.exp 6 := mul_lt_mul_of_pos_left hexp6_gt hLo_pos
          _ = Real.exp (-134) := by rw [← Real.exp_add]; norm_num
      have hexp_half : Real.exp (-134) < 1 / 2 := by
        rw [Real.exp_neg]
        calc (Real.exp 134)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) hexp134_gt
          _ = 1 / 2 := inv_eq_one_div 2
      have hratio_lt : Real.log 2 * (μLo * chuXi1 f) / P.snrIdeal f < 1 / 2 := by
        have hnum_le : Real.log 2 * (μLo * chuXi1 f) ≤ μLo * (1 / 18 : ℝ) := by
          have := mul_le_mul hlog2_lt.le hM_ub (by positivity) zero_le_one; linarith
        have hdiv_le : Real.log 2 * (μLo * chuXi1 f) / P.snrIdeal f ≤
            (μLo * (1 / 18 : ℝ)) / (1 / 1100 : ℝ) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hS_lb.le
        have h64 : (μLo * (1 / 18 : ℝ)) / (1 / 1100 : ℝ) ≤ μLo * 64 := by linarith
        linarith
      rw [waterfillingCoeff_of_pos hS_pos,
        max_eq_right (div_nonneg (by linarith) (by positivity))]
      have hM_nn : 0 ≤ Real.log 2 * (μLo * chuXi1 f) := by positivity
      have hden_pos : 0 < 1 + Real.log 2 * (μLo * chuXi1 f) := by linarith
      have h1_sub_le : 1 - (1 - Real.log 2 * (μLo * chuXi1 f) / P.snrIdeal f) /
            (1 + Real.log 2 * (μLo * chuXi1 f)) ≤ Real.exp (-134) := by
        rw [h_alg _ _ hM_nn hS_pos]
        have hinv_S : 1 + 1 / P.snrIdeal f < 1101 := by
          have : 1 / P.snrIdeal f < 1100 := (div_lt_iff₀ hS_pos).mpr (by linarith)
          linarith
        have hnum_le : Real.log 2 * (μLo * chuXi1 f) * (1 + 1 / P.snrIdeal f) ≤
            (1 * (μLo * (1 / 18 : ℝ))) * 1101 :=
          mul_le_mul (mul_le_mul hlog2_lt.le hM_ub (by positivity) zero_le_one)
            hinv_S.le (by positivity) (by positivity)
        have hquot_le : Real.log 2 * (μLo * chuXi1 f) * (1 + 1 / P.snrIdeal f) /
              (1 + Real.log 2 * (μLo * chuXi1 f)) ≤
            Real.log 2 * (μLo * chuXi1 f) * (1 + 1 / P.snrIdeal f) :=
          div_le_self (by positivity) (by linarith)
        have h1101 : (1 * (μLo * (1 / 18 : ℝ))) * 1101 ≤ μLo * 64 := by linarith
        linarith
      have h1_sub_pos : 0 < 1 - (1 - Real.log 2 * (μLo * chuXi1 f) / P.snrIdeal f) /
            (1 + Real.log 2 * (μLo * chuXi1 f)) := by
        rw [sub_pos, div_lt_one hden_pos]
        have : 0 < Real.log 2 * (μLo * chuXi1 f) / P.snrIdeal f :=
          div_pos (mul_pos hlog2_pos
            (mul_pos hLo_pos (chuXi1_pos (lt_of_lt_of_le zero_lt_one hf.1).ne'))) hS_pos
        linarith
      have hinv_ge : Real.exp 134 ≤
          1 / (1 - (1 - Real.log 2 * (μLo * chuXi1 f) / P.snrIdeal f) /
            (1 + Real.log 2 * (μLo * chuXi1 f))) := by
        rw [show Real.exp 134 = 1 / Real.exp (-134) by rw [Real.exp_neg, one_div, inv_inv]]
        exact one_div_le_one_div_of_le h1_sub_pos h1_sub_le
      calc (134 : ℝ) = Real.log (Real.exp 134) := (Real.log_exp 134).symm
        _ ≤ Real.log _ := Real.log_le_log (Real.exp_pos 134) hinv_ge
    rw [BodeFanoProblem.bodeFanoConstraint_def,
      P.bodeFanoIntegral_eq_Icc (by simp [P]) (witness_admissible μLo hLo_pos) 0]
    have hadm_lo := P.mem_admissibleSet_iff.mp (witness_admissible μLo hLo_pos)
    have hint_lo : IntegrableOn (fun f ↦
        P.xiBF 0 f * Real.log (1 / (1 - P.optimalTransmission ![μLo, 0] f)))
        (Set.Icc P.fMin P.fMax) := by
      rw [IntegrableOn, ← P.restrict_Ioi_inter_Icc_eq (by simp [P])]
      exact (hadm_lo.2.2.2.2 0).mono_set inter_subset_left
    have hmono_int : ∫ f in Set.Icc (1 : ℝ) 2, (134 : ℝ) * chuXi1 f ≤
        ∫ f in Set.Icc (1 : ℝ) 2,
          P.xiBF 0 f * Real.log (1 / (1 - P.optimalTransmission ![μLo, 0] f)) := by
      refine setIntegral_mono_on ((integrableOn_chuXi1 zero_lt_one).const_mul 134)
        hint_lo measurableSet_Icc fun f hf ↦ ?_
      calc (134 : ℝ) * chuXi1 f = chuXi1 f * 134 := mul_comm _ _
        _ ≤ P.xiBF 0 f * Real.log (1 / (1 - P.optimalTransmission ![μLo, 0] f)) :=
          mul_le_mul_of_nonneg_left (hlog_lb f hf) (chuXi1_nonneg f)
    have hxi_int_lb : (1 / 64 : ℝ) < ∫ f in Set.Icc (1 : ℝ) 2, chuXi1 f := by
      rw [integral_chuXi1 zero_lt_one (by norm_num)]
      have hpi_lt := Real.pi_lt_four; have hpi_pos := Real.pi_pos
      have h4pi : 4 * Real.pi ^ 2 < 64 := by nlinarith
      rw [show (1 / (2 * Real.pi ^ 2)) * (1 / 1 - 1 / 2) = 1 / (4 * Real.pi ^ 2) by ring]
      exact one_div_lt_one_div_of_lt (by positivity) h4pi
    have hconst_int : ∫ f in Set.Icc (1 : ℝ) 2, (134 : ℝ) * chuXi1 f =
        134 * ∫ f in Set.Icc (1 : ℝ) 2, chuXi1 f := integral_const_mul 134 chuXi1
    have hb0_val : P.bBF 0 = 2 := by
      simp only [P, singleChuBodeFanoProblem_bBF, Matrix.cons_val_zero, chuB1_apply]; norm_num
    rw [hb0_val]
    have h134 : (2 : ℝ) < 134 * ∫ f in Set.Icc (1 : ℝ) 2, chuXi1 f := by linarith
    have h_fmin : P.fMin = 1 := rfl
    have h_fmax : P.fMax = 2 := rfl
    rw [h_fmin, h_fmax]; linarith [hmono_int, hconst_int]
  have hcont := witness_continuousOn_constraint μLo μHi hLo_pos
  have hmem0 : (0 : ℝ) ∈ Set.Icc
      (P.bodeFanoConstraint (P.optimalTransmission ![μHi, 0]) 0)
      (P.bodeFanoConstraint (P.optimalTransmission ![μLo, 0]) 0) := ⟨h_hi, h_lo⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := intermediate_value_Icc' hLoHi hcont hmem0
  dsimp only at hμ₀_eq
  have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le hLo_pos hμ₀_mem.1
  let μStar : Fin 2 → ℝ := ![μ₀, 0]
  let TStar : ℝ → ℝ := P.optimalTransmission μStar
  have hT_adm : TStar ∈ P.admissibleSet := witness_admissible μ₀ hμ₀_pos
  have hT_u := P.mem_admissibleSet_iff.mp hT_adm
  have hfeas0 : P.bodeFanoConstraint TStar 0 ≤ 0 := hμ₀_eq.le
  have hfeas1 : P.bodeFanoConstraint TStar 1 ≤ 0 := by
    have h_fmin : P.fMin = 1 := rfl
    have h_fmax : P.fMax = 2 := rfl
    have hxi2_le : ∀ f ∈ Set.Icc (1 : ℝ) 2, chuXi2 f ≤ chuXi1 f / (4 * Real.pi ^ 2) := by
      intro f hf; rw [chuXi2_apply, chuXi1_apply]
      have hpi_pos := Real.pi_pos; have hf0 : f ≠ 0 := (lt_of_lt_of_le zero_lt_one hf.1).ne'
      have hf2 : 1 ≤ f ^ 2 := by nlinarith [hf.1]
      rw [show (1 / (2 * Real.pi ^ 2 * f ^ 2)) / (4 * Real.pi ^ 2) =
          1 / (8 * Real.pi ^ 4 * f ^ 2) by field_simp [Real.pi_ne_zero, hf0]; ring]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hpow : f ^ 4 = f ^ 2 * f ^ 2 := by ring
      have hle : f ^ 2 ≤ f ^ 2 * f ^ 2 := le_mul_of_one_le_right (sq_nonneg f) hf2
      rw [hpow]; exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hi0 : IntegrableOn (fun f ↦ P.xiBF 0 f * Real.log (1 / (1 - TStar f)))
        (Set.Icc (1 : ℝ) 2) := by
      rw [IntegrableOn, ← h_fmin, ← h_fmax, ← P.restrict_Ioi_inter_Icc_eq (by simp [P])]
      exact (hT_u.2.2.2.2 0).mono_set inter_subset_left
    have hi1 : IntegrableOn (fun f ↦ P.xiBF 1 f * Real.log (1 / (1 - TStar f)))
        (Set.Icc (1 : ℝ) 2) := by
      rw [IntegrableOn, ← h_fmin, ← h_fmax, ← P.restrict_Ioi_inter_Icc_eq (by simp [P])]
      exact (hT_u.2.2.2.2 1).mono_set inter_subset_left
    have hint_le : P.bodeFanoIntegral TStar 1 ≤ P.bodeFanoIntegral TStar 0 / (4 * Real.pi ^ 2) := by
      rw [P.bodeFanoIntegral_eq_Icc (by simp [P]) hT_adm 1,
        P.bodeFanoIntegral_eq_Icc (by simp [P]) hT_adm 0,
        h_fmin, h_fmax, div_eq_inv_mul, ← integral_const_mul]
      refine setIntegral_mono_on hi1 (hi0.const_mul (4 * Real.pi ^ 2)⁻¹) measurableSet_Icc
        fun f hf ↦ ?_
      have hlog_nn : 0 ≤ Real.log (1 / (1 - TStar f)) :=
        Real.log_nonneg (one_le_one_div (sub_pos.mpr (hT_u.2.2.1 f)) (by linarith [hT_u.2.1 f]))
      simp only [P, singleChuBodeFanoProblem_xiBF, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc chuXi2 f * Real.log (1 / (1 - TStar f))
          ≤ (chuXi1 f / (4 * Real.pi ^ 2)) * Real.log (1 / (1 - TStar f)) :=
            mul_le_mul_of_nonneg_right (hxi2_le f hf) hlog_nn
        _ = (4 * Real.pi ^ 2)⁻¹ * (chuXi1 f * Real.log (1 / (1 - TStar f))) := by ring
    have hbf0 : P.bodeFanoIntegral TStar 0 = 2 := by
      have hb0_val : P.bBF 0 = 2 := by
        simp only [P, singleChuBodeFanoProblem_bBF, Matrix.cons_val_zero, chuB1_apply]; norm_num
      rw [BodeFanoProblem.bodeFanoConstraint_def] at hμ₀_eq; linarith
    have hbf1_lt : P.bodeFanoIntegral TStar 1 < 4 / 3 := by
      have h1 : P.bodeFanoIntegral TStar 0 / (4 * Real.pi ^ 2) = 1 / (2 * Real.pi ^ 2) := by
        rw [hbf0]; ring
      have hpi_gt := Real.pi_gt_three
      have h2pi2 : 18 < 2 * Real.pi ^ 2 := by nlinarith
      have hlt18 : 1 / (2 * Real.pi ^ 2) < (1 / 18 : ℝ) :=
        one_div_lt_one_div_of_lt (by norm_num) h2pi2
      linarith
    have hb1_val : P.bBF 1 = 4 / 3 := by
      simp only [P, singleChuBodeFanoProblem_bBF, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, chuB2_apply]; norm_num
    rw [BodeFanoProblem.bodeFanoConstraint_def, hb1_val]; linarith
  have hfeas : ∀ i : Fin 2, P.bodeFanoConstraint TStar i ≤ 0 :=
    Fin.forall_fin_two.mpr ⟨hfeas0, hfeas1⟩
  have hcompl : ∀ i : Fin 2, μStar i * P.bodeFanoConstraint TStar i = 0 :=
    Fin.forall_fin_two.mpr ⟨(by simpa [μStar, TStar] using Or.inr hμ₀_eq), by simp [μStar]⟩
  have hZ : ∀ f ∈ Set.Icc (1 : ℝ) 2, (1 : ℂ) + 1 ≠ 0 := fun _ _ ↦ by norm_num
  have hZ_cont : ContinuousOn (fun _ : ℝ ↦ (1 : ℂ) + 1) (Set.Icc (1 : ℝ) 2) := continuousOn_const
  have hsnr_pos := singleChu_snrIdeal_pos (fun _ ↦ 1) (fun _ ↦ 1) zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one one_ne_zero one_ne_zero hZ
  have hsnr_int := singleChu_integrableOn_logb_snrIdeal (R := 1) (G := 1) (fun _ ↦ 1) (fun _ ↦ 1)
    zero_lt_one zero_lt_one zero_le_one zero_lt_one zero_lt_one one_ne_zero hZ hZ_cont
  have hpos := singleChu_overlap_pos (fun _ ↦ 1) (fun _ ↦ 1) zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one (by norm_num) one_ne_zero one_ne_zero hZ
  have hμ_nn : ∀ i : Fin 2, 0 ≤ μStar i := Fin.forall_fin_two.mpr ⟨hμ₀_pos.le, le_rfl⟩
  have hstat : ∀ᵐ f ∂(volume.restrict (Set.Icc P.fMin P.fMax)),
      TStar f = P.optimalTransmission μStar f := Eventually.of_forall fun _ ↦ rfl
  have hopt : P.IsOptimal TStar :=
    P.theorem_1_kkt_sufficiency (by simp [P]) singleChu_xiBF_nonneg
      (singleChu_snrIdeal_nonneg (fun _ ↦ 1) (fun _ ↦ 1) zero_lt_one zero_lt_one
        zero_le_one zero_lt_one zero_lt_one)
      hsnr_int hT_adm hμ_nn hfeas hcompl hstat
  have hbox_feas : P.IsFeasible P.boxCarTransmission :=
    singleChu_boxCar_feasible (fun _ ↦ 1) (fun _ ↦ 1) zero_lt_one zero_lt_one zero_lt_one
      (by norm_num)
  have hbox_nn : 0 ≤ P.boxCarCoeff :=
    P.boxCarCoeff_nonneg (fun i ↦ (singleChu_bBF_pos zero_lt_one zero_lt_one i).le)
      (fun i ↦ (singleChu_xiBF_integral_pos zero_lt_one (by simp [P]) i).le)
  exact ⟨μStar, TStar, rfl, hT_adm, hμ_nn, ⟨0, hμ₀_pos⟩, hfeas, hcompl, hstat, hopt,
    hbox_feas, hbox_nn, P.boxCarCoeff_lt_one, by simp [P],
    singleChu_bBF_pos zero_lt_one zero_lt_one, singleChu_xiBF_nonneg,
    singleChu_xiBF_integrableOn zero_lt_one, hsnr_pos, hsnr_int, hpos⟩

end Papers.arxiv_2310_09723
