module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fardad Vakilipoor, Abdulhamid N. M. Ansari,
   Maurizio Magarini, "Heuristic Barycenter Modeling of Fully Absorbing Receivers in Diffusive
   Molecular Communication Channels", arXiv:2304.13640 (v1), https://arxiv.org/abs/2304.13640.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Barycenter Parameter `γ(d, t)` and Appendix A Reaction-Rate Limit

Formalization of Section III-A (Eqs. 19–24) and Appendix A (`Proof of limits`, `\label{Ap:proof1}`,
Eqs. 32–38) of Vakilipoor, Ansari, and Magarini (`arXiv:2304.13640v1`):

- **Ring-decomposed spherical diffusion parameters** (`ringSqDist`, `ringBeta`, `ringDiffParam`,
  `surfaceReactionParam`, Eqs. 20–23).
- **Scaled complementary error function `erfcx`** (`erfcx`, Eq. 35) and its large-argument
  asymptotic `x * erfcx(x) → 1 / √π` as `x → ∞` (Eq. 37), derived from
  `TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt`.
- **Appendix A `w → ∞` limit proof** (`finiteReactionTermA`, `finiteReactionTermB`,
  `finiteReactionKernel`, `absorbingRingKernel`, Eqs. 19, 32–38): complete proof that the
  finite-reaction-rate ring kernel `Y(θ, t; w) = A(w) + B(w)` converges as `w → ∞` to the fully
  absorbing receiver kernel `Y_∞(θ, t)` (`tendsto_finiteReactionKernel_atTop`, Eq. 38).
- **Analytical barycenter parameter `γ(d, t)`** (`analyticalGamma`, Eq. 24): positivity of the
  normalizing denominator and sharp bound `|γ(d, t)| < 1` under explicit far-field/diffusion
  inequalities (`abs_analyticalGamma_lt_one`), counterexample showing `Y_∞(θ, t)` can take
  negative values when `R < d < √2 R` (`analyticalGamma_denominator_integrand_neg_counterexample`),
  temporal convergence `γ(d, t) → γ_stat(d, R)` as `t → ∞` (`tendsto_analyticalGamma_atTop_time`),
  and far-field vanishing `γ_stat(d, R) → 0` as `d → ∞` (`tendsto_stationaryGamma_atTop`),
  justifying the centered-barycenter approximation of Sections III-A and V.

## Main declarations

- `ringSqDist`, `ringBeta`, `ringDiffParam`, `surfaceReactionParam`: spherical ring parameters
  `α`, `β`, `k`, `m` (Eqs. 20–23).
- `erfcx`, `erfc_eq_exp_neg_sq_mul_erfcx`, `tendsto_mul_erfcx_atTop`: scaled complementary error
  function and its `1 / (√π x)` large-argument asymptotic (Eqs. 35, 37).
- `finiteReactionTermA`, `finiteReactionTermB`, `finiteReactionKernel`, `absorbingRingKernel`,
  `tendsto_finiteReactionTermA_atTop`, `tendsto_finiteReactionTermB_atTop`,
  `tendsto_finiteReactionKernel_atTop`: Appendix A limit derivation (Eqs. 32–38).
- `analyticalGamma`, `analyticalGamma_denominator_integrand_neg_counterexample`,
  `absorbingRingKernel_pos_of_regime`, `abs_analyticalGamma_lt_one`, `stationaryGamma`,
  `tendsto_analyticalGamma_atTop_time`, `tendsto_stationaryGamma_atTop`: analytical barycenter
  parameter `γ(d, t)` (Eq. 24), unit-interval bound, and temporal/far-field limits.

## Formalization notes

- Section III-A (`MAIN.tex:494-500`, Eq. 24) states unconditionally for `d > R > 0` and `t > 0` that
  `γ(d, t)` remains in `[0, 1]`. Because `β(θ) = -R + d cos θ - d sin θ` (Eq. 21) includes
  `-d sin θ` without a `sin θ` spherical Jacobian, `Y_∞(π/4, t) < 0` whenever `R < d < √2 R`
  (witnessed by `analyticalGamma_denominator_integrand_neg_counterexample` at `d = 6/5, R = 1`).
  Positivity of `Y_∞(θ, t)` and `|γ(d, t)| < 1` hold on the separated/diffusive regime
  `2 R ≤ d`, `d + R ≤ 2 √(D t)`, `80 R² (d + R) < d² √(D t)` (`abs_analyticalGamma_lt_one`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_13640

/-! ### Spherical ring-decomposition parameters (Eqs. 20–23) -/

/-- Squared distance parameter `α(θ) = R² + d² - 2 d R cos θ` in Eq. (20). -/
def ringSqDist (d R θ : ℝ) : ℝ :=
  R ^ 2 + d ^ 2 - 2 * d * R * Real.cos θ

/-- Geometric angle coefficient `β(θ) = -R + d cos θ - d sin θ` in Eq. (21). -/
def ringBeta (d R θ : ℝ) : ℝ :=
  -R + d * Real.cos θ - d * Real.sin θ

/-- Diffusive length-time parameter `k(θ) = √(α(θ) / D)` in Eq. (22). -/
def ringDiffParam (d R D θ : ℝ) : ℝ :=
  Real.sqrt (ringSqDist d R θ / D)

/-- Surface reaction rate parameter `m(w) = (w R + D) / (R √D)` in Eq. (23). -/
def surfaceReactionParam (R D w : ℝ) : ℝ :=
  (w * R + D) / (R * Real.sqrt D)

/-- Lower bound `(d - R)² ≤ α(θ)` for `0 ≤ d` and `0 ≤ R`. -/
theorem sq_sub_le_ringSqDist {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (θ : ℝ) :
    (d - R) ^ 2 ≤ ringSqDist d R θ := by
  unfold ringSqDist
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hmul : 2 * d * R * Real.cos θ ≤ 2 * d * R * 1 :=
    mul_le_mul_of_nonneg_left hcos (by positivity)
  linarith

/-- Strict positivity `0 < α(θ)` whenever `0 ≤ R < d`. -/
theorem ringSqDist_pos {d R : ℝ} (hR : 0 ≤ R) (hdR : R < d) (θ : ℝ) :
    0 < ringSqDist d R θ := by
  have hd : 0 < d := lt_of_le_of_lt hR hdR
  have hsq : 0 < (d - R) ^ 2 := sq_pos_of_pos (sub_pos.mpr hdR)
  exact lt_of_lt_of_le hsq (sq_sub_le_ringSqDist hd.le hR θ)

/-- Positivity `0 < k(θ)` whenever `0 ≤ R < d` and `0 < D`. -/
theorem ringDiffParam_pos {d R D : ℝ} (hR : 0 ≤ R) (hdR : R < d) (hD : 0 < D) (θ : ℝ) :
    0 < ringDiffParam d R D θ :=
  Real.sqrt_pos.mpr (div_pos (ringSqDist_pos hR hdR θ) hD)

/-- Identity `(k(θ) √D)² = α(θ)` for `0 ≤ R < d` and `0 < D`. -/
theorem ringDiffParam_mul_sqrt_sq {d R D : ℝ} (hR : 0 ≤ R) (hdR : R < d) (hD : 0 < D) (θ : ℝ) :
    (ringDiffParam d R D θ * Real.sqrt D) ^ 2 = ringSqDist d R θ := by
  rw [ringDiffParam, ← Real.sqrt_mul (div_nonneg (ringSqDist_pos hR hdR θ).le hD.le),
    div_mul_cancel₀ _ hD.ne', Real.sq_sqrt (ringSqDist_pos hR hdR θ).le]

/-! ### Scaled complementary error function `erfcx` and large-argument asymptotic (Eqs. 35, 37) -/

/-- Scaled complementary error function `erfcx(x) = exp(x²) erfc(x)`
(Eq. 35, `\label{eq:erfcx}`). -/
def erfcx (x : ℝ) : ℝ :=
  Real.exp (x ^ 2) * TauCeti.Real.erfc x

/-- Defining relation `erfc(x) = exp(-x²) erfcx(x)` (Eq. 35). -/
theorem erfc_eq_exp_neg_sq_mul_erfcx (x : ℝ) :
    TauCeti.Real.erfc x = Real.exp (-(x ^ 2)) * erfcx x := by
  rw [erfcx, ← mul_assoc, ← Real.exp_add]
  simp

/-- Large-argument asymptotic `lim_{x → ∞} x * erfcx(x) = 1 / √π`
(Eq. 37 of `arXiv:2304.13640v1`), proved from the first-order integration-by-parts remainder
bound in `ErfcAsymptotics`. -/
theorem tendsto_mul_erfcx_atTop :
    Tendsto (fun x : ℝ ↦ x * erfcx x) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B := max 1 (Real.sqrt (1 / (Real.sqrt Real.pi * ε)) + 1)
  refine ⟨B, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hx_gt : Real.sqrt (1 / (Real.sqrt Real.pi * ε)) < x := by
    have h2 : Real.sqrt (1 / (Real.sqrt Real.pi * ε)) + 1 ≤ x :=
      le_trans (le_max_right _ _) hx
    linarith
  have hrem := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 1 hx_pos
  have hcoeff1 : TauCeti.Real.erfcAsympCoeff 1 ≤ 1 := by
    have := TauCeti.Real.erfcAsympCoeff_succ 0
    rw [TauCeti.Real.erfcAsympCoeff_zero] at this
    norm_num at this
    linarith
  rw [TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one] at hrem
  simp only [pow_zero, mul_zero, TauCeti.Real.erfcAsympCoeff_zero, div_one, mul_one] at hrem
  have hrem' : |TauCeti.Real.erfc x - Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x)| <
      Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x) * (1 / x ^ 2) := by
    refine lt_of_lt_of_le hrem ?_
    gcongr
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp_pos : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  have hprod_pos : 0 < x * Real.exp (x ^ 2) := mul_pos hx_pos hexp_pos
  have hdiff : x * erfcx x - 1 / Real.sqrt Real.pi =
      (x * Real.exp (x ^ 2)) *
        (TauCeti.Real.erfc x - Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x)) := by
    unfold erfcx
    have hexp_mul : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hsecond : 1 / Real.sqrt Real.pi =
        (x * Real.exp (x ^ 2)) * (Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x)) := by
      calc
        1 / Real.sqrt Real.pi
            = (Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) / Real.sqrt Real.pi := by rw [hexp_mul]
        _ = (x * Real.exp (x ^ 2)) * (Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x)) := by
            field_simp [hx_pos.ne', hpi_pos.ne']
    rw [hsecond]
    ring
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hprod_pos]
  have hbound1 : (x * Real.exp (x ^ 2)) *
      |TauCeti.Real.erfc x - Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x)| <
      (x * Real.exp (x ^ 2)) *
        (Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x) * (1 / x ^ 2)) :=
    mul_lt_mul_of_pos_left hrem' hprod_pos
  have hsimp : (x * Real.exp (x ^ 2)) *
      (Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x) * (1 / x ^ 2)) =
      1 / (Real.sqrt Real.pi * x ^ 2) := by
    have hexp_mul : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      (x * Real.exp (x ^ 2)) *
          (Real.exp (-(x ^ 2)) / (Real.sqrt Real.pi * x) * (1 / x ^ 2))
        = (Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) / (Real.sqrt Real.pi * x ^ 2) := by
          field_simp [hx_pos.ne', hpi_pos.ne']
      _ = 1 / (Real.sqrt Real.pi * x ^ 2) := by rw [hexp_mul]
  rw [hsimp] at hbound1
  have hsq : 1 / (Real.sqrt Real.pi * ε) < x ^ 2 := by
    have h0 : 0 ≤ 1 / (Real.sqrt Real.pi * ε) := by positivity
    calc
      1 / (Real.sqrt Real.pi * ε)
          = Real.sqrt (1 / (Real.sqrt Real.pi * ε)) ^ 2 := (Real.sq_sqrt h0).symm
      _ < x ^ 2 := sq_lt_sq.mpr
        (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hx_pos]; exact hx_gt)
  have hbound2 : 1 / (Real.sqrt Real.pi * x ^ 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ (by positivity)).mp hsq
    linarith
  exact lt_trans hbound1 hbound2

/-! ### Appendix A: Finite-reaction-rate kernel and `w → ∞` limit proof (Eqs. 19, 32–38) -/

/-- First summand `A(w)` in the decomposition `Y(θ, t; w) = A(w) + B(w)` (Eq. 32 of Appendix A). -/
def finiteReactionTermA (d R D t θ w : ℝ) : ℝ :=
  (R ^ 2 * w / (2 * (w * R + D))) *
    ((ringSqDist d R θ + ringBeta d R θ * R) / (ringSqDist d R θ) ^ ((3 : ℝ) / 2)) *
    TauCeti.Real.erfc (ringDiffParam d R D θ / (2 * Real.sqrt t))

/-- Second summand `B(w)` in the decomposition `Y(θ, t; w) = A(w) + B(w)` (Eq. 33 of Appendix A). -/
def finiteReactionTermB (d R D t θ w : ℝ) : ℝ :=
  let α := ringSqDist d R θ
  let β := ringBeta d R θ
  let k := ringDiffParam d R D θ
  let m := surfaceReactionParam R D w
  (R ^ 2 * w / 2) * ((w * k ^ 2 - β * (1 - m * k)) / (α * D * m * k)) *
    Real.exp (m * k + m ^ 2 * t) *
    TauCeti.Real.erfc (m * Real.sqrt t + k / (2 * Real.sqrt t))

/-- Total finite-reaction-rate ring absorption kernel `Y(θ, t; w) = A(w) + B(w)` (Eq. 19). -/
def finiteReactionKernel (d R D t θ w : ℝ) : ℝ :=
  finiteReactionTermA d R D t θ w + finiteReactionTermB d R D t θ w

/-- Limiting fully-absorbing (`w → ∞`) ring kernel `Y_∞(θ, t)` (Eq. 38, `\label{hat:A+B}`). -/
def absorbingRingKernel (d R D t θ : ℝ) : ℝ :=
  let α := ringSqDist d R θ
  let β := ringBeta d R θ
  let k := ringDiffParam d R D θ
  ((α * R + β * R ^ 2) / (2 * α ^ ((3 : ℝ) / 2))) *
      TauCeti.Real.erfc (k / (2 * Real.sqrt t)) +
    (R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
      ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t)))

/-- Appendix A, Eq. (36) (`\label{eq:erfcx_sub}`): rewriting `B(w)` in terms of `erfcx` so that
the growing factor `exp(m k + m² t)` cancels against `exp(-(m √t + k / (2 √t))²)`. -/
theorem finiteReactionTermB_eq_erfcx {d R D t θ w : ℝ} (ht : 0 < t) :
    finiteReactionTermB d R D t θ w =
      let α := ringSqDist d R θ
      let β := ringBeta d R θ
      let k := ringDiffParam d R D θ
      let m := surfaceReactionParam R D w
      (R ^ 2 * w / 2) * ((w * k ^ 2 - β * (1 - m * k)) / (α * D * m * k)) *
        Real.exp (-(k ^ 2) / (4 * t)) *
        erfcx (m * Real.sqrt t + k / (2 * Real.sqrt t)) := by
  dsimp only [finiteReactionTermB]
  rw [erfc_eq_exp_neg_sq_mul_erfcx]
  have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have ht_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  have hexp_cancel :
      Real.exp (surfaceReactionParam R D w * ringDiffParam d R D θ +
          surfaceReactionParam R D w ^ 2 * t) *
        Real.exp (-((surfaceReactionParam R D w * Real.sqrt t +
          ringDiffParam d R D θ / (2 * Real.sqrt t)) ^ 2)) =
      Real.exp (-(ringDiffParam d R D θ ^ 2) / (4 * t)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [ht.ne', ht_ne]
    rw [hsq_t]
    ring
  calc
    (R ^ 2 * w / 2) * ((w * ringDiffParam d R D θ ^ 2 -
          ringBeta d R θ * (1 - surfaceReactionParam R D w * ringDiffParam d R D θ)) /
        (ringSqDist d R θ * D * surfaceReactionParam R D w * ringDiffParam d R D θ)) *
      Real.exp (surfaceReactionParam R D w * ringDiffParam d R D θ +
        surfaceReactionParam R D w ^ 2 * t) *
      (Real.exp (-((surfaceReactionParam R D w * Real.sqrt t +
        ringDiffParam d R D θ / (2 * Real.sqrt t)) ^ 2)) *
        erfcx (surfaceReactionParam R D w * Real.sqrt t +
          ringDiffParam d R D θ / (2 * Real.sqrt t)))
    = (R ^ 2 * w / 2) * ((w * ringDiffParam d R D θ ^ 2 -
          ringBeta d R θ * (1 - surfaceReactionParam R D w * ringDiffParam d R D θ)) /
        (ringSqDist d R θ * D * surfaceReactionParam R D w * ringDiffParam d R D θ)) *
      (Real.exp (surfaceReactionParam R D w * ringDiffParam d R D θ +
        surfaceReactionParam R D w ^ 2 * t) *
        Real.exp (-((surfaceReactionParam R D w * Real.sqrt t +
          ringDiffParam d R D θ / (2 * Real.sqrt t)) ^ 2))) *
      erfcx (surfaceReactionParam R D w * Real.sqrt t +
        ringDiffParam d R D θ / (2 * Real.sqrt t)) := by ring
    _ = (R ^ 2 * w / 2) * ((w * ringDiffParam d R D θ ^ 2 -
          ringBeta d R θ * (1 - surfaceReactionParam R D w * ringDiffParam d R D θ)) /
        (ringSqDist d R θ * D * surfaceReactionParam R D w * ringDiffParam d R D θ)) *
      Real.exp (-(ringDiffParam d R D θ ^ 2) / (4 * t)) *
      erfcx (surfaceReactionParam R D w * Real.sqrt t +
        ringDiffParam d R D θ / (2 * Real.sqrt t)) := by rw [hexp_cancel]

/-- Appendix A, Eq. (34): `lim_{w → ∞} A(w) = ((α R + β R²) / (2 α^(3/2))) erfc(k / (2 √t))`. -/
theorem tendsto_finiteReactionTermA_atTop {d R D t θ : ℝ} (hR : 0 < R) :
    Tendsto (finiteReactionTermA d R D t θ) atTop
      (𝓝 (((ringSqDist d R θ * R + ringBeta d R θ * R ^ 2) /
          (2 * (ringSqDist d R θ) ^ ((3 : ℝ) / 2))) *
        TauCeti.Real.erfc (ringDiffParam d R D θ / (2 * Real.sqrt t)))) := by
  have hlim_ratio : Tendsto (fun w : ℝ ↦ R ^ 2 * w / (2 * (w * R + D))) atTop (𝓝 (R / 2)) := by
    have hev : (fun w : ℝ ↦ R ^ 2 * w / (2 * (w * R + D))) =ᶠ[atTop]
        fun w : ℝ ↦ R ^ 2 / (2 * (R + D * w⁻¹)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
      field_simp [hw.ne']
    refine Tendsto.congr' hev.symm ?_
    have hden : Tendsto (fun w : ℝ ↦ 2 * (R + D * w⁻¹)) atTop (𝓝 (2 * (R + D * 0))) :=
      tendsto_const_nhds.mul
        (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero))
    have hden_ne0 : 2 * (R + D * 0) ≠ 0 := by linarith
    have hdiv : Tendsto (fun w : ℝ ↦ R ^ 2 / (2 * (R + D * w⁻¹))) atTop
        (𝓝 (R ^ 2 / (2 * (R + D * 0)))) :=
      tendsto_const_nhds.div hden hden_ne0
    have hlim_eq : R ^ 2 / (2 * (R + D * 0)) = R / 2 := by
      field_simp [hR.ne']; ring
    rwa [hlim_eq] at hdiv
  let C := ((ringSqDist d R θ + ringBeta d R θ * R) / (ringSqDist d R θ) ^ ((3 : ℝ) / 2)) *
    TauCeti.Real.erfc (ringDiffParam d R D θ / (2 * Real.sqrt t))
  have hmul : Tendsto (fun w : ℝ ↦ (R ^ 2 * w / (2 * (w * R + D))) * C) atTop
      (𝓝 ((R / 2) * C)) := hlim_ratio.mul_const C
  have hC_eq : (R / 2) * C =
      ((ringSqDist d R θ * R + ringBeta d R θ * R ^ 2) /
          (2 * (ringSqDist d R θ) ^ ((3 : ℝ) / 2))) *
        TauCeti.Real.erfc (ringDiffParam d R D θ / (2 * Real.sqrt t)) := by
    dsimp [C]; ring
  rw [hC_eq] at hmul
  refine hmul.congr fun w ↦ ?_
  unfold finiteReactionTermA; dsimp [C]; ring

/-- Appendix A, Eqs. (36)–(37):
`lim_{w → ∞} B(w) = (R² exp(-k²/(4t)) / (2 √π)) ((k √D + β) / (α √(D t)))`. -/
theorem tendsto_finiteReactionTermB_atTop {d R D t θ : ℝ}
    (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (ht : 0 < t) :
    Tendsto (finiteReactionTermB d R D t θ) atTop
      (𝓝 ((R ^ 2 * Real.exp (-(ringDiffParam d R D θ ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
        ((ringDiffParam d R D θ * Real.sqrt D + ringBeta d R θ) /
          (ringSqDist d R θ * Real.sqrt (D * t))))) := by
  let α := ringSqDist d R θ
  let β := ringBeta d R θ
  let k := ringDiffParam d R D θ
  have hα_pos : 0 < α := ringSqDist_pos hR.le hdR θ
  have hk_pos : 0 < k := ringDiffParam_pos hR.le hdR hD θ
  let x : ℝ → ℝ := fun w ↦ surfaceReactionParam R D w * Real.sqrt t + k / (2 * Real.sqrt t)
  have hm_atTop : Tendsto (surfaceReactionParam R D) atTop atTop := by
    have h1 : Tendsto (fun w : ℝ ↦ (w * R + D) / (R * Real.sqrt D)) atTop atTop := by
      refine Tendsto.atTop_div_const (by positivity) ?_
      exact Filter.tendsto_atTop_add_const_right atTop D (Tendsto.atTop_mul_const hR tendsto_id)
    exact h1
  have hx_atTop : Tendsto x atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (k / (2 * Real.sqrt t))
      (Tendsto.atTop_mul_const (Real.sqrt_pos.mpr ht) hm_atTop)
  have herfcx_lim : Tendsto (fun w ↦ x w * erfcx (x w)) atTop (𝓝 (1 / Real.sqrt Real.pi)) :=
    tendsto_mul_erfcx_atTop.comp hx_atTop
  let pre : ℝ → ℝ := fun w ↦
    ((R ^ 2 * w / 2) * ((w * k ^ 2 - β * (1 - surfaceReactionParam R D w * k)) /
      (α * D * surfaceReactionParam R D w * k))) / x w
  have hpre_lim : Tendsto pre atTop
      (𝓝 ((R ^ 2 / 2) * ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t))))) := by
    let num_poly : ℝ → ℝ := fun w ↦
      R ^ 2 * (k ^ 2 + (β * ((R + D * w⁻¹) / (R * Real.sqrt D))) * k - β * w⁻¹)
    let den_poly : ℝ → ℝ := fun w ↦
      2 * α * D * k * ((R + D * w⁻¹) / (R * Real.sqrt D)) *
        (((R + D * w⁻¹) / (R * Real.sqrt D)) * Real.sqrt t + (k / (2 * Real.sqrt t)) * w⁻¹)
    have hev : pre =ᶠ[atTop] fun w ↦ num_poly w / den_poly w := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
      have hm_pos : 0 < surfaceReactionParam R D w := by
        unfold surfaceReactionParam; positivity
      have hx_pos : 0 < x w := by
        dsimp [x]; positivity
      dsimp [pre, num_poly, den_poly, x]
      unfold surfaceReactionParam
      have hD_ne : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hD
      have ht_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
      field_simp [hw.ne', hm_pos.ne', hx_pos.ne', hR.ne', hD.ne', ht_ne, hα_pos.ne', hk_pos.ne',
        hD_ne, ht.ne']
      ring
    refine Tendsto.congr' hev.symm ?_
    have hinv0 : Tendsto (fun w : ℝ ↦ R + D * w⁻¹) atTop (𝓝 R) := by
      have h := (tendsto_const_nhds (x := R)).add
        ((tendsto_const_nhds (x := D)).mul tendsto_inv_atTop_zero)
      simpa using h
    have hm_scaled : Tendsto (fun w : ℝ ↦ (R + D * w⁻¹) / (R * Real.sqrt D)) atTop
        (𝓝 (1 / Real.sqrt D)) := by
      have hdiv := hinv0.div_const (R * Real.sqrt D)
      have heq : R / (R * Real.sqrt D) = 1 / Real.sqrt D := by
        field_simp [hR.ne', Real.sqrt_ne_zero'.mpr hD]
      rwa [heq] at hdiv
    have hnum_lim : Tendsto num_poly atTop
        (𝓝 (R ^ 2 * (k ^ 2 + (β * (1 / Real.sqrt D)) * k - β * 0))) := by
      dsimp [num_poly]
      exact (tendsto_const_nhds (x := R ^ 2)).mul
        (((tendsto_const_nhds (x := k ^ 2)).add ((hm_scaled.const_mul β).mul_const k)).sub
          ((tendsto_const_nhds (x := β)).mul tendsto_inv_atTop_zero))
    have hden_lim : Tendsto den_poly atTop
        (𝓝 (2 * α * D * k * (1 / Real.sqrt D) *
          ((1 / Real.sqrt D) * Real.sqrt t + (k / (2 * Real.sqrt t)) * 0))) := by
      dsimp [den_poly]
      exact ((hm_scaled.const_mul (2 * α * D * k)).mul
        ((hm_scaled.mul_const (Real.sqrt t)).add
          ((tendsto_const_nhds (x := k / (2 * Real.sqrt t))).mul tendsto_inv_atTop_zero)))
    have hden_ne : 2 * α * D * k * (1 / Real.sqrt D) *
        ((1 / Real.sqrt D) * Real.sqrt t + (k / (2 * Real.sqrt t)) * 0) ≠ 0 := by positivity
    have hquot : Tendsto (fun w ↦ num_poly w / den_poly w) atTop
        (𝓝 ((R ^ 2 * (k ^ 2 + (β * (1 / Real.sqrt D)) * k - β * 0)) /
          (2 * α * D * k * (1 / Real.sqrt D) *
            ((1 / Real.sqrt D) * Real.sqrt t + (k / (2 * Real.sqrt t)) * 0)))) :=
      hnum_lim.div hden_lim hden_ne
    have hquot_eq : (R ^ 2 * (k ^ 2 + (β * (1 / Real.sqrt D)) * k - β * 0)) /
        (2 * α * D * k * (1 / Real.sqrt D) *
          ((1 / Real.sqrt D) * Real.sqrt t + (k / (2 * Real.sqrt t)) * 0)) =
        (R ^ 2 / 2) * ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t))) := by
      have hsq_D : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
      have hsqrt_Dt : Real.sqrt (D * t) = Real.sqrt D * Real.sqrt t := Real.sqrt_mul hD.le t
      have hD_ne : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hD
      have ht_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
      rw [hsqrt_Dt]
      field_simp [hα_pos.ne', hk_pos.ne', hD.ne', hD_ne, ht_ne]
      rw [hsq_D]
      ring
    rwa [hquot_eq] at hquot
  have hprod : Tendsto (fun w ↦ pre w * Real.exp (-(k ^ 2) / (4 * t)) * (x w * erfcx (x w)))
      atTop (𝓝 ((R ^ 2 / 2) * ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t))) *
        Real.exp (-(k ^ 2) / (4 * t)) * (1 / Real.sqrt Real.pi))) :=
    (hpre_lim.mul_const (Real.exp (-(k ^ 2) / (4 * t)))).mul herfcx_lim
  have hlim_eq : (R ^ 2 / 2) * ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t))) *
      Real.exp (-(k ^ 2) / (4 * t)) * (1 / Real.sqrt Real.pi) =
      (R ^ 2 * Real.exp (-(ringDiffParam d R D θ ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
        ((ringDiffParam d R D θ * Real.sqrt D + ringBeta d R θ) /
          (ringSqDist d R θ * Real.sqrt (D * t))) := by
    dsimp [α, β, k]; ring
  rw [hlim_eq] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hx_pos : 0 < x w := by
    dsimp [x]; unfold surfaceReactionParam; positivity
  rw [finiteReactionTermB_eq_erfcx ht]
  have hx_ne : x w ≠ 0 := hx_pos.ne'
  dsimp only [pre, α, β, k]
  change (R ^ 2 * w / 2) * ((w * ringDiffParam d R D θ ^ 2 -
        ringBeta d R θ * (1 - surfaceReactionParam R D w * ringDiffParam d R D θ)) /
      (ringSqDist d R θ * D * surfaceReactionParam R D w * ringDiffParam d R D θ)) / x w *
    Real.exp (-(ringDiffParam d R D θ ^ 2) / (4 * t)) * (x w * erfcx (x w)) =
    (R ^ 2 * w / 2) * ((w * ringDiffParam d R D θ ^ 2 -
        ringBeta d R θ * (1 - surfaceReactionParam R D w * ringDiffParam d R D θ)) /
      (ringSqDist d R θ * D * surfaceReactionParam R D w * ringDiffParam d R D θ)) *
    Real.exp (-(ringDiffParam d R D θ ^ 2) / (4 * t)) * erfcx (x w)
  field_simp [hx_ne]

/-- Appendix A main theorem (Eq. 38, `\label{hat:A+B}`):
`lim_{w → ∞} Y(θ, t; w) = Y_∞(θ, t)`. -/
theorem tendsto_finiteReactionKernel_atTop {d R D t θ : ℝ}
    (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (ht : 0 < t) :
    Tendsto (finiteReactionKernel d R D t θ) atTop (𝓝 (absorbingRingKernel d R D t θ)) :=
  (tendsto_finiteReactionTermA_atTop hR).add (tendsto_finiteReactionTermB_atTop hR hdR hD ht)

/-! ### Analytical barycenter parameter `γ(d, t)` and unit-interval / far-field bounds (Eq. 24) -/

/-- Analytical barycenter interpolation parameter `γ(d, t)` defined as the ring-weighted diameter
integral ratio (Eq. 24, `\label{eq:gamma_td}` of `arXiv:2304.13640v1`). -/
def analyticalGamma (d R D t : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ * (R * Real.cos θ)) /
    (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ * R)

/-- Cancellation of the constant radius factor `R ≠ 0` in `analyticalGamma`. -/
theorem analyticalGamma_eq_div {d R D t : ℝ} (hR : R ≠ 0) :
    analyticalGamma d R D t =
      (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ * Real.cos θ) /
        (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ) := by
  unfold analyticalGamma
  have hnum : (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ * (R * Real.cos θ)) =
      R * ∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ * Real.cos θ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext θ; ring
  have hden : (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ * R) =
      R * ∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext θ; ring
  rw [hnum, hden, mul_div_mul_left _ _ hR]

/-- Continuity of `θ ↦ absorbingRingKernel d R D t θ` on `ℝ` when `0 ≤ R < d`, `0 < D`, `0 < t`. -/
theorem continuous_absorbingRingKernel {d R D t : ℝ}
    (hR : 0 ≤ R) (hdR : R < d) (hD : 0 < D) (ht : 0 < t) :
    Continuous (absorbingRingKernel d R D t) := by
  unfold absorbingRingKernel
  have hα : Continuous (ringSqDist d R) := by unfold ringSqDist; fun_prop
  have hβ : Continuous (ringBeta d R) := by unfold ringBeta; fun_prop
  have hk : Continuous (ringDiffParam d R D) := by
    unfold ringDiffParam
    exact Real.continuous_sqrt.comp (hα.div_const D)
  have hα_pos : ∀ θ : ℝ, 0 < ringSqDist d R θ := fun θ ↦ ringSqDist_pos hR hdR θ
  have hrpow : Continuous (fun θ : ℝ ↦ (ringSqDist d R θ) ^ ((3 : ℝ) / 2)) :=
    Continuous.rpow_const hα (fun θ ↦ Or.inl (hα_pos θ).ne')
  have hden1 : Continuous (fun θ : ℝ ↦ 2 * (ringSqDist d R θ) ^ ((3 : ℝ) / 2)) :=
    continuous_const.mul hrpow
  have hden1_ne : ∀ θ : ℝ, 2 * (ringSqDist d R θ) ^ ((3 : ℝ) / 2) ≠ 0 :=
    fun θ ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hα_pos θ) _).ne'
  have hnum1 : Continuous (fun θ : ℝ ↦ ringSqDist d R θ * R + ringBeta d R θ * R ^ 2) :=
    (hα.mul continuous_const).add (hβ.mul continuous_const)
  have herfc : Continuous (fun θ : ℝ ↦
      TauCeti.Real.erfc (ringDiffParam d R D θ / (2 * Real.sqrt t))) :=
    TauCeti.Real.continuous_erfc.comp (hk.div_const _)
  have hterm1 : Continuous (fun θ : ℝ ↦
      ((ringSqDist d R θ * R + ringBeta d R θ * R ^ 2) /
        (2 * (ringSqDist d R θ) ^ ((3 : ℝ) / 2))) *
      TauCeti.Real.erfc (ringDiffParam d R D θ / (2 * Real.sqrt t))) :=
    (hnum1.div hden1 hden1_ne).mul herfc
  have hexp : Continuous (fun θ : ℝ ↦
      R ^ 2 * Real.exp (-(ringDiffParam d R D θ ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) :=
    ((continuous_const.mul
      (Real.continuous_exp.comp ((hk.pow 2).neg.div_const (4 * t)))).div_const _)
  have hnum2 : Continuous (fun θ : ℝ ↦ ringDiffParam d R D θ * Real.sqrt D + ringBeta d R θ) :=
    (hk.mul continuous_const).add hβ
  have hden2 : Continuous (fun θ : ℝ ↦ ringSqDist d R θ * Real.sqrt (D * t)) :=
    hα.mul continuous_const
  have hden2_ne : ∀ θ : ℝ, ringSqDist d R θ * Real.sqrt (D * t) ≠ 0 :=
    fun θ ↦ mul_ne_zero (hα_pos θ).ne' (Real.sqrt_ne_zero'.mpr (mul_pos hD ht))
  exact hterm1.add (hexp.mul (hnum2.div hden2 hden2_ne))

/-- Counterexample to unconditional positivity of the normalizing integrand `Y_∞(θ, t)` in Eq. (24)
(`MAIN.tex:494-500`): at `θ = π / 4`, `β(π/4) = -R` and `α(π/4) = R² + d² - √2 d R`, so whenever
`R < d < √2 R` (here `d = 6/5, R = 1`), both summands of `absorbingRingKernel` are strictly
negative for every `D > 0` and `t > 0`. -/
theorem analyticalGamma_denominator_integrand_neg_counterexample {D t : ℝ}
    (hD : 0 < D) (ht : 0 < t) :
    absorbingRingKernel (6 / 5) 1 D t (Real.pi / 4) < 0 := by
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hβ : ringBeta (6 / 5) 1 (Real.pi / 4) = -1 := by
    unfold ringBeta
    rw [hcos, hsin]
    ring
  have hα_eq : ringSqDist (6 / 5) 1 (Real.pi / 4) = 61 / 25 - (6 / 5) * Real.sqrt 2 := by
    unfold ringSqDist
    rw [hcos]
    ring
  have hsqrt2_gt : (7 : ℝ) / 5 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα_pos : 0 < ringSqDist (6 / 5) 1 (Real.pi / 4) :=
    ringSqDist_pos zero_le_one (by norm_num) (Real.pi / 4)
  have hα_lt_one : ringSqDist (6 / 5) 1 (Real.pi / 4) < 1 := by
    linarith
  have hk_pos : 0 < ringDiffParam (6 / 5) 1 D (Real.pi / 4) :=
    ringDiffParam_pos zero_le_one (by norm_num) hD (Real.pi / 4)
  have hk_lt_one : ringDiffParam (6 / 5) 1 D (Real.pi / 4) * Real.sqrt D < 1 := by
    have hsq : (ringDiffParam (6 / 5) 1 D (Real.pi / 4) * Real.sqrt D) ^ 2 < 1 ^ 2 := by
      rw [ringDiffParam_mul_sqrt_sq zero_le_one (by norm_num) hD (Real.pi / 4), one_pow]
      exact hα_lt_one
    nlinarith [mul_nonneg hk_pos.le (Real.sqrt_nonneg D)]
  unfold absorbingRingKernel
  dsimp only
  rw [hβ]
  have hnum1 : ringSqDist (6 / 5) 1 (Real.pi / 4) * 1 + -1 * 1 ^ 2 < 0 := by linarith
  have hden1 : 0 < 2 * (ringSqDist (6 / 5) 1 (Real.pi / 4)) ^ ((3 : ℝ) / 2) :=
    mul_pos two_pos (Real.rpow_pos_of_pos hα_pos _)
  have herfc_pos : 0 < TauCeti.Real.erfc
      (ringDiffParam (6 / 5) 1 D (Real.pi / 4) / (2 * Real.sqrt t)) :=
    TauCeti.Real.erfc_pos _
  have hterm1 :
      ((ringSqDist (6 / 5) 1 (Real.pi / 4) * 1 + -1 * 1 ^ 2) /
        (2 * (ringSqDist (6 / 5) 1 (Real.pi / 4)) ^ ((3 : ℝ) / 2))) *
      TauCeti.Real.erfc (ringDiffParam (6 / 5) 1 D (Real.pi / 4) / (2 * Real.sqrt t)) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum1 hden1) herfc_pos
  have hnum2 : ringDiffParam (6 / 5) 1 D (Real.pi / 4) * Real.sqrt D + -1 < 0 := by linarith
  have hden2 : 0 < ringSqDist (6 / 5) 1 (Real.pi / 4) * Real.sqrt (D * t) :=
    mul_pos hα_pos (Real.sqrt_pos.mpr (mul_pos hD ht))
  have hexp_pos : 0 <
      1 ^ 2 * Real.exp (-(ringDiffParam (6 / 5) 1 D (Real.pi / 4) ^ 2) / (4 * t)) /
        (2 * Real.sqrt Real.pi) := by
    positivity
  have hterm2 :
      (1 ^ 2 * Real.exp (-(ringDiffParam (6 / 5) 1 D (Real.pi / 4) ^ 2) / (4 * t)) /
        (2 * Real.sqrt Real.pi)) *
      ((ringDiffParam (6 / 5) 1 D (Real.pi / 4) * Real.sqrt D + -1) /
        (ringSqDist (6 / 5) 1 (Real.pi / 4) * Real.sqrt (D * t))) < 0 :=
    mul_neg_of_pos_of_neg hexp_pos (div_neg_of_neg_of_pos hnum2 hden2)
  linarith

private theorem cos_add_sin_le_three_halves (θ : ℝ) :
    Real.cos θ + Real.sin θ ≤ 3 / 2 := by
  have hsq : (Real.cos θ + Real.sin θ) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have h1 : (Real.cos θ + Real.sin θ) ^ 2 =
        (Real.sin θ ^ 2 + Real.cos θ ^ 2) + 2 * Real.sin θ * Real.cos θ := by ring
    have h2 : 2 * Real.sin θ * Real.cos θ ≤ Real.sin θ ^ 2 + Real.cos θ ^ 2 :=
      two_mul_le_add_sq _ _
    rw [h1, Real.sin_sq_add_cos_sq]
    rw [Real.sin_sq_add_cos_sq] at h2
    norm_num
    linarith
  nlinarith

private theorem erfc_one_ge_one_fiftieth : (1 : ℝ) / 50 ≤ TauCeti.Real.erfc 1 := by
  rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
  have hpi_gt : (173 : ℝ) / 100 < Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  have hint_piece : ∀ a b c : ℝ, a ≤ b → (∀ u ∈ Set.Icc a b, Real.exp (-(u ^ 2)) ≤ c) →
      (∫ u in a..b, Real.exp (-(u ^ 2))) ≤ c * (b - a) := by
    intro a b c hab hc
    have hcont : Continuous (fun u : ℝ ↦ Real.exp (-(u ^ 2))) := by fun_prop
    calc
      (∫ u in a..b, Real.exp (-(u ^ 2)))
          ≤ ∫ _ in a..b, c :=
            intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
              intervalIntegrable_const hc
      _ = c * (b - a) := by simp [smul_eq_mul, mul_comm]
  have h1 : (∫ u in (0 : ℝ)..(1 / 4), Real.exp (-(u ^ 2))) ≤ 1 * (1 / 4 - 0) :=
    hint_piece 0 (1 / 4) 1 (by norm_num) fun u _ ↦
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have h2 : (∫ u in (1 / 4 : ℝ)..(1 / 2), Real.exp (-(u ^ 2))) ≤ (16 / 17) * (1 / 2 - 1 / 4) := by
    refine hint_piece (1 / 4) (1 / 2) (16 / 17) (by norm_num) fun u hu ↦ ?_
    have hge : (1 : ℝ) / 16 ≤ u ^ 2 := by nlinarith [hu.1]
    have hexp_ge : (17 : ℝ) / 16 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h3 : (∫ u in (1 / 2 : ℝ)..(3 / 4), Real.exp (-(u ^ 2))) ≤ (4 / 5) * (3 / 4 - 1 / 2) := by
    refine hint_piece (1 / 2) (3 / 4) (4 / 5) (by norm_num) fun u hu ↦ ?_
    have hge : (1 : ℝ) / 4 ≤ u ^ 2 := by nlinarith [hu.1]
    have hexp_ge : (5 : ℝ) / 4 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h4 : (∫ u in (3 / 4 : ℝ)..1, Real.exp (-(u ^ 2))) ≤ (16 / 25) * (1 - 3 / 4) := by
    refine hint_piece (3 / 4) 1 (16 / 25) (by norm_num) fun u hu ↦ ?_
    have hge : (9 : ℝ) / 16 ≤ u ^ 2 := by nlinarith [hu.1]
    have hexp_ge : (25 : ℝ) / 16 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-(u ^ 2))) := by fun_prop
  have hs12 : (∫ u in (0 : ℝ)..(1 / 2), Real.exp (-(u ^ 2))) =
      (∫ u in (0 : ℝ)..(1 / 4), Real.exp (-(u ^ 2))) +
        ∫ u in (1 / 4 : ℝ)..(1 / 2), Real.exp (-(u ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hs123 : (∫ u in (0 : ℝ)..(3 / 4), Real.exp (-(u ^ 2))) =
      (∫ u in (0 : ℝ)..(1 / 2), Real.exp (-(u ^ 2))) +
        ∫ u in (1 / 2 : ℝ)..(3 / 4), Real.exp (-(u ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsall : (∫ u in (0 : ℝ)..1, Real.exp (-(u ^ 2))) =
      (∫ u in (0 : ℝ)..(3 / 4), Real.exp (-(u ^ 2))) +
        ∫ u in (3 / 4 : ℝ)..1, Real.exp (-(u ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hint_le : (∫ u in (0 : ℝ)..1, Real.exp (-(u ^ 2))) ≤ 1437 / 1700 := by
    linarith
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..1, Real.exp (-(u ^ 2)) :=
    intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ (Real.exp_pos _).le
  have herf_le : 2 / Real.sqrt Real.pi * (∫ u in (0 : ℝ)..1, Real.exp (-(u ^ 2))) ≤ 49 / 50 := by
    have h1' : 2 / Real.sqrt Real.pi * (∫ u in (0 : ℝ)..1, Real.exp (-(u ^ 2))) ≤
        2 / (173 / 100) * (1437 / 1700) := by
      refine mul_le_mul ?_ hint_le hint_nonneg (by positivity)
      exact div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_gt.le
    linarith
  linarith

/-- Explicit analytic parameter regime (`2 R ≤ d`, `d + R ≤ 2 √(D t)`, and
`400 R (d + R) < d √(D t)`) guaranteeing strict positivity of the fully-absorbing ring kernel
`absorbingRingKernel d R D t θ` uniformly for all `θ : ℝ`. -/
theorem absorbingRingKernel_pos_of_regime {d R D t : ℝ}
    (hR : 0 < R) (hdR : 2 * R ≤ d) (hD : 0 < D) (ht : 0 < t)
    (hsmall : d + R ≤ 2 * Real.sqrt (D * t))
    (hdom : 400 * R * (d + R) < d * Real.sqrt (D * t)) (θ : ℝ) :
    0 < absorbingRingKernel d R D t θ := by
  have hd : 0 < d := by linarith
  have hRd : R < d := by linarith
  let α := ringSqDist d R θ
  let β := ringBeta d R θ
  let k := ringDiffParam d R D θ
  have hα_pos : 0 < α := ringSqDist_pos hR.le hRd θ
  have hk_pos : 0 < k := ringDiffParam_pos hR.le hRd hD θ
  have hα_le : α ≤ (d + R) ^ 2 := by
    unfold α ringSqDist
    have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    nlinarith [mul_nonneg hR.le hd.le]
  have hsqrt_α_le : Real.sqrt α ≤ d + R := by
    calc
      Real.sqrt α ≤ Real.sqrt ((d + R) ^ 2) := Real.sqrt_le_sqrt hα_le
      _ = d + R := Real.sqrt_sq (by linarith)
  have hsqrt_α_ge : d - R ≤ Real.sqrt α := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ d - R)]
    exact Real.sqrt_le_sqrt (sq_sub_le_ringSqDist hd.le hR.le θ)
  have hk_sqrtD : k * Real.sqrt D = Real.sqrt α := by
    dsimp [k, ringDiffParam]
    rw [Real.sqrt_div hα_pos.le, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hD)]
  have hα_rpow : α ^ ((3 : ℝ) / 2) = α * Real.sqrt α := by
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hα_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hnum1_id : α * R + β * R ^ 2 = R * d * (d - R * (Real.cos θ + Real.sin θ)) := by
    unfold α β ringSqDist ringBeta
    ring
  have hnum1_ge : R * d ^ 2 / 4 ≤ α * R + β * R ^ 2 := by
    rw [hnum1_id]
    have hcs := cos_add_sin_le_three_halves θ
    have hdiff : d / 4 ≤ d - R * (Real.cos θ + Real.sin θ) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hR.le hd.le)
    linarith
  have harg_le_one : k / (2 * Real.sqrt t) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hsqrt_Dt : Real.sqrt (D * t) = Real.sqrt D * Real.sqrt t := Real.sqrt_mul hD.le t
    calc
      k = (k * Real.sqrt D) / Real.sqrt D := by
            rw [mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr hD)]
      _ = Real.sqrt α / Real.sqrt D := by rw [hk_sqrtD]
      _ ≤ (d + R) / Real.sqrt D := div_le_div_of_nonneg_right hsqrt_α_le (Real.sqrt_nonneg D)
      _ ≤ (2 * (Real.sqrt D * Real.sqrt t)) / Real.sqrt D :=
            div_le_div_of_nonneg_right (by linarith [hsmall, hsqrt_Dt]) (Real.sqrt_nonneg D)
      _ = 2 * Real.sqrt t := by field_simp [(Real.sqrt_ne_zero'.mpr hD)]
  have herfc_ge : (1 : ℝ) / 50 ≤ TauCeti.Real.erfc (k / (2 * Real.sqrt t)) :=
    le_trans erfc_one_ge_one_fiftieth (TauCeti.Real.strictAnti_erfc.antitone harg_le_one)
  have hterm1_ge : (R ^ 2 / α) * (d ^ 2 / (400 * R * (d + R))) ≤
      ((α * R + β * R ^ 2) / (2 * α ^ ((3 : ℝ) / 2))) *
        TauCeti.Real.erfc (k / (2 * Real.sqrt t)) := by
    rw [hα_rpow]
    have hden_pos : 0 < 2 * (α * Real.sqrt α) :=
      mul_pos two_pos (mul_pos hα_pos (Real.sqrt_pos.mpr hα_pos))
    have hnum_nn : 0 ≤ R * d ^ 2 / 4 := div_nonneg (mul_nonneg hR.le (sq_nonneg d)) zero_le_four
    have hnum1_nn : 0 ≤ α * R + β * R ^ 2 := le_trans hnum_nn hnum1_ge
    have hfrac_ge : (R * d ^ 2 / 4) / (2 * (α * (d + R))) ≤
        (α * R + β * R ^ 2) / (2 * (α * Real.sqrt α)) := by
      refine div_le_div₀ hnum1_nn hnum1_ge hden_pos ?_
      gcongr
    have hid : (R * d ^ 2 / 4) / (2 * (α * (d + R))) * (1 / 50) =
        (R ^ 2 / α) * (d ^ 2 / (400 * R * (d + R))) := by
      field_simp [hR.ne', hα_pos.ne']
      ring
    calc
      (R ^ 2 / α) * (d ^ 2 / (400 * R * (d + R)))
          = (R * d ^ 2 / 4) / (2 * (α * (d + R))) * (1 / 50) := hid.symm
      _ ≤ ((α * R + β * R ^ 2) / (2 * (α * Real.sqrt α))) *
            TauCeti.Real.erfc (k / (2 * Real.sqrt t)) :=
          mul_le_mul hfrac_ge herfc_ge (by norm_num) (div_nonneg hnum1_nn hden_pos.le)
  have hnum2_ge : -(2 * d) ≤ k * Real.sqrt D + β := by
    rw [hk_sqrtD]
    unfold β ringBeta
    have hdcos : -d ≤ d * Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
    have hdsin : d * Real.sin θ ≤ d := mul_le_of_le_one_right hd.le (Real.sin_le_one θ)
    linarith
  have hpi_gt : 1 ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hterm2_ge : -((R ^ 2 / α) * (d / Real.sqrt (D * t))) ≤
      (R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
        ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t))) := by
    have hexp_le : Real.exp (-(k ^ 2) / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg k))
        (by positivity))
    have hsqrt_Dt_pos : 0 < Real.sqrt (D * t) := Real.sqrt_pos.mpr (mul_pos hD ht)
    have hpref_le : R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi) ≤
        R ^ 2 / 2 := by
      calc
        R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)
            ≤ (R ^ 2 * 1) / (2 * 1) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg R)) (by norm_num) (by linarith)
        _ = R ^ 2 / 2 := by ring
    have hstep1 : (R ^ 2 / 2) * (-(2 * d) / (α * Real.sqrt (D * t))) ≤
        (R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
          (-(2 * d) / (α * Real.sqrt (D * t))) := by
      have hneg : -(2 * d) / (α * Real.sqrt (D * t)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      nlinarith
    have hstep2 :
        (R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
          (-(2 * d) / (α * Real.sqrt (D * t))) ≤
        (R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
          ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right hnum2_ge (by positivity)
    have hid2 : -((R ^ 2 / α) * (d / Real.sqrt (D * t))) =
        (R ^ 2 / 2) * (-(2 * d) / (α * Real.sqrt (D * t))) := by
      field_simp [hα_pos.ne', hsqrt_Dt_pos.ne']
    linarith
  have hdiff_pos : 0 < d ^ 2 / (400 * R * (d + R)) - d / Real.sqrt (D * t) := by
    rw [sub_pos, div_lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hD ht)) (by positivity)]
    nlinarith
  have hscale_pos : 0 < (R ^ 2 / α) * (d ^ 2 / (400 * R * (d + R)) - d / Real.sqrt (D * t)) :=
    mul_pos (by positivity) hdiff_pos
  unfold absorbingRingKernel
  dsimp only
  linarith

/-- Positivity of the normalizing denominator and strict unit bound `|γ(d, t)| < 1` whenever
`absorbingRingKernel d R D t θ > 0` for all `θ ∈ [0, π]`. -/
theorem abs_analyticalGamma_lt_one_of_pos {d R D t : ℝ}
    (hR : 0 < R) (hdR : R < d) (hD : 0 < D) (ht : 0 < t)
    (hpos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 < absorbingRingKernel d R D t θ) :
    0 < (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ) ∧
      |analyticalGamma d R D t| < 1 := by
  have hcont := continuous_absorbingRingKernel hR.le hdR hD ht
  have hint_den : IntervalIntegrable (absorbingRingKernel d R D t) volume 0 Real.pi :=
    hcont.intervalIntegrable 0 Real.pi
  have hint_num : IntervalIntegrable
      (fun θ ↦ absorbingRingKernel d R D t θ * Real.cos θ) volume 0 Real.pi :=
    (hcont.mul Real.continuous_cos).intervalIntegrable 0 Real.pi
  have hden_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ :=
    intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn
      (fun θ hθ ↦ (hpos θ (Set.Ioc_subset_Icc_self hθ)).le)
      ⟨0, Set.left_mem_Icc.mpr Real.pi_pos.le,
        hpos 0 (Set.left_mem_Icc.mpr Real.pi_pos.le)⟩
  refine ⟨hden_pos, ?_⟩
  rw [analyticalGamma_eq_div hR.ne', abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
  have habs_le : |∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ * Real.cos θ| ≤
      ∫ θ in (0 : ℝ)..Real.pi, |absorbingRingKernel d R D t θ * Real.cos θ| :=
    intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
  have hdiff_cont : Continuous (fun θ ↦
      absorbingRingKernel d R D t θ - |absorbingRingKernel d R D t θ * Real.cos θ|) :=
    hcont.sub ((hcont.mul Real.continuous_cos).abs)
  have hdiff_nonneg : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
      0 ≤ absorbingRingKernel d R D t θ - |absorbingRingKernel d R D t θ * Real.cos θ| := by
    intro θ hθ
    have hθ_cc : θ ∈ Set.Icc (0 : ℝ) Real.pi := Set.Ioc_subset_Icc_self hθ
    rw [sub_nonneg, abs_mul, abs_of_pos (hpos θ hθ_cc)]
    calc
      absorbingRingKernel d R D t θ * |Real.cos θ|
          ≤ absorbingRingKernel d R D t θ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (hpos θ hθ_cc).le
      _ = absorbingRingKernel d R D t θ := mul_one _
  have hdiff_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi,
      (absorbingRingKernel d R D t θ - |absorbingRingKernel d R D t θ * Real.cos θ|) := by
    refine intervalIntegral.integral_pos Real.pi_pos hdiff_cont.continuousOn hdiff_nonneg
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [Real.cos_pi_div_two, mul_zero, abs_zero, sub_zero]
    exact hpos (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [intervalIntegral.integral_sub hint_den hint_num.abs] at hdiff_pos
  linarith

/-- Strict unit-interval bound `|γ(d, t)| < 1` and denominator positivity (Eq. 24) on the
explicit separated/diffusive regime `2 R ≤ d`, `d + R ≤ 2 √(D t)`, `400 R (d + R) < d √(D t)`. -/
theorem abs_analyticalGamma_lt_one {d R D t : ℝ}
    (hR : 0 < R) (hdR : 2 * R ≤ d) (hD : 0 < D) (ht : 0 < t)
    (hsmall : d + R ≤ 2 * Real.sqrt (D * t))
    (hdom : 400 * R * (d + R) < d * Real.sqrt (D * t)) :
    0 < (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ) ∧
      |analyticalGamma d R D t| < 1 :=
  abs_analyticalGamma_lt_one_of_pos hR (by linarith) hD ht fun θ _ ↦
    absorbingRingKernel_pos_of_regime hR hdR hD ht hsmall hdom θ

/-- Stationary (`t → ∞`) ring kernel `(α R + β R²) / (2 α^(3/2))` obtained by letting
`erfc(k / (2 √t)) → 1` and `exp(-k² / (4 t)) / √t → 0` in `absorbingRingKernel`. -/
def stationaryRingKernel (d R θ : ℝ) : ℝ :=
  (ringSqDist d R θ * R + ringBeta d R θ * R ^ 2) / (2 * (ringSqDist d R θ) ^ ((3 : ℝ) / 2))

/-- Strict positivity of `stationaryRingKernel d R θ` for all `θ : ℝ` when `0 < R` and `2 R ≤ d`. -/
theorem stationaryRingKernel_pos {d R : ℝ} (hR : 0 < R) (hdR : 2 * R ≤ d) (θ : ℝ) :
    0 < stationaryRingKernel d R θ := by
  have hd : 0 < d := by linarith
  have hRd : R < d := by linarith
  have hα_pos : 0 < ringSqDist d R θ := ringSqDist_pos hR.le hRd θ
  have hnum_id : ringSqDist d R θ * R + ringBeta d R θ * R ^ 2 =
      R * d * (d - R * (Real.cos θ + Real.sin θ)) := by
    unfold ringSqDist ringBeta
    ring
  have hcs := cos_add_sin_le_three_halves θ
  have hnum_pos : 0 < ringSqDist d R θ * R + ringBeta d R θ * R ^ 2 := by
    rw [hnum_id]
    exact mul_pos (mul_pos hR hd) (by nlinarith)
  unfold stationaryRingKernel
  exact div_pos hnum_pos (mul_pos two_pos (Real.rpow_pos_of_pos hα_pos _))

/-- Stationary (`t → ∞`) barycenter parameter `γ_stat(d, R)`. -/
def stationaryGamma (d R : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, stationaryRingKernel d R θ * Real.cos θ) /
    (∫ θ in (0 : ℝ)..Real.pi, stationaryRingKernel d R θ)

/-- Temporal limit `lim_{t → ∞} γ(d, t) = γ_stat(d, R)` (Sections III-A & V, lines 506, 563, 723):
for fixed `0 < R` and `2 R ≤ d`, as observation time `t → ∞`, `analyticalGamma d R D t` converges
to the stationary barycenter parameter `stationaryGamma d R`. -/
theorem tendsto_analyticalGamma_atTop_time {d R D : ℝ}
    (hR : 0 < R) (hdR : 2 * R ≤ d) (hD : 0 < D) :
    Tendsto (fun t : ℝ ↦ analyticalGamma d R D t) atTop (𝓝 (stationaryGamma d R)) := by
  have hd : 0 < d := by linarith
  have hRd : R < d := by linarith
  have hstat_cont : Continuous (stationaryRingKernel d R) := by
    unfold stationaryRingKernel
    have hα : Continuous (ringSqDist d R) := by unfold ringSqDist; fun_prop
    have hβ : Continuous (ringBeta d R) := by unfold ringBeta; fun_prop
    have hα_pos : ∀ θ : ℝ, 0 < ringSqDist d R θ := fun θ ↦ ringSqDist_pos hR.le hRd θ
    have hden_ne : ∀ θ : ℝ, 2 * (ringSqDist d R θ) ^ ((3 : ℝ) / 2) ≠ 0 :=
      fun θ ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hα_pos θ) _).ne'
    exact ((hα.mul continuous_const).add (hβ.mul continuous_const)).div
      (continuous_const.mul (Continuous.rpow_const hα fun θ ↦ Or.inl (hα_pos θ).ne')) hden_ne
  have hstat_den_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, stationaryRingKernel d R θ :=
    intervalIntegral.integral_pos Real.pi_pos hstat_cont.continuousOn
      (fun θ _ ↦ (stationaryRingKernel_pos hR hdR θ).le)
      ⟨0, Set.left_mem_Icc.mpr Real.pi_pos.le, stationaryRingKernel_pos hR hdR 0⟩
  let C : ℝ :=
    ((d + R) ^ 2 * R + (R + 2 * d) * R ^ 2) / (2 * (d - R) ^ 3) * ((d + R) / Real.sqrt D) +
      (R ^ 2 * (3 * d + 2 * R)) / (2 * (d - R) ^ 2 * Real.sqrt D)
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  have hunif : ∀ t : ℝ, 0 < t → ∀ θ : ℝ,
      |absorbingRingKernel d R D t θ - stationaryRingKernel d R θ| ≤ C / Real.sqrt t := by
    intro t ht θ
    let α := ringSqDist d R θ
    let β := ringBeta d R θ
    let k := ringDiffParam d R D θ
    have hα_ge : (d - R) ^ 2 ≤ α := sq_sub_le_ringSqDist hd.le hR.le θ
    have hα_pos : 0 < α := ringSqDist_pos hR.le hRd θ
    have hk_pos : 0 < k := ringDiffParam_pos hR.le hRd hD θ
    have hα_le : α ≤ (d + R) ^ 2 := by
      unfold α ringSqDist
      nlinarith [Real.neg_one_le_cos θ, mul_nonneg hR.le hd.le]
    have hsqrt_α_le : Real.sqrt α ≤ d + R := by
      calc
        Real.sqrt α ≤ Real.sqrt ((d + R) ^ 2) := Real.sqrt_le_sqrt hα_le
        _ = d + R := Real.sqrt_sq (by linarith)
    have hβ_abs : |β| ≤ R + 2 * d := by
      unfold β ringBeta
      have h1 : |-R + d * Real.cos θ - d * Real.sin θ| ≤
          |-R| + |d * Real.cos θ| + |d * Real.sin θ| := by
        have hrew : -R + d * Real.cos θ - d * Real.sin θ =
            (-R + d * Real.cos θ) + (-(d * Real.sin θ)) := by ring
        rw [hrew]
        exact (abs_add_le _ _).trans (by rw [abs_neg]; gcongr; exact abs_add_le _ _)
      rw [abs_neg, abs_of_pos hR, abs_mul, abs_mul, abs_of_pos hd] at h1
      nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
    have hk_le : k ≤ (d + R) / Real.sqrt D := by
      dsimp [k, ringDiffParam]
      rw [Real.sqrt_div hα_pos.le]
      exact div_le_div_of_nonneg_right hsqrt_α_le (Real.sqrt_nonneg D)
    have hα_rpow_ge : (d - R) ^ 3 ≤ α ^ ((3 : ℝ) / 2) := by
      have h1 : ((d - R) ^ 2) ^ ((3 : ℝ) / 2) ≤ α ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) hα_ge (by norm_num)
      have h2 : ((d - R) ^ 2) ^ ((3 : ℝ) / 2) = (d - R) ^ 3 := by
        rw [← Real.rpow_natCast (d - R) 2, ← Real.rpow_mul (by linarith)]
        have hexp : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_natCast]
      rwa [h2] at h1
    have hdiff_split : absorbingRingKernel d R D t θ - stationaryRingKernel d R θ =
        stationaryRingKernel d R θ * (TauCeti.Real.erfc (k / (2 * Real.sqrt t)) - 1) +
          (R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
            ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t))) := by
      unfold absorbingRingKernel stationaryRingKernel
      dsimp only [α, β, k]
      ring
    have herfc_diff : |TauCeti.Real.erfc (k / (2 * Real.sqrt t)) - 1| ≤
        ((d + R) / Real.sqrt D) / Real.sqrt t := by
      rw [TauCeti.Real.erfc_def, sub_sub_cancel_left, abs_neg,
        abs_of_nonneg (TauCeti.Real.erf_nonneg (by positivity)), TauCeti.Real.erf_def]
      have hpi_ge : 1 ≤ Real.sqrt Real.pi := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have hint_le : (∫ u in (0 : ℝ)..(k / (2 * Real.sqrt t)), Real.exp (-(u ^ 2))) ≤
          1 * (k / (2 * Real.sqrt t) - 0) := by
        have hcont : Continuous (fun u : ℝ ↦ Real.exp (-(u ^ 2))) := by fun_prop
        calc
          (∫ u in (0 : ℝ)..(k / (2 * Real.sqrt t)), Real.exp (-(u ^ 2)))
              ≤ ∫ _ in (0 : ℝ)..(k / (2 * Real.sqrt t)), (1 : ℝ) :=
                intervalIntegral.integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
                  intervalIntegrable_const fun u _ ↦
                    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
          _ = 1 * (k / (2 * Real.sqrt t) - 0) := by simp [smul_eq_mul, mul_comm]
      have hscale : 2 / Real.sqrt Real.pi *
          (∫ u in (0 : ℝ)..(k / (2 * Real.sqrt t)), Real.exp (-(u ^ 2))) ≤
          k / Real.sqrt t := by
        have h1 : 2 / Real.sqrt Real.pi *
            (∫ u in (0 : ℝ)..(k / (2 * Real.sqrt t)), Real.exp (-(u ^ 2))) ≤
            (2 / 1) * (k / (2 * Real.sqrt t)) := by
          refine mul_le_mul (div_le_div_of_nonneg_left zero_le_two zero_lt_one hpi_ge) ?_
            (intervalIntegral.integral_nonneg (by positivity) fun u _ ↦ (Real.exp_pos _).le)
            (by norm_num)
          linarith
        have h2k : 2 * (k / (2 * Real.sqrt t)) = k / Real.sqrt t := by ring
        linarith [h1, h2k]
      calc
        2 / Real.sqrt Real.pi *
            (∫ u in (0 : ℝ)..(k / (2 * Real.sqrt t)), Real.exp (-(u ^ 2)))
            ≤ k / Real.sqrt t := hscale
        _ ≤ ((d + R) / Real.sqrt D) / Real.sqrt t :=
            div_le_div_of_nonneg_right hk_le (Real.sqrt_nonneg t)
    have hstat_le : |stationaryRingKernel d R θ| ≤
        ((d + R) ^ 2 * R + (R + 2 * d) * R ^ 2) / (2 * (d - R) ^ 3) := by
      unfold stationaryRingKernel
      rw [abs_div, abs_of_pos (mul_pos two_pos (Real.rpow_pos_of_pos hα_pos _))]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
      calc
        |α * R + β * R ^ 2| ≤ |α * R| + |β * R ^ 2| := abs_add_le _ _
        _ = α * R + |β| * R ^ 2 := by
              rw [abs_mul, abs_of_pos hα_pos, abs_of_pos hR, abs_mul, abs_of_pos (sq_pos_of_pos hR)]
        _ ≤ (d + R) ^ 2 * R + (R + 2 * d) * R ^ 2 := by gcongr
    have hterm2_le :
        |(R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
          ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t)))| ≤
        (R ^ 2 * (3 * d + 2 * R)) / (2 * (d - R) ^ 2 * Real.sqrt D) / Real.sqrt t := by
      have hpi_ge : 1 ≤ Real.sqrt Real.pi := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have hexp_le : Real.exp (-(k ^ 2) / (4 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg k))
          (by positivity))
      have hnum2_abs : |k * Real.sqrt D + β| ≤ 3 * d + 2 * R := by
        have hkD : k * Real.sqrt D = Real.sqrt α := by
          dsimp [k, ringDiffParam]
          rw [Real.sqrt_div hα_pos.le, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hD)]
        calc
          |k * Real.sqrt D + β| ≤ |k * Real.sqrt D| + |β| := abs_add_le _ _
          _ = Real.sqrt α + |β| := by rw [hkD, abs_of_nonneg (Real.sqrt_nonneg α)]
          _ ≤ (d + R) + (R + 2 * d) := add_le_add hsqrt_α_le hβ_abs
          _ = 3 * d + 2 * R := by ring
      have hden2_pos : 0 < α * Real.sqrt (D * t) := by positivity
      rw [abs_mul, abs_div, abs_div, abs_of_pos (by positivity), abs_of_pos (by positivity),
        abs_of_pos hden2_pos]
      have h1 : R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi) ≤ R ^ 2 / 2 := by
        calc
          R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)
              ≤ (R ^ 2 * 1) / (2 * 1) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg R)) (by norm_num) (by linarith)
          _ = R ^ 2 / 2 := by ring
      have h2 : |k * Real.sqrt D + β| / (α * Real.sqrt (D * t)) ≤
          (3 * d + 2 * R) / ((d - R) ^ 2 * Real.sqrt (D * t)) :=
        div_le_div₀ (by positivity) hnum2_abs (by positivity) (by gcongr)
      have hsqrt_Dt : Real.sqrt (D * t) = Real.sqrt D * Real.sqrt t := Real.sqrt_mul hD.le t
      have hD_ne : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hD
      have ht_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
      have hdR_ne : d - R ≠ 0 := by linarith
      calc
        (R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
            (|k * Real.sqrt D + β| / (α * Real.sqrt (D * t)))
            ≤ (R ^ 2 / 2) * ((3 * d + 2 * R) / ((d - R) ^ 2 * Real.sqrt (D * t))) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (R ^ 2 * (3 * d + 2 * R)) / (2 * (d - R) ^ 2 * Real.sqrt D) / Real.sqrt t := by
              rw [hsqrt_Dt]
              field_simp [hD_ne, ht_ne, hdR_ne]
    rw [hdiff_split]
    calc
      |stationaryRingKernel d R θ * (TauCeti.Real.erfc (k / (2 * Real.sqrt t)) - 1) +
          (R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
            ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t)))|
          ≤ |stationaryRingKernel d R θ| * |TauCeti.Real.erfc (k / (2 * Real.sqrt t)) - 1| +
              |(R ^ 2 * Real.exp (-(k ^ 2) / (4 * t)) / (2 * Real.sqrt Real.pi)) *
                ((k * Real.sqrt D + β) / (α * Real.sqrt (D * t)))| := by
            rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (((d + R) ^ 2 * R + (R + 2 * d) * R ^ 2) / (2 * (d - R) ^ 3)) *
              (((d + R) / Real.sqrt D) / Real.sqrt t) +
            (R ^ 2 * (3 * d + 2 * R)) / (2 * (d - R) ^ 2 * Real.sqrt D) / Real.sqrt t :=
            add_le_add (mul_le_mul hstat_le herfc_diff (abs_nonneg _) (by positivity)) hterm2_le
      _ = C / Real.sqrt t := by dsimp [C]; ring
  have hden_lim : Tendsto (fun t : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ)
      atTop (𝓝 (∫ θ in (0 : ℝ)..Real.pi, stationaryRingKernel d R θ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let T₀ := max 1 (((C * Real.pi) / ε + 1) ^ 2)
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hsqrt_gt : (C * Real.pi) / ε < Real.sqrt t := by
      have hsq : ((C * Real.pi) / ε + 1) ^ 2 ≤ t := le_trans (le_max_right _ _) ht
      have hle : (C * Real.pi) / ε + 1 ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (C * Real.pi) / ε + 1)]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have habs_cont := continuous_absorbingRingKernel hR.le hRd hD ht_pos
    have hint1 : IntervalIntegrable (absorbingRingKernel d R D t) volume 0 Real.pi :=
      habs_cont.intervalIntegrable 0 Real.pi
    have hint2 : IntervalIntegrable (stationaryRingKernel d R) volume 0 Real.pi :=
      hstat_cont.intervalIntegrable 0 Real.pi
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
    calc
      |∫ θ in (0 : ℝ)..Real.pi, (absorbingRingKernel d R D t θ - stationaryRingKernel d R θ)|
          ≤ ∫ θ in (0 : ℝ)..Real.pi,
              |absorbingRingKernel d R D t θ - stationaryRingKernel d R θ| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..Real.pi, (C / Real.sqrt t) :=
            intervalIntegral.integral_mono_on Real.pi_pos.le (hint1.sub hint2).abs
              intervalIntegrable_const fun θ _ ↦ hunif t ht_pos θ
      _ = (C * Real.pi) / Real.sqrt t := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            ring
      _ < ε := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr ht_pos)]
            have hmul := (div_lt_iff₀ hε).mp hsqrt_gt
            nlinarith
  have hnum_lim : Tendsto
      (fun t : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ * Real.cos θ)
      atTop (𝓝 (∫ θ in (0 : ℝ)..Real.pi, stationaryRingKernel d R θ * Real.cos θ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let T₀ := max 1 (((C * Real.pi) / ε + 1) ^ 2)
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hsqrt_gt : (C * Real.pi) / ε < Real.sqrt t := by
      have hsq : ((C * Real.pi) / ε + 1) ^ 2 ≤ t := le_trans (le_max_right _ _) ht
      have hle : (C * Real.pi) / ε + 1 ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (C * Real.pi) / ε + 1)]
        exact Real.sqrt_le_sqrt hsq
      linarith
    have habs_cont := (continuous_absorbingRingKernel hR.le hRd hD ht_pos).mul Real.continuous_cos
    have hstat_cont' := hstat_cont.mul Real.continuous_cos
    have hint1 : IntervalIntegrable
        (fun θ ↦ absorbingRingKernel d R D t θ * Real.cos θ) volume 0 Real.pi :=
      habs_cont.intervalIntegrable 0 Real.pi
    have hint2 : IntervalIntegrable
        (fun θ ↦ stationaryRingKernel d R θ * Real.cos θ) volume 0 Real.pi :=
      hstat_cont'.intervalIntegrable 0 Real.pi
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
    calc
      |∫ θ in (0 : ℝ)..Real.pi,
          (absorbingRingKernel d R D t θ * Real.cos θ - stationaryRingKernel d R θ * Real.cos θ)|
          ≤ ∫ θ in (0 : ℝ)..Real.pi,
              |absorbingRingKernel d R D t θ * Real.cos θ -
                stationaryRingKernel d R θ * Real.cos θ| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..Real.pi, (C / Real.sqrt t) := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le (hint1.sub hint2).abs
              intervalIntegrable_const fun θ _ ↦ ?_
            have hrew : absorbingRingKernel d R D t θ * Real.cos θ -
                stationaryRingKernel d R θ * Real.cos θ =
                (absorbingRingKernel d R D t θ - stationaryRingKernel d R θ) * Real.cos θ := by
              ring
            rw [hrew, abs_mul]
            calc
              |absorbingRingKernel d R D t θ - stationaryRingKernel d R θ| * |Real.cos θ|
                  ≤ (C / Real.sqrt t) * 1 :=
                    mul_le_mul (hunif t ht_pos θ) (Real.abs_cos_le_one θ) (abs_nonneg _)
                      (by positivity)
              _ = C / Real.sqrt t := mul_one _
      _ = (C * Real.pi) / Real.sqrt t := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            ring
      _ < ε := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr ht_pos)]
            have hmul := (div_lt_iff₀ hε).mp hsqrt_gt
            nlinarith
  have hev_eq : (fun t : ℝ ↦ analyticalGamma d R D t) =ᶠ[atTop]
      fun t : ℝ ↦
        (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ * Real.cos θ) /
          (∫ θ in (0 : ℝ)..Real.pi, absorbingRingKernel d R D t θ) :=
    Filter.Eventually.of_forall fun t ↦ analyticalGamma_eq_div hR.ne'
  refine Tendsto.congr' hev_eq.symm ?_
  unfold stationaryGamma
  exact hnum_lim.div hden_lim hstat_den_pos.ne'

/-- Far-field asymptotic `lim_{d → ∞} γ_stat(d, R) = 0` (Sections III-A & V, lines 506, 563, 723):
at large distances `d ≫ R`, the rescaled stationary ring kernel becomes isotropic on `[0, π]`, so
the numerator `∫₀^π cos θ dθ = 0` forces `γ_stat(d, R) → 0` and the barycenter approaches `C_i`. -/
theorem tendsto_stationaryGamma_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun d : ℝ ↦ stationaryGamma d R) atTop (𝓝 0) := by
  let g : ℝ → ℝ → ℝ := fun d θ ↦ (2 * d / R) * stationaryRingKernel d R θ
  have hev_eq : (fun d : ℝ ↦ stationaryGamma d R) =ᶠ[atTop]
      fun d : ℝ ↦ (∫ θ in (0 : ℝ)..Real.pi, g d θ * Real.cos θ) /
        (∫ θ in (0 : ℝ)..Real.pi, g d θ) := by
    filter_upwards [eventually_gt_atTop R] with d hd
    have hd_pos : 0 < d := lt_trans hR hd
    have hc_ne : 2 * d / R ≠ 0 := by positivity
    unfold stationaryGamma
    have hnum : (∫ θ in (0 : ℝ)..Real.pi, g d θ * Real.cos θ) =
        (2 * d / R) * ∫ θ in (0 : ℝ)..Real.pi, stationaryRingKernel d R θ * Real.cos θ := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext θ; dsimp [g]; ring
    have hden : (∫ θ in (0 : ℝ)..Real.pi, g d θ) =
        (2 * d / R) * ∫ θ in (0 : ℝ)..Real.pi, stationaryRingKernel d R θ := by
      rw [← intervalIntegral.integral_const_mul]
    rw [hnum, hden, mul_div_mul_left _ _ hc_ne]
  refine Tendsto.congr' hev_eq.symm ?_
  have hg_unif : ∀ ε > 0, ∀ᶠ d : ℝ in atTop, ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, |g d θ - 1| ≤ ε := by
    intro ε hε
    filter_upwards [eventually_gt_atTop (max (4 * R) (44 * R / min ε 1))] with d hd
    have hd_gt_4R : 4 * R < d := lt_of_le_of_lt (le_max_left _ _) hd
    have hd_gt_eps : 44 * R / min ε 1 < d := lt_of_le_of_lt (le_max_right _ _) hd
    have hd_pos : 0 < d := by linarith
    have hRd_pos : 0 < R / d := div_pos hR hd_pos
    have hRd_lt : R / d < 1 / 4 := by
      rw [div_lt_div_iff₀ hd_pos zero_lt_four]; linarith
    intro θ _
    have hα_rewrite :
        ringSqDist d R θ = d ^ 2 * (1 - 2 * (R / d) * Real.cos θ + (R / d) ^ 2) := by
      unfold ringSqDist
      field_simp [hd_pos.ne']
      ring
    let u := 1 - 2 * (R / d) * Real.cos θ + (R / d) ^ 2
    have hu_lower : 1 / 2 ≤ u := by
      have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hmul : 2 * (R / d) * Real.cos θ ≤ 2 * (R / d) * 1 :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      dsimp [u]
      nlinarith [sq_nonneg (R / d)]
    have hu_upper : u ≤ 2 := by
      have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
      have hmul : 2 * (R / d) * (-1) ≤ 2 * (R / d) * Real.cos θ :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      dsimp [u]
      nlinarith [sq_nonneg (R / d - 1 / 4)]
    have hu_pos : 0 < u := by linarith
    have hg_expr : g d θ = (1 - (R / d) * (Real.cos θ + Real.sin θ)) / u ^ ((3 : ℝ) / 2) := by
      dsimp [g, stationaryRingKernel]
      have hnum_alg : ringSqDist d R θ * R + ringBeta d R θ * R ^ 2 =
          R * d ^ 2 * (1 - (R / d) * (Real.cos θ + Real.sin θ)) := by
        unfold ringSqDist ringBeta
        field_simp [hd_pos.ne']
        ring
      have hden_alg : (ringSqDist d R θ) ^ ((3 : ℝ) / 2) = d ^ 3 * u ^ ((3 : ℝ) / 2) := by
        rw [hα_rewrite, Real.mul_rpow (sq_nonneg d) hu_pos.le]
        have hd3 : (d ^ 2) ^ ((3 : ℝ) / 2) = d ^ 3 := by
          rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd_pos.le]
          have hexp3 : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
          rw [hexp3, Real.rpow_natCast]
        rw [hd3]
      rw [hnum_alg, hden_alg]
      field_simp [hd_pos.ne', hR.ne', (Real.rpow_pos_of_pos hu_pos _).ne']
    rw [hg_expr, div_sub_one (Real.rpow_pos_of_pos hu_pos _).ne', abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hden_ge : (1 / 4 : ℝ) ≤ u ^ ((3 : ℝ) / 2) := by
      have h1 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ u ^ ((3 : ℝ) / 2) := by
        have hstep1 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        have hstep2 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ≤ u ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by norm_num) hu_lower (by norm_num)
        exact le_trans hstep1 hstep2
      norm_num at h1
      exact h1
    have hu_diff : |u - 1| ≤ 3 * (R / d) := by
      dsimp [u]
      rw [abs_le]
      have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      have hcos2 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
      have hm1 : 2 * (R / d) * Real.cos θ ≤ 2 * (R / d) * 1 :=
        mul_le_mul_of_nonneg_left hcos1 (by positivity)
      have hm2 : 2 * (R / d) * (-1) ≤ 2 * (R / d) * Real.cos θ :=
        mul_le_mul_of_nonneg_left hcos2 (by positivity)
      refine ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (R / d)]
      · nlinarith [sq_nonneg (R / d - 1 / 4)]
    have hpow_diff : |u ^ ((3 : ℝ) / 2) - 1| ≤ 3 * |u - 1| := by
      have hu3 : u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
        have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
        rw [hsplit, Real.rpow_add hu_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hu3]
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hsqrt_le : Real.sqrt u ≤ 2 := by
        calc
          Real.sqrt u ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 := Real.sqrt_sq zero_le_two
      have hsqrt_diff : |Real.sqrt u - 1| ≤ |u - 1| := by
        have hid : Real.sqrt u - 1 = (u - 1) / (Real.sqrt u + 1) := by
          have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
          have hne : Real.sqrt u + 1 ≠ 0 := by linarith
          field_simp [hne]; linarith
        rw [hid, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt u + 1)]
        exact div_le_self (abs_nonneg _) (by linarith)
      have hdecomp : u * Real.sqrt u - 1 = (u - 1) * Real.sqrt u + (Real.sqrt u - 1) := by ring
      rw [hdecomp]
      calc
        |(u - 1) * Real.sqrt u + (Real.sqrt u - 1)|
            ≤ |(u - 1) * Real.sqrt u| + |Real.sqrt u - 1| := abs_add_le _ _
        _ = |u - 1| * Real.sqrt u + |Real.sqrt u - 1| := by rw [abs_mul, abs_of_pos hsqrt_pos]
        _ ≤ |u - 1| * 2 + |u - 1| := by nlinarith [abs_nonneg (u - 1)]
        _ = 3 * |u - 1| := by ring
    have hnum_le :
        |1 - (R / d) * (Real.cos θ + Real.sin θ) - u ^ ((3 : ℝ) / 2)| ≤ 11 * (R / d) := by
      have hcs : |Real.cos θ + Real.sin θ| ≤ 2 := by
        calc
          |Real.cos θ + Real.sin θ| ≤ |Real.cos θ| + |Real.sin θ| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
          _ = 2 := by norm_num
      have h1 : |1 - (R / d) * (Real.cos θ + Real.sin θ) - u ^ ((3 : ℝ) / 2)| ≤
          |(R / d) * (Real.cos θ + Real.sin θ)| + |u ^ ((3 : ℝ) / 2) - 1| := by
        have hrew : 1 - (R / d) * (Real.cos θ + Real.sin θ) - u ^ ((3 : ℝ) / 2) =
            -((R / d) * (Real.cos θ + Real.sin θ)) + -(u ^ ((3 : ℝ) / 2) - 1) := by ring
        rw [hrew]
        have habs := abs_add_le
          (-((R / d) * (Real.cos θ + Real.sin θ))) (-(u ^ ((3 : ℝ) / 2) - 1))
        rwa [abs_neg, abs_neg] at habs
      have h2 : |(R / d) * (Real.cos θ + Real.sin θ)| ≤ 2 * (R / d) := by
        rw [abs_mul, abs_of_pos hRd_pos]
        nlinarith
      linarith
    have hRd_eps : 44 * (R / d) ≤ ε := by
      have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
      have hmul : 44 * R < d * min ε 1 := (div_lt_iff₀ hmin_pos).mp hd_gt_eps
      have hmin_le : min ε 1 ≤ ε := min_le_left _ _
      rw [mul_div_assoc', div_le_iff₀ hd_pos]
      nlinarith
    calc
      |1 - (R / d) * (Real.cos θ + Real.sin θ) - u ^ ((3 : ℝ) / 2)| / u ^ ((3 : ℝ) / 2)
          ≤ (11 * (R / d)) / (1 / 4) := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
      _ = 44 * (R / d) := by ring
      _ ≤ ε := hRd_eps
  have hg_cont : ∀ d : ℝ, R < d → Continuous (g d) := by
    intro d hd
    dsimp [g]
    unfold stationaryRingKernel
    have hα : Continuous (ringSqDist d R) := by unfold ringSqDist; fun_prop
    have hβ : Continuous (ringBeta d R) := by unfold ringBeta; fun_prop
    have hα_pos : ∀ θ : ℝ, 0 < ringSqDist d R θ := fun θ ↦ ringSqDist_pos hR.le hd θ
    have hrpow : Continuous (fun θ : ℝ ↦ (ringSqDist d R θ) ^ ((3 : ℝ) / 2)) :=
      Continuous.rpow_const hα (fun θ ↦ Or.inl (hα_pos θ).ne')
    have hnum : Continuous (fun θ : ℝ ↦ ringSqDist d R θ * R + ringBeta d R θ * R ^ 2) :=
      (hα.mul continuous_const).add (hβ.mul continuous_const)
    have hden : Continuous (fun θ : ℝ ↦ 2 * (ringSqDist d R θ) ^ ((3 : ℝ) / 2)) :=
      continuous_const.mul hrpow
    have hden_ne : ∀ θ : ℝ, 2 * (ringSqDist d R θ) ^ ((3 : ℝ) / 2) ≠ 0 :=
      fun θ ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hα_pos θ) _).ne'
    exact continuous_const.mul (hnum.div hden hden_ne)
  have hden_lim : Tendsto (fun d : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, g d θ) atTop (𝓝 Real.pi) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp (hg_unif (ε / (2 * Real.pi)) (by positivity))
    refine ⟨max (R + 1) D₀, fun d hd ↦ ?_⟩
    have hdR : R < d := by linarith [le_max_left (R + 1) D₀]
    have hdD₀ : D₀ ≤ d := le_trans (le_max_right _ _) hd
    have hint_g : IntervalIntegrable (g d) volume 0 Real.pi :=
      (hg_cont d hdR).intervalIntegrable 0 Real.pi
    have hsub_pi : (∫ θ in (0 : ℝ)..Real.pi, g d θ) - Real.pi =
        ∫ θ in (0 : ℝ)..Real.pi, (g d θ - 1) := by
      have hpi : (∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ)) = Real.pi := by simp
      calc
        (∫ θ in (0 : ℝ)..Real.pi, g d θ) - Real.pi
            = (∫ θ in (0 : ℝ)..Real.pi, g d θ) - ∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ) := by rw [hpi]
        _ = ∫ θ in (0 : ℝ)..Real.pi, (g d θ - 1) :=
            (intervalIntegral.integral_sub hint_g intervalIntegrable_const).symm
    rw [Real.dist_eq, hsub_pi]
    calc
      |∫ θ in (0 : ℝ)..Real.pi, (g d θ - 1)|
          ≤ ∫ θ in (0 : ℝ)..Real.pi, |g d θ - 1| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..Real.pi, (ε / (2 * Real.pi)) :=
            intervalIntegral.integral_mono_on Real.pi_pos.le
              (hint_g.sub intervalIntegrable_const).abs
              intervalIntegrable_const (fun θ hθ ↦ hD₀ d hdD₀ θ hθ)
      _ = ε / 2 := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            field_simp [Real.pi_pos.ne']
      _ < ε := half_lt_self hε
  have hnum_lim :
      Tendsto (fun d : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, g d θ * Real.cos θ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp (hg_unif (ε / (2 * Real.pi)) (by positivity))
    refine ⟨max (R + 1) D₀, fun d hd ↦ ?_⟩
    have hdR : R < d := by linarith [le_max_left (R + 1) D₀]
    have hdD₀ : D₀ ≤ d := le_trans (le_max_right _ _) hd
    have hint_g : IntervalIntegrable (g d) volume 0 Real.pi :=
      (hg_cont d hdR).intervalIntegrable 0 Real.pi
    have hint_gcos : IntervalIntegrable (fun θ ↦ g d θ * Real.cos θ) volume 0 Real.pi :=
      ((hg_cont d hdR).mul Real.continuous_cos).intervalIntegrable 0 Real.pi
    have hint_cos : IntervalIntegrable Real.cos volume 0 Real.pi :=
      Real.continuous_cos.intervalIntegrable 0 Real.pi
    have hsub_eq : (∫ θ in (0 : ℝ)..Real.pi, g d θ * Real.cos θ) - 0 =
        ∫ θ in (0 : ℝ)..Real.pi, (g d θ - 1) * Real.cos θ := by
      have hcos_zero : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ) = 0 := by simp
      calc
        (∫ θ in (0 : ℝ)..Real.pi, g d θ * Real.cos θ) - 0
            = (∫ θ in (0 : ℝ)..Real.pi, g d θ * Real.cos θ) -
                ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ := by rw [hcos_zero]
        _ = ∫ θ in (0 : ℝ)..Real.pi, (g d θ * Real.cos θ - Real.cos θ) :=
            (intervalIntegral.integral_sub hint_gcos hint_cos).symm
        _ = ∫ θ in (0 : ℝ)..Real.pi, (g d θ - 1) * Real.cos θ := by
            congr 1; ext θ; ring
    rw [Real.dist_eq, hsub_eq]
    calc
      |∫ θ in (0 : ℝ)..Real.pi, (g d θ - 1) * Real.cos θ|
          ≤ ∫ θ in (0 : ℝ)..Real.pi, |(g d θ - 1) * Real.cos θ| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..Real.pi, (ε / (2 * Real.pi)) := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hint_g.sub intervalIntegrable_const).mul_continuousOn
                Real.continuous_cos.continuousOn).abs
              intervalIntegrable_const fun θ hθ ↦ ?_
            rw [abs_mul]
            calc
              |g d θ - 1| * |Real.cos θ| ≤ (ε / (2 * Real.pi)) * 1 :=
                mul_le_mul (hD₀ d hdD₀ θ hθ) (Real.abs_cos_le_one θ) (abs_nonneg _)
                  (by positivity)
              _ = ε / (2 * Real.pi) := mul_one _
      _ = ε / 2 := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            field_simp [Real.pi_pos.ne']
      _ < ε := half_lt_self hε
  have hdiv : Tendsto (fun d : ℝ ↦ (∫ θ in (0 : ℝ)..Real.pi, g d θ * Real.cos θ) /
      (∫ θ in (0 : ℝ)..Real.pi, g d θ)) atTop (𝓝 (0 / Real.pi)) :=
    hnum_lim.div hden_lim Real.pi_ne_zero
  rwa [zero_div] at hdiv

end Papers.arxiv_2304_13640
