module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junkai Zhang, Tharmalingam Ratnarajah,
   "Performance Analysis of In-Band-Full-Duplex Multi-Cell Wideband IAB Networks",
   arXiv:2305.04615 (v1), https://arxiv.org/abs/2305.04615, DOI:
   https://doi.org/10.1109/ACCESS.2024.3382719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Papers.arxiv_2305_04615.SystemModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Contact Distance Distributions and Conditional Palm Thinning Probability

This module formalizes Lemma 1 (Eqs. 15–16), Lemma 2 (Eqs. 17–18), and Appendix C Lemma 3
(Eq. 30) of `arXiv:2305.04615v1`.

## Main declarations

- `Papers.«arxiv-2305.04615».planarRadialMeasure`: intensity measure on `ℝ × ℝ` with radial
  density `λ(‖x‖)` (`2 * π * x * λ(x)` in polar coordinates).
- `Papers.«arxiv-2305.04615».planarRadialMeasure_ball_eq_ennreal`, `pppContactCdf`,
  `pppContactPdf`, `pppVoidProb_ball_eq`, `hasDerivAt_pppContactCdf`, `pppContactCdf_const`,
  `pppContactPdf_nonneg`: **Lemma 1** (`access.tex` Eqs. 15–16), proving via
  `TauCeti.Probability.IsPoissonRandomMeasure.voidProb_eq` and `lintegral_comp_polarCoord_symm`
  that the PPP contact distance CDF and PDF satisfy
  `F(r) = 1 - exp (-∫_0^r 2π x λ(x) dx)` and `F'(r) = 2π r λ(r) exp (-∫_0^r 2π x λ(x) dx)`.
- `Papers.«arxiv-2305.04615».mhcppContactCdf`, `mhcppContactPdf`, `mhcppContactExponent`,
  `mhcppContactCdf_continuous_at_split`, `hasDerivAt_mhcppContactCdf_right`: **Lemma 2**
  (`access.tex` Eqs. 17–18), defining the piecewise PPP-to-MHCPP contact distance CDF/PDF and
  proving continuity at `r = ξ / 2` and exact derivative `f = F'` (identifying the notation typos
  in `access.tex` Eq. 18, see `README.md#formalization-notes`).
- `Papers.«arxiv-2305.04615».mhcppCondPalmKappa`, `mhcppCondPalmThinning`,
  `mhcppCondPalmThinning_of_two_mul_le`, `mhcppCondPalmThinning_of_lt`: **Lemma 3**
  (`access.tex` Appendix C, Eq. 30), the conditional Palm thinning probability `ρ_M(r₀)` with
  intersection lens area `κ(r₀)`.

## Source correspondence

- `access.tex` Section V-A, Lemma 1, Eqs. (15)–(16): PPP contact distance CDF and PDF.
- `access.tex` Section V-A, Lemma 2, Eqs. (17)–(18): piecewise PPP-to-MHCPP contact distance
  CDF and PDF.
- `access.tex` Appendix C (`\label{lem3}`), Lemma 3, Eq. (30): conditional Palm thinning
  probability `ρ_M(r₀)`.

## Formalization notes

- In `access.tex` Eq. (16) (Lemma 1 PDF), the factor `r_{s,i}` inside `2 * π * r_{s,i} * λ_{s,i}`
  is omitted in print; the rigorous derivative of Eq. (15) carries `x` (proved in
  `hasDerivAt_pppContactCdf`).
- In `access.tex` Eq. (18) (Lemma 2 PDF), the second branch prints `2πλ_m r_m (2r/ξ)^{ϱ-2}`
  followed by `e^{...}` without `\exp`, and omits the factor `r` vs `r_m`; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_04615

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Lemma 1: PPP Radial Void Probability, Contact Distance CDF, and PDF (Eqs. 15–16) -/

/-- Planar radial intensity measure on `ℝ × ℝ` with density `x ↦ λ(‖x‖)` (`2π x λ(x)` in polar
coordinates). -/
noncomputable def planarRadialMeasure (lam : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p ↦ ENNReal.ofReal (lam (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))

/-- Polar-coordinate identity for the intensity of the centered disk `B(0, r)` (`r ≥ 0`) under
`planarRadialMeasure lam`: `Λ(B(0, r)) = ∫ x in 0..r, 2π x λ(x) dx` whenever `lam` is
nonnegative and measurable. -/
theorem planarRadialMeasure_ball_eq_ennreal {lam : ℝ → ℝ} (hlam_cont : Continuous lam)
    (hlam_nonneg : ∀ x, 0 ≤ lam x) {r : ℝ} (hr : 0 ≤ r) :
    planarRadialMeasure lam {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ r} =
      ENNReal.ofReal (2 * Real.pi * ∫ x in (0 : ℝ)..r, x * lam x) := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ r}
  have hB_meas : MeasurableSet B :=
    measurableSet_le (Measurable.sqrt ((measurable_fst.pow_const 2).add
      (measurable_snd.pow_const 2))) measurable_const
  rw [planarRadialMeasure, withDensity_apply _ hB_meas, ← lintegral_indicator hB_meas]
  have h_polar :=
    lintegral_comp_polarCoord_symm
      (B.indicator fun p ↦ ENNReal.ofReal (lam (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))))
  rw [← h_polar]
  have hintegrand :
      ∀ p ∈ polarCoord.target,
        ENNReal.ofReal p.1 •
          B.indicator (fun q ↦ ENNReal.ofReal (lam (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))))
            (polarCoord.symm p) =
          (Set.Ioc 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
            (fun q ↦ ENNReal.ofReal (q.1 * lam q.1)) p := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    have hρ0 : 0 < ρ := hρ
    have hθ0 : -Real.pi < θ ∧ θ < Real.pi := hθ
    have hnorm : Real.sqrt ((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2) = ρ := by
      have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
        calc
          (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
            = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = ρ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = ρ ^ 2 := mul_one _
      rw [hsq, Real.sqrt_sq hρ0.le]
    simp only [polarCoord_symm_apply, smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo, B]
    rw [hnorm]
    by_cases hle : ρ ≤ r
    · simp only [hle, hρ0, hθ0.1, hθ0.2, and_self, ↓reduceIte]
      rw [← ENNReal.ofReal_mul hρ0.le]
    · simp [hle]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hintegrand]
  have hsub : Set.Ioc 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    exact ⟨hρ.1, hθ⟩
  rw [setLIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
  have hinter : Set.Ioc 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi ∩ polarCoord.target =
      Set.Ioc 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi := Set.inter_eq_left.mpr hsub
  rw [hinter]
  have hprod :
      ∫⁻ (p : ℝ × ℝ) in Set.Ioc 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * lam p.1) =
      (∫⁻ ρ in Set.Ioc 0 r, ENNReal.ofReal (ρ * lam ρ)) *
        ∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    conv_lhs => rw [hvol, ← Measure.prod_restrict]
    simpa only [mul_one] using
      lintegral_prod_mul (μ := volume.restrict (Set.Ioc 0 r))
        (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
        (f := fun ρ ↦ ENNReal.ofReal (ρ * lam ρ)) (g := fun _ ↦ (1 : ℝ≥0∞))
        (ENNReal.continuous_ofReal.comp (continuous_id'.mul hlam_cont)).measurable.aemeasurable
        aemeasurable_const
  rw [hprod]
  have hθ_len :
      ∫⁻ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) = ENNReal.ofReal (2 * Real.pi) := by
    simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ioo, one_mul]
    congr 1
    ring
  rw [hθ_len, mul_comm]
  have hcont_mul : Continuous (fun ρ : ℝ ↦ ρ * lam ρ) := continuous_id'.mul hlam_cont
  have hint_ion : IntegrableOn (fun ρ : ℝ ↦ ρ * lam ρ) (Set.Ioc 0 r) volume :=
    hcont_mul.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn_ion : ∀ᵐ ρ ∂volume.restrict (Set.Ioc 0 r), 0 ≤ ρ * lam ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    exact mul_nonneg hρ.1.le (hlam_nonneg ρ)
  have hint_pos :
      ∫⁻ ρ in Set.Ioc 0 r, ENNReal.ofReal (ρ * lam ρ) =
        ENNReal.ofReal (∫ ρ in (0 : ℝ)..r, ρ * lam ρ) := by
    rw [intervalIntegral.integral_of_le hr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      hint_ion hnn_ion]
  rw [hint_pos, ← ENNReal.ofReal_mul (mul_nonneg two_pos.le Real.pi_pos.le)]

/-- Contact distance CDF `F_R(r) = 1 - exp (-∫_0^r 2π x λ(x) dx)` (`access.tex` Eq. 15). -/
noncomputable def pppContactCdf (lam : ℝ → ℝ) (r : ℝ) : ℝ :=
  1 - Real.exp (-∫ x in (0 : ℝ)..r, 2 * Real.pi * x * lam x)

/-- Exact contact distance PDF `f_R(r) = 2π r λ(r) exp (-∫_0^r 2π x λ(x) dx)`
(`access.tex` Eq. 16 corrected with radial factor `r`). -/
noncomputable def pppContactPdf (lam : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * Real.pi * r * lam r * Real.exp (-∫ x in (0 : ℝ)..r, 2 * Real.pi * x * lam x)

/-- For a Poisson random measure `N` on `ℝ × ℝ` with radial intensity `planarRadialMeasure lam`,
the void probability of the disk `B(0, r)` (`r ≥ 0`) equals `1 - pppContactCdf lam r`
(`access.tex` Eq. 15, Lemma 1). -/
theorem pppVoidProb_ball_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ)} {lam : ℝ → ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (planarRadialMeasure lam))
    (hlam_cont : Continuous lam) (hlam_nonneg : ∀ x, 0 ≤ lam x) {r : ℝ} (hr : 0 ≤ r) :
    P.voidProb N {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ r} =
      ENNReal.ofReal (1 - pppContactCdf lam r) := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ r}
  have hB_meas : MeasurableSet B :=
    measurableSet_le (Measurable.sqrt ((measurable_fst.pow_const 2).add
      (measurable_snd.pow_const 2))) measurable_const
  rw [hN.voidProb_eq hB_meas, planarRadialMeasure_ball_eq_ennreal hlam_cont hlam_nonneg hr]
  have hint_nonneg : 0 ≤ 2 * Real.pi * ∫ x in (0 : ℝ)..r, x * lam x := by
    refine mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) ?_
    exact intervalIntegral.integral_nonneg hr fun x hx ↦ mul_nonneg hx.1 (hlam_nonneg x)
  have hconv :
      (ENNReal.expNeg (ENNReal.ofReal (2 * Real.pi * ∫ x in (0 : ℝ)..r, x * lam x)) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (-(2 * Real.pi * ∫ x in (0 : ℝ)..r, x * lam x))) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hint_nonneg, ENNReal.expNeg_coe,
      ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]
    simp [ENNReal.coe_nnreal_eq]
  rw [hconv, pppContactCdf]
  have hmul :
      2 * Real.pi * ∫ x in (0 : ℝ)..r, x * lam x = ∫ x in (0 : ℝ)..r, 2 * Real.pi * x * lam x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [← hmul]
  ring_nf

/-- Fundamental theorem of calculus for Lemma 1 (`access.tex` Eqs. 15–16): whenever `lam` is
continuous, `F_R'(r) = 2π r λ(r) exp (-∫_0^r 2π x λ(x) dx) = pppContactPdf lam r`. -/
theorem hasDerivAt_pppContactCdf {lam : ℝ → ℝ} (hlam : Continuous lam) (r : ℝ) :
    HasDerivAt (pppContactCdf lam) (pppContactPdf lam r) r := by
  have hcont : Continuous (fun x : ℝ ↦ 2 * Real.pi * x * lam x) := by fun_prop
  have hI : HasDerivAt (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, 2 * Real.pi * x * lam x)
      (2 * Real.pi * r * lam r) r :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
      (hcont.stronglyMeasurableAtFilter volume (nhds r)) hcont.continuousAt
  have hExp : HasDerivAt
      (fun t : ℝ ↦ Real.exp (-∫ x in (0 : ℝ)..t, 2 * Real.pi * x * lam x))
      (Real.exp (-∫ x in (0 : ℝ)..r, 2 * Real.pi * x * lam x) * -(2 * Real.pi * r * lam r)) r :=
    hI.neg.exp
  have hSub := (hasDerivAt_const r (1 : ℝ)).sub hExp
  convert hSub using 1
  · ext t; rfl
  · simp only [pppContactPdf]
    ring

/-- **Erratum counterexample (`access.tex` Lemma 1 Eq. 16, line 343)**: the printed PDF
`2π λ(r) exp (-∫_0^r 2π x λ(x) dx)` omits the radial Jacobian factor `r`. At unit intensity
`λ(x) = 1` and `r = 2`, the printed formula differs strictly from the true derivative
`pppContactPdf (fun _ ↦ 1) 2`. -/
theorem erratum_lemma1_pdf_counterexample :
    2 * Real.pi * (1 : ℝ) * Real.exp (-∫ x in (0 : ℝ)..2, 2 * Real.pi * x * 1) ≠
      pppContactPdf (fun _ ↦ 1) 2 := by
  rw [pppContactPdf]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp (-∫ x in (0 : ℝ)..2, 2 * Real.pi * x * 1) := Real.exp_pos _
  intro h
  have h1 :
      2 * Real.pi * (1 : ℝ) * Real.exp (-∫ x in (0 : ℝ)..2, 2 * Real.pi * x * 1) <
        2 * Real.pi * 2 * (1 : ℝ) * Real.exp (-∫ x in (0 : ℝ)..2, 2 * Real.pi * x * 1) := by
    nlinarith
  linarith

/-! ### Lemma 2: Piecewise PPP-to-MHCPP Contact Distance CDF and PDF (Eqs. 17–18) -/

/-- Piece-wise contact distance CDF `F_{R_{x_m, 0}}(r_m)` from a PPP point to an independent
MHCPP of density `λₘ`, hard-core distance `ξ`, and shape parameter `ϱ` (`access.tex` Eq. 17). -/
noncomputable def mhcppContactCdf (lamM xi varrho r : ℝ) : ℝ :=
  if r ≤ xi / 2 then Real.pi * lamM * r ^ 2
  else
    1 - ((4 - Real.pi * lamM * xi ^ 2) / 4) *
      Real.exp (2 * Real.pi * lamM * xi ^ 2 * (1 - (2 * r / xi) ^ varrho) /
        (varrho * (4 - Real.pi * lamM * xi ^ 2)))

/-- Exact derivative PDF `f_{R_{x_m, 0}}(r_m)` of the piece-wise MHCPP contact distance CDF
(`access.tex` Eq. 18 corrected with `r_m` in place of the typo `r`). -/
noncomputable def mhcppContactPdf (lamM xi varrho r : ℝ) : ℝ :=
  if r ≤ xi / 2 then 2 * Real.pi * lamM * r
  else
    2 * Real.pi * lamM * r * (2 * r / xi) ^ (varrho - 2) *
      Real.exp (2 * Real.pi * lamM * xi ^ 2 * (1 - (2 * r / xi) ^ varrho) /
        (varrho * (4 - Real.pi * lamM * xi ^ 2)))

/-- Empirical fit exponent `ϱ ≈ 0.3686 (λₘ π ξ^2)^2 + 0.0985 λₘ π ξ^2 + 2` from
`access.tex` Lemma 2 (`\cite{8060551}`). -/
noncomputable def mhcppContactExponent (lamM xi : ℝ) : ℝ :=
  (3686 / 10000 : ℝ) * (lamM * Real.pi * xi ^ 2) ^ 2 +
    (985 / 10000 : ℝ) * (lamM * Real.pi * xi ^ 2) + 2

/-- Continuity matching of the two branches of `mhcppContactCdf` at `r = ξ / 2` when `ξ ≠ 0`
(`access.tex` Eq. 17). -/
theorem mhcppContactCdf_continuous_at_split {lamM xi varrho : ℝ} (hxi : xi ≠ 0) :
    Real.pi * lamM * (xi / 2) ^ 2 =
      1 - ((4 - Real.pi * lamM * xi ^ 2) / 4) *
        Real.exp (2 * Real.pi * lamM * xi ^ 2 * (1 - (2 * (xi / 2) / xi) ^ varrho) /
          (varrho * (4 - Real.pi * lamM * xi ^ 2))) := by
  have h1 : 2 * (xi / 2) / xi = 1 := by field_simp [hxi]
  rw [h1, Real.one_rpow, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]
  ring

/-- Derivative check on the right branch `r > ξ / 2` of Lemma 2: `F'_2(r) = f_2(r)` when
`ξ > 0`, `ϱ ≠ 0`, and `4 - π λₘ ξ^2 ≠ 0`. -/
theorem hasDerivAt_mhcppContactCdf_right {lamM xi varrho r : ℝ} (hxi : 0 < xi)
    (hvar : varrho ≠ 0) (hpack : 4 - Real.pi * lamM * xi ^ 2 ≠ 0) (hr : xi / 2 < r) :
    HasDerivAt
      (fun t : ℝ ↦ 1 - ((4 - Real.pi * lamM * xi ^ 2) / 4) *
        Real.exp (2 * Real.pi * lamM * xi ^ 2 * (1 - (2 * t / xi) ^ varrho) /
          (varrho * (4 - Real.pi * lamM * xi ^ 2))))
      (2 * Real.pi * lamM * r * (2 * r / xi) ^ (varrho - 2) *
        Real.exp (2 * Real.pi * lamM * xi ^ 2 * (1 - (2 * r / xi) ^ varrho) /
          (varrho * (4 - Real.pi * lamM * xi ^ 2)))) r := by
  have hr_pos : 0 < r := lt_trans (div_pos hxi two_pos) hr
  have hbase_pos : 0 < 2 * r / xi := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / xi) (2 / xi) r := by
    have h0 := (hasDerivAt_id r).const_mul (2 / xi)
    convert h0 using 1
    · ext t; simp only [id_eq]; ring
    · simp
  have hpow : HasDerivAt (fun t : ℝ ↦ (2 * t / xi) ^ varrho)
      (varrho * (2 * r / xi) ^ (varrho - 1) * (2 / xi)) r := by
    have hp := HasDerivAt.rpow_const hlin (p := varrho) (Or.inl hbase_pos.ne')
    convert hp using 1
    ring
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - (2 * t / xi) ^ varrho)
      (-(varrho * (2 * r / xi) ^ (varrho - 1) * (2 / xi))) r := by
    convert (hasDerivAt_const r 1).sub hpow using 1
    ring
  have hexpArg : HasDerivAt
      (fun t : ℝ ↦ 2 * Real.pi * lamM * xi ^ 2 * (1 - (2 * t / xi) ^ varrho) /
        (varrho * (4 - Real.pi * lamM * xi ^ 2)))
      ((2 * Real.pi * lamM * xi ^ 2 / (varrho * (4 - Real.pi * lamM * xi ^ 2))) *
        (-(varrho * (2 * r / xi) ^ (varrho - 1) * (2 / xi)))) r := by
    have := hsub.const_mul
      (2 * Real.pi * lamM * xi ^ 2 / (varrho * (4 - Real.pi * lamM * xi ^ 2)))
    convert this using 1
    ext t
    ring
  have hexp := hexpArg.exp
  have hfull :=
    (hasDerivAt_const r (1 : ℝ)).sub (hexp.const_mul ((4 - Real.pi * lamM * xi ^ 2) / 4))
  convert hfull using 1
  have hrpow : (2 * r / xi) ^ (varrho - 1) = (2 * r / xi) * (2 * r / xi) ^ (varrho - 2) := by
    have hsplit : varrho - 1 = 1 + (varrho - 2) := by ring
    rw [hsplit, Real.rpow_add hbase_pos, Real.rpow_one]
  rw [hrpow]
  field_simp [hxi.ne', hvar, hpack]
  ring

/-! ### Appendix C Lemma 3: Conditional Palm Thinning Probability (Eq. 30) -/

/-- Lens area `κ(r₀) = 2πξ² - 2ξ² arccos(r₀/(2ξ)) + r₀ √(ξ² - r₀²/4)` of the union of two
hard-core disks of radius `ξ` at separation `r₀` (`access.tex` Eq. 30). -/
noncomputable def mhcppCondPalmKappa (xi r0 : ℝ) : ℝ :=
  2 * Real.pi * xi ^ 2 - 2 * xi ^ 2 * Real.arccos (r0 / (2 * xi)) +
    r0 * Real.sqrt (xi ^ 2 - r0 ^ 2 / 4)

/-- Conditional Palm thinning probability `ρ_M(r₀)` (`access.tex` Appendix C, Lemma 3, Eq. 30). -/
noncomputable def mhcppCondPalmThinning (xi lamParent r0 : ℝ) : ℝ :=
  if xi ≤ r0 ∧ r0 < 2 * xi then
    let kappa := mhcppCondPalmKappa xi r0
    (2 / (lamParent * (kappa - Real.pi * xi ^ 2))) *
      (1 - (Real.pi * xi ^ 2 * lamParent * (1 - Real.exp (-lamParent * kappa))) /
        (lamParent * kappa * (1 - Real.exp (-Real.pi * xi ^ 2 * lamParent))))
  else if 2 * xi ≤ r0 then
    mhcppRetentionProb xi lamParent
  else 0

theorem pppContactCdf_def (lam : ℝ → ℝ) (r : ℝ) :
    pppContactCdf lam r = 1 - Real.exp (-∫ x in (0 : ℝ)..r, 2 * Real.pi * x * lam x) := by
  unfold pppContactCdf; rfl

theorem pppContactPdf_def (lam : ℝ → ℝ) (r : ℝ) :
    pppContactPdf lam r =
      2 * Real.pi * r * lam r * Real.exp (-∫ x in (0 : ℝ)..r, 2 * Real.pi * x * lam x) := by
  unfold pppContactPdf; rfl

theorem pppContactCdf_const (lam0 r : ℝ) :
    pppContactCdf (fun _ ↦ lam0) r = 1 - Real.exp (-Real.pi * lam0 * r ^ 2) := by
  rw [pppContactCdf_def]
  have hlin : (∫ x in (0 : ℝ)..r, 2 * Real.pi * x * lam0) = Real.pi * lam0 * r ^ 2 := by
    have hmul :
        (∫ x in (0 : ℝ)..r, 2 * Real.pi * x * lam0) =
          (2 * Real.pi * lam0) * ∫ x in (0 : ℝ)..r, x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    rw [hmul, integral_id]
    ring
  rw [hlin]
  ring_nf

theorem pppContactPdf_nonneg {lam : ℝ → ℝ} (hlam : ∀ x, 0 ≤ lam x) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ pppContactPdf lam r := by
  rw [pppContactPdf_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) hr) (hlam r))
    (Real.exp_nonneg _)

/-- At separation `r₀ ≥ 2ξ`, two hard-core disks are disjoint, so the conditional Palm thinning
probability equals the unconditional Type II MHCPP retention probability `ρ` (`access.tex`
Appendix C, Lemma 3, Eq. 30). -/
theorem mhcppCondPalmThinning_of_two_mul_le {xi lamParent r0 : ℝ} (hr0 : 2 * xi ≤ r0) :
    mhcppCondPalmThinning xi lamParent r0 = mhcppRetentionProb xi lamParent := by
  rw [mhcppCondPalmThinning]
  split_ifs with h1
  · exact absurd h1.2 (not_lt_of_ge hr0)
  · rfl

/-- Inside the hard-core radius `r₀ < ξ` (and `r₀ < 2ξ`), the conditional Palm thinning
probability vanishes (`access.tex` Appendix C, Lemma 3, Eq. 30). -/
theorem mhcppCondPalmThinning_of_lt {xi lamParent r0 : ℝ} (hr0 : r0 < xi) (hr0' : r0 < 2 * xi) :
    mhcppCondPalmThinning xi lamParent r0 = 0 := by
  rw [mhcppCondPalmThinning]
  split_ifs with h1 h2
  · exact absurd h1.1 (not_le_of_gt hr0)
  · exact absurd h2 (not_le_of_gt hr0')
  · rfl

end Papers.arxiv_2305_04615
