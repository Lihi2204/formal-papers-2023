module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripides Georgiades, Michael J. S. Lowe,
   Richard V. Craster, "Computing leaky Lamb waves for waveguides between elastic half-spaces
   using spectral collocation", arXiv:2306.10064 (v2), https://arxiv.org/abs/2306.10064v2, DOI:
   https://doi.org/10.1121/10.0024467. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RobinTransmission
public import Papers.arxiv_2306_10064.RadiationAndComplexPath

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Relationship to Perfectly Matched Layers (PMLs)

Formalization of the Appendix (`\appendix* \section{Relationship to PMLs}`) of
`arXiv:2306.10064v2` under standard Lean axioms, connecting Berenger's power-law PML conductivity,
complex coordinate stretching, Skelton et al. (2007) quadratic-or-higher interface smoothness, the
1D stretched-coordinate `ODE.pmlCoord` / `ODE.pmlStretch` API, and the constant-PML (`n = 0`)
equivalence with the complex rational Chebyshev coordinate map `chebyshevRightMap`.

## Main declarations

- `berengerConductivity` (`berengerConductivity_def`, `berengerConductivity_apply`,
  `berengerConductivity_zero_deg`, `berengerConductivity_zero_of_pos`,
  `hasDerivAt_berengerConductivity`, `hasDerivAt_berengerConductivity_zero`,
  `deriv_berengerConductivity_zero`, `hasDerivAt_berengerConductivity_one`,
  `deriv_berengerConductivity_one`, `berengerConductivity_interface_contrast`): Berenger's
  power-law conductivity `σ_m (r / δ)^n`, interface vanishing for `1 ≤ n`, derivative vanishing at
  `r = 0` for `2 ≤ n` (Skelton et al. 2007 quadratic+ condition), and sharp interface contrast
  with `n = 0` (`σ_m`) and `n = 1` (`σ_m / δ`).
- `pmlStretchingFactor` (`pmlStretchingFactor_def`, `pmlStretchingFactor_apply`,
  `pmlStretchingFactor_of_nonneg`, `pmlStretchingFactor_of_neg`,
  `pmlStretchingFactor_eq_inv_ode_pmlStretch`, `pmlStretchingFactor_im_pos_of_im_pos`,
  `pmlStretchingFactor_im_pos`, `pmlStretchingFactor_berenger_im_pos`): piecewise complex
  stretching factor `1 + (i / ω) σ(r)` inside the PML (`0 ≤ r`) and `1` elsewhere, its relation
  to `(ODE.pmlStretch (i / ω) σ (-r))⁻¹`, and strict positivity of its imaginary part.
- `pmlStretchedCoord` (`pmlStretchedCoord_def`, `pmlStretchedCoord_apply`,
  `pmlStretchedCoord_zero`, `pmlStretchedCoord_eq_neg_ode_pmlCoord`,
  `pmlStretchedCoord_stretchingFactor_eq_neg_ode_pmlCoord`, `pmlStretchedCoord_berenger`): complex
  coordinate stretching attached at `y = d`, exact correspondence with `-ODE.pmlCoord`, and
  closed-form polynomial integral formula for Berenger conductivity.
- `constantPmlConductivity` (`constantPmlConductivity_def`, `constantPmlConductivity_apply`,
  `one_add_I_div_omega_mul_constantPmlConductivity`, `pmlStretchedCoord_constant_formula`,
  `pmlStretchedCoord_constant`, `pmlStretchedCoord_constant_comp_chebyshevRightMap`,
  `pmlStretchedCoord_constant_cglNode`, `rightPartialWave_pmlStretchedCoord_zero`,
  `rightPartialWave_pmlStretchedCoord_constant`, `hasExteriorRayDecay_constantPml_real_iff`,
  `hasExteriorRayDecay_constantPml_real_threshold`, `constantPmlConductivity_tenI`,
  `pmlStretchingFactor_tenI_im`, `hasExteriorRayDecay_tenI_of_re_pos`,
  `constantPml_real_vs_complex_witness`): constant PML (`n = 0`) equivalence with
  `chebyshevRightMap` under `σ_m = -i ω (ζ - 1)`, zero interface impedance mismatch at `r = 0`,
  real-conductivity decay threshold versus unconditional decay for `0 < Re(k_y)` at `ζ = 10 i`.

## Source correspondence

Corresponds to `ManuscriptArxiv.tex` (`arXiv:2306.10064v2`),
Appendix (`\appendix* \section{Relationship to PMLs}`, lines 392–439):
-  (line 398) and Skelton et al. (2007) `n ≥ 2` condition (line 425):
  `berengerConductivity`, `berengerConductivity_zero_of_pos`, `deriv_berengerConductivity_zero`,
  `deriv_berengerConductivity_one`, `berengerConductivity_interface_contrast`.
- , ,  (lines 406–421):
  `pmlStretchingFactor`, `pmlStretchingFactor_im_pos`, `pmlStretchedCoord`,
  `pmlStretchedCoord_eq_neg_ode_pmlCoord`, `pmlStretchedCoord_berenger`.
- , , and connection to
  (lines 430–439): `constantPmlConductivity`, `one_add_I_div_omega_mul_constantPmlConductivity`,
  `pmlStretchedCoord_constant`, `pmlStretchedCoord_constant_comp_chebyshevRightMap`,
  `rightPartialWave_pmlStretchedCoord_zero`, `hasExteriorRayDecay_constantPml_real_iff`,
  `constantPml_real_vs_complex_witness`.
-/

public section

namespace Papers.arxiv_2306_10064

open Polynomial.Chebyshev
open scoped Topology

/-! ### Berenger Power-Law Conductivity and Interface Smoothness -/

/-- Berenger's power-law PML conductivity `σ(r) = σ_m (r / δ)^n`. -/
noncomputable def berengerConductivity (σm : ℂ) (δ : ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  σm * ((r : ℂ) / (δ : ℂ)) ^ n

/-- Definitional unfolding of `berengerConductivity`. -/
lemma berengerConductivity_def (σm : ℂ) (δ : ℝ) (n : ℕ) :
    berengerConductivity σm δ n = fun r : ℝ ↦ σm * ((r : ℂ) / (δ : ℂ)) ^ n := by rfl

/-- Evaluation formula for `berengerConductivity`. -/
@[simp, grind =]
lemma berengerConductivity_apply (σm : ℂ) (δ : ℝ) (n : ℕ) (r : ℝ) :
    berengerConductivity σm δ n r = σm * ((r : ℂ) / (δ : ℂ)) ^ n := by rfl

/-- Constant (`n = 0`) Berenger conductivity equals `σ_m` identically. -/
theorem berengerConductivity_zero_deg (σm : ℂ) (δ r : ℝ) :
    berengerConductivity σm δ 0 r = σm := by
  simp [berengerConductivity_apply]

/-- Interface vanishing `σ(0) = 0` for positive power-law degree `1 ≤ n`. -/
theorem berengerConductivity_zero_of_pos (σm : ℂ) (δ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    berengerConductivity σm δ n 0 = 0 := by
  rw [berengerConductivity_apply, Complex.ofReal_zero, zero_div, zero_pow (by omega), mul_zero]

/-- Continuity of `berengerConductivity σm δ n` on `ℝ`. -/
theorem continuous_berengerConductivity (σm : ℂ) (δ : ℝ) (n : ℕ) :
    Continuous (berengerConductivity σm δ n) := by
  unfold berengerConductivity
  exact continuous_const.mul ((Complex.continuous_ofReal.div_const (δ : ℂ)).pow n)

/-- General pointwise derivative of `berengerConductivity`. -/
theorem hasDerivAt_berengerConductivity (σm : ℂ) (δ : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (berengerConductivity σm δ n)
      ((n : ℂ) * σm * ((r : ℂ) / (δ : ℂ)) ^ (n - 1) / (δ : ℂ)) r := by
  have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have hdiv : HasDerivAt (fun x : ℝ ↦ (x : ℂ) / (δ : ℂ)) (1 / (δ : ℂ)) r := by
    simpa [one_div] using hof.div_const (δ : ℂ)
  have hpow : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) / (δ : ℂ)) ^ n)
      ((n : ℂ) * ((r : ℂ) / (δ : ℂ)) ^ (n - 1) * (1 / (δ : ℂ))) r := hdiv.pow n
  have hmul : HasDerivAt (berengerConductivity σm δ n)
      (σm * ((n : ℂ) * ((r : ℂ) / (δ : ℂ)) ^ (n - 1) * (1 / (δ : ℂ)))) r := by
    simpa [berengerConductivity_def] using hpow.const_mul σm
  convert hmul using 1
  ring

/-- Interface derivative `HasDerivAt ... 0 0` for quadratic-or-higher degree `2 ≤ n`. -/
theorem hasDerivAt_berengerConductivity_zero (σm : ℂ) (δ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    HasDerivAt (berengerConductivity σm δ n) 0 0 := by
  have h := hasDerivAt_berengerConductivity σm δ n 0
  have hpow : ((0 : ℝ) : ℂ) / (δ : ℂ) = 0 := by simp
  rw [hpow, zero_pow (by omega : n - 1 ≠ 0)] at h
  simpa using h

/-- Interface derivative `deriv (berengerConductivity σm δ n) 0 = 0` for `2 ≤ n`. -/
theorem deriv_berengerConductivity_zero (σm : ℂ) (δ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    deriv (berengerConductivity σm δ n) 0 = 0 :=
  (hasDerivAt_berengerConductivity_zero σm δ hn).deriv

/-- Interface derivative `HasDerivAt ... (σ_m / δ) 0` for linear Berenger conductivity `n = 1`. -/
theorem hasDerivAt_berengerConductivity_one (σm : ℂ) (δ : ℝ) :
    HasDerivAt (berengerConductivity σm δ 1) (σm / (δ : ℂ)) 0 := by
  simpa using hasDerivAt_berengerConductivity σm δ 1 0

/-- Interface derivative `deriv (berengerConductivity σm δ 1) 0 = σ_m / δ` for `n = 1`. -/
theorem deriv_berengerConductivity_one (σm : ℂ) (δ : ℝ) :
    deriv (berengerConductivity σm δ 1) 0 = σm / (δ : ℂ) :=
  (hasDerivAt_berengerConductivity_one σm δ).deriv

/-- Interface smoothness contrast at `r = 0` for `σ_m ≠ 0` and `δ ≠ 0`: discontinuous jump
(`σ_m ≠ 0`) at `n = 0`, continuous with nonzero slope (`σ_m / δ ≠ 0`) at `n = 1`, and vanishing
value and slope for quadratic-or-higher degree `2 ≤ n`. -/
theorem berengerConductivity_interface_contrast {σm : ℂ} {δ : ℝ}
    (hσ : σm ≠ 0) (hδ : δ ≠ 0) :
    berengerConductivity σm δ 0 0 ≠ 0 ∧
      (berengerConductivity σm δ 1 0 = 0 ∧ deriv (berengerConductivity σm δ 1) 0 ≠ 0) ∧
      (∀ n : ℕ, 2 ≤ n → berengerConductivity σm δ n 0 = 0 ∧
        HasDerivAt (berengerConductivity σm δ n) 0 0 ∧
        deriv (berengerConductivity σm δ n) 0 = 0) := by
  refine ⟨by simp [hσ], ⟨berengerConductivity_zero_of_pos σm δ le_rfl, ?_⟩, fun n hn ↦ ?_⟩
  · rw [deriv_berengerConductivity_one]
    exact div_ne_zero hσ (Complex.ofReal_ne_zero.mpr hδ)
  · exact ⟨berengerConductivity_zero_of_pos σm δ (by omega),
      hasDerivAt_berengerConductivity_zero σm δ hn, deriv_berengerConductivity_zero σm δ hn⟩

/-! ### Complex Stretching Factor -/

/-- Piecewise complex stretching factor `γ(r) = 1 + (i / ω) σ(r)` inside the PML (`0 ≤ r`) and
`1` elsewhere (`r < 0`). -/
noncomputable def pmlStretchingFactor (ω : ℝ) (σ : ℝ → ℂ) (r : ℝ) : ℂ :=
  if 0 ≤ r then 1 + (Complex.I / (ω : ℂ)) * σ r else 1

/-- Definitional unfolding of `pmlStretchingFactor`. -/
lemma pmlStretchingFactor_def (ω : ℝ) (σ : ℝ → ℂ) :
    pmlStretchingFactor ω σ = fun r ↦ if 0 ≤ r then 1 + (Complex.I / (ω : ℂ)) * σ r else 1 := by
  rfl

/-- Evaluation formula for `pmlStretchingFactor`. -/
@[simp, grind =]
lemma pmlStretchingFactor_apply (ω : ℝ) (σ : ℝ → ℂ) (r : ℝ) :
    pmlStretchingFactor ω σ r = if 0 ≤ r then 1 + (Complex.I / (ω : ℂ)) * σ r else 1 := by
  rfl

/-- Inside the PML (`0 ≤ r`), `pmlStretchingFactor ω σ r = 1 + (i / ω) σ(r)`. -/
@[grind =]
theorem pmlStretchingFactor_of_nonneg (ω : ℝ) (σ : ℝ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    pmlStretchingFactor ω σ r = 1 + (Complex.I / (ω : ℂ)) * σ r := by
  simp [pmlStretchingFactor_apply, hr]

/-- Outside the PML (`r < 0`), `pmlStretchingFactor ω σ r = 1`. -/
@[grind =]
theorem pmlStretchingFactor_of_neg (ω : ℝ) (σ : ℝ → ℂ) {r : ℝ} (hr : r < 0) :
    pmlStretchingFactor ω σ r = 1 := by
  simp [pmlStretchingFactor_apply, hr.not_ge]

/-- Reciprocal bridge to `ODE.pmlStretch`: for `0 ≤ r`, `pmlStretchingFactor ω σ r` equals
`(ODE.pmlStretch (i / ω) σ (-r))⁻¹`. -/
theorem pmlStretchingFactor_eq_inv_ode_pmlStretch (ω : ℝ) (σ : ℝ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    pmlStretchingFactor ω σ r = (ODE.pmlStretch (Complex.I / (ω : ℂ)) σ (-r))⁻¹ := by
  rw [pmlStretchingFactor_of_nonneg ω σ hr, ODE.pmlStretch_inv, neg_neg]

/-- Strict positivity of `Im(γ(r))` inside the PML (`0 ≤ r`) whenever
`0 < Im((i / ω) σ(r))`. -/
theorem pmlStretchingFactor_im_pos_of_im_pos {ω : ℝ} {σ : ℝ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (him : 0 < ((Complex.I / (ω : ℂ)) * σ r).im) :
    0 < (pmlStretchingFactor ω σ r).im := by
  rw [pmlStretchingFactor_of_nonneg ω σ hr, Complex.add_im, Complex.one_im, zero_add]
  exact him

/-- Strict positivity of `Im(γ(r))` inside the PML (`0 ≤ r`) for `0 < ω` and
`0 < Re(σ(r))`. -/
theorem pmlStretchingFactor_im_pos {ω : ℝ} {σ : ℝ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hω : 0 < ω) (hre : 0 < (σ r).re) :
    0 < (pmlStretchingFactor ω σ r).im := by
  apply pmlStretchingFactor_im_pos_of_im_pos hr
  have hdiv : Complex.I / (ω : ℂ) = ((1 / ω : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [hdiv, mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  exact mul_pos (one_div_pos.mpr hω) hre

/-- Strict positivity of `Im(γ(r))` for Berenger conductivity inside `0 < r` when `0 < ω`,
`0 < δ`, and `0 < Re(σ_m)`. -/
theorem pmlStretchingFactor_berenger_im_pos {σm : ℂ} {δ ω r : ℝ} {n : ℕ}
    (hω : 0 < ω) (hδ : 0 < δ) (hr : 0 < r) (hσre : 0 < σm.re) :
    0 < (pmlStretchingFactor ω (berengerConductivity σm δ n) r).im := by
  have hre : (berengerConductivity σm δ n r).re = σm.re * (r / δ) ^ n := by
    rw [berengerConductivity_apply, ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact pmlStretchingFactor_im_pos hr.le hω (hre ▸ mul_pos hσre (pow_pos (div_pos hr hδ) n))

/-! ### Complex Coordinate Stretching and Bridge to `ODE.pmlCoord` -/

/-- Complex stretched coordinate `d + ∫_0^r γ(s) ds` attached at the interface `y = d`. -/
noncomputable def pmlStretchedCoord (d : ℝ) (γ : ℝ → ℂ) (r : ℝ) : ℂ :=
  (d : ℂ) + ∫ s in (0 : ℝ)..r, γ s

/-- Definitional unfolding of `pmlStretchedCoord`. -/
lemma pmlStretchedCoord_def (d : ℝ) (γ : ℝ → ℂ) :
    pmlStretchedCoord d γ = fun r ↦ (d : ℂ) + ∫ s in (0 : ℝ)..r, γ s := by rfl

/-- Evaluation formula for `pmlStretchedCoord`. -/
@[simp, grind =]
lemma pmlStretchedCoord_apply (d : ℝ) (γ : ℝ → ℂ) (r : ℝ) :
    pmlStretchedCoord d γ r = (d : ℂ) + ∫ s in (0 : ℝ)..r, γ s := by rfl

/-- At the interface `r = 0`, the stretched coordinate reduces exactly to `d`. -/
@[grind =]
theorem pmlStretchedCoord_zero (d : ℝ) (γ : ℝ → ℂ) :
    pmlStretchedCoord d γ 0 = (d : ℂ) := by
  simp [pmlStretchedCoord_apply]

/-- Bridge to `ODE.pmlCoord`: for `0 ≤ r` and `σ` continuous on `[0, r]`, the origin-attached
stretched coordinate with `γ(s) = 1 + α σ(s)` equals `-ODE.pmlCoord α σ (-r)`. -/
theorem pmlStretchedCoord_eq_neg_ode_pmlCoord (α : ℂ) {σ : ℝ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hcont : ContinuousOn σ (Set.Icc 0 r)) :
    pmlStretchedCoord 0 (fun s ↦ 1 + α * σ s) r = -ODE.pmlCoord α σ (-r) := by
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℂ)) MeasureTheory.volume 0 r :=
    intervalIntegrable_const
  have hiσ : IntervalIntegrable (fun s : ℝ ↦ α * σ s) MeasureTheory.volume 0 r :=
    (hcont.const_smul α).intervalIntegrable_of_Icc hr
  rw [pmlStretchedCoord_apply, Complex.ofReal_zero, zero_add,
    intervalIntegral.integral_add hi1 hiσ, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul, mul_one, intervalIntegral.integral_const_mul, ODE.pmlCoord_neg, neg_neg]

/-- Bridge from `pmlStretchingFactor` to `-ODE.pmlCoord`: for `0 ≤ r` and `σ` continuous on
`[0, r]`, `pmlStretchedCoord 0 (pmlStretchingFactor ω σ) r = -ODE.pmlCoord (i / ω) σ (-r)`. -/
theorem pmlStretchedCoord_stretchingFactor_eq_neg_ode_pmlCoord (ω : ℝ) {σ : ℝ → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hcont : ContinuousOn σ (Set.Icc 0 r)) :
    pmlStretchedCoord 0 (pmlStretchingFactor ω σ) r =
      -ODE.pmlCoord (Complex.I / (ω : ℂ)) σ (-r) := by
  have hcongr : ∫ s in (0 : ℝ)..r, pmlStretchingFactor ω σ s =
      ∫ s in (0 : ℝ)..r, (1 + (Complex.I / (ω : ℂ)) * σ s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr] at hs
    exact pmlStretchingFactor_of_nonneg ω σ hs.1
  calc
    pmlStretchedCoord 0 (pmlStretchingFactor ω σ) r
        = pmlStretchedCoord 0 (fun s ↦ 1 + (Complex.I / (ω : ℂ)) * σ s) r := by
            simp only [pmlStretchedCoord_apply, hcongr]
    _ = -ODE.pmlCoord (Complex.I / (ω : ℂ)) σ (-r) :=
          pmlStretchedCoord_eq_neg_ode_pmlCoord (Complex.I / (ω : ℂ)) hr hcont

/-- Exact closed-form stretched coordinate for Berenger power-law conductivity on `0 ≤ r`:
`d + r + (i / ω) σ_m (r^{n+1} / ((n + 1) δ^n))`. -/
theorem pmlStretchedCoord_berenger (d : ℝ) (σm : ℂ) {δ ω r : ℝ}
    (hr : 0 ≤ r) (hδ : δ ≠ 0) (hω : ω ≠ 0) (n : ℕ) :
    pmlStretchedCoord d (pmlStretchingFactor ω (berengerConductivity σm δ n)) r =
      (d : ℂ) + (r : ℂ) +
        (Complex.I / (ω : ℂ)) * σm *
          ((r : ℂ) ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * (δ : ℂ) ^ n)) := by
  have hcongr : ∫ s in (0 : ℝ)..r, pmlStretchingFactor ω (berengerConductivity σm δ n) s =
      ∫ s in (0 : ℝ)..r, (1 + (Complex.I / (ω : ℂ)) * berengerConductivity σm δ n s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr] at hs
    exact pmlStretchingFactor_of_nonneg ω (berengerConductivity σm δ n) hs.1
  let F : ℝ → ℂ := fun s ↦ (s : ℂ) +
    (Complex.I / (ω : ℂ)) * σm * ((s : ℂ) ^ (n + 1) / (((n + 1 : ℕ) : ℂ) * (δ : ℂ) ^ n))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt F (1 + (Complex.I / (ω : ℂ)) * berengerConductivity σm δ n s) s := by
    intro s _
    have hof : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hpow0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ (n + 1 - 1) * 1) s := hof.pow (n + 1)
    have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (s : ℂ) ^ n) s := by
      simpa using hpow0
    have hn1 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
    have hc : (((n + 1 : ℕ) : ℂ) * (δ : ℂ) ^ n) ≠ 0 := mul_ne_zero hn1 (pow_ne_zero n hδc)
    have hq := hpow.div_const (((n + 1 : ℕ) : ℂ) * (δ : ℂ) ^ n)
    have hm := hof.add (hq.const_mul ((Complex.I / (ω : ℂ)) * σm))
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    convert hm using 1
    rw [berengerConductivity_apply, div_pow]
    field_simp [hc, hn1, hδc, hωc]
  have hint : IntervalIntegrable
      (fun s ↦ 1 + (Complex.I / (ω : ℂ)) * berengerConductivity σm δ n s)
      MeasureTheory.volume 0 r := by
    have hcont :
        Continuous (fun s ↦ 1 + (Complex.I / (ω : ℂ)) * berengerConductivity σm δ n s) :=
      continuous_const.add (continuous_const.mul (continuous_berengerConductivity σm δ n))
    exact hcont.intervalIntegrable 0 r
  have hftc : ∫ s in (0 : ℝ)..r,
      (1 + (Complex.I / (ω : ℂ)) * berengerConductivity σm δ n s) = F r - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by simp [F]
  rw [pmlStretchedCoord_apply, hcongr, hftc, hF0, sub_zero]
  simp only [F]
  ring

/-! ### Constant PML Equivalence, Zero Interface Mismatch, and Decay Comparison -/

/-- Constant PML conductivity `σ_m = -i ω (ζ - 1)` matching a complex rational parameter `ζ`. -/
noncomputable def constantPmlConductivity (ω : ℝ) (ζ : ℂ) : ℂ :=
  -Complex.I * (ω : ℂ) * (ζ - 1)

/-- Definitional unfolding of `constantPmlConductivity`. -/
lemma constantPmlConductivity_def (ω : ℝ) (ζ : ℂ) :
    constantPmlConductivity ω ζ = -Complex.I * (ω : ℂ) * (ζ - 1) := by rfl

/-- Evaluation formula for `constantPmlConductivity`. -/
@[simp, grind =]
lemma constantPmlConductivity_apply (ω : ℝ) (ζ : ℂ) :
    constantPmlConductivity ω ζ = -Complex.I * (ω : ℂ) * (ζ - 1) := by rfl

/-- Exact algebraic cancellation `1 + (i / ω) (-i ω (ζ - 1)) = ζ` for `ω ≠ 0`. -/
theorem one_add_I_div_omega_mul_constantPmlConductivity {ω : ℝ} (hω : ω ≠ 0) (ζ : ℂ) :
    1 + (Complex.I / (ω : ℂ)) * constantPmlConductivity ω ζ = ζ := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [constantPmlConductivity_apply]
  field_simp [hωc]
  rw [Complex.I_sq]
  ring

/-- Inside the PML (`0 ≤ r`), the constant (`n = 0`) Berenger stretching factor with
`constantPmlConductivity ω ζ` equals `ζ` when `ω ≠ 0`. -/
theorem pmlStretchingFactor_constant_berenger {ω : ℝ} (hω : ω ≠ 0) (ζ : ℂ) (δ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    pmlStretchingFactor ω
      (berengerConductivity (constantPmlConductivity ω ζ) δ 0) r = ζ := by
  rw [pmlStretchingFactor_of_nonneg ω _ hr, berengerConductivity_zero_deg,
    one_add_I_div_omega_mul_constantPmlConductivity hω]

/-- Constant (`n = 0`) PML coordinate stretching formula `d + (1 + (i / ω) σ_m) r` for `0 ≤ r`. -/
theorem pmlStretchedCoord_constant_formula (d : ℝ) (ω : ℝ) (σm : ℂ) (δ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    pmlStretchedCoord d (pmlStretchingFactor ω (berengerConductivity σm δ 0)) r =
      (d : ℂ) + (1 + (Complex.I / (ω : ℂ)) * σm) * (r : ℂ) := by
  have hcongr : ∫ s in (0 : ℝ)..r, pmlStretchingFactor ω (berengerConductivity σm δ 0) s =
      ∫ _ in (0 : ℝ)..r, (1 + (Complex.I / (ω : ℂ)) * σm) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr] at hs
    rw [pmlStretchingFactor_of_nonneg ω _ hs.1, berengerConductivity_zero_deg]
  rw [pmlStretchedCoord_apply, hcongr, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul]
  ring

/-- Constant-PML stretched coordinate `d + ζ r` under `σ_m = -i ω (ζ - 1)` for `0 ≤ r` and
`ω ≠ 0`. -/
theorem pmlStretchedCoord_constant (d : ℝ) {ω : ℝ} (hω : ω ≠ 0) (ζ : ℂ) (δ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    pmlStretchedCoord d
      (pmlStretchingFactor ω (berengerConductivity (constantPmlConductivity ω ζ) δ 0)) r =
      (d : ℂ) + ζ * (r : ℂ) := by
  rw [pmlStretchedCoord_constant_formula d ω (constantPmlConductivity ω ζ) δ hr,
    one_add_I_div_omega_mul_constantPmlConductivity hω]

/-- Exact equivalence with `chebyshevRightMap`: for `ω ≠ 0` and `s ∈ [-1, 1)`, mapping
`r = y - d = chebyshevRightMap 0 1 s` through the constant PML gives `chebyshevRightMap d ζ s`. -/
theorem pmlStretchedCoord_constant_comp_chebyshevRightMap (d : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (ζ : ℂ) (δ : ℝ) {s : ℝ} (hs : s ∈ Set.Ico (-1 : ℝ) 1) :
    pmlStretchedCoord d
      (pmlStretchingFactor ω (berengerConductivity (constantPmlConductivity ω ζ) δ 0))
      (chebyshevRightMap (0 : ℝ) 1 s) =
      chebyshevRightMap (d : ℂ) ζ (s : ℂ) := by
  have hr : 0 ≤ chebyshevRightMap (0 : ℝ) 1 s := by
    rw [chebyshevRightMap_apply, zero_add, one_mul]
    exact div_nonneg (by linarith [hs.1]) (sub_pos.mpr hs.2).le
  rw [pmlStretchedCoord_constant d hω ζ δ hr, chebyshevRightMap_apply, chebyshevRightMap_apply]
  simp [Complex.ofReal_div]

/-- Collocation-node specialization: at every non-infinite CGL node `k.val < N - 1`, the constant
PML maps `r_k = chebyshevRightMap 0 1 (cglNode N k)` identically onto `rightMappedNode N d ζ k`.
-/
theorem pmlStretchedCoord_constant_cglNode {N : ℕ} (hN : 2 ≤ N) (d : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (ζ : ℂ) (δ : ℝ) {k : Fin N} (hk : k.val < N - 1) :
    pmlStretchedCoord d
      (pmlStretchingFactor ω (berengerConductivity (constantPmlConductivity ω ζ) δ 0))
      (chebyshevRightMap (0 : ℝ) 1 (cglNode N k)) =
      rightMappedNode N d ζ k := by
  have hmem : cglNode N k ∈ Set.Ico (-1 : ℝ) 1 := by
    refine ⟨(cglNode_mem_Icc N k).1, ?_⟩
    have hlt : k < ⟨N - 1, by omega⟩ := hk
    exact (strictMono_cglNode hN hlt).trans_eq (cglNode_last hN)
  rw [pmlStretchedCoord_constant_comp_chebyshevRightMap d hω ζ δ hmem, rightMappedNode_apply]

/-- Zero interface impedance mismatch: at `r = 0` (`y = d`), any PML stretched coordinate agrees
with the waveguide interface, preserving the outgoing partial wave amplitude `A`. -/
theorem rightPartialWave_pmlStretchedCoord_zero (d : ℝ) (ky A : ℂ) (γ : ℝ → ℂ) :
    rightPartialWave d ky A (pmlStretchedCoord d γ 0) = A := by
  rw [pmlStretchedCoord_zero, rightPartialWave_interface]

/-- Constant-PML evaluation of `rightPartialWave` along `r ≥ 0` agrees with the complex-path ray
`t ↦ d + ζ * t` (`ω ≠ 0`). -/
theorem rightPartialWave_pmlStretchedCoord_constant (d : ℝ) {ω : ℝ} (hω : ω ≠ 0) (ζ : ℂ)
    (δ : ℝ) {r : ℝ} (hr : 0 ≤ r) (ky A : ℂ) :
    rightPartialWave d ky A
      (pmlStretchedCoord d
        (pmlStretchingFactor ω (berengerConductivity (constantPmlConductivity ω ζ) δ 0)) r) =
      rightPartialWave d ky A ((d : ℂ) + ζ * (r : ℂ)) := by
  rw [pmlStretchedCoord_constant d hω ζ δ hr]

/-- Exact decay equivalence for a real constant PML conductivity `σmReal : ℝ`: exponential decay
along `1 + i (σmReal / ω)` holds iff `0 < Re(k_y) (σmReal / ω) + Im(k_y)`. -/
theorem hasExteriorRayDecay_constantPml_real_iff (d : ℝ) (ky : ℂ) (σmReal ω : ℝ) :
    HasExteriorRayDecay d ky (1 + Complex.I * (σmReal / ω : ℂ)) ↔
      0 < ky.re * (σmReal / ω) + ky.im := by
  rw [hasExteriorRayDecay_iff_pos, ← Complex.ofReal_div]
  have hre : (1 + Complex.I * ((σmReal / ω : ℝ) : ℂ)).re = 1 := by
    simp [Complex.add_re, Complex.mul_re]
  have him : (1 + Complex.I * ((σmReal / ω : ℝ) : ℂ)).im = σmReal / ω := by
    simp [Complex.add_im, Complex.mul_im]
  rw [hre, him, mul_one]

/-- Positive threshold required on a real constant conductivity `σmReal` when `0 < ω` and
`0 < Re(k_y)` (`σmReal > -Im(k_y) ω / Re(k_y)`). -/
theorem hasExteriorRayDecay_constantPml_real_threshold {d : ℝ} {ky : ℂ} {σmReal ω : ℝ}
    (hω : 0 < ω) (hre : 0 < ky.re) :
    HasExteriorRayDecay d ky (1 + Complex.I * (σmReal / ω : ℂ)) ↔
      -(ky.im * ω / ky.re) < σmReal := by
  rw [hasExteriorRayDecay_constantPml_real_iff]
  constructor
  · intro h
    have h1 : -ky.im < ky.re * (σmReal / ω) := by linarith
    have h2 : -ky.im / ky.re < σmReal / ω := (div_lt_iff₀' hre).mpr h1
    have h3 : (-ky.im / ky.re) * ω < σmReal := (lt_div_iff₀ hω).mp h2
    linarith [show (-ky.im / ky.re) * ω = -(ky.im * ω / ky.re) by ring]
  · intro h
    have h1 : (-ky.im / ky.re) * ω < σmReal := by
      linarith [show (-ky.im / ky.re) * ω = -(ky.im * ω / ky.re) by ring]
    have h2 : -ky.im / ky.re < σmReal / ω := (lt_div_iff₀ hω).mpr h1
    have h3 : -ky.im < ky.re * (σmReal / ω) := (div_lt_iff₀' hre).mp h2
    linarith

/-- Explicit constant conductivity `constantPmlConductivity ω (10 i) = 10 ω + i ω` realizing
the pure-imaginary leaky sweep parameter `ζ = 10 i`. -/
theorem constantPmlConductivity_tenI (ω : ℝ) :
    constantPmlConductivity ω (10 * Complex.I) = 10 * (ω : ℂ) + Complex.I * (ω : ℂ) := by
  rw [constantPmlConductivity_apply]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -Complex.I * (ω : ℂ) * (10 * Complex.I - 1)
        = -(10 * (ω : ℂ)) * (Complex.I * Complex.I) + Complex.I * (ω : ℂ) := by ring
    _ = 10 * (ω : ℂ) + Complex.I * (ω : ℂ) := by rw [hI2]; ring

/-- For `ω ≠ 0` and `0 ≤ r`, the constant PML with `ζ = 10 i` yields stretching factor `10 i`
with strictly positive imaginary part `10 > 0`. -/
theorem pmlStretchingFactor_tenI_im {ω : ℝ} (hω : ω ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (pmlStretchingFactor ω (fun _ ↦ constantPmlConductivity ω (10 * Complex.I)) r).im = 10 ∧
      0 < (pmlStretchingFactor ω (fun _ ↦ constantPmlConductivity ω (10 * Complex.I)) r).im := by
  have hval : pmlStretchingFactor ω (fun _ ↦ constantPmlConductivity ω (10 * Complex.I)) r =
      10 * Complex.I := by
    rw [pmlStretchingFactor_of_nonneg ω _ hr, one_add_I_div_omega_mul_constantPmlConductivity hω]
  rw [hval]
  norm_num

/-- Unconditional exterior ray decay at `ζ = 10 i` for every forward mode `0 < Re(k_y)`,
independent of how negative `Im(k_y)` is. -/
theorem hasExteriorRayDecay_tenI_of_re_pos (d : ℝ) {ky : ℂ} (hky : 0 < ky.re) :
    HasExteriorRayDecay d ky (10 * Complex.I) :=
  (incoming_sweep_decay_conj d hky).1

/-- Concrete threshold comparison for a leaky mode `k_y = 1 - 2 i` (`0 < Re(k_y)`, `Im(k_y) < 0`):
a real conductivity `σ_m = ω` gives `Im(γ) = 1 > 0` yet fails exponential decay, raising to
`σ_m = 3 ω` crosses the threshold and restores decay, whereas the complex constant PML
conductivity `10 ω + i ω` yields `Im(γ) = 10 > 0` and decays for `1 - 2 i`. -/
theorem constantPml_real_vs_complex_witness (d : ℝ) {ω : ℝ} (hω : 0 < ω) :
    constantPmlConductivity ω (10 * Complex.I) = 10 * (ω : ℂ) + Complex.I * (ω : ℂ) ∧
      (∀ r : ℝ, 0 ≤ r →
        (pmlStretchingFactor ω (fun _ ↦ constantPmlConductivity ω (10 * Complex.I)) r).im =
          10) ∧
      (0 < (1 + Complex.I * (ω / ω : ℂ)).im ∧
        ¬ HasExteriorRayDecay d (1 - 2 * Complex.I) (1 + Complex.I * (ω / ω : ℂ))) ∧
      HasExteriorRayDecay d (1 - 2 * Complex.I) (1 + Complex.I * ((3 * ω : ℝ) / ω : ℂ)) ∧
      HasExteriorRayDecay d (1 - 2 * Complex.I) (10 * Complex.I) := by
  have hωne : ω ≠ 0 := hω.ne'
  refine ⟨constantPmlConductivity_tenI ω, fun r hr ↦ (pmlStretchingFactor_tenI_im hωne hr).1,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [hωne]
  · rw [hasExteriorRayDecay_constantPml_real_iff]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
      Complex.im_ofNat, Complex.I_im, sub_zero, mul_zero, mul_one, Complex.sub_im, Complex.one_im,
      zero_sub, div_self hωne]
    norm_num
  · rw [hasExteriorRayDecay_constantPml_real_iff]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re,
      Complex.im_ofNat, Complex.I_im, sub_zero, mul_zero, mul_one, Complex.sub_im, Complex.one_im,
      zero_sub, show (3 * ω) / ω = 3 by field_simp [hωne]]
    norm_num
  · exact hasExteriorRayDecay_tenI_of_re_pos d (by norm_num)

end Papers.arxiv_2306_10064
