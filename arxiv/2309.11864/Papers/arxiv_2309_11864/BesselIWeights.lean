module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "A Golub-Welsch version
   for simultaneous Gaussian quadrature", arXiv:2309.11864v1, https://arxiv.org/abs/2309.11864,
   DOI: https://doi.org/10.1007/s11075-024-01767-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Defs
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.PSeries

/-!
# Modified Bessel Weights `(I_ν, I_{ν+1})`, Moments, Pearson ODE, and Ratio Counterexample

Analytic and measure-theoretic foundations for the modified Bessel weights of the first kind
`ω_{ν, c}(x) = x ^ (ν / 2) * I_ν(2 √x) * exp (-c * x)` on `(0, ∞)` (`ν > -1`, `c > 0`),
formalizing Section 2.3 of Walter Van Assche, *A Golub-Welsch version for simultaneous Gaussian
quadrature* (`arXiv:2309.11864v1`, `main.tex`, lines 232–247),
proved under standard Lean axioms:

1. **Weight functions and measures**: `besselIWeight`, `besselIMeasure`, and the measure pair
   `besselIPair` with positivity, nonnegativity, measurability, and continuity on `(0, ∞)`.
2. **Noncentral chi-squared bridge**: `noncentralChiSquaredPDFReal_eq_besselI_paper` and
   `noncentralChiSquaredPDFReal_eq_mul_besselIWeight` linking
   `TauCeti.Probability.noncentralChiSquaredPDFReal` to `besselIWeight`.
3. **Moments and low-order integrals**: `hasFiniteMoments_besselIMeasure`,
   `hasSum_integral_pow_besselIMeasure`, `integral_besselIMeasure_one`,
   `integral_id_besselIMeasure`, and the set-integral transfer
   `integral_eval_mul_besselIWeight_eq_integral_besselIMeasure`.
4. **Derivatives, contiguous recurrence, and vector Pearson equation**:
   `hasDerivAt_besselIWeight`, `hasDerivAt_besselIWeight_add_one`, `besselIWeight_add_two`,
   `mul_deriv_besselIWeight_fst`, `mul_deriv_besselIWeight_snd`,
   `hasDerivAt_mul_besselIWeight_fst`, and `hasDerivAt_mul_besselIWeight_snd`, together with
   boundary limits at `0⁺` and `+∞`.
5. **Section 2.3 statement discrepancies**: explicit counterexamples and repaired forms for both
   the diagonal entries of the Pearson equation and the sign of the residue ratio in the
   Mittag-Leffler expansion of `w₁(x) / w₂(x)`.

## Main declarations

* `Papers.arxiv_2309_11864.besselIWeight` (`_def`, `_of_pos`, `_of_nonpos`, `_pos`, `_nonneg`,
  `measurable_`, `continuousOn_`, `hasSum_`).
* `Papers.arxiv_2309_11864.noncentralChiSquaredPDFReal_eq_besselI_paper`,
  `Papers.arxiv_2309_11864.noncentralChiSquaredPDFReal_eq_mul_besselIWeight`.
* `Papers.arxiv_2309_11864.besselIMeasure` (`_def`), `Papers.arxiv_2309_11864.besselIPair`
  (`_def`, `_zero`, `_one`), `integral_eval_mul_besselIWeight_eq_integral_besselIMeasure`,
  `hasFiniteMoments_besselIMeasure`, `hasSum_integral_pow_besselIMeasure`,
  `integral_besselIMeasure_one`, `integral_id_besselIMeasure`.
* `Papers.arxiv_2309_11864.hasDerivAt_besselIWeight`, `hasDerivAt_besselIWeight_add_one`,
  `besselIWeight_add_two`, `mul_deriv_besselIWeight_fst`, `mul_deriv_besselIWeight_snd`,
  `hasDerivAt_mul_besselIWeight_fst`, `hasDerivAt_mul_besselIWeight_snd`,
  `not_hasDerivAt_mul_besselIWeight_fst_paper`, `not_hasDerivAt_mul_besselIWeight_snd_paper`,
  `not_forall_hasDerivAt_mul_besselIWeight_paper`.
* `Papers.arxiv_2309_11864.tendsto_pow_mul_besselIWeight_atTop`,
  `tendsto_rpow_neg_mul_besselIWeight_nhdsGT_zero`, `tendsto_besselIWeight_add_one_nhdsGT_zero`,
  `tendsto_pow_mul_besselIWeight_nhdsGT_zero`.
* `Papers.arxiv_2309_11864.besselJ_add_two_div_deriv_besselJ_add_one_eq_neg_one`,
  `besselJ_div_deriv_besselJ_add_one_eq_one`, `besselIWeight_ratio_gt_div`,
  `summable_besselIWeight_paper_series`, `paper_series_lt_besselIWeight_ratio`,
  `besselIWeight_ratio_ne_paper_series`, `not_forall_besselIWeight_ratio_eq_paper_series`,
  `summable_besselIWeight_repaired_series`, `besselIWeight_repaired_series_pos`.

## Source correspondence

`main.tex` (`arXiv:2309.11864v1`, Section 2.3, lines 232–247):
* Lines 235–237: `besselIWeight`, `besselIMeasure`, `besselIPair`.
* Lines 238–240: `noncentralChiSquaredPDFReal_eq_besselI_paper`,
  `noncentralChiSquaredPDFReal_eq_mul_besselIWeight`.
* Lines 241–243: `mul_deriv_besselIWeight_fst`, `mul_deriv_besselIWeight_snd`,
  `hasDerivAt_mul_besselIWeight_fst`, `hasDerivAt_mul_besselIWeight_snd`.
* Lines 245–246: `besselJ_add_two_div_deriv_besselJ_add_one_eq_neg_one`,
  `besselIWeight_ratio_gt_div`, `paper_series_lt_besselIWeight_ratio`,
  `besselIWeight_ratio_ne_paper_series`.

## Formalization Notes

Two statement discrepancies occur in `arXiv:2309.11864v1`, Section 2.3:
1. **Pearson ODE diagonal entries (lines 241–243)**: differentiating `(x * w₁, x * w₂)` yields
   diagonal entries `(ν + 1 - c * x, 1 - c * x)` (`hasDerivAt_mul_besselIWeight_fst`,
   `hasDerivAt_mul_besselIWeight_snd`), whereas the printed diagonal `(ν - c * x, -c * x)`
   equals `x * (w₁', w₂')` (`mul_deriv_besselIWeight_fst`, `mul_deriv_besselIWeight_snd`)
   and differs from `(x * w₁, x * w₂)'` by `(w₁, w₂) > 0`
   (`not_hasDerivAt_mul_besselIWeight_fst_paper`, `not_hasDerivAt_mul_besselIWeight_snd_paper`).
2. **Nikishin ratio series sign (lines 245–246)**: at every positive zero `j = j_{ν+1, n}` of
   `J_{ν+1}`, `J_{ν+2}(j) / J_{ν+1}'(j) = -1` (whereas `J_ν(j) / J_{ν+1}'(j) = 1`), so every
   summand in lines 245–246 is strictly negative and the series sum is strictly less than
   `(ν + 1) / x < w₁(x) / w₂(x)` (`paper_series_lt_besselIWeight_ratio`,
   `besselIWeight_ratio_ne_paper_series`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11864

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### Weight function `besselIWeight` and basic regularity -/

/-- The modified Bessel weight `ω_{ν, c}(x) = x ^ (ν / 2) * I_ν(2 √x) * exp (-c * x)` for
`x > 0`, extended by `0` on `(-∞, 0]`. -/
def besselIWeight (ν c x : ℝ) : ℝ :=
  if 0 < x then x ^ (ν / 2) * besselI ν (2 * √x) * exp (-c * x) else 0

/-- Definitional unfolding of `besselIWeight`. -/
lemma besselIWeight_def (ν c x : ℝ) :
    besselIWeight ν c x =
      if 0 < x then x ^ (ν / 2) * besselI ν (2 * √x) * exp (-c * x) else 0 := by
  rw [besselIWeight]

/-- Evaluation of `besselIWeight` on `(0, ∞)`. -/
@[simp, grind =]
lemma besselIWeight_of_pos (ν c : ℝ) {x : ℝ} (hx : 0 < x) :
    besselIWeight ν c x = x ^ (ν / 2) * besselI ν (2 * √x) * exp (-c * x) := by
  simp [besselIWeight_def, hx]

/-- `besselIWeight` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
lemma besselIWeight_of_nonpos (ν c : ℝ) {x : ℝ} (hx : x ≤ 0) :
    besselIWeight ν c x = 0 := by
  simp [besselIWeight_def, not_lt.mpr hx]

/-- Strict positivity of `besselIWeight ν c x` for `-1 < ν` and `0 < x`. -/
theorem besselIWeight_pos {ν : ℝ} (hν : -1 < ν) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < besselIWeight ν c x := by
  rw [besselIWeight_of_pos ν c hx]
  have hI : 0 < besselI ν (2 * √x) := besselI_pos hν (by positivity)
  positivity

/-- Global nonnegativity of `besselIWeight ν c x` for `-1 < ν`. -/
theorem besselIWeight_nonneg {ν : ℝ} (hν : -1 < ν) (c x : ℝ) :
    0 ≤ besselIWeight ν c x := by
  rcases lt_or_ge 0 x with hx | hx
  · exact (besselIWeight_pos hν c hx).le
  · rw [besselIWeight_of_nonpos ν c hx]

/-- Borel measurability of `besselIWeight ν c`. -/
@[fun_prop]
theorem measurable_besselIWeight (ν c : ℝ) : Measurable (besselIWeight ν c) := by
  have heq : besselIWeight ν c =
      fun x : ℝ ↦ if 0 < x then x ^ (ν / 2) * besselI ν (2 * √x) * exp (-c * x) else 0 :=
    funext (besselIWeight_def ν c)
  rw [heq]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hB : Measurable fun x : ℝ ↦ besselI ν (2 * √x) :=
    measurable_besselI.comp
      (measurable_const.prodMk (measurable_const.mul continuous_sqrt.measurable))
  exact ((measurable_id.pow_const (ν / 2)).mul hB).mul (by fun_prop)

/-- Continuity of `besselIWeight ν c` on `(0, ∞)`. -/
theorem continuousOn_besselIWeight (ν c : ℝ) : ContinuousOn (besselIWeight ν c) (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun x hx ↦ besselIWeight_of_pos ν c (mem_Ioi.mp hx))
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ (ν / 2)) (Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne'
  have hbes : ContinuousOn (fun x : ℝ ↦ besselI ν (2 * √x)) (Ioi 0) := fun x hx ↦ by
    have hsq : 2 * √x ≠ 0 := by
      have : 0 < x := mem_Ioi.mp hx
      positivity
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ besselI p.1 p.2) (ν, 2 * √x) :=
      continuousAt_besselI (Or.inl hsq)
    have h2 : ContinuousAt (fun y : ℝ ↦ (ν, 2 * √y)) x :=
      continuousAt_const.prodMk (by fun_prop)
    have h3 : ContinuousAt (fun y : ℝ ↦ besselI ν (2 * √y)) x :=
      h1.comp (f := fun y : ℝ ↦ (ν, 2 * √y)) h2
    exact h3.continuousWithinAt
  exact (hpow.mul hbes).mul (by fun_prop)

/-- Power-series expansion of `besselIWeight ν c x` for `0 < x`. -/
theorem hasSum_besselIWeight {ν : ℝ} (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ ↦ x ^ ((j : ℝ) + ν) * exp (-c * x) / (j ! * Gamma ((j : ℝ) + ν + 1)))
      (besselIWeight ν c x) := by
  have hser := ((hasSum_besselI ν (2 * √x)).mul_left (x ^ (ν / 2))).mul_right (exp (-c * x))
  rw [← besselIWeight_of_pos ν c hx] at hser
  refine hser.congr_fun fun j ↦ ?_
  have hpow : x ^ (ν / 2) * (2 * √x / 2) ^ (2 * (j : ℝ) + ν) = x ^ ((j : ℝ) + ν) := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, sqrt_eq_rpow, ← rpow_mul hx.le, ← rpow_add hx]
    congr 1
    ring
  rw [← hpow]
  ring

/-! ### Noncentral chi-squared density bridge -/

/-- Line-239 noncentral chi-squared density formula matching `arXiv:2309.11864v1` Section 2.3
for `0 ≤ k`, `0 < l`, `0 < x`. -/
theorem noncentralChiSquaredPDFReal_eq_besselI_paper {k : ℝ} {l : ℝ≥0} {x : ℝ}
    (hk : 0 ≤ k) (hl : 0 < l) (hx : 0 < x) :
    noncentralChiSquaredPDFReal k l x =
      (1 / 2 : ℝ) * (x / l) ^ ((k - 2) / 4) *
        Real.besselI ((k - 2) / 2) (Real.sqrt ((l : ℝ) * x)) *
        Real.exp (-((l : ℝ) + x) / 2) := by
  rw [noncentralChiSquaredPDFReal_eq_besselI hk hl hx]
  have h1 : k / 4 - 1 / 2 = (k - 2) / 4 := by ring
  have h2 : k / 2 - 1 = (k - 2) / 2 := by ring
  have h3 : -(x + (l : ℝ)) / 2 = -((l : ℝ) + x) / 2 := by ring
  rw [h1, h2, h3]
  ring

/-- Bridge from `TauCeti.Probability.noncentralChiSquaredPDFReal k l x` to
`besselIWeight ((k - 2) / 2) (2 / l) (l * x / 4)` for `0 ≤ k`, `0 < l`, `0 < x`. -/
theorem noncentralChiSquaredPDFReal_eq_mul_besselIWeight {k : ℝ} {l : ℝ≥0} {x : ℝ}
    (hk : 0 ≤ k) (hl : 0 < l) (hx : 0 < x) :
    noncentralChiSquaredPDFReal k l x =
      (1 / 2 : ℝ) * (2 / (l : ℝ)) ^ ((k - 2) / 2) * Real.exp (-(l : ℝ) / 2) *
        besselIWeight ((k - 2) / 2) (2 / (l : ℝ)) ((l : ℝ) * x / 4) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := hl
  have hu_pos : 0 < (l : ℝ) * x / 4 := by positivity
  rw [noncentralChiSquaredPDFReal_eq_besselI_paper hk hl hx,
    besselIWeight_of_pos _ _ hu_pos]
  have hsqrt : 2 * Real.sqrt ((l : ℝ) * x / 4) = Real.sqrt ((l : ℝ) * x) := by
    rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  have hpow : (2 / (l : ℝ)) ^ ((k - 2) / 2) * ((l : ℝ) * x / 4) ^ (((k - 2) / 2) / 2) =
      (x / (l : ℝ)) ^ ((k - 2) / 4) := by
    have hexp : ((k - 2) / 2) / 2 = (k - 2) / 4 := by ring
    have hsq : (2 / (l : ℝ)) ^ ((k - 2) / 2) = (4 / (l : ℝ) ^ 2) ^ ((k - 2) / 4) := by
      have h4 : (2 / (l : ℝ)) ^ 2 = 4 / (l : ℝ) ^ 2 := by ring
      rw [show (k - 2) / 2 = 2 * ((k - 2) / 4) by ring,
        Real.rpow_mul (by positivity), Real.rpow_two, h4]
    rw [hexp, hsq, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [hl_pos.ne']
  have hexp : Real.exp (-(l : ℝ) / 2) * Real.exp (-(2 / (l : ℝ)) * ((l : ℝ) * x / 4)) =
      Real.exp (-((l : ℝ) + x) / 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hl_pos.ne']
    ring
  rw [hsqrt]
  calc (1 / 2 : ℝ) * (x / (l : ℝ)) ^ ((k - 2) / 4) *
        Real.besselI ((k - 2) / 2) (Real.sqrt ((l : ℝ) * x)) *
        Real.exp (-((l : ℝ) + x) / 2)
      = (1 / 2 : ℝ) * ((2 / (l : ℝ)) ^ ((k - 2) / 2) *
          ((l : ℝ) * x / 4) ^ (((k - 2) / 2) / 2)) *
          Real.besselI ((k - 2) / 2) (Real.sqrt ((l : ℝ) * x)) *
          (Real.exp (-(l : ℝ) / 2) * Real.exp (-(2 / (l : ℝ)) * ((l : ℝ) * x / 4))) := by
        rw [hpow, hexp]
    _ = _ := by ring

/-! ### Weight measures `besselIMeasure` and `besselIPair` -/

/-- The Borel weight measure on `(0, ∞)` with density `besselIWeight ν c`. -/
def besselIMeasure (ν c : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (besselIWeight ν c x)

/-- Definitional unfolding of `besselIMeasure`. -/
lemma besselIMeasure_def (ν c : ℝ) :
    besselIMeasure ν c = volume.withDensity fun x ↦ ENNReal.ofReal (besselIWeight ν c x) := by
  rw [besselIMeasure]

/-- The two-component measure pair `(besselIMeasure ν c, besselIMeasure (ν + 1) c)` for
modified Bessel `(I_ν, I_{ν + 1})` multiple orthogonal polynomials. -/
def besselIPair (ν c : ℝ) : Fin 2 → Measure ℝ :=
  ![besselIMeasure ν c, besselIMeasure (ν + 1) c]

/-- Definitional unfolding of `besselIPair`. -/
lemma besselIPair_def (ν c : ℝ) :
    besselIPair ν c = ![besselIMeasure ν c, besselIMeasure (ν + 1) c] := by
  rw [besselIPair]

@[simp, grind =]
lemma besselIPair_zero (ν c : ℝ) : besselIPair ν c 0 = besselIMeasure ν c := by
  simp [besselIPair_def]

@[simp, grind =]
lemma besselIPair_one (ν c : ℝ) : besselIPair ν c 1 = besselIMeasure (ν + 1) c := by
  simp [besselIPair_def]

/-- `besselIMeasure ν c` is sigma-finite for all real `ν` and `c`. -/
local instance instSigmaFiniteBesselIMeasure (ν c : ℝ) : SigmaFinite (besselIMeasure ν c) := by
  rw [besselIMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- `besselIMeasure ν c` is supported almost everywhere on `(0, ∞)`. -/
theorem ae_pos_besselIMeasure (ν c : ℝ) : ∀ᵐ x ∂besselIMeasure ν c, 0 < x := by
  rw [besselIMeasure_def, ae_withDensity_iff (measurable_besselIWeight ν c).ennreal_ofReal]
  filter_upwards with x hpos
  by_contra hx
  rw [not_lt] at hx
  simp [besselIWeight_of_nonpos ν c hx] at hpos

/-- Integrability with respect to `besselIMeasure ν c` is equivalent to Lebesgue integrability on
`(0, ∞)` after multiplying by `besselIWeight ν c`. -/
theorem integrable_besselIMeasure_iff {ν : ℝ} (hν : -1 < ν) (c : ℝ) (f : ℝ → ℝ) :
    Integrable f (besselIMeasure ν c) ↔
      IntegrableOn (fun x : ℝ ↦ f x * besselIWeight ν c x) (Ioi 0) := by
  have hm : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (besselIWeight ν c x)) volume :=
    (measurable_besselIWeight ν c).ennreal_ofReal.aemeasurable
  have htop : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (besselIWeight ν c x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [besselIMeasure_def, integrable_withDensity_iff_integrable_smul₀' hm htop]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (besselIWeight ν c x)).toReal • f x) =
      fun x : ℝ ↦ f x * besselIWeight ν c x := by
    ext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (besselIWeight_nonneg hν c x), mul_comm]
  rw [heq]
  have hcompl : IntegrableOn (fun x : ℝ ↦ f x * besselIWeight ν c x) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    rw [besselIWeight_of_nonpos ν c (mem_Iic.mp hx), mul_zero]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcompl, h⟩⟩

/-- Set-integral bridge: for `-1 < ν`, integrating `f` against `besselIMeasure ν c` equals the
Lebesgue integral of `x ↦ f x * besselIWeight ν c x` over `(0, ∞)`. -/
theorem integral_eval_mul_besselIWeight_eq_integral_besselIMeasure
    {ν : ℝ} (hν : -1 < ν) (c : ℝ) (f : ℝ → ℝ) :
    ∫ x in Ioi 0, f x * besselIWeight ν c x = ∫ x, f x ∂besselIMeasure ν c := by
  have hm : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (besselIWeight ν c x)) volume :=
    (measurable_besselIWeight ν c).ennreal_ofReal.aemeasurable
  have htop : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (besselIWeight ν c x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [besselIMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hm htop]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (besselIWeight ν c x)).toReal • f x) =
      fun x : ℝ ↦ f x * besselIWeight ν c x := by
    ext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (besselIWeight_nonneg hν c x), mul_comm]
  rw [heq]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  rw [mem_Ioi, not_lt] at hx
  rw [besselIWeight_of_nonpos ν c hx, mul_zero]

/-! ### Global bounds, boundary limits (`0⁺`, `+∞`), finite moments, and low-order integrals -/

private lemma exists_pow_mul_besselIWeight_le {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) (k : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 < x →
      x ^ k * besselIWeight ν c x ≤ C * (x ^ (ν + k) + x ^ (ν + k + 1)) * exp (-(c / 2) * x) := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := exists_besselI_bounds hν
  refine ⟨2 * c₂ * 2 ^ ν * exp (2 / c), by positivity, fun x hx ↦ ?_⟩
  have hsqrt_pos : 0 < 2 * √x := by positivity
  have hI := (hbd (2 * √x) hsqrt_pos).2
  have hpow1 : x ^ (ν / 2) * (2 * √x) ^ ν = 2 ^ ν * x ^ ν := by
    rw [mul_rpow zero_le_two (sqrt_nonneg x), sqrt_eq_rpow, ← rpow_mul hx.le]
    have hexp : x ^ (ν / 2) * x ^ ((1 / 2 : ℝ) * ν) = x ^ ν := by
      rw [← rpow_add hx]; congr 1; ring
    linear_combination 2 ^ ν * hexp
  have hpow2 : (1 + 2 * √x) ^ (-ν - 1 / 2) ≤ 2 + x := by
    have h1 : (1 : ℝ) ≤ 1 + 2 * √x :=
      le_add_of_nonneg_right (mul_nonneg zero_le_two (sqrt_nonneg x))
    have hle1 : -ν - 1 / 2 ≤ (1 : ℝ) := by linarith
    have h2 : (1 + 2 * √x) ^ (-ν - 1 / 2) ≤ 1 + 2 * √x := by
      simpa [rpow_one] using rpow_le_rpow_of_exponent_le h1 hle1
    have h3 : 2 * √x ≤ 1 + x := by nlinarith [sq_nonneg (√x - 1), mul_self_sqrt hx.le]
    linarith
  have hexp_bd : 2 * √x - c * x ≤ 2 / c - (c / 2) * x := by
    have hsq : 0 ≤ (√(c / 2) * √x - √(2 / c)) ^ 2 := sq_nonneg _
    have hcross : √(c / 2) * √(2 / c) = 1 := by
      rw [← sqrt_mul (by positivity), show (c / 2) * (2 / c) = 1 by field_simp [hc.ne'],
        sqrt_one]
    have hmul : (√(c / 2) * √x - √(2 / c)) ^ 2 =
        (c / 2) * x - 2 * √x + 2 / c := by
      rw [sub_sq, mul_pow, sq_sqrt (by positivity), sq_sqrt hx.le, sq_sqrt (by positivity)]
      linear_combination -2 * √x * hcross
    linarith
  have hexp : exp (2 * √x) * exp (-c * x) ≤ exp (2 / c) * exp (-(c / 2) * x) := by
    rw [← exp_add, ← exp_add, show 2 * √x + -c * x = 2 * √x - c * x by ring,
      show 2 / c + -(c / 2) * x = 2 / c - (c / 2) * x by ring]
    exact exp_le_exp.mpr hexp_bd
  have hxk : x ^ (k : ℝ) = x ^ k := rpow_natCast x k
  have hx_split : x ^ k * (x ^ ν * (2 + x)) = 2 * x ^ (ν + k) + x ^ (ν + k + 1) := by
    rw [← hxk, show x ^ (k : ℝ) * (x ^ ν * (2 + x)) =
      2 * (x ^ ν * x ^ (k : ℝ)) + x ^ ν * x ^ (k : ℝ) * x by ring, ← rpow_add hx,
      ← rpow_add_one hx.ne']
  have h2x_le : 2 * x ^ (ν + k) + x ^ (ν + k + 1) ≤ 2 * (x ^ (ν + k) + x ^ (ν + k + 1)) := by
    have : 0 ≤ x ^ (ν + k + 1) := rpow_nonneg hx.le _
    linarith
  rw [besselIWeight_of_pos ν c hx]
  calc x ^ k * (x ^ (ν / 2) * besselI ν (2 * √x) * exp (-c * x))
      ≤ x ^ k * (x ^ (ν / 2) * (c₂ * (2 * √x) ^ ν * (1 + 2 * √x) ^ (-ν - 1 / 2) *
          exp (2 * √x)) * exp (-c * x)) := by
        gcongr
    _ = c₂ * (x ^ k * ((x ^ (ν / 2) * (2 * √x) ^ ν) * (1 + 2 * √x) ^ (-ν - 1 / 2))) *
          (exp (2 * √x) * exp (-c * x)) := by ring
    _ ≤ c₂ * (x ^ k * (2 ^ ν * x ^ ν * (2 + x))) * (exp (2 / c) * exp (-(c / 2) * x)) := by
        rw [hpow1]
        gcongr
    _ = (c₂ * 2 ^ ν * exp (2 / c)) * (x ^ k * (x ^ ν * (2 + x))) * exp (-(c / 2) * x) := by ring
    _ = (c₂ * 2 ^ ν * exp (2 / c)) * (2 * x ^ (ν + k) + x ^ (ν + k + 1)) * exp (-(c / 2) * x) := by
        rw [hx_split]
    _ ≤ (c₂ * 2 ^ ν * exp (2 / c)) * (2 * (x ^ (ν + k) + x ^ (ν + k + 1))) *
          exp (-(c / 2) * x) := by
        gcongr
    _ = (2 * c₂ * 2 ^ ν * exp (2 / c)) * (x ^ (ν + k) + x ^ (ν + k + 1)) * exp (-(c / 2) * x) := by
        ring

/-- Decay at `+∞`: for `-1 < ν`, `0 < c`, and `k : ℕ`,
`x ^ k * besselIWeight ν c x → 0` as `x → ∞`. -/
theorem tendsto_pow_mul_besselIWeight_atTop {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * besselIWeight ν c x) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_pow_mul_besselIWeight_le hν hc k
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν + k) (c / 2) (half_pos hc)
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν + k + 1) (c / 2) (half_pos hc)
  have hlim : Tendsto (fun x : ℝ ↦ C * (x ^ (ν + k) + x ^ (ν + k + 1)) * exp (-(c / 2) * x))
      atTop (𝓝 0) := by
    have hadd : Tendsto (fun x : ℝ ↦ C * (x ^ (ν + k) * exp (-(c / 2) * x) +
        x ^ (ν + k + 1) * exp (-(c / 2) * x))) atTop (𝓝 (C * (0 + 0))) :=
      (h1.add h2).const_mul C
    rw [add_zero, mul_zero] at hadd
    exact hadd.congr fun x ↦ by ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (pow_nonneg hx.le k) (besselIWeight_nonneg hν c x)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact hbd x hx

/-- Near `0⁺`, `x ^ (-ν) * besselIWeight ν c x → (Γ(ν + 1))⁻¹`. -/
theorem tendsto_rpow_neg_mul_besselIWeight_nhdsGT_zero (ν c : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (-ν) * besselIWeight ν c x) (𝓝[>] 0) (𝓝 (Gamma (ν + 1))⁻¹) := by
  have hsqrt : Tendsto (fun x : ℝ ↦ 2 * √x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun x : ℝ ↦ 2 * √x) 0 :=
        continuousAt_const.mul continuous_sqrt.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦
        mul_pos two_pos (sqrt_pos.mpr hx)
  have hB : Tendsto (fun x : ℝ ↦ ((2 * √x) / 2) ^ (-ν) * besselI ν (2 * √x))
      (𝓝[>] 0) (𝓝 (Gamma (ν + 1))⁻¹) :=
    (tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν).comp hsqrt
  have hexp : Tendsto (fun x : ℝ ↦ exp (-c * x)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ exp (-c * x)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hB.mul hexp
  rw [mul_one] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [besselIWeight_of_pos ν c hx, mul_div_cancel_left₀ _ two_ne_zero, sqrt_eq_rpow,
    ← rpow_mul hx.le, ← mul_assoc, ← mul_assoc (x ^ (-ν)), ← rpow_add hx]
  congr 2
  ring_nf

private lemma tendsto_rpow_mul_besselIWeight_nhdsGT_zero {ν α : ℝ} (hαν : 0 < α + ν) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ α * besselIWeight ν c x) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (α + ν)) (𝓝[>] 0) (𝓝 0) := by
    have hc := continuousAt_rpow_const (0 : ℝ) (α + ν) (Or.inr hαν.le)
    simpa [zero_rpow hαν.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hpow.mul (tendsto_rpow_neg_mul_besselIWeight_nhdsGT_zero ν c)
  rw [zero_mul] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← rpow_add hx, add_neg_cancel_right]

/-- Right boundary limit at `0⁺`: `besselIWeight (ν + 1) c x → 0` as `x → 0⁺` for `-1 < ν`. -/
theorem tendsto_besselIWeight_add_one_nhdsGT_zero {ν : ℝ} (hν : -1 < ν) (c : ℝ) :
    Tendsto (besselIWeight (ν + 1) c) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_rpow_mul_besselIWeight_nhdsGT_zero (ν := ν + 1) (α := 0) (by linarith) c
  refine h.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  simp [rpow_zero]

/-- Right boundary limit at `0⁺`: `x ^ k * besselIWeight ν c x → 0` as `x → 0⁺` for `-1 < ν`
and `1 ≤ k`. -/
theorem tendsto_pow_mul_besselIWeight_nhdsGT_zero {ν : ℝ} (hν : -1 < ν) (c : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ x ^ k * besselIWeight ν c x) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_rpow_mul_besselIWeight_nhdsGT_zero (ν := ν) (α := (k : ℝ))
    (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]) c
  refine h.congr' (eventually_nhdsWithin_of_forall fun x _ ↦ ?_)
  simp [rpow_natCast]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * Real.exp (-b * x)) (Ioi 0) := by
  have hG := (integrableOn_Ioi_comp_mul_left_iff
    (fun y : ℝ ↦ Real.exp (-y) * y ^ (s - 1)) 0 hb).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hs)
  refine IntegrableOn.congr_fun (hG.const_mul (b ^ (s - 1))⁻¹) (fun x hx ↦ ?_) measurableSet_Ioi
  have hb_ne : b ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  rw [Real.mul_rpow hb.le (mem_Ioi.mp hx).le]
  field_simp [hb_ne]

private lemma integrableOn_pow_mul_besselIWeight_Ioi {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c)
    (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * besselIWeight ν c x) (Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := exists_pow_mul_besselIWeight_le hν hc k
  have h1 := integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < ν + k + 1) (half_pos hc)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < ν + k + 2) (half_pos hc)
  have hmaj : IntegrableOn
      (fun x : ℝ ↦ C * (x ^ (ν + k) + x ^ (ν + k + 1)) * Real.exp (-(c / 2) * x)) (Ioi 0) := by
    have heq : (fun x : ℝ ↦ C * (x ^ (ν + k) + x ^ (ν + k + 1)) * Real.exp (-(c / 2) * x)) =
        fun x : ℝ ↦ C * (x ^ (ν + k + 1 - 1) * Real.exp (-(c / 2) * x) +
          x ^ (ν + k + 2 - 1) * Real.exp (-(c / 2) * x)) := by
      ext x
      rw [show ν + k + 1 - 1 = ν + k by ring, show ν + k + 2 - 1 = ν + k + 1 by ring]
      ring
    rw [heq]
    exact (h1.add h2).const_mul C
  refine hmaj.mono' (Measurable.aestronglyMeasurable
    ((measurable_id.pow_const k).mul (measurable_besselIWeight ν c))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hnn : 0 ≤ x ^ k * besselIWeight ν c x :=
    mul_nonneg (pow_nonneg (mem_Ioi.mp hx).le k) (besselIWeight_nonneg hν c x)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hbd x hx

/-- For `-1 < ν` and `0 < c`, `besselIMeasure ν c` has finite moments of every natural order. -/
theorem hasFiniteMoments_besselIMeasure {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    HasFiniteMoments (besselIMeasure ν c) :=
  hasFiniteMoments_iff.mpr fun k ↦
    (integrable_besselIMeasure_iff hν c _).mpr (integrableOn_pow_mul_besselIWeight_Ioi hν hc k)

/-- Exact series formula for the `k`-th moment of `besselIMeasure ν c` (`-1 < ν`, `0 < c`):
`∑_{j=0}^∞ Γ(j + ν + k + 1) / (j! Γ(j + ν + 1) c^{j + ν + k + 1})`. -/
theorem hasSum_integral_pow_besselIMeasure {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) (k : ℕ) :
    HasSum (fun j : ℕ ↦ Real.Gamma ((j : ℝ) + ν + k + 1) /
        (j ! * Real.Gamma ((j : ℝ) + ν + 1) * c ^ ((j : ℝ) + ν + k + 1)))
      (∫ x : ℝ, x ^ k ∂(besselIMeasure ν c)) := by
  let F : ℕ → ℝ → ℝ := fun j x ↦
    x ^ ((j : ℝ) + ν + k) * Real.exp (-c * x) / (j ! * Real.Gamma ((j : ℝ) + ν + 1))
  have hmeas : ∀ j : ℕ, AEStronglyMeasurable (F j) (volume.restrict (Ioi 0)) := fun j ↦
    Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop)
  have hle : ∀ j : ℕ, ∀ᵐ x ∂(volume.restrict (Ioi 0)), ‖F j x‖ ≤ F j x := fun j ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hG : 0 < Real.Gamma ((j : ℝ) + ν + 1) :=
      Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])
    have hF_nn : 0 ≤ F j x := by
      dsimp [F]
      have hx0 : 0 < x := mem_Ioi.mp hx
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
  have hlim : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      HasSum (fun j : ℕ ↦ F j x) (x ^ k * besselIWeight ν c x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    refine ((hasSum_besselIWeight c hx0).mul_left (x ^ k)).congr_fun fun j ↦ ?_
    dsimp [F]
    have hpow : x ^ k * x ^ ((j : ℝ) + ν) = x ^ ((j : ℝ) + ν + k) := by
      rw [← Real.rpow_natCast x k, ← Real.rpow_add hx0]
      congr 1
      ring
    rw [mul_div_assoc', ← mul_assoc, hpow]
  have hsum_ae : ∀ᵐ x ∂(volume.restrict (Ioi 0)), Summable (fun j : ℕ ↦ F j x) :=
    hlim.mono fun _ hx ↦ hx.summable
  have hbound_int : Integrable (fun x : ℝ ↦ ∑' j : ℕ, F j x) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_pow_mul_besselIWeight_Ioi hν hc k).congr ?_
    filter_upwards [hlim] with x hx
    exact hx.tsum_eq.symm
  have hdom := hasSum_integral_of_dominated_convergence F hmeas hle hsum_ae hbound_int hlim
  rw [integral_eval_mul_besselIWeight_eq_integral_besselIMeasure hν c (fun x ↦ x ^ k)] at hdom
  refine hdom.congr_fun fun j ↦ ?_
  have hj_pos : 0 < (j : ℝ) + ν + k + 1 := by linarith [j.cast_nonneg (α := ℝ)]
  have hGint := Real.integral_rpow_mul_exp_neg_mul_Ioi hj_pos hc
  have hint : ∫ x in Ioi (0 : ℝ), F j x =
      (j ! * Real.Gamma ((j : ℝ) + ν + 1))⁻¹ *
        ∫ x in Ioi (0 : ℝ), x ^ (((j : ℝ) + ν + k + 1) - 1) * Real.exp (-(c * x)) := by
    dsimp [F]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (j : ℝ) + ν + k + 1 - 1 = (j : ℝ) + ν + k by ring,
      show -c * x = -(c * x) by ring, div_eq_inv_mul]
  rw [hint, hGint, one_div, Real.inv_rpow hc.le]
  ring

/-- Zeroth moment (total mass) of `besselIMeasure ν c` for `-1 < ν` and `0 < c`:
`∫ 1 ∂(besselIMeasure ν c) = c ^ (-(ν + 1)) * exp (1 / c)`. -/
theorem integral_besselIMeasure_one {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    ∫ _ : ℝ, (1 : ℝ) ∂(besselIMeasure ν c) = c ^ (-(ν + 1)) * Real.exp (1 / c) := by
  have hs := hasSum_integral_pow_besselIMeasure hν hc 0
  simp only [pow_zero, Nat.cast_zero, add_zero] at hs
  have hexp : HasSum (fun j : ℕ ↦ c ^ (-(ν + 1)) * ((1 / c) ^ j / j !))
      (c ^ (-(ν + 1)) * Real.exp (1 / c)) := by
    have h0 : HasSum (fun j : ℕ ↦ (1 / c) ^ j / j !) (Real.exp (1 / c)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 / c)
    exact h0.mul_left _
  refine hs.unique (hexp.congr_fun fun j ↦ ?_)
  have hG : Real.Gamma ((j : ℝ) + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])).ne'
  have hpow : c ^ ((j : ℝ) + ν + 1) = c ^ (ν + 1) * c ^ j := by
    rw [show (j : ℝ) + ν + 1 = (ν + 1) + (j : ℝ) by ring, Real.rpow_add hc, Real.rpow_natCast]
  rw [hpow, Real.rpow_neg hc.le, one_div, inv_pow]
  field_simp [hG, (Real.rpow_pos_of_pos hc (ν + 1)).ne', (pow_pos hc j).ne']

/-- First moment of `besselIMeasure ν c` for `-1 < ν` and `0 < c`:
`∫ x ∂(besselIMeasure ν c) = c ^ (-(ν + 3)) * (1 + c * (ν + 1)) * exp (1 / c)`. -/
theorem integral_id_besselIMeasure {ν c : ℝ} (hν : -1 < ν) (hc : 0 < c) :
    ∫ x : ℝ, x ∂(besselIMeasure ν c) = c ^ (-(ν + 3)) * (1 + c * (ν + 1)) * Real.exp (1 / c) := by
  have hs := hasSum_integral_pow_besselIMeasure hν hc 1
  simp only [pow_one, Nat.cast_one] at hs
  have hexp : HasSum (fun j : ℕ ↦ (1 / c) ^ j / j !) (Real.exp (1 / c)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 / c)
  have hpart1 : HasSum (fun j : ℕ ↦ (j : ℝ) / (j ! * c ^ ((j : ℝ) + ν + 2)))
      (c ^ (-(ν + 3)) * Real.exp (1 / c)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, sub_zero]
    refine (hexp.mul_left (c ^ (-(ν + 3)))).congr_fun fun m ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : c ^ (((m + 1 : ℕ) : ℝ) + ν + 2) = c ^ (ν + 3) * c ^ m := by
      rw [show (((m + 1 : ℕ) : ℝ) + ν + 2) = (ν + 3) + (m : ℝ) by push_cast; ring,
        Real.rpow_add hc, Real.rpow_natCast]
    rw [Nat.factorial_succ, Nat.cast_mul, hpow, Real.rpow_neg hc.le, one_div, inv_pow]
    push_cast
    field_simp [hm1, (Real.rpow_pos_of_pos hc (ν + 3)).ne', (pow_pos hc m).ne']
  have hpart2 : HasSum (fun j : ℕ ↦ (ν + 1) / (j ! * c ^ ((j : ℝ) + ν + 2)))
      ((ν + 1) * c ^ (-(ν + 2)) * Real.exp (1 / c)) := by
    refine (hexp.mul_left ((ν + 1) * c ^ (-(ν + 2)))).congr_fun fun j ↦ ?_
    have hpow : c ^ ((j : ℝ) + ν + 2) = c ^ (ν + 2) * c ^ j := by
      rw [show (j : ℝ) + ν + 2 = (ν + 2) + (j : ℝ) by ring, Real.rpow_add hc, Real.rpow_natCast]
    rw [hpow, Real.rpow_neg hc.le, one_div, inv_pow]
    field_simp [(Real.rpow_pos_of_pos hc (ν + 2)).ne', (pow_pos hc j).ne']
  have hsum := hpart1.add hpart2
  have hcomb : c ^ (-(ν + 3)) * Real.exp (1 / c) +
      (ν + 1) * c ^ (-(ν + 2)) * Real.exp (1 / c) =
      c ^ (-(ν + 3)) * (1 + c * (ν + 1)) * Real.exp (1 / c) := by
    have hpow_step : c ^ (-(ν + 2)) = c ^ (-(ν + 3)) * c := by
      rw [← Real.rpow_add_one hc.ne']
      congr 1
      ring
    rw [hpow_step]
    ring
  rw [hcomb] at hsum
  refine hs.unique (hsum.congr_fun fun j ↦ ?_)
  have hjν : (j : ℝ) + ν + 1 ≠ 0 := by linarith [j.cast_nonneg (α := ℝ)]
  have hG : Real.Gamma ((j : ℝ) + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])).ne'
  rw [show (j : ℝ) + ν + 1 + 1 = ((j : ℝ) + ν + 1) + 1 by ring, Real.Gamma_add_one hjν,
    show (j : ℝ) + ν + 1 + 1 = (j : ℝ) + ν + 2 by ring]
  field_simp [hG]
  ring

/-! ### Derivatives, contiguous recurrence, and vector Pearson equation -/

private lemma hasDerivAt_rpow_div_two_mul_besselI (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (ν / 2) * besselI ν (2 * √t))
      (ν * x ^ (ν / 2 - 1) * besselI ν (2 * √x) +
        x ^ ((ν - 1) / 2) * besselI (ν + 1) (2 * √x)) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (ν / 2)) ((ν / 2) * x ^ (ν / 2 - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have hsqrt : HasDerivAt (fun t : ℝ ↦ 2 * √t) (2 * (2 * √x)⁻¹) x := by
    simpa [one_div] using (hasDerivAt_sqrt hx.ne').const_mul 2
  have hB : HasDerivAt (fun t : ℝ ↦ besselI ν (2 * √t))
      ((besselI (ν + 1) (2 * √x) + ν / (2 * √x) * besselI ν (2 * √x)) *
        (2 * (2 * √x)⁻¹)) x :=
    (hasDerivAt_besselI ν (by positivity)).comp x hsqrt
  refine (hpow.mul hB).congr_deriv ?_
  have hsq : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have h1 : x ^ (ν / 2) * (√x)⁻¹ = x ^ ((ν - 1) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_neg hx.le, ← rpow_add hx]
    congr 1
    ring
  have h2 : x ^ (ν / 2) * (ν / (2 * √x) * (√x)⁻¹) = (ν / 2) * x ^ (ν / 2 - 1) := by
    have hxx : √x * √x = x := mul_self_sqrt hx.le
    rw [show x ^ (ν / 2) * (ν / (2 * √x) * (√x)⁻¹) =
      (ν / 2) * (x ^ (ν / 2) * (√x * √x)⁻¹) by ring, hxx, ← rpow_neg_one x, ← rpow_add hx]
    congr 2
  have hderiv2 : 2 * (2 * √x)⁻¹ = (√x)⁻¹ := by field_simp [hsq]
  rw [hderiv2]
  linear_combination besselI (ν + 1) (2 * √x) * h1 + besselI ν (2 * √x) * h2

/-- Contiguous recurrence for `besselIWeight` on `(0, ∞)`:
`ω_{ν + 2, c}(x) = x * ω_{ν, c}(x) - (ν + 1) * ω_{ν + 1, c}(x)`. -/
theorem besselIWeight_add_two (ν c : ℝ) {x : ℝ} (hx : 0 < x) :
    besselIWeight (ν + 2) c x =
      x * besselIWeight ν c x - (ν + 1) * besselIWeight (ν + 1) c x := by
  have hrec := besselI_sub_besselI (ν + 1) (x := 2 * √x) (by positivity)
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec
  have hI : besselI (ν + 2) (2 * √x) =
      besselI ν (2 * √x) - (ν + 1) / √x * besselI (ν + 1) (2 * √x) := by
    have h2 : 2 * (ν + 1) / (2 * √x) = (ν + 1) / √x := by
      field_simp [(sqrt_pos.mpr hx).ne']
    rw [h2] at hrec
    linarith
  have hp1 : x ^ ((ν + 2) / 2) = x * x ^ (ν / 2) := by
    rw [show (ν + 2) / 2 = ν / 2 + 1 by ring, rpow_add_one hx.ne', mul_comm]
  have hp2 : x ^ ((ν + 2) / 2) / √x = x ^ ((ν + 1) / 2) := by
    rw [sqrt_eq_rpow, div_eq_mul_inv, ← rpow_neg hx.le, ← rpow_add hx]
    congr 1
    ring
  rw [besselIWeight_of_pos (ν + 2) c hx, besselIWeight_of_pos ν c hx,
    besselIWeight_of_pos (ν + 1) c hx, hI]
  linear_combination besselI ν (2 * √x) * exp (-c * x) * hp1 -
    (ν + 1) * besselI (ν + 1) (2 * √x) * exp (-c * x) * hp2

/-- Derivative of `besselIWeight ν c` on `(0, ∞)`:
`ω_{ν, c}'(x) = ((ν - c * x) * ω_{ν, c}(x) + ω_{ν + 1, c}(x)) / x`. -/
theorem hasDerivAt_besselIWeight (ν c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselIWeight ν c)
      (((ν - c * x) * besselIWeight ν c x + besselIWeight (ν + 1) c x) / x) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ exp (-c * t)) (-c * exp (-c * x)) x :=
    (((hasDerivAt_id' x).const_mul (-c)).exp).congr_deriv (by ring)
  have hd := (hasDerivAt_rpow_div_two_mul_besselI ν hx).mul hexp
  have hev : besselIWeight ν c =ᶠ[𝓝 x]
      (fun t : ℝ ↦ t ^ (ν / 2) * besselI ν (2 * √t)) * fun t : ℝ ↦ exp (-c * t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact besselIWeight_of_pos ν c ht
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hp1 : x ^ (ν / 2 - 1) = x ^ (ν / 2) / x := by
    rw [rpow_sub_one hx.ne', div_eq_mul_inv]
  have hp2 : x ^ ((ν - 1) / 2) = x ^ ((ν + 1) / 2) / x := by
    rw [show x ^ ((ν + 1) / 2) / x = x ^ ((ν + 1) / 2) * x⁻¹ from div_eq_mul_inv _ _,
      ← rpow_neg_one x, ← rpow_add hx]
    congr 1
    ring
  rw [besselIWeight_of_pos ν c hx, besselIWeight_of_pos (ν + 1) c hx, hp1, hp2]
  field_simp [hx.ne']
  ring

/-- Derivative of `besselIWeight (ν + 1) c` on `(0, ∞)`:
`ω_{ν + 1, c}'(x) = ω_{ν, c}(x) - c * ω_{ν + 1, c}(x)`. -/
theorem hasDerivAt_besselIWeight_add_one (ν c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselIWeight (ν + 1) c)
      (besselIWeight ν c x - c * besselIWeight (ν + 1) c x) x := by
  refine (hasDerivAt_besselIWeight (ν + 1) c hx).congr_deriv ?_
  rw [show ν + 1 + 1 = ν + 2 by ring, besselIWeight_add_two ν c hx]
  field_simp [hx.ne']
  ring

/-- First component of the weighted Pearson ODE `x * ω_{ν, c}'(x) = (ν - c * x) * ω_{ν, c}(x) +
ω_{ν + 1, c}(x)` for `0 < x`. -/
theorem mul_deriv_besselIWeight_fst (ν c : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (besselIWeight ν c) x =
      (ν - c * x) * besselIWeight ν c x + besselIWeight (ν + 1) c x := by
  rw [(hasDerivAt_besselIWeight ν c hx).deriv]
  field_simp [hx.ne']

/-- Second component of the weighted Pearson ODE `x * ω_{ν + 1, c}'(x) = x * ω_{ν, c}(x) -
c * x * ω_{ν + 1, c}(x)` for `0 < x`. -/
theorem mul_deriv_besselIWeight_snd (ν c : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (besselIWeight (ν + 1) c) x =
      x * besselIWeight ν c x - c * x * besselIWeight (ν + 1) c x := by
  rw [(hasDerivAt_besselIWeight_add_one ν c hx).deriv]
  ring

/-- First component of the vector Pearson derivative `[x * ω_{ν, c}(x)]' =
(ν + 1 - c * x) * ω_{ν, c}(x) + ω_{ν + 1, c}(x)` for `0 < x`. -/
theorem hasDerivAt_mul_besselIWeight_fst (ν c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * besselIWeight ν c t)
      ((ν + 1 - c * x) * besselIWeight ν c x + besselIWeight (ν + 1) c x) x := by
  refine ((hasDerivAt_id' x).mul (hasDerivAt_besselIWeight ν c hx)).congr_deriv ?_
  field_simp [hx.ne']
  ring

/-- Second component of the vector Pearson derivative `[x * ω_{ν + 1, c}(x)]' =
x * ω_{ν, c}(x) + (1 - c * x) * ω_{ν + 1, c}(x)` for `0 < x`. -/
theorem hasDerivAt_mul_besselIWeight_snd (ν c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * besselIWeight (ν + 1) c t)
      (x * besselIWeight ν c x + (1 - c * x) * besselIWeight (ν + 1) c x) x := by
  refine ((hasDerivAt_id' x).mul (hasDerivAt_besselIWeight_add_one ν c hx)).congr_deriv ?_
  ring

/-- Counterexample to the literal printed first component of the Pearson equation in
`arXiv:2309.11864v1` Section 2.3 (lines 241–243): for `-1 < ν` and `0 < x`, `[x * w₁]'` does not
equal `(ν - c * x) * w₁ + w₂` because `w₁(x) > 0`. -/
theorem not_hasDerivAt_mul_besselIWeight_fst_paper {ν : ℝ} (hν : -1 < ν) (c : ℝ) {x : ℝ}
    (hx : 0 < x) :
    ¬ HasDerivAt (fun t : ℝ ↦ t * besselIWeight ν c t)
      ((ν - c * x) * besselIWeight ν c x + besselIWeight (ν + 1) c x) x := by
  intro hpaper
  have heq := (hasDerivAt_mul_besselIWeight_fst ν c hx).unique hpaper
  have hpos := besselIWeight_pos hν c hx
  linarith

/-- Counterexample to the literal printed second component of the Pearson equation in
`arXiv:2309.11864v1` Section 2.3 (lines 241–243): for `-1 < ν` and `0 < x`, `[x * w₂]'` does not
equal `x * w₁ - c * x * w₂` because `w₂(x) > 0`. -/
theorem not_hasDerivAt_mul_besselIWeight_snd_paper {ν : ℝ} (hν : -1 < ν) (c : ℝ) {x : ℝ}
    (hx : 0 < x) :
    ¬ HasDerivAt (fun t : ℝ ↦ t * besselIWeight (ν + 1) c t)
      (x * besselIWeight ν c x - c * x * besselIWeight (ν + 1) c x) x := by
  intro hpaper
  have heq := (hasDerivAt_mul_besselIWeight_snd ν c hx).unique hpaper
  have hpos := besselIWeight_pos (by linarith : -1 < ν + 1) c hx
  linarith

/-- Universal `¬ ∀` refutation of both components of the printed vector Pearson equation in
`arXiv:2309.11864v1` Section 2.3 (lines 241–243). -/
theorem not_forall_hasDerivAt_mul_besselIWeight_paper :
    (¬ ∀ (ν c x : ℝ), -1 < ν → 0 < c → 0 < x →
      HasDerivAt (fun t : ℝ ↦ t * besselIWeight ν c t)
        ((ν - c * x) * besselIWeight ν c x + besselIWeight (ν + 1) c x) x) ∧
    (¬ ∀ (ν c x : ℝ), -1 < ν → 0 < c → 0 < x →
      HasDerivAt (fun t : ℝ ↦ t * besselIWeight (ν + 1) c t)
        (x * besselIWeight ν c x - c * x * besselIWeight (ν + 1) c x) x) :=
  ⟨fun h ↦ not_hasDerivAt_mul_besselIWeight_fst_paper (ν := 0) (by norm_num) 1 zero_lt_one
      (h 0 1 1 (by norm_num) one_pos zero_lt_one),
   fun h ↦ not_hasDerivAt_mul_besselIWeight_snd_paper (ν := 0) (by norm_num) 1 zero_lt_one
      (h 0 1 1 (by norm_num) one_pos zero_lt_one)⟩

/-! ### Nikishin ratio sign discrepancy counterexample (Section 2.3, lines 245–246) -/

/-- At every positive zero `j = j_{ν+1, n}` of `J_{ν+1}` (`-1 < ν`, `1 ≤ n`),
`J_{ν+2}(j) / J_{ν+1}'(j) = -1`. -/
theorem besselJ_add_two_div_deriv_besselJ_add_one_eq_neg_one {ν : ℝ} (hν : -1 < ν)
    {n : ℕ} (hn : 1 ≤ n) :
    besselJ (ν + 2) (besselJOrderZero (ν + 1) n) /
        deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) n) = -1 := by
  have hν1 : -1 < ν + 1 := by linarith
  set j := besselJOrderZero (ν + 1) n
  have hj_pos : 0 < j := besselJOrderZero_pos hν1 hn
  have hj_zero : besselJ (ν + 1) j = 0 := besselJ_besselJOrderZero hν1 hn
  have hdj_ne : deriv (besselJ (ν + 1)) j ≠ 0 :=
    deriv_besselJ_besselJOrderZero_ne_zero hν1 hn
  have hderiv : deriv (besselJ (ν + 1)) j = -besselJ (ν + 2) j := by
    rw [(hasDerivAt_besselJ (ν + 1) hj_pos).deriv, hj_zero, mul_zero, zero_sub,
      show ν + 1 + 1 = ν + 2 by ring]
  rw [hderiv, div_neg, div_self (by intro h0; exact hdj_ne (by rw [hderiv, h0, neg_zero]))]

/-- At every positive zero `j = j_{ν+1, n}` of `J_{ν+1}` (`-1 < ν`, `1 ≤ n`), the repaired ratio
`J_ν(j) / J_{ν+1}'(j)` equals `1`. -/
theorem besselJ_div_deriv_besselJ_add_one_eq_one {ν : ℝ} (hν : -1 < ν)
    {n : ℕ} (hn : 1 ≤ n) :
    besselJ ν (besselJOrderZero (ν + 1) n) /
        deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) n) = 1 := by
  have hν1 : -1 < ν + 1 := by linarith
  set j := besselJOrderZero (ν + 1) n
  have hj_pos : 0 < j := besselJOrderZero_pos hν1 hn
  have hj_zero : besselJ (ν + 1) j = 0 := besselJ_besselJOrderZero hν1 hn
  have hdj_ne : deriv (besselJ (ν + 1)) j ≠ 0 :=
    deriv_besselJ_besselJOrderZero_ne_zero hν1 hn
  have hrec := two_mul_self_mul_besselJ (ν + 1) j
  rw [hj_zero, mul_zero, show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec
  have hJ_eq : besselJ ν j = -besselJ (ν + 2) j := by
    have hmul : j * (besselJ ν j + besselJ (ν + 2) j) = 0 := by linarith
    have hsum : besselJ ν j + besselJ (ν + 2) j = 0 := (mul_eq_zero.mp hmul).resolve_left hj_pos.ne'
    linarith
  have hneg := besselJ_add_two_div_deriv_besselJ_add_one_eq_neg_one hν hn
  rw [hJ_eq, neg_div, hneg, neg_neg]

/-- Strict lower bound on the weight ratio: `(ν + 1) / x < ω_{ν, c}(x) / ω_{ν + 1, c}(x)` for all
`-1 < ν`, `c : ℝ`, and `0 < x`. -/
theorem besselIWeight_ratio_gt_div {ν : ℝ} (hν : -1 < ν) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (ν + 1) / x < besselIWeight ν c x / besselIWeight (ν + 1) c x := by
  have hw1 : 0 < besselIWeight (ν + 1) c x := besselIWeight_pos (by linarith) c hx
  have hw2 : 0 < besselIWeight (ν + 2) c x := besselIWeight_pos (by linarith) c hx
  have hrec := besselIWeight_add_two ν c hx
  have hsplit : besselIWeight ν c x / besselIWeight (ν + 1) c x =
      (ν + 1) / x + besselIWeight (ν + 2) c x / (x * besselIWeight (ν + 1) c x) := by
    field_simp [hx.ne', hw1.ne']
    linarith
  rw [hsplit]
  have hrem : 0 < besselIWeight (ν + 2) c x / (x * besselIWeight (ν + 1) c x) := by positivity
  linarith

/-- Summability of the series in `arXiv:2309.11864v1` Section 2.3 (lines 245–246) for `-1 < ν` and
`0 < x`. -/
theorem summable_besselIWeight_paper_series {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦
      (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
        (besselJ (ν + 2) (besselJOrderZero (ν + 1) (n + 1)) /
          deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1))) := by
  have hneg : ∀ n : ℕ,
      (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
        (besselJ (ν + 2) (besselJOrderZero (ν + 1) (n + 1)) /
          deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1))) =
      -((x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹) := fun n ↦ by
    rw [besselJ_add_two_div_deriv_besselJ_add_one_eq_neg_one hν (by omega), mul_neg_one]
  simp_rw [hneg]
  refine Summable.neg ?_
  have hp : Summable fun n : ℕ ↦ 16 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have h1 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := summable_one_div_nat_pow.mpr one_lt_two
    have h2 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
      simpa using (summable_nat_add_iff 1 (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)).mpr h1
    exact h2.mul_left 16
  refine hp.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hlb := sqrt_sub_quarter_sq_add_sq_le_besselJOrderZero (by linarith : 0 ≤ ν + 1)
    (by omega : 1 ≤ n + 1)
  have hsq : (((n + 1 : ℕ) : ℝ) - 1 / 4) ^ 2 + (ν + 1) ^ 2 ≤
      (besselJOrderZero (ν + 1) (n + 1)) ^ 2 := by
    have h2 := pow_le_pow_left₀ (sqrt_nonneg _) hlb 2
    rwa [sq_sqrt (by positivity)] at h2
  have hn_le : ((n : ℝ) + 1) / 2 ≤ ((n + 1 : ℕ) : ℝ) - 1 / 4 := by
    push_cast
    linarith [n.cast_nonneg (α := ℝ)]
  have hn_sq : ((n : ℝ) + 1) ^ 2 / 4 ≤ (besselJOrderZero (ν + 1) (n + 1)) ^ 2 := by
    have h1 : (((n : ℝ) + 1) / 2) ^ 2 ≤ (((n + 1 : ℕ) : ℝ) - 1 / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn_le 2
    rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    linarith [sq_nonneg (ν + 1)]
  have hden : ((n : ℝ) + 1) ^ 2 / 16 ≤ x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4 := by
    linarith
  have hinv := inv_anti₀ (by positivity : 0 < ((n : ℝ) + 1) ^ 2 / 16) hden
  have hrhs : (((n : ℝ) + 1) ^ 2 / 16)⁻¹ = 16 * (1 / ((n : ℝ) + 1) ^ 2) := by
    field_simp
  rwa [hrhs] at hinv

/-- Strict inequality refuting the sign of the series in `arXiv:2309.11864v1` Section 2.3
(lines 245–246): for any `-1 < ν`, `c : ℝ`, and `0 < x`, every summand is strictly negative, so
the printed series is strictly below `(ν + 1) / x < ω_{ν, c}(x) / ω_{ν + 1, c}(x)`. -/
theorem paper_series_lt_besselIWeight_ratio {ν : ℝ} (hν : -1 < ν) (c : ℝ) {x : ℝ}
    (hx : 0 < x) :
    (ν + 1) / x + ∑' n : ℕ, (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
        (besselJ (ν + 2) (besselJOrderZero (ν + 1) (n + 1)) /
          deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1))) <
      besselIWeight ν c x / besselIWeight (ν + 1) c x := by
  have hterm_le : ∀ n : ℕ,
      (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
        (besselJ (ν + 2) (besselJOrderZero (ν + 1) (n + 1)) /
          deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1))) ≤ 0 := fun n ↦ by
    rw [besselJ_add_two_div_deriv_besselJ_add_one_eq_neg_one hν (by omega), mul_neg_one,
      neg_nonpos]
    positivity
  have htsum_le : ∑' n : ℕ, (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
      (besselJ (ν + 2) (besselJOrderZero (ν + 1) (n + 1)) /
        deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1))) ≤ 0 :=
    tsum_nonpos hterm_le
  linarith [besselIWeight_ratio_gt_div hν c hx]

/-- Counterexample refuting equality in `arXiv:2309.11864v1` Section 2.3 (lines 245–246) for all
`-1 < ν`, `c : ℝ`, and `0 < x`. -/
theorem besselIWeight_ratio_ne_paper_series {ν : ℝ} (hν : -1 < ν) (c : ℝ) {x : ℝ}
    (hx : 0 < x) :
    besselIWeight ν c x / besselIWeight (ν + 1) c x ≠
      (ν + 1) / x + ∑' n : ℕ, (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
        (besselJ (ν + 2) (besselJOrderZero (ν + 1) (n + 1)) /
          deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1))) :=
  (paper_series_lt_besselIWeight_ratio hν c hx).ne'

/-- Universal `¬ ∀` refutation of the printed negative-residue Mittag-Leffler series equality in
`arXiv:2309.11864v1` Section 2.3 (lines 245–246). -/
theorem not_forall_besselIWeight_ratio_eq_paper_series :
    ¬ ∀ (ν c x : ℝ), -1 < ν → 0 < c → 0 < x →
      besselIWeight ν c x / besselIWeight (ν + 1) c x =
        (ν + 1) / x + ∑' n : ℕ, (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
          (besselJ (ν + 2) (besselJOrderZero (ν + 1) (n + 1)) /
            deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1))) :=
  fun h ↦ besselIWeight_ratio_ne_paper_series (ν := 0) (by norm_num) 1 zero_lt_one
    (h 0 1 1 (by norm_num) one_pos zero_lt_one)

/-- Summability of the repaired positive-residue series with
`J_ν(j_{ν+1, n}) / J_{ν+1}'(j_{ν+1, n})` in Section 2.3 (`arXiv:2309.11864v1`, lines 245–246) for
`-1 < ν` and `0 < x`. -/
theorem summable_besselIWeight_repaired_series {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦
      (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
        (besselJ ν (besselJOrderZero (ν + 1) (n + 1)) /
          deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1))) := by
  have hfun : (fun n : ℕ ↦
      (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
        (besselJ ν (besselJOrderZero (ν + 1) (n + 1)) /
          deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1)))) =
      fun n : ℕ ↦ -((x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
        (besselJ (ν + 2) (besselJOrderZero (ν + 1) (n + 1)) /
          deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1)))) := by
    ext n
    rw [besselJ_div_deriv_besselJ_add_one_eq_one hν (by omega),
      besselJ_add_two_div_deriv_besselJ_add_one_eq_neg_one hν (by omega), mul_one, mul_neg_one,
      neg_neg]
  rw [hfun]
  exact (summable_besselIWeight_paper_series hν hx).neg

/-- Strict positivity of the repaired positive-residue series in Section 2.3
(`arXiv:2309.11864v1`, lines 245–246) for `-1 < ν` and `0 < x`. -/
theorem besselIWeight_repaired_series_pos {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 < x) :
    0 < ∑' n : ℕ, (x + (besselJOrderZero (ν + 1) (n + 1)) ^ 2 / 4)⁻¹ *
        (besselJ ν (besselJOrderZero (ν + 1) (n + 1)) /
          deriv (besselJ (ν + 1)) (besselJOrderZero (ν + 1) (n + 1))) := by
  refine (summable_besselIWeight_repaired_series hν hx).tsum_pos (fun n ↦ ?_) 0 ?_
  · rw [besselJ_div_deriv_besselJ_add_one_eq_one hν (by omega), mul_one]
    positivity
  · rw [besselJ_div_deriv_besselJ_add_one_eq_one hν (by omega), mul_one]
    positivity

end Papers.arxiv_2309_11864

end

