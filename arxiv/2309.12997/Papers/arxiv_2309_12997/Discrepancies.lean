module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Jiaxi Zhao, "Scaling Limits of
   the Wasserstein information matrix on Gaussian Mixture Models", arXiv:2309.12997 (v1),
   https://arxiv.org/abs/2309.12997. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12997.ExtendedModel
public import Papers.arxiv_2309_12997.FisherLimits
public import Papers.arxiv_2309_12997.GradientFlows
public import Papers.arxiv_2309_12997.WassersteinLimits

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Counterexamples to Source Statement Discrepancies in `arXiv:2309.12997v1`

Formalizes compiling counterexamples on genuine canonical mixture-model and integral carriers
for each mathematical discrepancy documented under `## Formalization Notes` in
`Papers/arxiv_2309_12997/README.md`.

## Main declarations

- Proposition 1 (`prop:Delta-1`): `not_one_sub_gaussianCompCDF_div_le_sq_mul_const` (L396),
  `not_sq_one_sub_sqrt_div_exp_le_sq_gaussianCDF_diff` (L461), `not_eq304_offDiag_bound`
  (L304), `not_eq310_diag_lower_bound` (L310).
- Proof of Theorem 2 (`Scaling.tex` L352): `not_isBigO_thm2_proof_remainder`.
- Lemma 1 (`lem:approx`, L636–645): `not_integrable_lemApprox_full_line`,
  `ne_lemApprox_printed_coeff`.
- Theorem 4 (`thm:second-order-metric`, `equ:2-metric`, L618–629, L708):
  `printedSecondOrderCoeff`, `printedSecondOrderEntry`, `not_isBigO_printedSecondOrderEntry`.
- Theorem 6 (`thm:WIG1`, L771): `printedSigmaMatrix`,
  `eventually_gmmFisherMatrix_ne_printedSigma_mul`.
- Example 4 (L1058–1059): `not_hasDerivAt_printed_example4`.
- Extended potential flow (`equ:ext-potential`, L1320–1321):
  `not_isBigO_extPotentialNeumannFlow_inv_sq`.

## Source correspondence

- `Scaling.tex` (`arXiv:2309.12997v1`), lines listed above.

## Formalization notes

Companion module recording compiling counterexamples for the verified source discrepancies
summarized under `## Formalization Notes` in `Papers/arxiv_2309_12997/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_12997

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

private lemma isHomogeneousMeans_finId {n : ℕ} :
    IsHomogeneousMeans (fun k : Fin (n + 1) ↦ (k : ℝ)) 1 :=
  isHomogeneousMeans_iff.mpr fun i ↦ by
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

private lemma isHomogeneousMeans_fin2_01 : IsHomogeneousMeans (![0, 1] : Fin 2 → ℝ) 1 :=
  isHomogeneousMeans_iff.mpr fun i ↦ by fin_cases i; norm_num

private lemma isValidTheta_fin1 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsValidTheta (![a] : Fin 1 → ℝ) :=
  isValidTheta_iff.mpr ⟨fun i j hij ↦ absurd hij (by fin_cases i; fin_cases j; simp),
    fun i ↦ by fin_cases i; exact ⟨ha0, ha1⟩⟩

private lemma weightsOfTheta_fin1 (a : ℝ) :
    weightsOfTheta (![a] : Fin 1 → ℝ) 0 = 1 - a ∧ weightsOfTheta (![a] : Fin 1 → ℝ) 1 = a := by
  constructor
  · rw [weightsOfTheta_apply, Fin.castSucc_zero,
      show (0 : Fin 2).succ = (0 : Fin 1).castSucc.succ from rfl,
      thetaExt_zero, thetaExt_succ_castSucc]
    rfl
  · rw [weightsOfTheta_apply, show (1 : Fin 2).castSucc = (0 : Fin 1).castSucc.succ from rfl,
      show (1 : Fin 2).succ = Fin.last 2 from rfl, thetaExt_succ_castSucc, thetaExt_last, sub_zero]
    rfl

private lemma isValidTheta_fin2 {a b : ℝ} (hb0 : 0 < b) (hba : b < a) (ha1 : a < 1) :
    IsValidTheta (![a, b] : Fin 2 → ℝ) := by
  rw [isValidTheta_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact hba
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  · fin_cases i
    · exact ⟨hb0.trans hba, ha1⟩
    · exact ⟨hb0, hba.trans ha1⟩

private lemma weightsOfTheta_fin2 (a b : ℝ) :
    weightsOfTheta (![a, b] : Fin 2 → ℝ) 0 = 1 - a ∧
      weightsOfTheta (![a, b] : Fin 2 → ℝ) 1 = a - b ∧
      weightsOfTheta (![a, b] : Fin 2 → ℝ) 2 = b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [weightsOfTheta_apply, Fin.castSucc_zero,
      show (0 : Fin 3).succ = (0 : Fin 2).castSucc.succ from rfl,
      thetaExt_zero, thetaExt_succ_castSucc]
    rfl
  · rw [weightsOfTheta_apply, show (1 : Fin 3).castSucc = (0 : Fin 2).castSucc.succ from rfl,
      show (1 : Fin 3).succ = (1 : Fin 2).castSucc.succ from rfl,
      thetaExt_succ_castSucc, thetaExt_succ_castSucc]
    rfl
  · rw [weightsOfTheta_apply, show (2 : Fin 3).castSucc = (1 : Fin 2).castSucc.succ from rfl,
      show (2 : Fin 3).succ = Fin.last 3 from rfl,
      thetaExt_succ_castSucc, thetaExt_last, sub_zero]
    rfl

/-! ### 1. Proposition 1 (`\label{prop:Delta-1}`, L304, L310, L396, L461) -/

/-- Counterexample to `Scaling.tex` L396 (`max{Φ(-x;σ), 1-Φ(x;σ)} / ρ(x;σ) < σ² M` for
`x ≥ 0`), via `ProbabilityTheory.not_gaussianQ_div_le_sq_mul_gaussianPDFReal`. -/
theorem not_one_sub_gaussianCompCDF_div_le_sq_mul_const :
    ¬ (∀ σ x : ℝ, 0 < σ → 0 ≤ x →
      (1 - gaussianCompCDF 0 σ x) / gaussianCompPDF 0 σ x < σ ^ 2 * gaussianTailDensityConst) := by
  intro h
  refine ProbabilityTheory.not_gaussianQ_div_le_sq_mul_gaussianPDFReal fun {σ x} hσ hx ↦ ?_
  have hlt := h σ x hσ hx
  have hq : 1 - gaussianCompCDF 0 σ x = gaussianQ (x / σ) := by
    rw [gaussianCompCDF_eq_zero_one hσ, sub_zero, ← gaussianQ_eq_one_sub_cdf]
  have hp_pos : 0 < gaussianCompPDF 0 σ x := gaussianCompPDF_pos hσ x
  have hmul := (div_lt_iff₀ hp_pos).mp (hq ▸ hlt)
  rw [gaussianCompPDF_apply] at hmul
  linarith

/-- Counterexample at `σ = 1` to the inequality `(1 - √(σ/(2π)) e^{-1/(2σ)})² ≤
(Φ(√σ/σ) - Φ(-√σ/σ))²` in `Scaling.tex` L461. -/
theorem not_sq_one_sub_sqrt_div_exp_le_sq_gaussianCDF_diff :
    ¬ (∀ σ : ℝ, 0 < σ →
      (1 - Real.sqrt (σ / (2 * Real.pi)) * Real.exp (-1 / (2 * σ))) ^ 2 ≤
        (gaussianCompCDF 0 1 (Real.sqrt σ / σ) -
          gaussianCompCDF 0 1 (-Real.sqrt σ / σ)) ^ 2) := by
  intro h
  have h1 := h 1 zero_lt_one
  have hphi : gaussianCompCDF 0 1 1 - gaussianCompCDF 0 1 (-1) = 1 - 2 * gaussianQ 1 := by
    rw [gaussianCompCDF_eq_zero_one zero_lt_one, gaussianCompCDF_eq_zero_one zero_lt_one,
      sub_zero, sub_zero, div_one, div_one, ← gaussianQ_eq_cdf_neg]
    linarith [gaussianQ_eq_one_sub_cdf 1]
  have hpdf : gaussianPDFReal 0 1 1 =
      Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-1 / (2 * 1)) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, one_pow,
      Real.sqrt_div zero_le_one (2 * Real.pi), Real.sqrt_one]
    norm_num
  have hmills := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 1
  have hsqrt5 : Real.sqrt (1 ^ 2 + 4) < 3 := by
    rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hq_gt : gaussianPDFReal 0 1 1 < 2 * gaussianQ 1 := by
    have h4 : 4 * gaussianPDFReal 0 1 1 / (Real.sqrt (1 ^ 2 + 4) + 1) < 2 * gaussianQ 1 := by
      have heq : 4 * gaussianPDFReal 0 1 1 / (Real.sqrt (1 ^ 2 + 4) + 1) =
          2 * (2 * gaussianPDFReal 0 1 1 / (Real.sqrt (1 ^ 2 + 4) + 1)) := by ring
      linarith
    have hpdf_pos : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
    have hden_pos : 0 < Real.sqrt (1 ^ 2 + 4) + 1 := by positivity
    have h1' : gaussianPDFReal 0 1 1 < 4 * gaussianPDFReal 0 1 1 / (Real.sqrt (1 ^ 2 + 4) + 1) :=
      (lt_div_iff₀ hden_pos).mpr (by nlinarith)
    exact h1'.trans h4
  have hq_lt : gaussianQ 1 < 1 / 2 := by
    simpa only [gaussianQ_zero] using strictAnti_gaussianQ zero_lt_one
  have hdiff_pos : 0 < 1 - 2 * gaussianQ 1 := by linarith
  have hdiff_lt : 1 - 2 * gaussianQ 1 <
      1 - Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-1 / (2 * 1)) := by
    rw [← hpdf]; linarith
  rw [Real.sqrt_one, div_one, show (-1 : ℝ) / 1 = -(1 : ℝ) by ring, hphi] at h1
  have hsq := pow_lt_pow_left₀ hdiff_lt hdiff_pos.le two_ne_zero
  linarith

private lemma integral_Ioc_sub_inv {σ : ℝ} (hσ : 0 < σ) (hσ6 : σ ≤ 1 / 6) :
    (∫ x in Set.Ioc (1 + σ) (4 / 3), (x - 1)⁻¹) = Real.log (1 / (3 * σ)) := by
  have hle : 1 + σ ≤ 4 / 3 := by linarith
  rw [← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y⁻¹) 1]
  have hlo : 1 + σ - 1 = σ := by ring
  have hhi : (4 / 3 : ℝ) - 1 = 1 / 3 := by ring
  rw [hlo, hhi, integral_inv_of_pos hσ (by norm_num : (0 : ℝ) < 1 / 3)]
  congr 1; field_simp

/-- Counterexample to Proposition 1 (`prop:Delta-1`, `Scaling.tex` L304) on the homogeneous
3-component GMM with weights `(1/3, 1/3, 1/3)` and means `(0, 1, 2)`: the `(0, 1)` off-diagonal
entry violates the `O(σ²)` upper bound for arbitrarily small `σ > 0`. -/
theorem not_eq304_offDiag_bound :
    let θ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let μ : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    IsValidTheta θ ∧ IsHomogeneousMeans μ 1 ∧ ∀ σ₀ > 0, ∃ σ ∈ Set.Ioo 0 σ₀,
      (3 * 1 * σ ^ 2 * gaussianTailDensityConst / (1 / 3)) *
          (1 + (2 * σ ^ 2 / (3 * 1 ^ 2)) * Real.exp (-1 ^ 2 / (2 * σ ^ 2))) <
        gmmWassersteinMatrix (weightsOfTheta θ) μ (fun _ ↦ σ) 0 1 := by
  let θ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let μ : Fin 3 → ℝ := fun k ↦ (k : ℝ)
  have hθ : IsValidTheta θ := isValidTheta_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hμ : IsHomogeneousMeans μ 1 := isHomogeneousMeans_finId
  have hw := weightsOfTheta_fin2 (2 / 3 : ℝ) (1 / 3 : ℝ)
  have hp_val : ∀ k : Fin 3, weightsOfTheta θ k = 1 / 3 := fun k ↦ by
    fin_cases k
    · exact hw.1.trans (by norm_num)
    · exact hw.2.1.trans (by norm_num)
    · exact hw.2.2
  have hp : ∀ k : Fin 3, 0 < weightsOfTheta θ k := fun k ↦ by rw [hp_val k]; norm_num
  refine ⟨hθ, hμ, fun σ₀ hσ₀ ↦ ?_⟩
  set M := gaussianTailDensityConst
  let σ : ℝ := min (min (σ₀ / 2) (1 / 6)) (Real.exp (-(144 * M + 2)) / 3)
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt : σ < σ₀ :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hσ6 : σ ≤ 1 / 6 := (min_le_left _ _).trans (min_le_right _ _)
  have hσ_exp : σ ≤ Real.exp (-(144 * M + 2)) / 3 := min_le_right _ _
  refine ⟨σ, ⟨hσ_pos, hσ_lt⟩, ?_⟩
  let p := weightsOfTheta θ
  let g : ℝ → ℝ := fun x ↦
    gmmThetaTangentCDF μ (fun _ ↦ σ) 0 x * gmmThetaTangentCDF μ (fun _ ↦ σ) 1 x /
      gmmPDF p μ (fun _ ↦ σ) x
  have hg_int : Integrable g := integrable_gmmWassersteinMatrix_entry hp (fun _ ↦ hσ_pos) 0 1
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    have h01 := sub_nonpos.mpr
      (gaussianCompCDF_le_of_le (show μ 0 ≤ μ 1 by dsimp [μ]; norm_num) hσ_pos x)
    have h12 := sub_nonpos.mpr
      (gaussianCompCDF_le_of_le (show μ 1 ≤ μ 2 by dsimp [μ]; norm_num) hσ_pos x)
    have hden := (gmmPDF_pos (μ := μ) hp (fun _ ↦ hσ_pos.ne') x).le
    have hprod : 0 ≤ gmmThetaTangentCDF μ (fun _ ↦ σ) 0 x *
        gmmThetaTangentCDF μ (fun _ ↦ σ) 1 x := by
      simp only [gmmThetaTangentCDF_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        Fin.castSucc_one, Fin.succ_one_eq_two]
      exact mul_nonneg_of_nonpos_of_nonpos h01 h12
    exact div_nonneg hprod hden
  have h_pt : ∀ x ∈ Set.Ioc (1 + σ) (4 / 3), σ ^ 2 / 8 * (x - 1)⁻¹ ≤ g x := by
    intro x ⟨hx1, hx2⟩
    have hx_gt1 : 1 < x := by linarith
    have hx1_pos : 0 < x - 1 := sub_pos.mpr hx_gt1
    let z : ℝ := (x - 1) / σ
    have hz1 : 1 ≤ z := (one_le_div hσ_pos).mpr (by linarith)
    have hcdf_eq : ∀ (m y : ℝ),
        gaussianCompCDF m σ y = 1 - gaussianQ ((y - m) / σ) := fun m y ↦ by
      rw [gaussianCompCDF_eq_zero_one hσ_pos, gaussianQ_eq_one_sub_cdf]; ring
    have hpdf_eq : ∀ (m y : ℝ),
        gaussianCompPDF m σ y = σ⁻¹ * gaussianPDFReal 0 1 ((y - m) / σ) := fun m y ↦ by
      let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
      rw [gaussianCompPDF_apply, show (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = v from rfl,
        TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v y,
        show √(v : ℝ) = σ from Real.sqrt_sq hσ_pos.le, div_eq_inv_mul]
    have hq_z : (σ / (2 * (x - 1))) * gaussianPDFReal 0 1 z ≤ gaussianQ z := by
      have hm := div_add_one_lt_millsRatio z
      have hratio : σ / (2 * (x - 1)) ≤ z / (z ^ 2 + 1) := by
        have h1 : σ / (2 * (x - 1)) = 1 / (2 * z) := by dsimp [z]; field_simp
        rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg z]
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
      exact mul_le_mul_of_nonneg_right (hratio.trans hm.le) (gaussianPDFReal_nonneg 0 1 z)
    have hq_x : gaussianQ (x / σ) ≤ (σ / 18) * gaussianPDFReal 0 1 z := by
      have hm := mul_gaussianQ_lt_gaussianPDFReal (x / σ)
      have hxσ : 0 < x / σ := div_pos (by linarith) hσ_pos
      have h1 : gaussianQ (x / σ) ≤ (σ / x) * gaussianPDFReal 0 1 (x / σ) := by
        calc gaussianQ (x / σ) ≤ gaussianPDFReal 0 1 (x / σ) / (x / σ) :=
              (le_div_iff₀ hxσ).mpr (by linarith)
          _ = (σ / x) * gaussianPDFReal 0 1 (x / σ) := by field_simp
      have hexp : gaussianPDFReal 0 1 (x / σ) ≤ (1 / 18 : ℝ) * gaussianPDFReal 0 1 z := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one,
          TauCeti.Probability.gaussianPDFReal_zero_one,
          mul_left_comm, mul_le_mul_iff_right₀ (by positivity)]
        have hexp_le : Real.exp (-((x / σ) ^ 2 / 2)) / Real.exp (-(z ^ 2 / 2)) ≤ 1 / 18 := by
          rw [← Real.exp_sub, show -((x / σ) ^ 2 / 2) - -(z ^ 2 / 2) =
            -((2 * x - 1) / (2 * σ ^ 2)) by dsimp [z]; field_simp; ring, Real.exp_neg]
          have hge18 : (18 : ℝ) ≤ Real.exp ((2 * x - 1) / (2 * σ ^ 2)) := by
            have h18 : (18 : ℝ) ≤ 1 + (2 * x - 1) / (2 * σ ^ 2) := by
              have hσsq : 2 * σ ^ 2 ≤ 1 / 18 := by nlinarith
              have h2x : (1 : ℝ) ≤ 2 * x - 1 := by linarith
              have hdiv : (18 : ℝ) ≤ 1 / (2 * σ ^ 2) := by
                rw [le_div_iff₀ (by positivity)]; nlinarith
              have hdiv2 : 1 / (2 * σ ^ 2) ≤ (2 * x - 1) / (2 * σ ^ 2) :=
                div_le_div_of_nonneg_right h2x (by positivity)
              linarith
            exact h18.trans (by linarith [Real.add_one_le_exp ((2 * x - 1) / (2 * σ ^ 2))])
          exact (inv_anti₀ (by norm_num) hge18).trans_eq (by norm_num)
        exact (div_le_iff₀ (Real.exp_pos _)).mp hexp_le
      have hσx : σ / x ≤ σ := div_le_self hσ_pos.le hx_gt1.le
      calc gaussianQ (x / σ) ≤ (σ / x) * gaussianPDFReal 0 1 (x / σ) := h1
        _ ≤ σ * ((1 / 18 : ℝ) * gaussianPDFReal 0 1 z) :=
            mul_le_mul hσx hexp (gaussianPDFReal_nonneg _ _ _) hσ_pos.le
        _ = (σ / 18) * gaussianPDFReal 0 1 z := by ring
    have hdiff01 : (σ ^ 2 / (4 * (x - 1))) * gaussianCompPDF (μ 1) σ x ≤
        gaussianCompCDF (μ 0) σ x - gaussianCompCDF (μ 1) σ x := by
      have h_eq : gaussianCompCDF (μ 0) σ x - gaussianCompCDF (μ 1) σ x =
          gaussianQ z - gaussianQ (x / σ) := by
        dsimp only [μ]
        rw [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, hcdf_eq, hcdf_eq, sub_zero]
        dsimp [z]; ring
      have h_pdf_z : σ * gaussianCompPDF (μ 1) σ x = gaussianPDFReal 0 1 z := by
        dsimp only [μ, z]
        rw [Fin.val_one, Nat.cast_one, hpdf_eq, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
      have h_gap : σ / (4 * (x - 1)) ≤ σ / (2 * (x - 1)) - σ / 18 := by
        have hσ_le : σ / 18 ≤ σ / (4 * (x - 1)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have hhalf : σ / (2 * (x - 1)) = σ / (4 * (x - 1)) + σ / (4 * (x - 1)) := by
          field_simp [hx1_pos.ne']; ring
        linarith
      rw [h_eq]
      calc (σ ^ 2 / (4 * (x - 1))) * gaussianCompPDF (μ 1) σ x
          = (σ / (4 * (x - 1))) * (σ * gaussianCompPDF (μ 1) σ x) := by ring
        _ = (σ / (4 * (x - 1))) * gaussianPDFReal 0 1 z := by rw [h_pdf_z]
        _ ≤ (σ / (2 * (x - 1)) - σ / 18) * gaussianPDFReal 0 1 z :=
            mul_le_mul_of_nonneg_right h_gap (gaussianPDFReal_nonneg _ _ _)
        _ = (σ / (2 * (x - 1))) * gaussianPDFReal 0 1 z - (σ / 18) * gaussianPDFReal 0 1 z := by
            ring
        _ ≤ gaussianQ z - gaussianQ (x / σ) := sub_le_sub hq_z hq_x
    have hdiff12 : (1 / 2 : ℝ) ≤ gaussianCompCDF (μ 1) σ x - gaussianCompCDF (μ 2) σ x := by
      have hF1 : (2 / 3 : ℝ) ≤ gaussianCompCDF (μ 1) σ x := by
        dsimp only [μ]
        rw [Fin.val_one, Nat.cast_one, hcdf_eq]
        have hq1 : gaussianQ z ≤ gaussianQ 1 := antitone_gaussianQ hz1
        have hq_exp : gaussianQ 1 < (1 / 2 : ℝ) * Real.exp (-1 ^ 2 / 2) :=
          gaussianQ_lt_half_mul_exp_neg_sq_div_two zero_lt_one
        have hexp_le : Real.exp (-1 ^ 2 / 2) ≤ 2 / 3 := by
          rw [show -(1 : ℝ) ^ 2 / 2 = -(1 / 2 : ℝ) by ring, Real.exp_neg]
          have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
            linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
          exact (inv_anti₀ (by norm_num) h32).trans_eq (by norm_num)
        linarith
      have hF2 : gaussianCompCDF (μ 2) σ x ≤ 1 / 18 := by
        have heq : gaussianCompCDF (μ 2) σ x = gaussianQ ((2 - x) / σ) := by
          dsimp only [μ]
          rw [Fin.val_two, Nat.cast_ofNat, gaussianCompCDF_eq_zero_one hσ_pos,
            show (x - 2) / σ = -((2 - x) / σ) by ring,
            TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← gaussianQ_eq_one_sub_cdf]
        have h4 : (4 : ℝ) ≤ (2 - x) / σ := (le_div_iff₀ hσ_pos).mpr (by linarith)
        have hq4 := (antitone_gaussianQ h4).trans
          (gaussianQ_lt_half_mul_exp_neg_sq_div_two (by norm_num : (0 : ℝ) < 4)).le
        have hexp8 : Real.exp (-4 ^ 2 / 2) ≤ 1 / 9 := by
          rw [show -(4 : ℝ) ^ 2 / 2 = -(8 : ℝ) by ring, Real.exp_neg]
          have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
          exact (inv_anti₀ (by norm_num) h9).trans_eq (by norm_num)
        rw [heq]; linarith
      linarith
    have hden_le : gmmPDF p μ (fun _ ↦ σ) x ≤ gaussianCompPDF (μ 1) σ x := by
      have hcmp : ∀ a b : Fin 3, (x - μ b) ^ 2 ≤ (x - μ a) ^ 2 →
          gaussianCompPDF (μ a) σ x ≤ gaussianCompPDF (μ b) σ x := fun a b hsq ↦ by
        rw [gaussianCompPDF_eq hσ_pos, gaussianCompPDF_eq hσ_pos]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      have h01 : gaussianCompPDF (μ 0) σ x ≤ gaussianCompPDF (μ 1) σ x :=
        hcmp 0 1 (by dsimp only [μ]; rw [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
                     nlinarith)
      have h21 : gaussianCompPDF (μ 2) σ x ≤ gaussianCompPDF (μ 1) σ x :=
        hcmp 2 1 (by dsimp only [μ]; simp; nlinarith)
      rw [gmmPDF_apply, Fin.sum_univ_three, show p 0 = 1 / 3 from hp_val 0,
        show p 1 = 1 / 3 from hp_val 1, show p 2 = 1 / 3 from hp_val 2]
      linarith
    have hden_pos : 0 < gmmPDF p μ (fun _ ↦ σ) x := gmmPDF_pos hp (fun _ ↦ hσ_pos.ne') x
    have hpdf1_nn : 0 ≤ gaussianCompPDF (μ 1) σ x := gaussianCompPDF_nonneg _ _ _
    have h_num : (σ ^ 2 / (8 * (x - 1))) * gaussianCompPDF (μ 1) σ x ≤
        gmmThetaTangentCDF μ (fun _ ↦ σ) 0 x * gmmThetaTangentCDF μ (fun _ ↦ σ) 1 x := by
      have h_eq : gmmThetaTangentCDF μ (fun _ ↦ σ) 0 x * gmmThetaTangentCDF μ (fun _ ↦ σ) 1 x =
          (gaussianCompCDF (μ 0) σ x - gaussianCompCDF (μ 1) σ x) *
            (gaussianCompCDF (μ 1) σ x - gaussianCompCDF (μ 2) σ x) := by
        simp only [gmmThetaTangentCDF_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one,
          Fin.castSucc_one, Fin.succ_one_eq_two]
        ring
      rw [h_eq]
      calc (σ ^ 2 / (8 * (x - 1))) * gaussianCompPDF (μ 1) σ x
          = ((σ ^ 2 / (4 * (x - 1))) * gaussianCompPDF (μ 1) σ x) * (1 / 2) := by
              field_simp [hx1_pos.ne']; ring
        _ ≤ _ := mul_le_mul hdiff01 hdiff12 (by positivity)
              ((mul_nonneg (div_nonneg (sq_nonneg σ) (by linarith)) hpdf1_nn).trans hdiff01)
    calc σ ^ 2 / 8 * (x - 1)⁻¹ = (σ ^ 2 / (8 * (x - 1))) := by
          field_simp [hx1_pos.ne']
      _ = ((σ ^ 2 / (8 * (x - 1))) * gaussianCompPDF (μ 1) σ x) / gaussianCompPDF (μ 1) σ x := by
          have h1 : 0 < gaussianCompPDF (μ 1) σ x := gaussianCompPDF_pos hσ_pos x
          field_simp
      _ ≤ gmmThetaTangentCDF μ (fun _ ↦ σ) 0 x * gmmThetaTangentCDF μ (fun _ ↦ σ) 1 x /
            gmmPDF p μ (fun _ ↦ σ) x :=
          div_le_div₀
            ((mul_nonneg (div_nonneg (sq_nonneg σ) (by linarith)) hpdf1_nn).trans h_num)
            h_num hden_pos hden_le
  have hint_sub : IntegrableOn (fun x : ℝ ↦ σ ^ 2 / 8 * (x - 1)⁻¹) (Set.Ioc (1 + σ) (4 / 3)) := by
    refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_).const_mul _
      |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    intro x hx; change x - 1 ≠ 0; linarith [hx.1, hσ_pos]
  have hlog_ge : σ ^ 2 / 8 * Real.log (1 / (3 * σ)) ≤
      gmmWassersteinMatrix p μ (fun _ ↦ σ) 0 1 := by
    calc σ ^ 2 / 8 * Real.log (1 / (3 * σ))
        = ∫ x in Set.Ioc (1 + σ) (4 / 3), σ ^ 2 / 8 * (x - 1)⁻¹ := by
          rw [integral_const_mul, integral_Ioc_sub_inv hσ_pos hσ6]
      _ ≤ ∫ x in Set.Ioc (1 + σ) (4 / 3), g x :=
          setIntegral_mono_on hint_sub hg_int.integrableOn measurableSet_Ioc h_pt
      _ ≤ ∫ x : ℝ, g x := setIntegral_le_integral hg_int (ae_of_all _ hg_nn)
      _ = gmmWassersteinMatrix p μ (fun _ ↦ σ) 0 1 := (gmmWassersteinMatrix_apply p μ _ 0 1).symm
  have h_upper : (3 * 1 * σ ^ 2 * M / (1 / 3)) *
      (1 + (2 * σ ^ 2 / (3 * 1 ^ 2)) * Real.exp (-1 ^ 2 / (2 * σ ^ 2))) ≤ 18 * M * σ ^ 2 := by
    have hM_nn : 0 ≤ M := gaussianTailDensityConst_pos.le
    have hexp_le : (2 * σ ^ 2 / (3 * 1 ^ 2)) * Real.exp (-1 ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
      have h1 : 2 * σ ^ 2 / (3 * 1 ^ 2) ≤ 1 := by nlinarith
      have h2 : Real.exp (-1 ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      nlinarith [Real.exp_pos (-1 ^ 2 / (2 * σ ^ 2))]
    have h12' : 1 + (2 * σ ^ 2 / (3 * 1 ^ 2)) * Real.exp (-1 ^ 2 / (2 * σ ^ 2)) ≤ 2 := by linarith
    calc (3 * 1 * σ ^ 2 * M / (1 / 3)) *
          (1 + (2 * σ ^ 2 / (3 * 1 ^ 2)) * Real.exp (-1 ^ 2 / (2 * σ ^ 2)))
        ≤ (3 * 1 * σ ^ 2 * M / (1 / 3)) * 2 :=
          mul_le_mul_of_nonneg_left h12' (div_nonneg (by positivity) (by norm_num))
      _ = 18 * M * σ ^ 2 := by ring
  have h_log_gt : 144 * M < Real.log (1 / (3 * σ)) := by
    have h3σ : 3 * σ ≤ Real.exp (-(144 * M + 2)) := by linarith
    have h1_ge : Real.exp (144 * M + 2) ≤ 1 / (3 * σ) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left h3σ (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    have hlog := Real.log_le_log (Real.exp_pos _) h1_ge
    rw [Real.log_exp] at hlog; linarith
  have h_gap : 18 * M * σ ^ 2 < σ ^ 2 / 8 * Real.log (1 / (3 * σ)) := by
    nlinarith [sq_pos_of_pos hσ_pos]
  linarith

/-- Counterexample to Proposition 1 (`prop:Delta-1`, `Scaling.tex` L310) on the homogeneous
2-component GMM with `p = (1/2, 1/2)`, `μ = (0, 1)`, and `σ = 10`: the spurious `σ⁴ M²` lower
term exceeds `(G_W)_{00}` when combined with `gmmWassersteinMatrix_diag_le`. -/
theorem not_eq310_diag_lower_bound :
    let θ : Fin 1 → ℝ := ![1 / 2]
    let p : Fin 2 → ℝ := weightsOfTheta θ
    let μ : Fin 2 → ℝ := ![0, 1]
    let σ : ℝ := 10
    let M := gaussianTailDensityConst
    IsValidTheta θ ∧ IsHomogeneousMeans μ 1 ∧
      gmmWassersteinMatrix p μ (fun _ ↦ σ) 0 0 <
        σ ^ 4 * M ^ 2 / (2 * max (p 0) (p 1)) +
          (1 - Real.sqrt (2 * σ / Real.pi) * Real.exp (-1 / (2 * σ)) -
            Real.exp (-1 ^ 2 / (2 * σ ^ 2)) / min (p 0) (p 1)) *
            gmmTwoCompIntegral p μ (fun _ ↦ σ) 0 := by
  let θ : Fin 1 → ℝ := ![1 / 2]
  let p : Fin 2 → ℝ := weightsOfTheta θ
  let μ : Fin 2 → ℝ := ![0, 1]
  let σ : ℝ := 10
  let M := gaussianTailDensityConst
  have hθ : IsValidTheta θ := isValidTheta_fin1 (by norm_num) (by norm_num)
  have hμ : IsHomogeneousMeans μ 1 := isHomogeneousMeans_fin2_01
  have hw := weightsOfTheta_fin1 (1 / 2 : ℝ)
  have hp0 : p 0 = 1 / 2 := hw.1.trans (by norm_num)
  have hp1 : p 1 = 1 / 2 := hw.2
  have hp : ∀ k : Fin 2, 0 < p k := fun k ↦ by
    fin_cases k
    · exact hp0 ▸ by norm_num
    · exact hp1 ▸ by norm_num
  have hdiag :=
    gmmWassersteinMatrix_diag_le (σ := fun _ ↦ σ) (hμ.strictMono zero_lt_one) hp
      (fun _ ↦ by dsimp [σ]; norm_num) 0
  have hdiag_le : gmmWassersteinMatrix p μ (fun _ ↦ σ) 0 0 ≤
      gmmTwoCompIntegral p μ (fun _ ↦ σ) 0 + 200 * M ^ 2 := by
    refine hdiag.trans_eq ?_
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hp0, hp1]
    dsimp only [σ, M]; ring
  have hI_le : gmmTwoCompIntegral p μ (fun _ ↦ σ) 0 ≤ 90 := by
    rw [gmmTwoCompIntegral_apply]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, μ, Matrix.cons_val_zero,
      Matrix.cons_val_one, hp0, hp1]
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ((1 / 2 : ℝ) * gaussianCompPDF 0 10 x + (1 / 2 : ℝ) * gaussianCompPDF 1 10 x)⁻¹ ≤ 90 := by
      intro x hx
      have hlow_comp : ∀ m ∈ ({0, 1} : Set ℝ), (30 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ≤ gaussianCompPDF m 10 x := by
        intro m hm
        rw [gaussianCompPDF_eq (by norm_num : (0 : ℝ) < 10)]
        have hsqrt : Real.sqrt (2 * Real.pi) * 10 ≤ 30 := by
          have h2pi : Real.sqrt (2 * Real.pi) ≤ 3 :=
            (Real.sqrt_lt' (by positivity)).mpr (by linarith [Real.pi_lt_four]) |>.le
          linarith
        have hpinv : (30 : ℝ)⁻¹ ≤ (Real.sqrt (2 * Real.pi) * 10)⁻¹ :=
          inv_anti₀ (by positivity) hsqrt
        have hexp_ge : (3 : ℝ)⁻¹ ≤ Real.exp (-(x - m) ^ 2 / (2 * 10 ^ 2)) := by
          rw [show -(x - m) ^ 2 / (2 * 10 ^ 2) = -((x - m) ^ 2 / 200) by ring, Real.exp_neg]
          have hm_sq : (x - m) ^ 2 ≤ 1 := by rcases hm with rfl | rfl <;> nlinarith [hx.1, hx.2]
          have h1 : Real.exp ((x - m) ^ 2 / 200) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          exact inv_anti₀ (Real.exp_pos _) (h1.trans he3)
        calc (30 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ≤ _ :=
              mul_le_mul hpinv hexp_ge (by positivity) (by positivity)
          _ = (Real.sqrt (2 * Real.pi) * 10)⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * 10 ^ 2)) := by ring
      have hsum : (90 : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * gaussianCompPDF 0 10 x +
          (1 / 2 : ℝ) * gaussianCompPDF 1 10 x := by
        have h0 := hlow_comp 0 (Or.inl rfl)
        have h1 := hlow_comp 1 (Or.inr rfl)
        linarith
      exact (inv_anti₀ (by norm_num) hsum).trans_eq (inv_inv 90)
    have hcont : Continuous (fun x : ℝ ↦
        ((1 / 2 : ℝ) * gaussianCompPDF 0 10 x + (1 / 2 : ℝ) * gaussianCompPDF 1 10 x)⁻¹) :=
      (((continuous_gaussianCompPDF_of_pos (by norm_num : (0 : ℝ) < 10)).const_mul _).add
        ((continuous_gaussianCompPDF_of_pos (by norm_num : (0 : ℝ) < 10)).const_mul _)).inv₀
        fun x ↦ (add_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
          (gaussianCompPDF_pos (by norm_num : (0 : ℝ) < 10) x))
          (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
            (gaussianCompPDF_pos (by norm_num : (0 : ℝ) < 10) x))).ne'
    exact (intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      intervalIntegrable_const hpt).trans_eq (by simp)
  have hI_nn : 0 ≤ gmmTwoCompIntegral p μ (fun _ ↦ σ) 0 := by
    rw [gmmTwoCompIntegral_apply]
    refine intervalIntegral.integral_nonneg
      (by dsimp [μ]; norm_num : μ (0 : Fin 1).castSucc ≤ μ (0 : Fin 1).succ)
      fun x _ ↦ inv_nonneg.mpr (add_nonneg (mul_nonneg (hp 0).le (gaussianCompPDF_nonneg _ _ _))
        (mul_nonneg (hp 1).le (gaussianCompPDF_nonneg _ _ _)))
  have hcoeff_ge : -4 ≤ 1 - Real.sqrt (2 * σ / Real.pi) * Real.exp (-1 / (2 * σ)) -
      Real.exp (-1 ^ 2 / (2 * σ ^ 2)) / min (p 0) (p 1) := by
    have hsqrt : Real.sqrt (2 * σ / Real.pi) ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ Real.pi_pos]
      dsimp only [σ]; linarith [Real.pi_gt_three]
    have he1 : Real.exp (-1 / (2 * σ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by dsimp only [σ]; norm_num)
    have he2 : Real.exp (-1 ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by dsimp only [σ]; norm_num)
    have hmin : min (p 0) (p 1) = 1 / 2 := by rw [hp0, hp1, min_self]
    rw [hmin]
    nlinarith [Real.sqrt_nonneg (2 * σ / Real.pi), Real.exp_pos (-1 / (2 * σ))]
  have hM2 : 3 ≤ M ^ 2 := by
    dsimp only [M]; rw [gaussianTailDensityConst_def, div_pow, Real.sq_sqrt (by positivity)]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have he : 2 < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
    nlinarith
  have hmax : max (p 0) (p 1) = 1 / 2 := by rw [hp0, hp1, max_self]
  refine ⟨hθ, hμ, ?_⟩
  rw [hmax]
  nlinarith

/-! ### 2. Proof of Theorem 2 (`Scaling.tex` L352) -/

/-- Counterexample to `Scaling.tex` L352: when `p₁ ≠ p₂`, `(√(2π) σ³ / (p₁ l)) exp((l/σ)²/2)`
differs from `(2 √(2π) σ³ / (p₁ d)) √(p₁ / p₂) exp((d/(2σ))²/2)` by `Θ(σ⁵ exp(d²/(8σ²)))`, which is
not `O(σ²)` as `σ → 0⁺`. -/
theorem not_isBigO_thm2_proof_remainder :
    let d : ℝ := 1
    let p₁ : ℝ := 1 / 3
    let p₂ : ℝ := 2 / 3
    let l : ℝ → ℝ := fun σ ↦ gaussianMatchPoint d 1 p₁ p₂ σ
    ¬ ((fun σ : ℝ ↦
        (Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * l σ)) * Real.exp ((l σ / σ) ^ 2 / 2) -
        (2 * Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * d)) * Real.sqrt (p₁ / p₂) *
          Real.exp ((d / (2 * σ)) ^ 2 / 2))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 2)) := by
  intro d p₁ p₂ l hbig
  set Λ : ℝ := Real.log (p₁ / p₂)
  have hΛ_neg : Λ < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hd : 0 < d := by norm_num
  have hp₁ : 0 < p₁ := by norm_num
  have hp₂ : 0 < p₂ := by norm_num
  have hl_eq : ∀ σ, l σ = d / 2 + σ ^ 2 / d * Λ := fun σ ↦ gaussianMatchPoint_one hd p₁ p₂ σ
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  have hl_small : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < l σ ∧ l σ < d / 2 := by
    have hpos_bd : 0 < -d ^ 2 / (4 * Λ) :=
      div_pos_of_neg_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hd)) (by linarith)
    have hlt : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), σ ^ 2 < -d ^ 2 / (4 * Λ) :=
      ((continuous_pow 2).tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by simpa using hpos_bd : (0 : ℝ) ^ 2 < -d ^ 2 / (4 * Λ)))
    filter_upwards [self_mem_nhdsWithin, hlt] with σ (hσ : 0 < σ) hσ2
    rw [hl_eq]
    have hneg : σ ^ 2 / d * Λ < 0 := mul_neg_of_pos_of_neg (by positivity) hΛ_neg
    have hbd : - (σ ^ 2 / d * Λ) < d / 4 := by
      have : σ ^ 2 * (-Λ) < d ^ 2 / 4 := by
        calc σ ^ 2 * (-Λ) < (-d ^ 2 / (4 * Λ)) * (-Λ) := mul_lt_mul_of_pos_right hσ2 (by linarith)
          _ = d ^ 2 / 4 := by field_simp [hΛ_neg.ne]
      rw [neg_mul_eq_mul_neg, div_mul_eq_mul_div, div_lt_iff₀ hd]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hΛ_neg2 : 0 < -2 * Λ := by linarith
  let c0 : ℝ :=
    (2 * Real.sqrt (2 * Real.pi) / (p₁ * d)) * Real.sqrt (p₁ / p₂) * (-2 * Λ / d ^ 2)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hlow : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      c0 * (σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2))) ≤ |C| := by
    filter_upwards [self_mem_nhdsWithin, hl_small, hC] with σ (hσ : 0 < σ) ⟨hl0, hld⟩ hle
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hσ)] at hle
    have hmain : (Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * l σ)) * Real.exp ((l σ / σ) ^ 2 / 2) =
        (2 * Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * d)) * Real.sqrt (p₁ / p₂) *
          Real.exp ((d / (2 * σ)) ^ 2 / 2) *
          ((d / (2 * l σ)) * Real.exp (Λ ^ 2 * σ ^ 2 / (2 * d ^ 2))) := by
      have hexp_l : (l σ / σ) ^ 2 / 2 =
          (d / (2 * σ)) ^ 2 / 2 + Λ / 2 + Λ ^ 2 * σ ^ 2 / (2 * d ^ 2) := by
        rw [hl_eq]; field_simp [hd.ne', hσ.ne']; ring
      have hsqrt_div : Real.exp (Λ / 2) = Real.sqrt (p₁ / p₂) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hp₁ hp₂),
          show Λ / 2 = Real.log (p₁ / p₂) * (1 / 2) by dsimp [Λ]; ring]
      rw [hexp_l, Real.exp_add, Real.exp_add, hsqrt_div]
      field_simp [hd.ne', hp₁.ne', hl0.ne']
    have hfac_ge : (-2 * Λ / d ^ 2) * σ ^ 2 ≤
        (d / (2 * l σ)) * Real.exp (Λ ^ 2 * σ ^ 2 / (2 * d ^ 2)) - 1 := by
      have he1 : 1 ≤ Real.exp (Λ ^ 2 * σ ^ 2 / (2 * d ^ 2)) :=
        Real.one_le_exp (by positivity)
      have hdl : (-2 * Λ / d ^ 2) * σ ^ 2 ≤ d / (2 * l σ) - 1 := by
        have h2l : 0 < 2 * l σ := by linarith
        rw [show d / (2 * l σ) - 1 = (d - 2 * l σ) / (2 * l σ) by field_simp [hl0.ne'],
          le_div_iff₀ h2l]
        have hl_sub : d - 2 * l σ = (-2 * Λ / d) * σ ^ 2 := by rw [hl_eq]; ring
        rw [hl_sub]
        calc (-2 * Λ / d ^ 2) * σ ^ 2 * (2 * l σ) ≤ (-2 * Λ / d ^ 2) * σ ^ 2 * d :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (-2 * Λ / d) * σ ^ 2 := by field_simp [hd.ne']
      have hpos : 0 < d / (2 * l σ) := div_pos hd (by linarith)
      nlinarith
    have hB_pos : 0 < (2 * Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * d)) * Real.sqrt (p₁ / p₂) *
        Real.exp (d ^ 2 / (8 * σ ^ 2)) := by positivity
    have hdiff_ge : c0 * (σ ^ 5 * Real.exp (d ^ 2 / (8 * σ ^ 2))) ≤
        (Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * l σ)) * Real.exp ((l σ / σ) ^ 2 / 2) -
          (2 * Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * d)) * Real.sqrt (p₁ / p₂) *
            Real.exp ((d / (2 * σ)) ^ 2 / 2) := by
      rw [hmain, ← mul_sub_one, show (d / (2 * σ)) ^ 2 / 2 = d ^ 2 / (8 * σ ^ 2) by ring]
      calc c0 * (σ ^ 5 * Real.exp (d ^ 2 / (8 * σ ^ 2)))
          = ((2 * Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * d)) * Real.sqrt (p₁ / p₂) *
              Real.exp (d ^ 2 / (8 * σ ^ 2))) * ((-2 * Λ / d ^ 2) * σ ^ 2) := by
            dsimp [c0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfac_ge hB_pos.le
    have hnorm : c0 * (σ ^ 5 * Real.exp (d ^ 2 / (8 * σ ^ 2))) ≤ |C| * σ ^ 2 :=
      hdiff_ge.trans ((le_abs_self _).trans (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (sq_nonneg _))))
    have h1 : c0 * (σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2))) * σ ^ 2 ≤ |C| * σ ^ 2 := by linarith
    exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hσ)
  have hexp_top : Tendsto (fun σ : ℝ ↦ σ ^ 3 * Real.exp (d ^ 2 / (8 * σ ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hu : Tendsto (fun σ : ℝ ↦ d ^ 2 / (8 * σ ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
        (by positivity : 0 < d ^ 2 / 8) |>.congr fun σ ↦ by dsimp [Function.comp_def]; ring
    have hpow := ((tendsto_exp_div_rpow_atTop (3 / 2 : ℝ)).comp hu).const_mul_atTop
      (by positivity : 0 < (d ^ 2 / 8) ^ (3 / 2 : ℝ))
    refine hpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    dsimp only [Function.comp_def]
    rw [show d ^ 2 / (8 * σ ^ 2) = (d ^ 2 / 8) / σ ^ 2 by ring,
      Real.div_rpow (by positivity) (sq_nonneg σ),
      show (σ ^ 2) ^ (3 / 2 : ℝ) = σ ^ 3 by
        rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]; norm_num]
    field_simp
  have h1 := ((hexp_top.const_mul_atTop hc0).eventually (eventually_gt_atTop |C|)).and hlow
  obtain ⟨σ, hgt, hle⟩ := h1.exists
  linarith

/-! ### 3. Lemma 1 (`\label{lem:approx}`, `Scaling.tex` L636–645) -/

private lemma not_isBigO_balancePerturb_univ_const {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ ≠ 0)
    (c : ℝ) :
    ¬ ((fun t : ℝ ↦
        (∫ u : ℝ, (Real.exp (-u ^ 2 / 2 - t * u) +
            Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) -
          (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) - c / t ^ 3)
        =O[atTop] (fun t : ℝ ↦ t ^ (-4 : ℝ))) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  have hIpos : 0 < Asymptotics.balanceIntegral k₁ := Asymptotics.balanceIntegral_pos hk₁
  let t : ℝ := max (max T 1) (2 * (|C| + |c| + 1) / Asymptotics.balanceIntegral k₁)
  have htT : T ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have ht0 : 0 < t := by linarith
  have h1 : (∫ u : ℝ, (Real.exp (-u ^ 2 / 2 - t * u) +
      Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) = 0 :=
    integral_undef (Asymptotics.not_integrable_balancePerturb_integrand hk₁ hk₂ t)
  have h2 : (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) =
      Asymptotics.balanceIntegral k₁ / t := by
    rw [Asymptotics.balanceIntegral_eq_integral_exp]
    have hcomp := Measure.integral_comp_div
      (fun w : ℝ ↦ (Real.exp (-w) + Real.exp (w / k₁))⁻¹) t⁻¹
    rw [abs_of_pos (inv_pos.mpr ht0), smul_eq_mul] at hcomp
    have heq : (∫ x : ℝ, (Real.exp (-(x / t⁻¹)) + Real.exp ((x / t⁻¹) / k₁))⁻¹) =
        ∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹ :=
      integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only
        rw [show -(u / t⁻¹) = -u * t by field_simp, show u / t⁻¹ / k₁ = t * u / k₁ by field_simp])
    rw [← heq, hcomp]; field_simp
  have hbound := hT t htT
  rw [h1, h2, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    show t ^ (-4 : ℝ) = (t ^ 4)⁻¹ by
      rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]]
    at hbound
  have hmul : |Asymptotics.balanceIntegral k₁ * t ^ 3 + c * t| ≤ C := by
    have hle := (mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ t ^ 4)).trans_eq
      (by field_simp)
    rw [← abs_of_pos (by positivity : 0 < t ^ 4), ← abs_mul] at hle
    simpa only [show (0 - Asymptotics.balanceIntegral k₁ / t - c / t ^ 3) * t ^ 4 =
      -(Asymptotics.balanceIntegral k₁ * t ^ 3 + c * t) by field_simp; ring, abs_neg] using hle
  have htri : Asymptotics.balanceIntegral k₁ * t ^ 3 - |c| * t ≤
      |Asymptotics.balanceIntegral k₁ * t ^ 3 + c * t| := by
    have h2' := abs_add_le (Asymptotics.balanceIntegral k₁ * t ^ 3 + c * t) (-(c * t))
    rw [add_neg_cancel_right, abs_neg, abs_of_pos (by positivity), abs_mul,
      abs_of_pos ht0] at h2'
    linarith
  have ht_mul : 2 * (|C| + |c| + 1) ≤ Asymptotics.balanceIntegral k₁ * t := by
    have hmax := le_max_right (max T 1) (2 * (|C| + |c| + 1) / Asymptotics.balanceIntegral k₁)
    rw [div_le_iff₀ hIpos] at hmax
    linarith
  have ht3 : 2 * (|C| * t) + 2 * (|c| * t) + 2 * t ≤ Asymptotics.balanceIntegral k₁ * t ^ 3 := by
    calc 2 * (|C| * t) + 2 * (|c| * t) + 2 * t = 2 * (|C| + |c| + 1) * t := by ring
      _ ≤ (Asymptotics.balanceIntegral k₁ * t) * t := mul_le_mul_of_nonneg_right ht_mul ht0.le
      _ = Asymptotics.balanceIntegral k₁ * t * t * 1 := (mul_one _).symm
      _ ≤ Asymptotics.balanceIntegral k₁ * t * t * t :=
          mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = Asymptotics.balanceIntegral k₁ * t ^ 3 := by ring
  have hCt : C ≤ |C| * t := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) ht1)
  linarith [mul_nonneg (abs_nonneg C) ht0.le, mul_nonneg (abs_nonneg c) ht0.le]

/-- The full-line integral in `Scaling.tex` L640 fails to be integrable for every `t : ℝ`,
and the full-line `O(t⁻⁴)` asymptotic claim in L641 is false. -/
theorem not_integrable_lemApprox_full_line {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ ≠ 0) :
    (∀ t : ℝ, ¬ Integrable (fun u : ℝ ↦
      (Real.exp (-u ^ 2 / 2 - t * u) + Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) volume) ∧
    ¬ ((fun t : ℝ ↦
        (∫ u : ℝ, (Real.exp (-u ^ 2 / 2 - t * u) +
            Real.exp (t * u / k₁ - (u / k₂) ^ 2 / 2))⁻¹) -
          (∫ u : ℝ, (Real.exp (-u * t) + Real.exp (t * u / k₁))⁻¹) -
          (1 + k₂⁻¹ ^ 2) / 4 * Asymptotics.balanceLogSqIntegral k₁ / t ^ 3)
        =O[atTop] (fun t : ℝ ↦ t ^ (-4 : ℝ))) :=
  ⟨fun t ↦ Asymptotics.not_integrable_balancePerturb_integrand hk₁ hk₂ t,
    not_isBigO_balancePerturb_univ_const hk₁ hk₂ _⟩

/-- Even after truncating Lemma 1 (`lem:approx`) to `[-t, (k₂² / k₁) t]`, the printed coefficient
`(1 + 1 / k₂²) / 4 * g₂(k₁)` disagrees with `Asymptotics.balancePerturbCoeff k₁ k₂` at
`(k₁, k₂) = (2, 2)`. -/
theorem ne_lemApprox_printed_coeff :
    (1 + (2 : ℝ)⁻¹ ^ 2) / 4 * Asymptotics.balanceLogSqIntegral 2 ≠
      Asymptotics.balancePerturbCoeff 2 2 := by
  have h1 : (1 + (2 : ℝ)⁻¹ ^ 2) / 4 * Asymptotics.balanceLogSqIntegral 2 =
      (5 / 8 : ℝ) * Asymptotics.balancePerturbCoeff 2 1 := by
    rw [Asymptotics.balancePerturbCoeff_one_right zero_lt_two]; ring
  rw [h1, Asymptotics.balancePerturbCoeff_eq_integral_exp zero_lt_two,
    Asymptotics.balancePerturbCoeff_eq_integral_exp zero_lt_two]
  let f1 : ℝ → ℝ := fun w ↦ w ^ 2 * (Real.exp (-w) + (1 : ℝ)⁻¹ ^ 2 * Real.exp (w / 2)) /
    (Real.exp (-w) + Real.exp (w / 2)) ^ 2
  let f2 : ℝ → ℝ := fun w ↦ w ^ 2 * (Real.exp (-w) + (2 : ℝ)⁻¹ ^ 2 * Real.exp (w / 2)) /
    (Real.exp (-w) + Real.exp (w / 2)) ^ 2
  let g : ℝ → ℝ := fun w ↦ w ^ 2 * (Real.exp (w / 2) - Real.exp (-w)) /
    (Real.exp (-w) + Real.exp (w / 2)) ^ 2
  have hf1_cont : Continuous f1 :=
    ((continuous_pow 2).mul ((Real.continuous_exp.comp continuous_neg).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))))).div
      (((Real.continuous_exp.comp continuous_neg).add
        (Real.continuous_exp.comp (continuous_id.div_const 2))).pow 2)
      fun w ↦ by positivity
  have hf2_cont : Continuous f2 :=
    ((continuous_pow 2).mul ((Real.continuous_exp.comp continuous_neg).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))))).div
      (((Real.continuous_exp.comp continuous_neg).add
        (Real.continuous_exp.comp (continuous_id.div_const 2))).pow 2)
      fun w ↦ by positivity
  have hf1_int : Integrable f1 := by
    have hdom : Integrable (fun w : ℝ ↦ 64 * Real.exp (-(1 / 4 * |w|))) :=
      (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 64
    refine hdom.mono' hf1_cont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    have hden_pos : 0 < Real.exp (-w) + Real.exp (w / 2) := by positivity
    have hden_ge : Real.exp (|w| / 2) ≤ Real.exp (-w) + Real.exp (w / 2) := by
      rcases le_total 0 w with hw | hw
      · rw [abs_of_nonneg hw]
        exact le_add_of_nonneg_of_le (Real.exp_pos _).le le_rfl
      · rw [abs_of_nonpos hw]
        exact (Real.exp_le_exp.mpr (by linarith)).trans
          (le_add_of_le_of_nonneg le_rfl (Real.exp_pos _).le)
    have hf1_eq : f1 w = w ^ 2 / (Real.exp (-w) + Real.exp (w / 2)) := by
      dsimp only [f1]; rw [inv_one, one_pow, one_mul]; field_simp [hden_pos.ne']
    have hw_exp : w ^ 2 ≤ 64 * Real.exp (|w| / 4) := by
      have h8 : |w| ≤ 8 * Real.exp (|w| / 8) := by linarith [Real.add_one_le_exp (|w| / 8)]
      calc w ^ 2 = |w| ^ 2 := (sq_abs w).symm
        _ ≤ (8 * Real.exp (|w| / 8)) ^ 2 := pow_le_pow_left₀ (abs_nonneg w) h8 2
        _ = 64 * Real.exp (|w| / 4) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f1]; positivity), hf1_eq]
    calc w ^ 2 / (Real.exp (-w) + Real.exp (w / 2))
        ≤ (64 * Real.exp (|w| / 4)) / Real.exp (|w| / 2) :=
          div_le_div₀ (by positivity) hw_exp (Real.exp_pos _) hden_ge
      _ = 64 * Real.exp (-(1 / 4 * |w|)) := by
          rw [mul_div_assoc, ← Real.exp_sub]; ring_nf
  have hf2_int : Integrable f2 := by
    refine hf1_int.mono' hf2_cont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f2]; positivity)]
    dsimp only [f2, f1]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (sq_nonneg _)) (sq_nonneg _)
    nlinarith [Real.exp_pos (w / 2)]
  have hg_eq : ∀ w : ℝ, g w = (16 / 3 : ℝ) * ((5 / 16 : ℝ) * f1 w - (1 / 2 : ℝ) * f2 w) := by
    intro w; dsimp only [g, f1, f2]; ring_nf
  have hg_int : Integrable g :=
    (((hf1_int.const_mul (5 / 16 : ℝ)).sub (hf2_int.const_mul (1 / 2 : ℝ))).const_mul
      (16 / 3 : ℝ)).congr (ae_of_all _ fun w ↦ (hg_eq w).symm)
  have hdiff_eq : (5 / 8 : ℝ) * ((1 / 2 : ℝ) * ∫ w : ℝ, f1 w) -
      (1 / 2 : ℝ) * ∫ w : ℝ, f2 w = (3 / 32 : ℝ) * ∫ w : ℝ, (g w + g (-w)) := by
    have hpair : ∫ w : ℝ, (g w + g (-w)) = 2 * ∫ w : ℝ, g w := by
      rw [integral_add hg_int hg_int.comp_neg, integral_neg_eq_self g volume, two_mul]
    have hg_int_eq : (∫ w : ℝ, g w) = (16 / 3 : ℝ) *
        ((5 / 16 : ℝ) * (∫ w : ℝ, f1 w) - (1 / 2 : ℝ) * (∫ w : ℝ, f2 w)) := by
      simp_rw [hg_eq, integral_const_mul, integral_sub (hf1_int.const_mul _) (hf2_int.const_mul _),
        integral_const_mul]
    rw [hpair, hg_int_eq]; ring
  have h_even_pos : ∀ w : ℝ, g w + g (-w) =
      w ^ 2 * ((Real.exp (w / 2) - 1) * (1 - Real.exp (-(3 * w / 2)))) /
        (Real.exp (-w) + Real.exp (w / 2)) ^ 2 := fun w ↦ by
    dsimp only [g]
    have hexp_den : Real.exp w + Real.exp (-w / 2) =
        Real.exp (w / 2) * (Real.exp (-w) + Real.exp (w / 2)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add, add_comm]
      congr 1 <;> congr 1 <;> ring
    have he2 : Real.exp (-(3 * w / 2)) = Real.exp (-w) * Real.exp (-(w / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (w / 2) * Real.exp (-(3 * w / 2)) = Real.exp (-w) := by
      rw [← Real.exp_add]; congr 1; ring
    have hew : Real.exp w = Real.exp (w / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2' : Real.exp (w / 2) ^ 2 * (Real.exp (-(w / 2)) * Real.exp (-w)) =
        Real.exp (-(w / 2)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show -w / 2 = -(w / 2) by ring] at hexp_den
    rw [neg_div, neg_neg, hexp_den, mul_pow, show (-w) ^ 2 = w ^ 2 by ring]
    have hne : Real.exp (w / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hden_ne : (Real.exp (-w) + Real.exp (w / 2)) ^ 2 ≠ 0 := by positivity
    have hgn : w ^ 2 * (Real.exp (-(w / 2)) - Real.exp w) /
        (Real.exp (w / 2) ^ 2 * (Real.exp (-w) + Real.exp (w / 2)) ^ 2) =
        w ^ 2 * (Real.exp (-w) * Real.exp (-(w / 2)) - 1) /
          (Real.exp (-w) + Real.exp (w / 2)) ^ 2 := by
      field_simp [hne, hden_ne]
      rw [hew, mul_assoc (w ^ 2), mul_sub (Real.exp (w / 2) ^ 2), mul_one, h2']
    rw [hgn, ← he2, ← add_div]
    congr 1
    rw [← he3]
    ring
  have h_nn : ∀ w : ℝ, 0 ≤ g w + g (-w) := fun w ↦ by
    rw [h_even_pos]
    refine div_nonneg (mul_nonneg (sq_nonneg _) ?_) (sq_nonneg _)
    rcases le_total 0 w with hw | hw
    · exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        (sub_nonpos.mpr (Real.one_le_exp (by linarith)))
  have h_loc : ∀ w ∈ Set.Ioc (1 : ℝ) 2, (3 / 160 : ℝ) ≤ g w + g (-w) := fun w hw ↦ by
    rw [h_even_pos]
    have hw1 : 1 ≤ w := hw.1.le
    have hw2 : w ≤ 2 := hw.2
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (w / 2) - 1 := by
      linarith [Real.add_one_le_exp (w / 2)]
    have h2 : (3 / 5 : ℝ) ≤ 1 - Real.exp (-(3 * w / 2)) := by
      have he : (5 / 2 : ℝ) ≤ Real.exp (3 * w / 2) := by
        linarith [Real.add_one_le_exp (3 * w / 2)]
      have he_inv : Real.exp (-(3 * w / 2)) ≤ 2 / 5 := by
        rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) he).trans_eq (by norm_num)
      linarith
    have hden_le : (Real.exp (-w) + Real.exp (w / 2)) ^ 2 ≤ 16 := by
      have ha : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hb : Real.exp (w / 2) ≤ 3 :=
        (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      nlinarith [Real.exp_pos (-w), Real.exp_pos (w / 2)]
    have hnum_ge : (3 / 10 : ℝ) ≤ w ^ 2 * ((Real.exp (w / 2) - 1) *
        (1 - Real.exp (-(3 * w / 2)))) := by
      have hsq : (1 : ℝ) ≤ w ^ 2 := by nlinarith
      nlinarith [mul_le_mul h1 h2 (by positivity) (by linarith)]
    calc (3 / 160 : ℝ) = (3 / 10 : ℝ) / 16 := by norm_num
      _ ≤ _ := div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
  have h_pos_int : (3 / 160 : ℝ) ≤ ∫ w : ℝ, (g w + g (-w)) := by
    calc (3 / 160 : ℝ) = ∫ _ in Set.Ioc (1 : ℝ) 2, (3 / 160 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
      _ ≤ ∫ w in Set.Ioc (1 : ℝ) 2, (g w + g (-w)) :=
          setIntegral_mono_on (integrableOn_const (by simp))
            (hg_int.add hg_int.comp_neg).integrableOn measurableSet_Ioc h_loc
      _ ≤ ∫ w : ℝ, (g w + g (-w)) :=
          setIntegral_le_integral (hg_int.add hg_int.comp_neg) (ae_of_all _ h_nn)
  intro heq
  have hzero : (5 / 8 : ℝ) * ((1 / 2 : ℝ) * ∫ w : ℝ, f1 w) -
      (1 / 2 : ℝ) * ∫ w : ℝ, f2 w = 0 := sub_eq_zero.mpr heq
  rw [hdiff_eq] at hzero
  linarith

/-! ### 4. Theorem 4 (`\label{thm:second-order-metric}`, L618–629, L708) -/

/-- Printed second-order `O(σ² / d²)` coefficient in `Scaling.tex` L618 / L708
(`equ:2-metric`), retaining an uncanceled `(4 / π) log(p₁ / p₂) g'(1)` term and using `2 / π`
in place of `1 / 2`. -/
def printedSecondOrderCoeff (p₁ p₂ : ℝ) : ℝ :=
  Real.pi ^ 2 / 2 + (4 / Real.pi) * Real.log (p₁ / p₂) * deriv Asymptotics.balanceIntegral 1 +
    (2 / Real.pi) * (Real.log (p₁ / p₂)) ^ 2

/-- Definitional unfolding of `printedSecondOrderCoeff`. -/
lemma printedSecondOrderCoeff_def (p₁ p₂ : ℝ) :
    printedSecondOrderCoeff p₁ p₂ =
      Real.pi ^ 2 / 2 + (4 / Real.pi) * Real.log (p₁ / p₂) * deriv Asymptotics.balanceIntegral 1 +
        (2 / Real.pi) * (Real.log (p₁ / p₂)) ^ 2 := by rfl

/-- Pointwise evaluation of `printedSecondOrderCoeff`. -/
@[simp, grind =]
theorem printedSecondOrderCoeff_apply (p₁ p₂ : ℝ) :
    printedSecondOrderCoeff p₁ p₂ =
      Real.pi ^ 2 / 2 + (4 / Real.pi) * Real.log (p₁ / p₂) * deriv Asymptotics.balanceIntegral 1 +
        (2 / Real.pi) * (Real.log (p₁ / p₂)) ^ 2 := by rfl

/-- Printed diagonal entry in `Scaling.tex` eq. (`equ:2-metric`) L618. -/
def printedSecondOrderEntry {n : ℕ} (p : Fin (n + 1) → ℝ) (d σ : ℝ) (i : Fin n) : ℝ :=
  (1 + printedSecondOrderCoeff (p i.castSucc) (p i.succ) * (σ ^ 2 / d ^ 2)) /
    Real.sqrt (p i.castSucc * p i.succ)

/-- Definitional unfolding of `printedSecondOrderEntry`. -/
lemma printedSecondOrderEntry_def {n : ℕ} (p : Fin (n + 1) → ℝ) (d σ : ℝ) (i : Fin n) :
    printedSecondOrderEntry p d σ i =
      (1 + printedSecondOrderCoeff (p i.castSucc) (p i.succ) * (σ ^ 2 / d ^ 2)) /
        Real.sqrt (p i.castSucc * p i.succ) := by rfl

/-- Pointwise evaluation of `printedSecondOrderEntry`. -/
@[simp, grind =]
theorem printedSecondOrderEntry_apply {n : ℕ} (p : Fin (n + 1) → ℝ) (d σ : ℝ) (i : Fin n) :
    printedSecondOrderEntry p d σ i =
      (1 + printedSecondOrderCoeff (p i.castSucc) (p i.succ) * (σ ^ 2 / d ^ 2)) /
        Real.sqrt (p i.castSucc * p i.succ) := by rfl

/-- Counterexample to the printed second-order coefficient formula (`equ:2-metric`, L618) on the
homogeneous 2-component GMM with `p = (1/3, 2/3)`, `μ = (0, 1)`: the printed entry cannot agree
with `(G_W)_{00} / K(σ)` to order `O(σ⁴)`. -/
theorem not_isBigO_printedSecondOrderEntry :
    let θ : Fin 1 → ℝ := ![2 / 3]
    let p : Fin 2 → ℝ := weightsOfTheta θ
    let μ : Fin 2 → ℝ := ![0, 1]
    IsValidTheta θ ∧ IsHomogeneousMeans μ 1 ∧
      ¬ ((fun σ ↦ gmmWassersteinMatrix p μ (fun _ ↦ σ) 0 0 / homogScalingFactor 1 σ -
          printedSecondOrderEntry p 1 σ 0) =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ ↦ σ ^ 4)) := by
  let θ : Fin 1 → ℝ := ![2 / 3]
  let p : Fin 2 → ℝ := weightsOfTheta θ
  let μ : Fin 2 → ℝ := ![0, 1]
  have hθ : IsValidTheta θ := isValidTheta_fin1 (by norm_num) (by norm_num)
  have hμ : IsHomogeneousMeans μ 1 := isHomogeneousMeans_fin2_01
  have hw := weightsOfTheta_fin1 (2 / 3 : ℝ)
  have hp0 : p 0 = 1 / 3 := hw.1.trans (by norm_num)
  have hp1 : p 1 = 2 / 3 := hw.2
  have hp : ∀ k : Fin 2, 0 < p k := fun k ↦ by
    fin_cases k
    · exact hp0 ▸ by norm_num
    · exact hp1 ▸ by norm_num
  refine ⟨hθ, hμ, fun hbig ↦ ?_⟩
  have htrue := isBigO_gmmWassersteinMatrix_secondOrder hμ zero_lt_one hp 0 0
  have hsub := htrue.sub hbig
  set Δc : ℝ :=
    (printedSecondOrderCoeff (p 0) (p 1) - secondOrderCoeff (p 0) (p 1)) /
      Real.sqrt (p 0 * p 1)
  have hΔc_ne : Δc ≠ 0 := by
    have hderiv : deriv Asymptotics.balanceIntegral 1 = Real.pi / 4 :=
      Asymptotics.deriv_balanceIntegral_one
    set Λ : ℝ := Real.log (p 0 / p 1)
    have hΛ_eq : Λ = -Real.log 2 := by
      dsimp [Λ]; rw [hp0, hp1, show (1 / 3 : ℝ) / (2 / 3) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hΛ_neg : Λ < 0 := by rw [hΛ_eq]; linarith [Real.log_pos one_lt_two]
    have hlog2_lt : Real.log 2 < 1 := by
      calc Real.log 2 < Real.log (Real.exp 1) :=
            Real.log_lt_log zero_lt_two (Real.exp_one_gt_d9.trans' (by norm_num))
        _ = 1 := Real.log_exp 1
    have hcoeff_eq : printedSecondOrderCoeff (p 0) (p 1) - secondOrderCoeff (p 0) (p 1) =
        Λ * (1 + (2 / Real.pi - 1 / 2) * Λ) := by
      rw [printedSecondOrderCoeff_apply, secondOrderCoeff_apply, hderiv]
      dsimp only [Λ]
      rw [show (4 / Real.pi) * Real.log (p 0 / p 1) * (Real.pi / 4) =
        Real.log (p 0 / p 1) by field_simp [Real.pi_pos.ne']]
      ring
    have hpos_fac : 0 < 1 + (2 / Real.pi - 1 / 2) * Λ := by
      have h1 : 2 / Real.pi - 1 / 2 ≤ 1 / 6 := by
        have : 2 / Real.pi ≤ 2 / 3 := by
          rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_three]
        linarith
      have h2 : 0 ≤ 2 / Real.pi - 1 / 2 := by
        have : 1 / 2 ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
        linarith
      rw [hΛ_eq]
      nlinarith [Real.log_pos one_lt_two]
    have hne : printedSecondOrderCoeff (p 0) (p 1) - secondOrderCoeff (p 0) (p 1) ≠ 0 := by
      rw [hcoeff_eq]; exact mul_ne_zero hΛ_neg.ne hpos_fac.ne'
    exact div_ne_zero hne (Real.sqrt_pos.mpr (mul_pos (hp 0) (hp 1))).ne'
  have hquad : (fun σ : ℝ ↦ Δc * σ ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] (fun σ : ℝ ↦ σ ^ 4) := by
    refine hsub.congr' (Eventually.of_forall fun σ ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [secondOrderWassersteinMatrix_apply_self]
    dsimp only [printedSecondOrderEntry, Δc, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    ring
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hquad
  have hsmall : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), |C| * σ ^ 2 < |Δc| :=
    (((by fun_prop : Continuous fun σ : ℝ ↦ |C| * σ ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds).eventually (by simpa using gt_mem_nhds (abs_pos.mpr hΔc_ne))
  obtain ⟨σ, hσ, hle, hlt⟩ := (eventually_mem_nhdsWithin.and (hC.and hsmall)).exists
  have hσ_pos : 0 < σ := hσ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hσ_pos),
    abs_of_pos (pow_pos hσ_pos 4)] at hle
  have h2 : |Δc| * σ ^ 2 ≤ |C| * σ ^ 2 * σ ^ 2 := by
    calc |Δc| * σ ^ 2 ≤ C * σ ^ 4 := hle
      _ ≤ |C| * σ ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = |C| * σ ^ 2 * σ ^ 2 := by ring
  have h3 := le_of_mul_le_mul_right h2 (sq_pos_of_pos hσ_pos)
  linarith

/-! ### 5. Theorem 6 (`\label{thm:WIG1}`, `Scaling.tex` L771) -/

/-- Printed transformation matrix `Σ` in `Scaling.tex` L769–775 for `N = 3`, containing the
`(2, 3)` entry `1 / p₂` in place of `1 / p₃`. -/
def printedSigmaMatrix (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then -(p 0)⁻¹ else if k = 1 then (p 1)⁻¹ else 0)
    else (if k = 1 then -(p 1)⁻¹ else if k = 2 then (p 1)⁻¹ else 0)

/-- Definitional unfolding of `printedSigmaMatrix`. -/
lemma printedSigmaMatrix_def (p : Fin 3 → ℝ) :
    printedSigmaMatrix p = Matrix.of fun i k ↦
      if i = 0 then (if k = 0 then -(p 0)⁻¹ else if k = 1 then (p 1)⁻¹ else 0)
      else (if k = 1 then -(p 1)⁻¹ else if k = 2 then (p 1)⁻¹ else 0) := by rfl

/-- Entrywise evaluation of `printedSigmaMatrix`. -/
@[simp, grind =]
theorem printedSigmaMatrix_apply (p : Fin 3 → ℝ) (i : Fin 2) (k : Fin 3) :
    printedSigmaMatrix p i k =
      if i = 0 then (if k = 0 then -(p 0)⁻¹ else if k = 1 then (p 1)⁻¹ else 0)
      else (if k = 1 then -(p 1)⁻¹ else if k = 2 then (p 1)⁻¹ else 0) := by rfl

/-- Counterexample to the printed `Σ` matrix in Theorem 6 (`thm:WIG1`, L771) for `N = 3`,
`p = (1/4, 1/2, 1/4)`, `μ = (0, 1, 2)`: the `(1, 1)` entries of `G_F` and `Σ G_W Σᵀ` converge
to `6` and `3` respectively as `σ → 0⁺`. -/
theorem eventually_gmmFisherMatrix_ne_printedSigma_mul :
    let θ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let p : Fin 3 → ℝ := weightsOfTheta θ
    let μ : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    IsValidTheta θ ∧ IsHomogeneousMeans μ 1 ∧
      ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        gmmFisherMatrix p μ (fun _ ↦ σ) ≠
          printedSigmaMatrix p * gmmMuWassersteinMatrix p μ (fun _ ↦ σ) *
            (printedSigmaMatrix p)ᵀ := by
  let θ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let p : Fin 3 → ℝ := weightsOfTheta θ
  let μ : Fin 3 → ℝ := fun k ↦ (k : ℝ)
  have hθ : IsValidTheta θ := isValidTheta_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hμ : IsHomogeneousMeans μ 1 := isHomogeneousMeans_finId
  have hw := weightsOfTheta_fin2 (3 / 4 : ℝ) (1 / 4 : ℝ)
  have hp0 : p 0 = 1 / 4 := hw.1.trans (by norm_num)
  have hp1 : p 1 = 1 / 2 := hw.2.1.trans (by norm_num)
  have hp2 : p 2 = 1 / 4 := hw.2.2
  have hp : ∀ k : Fin 3, 0 < p k := fun k ↦ by
    fin_cases k
    · exact hp0 ▸ by norm_num
    · exact hp1 ▸ by norm_num
    · exact hp2 ▸ by norm_num
  refine ⟨hθ, hμ, ?_⟩
  have hF : Tendsto (fun σ : ℝ ↦ gmmFisherMatrix p μ (fun _ ↦ σ) 1 1)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 6) := by
    have hlim := tendsto_gmmFisherMatrix_apply (s := fun _ ↦ 1)
      (hμ.strictMono zero_lt_one).injective hp (fun _ ↦ zero_lt_one) 1 1
    simp only [one_mul] at hlim
    have hfm : fisherLimitMatrix p 1 1 = 6 := by
      simp only [fisherLimitMatrix_apply, ↓reduceIte, Fin.castSucc_one,
        show (1 : Fin 2).succ = 2 from rfl, hp1, hp2]
      norm_num
    rwa [hfm] at hlim
  have hW : Tendsto (fun σ : ℝ ↦
      (printedSigmaMatrix p * gmmMuWassersteinMatrix p μ (fun _ ↦ σ) *
        (printedSigmaMatrix p)ᵀ) 1 1)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 3) := by
    have hμW : Tendsto (fun σ : ℝ ↦ gmmMuWassersteinMatrix p μ (fun _ ↦ σ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Matrix.diagonal p)) := by
      simpa only [one_mul] using tendsto_gmmMuWassersteinMatrix
        (hμ.strictMono zero_lt_one).injective hp (fun _ ↦ zero_lt_one)
    have hcont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
        (printedSigmaMatrix p * M * (printedSigmaMatrix p)ᵀ) 1 1) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem 1 1
    have hval : (printedSigmaMatrix p * Matrix.diagonal p * (printedSigmaMatrix p)ᵀ) 1 1 = 3 := by
      have hm : (printedSigmaMatrix p * Matrix.diagonal p * (printedSigmaMatrix p)ᵀ) 1 1 =
          -(p 1)⁻¹ * (-(p 1)⁻¹ * p 1) + (p 1)⁻¹ * ((p 1)⁻¹ * p 2) := by
        simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
      rw [hm, hp1, hp2]; norm_num
    exact hval ▸ (hcont.tendsto _).comp hμW
  filter_upwards [hF.eventually (lt_mem_nhds (by norm_num : (4 : ℝ) < 6)),
    hW.eventually (gt_mem_nhds (by norm_num : (3 : ℝ) < 4))] with σ hF4 hW4 hmat
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmat
  linarith

/-! ### 6. Example 4 (`Scaling.tex` L1058–1059) -/

/-- Counterexample to the printed `-b exp(-b / 2)` and `-a exp(a / 2)` cross signs in Example 4
(`Scaling.tex` L1058–1059) along a differentiable simplex trajectory through `p₀ = (1/6, 1/3, 1/2)`.
-/
theorem not_hasDerivAt_printed_example4 :
    let θ : Fin 2 → ℝ := ![5 / 6, 1 / 2]
    let p₀ : Fin 3 → ℝ := weightsOfTheta θ
    let p : ℝ → Fin 3 → ℝ := fun t k ↦ p₀ k + t * entropyGradFlowRHS p₀ k
    let a := entropyLogRatioA (p 0)
    let b := entropyLogRatioB (p 0)
    IsValidTheta θ ∧ (∀ k, HasDerivAt (fun s ↦ p s k) (entropyGradFlowRHS (p 0) k) 0) ∧
      ¬ HasDerivAt (fun s ↦ entropyLogRatioA (p s))
          (-a * (Real.exp (a / 2) + Real.exp (-a / 2)) - b * Real.exp (-b / 2)) 0 ∧
      ¬ HasDerivAt (fun s ↦ entropyLogRatioB (p s))
          (-b * (Real.exp (b / 2) + Real.exp (-b / 2)) - a * Real.exp (a / 2)) 0 := by
  let θ : Fin 2 → ℝ := ![5 / 6, 1 / 2]
  let p₀ : Fin 3 → ℝ := weightsOfTheta θ
  let p : ℝ → Fin 3 → ℝ := fun t k ↦ p₀ k + t * entropyGradFlowRHS p₀ k
  have hθ : IsValidTheta θ := isValidTheta_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hp₀ : ∀ k : Fin 3, 0 < p₀ k := forall_pos_weightsOfTheta_iff.mpr hθ
  have hp0_eq : p 0 = p₀ := by ext k; simp [p]
  have hderiv : ∀ k, HasDerivAt (fun s ↦ p s k) (entropyGradFlowRHS (p 0) k) 0 := fun k ↦ by
    rw [hp0_eq]
    simpa only [one_mul, id_eq, p] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (entropyGradFlowRHS p₀ k)).const_add (p₀ k)
  have hp_pos0 : ∀ k, 0 < p 0 k := fun k ↦ hp0_eq ▸ hp₀ k
  have ha_true := hasDerivAt_entropyLogRatioA hp_pos0 hderiv
  have hb_true := hasDerivAt_entropyLogRatioB hp_pos0 hderiv
  have hw := weightsOfTheta_fin2 (5 / 6 : ℝ) (1 / 2 : ℝ)
  have hp_val0 : p₀ 0 = 1 / 6 := hw.1.trans (by norm_num)
  have hp_val1 : p₀ 1 = 1 / 3 := hw.2.1.trans (by norm_num)
  have hp_val2 : p₀ 2 = 1 / 2 := hw.2.2
  have ha_ne : entropyLogRatioA (p 0) ≠ 0 := by
    rw [entropyLogRatioA_apply, hp0_eq, hp_val0, hp_val1]
    exact ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
  have hb_ne : entropyLogRatioB (p 0) ≠ 0 := by
    rw [entropyLogRatioB_apply, hp0_eq, hp_val1, hp_val2]
    exact ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
  refine ⟨hθ, hderiv, fun ha_false ↦ ?_, fun hb_false ↦ ?_⟩
  · have heq := ha_true.unique ha_false
    have hb0 : entropyLogRatioB (p 0) * Real.exp (-entropyLogRatioB (p 0) / 2) = 0 := by linarith
    exact (mul_ne_zero hb_ne (Real.exp_pos _).ne') hb0
  · have heq := hb_true.unique hb_false
    have ha0 : entropyLogRatioA (p 0) * Real.exp (entropyLogRatioA (p 0) / 2) = 0 := by linarith
    exact (mul_ne_zero ha_ne (Real.exp_pos _).ne') ha0

/-! ### 7. Extended Potential Flow (`\label{equ:ext-potential}`, `Scaling.tex` L1320–1321) -/

/-- Counterexample to `O(1 / K²)` accuracy of the Neumann-truncated equation `equ:ext-potential`
(`extPotentialNeumannFlow`, L1320–1321) for the affine potential `V(x) = x`, `p = (1/3, 1/3, 1/3)`,
and `μ = (0, 1, 2)`: the `μ₁`-velocity has exact error `1 / |K|` relative to the exact linear
system solution `Sum.elim 0 (fun _ ↦ -1)`. -/
theorem not_isBigO_extPotentialNeumannFlow_inv_sq :
    let θ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let p : Fin 3 → ℝ := weightsOfTheta θ
    let μ : Fin 3 → ℝ := fun k ↦ (k : ℝ)
    let vExact : Fin 2 ⊕ Fin 3 → ℝ := Sum.elim 0 (fun _ ↦ (-1 : ℝ))
    IsValidTheta θ ∧ IsHomogeneousMeans μ 1 ∧
      (∀ K : ℝ, extWassersteinApproxMatrix p μ K *ᵥ vExact =
        -extPotentialGrad id (fun _ ↦ 1) p μ) ∧
      (∀ K : ℝ, K ≠ 0 →
        |extPotentialNeumannFlow id (fun _ ↦ 1) p μ K (Sum.inr 1) - vExact (Sum.inr 1)| =
          |K|⁻¹) ∧
      ¬ ((fun K : ℝ ↦ extPotentialNeumannFlow id (fun _ ↦ 1) p μ K (Sum.inr 1) -
          vExact (Sum.inr 1)) =O[atTop] (fun K : ℝ ↦ K ^ (-2 : ℝ))) := by
  let θ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let p : Fin 3 → ℝ := weightsOfTheta θ
  let μ : Fin 3 → ℝ := fun k ↦ (k : ℝ)
  let vExact : Fin 2 ⊕ Fin 3 → ℝ := Sum.elim 0 (fun _ ↦ (-1 : ℝ))
  have hθ : IsValidTheta θ := isValidTheta_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hμ : IsHomogeneousMeans μ 1 := isHomogeneousMeans_finId
  have hw := weightsOfTheta_fin2 (2 / 3 : ℝ) (1 / 3 : ℝ)
  have hp_val : ∀ k : Fin 3, p k = 1 / 3 := fun k ↦ by
    fin_cases k
    · exact hw.1.trans (by norm_num)
    · exact hw.2.1.trans (by norm_num)
    · exact hw.2.2
  have hp : ∀ k : Fin 3, 0 < p k := fun k ↦ by rw [hp_val k]; norm_num
  have h_diff : ∀ K : ℝ, extPotentialNeumannFlow id (fun _ ↦ 1) p μ K (Sum.inr 1) -
      vExact (Sum.inr 1) = K⁻¹ := fun K ↦ by
    have hmu1 := extPotentialNeumannFlow_mu_interior id (fun _ ↦ 1) hp μ K
      (k := (1 : Fin 3)) (by decide) (by decide)
    rw [hmu1]
    simp only [id_eq, vExact, Sum.elim_inr, μ, hp_val, Fin.val_one, Nat.cast_one, Nat.reduceAdd,
      Nat.add_one_sub_one, div_self (by norm_num : (1 / 3 : ℝ) ≠ 0), Real.sqrt_one, one_mul,
      Nat.cast_ofNat, CharP.cast_eq_zero]
    ring
  refine ⟨hθ, hμ, fun K ↦ ?_, fun K hK ↦ ?_, fun hbig ↦ ?_⟩
  · have haff := extWassersteinApproxMatrix_mulVec_affine p μ K 1 0
    simp only [one_mul, add_zero] at haff
    exact haff
  · rw [h_diff K, abs_inv]
  · obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
    obtain ⟨K, hK1, hKle⟩ := ((eventually_gt_atTop (max 1 |C|)).and hC).exists
    have hK_pos : 0 < K := (max_lt_iff.mp hK1).1.trans' zero_lt_one
    have hKC : |C| < K := (max_lt_iff.mp hK1).2
    rw [h_diff K, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_pos),
      Real.rpow_neg hK_pos.le, abs_of_pos (inv_pos.mpr (by positivity))] at hKle
    have h1 : K⁻¹ ≤ |C| * (K ^ 2)⁻¹ := by
      have hK2 : K ^ (2 : ℝ) = K ^ 2 := by norm_cast
      rw [← hK2]
      exact hKle.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 : K ≤ |C| := by
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hK_pos.le 2)
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hK_pos.ne'), mul_one, sq, ← mul_assoc,
        inv_mul_cancel₀ hK_pos.ne', one_mul] at hmul
      exact hmul
    linarith

/-! ### 8. Unconditional Non-Degenerate Extended-GMM Witness -/

/-- Unconditional non-degenerate 3-component (`n = 2`) witness jointly realizing
`gmmFisherMatrix_eq_sigmaMatrix_mul`, tangent subspace disjointness, and
`tendsto_extGmmRescaledWassersteinMatrix`. -/
theorem exists_nondegenerate_extGmm_witness :
    ∃ (θ : Fin 2 → ℝ) (μ : Fin 3 → ℝ),
      IsValidTheta θ ∧ IsHomogeneousMeans μ 1 ∧
        (∀ σ : ℝ, gmmFisherMatrix (weightsOfTheta θ) μ (fun _ ↦ σ) =
          sigmaMatrix (weightsOfTheta θ) *
            gmmMuWassersteinMatrix (weightsOfTheta θ) μ (fun _ ↦ σ) *
            (sigmaMatrix (weightsOfTheta θ))ᵀ) ∧
        (∀ σ > 0, Disjoint (thetaTangentSubspace μ (fun _ ↦ σ))
          (muTangentSubspace (weightsOfTheta θ) μ (fun _ ↦ σ))) ∧
        Tendsto (fun σ : ℝ ↦ extGmmRescaledWassersteinMatrix (weightsOfTheta θ) μ 1 σ)
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (extWassersteinRescaledLimitMatrix (weightsOfTheta θ))) := by
  obtain ⟨θ, μ, _, hθ, hhom, hp⟩ := exists_validTheta_and_isHomogeneousGMM
  obtain ⟨_, hμ⟩ := isHomogeneousGMM_iff.mp hhom
  have hinj : Function.Injective μ := (hμ.strictMono zero_lt_one).injective
  have hp_ne : ∀ k, weightsOfTheta θ k ≠ 0 := fun k ↦ (hp k).ne'
  exact ⟨θ, μ, hθ, hμ,
    fun σ ↦ gmmFisherMatrix_eq_sigmaMatrix_mul hp μ (fun _ ↦ σ),
    fun σ hσ ↦ disjoint_thetaTangentSubspace_muTangentSubspace hinj hp_ne (fun _ ↦ hσ),
    tendsto_extGmmRescaledWassersteinMatrix hμ zero_lt_one hp⟩

end Papers.arxiv_2309_12997

end
