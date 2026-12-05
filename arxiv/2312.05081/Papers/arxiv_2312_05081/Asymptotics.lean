module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Arndt-Carlitz
   compositions", arXiv:2312.05081 (v1), https://arxiv.org/abs/2312.05081v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaTransfer
public import Papers.arxiv_2312_05081.GeneratingFunctions
public import Papers.arxiv_2312_05081.PoleLocation

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Singularity Analysis and Asymptotic Enumeration of Arndt-Carlitz Compositions

This module completes the full-disk generating-function identities, singular pole expansions, and
asymptotic enumeration of even-length, odd-length, and total Arndt-Carlitz compositions from
Helmut Prodinger, *"Arndt-Carlitz compositions"* (`arXiv:2312.05081v1`, Sections 2–4), using
Cauchy–Taylor analytic continuation and the Flajolet–Odlyzko $\Delta$-domain singularity transfer
theorem (`Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real`).

## Main declarations

- `Papers.arxiv_2312_05081.constEven`, `Papers.arxiv_2312_05081.constOdd`,
  `Papers.arxiv_2312_05081.constTotal`, `Papers.arxiv_2312_05081.constTotal_eq_add`: exact
  leading residue constants `num(ρ) / (-ρ · denom'(ρ))` and their additivity.
- `Papers.arxiv_2312_05081.rho_inv_mem_Ioo`, `Papers.arxiv_2312_05081.constEven_mem_Ioo`,
  `Papers.arxiv_2312_05081.constOdd_mem_Ioo`, `Papers.arxiv_2312_05081.constTotal_mem_Ioo`,
  `Papers.arxiv_2312_05081.rho_inv_lt_carlitz_and_two`: certified 9-digit growth-rate and
  8-digit constant enclosures, plus comparison with Carlitz (`1.750243`) and unrestricted (`2`)
  compositions.
- `Papers.arxiv_2312_05081.denomC_ne_zero_of_mem_ball_rho`,
  `Papers.arxiv_2312_05081.evenBivGF_one_eq_evenGFC_of_norm_lt_half`,
  `Papers.arxiv_2312_05081.evenBivGF_self_eq_zzGFC_of_norm_lt_half`,
  `Papers.arxiv_2312_05081.hasSum_evenCount_eq_evenGFC_on_ball_rho`,
  `Papers.arxiv_2312_05081.hasSum_oddCount_eq_oddGFC_on_ball_rho`,
  `Papers.arxiv_2312_05081.hasSum_totalCount_eq_totalGFC_on_ball_rho`: full-disk nonvanishing and
  convergent generating-series identities on `Metric.ball (0 : ℂ) rho` (and `‖z‖ < 1 / 2` for
  `evenBivGF`).
- `Papers.arxiv_2312_05081.evenGFC_isEquivalent_at_rho`,
  `Papers.arxiv_2312_05081.oddGFC_isEquivalent_at_rho`,
  `Papers.arxiv_2312_05081.totalGFC_isEquivalent_at_rho`: punctured-neighborhood singular pole
  equivalences `F(z) ~ const · (1 / (1 - z / ρ))` as `z → ρ`.
- `Papers.arxiv_2312_05081.arndtCarlitzEvenCount_isEquivalent`,
  `Papers.arxiv_2312_05081.arndtCarlitzOddCount_isEquivalent`,
  `Papers.arxiv_2312_05081.arndtCarlitzTotalCount_isEquivalent`: asymptotic equivalences
  `a_n ~ const * ρ⁻ⁿ` as `n → ∞`.
- `Papers.arxiv_2312_05081.erratum_num1R_rho_pos`,
  `Papers.arxiv_2312_05081.erratum_num1R_paper_rho_pos`,
  `Papers.arxiv_2312_05081.erratum_denomR_paper_rho_neg`,
  `Papers.arxiv_2312_05081.erratum_rho_lt_paperRho`,
  `Papers.arxiv_2312_05081.erratum_paperRhoInv_lt_rho_inv`,
  `Papers.arxiv_2312_05081.erratum_constants_lt_paper`: formal verification of the Section 4
  statement discrepancies in `arXiv:2312.05081v1`.

## Source correspondence

- Sections 2–3 (full-disk generating series up to the dominant singularity `ρ` and `‖z‖ < 1 / 2`
  bivariate specialization): `evenBivGF_one_eq_evenGFC_of_norm_lt_half`,
  `evenBivGF_self_eq_zzGFC_of_norm_lt_half`, `hasSum_evenCount_eq_evenGFC_on_ball_rho`,
  `hasSum_oddCount_eq_oddGFC_on_ball_rho`, `hasSum_totalCount_eq_totalGFC_on_ball_rho`.
- Section 4 (`F(z, 1) ~ c_even / (1 - z / ρ)`, `F_{odd}(z) ~ c_odd / (1 - z / ρ)`,
  `[z^n] F_{even} ~ c_even ρ⁻ⁿ`, `[z^n] F_{odd} ~ c_odd ρ⁻ⁿ`, `[z^n] F_{total} ~ c_total ρ⁻ⁿ`,
  and growth-rate comparison `ρ⁻¹ < 1.750243 < 2`): `constEven`, `constOdd`, `constTotal`,
  `constTotal_eq_add`, `rho_inv_mem_Ioo`, `constEven_mem_Ioo`, `constOdd_mem_Ioo`,
  `constTotal_mem_Ioo`, `evenGFC_isEquivalent_at_rho`, `oddGFC_isEquivalent_at_rho`,
  `totalGFC_isEquivalent_at_rho`, `arndtCarlitzEvenCount_isEquivalent`,
  `arndtCarlitzOddCount_isEquivalent`, `arndtCarlitzTotalCount_isEquivalent`,
  `rho_inv_lt_carlitz_and_two`.

## Formalization Notes

1. Section 4 of `arXiv:2312.05081v1` (line 232) states in prose that *"The numerator of $F(z,1)$
   has its closest zero to the origin at $\rho = .62790101012637517122$"*. In fact $\rho$ is the
   closest zero of the **denominator** `denomR` (`denomR rho = 0`), while the numerator `num1R` is
   strictly positive at both `rho` and `paperRho` (`erratum_num1R_rho_pos`,
   `erratum_num1R_paper_rho_pos`).
2. Truncating the infinite series in `α, β` at 20 terms in Section 4 (lines 233–243) shifts the
   printed decimal approximations in the 8th/9th decimal place (`erratum_denomR_paper_rho_neg`,
   `erratum_rho_lt_paperRho`, `erratum_paperRhoInv_lt_rho_inv`, `erratum_constants_lt_paper`).
-/

@[expose] public section

namespace Papers.arxiv_2312_05081

open Complex Metric Set Filter Topology Asymptotics
open scoped Asymptotics

/-! ### Leading asymptotic constants and high-precision enclosures -/

/-- Exact leading asymptotic constant `c_even = num1R(ρ) / (-ρ · denom'(ρ))` for even-length
Arndt-Carlitz compositions. -/
noncomputable def constEven : ℝ :=
  num1R rho / (-rho * deriv denomR rho)

/-- Definitional unfolding of `constEven`. -/
theorem constEven_def : constEven = num1R rho / (-rho * deriv denomR rho) := rfl

/-- Exact leading asymptotic constant `c_odd = numOddR(ρ) / (-ρ · denom'(ρ))` for odd-length
Arndt-Carlitz compositions. -/
noncomputable def constOdd : ℝ :=
  numOddR rho / (-rho * deriv denomR rho)

/-- Definitional unfolding of `constOdd`. -/
theorem constOdd_def : constOdd = numOddR rho / (-rho * deriv denomR rho) := rfl

/-- Exact leading asymptotic constant `c_total = numTotalR(ρ) / (-ρ · denom'(ρ))` for all
nonempty Arndt-Carlitz compositions. -/
noncomputable def constTotal : ℝ :=
  numTotalR rho / (-rho * deriv denomR rho)

/-- Definitional unfolding of `constTotal`. -/
theorem constTotal_def : constTotal = numTotalR rho / (-rho * deriv denomR rho) := rfl

/-- Additivity `constTotal = constEven + constOdd` (Section 4 of `arXiv:2312.05081v1`). -/
theorem constTotal_eq_add : constTotal = constEven + constOdd := by
  rw [constTotal_def, constEven_def, constOdd_def, numTotalR_def, add_div]

private lemma neg_rho_mul_deriv_denomR_mem :
    -rho * deriv denomR rho ∈
      Icc (118871051272 / 10 ^ 10 : ℝ) (118871051292 / 10 ^ 10 : ℝ) := by
  have h1 := rho_mem_Ioo.1
  have h2 := rho_mem_Ioo.2
  rw [rhoLow_def] at h1
  rw [rhoHigh_def] at h2
  have hd1 := deriv_denomR_rho_mem.1
  have hd2 := deriv_denomR_rho_mem.2
  have hneg_d : -deriv denomR rho ∈
      Icc (18931495504 / 10 ^ 9 : ℝ) (18931495507 / 10 ^ 9 : ℝ) := ⟨by linarith, by linarith⟩
  have heq : -rho * deriv denomR rho = rho * (-deriv denomR rho) := by ring
  rw [heq]
  refine ⟨?_, ?_⟩
  · have hmul :
        (627901008918480937291046192611 / 10 ^ 30 : ℝ) * (18931495504 / 10 ^ 9 : ℝ) ≤
          rho * (-deriv denomR rho) :=
      mul_le_mul h1.le hneg_d.1 (by norm_num) rho_pos.le
    linarith
  · have hmul :
        rho * (-deriv denomR rho) ≤
          (627901008918480937291046192612 / 10 ^ 30 : ℝ) * (18931495507 / 10 ^ 9 : ℝ) :=
      mul_le_mul h2.le hneg_d.2 (by linarith) (by norm_num)
    linarith

/-- Certified 9-decimal-place enclosure `ρ⁻¹ ∈ (1.592607729, 1.592607730)` for the exponential
growth rate (Section 4 of `arXiv:2312.05081v1`). -/
theorem rho_inv_mem_Ioo : rho⁻¹ ∈ Ioo (1592607729 / 10 ^ 9) (1592607730 / 10 ^ 9) := by
  have h1 := rho_mem_Ioo.1
  have h2 := rho_mem_Ioo.2
  rw [rhoLow_def] at h1
  rw [rhoHigh_def] at h2
  refine ⟨?_, ?_⟩
  · rw [lt_inv_comm₀ (by norm_num) rho_pos]
    linarith
  · rw [inv_lt_comm₀ rho_pos (by norm_num)]
    linarith

/-- Growth-rate comparison with Carlitz compositions (`1.750243`) and unrestricted compositions
(`2`), formalizing the closing observation of Section 4 of `arXiv:2312.05081v1`. -/
theorem rho_inv_lt_carlitz_and_two :
    rho⁻¹ < 1750243 / 10 ^ 6 ∧ (1750243 / 10 ^ 6 : ℝ) < 2 := by
  refine ⟨?_, by norm_num⟩
  have h := rho_inv_mem_Ioo.2
  linarith

/-- Certified 8-decimal-place enclosure `constEven ∈ (0.18236795, 0.18236796)`. -/
theorem constEven_mem_Ioo : constEven ∈ Ioo (18236795 / 10 ^ 8) (18236796 / 10 ^ 8) := by
  have hn := num1R_rho_mem
  have hd := neg_rho_mul_deriv_denomR_mem
  rw [constEven_def]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith [hd.1])]
    nlinarith [hn.1, hd.2]
  · rw [div_lt_iff₀ (by linarith [hd.1])]
    nlinarith [hn.2, hd.1]

/-- Certified 8-decimal-place enclosure `constOdd ∈ (0.21701049, 0.21701050)`. -/
theorem constOdd_mem_Ioo : constOdd ∈ Ioo (21701049 / 10 ^ 8) (21701050 / 10 ^ 8) := by
  have hn := numOddR_rho_mem
  have hd := neg_rho_mul_deriv_denomR_mem
  rw [constOdd_def]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith [hd.1])]
    nlinarith [hn.1, hd.2]
  · rw [div_lt_iff₀ (by linarith [hd.1])]
    nlinarith [hn.2, hd.1]

/-- Certified 8-decimal-place enclosure `constTotal ∈ (0.39937844, 0.39937845)`. -/
theorem constTotal_mem_Ioo : constTotal ∈ Ioo (39937844 / 10 ^ 8) (39937845 / 10 ^ 8) := by
  have hn := numTotalR_rho_mem
  have hd := neg_rho_mul_deriv_denomR_mem
  rw [constTotal_def]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith [hd.1])]
    nlinarith [hn.1, hd.2]
  · rw [div_lt_iff₀ (by linarith [hd.1])]
    nlinarith [hn.2, hd.1]

/-- Strict positivity `0 < constEven`. -/
theorem constEven_pos : 0 < constEven := by
  have := constEven_mem_Ioo.1; linarith

/-- Strict positivity `0 < constOdd`. -/
theorem constOdd_pos : 0 < constOdd := by
  have := constOdd_mem_Ioo.1; linarith

/-- Strict positivity `0 < constTotal`. -/
theorem constTotal_pos : 0 < constTotal := by
  have := constTotal_mem_Ioo.1; linarith

/-- Nonvanishing `constEven ≠ 0`. -/
theorem constEven_ne_zero : constEven ≠ 0 := ne_of_gt constEven_pos

/-- Nonvanishing `constOdd ≠ 0`. -/
theorem constOdd_ne_zero : constOdd ≠ 0 := ne_of_gt constOdd_pos

/-- Nonvanishing `constTotal ≠ 0`. -/
theorem constTotal_ne_zero : constTotal ≠ 0 := ne_of_gt constTotal_pos

/-! ### Full-disk nonvanishing and convergent generating-function identities -/

private lemma half_lt_rho : (1 / 2 : ℝ) < rho := by
  have h := rho_mem_Ioo.1; rw [rhoLow_def] at h; linarith

private lemma ball_rho_subset_ball_sub :
    ball (0 : ℂ) rho ⊆ ball (0 : ℂ) radiusR \ {(rho : ℂ)} := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  refine ⟨mem_ball_zero_iff.mpr (hz.trans rho_lt_radiusR), ?_⟩
  rw [mem_singleton_iff]
  rintro rfl
  rw [Complex.norm_real, Real.norm_of_nonneg rho_pos.le] at hz
  exact lt_irrefl _ hz

/-- Nonvanishing `denomC z ≠ 0` throughout the full open disk of convergence
`Metric.ball (0 : ℂ) rho`. -/
theorem denomC_ne_zero_of_mem_ball_rho {z : ℂ} (hz : z ∈ ball (0 : ℂ) rho) : denomC z ≠ 0 :=
  denomC_ne_zero_of_mem_ball_sub (ball_rho_subset_ball_sub hz)

/-- Closed-form solution `F(z, 1) = evenGFC z` across `‖z‖ < 1 / 2` (upgrading the `‖z‖ < 1 / 4`
bootstrap from `GeneratingFunctions.lean`). -/
theorem evenBivGF_one_eq_evenGFC_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    evenBivGF z 1 = evenGFC z :=
  evenBivGF_one_eq_evenGFC_of_denom_ne hz
    (denomC_ne_zero_of_mem_ball_rho (mem_ball_zero_iff.mpr (hz.trans half_lt_rho)))

/-- Closed-form solution `F(z, z) = zzGFC z` across `‖z‖ < 1 / 2` (upgrading the `‖z‖ < 1 / 4`
bootstrap from `GeneratingFunctions.lean`). -/
theorem evenBivGF_self_eq_zzGFC_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    evenBivGF z z = zzGFC z :=
  evenBivGF_self_eq_zzGFC_of_denom_ne hz
    (denomC_ne_zero_of_mem_ball_rho (mem_ball_zero_iff.mpr (hz.trans half_lt_rho)))

private lemma differentiableOn_quotient_ball_rho {num : ℂ → ℂ}
    (hnum : AnalyticOnNhd ℂ num (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (fun z => num z / denomC z) (ball (0 : ℂ) rho) := by
  have hsub : ball (0 : ℂ) rho ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    have h := rho_lt_radiusR; rw [radiusR_def] at h; linarith
  exact (hnum.differentiableOn.mono hsub).div
    (analyticOnNhd_denomC.differentiableOn.mono hsub)
    (fun _ hz => denomC_ne_zero_of_mem_ball_rho hz)

private lemma hasSum_ball_rho_of_quarter {a : ℕ → ℕ} {f : ℂ → ℂ}
    (hbound : ∀ n : ℕ, a n ≤ 2 ^ n)
    (hquarter : ∀ w ∈ ball (0 : ℂ) (1 / 4), HasSum (fun n : ℕ => (a n : ℂ) * w ^ n) (f w))
    (hdiff : DifferentiableOn ℂ f (ball (0 : ℂ) rho))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) rho) :
    HasSum (fun n : ℕ => (a n : ℂ) * z ^ n) (f z) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := .ofScalars ℂ fun n : ℕ => (a n : ℂ)
  have hrad : ENNReal.ofReal (1 / 4) ≤ p.radius := by
    have hle12 : ENNReal.ofReal (1 / 4) ≤ ((1 / 2 : NNReal) : ENNReal) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    refine le_trans hle12 (p.le_radius_of_bound 1 (r := 1 / 2) fun n => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm]
    have han : ‖(a n : ℂ)‖ ≤ (2 : ℝ) ^ n := by
      rw [Complex.norm_natCast]; exact_mod_cast hbound n
    calc ‖(a n : ℂ)‖ * ((1 / 2 : NNReal) : ℝ) ^ n
        ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right han (pow_nonneg (by norm_num) n)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hfps : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal (1 / 4)) := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr (by norm_num), fun {y} hy => ?_⟩
    have hy_lt : ‖y‖ < 1 / 4 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hy
      exact hy
    simpa [p, zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hquarter y (mem_ball_zero_iff.mpr hy_lt)
  have hcoeff : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = (a n : ℂ) := fun n => by
    have hfac := hfps.factorial_smul 1 n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfac
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [← hfac, nsmul_eq_mul, inv_mul_cancel_left₀ hne]
  have htaylor := Complex.hasSum_taylorSeries_on_ball hdiff hz
  refine htaylor.congr_fun fun n => ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, ← hcoeff n]
  ring

/-- Full-disk analytic generating-function identity `∑_{n ≥ 0} evenCount(n) z^n = evenGFC(z)`
across the entire open disk of convergence `Metric.ball (0 : ℂ) rho`. -/
theorem hasSum_evenCount_eq_evenGFC_on_ball_rho {z : ℂ} (hz : z ∈ ball (0 : ℂ) rho) :
    HasSum (fun n : ℕ => (arndtCarlitzEvenCount n : ℂ) * z ^ n) (evenGFC z) := by
  have hdiff : DifferentiableOn ℂ evenGFC (ball (0 : ℂ) rho) := by
    rw [funext evenGFC_def]; exact differentiableOn_quotient_ball_rho analyticOnNhd_num1C
  exact hasSum_ball_rho_of_quarter arndtCarlitzEvenCount_le_two_pow
    (fun _ hw => hasSum_evenCount_eq_evenGFC hw) hdiff hz

/-- Full-disk analytic generating-function identity `∑_{n ≥ 0} oddCount(n) z^n = oddGFC(z)`
across the entire open disk of convergence `Metric.ball (0 : ℂ) rho`. -/
theorem hasSum_oddCount_eq_oddGFC_on_ball_rho {z : ℂ} (hz : z ∈ ball (0 : ℂ) rho) :
    HasSum (fun n : ℕ => (arndtCarlitzOddCount n : ℂ) * z ^ n) (oddGFC z) := by
  have hbound : ∀ n : ℕ, arndtCarlitzOddCount n ≤ 2 ^ n := fun n => by
    have htot := arndtCarlitzTotalCount_eq_even_add_odd n
    have h2 := arndtCarlitzTotalCount_le_two_pow n
    omega
  have hdiff : DifferentiableOn ℂ oddGFC (ball (0 : ℂ) rho) :=
    (differentiableOn_quotient_ball_rho analyticOnNhd_numOddC).congr
      (fun w hw => numOddC_eq_of_denom_ne (denomC_ne_zero_of_mem_ball_rho hw))
  exact hasSum_ball_rho_of_quarter hbound (fun _ hw => hasSum_oddCount_eq_oddGFC hw) hdiff hz

/-- Full-disk analytic generating-function identity `∑_{n ≥ 0} totalCount(n) z^n = totalGFC(z)`
across the entire open disk of convergence `Metric.ball (0 : ℂ) rho`. -/
theorem hasSum_totalCount_eq_totalGFC_on_ball_rho {z : ℂ} (hz : z ∈ ball (0 : ℂ) rho) :
    HasSum (fun n : ℕ => (arndtCarlitzTotalCount n : ℂ) * z ^ n) (totalGFC z) := by
  have hdiff : DifferentiableOn ℂ totalGFC (ball (0 : ℂ) rho) :=
    (differentiableOn_quotient_ball_rho analyticOnNhd_numTotalC).congr
      (fun w hw => totalGFC_eq_of_denom_ne (denomC_ne_zero_of_mem_ball_rho hw))
  exact hasSum_ball_rho_of_quarter arndtCarlitzTotalCount_le_two_pow
    (fun _ hw => hasSum_totalCount_eq_totalGFC hw) hdiff hz

/-! ### $\Delta$-domain holomorphy and singular simple-pole expansions -/

private noncomputable def deltaPhi : ℝ := Real.pi / 4

private noncomputable def deltaR : ℝ := 17 / 16

private lemma deltaPhi_pos : 0 < deltaPhi := by
  dsimp only [deltaPhi]; linarith [Real.pi_pos]

private lemma deltaPhi_lt_half_pi : deltaPhi < Real.pi / 2 := by
  dsimp only [deltaPhi]; linarith [Real.pi_pos]

private lemma one_lt_deltaR : 1 < deltaR := by
  dsimp only [deltaR]; norm_num

private lemma rescaledDeltaDomain_subset_ball_sub :
    Combinatorics.Analytic.rescaledDeltaDomain (rho : ℂ) deltaPhi deltaR ⊆
      ball (0 : ℂ) radiusR \ {(rho : ℂ)} := by
  intro z hz
  rw [Combinatorics.Analytic.mem_rescaledDeltaDomain_iff,
    Combinatorics.Analytic.mem_deltaDomain_iff] at hz
  have hrho_ne : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rho_pos.ne'
  have hrho_norm : ‖(rho : ℂ)‖ = rho := by
    rw [Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
  have hrho_hi := rho_mem_Ioo.2
  rw [rhoHigh_def] at hrho_hi
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, radiusR_def]
    have hz_div : ‖z‖ / rho < 17 / 16 := by
      have h1 : ‖z / (rho : ℂ)‖ < deltaR := hz.1
      rwa [norm_div, hrho_norm, show deltaR = (17 / 16 : ℝ) from rfl] at h1
    have hz_lt : ‖z‖ < (17 / 16 : ℝ) * rho := (div_lt_iff₀ rho_pos).mp hz_div
    linarith
  · rw [mem_singleton_iff]
    intro hzeq
    apply hz.2.1
    rw [hzeq, div_self hrho_ne]

private lemma differentiableOn_quotient_deltaDomain {num : ℂ → ℂ}
    (hnum : AnalyticOnNhd ℂ num (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (fun z => num z / denomC z)
      (Combinatorics.Analytic.rescaledDeltaDomain (rho : ℂ) deltaPhi deltaR) := by
  have hsub1 : ball (0 : ℂ) radiusR \ {(rho : ℂ)} ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) radiusR := hz.1
    rw [mem_ball_zero_iff, radiusR_def] at hz1
    rw [mem_ball_zero_iff]
    linarith
  have hdiff_sub : DifferentiableOn ℂ (fun z => num z / denomC z)
      (ball (0 : ℂ) radiusR \ {(rho : ℂ)}) :=
    (hnum.differentiableOn.mono hsub1).div
      (analyticOnNhd_denomC.differentiableOn.mono hsub1)
      (fun _ hz => denomC_ne_zero_of_mem_ball_sub hz)
  exact hdiff_sub.mono rescaledDeltaDomain_subset_ball_sub

private lemma hasDerivAt_re_of_hasDerivAt' {g : ℝ → ℂ} {w : ℂ} {x : ℝ}
    (hg : HasDerivAt g w x) : HasDerivAt (fun y : ℝ => (g y).re) w.re x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have h1 := (Complex.continuous_re.tendsto w).comp hg
  refine h1.congr fun t => ?_
  simp only [Function.comp_apply, Complex.smul_re, Complex.sub_re, smul_eq_mul]

private lemma hasDerivAt_ofReal_one' (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (tendsto_const_nhds (x := (1 : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Set.mem_compl_singleton_iff] at ht
  change 1 = t⁻¹ • (((x + t : ℝ) : ℂ) - (x : ℂ))
  rw [Complex.ofReal_add, add_sub_cancel_left, Complex.real_smul, Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht)]

private lemma deriv_denomC_rho_eq_ofReal :
    deriv denomC (rho : ℂ) = ((deriv denomR rho : ℝ) : ℂ) := by
  have hdiff1 : DifferentiableOn ℂ denomC (ball (0 : ℂ) 1) :=
    analyticOnNhd_denomC.differentiableOn
  have hdC : HasDerivAt denomC (deriv denomC (rho : ℂ)) (rho : ℂ) :=
    (hdiff1.differentiableAt (isOpen_ball.mem_nhds rho_mem_ball_one)).hasDerivAt
  have hcompC : HasDerivAt (fun y : ℝ => (denomR y : ℂ)) (deriv denomC (rho : ℂ)) rho := by
    have h := hdC.comp rho (hasDerivAt_ofReal_one' rho)
    rw [mul_one] at h
    have hfun : denomC ∘ (fun y : ℝ => (y : ℂ)) = fun y : ℝ => (denomR y : ℂ) :=
      funext denomC_ofReal
    rwa [hfun] at h
  have hdR : HasDerivAt denomR (deriv denomC (rho : ℂ)).re rho :=
    hasDerivAt_re_of_hasDerivAt' hcompC
  have him : (deriv denomC (rho : ℂ)).im = 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hcompC
    have him_lim : Tendsto (fun t : ℝ => (t⁻¹ • (((denomR (rho + t) : ℝ) : ℂ) -
        ((denomR rho : ℝ) : ℂ))).im) (𝓝[≠] 0) (𝓝 (deriv denomC (rho : ℂ)).im) :=
      (Complex.continuous_im.tendsto _).comp hcompC
    have hzero : (fun t : ℝ => (t⁻¹ • (((denomR (rho + t) : ℝ) : ℂ) -
        ((denomR rho : ℝ) : ℂ))).im) = fun _ => 0 := by
      ext t
      simp [Complex.real_smul]
    rw [hzero] at him_lim
    exact tendsto_nhds_unique him_lim tendsto_const_nhds
  rw [hdR.deriv]
  exact Complex.ext rfl him

private lemma isLittleO_quotient_sub_pole_nhdsNe {num : ℂ → ℂ} {numR_val c : ℝ}
    (hnum_an : AnalyticOnNhd ℂ num (ball (0 : ℂ) 1))
    (hnum_real : num (rho : ℂ) = (numR_val : ℂ))
    (hc_def : c = numR_val / (-rho * deriv denomR rho)) :
    (fun z : ℂ =>
        num z / denomC z - (c : ℂ) * (1 / (1 - z / (rho : ℂ))))
      =o[𝓝[≠] (rho : ℂ)]
      (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ))) := by
  have hrho_ne : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rho_pos.ne'
  have hc_C : (c : ℂ) = num (rho : ℂ) / (-(rho : ℂ) * deriv denomC (rho : ℂ)) := by
    rw [hc_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
      hnum_real, deriv_denomC_rho_eq_ofReal]
  let g : ℂ → ℂ := fun z =>
    num z / dslope denomC (rho : ℂ) z - num (rho : ℂ) / deriv denomC (rho : ℂ)
  have hg_cont : ContinuousAt g (rho : ℂ) := by
    have h1 : ContinuousAt num (rho : ℂ) :=
      (hnum_an (rho : ℂ) rho_mem_ball_one).continuousAt
    have h2 : ContinuousAt (dslope denomC (rho : ℂ)) (rho : ℂ) :=
      ((analyticOnNhd_denomC (rho : ℂ) rho_mem_ball_one).dslope (rho : ℂ)).continuousAt
    have h2_val : dslope denomC (rho : ℂ) (rho : ℂ) ≠ 0 := by
      rw [dslope_same]; exact deriv_denomC_rho_ne_zero
    exact (h1.div h2 h2_val).sub continuousAt_const
  have hg_zero : g (rho : ℂ) = 0 := by
    simp [g, dslope_same]
  have htend_g : Tendsto (fun z : ℂ => rho⁻¹ * ‖g z‖) (𝓝[≠] (rho : ℂ)) (𝓝 0) := by
    have h0 : ContinuousAt (fun z : ℂ => rho⁻¹ * ‖g z‖) (rho : ℂ) :=
      continuousAt_const.mul hg_cont.norm
    have h0' : Tendsto (fun z : ℂ => rho⁻¹ * ‖g z‖) (𝓝 (rho : ℂ))
        (𝓝 (rho⁻¹ * ‖g (rho : ℂ)‖)) := h0.tendsto
    rw [hg_zero, norm_zero, mul_zero] at h0'
    exact h0'.mono_left nhdsWithin_le_nhds
  have hball_mem : ball (0 : ℂ) radiusR ∈ 𝓝[≠] (rho : ℂ) :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds rho_mem_ball_radiusR)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [htend_g.eventually (gt_mem_nhds hε), hball_mem, self_mem_nhdsWithin] with
    z hz_lt hz_ball hz_ne
  rw [mem_compl_singleton_iff] at hz_ne
  have hz_bs : z ∈ ball (0 : ℂ) radiusR \ {(rho : ℂ)} := ⟨hz_ball, mem_singleton_iff.not.mpr hz_ne⟩
  have hzr_ne : z - (rho : ℂ) ≠ 0 := sub_ne_zero.mpr hz_ne
  have hdenom_ne : denomC z ≠ 0 := denomC_ne_zero_of_mem_ball_sub hz_bs
  have hdenom_eq : denomC z = (z - (rho : ℂ)) * dslope denomC (rho : ℂ) z := by
    rw [dslope_of_ne _ hz_ne, slope_def_field, denomC_rho, sub_zero,
      mul_div_cancel₀ _ hzr_ne]
  have hdslope_ne : dslope denomC (rho : ℂ) z ≠ 0 := by
    intro h0; rw [hdenom_eq, h0, mul_zero] at hdenom_ne; exact hdenom_ne rfl
  have hpole_eq : 1 / (1 - z / (rho : ℂ)) = -(rho : ℂ) / (z - (rho : ℂ)) := by
    field_simp [hrho_ne, hzr_ne]; ring
  have hdiff_id :
      num z / denomC z - (c : ℂ) * (1 / (1 - z / (rho : ℂ))) = (z - (rho : ℂ))⁻¹ * g z := by
    rw [hpole_eq, hdenom_eq, hc_C]
    dsimp only [g]
    have hd_ne : deriv denomC (rho : ℂ) ≠ 0 := deriv_denomC_rho_ne_zero
    field_simp [hzr_ne, hdslope_ne, hd_ne, hrho_ne]
  have hnorm_fac : ‖(z - (rho : ℂ))⁻¹‖ = rho⁻¹ * ‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ)) := by
    have h1zr_eq : 1 - z / (rho : ℂ) = -(z - (rho : ℂ)) / (rho : ℂ) := by
      field_simp [hrho_ne]; ring
    have hnorm1 : ‖1 - z / (rho : ℂ)‖ = ‖z - (rho : ℂ)‖ / rho := by
      rw [h1zr_eq, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
    rw [norm_inv, Real.rpow_neg_one, hnorm1, inv_div]
    field_simp [rho_pos.ne', norm_ne_zero_iff.mpr hzr_ne]
  rw [hdiff_id, norm_mul, hnorm_fac,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    rho⁻¹ * ‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ)) * ‖g z‖
      = (rho⁻¹ * ‖g z‖) * ‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ)) := by ring
    _ ≤ ε * ‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hz_lt.le (Real.rpow_nonneg (norm_nonneg _) _)

private lemma isEquivalent_quotient_at_rho {num : ℂ → ℂ} {numR_val c : ℝ}
    (hnum_an : AnalyticOnNhd ℂ num (ball (0 : ℂ) 1))
    (hnum_real : num (rho : ℂ) = (numR_val : ℂ))
    (hc_def : c = numR_val / (-rho * deriv denomR rho))
    (hc_pos : 0 < c) :
    (fun z : ℂ => num z / denomC z) ~[𝓝[≠] (rho : ℂ)]
      (fun z : ℂ => (c : ℂ) * (1 / (1 - z / (rho : ℂ)))) := by
  have hlo := isLittleO_quotient_sub_pole_nhdsNe hnum_an hnum_real hc_def
  rw [Asymptotics.IsEquivalent]
  rw [Asymptotics.isLittleO_iff] at hlo ⊢
  intro ε hε
  filter_upwards [hlo (mul_pos hε hc_pos)] with z hz
  have hrhs_norm :
      ‖(c : ℂ) * (1 / (1 - z / (rho : ℂ)))‖ = c * ‖‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ))‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, one_div, norm_inv,
      Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  dsimp only [Pi.sub_apply]
  rw [hrhs_norm, ← mul_assoc]
  exact hz

/-- Singular simple-pole equivalence `F(z, 1) ~ constEven · (1 / (1 - z / ρ))` on the punctured
complex neighborhood `𝓝[≠] (rho : ℂ)` (Section 4, line 235 of `arXiv:2312.05081v1`). -/
theorem evenGFC_isEquivalent_at_rho :
    evenGFC ~[𝓝[≠] (rho : ℂ)] (fun z : ℂ => (constEven : ℂ) * (1 / (1 - z / (rho : ℂ)))) := by
  have hfun : evenGFC = fun z => num1C z / denomC z := funext evenGFC_def
  rw [hfun]
  exact isEquivalent_quotient_at_rho analyticOnNhd_num1C (num1C_ofReal rho) constEven_def
    constEven_pos

/-- Singular simple-pole equivalence
`z / (1 - z) + F(z, 1) · z / (1 - z) - F(z, z) ~ constOdd · (1 / (1 - z / ρ))` on the punctured
complex neighborhood `𝓝[≠] (rho : ℂ)` (Section 4, line 238 of `arXiv:2312.05081v1`). -/
theorem oddGFC_isEquivalent_at_rho :
    oddGFC ~[𝓝[≠] (rho : ℂ)] (fun z : ℂ => (constOdd : ℂ) * (1 / (1 - z / (rho : ℂ)))) := by
  have hq := isEquivalent_quotient_at_rho analyticOnNhd_numOddC (numOddC_ofReal rho)
    constOdd_def constOdd_pos
  refine hq.congr_left ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds rho_mem_ball_radiusR),
    self_mem_nhdsWithin] with z hz_ball hz_ne
  rw [mem_compl_singleton_iff] at hz_ne
  exact (numOddC_eq_of_denom_ne
    (denomC_ne_zero_of_mem_ball_sub ⟨hz_ball, mem_singleton_iff.not.mpr hz_ne⟩)).symm

/-- Singular simple-pole equivalence `totalGFC z ~ constTotal · (1 / (1 - z / ρ))` on the
punctured complex neighborhood `𝓝[≠] (rho : ℂ)` (Section 4 of `arXiv:2312.05081v1`). -/
theorem totalGFC_isEquivalent_at_rho :
    totalGFC ~[𝓝[≠] (rho : ℂ)] (fun z : ℂ => (constTotal : ℂ) * (1 / (1 - z / (rho : ℂ)))) := by
  have hq := isEquivalent_quotient_at_rho analyticOnNhd_numTotalC (numTotalC_ofReal rho)
    constTotal_def constTotal_pos
  refine hq.congr_left ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds rho_mem_ball_radiusR),
    self_mem_nhdsWithin] with z hz_ball hz_ne
  rw [mem_compl_singleton_iff] at hz_ne
  exact (totalGFC_eq_of_denom_ne
    (denomC_ne_zero_of_mem_ball_sub ⟨hz_ball, mem_singleton_iff.not.mpr hz_ne⟩)).symm

private lemma isLittleO_quotient_sub_pole {num : ℂ → ℂ} {numR_val c : ℝ}
    (hnum_an : AnalyticOnNhd ℂ num (ball (0 : ℂ) 1))
    (hnum_real : num (rho : ℂ) = (numR_val : ℂ))
    (hc_def : c = numR_val / (-rho * deriv denomR rho)) :
    (fun z : ℂ =>
        num z / denomC z - ((0 : ℝ) : ℂ) - (c : ℂ) * (1 - z / (rho : ℂ)) ^ (-((1 : ℝ) : ℂ)))
      =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (rho : ℂ) deltaPhi deltaR] (rho : ℂ)]
      (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ))) := by
  set D := Combinatorics.Analytic.rescaledDeltaDomain (rho : ℂ) deltaPhi deltaR
  have hsub : D ⊆ {(rho : ℂ)}ᶜ := fun z hz =>
    mem_compl_singleton_iff.mpr
      (mem_singleton_iff.not.mp (rescaledDeltaDomain_subset_ball_sub hz).2)
  have hlo := (isLittleO_quotient_sub_pole_nhdsNe hnum_an hnum_real hc_def).mono
    (nhdsWithin_mono (rho : ℂ) hsub)
  refine hlo.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z _
  rw [Complex.ofReal_zero, sub_zero, Complex.ofReal_one, Complex.cpow_neg_one, one_div]

/-! ### Main asymptotic theorems (Section 4 of `arXiv:2312.05081v1`) -/

/-- **Main Asymptotic Theorem (Even-Length Arndt-Carlitz Compositions, Section 4):**
`arndtCarlitzEvenCount n ~ constEven * ρ⁻ⁿ` as `n → ∞`, where
`constEven ∈ (0.18236795, 0.18236796)` and `ρ⁻¹ ∈ (1.592607729, 1.592607730)`. -/
theorem arndtCarlitzEvenCount_isEquivalent :
    (fun n : ℕ => (arndtCarlitzEvenCount n : ℝ)) ~[atTop]
      (fun n : ℕ => constEven * (rho ^ n)⁻¹) := by
  have hα : ∀ k : ℕ, (1 : ℝ) ≠ -(k : ℝ) := fun k hk => by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ => ((arndtCarlitzEvenCount n : ℝ) : ℂ) * z ^ n) (evenGFC z) := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨rho, rho_pos, fun y hy => ?_⟩
    rw [dist_zero_right] at hy
    simpa using hasSum_evenCount_eq_evenGFC_on_ball_rho (mem_ball_zero_iff.mpr hy)
  have hfun : evenGFC = fun z => num1C z / denomC z := funext evenGFC_def
  have hdiff : DifferentiableOn ℂ evenGFC
      (Combinatorics.Analytic.rescaledDeltaDomain (rho : ℂ) deltaPhi deltaR) := by
    rw [hfun]; exact differentiableOn_quotient_deltaDomain analyticOnNhd_num1C
  have hexp :
      (fun z : ℂ =>
        evenGFC z - ((0 : ℝ) : ℂ) - (constEven : ℂ) * (1 - z / (rho : ℂ)) ^ (-((1 : ℝ) : ℂ)))
        =o[𝓝[Combinatorics.Analytic.rescaledDeltaDomain (rho : ℂ) deltaPhi deltaR] (rho : ℂ)]
        (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ))) := by
    simp_rw [evenGFC_def]
    exact isLittleO_quotient_sub_pole analyticOnNhd_num1C (num1C_ofReal rho) constEven_def
  have htr := Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real
    deltaPhi_pos deltaPhi_lt_half_pi one_lt_deltaR constEven_ne_zero rho_pos hα hnear hdiff hexp
  simpa [Real.Gamma_one] using htr

/-- **Main Asymptotic Theorem (Odd-Length Arndt-Carlitz Compositions, Section 4):**
`arndtCarlitzOddCount n ~ constOdd * ρ⁻ⁿ` as `n → ∞`, where
`constOdd ∈ (0.21701049, 0.21701050)` and `ρ⁻¹ ∈ (1.592607729, 1.592607730)`. -/
theorem arndtCarlitzOddCount_isEquivalent :
    (fun n : ℕ => (arndtCarlitzOddCount n : ℝ)) ~[atTop]
      (fun n : ℕ => constOdd * (rho ^ n)⁻¹) := by
  set D := Combinatorics.Analytic.rescaledDeltaDomain (rho : ℂ) deltaPhi deltaR
  have hα : ∀ k : ℕ, (1 : ℝ) ≠ -(k : ℝ) := fun k hk => by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ => ((arndtCarlitzOddCount n : ℝ) : ℂ) * z ^ n) (oddGFC z) := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨rho, rho_pos, fun y hy => ?_⟩
    rw [dist_zero_right] at hy
    simpa using hasSum_oddCount_eq_oddGFC_on_ball_rho (mem_ball_zero_iff.mpr hy)
  have heqOn : ∀ z ∈ D, oddGFC z = numOddC z / denomC z := fun z hz =>
    numOddC_eq_of_denom_ne
      (denomC_ne_zero_of_mem_ball_sub (rescaledDeltaDomain_subset_ball_sub hz))
  have hdiff : DifferentiableOn ℂ oddGFC D :=
    (differentiableOn_quotient_deltaDomain analyticOnNhd_numOddC).congr heqOn
  have hexp0 := isLittleO_quotient_sub_pole analyticOnNhd_numOddC (numOddC_ofReal rho) constOdd_def
  have hexp :
      (fun z : ℂ =>
        oddGFC z - ((0 : ℝ) : ℂ) - (constOdd : ℂ) * (1 - z / (rho : ℂ)) ^ (-((1 : ℝ) : ℂ)))
        =o[𝓝[D] (rho : ℂ)]
        (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ))) := by
    refine hexp0.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [heqOn z hz]
  have htr := Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real
    deltaPhi_pos deltaPhi_lt_half_pi one_lt_deltaR constOdd_ne_zero rho_pos hα hnear hdiff hexp
  simpa [Real.Gamma_one] using htr

/-- **Main Asymptotic Theorem (Total Nonempty Arndt-Carlitz Compositions, Section 4):**
`arndtCarlitzTotalCount n ~ constTotal * ρ⁻ⁿ` as `n → ∞`, where
`constTotal = constEven + constOdd ∈ (0.39937844, 0.39937845)` and
`ρ⁻¹ ∈ (1.592607729, 1.592607730)`. -/
theorem arndtCarlitzTotalCount_isEquivalent :
    (fun n : ℕ => (arndtCarlitzTotalCount n : ℝ)) ~[atTop]
      (fun n : ℕ => constTotal * (rho ^ n)⁻¹) := by
  set D := Combinatorics.Analytic.rescaledDeltaDomain (rho : ℂ) deltaPhi deltaR
  have hα : ∀ k : ℕ, (1 : ℝ) ≠ -(k : ℝ) := fun k hk => by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun n : ℕ => ((arndtCarlitzTotalCount n : ℝ) : ℂ) * z ^ n) (totalGFC z) := by
    rw [Metric.eventually_nhds_iff]
    refine ⟨rho, rho_pos, fun y hy => ?_⟩
    rw [dist_zero_right] at hy
    simpa using hasSum_totalCount_eq_totalGFC_on_ball_rho (mem_ball_zero_iff.mpr hy)
  have heqOn : ∀ z ∈ D, totalGFC z = numTotalC z / denomC z := fun z hz =>
    totalGFC_eq_of_denom_ne
      (denomC_ne_zero_of_mem_ball_sub (rescaledDeltaDomain_subset_ball_sub hz))
  have hdiff : DifferentiableOn ℂ totalGFC D :=
    (differentiableOn_quotient_deltaDomain analyticOnNhd_numTotalC).congr heqOn
  have hexp0 :=
    isLittleO_quotient_sub_pole analyticOnNhd_numTotalC (numTotalC_ofReal rho) constTotal_def
  have hexp :
      (fun z : ℂ =>
        totalGFC z - ((0 : ℝ) : ℂ) - (constTotal : ℂ) * (1 - z / (rho : ℂ)) ^ (-((1 : ℝ) : ℂ)))
        =o[𝓝[D] (rho : ℂ)]
        (fun z : ℂ => ‖1 - z / (rho : ℂ)‖ ^ (-(1 : ℝ))) := by
    refine hexp0.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [heqOn z hz]
  have htr := Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real
    deltaPhi_pos deltaPhi_lt_half_pi one_lt_deltaR constTotal_ne_zero rho_pos hα hnear hdiff hexp
  simpa [Real.Gamma_one] using htr

/-! ### Formal verification of Section 4 source discrepancies -/

/-- **Section 4 Erratum 1a (positive numerator at `ρ`):**
Although Section 4 of `arXiv:2312.05081v1` (line 232) writes *"The numerator of $F(z,1)$ has its
closest zero to the origin at $\rho$"*, `ρ` is in fact the zero of the **denominator**
(`denomR rho = 0`), while the numerator `num1R rho` is strictly positive (`> 2.167827`). -/
theorem erratum_num1R_rho_pos : 0 < num1R rho := num1R_rho_pos

/-- **Section 4 Erratum 1b (positive numerator at the printed decimal `paperRho`):**
Even when evaluated at the printed decimal `0.62790101012637517122`, the numerator
`num1R paperRho` is strictly positive (`> 2.167827`). -/
theorem erratum_num1R_paper_rho_pos : 0 < num1R paperRho := num1R_paperRho_pos

/-- **Section 4 Erratum 2a (finite-truncation overshoot in `paperRho`):**
At `paperRho = 0.62790101012637517122`, `denomR paperRho < 0`, confirming that the true root `ρ`
lies strictly to the left of `paperRho`. -/
theorem erratum_denomR_paper_rho_neg : denomR paperRho < 0 := denomR_paperRho_neg

/-- **Section 4 Erratum 2b (strict separation `ρ < paperRho`):**
The true dominant pole `ρ` lies strictly below `paperRho = 0.62790101012637517122`. -/
theorem erratum_rho_lt_paperRho : rho < paperRho := by
  have h1 := rho_mem_Ioo.2
  rw [rhoHigh_def] at h1
  rw [paperRho_def]
  linarith

/-- **Section 4 Erratum 2c (printed reciprocal `1.592607726174439 < ρ⁻¹`):**
The printed reciprocal `1.592607726174439` slightly underestimates the true exponential growth
rate `ρ⁻¹ ∈ (1.592607729, 1.592607730)`. -/
theorem erratum_paperRhoInv_lt_rho_inv : (1592607726174439 / 10 ^ 15 : ℝ) < rho⁻¹ := by
  have h := rho_inv_mem_Ioo.1
  linarith

/-- **Section 4 Erratum 2d (printed residue approximations slightly exceed exact residues):**
The printed 20-term decimal approximations `0.18236796484521070938`, `0.217010508476828474`, and
`0.399378473322039` in Section 4 (lines 235–243) slightly exceed the exact residue constants
`constEven ∈ (0.18236795, 0.18236796)`, `constOdd ∈ (0.21701049, 0.21701050)`, and
`constTotal ∈ (0.39937844, 0.39937845)`. -/
theorem erratum_constants_lt_paper :
    constEven < 18236796484521070938 / 10 ^ 20 ∧
      constOdd < 217010508476828474 / 10 ^ 18 ∧
      constTotal < 399378473322039 / 10 ^ 15 :=
  ⟨by linarith [constEven_mem_Ioo.2], by linarith [constOdd_mem_Ioo.2],
    by linarith [constTotal_mem_Ioo.2]⟩

end Papers.arxiv_2312_05081
