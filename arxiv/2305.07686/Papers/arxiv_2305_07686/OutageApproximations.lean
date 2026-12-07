module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Sotiris A. Tegos,
   Vasilis K. Papanikolaou, Yue Xiao, Prodromos-Vasileios Mekikis, Panagiotis D. Diamantoulakis,
   Sotiris Ioannidis, Christos K. Liaskos, George K. Karagiannidis, "Zero-Energy Reconfigurable
   Intelligent Surfaces (zeRIS)", arXiv:2305.07686 (v3), https://arxiv.org/abs/2305.07686.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07686.ChannelModel
public import Papers.arxiv_2305_07686.DistributionTheory
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.BesselI
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Zero-Energy Reconfigurable Intelligent Surfaces: Outage Thresholds and Approximations

This module formalizes the joint energy-data rate outage thresholds, exact outage event
equivalences, closed-form analytical outage approximations, compiled-source discrepancies comparison
theorems, and network energy efficiency formulas for BS-side and UE-side zero-energy
reconfigurable intelligent surfaces (zeRIS) across Power Splitting (PS), Time Switching (TS), and
Element Splitting (ES) under standard Lean axioms.

## Main declarations

- Outage thresholds and positivity: `psHarvestThresh`, `psRateThresh`, `tsHarvestThresh`,
  `tsRateThresh`, `esHarvestThresh`, `esRateThresh` (`_def`, `_nonneg`, `_pos`).
- Exact energy and rate outage event equivalences: `psEnergyHarvested_le_psEnergyReq_iff_bs`,
  `psRate_le_iff`, `tsEnergyHarvested_le_tsEnergyReq_iff_bs`, `tsRate_le_iff`,
  `esEnergyHarvested_le_esEnergyReq_iff_bs`, `esRate_le_iff_of_pos`, `esRate_le_iff`,
  `psEnergyHarvested_le_psEnergyReq_iff_ue`, `tsEnergyHarvested_le_tsEnergyReq_iff_ue`,
  `esEnergyHarvested_le_esEnergyReq_iff_ue`.
- Closed-form analytical outage approximations and `[0, 1]` bounds: `bsPSOutageApprox`,
  `bsTSOutageApprox`, `bsESOutageApprox`, `uePSOutageApprox`, `ueTSOutageApprox`,
  `ueESOutageApprox` (`_def`, `_nonneg`, `_le_one`).
- Compiled-source discrepancies variants and strict comparison theorems: `bsPSOutagePaperEq21`,
  `nakagamiSumShapePaperEq18`, `bsPSOutagePaperEq17`, `bsTSOutagePaperEq25`,
  `bsESOutagePaperEq28`, `bsPSOutagePaperEq21_lt_bsPSOutageApprox_rayleigh`,
  `abdiPhasorVarPaperEq21_lt_abdiPhasorVar_rayleigh`,
  `tendsto_foldedNormalCdfExpr_zero_nhdsGT`, `abdiPhasorVar_lt_paperEq21_of_ge_two`,
  `bsPSOutagePaperEq21_lt_bsPSOutageApprox`, `bsPSOutagePaperEq21_lt_bsPSOutageApprox_table1`,
  `bsPSOutagePaperEq17_lt_bsPSOutageApprox_half`, `nakagamiSumShapePaperEq18_neg_half`,
  `nakagamiSumShapePaperEq18_pos_two`, `nakagamiSumShapePaperEq18_lt_nakagamiSumShape_two`,
  `bsPSOutageApprox_lt_bsPSOutagePaperEq17_two`, `bsTSOutagePaperEq25_lt_bsTSOutageApprox`, and
  `bsESOutagePaperEq28_lt_bsESOutageApprox`.
- Network energy efficiencies and bounds: `bsPSEnergyEff`, `bsTSEnergyEff`, `bsESEnergyEff`,
  `uePSEnergyEff`, `ueTSEnergyEff`, `ueESEnergyEff` (`_def`, `_nonneg`, `_le`).

## Source correspondence

- Section III.A, Propositions 1–3 (eqs. 17–34): BS-side PS, TS, and ES joint outage thresholds
  `w₁`–`w₆` and closed-form analytical outage expressions.
- Section III.B, Propositions 4–6 (eqs. 35–45): UE-side PS, TS, and ES joint outage approximations.
- Section III, Definition 2 (eq. 16): Network energy efficiencies `ℰ_{q₁}^{q₂}` for
  `q₁ ∈ {B, U}` and `q₂ ∈ {PS, TS, ES}`.

## Formalization Notes

- Proposition 1 prints `σ² = (N / 2) φ₂` (`abdiPhasorVarPaperEq21`) instead of Appendix A's
  `σ² = (N / 2)(1 + φ₂ - 2 φ₁²)` (`abdiPhasorVar`), so `abdiPhasorVarPaperEq21` vanishes at
  Rayleigh NLoS (`m = 1`, `κ = 0`) and overestimates the positive variance for `m ≥ 2`, `κ > 0`.
- Proposition 1 prints `(Γ(m + 1/2) / m)²` inside `k_PS` (`nakagamiSumShapePaperEq18`) instead of
  `(Γ(m + 1/2) / Γ(m))²` (`nakagamiSumShape`), giving negative shape at `m = 1 / 2` and a
  smaller positive shape at `m = 2` (raising `bsPSOutagePaperEq17` at `m = 2`, `κ = 0`).
- Propositions 2 and 3 write strict `N < w₃` and `N₁ < w₅` (`bsTSOutagePaperEq25`,
  `bsESOutagePaperEq28`) in place of `N ≤ w₃` and `N₁ ≤ w₅` from `Q ≤ E`.
-/

public section

open Real Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2305_07686

/-! ### Private Algebraic and CDF Helpers -/

private lemma hlink_eh_coeff {link : ZeRISLink} (hlink : AdmissibleLink link) :
    0 < link.zeta * link.Pt * link.Gt * link.l1 :=
  mul_pos (mul_pos (mul_pos hlink.zeta_pos hlink.Pt_pos) hlink.Gt_pos) hlink.l1_pos

private lemma hlink_rate_coeff {link : ZeRISLink} (hlink : AdmissibleLink link) :
    0 < link.snr * link.gain * link.pathLoss :=
  mul_pos (mul_pos hlink.snr_pos hlink.gain_pos) hlink.pathLoss_pos

private lemma mul_sq_le_iff_le_sqrt_div {c S E : ℝ} (hc : 0 < c) (hS : 0 ≤ S) (hE : 0 ≤ E) :
    c * S ^ 2 ≤ E ↔ S ≤ √(E / c) :=
  ⟨fun h ↦ Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).mpr h),
   fun h ↦ (le_div_iff₀' hc).mp
     ((pow_le_pow_left₀ hS h 2).trans_eq (Real.sq_sqrt (div_nonneg hE hc.le)))⟩

private lemma eh_le_iff {T c S E : ℝ} (hT : 0 < T) (hc : 0 < c) (hS : 0 ≤ S) (hE : 0 ≤ E) :
    T * (c * S ^ 2) ≤ T * E ↔ S ≤ √(E / c) := by
  rw [mul_le_mul_iff_right₀ hT]
  exact mul_sq_le_iff_le_sqrt_div hc hS hE

private lemma logb_two_one_add_mul_sq_le_iff {c S R : ℝ} (hc : 0 < c) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    Real.logb 2 (1 + c * S ^ 2) ≤ R ↔ S ≤ √(((2 : ℝ) ^ R - 1) / c) := by
  have hpos : 0 < 1 + c * S ^ 2 := by positivity
  have h2R : 0 ≤ (2 : ℝ) ^ R - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hR)
  rw [Real.logb_le_iff_le_rpow one_lt_two hpos, add_comm, ← le_sub_iff_add_le,
    mul_sq_le_iff_le_sqrt_div hc hS h2R]

private lemma filter_lt_eq_map_emb {N K : ℕ} (hK : K ≤ N) :
    Finset.univ.filter (fun i : Fin N ↦ i.1 < K) =
      (Finset.univ : Finset (Fin K)).map
        ⟨fun k ↦ ⟨k.1, k.2.trans_le hK⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩

private lemma foldedNormalCdfExpr_nonneg {mu sigma2 x : ℝ} (hx : 0 ≤ x) :
    0 ≤ foldedNormalCdfExpr mu sigma2 x := by
  rw [foldedNormalCdfExpr_def]
  set s : ℝ := √(2 * sigma2)
  have hle : (-x + mu) / s ≤ (x + mu) / s :=
    div_le_div_of_nonneg_right (by linarith : -x + mu ≤ x + mu) (Real.sqrt_nonneg (2 * sigma2))
  have hmono : TauCeti.Real.erf ((-x + mu) / s) ≤ TauCeti.Real.erf ((x + mu) / s) :=
    TauCeti.Real.strictMono_erf.monotone hle
  rw [show (-x + mu) / s = -((x - mu) / s) by ring, TauCeti.Real.erf_neg] at hmono
  linarith

private lemma foldedNormalCdfExpr_le_one (mu sigma2 x : ℝ) :
    foldedNormalCdfExpr mu sigma2 x ≤ 1 := by
  rw [foldedNormalCdfExpr_def]
  linarith [TauCeti.Real.erf_le_one ((x + mu) / √(2 * sigma2)),
    TauCeti.Real.erf_le_one ((x - mu) / √(2 * sigma2))]

private lemma union_prob_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ a + b - a * b := by nlinarith

private lemma union_prob_le_one {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    a + b - a * b ≤ 1 := by nlinarith

/-! ### 1. Outage Thresholds and Exact Event Equivalences -/

/-- Harvested-energy threshold `w₁ = √((N P_e + P_circ) / (ρ ζ P_t G_t ℓ₁))` for PS. -/
@[expose]
noncomputable def psHarvestThresh (link : ZeRISLink) (rho : ℝ) : ℝ :=
  √(((link.N : ℝ) * link.Pe + link.Pcirc) / (rho * link.zeta * link.Pt * link.Gt * link.l1))

/-- Definitional unfolding lemma for `psHarvestThresh`. -/
theorem psHarvestThresh_def (link : ZeRISLink) (rho : ℝ) :
    psHarvestThresh link rho = √(((link.N : ℝ) * link.Pe + link.Pcirc) /
      (rho * link.zeta * link.Pt * link.Gt * link.l1)) := rfl

/-- Nonnegativity of `psHarvestThresh`. -/
theorem psHarvestThresh_nonneg (link : ZeRISLink) (rho : ℝ) :
    0 ≤ psHarvestThresh link rho := by
  rw [psHarvestThresh_def link]; exact Real.sqrt_nonneg _

/-- Positivity of `psHarvestThresh` for an admissible link, `0 < rho`, and `0 < N P_e + P_circ`. -/
theorem psHarvestThresh_pos {link : ZeRISLink} (hlink : AdmissibleLink link) {rho : ℝ}
    (hrho : 0 < rho) (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    0 < psHarvestThresh link rho := by
  have hden : 0 < rho * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos hrho (hlink_eh_coeff hlink)
  exact Real.sqrt_pos.mpr (div_pos hP hden)

/-- Rate threshold `w₂ = √((2 ^ R_thr - 1) / (γ_t G ℓ (1 - ρ)))` for PS. -/
@[expose]
noncomputable def psRateThresh (link : ZeRISLink) (rho Rthr : ℝ) : ℝ :=
  √(((2 : ℝ) ^ Rthr - 1) / (link.snr * link.gain * link.pathLoss * (1 - rho)))

/-- Definitional unfolding lemma for `psRateThresh`. -/
theorem psRateThresh_def (link : ZeRISLink) (rho Rthr : ℝ) :
    psRateThresh link rho Rthr =
      √(((2 : ℝ) ^ Rthr - 1) / (link.snr * link.gain * link.pathLoss * (1 - rho))) := rfl

/-- Nonnegativity of `psRateThresh`. -/
theorem psRateThresh_nonneg (link : ZeRISLink) (rho Rthr : ℝ) :
    0 ≤ psRateThresh link rho Rthr := by
  rw [psRateThresh_def link]; exact Real.sqrt_nonneg _

/-- Positivity of `psRateThresh` for an admissible link when `rho < 1` and `0 < Rthr`. -/
theorem psRateThresh_pos {link : ZeRISLink} (hlink : AdmissibleLink link) {rho Rthr : ℝ}
    (hrho : rho < 1) (hR : 0 < Rthr) : 0 < psRateThresh link rho Rthr :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR))
    (mul_pos (hlink_rate_coeff hlink) (sub_pos.mpr hrho)))

/-- Harvested-energy threshold `w₃ = √(((1 - τ) N P_e + P_circ) / (τ ζ P_t G_t ℓ₁))` for TS. -/
@[expose]
noncomputable def tsHarvestThresh (link : ZeRISLink) (tau : ℝ) : ℝ :=
  √(((1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc) /
    (tau * link.zeta * link.Pt * link.Gt * link.l1))

/-- Definitional unfolding lemma for `tsHarvestThresh`. -/
theorem tsHarvestThresh_def (link : ZeRISLink) (tau : ℝ) :
    tsHarvestThresh link tau = √(((1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc) /
      (tau * link.zeta * link.Pt * link.Gt * link.l1)) := rfl

/-- Nonnegativity of `tsHarvestThresh`. -/
theorem tsHarvestThresh_nonneg (link : ZeRISLink) (tau : ℝ) :
    0 ≤ tsHarvestThresh link tau := by
  rw [tsHarvestThresh_def link]; exact Real.sqrt_nonneg _

/-- Positivity of `tsHarvestThresh` for an admissible link, `0 < tau`, and
`0 < (1 - τ) N P_e + P_circ`. -/
theorem tsHarvestThresh_pos {link : ZeRISLink} (hlink : AdmissibleLink link) {tau : ℝ}
    (htau : 0 < tau) (hP : 0 < (1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc) :
    0 < tsHarvestThresh link tau := by
  have hden : 0 < tau * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos htau (hlink_eh_coeff hlink)
  exact Real.sqrt_pos.mpr (div_pos hP hden)

/-- Rate threshold `w₄ = √((2 ^ (R_thr / (1 - τ)) - 1) / (γ_t G ℓ))` for TS. -/
@[expose]
noncomputable def tsRateThresh (link : ZeRISLink) (tau Rthr : ℝ) : ℝ :=
  √(((2 : ℝ) ^ (Rthr / (1 - tau)) - 1) / (link.snr * link.gain * link.pathLoss))

/-- Definitional unfolding lemma for `tsRateThresh`. -/
theorem tsRateThresh_def (link : ZeRISLink) (tau Rthr : ℝ) :
    tsRateThresh link tau Rthr =
      √(((2 : ℝ) ^ (Rthr / (1 - tau)) - 1) / (link.snr * link.gain * link.pathLoss)) := rfl

/-- Nonnegativity of `tsRateThresh`. -/
theorem tsRateThresh_nonneg (link : ZeRISLink) (tau Rthr : ℝ) :
    0 ≤ tsRateThresh link tau Rthr := by
  rw [tsRateThresh_def link]; exact Real.sqrt_nonneg _

/-- Positivity of `tsRateThresh` for an admissible link when `tau < 1` and `0 < Rthr`. -/
theorem tsRateThresh_pos {link : ZeRISLink} (hlink : AdmissibleLink link) {tau Rthr : ℝ}
    (htau : tau < 1) (hR : 0 < Rthr) : 0 < tsRateThresh link tau Rthr :=
  Real.sqrt_pos.mpr (div_pos
    (sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hR (sub_pos.mpr htau))))
    (hlink_rate_coeff hlink))

/-- Harvested-energy threshold `w₅ = √((N₂ P_e + P_circ) / (ζ P_t G_t ℓ₁))` for ES. -/
@[expose]
noncomputable def esHarvestThresh (link : ZeRISLink) (N2 : ℕ) : ℝ :=
  √(((N2 : ℝ) * link.Pe + link.Pcirc) / (link.zeta * link.Pt * link.Gt * link.l1))

/-- Definitional unfolding lemma for `esHarvestThresh`. -/
theorem esHarvestThresh_def (link : ZeRISLink) (N2 : ℕ) :
    esHarvestThresh link N2 =
      √(((N2 : ℝ) * link.Pe + link.Pcirc) / (link.zeta * link.Pt * link.Gt * link.l1)) := rfl

/-- Nonnegativity of `esHarvestThresh`. -/
theorem esHarvestThresh_nonneg (link : ZeRISLink) (N2 : ℕ) :
    0 ≤ esHarvestThresh link N2 := by
  rw [esHarvestThresh_def link]; exact Real.sqrt_nonneg _

/-- Positivity of `esHarvestThresh` for an admissible link when `0 < N₂ P_e + P_circ`. -/
theorem esHarvestThresh_pos {link : ZeRISLink} (hlink : AdmissibleLink link) {N2 : ℕ}
    (hP : 0 < (N2 : ℝ) * link.Pe + link.Pcirc) : 0 < esHarvestThresh link N2 :=
  Real.sqrt_pos.mpr (div_pos hP (hlink_eh_coeff hlink))

/-- Rate threshold `w₆ = √((2 ^ R_thr - 1) / (γ_t G ℓ))` for ES. -/
@[expose]
noncomputable def esRateThresh (link : ZeRISLink) (Rthr : ℝ) : ℝ :=
  √(((2 : ℝ) ^ Rthr - 1) / (link.snr * link.gain * link.pathLoss))

/-- Definitional unfolding lemma for `esRateThresh`. -/
theorem esRateThresh_def (link : ZeRISLink) (Rthr : ℝ) :
    esRateThresh link Rthr =
      √(((2 : ℝ) ^ Rthr - 1) / (link.snr * link.gain * link.pathLoss)) := rfl

/-- Nonnegativity of `esRateThresh`. -/
theorem esRateThresh_nonneg (link : ZeRISLink) (Rthr : ℝ) :
    0 ≤ esRateThresh link Rthr := by
  rw [esRateThresh_def link]; exact Real.sqrt_nonneg _

/-- Positivity of `esRateThresh` for an admissible link when `0 < Rthr`. -/
theorem esRateThresh_pos {link : ZeRISLink} (hlink : AdmissibleLink link) {Rthr : ℝ}
    (hR : 0 < Rthr) : 0 < esRateThresh link Rthr :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hR))
    (hlink_rate_coeff hlink))

/-- BS-side Power Splitting energy-outage event equivalence:
`Q_PS ≤ E_PS ↔ ‖∑ i, exp(j arg h₂ᵢ)‖ ≤ w₁`. -/
theorem psEnergyHarvested_le_psEnergyReq_iff_bs {link : ZeRISLink}
    (hlink : AdmissibleLink link) {rho : ℝ} (hrho : 0 < rho)
    {h1 h2 : Fin link.N → ℂ} (hh1 : ∀ i, ‖h1 i‖ = 1) :
    psEnergyHarvested link rho h1 h2 ≤ psEnergyReq link ↔
      ‖∑ i : Fin link.N, Complex.exp (((Complex.arg (h2 i) : ℝ) : ℂ) * Complex.I)‖ ≤
        psHarvestThresh link rho := by
  rw [psEnergyHarvested_def, psEnergyReq_def, psHarvestThresh_def, show
    (∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
      Complex.exp (((Complex.arg (h2 i) : ℝ) : ℂ) * Complex.I)) =
    ∑ i : Fin link.N, Complex.exp (((Complex.arg (h2 i) : ℝ) : ℂ) * Complex.I) from
    Finset.sum_congr rfl fun i _ ↦ by rw [hh1 i, Complex.ofReal_one, one_mul]]
  have hc : 0 < rho * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos hrho (hlink_eh_coeff hlink)
  simpa only [mul_assoc] using eh_le_iff hlink.T_pos hc (norm_nonneg _)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlink.Pe_nonneg) hlink.Pcirc_nonneg)

/-- Power Splitting data-rate outage equivalence: `R_PS ≤ R_thr ↔ ∑ i, ‖h₁ᵢ‖ ‖h₂ᵢ‖ ≤ w₂`. -/
theorem psRate_le_iff {link : ZeRISLink} (hlink : AdmissibleLink link)
    {rho Rthr : ℝ} (hrho : rho < 1) (hR : 0 ≤ Rthr) (h1 h2 : Fin link.N → ℂ) :
    psRate link rho h1 h2 ≤ Rthr ↔
      ∑ i : Fin link.N, ‖h1 i‖ * ‖h2 i‖ ≤ psRateThresh link rho Rthr := by
  rw [psRate_eq_logb_sum, psRateThresh_def]
  exact logb_two_one_add_mul_sq_le_iff (mul_pos (hlink_rate_coeff hlink) (sub_pos.mpr hrho))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR

/-- BS-side Time Switching energy-outage event equivalence: `Q_TS ≤ E_TS ↔ N ≤ w₃`. -/
theorem tsEnergyHarvested_le_tsEnergyReq_iff_bs {link : ZeRISLink}
    (hlink : AdmissibleLink link) {tau : ℝ} (htau0 : 0 < tau) (htau1 : tau ≤ 1)
    {h1 : Fin link.N → ℂ} (hh1 : ∀ i, ‖h1 i‖ = 1) :
    tsEnergyHarvested link tau h1 ≤ tsEnergyReq link tau ↔
      (link.N : ℝ) ≤ tsHarvestThresh link tau := by
  rw [tsEnergyHarvested_eq_sum, tsEnergyReq_def, tsHarvestThresh_def,
    show (∑ i : Fin link.N, ‖h1 i‖) = link.N by simp [hh1]]
  have hc : 0 < tau * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos htau0 (hlink_eh_coeff hlink)
  simpa only [mul_assoc] using eh_le_iff hlink.T_pos hc (Nat.cast_nonneg _)
    (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr htau1) (Nat.cast_nonneg _))
      hlink.Pe_nonneg) hlink.Pcirc_nonneg)

/-- Time Switching data-rate outage equivalence: `R_TS ≤ R_thr ↔ ∑ i, ‖h₁ᵢ‖ ‖h₂ᵢ‖ ≤ w₄`. -/
theorem tsRate_le_iff {link : ZeRISLink} (hlink : AdmissibleLink link)
    {tau Rthr : ℝ} (htau : tau < 1) (hR : 0 ≤ Rthr) (h1 h2 : Fin link.N → ℂ) :
    tsRate link tau h1 h2 ≤ Rthr ↔
      ∑ i : Fin link.N, ‖h1 i‖ * ‖h2 i‖ ≤ tsRateThresh link tau Rthr := by
  rw [tsRate_eq_logb_sum, tsRateThresh_def, mul_comm (1 - tau), ← le_div_iff₀ (sub_pos.mpr htau)]
  exact logb_two_one_add_mul_sq_le_iff (hlink_rate_coeff hlink)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (div_nonneg hR (sub_pos.mpr htau).le)

/-- BS-side Element Splitting energy-outage event equivalence: `Q_ES ≤ E_ES ↔ N₁ ≤ w₅`. -/
theorem esEnergyHarvested_le_esEnergyReq_iff_bs {link : ZeRISLink}
    (hlink : AdmissibleLink link) {N1 N2 : ℕ} (hN : N1 + N2 = link.N)
    {h1 : Fin link.N → ℂ} (hh1 : ∀ i, ‖h1 i‖ = 1) :
    esEnergyHarvested link N1 h1 ≤ esEnergyReq link N2 ↔
      (N1 : ℝ) ≤ esHarvestThresh link N2 := by
  rw [esEnergyHarvested_eq_sum, esEnergyReq_def, esHarvestThresh_def,
    show (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1), ‖h1 i‖) = (N1 : ℝ) by
      rw [filter_lt_eq_map_emb (by omega : N1 ≤ link.N), Finset.sum_map]; simp [hh1]]
  simpa only [mul_assoc] using eh_le_iff hlink.T_pos (hlink_eh_coeff hlink) (Nat.cast_nonneg _)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlink.Pe_nonneg) hlink.Pcirc_nonneg)

/-- Element Splitting data-rate outage equivalence for arbitrary positive bandwidth `B`:
`R_ES ≤ R_thr ↔ ∑_{i ≥ N₁} ‖h₁ᵢ‖ ‖h₂ᵢ‖ ≤ w₆(R_thr / B)`. -/
theorem esRate_le_iff_of_pos {link : ZeRISLink} (hlink : AdmissibleLink link) {B : ℝ}
    (hB : 0 < B) (N1 : ℕ) {Rthr : ℝ} (hR : 0 ≤ Rthr) (h1 h2 : Fin link.N → ℂ) :
    esRate link B N1 h1 h2 ≤ Rthr ↔
      (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1), ‖h1 i‖ * ‖h2 i‖) ≤
        esRateThresh link (Rthr / B) := by
  rw [esRate_eq_logb_sum, esRateThresh_def, ← le_div_iff₀' hB]
  exact logb_two_one_add_mul_sq_le_iff (hlink_rate_coeff hlink)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (div_nonneg hR hB.le)

/-- Element Splitting data-rate outage equivalence at normalized bandwidth `B = 1` (bit/s/Hz):
`R_ES(B = 1) ≤ R_thr ↔ ∑_{i ≥ N₁} ‖h₁ᵢ‖ ‖h₂ᵢ‖ ≤ w₆`. -/
theorem esRate_le_iff {link : ZeRISLink} (hlink : AdmissibleLink link) (N1 : ℕ)
    {Rthr : ℝ} (hR : 0 ≤ Rthr) (h1 h2 : Fin link.N → ℂ) :
    esRate link 1 N1 h1 h2 ≤ Rthr ↔
      (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1), ‖h1 i‖ * ‖h2 i‖) ≤
        esRateThresh link Rthr := by
  simpa only [div_one] using esRate_le_iff_of_pos hlink one_pos N1 hR h1 h2

/-- UE-side Power Splitting energy-outage event equivalence under constant LoS phase
`arg(h₂ᵢ) = theta2`: `Q_PS ≤ E_PS ↔ ∑ i, ‖h₁ᵢ‖ ≤ w₁`. -/
theorem psEnergyHarvested_le_psEnergyReq_iff_ue {link : ZeRISLink}
    (hlink : AdmissibleLink link) {rho : ℝ} (hrho : 0 < rho)
    {h1 h2 : Fin link.N → ℂ} {theta2 : ℝ} (harg2 : ∀ i, Complex.arg (h2 i) = theta2) :
    psEnergyHarvested link rho h1 h2 ≤ psEnergyReq link ↔
      ∑ i : Fin link.N, ‖h1 i‖ ≤ psHarvestThresh link rho := by
  rw [psEnergyHarvested_def, psEnergyReq_def, psHarvestThresh_def]
  have hsum :
      ‖∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg (h2 i) : ℝ) : ℂ) * Complex.I)‖ =
      ∑ i : Fin link.N, ‖h1 i‖ := by
    have hfac :
        (∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
          Complex.exp (((Complex.arg (h2 i) : ℝ) : ℂ) * Complex.I)) =
        ((∑ i : Fin link.N, ‖h1 i‖ : ℝ) : ℂ) * Complex.exp ((theta2 : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [harg2 i]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (h1 i))]
  rw [hsum]
  have hc : 0 < rho * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos hrho (hlink_eh_coeff hlink)
  simpa only [mul_assoc] using eh_le_iff hlink.T_pos hc
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (h1 i))
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlink.Pe_nonneg) hlink.Pcirc_nonneg)

/-- UE-side Time Switching energy-outage event equivalence: `Q_TS ≤ E_TS ↔ ∑ i, ‖h₁ᵢ‖ ≤ w₃`. -/
theorem tsEnergyHarvested_le_tsEnergyReq_iff_ue {link : ZeRISLink}
    (hlink : AdmissibleLink link) {tau : ℝ} (htau0 : 0 < tau) (htau1 : tau ≤ 1)
    (h1 : Fin link.N → ℂ) :
    tsEnergyHarvested link tau h1 ≤ tsEnergyReq link tau ↔
      ∑ i : Fin link.N, ‖h1 i‖ ≤ tsHarvestThresh link tau := by
  rw [tsEnergyHarvested_eq_sum, tsEnergyReq_def, tsHarvestThresh_def]
  have hc : 0 < tau * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos htau0 (hlink_eh_coeff hlink)
  simpa only [mul_assoc] using eh_le_iff hlink.T_pos hc
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (h1 i))
    (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr htau1) (Nat.cast_nonneg _))
      hlink.Pe_nonneg) hlink.Pcirc_nonneg)

/-- UE-side Element Splitting energy-outage event equivalence:
`Q_ES ≤ E_ES ↔ ∑_{i < N₁} ‖h₁ᵢ‖ ≤ w₅`. -/
theorem esEnergyHarvested_le_esEnergyReq_iff_ue {link : ZeRISLink}
    (hlink : AdmissibleLink link) (N1 N2 : ℕ) (h1 : Fin link.N → ℂ) :
    esEnergyHarvested link N1 h1 ≤ esEnergyReq link N2 ↔
      (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1), ‖h1 i‖) ≤
        esHarvestThresh link N2 := by
  rw [esEnergyHarvested_eq_sum, esEnergyReq_def, esHarvestThresh_def]
  simpa only [mul_assoc] using eh_le_iff hlink.T_pos (hlink_eh_coeff hlink)
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (h1 i))
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlink.Pe_nonneg) hlink.Pcirc_nonneg)

/-! ### 2. Closed-Form Outage Approximations, Errata Variants, and Energy Efficiencies -/

/-- Closed-form analytical joint outage approximation for BS-side PS. -/
@[expose]
noncomputable def bsPSOutageApprox (link : ZeRISLink) (rho Rthr m Omega kappa : ℝ) : ℝ :=
  let K := riceFactorApprox m
  let f1 := foldedNormalCdfExpr (abdiPhasorMean link.N K kappa) (abdiPhasorVar link.N K kappa)
    (psHarvestThresh link rho)
  let f2 := TauCeti.regularizedGamma (nakagamiSumShape link.N m)
    (psRateThresh link rho Rthr / nakagamiSumScale m Omega)
  f1 + f2 - f1 * f2

/-- Definitional unfolding lemma for `bsPSOutageApprox`. -/
theorem bsPSOutageApprox_def (link : ZeRISLink) (rho Rthr m Omega kappa : ℝ) :
    bsPSOutageApprox link rho Rthr m Omega kappa =
      let K := riceFactorApprox m
      let f1 := foldedNormalCdfExpr (abdiPhasorMean link.N K kappa) (abdiPhasorVar link.N K kappa)
        (psHarvestThresh link rho)
      let f2 := TauCeti.regularizedGamma (nakagamiSumShape link.N m)
        (psRateThresh link rho Rthr / nakagamiSumScale m Omega)
      f1 + f2 - f1 * f2 :=
  rfl

/-- BS-side PS outage approximation variant using `abdiPhasorVarPaperEq21`. -/
@[expose]
noncomputable def bsPSOutagePaperEq21 (link : ZeRISLink) (rho Rthr m Omega kappa : ℝ) : ℝ :=
  let K := riceFactorApprox m
  let f1 := foldedNormalCdfExpr (abdiPhasorMean link.N K kappa)
    (abdiPhasorVarPaperEq21 link.N K kappa) (psHarvestThresh link rho)
  let f2 := TauCeti.regularizedGamma (nakagamiSumShape link.N m)
    (psRateThresh link rho Rthr / nakagamiSumScale m Omega)
  f1 + f2 - f1 * f2

/-- Gamma shape parameter variant `N (Γ(m + 1/2) / m)² / (m - (Γ(m + 1/2) / m)²)`. -/
@[expose]
noncomputable def nakagamiSumShapePaperEq18 (N : ℕ) (m : ℝ) : ℝ :=
  (N : ℝ) * (Real.Gamma (m + 1 / 2) / m) ^ 2 / (m - (Real.Gamma (m + 1 / 2) / m) ^ 2)

/-- BS-side PS outage approximation variant using `nakagamiSumShapePaperEq18` and
`abdiPhasorVarPaperEq21`. -/
@[expose]
noncomputable def bsPSOutagePaperEq17 (link : ZeRISLink) (rho Rthr m Omega kappa : ℝ) : ℝ :=
  let K := riceFactorApprox m
  let f1 := foldedNormalCdfExpr (abdiPhasorMean link.N K kappa)
    (abdiPhasorVarPaperEq21 link.N K kappa) (psHarvestThresh link rho)
  let f2 := TauCeti.regularizedGamma (nakagamiSumShapePaperEq18 link.N m)
    (psRateThresh link rho Rthr / nakagamiSumScale m Omega)
  f1 + f2 - f1 * f2

/-- Closed-form analytical joint outage approximation for BS-side TS. -/
@[expose]
noncomputable def bsTSOutageApprox (link : ZeRISLink) (tau Rthr m Omega : ℝ) : ℝ :=
  if (link.N : ℝ) ≤ tsHarvestThresh link tau then 1
  else TauCeti.regularizedGamma (nakagamiSumShape link.N m)
    (tsRateThresh link tau Rthr / nakagamiSumScale m Omega)

/-- Definitional unfolding lemma for `bsTSOutageApprox`. -/
theorem bsTSOutageApprox_def (link : ZeRISLink) (tau Rthr m Omega : ℝ) :
    bsTSOutageApprox link tau Rthr m Omega =
      if (link.N : ℝ) ≤ tsHarvestThresh link tau then 1
      else TauCeti.regularizedGamma (nakagamiSumShape link.N m)
        (tsRateThresh link tau Rthr / nakagamiSumScale m Omega) :=
  rfl

/-- BS-side TS outage approximation variant using strict inequality `N < w₃`. -/
@[expose]
noncomputable def bsTSOutagePaperEq25 (link : ZeRISLink) (tau Rthr m Omega : ℝ) : ℝ :=
  if (link.N : ℝ) < tsHarvestThresh link tau then 1
  else TauCeti.regularizedGamma (nakagamiSumShape link.N m)
    (tsRateThresh link tau Rthr / nakagamiSumScale m Omega)

/-- Closed-form analytical joint outage approximation for BS-side ES. -/
@[expose]
noncomputable def bsESOutageApprox (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) : ℝ :=
  if (N1 : ℝ) ≤ esHarvestThresh link N2 then 1
  else nakagamiCdfExpr (esShape N2 m Omega) (esSecondMoment N2 m Omega) (esRateThresh link Rthr)

/-- Definitional unfolding lemma for `bsESOutageApprox`. -/
theorem bsESOutageApprox_def (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) :
    bsESOutageApprox link N1 N2 Rthr m Omega =
      if (N1 : ℝ) ≤ esHarvestThresh link N2 then 1
      else nakagamiCdfExpr (esShape N2 m Omega) (esSecondMoment N2 m Omega)
        (esRateThresh link Rthr) :=
  rfl

/-- BS-side ES outage approximation variant using strict inequality `N₁ < w₅`. -/
@[expose]
noncomputable def bsESOutagePaperEq28 (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) : ℝ :=
  if (N1 : ℝ) < esHarvestThresh link N2 then 1
  else nakagamiCdfExpr (esShape N2 m Omega) (esSecondMoment N2 m Omega) (esRateThresh link Rthr)

/-- Closed-form analytical joint outage approximation for UE-side PS. -/
@[expose]
noncomputable def uePSOutageApprox (link : ZeRISLink) (rho Rthr m Omega : ℝ) : ℝ :=
  TauCeti.regularizedGamma (nakagamiSumShape link.N m)
    (max (psHarvestThresh link rho) (psRateThresh link rho Rthr) / nakagamiSumScale m Omega)

/-- Definitional unfolding lemma for `uePSOutageApprox`. -/
theorem uePSOutageApprox_def (link : ZeRISLink) (rho Rthr m Omega : ℝ) :
    uePSOutageApprox link rho Rthr m Omega =
      TauCeti.regularizedGamma (nakagamiSumShape link.N m)
        (max (psHarvestThresh link rho) (psRateThresh link rho Rthr) /
          nakagamiSumScale m Omega) :=
  rfl

/-- Closed-form analytical joint outage approximation for UE-side TS. -/
@[expose]
noncomputable def ueTSOutageApprox (link : ZeRISLink) (tau Rthr m Omega : ℝ) : ℝ :=
  TauCeti.regularizedGamma (nakagamiSumShape link.N m)
    (max (tsHarvestThresh link tau) (tsRateThresh link tau Rthr) / nakagamiSumScale m Omega)

/-- Definitional unfolding lemma for `ueTSOutageApprox`. -/
theorem ueTSOutageApprox_def (link : ZeRISLink) (tau Rthr m Omega : ℝ) :
    ueTSOutageApprox link tau Rthr m Omega =
      TauCeti.regularizedGamma (nakagamiSumShape link.N m)
        (max (tsHarvestThresh link tau) (tsRateThresh link tau Rthr) /
          nakagamiSumScale m Omega) :=
  rfl

/-- Closed-form analytical joint outage approximation for UE-side ES. -/
@[expose]
noncomputable def ueESOutageApprox (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) : ℝ :=
  let f1 := nakagamiCdfExpr (esShape N1 m Omega) (esSecondMoment N1 m Omega)
    (esHarvestThresh link N2)
  let f2 := nakagamiCdfExpr (esShape N2 m Omega) (esSecondMoment N2 m Omega)
    (esRateThresh link Rthr)
  f1 + f2 - f1 * f2

/-- Definitional unfolding lemma for `ueESOutageApprox`. -/
theorem ueESOutageApprox_def (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) :
    ueESOutageApprox link N1 N2 Rthr m Omega =
      let f1 := nakagamiCdfExpr (esShape N1 m Omega) (esSecondMoment N1 m Omega)
        (esHarvestThresh link N2)
      let f2 := nakagamiCdfExpr (esShape N2 m Omega) (esSecondMoment N2 m Omega)
        (esRateThresh link Rthr)
      f1 + f2 - f1 * f2 :=
  rfl

/-- Nonnegativity of `bsPSOutageApprox`. -/
theorem bsPSOutageApprox_nonneg (link : ZeRISLink) (rho Rthr m Omega kappa : ℝ) :
    0 ≤ bsPSOutageApprox link rho Rthr m Omega kappa :=
  union_prob_nonneg (foldedNormalCdfExpr_nonneg (psHarvestThresh_nonneg link rho))
    (TauCeti.regularizedGamma_nonneg _ _) (TauCeti.regularizedGamma_le_one _ _)

/-- Upper bound `bsPSOutageApprox ≤ 1`. -/
theorem bsPSOutageApprox_le_one (link : ZeRISLink) (rho Rthr m Omega kappa : ℝ) :
    bsPSOutageApprox link rho Rthr m Omega kappa ≤ 1 :=
  union_prob_le_one (foldedNormalCdfExpr_le_one _ _ _) (TauCeti.regularizedGamma_le_one _ _)

/-- Nonnegativity of `bsTSOutageApprox`. -/
theorem bsTSOutageApprox_nonneg (link : ZeRISLink) (tau Rthr m Omega : ℝ) :
    0 ≤ bsTSOutageApprox link tau Rthr m Omega := by
  rw [bsTSOutageApprox_def]; split_ifs <;> simp [TauCeti.regularizedGamma_nonneg]

/-- Upper bound `bsTSOutageApprox ≤ 1`. -/
theorem bsTSOutageApprox_le_one (link : ZeRISLink) (tau Rthr m Omega : ℝ) :
    bsTSOutageApprox link tau Rthr m Omega ≤ 1 := by
  rw [bsTSOutageApprox_def]; split_ifs <;> simp [TauCeti.regularizedGamma_le_one]

/-- Nonnegativity of `bsESOutageApprox`. -/
theorem bsESOutageApprox_nonneg (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) :
    0 ≤ bsESOutageApprox link N1 N2 Rthr m Omega := by
  rw [bsESOutageApprox_def, nakagamiCdfExpr_def]
  split_ifs <;> simp [TauCeti.regularizedGamma_nonneg]

/-- Upper bound `bsESOutageApprox ≤ 1`. -/
theorem bsESOutageApprox_le_one (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) :
    bsESOutageApprox link N1 N2 Rthr m Omega ≤ 1 := by
  rw [bsESOutageApprox_def, nakagamiCdfExpr_def]
  split_ifs <;> simp [TauCeti.regularizedGamma_le_one]

/-- Nonnegativity of `uePSOutageApprox`. -/
theorem uePSOutageApprox_nonneg (link : ZeRISLink) (rho Rthr m Omega : ℝ) :
    0 ≤ uePSOutageApprox link rho Rthr m Omega := TauCeti.regularizedGamma_nonneg _ _

/-- Upper bound `uePSOutageApprox ≤ 1`. -/
theorem uePSOutageApprox_le_one (link : ZeRISLink) (rho Rthr m Omega : ℝ) :
    uePSOutageApprox link rho Rthr m Omega ≤ 1 := TauCeti.regularizedGamma_le_one _ _

/-- Nonnegativity of `ueTSOutageApprox`. -/
theorem ueTSOutageApprox_nonneg (link : ZeRISLink) (tau Rthr m Omega : ℝ) :
    0 ≤ ueTSOutageApprox link tau Rthr m Omega := TauCeti.regularizedGamma_nonneg _ _

/-- Upper bound `ueTSOutageApprox ≤ 1`. -/
theorem ueTSOutageApprox_le_one (link : ZeRISLink) (tau Rthr m Omega : ℝ) :
    ueTSOutageApprox link tau Rthr m Omega ≤ 1 := TauCeti.regularizedGamma_le_one _ _

/-- Nonnegativity of `ueESOutageApprox`. -/
theorem ueESOutageApprox_nonneg (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) :
    0 ≤ ueESOutageApprox link N1 N2 Rthr m Omega :=
  union_prob_nonneg (TauCeti.regularizedGamma_nonneg _ _)
    (TauCeti.regularizedGamma_nonneg _ _) (TauCeti.regularizedGamma_le_one _ _)

/-- Upper bound `ueESOutageApprox ≤ 1`. -/
theorem ueESOutageApprox_le_one (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) :
    ueESOutageApprox link N1 N2 Rthr m Omega ≤ 1 :=
  union_prob_le_one (TauCeti.regularizedGamma_le_one _ _) (TauCeti.regularizedGamma_le_one _ _)

/-! ### Formalization Notes Comparison Theorems -/

private lemma regularizedGamma_strictAnti_left {a1 a2 x : ℝ} (ha1 : 0 < a1) (ha : a1 < a2)
    (hx : 0 < x) :
    TauCeti.regularizedGamma a2 x < TauCeti.regularizedGamma a1 x := by
  have ha2 : 0 < a2 := ha1.trans ha
  have hG1 : 0 < Real.Gamma a1 := Real.Gamma_pos_of_pos ha1
  have hG2 : 0 < Real.Gamma a2 := Real.Gamma_pos_of_pos ha2
  have hg1_pos : 0 < TauCeti.lowerIncompleteGamma a1 x := by
    have hr := TauCeti.regularizedGamma_pos ha1 hx
    rw [TauCeti.regularizedGamma_eq_div] at hr
    exact (div_pos_iff_of_pos_right hG1).mp hr
  have hg1_lt : TauCeti.lowerIncompleteGamma a1 x < Real.Gamma a1 := by
    have hr := TauCeti.regularizedGamma_lt_one a1 x
    rw [TauCeti.regularizedGamma_eq_div] at hr
    exact (div_lt_one hG1).mp hr
  have hI1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a1 - 1) * Real.exp (-t))
      MeasureTheory.volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x
  have hI2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a2 - 1) * Real.exp (-t))
      MeasureTheory.volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x
  have hI1_on : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ (a1 - 1) * Real.exp (-t)) (Set.Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp hI1
  have hI2_on : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ (a2 - 1) * Real.exp (-t)) (Set.Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp hI2
  have hdiff_int : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
        t ^ (a2 - 1) * Real.exp (-t)) (Set.Ioc 0 x) :=
    (hI1_on.const_mul _).sub hI2_on
  have hdiff_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) x,
      0 ≤ x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
        t ^ (a2 - 1) * Real.exp (-t) := by
    intro t ht
    have hpow : t ^ (a2 - 1) = t ^ (a2 - a1) * t ^ (a1 - 1) := by
      rw [← Real.rpow_add ht.1]; ring_nf
    have hle : t ^ (a2 - a1) ≤ x ^ (a2 - a1) :=
      Real.rpow_le_rpow ht.1.le ht.2 (sub_pos.mpr ha).le
    have hfac : 0 ≤ t ^ (a1 - 1) * Real.exp (-t) :=
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le
    rw [hpow]
    nlinarith
  set c : ℝ := (x ^ (a2 - a1) - (x / 2) ^ (a2 - a1)) *
      (min ((x / 4) ^ (a1 - 1)) ((x / 2) ^ (a1 - 1)) * Real.exp (-(x / 2)))
  have hc_pos : 0 < c := by
    have h1 : (x / 2) ^ (a2 - a1) < x ^ (a2 - a1) :=
      Real.rpow_lt_rpow (by positivity) (by linarith) (sub_pos.mpr ha)
    have h2 : 0 < min ((x / 4) ^ (a1 - 1)) ((x / 2) ^ (a1 - 1)) :=
      lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
    exact mul_pos (sub_pos.mpr h1) (mul_pos h2 (Real.exp_pos _))
  have hsub_le : ∀ t ∈ Set.Ioc (x / 4) (x / 2),
      c ≤ x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
        t ^ (a2 - 1) * Real.exp (-t) := by
    intro t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht.1
    have hpow : t ^ (a2 - 1) = t ^ (a2 - a1) * t ^ (a1 - 1) := by
      rw [← Real.rpow_add ht0]; ring_nf
    have h1 : x ^ (a2 - a1) - (x / 2) ^ (a2 - a1) ≤ x ^ (a2 - a1) - t ^ (a2 - a1) :=
      sub_le_sub_left (Real.rpow_le_rpow ht0.le ht.2 (sub_pos.mpr ha).le) _
    have hexp : Real.exp (-(x / 2)) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by linarith [ht.2])
    have hrp : min ((x / 4) ^ (a1 - 1)) ((x / 2) ^ (a1 - 1)) ≤ t ^ (a1 - 1) := by
      rcases le_or_gt 0 (a1 - 1) with h_nn | h_neg
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by positivity) ht.1.le h_nn)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos ht0 ht.2 h_neg.le)
    have hfac : min ((x / 4) ^ (a1 - 1)) ((x / 2) ^ (a1 - 1)) * Real.exp (-(x / 2)) ≤
        t ^ (a1 - 1) * Real.exp (-t) :=
      mul_le_mul hrp hexp (by positivity) (by positivity)
    rw [hpow, show x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
        t ^ (a2 - a1) * t ^ (a1 - 1) * Real.exp (-t) =
        (x ^ (a2 - a1) - t ^ (a2 - a1)) * (t ^ (a1 - 1) * Real.exp (-t)) by ring]
    exact mul_le_mul h1 hfac (by positivity) (sub_nonneg.mpr
      (Real.rpow_le_rpow ht0.le (by linarith [ht.2]) (sub_pos.mpr ha).le))
  have hsub_subset : Set.Ioc (x / 4) (x / 2) ⊆ Set.Ioc 0 x := fun t ht ↦
    ⟨lt_trans (by positivity) ht.1, ht.2.trans (by linarith)⟩
  have hsub_int : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
        t ^ (a2 - 1) * Real.exp (-t)) (Set.Ioc (x / 4) (x / 2)) :=
    hdiff_int.mono_set hsub_subset
  have hpos_sub : 0 < ∫ t in Set.Ioc (x / 4) (x / 2),
      (x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
        t ^ (a2 - 1) * Real.exp (-t)) := by
    have hconst : ∫ _t in Set.Ioc (x / 4) (x / 2), c = (x / 2 - x / 4) * c := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    have hmono : ∫ _t in Set.Ioc (x / 4) (x / 2), c ≤
        ∫ t in Set.Ioc (x / 4) (x / 2),
          (x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
            t ^ (a2 - 1) * Real.exp (-t)) :=
      MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const (hs := by simp))
        hsub_int measurableSet_Ioc hsub_le
    have hc_mul : 0 < (x / 2 - x / 4) * c := mul_pos (by linarith) hc_pos
    linarith
  have hpos_all : 0 < ∫ t in Set.Ioc 0 x,
      (x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
        t ^ (a2 - 1) * Real.exp (-t)) := by
    have hset : ∫ t in Set.Ioc (x / 4) (x / 2),
        (x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
          t ^ (a2 - 1) * Real.exp (-t)) ≤
        ∫ t in Set.Ioc 0 x,
          (x ^ (a2 - a1) * (t ^ (a1 - 1) * Real.exp (-t)) -
            t ^ (a2 - 1) * Real.exp (-t)) :=
      MeasureTheory.setIntegral_mono_set hdiff_int
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc hdiff_nonneg)
        (Filter.Eventually.of_forall hsub_subset)
    linarith
  have hlow_lt : TauCeti.lowerIncompleteGamma a2 x <
      x ^ (a2 - a1) * TauCeti.lowerIncompleteGamma a1 x := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le,
      TauCeti.lowerIncompleteGamma_eq_integral hx.le,
      intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    rw [MeasureTheory.integral_sub (hI1_on.const_mul _) hI2_on,
      MeasureTheory.integral_const_mul] at hpos_all
    linarith
  have htail_le_y : ∀ y : ℝ, x ≤ y →
      x ^ (a2 - a1) * (TauCeti.lowerIncompleteGamma a1 y - TauCeti.lowerIncompleteGamma a1 x) ≤
        TauCeti.lowerIncompleteGamma a2 y - TauCeti.lowerIncompleteGamma a2 x := by
    intro y hxy
    have hy0 : 0 ≤ y := hx.le.trans hxy
    have hI1y : IntervalIntegrable (fun t : ℝ ↦ t ^ (a1 - 1) * Real.exp (-t))
        MeasureTheory.volume x y :=
      TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) x y
    have hI2y : IntervalIntegrable (fun t : ℝ ↦ t ^ (a2 - 1) * Real.exp (-t))
        MeasureTheory.volume x y :=
      TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) x y
    have hsplit1 : TauCeti.lowerIncompleteGamma a1 y - TauCeti.lowerIncompleteGamma a1 x =
        ∫ t in x..y, t ^ (a1 - 1) * Real.exp (-t) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral hy0,
        TauCeti.lowerIncompleteGamma_eq_integral hx.le,
        ← intervalIntegral.integral_add_adjacent_intervals hI1 hI1y]
      ring
    have hsplit2 : TauCeti.lowerIncompleteGamma a2 y - TauCeti.lowerIncompleteGamma a2 x =
        ∫ t in x..y, t ^ (a2 - 1) * Real.exp (-t) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral hy0,
        TauCeti.lowerIncompleteGamma_eq_integral hx.le,
        ← intervalIntegral.integral_add_adjacent_intervals hI2 hI2y]
      ring
    rw [hsplit1, hsplit2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxy (hI1y.const_mul _) hI2y fun t ht ↦ ?_
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    have hpow : t ^ (a2 - 1) = t ^ (a2 - a1) * t ^ (a1 - 1) := by
      rw [← Real.rpow_add ht0]; ring_nf
    have hle : x ^ (a2 - a1) ≤ t ^ (a2 - a1) :=
      Real.rpow_le_rpow hx.le ht.1 (sub_pos.mpr ha).le
    have hfac : 0 ≤ t ^ (a1 - 1) * Real.exp (-t) := by positivity
    rw [hpow]
    nlinarith
  have htail_le :
      x ^ (a2 - a1) * (Real.Gamma a1 - TauCeti.lowerIncompleteGamma a1 x) ≤
        Real.Gamma a2 - TauCeti.lowerIncompleteGamma a2 x := by
    have hL : Filter.Tendsto
        (fun y : ℝ ↦ x ^ (a2 - a1) *
          (TauCeti.lowerIncompleteGamma a1 y - TauCeti.lowerIncompleteGamma a1 x))
        Filter.atTop
        (𝓝 (x ^ (a2 - a1) * (Real.Gamma a1 - TauCeti.lowerIncompleteGamma a1 x))) :=
      ((TauCeti.tendsto_lowerIncompleteGamma_atTop ha1).sub_const _).const_mul _
    have hR : Filter.Tendsto
        (fun y : ℝ ↦ TauCeti.lowerIncompleteGamma a2 y - TauCeti.lowerIncompleteGamma a2 x)
        Filter.atTop
        (𝓝 (Real.Gamma a2 - TauCeti.lowerIncompleteGamma a2 x)) :=
      (TauCeti.tendsto_lowerIncompleteGamma_atTop ha2).sub_const _
    exact le_of_tendsto_of_tendsto hL hR (Filter.eventually_atTop.mpr ⟨x, htail_le_y⟩)
  have h1 : TauCeti.lowerIncompleteGamma a2 x *
      (Real.Gamma a1 - TauCeti.lowerIncompleteGamma a1 x) <
      (x ^ (a2 - a1) * TauCeti.lowerIncompleteGamma a1 x) *
        (Real.Gamma a1 - TauCeti.lowerIncompleteGamma a1 x) :=
    mul_lt_mul_of_pos_right hlow_lt (sub_pos.mpr hg1_lt)
  have h2 : (x ^ (a2 - a1) * TauCeti.lowerIncompleteGamma a1 x) *
      (Real.Gamma a1 - TauCeti.lowerIncompleteGamma a1 x) ≤
      TauCeti.lowerIncompleteGamma a1 x *
        (Real.Gamma a2 - TauCeti.lowerIncompleteGamma a2 x) := by
    have hmul : (x ^ (a2 - a1) * TauCeti.lowerIncompleteGamma a1 x) *
        (Real.Gamma a1 - TauCeti.lowerIncompleteGamma a1 x) =
        TauCeti.lowerIncompleteGamma a1 x *
          (x ^ (a2 - a1) * (Real.Gamma a1 - TauCeti.lowerIncompleteGamma a1 x)) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left htail_le hg1_pos.le
  have hcross : TauCeti.lowerIncompleteGamma a2 x * Real.Gamma a1 <
      TauCeti.lowerIncompleteGamma a1 x * Real.Gamma a2 := by linarith
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.regularizedGamma_eq_div]
  exact (div_lt_div_iff₀ hG2 hG1).mpr hcross

/-- Under Rayleigh NLoS propagation (`m = 1`, `κ = 0`) and `R_thr = 0`, `bsPSOutagePaperEq21`
vanishes under Lean's `/ 0` totalization of `foldedNormalCdfExpr` at `σ² = 0` whenever `0 < w₁`,
whereas `bsPSOutageApprox` is strictly positive. See
`abdiPhasorVarPaperEq21_lt_abdiPhasorVar_rayleigh`, `tendsto_foldedNormalCdfExpr_zero_nhdsGT`, and
`bsPSOutagePaperEq21_lt_bsPSOutageApprox` for the non-totalized variance, `σ² → 0⁺` limit, and
positive-variance outage comparisons. -/
theorem bsPSOutagePaperEq21_lt_bsPSOutageApprox_rayleigh {link : ZeRISLink}
    (hlink : AdmissibleLink link) {rho Omega : ℝ} (hrho : 0 < rho)
    (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    bsPSOutagePaperEq21 link rho 0 1 Omega 0 <
      bsPSOutageApprox link rho 0 1 Omega 0 := by
  have hw1 : 0 < psHarvestThresh link rho := psHarvestThresh_pos hlink hrho hP
  have hsqrtN : 0 < √(link.N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hlink.N_pos)
  have hK : riceFactorApprox 1 = 0 := by rw [riceFactorApprox_def]; norm_num
  have hmean : abdiPhasorMean link.N 0 0 = 0 := by
    rw [abdiPhasorMean_def, abdiTrigMoment_def]; norm_num
  have hvar0 : abdiPhasorVarPaperEq21 link.N 0 0 = 0 := by
    rw [abdiPhasorVarPaperEq21_def, abdiTrigMoment_def]; norm_num
  have hvar1 : abdiPhasorVar link.N 0 0 = (link.N : ℝ) / 2 := by
    rw [abdiPhasorVar_def, abdiTrigMoment_def, abdiTrigMoment_def]; norm_num
  have hp : bsPSOutagePaperEq21 link rho 0 1 Omega 0 = 0 := by
    dsimp [bsPSOutagePaperEq21]
    rw [hK, hmean, hvar0, foldedNormalCdfExpr_def, psRateThresh_def]
    norm_num [TauCeti.Real.erf_neg]
  have ha : bsPSOutageApprox link rho 0 1 Omega 0 =
      TauCeti.Real.erf (psHarvestThresh link rho / √(link.N : ℝ)) := by
    dsimp [bsPSOutageApprox]
    rw [hK, hmean, hvar1, foldedNormalCdfExpr_def, psRateThresh_def]
    have h2N : 2 * ((link.N : ℝ) / 2) = (link.N : ℝ) := by ring
    simp [h2N]
  rw [hp, ha]
  exact TauCeti.Real.erf_pos (div_pos hw1 hsqrtN)

/-- Under Rayleigh NLoS propagation (`m = 1`, `κ = 0`), Proposition 1's printed variance
`abdiPhasorVarPaperEq21` evaluates to `0`, whereas the true folded-normal variance `abdiPhasorVar`
is strictly positive (`N / 2 > 0`). -/
theorem abdiPhasorVarPaperEq21_lt_abdiPhasorVar_rayleigh {N : ℕ} (hN : 0 < N) :
    abdiPhasorVarPaperEq21 N (riceFactorApprox 1) 0 = 0 ∧
      abdiPhasorVarPaperEq21 N (riceFactorApprox 1) 0 <
        abdiPhasorVar N (riceFactorApprox 1) 0 := by
  have hK : riceFactorApprox 1 = 0 := by rw [riceFactorApprox_def]; norm_num
  have hvar0 : abdiPhasorVarPaperEq21 N (riceFactorApprox 1) 0 = 0 := by
    rw [hK, abdiPhasorVarPaperEq21_def, abdiTrigMoment_def]; norm_num
  have hvar1 : 0 < abdiPhasorVar N (riceFactorApprox 1) 0 :=
    hK ▸ abdiPhasorVar_pos hN le_rfl le_rfl
  exact ⟨hvar0, by rw [hvar0]; exact hvar1⟩

/-- Under Rayleigh NLoS (`μ = 0`) and positive harvesting threshold (`0 < w₁`), Proposition 1's
folded-normal CDF expression `foldedNormalCdfExpr 0 s2 w₁` tends to `1` as the variance parameter
`s2 → 0⁺`, formally establishing the `σ² = 0` singularity limit. -/
theorem tendsto_foldedNormalCdfExpr_zero_nhdsGT {w1 : ℝ} (hw1 : 0 < w1) :
    Filter.Tendsto (fun s2 : ℝ ↦ foldedNormalCdfExpr 0 s2 w1) (𝓝[>] 0) (𝓝 1) := by
  have hsqrt0 : Filter.Tendsto (fun s2 : ℝ ↦ √(2 * s2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun s2 : ℝ ↦ √(2 * s2)) 0 :=
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsqrt : Filter.Tendsto (fun s2 : ℝ ↦ √(2 * s2)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsqrt0
      (eventually_nhdsWithin_of_forall fun s2 (hs2 : 0 < s2) ↦
        Real.sqrt_pos.mpr (mul_pos two_pos hs2))
  have hdiv : Filter.Tendsto (fun s2 : ℝ ↦ w1 / √(2 * s2)) (𝓝[>] 0) Filter.atTop := by
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hw1 (Filter.Tendsto.inv_tendsto_nhdsGT_zero hsqrt)
  have herf : Filter.Tendsto (fun s2 : ℝ ↦ TauCeti.Real.erf (w1 / √(2 * s2)))
      (𝓝[>] 0) (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp hdiv
  refine herf.congr fun s2 ↦ ?_
  rw [foldedNormalCdfExpr_def, add_zero, sub_zero]
  ring

/-- For `m ≥ 2` and `0 < κ`, `2 φ₁² > 1`, so both `abdiPhasorVar` and `abdiPhasorVarPaperEq21`
are strictly positive and `abdiPhasorVar < abdiPhasorVarPaperEq21`. -/
theorem abdiPhasorVar_lt_paperEq21_of_ge_two {N : ℕ} (hN : 0 < N) {m kappa : ℝ}
    (hm : 2 ≤ m) (hkappa : 0 < kappa) :
    0 < abdiPhasorVar N (riceFactorApprox m) kappa ∧
      abdiPhasorVar N (riceFactorApprox m) kappa <
        abdiPhasorVarPaperEq21 N (riceFactorApprox m) kappa := by
  have hm1 : 1 ≤ m := by linarith
  have hK : 0 ≤ riceFactorApprox m := riceFactorApprox_nonneg hm1
  have hvar_pos : 0 < abdiPhasorVar N (riceFactorApprox m) kappa :=
    abdiPhasorVar_pos hN hK hkappa.le
  have hfrac : √(1 / 2) ≤ riceFactorApprox m / (riceFactorApprox m + 1) := by
    rw [riceFactorApprox_div_add_one hm1]
    exact Real.sqrt_le_sqrt (by
      have hinv : m⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm
      linarith [show 1 / m = m⁻¹ from one_div m])
  have hI1 : 0 < Real.besselI ((1 : ℕ) : ℝ) kappa :=
    Real.besselI_pos (by norm_num) hkappa
  have hI0 : 0 < Real.besselI 0 kappa := Real.besselI_zero_left_pos kappa
  have hphi1_gt : √(1 / 2) < abdiTrigMoment (riceFactorApprox m) kappa 1 := by
    rw [abdiTrigMoment_def]
    have hterm : 0 < Real.besselI ((1 : ℕ) : ℝ) kappa /
        (Real.besselI 0 kappa * (riceFactorApprox m + 1)) := by
      positivity
    linarith
  have hsq : 1 < 2 * abdiTrigMoment (riceFactorApprox m) kappa 1 ^ 2 := by
    have h1 : (√(1 / 2)) ^ 2 < abdiTrigMoment (riceFactorApprox m) kappa 1 ^ 2 :=
      pow_lt_pow_left₀ hphi1_gt (Real.sqrt_nonneg _) (by norm_num)
    rw [Real.sq_sqrt (by norm_num)] at h1
    linarith
  have hsub : 0 < abdiPhasorVarPaperEq21 N (riceFactorApprox m) kappa -
      abdiPhasorVar N (riceFactorApprox m) kappa := by
    rw [abdiPhasorVarPaperEq21_sub_abdiPhasorVar]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    nlinarith
  exact ⟨hvar_pos, sub_pos.mp hsub⟩

/-- At any in-domain point with `m ≥ 2`, `0 < κ`, `0 < ρ < 1`, `0 ≤ R_thr`, `0 < Ω`, and
`abdiPhasorMean ≤ psHarvestThresh` (`μ ≤ w₁`), both variances are strictly positive and
`bsPSOutagePaperEq21 < bsPSOutageApprox`. -/
theorem bsPSOutagePaperEq21_lt_bsPSOutageApprox {link : ZeRISLink}
    (hlink : AdmissibleLink link) {rho Rthr m Omega kappa : ℝ}
    (hrho0 : 0 < rho) (hrho1 : rho < 1) (hR : 0 ≤ Rthr)
    (hm : 2 ≤ m) (hOmega : 0 < Omega) (hkappa : 0 < kappa)
    (hw1 : abdiPhasorMean link.N (riceFactorApprox m) kappa ≤ psHarvestThresh link rho) :
    bsPSOutagePaperEq21 link rho Rthr m Omega kappa <
      bsPSOutageApprox link rho Rthr m Omega kappa := by
  set K : ℝ := riceFactorApprox m
  set mu : ℝ := abdiPhasorMean link.N K kappa
  set varTrue : ℝ := abdiPhasorVar link.N K kappa
  set varPaper : ℝ := abdiPhasorVarPaperEq21 link.N K kappa
  set w1 : ℝ := psHarvestThresh link rho
  have hm1 : 1 ≤ m := by linarith
  have hK : 0 ≤ K := riceFactorApprox_nonneg hm1
  have hvar := abdiPhasorVar_lt_paperEq21_of_ge_two hlink.N_pos hm hkappa
  have hvarTrue_pos : 0 < varTrue := hvar.1
  have hvar_lt : varTrue < varPaper := hvar.2
  have hvarPaper_pos : 0 < varPaper := hvarTrue_pos.trans hvar_lt
  have hs_lt : √(2 * varTrue) < √(2 * varPaper) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hs_true_pos : 0 < √(2 * varTrue) := Real.sqrt_pos.mpr (by positivity)
  have hs_paper_pos : 0 < √(2 * varPaper) := Real.sqrt_pos.mpr (by positivity)
  have hphi1_pos : 0 < abdiTrigMoment K kappa 1 := by
    have hI1 : 0 < Real.besselI ((1 : ℕ) : ℝ) kappa := Real.besselI_pos (by norm_num) hkappa
    have hI0 : 0 < Real.besselI 0 kappa := Real.besselI_zero_left_pos kappa
    rw [abdiTrigMoment_def]
    positivity
  have hmu_pos : 0 < mu := mul_pos (Nat.cast_pos.mpr hlink.N_pos) hphi1_pos
  have hplus_pos : 0 < w1 + mu := by linarith
  have hminus_nn : 0 ≤ w1 - mu := sub_nonneg.mpr hw1
  have harg1 : (w1 + mu) / √(2 * varPaper) < (w1 + mu) / √(2 * varTrue) :=
    div_lt_div_of_pos_left hplus_pos hs_true_pos hs_lt
  have harg2 : (w1 - mu) / √(2 * varPaper) ≤ (w1 - mu) / √(2 * varTrue) := by
    rcases eq_or_lt_of_le hminus_nn with h0 | hpos
    · rw [← h0, zero_div, zero_div]
    · exact (div_lt_div_of_pos_left hpos hs_true_pos hs_lt).le
  have hf1_lt : foldedNormalCdfExpr mu varPaper w1 < foldedNormalCdfExpr mu varTrue w1 := by
    rw [foldedNormalCdfExpr_def, foldedNormalCdfExpr_def]
    have he1 : TauCeti.Real.erf ((w1 + mu) / √(2 * varPaper)) <
        TauCeti.Real.erf ((w1 + mu) / √(2 * varTrue)) :=
      TauCeti.Real.strictMono_erf harg1
    have he2 : TauCeti.Real.erf ((w1 - mu) / √(2 * varPaper)) ≤
        TauCeti.Real.erf ((w1 - mu) / √(2 * varTrue)) :=
      TauCeti.Real.strictMono_erf.monotone harg2
    linarith
  have hrho_pos : 0 < rho * (1 - rho) := mul_pos hrho0 (sub_pos.mpr hrho1)
  have h2R : 0 ≤ (2 : ℝ) ^ Rthr - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hR)
  have hscale : 0 < nakagamiSumScale m Omega := nakagamiSumScale_pos (by linarith) hOmega
  set f2 : ℝ := TauCeti.regularizedGamma (nakagamiSumShape link.N m)
      (psRateThresh link rho Rthr / nakagamiSumScale m Omega)
  have hf2_lt : f2 < 1 := TauCeti.regularizedGamma_lt_one _ _
  dsimp [bsPSOutagePaperEq21, bsPSOutageApprox]
  change foldedNormalCdfExpr mu varPaper w1 + f2 - foldedNormalCdfExpr mu varPaper w1 * f2 <
      foldedNormalCdfExpr mu varTrue w1 + f2 - foldedNormalCdfExpr mu varTrue w1 * f2
  nlinarith [hrho_pos, h2R, hscale]

/-- Concrete Table I in-domain witness (`m = 2`, `κ = 3`, `ρ = 1 / 4`, `R_thr = 1`, `Ω = 1`) for
`bsPSOutagePaperEq21 < bsPSOutageApprox`. -/
theorem bsPSOutagePaperEq21_lt_bsPSOutageApprox_table1 :
    bsPSOutagePaperEq21 table1BSLink (1 / 4) 1 2 1 3 <
      bsPSOutageApprox table1BSLink (1 / 4) 1 2 1 3 := by
  refine bsPSOutagePaperEq21_lt_bsPSOutageApprox admissibleLink_table1BSLink (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hK : 0 ≤ riceFactorApprox 2 := riceFactorApprox_nonneg (by norm_num)
  have hmu_le : abdiPhasorMean table1BSLink.N (riceFactorApprox 2) 3 ≤ (table1BSLink.N : ℝ) := by
    rw [abdiPhasorMean_def]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abdiTrigMoment_le_one hK (by norm_num) 1)
  have hGt_lt : table1BSLink.Gt < (32 : ℝ) / 10 := by
    rw [table1BSLink_def]
    have h1 : (10 : ℝ) ^ ((4 : ℝ) / 10) ≤ (10 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (10 : ℝ) ^ ((1 : ℝ) / 2) < (32 : ℝ) / 10 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact h1.trans_lt h2
  have hl1_eq : table1BSLink.l1 = (10 : ℝ) ^ (-3 : ℤ) / 400 := by
    rw [table1BSLink_def, linkPathLoss_def]; norm_num
  have hden_pos : 0 < (1 / 4 : ℝ) * table1BSLink.zeta * table1BSLink.Pt * table1BSLink.Gt *
      table1BSLink.l1 := by
    have hz := admissibleLink_table1BSLink.zeta_pos
    have hPt := admissibleLink_table1BSLink.Pt_pos
    have hGt := admissibleLink_table1BSLink.Gt_pos
    have hl1 := admissibleLink_table1BSLink.l1_pos
    positivity
  have hden_lt : (1 / 4 : ℝ) * table1BSLink.zeta * table1BSLink.Pt * table1BSLink.Gt *
      table1BSLink.l1 < (65 : ℝ) / 100_000_000 := by
    have hz : table1BSLink.zeta = (65 : ℝ) / 100 := by rw [table1BSLink_def]
    have hPt : table1BSLink.Pt = (1 : ℝ) / 2 := by rw [table1BSLink_def]
    rw [hz, hPt, hl1_eq]
    nlinarith
  have hnum_eq : (table1BSLink.N : ℝ) * table1BSLink.Pe + table1BSLink.Pcirc =
      (5055 : ℝ) / 100_000 := by
    rw [table1BSLink_def]; norm_num
  have hN_le : (table1BSLink.N : ℝ) ≤ psHarvestThresh table1BSLink (1 / 4) := by
    rw [psHarvestThresh_def]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hden_pos, hnum_eq]
    have hN : (table1BSLink.N : ℝ) = 275 := by rw [table1BSLink_def]; norm_num
    rw [hN]
    nlinarith
  exact hmu_le.trans hN_le

/-- At `m = 1 / 2` with zero circuit/element power (`P_e = P_circ = 0`),
`nakagamiSumShapePaperEq18` is negative (`-(8 / 7) N < 0`), so under Lean's totalized
`regularizedGamma` (at nonpositive shape) and `Real.sqrt` (at `-1 / 4`), `bsPSOutagePaperEq17`
vanishes identically whereas `bsPSOutageApprox` is strictly positive for `0 < R_thr`.
See `nakagamiSumShapePaperEq18_neg_half`, `nakagamiSumShapePaperEq18_lt_nakagamiSumShape_two`, and
`bsPSOutageApprox_lt_bsPSOutagePaperEq17_two` for the non-totalized shape and `m = 2` outage
comparisons. -/
theorem bsPSOutagePaperEq17_lt_bsPSOutageApprox_half {link : ZeRISLink}
    (hlink : AdmissibleLink link) {rho Rthr Omega : ℝ} (hrho : rho < 1) (hR : 0 < Rthr)
    (hOmega : 0 < Omega) (hPe : link.Pe = 0) (hPcirc : link.Pcirc = 0) (kappa : ℝ) :
    bsPSOutagePaperEq17 link rho Rthr (1 / 2) Omega kappa <
      bsPSOutageApprox link rho Rthr (1 / 2) Omega kappa := by
  have hw1 : psHarvestThresh link rho = 0 := by simp [psHarvestThresh_def, hPe, hPcirc]
  have hfold : ∀ mu sigma2 : ℝ, foldedNormalCdfExpr mu sigma2 (psHarvestThresh link rho) = 0 := by
    intro mu sigma2
    rw [hw1, foldedNormalCdfExpr_def, zero_add, zero_sub, neg_div, TauCeti.Real.erf_neg,
      add_neg_cancel, zero_div]
  have hk_neg : nakagamiSumShapePaperEq18 link.N (1 / 2) ≤ 0 := by
    rw [nakagamiSumShapePaperEq18, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one,
      show (link.N : ℝ) * (1 / (1 / 2 : ℝ)) ^ 2 / (1 / 2 - (1 / (1 / 2 : ℝ)) ^ 2) =
        -(8 / 7) * link.N by ring]
    have hN : (0 : ℝ) < link.N := Nat.cast_pos.mpr hlink.N_pos
    linarith
  have hp : bsPSOutagePaperEq17 link rho Rthr (1 / 2) Omega kappa = 0 := by
    dsimp [bsPSOutagePaperEq17]
    rw [hfold, TauCeti.regularizedGamma_eq_zero_of_nonpos_left hk_neg]
    ring
  have ha : bsPSOutageApprox link rho Rthr (1 / 2) Omega kappa =
      TauCeti.regularizedGamma (nakagamiSumShape link.N (1 / 2))
        (psRateThresh link rho Rthr / nakagamiSumScale (1 / 2) Omega) := by
    dsimp [bsPSOutageApprox]; rw [hfold]; ring
  rw [hp, ha]
  exact TauCeti.regularizedGamma_pos (nakagamiSumShape_pos hlink.N_pos (by norm_num))
    (div_pos (psRateThresh_pos hlink hrho hR) (nakagamiSumScale_pos (by norm_num) hOmega))

/-- At `m = 1 / 2`, Proposition 1's printed formula `nakagamiSumShapePaperEq18` evaluates to
`-(8 / 7) N < 0` for any `0 < N`. -/
theorem nakagamiSumShapePaperEq18_neg_half {N : ℕ} (hN : 0 < N) :
    nakagamiSumShapePaperEq18 N (1 / 2) = -(8 / 7) * (N : ℝ) ∧
      nakagamiSumShapePaperEq18 N (1 / 2) < 0 := by
  have heq : nakagamiSumShapePaperEq18 N (1 / 2) = -(8 / 7) * (N : ℝ) := by
    rw [nakagamiSumShapePaperEq18, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one]
    ring
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨heq, by rw [heq]; linarith⟩

/-- At `m = 2`, Proposition 1's printed formula `nakagamiSumShapePaperEq18 N 2` is strictly
positive for any `0 < N`. -/
theorem nakagamiSumShapePaperEq18_pos_two {N : ℕ} (hN : 0 < N) :
    0 < nakagamiSumShapePaperEq18 N 2 := by
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hlt : (Real.Gamma (2 + 1 / 2) / Real.Gamma 2) ^ 2 < 2 :=
    gamma_add_half_div_gamma_sq_lt (by norm_num)
  rw [hG2, div_one] at hlt
  rw [nakagamiSumShapePaperEq18]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : 0 < (Real.Gamma (2 + 1 / 2) / 2) ^ 2 :=
    sq_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by norm_num))
  have hden : 0 < 2 - (Real.Gamma (2 + 1 / 2) / 2) ^ 2 := by nlinarith
  exact div_pos (mul_pos hN_pos hr) hden

/-- Strict shape comparison `nakagamiSumShapePaperEq18 N 2 < nakagamiSumShape N 2` at `m = 2`. -/
theorem nakagamiSumShapePaperEq18_lt_nakagamiSumShape_two {N : ℕ} (hN : 0 < N) :
    nakagamiSumShapePaperEq18 N 2 < nakagamiSumShape N 2 := by
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hr : 0 < (Real.Gamma (2 + 1 / 2)) ^ 2 :=
    sq_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num))
  have hlt : (Real.Gamma (2 + 1 / 2) / Real.Gamma 2) ^ 2 < 2 :=
    gamma_add_half_div_gamma_sq_lt (by norm_num)
  rw [hG2, div_one] at hlt
  rw [nakagamiSumShapePaperEq18, nakagamiSumShape_def, hG2, div_one]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 0 < 2 - (Real.Gamma (2 + 1 / 2)) ^ 2 := sub_pos.mpr hlt
  have h2 : 0 < 2 - (Real.Gamma (2 + 1 / 2) / 2) ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

/-- At `m = 2 ≥ 1` and `κ = 0`, where `abdiPhasorVarPaperEq21` and `abdiPhasorVar` coincide
and are strictly positive, and `0 < nakagamiSumShapePaperEq18 link.N 2 < nakagamiSumShape link.N 2`,
`bsPSOutageApprox` is strictly less than `bsPSOutagePaperEq17` for any admissible link with
`0 < ρ < 1`, `0 < R_thr`, and `0 < Ω`. -/
theorem bsPSOutageApprox_lt_bsPSOutagePaperEq17_two {link : ZeRISLink}
    (hlink : AdmissibleLink link) {rho Rthr Omega : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1)
    (hR : 0 < Rthr) (hOmega : 0 < Omega) :
    bsPSOutageApprox link rho Rthr 2 Omega 0 <
      bsPSOutagePaperEq17 link rho Rthr 2 Omega 0 := by
  set K : ℝ := riceFactorApprox 2
  have hden_pos : 0 < rho * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos hrho0 (hlink_eh_coeff hlink)
  have hK : 0 ≤ K := riceFactorApprox_nonneg (by norm_num)
  have hphi1 : abdiTrigMoment K 0 1 = √(1 / 2) := by
    rw [abdiTrigMoment_def]
    have hI1 : Real.besselI ((1 : ℕ) : ℝ) 0 = 0 := by simp [Real.besselI_zero]
    rw [hI1, zero_div, zero_add, riceFactorApprox_div_add_one (by norm_num)]
    norm_num
  have hvar_eq : abdiPhasorVarPaperEq21 link.N K 0 = abdiPhasorVar link.N K 0 := by
    rw [← sub_eq_zero, abdiPhasorVarPaperEq21_sub_abdiPhasorVar, hphi1, Real.sq_sqrt (by norm_num)]
    ring
  set f1 : ℝ := foldedNormalCdfExpr (abdiPhasorMean link.N K 0) (abdiPhasorVar link.N K 0)
      (psHarvestThresh link rho)
  have hf1_lt : f1 < 1 := by
    dsimp [f1]
    rw [foldedNormalCdfExpr_def]
    linarith [TauCeti.Real.erf_lt_one ((psHarvestThresh link rho + abdiPhasorMean link.N K 0) /
        √(2 * abdiPhasorVar link.N K 0)),
      TauCeti.Real.erf_lt_one ((psHarvestThresh link rho - abdiPhasorMean link.N K 0) /
        √(2 * abdiPhasorVar link.N K 0))]
  have hk_pos : 0 < nakagamiSumShapePaperEq18 link.N 2 :=
    nakagamiSumShapePaperEq18_pos_two hlink.N_pos
  have hk_lt : nakagamiSumShapePaperEq18 link.N 2 < nakagamiSumShape link.N 2 :=
    nakagamiSumShapePaperEq18_lt_nakagamiSumShape_two hlink.N_pos
  have hx_pos : 0 < psRateThresh link rho Rthr / nakagamiSumScale 2 Omega :=
    div_pos (psRateThresh_pos hlink hrho1 hR) (nakagamiSumScale_pos (by norm_num) hOmega)
  have hf2_lt :
      TauCeti.regularizedGamma (nakagamiSumShape link.N 2)
        (psRateThresh link rho Rthr / nakagamiSumScale 2 Omega) <
      TauCeti.regularizedGamma (nakagamiSumShapePaperEq18 link.N 2)
        (psRateThresh link rho Rthr / nakagamiSumScale 2 Omega) :=
    regularizedGamma_strictAnti_left hk_pos hk_lt hx_pos
  dsimp [bsPSOutageApprox, bsPSOutagePaperEq17]
  change f1 + TauCeti.regularizedGamma (nakagamiSumShape link.N 2)
        (psRateThresh link rho Rthr / nakagamiSumScale 2 Omega) -
      f1 * TauCeti.regularizedGamma (nakagamiSumShape link.N 2)
        (psRateThresh link rho Rthr / nakagamiSumScale 2 Omega) <
    foldedNormalCdfExpr (abdiPhasorMean link.N K 0) (abdiPhasorVarPaperEq21 link.N K 0)
        (psHarvestThresh link rho) +
      TauCeti.regularizedGamma (nakagamiSumShapePaperEq18 link.N 2)
        (psRateThresh link rho Rthr / nakagamiSumScale 2 Omega) -
      foldedNormalCdfExpr (abdiPhasorMean link.N K 0) (abdiPhasorVarPaperEq21 link.N K 0)
        (psHarvestThresh link rho) *
      TauCeti.regularizedGamma (nakagamiSumShapePaperEq18 link.N 2)
        (psRateThresh link rho Rthr / nakagamiSumScale 2 Omega)
  rw [hvar_eq]
  change f1 + _ - f1 * _ < f1 + _ - f1 * _
  nlinarith

/-- On the exact BS-side TS energy boundary `N = w₃`, `bsTSOutagePaperEq25` is strictly less
than `bsTSOutageApprox = 1`. -/
theorem bsTSOutagePaperEq25_lt_bsTSOutageApprox (link : ZeRISLink) (tau Rthr m Omega : ℝ)
    (hb : (link.N : ℝ) = tsHarvestThresh link tau) :
    bsTSOutagePaperEq25 link tau Rthr m Omega < bsTSOutageApprox link tau Rthr m Omega := by
  have hnot : ¬ (link.N : ℝ) < tsHarvestThresh link tau := by linarith
  rw [bsTSOutagePaperEq25, bsTSOutageApprox_def, ite_eq_right hnot, ite_eq_left (le_of_eq hb)]
  exact TauCeti.regularizedGamma_lt_one _ _

/-- On the exact BS-side ES energy boundary `N₁ = w₅`, `bsESOutagePaperEq28` is strictly less
than `bsESOutageApprox = 1`. -/
theorem bsESOutagePaperEq28_lt_bsESOutageApprox (link : ZeRISLink) (N1 N2 : ℕ)
    (Rthr m Omega : ℝ) (hb : (N1 : ℝ) = esHarvestThresh link N2) :
    bsESOutagePaperEq28 link N1 N2 Rthr m Omega < bsESOutageApprox link N1 N2 Rthr m Omega := by
  have hnot : ¬ (N1 : ℝ) < esHarvestThresh link N2 := by linarith
  rw [bsESOutagePaperEq28, bsESOutageApprox_def, ite_eq_right hnot, ite_eq_left (le_of_eq hb)]
  exact TauCeti.regularizedGamma_lt_one _ _

/-! ### Network Energy Efficiencies -/

/-- Network energy efficiency `ℰ_B^PS = (R_thr / P_t)(1 - P_B^PS)` for BS-side PS. -/
@[expose]
noncomputable def bsPSEnergyEff (link : ZeRISLink) (rho Rthr m Omega kappa : ℝ) : ℝ :=
  energyEfficiency link.Pt Rthr (bsPSOutageApprox link rho Rthr m Omega kappa)

/-- Definitional unfolding lemma for `bsPSEnergyEff`. -/
theorem bsPSEnergyEff_def (link : ZeRISLink) (rho Rthr m Omega kappa : ℝ) :
    bsPSEnergyEff link rho Rthr m Omega kappa =
      energyEfficiency link.Pt Rthr (bsPSOutageApprox link rho Rthr m Omega kappa) :=
  rfl

/-- Nonnegativity of `bsPSEnergyEff`. -/
theorem bsPSEnergyEff_nonneg {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (rho m Omega kappa : ℝ) : 0 ≤ bsPSEnergyEff link rho Rthr m Omega kappa :=
  energyEfficiency_nonneg hPt hR (bsPSOutageApprox_le_one link rho Rthr m Omega kappa)

/-- Upper bound `bsPSEnergyEff ≤ Rthr / link.Pt`. -/
theorem bsPSEnergyEff_le {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (rho m Omega kappa : ℝ) : bsPSEnergyEff link rho Rthr m Omega kappa ≤ Rthr / link.Pt :=
  energyEfficiency_le hPt hR (bsPSOutageApprox_nonneg link rho Rthr m Omega kappa)

/-- Network energy efficiency `ℰ_B^TS = (R_thr / P_t)(1 - P_B^TS)` for BS-side TS. -/
@[expose]
noncomputable def bsTSEnergyEff (link : ZeRISLink) (tau Rthr m Omega : ℝ) : ℝ :=
  energyEfficiency link.Pt Rthr (bsTSOutageApprox link tau Rthr m Omega)

/-- Definitional unfolding lemma for `bsTSEnergyEff`. -/
theorem bsTSEnergyEff_def (link : ZeRISLink) (tau Rthr m Omega : ℝ) :
    bsTSEnergyEff link tau Rthr m Omega =
      energyEfficiency link.Pt Rthr (bsTSOutageApprox link tau Rthr m Omega) :=
  rfl

/-- Nonnegativity of `bsTSEnergyEff`. -/
theorem bsTSEnergyEff_nonneg {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (tau m Omega : ℝ) : 0 ≤ bsTSEnergyEff link tau Rthr m Omega :=
  energyEfficiency_nonneg hPt hR (bsTSOutageApprox_le_one link tau Rthr m Omega)

/-- Upper bound `bsTSEnergyEff ≤ Rthr / link.Pt`. -/
theorem bsTSEnergyEff_le {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (tau m Omega : ℝ) : bsTSEnergyEff link tau Rthr m Omega ≤ Rthr / link.Pt :=
  energyEfficiency_le hPt hR (bsTSOutageApprox_nonneg link tau Rthr m Omega)

/-- Network energy efficiency `ℰ_B^ES = (R_thr / P_t)(1 - P_B^ES)` for BS-side ES. -/
@[expose]
noncomputable def bsESEnergyEff (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) : ℝ :=
  energyEfficiency link.Pt Rthr (bsESOutageApprox link N1 N2 Rthr m Omega)

/-- Definitional unfolding lemma for `bsESEnergyEff`. -/
theorem bsESEnergyEff_def (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) :
    bsESEnergyEff link N1 N2 Rthr m Omega =
      energyEfficiency link.Pt Rthr (bsESOutageApprox link N1 N2 Rthr m Omega) :=
  rfl

/-- Nonnegativity of `bsESEnergyEff`. -/
theorem bsESEnergyEff_nonneg {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (N1 N2 : ℕ) (m Omega : ℝ) : 0 ≤ bsESEnergyEff link N1 N2 Rthr m Omega :=
  energyEfficiency_nonneg hPt hR (bsESOutageApprox_le_one link N1 N2 Rthr m Omega)

/-- Upper bound `bsESEnergyEff ≤ Rthr / link.Pt`. -/
theorem bsESEnergyEff_le {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (N1 N2 : ℕ) (m Omega : ℝ) : bsESEnergyEff link N1 N2 Rthr m Omega ≤ Rthr / link.Pt :=
  energyEfficiency_le hPt hR (bsESOutageApprox_nonneg link N1 N2 Rthr m Omega)

/-- Network energy efficiency `ℰ_U^PS = (R_thr / P_t)(1 - P_U^PS)` for UE-side PS. -/
@[expose]
noncomputable def uePSEnergyEff (link : ZeRISLink) (rho Rthr m Omega : ℝ) : ℝ :=
  energyEfficiency link.Pt Rthr (uePSOutageApprox link rho Rthr m Omega)

/-- Definitional unfolding lemma for `uePSEnergyEff`. -/
theorem uePSEnergyEff_def (link : ZeRISLink) (rho Rthr m Omega : ℝ) :
    uePSEnergyEff link rho Rthr m Omega =
      energyEfficiency link.Pt Rthr (uePSOutageApprox link rho Rthr m Omega) :=
  rfl

/-- Nonnegativity of `uePSEnergyEff`. -/
theorem uePSEnergyEff_nonneg {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (rho m Omega : ℝ) : 0 ≤ uePSEnergyEff link rho Rthr m Omega :=
  energyEfficiency_nonneg hPt hR (uePSOutageApprox_le_one link rho Rthr m Omega)

/-- Upper bound `uePSEnergyEff ≤ Rthr / link.Pt`. -/
theorem uePSEnergyEff_le {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (rho m Omega : ℝ) : uePSEnergyEff link rho Rthr m Omega ≤ Rthr / link.Pt :=
  energyEfficiency_le hPt hR (uePSOutageApprox_nonneg link rho Rthr m Omega)

/-- Network energy efficiency `ℰ_U^TS = (R_thr / P_t)(1 - P_U^TS)` for UE-side TS. -/
@[expose]
noncomputable def ueTSEnergyEff (link : ZeRISLink) (tau Rthr m Omega : ℝ) : ℝ :=
  energyEfficiency link.Pt Rthr (ueTSOutageApprox link tau Rthr m Omega)

/-- Definitional unfolding lemma for `ueTSEnergyEff`. -/
theorem ueTSEnergyEff_def (link : ZeRISLink) (tau Rthr m Omega : ℝ) :
    ueTSEnergyEff link tau Rthr m Omega =
      energyEfficiency link.Pt Rthr (ueTSOutageApprox link tau Rthr m Omega) :=
  rfl

/-- Nonnegativity of `ueTSEnergyEff`. -/
theorem ueTSEnergyEff_nonneg {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (tau m Omega : ℝ) : 0 ≤ ueTSEnergyEff link tau Rthr m Omega :=
  energyEfficiency_nonneg hPt hR (ueTSOutageApprox_le_one link tau Rthr m Omega)

/-- Upper bound `ueTSEnergyEff ≤ Rthr / link.Pt`. -/
theorem ueTSEnergyEff_le {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (tau m Omega : ℝ) : ueTSEnergyEff link tau Rthr m Omega ≤ Rthr / link.Pt :=
  energyEfficiency_le hPt hR (ueTSOutageApprox_nonneg link tau Rthr m Omega)

/-- Network energy efficiency `ℰ_U^ES = (R_thr / P_t)(1 - P_U^ES)` for UE-side ES. -/
@[expose]
noncomputable def ueESEnergyEff (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) : ℝ :=
  energyEfficiency link.Pt Rthr (ueESOutageApprox link N1 N2 Rthr m Omega)

/-- Definitional unfolding lemma for `ueESEnergyEff`. -/
theorem ueESEnergyEff_def (link : ZeRISLink) (N1 N2 : ℕ) (Rthr m Omega : ℝ) :
    ueESEnergyEff link N1 N2 Rthr m Omega =
      energyEfficiency link.Pt Rthr (ueESOutageApprox link N1 N2 Rthr m Omega) :=
  rfl

/-- Nonnegativity of `ueESEnergyEff`. -/
theorem ueESEnergyEff_nonneg {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (N1 N2 : ℕ) (m Omega : ℝ) : 0 ≤ ueESEnergyEff link N1 N2 Rthr m Omega :=
  energyEfficiency_nonneg hPt hR (ueESOutageApprox_le_one link N1 N2 Rthr m Omega)

/-- Upper bound `ueESEnergyEff ≤ Rthr / link.Pt`. -/
theorem ueESEnergyEff_le {link : ZeRISLink} (hPt : 0 ≤ link.Pt) {Rthr : ℝ} (hR : 0 ≤ Rthr)
    (N1 N2 : ℕ) (m Omega : ℝ) : ueESEnergyEff link N1 N2 Rthr m Omega ≤ Rthr / link.Pt :=
  energyEfficiency_le hPt hR (ueESOutageApprox_nonneg link N1 N2 Rthr m Omega)

end Papers.arxiv_2305_07686
