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
public import Papers.arxiv_2305_07686.OutageApproximations

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2305_07686.DistributionTheory
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Zero-Energy Reconfigurable Intelligent Surfaces: Optimization and Deployment Asymmetry

This module formalizes Remarks 2–5 (monotonicity of outage thresholds and closed-form outage
approximations, optimal splitting parameters, and optimal absorbing element counts) together with
BS-side vs. UE-side deployment asymmetry and Section IV Table I parameter instantiations under
standard Lean axioms.

## Main declarations

- BS-side TS and ES monotonicity and optimality (Remarks 2–3): `tsHarvestThresh_strictAnti`,
  `tsRateThresh_strictMono`, `bsTSOutageApprox_strictMono_of_lt`, `bsTSOptTau`, `bsTSOptTau_def`,
  `bsTSOptTau_pos`, `bsTSOptTau_lt_one`, `tsHarvestThresh_bsTSOptTau`,
  `esHarvestThresh_strictMono`, `esRateThresh_strictMono`, `bsESOptN1`, `bsESOptN1_def`,
  `bsESOptN1_pos`, `bsESOptN1_lt_N`, `esHarvestThresh_bsESOptN1`, and `bsESOptN1_eq_paper_quad`.
- UE-side PS and TS monotonicity and optimality (Remarks 4–5): `psHarvestThresh_strictAnti`,
  `psRateThresh_strictMono`, `uePSOptRho`, `uePSOptRho_def`, `uePSOptRho_pos`,
  `uePSOptRho_lt_one`, `psThresh_eq_at_uePSOptRho`, `uePSOutageApprox_eq_min`,
  `ueTSTradeoffFn`, `ueTSTradeoffFn_def`, `ueTS_thresh_eq_iff`,
  `exists_unique_ueTSOptTau`, `ueTSOptTau`, `ueTSOptTau_spec`, `ueTSOptTau_eq`,
  `ueTSOutageApprox_eq_min`, `ueTSTradeoffFnPaperEq41`, `ueTSTradeoffFn_lt_paperEq41`,
  and `ueTSTradeoffFnPaperEq41_pos_at_table1UELink_opt`.
- BS-side vs. UE-side structural asymmetry and Section IV benchmarks: `ZeRISLink.swapPlacement`,
  `ZeRISLink.swapPlacement_def`, `ZeRISLink.swapPlacement_pathLoss`,
  `ZeRISLink.swapPlacement_snr`, `ZeRISLink.swapPlacement_gain`, `admissibleLink_swapPlacement`,
  `ZeRISLink.swapPlacement_swapPlacement`, `bsSide_ueSide_harvestThresh_asymmetry`,
  `table1BSLink_l2_lt_l1`, `table1BSLink_harvestThresh_asymmetry`,
  `bsSide_ueSide_tsOutage_asymmetry`, and `table1BSLink_tsOutage_asymmetry`.

## Source correspondence

- Section III.A, Remarks 2–3 (eqs. 27, 34): Optimal BS-side TS splitting factor `τ_B*` and
  optimal BS-side ES absorbing element count `N_{1,B}*`.
- Section III.B, Remarks 4–5 (eqs. 39, 42): Optimal UE-side PS factor `ρ_U*` and implicit fixed
  point equation for `τ_U*`.
- Section IV, Table I and deployment asymmetry: Non-symmetry of BS-side and UE-side zeRIS
  performance under hop-swapping (`d₁ ↔ d₂`, `ℓ₁ ↔ ℓ₂`).

## Formalization Notes

- Remark 5 (eq. 42) writes
  `τ - (ζ σ² + (N P_e + P_circ) G_r ℓ₂) / (N P_e + 2^{R_thr/(1-τ)} ζ σ²)` instead of
  `τ - (N P_e + P_circ) G_r ℓ₂ / (N P_e G_r ℓ₂ + ζ σ² (2^{R_thr/(1-τ)} - 1))` obtained from
  `w₃ = w₄`; `ueTSTradeoffFn_lt_paperEq41` and `ueTSTradeoffFnPaperEq41_pos_at_table1UELink_opt`
  establish the strict discrepancy and show that eq. (42) is strictly positive at the true
  `table1UELink` optimum `τ_U*`.
-/

public section

open Real Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2305_07686

/-! ### Private Algebraic and Topological Helpers -/

private lemma hlink_eh_coeff {link : ZeRISLink} (hlink : AdmissibleLink link) :
    0 < link.zeta * link.Pt * link.Gt * link.l1 :=
  mul_pos (mul_pos (mul_pos hlink.zeta_pos hlink.Pt_pos) hlink.Gt_pos) hlink.l1_pos

private lemma hlink_rate_coeff {link : ZeRISLink} (hlink : AdmissibleLink link) :
    0 < link.snr * link.gain * link.pathLoss :=
  mul_pos (mul_pos hlink.snr_pos hlink.gain_pos) hlink.pathLoss_pos

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(max b 0) ^ 2, fun x hx ↦ ?_⟩
  calc b ≤ max b 0 := le_max_left _ _
    _ = √((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ √x := Real.sqrt_le_sqrt hx

private lemma tendsto_inv_nhdsWithin_zero_atTop :
    Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero

/-! ### 1. BS-Side TS and ES Monotonicity and Optimality (Remarks 2–3) -/

/-- For an admissible link with `0 < N P_e + P_circ`, the TS harvesting threshold `w₃(τ)` is
strictly decreasing in `τ ∈ (0, 1]`. -/
theorem tsHarvestThresh_strictAnti {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    StrictAntiOn (tsHarvestThresh link) (Ioc 0 1) := by
  intro t1 ht1 t2 ht2 h12
  rw [tsHarvestThresh_def, tsHarvestThresh_def]
  have hc : 0 < link.zeta * link.Pt * link.Gt * link.l1 := hlink_eh_coeff hlink
  have hnum1 : 0 ≤ (1 - t1) * (link.N : ℝ) * link.Pe + link.Pcirc :=
    add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1.2) (Nat.cast_nonneg link.N))
      hlink.Pe_nonneg) hlink.Pcirc_nonneg
  have hnum2 : 0 ≤ (1 - t2) * (link.N : ℝ) * link.Pe + link.Pcirc :=
    add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht2.2) (Nat.cast_nonneg link.N))
      hlink.Pe_nonneg) hlink.Pcirc_nonneg
  have hnum_le : (1 - t2) * (link.N : ℝ) * link.Pe + link.Pcirc ≤
      (1 - t1) * (link.N : ℝ) * link.Pe + link.Pcirc := by
    have h1 : (1 - t2) * (link.N : ℝ) * link.Pe ≤ (1 - t1) * (link.N : ℝ) * link.Pe :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg link.N)) hlink.Pe_nonneg
    linarith
  have hnum_pos : 0 < (1 - t1) * (link.N : ℝ) * link.Pe + link.Pcirc := by
    rcases lt_or_eq_of_le hlink.Pcirc_nonneg with hPc | hPc
    · have h0 : 0 ≤ (1 - t1) * (link.N : ℝ) * link.Pe :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1.2) (Nat.cast_nonneg link.N)) hlink.Pe_nonneg
      linarith
    · rw [← hPc, add_zero] at hP ⊢
      have ht1_lt : t1 < 1 := lt_of_lt_of_le h12 ht2.2
      exact mul_pos (mul_pos (sub_pos.mpr ht1_lt) (Nat.cast_pos.mpr hlink.N_pos))
        (pos_of_mul_pos_right hP (Nat.cast_nonneg link.N))
  have hden1 : 0 < t1 * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos ht1.1 hc
  have hden2 : 0 < t2 * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos ht2.1 hc
  have hden_lt : t1 * link.zeta * link.Pt * link.Gt * link.l1 <
      t2 * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right h12 hc
  refine Real.sqrt_lt_sqrt (div_nonneg hnum2 hden2.le) ?_
  calc
    ((1 - t2) * (link.N : ℝ) * link.Pe + link.Pcirc) /
        (t2 * link.zeta * link.Pt * link.Gt * link.l1)
      ≤ ((1 - t1) * (link.N : ℝ) * link.Pe + link.Pcirc) /
          (t2 * link.zeta * link.Pt * link.Gt * link.l1) :=
        div_le_div_of_nonneg_right hnum_le hden2.le
    _ < ((1 - t1) * (link.N : ℝ) * link.Pe + link.Pcirc) /
          (t1 * link.zeta * link.Pt * link.Gt * link.l1) :=
        div_lt_div_of_pos_left hnum_pos hden1 hden_lt

/-- For an admissible link and `0 < R_thr`, the TS rate threshold `w₄(τ)` is strictly increasing
in `τ ∈ [0, 1)`. -/
theorem tsRateThresh_strictMono {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr : ℝ} (hR : 0 < Rthr) :
    StrictMonoOn (fun tau ↦ tsRateThresh link tau Rthr) (Ico 0 1) := by
  intro t1 ht1 t2 ht2 h12
  dsimp only
  rw [tsRateThresh_def, tsRateThresh_def]
  have hc : 0 < link.snr * link.gain * link.pathLoss := hlink_rate_coeff hlink
  have hexp : Rthr / (1 - t1) < Rthr / (1 - t2) :=
    div_lt_div_of_pos_left hR (sub_pos.mpr ht2.2) (by linarith)
  have hpow : (2 : ℝ) ^ (Rthr / (1 - t1)) < (2 : ℝ) ^ (Rthr / (1 - t2)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  have hnonneg : 0 ≤ ((2 : ℝ) ^ (Rthr / (1 - t1)) - 1) / (link.snr * link.gain * link.pathLoss) :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two
      (div_nonneg hR.le (sub_pos.mpr ht1.2).le))) hc.le
  exact Real.sqrt_lt_sqrt hnonneg (div_lt_div_of_pos_right (by linarith) hc)

/-- When `w₃(τ₁) < N` for `0 < τ₁ < τ₂ < 1`, `0 < R_thr`, and `0 < m`, `0 < Ω`, the closed-form
BS-side TS outage probability `bsTSOutageApprox` is strictly increasing from `τ₁` to `τ₂`. -/
theorem bsTSOutageApprox_strictMono_of_lt {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr m Omega tau1 tau2 : ℝ} (hR : 0 < Rthr) (hm : 0 < m) (hOmega : 0 < Omega)
    (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc)
    (htau1 : 0 < tau1) (h12 : tau1 < tau2) (htau2 : tau2 < 1)
    (hN1 : tsHarvestThresh link tau1 < (link.N : ℝ)) :
    bsTSOutageApprox link tau1 Rthr m Omega < bsTSOutageApprox link tau2 Rthr m Omega := by
  have hN2 : tsHarvestThresh link tau2 < (link.N : ℝ) :=
    (tsHarvestThresh_strictAnti hlink hP ⟨htau1, (h12.trans htau2).le⟩
      ⟨htau1.trans h12, htau2.le⟩ h12).trans hN1
  have hnot1 : ¬ (link.N : ℝ) ≤ tsHarvestThresh link tau1 := not_le_of_gt hN1
  have hnot2 : ¬ (link.N : ℝ) ≤ tsHarvestThresh link tau2 := not_le_of_gt hN2
  rw [bsTSOutageApprox_def, bsTSOutageApprox_def, ite_eq_right hnot1, ite_eq_right hnot2]
  have hw4 := tsRateThresh_strictMono hlink hR ⟨htau1.le, h12.trans htau2⟩
    ⟨(htau1.trans h12).le, htau2⟩ h12
  have hscale : 0 < nakagamiSumScale m Omega := nakagamiSumScale_pos hm hOmega
  have hshape : 0 < nakagamiSumShape link.N m := nakagamiSumShape_pos hlink.N_pos hm
  exact TauCeti.strictMonoOn_regularizedGamma hshape
    (Set.mem_Ici.mpr (div_nonneg (tsRateThresh_nonneg _ _ _) hscale.le))
    (Set.mem_Ici.mpr (div_nonneg (tsRateThresh_nonneg _ _ _) hscale.le))
    (div_lt_div_of_pos_right hw4 hscale)

/-- Optimal BS-side TS splitting factor `τ_B* = (N P_e + P_circ) / (N P_e + N² ζ P_t G_t ℓ₁)`
solving `N = w₃(τ)`. -/
@[expose]
noncomputable def bsTSOptTau (link : ZeRISLink) : ℝ :=
  ((link.N : ℝ) * link.Pe + link.Pcirc) /
    ((link.N : ℝ) * link.Pe + (link.N : ℝ) ^ 2 * link.zeta * link.Pt * link.Gt * link.l1)

/-- Definitional unfolding lemma for `bsTSOptTau`. -/
theorem bsTSOptTau_def (link : ZeRISLink) :
    bsTSOptTau link = ((link.N : ℝ) * link.Pe + link.Pcirc) /
      ((link.N : ℝ) * link.Pe + (link.N : ℝ) ^ 2 * link.zeta * link.Pt * link.Gt * link.l1) :=
  rfl

/-- Positivity of `bsTSOptTau` for an admissible link with `0 < N P_e + P_circ`. -/
theorem bsTSOptTau_pos {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    0 < bsTSOptTau link := by
  have hc : 0 < (link.N : ℝ) ^ 2 * link.zeta * link.Pt * link.Gt * link.l1 := by
    have hN : (0 : ℝ) < link.N := Nat.cast_pos.mpr hlink.N_pos
    simpa only [mul_assoc] using mul_pos (sq_pos_of_pos hN) (hlink_eh_coeff hlink)
  have hNPe : 0 ≤ (link.N : ℝ) * link.Pe := mul_nonneg (Nat.cast_nonneg link.N) hlink.Pe_nonneg
  rw [bsTSOptTau_def]
  exact div_pos hP (by linarith)

/-- Strict upper bound `bsTSOptTau < 1` whenever the maximum harvested power exceeds the required
circuit power `P_circ < N² ζ P_t G_t ℓ₁`. -/
theorem bsTSOptTau_lt_one {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hfeas : link.Pcirc < (link.N : ℝ) ^ 2 * link.zeta * link.Pt * link.Gt * link.l1) :
    bsTSOptTau link < 1 := by
  have hc : 0 < (link.N : ℝ) ^ 2 * link.zeta * link.Pt * link.Gt * link.l1 := by
    have hN : (0 : ℝ) < link.N := Nat.cast_pos.mpr hlink.N_pos
    simpa only [mul_assoc] using mul_pos (sq_pos_of_pos hN) (hlink_eh_coeff hlink)
  have hNPe : 0 ≤ (link.N : ℝ) * link.Pe := mul_nonneg (Nat.cast_nonneg link.N) hlink.Pe_nonneg
  rw [bsTSOptTau_def, div_lt_one (by linarith)]
  linarith

/-- Exact boundary identity `w₃(τ_B*) = N` for `bsTSOptTau` whenever
`0 < N P_e + P_circ`. -/
theorem tsHarvestThresh_bsTSOptTau {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    tsHarvestThresh link (bsTSOptTau link) = (link.N : ℝ) := by
  have hc : 0 < link.zeta * link.Pt * link.Gt * link.l1 := hlink_eh_coeff hlink
  have hN : (0 : ℝ) < link.N := Nat.cast_pos.mpr hlink.N_pos
  have hden_pos : 0 < (link.N : ℝ) * link.Pe +
      (link.N : ℝ) ^ 2 * link.zeta * link.Pt * link.Gt * link.l1 := by
    have h1 : 0 ≤ (link.N : ℝ) * link.Pe := mul_nonneg (Nat.cast_nonneg link.N) hlink.Pe_nonneg
    have h2 : 0 < (link.N : ℝ) ^ 2 * link.zeta * link.Pt * link.Gt * link.l1 := by
      simpa only [mul_assoc] using mul_pos (sq_pos_of_pos hN) hc
    linarith
  set tau : ℝ := bsTSOptTau link
  have htau_pos : 0 < tau := bsTSOptTau_pos hlink hP
  have htau_eq : tau * ((link.N : ℝ) * link.Pe +
      (link.N : ℝ) ^ 2 * link.zeta * link.Pt * link.Gt * link.l1) =
      (link.N : ℝ) * link.Pe + link.Pcirc := by
    dsimp [tau]
    rw [bsTSOptTau_def, div_mul_cancel₀ _ hden_pos.ne']
  have hnum_eq : (1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc =
      (link.N : ℝ) ^ 2 * (tau * link.zeta * link.Pt * link.Gt * link.l1) := by
    linarith
  have hden2 : 0 < tau * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos htau_pos hc
  rw [tsHarvestThresh_def]
  change √(((1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc) /
    (tau * link.zeta * link.Pt * link.Gt * link.l1)) = (link.N : ℝ)
  rw [hnum_eq, mul_div_cancel_right₀ _ hden2.ne', Real.sqrt_sq hN.le]

/-- For an admissible link with `0 < P_e`, the ES harvesting threshold `w₅(N₂)` is strictly
increasing in `N₂`. -/
theorem esHarvestThresh_strictMono {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hPe : 0 < link.Pe) :
    StrictMono (esHarvestThresh link) := by
  intro n1 n2 hn
  rw [esHarvestThresh_def, esHarvestThresh_def]
  have hc : 0 < link.zeta * link.Pt * link.Gt * link.l1 := hlink_eh_coeff hlink
  have hnum_lt : (n1 : ℝ) * link.Pe + link.Pcirc < (n2 : ℝ) * link.Pe + link.Pcirc := by
    have hnat : (n1 : ℝ) < (n2 : ℝ) := Nat.cast_lt.mpr hn
    linarith [mul_lt_mul_of_pos_right hnat hPe]
  have hnn : 0 ≤ ((n1 : ℝ) * link.Pe + link.Pcirc) / (link.zeta * link.Pt * link.Gt * link.l1) :=
    div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg n1) hPe.le) hlink.Pcirc_nonneg) hc.le
  exact Real.sqrt_lt_sqrt hnn (div_lt_div_of_pos_right hnum_lt hc)

/-- The ES rate threshold `w₆(R_thr)` is strictly increasing in `R_thr ∈ [0, ∞)` for an
admissible link. -/
theorem esRateThresh_strictMono {link : ZeRISLink} (hlink : AdmissibleLink link) :
    StrictMonoOn (esRateThresh link) (Ici 0) := by
  intro r1 hr1 r2 hr2 h12
  rw [esRateThresh_def, esRateThresh_def]
  have hc : 0 < link.snr * link.gain * link.pathLoss := hlink_rate_coeff hlink
  have hpow : (2 : ℝ) ^ r1 < (2 : ℝ) ^ r2 := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h12
  have hnn : 0 ≤ ((2 : ℝ) ^ r1 - 1) / (link.snr * link.gain * link.pathLoss) :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (Set.mem_Ici.mp hr1))) hc.le
  exact Real.sqrt_lt_sqrt hnn (div_lt_div_of_pos_right (by linarith) hc)

/-- Continuous optimal BS-side ES absorbing element count
`N_{1,B}* = (-P_e + √(P_e² + 4 ζ P_t G_t ℓ₁ (N P_e + P_circ))) / (2 ζ P_t G_t ℓ₁)` solving
`N₁ = w₅(N - N₁)`. -/
@[expose]
noncomputable def bsESOptN1 (link : ZeRISLink) : ℝ :=
  let c := link.zeta * link.Pt * link.Gt * link.l1
  (-link.Pe + √(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc))) / (2 * c)

/-- Definitional unfolding lemma for `bsESOptN1`. -/
theorem bsESOptN1_def (link : ZeRISLink) :
    bsESOptN1 link =
      let c := link.zeta * link.Pt * link.Gt * link.l1
      (-link.Pe + √(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc))) / (2 * c) :=
  rfl

/-- Positivity of `bsESOptN1` for an admissible link with `0 < N P_e + P_circ`. -/
theorem bsESOptN1_pos {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    0 < bsESOptN1 link := by
  set c : ℝ := link.zeta * link.Pt * link.Gt * link.l1
  have hc : 0 < c := hlink_eh_coeff hlink
  have h4cP : 0 < 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc) := by positivity
  have hlt : link.Pe < √(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc)) := by
    calc link.Pe = √(link.Pe ^ 2) := (Real.sqrt_sq hlink.Pe_nonneg).symm
      _ < √(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc)) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [bsESOptN1_def]
  exact div_pos (by linarith) (by positivity)

/-- Strict upper bound `bsESOptN1 < N` whenever `P_circ < N² ζ P_t G_t ℓ₁`, i.e., `P_circ`
is strictly below the maximum harvestable energy across all `N` elements. -/
theorem bsESOptN1_lt_N {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hfeas : link.Pcirc < (link.N : ℝ) ^ 2 * link.zeta * link.Pt * link.Gt * link.l1) :
    bsESOptN1 link < (link.N : ℝ) := by
  set c := link.zeta * link.Pt * link.Gt * link.l1
  have hc : 0 < c := hlink_eh_coeff hlink
  have hN : (0 : ℝ) < link.N := Nat.cast_pos.mpr hlink.N_pos
  have hP_nn : 0 ≤ (link.N : ℝ) * link.Pe + link.Pcirc :=
    add_nonneg (mul_nonneg hN.le hlink.Pe_nonneg) hlink.Pcirc_nonneg
  have hrhs_pos : 0 < 2 * c * (link.N : ℝ) + link.Pe := by
    have h1 : 0 < 2 * c * (link.N : ℝ) := by positivity
    have h2 : 0 ≤ link.Pe := hlink.Pe_nonneg
    linarith
  have hsqrt_lt : √(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc)) <
      2 * c * (link.N : ℝ) + link.Pe := by
    rw [← Real.sqrt_sq hrhs_pos.le]
    refine Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (by positivity)) ?_
    have hfeas' : link.Pcirc < (link.N : ℝ) ^ 2 * c := by
      simpa only [c, mul_assoc] using hfeas
    have hdiff : (2 * c * (link.N : ℝ) + link.Pe) ^ 2 -
        (link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc)) =
        4 * c * ((link.N : ℝ) ^ 2 * c - link.Pcirc) := by ring
    linarith [mul_pos (by positivity : 0 < 4 * c) (sub_pos.mpr hfeas')]
  rw [bsESOptN1_def, div_lt_iff₀ (by positivity)]
  linarith

/-- Exact quadratic fixed-point equation `c (N₁*)² = (N - N₁*) P_e + P_circ` for
`N₁* = bsESOptN1 link`. -/
theorem bsESOptN1_eq_paper_quad {link : ZeRISLink} (hlink : AdmissibleLink link) :
    let c := link.zeta * link.Pt * link.Gt * link.l1
    c * bsESOptN1 link ^ 2 = ((link.N : ℝ) - bsESOptN1 link) * link.Pe + link.Pcirc := by
  set c := link.zeta * link.Pt * link.Gt * link.l1
  have hc : 0 < c := hlink_eh_coeff hlink
  have hnonneg : 0 ≤ link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc) := by
    have h1 : 0 ≤ (link.N : ℝ) * link.Pe + link.Pcirc :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg link.N) hlink.Pe_nonneg) hlink.Pcirc_nonneg
    positivity
  rw [bsESOptN1_def]
  have hsq : (√(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc))) ^ 2 =
      link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc) :=
    Real.sq_sqrt hnonneg
  dsimp only
  calc
    c * ((-link.Pe + √(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc))) /
        (2 * c)) ^ 2
      = ((-link.Pe) ^ 2 - 2 * link.Pe *
            √(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc)) +
          (√(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc))) ^ 2) / (4 * c) := by
        field_simp [hc.ne']; ring
    _ = ((link.N : ℝ) - (-link.Pe +
          √(link.Pe ^ 2 + 4 * c * ((link.N : ℝ) * link.Pe + link.Pcirc))) / (2 * c)) * link.Pe +
          link.Pcirc := by
        rw [hsq]; field_simp [hc.ne']; ring

/-- Exact threshold equality `bsESOptN1 = √(((N - bsESOptN1) P_e + P_circ) / (ζ P_t G_t ℓ₁))`
for an admissible link with `0 < N P_e + P_circ`. -/
theorem esHarvestThresh_bsESOptN1 {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    bsESOptN1 link =
      √((((link.N : ℝ) - bsESOptN1 link) * link.Pe + link.Pcirc) /
        (link.zeta * link.Pt * link.Gt * link.l1)) := by
  have hc : 0 < link.zeta * link.Pt * link.Gt * link.l1 := hlink_eh_coeff hlink
  have hpos : 0 < bsESOptN1 link := bsESOptN1_pos hlink hP
  have hquad := bsESOptN1_eq_paper_quad hlink
  dsimp only at hquad
  have hdiv : bsESOptN1 link ^ 2 =
      (((link.N : ℝ) - bsESOptN1 link) * link.Pe + link.Pcirc) /
        (link.zeta * link.Pt * link.Gt * link.l1) := by
    rw [eq_div_iff hc.ne']
    linarith
  rw [← hdiv, Real.sqrt_sq hpos.le]

/-! ### 2. UE-Side PS and TS Monotonicity and Optimality (Remarks 4–5) -/

/-- For an admissible link with `0 < N P_e + P_circ`, the PS harvesting threshold `w₁(ρ)` is
strictly decreasing in `ρ ∈ (0, ∞)`. -/
theorem psHarvestThresh_strictAnti {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    StrictAntiOn (psHarvestThresh link) (Ioi 0) := by
  intro r1 hr1 r2 hr2 h12
  rw [psHarvestThresh_def, psHarvestThresh_def]
  have hc : 0 < link.zeta * link.Pt * link.Gt * link.l1 := hlink_eh_coeff hlink
  have hden1 : 0 < r1 * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos (Set.mem_Ioi.mp hr1) hc
  have hden2 : 0 < r2 * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos (Set.mem_Ioi.mp hr2) hc
  have hden_lt : r1 * link.zeta * link.Pt * link.Gt * link.l1 <
      r2 * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right h12 hc
  exact Real.sqrt_lt_sqrt (div_nonneg hP.le hden2.le) (div_lt_div_of_pos_left hP hden1 hden_lt)

/-- For an admissible link and `0 < R_thr`, the PS rate threshold `w₂(ρ)` is strictly increasing in
`ρ ∈ (-∞, 1)`. -/
theorem psRateThresh_strictMono {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr : ℝ} (hR : 0 < Rthr) :
    StrictMonoOn (fun rho ↦ psRateThresh link rho Rthr) (Iio 1) := by
  intro r1 hr1 r2 hr2 h12
  dsimp only
  rw [psRateThresh_def, psRateThresh_def]
  have hc : 0 < link.snr * link.gain * link.pathLoss := hlink_rate_coeff hlink
  have hnum : 0 < (2 : ℝ) ^ Rthr - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  have hden1 : 0 < link.snr * link.gain * link.pathLoss * (1 - r1) :=
    mul_pos hc (sub_pos.mpr (Set.mem_Iio.mp hr1))
  have hden2 : 0 < link.snr * link.gain * link.pathLoss * (1 - r2) :=
    mul_pos hc (sub_pos.mpr (Set.mem_Iio.mp hr2))
  have hden_lt : link.snr * link.gain * link.pathLoss * (1 - r2) <
      link.snr * link.gain * link.pathLoss * (1 - r1) :=
    mul_lt_mul_of_pos_left (by linarith) hc
  exact Real.sqrt_lt_sqrt (div_nonneg hnum.le hden1.le) (div_lt_div_of_pos_left hnum hden2 hden_lt)

/-- Optimal UE-side PS factor `ρ_U* = 1 / (1 + σ² ζ (2 ^ R_thr - 1) / ((N P_e + P_circ) G_r ℓ₂))`
solving `w₁(ρ) = w₂(ρ)`. -/
@[expose]
noncomputable def uePSOptRho (link : ZeRISLink) (Rthr : ℝ) : ℝ :=
  1 / (1 + link.sigma2 * link.zeta * ((2 : ℝ) ^ Rthr - 1) /
    (((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2))

/-- Definitional unfolding lemma for `uePSOptRho`. -/
theorem uePSOptRho_def (link : ZeRISLink) (Rthr : ℝ) :
    uePSOptRho link Rthr = 1 / (1 + link.sigma2 * link.zeta * ((2 : ℝ) ^ Rthr - 1) /
      (((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2)) :=
  rfl

/-- Positivity of `uePSOptRho` for an admissible link when `0 ≤ R_thr` and `0 < N P_e + P_circ`. -/
theorem uePSOptRho_pos {link : ZeRISLink} (hlink : AdmissibleLink link) {Rthr : ℝ}
    (hR : 0 ≤ Rthr) (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    0 < uePSOptRho link Rthr := by
  have h2R : 0 ≤ (2 : ℝ) ^ Rthr - 1 := sub_nonneg.mpr (Real.one_le_rpow one_le_two hR)
  have hden : 0 < ((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2 :=
    mul_pos (mul_pos hP hlink.Gr_pos) hlink.l2_pos
  have hratio : 0 ≤ link.sigma2 * link.zeta * ((2 : ℝ) ^ Rthr - 1) /
      (((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2) :=
    div_nonneg (mul_nonneg (mul_nonneg hlink.sigma2_pos.le hlink.zeta_pos.le) h2R) hden.le
  rw [uePSOptRho_def]
  exact one_div_pos.mpr (by linarith)

/-- Strict upper bound `uePSOptRho < 1` for an admissible link when `0 < R_thr` and
`0 < N P_e + P_circ`. -/
theorem uePSOptRho_lt_one {link : ZeRISLink} (hlink : AdmissibleLink link) {Rthr : ℝ}
    (hR : 0 < Rthr) (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    uePSOptRho link Rthr < 1 := by
  have h2R : 0 < (2 : ℝ) ^ Rthr - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  have hden : 0 < ((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2 :=
    mul_pos (mul_pos hP hlink.Gr_pos) hlink.l2_pos
  have hratio : 0 < link.sigma2 * link.zeta * ((2 : ℝ) ^ Rthr - 1) /
      (((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2) :=
    div_pos (mul_pos (mul_pos hlink.sigma2_pos hlink.zeta_pos) h2R) hden
  rw [uePSOptRho_def, div_lt_one (by linarith)]
  linarith

/-- Exact threshold equality `w₁(ρ_U*) = w₂(ρ_U*)` at `ρ_U* = uePSOptRho link Rthr` when
`0 < R_thr` and `0 < N P_e + P_circ`. -/
theorem psThresh_eq_at_uePSOptRho {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr : ℝ} (hR : 0 < Rthr) (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    psHarvestThresh link (uePSOptRho link Rthr) =
      psRateThresh link (uePSOptRho link Rthr) Rthr := by
  set P : ℝ := (link.N : ℝ) * link.Pe + link.Pcirc
  set A : ℝ := P * link.Gr * link.l2
  set B : ℝ := link.sigma2 * link.zeta * ((2 : ℝ) ^ Rthr - 1)
  have h2R : 0 < (2 : ℝ) ^ Rthr - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  have hA : 0 < A := mul_pos (mul_pos hP hlink.Gr_pos) hlink.l2_pos
  have hB : 0 < B := mul_pos (mul_pos hlink.sigma2_pos hlink.zeta_pos) h2R
  have hAB : 0 < A + B := by linarith
  have hrho_eq : uePSOptRho link Rthr = A / (A + B) := by
    rw [uePSOptRho_def]
    change 1 / (1 + B / A) = A / (A + B)
    field_simp [hA.ne', hAB.ne']
  have h1_sub_rho : 1 - uePSOptRho link Rthr = B / (A + B) := by
    rw [hrho_eq]; field_simp [hAB.ne']; ring
  rw [psHarvestThresh_def, psRateThresh_def, hrho_eq, ZeRISLink.snr_def,
    ZeRISLink.gain_def, ZeRISLink.pathLoss_def]
  have h1_sub_eq : 1 - A / (A + B) = B / (A + B) := by
    field_simp [hAB.ne']; ring
  rw [h1_sub_eq]
  congr 1
  change P / (A / (A + B) * link.zeta * link.Pt * link.Gt * link.l1) =
    ((2 : ℝ) ^ Rthr - 1) /
      (link.Pt / link.sigma2 * (link.Gt * link.Gr) * (link.l1 * link.l2) * (B / (A + B)))
  have hA_eq : A = P * link.Gr * link.l2 := rfl
  have hB_eq : B = link.sigma2 * link.zeta * ((2 : ℝ) ^ Rthr - 1) := rfl
  have hP_pos : P ≠ 0 := hP.ne'
  have hB_pos : B ≠ 0 := hB.ne'
  have hAB_pos : A + B ≠ 0 := hAB.ne'
  have hs2 : link.sigma2 ≠ 0 := hlink.sigma2_pos.ne'
  have hzeta : link.zeta ≠ 0 := hlink.zeta_pos.ne'
  have hPt : link.Pt ≠ 0 := hlink.Pt_pos.ne'
  have hGt : link.Gt ≠ 0 := hlink.Gt_pos.ne'
  have hGr : link.Gr ≠ 0 := hlink.Gr_pos.ne'
  have hl1 : link.l1 ≠ 0 := hlink.l1_pos.ne'
  have hl2 : link.l2 ≠ 0 := hlink.l2_pos.ne'
  rw [hA_eq, hB_eq]
  clear hA_eq hB_eq
  field_simp

/-- Global optimality of `ρ_U* = uePSOptRho link Rthr`: for every `ρ ∈ (0, 1)`,
`uePSOutageApprox link (ρ_U*) R_thr m Ω ≤ uePSOutageApprox link ρ R_thr m Ω`. -/
theorem uePSOutageApprox_eq_min {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr m Omega rho : ℝ} (hR : 0 < Rthr) (hm : 0 < m) (hOmega : 0 < Omega)
    (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    uePSOutageApprox link (uePSOptRho link Rthr) Rthr m Omega ≤
      uePSOutageApprox link rho Rthr m Omega := by
  have hshape : 0 < nakagamiSumShape link.N m := nakagamiSumShape_pos hlink.N_pos hm
  have hscale : 0 < nakagamiSumScale m Omega := nakagamiSumScale_pos hm hOmega
  have hopt0 : 0 < uePSOptRho link Rthr := uePSOptRho_pos hlink hR.le hP
  have hopt1 : uePSOptRho link Rthr < 1 := uePSOptRho_lt_one hlink hR hP
  have heq : psHarvestThresh link (uePSOptRho link Rthr) =
      psRateThresh link (uePSOptRho link Rthr) Rthr :=
    psThresh_eq_at_uePSOptRho hlink hR hP
  have hmax : max (psHarvestThresh link (uePSOptRho link Rthr))
        (psRateThresh link (uePSOptRho link Rthr) Rthr) ≤
      max (psHarvestThresh link rho) (psRateThresh link rho Rthr) := by
    rw [heq, max_self]
    rcases le_total rho (uePSOptRho link Rthr) with hle | hle
    · refine le_trans ?_ (le_max_left _ _)
      rw [← heq]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (psHarvestThresh_strictAnti hlink hP (Set.mem_Ioi.mpr hrho0)
          (Set.mem_Ioi.mpr hopt0) hlt).le
    · refine le_trans ?_ (le_max_right _ _)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (psRateThresh_strictMono hlink hR (Set.mem_Iio.mpr hopt1)
          (Set.mem_Iio.mpr hrho1) hlt).le
  rw [uePSOutageApprox_def, uePSOutageApprox_def]
  exact TauCeti.regularizedGamma_monotone (nakagamiSumShape link.N m)
    (div_le_div_of_nonneg_right hmax hscale.le)

/-- Corrected UE-side TS optimal-splitting trade-off function
`g(τ) = τ - (N P_e + P_circ) G_r ℓ₂ / (N P_e G_r ℓ₂ + ζ σ² (2^{R/(1 - τ)} - 1))`, whose unique zero
on `(0, 1)` satisfies `w₃(τ) = w₄(τ)`. -/
@[expose]
noncomputable def ueTSTradeoffFn (link : ZeRISLink) (Rthr tau : ℝ) : ℝ :=
  tau - (((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2) /
    ((link.N : ℝ) * link.Pe * link.Gr * link.l2 +
      link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1))

/-- Definitional unfolding lemma for `ueTSTradeoffFn`. -/
theorem ueTSTradeoffFn_def (link : ZeRISLink) (Rthr tau : ℝ) :
    ueTSTradeoffFn link Rthr tau =
      tau - (((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2) /
        ((link.N : ℝ) * link.Pe * link.Gr * link.l2 +
          link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1)) :=
  rfl

private lemma ueTSTradeoffFn_eq_ratio (link : ZeRISLink)
    {Rthr tau : ℝ}
    (hden : 0 < (link.N : ℝ) * link.Pe * link.Gr * link.l2 +
      link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1)) :
    let num := ((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2
    let den := (link.N : ℝ) * link.Pe * link.Gr * link.l2 +
      link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1)
    ueTSTradeoffFn link Rthr tau = (tau * den - num) / den := by
  rw [ueTSTradeoffFn_def]
  field_simp [hden.ne']

/-- Exact equivalence `w₃(τ) = w₄(τ) ↔ ueTSTradeoffFn link Rthr tau = 0` for `τ ∈ (0, 1)`. -/
theorem ueTS_thresh_eq_iff {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr tau : ℝ} (hR : 0 ≤ Rthr) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hP : 0 < (1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc)
    (hden : 0 < (link.N : ℝ) * link.Pe * link.Gr * link.l2 +
      link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1)) :
    tsHarvestThresh link tau = tsRateThresh link tau Rthr ↔
      ueTSTradeoffFn link Rthr tau = 0 := by
  set P : ℝ := (1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc
  set num : ℝ := ((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2
  set den : ℝ := (link.N : ℝ) * link.Pe * link.Gr * link.l2 +
    link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1)
  have hw3 : 0 ≤ P / (tau * link.zeta * link.Pt * link.Gt * link.l1) :=
    div_nonneg hP.le (by simpa only [mul_assoc] using (mul_pos htau0 (hlink_eh_coeff hlink)).le)
  have hw4 : 0 ≤ ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1) / (link.snr * link.gain * link.pathLoss) :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (div_nonneg hR (sub_pos.mpr htau1).le)))
      (hlink_rate_coeff hlink).le
  rw [tsHarvestThresh_def, tsRateThresh_def, Real.sqrt_inj hw3 hw4,
    ueTSTradeoffFn_eq_ratio link hden, div_eq_zero_iff, or_iff_left hden.ne',
    ZeRISLink.snr_def, ZeRISLink.gain_def, ZeRISLink.pathLoss_def]
  change P / (tau * link.zeta * link.Pt * link.Gt * link.l1) =
      ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1) /
        (link.Pt / link.sigma2 * (link.Gt * link.Gr) * (link.l1 * link.l2)) ↔
    tau * den - num = 0
  have hd1 : tau * link.zeta * link.Pt * link.Gt * link.l1 ≠ 0 := by
    simpa only [mul_assoc] using (mul_pos htau0 (hlink_eh_coeff hlink)).ne'
  have hd2 : link.Pt / link.sigma2 * (link.Gt * link.Gr) * (link.l1 * link.l2) ≠ 0 :=
    (mul_pos (mul_pos (div_pos hlink.Pt_pos hlink.sigma2_pos) (mul_pos hlink.Gt_pos hlink.Gr_pos))
      (mul_pos hlink.l1_pos hlink.l2_pos)).ne'
  rw [div_eq_div_iff hd1 hd2]
  have hid : P * (link.Pt / link.sigma2 * (link.Gt * link.Gr) * (link.l1 * link.l2)) -
      ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1) * (tau * link.zeta * link.Pt * link.Gt * link.l1) =
      ((link.Pt * link.Gt * link.l1) / link.sigma2) * (num - tau * den) := by
    have hP_eq : P = (1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc := rfl
    have hnum_eq : num = ((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2 := rfl
    have hden_eq : den = (link.N : ℝ) * link.Pe * link.Gr * link.l2 +
        link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1) := rfl
    rw [hP_eq, hnum_eq, hden_eq]
    clear hP_eq hnum_eq hden_eq
    generalize (2 : ℝ) ^ (Rthr / (1 - tau)) = E
    field_simp [hlink.sigma2_pos.ne']
    ring
  have hfac_pos : (link.Pt * link.Gt * link.l1) / link.sigma2 ≠ 0 :=
    (div_pos (mul_pos (mul_pos hlink.Pt_pos hlink.Gt_pos) hlink.l1_pos) hlink.sigma2_pos).ne'
  constructor
  · intro h
    have h0 : ((link.Pt * link.Gt * link.l1) / link.sigma2) * (num - tau * den) = 0 := by
      linarith [hid]
    have h1 := (mul_eq_zero.mp h0).resolve_left hfac_pos
    linarith
  · intro h
    have h1 : num - tau * den = 0 := by linarith
    have h0 : P * (link.Pt / link.sigma2 * (link.Gt * link.Gr) * (link.l1 * link.l2)) -
        ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1) * (tau * link.zeta * link.Pt * link.Gt * link.l1) =
        0 := by rw [hid, h1, mul_zero]
    linarith

/-- Existence and uniqueness of `τ_U* ∈ (0, 1)` solving `w₃(τ) = w₄(τ)` (equivalently
`ueTSTradeoffFn link Rthr τ = 0`) for an admissible link when `0 < R_thr` and
`0 < N P_e + P_circ`. -/
theorem exists_unique_ueTSOptTau {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr : ℝ} (hR : 0 < Rthr) (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    ∃! tau : ℝ, tau ∈ Ioo 0 1 ∧ tsHarvestThresh link tau = tsRateThresh link tau Rthr := by
  let g : ℝ → ℝ := fun tau ↦ tsHarvestThresh link tau - tsRateThresh link tau Rthr
  have hg_cont : ContinuousOn g (Ioo 0 1) := by
    intro tau htau
    have h1 : ContinuousAt (tsHarvestThresh link) tau := by
      have hden : tau * link.zeta * link.Pt * link.Gt * link.l1 ≠ 0 := by
        simpa only [mul_assoc] using (mul_pos htau.1 (hlink_eh_coeff hlink)).ne'
      have hfn : tsHarvestThresh link = fun t : ℝ ↦
          √(((1 - t) * (link.N : ℝ) * link.Pe + link.Pcirc) /
            (t * link.zeta * link.Pt * link.Gt * link.l1)) :=
        funext (tsHarvestThresh_def link)
      rw [hfn]
      fun_prop (disch := exact hden)
    have h2 : ContinuousAt (fun t ↦ tsRateThresh link t Rthr) tau := by
      have hs1 : 1 - tau ≠ 0 := (sub_pos.mpr htau.2).ne'
      have hs2 : link.snr * link.gain * link.pathLoss ≠ 0 := (hlink_rate_coeff hlink).ne'
      have hfn : (fun t : ℝ ↦ tsRateThresh link t Rthr) = fun t : ℝ ↦
          √(((2 : ℝ) ^ (Rthr / (1 - t)) - 1) / (link.snr * link.gain * link.pathLoss)) :=
        funext fun t ↦ tsRateThresh_def link t Rthr
      rw [hfn]
      fun_prop (disch := first | exact hs1 | exact hs2 | norm_num)
    exact (h1.sub h2).continuousWithinAt
  have hg_anti : StrictAntiOn g (Ioo 0 1) := fun t1 ht1 t2 ht2 h12 ↦ by
    have hw3 := tsHarvestThresh_strictAnti hlink hP ⟨ht1.1, ht1.2.le⟩ ⟨ht2.1, ht2.2.le⟩ h12
    have hw4 := tsRateThresh_strictMono hlink hR ⟨ht1.1.le, ht1.2⟩ ⟨ht2.1.le, ht2.2⟩ h12
    dsimp [g]; linarith
  have hlim0 : Tendsto g (𝓝[>] 0) atTop := by
    have hw3_top : Tendsto (tsHarvestThresh link) (𝓝[>] 0) atTop := by
      have hnum : Tendsto (fun t : ℝ ↦ (1 - t) * (link.N : ℝ) * link.Pe + link.Pcirc)
          (𝓝[>] 0) (𝓝 ((link.N : ℝ) * link.Pe + link.Pcirc)) := by
        have hc : Continuous fun t : ℝ ↦ (1 - t) * (link.N : ℝ) * link.Pe + link.Pcirc := by
          fun_prop
        have ht0 : Tendsto (fun t : ℝ ↦ (1 - t) * (link.N : ℝ) * link.Pe + link.Pcirc)
            (𝓝[>] 0) (𝓝 ((1 - (0 : ℝ)) * (link.N : ℝ) * link.Pe + link.Pcirc)) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa only [sub_zero, one_mul] using ht0
      have hden_inv : Tendsto (fun t : ℝ ↦ (t * link.zeta * link.Pt * link.Gt * link.l1)⁻¹)
          (𝓝[>] 0) atTop := by
        have hc : 0 < link.zeta * link.Pt * link.Gt * link.l1 := hlink_eh_coeff hlink
        have hlin : Tendsto (fun t : ℝ ↦ t * (link.zeta * link.Pt * link.Gt * link.l1))
            (𝓝[>] 0) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦
            mul_pos (Set.mem_Ioi.mp ht) hc⟩
          have hc' : Continuous fun t : ℝ ↦ t * (link.zeta * link.Pt * link.Gt * link.l1) := by
            fun_prop
          have ht0 : Tendsto (fun t : ℝ ↦ t * (link.zeta * link.Pt * link.Gt * link.l1))
              (𝓝[>] 0) (𝓝 ((0 : ℝ) * (link.zeta * link.Pt * link.Gt * link.l1))) :=
            hc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa only [zero_mul] using ht0
        have hcomp := tendsto_inv_nhdsWithin_zero_atTop.comp hlin
        simpa only [Function.comp_def, mul_assoc] using hcomp
      have hdiv_top : Tendsto (fun t : ℝ ↦ ((1 - t) * (link.N : ℝ) * link.Pe + link.Pcirc) /
          (t * link.zeta * link.Pt * link.Gt * link.l1)) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using hnum.pos_mul_atTop hP hden_inv
      have hfn : tsHarvestThresh link = fun t : ℝ ↦
          √(((1 - t) * (link.N : ℝ) * link.Pe + link.Pcirc) /
            (t * link.zeta * link.Pt * link.Gt * link.l1)) :=
        funext (tsHarvestThresh_def link)
      rw [hfn]
      exact tendsto_sqrt_atTop.comp hdiv_top
    have hw4_lim : Tendsto (fun t ↦ tsRateThresh link t Rthr) (𝓝[>] 0)
        (𝓝 (tsRateThresh link 0 Rthr)) := by
      have hcont : ContinuousAt (fun t ↦ tsRateThresh link t Rthr) 0 := by
        have hs1 : (1 - (0 : ℝ)) ≠ 0 := by norm_num
        have hs2 : link.snr * link.gain * link.pathLoss ≠ 0 := (hlink_rate_coeff hlink).ne'
        have hfn : (fun t : ℝ ↦ tsRateThresh link t Rthr) = fun t : ℝ ↦
            √(((2 : ℝ) ^ (Rthr / (1 - t)) - 1) / (link.snr * link.gain * link.pathLoss)) :=
          funext fun t ↦ tsRateThresh_def link t Rthr
        rw [hfn]
        fun_prop (disch := first | exact hs1 | exact hs2 | norm_num)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact Filter.Tendsto.atTop_add hw3_top (hw4_lim.neg)
  have hlim1 : Tendsto g (𝓝[<] 1) atBot := by
    have hw3_lim : Tendsto (tsHarvestThresh link) (𝓝[<] 1) (𝓝 (tsHarvestThresh link 1)) := by
      have hcont : ContinuousAt (tsHarvestThresh link) 1 := by
        have hden : (1 : ℝ) * link.zeta * link.Pt * link.Gt * link.l1 ≠ 0 := by
          simpa only [one_mul, mul_assoc] using (hlink_eh_coeff hlink).ne'
        have hfn : tsHarvestThresh link = fun t : ℝ ↦
            √(((1 - t) * (link.N : ℝ) * link.Pe + link.Pcirc) /
              (t * link.zeta * link.Pt * link.Gt * link.l1)) :=
          funext (tsHarvestThresh_def link)
        rw [hfn]
        fun_prop (disch := exact hden)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hw4_top : Tendsto (fun t ↦ tsRateThresh link t Rthr) (𝓝[<] 1) atTop := by
      have hsub_inv : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[<] 1) atTop := by
        have hlin : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ sub_pos.mpr (Set.mem_Iio.mp ht)⟩
          have ht1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 (1 - (1 : ℝ))) :=
            (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          simpa only [sub_self] using ht1
        exact tendsto_inv_nhdsWithin_zero_atTop.comp hlin
      have hexp_top : Tendsto (fun t : ℝ ↦ Rthr / (1 - t)) (𝓝[<] 1) atTop := by
        simpa only [div_eq_mul_inv] using hsub_inv.const_mul_atTop hR
      have hpow_top : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ (Rthr / (1 - t))) (𝓝[<] 1) atTop :=
        (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp hexp_top
      have hrad_top : Tendsto (fun t : ℝ ↦ ((2 : ℝ) ^ (Rthr / (1 - t)) - 1) /
          (link.snr * link.gain * link.pathLoss)) (𝓝[<] 1) atTop :=
        (hpow_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const
          (hlink_rate_coeff hlink)
      have hfn : (fun t : ℝ ↦ tsRateThresh link t Rthr) = fun t : ℝ ↦
          √(((2 : ℝ) ^ (Rthr / (1 - t)) - 1) / (link.snr * link.gain * link.pathLoss)) :=
        funext fun t ↦ tsRateThresh_def link t Rthr
      rw [hfn]
      exact tendsto_sqrt_atTop.comp hrad_top
    have hhw4_bot : Tendsto (fun t ↦ -tsRateThresh link t Rthr) (𝓝[<] 1) atBot :=
      Filter.tendsto_neg_atBot_iff.mpr hw4_top
    exact hw3_lim.add_atBot hhw4_bot
  obtain ⟨a, ha_mem, hga⟩ : ∃ a ∈ Ioo 0 1, 0 < g a := by
    have h1 := (tendsto_atTop.mp hlim0) 1
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 :=
      (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)).and
        self_mem_nhdsWithin |>.mono fun t ⟨h1, h0⟩ ↦ ⟨h0, h1⟩
    obtain ⟨a, ha_m, ha_v⟩ := (h2.and h1).exists
    exact ⟨a, ha_m, by linarith⟩
  obtain ⟨b, hb_mem, hgb⟩ : ∃ b ∈ Ioo 0 1, g b < 0 := by
    have h1 := (tendsto_atBot.mp hlim1) (-1)
    have h2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 1 :=
      (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)).and
        self_mem_nhdsWithin |>.mono fun t ⟨h0, h1⟩ ↦ ⟨h0, h1⟩
    obtain ⟨b, hb_m, hb_v⟩ := (h2.and h1).exists
    exact ⟨b, hb_m, by linarith⟩
  have hab : a < b := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hba
    · linarith
    · have := hg_anti hb_mem ha_mem hba
      linarith
  have hIcc_sub : Icc a b ⊆ Ioo 0 1 :=
    fun t ht ↦ ⟨lt_of_lt_of_le ha_mem.1 ht.1, lt_of_le_of_lt ht.2 hb_mem.2⟩
  have hivt := intermediate_value_Icc' hab.le (hg_cont.mono hIcc_sub) ⟨hgb.le, hga.le⟩
  obtain ⟨tau, htau_mem, hgtau⟩ := hivt
  refine ⟨tau, ⟨hIcc_sub htau_mem, sub_eq_zero.mp hgtau⟩, fun t' ⟨ht'_mem, ht'_eq⟩ ↦ ?_⟩
  have hgt' : g t' = 0 := sub_eq_zero.mpr ht'_eq
  rcases lt_trichotomy t' tau with hlt | rfl | hgt
  · exact absurd (hg_anti ht'_mem (hIcc_sub htau_mem) hlt) (by rw [hgt', hgtau]; exact lt_irrefl 0)
  · rfl
  · exact absurd (hg_anti (hIcc_sub htau_mem) ht'_mem hgt) (by rw [hgt', hgtau]; exact lt_irrefl 0)

/-- Unique optimal UE-side TS splitting factor `τ_U* ∈ (0, 1)` solving `w₃(τ) = w₄(τ)`,
defaulting to `0` if `¬ AdmissibleLink link`, `R_thr ≤ 0`, or `N P_e + P_circ ≤ 0`. -/
noncomputable def ueTSOptTau (link : ZeRISLink) (Rthr : ℝ) : ℝ := by
  classical
  exact if h : AdmissibleLink link ∧ 0 < Rthr ∧ 0 < (link.N : ℝ) * link.Pe + link.Pcirc then
    (exists_unique_ueTSOptTau h.1 h.2.1 h.2.2).choose
  else 0

/-- Specification of `ueTSOptTau` when `AdmissibleLink link`, `0 < R_thr`, and
`0 < N P_e + P_circ`. -/
theorem ueTSOptTau_spec {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr : ℝ} (hR : 0 < Rthr) (hP0 : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    ueTSOptTau link Rthr ∈ Ioo 0 1 ∧
      tsHarvestThresh link (ueTSOptTau link Rthr) = tsRateThresh link (ueTSOptTau link Rthr) Rthr ∧
      ueTSTradeoffFn link Rthr (ueTSOptTau link Rthr) = 0 := by
  classical
  have hcond : AdmissibleLink link ∧ 0 < Rthr ∧ 0 < (link.N : ℝ) * link.Pe + link.Pcirc :=
    ⟨hlink, hR, hP0⟩
  have hdef : ueTSOptTau link Rthr = (exists_unique_ueTSOptTau hlink hR hP0).choose := by
    rw [ueTSOptTau]; exact dite_eq_left hcond
  rw [hdef]
  have hspec := (exists_unique_ueTSOptTau hlink hR hP0).choose_spec.1
  have hP : 0 < (1 - (exists_unique_ueTSOptTau hlink hR hP0).choose) *
      (link.N : ℝ) * link.Pe + link.Pcirc := by
    have h1mt : 0 < 1 - (exists_unique_ueTSOptTau hlink hR hP0).choose := sub_pos.mpr hspec.1.2
    rcases lt_or_eq_of_le hlink.Pcirc_nonneg with hPc | hPc
    · have h1 : 0 ≤ (1 - (exists_unique_ueTSOptTau hlink hR hP0).choose) *
          (link.N : ℝ) * link.Pe :=
        mul_nonneg (mul_nonneg h1mt.le (Nat.cast_nonneg link.N)) hlink.Pe_nonneg
      linarith
    · have hNPe : 0 < (link.N : ℝ) * link.Pe := by linarith
      rw [← hPc, add_zero, mul_assoc]
      exact mul_pos h1mt hNPe
  have hden : 0 < (link.N : ℝ) * link.Pe * link.Gr * link.l2 +
      link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr /
        (1 - (exists_unique_ueTSOptTau hlink hR hP0).choose)) - 1) := by
    have h1 : 0 ≤ (link.N : ℝ) * link.Pe * link.Gr * link.l2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg link.N) hlink.Pe_nonneg)
        hlink.Gr_pos.le) hlink.l2_pos.le
    have h2 : 0 < link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr /
        (1 - (exists_unique_ueTSOptTau hlink hR hP0).choose)) - 1) :=
      mul_pos (mul_pos hlink.zeta_pos hlink.sigma2_pos)
        (sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hR (sub_pos.mpr hspec.1.2))))
    linarith
  exact ⟨hspec.1, hspec.2,
    (ueTS_thresh_eq_iff hlink hR.le hspec.1.1 hspec.1.2 hP hden).mp hspec.2⟩

/-- Uniqueness characterization of `ueTSOptTau`. -/
theorem ueTSOptTau_eq {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr tau : ℝ} (hR : 0 < Rthr) (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc)
    (htau : tau ∈ Ioo 0 1) (heq : tsHarvestThresh link tau = tsRateThresh link tau Rthr) :
    tau = ueTSOptTau link Rthr := by
  classical
  have hcond : AdmissibleLink link ∧ 0 < Rthr ∧ 0 < (link.N : ℝ) * link.Pe + link.Pcirc :=
    ⟨hlink, hR, hP⟩
  have hdef : ueTSOptTau link Rthr = (exists_unique_ueTSOptTau hlink hR hP).choose := by
    rw [ueTSOptTau]; exact dite_eq_left hcond
  rw [hdef]
  exact (exists_unique_ueTSOptTau hlink hR hP).choose_spec.2 tau ⟨htau, heq⟩

/-- Global optimality of `τ_U* = ueTSOptTau link Rthr`: for every `τ ∈ (0, 1)`,
`ueTSOutageApprox link (τ_U*) R_thr m Ω ≤ ueTSOutageApprox link τ R_thr m Ω`. -/
theorem ueTSOutageApprox_eq_min {link : ZeRISLink} (hlink : AdmissibleLink link)
    {Rthr m Omega tau : ℝ} (hR : 0 < Rthr) (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc)
    (hm : 0 < m) (hOmega : 0 < Omega) (htau0 : 0 < tau) (htau1 : tau < 1) :
    ueTSOutageApprox link (ueTSOptTau link Rthr) Rthr m Omega ≤
      ueTSOutageApprox link tau Rthr m Omega := by
  obtain ⟨hmem, heq, _⟩ := ueTSOptTau_spec hlink hR hP
  have hscale : 0 < nakagamiSumScale m Omega := nakagamiSumScale_pos hm hOmega
  have hmax : max (tsHarvestThresh link (ueTSOptTau link Rthr))
        (tsRateThresh link (ueTSOptTau link Rthr) Rthr) ≤
      max (tsHarvestThresh link tau) (tsRateThresh link tau Rthr) := by
    rw [heq, max_self]
    rcases le_total tau (ueTSOptTau link Rthr) with hle | hle
    · refine le_trans ?_ (le_max_left _ _)
      rw [← heq]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (tsHarvestThresh_strictAnti hlink hP ⟨htau0, htau1.le⟩
          ⟨hmem.1, hmem.2.le⟩ hlt).le
    · refine le_trans ?_ (le_max_right _ _)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (tsRateThresh_strictMono hlink hR ⟨hmem.1.le, hmem.2⟩
          ⟨htau0.le, htau1⟩ hlt).le
  rw [ueTSOutageApprox_def, ueTSOutageApprox_def]
  exact TauCeti.regularizedGamma_monotone (nakagamiSumShape link.N m)
    (div_le_div_of_nonneg_right hmax hscale.le)

/-- Paper Remark 5 (eq. 42) trade-off expression: the paper writes
`τ - (ζ σ² + (N P_e + P_circ) G_r ℓ₂) / (N P_e + 2^{R_thr/(1-τ)} ζ σ²)` instead of
`τ - (N P_e + P_circ) G_r ℓ₂ / (N P_e G_r ℓ₂ + ζ σ² (2^{R_thr/(1-τ)} - 1))`. -/
@[expose]
noncomputable def ueTSTradeoffFnPaperEq41 (link : ZeRISLink) (Rthr tau : ℝ) : ℝ :=
  tau - (link.zeta * link.sigma2 + ((link.N : ℝ) * link.Pe + link.Pcirc) * link.Gr * link.l2) /
    ((link.N : ℝ) * link.Pe + (2 : ℝ) ^ (Rthr / (1 - tau)) * link.zeta * link.sigma2)

/-- Exact strict comparison between `ueTSTradeoffFn` and the paper's Remark 5 expression
`ueTSTradeoffFnPaperEq41` when `P_e = 0`, `0 < R_thr`, `τ < 1`, and
`ζ σ² (2^{R_thr/(1 - τ)} - 1) < P_circ G_r ℓ₂`. -/
theorem ueTSTradeoffFn_lt_paperEq41 {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hPe : link.Pe = 0) {Rthr tau : ℝ} (hR : 0 < Rthr)
    (htau1 : tau < 1)
    (hlt_dom : link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1) <
      link.Pcirc * link.Gr * link.l2) :
    ueTSTradeoffFn link Rthr tau < ueTSTradeoffFnPaperEq41 link Rthr tau := by
  have h2R : 1 < (2 : ℝ) ^ (Rthr / (1 - tau)) :=
    Real.one_lt_rpow one_lt_two (div_pos hR (sub_pos.mpr htau1))
  have hC : 0 < link.zeta * link.sigma2 := mul_pos hlink.zeta_pos hlink.sigma2_pos
  have h2R_pos : 0 < (2 : ℝ) ^ (Rthr / (1 - tau)) := by linarith
  have hB : 0 < link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1) :=
    mul_pos hC (by linarith)
  have hD : 0 < (2 : ℝ) ^ (Rthr / (1 - tau)) * link.zeta * link.sigma2 :=
    mul_pos (mul_pos h2R_pos hlink.zeta_pos) hlink.sigma2_pos
  rw [ueTSTradeoffFnPaperEq41, ueTSTradeoffFn_def, hPe]
  simp only [mul_zero, zero_mul, zero_add]
  have hlt : (link.zeta * link.sigma2 + link.Pcirc * link.Gr * link.l2) /
      ((2 : ℝ) ^ (Rthr / (1 - tau)) * link.zeta * link.sigma2) <
      link.Pcirc * link.Gr * link.l2 /
      (link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1)) := by
    rw [div_lt_div_iff₀ hD hB]
    have hdiff : link.Pcirc * link.Gr * link.l2 *
          ((2 : ℝ) ^ (Rthr / (1 - tau)) * link.zeta * link.sigma2) -
        (link.zeta * link.sigma2 + link.Pcirc * link.Gr * link.l2) *
          (link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1)) =
        (link.zeta * link.sigma2) *
          (link.Pcirc * link.Gr * link.l2 -
            link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1)) := by ring
    have hrhs : 0 < (link.zeta * link.sigma2) *
        (link.Pcirc * link.Gr * link.l2 -
          link.zeta * link.sigma2 * ((2 : ℝ) ^ (Rthr / (1 - tau)) - 1)) :=
      mul_pos hC (sub_pos.mpr hlt_dom)
    linarith
  linarith

/-- Disproof of Remark 5 (eq. 42) for `table1UELink` (`R_thr = 3.46`): at the unique true optimal
UE-side TS splitting factor `τ_U* = ueTSOptTau table1UELink (346 / 100)` solving
`w₃(τ_U*) = w₄(τ_U*)`, the paper's eq. (42) expression `ueTSTradeoffFnPaperEq41` does not vanish
(in fact `ueTSTradeoffFnPaperEq41 table1UELink (346 / 100) τ_U* > 0`). -/
theorem ueTSTradeoffFnPaperEq41_pos_at_table1UELink_opt :
    0 < ueTSTradeoffFnPaperEq41 table1UELink ((346 : ℝ) / 100)
      (ueTSOptTau table1UELink ((346 : ℝ) / 100)) := by
  have hlink : AdmissibleLink table1UELink := admissibleLink_table1UELink
  have hR : (0 : ℝ) < (346 : ℝ) / 100 := by norm_num
  have hP : (0 : ℝ) < (table1UELink.N : ℝ) * table1UELink.Pe + table1UELink.Pcirc := by
    rw [table1UELink_def]; norm_num
  obtain ⟨hmem, heq, htrue0⟩ := ueTSOptTau_spec hlink hR hP
  set tau : ℝ := ueTSOptTau table1UELink ((346 : ℝ) / 100)
  have htau0 : 0 < tau := hmem.1
  have htau1 : tau < 1 := hmem.2
  set E : ℝ := (2 : ℝ) ^ (((346 : ℝ) / 100) / (1 - tau))
  have hE1 : 1 < E := Real.one_lt_rpow one_lt_two (div_pos hR (sub_pos.mpr htau1))
  have hl2 : table1UELink.l2 = (10 : ℝ) ^ (-3 : ℤ) / 400 := by
    rw [table1UELink_def]
    simp only [linkPathLoss_def]
    norm_num
  have hN_eq : (table1UELink.N : ℝ) = 1100 := by rw [table1UELink_def]; norm_num
  have hPe_eq : table1UELink.Pe = 2 * (10 : ℝ) ^ (-6 : ℤ) := by rw [table1UELink_def]
  have hPc_eq : table1UELink.Pcirc = 50 * (10 : ℝ) ^ (-3 : ℤ) := by rw [table1UELink_def]
  have hGr_eq : table1UELink.Gr = 1 := by rw [table1UELink_def]
  have hz_eq : table1UELink.zeta = (65 : ℝ) / 100 := by rw [table1UELink_def]
  have hs2_eq : table1UELink.sigma2 = (10 : ℝ) ^ (-10 : ℤ) := by rw [table1UELink_def]
  have hden_pos : 0 < (table1UELink.N : ℝ) * table1UELink.Pe * table1UELink.Gr *
      table1UELink.l2 + table1UELink.zeta * table1UELink.sigma2 * (E - 1) := by
    have h1 : 0 ≤ (table1UELink.N : ℝ) * table1UELink.Pe * table1UELink.Gr *
        table1UELink.l2 := by
      rw [hN_eq, hPe_eq, hGr_eq, hl2]; positivity
    have h2 : 0 < table1UELink.zeta * table1UELink.sigma2 * (E - 1) :=
      mul_pos (mul_pos hlink.zeta_pos hlink.sigma2_pos) (sub_pos.mpr hE1)
    linarith
  have hnum_eq : tau * ((table1UELink.N : ℝ) * table1UELink.Pe * table1UELink.Gr *
      table1UELink.l2 + table1UELink.zeta * table1UELink.sigma2 * (E - 1)) =
      ((table1UELink.N : ℝ) * table1UELink.Pe + table1UELink.Pcirc) * table1UELink.Gr *
        table1UELink.l2 := by
    have hrat := ueTSTradeoffFn_eq_ratio table1UELink hden_pos
    rw [htrue0] at hrat
    have hnum0 := (div_eq_zero_iff.mp hrat.symm).resolve_right hden_pos.ne'
    change tau * ((table1UELink.N : ℝ) * table1UELink.Pe * table1UELink.Gr *
        table1UELink.l2 + table1UELink.zeta * table1UELink.sigma2 * (E - 1)) -
      ((table1UELink.N : ℝ) * table1UELink.Pe + table1UELink.Pcirc) * table1UELink.Gr *
        table1UELink.l2 = 0 at hnum0
    linarith
  have htau_gt : (1 : ℝ) / 100 < tau := by
    by_contra hle
    push Not at hle
    have hnum_gt : (500 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) <
        ((table1UELink.N : ℝ) * table1UELink.Pe + table1UELink.Pcirc) * table1UELink.Gr *
          table1UELink.l2 := by
      rw [hN_eq, hPe_eq, hPc_eq, hGr_eq, hl2]
      norm_num
    have hE_ub : E < (2 : ℝ) ^ (4 : ℝ) := by
      have hexp : ((346 : ℝ) / 100) / (1 - tau) < 4 := by
        rw [div_lt_iff₀ (sub_pos.mpr htau1)]
        linarith
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
    have h1 : (table1UELink.N : ℝ) * table1UELink.Pe * table1UELink.Gr * table1UELink.l2 <
        (10 : ℝ) ^ (-8 : ℤ) := by
      rw [hN_eq, hPe_eq, hGr_eq, hl2]
      norm_num
    have h2 : table1UELink.zeta * table1UELink.sigma2 * (E - 1) <
        (15 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := by
      rw [hz_eq, hs2_eq]
      have hE15 : E - 1 < 15 := by
        have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
        linarith
      nlinarith [show (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) by positivity]
    have hsum_ub : (table1UELink.N : ℝ) * table1UELink.Pe * table1UELink.Gr *
        table1UELink.l2 + table1UELink.zeta * table1UELink.sigma2 * (E - 1) <
        (10 : ℝ) ^ (-8 : ℤ) + (15 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := by linarith
    have hmul_ub : tau * ((table1UELink.N : ℝ) * table1UELink.Pe * table1UELink.Gr *
        table1UELink.l2 + table1UELink.zeta * table1UELink.sigma2 * (E - 1)) ≤
        ((1 : ℝ) / 100) * ((10 : ℝ) ^ (-8 : ℤ) + (15 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)) :=
      mul_le_mul hle hsum_ub.le hden_pos.le (by norm_num)
    have hnum_cmp : ((1 : ℝ) / 100) * ((10 : ℝ) ^ (-8 : ℤ) + (15 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)) <
        (500 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := by norm_num
    have hcontra : (500 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) < (500 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := by
      calc (500 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)
          < ((table1UELink.N : ℝ) * table1UELink.Pe + table1UELink.Pcirc) * table1UELink.Gr *
              table1UELink.l2 := hnum_gt
        _ = tau * ((table1UELink.N : ℝ) * table1UELink.Pe * table1UELink.Gr * table1UELink.l2 +
              table1UELink.zeta * table1UELink.sigma2 * (E - 1)) := hnum_eq.symm
        _ ≤ ((1 : ℝ) / 100) * ((10 : ℝ) ^ (-8 : ℤ) + (15 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)) := hmul_ub
        _ < (500 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) := hnum_cmp
    exact lt_irrefl _ hcontra
  have hpaper_den_pos : 0 < (table1UELink.N : ℝ) * table1UELink.Pe +
      E * table1UELink.zeta * table1UELink.sigma2 := by
    have h1 : 0 ≤ (table1UELink.N : ℝ) * table1UELink.Pe := by
      rw [hN_eq, hPe_eq]; positivity
    have h2 : 0 < E * table1UELink.zeta * table1UELink.sigma2 := by
      rw [hz_eq, hs2_eq]; positivity
    linarith
  have hratio_lt : (table1UELink.zeta * table1UELink.sigma2 +
      ((table1UELink.N : ℝ) * table1UELink.Pe + table1UELink.Pcirc) * table1UELink.Gr *
        table1UELink.l2) /
      ((table1UELink.N : ℝ) * table1UELink.Pe + E * table1UELink.zeta * table1UELink.sigma2) <
      (1 : ℝ) / 100 := by
    rw [div_lt_iff₀ hpaper_den_pos, hl2, hN_eq, hPe_eq, hPc_eq, hGr_eq, hz_eq, hs2_eq]
    have hE0 : 0 < E := by positivity
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) by positivity]
  rw [ueTSTradeoffFnPaperEq41]
  change 0 < tau - (table1UELink.zeta * table1UELink.sigma2 +
      ((table1UELink.N : ℝ) * table1UELink.Pe + table1UELink.Pcirc) * table1UELink.Gr *
        table1UELink.l2) /
      ((table1UELink.N : ℝ) * table1UELink.Pe + E * table1UELink.zeta * table1UELink.sigma2)
  linarith

/-! ### 3. BS-Side vs. UE-Side Structural Deployment Asymmetry (Section IV) -/

/-- Swapping BS-zeRIS and zeRIS-UE hop path losses (`ℓ₁ ↔ ℓ₂`), leaving all other parameters
unchanged. -/
@[expose]
def ZeRISLink.swapPlacement (link : ZeRISLink) : ZeRISLink where
  N := link.N
  Pt := link.Pt
  Gt := link.Gt
  Gr := link.Gr
  sigma2 := link.sigma2
  l1 := link.l2
  l2 := link.l1
  Pe := link.Pe
  Pcirc := link.Pcirc
  zeta := link.zeta
  T := link.T

/-- Definitional unfolding lemma for `ZeRISLink.swapPlacement`. -/
theorem ZeRISLink.swapPlacement_def (link : ZeRISLink) :
    link.swapPlacement =
      { N := link.N, Pt := link.Pt, Gt := link.Gt, Gr := link.Gr, sigma2 := link.sigma2,
        l1 := link.l2, l2 := link.l1, Pe := link.Pe, Pcirc := link.Pcirc,
        zeta := link.zeta, T := link.T } :=
  rfl

/-- Hop-swapping preserves total end-to-end cascaded path loss `ℓ = ℓ₁ ℓ₂`. -/
theorem ZeRISLink.swapPlacement_pathLoss (link : ZeRISLink) :
    link.swapPlacement.pathLoss = link.pathLoss := by
  rw [ZeRISLink.pathLoss_def, ZeRISLink.pathLoss_def, ZeRISLink.swapPlacement_def]
  exact mul_comm link.l2 link.l1

/-- Hop-swapping preserves transmit SNR `γ_t`. -/
theorem ZeRISLink.swapPlacement_snr (link : ZeRISLink) :
    link.swapPlacement.snr = link.snr :=
  rfl

/-- Hop-swapping preserves total antenna gain `G = G_t G_r`. -/
theorem ZeRISLink.swapPlacement_gain (link : ZeRISLink) :
    link.swapPlacement.gain = link.gain :=
  rfl

/-- Hop-swapping preserves `AdmissibleLink`. -/
theorem admissibleLink_swapPlacement {link : ZeRISLink} (hlink : AdmissibleLink link) :
    AdmissibleLink link.swapPlacement := by
  rcases (AdmissibleLink_def link).mp hlink with
    ⟨hN, hPt, hGt, hGr, hs2, hl1, hl2, hPe, hPc, hz0, hz1, hT⟩
  exact (AdmissibleLink_def link.swapPlacement).mpr
    ⟨hN, hPt, hGt, hGr, hs2, hl2, hl1, hPe, hPc, hz0, hz1, hT⟩

/-- Hop-swapping is an involution. -/
@[simp]
theorem ZeRISLink.swapPlacement_swapPlacement (link : ZeRISLink) :
    link.swapPlacement.swapPlacement = link := by
  cases link; rfl

/-- When `ℓ₂ < ℓ₁` (i.e., moving the zeRIS from the BS side to the UE side weakens the first-hop
energy-harvesting channel while preserving the end-to-end product `ℓ₁ ℓ₂`), the PS, TS, and ES
energy-harvesting thresholds strictly increase (`w₁, w₃, w₅` become strictly harder to meet),
whereas the data-rate thresholds `w₂` (`PS`), `w₄` (`TS`), and `w₆` (`ES`) remain invariant. -/
theorem bsSide_ueSide_harvestThresh_asymmetry {link : ZeRISLink} (hlink : AdmissibleLink link)
    (hl : link.l2 < link.l1) (hP : 0 < (link.N : ℝ) * link.Pe + link.Pcirc) :
    (∀ {rho : ℝ}, 0 < rho →
      psHarvestThresh link rho < psHarvestThresh link.swapPlacement rho) ∧
    (∀ {tau : ℝ}, 0 < tau → tau < 1 →
      tsHarvestThresh link tau < tsHarvestThresh link.swapPlacement tau) ∧
    (∀ {N2 : ℕ}, 0 < (N2 : ℝ) * link.Pe + link.Pcirc →
      esHarvestThresh link N2 < esHarvestThresh link.swapPlacement N2) ∧
    (∀ rho Rthr : ℝ,
      psRateThresh link.swapPlacement rho Rthr = psRateThresh link rho Rthr) ∧
    (∀ tau Rthr : ℝ,
      tsRateThresh link.swapPlacement tau Rthr = tsRateThresh link tau Rthr) ∧
    (∀ Rthr : ℝ,
      esRateThresh link.swapPlacement Rthr = esRateThresh link Rthr) := by
  have hpos_coef : 0 < link.zeta * link.Pt * link.Gt :=
    mul_pos (mul_pos hlink.zeta_pos hlink.Pt_pos) hlink.Gt_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rho hrho
    rw [psHarvestThresh_def, psHarvestThresh_def, ZeRISLink.swapPlacement_def]
    have hd1 : 0 < rho * link.zeta * link.Pt * link.Gt * link.l2 := by
      simpa only [mul_assoc] using mul_pos (mul_pos hrho hpos_coef) hlink.l2_pos
    have hd2 : 0 < rho * link.zeta * link.Pt * link.Gt * link.l1 := by
      simpa only [mul_assoc] using mul_pos (mul_pos hrho hpos_coef) hlink.l1_pos
    have hdl : rho * link.zeta * link.Pt * link.Gt * link.l2 <
        rho * link.zeta * link.Pt * link.Gt * link.l1 := by
      simpa only [mul_assoc] using mul_lt_mul_of_pos_left hl (mul_pos hrho hpos_coef)
    exact Real.sqrt_lt_sqrt (div_nonneg hP.le hd2.le) (div_lt_div_of_pos_left hP hd1 hdl)
  · intro tau htau0 htau1
    rw [tsHarvestThresh_def, tsHarvestThresh_def, ZeRISLink.swapPlacement_def]
    have hnum : 0 < (1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc := by
      rcases lt_or_eq_of_le hlink.Pcirc_nonneg with hPc | hPc
      · have h0 : 0 ≤ (1 - tau) * (link.N : ℝ) * link.Pe :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr htau1.le) (Nat.cast_nonneg link.N)) hlink.Pe_nonneg
        linarith
      · rw [← hPc, add_zero] at hP ⊢
        exact mul_pos (mul_pos (sub_pos.mpr htau1) (Nat.cast_pos.mpr hlink.N_pos))
          (pos_of_mul_pos_right hP (Nat.cast_nonneg link.N))
    have hd1 : 0 < tau * link.zeta * link.Pt * link.Gt * link.l2 := by
      simpa only [mul_assoc] using mul_pos (mul_pos htau0 hpos_coef) hlink.l2_pos
    have hd2 : 0 < tau * link.zeta * link.Pt * link.Gt * link.l1 := by
      simpa only [mul_assoc] using mul_pos (mul_pos htau0 hpos_coef) hlink.l1_pos
    have hdl : tau * link.zeta * link.Pt * link.Gt * link.l2 <
        tau * link.zeta * link.Pt * link.Gt * link.l1 := by
      simpa only [mul_assoc] using mul_lt_mul_of_pos_left hl (mul_pos htau0 hpos_coef)
    exact Real.sqrt_lt_sqrt (div_nonneg hnum.le hd2.le) (div_lt_div_of_pos_left hnum hd1 hdl)
  · intro N2 hP2
    rw [esHarvestThresh_def, esHarvestThresh_def, ZeRISLink.swapPlacement_def]
    have hd1 : 0 < link.zeta * link.Pt * link.Gt * link.l2 := mul_pos hpos_coef hlink.l2_pos
    have hd2 : 0 < link.zeta * link.Pt * link.Gt * link.l1 := mul_pos hpos_coef hlink.l1_pos
    have hdl : link.zeta * link.Pt * link.Gt * link.l2 <
        link.zeta * link.Pt * link.Gt * link.l1 := mul_lt_mul_of_pos_left hl hpos_coef
    exact Real.sqrt_lt_sqrt (div_nonneg hP2.le hd2.le) (div_lt_div_of_pos_left hP2 hd1 hdl)
  · intro rho Rthr
    rw [psRateThresh_def, psRateThresh_def, ZeRISLink.swapPlacement_snr,
      ZeRISLink.swapPlacement_gain, ZeRISLink.swapPlacement_pathLoss]
  · intro tau Rthr
    rw [tsRateThresh_def, tsRateThresh_def, ZeRISLink.swapPlacement_snr,
      ZeRISLink.swapPlacement_gain, ZeRISLink.swapPlacement_pathLoss]
  · intro Rthr
    rw [esRateThresh_def, esRateThresh_def, ZeRISLink.swapPlacement_snr,
      ZeRISLink.swapPlacement_gain, ZeRISLink.swapPlacement_pathLoss]

/-- Under the Table I benchmark configurations (`d₁ = 20 m`, `a₁ = 2` vs `d₁ = 40 m`, `a₁ = 2.5`),
the BS-side link has strictly higher first-hop path gain `ℓ₁` than the UE-side link (`ℓ₂ < ℓ₁`). -/
theorem table1BSLink_l2_lt_l1 : table1BSLink.l2 < table1BSLink.l1 := by
  have hC0 : (0 : ℝ) < (10 : ℝ) ^ (-3 : ℤ) := by norm_num
  have hl1 : table1BSLink.l1 = (10 : ℝ) ^ (-3 : ℤ) * (20 : ℝ) ^ (-(2 : ℝ)) := by
    rw [table1BSLink_def]; simp only [linkPathLoss_def]
  have hl2 : table1BSLink.l2 = (10 : ℝ) ^ (-3 : ℤ) * (40 : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [table1BSLink_def]; simp only [linkPathLoss_def]
  rw [hl1, hl2]
  refine mul_lt_mul_of_pos_left ?_ hC0
  have h1 : (40 : ℝ) ^ (-(5 / 2 : ℝ)) < (20 : ℝ) ^ (-(5 / 2 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by norm_num)
  have h2 : (20 : ℝ) ^ (-(5 / 2 : ℝ)) < (20 : ℝ) ^ (-(2 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 20) (by norm_num)
  exact h1.trans h2

/-- Concrete deployment asymmetry for the Table I BS-side configuration `table1BSLink`: swapping
hops (`table1BSLink.swapPlacement`) strictly raises the PS, TS, and ES harvesting thresholds while
leaving the PS, TS, and ES rate thresholds identical. -/
theorem table1BSLink_harvestThresh_asymmetry :
    (∀ {rho : ℝ}, 0 < rho →
      psHarvestThresh table1BSLink rho <
        psHarvestThresh table1BSLink.swapPlacement rho) ∧
    (∀ {tau : ℝ}, 0 < tau → tau < 1 →
      tsHarvestThresh table1BSLink tau <
        tsHarvestThresh table1BSLink.swapPlacement tau) ∧
    (∀ {N2 : ℕ}, 0 < (N2 : ℝ) * table1BSLink.Pe + table1BSLink.Pcirc →
      esHarvestThresh table1BSLink N2 <
        esHarvestThresh table1BSLink.swapPlacement N2) ∧
    (∀ rho Rthr : ℝ,
      psRateThresh table1BSLink.swapPlacement rho Rthr =
        psRateThresh table1BSLink rho Rthr) ∧
    (∀ tau Rthr : ℝ,
      tsRateThresh table1BSLink.swapPlacement tau Rthr =
        tsRateThresh table1BSLink tau Rthr) ∧
    (∀ Rthr : ℝ,
      esRateThresh table1BSLink.swapPlacement Rthr =
        esRateThresh table1BSLink Rthr) :=
  bsSide_ueSide_harvestThresh_asymmetry admissibleLink_table1BSLink table1BSLink_l2_lt_l1
    (by rw [table1BSLink_def]; norm_num)

/-- When `N` elements prevent energy outage on the BS side (`w₃(τ) < N`) while on the swapped
UE-side link the rate threshold is strictly below the harvested-energy threshold
(`w₄(τ) < w₃_swap(τ)`), the BS-side TS outage approximation is strictly below the UE-side TS
outage approximation under admissible parameters. -/
theorem bsSide_ueSide_tsOutage_asymmetry {link : ZeRISLink} (hlink : AdmissibleLink link)
    {tau Rthr m Omega : ℝ} (htau0 : 0 < tau) (htau1 : tau < 1) (hR : 0 ≤ Rthr)
    (hm : 0 < m) (hOmega : 0 < Omega)
    (h1 : tsHarvestThresh link tau < (link.N : ℝ))
    (h2 : tsRateThresh link tau Rthr < tsHarvestThresh link.swapPlacement tau) :
    bsTSOutageApprox link tau Rthr m Omega <
      ueTSOutageApprox link.swapPlacement tau Rthr m Omega := by
  have hden_pos : 0 < tau * link.zeta * link.Pt * link.Gt * link.l1 := by
    simpa only [mul_assoc] using mul_pos htau0
      (mul_pos (mul_pos (mul_pos hlink.zeta_pos hlink.Pt_pos) hlink.Gt_pos) hlink.l1_pos)
  have h2R : 0 ≤ (2 : ℝ) ^ (Rthr / (1 - tau)) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow one_le_two (div_nonneg hR (sub_pos.mpr htau1).le))
  have hk : 0 < nakagamiSumShape link.N m := nakagamiSumShape_pos hlink.N_pos hm
  have htheta : 0 < nakagamiSumScale m Omega := nakagamiSumScale_pos hm hOmega
  have hrate_eq : tsRateThresh link.swapPlacement tau Rthr = tsRateThresh link tau Rthr := by
    rw [tsRateThresh_def, tsRateThresh_def, ZeRISLink.swapPlacement_snr,
      ZeRISLink.swapPlacement_gain, ZeRISLink.swapPlacement_pathLoss]
  have hmax : max (tsHarvestThresh link.swapPlacement tau)
      (tsRateThresh link.swapPlacement tau Rthr) = tsHarvestThresh link.swapPlacement tau := by
    rw [hrate_eq]
    exact max_eq_left h2.le
  have hN_eq : link.swapPlacement.N = link.N := rfl
  rw [bsTSOutageApprox_def, ueTSOutageApprox_def, ite_eq_right (not_le_of_gt h1), hN_eq, hmax]
  exact TauCeti.strictMonoOn_regularizedGamma hk
    (div_nonneg (tsRateThresh_nonneg link tau Rthr) htheta.le)
    (div_nonneg (tsHarvestThresh_nonneg link.swapPlacement tau) htheta.le)
    (div_lt_div_of_pos_right h2 htheta)

/-- Concrete Table I witness (`τ = 1 / 2`, `R_thr = 1`, `m = 2`, `Ω = 1`) for the BS-side vs.
UE-side TS outage asymmetry `bsTSOutageApprox < ueTSOutageApprox`. -/
theorem table1BSLink_tsOutage_asymmetry :
    bsTSOutageApprox table1BSLink (1 / 2) 1 2 1 <
      ueTSOutageApprox table1BSLink.swapPlacement (1 / 2) 1 2 1 := by
  have hGt_gt : (5 : ℝ) / 2 < table1BSLink.Gt := by
    rw [table1BSLink_def]
    dsimp only
    have hrpow : ((5 : ℝ) / 2) ^ (5 : ℕ) < ((10 : ℝ) ^ ((4 : ℝ) / 10)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnn : 0 ≤ (10 : ℝ) ^ ((4 : ℝ) / 10) := by positivity
    exact (pow_lt_pow_iff_left₀ (by norm_num) hnn (by norm_num : (5 : ℕ) ≠ 0)).mp hrpow
  have hGt_lt : table1BSLink.Gt < 4 := by
    rw [table1BSLink_def]
    have h1 : (10 : ℝ) ^ ((4 : ℝ) / 10) ≤ (10 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (10 : ℝ) ^ ((1 : ℝ) / 2) < 4 := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact h1.trans_lt h2
  have hl1_eq : table1BSLink.l1 = (10 : ℝ) ^ (-3 : ℤ) / 400 := by
    rw [table1BSLink_def, linkPathLoss_def]; norm_num
  have h40_gt : (6 : ℝ) < √40 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h40_lt : √40 < 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrpow40_eq : (40 : ℝ) ^ (-(5 / 2 : ℝ)) = 1 / ((40 : ℝ) ^ 2 * √40) := by
    rw [Real.rpow_neg (by norm_num), show (5 / 2 : ℝ) = (2 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow, one_div]
  have hl2_gt : (10 : ℝ) ^ (-3 : ℤ) / 11200 < table1BSLink.l2 := by
    rw [table1BSLink_def]
    dsimp only
    rw [linkPathLoss_def, hrpow40_eq]
    have hmul : (40 : ℝ) ^ 2 * √40 < 11200 := by nlinarith
    have hpos : 0 < (40 : ℝ) ^ 2 * √40 := by positivity
    have hinv : (1 : ℝ) / 11200 < 1 / ((40 : ℝ) ^ 2 * √40) :=
      one_div_lt_one_div_of_lt hpos hmul
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ (-3 : ℤ) by positivity]
  have hl2_lt : table1BSLink.l2 < (10 : ℝ) ^ (-3 : ℤ) / 9600 := by
    rw [table1BSLink_def]
    dsimp only
    rw [linkPathLoss_def, hrpow40_eq]
    have hmul : (9600 : ℝ) < (40 : ℝ) ^ 2 * √40 := by nlinarith
    have hinv : 1 / ((40 : ℝ) ^ 2 * √40) < (1 : ℝ) / 9600 :=
      one_div_lt_one_div_of_lt (by norm_num) hmul
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ (-3 : ℤ) by positivity]
  have hnum_eq : (1 - (1 / 2 : ℝ)) * (table1BSLink.N : ℝ) * table1BSLink.Pe +
      table1BSLink.Pcirc = (50275 : ℝ) / 1_000_000 := by
    rw [table1BSLink_def]; norm_num
  have h1 : tsHarvestThresh table1BSLink (1 / 2) < (table1BSLink.N : ℝ) := by
    rw [tsHarvestThresh_def]
    refine (Real.sqrt_lt' (Nat.cast_pos.mpr admissibleLink_table1BSLink.N_pos)).mpr ?_
    have hden_pos : 0 < (1 / 2 : ℝ) * table1BSLink.zeta * table1BSLink.Pt *
        table1BSLink.Gt * table1BSLink.l1 := by
      have hz := admissibleLink_table1BSLink.zeta_pos
      have hPt := admissibleLink_table1BSLink.Pt_pos
      have hGt := admissibleLink_table1BSLink.Gt_pos
      have hl1 := admissibleLink_table1BSLink.l1_pos
      positivity
    have hden_gt : (325 : ℝ) / 320_000_000 <
        (1 / 2 : ℝ) * table1BSLink.zeta * table1BSLink.Pt * table1BSLink.Gt * table1BSLink.l1 := by
      have hz : table1BSLink.zeta = (65 : ℝ) / 100 := by rw [table1BSLink_def]
      have hPt : table1BSLink.Pt = (1 : ℝ) / 2 := by rw [table1BSLink_def]
      rw [hz, hPt, hl1_eq]
      nlinarith
    rw [div_lt_iff₀ hden_pos, hnum_eq]
    have hN : (table1BSLink.N : ℝ) = 275 := by rw [table1BSLink_def]; norm_num
    rw [hN]
    nlinarith
  have hw4_lt : tsRateThresh table1BSLink (1 / 2) 1 < 40 := by
    rw [tsRateThresh_def]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hsnr : table1BSLink.snr = 5 * (10 : ℝ) ^ (9 : ℕ) := by
      rw [ZeRISLink.snr_def, table1BSLink_def]; norm_num
    have hgain : (5 : ℝ) / 2 < table1BSLink.gain := by
      rw [ZeRISLink.gain_def, show table1BSLink.Gr = 1 by rw [table1BSLink_def], mul_one]
      exact hGt_gt
    have hpl : (10 : ℝ) ^ (-6 : ℤ) / 4_480_000 < table1BSLink.pathLoss := by
      rw [ZeRISLink.pathLoss_def, hl1_eq]
      have h10 : (10 : ℝ) ^ (-3 : ℤ) * (10 : ℝ) ^ (-3 : ℤ) = (10 : ℝ) ^ (-6 : ℤ) := by norm_num
      nlinarith [show (0 : ℝ) < (10 : ℝ) ^ (-3 : ℤ) by positivity]
    have hden_pos : 0 < table1BSLink.snr * table1BSLink.gain * table1BSLink.pathLoss := by
      have h1 := admissibleLink_table1BSLink.snr_pos
      have h2 := admissibleLink_table1BSLink.gain_pos
      have h3 := admissibleLink_table1BSLink.pathLoss_pos
      positivity
    have hden_gt : (1 : ℝ) / 400 <
        table1BSLink.snr * table1BSLink.gain * table1BSLink.pathLoss := by
      have hpl_pos : 0 < table1BSLink.pathLoss := admissibleLink_table1BSLink.pathLoss_pos
      have h1 : 5 * (10 : ℝ) ^ (9 : ℕ) * ((5 : ℝ) / 2) *
          ((10 : ℝ) ^ (-6 : ℤ) / 4_480_000) = (125 : ℝ) / 44_800 := by norm_num
      have h2 : 5 * (10 : ℝ) ^ (9 : ℕ) * ((5 : ℝ) / 2) * ((10 : ℝ) ^ (-6 : ℤ) / 4_480_000) <
          table1BSLink.snr * table1BSLink.gain * table1BSLink.pathLoss := by
        rw [hsnr]
        have h_1 : 5 * (10 : ℝ) ^ (9 : ℕ) * ((5 : ℝ) / 2) <
            5 * (10 : ℝ) ^ (9 : ℕ) * table1BSLink.gain := by nlinarith
        have h_2 : 5 * (10 : ℝ) ^ (9 : ℕ) * ((5 : ℝ) / 2) *
            ((10 : ℝ) ^ (-6 : ℤ) / 4_480_000) <
            5 * (10 : ℝ) ^ (9 : ℕ) * table1BSLink.gain *
            ((10 : ℝ) ^ (-6 : ℤ) / 4_480_000) := by nlinarith
        have h_3 : 5 * (10 : ℝ) ^ (9 : ℕ) * table1BSLink.gain *
            ((10 : ℝ) ^ (-6 : ℤ) / 4_480_000) <
            5 * (10 : ℝ) ^ (9 : ℕ) * table1BSLink.gain * table1BSLink.pathLoss := by
          refine mul_lt_mul_of_pos_left hpl ?_
          have hg := admissibleLink_table1BSLink.gain_pos
          positivity
        exact h_2.trans h_3
      linarith
    have htop : (2 : ℝ) ^ ((1 : ℝ) / (1 - 1 / 2)) - 1 = 3 := by norm_num
    rw [htop, div_lt_iff₀ hden_pos]
    nlinarith
  have hw3_swap_gt : (40 : ℝ) < tsHarvestThresh table1BSLink.swapPlacement (1 / 2) := by
    rw [tsHarvestThresh_def, ZeRISLink.swapPlacement_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hden_pos : 0 < (1 / 2 : ℝ) * table1BSLink.zeta * table1BSLink.Pt *
        table1BSLink.Gt * table1BSLink.l2 := by
      have hz := admissibleLink_table1BSLink.zeta_pos
      have hPt := admissibleLink_table1BSLink.Pt_pos
      have hGt := admissibleLink_table1BSLink.Gt_pos
      have hl2 := admissibleLink_table1BSLink.l2_pos
      positivity
    have hden_lt : (1 / 2 : ℝ) * table1BSLink.zeta * table1BSLink.Pt *
        table1BSLink.Gt * table1BSLink.l2 < (1 : ℝ) / 10_000_000 := by
      have hz : table1BSLink.zeta = (65 : ℝ) / 100 := by rw [table1BSLink_def]
      have hPt : table1BSLink.Pt = (1 : ℝ) / 2 := by rw [table1BSLink_def]
      have hl2_pos : 0 < table1BSLink.l2 := admissibleLink_table1BSLink.l2_pos
      have hGt_pos : 0 < table1BSLink.Gt := admissibleLink_table1BSLink.Gt_pos
      have h_a : (1 / 2 : ℝ) * table1BSLink.zeta * table1BSLink.Pt * table1BSLink.Gt *
          table1BSLink.l2 < (1 / 2 : ℝ) * ((65 : ℝ) / 100) * (1 / 2) * 4 *
          table1BSLink.l2 := by
        rw [hz, hPt]
        nlinarith
      have h_b : (1 / 2 : ℝ) * ((65 : ℝ) / 100) * (1 / 2) * 4 * table1BSLink.l2 <
          (1 / 2 : ℝ) * ((65 : ℝ) / 100) * (1 / 2) * 4 * ((10 : ℝ) ^ (-3 : ℤ) / 9600) := by
        nlinarith
      linarith [show (1 / 2 : ℝ) * ((65 : ℝ) / 100) * (1 / 2) * 4 *
          ((10 : ℝ) ^ (-3 : ℤ) / 9600) < (1 : ℝ) / 10_000_000 by norm_num]
    rw [lt_div_iff₀ hden_pos, hnum_eq]
    nlinarith
  exact bsSide_ueSide_tsOutage_asymmetry admissibleLink_table1BSLink (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h1 (hw4_lt.trans hw3_swap_gt)

end Papers.arxiv_2305_07686
