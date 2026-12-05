module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v1), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2303_04683.EpigraphAndKKT
public import Papers.arxiv_2303_04683.ParametricSolution
public import Papers.arxiv_2303_04683.PowerAllocation
public import Papers.arxiv_2303_04683.TypicalUtilities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bandwidth-Only Waterfilling, Alternating Optimization, and Metaverse Network Witness

Formalizes Appendix C (`\label{sec:baseline model}`, Subsections C.2–C.3) of `arXiv:2303.04683v1`
and re-exports `PowerAllocation` (Appendix C.1 & D.2–D.4), culminating in an intended-domain
2-user heterogeneous Metaverse wireless FDMA network witness.

## Main declarations

* `Papers.arxiv_2303_04683.FDMANetwork.IsFeasibleBandwidthOnly`, `minBandwidthGivenP`,
  `IsBandwidthOnlyKKT`, `isGlobalOpt_bandwidthOnly_of_kkt`
* `Papers.arxiv_2303_04683.FDMANetwork.strictAntiOn_deriv_userUEE_bandwidth`,
  `hatBandwidth`, `clippedHatBandwidth`, `bandwidthDemandFn`
* `Papers.arxiv_2303_04683.FDMANetwork.eq_clippedHatBandwidth_of_isBandwidthOnlyKKT`,
  `bandwidthDemandFn_eq_bTotal_of_isBandwidthOnlyKKT`,
  `existsUnique_zetaSharp_bandwidthOnly`, `exists_isBandwidthOnlyKKT`
* `Papers.arxiv_2303_04683.FDMANetwork.exists_doubling_upper_bound_bandwidthOnly`,
  `bandwidthBisectionStep`, `bandwidthBisectionStep_invariant`, `tendsto_bandwidthBisection_iter`
* `Papers.arxiv_2303_04683.FDMANetwork.IsAlternatingOptTrace`, `exists_max_bandwidthOnly`,
  `exists_isAlternatingOptTrace`, `exists_tendsto_weightedSumUEE_of_alternatingOpt`
* `Papers.arxiv_2303_04683.exists_counterexample_bandwidthOnly_eq48a`
* `Papers.arxiv_2303_04683.exists_intended_metaverse_fdma_network`

## Source correspondence

* Appendix C.1 & D.2–D.4 Lemmas 10–12 (`\label{lem-optPgivenB-type1}`–`type3`): re-exported from
  `Papers.arxiv_2303_04683.PowerAllocation`.
* Appendix C.2 Optimizing $\bm{B}$ only (`\label{algo:B_n_only}`, Eqs. 48a–51, lines 3737–3746):
  `IsFeasibleBandwidthOnly`, `minBandwidthGivenP`, `concaveOn_userUEE_bandwidth_minRate`,
  `IsBandwidthOnlyKKT`, `isGlobalOpt_bandwidthOnly_of_kkt`,
  `strictAntiOn_deriv_userUEE_bandwidth`, `hatBandwidth`, `clippedHatBandwidth`,
  `bandwidthDemandFn`, `eq_clippedHatBandwidth_of_isBandwidthOnlyKKT`,
  `bandwidthDemandFn_eq_bTotal_of_isBandwidthOnlyKKT`, `existsUnique_zetaSharp_bandwidthOnly`,
  `exists_isBandwidthOnlyKKT`, `exists_doubling_upper_bound_bandwidthOnly`,
  `bandwidthBisectionStep`, `bandwidthBisectionStep_invariant`, `tendsto_bandwidthBisection_iter`.
* Appendix C.3 Alternating optimization (lines 3811–3816): `IsAlternatingOptTrace`,
  `exists_max_bandwidthOnly`, `exists_max_powerOnly`, `exists_isAlternatingOptTrace`,
  `monotone_weightedSumUEE_of_alternatingOpt`, `exists_tendsto_weightedSumUEE_of_alternatingOpt`.

## Formalization Notes

1. Appendix C.2 Eq. (48a) (line 3685): includes extraneous $\partial L / \partial p_n = 0$ in the
   fixed-$\bm{p}$ subproblem; see `exists_counterexample_bandwidthOnly_eq48a`.
2. See `Papers.arxiv_2303_04683.PowerAllocation` for `exists_counterexample_lemma11_unscaled`
   and `exists_counterexample_lemma12_proof_eq_abd3`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683

/-! ### 1. Bandwidth-Only Subproblem, Concavity, and KKT Conditions (App. C.2) -/

namespace FDMANetwork

variable {N : ℕ}

/-- Feasibility of $\bm{B}$ in the fixed-$\bm{p}$ bandwidth allocation subproblem. -/
def IsFeasibleBandwidthOnly (sys : FDMANetwork N) (p B : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, 0 < B n) ∧ (∑ n : Fin N, B n ≤ sys.bTotal) ∧
    (∀ n : Fin N, sys.minRate n ≤ sys.transmissionRate n (p n) (B n))

/-- Definitional unfolding of `IsFeasibleBandwidthOnly`. -/
theorem isFeasibleBandwidthOnly_def (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.IsFeasibleBandwidthOnly p B =
      ((∀ n : Fin N, 0 < B n) ∧ (∑ n : Fin N, B n ≤ sys.bTotal) ∧
        (∀ n : Fin N, sys.minRate n ≤ sys.transmissionRate n (p n) (B n))) := rfl

/-- Logical equivalence unfolding `IsFeasibleBandwidthOnly`. -/
@[simp, grind =]
theorem isFeasibleBandwidthOnly_iff (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.IsFeasibleBandwidthOnly p B ↔
      (∀ n : Fin N, 0 < B n) ∧ (∑ n : Fin N, B n ≤ sys.bTotal) ∧
        (∀ n : Fin N, sys.minRate n ≤ sys.transmissionRate n (p n) (B n)) := Iff.rfl

/-- Equivalence between `IsFeasibleBandwidthOnly p B` and $B_n \ge B_n^{\min}(p_n)$ with total
bandwidth at most $B_{\mathrm{total}}$. -/
theorem isFeasibleBandwidthOnly_iff_ge_minBandwidthGivenP (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (B : Fin N → ℝ) :
    sys.IsFeasibleBandwidthOnly p B ↔
      (∑ n : Fin N, B n ≤ sys.bTotal) ∧ (∀ n : Fin N, sys.minBandwidthGivenP n (p n) ≤ B n) := by
  refine ⟨fun ⟨hB_pos, hsum, hrate⟩ ↦ ⟨hsum, fun n ↦
    (sys.transmissionRate_ge_minRate_iff_ge_minBandwidthGivenP hwf hcond1 n
      (hp n) (hcap n) (hB_pos n)).mp (hrate n)⟩, fun ⟨hsum, hge⟩ ↦ ?_⟩
  have hB_pos : ∀ n : Fin N, 0 < B n := fun n ↦
    lt_of_lt_of_le (sys.minBandwidthGivenP_pos_and_eq hwf hcond1 n (hp n) (hcap n)).1 (hge n)
  exact ⟨hB_pos, hsum, fun n ↦ (sys.transmissionRate_ge_minRate_iff_ge_minBandwidthGivenP hwf
    hcond1 n (hp n) (hcap n) (hB_pos n)).mpr (hge n)⟩

/-- Concavity of $B \mapsto \varphi_n(p, B)$ on $\{B > 0 \mid r_{n,\mathrm{s}}(p, B) > 0\}$. -/
theorem concaveOn_userUEE_bandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {p : ℝ} (hp : 0 ≤ p) :
    ConcaveOn ℝ {B : ℝ | 0 < B ∧ 0 < sys.secrecyRate n p B} (fun B : ℝ ↦ sys.userUEE n p B) := by
  have hconc2d := sys.concaveOn_utility_secrecyRate hwf hcond2 n
  have hS : Convex ℝ {B : ℝ | 0 < B ∧ 0 < sys.secrecyRate n p B} :=
    fun b₁ hb₁ b₂ hb₂ u v hu hv huv ↦ by
      have hmem := sys.convex_posSecrecyDomain hwf n (x := (p, b₁)) ⟨hp, hb₁.1, hb₁.2⟩
        (y := (p, b₂)) ⟨hp, hb₂.1, hb₂.2⟩ hu hv huv
      have hp_comb : u * p + v * p = p := by linear_combination p * huv
      simpa [smul_eq_mul, hp_comb] using hmem.2
  have hu_slice : ConcaveOn ℝ {B : ℝ | 0 < B ∧ 0 < sys.secrecyRate n p B}
      (fun B : ℝ ↦ sys.utilityFun n (sys.secrecyRate n p B)) :=
    ⟨hS, fun b₁ hb₁ b₂ hb₂ u v hu hv huv ↦ by
      have hineq := hconc2d.2 (x := (p, b₁)) ⟨hp, hb₁.1, hb₁.2⟩ (y := (p, b₂)) ⟨hp, hb₂.1, hb₂.2⟩
        hu hv huv
      have hp_comb : u * p + v * p = p := by linear_combination p * huv
      simpa [smul_eq_mul, hp_comb] using hineq⟩
  exact (hu_slice.smul (inv_nonneg.mpr (sys.add_circuitPower_pos hwf n hp).le)).congr fun _ _ ↦ by
    simp [userUEE_def, div_eq_inv_mul]

/-- Concavity of $B \mapsto \varphi_n(p, B)$ across $\{B > 0 \mid r_n(p, B) \ge r_n^{\min}\}$ under
`HasBoundaryContinuity`. -/
theorem concaveOn_userUEE_bandwidth_minRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    (n : Fin N) {p : ℝ} (hp : 0 ≤ p) :
    ConcaveOn ℝ {B : ℝ | 0 < B ∧ sys.minRate n ≤ sys.transmissionRate n p B}
      (fun B : ℝ ↦ sys.userUEE n p B) := by
  let S : Set ℝ := {B : ℝ | 0 < B ∧ sys.minRate n ≤ sys.transmissionRate n p B}
  have hr_conc := sys.concaveOn_transmissionRate hwf n
  have hS : Convex ℝ S := fun b₁ hb₁ b₂ hb₂ u v hu hv huv ↦ by
    have hb_pos : 0 < u • b₁ + v • b₂ := by
      simp only [smul_eq_mul]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp only [zero_mul, zero_add] at huv ⊢; rw [huv, one_mul]; exact hb₂.1
      · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hb₁.1) (mul_nonneg hv hb₂.1.le)
    have hineq := hr_conc.2 (x := (p, b₁)) ⟨hp, hb₁.1⟩ (y := (p, b₂)) ⟨hp, hb₂.1⟩ hu hv huv
    have hp_comb : u * p + v * p = p := by linear_combination p * huv
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hp_comb] at hineq
    refine ⟨hb_pos, (by linear_combination -sys.minRate n * huv :
      sys.minRate n = u * sys.minRate n + v * sys.minRate n).trans_le ((add_le_add
        (mul_le_mul_of_nonneg_left hb₁.2 hu) (mul_le_mul_of_nonneg_left hb₂.2 hv)).trans
        (by simpa [smul_eq_mul] using hineq))⟩
  rcases hbdry n with hlt | hcont
  · refine (sys.concaveOn_userUEE_bandwidth hwf hcond2 n hp).subset (fun b hb ↦ ⟨hb.1, ?_⟩) hS
    rw [secrecyRate_def]; linarith [hb.2]
  · have hf_conc := concaveOn_Ici_of_concaveOn_Ioi_continuousWithinAt (hcond2.concaveOn_Ioi n) hcont
    have hf_mono := monotoneOn_Ici_of_monotoneOn_Ioi_continuousWithinAt (hcond2.monotoneOn_Ioi n)
      hcont
    have hrs_conc := sys.concaveOn_secrecyRate hwf n
    have hu_S : ConcaveOn ℝ S (fun B : ℝ ↦ sys.utilityFun n (sys.secrecyRate n p B)) :=
      ⟨hS, fun b₁ hb₁ b₂ hb₂ u v hu hv huv ↦ by
        have hb_mem := hS hb₁ hb₂ hu hv huv
        have hrs₁ := (sys.secrecyRate_nonneg_of_condition1 hcond1 n hb₁.2).2
        have hrs₂ := (sys.secrecyRate_nonneg_of_condition1 hcond1 n hb₂.2).2
        have hrs_mid := (sys.secrecyRate_nonneg_of_condition1 hcond1 n hb_mem.2).2
        have hineq := hrs_conc.2 (x := (p, b₁)) ⟨hp, hb₁.1⟩ (y := (p, b₂)) ⟨hp, hb₂.1⟩ hu hv huv
        have hp_comb : u * p + v * p = p := by linear_combination p * huv
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hp_comb] at hineq
        exact (hf_conc.2 hrs₁ hrs₂ hu hv huv).trans (hf_mono
          ((convex_Ici (0 : ℝ)) hrs₁ hrs₂ hu hv huv) hrs_mid (by simpa [smul_eq_mul] using hineq))⟩
    exact (hu_S.smul (inv_nonneg.mpr (sys.add_circuitPower_pos hwf n hp).le)).congr fun _ _ ↦ by
      simp [userUEE_def, div_eq_inv_mul]

/-- Bandwidth-slice derivative of $b \mapsto \varphi_n(p, b)$ for $r_{n,\mathrm{s}}(p, B) > 0$. -/
theorem hasDerivAt_userUEE_bandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {p B : ℝ} (hp : 0 ≤ p) (hB : 0 < B)
    (hrs : 0 < sys.secrecyRate n p B) :
    HasDerivAt (fun b : ℝ ↦ sys.userUEE n p b)
      (deriv (sys.utilityFun n) (sys.secrecyRate n p B) *
        (Real.logb 2 (1 + sys.channelGain n * p / (sys.noisePSD n * B)) -
          (sys.channelGain n * p / (sys.noisePSD n * B)) /
            ((1 + sys.channelGain n * p / (sys.noisePSD n * B)) * Real.log 2)) /
        (p + sys.circuitPower n)) B := by
  have hrs_d : HasDerivAt (fun b : ℝ ↦ sys.secrecyRate n p b)
      (Real.logb 2 (1 + sys.channelGain n * p / (sys.noisePSD n * B)) -
        (sys.channelGain n * p / (sys.noisePSD n * B)) /
          ((1 + sys.channelGain n * p / (sys.noisePSD n * B)) * Real.log 2)) B := by
    simpa [secrecyRate_def] using
      (sys.hasDerivAt_transmissionRate_bandwidth hwf n hp hB).sub_const (sys.eavesdropRate n)
  have hu := HasDerivAt.comp B (hcond2.differentiableOn_Ioi n _ hrs).hasDerivAt hrs_d
  rw [funext fun b ↦ sys.userUEE_def n p b]; exact hu.div_const (p + sys.circuitPower n)

/-- Strict positivity $\nabla_{B_n} \varphi_n(p, B) > 0$ for $p > 0, B > 0$, and
$r_{n,\mathrm{s}}(p, B) > 0$. -/
theorem deriv_userUEE_bandwidth_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {p B : ℝ} (hp : 0 < p) (hB : 0 < B)
    (hrs : 0 < sys.secrecyRate n p B) :
    0 < deriv (fun b : ℝ ↦ sys.userUEE n p b) B := by
  rw [(sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n hp.le hB hrs).deriv]
  exact div_pos (mul_pos (hcond2.deriv_pos n _ hrs) (logb_two_sub_div_pos
    (div_pos (mul_pos (hwf.channelGain_pos n) hp) (mul_pos (hwf.noisePSD_pos n) hB))))
    (sys.add_circuitPower_pos hwf n hp.le)

/-- Antitonicity of $B \mapsto \nabla_{B_n} \varphi_n(p, B)$ on
$\{B > 0 \mid r_{n,\mathrm{s}}(p, B) > 0\}$ for $p \ge 0$. -/
theorem antitoneOn_deriv_userUEE_bandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {p : ℝ} (hp : 0 ≤ p) :
    AntitoneOn (fun B : ℝ ↦ deriv (fun b : ℝ ↦ sys.userUEE n p b) B)
      {B : ℝ | 0 < B ∧ 0 < sys.secrecyRate n p B} := by
  have hconc := sys.concaveOn_userUEE_bandwidth hwf hcond2 n hp
  intro B₁ hB₁ B₂ hB₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hg₁ := concaveOn_le_add_fderiv hconc hB₁ hB₂
      (sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n hp hB₁.1 hB₁.2).differentiableAt
    have hg₂ := concaveOn_le_add_fderiv hconc hB₂ hB₁
      (sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n hp hB₂.1 hB₂.2).differentiableAt
    rw [fderiv_eq_smul_deriv, smul_eq_mul] at hg₁ hg₂; nlinarith [sub_pos.mpr hlt]

/-- Karush–Kuhn–Tucker conditions for the fixed-$\bm{p}$ convex bandwidth optimization
subproblem. -/
structure IsBandwidthOnlyKKT (sys : FDMANetwork N) (p B α : Fin N → ℝ) (ζ : ℝ) : Prop where
  /-- Primal feasibility of $\bm{B}$ for fixed $\bm{p}$. -/
  primal_feasible : sys.IsFeasibleBandwidthOnly p B
  /-- Stationarity with respect to $B_n$. -/
  stationarity_B : ∀ n : Fin N,
    -sys.priorityWeight n * deriv (fun b ↦ sys.userUEE n (p n) b) (B n) - α n + ζ = 0
  /-- Complementary slackness for $\alpha_n$ on $B_n^{\min}(p_n) - B_n \le 0$. -/
  compl_alpha : ∀ n : Fin N, α n * (sys.minBandwidthGivenP n (p n) - B n) = 0
  /-- Complementary slackness for $\zeta$ on $\sum_n B_n - B_{\mathrm{total}} \le 0$. -/
  compl_zeta : ζ * (∑ n : Fin N, B n - sys.bTotal) = 0
  /-- Dual non-negativity $\alpha_n \ge 0$. -/
  alpha_nonneg : ∀ n : Fin N, 0 ≤ α n
  /-- Dual non-negativity $\zeta \ge 0$. -/
  zeta_nonneg : 0 ≤ ζ

/-- Strict positivity $\zeta > 0$ at any `IsBandwidthOnlyKKT` point when $N > 0$. -/
theorem zeta_pos_of_isBandwidthOnlyKKT (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N)
    {p B α : Fin N → ℝ} {ζ : ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (hrs : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n))
    (hkkt : sys.IsBandwidthOnlyKKT p B α ζ) : 0 < ζ := by
  let n₀ : Fin N := ⟨0, hN⟩
  have hp₀ := sys.power_pos_of_rate_ge_minRate hcond1 n₀ (hp n₀) (hkkt.primal_feasible.2.2 n₀)
  have hd_pos := sys.deriv_userUEE_bandwidth_pos hwf hcond2 n₀ hp₀
    (hkkt.primal_feasible.1 n₀) (hrs n₀)
  nlinarith [hwf.priorityWeight_pos n₀, hkkt.alpha_nonneg n₀, hkkt.stationarity_B n₀]

/-- Full total-bandwidth utilization $\sum_{n \in \mathcal{N}} B_n = B_{\mathrm{total}}$ at any
`IsBandwidthOnlyKKT` point when $N > 0$. -/
theorem sum_bandwidth_eq_bTotal_of_isBandwidthOnlyKKT (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N)
    {p B α : Fin N → ℝ} {ζ : ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (hrs : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n))
    (hkkt : sys.IsBandwidthOnlyKKT p B α ζ) : ∑ n : Fin N, B n = sys.bTotal :=
  sub_eq_zero.mp ((mul_eq_zero.mp hkkt.compl_zeta).resolve_left
    (sys.zeta_pos_of_isBandwidthOnlyKKT hwf hcond1 hcond2 hN hp hrs hkkt).ne')

/-- Active/inactive multiplier dichotomy for each user $n$ at an `IsBandwidthOnlyKKT` point. -/
theorem bandwidthOnlyKKT_cases (sys : FDMANetwork N) {p B α : Fin N → ℝ} {ζ : ℝ}
    (hkkt : sys.IsBandwidthOnlyKKT p B α ζ) (n : Fin N) :
    (α n = 0 ∧ sys.priorityWeight n * deriv (fun b ↦ sys.userUEE n (p n) b) (B n) = ζ) ∨
      (0 < α n ∧ B n = sys.minBandwidthGivenP n (p n) ∧
        sys.priorityWeight n * deriv (fun b ↦ sys.userUEE n (p n) b) (B n) < ζ) := by
  rcases eq_or_lt_of_le (hkkt.alpha_nonneg n) with h0 | hpos
  · exact Or.inl ⟨h0.symm, by linarith [hkkt.stationarity_B n]⟩
  · exact Or.inr ⟨hpos, by linarith [(mul_eq_zero.mp (hkkt.compl_alpha n)).resolve_left hpos.ne'],
      by linarith [hkkt.stationarity_B n]⟩

/-- Global optimality of any `IsBandwidthOnlyKKT` solution over all feasible $\bm{B}'$. -/
theorem isGlobalOpt_bandwidthOnly_of_kkt (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    {p B α : Fin N → ℝ} {ζ : ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (hrs : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n))
    (hkkt : sys.IsBandwidthOnlyKKT p B α ζ) :
    ∀ B' : Fin N → ℝ, sys.IsFeasibleBandwidthOnly p B' →
      sys.weightedSumUEE p B' ≤ sys.weightedSumUEE p B := by
  intro B' hfeas'
  have huser : ∀ n : Fin N,
      sys.priorityWeight n * sys.userUEE n (p n) (B' n) -
        sys.priorityWeight n * sys.userUEE n (p n) (B n) ≤ ζ * (B' n - B n) := fun n ↦ by
    obtain ⟨hp_pos, hcap⟩ := sys.minRate_lt_asymptotic_cap_of_rate_ge_minRate hwf hcond1 n (hp n)
      (hkkt.primal_feasible.1 n) (hkkt.primal_feasible.2.2 n)
    have hB'_ge := (sys.transmissionRate_ge_minRate_iff_ge_minBandwidthGivenP hwf hcond1 n hp_pos
      hcap (hfeas'.1 n)).mp (hfeas'.2.2 n)
    have hgrad := concaveOn_le_add_fderiv
      (sys.concaveOn_userUEE_bandwidth_minRate hwf hcond1 hcond2 hbdry n (hp n))
      (x₁ := B n) ⟨hkkt.primal_feasible.1 n, hkkt.primal_feasible.2.2 n⟩
      (x₂ := B' n) ⟨hfeas'.1 n, hfeas'.2.2 n⟩
      (sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n (hp n)
        (hkkt.primal_feasible.1 n) (hrs n)).differentiableAt
    rw [fderiv_eq_smul_deriv, smul_eq_mul] at hgrad
    have hmul := mul_le_mul_of_nonneg_left
      (show sys.userUEE n (p n) (B' n) - sys.userUEE n (p n) (B n) ≤
        deriv (fun b ↦ sys.userUEE n (p n) b) (B n) * (B' n - B n) by linarith)
      (hwf.priorityWeight_pos n).le
    have hα_term : 0 ≤ α n * (B' n - B n) := by
      have h0 := mul_nonneg (hkkt.alpha_nonneg n) (sub_nonneg.mpr hB'_ge)
      linarith [hkkt.compl_alpha n,
        show α n * (B' n - sys.minBandwidthGivenP n (p n)) +
          α n * (sys.minBandwidthGivenP n (p n) - B n) = α n * (B' n - B n) by ring]
    calc sys.priorityWeight n * sys.userUEE n (p n) (B' n) -
            sys.priorityWeight n * sys.userUEE n (p n) (B n)
        ≤ sys.priorityWeight n * (deriv (fun b ↦ sys.userUEE n (p n) b) (B n) * (B' n - B n)) +
            α n * (B' n - B n) := by linarith
      _ = ζ * (B' n - B n) := by linear_combination -(B' n - B n) * hkkt.stationarity_B n
  have hsum_le : sys.weightedSumUEE p B' - sys.weightedSumUEE p B ≤
      ∑ n : Fin N, ζ * (B' n - B n) := by
    simp only [weightedSumUEE_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun n _ ↦ huser n
  have hζ_nonpos : ∑ n : Fin N, ζ * (B' n - B n) ≤ 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      show ζ * (∑ n : Fin N, B' n - ∑ n : Fin N, B n) =
        ζ * (∑ n : Fin N, B' n - sys.bTotal) - ζ * (∑ n : Fin N, B n - sys.bTotal) by ring,
      hkkt.compl_zeta, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hkkt.zeta_nonneg (sub_nonpos.mpr hfeas'.2.1)
  linarith

/-! ### 2. Marginal Bandwidth Response, Waterfilling Demand, and Bisection Search (App. C.2) -/

/-- For $p > 0$, $B \mapsto \nabla_{B_n} \varphi_n(p, B)$ is strictly decreasing on
$\{B > 0 \mid r_{n,\mathrm{s}}(p, B) > 0\}$. -/
theorem strictAntiOn_deriv_userUEE_bandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (fun B : ℝ ↦ deriv (fun b : ℝ ↦ sys.userUEE n p b) B)
      {B : ℝ | 0 < B ∧ 0 < sys.secrecyRate n p B} := by
  intro B₁ hB₁ B₂ hB₂ hlt
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  dsimp only
  rw [(sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n hp.le hB₁.1 hB₁.2).deriv,
    (sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n hp.le hB₂.1 hB₂.2).deriv]
  set x₁ := sys.channelGain n * p / (sys.noisePSD n * B₁)
  set x₂ := sys.channelGain n * p / (sys.noisePSD n * B₂)
  have hx₂_pos : 0 < x₂ := div_pos (mul_pos hg hp) (mul_pos hσ hB₂.1)
  have hx_lt : x₂ < x₁ := div_lt_div_of_pos_left (mul_pos hg hp) (mul_pos hσ hB₁.1)
    (mul_lt_mul_of_pos_left hlt hσ)
  have hψ_pos := logb_two_sub_div_pos hx₂_pos
  have hψ_lt := strictMonoOn_logb_two_sub_div hx₂_pos (hx₂_pos.trans hx_lt) hx_lt
  have hr_lt : sys.secrecyRate n p B₁ < sys.secrecyRate n p B₂ := by
    simp only [secrecyRate_def]
    exact sub_lt_sub_right (sys.strictMonoOn_transmissionRate_bandwidth hwf n hp hB₁.1 hB₂.1 hlt) _
  have hdf_le := hcond2.antitoneOn_deriv_Ioi n hB₁.2 hB₂.2 hr_lt.le
  have hdf₂_pos := hcond2.deriv_pos n _ hB₂.2
  exact div_lt_div_of_pos_right (by nlinarith) (sys.add_circuitPower_pos hwf n hp.le)

/-- Continuity of $B \mapsto \nabla_{B_n} \varphi_n(p, B)$ on
$\{B > 0 \mid r_{n,\mathrm{s}}(p, B) > 0\}$. -/
theorem continuousOn_deriv_userUEE_bandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun B : ℝ ↦ deriv (fun b : ℝ ↦ sys.userUEE n p b) B)
      {B : ℝ | 0 < B ∧ 0 < sys.secrecyRate n p B} := by
  let D : Set ℝ := {B : ℝ | 0 < B ∧ 0 < sys.secrecyRate n p B}
  have hrs_cont : ContinuousOn (fun B : ℝ ↦ sys.secrecyRate n p B) D := fun B hB ↦
    ((sys.hasDerivAt_transmissionRate_bandwidth hwf n hp hB.1).sub_const _).continuousAt
      |>.continuousWithinAt
  have hdf_Ioi : ContinuousOn (deriv (sys.utilityFun n)) (Ioi (0 : ℝ)) := fun x hx ↦
    (hcond2.second_differentiableOn_Ioi n x hx).continuousAt.continuousWithinAt
  have hdf_cont : ContinuousOn (fun B : ℝ ↦ deriv (sys.utilityFun n) (sys.secrecyRate n p B)) D :=
    hdf_Ioi.comp hrs_cont fun _ hB ↦ hB.2
  have hψ_Ioi : ContinuousOn (fun x : ℝ ↦ Real.logb 2 (1 + x) - x / ((1 + x) * Real.log 2))
      (Ioi (-1 : ℝ)) := fun x hx ↦
    (hasDerivAt_logb_two_sub_div hx).continuousAt.continuousWithinAt
  have hrat : ContinuousOn (fun B : ℝ ↦ sys.channelGain n * p / (sys.noisePSD n * B)) D :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun B hB ↦
      mul_ne_zero (hwf.noisePSD_pos n).ne' hB.1.ne'
  have hψ_cont := hψ_Ioi.comp hrat fun B hB ↦ by
    simp only [mem_Ioi]
    linarith [div_nonneg (mul_nonneg (hwf.channelGain_pos n).le hp)
      (mul_pos (hwf.noisePSD_pos n) hB.1).le]
  refine ((hdf_cont.mul hψ_cont).div_const (p + sys.circuitPower n)).congr fun B hB ↦ ?_
  exact (sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n hp hB.1 hB.2).deriv

/-- Infinite-bandwidth limit $\lim_{B \to \infty} \nabla_{B_n} \varphi_n(p, B) = 0$ whenever a
positive-secrecy bandwidth $B_0 > 0$ exists. -/
theorem tendsto_deriv_userUEE_bandwidth_atTop_zero (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {p : ℝ} (hp : 0 ≤ p)
    (hex : ∃ B₀ : ℝ, 0 < B₀ ∧ 0 < sys.secrecyRate n p B₀) :
    Tendsto (fun B : ℝ ↦ deriv (fun b : ℝ ↦ sys.userUEE n p b) B) atTop (𝓝 0) := by
  obtain ⟨B₀, hB₀_pos, hr₀_pos⟩ := hex
  set r₀ := sys.secrecyRate n p B₀; set c := sys.channelGain n * p / sys.noisePSD n
  set K := deriv (sys.utilityFun n) r₀ / (p + sys.circuitPower n)
  let ψ : ℝ → ℝ := fun t ↦ Real.logb 2 (1 + t) - t / ((1 + t) * Real.log 2)
  have hψ0 : Tendsto (fun B : ℝ ↦ K * ψ (c / B)) atTop (𝓝 0) := by
    have h1 : Tendsto ψ (𝓝 0) (𝓝 0) := by
      simpa [ψ] using
        (hasDerivAt_logb_two_sub_div (by norm_num : (-1 : ℝ) < 0)).continuousAt.tendsto
    simpa using (h1.comp (tendsto_const_nhds.div_atTop tendsto_id)).const_mul K
  have hrs_ge_of : ∀ {B : ℝ}, B₀ ≤ B → 0 < B ∧ r₀ ≤ sys.secrecyRate n p B := fun {B} hB ↦ by
    have hB_pos : 0 < B := lt_of_lt_of_le hB₀_pos hB
    refine ⟨hB_pos, ?_⟩
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp [r₀, secrecyRate_def, transmissionRate_def]
    · simp only [r₀, secrecyRate_def]
      linarith [(sys.strictMonoOn_transmissionRate_bandwidth hwf n hp_pos).monotoneOn
        hB₀_pos hB_pos hB]
  have hev := eventually_ge_atTop B₀
  refine squeeze_zero' (hev.mono fun B hB ↦ ?_) (hev.mono fun B hB ↦ ?_) hψ0
  · obtain ⟨hB_pos, hrs_ge⟩ := hrs_ge_of hB
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · rw [(sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n le_rfl hB_pos
        (lt_of_lt_of_le hr₀_pos hrs_ge)).deriv]; simp
    · exact (sys.deriv_userUEE_bandwidth_pos hwf hcond2 n hp_pos hB_pos
        (lt_of_lt_of_le hr₀_pos hrs_ge)).le
  · obtain ⟨hB_pos, hrs_ge⟩ := hrs_ge_of hB
    have hrs_pos := lt_of_lt_of_le hr₀_pos hrs_ge
    rw [(sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n hp hB_pos hrs_pos).deriv,
      show sys.channelGain n * p / (sys.noisePSD n * B) = c / B by dsimp [c]; ring]
    have hψ_nn : 0 ≤ ψ (c / B) := by
      rcases eq_or_lt_of_le hp with rfl | hp_pos
      · simp [ψ, c]
      · exact (logb_two_sub_div_pos (div_pos
          (div_pos (mul_pos (hwf.channelGain_pos n) hp_pos) (hwf.noisePSD_pos n)) hB_pos)).le
    dsimp only [K]; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hcond2.antitoneOn_deriv_Ioi n hr₀_pos hrs_pos hrs_ge) hψ_nn)
      (sys.add_circuitPower_pos hwf n hp).le

/-- Unclipped marginal bandwidth response $\widehat{B_n}(\zeta)$ solving
$c_n \nabla_{B_n} \varphi_n(p, B) = \zeta$ on $\{B > 0 \mid r_{n,\mathrm{s}}(p, B) > 0\}$, with
fallback $0$ when no such positive-secrecy root exists. -/
def hatBandwidth (sys : FDMANetwork N) (n : Fin N) (p ζ : ℝ) : ℝ := by
  classical
  exact if h : ∃ B : ℝ, 0 < B ∧ 0 < sys.secrecyRate n p B ∧
      sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n p b) B = ζ
    then Classical.choose h else 0

/-- Specification of `hatBandwidth` when a positive-secrecy root exists. -/
theorem hatBandwidth_of_exists (sys : FDMANetwork N) (n : Fin N) {p ζ : ℝ}
    (h : ∃ B : ℝ, 0 < B ∧ 0 < sys.secrecyRate n p B ∧
      sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n p b) B = ζ) :
    0 < sys.hatBandwidth n p ζ ∧ 0 < sys.secrecyRate n p (sys.hatBandwidth n p ζ) ∧
      sys.priorityWeight n *
        deriv (fun b : ℝ ↦ sys.userUEE n p b) (sys.hatBandwidth n p ζ) = ζ := by
  classical simp only [hatBandwidth, h, ↓reduceDIte]; exact Classical.choose_spec h

/-- Fallback value `hatBandwidth = 0` when no positive-secrecy root exists. -/
theorem hatBandwidth_of_not_exists (sys : FDMANetwork N) (n : Fin N) {p ζ : ℝ}
    (h : ¬ ∃ B : ℝ, 0 < B ∧ 0 < sys.secrecyRate n p B ∧
      sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n p b) B = ζ) :
    sys.hatBandwidth n p ζ = 0 := by
  classical simp only [hatBandwidth, h, ↓reduceDIte]

/-- Non-negativity of `hatBandwidth`. -/
theorem hatBandwidth_nonneg (sys : FDMANetwork N) (n : Fin N) (p ζ : ℝ) :
    0 ≤ sys.hatBandwidth n p ζ := by
  by_cases h : ∃ B : ℝ, 0 < B ∧ 0 < sys.secrecyRate n p B ∧
      sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n p b) B = ζ
  · exact (sys.hatBandwidth_of_exists n h).1.le
  · rw [sys.hatBandwidth_of_not_exists n h]

/-- Uniqueness of the positive-secrecy root: if $B > 0$ with $r_{n,\mathrm{s}}(p, B) > 0$ satisfies
$c_n \nabla_{B_n} \varphi_n(p, B) = \zeta$ for $p > 0$, then `hatBandwidth n p ζ = B`. -/
theorem hatBandwidth_eq_of_eq (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {p B ζ : ℝ} (hp : 0 < p) (hB : 0 < B)
    (hrs : 0 < sys.secrecyRate n p B)
    (heq : sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n p b) B = ζ) :
    sys.hatBandwidth n p ζ = B := by
  obtain ⟨hpos, hrs', heq'⟩ := sys.hatBandwidth_of_exists n ⟨B, hB, hrs, heq⟩
  exact (sys.strictAntiOn_deriv_userUEE_bandwidth hwf hcond2 n hp).injOn
    ⟨hpos, hrs'⟩ ⟨hB, hrs⟩ (mul_left_cancel₀ (hwf.priorityWeight_pos n).ne' (heq'.trans heq.symm))

/-- Strict decrease of $\zeta \mapsto \widehat{B_n}(\zeta)$ across the set of multipliers admitting
a positive-secrecy root. -/
theorem strictAntiOn_hatBandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (sys.hatBandwidth n p)
      {ζ : ℝ | ∃ B : ℝ, 0 < B ∧ 0 < sys.secrecyRate n p B ∧
        sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n p b) B = ζ} := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ hlt
  obtain ⟨hB₁, hrs₁, heq₁⟩ := sys.hatBandwidth_of_exists n hζ₁
  obtain ⟨hB₂, hrs₂, heq₂⟩ := sys.hatBandwidth_of_exists n hζ₂
  by_contra hle; push Not at hle
  have hd_le := (sys.strictAntiOn_deriv_userUEE_bandwidth hwf hcond2 n hp).antitoneOn
    ⟨hB₁, hrs₁⟩ ⟨hB₂, hrs₂⟩ hle
  nlinarith [hwf.priorityWeight_pos n]

/-- Clipped waterfilling bandwidth response $\max\{\widehat{B_n}(\zeta), B_n^{\min}(p)\}$. -/
def clippedHatBandwidth (sys : FDMANetwork N) (n : Fin N) (p ζ : ℝ) : ℝ :=
  max (sys.hatBandwidth n p ζ) (sys.minBandwidthGivenP n p)

/-- Definitional unfolding of `clippedHatBandwidth`. -/
theorem clippedHatBandwidth_def (sys : FDMANetwork N) (n : Fin N) (p ζ : ℝ) :
    sys.clippedHatBandwidth n p ζ =
      max (sys.hatBandwidth n p ζ) (sys.minBandwidthGivenP n p) := rfl

/-- `clippedHatBandwidth` is bounded below by `minBandwidthGivenP`. -/
theorem minBandwidthGivenP_le_clippedHatBandwidth (sys : FDMANetwork N) (n : Fin N) (p ζ : ℝ) :
    sys.minBandwidthGivenP n p ≤ sys.clippedHatBandwidth n p ζ :=
  le_max_right _ _

/-- Aggregate bandwidth demand $F(\zeta) := \sum_{n \in \mathcal{N}} \max\{\widehat{B_n}(\zeta),
B_n^{\min}(p_n)\}$. -/
def bandwidthDemandFn (sys : FDMANetwork N) (p : Fin N → ℝ) (ζ : ℝ) : ℝ :=
  ∑ n : Fin N, sys.clippedHatBandwidth n (p n) ζ

/-- Definitional unfolding of `bandwidthDemandFn`. -/
theorem bandwidthDemandFn_def (sys : FDMANetwork N) (p : Fin N → ℝ) (ζ : ℝ) :
    sys.bandwidthDemandFn p ζ = ∑ n : Fin N, sys.clippedHatBandwidth n (p n) ζ := rfl

/-- At any `IsBandwidthOnlyKKT` point with positive secrecy rates, each user's bandwidth equals
`clippedHatBandwidth n (p n) ζ`. -/
theorem eq_clippedHatBandwidth_of_isBandwidthOnlyKKT (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    {p B α : Fin N → ℝ} {ζ : ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (hrs : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n))
    (hkkt : sys.IsBandwidthOnlyKKT p B α ζ) (n : Fin N) :
    B n = sys.clippedHatBandwidth n (p n) ζ := by
  obtain ⟨hp_pos, hcap⟩ := sys.minRate_lt_asymptotic_cap_of_rate_ge_minRate hwf hcond1 n (hp n)
    (hkkt.primal_feasible.1 n) (hkkt.primal_feasible.2.2 n)
  have hBn_ge := (sys.transmissionRate_ge_minRate_iff_ge_minBandwidthGivenP hwf hcond1 n hp_pos
    hcap (hkkt.primal_feasible.1 n)).mp (hkkt.primal_feasible.2.2 n)
  rw [clippedHatBandwidth_def]
  rcases sys.bandwidthOnlyKKT_cases hkkt n with ⟨_, heq⟩ | ⟨_, hBmin, hlt⟩
  · rw [sys.hatBandwidth_eq_of_eq hwf hcond2 n hp_pos (hkkt.primal_feasible.1 n) (hrs n) heq,
      max_eq_left hBn_ge]
  · rw [← hBmin]; refine (max_eq_right ?_).symm
    by_cases hex : ∃ b : ℝ, 0 < b ∧ 0 < sys.secrecyRate n (p n) b ∧
        sys.priorityWeight n * deriv (fun q : ℝ ↦ sys.userUEE n (p n) q) b = ζ
    · obtain ⟨hb_pos, hrs_b, heq_b⟩ := sys.hatBandwidth_of_exists n hex
      by_contra hgt; push Not at hgt
      have hd_le := (sys.strictAntiOn_deriv_userUEE_bandwidth hwf hcond2 n hp_pos).antitoneOn
        ⟨hkkt.primal_feasible.1 n, hrs n⟩ ⟨hb_pos, hrs_b⟩ hgt.le
      nlinarith [hwf.priorityWeight_pos n]
    · rw [sys.hatBandwidth_of_not_exists n hex]; exact (hkkt.primal_feasible.1 n).le

/-- At any `IsBandwidthOnlyKKT` point with $N > 0$ and positive secrecy rates, the aggregate demand
`bandwidthDemandFn p ζ` equals $B_{\mathrm{total}}$. -/
theorem bandwidthDemandFn_eq_bTotal_of_isBandwidthOnlyKKT (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N)
    {p B α : Fin N → ℝ} {ζ : ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (hrs : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n))
    (hkkt : sys.IsBandwidthOnlyKKT p B α ζ) :
    sys.bandwidthDemandFn p ζ = sys.bTotal := by
  rw [bandwidthDemandFn_def, ← Finset.sum_congr rfl fun n _ ↦
    sys.eq_clippedHatBandwidth_of_isBandwidthOnlyKKT hwf hcond1 hcond2 hp hrs hkkt n]
  exact sys.sum_bandwidth_eq_bTotal_of_isBandwidthOnlyKKT hwf hcond1 hcond2 hN hp hrs hkkt

private lemma secrecyRate_pos_of_ge_minBandwidthGivenP (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (n : Fin N) {p B : ℝ}
    (hp : 0 < p) (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2))
    (heaves : sys.eavesdropRate n < sys.minRate n) (hge : sys.minBandwidthGivenP n p ≤ B) :
    0 < B ∧ 0 < sys.secrecyRate n p B := by
  have hB_pos := lt_of_lt_of_le (sys.minBandwidthGivenP_pos_and_eq hwf hcond1 n hp hcap).1 hge
  have hrate := (sys.transmissionRate_ge_minRate_iff_ge_minBandwidthGivenP hwf hcond1 n hp hcap
    hB_pos).mpr hge
  exact ⟨hB_pos, by rw [secrecyRate_def]; linarith⟩

private lemma strictAntiOn_marginal_ge_min (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {p : ℝ}
    (hp : 0 < p) (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2))
    (heaves : sys.eavesdropRate n < sys.minRate n) :
    StrictAntiOn (fun B : ℝ ↦ sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n p b) B)
      (Ici (sys.minBandwidthGivenP n p)) := fun _ hB₁ _ hB₂ hlt ↦
  mul_lt_mul_of_pos_left (sys.strictAntiOn_deriv_userUEE_bandwidth hwf hcond2 n hp
    (sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n hp hcap heaves hB₁)
    (sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n hp hcap heaves hB₂) hlt)
    (hwf.priorityWeight_pos n)

/-- For $0 < \zeta \le c_n \nabla_{B_n} \varphi_n(p, B_n^{\min}(p))$, `clippedHatBandwidth` equals
`hatBandwidth` and solves $c_n \nabla_{B_n} \varphi_n(p, B) = \zeta$. -/
theorem clippedHatBandwidth_of_le_marginalMin (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {p ζ : ℝ}
    (hp : 0 < p) (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2))
    (heaves : sys.eavesdropRate n < sys.minRate n) (hζ_pos : 0 < ζ)
    (hζ_le : ζ ≤ sys.priorityWeight n *
      deriv (fun b : ℝ ↦ sys.userUEE n p b) (sys.minBandwidthGivenP n p)) :
    sys.clippedHatBandwidth n p ζ = sys.hatBandwidth n p ζ ∧
      sys.priorityWeight n *
        deriv (fun b : ℝ ↦ sys.userUEE n p b) (sys.clippedHatBandwidth n p ζ) = ζ := by
  set Bmin := sys.minBandwidthGivenP n p
  obtain ⟨hBmin_pos, hrs_min⟩ := sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n hp hcap
    heaves le_rfl
  let g : ℝ → ℝ := fun B ↦ sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n p b) B
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (sys.tendsto_deriv_userUEE_bandwidth_atTop_zero hwf hcond2 n hp.le
      ⟨Bmin, hBmin_pos, hrs_min⟩).const_mul (sys.priorityWeight n)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hg_tend.eventually (Iio_mem_nhds hζ_pos))
  set Bhi := max Bmin M
  have hg_cont : ContinuousOn g (Icc Bmin Bhi) :=
    continuousOn_const.mul ((sys.continuousOn_deriv_userUEE_bandwidth hwf hcond2 n hp.le).mono
      fun _ hB ↦ sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n hp hcap heaves hB.1)
  obtain ⟨B, hB_mem, hB_eq⟩ := intermediate_value_Icc' (le_max_left Bmin M) hg_cont
    ⟨(hM Bhi (le_max_right _ _)).le, hζ_le⟩
  obtain ⟨hB_pos, hrs_B⟩ := sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n hp hcap
    heaves hB_mem.1
  have hhat := sys.hatBandwidth_eq_of_eq hwf hcond2 n hp hB_pos hrs_B hB_eq
  have hclip : sys.clippedHatBandwidth n p ζ = B := by
    rw [clippedHatBandwidth_def, hhat, max_eq_left hB_mem.1]
  exact ⟨hclip.trans hhat.symm, hclip ▸ hB_eq⟩

/-- For $\zeta \ge c_n \nabla_{B_n} \varphi_n(p, B_n^{\min}(p))$, `clippedHatBandwidth` is clipped
to $B_n^{\min}(p)$. -/
theorem clippedHatBandwidth_of_marginalMin_le (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {p ζ : ℝ}
    (hp : 0 < p) (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2))
    (heaves : sys.eavesdropRate n < sys.minRate n)
    (hζ_ge : sys.priorityWeight n *
      deriv (fun b : ℝ ↦ sys.userUEE n p b) (sys.minBandwidthGivenP n p) ≤ ζ) :
    sys.clippedHatBandwidth n p ζ = sys.minBandwidthGivenP n p := by
  obtain ⟨hBmin_pos, hrs_min⟩ := sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n hp hcap
    heaves le_rfl
  rw [clippedHatBandwidth_def]; refine max_eq_right ?_
  by_cases hex : ∃ b : ℝ, 0 < b ∧ 0 < sys.secrecyRate n p b ∧
      sys.priorityWeight n * deriv (fun q : ℝ ↦ sys.userUEE n p q) b = ζ
  · obtain ⟨hb_pos, hrs_b, heq_b⟩ := sys.hatBandwidth_of_exists n hex
    by_contra hgt; push Not at hgt
    have hd_lt := sys.strictAntiOn_deriv_userUEE_bandwidth hwf hcond2 n hp
      ⟨hBmin_pos, hrs_min⟩ ⟨hb_pos, hrs_b⟩ hgt
    nlinarith [hwf.priorityWeight_pos n]
  · rw [sys.hatBandwidth_of_not_exists n hex]; exact hBmin_pos.le

private lemma strict_clippedHatBandwidth_of_gt_min (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {p ζ₁ ζ₂ : ℝ}
    (hp : 0 < p) (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2))
    (heaves : sys.eavesdropRate n < sys.minRate n) (hζ₁ : 0 < ζ₁) (hlt : ζ₁ < ζ₂)
    (hgt_min : sys.minBandwidthGivenP n p < sys.clippedHatBandwidth n p ζ₁) :
    sys.clippedHatBandwidth n p ζ₂ < sys.clippedHatBandwidth n p ζ₁ := by
  set ζmin := sys.priorityWeight n *
    deriv (fun b : ℝ ↦ sys.userUEE n p b) (sys.minBandwidthGivenP n p)
  have hζ₁_lt : ζ₁ < ζmin := by
    by_contra hge; push Not at hge
    linarith [sys.clippedHatBandwidth_of_marginalMin_le hwf hcond1 hcond2 n hp hcap heaves hge]
  rcases le_or_gt ζmin ζ₂ with hge₂ | hlt₂
  · rwa [sys.clippedHatBandwidth_of_marginalMin_le hwf hcond1 hcond2 n hp hcap heaves hge₂]
  · obtain ⟨_, heq₁⟩ := sys.clippedHatBandwidth_of_le_marginalMin hwf hcond1 hcond2 n hp hcap
      heaves hζ₁ hζ₁_lt.le
    obtain ⟨_, heq₂⟩ := sys.clippedHatBandwidth_of_le_marginalMin hwf hcond1 hcond2 n hp hcap
      heaves (hζ₁.trans hlt) hlt₂.le
    by_contra hle; push Not at hle
    linarith [(sys.strictAntiOn_marginal_ge_min hwf hcond1 hcond2 n hp hcap heaves).antitoneOn
      hgt_min.le (sys.minBandwidthGivenP_le_clippedHatBandwidth n p ζ₂) hle]

/-- Antitonicity of $\zeta \mapsto \mathrm{clippedHatBandwidth}\ n\ p\ \zeta$ on $(0, \infty)$. -/
theorem antitoneOn_clippedHatBandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {p : ℝ}
    (hp : 0 < p) (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2))
    (heaves : sys.eavesdropRate n < sys.minRate n) :
    AntitoneOn (sys.clippedHatBandwidth n p) (Ioi (0 : ℝ)) := by
  intro ζ₁ hζ₁ ζ₂ _ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le (sys.minBandwidthGivenP_le_clippedHatBandwidth n p ζ₁) with heq | hgt
    · have hge_min : sys.priorityWeight n *
          deriv (fun b : ℝ ↦ sys.userUEE n p b) (sys.minBandwidthGivenP n p) ≤ ζ₁ := by
        by_contra hlt_min; push Not at hlt_min
        obtain ⟨_, heq₁⟩ := sys.clippedHatBandwidth_of_le_marginalMin hwf hcond1 hcond2 n hp hcap
          heaves hζ₁ hlt_min.le
        rw [← heq] at heq₁; linarith
      rw [← heq, sys.clippedHatBandwidth_of_marginalMin_le hwf hcond1 hcond2 n hp hcap heaves
        (hge_min.trans hlt.le)]
    · exact (sys.strict_clippedHatBandwidth_of_gt_min hwf hcond1 hcond2 n hp hcap heaves
        hζ₁ hlt hgt).le

/-- Antitonicity of the aggregate waterfilling demand $F(\zeta)$ on $(0, \infty)$. -/
theorem antitoneOn_bandwidthDemandFn (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n) :
    AntitoneOn (sys.bandwidthDemandFn p) (Ioi (0 : ℝ)) := fun _ hζ₁ _ hζ₂ hle ↦
  Finset.sum_le_sum fun n _ ↦
    sys.antitoneOn_clippedHatBandwidth hwf hcond1 hcond2 n (hp n) (hcap n) (heaves n) hζ₁ hζ₂ hle

/-- Continuity of $\zeta \mapsto \mathrm{clippedHatBandwidth}\ n\ p\ \zeta$ on $(0, \infty)$. -/
theorem continuousOn_clippedHatBandwidth (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {p : ℝ}
    (hp : 0 < p) (hcap : sys.minRate n < sys.channelGain n * p / (sys.noisePSD n * Real.log 2))
    (heaves : sys.eavesdropRate n < sys.minRate n) :
    ContinuousOn (sys.clippedHatBandwidth n p) (Ioi (0 : ℝ)) := by
  intro ζ₀ hζ₀; refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  set Bmin := sys.minBandwidthGivenP n p; set B₀ := sys.clippedHatBandwidth n p ζ₀
  let g : ℝ → ℝ := fun B ↦ sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n p b) B
  have hg_anti := sys.strictAntiOn_marginal_ge_min hwf hcond1 hcond2 n hp hcap heaves
  have hBmin_le_B₀ : Bmin ≤ B₀ := sys.minBandwidthGivenP_le_clippedHatBandwidth n p ζ₀
  have hclip_g : ∀ {B : ℝ}, Bmin ≤ B → 0 < g B ∧ sys.clippedHatBandwidth n p (g B) = B :=
    fun {B} hge ↦ by
      obtain ⟨hB_pos, hrs_B⟩ := sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n hp hcap
        heaves hge
      exact ⟨mul_pos (hwf.priorityWeight_pos n)
        (sys.deriv_userUEE_bandwidth_pos hwf hcond2 n hp hB_pos hrs_B), by
        rw [clippedHatBandwidth_def,
          sys.hatBandwidth_eq_of_eq hwf hcond2 n hp hB_pos hrs_B rfl, max_eq_left hge]⟩
  set bhi := B₀ + ε / 2
  have hbhi_ge : Bmin ≤ bhi := by dsimp [bhi]; linarith
  obtain ⟨hgbhi_pos, hclip_bhi⟩ := hclip_g hbhi_ge
  have hgbhi_lt : g bhi < ζ₀ := by
    rcases le_or_gt ζ₀ (g Bmin) with hle | hgt
    · obtain ⟨_, heq₀⟩ := sys.clippedHatBandwidth_of_le_marginalMin hwf hcond1 hcond2 n hp hcap
        heaves hζ₀ hle
      exact (hg_anti hBmin_le_B₀ hbhi_ge (by dsimp [bhi]; linarith)).trans_eq heq₀
    · exact (hg_anti le_rfl hbhi_ge (by dsimp [bhi]; linarith)).trans hgt
  have hanti := sys.antitoneOn_clippedHatBandwidth hwf hcond1 hcond2 n hp hcap heaves
  rcases le_or_gt (B₀ - ε / 2) Bmin with hlo_le | hlo_gt
  · refine ⟨ζ₀ - g bhi, sub_pos.mpr hgbhi_lt, fun {ζ} hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢; have hζ_gt : g bhi < ζ := by linarith [(abs_lt.mp hd).1]
    have hup := (hanti hgbhi_pos (hgbhi_pos.trans hζ_gt) hζ_gt.le).trans_eq hclip_bhi
    have hlo := sys.minBandwidthGivenP_le_clippedHatBandwidth n p ζ
    exact abs_lt.mpr ⟨by dsimp [Bmin] at hlo_le; linarith, by dsimp [bhi] at hup; linarith⟩
  · set blo := B₀ - ε / 2
    have hζ₀_lt_min : ζ₀ < g Bmin := by
      by_contra hge; push Not at hge
      have heq := sys.clippedHatBandwidth_of_marginalMin_le hwf hcond1 hcond2 n hp hcap heaves hge
      dsimp [B₀, Bmin] at heq hlo_gt; linarith
    obtain ⟨_, heq₀⟩ := sys.clippedHatBandwidth_of_le_marginalMin hwf hcond1 hcond2 n hp hcap
      heaves hζ₀ hζ₀_lt_min.le
    obtain ⟨_, hclip_blo⟩ := hclip_g hlo_gt.le
    have hζ₀_lt_blo : ζ₀ < g blo :=
      heq₀.symm.trans_lt (hg_anti hlo_gt.le hBmin_le_B₀ (by dsimp [blo]; linarith))
    refine ⟨min (ζ₀ - g bhi) (g blo - ζ₀),
      lt_min (sub_pos.mpr hgbhi_lt) (sub_pos.mpr hζ₀_lt_blo), fun {ζ} hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢; have hζ_abs := abs_lt.mp hd
    have hζ_gt : g bhi < ζ := by linarith [min_le_left (ζ₀ - g bhi) (g blo - ζ₀)]
    have hζ_lt : ζ < g blo := by linarith [min_le_right (ζ₀ - g bhi) (g blo - ζ₀)]
    have hup := (hanti hgbhi_pos (hgbhi_pos.trans hζ_gt) hζ_gt.le).trans_eq hclip_bhi
    have hlo := hclip_blo.symm.trans_le
      (hanti (hgbhi_pos.trans hζ_gt) ((hgbhi_pos.trans hζ_gt).trans hζ_lt) hζ_lt.le)
    exact abs_lt.mpr ⟨by dsimp [blo] at hlo; linarith, by dsimp [bhi] at hup; linarith⟩

/-- Continuity of the aggregate waterfilling demand $F(\zeta)$ on $(0, \infty)$. -/
theorem continuousOn_bandwidthDemandFn (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n) :
    ContinuousOn (sys.bandwidthDemandFn p) (Ioi (0 : ℝ)) :=
  continuousOn_finsetSum Finset.univ fun n _ ↦
    sys.continuousOn_clippedHatBandwidth hwf hcond1 hcond2 n (hp n) (hcap n) (heaves n)

/-- Right-hand limit $\lim_{\zeta \to 0^+} F(\zeta) = \infty$ when $N > 0$. -/
theorem tendsto_bandwidthDemandFn_zero_right (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n) :
    Tendsto (sys.bandwidthDemandFn p) (𝓝[Ioi 0] 0) atTop := by
  let n₀ : Fin N := ⟨0, hN⟩; rw [tendsto_atTop]; intro M
  set Btarget := max M (sys.minBandwidthGivenP n₀ (p n₀)) + 1
  have hge_min : sys.minBandwidthGivenP n₀ (p n₀) ≤ Btarget :=
    (le_max_right _ _).trans (lt_add_one _).le
  obtain ⟨hBt_pos, hrs_t⟩ := sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n₀
    (hp n₀) (hcap n₀) (heaves n₀) hge_min
  set ζt := sys.priorityWeight n₀ * deriv (fun b : ℝ ↦ sys.userUEE n₀ (p n₀) b) Btarget
  have hζt_pos : 0 < ζt := mul_pos (hwf.priorityWeight_pos n₀)
    (sys.deriv_userUEE_bandwidth_pos hwf hcond2 n₀ (hp n₀) hBt_pos hrs_t)
  have hclip_t : sys.clippedHatBandwidth n₀ (p n₀) ζt = Btarget := by
    rw [clippedHatBandwidth_def,
      sys.hatBandwidth_eq_of_eq hwf hcond2 n₀ (hp n₀) hBt_pos hrs_t rfl, max_eq_left hge_min]
  rw [eventually_nhdsWithin_iff]
  filter_upwards [gt_mem_nhds hζt_pos] with ζ hζ_lt hζ_pos
  have hle_n₀ := hclip_t.symm.trans_le (sys.antitoneOn_clippedHatBandwidth hwf hcond1 hcond2 n₀
    (hp n₀) (hcap n₀) (heaves n₀) hζ_pos hζt_pos hζ_lt.le)
  have hsum_ge := Finset.single_le_sum (fun n _ ↦
    (sys.minBandwidthGivenP_pos_and_eq hwf hcond1 n (hp n) (hcap n)).1.le.trans
      (sys.minBandwidthGivenP_le_clippedHatBandwidth n (p n) ζ)) (Finset.mem_univ n₀)
  rw [bandwidthDemandFn_def]; dsimp [Btarget] at hle_n₀
  linarith [le_max_left M (sys.minBandwidthGivenP n₀ (p n₀))]

/-- Above $\sum_{n \in \mathcal{N}} c_n \nabla_{B_n} \varphi_n(p_n, B_n^{\min}(p_n))$, the demand
$F(\zeta)$ equals $\sum_{n \in \mathcal{N}} B_n^{\min}(p_n)$. -/
theorem bandwidthDemandFn_eq_sum_minBandwidth_of_ge (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n) {ζ : ℝ}
    (hζ : ∑ n : Fin N, sys.priorityWeight n *
      deriv (fun b : ℝ ↦ sys.userUEE n (p n) b) (sys.minBandwidthGivenP n (p n)) ≤ ζ) :
    sys.bandwidthDemandFn p ζ = ∑ n : Fin N, sys.minBandwidthGivenP n (p n) := by
  rw [bandwidthDemandFn_def]
  refine Finset.sum_congr rfl fun n _ ↦
    sys.clippedHatBandwidth_of_marginalMin_le hwf hcond1 hcond2 n (hp n) (hcap n) (heaves n) ?_
  refine (Finset.single_le_sum (fun m _ ↦ ?_) (Finset.mem_univ n)).trans hζ
  obtain ⟨hBm, hrs_m⟩ := sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 m (hp m) (hcap m)
    (heaves m) le_rfl
  exact mul_nonneg (hwf.priorityWeight_pos m).le
    (sys.deriv_userUEE_bandwidth_pos hwf hcond2 m (hp m) hBm hrs_m).le

/-- Any multiplier $\zeta > 0$ solving $F(\zeta) = B_{\mathrm{total}}$ generates an
`IsBandwidthOnlyKKT` allocation `B n = clippedHatBandwidth n (p n) ζ` that globally maximizes
`weightedSumUEE p` over `IsFeasibleBandwidthOnly p`. -/
theorem isBandwidthOnlyKKT_of_bandwidthDemandFn_eq (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n) {ζ : ℝ}
    (hζ_pos : 0 < ζ) (hsum : sys.bandwidthDemandFn p ζ = sys.bTotal) :
    let B : Fin N → ℝ := fun n ↦ sys.clippedHatBandwidth n (p n) ζ
    let α : Fin N → ℝ := fun n ↦
      ζ - sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n (p n) b) (B n)
    sys.IsBandwidthOnlyKKT p B α ζ ∧
      ∀ B' : Fin N → ℝ, sys.IsFeasibleBandwidthOnly p B' →
        sys.weightedSumUEE p B' ≤ sys.weightedSumUEE p B := by
  let B : Fin N → ℝ := fun n ↦ sys.clippedHatBandwidth n (p n) ζ
  let α : Fin N → ℝ := fun n ↦
    ζ - sys.priorityWeight n * deriv (fun b : ℝ ↦ sys.userUEE n (p n) b) (B n)
  have hsum_B : ∑ n : Fin N, B n = sys.bTotal := hsum
  have hfeas : sys.IsFeasibleBandwidthOnly p B :=
    (sys.isFeasibleBandwidthOnly_iff_ge_minBandwidthGivenP hwf hcond1 hp hcap B).mpr
      ⟨hsum_B.le, fun n ↦ sys.minBandwidthGivenP_le_clippedHatBandwidth n (p n) ζ⟩
  have hrs : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n) := fun n ↦
    (sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n (hp n) (hcap n) (heaves n)
      (sys.minBandwidthGivenP_le_clippedHatBandwidth n (p n) ζ)).2
  have hα : ∀ n : Fin N, 0 ≤ α n ∧ α n * (sys.minBandwidthGivenP n (p n) - B n) = 0 := fun n ↦ by
    rcases le_or_gt ζ (sys.priorityWeight n *
        deriv (fun b : ℝ ↦ sys.userUEE n (p n) b) (sys.minBandwidthGivenP n (p n))) with hle | hgt
    · obtain ⟨_, heq⟩ := sys.clippedHatBandwidth_of_le_marginalMin hwf hcond1 hcond2 n (hp n)
        (hcap n) (heaves n) hζ_pos hle
      have hα0 : α n = 0 := by dsimp [α, B]; linarith
      exact ⟨hα0.ge, by rw [hα0, zero_mul]⟩
    · have hB_eq := sys.clippedHatBandwidth_of_marginalMin_le hwf hcond1 hcond2 n (hp n) (hcap n)
        (heaves n) hgt.le
      exact ⟨by dsimp [α, B]; rw [hB_eq]; linarith, by dsimp [B]; rw [hB_eq, sub_self, mul_zero]⟩
  have hkkt : sys.IsBandwidthOnlyKKT p B α ζ :=
    ⟨hfeas, fun n ↦ by dsimp [α]; ring, fun n ↦ (hα n).2, by rw [hsum_B, sub_self, mul_zero],
      fun n ↦ (hα n).1, hζ_pos.le⟩
  exact ⟨hkkt, sys.isGlobalOpt_bandwidthOnly_of_kkt hwf hcond1 hcond2
    (fun n ↦ Or.inl (heaves n)) (fun n ↦ (hp n).le) hrs hkkt⟩

private lemma bandwidthDemandFn_strict_of_gt_sum_min (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n) {ζ₁ ζ₂ : ℝ}
    (hζ₁ : 0 < ζ₁) (hlt : ζ₁ < ζ₂)
    (hgt_sum : ∑ n : Fin N, sys.minBandwidthGivenP n (p n) < sys.bandwidthDemandFn p ζ₁) :
    sys.bandwidthDemandFn p ζ₂ < sys.bandwidthDemandFn p ζ₁ := by
  have hex_n : ∃ n₀ : Fin N,
      sys.minBandwidthGivenP n₀ (p n₀) < sys.clippedHatBandwidth n₀ (p n₀) ζ₁ := by
    by_contra hall; push Not at hall
    have hle := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hall n
    rw [← bandwidthDemandFn_def] at hle; linarith
  obtain ⟨n₀, hn₀⟩ := hex_n
  exact Finset.sum_lt_sum (fun n _ ↦ sys.antitoneOn_clippedHatBandwidth hwf hcond1 hcond2 n
    (hp n) (hcap n) (heaves n) hζ₁ (hζ₁.trans hlt) hlt.le)
    ⟨n₀, Finset.mem_univ n₀, sys.strict_clippedHatBandwidth_of_gt_min hwf hcond1 hcond2 n₀
      (hp n₀) (hcap n₀) (heaves n₀) hζ₁ hlt hn₀⟩

/-- Unique positive waterfilling multiplier $\zeta^{\#} > 0$ solving $F(\zeta^{\#}) =
B_{\mathrm{total}}$ whenever $\sum_{n \in \mathcal{N}} B_n^{\min}(p_n) < B_{\mathrm{total}}$. -/
theorem existsUnique_zetaSharp_bandwidthOnly (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n)
    (hslack : ∑ n : Fin N, sys.minBandwidthGivenP n (p n) < sys.bTotal) :
    ∃! ζ : ℝ, 0 < ζ ∧ sys.bandwidthDemandFn p ζ = sys.bTotal := by
  obtain ⟨a, ha_pos, ha_gt⟩ := ((eventually_nhdsWithin_of_forall fun _ hx ↦ hx).and
    ((sys.tendsto_bandwidthDemandFn_zero_right hwf hcond1 hcond2 hN hp hcap heaves).eventually
      (eventually_gt_atTop sys.bTotal))).exists
  set ζsum := ∑ n : Fin N, sys.priorityWeight n *
    deriv (fun b : ℝ ↦ sys.userUEE n (p n) b) (sys.minBandwidthGivenP n (p n))
  have hζsum_nn : 0 ≤ ζsum := Finset.sum_nonneg fun n _ ↦ by
    obtain ⟨hBm, hrs_m⟩ := sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n (hp n)
      (hcap n) (heaves n) le_rfl
    exact mul_nonneg (hwf.priorityWeight_pos n).le
      (sys.deriv_userUEE_bandwidth_pos hwf hcond2 n (hp n) hBm hrs_m).le
  set b := ζsum + 1
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hb_lt : sys.bandwidthDemandFn p b < sys.bTotal := by
    rw [sys.bandwidthDemandFn_eq_sum_minBandwidth_of_ge hwf hcond1 hcond2 hp hcap heaves
      (by dsimp [b]; linarith)]
    exact hslack
  have hanti := sys.antitoneOn_bandwidthDemandFn hwf hcond1 hcond2 hp hcap heaves
  have hab : a ≤ b := by
    by_contra hgt; push Not at hgt; linarith [hanti hb_pos ha_pos hgt.le]
  have hcont : ContinuousOn (sys.bandwidthDemandFn p) (Icc a b) :=
    (sys.continuousOn_bandwidthDemandFn hwf hcond1 hcond2 hp hcap heaves).mono
      fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_eq⟩ := intermediate_value_Icc' hab hcont ⟨hb_lt.le, ha_gt.le⟩
  have hζ₀_pos : 0 < ζ₀ := lt_of_lt_of_le ha_pos hζ₀_mem.1
  refine ⟨ζ₀, ⟨hζ₀_pos, hζ₀_eq⟩, fun ζ' ⟨hζ'_pos, hζ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy ζ' ζ₀ with hlt | heq | hgt
  · linarith [sys.bandwidthDemandFn_strict_of_gt_sum_min hwf hcond1 hcond2 hp hcap heaves
      hζ'_pos hlt (hζ'_eq.symm ▸ hslack)]
  · exact heq
  · linarith [sys.bandwidthDemandFn_strict_of_gt_sum_min hwf hcond1 hcond2 hp hcap heaves
      hζ₀_pos hgt (hζ₀_eq.symm ▸ hslack)]

private lemma pos_and_cap_of_isFeasibleBandwidthOnly (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) {p B₀ : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (hB₀ : sys.IsFeasibleBandwidthOnly p B₀) :
    (∀ n : Fin N, 0 < p n) ∧
      (∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2)) ∧
      ∑ n : Fin N, sys.minBandwidthGivenP n (p n) ≤ sys.bTotal := by
  have hp_cap := fun n ↦ sys.minRate_lt_asymptotic_cap_of_rate_ge_minRate hwf hcond1 n (hp n)
    (hB₀.1 n) (hB₀.2.2 n)
  obtain ⟨hsum₀, hge₀⟩ := (sys.isFeasibleBandwidthOnly_iff_ge_minBandwidthGivenP hwf hcond1
    (fun n ↦ (hp_cap n).1) (fun n ↦ (hp_cap n).2) B₀).mp hB₀
  exact ⟨fun n ↦ (hp_cap n).1, fun n ↦ (hp_cap n).2,
    (Finset.sum_le_sum fun n _ ↦ hge₀ n).trans hsum₀⟩

/-- Existence of a waterfilling KKT solution $(\bm{B}^*, \bm{\alpha}^*, \zeta^*)$ globally
maximizing `weightedSumUEE p` over `IsFeasibleBandwidthOnly p` whenever $N > 0$,
$r_{n,\mathrm{e}} < r_n^{\min}$, and `IsFeasibleBandwidthOnly p` is nonempty. -/
theorem exists_isBandwidthOnlyKKT (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N)
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n)
    {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (hfeas : ∃ B₀ : Fin N → ℝ, sys.IsFeasibleBandwidthOnly p B₀) :
    ∃ (B α : Fin N → ℝ) (ζ : ℝ),
      0 < ζ ∧
      (∀ n : Fin N, B n = sys.clippedHatBandwidth n (p n) ζ) ∧
      sys.bandwidthDemandFn p ζ = sys.bTotal ∧
      sys.IsBandwidthOnlyKKT p B α ζ ∧
      ∀ B' : Fin N → ℝ, sys.IsFeasibleBandwidthOnly p B' →
        sys.weightedSumUEE p B' ≤ sys.weightedSumUEE p B := by
  obtain ⟨B₀, hB₀⟩ := hfeas
  obtain ⟨hp_pos, hcap, hsum_min⟩ := sys.pos_and_cap_of_isFeasibleBandwidthOnly hwf hcond1 hp hB₀
  have hex_ζ : ∃ ζ : ℝ, 0 < ζ ∧ sys.bandwidthDemandFn p ζ = sys.bTotal := by
    rcases eq_or_lt_of_le hsum_min with heq | hslack
    · set ζsum := ∑ n : Fin N, sys.priorityWeight n *
        deriv (fun b : ℝ ↦ sys.userUEE n (p n) b) (sys.minBandwidthGivenP n (p n))
      have hζsum_nn : 0 ≤ ζsum := Finset.sum_nonneg fun n _ ↦ by
        obtain ⟨hBm, hrs_m⟩ := sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n
          (hp_pos n) (hcap n) (heaves n) le_rfl
        exact mul_nonneg (hwf.priorityWeight_pos n).le
          (sys.deriv_userUEE_bandwidth_pos hwf hcond2 n (hp_pos n) hBm hrs_m).le
      exact ⟨ζsum + 1, by linarith, (sys.bandwidthDemandFn_eq_sum_minBandwidth_of_ge hwf hcond1
        hcond2 hp_pos hcap heaves (by linarith)).trans heq⟩
    · obtain ⟨ζ, hζ, _⟩ := sys.existsUnique_zetaSharp_bandwidthOnly hwf hcond1 hcond2 hN hp_pos
        hcap heaves hslack
      exact ⟨ζ, hζ⟩
  obtain ⟨ζ, hζ_pos, hζ_eq⟩ := hex_ζ
  obtain ⟨hkkt, hopt⟩ := sys.isBandwidthOnlyKKT_of_bandwidthDemandFn_eq hwf hcond1 hcond2
    hp_pos hcap heaves hζ_pos hζ_eq
  exact ⟨_, _, ζ, hζ_pos, fun _ ↦ rfl, hζ_eq, hkkt, hopt⟩

/-- Doubling upper-bound search termination: for any initial $\theta > 0$ and feasible fixed
$\bm{p}$, there exists $i \in \mathbb{N}$ such that $F(2^i \theta) \le B_{\mathrm{total}}$. -/
theorem exists_doubling_upper_bound_bandwidthOnly (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n)
    {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (hfeas : ∃ B₀ : Fin N → ℝ, sys.IsFeasibleBandwidthOnly p B₀) {θ : ℝ} (hθ : 0 < θ) :
    ∃ i : ℕ, sys.bandwidthDemandFn p ((2 : ℝ) ^ i * θ) ≤ sys.bTotal := by
  obtain ⟨B₀, hB₀⟩ := hfeas
  obtain ⟨hp_pos, hcap, hsum_min⟩ := sys.pos_and_cap_of_isFeasibleBandwidthOnly hwf hcond1 hp hB₀
  set ζsum := ∑ n : Fin N, sys.priorityWeight n *
    deriv (fun b : ℝ ↦ sys.userUEE n (p n) b) (sys.minBandwidthGivenP n (p n))
  obtain ⟨i, hi⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hθ).eventually
    (eventually_ge_atTop ζsum)).exists
  exact ⟨i, (sys.bandwidthDemandFn_eq_sum_minBandwidth_of_ge hwf hcond1 hcond2 hp_pos hcap heaves
    hi).trans_le hsum_min⟩

/-- One iteration of bisection search for $\zeta^{\#}$ on $[a, b]$ using $F(\zeta)$. -/
def bandwidthBisectionStep (sys : FDMANetwork N) (p : Fin N → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let c := (a + b) / 2
  if sys.bTotal < sys.bandwidthDemandFn p c then (c, b) else (a, c)

/-- Definitional unfolding of `bandwidthBisectionStep`. -/
theorem bandwidthBisectionStep_def (sys : FDMANetwork N) (p : Fin N → ℝ) (a b : ℝ) :
    sys.bandwidthBisectionStep p a b =
      let c := (a + b) / 2
      if sys.bTotal < sys.bandwidthDemandFn p c then (c, b) else (a, c) := rfl

/-- Bracket invariant of `bandwidthBisectionStep` on $[a, b]$ with $0 \le a \le \zeta^{\#} \le b$
(covering the initial lower bound $a = 0$). -/
theorem bandwidthBisectionStep_invariant (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n)
    (hslack : ∑ n : Fin N, sys.minBandwidthGivenP n (p n) < sys.bTotal)
    {a b ζ_star : ℝ} (ha : 0 ≤ a) (ha_le : a ≤ ζ_star) (hb_ge : ζ_star ≤ b)
    (ha_ge : 0 < a → sys.bTotal ≤ sys.bandwidthDemandFn p a)
    (hb_le : sys.bandwidthDemandFn p b ≤ sys.bTotal)
    (hζ_pos : 0 < ζ_star) (hζ_eq : sys.bandwidthDemandFn p ζ_star = sys.bTotal) :
    let q := sys.bandwidthBisectionStep p a b
    0 ≤ q.1 ∧ q.1 ≤ ζ_star ∧ ζ_star ≤ q.2 ∧
      (0 < q.1 → sys.bTotal ≤ sys.bandwidthDemandFn p q.1) ∧
      sys.bandwidthDemandFn p q.2 ≤ sys.bTotal ∧ q.2 - q.1 = (b - a) / 2 := by
  dsimp only [bandwidthBisectionStep]; set c := (a + b) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hanti := sys.antitoneOn_bandwidthDemandFn hwf hcond1 hcond2 hp hcap heaves
  split_ifs with hgt
  · have hc_le_ζ : c ≤ ζ_star := by
      by_contra hlt; push Not at hlt; linarith [hanti hζ_pos hc_pos hlt.le]
    exact ⟨hc_pos.le, hc_le_ζ, hb_ge, fun _ ↦ hgt.le, hb_le, by dsimp [c]; ring⟩
  · push Not at hgt
    have hζ_le_c : ζ_star ≤ c := by
      by_contra hlt; push Not at hlt
      rcases le_or_gt (sys.bandwidthDemandFn p c)
          (∑ n : Fin N, sys.minBandwidthGivenP n (p n)) with hle_min | hgt_min
      · linarith [hanti hc_pos hζ_pos hlt.le]
      · linarith [sys.bandwidthDemandFn_strict_of_gt_sum_min hwf hcond1 hcond2 hp hcap heaves
          hc_pos hlt hgt_min]
    exact ⟨ha, ha_le, hζ_le_c, ha_ge, hgt, by dsimp [c]; ring⟩

/-- Convergence of the iterated `bandwidthBisectionStep` endpoints to $\zeta^{\#}$ from any valid
initial bracket $[a, b]$ with $0 \le a \le \zeta^{\#} \le b$. -/
theorem tendsto_bandwidthBisection_iter (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 < p n)
    (hcap : ∀ n : Fin N, sys.minRate n < sys.channelGain n * p n / (sys.noisePSD n * Real.log 2))
    (heaves : ∀ n : Fin N, sys.eavesdropRate n < sys.minRate n)
    (hslack : ∑ n : Fin N, sys.minBandwidthGivenP n (p n) < sys.bTotal)
    {a b ζ_star : ℝ} (ha : 0 ≤ a) (ha_le : a ≤ ζ_star) (hb_ge : ζ_star ≤ b)
    (ha_ge : 0 < a → sys.bTotal ≤ sys.bandwidthDemandFn p a)
    (hb_le : sys.bandwidthDemandFn p b ≤ sys.bTotal)
    (hζ_pos : 0 < ζ_star) (hζ_eq : sys.bandwidthDemandFn p ζ_star = sys.bTotal) :
    let step : ℝ × ℝ → ℝ × ℝ := fun q ↦ sys.bandwidthBisectionStep p q.1 q.2
    Tendsto (fun k : ℕ ↦ (step^[k] (a, b)).1) atTop (𝓝 ζ_star) ∧
      Tendsto (fun k : ℕ ↦ (step^[k] (a, b)).2) atTop (𝓝 ζ_star) := by
  let step : ℝ × ℝ → ℝ × ℝ := fun q ↦ sys.bandwidthBisectionStep p q.1 q.2
  have hinv : ∀ k : ℕ,
      let q := step^[k] (a, b)
      0 ≤ q.1 ∧ q.1 ≤ ζ_star ∧ ζ_star ≤ q.2 ∧
        (0 < q.1 → sys.bTotal ≤ sys.bandwidthDemandFn p q.1) ∧
        sys.bandwidthDemandFn p q.2 ≤ sys.bTotal ∧
        q.2 - q.1 = (b - a) * (1 / 2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => exact ⟨ha, ha_le, hb_ge, ha_ge, hb_le, by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sys.bandwidthBisectionStep_invariant hwf hcond1 hcond2
        hp hcap heaves hslack h1 h2 h3 h4 h5 hζ_pos hζ_eq
      exact ⟨g1, g2, g3, g4, g5, by rw [g6, h6, pow_succ]; ring⟩
  have hgeom : Tendsto (fun k : ℕ ↦ (b - a) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul (b - a)
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hgeom),
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hgeom)⟩
  · obtain ⟨_, h2, h3, _, _, h6⟩ := hinv k
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
  · obtain ⟨_, h2, h3, _, _, h6⟩ := hinv k
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith

end FDMANetwork

private lemma one_half_lt_log_two_and_lt_one : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [one_div, Real.log_inv] at h1
  have h3 := Real.log_lt_log two_pos
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)
  rw [Real.log_exp] at h3; exact ⟨by linarith, h3⟩

/-- Counterexample on a well-formed $1$-user network with fixed $p_0 = 1$ showing that the unique
global maximizer $B^*_0 = B_{\mathrm{total}}$ of the fixed-$\bm{p}$ bandwidth subproblem has
non-zero power derivative $\nabla_{p_0} \varphi_0(p_0, B_0) \ne 0$ at every feasible bandwidth. -/
theorem exists_counterexample_bandwidthOnly_eq48a :
    ∃ (sys : FDMANetwork 1) (p BStar : Fin 1 → ℝ),
      (∀ n, p n = 1) ∧ (∀ n, BStar n = sys.bTotal) ∧
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧
      sys.IsFeasibleBandwidthOnly p BStar ∧
      (∀ B : Fin 1 → ℝ,
        (sys.IsFeasibleBandwidthOnly p B ∧
          ∀ B' : Fin 1 → ℝ, sys.IsFeasibleBandwidthOnly p B' →
            sys.weightedSumUEE p B' ≤ sys.weightedSumUEE p B) ↔ B = BStar) ∧
      ∀ B : Fin 1 → ℝ, sys.IsFeasibleBandwidthOnly p B →
        deriv (fun q : ℝ ↦ sys.userUEE 0 q (B 0)) (p 0) ≠ 0 := by
  let sys : FDMANetwork 1 :=
    { bTotal := 1, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 1 / 2, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ type3Utility 1 (1 / 4) }
  let p : Fin 1 → ℝ := fun _ ↦ 1; let BStar : Fin 1 → ℝ := fun _ ↦ 1
  have hwf : sys.IsWellFormed :=
    ⟨one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos⟩
  have hcond1 : sys.Condition1 :=
    sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  have hcond2 : sys.Condition2 := sys.condition2_of_type3Utility (fun _ ↦ 1) (fun _ ↦ 1 / 4)
    (fun _ ↦ one_pos) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ rfl)
  have hlog2_2 : Real.logb 2 (1 + 1 : ℝ) = 1 := by norm_num [Real.logb_self_eq_one one_lt_two]
  have hfeas_star : sys.IsFeasibleBandwidthOnly p BStar := ⟨fun _ ↦ one_pos, by simp [BStar, sys],
    fun _ ↦ by simp only [FDMANetwork.transmissionRate_def, p, BStar, sys, one_mul, div_one,
      hlog2_2]; norm_num⟩
  have hsmono_uee : StrictMonoOn (fun b : ℝ ↦ sys.userUEE 0 1 b) (Ioi (0 : ℝ)) :=
    fun b₁ hb₁ b₂ hb₂ hlt ↦ by
      have hr_lt := sys.strictMonoOn_transmissionRate_bandwidth hwf 0 one_pos hb₁ hb₂ hlt
      have hr₁_pos : 0 < sys.transmissionRate 0 1 b₁ := by
        rw [FDMANetwork.transmissionRate_def]
        exact mul_pos hb₁ (Real.logb_pos one_lt_two
          (by simp only [sys, one_mul]; linarith [div_pos one_pos hb₁]))
      have hf_lt := (hcond2.strictMonoOn_Ioi 0) hr₁_pos (hr₁_pos.trans hr_lt) hr_lt
      simp only [FDMANetwork.userUEE_def, FDMANetwork.secrecyRate_def, sys, sub_zero]
      exact div_lt_div_of_pos_right hf_lt (by norm_num)
  have hopt_iff : ∀ B : Fin 1 → ℝ,
      (sys.IsFeasibleBandwidthOnly p B ∧
        ∀ B' : Fin 1 → ℝ, sys.IsFeasibleBandwidthOnly p B' →
          sys.weightedSumUEE p B' ≤ sys.weightedSumUEE p B) ↔ B = BStar := fun B ↦ by
    refine ⟨fun ⟨⟨hB_pos, hB_sum, _⟩, hmax⟩ ↦ ?_, ?_⟩
    · simp only [Fin.sum_univ_one, sys] at hB_sum; ext i; fin_cases i
      rcases eq_or_lt_of_le hB_sum with heq | hlt
      · exact heq
      · have hle := hmax BStar hfeas_star
        simp only [FDMANetwork.weightedSumUEE_def, Fin.sum_univ_one, p, BStar, sys, one_mul] at hle
        linarith [hsmono_uee (hB_pos 0) one_pos hlt]
    · rintro rfl; refine ⟨hfeas_star, fun B' ⟨hB'_pos, hB'_sum, _⟩ ↦ ?_⟩
      simp only [Fin.sum_univ_one, sys] at hB'_sum
      simp only [FDMANetwork.weightedSumUEE_def, Fin.sum_univ_one, p, BStar, sys, one_mul]
      exact hsmono_uee.monotoneOn (hB'_pos 0) one_pos hB'_sum
  have hno_eq48a : ∀ B : Fin 1 → ℝ, sys.IsFeasibleBandwidthOnly p B →
      deriv (fun q : ℝ ↦ sys.userUEE 0 q (B 0)) (p 0) ≠ 0 := by
    intro B ⟨hB_pos, hB_sum, _⟩ h0
    simp only [Fin.sum_univ_one, sys] at hB_sum; set b := B 0; have hb_pos : 0 < b := hB_pos 0
    have hpsec : sys.secPowerGivenB 0 b = 0 := by simp [sys, FDMANetwork.secPowerGivenB_def]
    have hstat := (sys.deriv_userUEE_power_eq_zero_iff hwf hcond1 hcond2 0 hb_pos
      (by rw [hpsec]; exact one_pos : sys.secPowerGivenB 0 b < p 0)).mp h0
    have hrs_pos : 0 < sys.secrecyRate 0 1 b :=
      (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf 0 zero_le_one hb_pos).mpr
        (by rw [hpsec]; exact one_pos)
    simp only [p, sys, deriv_type3Utility hrs_pos, type3Utility_def, one_mul] at hstat
    have hr_pow : sys.secrecyRate 0 1 b ^ ((1 / 4 : ℝ) - 1) * sys.secrecyRate 0 1 b =
        sys.secrecyRate 0 1 b ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add_one hrs_pos.ne']; norm_num
    have h1 : (1 / 4 : ℝ) * (b / ((b + 1) * Real.log 2)) * 2 = sys.secrecyRate 0 1 b := by
      have hm := congrArg (· * sys.secrecyRate 0 1 b) hstat
      have hlhs : 1 / 4 * sys.secrecyRate 0 1 b ^ ((1 / 4 : ℝ) - 1) *
          (b / ((b + 1) * Real.log 2)) * (1 + 1) * sys.secrecyRate 0 1 b =
          (sys.secrecyRate 0 1 b ^ ((1 / 4 : ℝ) - 1) * sys.secrecyRate 0 1 b) *
            ((1 / 4 : ℝ) * (b / ((b + 1) * Real.log 2)) * 2) := by ring
      rw [hlhs, hr_pow] at hm
      exact mul_left_cancel₀ (Real.rpow_pos_of_pos hrs_pos (1 / 4 : ℝ)).ne' (hm.trans (by ring))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [show sys.secrecyRate 0 1 b = b * (Real.log (1 + 1 / b) / Real.log 2) by
      simp [FDMANetwork.secrecyRate_def, FDMANetwork.transmissionRate_def, Real.logb, sys]] at h1
    have hlog_eq : 1 / (2 * (b + 1)) = Real.log (1 + 1 / b) := by
      field_simp [hb_pos.ne', (by positivity : b + 1 ≠ 0), hlog2.ne'] at h1 ⊢; linarith
    have hlhs_lt : 1 / (2 * (b + 1)) < 1 / 2 :=
      div_lt_div_of_pos_left one_pos two_pos (by linarith)
    have hrhs_ge : Real.log 2 ≤ Real.log (1 + 1 / b) :=
      Real.log_le_log two_pos (by linarith [(one_le_div hb_pos).mpr hB_sum])
    linarith [one_half_lt_log_two_and_lt_one.1]
  exact ⟨sys, p, BStar, fun _ ↦ rfl, fun _ ↦ rfl, hwf, hcond1, hcond2, hfeas_star, hopt_iff,
    hno_eq48a⟩

/-! ### 3. Alternating Optimization Existence, Monotonicity, and Objective Convergence (App. C.3) -/

namespace FDMANetwork

variable {N : ℕ}

/-- Existence of a global maximizer of `weightedSumUEE p` over `IsFeasibleBandwidthOnly p` under
`HasBoundaryContinuity` whenever `IsFeasibleBandwidthOnly p` is nonempty. -/
theorem exists_max_bandwidthOnly (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    {p : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n)
    (hfeas : ∃ B₀ : Fin N → ℝ, sys.IsFeasibleBandwidthOnly p B₀) :
    ∃ BOpt : Fin N → ℝ,
      sys.IsFeasibleBandwidthOnly p BOpt ∧
        ∀ B' : Fin N → ℝ, sys.IsFeasibleBandwidthOnly p B' →
          sys.weightedSumUEE p B' ≤ sys.weightedSumUEE p BOpt := by
  obtain ⟨B₀, hB₀⟩ := hfeas
  obtain ⟨hp_pos, hcap, _⟩ := sys.pos_and_cap_of_isFeasibleBandwidthOnly hwf hcond1 hp hB₀
  let box : Set (Fin N → ℝ) := univ.pi fun n ↦ Icc (sys.minBandwidthGivenP n (p n)) sys.bTotal
  let K : Set (Fin N → ℝ) := box ∩ {B | ∑ n : Fin N, B n ≤ sys.bTotal}
  have hK_iff : ∀ B : Fin N → ℝ, sys.IsFeasibleBandwidthOnly p B ↔ B ∈ K := fun B ↦ by
    rw [sys.isFeasibleBandwidthOnly_iff_ge_minBandwidthGivenP hwf hcond1 hp_pos hcap B]
    refine ⟨fun ⟨hsum, hge⟩ ↦ ⟨fun n _ ↦ ⟨hge n, (Finset.single_le_sum (fun m _ ↦
      (sys.minBandwidthGivenP_pos_and_eq hwf hcond1 m (hp_pos m) (hcap m)).1.le.trans (hge m))
      (Finset.mem_univ n)).trans hsum⟩, hsum⟩, fun ⟨hbox_B, hsum⟩ ↦
      ⟨hsum, fun n ↦ (hbox_B n trivial).1⟩⟩
  have hsum_cont : Continuous (fun B : Fin N → ℝ ↦ ∑ n : Fin N, B n) :=
    continuousOn_univ.mp (continuousOn_finsetSum Finset.univ fun n _ ↦
      (continuous_apply n).continuousOn)
  have hK_compact : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_le hsum_cont continuous_const)
  have huser_cont : ∀ n : Fin N,
      ContinuousOn (fun b : ℝ ↦ sys.userUEE n (p n) b) (Ici (sys.minBandwidthGivenP n (p n))) :=
    fun n b hb ↦ by
      have hBm_pos := (sys.minBandwidthGivenP_pos_and_eq hwf hcond1 n (hp_pos n) (hcap n)).1
      have hb_pos : 0 < b := lt_of_lt_of_le hBm_pos hb
      rcases hbdry n with heaves | hcont0
      · exact (sys.hasDerivAt_userUEE_bandwidth hwf hcond2 n (hp n) hb_pos
          (sys.secrecyRate_pos_of_ge_minBandwidthGivenP hwf hcond1 n (hp_pos n) (hcap n)
            heaves hb).2).continuousAt.continuousWithinAt
      · have hf_cont : ContinuousOn (sys.utilityFun n) (Ici (0 : ℝ)) := fun x hx ↦ by
          rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
          · exact (continuousWithinAt_insert_self.mpr hcont0).mono fun y hy ↦
              (eq_or_lt_of_le (mem_Ici.mp hy)).elim (fun h ↦ Or.inl h.symm) Or.inr
          · exact (hcond2.differentiableOn_Ioi n x hx_pos).continuousAt.continuousWithinAt
        have hrs_cont : ContinuousWithinAt (fun q : ℝ ↦ sys.secrecyRate n (p n) q)
            (Ici (sys.minBandwidthGivenP n (p n))) b := by
          simpa [secrecyRate_def] using ((sys.hasDerivAt_transmissionRate_bandwidth hwf n (hp n)
            hb_pos).sub_const (sys.eavesdropRate n)).continuousAt.continuousWithinAt
        have hmaps : MapsTo (fun q : ℝ ↦ sys.secrecyRate n (p n) q)
            (Ici (sys.minBandwidthGivenP n (p n))) (Ici (0 : ℝ)) := fun q hq ↦
          (sys.secrecyRate_nonneg_of_condition1 hcond1 n
            ((sys.transmissionRate_ge_minRate_iff_ge_minBandwidthGivenP hwf hcond1 n
              (hp_pos n) (hcap n) (lt_of_lt_of_le hBm_pos hq)).mpr hq)).2
        simpa [userUEE_def] using
          ((hf_cont.continuousWithinAt (hmaps hb)).comp hrs_cont hmaps).div_const
            (p n + sys.circuitPower n)
  have hobj_cont : ContinuousOn (sys.weightedSumUEE p) K := by
    rw [funext fun B ↦ sys.weightedSumUEE_def p B]
    refine continuousOn_finsetSum Finset.univ fun n _ ↦ continuousOn_const.mul ?_
    exact (huser_cont n).comp (continuous_apply n).continuousOn fun B hB ↦ (hB.1 n trivial).1
  obtain ⟨BOpt, hBOpt_K, hBOpt_max⟩ := hK_compact.exists_isMaxOn ⟨B₀, (hK_iff B₀).mp hB₀⟩ hobj_cont
  exact ⟨BOpt, (hK_iff BOpt).mpr hBOpt_K, fun B' hB' ↦ hBOpt_max ((hK_iff B').mp hB')⟩

/-- Execution trace $(\bm{p}^{(k)}, \bm{B}^{(k)})_{k \in \mathbb{N}}$ of the alternating
optimization baseline. -/
structure IsAlternatingOptTrace (sys : FDMANetwork N)
    (pSeq BSeq : ℕ → Fin N → ℝ) : Prop where
  /-- Every round iterate $(\bm{p}^{(k)}, \bm{B}^{(k)})$ is feasible for Problem $\mathbb{P}_1$. -/
  feasible : ∀ k : ℕ, sys.IsFeasibleP1 (pSeq k) (BSeq k)
  /-- Power-only update: $p_n^{(k+1)}$ maximizes $\varphi_n(\cdot, B_n^{(k)})$ over
  $[p_n^{\min}(B_n^{(k)}), \infty)$. -/
  opt_power : ∀ k : ℕ, ∀ n : Fin N,
    sys.minPowerGivenB n (BSeq k n) ≤ pSeq (k + 1) n ∧
      ∀ p' : ℝ, sys.minPowerGivenB n (BSeq k n) ≤ p' →
        sys.userUEE n p' (BSeq k n) ≤ sys.userUEE n (pSeq (k + 1) n) (BSeq k n)
  /-- Bandwidth-only update: $\bm{B}^{(k+1)}$ maximizes `sys.weightedSumUEE (pSeq (k + 1))` over
  `IsFeasibleBandwidthOnly (pSeq (k + 1))`. -/
  opt_bandwidth : ∀ k : ℕ,
    sys.IsFeasibleBandwidthOnly (pSeq (k + 1)) (BSeq (k + 1)) ∧
      ∀ B' : Fin N → ℝ, sys.IsFeasibleBandwidthOnly (pSeq (k + 1)) B' →
        sys.weightedSumUEE (pSeq (k + 1)) B' ≤ sys.weightedSumUEE (pSeq (k + 1)) (BSeq (k + 1))

/-- Existence of a complete `IsAlternatingOptTrace` starting from any feasible initial allocation
$(\bm{p}_0, \bm{B}_0)$ when every user's utility is right-continuous at $0$ with $f_n(0) = 0$. -/
theorem exists_isAlternatingOptTrace (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (hcont0 : ∀ n : Fin N, ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0)
    (hf0 : ∀ n : Fin N, sys.utilityFun n 0 = 0)
    {p₀ B₀ : Fin N → ℝ} (hfeas₀ : sys.IsFeasibleP1 p₀ B₀) :
    ∃ pSeq BSeq : ℕ → Fin N → ℝ,
      pSeq 0 = p₀ ∧ BSeq 0 = B₀ ∧ sys.IsAlternatingOptTrace pSeq BSeq := by
  classical
  have hstep : ∀ z : {x : (Fin N → ℝ) × (Fin N → ℝ) // sys.IsFeasibleP1 x.1 x.2},
      ∃ z' : {x : (Fin N → ℝ) × (Fin N → ℝ) // sys.IsFeasibleP1 x.1 x.2},
        (∀ n : Fin N, sys.minPowerGivenB n (z.1.2 n) ≤ z'.1.1 n ∧
          ∀ p' : ℝ, sys.minPowerGivenB n (z.1.2 n) ≤ p' →
            sys.userUEE n p' (z.1.2 n) ≤ sys.userUEE n (z'.1.1 n) (z.1.2 n)) ∧
        (sys.IsFeasibleBandwidthOnly z'.1.1 z'.1.2 ∧
          ∀ B' : Fin N → ℝ, sys.IsFeasibleBandwidthOnly z'.1.1 B' →
            sys.weightedSumUEE z'.1.1 B' ≤ sys.weightedSumUEE z'.1.1 z'.1.2) := by
    rintro ⟨⟨p, B⟩, hfeas⟩
    have hp_ex := fun n ↦ sys.exists_max_powerOnly hwf hcond1 hcond2 n (hfeas.2.1 n)
      (hcont0 n) (hf0 n)
    let pNext : Fin N → ℝ := fun n ↦ Classical.choose (hp_ex n)
    have hpNext_spec := fun n ↦ Classical.choose_spec (hp_ex n)
    have hpNext_nn : ∀ n : Fin N, 0 ≤ pNext n := fun n ↦
      (sys.minPowerGivenB_pos hwf hcond1 n (hfeas.2.1 n)).le.trans (hpNext_spec n).1
    have hB_bw : sys.IsFeasibleBandwidthOnly pNext B :=
      ⟨hfeas.2.1, hfeas.2.2.1, fun n ↦
        (sys.transmissionRate_ge_minRate_iff_ge_minPowerGivenB hwf n (hpNext_nn n)
          (hfeas.2.1 n)).mpr (hpNext_spec n).1⟩
    obtain ⟨BNext, hBNext_feas, hBNext_opt⟩ := sys.exists_max_bandwidthOnly hwf hcond1 hcond2
      (fun n ↦ Or.inr (hcont0 n)) hpNext_nn ⟨B, hB_bw⟩
    exact ⟨⟨(pNext, BNext), hpNext_nn, hBNext_feas.1, hBNext_feas.2.1, hBNext_feas.2.2⟩,
      hpNext_spec, hBNext_feas, hBNext_opt⟩
  let nextState := fun z ↦ Classical.choose (hstep z)
  have nextState_spec := fun z ↦ Classical.choose_spec (hstep z)
  let seq : ℕ → {x : (Fin N → ℝ) × (Fin N → ℝ) // sys.IsFeasibleP1 x.1 x.2} :=
    fun k ↦ nextState^[k] ⟨(p₀, B₀), hfeas₀⟩
  have hsucc : ∀ k : ℕ, seq (k + 1) = nextState (seq k) := fun k ↦
    Function.iterate_succ_apply' nextState k _
  exact ⟨fun k ↦ (seq k).1.1, fun k ↦ (seq k).1.2, rfl, rfl,
    ⟨fun k ↦ (seq k).2, fun k n ↦ by rw [hsucc k]; exact (nextState_spec (seq k)).1 n,
      fun k ↦ by rw [hsucc k]; exact (nextState_spec (seq k)).2⟩⟩

/-- Monotonicity of `weightedSumUEE` across alternating-optimization rounds. -/
theorem monotone_weightedSumUEE_of_alternatingOpt (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {pSeq BSeq : ℕ → Fin N → ℝ} (htrace : sys.IsAlternatingOptTrace pSeq BSeq) :
    Monotone (fun k : ℕ ↦ sys.weightedSumUEE (pSeq k) (BSeq k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hfeas_k := htrace.feasible k; have hfeas_k1 := htrace.feasible (k + 1)
  have hstep_p : sys.weightedSumUEE (pSeq k) (BSeq k) ≤
      sys.weightedSumUEE (pSeq (k + 1)) (BSeq k) := by
    simp only [weightedSumUEE_def]
    refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (hwf.priorityWeight_pos n).le
    exact (htrace.opt_power k n).2 (pSeq k n)
      ((sys.transmissionRate_ge_minRate_iff_ge_minPowerGivenB hwf n
        (hfeas_k.1 n) (hfeas_k.2.1 n)).mp (hfeas_k.2.2.2 n))
  have hBk_feas : sys.IsFeasibleBandwidthOnly (pSeq (k + 1)) (BSeq k) :=
    ⟨hfeas_k.2.1, hfeas_k.2.2.1, fun n ↦
      (sys.transmissionRate_ge_minRate_iff_ge_minPowerGivenB hwf n
        (hfeas_k1.1 n) (hfeas_k.2.1 n)).mpr (htrace.opt_power k n).1⟩
  exact hstep_p.trans ((htrace.opt_bandwidth k).2 (BSeq k) hBk_feas)

/-- Objective convergence of alternating optimization across rounds. -/
theorem exists_tendsto_weightedSumUEE_of_alternatingOpt (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    {pSeq BSeq : ℕ → Fin N → ℝ} (htrace : sys.IsAlternatingOptTrace pSeq BSeq) :
    ∃ vLim : ℝ, Tendsto (fun k : ℕ ↦ sys.weightedSumUEE (pSeq k) (BSeq k)) atTop (𝓝 vLim) := by
  have hmono := sys.monotone_weightedSumUEE_of_alternatingOpt hwf htrace
  have hbdd_range : BddAbove (range fun k : ℕ ↦ sys.weightedSumUEE (pSeq k) (BSeq k)) :=
    (sys.bddAbove_weightedSumUEE_feasibleSetP1 hwf hcond1 hcond2).mono
      (by rintro _ ⟨k, rfl⟩; exact ⟨(pSeq k, BSeq k), htrace.feasible k, rfl⟩)
  exact ⟨⨆ k : ℕ, sys.weightedSumUEE (pSeq k) (BSeq k), tendsto_atTop_ciSup hmono hbdd_range⟩

end FDMANetwork

/-! ### 4. Joint Intended-Domain Metaverse FDMA Network Witness -/

/-- Joint intended-domain non-vacuity witness: a 2-user heterogeneous Metaverse wireless FDMA
network (`N = 2`, logarithmic and power-law utilities, $0 < r_{n,\mathrm{e}} < r_n^{\min}$, and
distinct priority weights $c_0 = 1, c_1 = 2$) jointly inhabiting all standing hypotheses, non-empty
`feasibleSetP1`, unique global optimality of $\mathbb{P}_3(\bm{\beta}_0, \bm{\nu}_0)$, power-slice
optimality, waterfilling `IsBandwidthOnlyKKT` optimality, and `IsAlternatingOptTrace` existence. -/
theorem exists_intended_metaverse_fdma_network :
    ∃ (sys : FDMANetwork 2) (p₀ B₀ : Fin 2 → ℝ),
      sys.utilityFun 0 = type1Utility 0 1 (1 / 2) ∧
      sys.utilityFun 1 = type3Utility 1 (1 / 2) ∧
      sys.priorityWeight 0 ≠ sys.priorityWeight 1 ∧
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧ sys.HasBoundaryContinuity ∧
      (∀ n : Fin 2, 0 < sys.eavesdropRate n ∧ sys.eavesdropRate n < sys.minRate n) ∧
      (∀ n : Fin 2, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) ∧
      (∀ n : Fin 2, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) ∧
      (p₀, B₀) ∈ sys.feasibleSetP1 ∧ sys.feasibleSetP1.Nonempty ∧
      (∀ n : Fin 2, 0 < sys.optimalBeta p₀ B₀ n ∧ 0 < sys.optimalNu p₀ n) ∧
      (∃! z : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        sys.IsGlobalOptP3 (sys.optimalBeta p₀ B₀) (sys.optimalNu p₀) z.1 z.2) ∧
      (∀ p : ℝ, sys.minPowerGivenB 1 (B₀ 1) ≤ p →
        sys.userUEE 1 p (B₀ 1) ≤ sys.userUEE 1
          (max (sys.minPowerGivenB 1 (B₀ 1)) (sys.type3StationaryPower 1 (1 / 2) (B₀ 1)))
          (B₀ 1)) ∧
      (∃ BOpt αOpt : Fin 2 → ℝ, ∃ ζOpt : ℝ,
        sys.IsBandwidthOnlyKKT p₀ BOpt αOpt ζOpt ∧
          ∀ B' : Fin 2 → ℝ, sys.IsFeasibleBandwidthOnly p₀ B' →
            sys.weightedSumUEE p₀ B' ≤ sys.weightedSumUEE p₀ BOpt) ∧
      (∃ pSeq BSeq : ℕ → Fin 2 → ℝ,
        pSeq 0 = p₀ ∧ BSeq 0 = B₀ ∧ sys.IsAlternatingOptTrace pSeq BSeq) := by
  let sys : FDMANetwork 2 :=
    { bTotal := 4, channelGain := ![1, 1], noisePSD := ![1, 1], eavesdropRate := ![1 / 4, 1 / 2],
      minRate := ![1, 3 / 2], circuitPower := ![1, 2], priorityWeight := ![1, 2],
      utilityFun := ![type1Utility 0 1 (1 / 2), type3Utility 1 (1 / 2)] }
  let p₀ : Fin 2 → ℝ := ![2, 2]; let B₀ : Fin 2 → ℝ := ![2, 2]
  have hwf : sys.IsWellFormed :=
    ⟨by norm_num, fun n ↦ by fin_cases n <;> norm_num [sys],
      fun n ↦ by fin_cases n <;> norm_num [sys], fun n ↦ by fin_cases n <;> norm_num [sys],
      fun n ↦ by fin_cases n <;> norm_num [sys]⟩
  have heaves : ∀ n : Fin 2, 0 < sys.eavesdropRate n ∧ sys.eavesdropRate n < sys.minRate n :=
    fun n ↦ by fin_cases n <;> norm_num [sys]
  have hcond1 : sys.Condition1 := fun n ↦ by fin_cases n <;> norm_num [sys]
  obtain ⟨hcond2, hstrict, _, htend0⟩ :=
    sys.strictConcave_and_tendsto_zero_of_heterogeneous_utilities fun n ↦ by
      fin_cases n
      · exact Or.inl ⟨0, 1, 1 / 2, one_pos, by norm_num, rfl⟩
      · exact Or.inr (Or.inr ⟨1, 1 / 2, one_pos, by norm_num, by norm_num, rfl⟩)
  have hbdry : sys.HasBoundaryContinuity := fun n ↦ Or.inl (heaves n).2
  have hlog2_2 : Real.logb 2 (1 + 1 : ℝ) = 1 := by norm_num [Real.logb_self_eq_one one_lt_two]
  have htr2 : ∀ n : Fin 2, sys.transmissionRate n (p₀ n) (B₀ n) = 2 := fun n ↦ by
    fin_cases n <;> simp [FDMANetwork.transmissionRate_def, p₀, B₀, sys, hlog2_2]
  have hfeas : (p₀, B₀) ∈ sys.feasibleSetP1 :=
    ⟨fun n ↦ by fin_cases n <;> norm_num [p₀], fun n ↦ by fin_cases n <;> norm_num [B₀],
      by simp [Fin.sum_univ_two, B₀, sys]; norm_num,
      fun n ↦ by rw [htr2 n]; fin_cases n <;> norm_num [sys]⟩
  have hβ_pos : ∀ n : Fin 2, 0 < sys.optimalBeta p₀ B₀ n := fun n ↦ by
    rw [FDMANetwork.optimalBeta_def, FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def,
      htr2 n]
    have hden := sys.add_circuitPower_pos hwf n (hfeas.1 n)
    have hc := hwf.priorityWeight_pos n
    fin_cases n
    · refine div_pos (mul_pos hc ?_) hden; change 0 < type1Utility 0 1 (1 / 2) (2 - 1 / 4)
      rw [type1Utility_def, zero_add, one_mul]; exact Real.log_pos (by norm_num)
    · refine div_pos (mul_pos hc ?_) hden; change 0 < type3Utility 1 (1 / 2) (2 - 1 / 2)
      rw [type3Utility_def, one_mul]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hν_pos : ∀ n : Fin 2, 0 < sys.optimalNu p₀ n := fun n ↦ sys.optimalNu_pos hwf n (hfeas.1 n)
  have hex_unique := sys.existsUnique_isGlobalOptP3 hwf hcond1 hcond2 two_pos hstrict htend0
    (fun n ↦ hbdry n) hβ_pos hν_pos
  have htype3_opt := sys.type3_userUEE_max_at_max_minPower_stationary hwf hcond1 1 one_pos
    (by norm_num) (by norm_num) rfl (show (0 : ℝ) < B₀ 1 by simp [B₀])
  obtain ⟨BOpt, αOpt, ζOpt, _, _, _, hkkt, hbw_opt⟩ :=
    sys.exists_isBandwidthOnlyKKT hwf hcond1 hcond2 two_pos (fun n ↦ (heaves n).2) hfeas.1
      ⟨B₀, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2⟩
  have hcont0 : ∀ n : Fin 2, ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0 := fun n ↦ by
    fin_cases n
    · exact continuousWithinAt_type1Utility_zero
    · exact continuousWithinAt_type3Utility_zero (by norm_num)
  have hf0 : ∀ n : Fin 2, sys.utilityFun n 0 = 0 := fun n ↦ by
    fin_cases n <;> simp [sys, type1Utility_def, type3Utility_def]
  have hao := sys.exists_isAlternatingOptTrace hwf hcond1 hcond2 hcont0 hf0 hfeas
  exact ⟨sys, p₀, B₀, rfl, rfl, by norm_num [sys], hwf, hcond1, hcond2, hbdry, heaves, hstrict,
    htend0, hfeas, ⟨(p₀, B₀), hfeas⟩, fun n ↦ ⟨hβ_pos n, hν_pos n⟩, hex_unique, htype3_opt,
    ⟨BOpt, αOpt, ζOpt, hkkt, hbw_opt⟩, hao⟩

end Papers.arxiv_2303_04683
