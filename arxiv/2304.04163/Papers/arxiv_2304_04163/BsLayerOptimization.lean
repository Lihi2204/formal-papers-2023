module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Puguang An, Peng Yang, Xianbin Cao, Kun Guo,
Yue Gao, and Tony Q. S. Quek, "Energy-Efficient URLLC Service Provision via a Near-Space
Information Network", arXiv:2304.04163 (v6), https://arxiv.org/abs/2304.04163. Original paper
copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_04163.DepApproximation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# BS-Layer Optimization and Lemma 2 (Section IV.B.1 & Appendix D)

This module formalizes the BS-layer transmit power and blocklength optimization subproblem
(Section IV.B.1, Eqs. (34)–(36), Lemma 2) and Appendix D (Eqs. (59)–(63),
Remark 2) of *Energy-Efficient URLLC Service Provision via a Near-Space Information Network*
(`arXiv:2304.04163v6`), inside `namespace Papers.arxiv_2304_04163`:

1. **BS power control across Case I and Case II** (`optimalBsPower`, `case1RobotEE`,
   `fractionalAffineEE`, `bsLayerRobotEE`): exact characterization of Case I antitonicity and
   Case II fractional-affine monotonicity $A_k \le B P_B \bar{p}_u$, plus global optimality proved
   directly on `sysEnergyEfficiency`, `uavSnr`, `channelGainFactor`, and `IsFeasiblePower`.
2. **Concrete two-iteration BS-layer convergence**: explicit `bsLayerObj`,
   `bsLayerPowerPolicy`, finite blocklength domain `bsFeasibleBlocklengths`, deterministic
   exhaustive-search maximizer `bsLayerArgmax`, and `bsAlternating_two_iterations_optimal`.
3. **Case II monotonicity counterexample and benchmark numerator-dominance check**: a physical
   $N = M = 2$ counterexample `exists_case2_gt_optimalBsPower` violating $A_k \le B P_B \bar{p}_u$
   and verification (`benchmark_case2ConstTerm_neg`) that $A_k < 0$ holds throughout the Section
   V.A benchmark regime.

## Source correspondence

* Section IV.B.1, Eqs. (34)–(36) and Appendix D, Eqs. (59)–(63):
  `Papers.arxiv_2304_04163.optimalBsPower`, `Papers.arxiv_2304_04163.case1RobotEE`,
  `Papers.arxiv_2304_04163.case1_sysEE_le_at_optimalBsPower`,
  `Papers.arxiv_2304_04163.fractionalAffineEE`,
  `Papers.arxiv_2304_04163.fractionalAffineEE_le_iff`,
  `Papers.arxiv_2304_04163.bsLayerRobotEE`,
  `Papers.arxiv_2304_04163.bsLayerSysEE_le_at_optimalBsPower`,
  `Papers.arxiv_2304_04163.sysEnergyEfficiency_le_at_optimalBsPower`,
  `Papers.arxiv_2304_04163.sysEnergyEfficiency_uavSnr_le_at_optimalBsPower`,
  `Papers.arxiv_2304_04163.bsLayerObj`, `Papers.arxiv_2304_04163.bsLayerPowerPolicy`,
  `Papers.arxiv_2304_04163.bsFeasibleBlocklengths`, `Papers.arxiv_2304_04163.bsLayerArgmax`,
  `Papers.arxiv_2304_04163.bsAlternatingStep`,
  `Papers.arxiv_2304_04163.bsAlternating_two_iterations_optimal`,
  `Papers.arxiv_2304_04163.exists_case2_gt_optimalBsPower`,
  `Papers.arxiv_2304_04163.benchmark_case2ConstTerm_neg`,
  `Papers.arxiv_2304_04163.exists_bsAlternating_benchmark_witness`.

## Formalization Notes

* In Appendix D (lines 1553–1564), the proof of Lemma 2 argues heuristically that in Case II
  ($\mathrm{SNR}_{\mathrm{low}} < \mathrm{SNR}_u < \mathrm{SNR}_{\mathrm{up}}$), the fractional
  affine objective $P_b \mapsto \frac{A_k + B P_b}{P_b / P_B + \bar{p}_u}$ is monotonically
  increasing because the numerator varies faster than the denominator. Algebraically, monotonicity
  holds on $(0, \infty)$ if and only if $A_k \le B P_B \bar{p}_u$ (`fractionalAffineEE_le_iff`).
  We prove Lemma 2 directly on `sysEnergyEfficiency` under this condition
  (`sysEnergyEfficiency_le_at_optimalBsPower`), exhibit a physical $N = M = 2$ Case II
  counterexample violating numerator dominance (`exists_case2_gt_optimalBsPower`), and prove that
  $A_k < 0$ (hence numerator dominance) and joint feasibility of
  `bsAlternating_two_iterations_optimal` hold at Section V.A benchmark parameters
  (`benchmark_case2ConstTerm_neg`, `exists_bsAlternating_benchmark_witness`).
* In Section IV.B.1 Eq. (36a) (line 962) and Appendix D Eq. (63a) (line 1572), the denominator
  prints $P_b(b_B)/P_B$ with subscript $b_B$ instead of the BS blocklength decision variable
  $b_u$ (`bsLayerObj` evaluates $P_b(b_u)$ as in Eq. (35)).
-/

public section

namespace Papers.arxiv_2304_04163

/-! ### Section IV.B.1 & Appendix D: BS-Layer Optimization and Lemma 2 -/

/-- Candidate optimal BS transmit power
$P_b(b_u) = \min\{P_B, \mathrm{SNR}_{\mathrm{up}}/\Delta B\}$ for a given BS blocklength $b_u$. -/
@[nolint defsWithUnderscore]
noncomputable def optimalBsPower (PB snrUpVal ΔB : ℝ) : ℝ :=
  min PB (snrUpVal / ΔB)

/-- Definitional unfolding of `optimalBsPower`. -/
theorem optimalBsPower_def (PB snrUpVal ΔB : ℝ) :
    optimalBsPower PB snrUpVal ΔB = min PB (snrUpVal / ΔB) := by
  rfl

/-- The candidate optimal BS transmit power never exceeds the BS power budget $P_B$. -/
theorem optimalBsPower_le_PB (PB snrUpVal ΔB : ℝ) :
    optimalBsPower PB snrUpVal ΔB ≤ PB :=
  min_le_left PB (snrUpVal / ΔB)

/-- The candidate optimal BS transmit power never exceeds the saturation threshold
$\mathrm{SNR}_{\mathrm{up}} / \Delta B$. -/
theorem optimalBsPower_le_div (PB snrUpVal ΔB : ℝ) :
    optimalBsPower PB snrUpVal ΔB ≤ snrUpVal / ΔB :=
  min_le_right PB (snrUpVal / ΔB)

/-- When the saturation power $\mathrm{SNR}_{\mathrm{up}} / \Delta B$ is within the power budget
$P_B$, `optimalBsPower` equals $\mathrm{SNR}_{\mathrm{up}} / \Delta B$. -/
theorem optimalBsPower_eq_div {PB snrUpVal ΔB : ℝ} (h : snrUpVal / ΔB ≤ PB) :
    optimalBsPower PB snrUpVal ΔB = snrUpVal / ΔB :=
  min_eq_right h

/-- For positive power budget $P_B > 0$, positive upper SNR endpoint
$\mathrm{SNR}_{\mathrm{up}} > 0$, and positive channel gain factor $\Delta B > 0$,
`optimalBsPower` is strictly positive. -/
theorem optimalBsPower_pos {PB snrUpVal ΔB : ℝ}
    (hPB : 0 < PB) (hsnr : 0 < snrUpVal) (hΔ : 0 < ΔB) :
    0 < optimalBsPower PB snrUpVal ΔB :=
  lt_min hPB (div_pos hsnr hΔ)

/-- For $P_B > 0$, $\mathrm{SNR}_{\mathrm{up}} > 0$, and $\Delta B > 0$, `optimalBsPower` satisfies
the power feasibility predicate `IsFeasiblePower PB`. -/
theorem isFeasiblePower_optimalBsPower {PB snrUpVal ΔB : ℝ}
    (hPB : 0 < PB) (hsnr : 0 < snrUpVal) (hΔ : 0 < ΔB) :
    IsFeasiblePower PB (optimalBsPower PB snrUpVal ΔB) := by
  rw [isFeasiblePower_iff]
  exact ⟨optimalBsPower_pos hPB hsnr hΔ, optimalBsPower_le_PB PB snrUpVal ΔB⟩

/-- High-SNR regime (Case I) per-robot energy efficiency
$\frac{R_u + R_k(1 - \epsilon_k)}{P_b / P_B + \bar{p}_u}$ when
$\mathrm{SNR}_u = P_b \Delta B \ge \mathrm{SNR}_{\mathrm{up}}$ (so $\Omega(\mathrm{SNR}_u) = 0$ and
$\epsilon_u = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def case1RobotEE (Ru Rk εkNorm PB pBarU Pb : ℝ) : ℝ :=
  (Ru + Rk * (1 - εkNorm)) / (Pb / PB + pBarU)

/-- Definitional unfolding of `case1RobotEE`. -/
theorem case1RobotEE_def (Ru Rk εkNorm PB pBarU Pb : ℝ) :
    case1RobotEE Ru Rk εkNorm PB pBarU Pb =
      (Ru + Rk * (1 - εkNorm)) / (Pb / PB + pBarU) := by
  rfl

/-- In Case I ($\mathrm{SNR}_{\mathrm{up}} \le P_b \Delta B$ with $\chi > 0$),
`robotEnergyEfficiency` evaluated with the approximated first-hop DEP
$\Omega(P_b \Delta B)$ reduces to `case1RobotEE`. -/
theorem robotEnergyEfficiency_eq_case1RobotEE
    (Ru Rk εuTh εk εkTh Pb PB Pu PU γ : ℝ) {χ ΔB : ℝ}
    (hχ : 0 < χ) (hUp : snrUp γ χ ≤ Pb * ΔB) :
    robotEnergyEfficiency Ru Rk (omegaDepApprox γ χ (Pb * ΔB)) εuTh εk εkTh Pb PB Pu PU =
      case1RobotEE Ru Rk (normDep εk εkTh) PB (normPower Pu PU) Pb := by
  rw [robotEnergyEfficiency_def, case1RobotEE_def, omegaDepApprox_of_snrUp_le hχ hUp,
    normDep_def, zero_div, sub_zero, mul_one, normPower_def]

/-- For a strictly positive numerator $R_u + R_k(1 - \epsilon_k) > 0$, $P_B > 0$, and
$\bar{p}_u \ge 0$, the Case I robot energy efficiency is strictly decreasing (`StrictAntiOn`) in
$P_b$ on $(0, \infty)$. -/
theorem strictAntiOn_case1RobotEE {Ru Rk εkNorm PB pBarU : ℝ}
    (hnum : 0 < Ru + Rk * (1 - εkNorm)) (hPB : 0 < PB) (hpU : 0 ≤ pBarU) :
    StrictAntiOn (case1RobotEE Ru Rk εkNorm PB pBarU) (Set.Ioi 0) := by
  intro Pb1 h1 Pb2 _h2 h12
  rw [Set.mem_Ioi] at h1
  rw [case1RobotEE_def, case1RobotEE_def]
  have hden1 : 0 < Pb1 / PB + pBarU := add_pos_of_pos_of_nonneg (div_pos h1 hPB) hpU
  have hdiv : Pb1 / PB < Pb2 / PB := div_lt_div_of_pos_right h12 hPB
  have hden12 : Pb1 / PB + pBarU < Pb2 / PB + pBarU := by linarith
  exact div_lt_div_of_pos_left hnum hden1 hden12

/-- For a nonnegative numerator $R_u + R_k(1 - \epsilon_k) \ge 0$, $P_B > 0$, and
$\bar{p}_u \ge 0$, the Case I robot energy efficiency is nonincreasing in $P_b$ on $(0, \infty)$. -/
theorem case1RobotEE_antitone {Ru Rk εkNorm PB pBarU Pb1 Pb2 : ℝ}
    (hnum : 0 ≤ Ru + Rk * (1 - εkNorm)) (hPB : 0 < PB) (hpU : 0 ≤ pBarU)
    (h1 : 0 < Pb1) (h12 : Pb1 ≤ Pb2) :
    case1RobotEE Ru Rk εkNorm PB pBarU Pb2 ≤ case1RobotEE Ru Rk εkNorm PB pBarU Pb1 := by
  rw [case1RobotEE_def, case1RobotEE_def]
  have hden1 : 0 < Pb1 / PB + pBarU := add_pos_of_pos_of_nonneg (div_pos h1 hPB) hpU
  have hdiv : Pb1 / PB ≤ Pb2 / PB := div_le_div_of_nonneg_right h12 hPB.le
  have hden12 : Pb1 / PB + pBarU ≤ Pb2 / PB + pBarU := by linarith
  exact div_le_div_of_nonneg_left hnum hden1 hden12

/-- Case I optimality theorem: for any feasible Case I power
$P_b \in [\mathrm{SNR}_{\mathrm{up}} / \Delta B, P_B]$, the worst-case system energy efficiency in
Case I is maximized at `optimalBsPower PB snrUpVal ΔB = snrUpVal / ΔB`. -/
theorem case1_sysEE_le_at_optimalBsPower {K : Type*} [Fintype K] [Nonempty K]
    (Ru : ℝ) (Rk εkNorm : K → ℝ) {PB pBarU snrUpVal ΔB Pb : ℝ}
    (hnum : ∀ k, 0 ≤ Ru + Rk k * (1 - εkNorm k))
    (hPB : 0 < PB) (hpU : 0 ≤ pBarU) (hsnr : 0 < snrUpVal) (hΔ : 0 < ΔB)
    (hfeas : snrUpVal / ΔB ≤ Pb) (hPb : Pb ≤ PB) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ case1RobotEE Ru (Rk k) (εkNorm k) PB pBarU Pb) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ case1RobotEE Ru (Rk k) (εkNorm k) PB pBarU
          (optimalBsPower PB snrUpVal ΔB)) := by
  have hopt : optimalBsPower PB snrUpVal ΔB = snrUpVal / ΔB :=
    optimalBsPower_eq_div (le_trans hfeas hPb)
  rw [hopt]
  refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
  exact le_trans (Finset.inf'_le _ hk)
    (case1RobotEE_antitone (hnum k) hPB hpU (div_pos hsnr hΔ) hfeas)

/-- Fractional affine energy efficiency function
$P_b \mapsto \frac{A_k + B P_b}{P_b / P_B + \bar{p}_u}$ arising in Case II on the transition
interval $\mathrm{SNR}_{\mathrm{low}} \le P_b \Delta B \le \mathrm{SNR}_{\mathrm{up}}$. -/
@[nolint defsWithUnderscore]
noncomputable def fractionalAffineEE (Ak B PB pBarU Pb : ℝ) : ℝ :=
  (Ak + B * Pb) / (Pb / PB + pBarU)

/-- Definitional unfolding of `fractionalAffineEE`. -/
theorem fractionalAffineEE_def (Ak B PB pBarU Pb : ℝ) :
    fractionalAffineEE Ak B PB pBarU Pb = (Ak + B * Pb) / (Pb / PB + pBarU) := by
  rfl

/-- Constant numerator term
$A_k = R_u\left(1 - \frac{1 + \chi_u \gamma_u}{2\varepsilon_u^{\mathrm{th}}}\right) +
R_k(1 - \epsilon_k)$ of robot `k` in the Case II linear transition regime. -/
@[nolint defsWithUnderscore]
noncomputable def case2ConstTerm (Ru γ χ εuTh Rk εkNorm : ℝ) : ℝ :=
  Ru * (1 - (1 + χ * γ) / (2 * εuTh)) + Rk * (1 - εkNorm)

/-- Definitional unfolding of `case2ConstTerm`. -/
theorem case2ConstTerm_def (Ru γ χ εuTh Rk εkNorm : ℝ) :
    case2ConstTerm Ru γ χ εuTh Rk εkNorm =
      Ru * (1 - (1 + χ * γ) / (2 * εuTh)) + Rk * (1 - εkNorm) := by
  rfl

/-- Linear numerator slope coefficient
$B = \frac{R_u \chi_u \Delta B}{2 \varepsilon_u^{\mathrm{th}}}$ with respect to $P_b$ in the
Case II linear transition regime. -/
@[nolint defsWithUnderscore]
noncomputable def case2SlopeTerm (Ru χ ΔB εuTh : ℝ) : ℝ :=
  Ru * χ * ΔB / (2 * εuTh)

/-- Definitional unfolding of `case2SlopeTerm`. -/
theorem case2SlopeTerm_def (Ru χ ΔB εuTh : ℝ) :
    case2SlopeTerm Ru χ ΔB εuTh = Ru * χ * ΔB / (2 * εuTh) := by
  rfl

/-- On the half-open/closed transition interval $\mathrm{SNR}_{\mathrm{low}} < P_b \Delta B \le
\mathrm{SNR}_{\mathrm{up}}$ (with $\chi > 0$ and $\varepsilon_u^{\mathrm{th}} \neq 0$),
`robotEnergyEfficiency` evaluated with `omegaDepApprox` equals `fractionalAffineEE` with
coefficients `case2ConstTerm` and `case2SlopeTerm`. -/
theorem robotEnergyEfficiency_eq_fractionalAffineEE_of_mem_Ioc
    (Ru Rk εk εkTh Pb PB Pu PU γ ΔB : ℝ) {εuTh χ : ℝ}
    (hεu : εuTh ≠ 0) (hχ : 0 < χ) (hlow : snrLow γ χ < Pb * ΔB)
    (hup : Pb * ΔB ≤ snrUp γ χ) :
    robotEnergyEfficiency Ru Rk (omegaDepApprox γ χ (Pb * ΔB)) εuTh εk εkTh Pb PB Pu PU =
      fractionalAffineEE (case2ConstTerm Ru γ χ εuTh Rk (normDep εk εkTh))
        (case2SlopeTerm Ru χ ΔB εuTh) PB (normPower Pu PU) Pb := by
  rw [robotEnergyEfficiency_def, omegaDepApprox_of_mem_Ioc hχ hlow hup, fractionalAffineEE_def,
    case2ConstTerm_def, case2SlopeTerm_def, normDep_def, normPower_def]
  field_simp [hεu]
  ring

/-- On the open transition interval $\mathrm{SNR}_{\mathrm{low}} < P_b \Delta B <
\mathrm{SNR}_{\mathrm{up}}$ (for $\varepsilon_u^{\mathrm{th}} \neq 0$),
`robotEnergyEfficiency` evaluated with `omegaDepApprox` equals `fractionalAffineEE` with
coefficients `case2ConstTerm` and `case2SlopeTerm`. -/
theorem robotEnergyEfficiency_eq_fractionalAffineEE
    (Ru Rk εk εkTh Pb PB Pu PU γ χ ΔB : ℝ) {εuTh : ℝ} (hεu : εuTh ≠ 0)
    (hlow : snrLow γ χ < Pb * ΔB) (hup : Pb * ΔB < snrUp γ χ) :
    robotEnergyEfficiency Ru Rk (omegaDepApprox γ χ (Pb * ΔB)) εuTh εk εkTh Pb PB Pu PU =
      fractionalAffineEE (case2ConstTerm Ru γ χ εuTh Rk (normDep εk εkTh))
        (case2SlopeTerm Ru χ ΔB εuTh) PB (normPower Pu PU) Pb := by
  rw [robotEnergyEfficiency_def, omegaDepApprox_of_mem_Ioo hlow hup, fractionalAffineEE_def,
    case2ConstTerm_def, case2SlopeTerm_def, normDep_def, normPower_def]
  field_simp [hεu]
  ring

/-- Exact monotonicity criterion for the Case II fractional affine objective: for $P_B > 0$,
$\bar{p}_u > 0$, and $0 < P_{b,1} \le P_{b,2}$, we have
$\mathrm{fractionalAffineEE}(P_{b,1}) \le \mathrm{fractionalAffineEE}(P_{b,2})$ if and only if
$A_k (P_{b,2} - P_{b,1}) \le B P_B \bar{p}_u (P_{b,2} - P_{b,1})$. -/
theorem fractionalAffineEE_le_iff {Ak B PB pBarU Pb1 Pb2 : ℝ}
    (hPB : 0 < PB) (hpU : 0 < pBarU) (h1 : 0 < Pb1) (h2 : Pb1 ≤ Pb2) :
    fractionalAffineEE Ak B PB pBarU Pb1 ≤ fractionalAffineEE Ak B PB pBarU Pb2 ↔
      Ak * (Pb2 - Pb1) ≤ B * PB * pBarU * (Pb2 - Pb1) := by
  rw [fractionalAffineEE_def, fractionalAffineEE_def]
  have hPb2 : 0 < Pb2 := lt_of_lt_of_le h1 h2
  have hD1 : 0 < Pb1 / PB + pBarU := add_pos (div_pos h1 hPB) hpU
  have hD2 : 0 < Pb2 / PB + pBarU := add_pos (div_pos hPb2 hPB) hpU
  rw [div_le_div_iff₀ hD1 hD2]
  have h_id : ((Ak + B * Pb1) * (Pb2 / PB + pBarU) - (Ak + B * Pb2) * (Pb1 / PB + pBarU)) * PB =
      (Ak - B * PB * pBarU) * (Pb2 - Pb1) := by
    field_simp [hPB.ne']
    ring
  constructor
  · intro hle
    have hmul : ((Ak + B * Pb1) * (Pb2 / PB + pBarU) -
        (Ak + B * Pb2) * (Pb1 / PB + pBarU)) * PB ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hPB.le
    rw [h_id] at hmul
    linarith
  · intro hle
    have hsub : (Ak - B * PB * pBarU) * (Pb2 - Pb1) ≤ 0 := by linarith
    rw [← h_id] at hsub
    have hdiv : (Ak + B * Pb1) * (Pb2 / PB + pBarU) -
        (Ak + B * Pb2) * (Pb1 / PB + pBarU) ≤ 0 :=
      nonpos_of_mul_nonpos_left hsub hPB
    linarith

/-- For strictly ordered powers $0 < P_{b,1} < P_{b,2}$ (with $P_B > 0$ and $\bar{p}_u > 0$), the
Case II fractional affine objective is nondecreasing if and only if the numerator-dominance
condition $A_k \le B P_B \bar{p}_u$ holds. -/
theorem fractionalAffineEE_le_iff_of_lt {Ak B PB pBarU Pb1 Pb2 : ℝ}
    (hPB : 0 < PB) (hpU : 0 < pBarU) (h1 : 0 < Pb1) (h2 : Pb1 < Pb2) :
    fractionalAffineEE Ak B PB pBarU Pb1 ≤ fractionalAffineEE Ak B PB pBarU Pb2 ↔
      Ak ≤ B * PB * pBarU := by
  rw [fractionalAffineEE_le_iff hPB hpU h1 h2.le]
  exact mul_le_mul_iff_left₀ (sub_pos.mpr h2)

/-- Unified BS-layer per-robot energy efficiency function across Case II
($P_b \le \mathrm{SNR}_{\mathrm{up}} / \Delta B$) and Case I
($P_b > \mathrm{SNR}_{\mathrm{up}} / \Delta B$). -/
@[nolint defsWithUnderscore]
noncomputable def bsLayerRobotEE (Ak B snrUpVal ΔB PB pBarU Pb : ℝ) : ℝ :=
  if Pb ≤ snrUpVal / ΔB then
    fractionalAffineEE Ak B PB pBarU Pb
  else
    (Ak + B * (snrUpVal / ΔB)) / (Pb / PB + pBarU)

/-- Definitional unfolding of `bsLayerRobotEE`. -/
theorem bsLayerRobotEE_def (Ak B snrUpVal ΔB PB pBarU Pb : ℝ) :
    bsLayerRobotEE Ak B snrUpVal ΔB PB pBarU Pb =
      if Pb ≤ snrUpVal / ΔB then
        fractionalAffineEE Ak B PB pBarU Pb
      else
        (Ak + B * (snrUpVal / ΔB)) / (Pb / PB + pBarU) := by
  rfl

/-- At the boundary $P_b = \mathrm{SNR}_{\mathrm{up}} / \Delta B$, `bsLayerRobotEE` agrees with
`fractionalAffineEE`. -/
@[simp, grind =]
theorem bsLayerRobotEE_at_div (Ak B snrUpVal ΔB PB pBarU : ℝ) :
    bsLayerRobotEE Ak B snrUpVal ΔB PB pBarU (snrUpVal / ΔB) =
      fractionalAffineEE Ak B PB pBarU (snrUpVal / ΔB) := by
  simp [bsLayerRobotEE_def]

/-- Global BS transmit power optimality across both Case I and Case II: under the
numerator-dominance condition $\forall k,\, A_k \le B P_B \bar{p}_u$ and
$\mathrm{SNR}_{\mathrm{up}} / \Delta B \le P_B$, the candidate power
`optimalBsPower PB snrUpVal ΔB = snrUpVal / ΔB` maximizes the worst-case BS-layer energy efficiency
over all feasible powers $P_b \in (0, P_B]$. -/
theorem bsLayerSysEE_le_at_optimalBsPower {K : Type*} [Fintype K] [Nonempty K]
    (Ak : K → ℝ) {B snrUpVal ΔB PB pBarU Pb : ℝ}
    (hDom : ∀ k, Ak k ≤ B * PB * pBarU)
    (hNum : ∀ k, 0 ≤ Ak k + B * (snrUpVal / ΔB))
    (hPB : 0 < PB) (hpU : 0 < pBarU) (hsnr : 0 < snrUpVal) (hΔ : 0 < ΔB)
    (hBudget : snrUpVal / ΔB ≤ PB) (hPb0 : 0 < Pb) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ bsLayerRobotEE (Ak k) B snrUpVal ΔB PB pBarU Pb) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ bsLayerRobotEE (Ak k) B snrUpVal ΔB PB pBarU
          (optimalBsPower PB snrUpVal ΔB)) := by
  rw [optimalBsPower_eq_div hBudget]
  refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
  refine le_trans (Finset.inf'_le _ hk) ?_
  rw [bsLayerRobotEE_at_div, bsLayerRobotEE_def]
  split_ifs with hcase
  · rw [fractionalAffineEE_le_iff hPB hpU hPb0 hcase]
    exact mul_le_mul_of_nonneg_right (hDom k) (sub_nonneg.mpr hcase)
  · push Not at hcase
    rw [fractionalAffineEE_def]
    have hD1 : 0 < (snrUpVal / ΔB) / PB + pBarU :=
      add_pos (div_pos (div_pos hsnr hΔ) hPB) hpU
    have hdiv : (snrUpVal / ΔB) / PB ≤ Pb / PB :=
      div_le_div_of_nonneg_right hcase.le hPB.le
    have hD12 : (snrUpVal / ΔB) / PB + pBarU ≤ Pb / PB + pBarU := by linarith
    exact div_le_div_of_nonneg_left (hNum k) hD1 hD12

/-- Direct Lemma 2 global optimality theorem stated on `sysEnergyEfficiency`, `omegaDepApprox`, and
`IsFeasiblePower` across both regimes ($P_b \le P_b(b_u)$ and $P_b > P_b(b_u)$, covering both
$\mathrm{SNR}_{\mathrm{up}}/\Delta B \le P_B$ and $P_B < \mathrm{SNR}_{\mathrm{up}}/\Delta B$):
for every feasible BS power `Pb` satisfying `IsFeasiblePower PB Pb` and the reliability constraint
`omegaDepApprox γ χ (Pb * ΔB) ≤ εuTh` (with `0 < εuTh < 1`), under the numerator-dominance
condition $A_k \le B P_B \bar{p}_u$, the system energy efficiency is bounded above by its value at
`optimalBsPower PB (snrUp γ χ) ΔB`. -/
theorem sysEnergyEfficiency_le_at_optimalBsPower {K : Type*} [Fintype K] [Nonempty K]
    (Ru : ℝ) (Rk εk εkTh : K → ℝ) {εuTh γ χ ΔB PB Pu PU Pb : ℝ}
    (hDom : ∀ k : K,
      case2ConstTerm Ru γ χ εuTh (Rk k) (normDep (εk k) (εkTh k)) ≤
        case2SlopeTerm Ru χ ΔB εuTh * PB * normPower Pu PU)
    (hNum : ∀ k : K, 0 ≤ Ru + Rk k * (1 - normDep (εk k) (εkTh k)))
    (hεuPos : 0 < εuTh) (hεuLt : εuTh < 1) (hχ : 0 < χ) (hsnr : 0 < snrUp γ χ)
    (hΔ : 0 < ΔB) (hPB : 0 < PB) (hPu : 0 < Pu) (hPU : 0 < PU)
    (hPbFeas : IsFeasiblePower PB Pb)
    (hPbDep : omegaDepApprox γ χ (Pb * ΔB) ≤ εuTh) :
    sysEnergyEfficiency Ru Rk (omegaDepApprox γ χ (Pb * ΔB)) εuTh εk εkTh Pb PB Pu PU ≤
      sysEnergyEfficiency Ru Rk
        (omegaDepApprox γ χ (optimalBsPower PB (snrUp γ χ) ΔB * ΔB))
        εuTh εk εkTh (optimalBsPower PB (snrUp γ χ) ΔB) PB Pu PU := by
  let PbOpt := optimalBsPower PB (snrUp γ χ) ΔB
  have hPb0 : 0 < Pb := (isFeasiblePower_iff PB Pb).mp hPbFeas |>.1
  have hPbLePB : Pb ≤ PB := (isFeasiblePower_iff PB Pb).mp hPbFeas |>.2
  have hOpt0 : 0 < PbOpt := optimalBsPower_pos hPB hsnr hΔ
  have hOptLeDiv : PbOpt ≤ snrUp γ χ / ΔB := optimalBsPower_le_div PB (snrUp γ χ) ΔB
  have hpU : 0 < normPower Pu PU := by rw [normPower_def]; exact div_pos hPu hPU
  have hlow_lt : snrLow γ χ < Pb * ΔB := by
    by_contra! hle
    have hone := omegaDepApprox_of_le_snrLow hle
    linarith
  have hOptLow : snrLow γ χ < PbOpt * ΔB := by
    rcases le_or_gt (snrUp γ χ / ΔB) PB with hBud | hBud
    · rw [show PbOpt = snrUp γ χ / ΔB from optimalBsPower_eq_div hBud, div_mul_cancel₀ _ hΔ.ne']
      exact snrLow_lt_snrUp γ hχ
    · have hEqPB : PbOpt = PB := min_eq_left hBud.le
      exact lt_of_lt_of_le hlow_lt (mul_le_mul_of_nonneg_right (hEqPB ▸ hPbLePB) hΔ.le)
  have hOptUp : PbOpt * ΔB ≤ snrUp γ χ := (le_div_iff₀ hΔ).mp hOptLeDiv
  rw [sysEnergyEfficiency_def, sysEnergyEfficiency_def]
  refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
  refine le_trans (Finset.inf'_le _ hk) ?_
  rw [robotEnergyEfficiency_eq_fractionalAffineEE_of_mem_Ioc Ru (Rk k) (εk k) (εkTh k)
    PbOpt PB Pu PU γ ΔB hεuPos.ne' hχ hOptLow hOptUp]
  by_cases hCase2 : Pb * ΔB ≤ snrUp γ χ
  · have hPbLeOpt : Pb ≤ PbOpt := le_min hPbLePB ((le_div_iff₀ hΔ).mpr hCase2)
    rw [robotEnergyEfficiency_eq_fractionalAffineEE_of_mem_Ioc Ru (Rk k) (εk k) (εkTh k)
      Pb PB Pu PU γ ΔB hεuPos.ne' hχ hlow_lt hCase2]
    rw [fractionalAffineEE_le_iff hPB hpU hPb0 hPbLeOpt]
    exact mul_le_mul_of_nonneg_right (hDom k) (sub_nonneg.mpr hPbLeOpt)
  · push Not at hCase2
    have hBudget : snrUp γ χ / ΔB ≤ PB :=
      le_trans ((div_le_iff₀ hΔ).mpr hCase2.le) hPbLePB
    have hOptDiv : PbOpt = snrUp γ χ / ΔB := optimalBsPower_eq_div hBudget
    have hOptCase1 : snrUp γ χ ≤ PbOpt * ΔB := by
      rw [hOptDiv, div_mul_cancel₀ _ hΔ.ne']
    have hPbGeOpt : PbOpt ≤ Pb := by
      rw [hOptDiv]
      exact (div_le_iff₀ hΔ).mpr hCase2.le
    rw [robotEnergyEfficiency_eq_case1RobotEE Ru (Rk k) εuTh (εk k) (εkTh k)
      Pb PB Pu PU γ hχ hCase2.le]
    have hCase1Opt :
        fractionalAffineEE (case2ConstTerm Ru γ χ εuTh (Rk k) (normDep (εk k) (εkTh k)))
          (case2SlopeTerm Ru χ ΔB εuTh) PB (normPower Pu PU) PbOpt =
        case1RobotEE Ru (Rk k) (normDep (εk k) (εkTh k)) PB (normPower Pu PU) PbOpt := by
      rw [← robotEnergyEfficiency_eq_fractionalAffineEE_of_mem_Ioc Ru (Rk k) (εk k) (εkTh k)
        PbOpt PB Pu PU γ ΔB hεuPos.ne' hχ hOptLow hOptUp]
      exact robotEnergyEfficiency_eq_case1RobotEE Ru (Rk k) εuTh (εk k) (εkTh k)
        PbOpt PB Pu PU γ hχ hOptCase1
    rw [hCase1Opt]
    exact case1RobotEE_antitone (hNum k) hPB hpU.le hOpt0 hPbGeOpt

/-- Specialization of `sysEnergyEfficiency_le_at_optimalBsPower` directly to the physical BS-HAP-UAV
SNR `uavSnr Pb G σ0Sq h Θ H v` and cascaded gain factor `ΔB = channelGainFactor G σ0Sq h Θ H v`.
-/
theorem sysEnergyEfficiency_uavSnr_le_at_optimalBsPower {K : Type*} [Fintype K] [Nonempty K]
    {N M : ℕ} (G σ0Sq : ℝ) (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ)
    (Ru : ℝ) (Rk εk εkTh : K → ℝ) {εuTh γ χ PB Pu PU Pb : ℝ}
    (hDom : ∀ k : K,
      case2ConstTerm Ru γ χ εuTh (Rk k) (normDep (εk k) (εkTh k)) ≤
        case2SlopeTerm Ru χ (channelGainFactor G σ0Sq h Θ H v) εuTh * PB * normPower Pu PU)
    (hNum : ∀ k : K, 0 ≤ Ru + Rk k * (1 - normDep (εk k) (εkTh k)))
    (hεuPos : 0 < εuTh) (hεuLt : εuTh < 1) (hχ : 0 < χ) (hsnr : 0 < snrUp γ χ)
    (hΔ : 0 < channelGainFactor G σ0Sq h Θ H v) (hPB : 0 < PB) (hPu : 0 < Pu) (hPU : 0 < PU)
    (hPbFeas : IsFeasiblePower PB Pb)
    (hPbDep : omegaDepApprox γ χ (uavSnr Pb G σ0Sq h Θ H v) ≤ εuTh) :
    sysEnergyEfficiency Ru Rk (omegaDepApprox γ χ (uavSnr Pb G σ0Sq h Θ H v))
        εuTh εk εkTh Pb PB Pu PU ≤
      sysEnergyEfficiency Ru Rk
        (omegaDepApprox γ χ
          (uavSnr (optimalBsPower PB (snrUp γ χ) (channelGainFactor G σ0Sq h Θ H v))
            G σ0Sq h Θ H v))
        εuTh εk εkTh
        (optimalBsPower PB (snrUp γ χ) (channelGainFactor G σ0Sq h Θ H v)) PB Pu PU := by
  simp_rw [uavSnr_eq_mul_channelGainFactor] at hPbDep ⊢
  exact sysEnergyEfficiency_le_at_optimalBsPower Ru Rk εk εkTh hDom hNum hεuPos hεuLt hχ hsnr
    hΔ hPB hPu hPU hPbFeas hPbDep

/-- Coupled BS-layer energy efficiency objective (Eq. (34a)) evaluated directly on
`sysEnergyEfficiency`, `omegaDepApprox`, and `uavSnr` as a function of `(bu, Pb)`. -/
@[nolint defsWithUnderscore]
noncomputable def bsLayerObj {K : Type*} [Fintype K] [Nonempty K]
    {N M : ℕ} (G σ0Sq : ℝ) (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ)
    (FB PB Pu PU εuTh : ℝ) (Rk εk εkTh : K → ℝ) (bu : ℕ) (Pb : ℝ) : ℝ :=
  let Ru := codingRate FB bu
  let γ := shannonThreshold Ru
  let χ := depSlopeParam bu Ru
  sysEnergyEfficiency Ru Rk (omegaDepApprox γ χ (uavSnr Pb G σ0Sq h Θ H v))
    εuTh εk εkTh Pb PB Pu PU

/-- Definitional unfolding of `bsLayerObj`. -/
theorem bsLayerObj_def {K : Type*} [Fintype K] [Nonempty K]
    {N M : ℕ} (G σ0Sq : ℝ) (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ)
    (FB PB Pu PU εuTh : ℝ) (Rk εk εkTh : K → ℝ) (bu : ℕ) (Pb : ℝ) :
    bsLayerObj G σ0Sq h Θ H v FB PB Pu PU εuTh Rk εk εkTh bu Pb =
      sysEnergyEfficiency (codingRate FB bu) Rk
        (omegaDepApprox (shannonThreshold (codingRate FB bu))
          (depSlopeParam bu (codingRate FB bu)) (uavSnr Pb G σ0Sq h Θ H v))
        εuTh εk εkTh Pb PB Pu PU := by
  rfl

/-- Candidate optimal BS transmit power policy
$P_b(b_u) = \min\{P_B, \mathrm{SNR}_{\mathrm{up}}(b_u) / \Delta B\}$ (Eq. (35)) as an explicit
function of the BS blocklength `bu`. -/
@[nolint defsWithUnderscore]
noncomputable def bsLayerPowerPolicy (FB PB ΔB : ℝ) (bu : ℕ) : ℝ :=
  let Ru := codingRate FB bu
  let γ := shannonThreshold Ru
  let χ := depSlopeParam bu Ru
  optimalBsPower PB (snrUp γ χ) ΔB

/-- Definitional unfolding of `bsLayerPowerPolicy`. -/
theorem bsLayerPowerPolicy_def (FB PB ΔB : ℝ) (bu : ℕ) :
    bsLayerPowerPolicy FB PB ΔB bu =
      optimalBsPower PB
        (snrUp (shannonThreshold (codingRate FB bu)) (depSlopeParam bu (codingRate FB bu)))
        ΔB := by
  rfl

/-- For positive packet size `FB > 0`, blocklength `0 < bu`, power budget `PB > 0`, and channel
gain factor `ΔB > 0`, the candidate BS power policy `bsLayerPowerPolicy` satisfies
`IsFeasiblePower PB`. -/
theorem bsLayerPowerPolicy_isFeasiblePower {FB PB ΔB : ℝ} {bu : ℕ}
    (hFB : 0 < FB) (hbu : 0 < bu) (hPB : 0 < PB) (hΔ : 0 < ΔB) :
    IsFeasiblePower PB (bsLayerPowerPolicy FB PB ΔB bu) := by
  have hbuReal : (0 : ℝ) < (bu : ℝ) := Nat.cast_pos.mpr hbu
  have hR : 0 < codingRate FB bu := codingRate_pos hFB hbuReal
  have hχ : 0 < depSlopeParam bu (codingRate FB bu) := depSlopeParam_pos hbuReal hR
  have hsnr : 0 < snrUp (shannonThreshold (codingRate FB bu))
      (depSlopeParam bu (codingRate FB bu)) :=
    lt_trans (shannonThreshold_pos hR) (gamma_lt_snrUp _ hχ)
  rw [bsLayerPowerPolicy_def]
  exact isFeasiblePower_optimalBsPower hPB hsnr hΔ

/-- Whenever some feasible power `Pb` satisfies `omegaDepApprox γ χ (uavSnr Pb ...) ≤ εuTh` at
blocklength `bu` (`0 < bu`, `FB > 0`, `0 ≤ εuTh`, `ΔB > 0`), the candidate policy
`bsLayerPowerPolicy FB PB ΔB bu` also satisfies the first-hop DEP constraint `≤ εuTh`. -/
theorem omegaDepApprox_bsLayerPowerPolicy_le {N M : ℕ} (G σ0Sq : ℝ) (h : Fin N → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ)
    {FB PB εuTh Pb : ℝ} {bu : ℕ}
    (hFB : 0 < FB) (hbu : 0 < bu) (hεu : 0 ≤ εuTh)
    (hΔ : 0 < channelGainFactor G σ0Sq h Θ H v)
    (hPbFeas : IsFeasiblePower PB Pb)
    (hPbDep : omegaDepApprox (shannonThreshold (codingRate FB bu))
      (depSlopeParam bu (codingRate FB bu)) (uavSnr Pb G σ0Sq h Θ H v) ≤ εuTh) :
    omegaDepApprox (shannonThreshold (codingRate FB bu))
      (depSlopeParam bu (codingRate FB bu))
      (uavSnr (bsLayerPowerPolicy FB PB (channelGainFactor G σ0Sq h Θ H v) bu)
        G σ0Sq h Θ H v) ≤ εuTh := by
  let ΔB := channelGainFactor G σ0Sq h Θ H v
  let Ru := codingRate FB bu
  let γ := shannonThreshold Ru
  let χ := depSlopeParam bu Ru
  have hbuReal : (0 : ℝ) < (bu : ℝ) := Nat.cast_pos.mpr hbu
  have hR : 0 < Ru := codingRate_pos hFB hbuReal
  have hχ : 0 < χ := depSlopeParam_pos hbuReal hR
  rw [bsLayerPowerPolicy_def, uavSnr_eq_mul_channelGainFactor]
  rcases le_or_gt (snrUp γ χ / ΔB) PB with hBud | hBud
  · rw [optimalBsPower_eq_div hBud, div_mul_cancel₀ _ hΔ.ne', omegaDepApprox_snrUp γ hχ]
    exact hεu
  · have hEq : optimalBsPower PB (snrUp γ χ) ΔB = PB := min_eq_left hBud.le
    rw [hEq]
    have hPbLe : Pb ≤ PB := (isFeasiblePower_iff PB Pb).mp hPbFeas |>.2
    have hSnrLe : Pb * ΔB ≤ PB * ΔB := mul_le_mul_of_nonneg_right hPbLe hΔ.le
    rw [uavSnr_eq_mul_channelGainFactor] at hPbDep
    exact le_trans (antitone_omegaDepApprox hχ hSnrLe) hPbDep

/-- Finite feasible BS blocklength set (Eq. (36b)): all integer blocklengths
$b_u \in [B_u^{\min}, B_u^{\max}] \cap \mathbb{Z}^+$ whose candidate power policy $P_b(b_u)$
satisfies $\Omega(\mathrm{SNR}_u) \le \varepsilon_u^{\mathrm{th}}$. -/
@[nolint defsWithUnderscore]
noncomputable def bsFeasibleBlocklengths {N M : ℕ} (BuMin BuMax : ℕ)
    (FB PB εuTh G σ0Sq : ℝ) (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (v : Fin M → ℂ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun bu ↦
      let Ru := codingRate FB bu
      let γ := shannonThreshold Ru
      let χ := depSlopeParam bu Ru
      let PbOpt := bsLayerPowerPolicy FB PB (channelGainFactor G σ0Sq h Θ H v) bu
      omegaDepApprox γ χ (uavSnr PbOpt G σ0Sq h Θ H v) ≤ εuTh)
    (Classical.decPred _)
    (Finset.Icc (max 1 BuMin) BuMax)

/-- Membership characterization for `bsFeasibleBlocklengths`. -/
theorem mem_bsFeasibleBlocklengths_iff {N M : ℕ} {BuMin BuMax : ℕ}
    {FB PB εuTh G σ0Sq : ℝ} {h : Fin N → ℂ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    {H : Matrix (Fin N) (Fin M) ℂ} {v : Fin M → ℂ} {bu : ℕ} :
    bu ∈ bsFeasibleBlocklengths BuMin BuMax FB PB εuTh G σ0Sq h Θ H v ↔
      IsFeasibleBlocklength BuMin BuMax bu ∧
        omegaDepApprox (shannonThreshold (codingRate FB bu))
          (depSlopeParam bu (codingRate FB bu))
          (uavSnr (bsLayerPowerPolicy FB PB (channelGainFactor G σ0Sq h Θ H v) bu)
            G σ0Sq h Θ H v) ≤ εuTh := by
  simp only [bsFeasibleBlocklengths, Finset.mem_filter, Finset.mem_Icc, isFeasibleBlocklength_iff,
    max_le_iff]
  exact and_congr_left fun _ ↦
    ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by omega, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩⟩

/-- Deterministic exhaustive-search maximizer over a finite set `S : Finset ℕ` for `f : ℕ → ℝ`
(sorting `S` in ascending order and keeping the earliest maximizer; returns `0` when `S = ∅`). -/
@[nolint defsWithUnderscore]
noncomputable def bsLayerArgmax (f : ℕ → ℝ) (S : Finset ℕ) : ℕ :=
  match S.sort (· ≤ ·) with
  | [] => 0
  | b :: bs => bs.foldl (fun acc x ↦ if f acc < f x then x else acc) b

private lemma foldl_argmax_mem {S : Finset ℕ} (f : ℕ → ℝ) (b : ℕ) (bs : List ℕ)
    (hb : b ∈ S) (hbs : ∀ x ∈ bs, x ∈ S) :
    bs.foldl (fun acc x ↦ if f acc < f x then x else acc) b ∈ S := by
  induction bs generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : x ∈ S := hbs x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ S := fun y hy ↦ hbs y (by simp [hy])
    split_ifs
    · exact ih x hx hxs
    · exact ih b hb hxs

private lemma le_foldl_argmax (f : ℕ → ℝ) (b : ℕ) (bs : List ℕ) :
    f b ≤ f (bs.foldl (fun acc x ↦ if f acc < f x then x else acc) b) ∧
      ∀ x ∈ bs, f x ≤ f (bs.foldl (fun acc x ↦ if f acc < f x then x else acc) b) := by
  induction bs generalizing b with
  | nil => exact ⟨le_rfl, fun _ hx ↦ by simp at hx⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split_ifs with hlt
    · have ihx := ih x
      refine ⟨le_trans hlt.le ihx.1, fun y hy ↦ ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ihx.1
      · exact ihx.2 y hy
    · push Not at hlt
      have ihb := ih b
      refine ⟨ihb.1, fun y hy ↦ ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact le_trans hlt ihb.1
      · exact ihb.2 y hy

/-- Whenever `S : Finset ℕ` is nonempty, `bsLayerArgmax f S` belongs to `S`. -/
theorem bsLayerArgmax_mem (f : ℕ → ℝ) {S : Finset ℕ} (hS : S.Nonempty) :
    bsLayerArgmax f S ∈ S := by
  unfold bsLayerArgmax
  cases hsort : S.sort (· ≤ ·) with
  | nil =>
    rcases hS with ⟨a, ha⟩
    have hmem : a ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ha
    rw [hsort] at hmem
    simp at hmem
  | cons b bs =>
    have hmem : ∀ x ∈ b :: bs, x ∈ S := fun x hx ↦ by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]
      exact hx
    exact foldl_argmax_mem f b bs (hmem b (by simp)) (fun x hx ↦ hmem x (by simp [hx]))

/-- For every `b ∈ S`, `f b ≤ f (bsLayerArgmax f S)`. -/
theorem le_bsLayerArgmax (f : ℕ → ℝ) {S : Finset ℕ} {b : ℕ} (hb : b ∈ S) :
    f b ≤ f (bsLayerArgmax f S) := by
  unfold bsLayerArgmax
  have hmem : b ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hb
  cases hsort : S.sort (· ≤ ·) with
  | nil =>
    rw [hsort] at hmem
    simp at hmem
  | cons a xs =>
    rw [hsort] at hmem
    have hfold := le_foldl_argmax f a xs
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hx
    · exact hfold.1
    · exact hfold.2 b hx

/-- For a nonempty finite set `S : Finset ℕ`, `f (bsLayerArgmax f S)` equals `S.sup' hS f`. -/
theorem apply_bsLayerArgmax_eq_sup' (f : ℕ → ℝ) {S : Finset ℕ} (hS : S.Nonempty) :
    f (bsLayerArgmax f S) = S.sup' hS f :=
  le_antisymm (Finset.le_sup' f (bsLayerArgmax_mem f hS))
    (Finset.sup'_le hS f fun _ hb ↦ le_bsLayerArgmax f hb)

/-- Concrete alternating BS-layer optimization step (Lemma 2 & Algorithm 3 lines 8–9): given current
state `(bu, Pb)`, updates transmit power via `bsLayerPowerPolicy` at `bu` and deterministically
maximizes the reduced Eq. (36) blocklength problem over `bsFeasibleBlocklengths` using
`bsLayerArgmax`. -/
@[nolint defsWithUnderscore]
noncomputable def bsAlternatingStep {K : Type*} [Fintype K] [Nonempty K]
    {N M : ℕ} (BuMin BuMax : ℕ) (FB PB Pu PU εuTh G σ0Sq : ℝ)
    (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) (Rk εk εkTh : K → ℝ) (state : ℕ × ℝ) : ℕ × ℝ :=
  let ΔB := channelGainFactor G σ0Sq h Θ H v
  let PbNew := bsLayerPowerPolicy FB PB ΔB state.1
  let S := bsFeasibleBlocklengths BuMin BuMax FB PB εuTh G σ0Sq h Θ H v
  let f := fun bu ↦ bsLayerObj G σ0Sq h Θ H v FB PB Pu PU εuTh Rk εk εkTh bu
    (bsLayerPowerPolicy FB PB ΔB bu)
  let buNew := bsLayerArgmax f S
  (buNew, PbNew)

/-- Definitional unfolding of `bsAlternatingStep`. -/
theorem bsAlternatingStep_def {K : Type*} [Fintype K] [Nonempty K]
    {N M : ℕ} (BuMin BuMax : ℕ) (FB PB Pu PU εuTh G σ0Sq : ℝ)
    (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) (Rk εk εkTh : K → ℝ) (state : ℕ × ℝ) :
    bsAlternatingStep BuMin BuMax FB PB Pu PU εuTh G σ0Sq h Θ H v Rk εk εkTh state =
      (bsLayerArgmax
        (fun bu ↦ bsLayerObj G σ0Sq h Θ H v FB PB Pu PU εuTh Rk εk εkTh bu
          (bsLayerPowerPolicy FB PB (channelGainFactor G σ0Sq h Θ H v) bu))
        (bsFeasibleBlocklengths BuMin BuMax FB PB εuTh G σ0Sq h Θ H v),
      bsLayerPowerPolicy FB PB (channelGainFactor G σ0Sq h Θ H v) state.1) := by
  rfl

/-- Two-iteration convergence of alternating BS-layer optimization (Lemma 2, Section IV.B.1 &
Remark 2, Appendix D): starting from any initial pair `(bu0, Pb0)`, under numerator dominance,
positivity, and existence of at least one feasible Eq. (34) pair, after two iterations of
`bsAlternatingStep` the iterate `s2` becomes stationary, satisfies all Eq. (34b) feasibility
constraints, and globally maximizes `bsLayerObj` (`sysEnergyEfficiency`) over all feasible pairs
`(bu, Pb)`. -/
theorem bsAlternating_two_iterations_optimal {K : Type*} [Fintype K] [Nonempty K]
    {N M : ℕ} (BuMin BuMax : ℕ) (FB PB Pu PU εuTh G σ0Sq : ℝ)
    (h : Fin N → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (v : Fin M → ℂ) (Rk εk εkTh : K → ℝ)
    (hDom : ∀ bu : ℕ, IsFeasibleBlocklength BuMin BuMax bu → ∀ k : K,
      case2ConstTerm (codingRate FB bu) (shannonThreshold (codingRate FB bu))
          (depSlopeParam bu (codingRate FB bu)) εuTh (Rk k) (normDep (εk k) (εkTh k)) ≤
        case2SlopeTerm (codingRate FB bu) (depSlopeParam bu (codingRate FB bu))
          (channelGainFactor G σ0Sq h Θ H v) εuTh * PB * normPower Pu PU)
    (hNum : ∀ bu : ℕ, IsFeasibleBlocklength BuMin BuMax bu → ∀ k : K,
      0 ≤ codingRate FB bu + Rk k * (1 - normDep (εk k) (εkTh k)))
    (hFB : 0 < FB) (hεuPos : 0 < εuTh) (hεuLt : εuTh < 1)
    (hΔ : 0 < channelGainFactor G σ0Sq h Θ H v) (hPB : 0 < PB) (hPu : 0 < Pu) (hPU : 0 < PU)
    (hInit : ∃ buInit PbInit,
      IsFeasibleBlocklength BuMin BuMax buInit ∧
      IsFeasiblePower PB PbInit ∧
      omegaDepApprox (shannonThreshold (codingRate FB buInit))
        (depSlopeParam buInit (codingRate FB buInit))
        (uavSnr PbInit G σ0Sq h Θ H v) ≤ εuTh)
    (bu0 : ℕ) (Pb0 : ℝ) :
    let step := bsAlternatingStep BuMin BuMax FB PB Pu PU εuTh G σ0Sq h Θ H v Rk εk εkTh
    let s1 := step (bu0, Pb0)
    let s2 := step s1
    let ΔB := channelGainFactor G σ0Sq h Θ H v
    let S := bsFeasibleBlocklengths BuMin BuMax FB PB εuTh G σ0Sq h Θ H v
    let f := fun bu ↦ bsLayerObj G σ0Sq h Θ H v FB PB Pu PU εuTh Rk εk εkTh bu
      (bsLayerPowerPolicy FB PB ΔB bu)
    let buStar := bsLayerArgmax f S
    s1.1 = buStar ∧
      s2 = (buStar, bsLayerPowerPolicy FB PB ΔB buStar) ∧
      step s2 = s2 ∧
      IsFeasibleBlocklength BuMin BuMax s2.1 ∧
      IsFeasiblePower PB s2.2 ∧
      omegaDepApprox (shannonThreshold (codingRate FB s2.1))
        (depSlopeParam s2.1 (codingRate FB s2.1)) (uavSnr s2.2 G σ0Sq h Θ H v) ≤ εuTh ∧
      ∀ (bu : ℕ) (Pb : ℝ),
        IsFeasibleBlocklength BuMin BuMax bu →
        IsFeasiblePower PB Pb →
        omegaDepApprox (shannonThreshold (codingRate FB bu))
          (depSlopeParam bu (codingRate FB bu)) (uavSnr Pb G σ0Sq h Θ H v) ≤ εuTh →
        bsLayerObj G σ0Sq h Θ H v FB PB Pu PU εuTh Rk εk εkTh bu Pb ≤
          bsLayerObj G σ0Sq h Θ H v FB PB Pu PU εuTh Rk εk εkTh s2.1 s2.2 := by
  intro step s1 s2 ΔB S f buStar
  rcases hInit with ⟨buInit, PbInit, hbuInit, hPbInit, hDepInit⟩
  have hbuInit_mem : buInit ∈ S := mem_bsFeasibleBlocklengths_iff.mpr
    ⟨hbuInit, omegaDepApprox_bsLayerPowerPolicy_le G σ0Sq h Θ H v hFB
      ((isFeasibleBlocklength_iff _ _ _).mp hbuInit).1 hεuPos.le hΔ hPbInit hDepInit⟩
  have hS_ne : S.Nonempty := ⟨buInit, hbuInit_mem⟩
  have hbuStar_mem : buStar ∈ S := bsLayerArgmax_mem f hS_ne
  have hbuStar_spec := mem_bsFeasibleBlocklengths_iff.mp hbuStar_mem
  have hs1 : s1.1 = buStar := rfl
  have hs2 : s2 = (buStar, bsLayerPowerPolicy FB PB ΔB buStar) := rfl
  have hstat : step s2 = s2 := rfl
  have hs2_feas : IsFeasibleBlocklength BuMin BuMax s2.1 := hbuStar_spec.1
  have hs2_pow : IsFeasiblePower PB s2.2 :=
    bsLayerPowerPolicy_isFeasiblePower hFB ((isFeasibleBlocklength_iff _ _ _).mp hs2_feas).1
      hPB hΔ
  have hs2_dep : omegaDepApprox (shannonThreshold (codingRate FB s2.1))
      (depSlopeParam s2.1 (codingRate FB s2.1)) (uavSnr s2.2 G σ0Sq h Θ H v) ≤ εuTh :=
    hbuStar_spec.2
  refine ⟨hs1, hs2, hstat, hs2_feas, hs2_pow, hs2_dep, fun bu Pb hbu hPb hDep ↦ ?_⟩
  have hbu0 : 0 < bu := ((isFeasibleBlocklength_iff _ _ _).mp hbu).1
  have hbuR : (0 : ℝ) < (bu : ℝ) := Nat.cast_pos.mpr hbu0
  have hR : 0 < codingRate FB bu := codingRate_pos hFB hbuR
  have hχ : 0 < depSlopeParam bu (codingRate FB bu) := depSlopeParam_pos hbuR hR
  have hsnr : 0 < snrUp (shannonThreshold (codingRate FB bu))
      (depSlopeParam bu (codingRate FB bu)) :=
    lt_trans (shannonThreshold_pos hR) (gamma_lt_snrUp _ hχ)
  have hle_pow : bsLayerObj G σ0Sq h Θ H v FB PB Pu PU εuTh Rk εk εkTh bu Pb ≤
      bsLayerObj G σ0Sq h Θ H v FB PB Pu PU εuTh Rk εk εkTh bu
        (bsLayerPowerPolicy FB PB ΔB bu) := by
    rw [bsLayerObj_def, bsLayerObj_def, bsLayerPowerPolicy_def]
    exact sysEnergyEfficiency_uavSnr_le_at_optimalBsPower G σ0Sq h Θ H v
      (codingRate FB bu) Rk εk εkTh (hDom bu hbu) (hNum bu hbu)
      hεuPos hεuLt hχ hsnr hΔ hPB hPu hPU hPb hDep
  have hbu_mem : bu ∈ S := mem_bsFeasibleBlocklengths_iff.mpr
    ⟨hbu, omegaDepApprox_bsLayerPowerPolicy_le G σ0Sq h Θ H v hFB hbu0 hεuPos.le hΔ hPb hDep⟩
  exact le_trans hle_pow (le_bsLayerArgmax f hbu_mem)

/-- Physical $N = M = 2$ Case II counterexample directly on `sysEnergyEfficiency`, `uavSnr`,
`codingRate`, `shannonThreshold`, `depSlopeParam`, `bsHapChannel`, `hapUavChannel`,
`risPhaseMatrix`, and unit-norm MRT precoding `v`: when the numerator-dominance inequality
$A_k \le B P_B \bar{p}_u$ fails on valid system parameters satisfying all BS-layer constraints
($\Omega(\mathrm{SNR}_u) \le \varepsilon_u^{\mathrm{th}}$ and $0 < P_b \le P_B$), an interior
Case II power $P_b < \mathrm{optimalBsPower}\,P_B\,\mathrm{SNR}_{\mathrm{up}}\,\Delta B$ achieves
strictly higher `sysEnergyEfficiency` than `optimalBsPower`. -/
theorem exists_case2_gt_optimalBsPower :
    let h : Fin 2 → ℂ := hapUavChannel (N := 2) (L := 1) (fun _ ↦ 1) (1 / 2) (fun _ ↦ 0)
    let H : Matrix (Fin 2) (Fin 2) ℂ := bsHapChannel (N := 2) (M := 2) 1 (1 / 2) (1 / 2) 0 0
    let Θ : Matrix (Fin 2) (Fin 2) ℂ := risPhaseMatrix (fun _ ↦ 0)
    let v : Fin 2 → ℂ := fun m ↦ (Real.sqrt 2 : ℂ)⁻¹ * ulaSteeringVec 2 (1 / 2) 0 m
    let G : ℝ := 1
    let σ0Sq : ℝ := 8
    let bu : ℕ := 100
    let bk : Fin 1 → ℕ := fun _ ↦ 100
    let FB : ℝ := 100
    let Fk : Fin 1 → ℝ := fun _ ↦ 10000
    let Ru := codingRate FB bu
    let Rk : Fin 1 → ℝ := fun k ↦ codingRate (Fk k) (bk k)
    let γ := shannonThreshold Ru
    let χ := depSlopeParam bu Ru
    let PB : ℝ := 10
    let Pu : ℝ := 1
    let PU : ℝ := 1
    let εuTh : ℝ := 1 / 2
    let εk : Fin 1 → ℝ := fun _ ↦ 0
    let εkTh : Fin 1 → ℝ := fun _ ↦ 1
    let ΔB := channelGainFactor G σ0Sq h Θ H v
    let PbOpt := optimalBsPower PB (snrUp γ χ) ΔB
    ∃ Pb : ℝ,
      (∑ m : Fin 2, ‖v m‖ ^ 2) = 1 ∧
      ΔB = 1 ∧
      IsFeasiblePower PB Pb ∧
      omegaDepApprox γ χ (uavSnr Pb G σ0Sq h Θ H v) ≤ εuTh ∧
      snrLow γ χ < uavSnr Pb G σ0Sq h Θ H v ∧
      uavSnr Pb G σ0Sq h Θ H v < snrUp γ χ ∧
      Pb < PbOpt ∧
      sysEnergyEfficiency Ru Rk (omegaDepApprox γ χ (uavSnr PbOpt G σ0Sq h Θ H v))
          εuTh εk εkTh PbOpt PB Pu PU <
        sysEnergyEfficiency Ru Rk (omegaDepApprox γ χ (uavSnr Pb G σ0Sq h Θ H v))
          εuTh εk εkTh Pb PB Pu PU := by
  intro h H Θ v G σ0Sq bu bk FB Fk Ru Rk γ χ PB Pu PU εuTh εk εkTh ΔB PbOpt
  have hRu : Ru = 1 := by simp [Ru, FB, bu, codingRate_def]
  have hRk : Rk = fun _ ↦ 100 := by
    ext k
    dsimp only [Rk, Fk, bk]
    rw [codingRate_def]
    norm_num
  have hγ : γ = 1 := by
    dsimp only [γ]
    rw [hRu, shannonThreshold_def]
    norm_num
  have hχ_sq : χ ^ 2 = 50 / (3 * Real.pi) := by
    dsimp only [χ]
    rw [depSlopeParam_def, hRu]
    have hbu_cast : ((bu : ℕ) : ℝ) = 100 := by dsimp only [bu]; norm_num
    have h2 : (2 : ℝ) ^ (2 * (1 : ℝ)) - 1 = 3 := by
      rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hbu_cast, h2, mul_pow, Real.sq_sqrt (by positivity), Real.rpow_neg (by positivity),
      inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    field_simp [Real.pi_ne_zero]
    ring
  have hχ_pos : 0 < χ := by
    dsimp only [χ]
    rw [hRu]
    exact depSlopeParam_pos (by norm_num) (by norm_num)
  have hχ_gt : 2 < χ := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h4 : (4 : ℝ) < χ ^ 2 := by
      rw [hχ_sq, lt_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hχ_lt : χ < 5 / 2 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h25 : χ ^ 2 < 25 / 4 := by
      rw [hχ_sq, div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hv_norm : (∑ m : Fin 2, ‖v m‖ ^ 2) = 1 := by
    have hterm : ∀ m : Fin 2, ‖v m‖ ^ 2 = 1 / 2 := by
      intro m
      dsimp only [v]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        norm_ulaSteeringVec_apply, mul_one, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hΘ : Θ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Θ]
  have hh : ∀ n : Fin 2, h n = 1 := fun n ↦ by simp [h, hapUavChannel_apply]
  have hH : ∀ i j : Fin 2, H i j = 1 := fun i j ↦ by simp [H, bsHapChannel_apply]
  have hv_c : ∀ m : Fin 2, v m = (Real.sqrt 2 : ℂ)⁻¹ := fun m ↦ by simp [v]
  have hHv : Matrix.mulVec H v = fun _ ↦ (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hH i 0, hH i 1, hv_c 0, hv_c 1]
    ring
  have hgain : cascadedGain h Θ H v = (4 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [cascadedGain_def, hΘ, Matrix.one_mulVec, hHv, dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, hh, star_one, one_mul]
    ring
  have hΔB : ΔB = 1 := by
    rw [show ΔB = channelGainFactor G σ0Sq h Θ H v from rfl, channelGainFactor_def, hgain,
      norm_mul, mul_pow, Complex.norm_ofNat, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
    dsimp only [G, σ0Sq]
    norm_num
  have hlow : snrLow γ χ = 1 - 1 / χ := by rw [snrLow_def, hγ]
  have hup : snrUp γ χ = 1 + 1 / χ := by rw [snrUp_def, hγ]
  have hPbOpt : PbOpt = 1 + 1 / χ := by
    have hlt : snrUp γ χ / ΔB ≤ PB := by
      rw [hΔB, div_one, hup]
      have h1 : 1 / χ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hχ_gt
      dsimp only [PB]
      linarith
    rw [show PbOpt = optimalBsPower PB (snrUp γ χ) ΔB from rfl, optimalBsPower_eq_div hlt,
      hΔB, div_one, hup]
  let Pb : ℝ := 1 + 1 / (2 * χ)
  have hinv1 : 0 < 1 / χ := by positivity
  have hinv2 : 0 < 1 / (2 * χ) := by positivity
  have hhalf : 1 / (2 * χ) = (1 / χ) / 2 := by ring
  have h1low : snrLow γ χ < Pb := by rw [hlow]; dsimp only [Pb]; linarith
  have h2up : Pb < snrUp γ χ := by rw [hup]; dsimp only [Pb]; linarith
  refine ⟨Pb, hv_norm, hΔB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isFeasiblePower_iff]
    have hlt : 1 / (2 * χ) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact ⟨by dsimp only [Pb]; linarith, by dsimp only [Pb, PB]; linarith⟩
  · rw [uavSnr_eq_mul_channelGainFactor, ← show ΔB = channelGainFactor G σ0Sq h Θ H v from rfl,
      hΔB, mul_one, omegaDepApprox_of_mem_Ioo h1low h2up, hγ]
    have hsub : Pb - 1 = 1 / (2 * χ) := by dsimp only [Pb]; ring
    rw [hsub, show 1 / 2 - (χ / 2) * (1 / (2 * χ)) = 1 / 4 by field_simp [hχ_pos.ne']; ring]
    dsimp only [εuTh]
    norm_num
  · rw [uavSnr_eq_mul_channelGainFactor, ← show ΔB = channelGainFactor G σ0Sq h Θ H v from rfl,
      hΔB, mul_one]
    exact h1low
  · rw [uavSnr_eq_mul_channelGainFactor, ← show ΔB = channelGainFactor G σ0Sq h Θ H v from rfl,
      hΔB, mul_one]
    exact h2up
  · rw [hPbOpt]
    dsimp only [Pb]
    linarith
  · have hinf : ∀ g : Fin 1 → ℝ, Finset.univ.inf' Finset.univ_nonempty g = g 0 := fun g ↦
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
        (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by rw [Fin.eq_zero i])
    have homegaOpt : omegaDepApprox γ χ (uavSnr PbOpt G σ0Sq h Θ H v) = 0 := by
      rw [uavSnr_eq_mul_channelGainFactor, ← show ΔB = channelGainFactor G σ0Sq h Θ H v from rfl,
        hΔB, mul_one, hPbOpt, ← hup, omegaDepApprox_snrUp γ hχ_pos]
    have homegaPb : omegaDepApprox γ χ (uavSnr Pb G σ0Sq h Θ H v) = 1 / 4 := by
      rw [uavSnr_eq_mul_channelGainFactor, ← show ΔB = channelGainFactor G σ0Sq h Θ H v from rfl,
        hΔB, mul_one, omegaDepApprox_of_mem_Ioo h1low h2up, hγ]
      have hsub : Pb - 1 = 1 / (2 * χ) := by dsimp only [Pb]; ring
      rw [hsub]
      field_simp [hχ_pos.ne']
      ring
    rw [sysEnergyEfficiency_def, sysEnergyEfficiency_def, hinf, hinf, homegaOpt, homegaPb,
      robotEnergyEfficiency_def, robotEnergyEfficiency_def, hRu, hRk]
    simp_rw [normDep_def, normPower_def]
    dsimp only [εuTh, εk, εkTh, PB, Pu, PU, Pb]
    rw [hPbOpt]
    have hden1 : 0 < (1 + 1 / χ) / 10 + 1 / 1 := by positivity
    have hden2 : 0 < (1 + 1 / (2 * χ)) / 10 + 1 / 1 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have h11 : 11 * χ < 100 := by linarith
    have hid : (1 * (1 - 0 / (1 / 2)) + 100 * (1 - 0 / 1)) * ((1 + 1 / (2 * χ)) / 10 + 1 / 1) -
        (1 * (1 - 1 / 4 / (1 / 2)) + 100 * (1 - 0 / 1)) * ((1 + 1 / χ) / 10 + 1 / 1) =
        (11 * χ - 100) / (20 * χ) := by
      field_simp [hχ_pos.ne']
      ring
    have hneg : (11 * χ - 100) / (20 * χ) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith [hid, hneg]

/-- At the Section V.A benchmark parameters ($F_B = F_k = 80$, $100 \le b_u, b_k \le 1000$,
$\varepsilon_u^{\mathrm{th}} = 5 \times 10^{-5}$, $\varepsilon_k \ge 0$,
$\varepsilon_k^{\mathrm{th}} > 0$), the Case II constant term $A_k$ is strictly negative, so the
numerator-dominance condition $A_k \le B P_B \bar{p}_u$ holds automatically for all positive
$(P_B, \bar{p}_u, \Delta B)$. -/
theorem benchmark_case2ConstTerm_neg {bu bk : ℕ}
    (hbu : IsFeasibleBlocklength 100 1000 bu) (hbk : IsFeasibleBlocklength 100 1000 bk)
    {εk εkTh : ℝ} (hεk0 : 0 ≤ εk) (hεkTh : 0 < εkTh) :
    case2ConstTerm (codingRate 80 bu) (shannonThreshold (codingRate 80 bu))
      (depSlopeParam bu (codingRate 80 bu)) (5 / 100000) (codingRate 80 bk)
      (normDep εk εkTh) < 0 := by
  have hbu0 : (0 : ℝ) < (bu : ℝ) := Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp hbu).1
  have hbk0 : (0 : ℝ) < (bk : ℝ) := Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp hbk).1
  have hbuLe : (bu : ℝ) ≤ 1000 := by
    exact_mod_cast ((isFeasibleBlocklength_iff _ _ _).mp hbu).2.2
  have hbkGe : (100 : ℝ) ≤ (bk : ℝ) := by
    exact_mod_cast ((isFeasibleBlocklength_iff _ _ _).mp hbk).2.1
  have hRu_pos : 0 < codingRate 80 bu := codingRate_pos (by norm_num) hbu0
  have hRu_ge : 2 / 25 ≤ codingRate 80 bu := by
    rw [codingRate_def]
    rw [show (2 / 25 : ℝ) = 80 / 1000 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) hbu0 hbuLe
  have hRk_pos : 0 < codingRate 80 bk := codingRate_pos (by norm_num) hbk0
  have hRk_le : codingRate 80 bk ≤ 4 / 5 := by
    rw [codingRate_def]
    rw [show (4 / 5 : ℝ) = 80 / 100 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbkGe
  have hγ : 0 < shannonThreshold (codingRate 80 bu) := shannonThreshold_pos hRu_pos
  have hχ : 0 < depSlopeParam bu (codingRate 80 bu) := depSlopeParam_pos hbu0 hRu_pos
  have hfrac : 10000 < (1 + depSlopeParam bu (codingRate 80 bu) *
      shannonThreshold (codingRate 80 bu)) / (2 * (5 / 100000)) := by
    have hmul : 0 < depSlopeParam bu (codingRate 80 bu) * shannonThreshold (codingRate 80 bu) :=
      mul_pos hχ hγ
    rw [show (2 : ℝ) * (5 / 100000) = 1 / 10000 by norm_num, div_div_eq_mul_div, div_one]
    nlinarith
  have hterm1 : codingRate 80 bu * (1 - (1 + depSlopeParam bu (codingRate 80 bu) *
      shannonThreshold (codingRate 80 bu)) / (2 * (5 / 100000))) < -799 := by
    have h1 : 1 - (1 + depSlopeParam bu (codingRate 80 bu) *
        shannonThreshold (codingRate 80 bu)) / (2 * (5 / 100000)) < -9999 := by linarith
    nlinarith
  have hnorm : 0 ≤ normDep εk εkTh := by
    rw [normDep_def]
    exact div_nonneg hεk0 hεkTh.le
  have hterm2 : codingRate 80 bk * (1 - normDep εk εkTh) ≤ 4 / 5 := by
    nlinarith
  rw [case2ConstTerm_def]
  linarith

/-- Joint non-vacuity witness for `bsAlternating_two_iterations_optimal` on the Section V.A
benchmark parameters ($N = 128$, $M = 32$, $K = 10$, $B_u^{\min} = 100$, $B_u^{\max} = 1000$,
$F_B = F_k = 80$, $P_B = 120\,\mathrm{W}$, $P_u = P_U = 1/2\,\mathrm{W}$, $G = 4\,\mathrm{dB}$,
$\sigma_0^2 = -134\,\mathrm{dBm}$, $\varepsilon_u^{\mathrm{th}} = \varepsilon_k^{\mathrm{th}} =
5 \times 10^{-5}$, and $\varepsilon_k = 10^{-5} \le \varepsilon_k^{\mathrm{th}}$): for any initial
`(bu0, Pb0)`, two `bsAlternatingStep` iterations reach the stationary, feasible, strictly positive
global optimum `s2`. -/
theorem exists_bsAlternating_benchmark_witness (bu0 : ℕ) (Pb0 : ℝ) :
    let h := hapUavChannel (N := 128) (L := 8) (fun _ ↦ ((1 / 100000 : ℝ) : ℂ)) (1 / 2)
      (fun _ ↦ 0)
    let H := bsHapChannel (N := 128) (M := 32) ((1 / 100000 : ℝ) : ℂ) (1 / 2) (1 / 2) 0 0
    let Θ := risPhaseMatrix (N := 128) (fun _ ↦ 0)
    let v : Fin 32 → ℂ := fun m ↦ (Real.sqrt 32 : ℂ)⁻¹ * ulaSteeringVec 32 (1 / 2) 0 m
    let G : ℝ := (10 : ℝ) ^ (4 / 10 : ℝ)
    let σ0Sq : ℝ := (10 : ℝ) ^ (-(164 / 10 : ℝ))
    let Rk : Fin 10 → ℝ := fun _ ↦ codingRate 80 100
    let εk : Fin 10 → ℝ := fun _ ↦ 1 / 100000
    let εkTh : Fin 10 → ℝ := fun _ ↦ 5 / 100000
    let step := bsAlternatingStep 100 1000 80 120 (1 / 2) (1 / 2) (5 / 100000) G σ0Sq h Θ H v
      Rk εk εkTh
    let s2 := step (step (bu0, Pb0))
    step s2 = s2 ∧
      IsFeasibleBlocklength 100 1000 s2.1 ∧
      IsFeasiblePower 120 s2.2 ∧
      omegaDepApprox (shannonThreshold (codingRate 80 s2.1))
        (depSlopeParam s2.1 (codingRate 80 s2.1)) (uavSnr s2.2 G σ0Sq h Θ H v) ≤ 5 / 100000 ∧
      0 < bsLayerObj G σ0Sq h Θ H v 80 120 (1 / 2) (1 / 2) (5 / 100000) Rk εk εkTh s2.1 s2.2 ∧
      ∀ (bu : ℕ) (Pb : ℝ),
        IsFeasibleBlocklength 100 1000 bu →
        IsFeasiblePower 120 Pb →
        omegaDepApprox (shannonThreshold (codingRate 80 bu))
          (depSlopeParam bu (codingRate 80 bu)) (uavSnr Pb G σ0Sq h Θ H v) ≤ 5 / 100000 →
        bsLayerObj G σ0Sq h Θ H v 80 120 (1 / 2) (1 / 2) (5 / 100000) Rk εk εkTh bu Pb ≤
          bsLayerObj G σ0Sq h Θ H v 80 120 (1 / 2) (1 / 2) (5 / 100000) Rk εk εkTh
            s2.1 s2.2 := by
  intro h H Θ v G σ0Sq Rk εk εkTh step s2
  have hΘ : Θ = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Θ]
    · simp [Θ, hij]
  have hH_const : ∀ i j, H i j = ((1 / 100000 : ℝ) : ℂ) := fun i j ↦ by
    simp [H, bsHapChannel_apply]
  have hh_const : ∀ n, h n = 8 * ((1 / 100000 : ℝ) : ℂ) := fun n ↦ by
    simp [h, hapUavChannel_apply]
  have hv_const : ∀ m, v m = (Real.sqrt 32 : ℂ)⁻¹ := fun m ↦ by simp [v]
  have hgain : cascadedGain h Θ H v = ((1024 / 10 ^ 10 : ℝ) : ℂ) * (Real.sqrt 32 : ℂ) := by
    rw [cascadedGain_def, hΘ, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec, hH_const, hh_const, hv_const, Pi.star_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_inv : (32 : ℂ) * (Real.sqrt 32 : ℂ)⁻¹ = (Real.sqrt 32 : ℂ) := by
      have hne : (Real.sqrt 32 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq : (32 : ℂ) = (Real.sqrt 32 : ℂ) * (Real.sqrt 32 : ℂ) := by
        exact_mod_cast (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32)).symm
      rw [hsq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hstar : star ((1 / 100000 : ℝ) : ℂ) = ((1 / 100000 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp only [star_mul', hstar, show star (8 : ℂ) = 8 by norm_num]
    calc
      (128 : ℂ) * (8 * ((1 / 100000 : ℝ) : ℂ) *
          ((32 : ℂ) * (((1 / 100000 : ℝ) : ℂ) * (Real.sqrt 32 : ℂ)⁻¹)))
        = ((1024 : ℂ) * ((1 / 100000 : ℝ) : ℂ) * ((1 / 100000 : ℝ) : ℂ)) *
            ((32 : ℂ) * (Real.sqrt 32 : ℂ)⁻¹) := by ring
      _ = ((1024 / 10 ^ 10 : ℝ) : ℂ) * (Real.sqrt 32 : ℂ) := by
            rw [hsqrt_inv]
            push_cast
            ring
  have hgain_sq : ‖cascadedGain h Θ H v‖ ^ 2 = (1024 / 10 ^ 10 : ℝ) ^ 2 * 32 := by
    rw [hgain, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg 32),
      Real.sq_sqrt (by norm_num)]
  have hG_ge : (1 : ℝ) ≤ G := by
    dsimp only [G]
    simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 4 / 10)
  have hσ0_pos : 0 < σ0Sq := by dsimp only [σ0Sq]; positivity
  have hσ0_le : σ0Sq ≤ (10 : ℝ) ^ (-16 : ℝ) := by
    dsimp only [σ0Sq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hΔ : 0 < channelGainFactor G σ0Sq h Θ H v := by
    rw [channelGainFactor_def, hgain_sq]
    positivity
  have hsnr15 : 15 ≤ uavSnr 120 G σ0Sq h Θ H v := by
    rw [uavSnr_def, hgain_sq]
    have h1 : (15 : ℝ) ≤ 120 * 1 * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) := by
      rw [show (10 : ℝ) ^ (-16 : ℝ) = (10 : ℝ) ^ (-16 : ℤ) by norm_cast]
      norm_num
    have h2 : 120 * 1 * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) ≤
        120 * G * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h3 : 120 * G * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) / (10 : ℝ) ^ (-16 : ℝ) ≤
        120 * G * ((1024 / 10 ^ 10 : ℝ) ^ 2 * 32) / σ0Sq :=
      div_le_div_of_nonneg_left (by positivity) hσ0_pos hσ0_le
    linarith
  have hRu100 : codingRate 80 100 = 4 / 5 := by
    rw [codingRate_def]
    norm_num
  have hγ100_lt : shannonThreshold (codingRate 80 100) < 1 := by
    rw [hRu100, shannonThreshold_def]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (4 / 5 : ℝ) < 1)
    rw [Real.rpow_one] at hlt
    linarith
  have hχ100_gt : 1 < depSlopeParam 100 (codingRate 80 100) := by
    rw [hRu100, depSlopeParam_def]
    have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have hdiv9 : 9 < (100 : ℝ) / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hsqrt3 : 3 < Real.sqrt (100 / (2 * Real.pi)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), show (3 : ℝ) ^ 2 = 9 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) hdiv9
    have h2rpow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * (4 / 5 : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have h2rpow_lt : (2 : ℝ) ^ (2 * (4 / 5 : ℝ)) < 4 := by
      have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : 2 * (4 / 5 : ℝ) < 2)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hlt
      linarith
    have hsub_pos : 0 < (2 : ℝ) ^ (2 * (4 / 5 : ℝ)) - 1 := by linarith
    have hsqrt_lt3 : Real.sqrt ((2 : ℝ) ^ (2 * (4 / 5 : ℝ)) - 1) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ (2 * (4 / 5 : ℝ)) - 1) :=
      Real.sqrt_pos.mpr hsub_pos
    have hinv_gt : (1 / 3 : ℝ) < ((2 : ℝ) ^ (2 * (4 / 5 : ℝ)) - 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hsub_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
      exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt3
    nlinarith
  have hχ100_pos : 0 < depSlopeParam 100 (codingRate 80 100) := by linarith
  have hsnrUp_lt : snrUp (shannonThreshold (codingRate 80 100))
      (depSlopeParam 100 (codingRate 80 100)) < 2 := by
    rw [snrUp_def]
    have h1 : 1 / depSlopeParam 100 (codingRate 80 100) < 1 :=
      div_lt_one hχ100_pos |>.mpr hχ100_gt
    linarith
  have homega100 : omegaDepApprox (shannonThreshold (codingRate 80 100))
      (depSlopeParam 100 (codingRate 80 100)) (uavSnr 120 G σ0Sq h Θ H v) = 0 :=
    omegaDepApprox_of_snrUp_le hχ100_pos (by linarith)
  have homega100_nat : omegaDepApprox (shannonThreshold (codingRate 80 ((100 : ℕ) : ℝ)))
      (depSlopeParam ((100 : ℕ) : ℝ) (codingRate 80 ((100 : ℕ) : ℝ)))
      (uavSnr 120 G σ0Sq h Θ H v) = 0 := by
    simpa only [Nat.cast_ofNat] using homega100
  have hRu100_nat : codingRate 80 ((100 : ℕ) : ℝ) = 4 / 5 := by
    simpa only [Nat.cast_ofNat] using hRu100
  have hbu100 : IsFeasibleBlocklength 100 1000 100 := by
    rw [isFeasibleBlocklength_iff]
    decide
  have hPb120 : IsFeasiblePower 120 120 := by
    rw [isFeasiblePower_iff]
    norm_num
  have hInit : ∃ buInit PbInit,
      IsFeasibleBlocklength 100 1000 buInit ∧
      IsFeasiblePower 120 PbInit ∧
      omegaDepApprox (shannonThreshold (codingRate 80 buInit))
        (depSlopeParam buInit (codingRate 80 buInit))
        (uavSnr PbInit G σ0Sq h Θ H v) ≤ 5 / 100000 :=
    ⟨100, 120, hbu100, hPb120, by rw [homega100_nat]; norm_num⟩
  have hDom : ∀ bu : ℕ, IsFeasibleBlocklength 100 1000 bu → ∀ k : Fin 10,
      case2ConstTerm (codingRate 80 bu) (shannonThreshold (codingRate 80 bu))
          (depSlopeParam bu (codingRate 80 bu)) (5 / 100000) (Rk k) (normDep (εk k) (εkTh k)) ≤
        case2SlopeTerm (codingRate 80 bu) (depSlopeParam bu (codingRate 80 bu))
          (channelGainFactor G σ0Sq h Θ H v) (5 / 100000) * 120 * normPower (1 / 2) (1 / 2) := by
    intro bu hbu k
    have hneg : case2ConstTerm (codingRate 80 bu) (shannonThreshold (codingRate 80 bu))
        (depSlopeParam bu (codingRate 80 bu)) (5 / 100000) (codingRate 80 100)
        (normDep (εk k) (εkTh k)) < 0 :=
      benchmark_case2ConstTerm_neg hbu hbu100 (by dsimp only [εk]; norm_num)
        (by dsimp only [εkTh]; norm_num)
    have hbuPos : (0 : ℝ) < (bu : ℝ) :=
      Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp hbu).1
    have hR : 0 < codingRate 80 bu := codingRate_pos (by norm_num) hbuPos
    have hχ : 0 < depSlopeParam bu (codingRate 80 bu) := depSlopeParam_pos hbuPos hR
    have hrhs : 0 ≤ case2SlopeTerm (codingRate 80 bu) (depSlopeParam bu (codingRate 80 bu))
        (channelGainFactor G σ0Sq h Θ H v) (5 / 100000) * 120 *
        normPower (1 / 2) (1 / 2) := by
      rw [case2SlopeTerm_def, normPower_def]
      positivity
    exact le_trans (by simpa [Rk] using hneg.le) hrhs
  have hNum : ∀ bu : ℕ, IsFeasibleBlocklength 100 1000 bu → ∀ k : Fin 10,
      0 ≤ codingRate 80 bu + Rk k * (1 - normDep (εk k) (εkTh k)) := by
    intro bu hbu k
    have hbuPos : (0 : ℝ) < (bu : ℝ) :=
      Nat.cast_pos.mpr ((isFeasibleBlocklength_iff _ _ _).mp hbu).1
    have hR : 0 ≤ codingRate 80 bu := (codingRate_pos (by norm_num) hbuPos).le
    have hRk_val : Rk k = 4 / 5 := hRu100
    have hnd : normDep (εk k) (εkTh k) = 1 / 5 := by
      rw [normDep_def]
      dsimp only [εk, εkTh]
      norm_num
    rw [hRk_val, hnd]
    linarith
  rcases bsAlternating_two_iterations_optimal 100 1000 80 120 (1 / 2) (1 / 2) (5 / 100000)
      G σ0Sq h Θ H v Rk εk εkTh hDom hNum (by norm_num) (by norm_num) (by norm_num) hΔ
      (by norm_num) (by norm_num) (by norm_num) hInit bu0 Pb0 with
    ⟨_, _, hstat, hfeas, hpow, hdep, hmax⟩
  have hobj100 : 0 < bsLayerObj G σ0Sq h Θ H v 80 120 (1 / 2) (1 / 2) (5 / 100000) Rk εk εkTh
      100 120 := by
    rw [bsLayerObj_def, homega100_nat, sysEnergyEfficiency_def, Finset.lt_inf'_iff]
    intro k _
    rw [robotEnergyEfficiency_def, hRu100_nat, show Rk k = 4 / 5 from hRu100,
      normDep_def, normDep_def, normPower_def, normPower_def]
    dsimp only [εk, εkTh]
    norm_num
  have hopt100 := hmax 100 120 hbu100 hPb120 (by rw [homega100_nat]; norm_num)
  exact ⟨hstat, hfeas, hpow, hdep, lt_of_lt_of_le hobj100 hopt100, hmax⟩

end Papers.arxiv_2304_04163
end
