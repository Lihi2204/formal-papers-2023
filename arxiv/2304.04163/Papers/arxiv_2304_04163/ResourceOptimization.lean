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

public import PaperLib.Optimization.Fractional.DinkelbachFractional
public import Papers.arxiv_2304_04163.BsLayerOptimization
public import Papers.arxiv_2304_04163.UavBlocklength
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice

/-!
# UAV-Layer Power Control and Lemma 3 (Section IV.B.2-a & Appendix E)

This module formalizes Section IV.B.2-a and Appendix E of *Energy-Efficient URLLC Service
Provision via a Near-Space Information Network* (`arXiv:2304.04163v6`), building directly on
`BsLayerOptimization`, `UavBlocklength`, `DepApproximation`, `SystemModel`, and
`PaperLib.Optimization.DinkelbachFractional.Basic` inside `namespace Papers.arxiv_2304_04163`:

1. **UAV-layer Dinkelbach fractional programming and Lemma 3** (Section IV.B.2-a & Appendix E,
   lines 980–1054, 1586–1657): equivalence of max-min ratio optimization and parametric Dinkelbach
   subproblems routed through `Optimization.Dinkelbach`, constructive feasibility interval
   `uavMinFeasiblePower` and exact subproblem solver `uavDinkelbachExactStep`, constructive
   monotone & convergent Algorithm 2 iterates (`uavDinkelbachIter`, `uavDinkelbachStopIdx`,
   `uavDinkelbachRun`, `uavDinkelbachRun_stop_spec`, `monotone_uavDinkelbachIter`,
   `uavDinkelbachIter_y_eq_zero_optimal`, `tendsto_uavDinkelbachIter`,
   `eventually_abs_sub_le_uavDinkelbachIter`), hypograph and rotated quadratic cone (RQCP)
   equivalences, direct specialization onto `sysEnergyEfficiency`, Section V.A benchmark
   optimality and Algorithm 2 monotone witness (`monotone_uavDinkelbachIter_benchmark`), and
   normalized vs. unnormalized DEP discrepancy analysis.

(Parallel UAV blocklength decomposition from Section IV.B.2-b, Eqs. (41)–(42), is formalized in
`Papers.arxiv_2304_04163.UavBlocklength`, publicly re-exported by this module.)

## Source correspondence

* Section IV.B.2-a, Eqs. (37)–(40) and Appendix E, Eqs. (64)–(72):
  `Papers.arxiv_2304_04163.minRatioObj`, `Papers.arxiv_2304_04163.dinkelbachParamObj`,
  `Papers.arxiv_2304_04163.dinkelbachParamObj_eq_dinkelbachGap`,
  `Papers.arxiv_2304_04163.minRatioObj_eq_fractionalRatio`,
  `Papers.arxiv_2304_04163.dinkelbach_optimal_iff`,
  `Papers.arxiv_2304_04163.dinkelbach_step_sub_eq`,
  `Papers.arxiv_2304_04163.uavDinkelbachRobotTerm`,
  `Papers.arxiv_2304_04163.IsUavHypographConstraint`,
  `Papers.arxiv_2304_04163.isUavHypographConstraint_iff`,
  `Papers.arxiv_2304_04163.isUavHypographConstraint_iff_divRotatedCone`,
  `Papers.arxiv_2304_04163.isUavHypographConstraint_iff_rotatedCone`,
  `Papers.arxiv_2304_04163.isUavHypographConstraint_iff_clearedRotatedCone`,
  `Papers.arxiv_2304_04163.forall_isUavHypographConstraint_iff_le_inf`,
  `Papers.arxiv_2304_04163.uavSysEnergyEfficiency_dinkelbach_optimal_iff`,
  `Papers.arxiv_2304_04163.uavMinFeasiblePower`, `Papers.arxiv_2304_04163.uavDinkelbachObjective`,
  `Papers.arxiv_2304_04163.uavDinkelbachExactStep`, `Papers.arxiv_2304_04163.uavDinkelbachIter`,
  `Papers.arxiv_2304_04163.monotone_uavDinkelbachIter`,
  `Papers.arxiv_2304_04163.uavDinkelbachIter_y_eq_zero_optimal`,
  `Papers.arxiv_2304_04163.tendsto_uavDinkelbachIter`,
  `Papers.arxiv_2304_04163.uavDinkelbachStopIdx`,
  `Papers.arxiv_2304_04163.uavDinkelbachRun`,
  `Papers.arxiv_2304_04163.uavDinkelbachRun_stop_spec`,
  `Papers.arxiv_2304_04163.eventually_abs_sub_le_uavDinkelbachIter`,
  `Papers.arxiv_2304_04163.exists_uavDinkelbach_benchmark_optimal`,
  `Papers.arxiv_2304_04163.monotone_uavDinkelbachIter_benchmark`.

## Formalization Notes

* In Lemma 3, Eq. (39b), Algorithm 2 Eq. (40), and Appendix E, Eq. (72b), the normalized DEP
  term $\epsilon_k = \bar{\varepsilon}_k / \varepsilon_k^{\mathrm{th}}$ is written as
  $\frac{2\gamma_k \sigma_k^2}{|g_k^L|^2 \bar{p}_u P_U}$, omitting $\varepsilon_k^{\mathrm{th}}$
  in the denominator (whereas constraint `(39c)`/`(71b)` retains
  $\varepsilon_k^{\mathrm{th}}$). The two agree for positive parameters iff
  $\varepsilon_k^{\mathrm{th}} = 1$, and differ by a factor of $20{,}000$ at
  $\varepsilon_k^{\mathrm{th}} = 5 \times 10^{-5}$
  (`normalizedHighSnrDep_eq_unnormalized_iff`, `normalizedHighSnrDep_at_benchmark_eq`).
-/

public section

namespace Papers.arxiv_2304_04163

open PaperLib.Optimization.Dinkelbach Filter
open scoped Topology

/-! ### Section IV.B.2 & Appendix E: Dinkelbach Fractional Programming and Lemma 3 -/

/-- Minimum ratio objective
$\eta_{\mathrm{EE}}(p) = \min_{k \in \mathcal{K}} \frac{V_k(p)}{S(p)}$ of a max-min fractional
program. -/
@[nolint defsWithUnderscore] noncomputable def minRatioObj {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (p : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ V k p / S p)

/-- Definitional unfolding of `minRatioObj`. -/
theorem minRatioObj_def {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (p : ℝ) :
    minRatioObj V S p = Finset.univ.inf' Finset.univ_nonempty (fun k ↦ V k p / S p) := by rfl

/-- Dinkelbach parametric auxiliary objective
$F(\eta, p) = \min_{k \in \mathcal{K}} (V_k(p) - \eta S(p))$. -/ @[nolint defsWithUnderscore]
noncomputable def dinkelbachParamObj {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (η p : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ V k p - η * S p)

/-- Definitional unfolding of `dinkelbachParamObj`. -/
theorem dinkelbachParamObj_def {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (η p : ℝ) :
    dinkelbachParamObj V S η p =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ V k p - η * S p) := by rfl

/-- Translation invariance of the finite minimum in `dinkelbachParamObj`:
$\min_{k \in \mathcal{K}} (V_k(p) - \eta S(p)) = (\min_{k \in \mathcal{K}} V_k(p)) - \eta S(p)$.
-/
theorem dinkelbachParamObj_eq_inf_sub {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (η p : ℝ) :
    dinkelbachParamObj V S η p =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ V k p) - η * S p := by
  rw [dinkelbachParamObj_def]
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le]
    refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
    linarith [Finset.inf'_le (fun k ↦ V k p - η * S p) hk]
  · refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
    exact sub_le_sub_right (Finset.inf'_le (fun k ↦ V k p) hk) (η * S p)

/-- Positive homogeneity of the finite minimum in `minRatioObj`: for $S(p) > 0$,
$\min_{k \in \mathcal{K}} \frac{V_k(p)}{S(p)} = \frac{\min_{k \in \mathcal{K}} V_k(p)}{S(p)}$. -/
theorem minRatioObj_eq_inf_div {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) {p : ℝ} (hS : 0 < S p) :
    minRatioObj V S p =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ V k p) / S p := by
  rw [minRatioObj_def]
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hS]
    refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
    exact (le_div_iff₀ hS).mp (Finset.inf'_le (fun k ↦ V k p / S p) hk)
  · refine Finset.le_inf' Finset.univ_nonempty _ (fun k hk ↦ ?_)
    exact div_le_div_of_nonneg_right (Finset.inf'_le (fun k ↦ V k p) hk) hS.le

/-- Algebraic bridge identifying `dinkelbachParamObj` with `Optimization.Dinkelbach.dinkelbachGap`
for the pointwise minimum numerator $q \mapsto \min_{k \in \mathcal{K}} V_k(q)$. -/
theorem dinkelbachParamObj_eq_dinkelbachGap {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (η p : ℝ) :
    dinkelbachParamObj V S η p =
      dinkelbachGap (fun q ↦ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ V k q)) S η p := by
  rw [dinkelbachParamObj_eq_inf_sub, dinkelbachGap_def]

/-- Algebraic bridge identifying `minRatioObj` with `Optimization.Dinkelbach.fractionalRatio` when
$S(p) > 0$. -/
theorem minRatioObj_eq_fractionalRatio {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) {p : ℝ} (hS : 0 < S p) :
    minRatioObj V S p =
      fractionalRatio (fun q ↦ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ V k q)) S p := by
  rw [minRatioObj_eq_inf_div V S hS, fractionalRatio_def]

/-- Algebraic factorization $F(\eta, p) = (\eta_{\mathrm{EE}}(p) - \eta) S(p)$ for $S(p) > 0$. -/
theorem dinkelbachParamObj_eq_sub_mul {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (η : ℝ) {p : ℝ} (hS : 0 < S p) :
    dinkelbachParamObj V S η p = (minRatioObj V S p - η) * S p := by
  rw [dinkelbachParamObj_eq_dinkelbachGap, minRatioObj_eq_fractionalRatio V S hS,
    dinkelbachGap_apply, fractionalRatio_apply, sub_mul, div_mul_cancel₀ _ hS.ne']

/-- Dinkelbach's max-min fractional programming optimality equivalence via
`Optimization.Dinkelbach.isMaxOn_fractionalRatio_iff_dinkelbachGap`: for any feasible set `Pset`
on which $S(p) > 0$, a feasible point $p^{\star} \in \mathcal{P}$ maximizes `minRatioObj V S`
over `Pset` if and only if the parametric objective at
$\eta^{\star} = \mathrm{minRatioObj}\,V\,S\,p^{\star}$ has maximum value $0$ over `Pset`, attained
at $p^{\star}$. -/
theorem dinkelbach_optimal_iff {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (Pset : Set ℝ)
    (hS : ∀ p ∈ Pset, 0 < S p) {pStar : ℝ} (hpStar : pStar ∈ Pset) :
    (∀ p ∈ Pset, minRatioObj V S p ≤ minRatioObj V S pStar) ↔
      (dinkelbachParamObj V S (minRatioObj V S pStar) pStar = 0 ∧
        ∀ p ∈ Pset, dinkelbachParamObj V S (minRatioObj V S pStar) p ≤ 0) := by
  let num : ℝ → ℝ := fun q ↦ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ V k q)
  have hrat : ∀ p ∈ Pset, minRatioObj V S p = fractionalRatio num S p :=
    fun p hp ↦ minRatioObj_eq_fractionalRatio V S (hS p hp)
  have hgap : ∀ η p, dinkelbachParamObj V S η p = dinkelbachGap num S η p :=
    fun η p ↦ dinkelbachParamObj_eq_dinkelbachGap V S η p
  have hmax : (∀ p ∈ Pset, minRatioObj V S p ≤ minRatioObj V S pStar) ↔
      IsMaxOn (fractionalRatio num S) Pset pStar :=
    ⟨fun h p hp ↦ show fractionalRatio num S p ≤ fractionalRatio num S pStar from by
        rw [← hrat p hp, ← hrat pStar hpStar]; exact h p hp,
      fun h p hp ↦ by
        have hle : fractionalRatio num S p ≤ fractionalRatio num S pStar := h hp
        rw [hrat p hp, hrat pStar hpStar]; exact hle⟩
  have hself : dinkelbachGap num S (fractionalRatio num S pStar) pStar = 0 :=
    dinkelbachGap_self (hS pStar hpStar).ne'
  rw [hmax, isMaxOn_fractionalRatio_iff_dinkelbachGap hpStar hS]
  simp_rw [hgap, hrat pStar hpStar]
  constructor
  · intro h; exact ⟨hself, fun p hp ↦ hself ▸ h hp⟩
  · rintro ⟨_, hLe⟩ p hp; rw [hself]; exact hLe p hp

/-- Exact Dinkelbach step update identity: for $S(p^{(r+1)}) > 0$, the energy efficiency increment
$\eta_{\mathrm{EE}}^{(r+1)} - \eta_{\mathrm{EE}}^{(r)}$ equals
$F(\eta_{\mathrm{EE}}^{(r)}, p^{(r+1)}) / S(p^{(r+1)})$. -/
theorem dinkelbach_step_sub_eq {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (ηCurr : ℝ) {pNext : ℝ} (hS : 0 < S pNext) :
    minRatioObj V S pNext - ηCurr = dinkelbachParamObj V S ηCurr pNext / S pNext := by
  rw [minRatioObj_eq_fractionalRatio V S hS, dinkelbachParamObj_eq_dinkelbachGap,
    fractionalRatio_apply, dinkelbachGap_apply]
  field_simp [hS.ne']

/-- Monotone energy efficiency improvement across Dinkelbach iterations via
`Optimization.Dinkelbach.dinkelbachGap_nonneg_iff_ratio_ge`: whenever the updated power $p^{(r+1)}$
achieves a nonnegative Dinkelbach parametric objective
$F(\eta_{\mathrm{EE}}^{(r)}, p^{(r+1)}) \ge 0$, $\eta_{\mathrm{EE}}^{(r)} \le
\eta_{\mathrm{EE}}^{(r+1)}$. -/
theorem dinkelbach_step_le {K : Type*} [Fintype K] [Nonempty K]
    (V : K → ℝ → ℝ) (S : ℝ → ℝ) (ηCurr : ℝ) {pNext : ℝ}
    (hS : 0 < S pNext) (hStep : 0 ≤ dinkelbachParamObj V S ηCurr pNext) :
    ηCurr ≤ minRatioObj V S pNext := by
  rw [minRatioObj_eq_fractionalRatio V S hS]
  exact (dinkelbachGap_nonneg_iff_ratio_ge hS).mp
    (dinkelbachParamObj_eq_dinkelbachGap V S ηCurr pNext ▸ hStep)

/-- Per-robot Dinkelbach objective term
$R_u(1 - \epsilon_u) + R_k(1 - \epsilon_k) - \eta_{\mathrm{EE}}(\bar{p}_b + \bar{p}_u)$ in the
UAV-layer transmit power control subproblem. -/
@[nolint defsWithUnderscore] noncomputable def uavDinkelbachRobotTerm
    (Ru εuNorm Rk εkVal ηEE pBarB pBarU : ℝ) : ℝ :=
  Ru * (1 - εuNorm) + Rk * (1 - εkVal) - ηEE * (pBarB + pBarU)

/-- Definitional unfolding of `uavDinkelbachRobotTerm`. -/
theorem uavDinkelbachRobotTerm_def
    (Ru εuNorm Rk εkVal ηEE pBarB pBarU : ℝ) :
    uavDinkelbachRobotTerm Ru εuNorm Rk εkVal ηEE pBarB pBarU =
      Ru * (1 - εuNorm) + Rk * (1 - εkVal) - ηEE * (pBarB + pBarU) := by rfl

/-- Hypograph inequality constraint for robot `k` in the UAV transmit power subproblem:
$\epsilon_k \le 1 + \frac{R_u(1 - \epsilon_u) - y - \eta_{\mathrm{EE}}(\bar{p}_b +
\bar{p}_u)}{R_k}$. -/
@[nolint defsWithUnderscore] def IsUavHypographConstraint
    (Ru εuNorm Rk εkVal ηEE pBarB pBarU y : ℝ) : Prop :=
  εkVal ≤ 1 + (Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU)) / Rk

/-- Definitional unfolding of `IsUavHypographConstraint`. -/
theorem IsUavHypographConstraint_def
    (Ru εuNorm Rk εkVal ηEE pBarB pBarU y : ℝ) :
    IsUavHypographConstraint Ru εuNorm Rk εkVal ηEE pBarB pBarU y =
      (εkVal ≤ 1 + (Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU)) / Rk) := by rfl

/-- Per-robot hypograph equivalence: for $R_k > 0$, `IsUavHypographConstraint` holds if and only if
the auxiliary variable $y$ is bounded above by `uavDinkelbachRobotTerm`. -/
theorem isUavHypographConstraint_iff {Ru εuNorm Rk εkVal ηEE pBarB pBarU y : ℝ}
    (hRk : 0 < Rk) :
    IsUavHypographConstraint Ru εuNorm Rk εkVal ηEE pBarB pBarU y ↔
      y ≤ uavDinkelbachRobotTerm Ru εuNorm Rk εkVal ηEE pBarB pBarU := by
  rw [IsUavHypographConstraint_def, uavDinkelbachRobotTerm_def]
  constructor
  · intro h
    have h1 : εkVal - 1 ≤ (Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU)) / Rk := by linarith
    have h2 : (εkVal - 1) * Rk ≤ Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU) :=
      (le_div_iff₀ hRk).mp h1
    linarith
  · intro h
    have h1 : (εkVal - 1) * Rk ≤ Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU) := by linarith
    have h2 : εkVal - 1 ≤ (Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU)) / Rk :=
      (le_div_iff₀ hRk).mpr h1
    linarith

/-- System-wide hypograph equivalence: when $R_k > 0$ for all $k \in \mathcal{K}$, the hypograph
constraint holds for every robot $k \in \mathcal{K}$ if and only if $y$ is bounded above by the
worst-case Dinkelbach objective
$\min_{k \in \mathcal{K}} \mathrm{uavDinkelbachRobotTerm}_k$. -/
theorem forall_isUavHypographConstraint_iff_le_inf {K : Type*} [Fintype K] [Nonempty K]
    (Ru εuNorm : ℝ) (Rk εkVal : K → ℝ) (hRk : ∀ k, 0 < Rk k)
    (ηEE pBarB pBarU y : ℝ) :
    (∀ k : K, IsUavHypographConstraint Ru εuNorm (Rk k) (εkVal k) ηEE pBarB pBarU y) ↔
      y ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ uavDinkelbachRobotTerm Ru εuNorm (Rk k) (εkVal k) ηEE pBarB pBarU) := by
  rw [Finset.le_inf'_iff]
  constructor
  · intro h k _
    exact (isUavHypographConstraint_iff (hRk k)).mp (h k)
  · intro h k
    exact (isUavHypographConstraint_iff (hRk k)).mpr (h k (Finset.mem_univ k))

/-- Normalized UAV power lower bound equivalence: for positive channel and threshold parameters,
the high-SNR reliability constraint
$2\gamma_k / \overline{\mathrm{SNR}}_k \le \varepsilon_k^{\mathrm{th}}$ (with
$\overline{\mathrm{SNR}}_k = \bar{p}_u P_U |g_k^L|^2 / \sigma_k^2$) is equivalent to the linear
lower bound
$\bar{p}_u \ge \frac{2\gamma_k \sigma_k^2}{|g_k^L|^2 \varepsilon_k^{\mathrm{th}} P_U}$. -/
theorem highSnrExpectedDep_le_iff_pBarU_ge {γk σkSq gkLSq pBarU PU εkTh : ℝ}
    (hσ : 0 < σkSq) (hg : 0 < gkLSq) (hp : 0 < pBarU) (hPU : 0 < PU) (hTh : 0 < εkTh) :
    highSnrExpectedDep γk (pBarU * PU * gkLSq / σkSq) ≤ εkTh ↔
      2 * γk * σkSq / (gkLSq * εkTh * PU) ≤ pBarU := by
  rw [highSnrExpectedDep_def]
  have hsnr : 0 < pBarU * PU * gkLSq / σkSq := by positivity
  have hden : 0 < gkLSq * εkTh * PU := by positivity
  rw [div_le_iff₀ hsnr, div_le_iff₀ hden, mul_div_assoc', le_div_iff₀ hσ]
  constructor <;> intro h <;> linarith

/-- Normalized high-SNR expected DEP
$\epsilon_k = \frac{\bar{\varepsilon}_k}{\varepsilon_k^{\mathrm{th}}} =
\frac{2\gamma_k \sigma_k^2}{|g_k^L|^2 \bar{p}_u P_U \varepsilon_k^{\mathrm{th}}}$
relative to the tolerable reliability threshold $\varepsilon_k^{\mathrm{th}}$. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedHighSnrDep (γk σkSq gkLSq pBarU PU εkTh : ℝ) : ℝ :=
  2 * γk * σkSq / (gkLSq * pBarU * PU * εkTh)

/-- Definitional unfolding of `normalizedHighSnrDep`. -/
theorem normalizedHighSnrDep_def (γk σkSq gkLSq pBarU PU εkTh : ℝ) :
    normalizedHighSnrDep γk σkSq gkLSq pBarU PU εkTh =
      2 * γk * σkSq / (gkLSq * pBarU * PU * εkTh) := by rfl

/-- Unnormalized high-SNR expected DEP
$\bar{\varepsilon}_k = \frac{2\gamma_k \sigma_k^2}{|g_k^L|^2 \bar{p}_u P_U}$ omitting the
reliability threshold factor $\varepsilon_k^{\mathrm{th}}$ in the denominator. -/
@[nolint defsWithUnderscore]
noncomputable def unnormalizedHighSnrDep (γk σkSq gkLSq pBarU PU : ℝ) : ℝ :=
  2 * γk * σkSq / (gkLSq * pBarU * PU)

/-- Definitional unfolding of `unnormalizedHighSnrDep`. -/
theorem unnormalizedHighSnrDep_def (γk σkSq gkLSq pBarU PU : ℝ) :
    unnormalizedHighSnrDep γk σkSq gkLSq pBarU PU =
      2 * γk * σkSq / (gkLSq * pBarU * PU) := by rfl

/-- For $\sigma_k^2 \neq 0$, `normalizedHighSnrDep` equals
`normDep (highSnrExpectedDep γk (pBarU * PU * gkLSq / σkSq)) εkTh`. -/
theorem normalizedHighSnrDep_eq_normDep {γk σkSq gkLSq pBarU PU εkTh : ℝ}
    (hσ : σkSq ≠ 0) :
    normalizedHighSnrDep γk σkSq gkLSq pBarU PU εkTh =
      normDep (highSnrExpectedDep γk (pBarU * PU * gkLSq / σkSq)) εkTh := by
  rw [normalizedHighSnrDep_def, normDep_def, highSnrExpectedDep_def]
  field_simp [hσ]

/-- For strictly positive parameters, the normalized DEP `normalizedHighSnrDep` and the
unnormalized expression `unnormalizedHighSnrDep` are equal if and only if
$\varepsilon_k^{\mathrm{th}} = 1$. -/
theorem normalizedHighSnrDep_eq_unnormalized_iff {γk σkSq gkLSq pBarU PU εkTh : ℝ}
    (hγ : 0 < γk) (hσ : 0 < σkSq) (hg : 0 < gkLSq) (hp : 0 < pBarU)
    (hPU : 0 < PU) (hTh : 0 < εkTh) :
    normalizedHighSnrDep γk σkSq gkLSq pBarU PU εkTh =
      unnormalizedHighSnrDep γk σkSq gkLSq pBarU PU ↔ εkTh = 1 := by
  rw [normalizedHighSnrDep_def, unnormalizedHighSnrDep_def, ← div_div]
  have hpos : 0 < 2 * γk * σkSq / (gkLSq * pBarU * PU) := by positivity
  constructor
  · intro h
    have h1 := (div_eq_iff hTh.ne').mp h
    nlinarith
  · intro h
    rw [h, div_one]

/-- At the benchmark reliability threshold $\varepsilon_k^{\mathrm{th}} = 5 \times 10^{-5}$,
`normalizedHighSnrDep` equals $20000$ times `unnormalizedHighSnrDep`. -/
theorem normalizedHighSnrDep_at_benchmark_eq (γk σkSq gkLSq pBarU PU : ℝ) :
    normalizedHighSnrDep γk σkSq gkLSq pBarU PU (5 / 100000) =
      20000 * unnormalizedHighSnrDep γk σkSq gkLSq pBarU PU := by
  rw [normalizedHighSnrDep_def, unnormalizedHighSnrDep_def]
  ring

/-- Bridge between `sysEnergyEfficiency` with `highSnrExpectedDep` and `minRatioObj` in the
UAV-layer power control problem. -/
theorem uavSysEnergyEfficiency_eq_minRatioObj {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (hσ : ∀ k, σkSq k ≠ 0)
    (hPU : PU ≠ 0) (Pu : ℝ) :
    sysEnergyEfficiency Ru Rk εu εuTh
        (fun k ↦ highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU =
      minRatioObj
        (fun k pBarU ↦ Ru * (1 - normDep εu εuTh) +
          Rk k * (1 - normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) pBarU PU (εkTh k)))
        (fun pBarU ↦ normPower Pb PB + pBarU) (normPower Pu PU) := by
  rw [sysEnergyEfficiency_def, minRatioObj_def]
  congr 1
  ext k
  rw [robotEnergyEfficiency_def, normalizedHighSnrDep_eq_normDep (hσ k)]
  simp_rw [normPower_def]
  rw [div_mul_cancel₀ Pu hPU]

/-- Combined Lemma 3 (Appendix E) optimality and hypograph equivalence stated directly for the
UAV-layer `sysEnergyEfficiency` objective over all UAV transmit powers $P_u \in (0, P_U]$
satisfying the high-SNR expected DEP reliability constraints: for any feasible `PuStar`, `PuStar`
maximizes `sysEnergyEfficiency` if and only if the optimal Dinkelbach hypograph value $y$ over all
feasible `(Pu, y)` equals `0` at `(PuStar, 0)` (attained when `y = 0` at `PuStar`). -/
theorem uavSysEnergyEfficiency_dinkelbach_optimal_iff {K : Type*} [Fintype K] [Nonempty K]
    {Ru εu εuTh Pb PB PU PuStar : ℝ} (Rk γ σkSq gkLSq εkTh : K → ℝ)
    (hRk : ∀ k, 0 < Rk k) (hσ : ∀ k, σkSq k ≠ 0) (hPb : 0 ≤ Pb) (hPB : 0 < PB) (hPU : 0 < PU)
    (hFeasStar : IsFeasiblePower PU PuStar ∧
      ∀ k, highSnrExpectedDep (γ k) (PuStar * gkLSq k / σkSq k) ≤ εkTh k) :
    let obj := fun Pu : ℝ ↦ sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU
    (∀ Pu : ℝ, IsFeasiblePower PU Pu →
      (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
      obj Pu ≤ obj PuStar) ↔
      (∀ (Pu y : ℝ), IsFeasiblePower PU Pu →
        (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        (∀ k, IsUavHypographConstraint Ru (normDep εu εuTh) (Rk k)
          (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower Pu PU) PU (εkTh k))
          (obj PuStar) (normPower Pb PB) (normPower Pu PU) y) →
        y ≤ 0) ∧
      (∀ k, IsUavHypographConstraint Ru (normDep εu εuTh) (Rk k)
        (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower PuStar PU) PU (εkTh k))
        (obj PuStar) (normPower Pb PB) (normPower PuStar PU) 0) := by
  intro obj
  let V : K → ℝ → ℝ := fun k pBarU ↦ Ru * (1 - normDep εu εuTh) +
    Rk k * (1 - normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) pBarU PU (εkTh k))
  let S : ℝ → ℝ := fun pBarU ↦ normPower Pb PB + pBarU
  let Pset : Set ℝ := {pBarU | 0 < pBarU ∧ pBarU ≤ 1 ∧
    ∀ k, highSnrExpectedDep (γ k) (pBarU * PU * gkLSq k / σkSq k) ≤ εkTh k}
  have hS : ∀ p ∈ Pset, 0 < S p := by
    intro p hp
    dsimp only [S]
    rw [normPower_def]
    linarith [div_nonneg hPb hPB.le, hp.1]
  have hpStar : normPower PuStar PU ∈ Pset := by
    refine ⟨?_, ?_, ?_⟩
    · rw [normPower_def]; exact div_pos ((isFeasiblePower_iff PU PuStar).mp hFeasStar.1).1 hPU
    · rw [normPower_def, div_le_one hPU]; exact ((isFeasiblePower_iff PU PuStar).mp hFeasStar.1).2
    · intro k
      rw [normPower_def, div_mul_cancel₀ _ hPU.ne']
      exact hFeasStar.2 k
  have hobj_eq : ∀ Pu : ℝ, obj Pu = minRatioObj V S (normPower Pu PU) :=
    fun Pu ↦ uavSysEnergyEfficiency_eq_minRatioObj Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
      hσ hPU.ne' Pu
  have hDink := dinkelbach_optimal_iff V S Pset hS hpStar
  have hLhsIff : (∀ Pu : ℝ, IsFeasiblePower PU Pu →
      (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
      obj Pu ≤ obj PuStar) ↔
      (∀ p ∈ Pset, minRatioObj V S p ≤ minRatioObj V S (normPower PuStar PU)) := by
    constructor
    · intro h p hp
      have hPuFeas : IsFeasiblePower PU (p * PU) := by
        rw [isFeasiblePower_iff]
        exact ⟨mul_pos hp.1 hPU, by simpa using mul_le_mul_of_nonneg_right hp.2.1 hPU.le⟩
      have h := h (p * PU) hPuFeas hp.2.2
      rw [hobj_eq, hobj_eq, normPower_def, mul_div_cancel_right₀ p hPU.ne'] at h
      exact h
    · intro h Pu hPuFeas hDep
      have hp : normPower Pu PU ∈ Pset := by
        refine ⟨?_, ?_, ?_⟩
        · rw [normPower_def]; exact div_pos ((isFeasiblePower_iff PU Pu).mp hPuFeas).1 hPU
        · rw [normPower_def, div_le_one hPU]; exact ((isFeasiblePower_iff PU Pu).mp hPuFeas).2
        · intro k
          rw [normPower_def, div_mul_cancel₀ _ hPU.ne']
          exact hDep k
      have hmin := h (normPower Pu PU) hp
      rw [← hobj_eq, ← hobj_eq] at hmin
      exact hmin
  rw [hLhsIff, hDink]
  have hParam_eq : ∀ η Pu y,
      (∀ k, IsUavHypographConstraint Ru (normDep εu εuTh) (Rk k)
        (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower Pu PU) PU (εkTh k))
        η (normPower Pb PB) (normPower Pu PU) y) ↔
      y ≤ dinkelbachParamObj V S η (normPower Pu PU) := by
    intro η Pu y
    rw [forall_isUavHypographConstraint_iff_le_inf _ _ Rk _ hRk]
    rfl
  constructor
  · rintro ⟨hZero, hLe⟩
    refine ⟨?_, ?_⟩
    · intro Pu y hPuFeas hDep hy
      have hp : normPower Pu PU ∈ Pset := by
        refine ⟨?_, ?_, ?_⟩
        · rw [normPower_def]; exact div_pos ((isFeasiblePower_iff PU Pu).mp hPuFeas).1 hPU
        · rw [normPower_def, div_le_one hPU]; exact ((isFeasiblePower_iff PU Pu).mp hPuFeas).2
        · intro k
          rw [normPower_def, div_mul_cancel₀ _ hPU.ne']
          exact hDep k
      have h1 := (hParam_eq (obj PuStar) Pu y).mp hy
      have h2 := hLe (normPower Pu PU) hp
      rw [← hobj_eq] at h2
      linarith
    · rw [hParam_eq (obj PuStar) PuStar 0, hobj_eq PuStar, hZero]
  · rintro ⟨hyLe, hy0⟩
    refine ⟨?_, ?_⟩
    · have h0le : 0 ≤ dinkelbachParamObj V S (minRatioObj V S (normPower PuStar PU))
          (normPower PuStar PU) := by
        rw [← hobj_eq]
        exact (hParam_eq (obj PuStar) PuStar 0).mp hy0
      have hle0 : dinkelbachParamObj V S (minRatioObj V S (normPower PuStar PU))
          (normPower PuStar PU) ≤ 0 := by
        rw [dinkelbachParamObj_eq_sub_mul V S _ (hS _ hpStar), sub_self, zero_mul]
      exact le_antisymm hle0 h0le
    · intro p hp
      have hPuFeas : IsFeasiblePower PU (p * PU) := by
        rw [isFeasiblePower_iff]
        exact ⟨mul_pos hp.1 hPU, by simpa using mul_le_mul_of_nonneg_right hp.2.1 hPU.le⟩
      let y0 := dinkelbachParamObj V S (minRatioObj V S (normPower PuStar PU)) p
      have hy0_p : ∀ k, IsUavHypographConstraint Ru (normDep εu εuTh) (Rk k)
          (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower (p * PU) PU) PU (εkTh k))
          (obj PuStar) (normPower Pb PB) (normPower (p * PU) PU) y0 := by
        rw [hParam_eq, normPower_def, mul_div_cancel_right₀ p hPU.ne', hobj_eq]
      exact hyLe (p * PU) y0 hPuFeas hp.2.2 hy0_p

/-- Division-cleared rotated quadratic cone form of `IsUavHypographConstraint`: for
$\bar{p}_u > 0$, `IsUavHypographConstraint` is equivalent to
$\frac{2\gamma_k \sigma_k^2}{|g_k^L|^2 P_U \varepsilon_k^{\mathrm{th}}} \le \bar{p}_u \left(1 +
\frac{R_u(1 - \epsilon_u) - y - \eta_{\mathrm{EE}}(\bar{p}_b + \bar{p}_u)}{R_k}\right)$. -/
theorem isUavHypographConstraint_iff_divRotatedCone
    {Ru εuNorm Rk γk σkSq gkLSq pBarU PU εkTh ηEE pBarB y : ℝ} (hp : 0 < pBarU) :
    IsUavHypographConstraint Ru εuNorm Rk
        (normalizedHighSnrDep γk σkSq gkLSq pBarU PU εkTh) ηEE pBarB pBarU y ↔
      2 * γk * σkSq / (gkLSq * PU * εkTh) ≤
        pBarU * (1 + (Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU)) / Rk) := by
  rw [IsUavHypographConstraint_def, normalizedHighSnrDep_def,
    show 2 * γk * σkSq / (gkLSq * pBarU * PU * εkTh) =
      (2 * γk * σkSq / (gkLSq * PU * εkTh)) / pBarU by ring,
    div_le_iff₀' hp]

/-- Denominator-cleared rotated quadratic cone inequality for Lemma 3 Eq. (72b): for
$\bar{p}_u > 0$ and $R_k > 0$, `IsUavHypographConstraint` is equivalent to
$\frac{2\gamma_k \sigma_k^2 R_k}{|g_k^L|^2 P_U \varepsilon_k^{\mathrm{th}}} \le \bar{p}_u \left(R_k
+ R_u(1 - \epsilon_u) - y - \eta_{\mathrm{EE}}(\bar{p}_b + \bar{p}_u)\right)$. -/
theorem isUavHypographConstraint_iff_rotatedCone
    {Ru εuNorm Rk γk σkSq gkLSq pBarU PU εkTh ηEE pBarB y : ℝ}
    (hp : 0 < pBarU) (hRk : 0 < Rk) :
    IsUavHypographConstraint Ru εuNorm Rk
        (normalizedHighSnrDep γk σkSq gkLSq pBarU PU εkTh) ηEE pBarB pBarU y ↔
      2 * γk * σkSq * Rk / (gkLSq * PU * εkTh) ≤
        pBarU * (Rk + Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU)) := by
  rw [isUavHypographConstraint_iff_divRotatedCone hp]
  have hrhs : (pBarU * (1 + (Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU)) / Rk)) * Rk =
      pBarU * (Rk + Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU)) := by
    field_simp [hRk.ne']; ring
  have hlhs : (2 * γk * σkSq / (gkLSq * PU * εkTh)) * Rk =
      2 * γk * σkSq * Rk / (gkLSq * PU * εkTh) := by ring
  exact ⟨fun h ↦ by simpa only [hlhs, hrhs] using mul_le_mul_of_nonneg_right h hRk.le,
    fun h ↦ le_of_mul_le_mul_right (by simpa only [hlhs, hrhs] using h) hRk⟩

/-- Standard rotated second-order cone (RQCP) sum-of-squares form of Lemma 3 Eq. (72b): for
nonnegative channel/threshold parameters and $\bar{p}_u > 0$, $R_k > 0$, `IsUavHypographConstraint`
is equivalent to $(2\sqrt{c})^2 + (\bar{p}_u - s)^2 \le (\bar{p}_u + s)^2$ where
$c = \frac{2\gamma_k \sigma_k^2 R_k}{|g_k^L|^2 P_U \varepsilon_k^{\mathrm{th}}}$ and
$s = R_k + R_u(1 - \epsilon_u) - y - \eta_{\mathrm{EE}}(\bar{p}_b + \bar{p}_u)$. -/
theorem isUavHypographConstraint_iff_clearedRotatedCone
    {Ru εuNorm Rk γk σkSq gkLSq pBarU PU εkTh ηEE pBarB y : ℝ}
    (hγ : 0 ≤ γk) (hσ : 0 ≤ σkSq) (hg : 0 ≤ gkLSq) (hPU : 0 ≤ PU) (hTh : 0 ≤ εkTh)
    (hp : 0 < pBarU) (hRk : 0 < Rk) :
    let c := 2 * γk * σkSq * Rk / (gkLSq * PU * εkTh)
    let s := Rk + Ru * (1 - εuNorm) - y - ηEE * (pBarB + pBarU)
    IsUavHypographConstraint Ru εuNorm Rk
        (normalizedHighSnrDep γk σkSq gkLSq pBarU PU εkTh) ηEE pBarB pBarU y ↔
      (2 * Real.sqrt c) ^ 2 + (pBarU - s) ^ 2 ≤ (pBarU + s) ^ 2 := by
  intro c s
  rw [isUavHypographConstraint_iff_rotatedCone hp hRk]
  have hsq : (2 * Real.sqrt c) ^ 2 = 4 * c := by
    rw [mul_pow, Real.sq_sqrt (by dsimp only [c]; positivity)]; ring
  have hdiff : (pBarU + s) ^ 2 - (pBarU - s) ^ 2 = 4 * pBarU * s := by ring
  dsimp only [c, s] at hsq ⊢
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Direct specialization of `dinkelbach_step_sub_eq` onto `sysEnergyEfficiency` with high-SNR
expected DEP for the UAV power control subproblem. -/
theorem uavSysEnergyEfficiency_dinkelbach_step_sub_eq {K : Type*} [Fintype K] [Nonempty K]
    {Ru εu εuTh Pb PB PU PuNext : ℝ} (Rk γ σkSq gkLSq εkTh : K → ℝ) (ηCurr : ℝ)
    (hσ : ∀ k, σkSq k ≠ 0) (hPU : PU ≠ 0)
    (hden : 0 < normPower Pb PB + normPower PuNext PU) :
    sysEnergyEfficiency Ru Rk εu εuTh
        (fun k ↦ highSnrExpectedDep (γ k) (PuNext * gkLSq k / σkSq k)) εkTh Pb PB PuNext PU -
        ηCurr =
      (Finset.univ.inf' Finset.univ_nonempty fun k ↦
        uavDinkelbachRobotTerm Ru (normDep εu εuTh) (Rk k)
          (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower PuNext PU) PU (εkTh k))
          ηCurr (normPower Pb PB) (normPower PuNext PU)) /
        (normPower Pb PB + normPower PuNext PU) := by
  let V : K → ℝ → ℝ := fun k pBarU ↦ Ru * (1 - normDep εu εuTh) +
    Rk k * (1 - normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) pBarU PU (εkTh k))
  let S : ℝ → ℝ := fun pBarU ↦ normPower Pb PB + pBarU
  rw [uavSysEnergyEfficiency_eq_minRatioObj Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh hσ hPU PuNext]
  exact dinkelbach_step_sub_eq V S ηCurr hden

/-- Monotone energy efficiency improvement across Algorithm 2 updates specialized directly onto
`sysEnergyEfficiency`: whenever the updated UAV transmit power `PuNext` yields a nonnegative
worst-case Dinkelbach term relative to `ηCurr`, the resulting `sysEnergyEfficiency` is at least
`ηCurr`. -/
theorem uavSysEnergyEfficiency_dinkelbach_step_le {K : Type*} [Fintype K] [Nonempty K]
    {Ru εu εuTh Pb PB PU PuNext : ℝ} (Rk γ σkSq gkLSq εkTh : K → ℝ) (ηCurr : ℝ)
    (hσ : ∀ k, σkSq k ≠ 0) (hPU : PU ≠ 0)
    (hden : 0 < normPower Pb PB + normPower PuNext PU)
    (hStep : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun k ↦
      uavDinkelbachRobotTerm Ru (normDep εu εuTh) (Rk k)
        (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower PuNext PU) PU (εkTh k))
        ηCurr (normPower Pb PB) (normPower PuNext PU)) :
    ηCurr ≤ sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (PuNext * gkLSq k / σkSq k)) εkTh Pb PB PuNext PU := by
  have hsub := uavSysEnergyEfficiency_dinkelbach_step_sub_eq
    (Ru := Ru) (εu := εu) (εuTh := εuTh) Rk γ σkSq gkLSq εkTh ηCurr hσ hPU hden
  have hdiv : 0 ≤
      (Finset.univ.inf' Finset.univ_nonempty fun k ↦
        uavDinkelbachRobotTerm Ru (normDep εu εuTh) (Rk k)
          (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower PuNext PU) PU (εkTh k))
          ηCurr (normPower Pb PB) (normPower PuNext PU)) /
        (normPower Pb PB + normPower PuNext PU) :=
    div_nonneg hStep hden.le
  linarith

/-- Minimum feasible UAV transmit power
$P_u^{\min} = \max_{k \in \mathcal{K}}
\frac{2\gamma_k \sigma_k^2}{|g_k^L|^2 \varepsilon_k^{\mathrm{th}}}$
enforcing high-SNR robot reliability Eq. (38c) / Eq. (41b) for every $k \in \mathcal{K}$. -/
@[nolint defsWithUnderscore]
noncomputable def uavMinFeasiblePower {K : Type*} [Fintype K] [Nonempty K]
    (γ σkSq gkLSq εkTh : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ 2 * γ k * σkSq k / (gkLSq k * εkTh k)

/-- Definitional unfolding of `uavMinFeasiblePower`. -/
theorem uavMinFeasiblePower_def {K : Type*} [Fintype K] [Nonempty K]
    (γ σkSq gkLSq εkTh : K → ℝ) :
    uavMinFeasiblePower γ σkSq gkLSq εkTh =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ 2 * γ k * σkSq k / (gkLSq k * εkTh k) := by rfl

/-- Strict positivity of `uavMinFeasiblePower` when all threshold/channel parameters are positive.
-/
theorem uavMinFeasiblePower_pos {K : Type*} [Fintype K] [Nonempty K]
    {γ σkSq gkLSq εkTh : K → ℝ} (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k)
    (hg : ∀ k, 0 < gkLSq k) (hTh : ∀ k, 0 < εkTh k) :
    0 < uavMinFeasiblePower γ σkSq gkLSq εkTh := by
  rw [uavMinFeasiblePower_def]
  obtain ⟨k0, hk0⟩ := Finset.univ_nonempty (α := K)
  exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos two_pos (hγ k0)) (hσ k0))
    (mul_pos (hg k0) (hTh k0)))
    (Finset.le_sup' (fun k ↦ 2 * γ k * σkSq k / (gkLSq k * εkTh k)) hk0)

/-- Characterization of the UAV power feasible interval `[uavMinFeasiblePower ..., PU]`. -/
theorem mem_Icc_uavMinFeasiblePower_iff {K : Type*} [Fintype K] [Nonempty K]
    {γ σkSq gkLSq εkTh : K → ℝ} (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k)
    (hg : ∀ k, 0 < gkLSq k) (hTh : ∀ k, 0 < εkTh k) (PU Pu : ℝ) :
    Pu ∈ Set.Icc (uavMinFeasiblePower γ σkSq gkLSq εkTh) PU ↔
      IsFeasiblePower PU Pu ∧
        ∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k := by
  have hpMin := uavMinFeasiblePower_pos hγ hσ hg hTh
  rw [Set.mem_Icc, isFeasiblePower_iff]
  constructor
  · rintro ⟨hmin, hPU⟩
    have hp : 0 < Pu := lt_of_lt_of_le hpMin hmin
    rw [uavMinFeasiblePower_def, Finset.sup'_le_iff] at hmin
    refine ⟨⟨hp, hPU⟩, fun k ↦ ?_⟩
    have hmul : 2 * γ k * σkSq k ≤ Pu * (gkLSq k * εkTh k) :=
      (div_le_iff₀ (mul_pos (hg k) (hTh k))).mp (hmin k (Finset.mem_univ k))
    have hsnr : 0 < Pu * gkLSq k / σkSq k := div_pos (mul_pos hp (hg k)) (hσ k)
    rw [highSnrExpectedDep_def, div_le_iff₀ hsnr, mul_div_assoc', le_div_iff₀ (hσ k)]
    linarith
  · rintro ⟨⟨hp, hPU⟩, hdep⟩
    rw [uavMinFeasiblePower_def, Finset.sup'_le_iff]
    refine ⟨fun k _ ↦ ?_, hPU⟩
    have hsnr : 0 < Pu * gkLSq k / σkSq k := div_pos (mul_pos hp (hg k)) (hσ k)
    have hkd := hdep k
    rw [highSnrExpectedDep_def, div_le_iff₀ hsnr, mul_div_assoc', le_div_iff₀ (hσ k)] at hkd
    exact (div_le_iff₀ (mul_pos (hg k) (hTh k))).mpr (by linarith)

/-- Worst-case Dinkelbach parametric objective evaluated directly at UAV transmit power `Pu`. -/
@[nolint defsWithUnderscore]
noncomputable def uavDinkelbachObjective {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (η Pu : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦
    uavDinkelbachRobotTerm Ru (normDep εu εuTh) (Rk k)
      (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower Pu PU) PU (εkTh k))
      η (normPower Pb PB) (normPower Pu PU)

/-- Definitional unfolding of `uavDinkelbachObjective`. -/
theorem uavDinkelbachObjective_def {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (η Pu : ℝ) :
    uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η Pu =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦
        uavDinkelbachRobotTerm Ru (normDep εu εuTh) (Rk k)
          (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower Pu PU) PU (εkTh k))
          η (normPower Pb PB) (normPower Pu PU) := by rfl

private lemma continuousOn_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ s.inf' hs fun i ↦ f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have hcont := ContinuousOn.inf (hf a (Finset.mem_insert_self a s))
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.inf'_insert hne] using hcont
    · simp only [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma continuousOn_uavDinkelbachObjective {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (η : ℝ)
    {pMin : ℝ} (hpMin : 0 < pMin) (hPU : PU ≠ 0)
    (hg : ∀ k, gkLSq k ≠ 0) (hTh : ∀ k, εkTh k ≠ 0) :
    ContinuousOn (uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η)
      (Set.Icc pMin PU) := by
  refine continuousOn_finset_inf' Finset.univ Finset.univ_nonempty _ fun k _ ↦ ?_
  simp only [uavDinkelbachRobotTerm_def, normalizedHighSnrDep_def, normPower_def]
  refine ((continuousOn_const.add ?_).sub ?_)
  · refine continuousOn_const.mul (continuousOn_const.sub ?_)
    refine ContinuousOn.div continuousOn_const ?_ fun Pu hPu ↦ ?_
    · fun_prop
    · have hp : Pu ≠ 0 := (lt_of_lt_of_le hpMin hPu.1).ne'
      have hdiv : Pu / PU ≠ 0 := div_ne_zero hp hPU
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hg k) hdiv) hPU) (hTh k)
  · exact continuousOn_const.mul (continuousOn_const.add (continuousOn_id.div_const PU))

/-- Existence of a global maximizer of `uavDinkelbachObjective` over any nonempty compact
reliability interval `[pMin, PU]` with `0 < pMin`. -/
theorem exists_isMaxOn_uavDinkelbachObjective {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (η : ℝ)
    {pMin : ℝ} (hpMin : 0 < pMin) (hle : pMin ≤ PU) (hPU : PU ≠ 0)
    (hg : ∀ k, gkLSq k ≠ 0) (hTh : ∀ k, εkTh k ≠ 0) :
    ∃ Pu ∈ Set.Icc pMin PU,
      IsMaxOn (uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η)
        (Set.Icc pMin PU) Pu :=
  isCompact_Icc.exists_isMaxOn ⟨pMin, Set.left_mem_Icc.mpr hle⟩
    (continuousOn_uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η
      hpMin hPU hg hTh)

/-- Constructive exact Algorithm 2 parametric subproblem solver: chooses a global maximizer `Pu`
of `uavDinkelbachObjective` over `[uavMinFeasiblePower γ σkSq gkLSq εkTh, PU]` and returns
`(Pu, y)` (defaulting to `(PU, 0)` outside the nondegenerate feasible domain). -/
@[nolint defsWithUnderscore]
noncomputable def uavDinkelbachExactStep {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (η : ℝ) : ℝ × ℝ :=
  let pMin := uavMinFeasiblePower γ σkSq gkLSq εkTh
  if h : 0 < pMin ∧ pMin ≤ PU ∧ 0 < PU ∧ (∀ k, gkLSq k ≠ 0) ∧ (∀ k, εkTh k ≠ 0) then
    let pu := (exists_isMaxOn_uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq
      εkTh η h.1 h.2.1 h.2.2.1.ne' h.2.2.2.1 h.2.2.2.2).choose
    (pu, uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η pu)
  else
    (PU, 0)

/-- Feasibility and exact global parametric optimality of `uavDinkelbachExactStep`. -/
theorem uavDinkelbachExactStep_spec {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (η : ℝ)
    (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k) (hg : ∀ k, 0 < gkLSq k)
    (hTh : ∀ k, 0 < εkTh k) (hPU : 0 < PU)
    (hFeas : ∃ Pu, IsFeasiblePower PU Pu ∧
      ∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) :
    let step := uavDinkelbachExactStep Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η
    IsFeasiblePower PU step.1 ∧
      (∀ k, highSnrExpectedDep (γ k) (step.1 * gkLSq k / σkSq k) ≤ εkTh k) ∧
      step.2 = uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η step.1 ∧
      ∀ Pu, IsFeasiblePower PU Pu →
        (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η Pu ≤ step.2 := by
  intro step
  rcases hFeas with ⟨Pu0, hPu0⟩
  have hpMin_pos := uavMinFeasiblePower_pos hγ hσ hg hTh
  have hIcc0 := (mem_Icc_uavMinFeasiblePower_iff hγ hσ hg hTh PU Pu0).mpr hPu0
  have hcond : 0 < uavMinFeasiblePower γ σkSq gkLSq εkTh ∧
      uavMinFeasiblePower γ σkSq gkLSq εkTh ≤ PU ∧ 0 < PU ∧
      (∀ k, gkLSq k ≠ 0) ∧ (∀ k, εkTh k ≠ 0) :=
    ⟨hpMin_pos, hIcc0.1.trans hIcc0.2, hPU, fun k ↦ (hg k).ne', fun k ↦ (hTh k).ne'⟩
  have hspec := (exists_isMaxOn_uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq
    εkTh η hcond.1 hcond.2.1 hcond.2.2.1.ne' hcond.2.2.2.1 hcond.2.2.2.2).choose_spec
  have hstep_eq : step =
      ((exists_isMaxOn_uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq
          εkTh η hcond.1 hcond.2.1 hcond.2.2.1.ne' hcond.2.2.2.1 hcond.2.2.2.2).choose,
        uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η
          (exists_isMaxOn_uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq
            εkTh η hcond.1 hcond.2.1 hcond.2.2.1.ne' hcond.2.2.2.1 hcond.2.2.2.2).choose) := by
    dsimp only [step, uavDinkelbachExactStep]; exact dite_eq_left hcond
  have hmem := (mem_Icc_uavMinFeasiblePower_iff hγ hσ hg hTh PU _).mp hspec.1
  refine ⟨by rw [hstep_eq]; exact hmem.1, by rw [hstep_eq]; exact hmem.2, by rw [hstep_eq],
    fun Pu hPu hdep ↦ ?_⟩
  rw [hstep_eq]
  exact hspec.2 ((mem_Icc_uavMinFeasiblePower_iff hγ hσ hg hTh PU Pu).mpr ⟨hPu, hdep⟩)

/-- Default Algorithm 2 Dinkelbach stopping tolerance $\Delta_r = 10^{-3}$. -/
@[nolint defsWithUnderscore] noncomputable def uavDinkelbachDefaultTol : ℝ := 1 / 1000

/-- Definitional unfolding of `uavDinkelbachDefaultTol`. -/
theorem uavDinkelbachDefaultTol_def : uavDinkelbachDefaultTol = 1 / 1000 := by rfl

/-- Default Algorithm 2 iteration cap $r_{\max} = 50$ from Section V.A. -/
@[nolint defsWithUnderscore] def uavDinkelbachDefaultMaxIter : ℕ := 50

/-- Definitional unfolding of `uavDinkelbachDefaultMaxIter`. -/
theorem uavDinkelbachDefaultMaxIter_def : uavDinkelbachDefaultMaxIter = 50 := by rfl

/-- Constructive Algorithm 2 Dinkelbach sequence `(P_u^(r), η_EE^(r), y^(r))`: starting from
`(PuInit, ηInit)`, each step `r + 1` solves `uavDinkelbachExactStep` at `η_EE^(r)` and updates
`η_EE^(r+1)` to `sysEnergyEfficiency` at `P_u^(r+1)`. -/ @[nolint defsWithUnderscore]
noncomputable def uavDinkelbachIter {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit : ℝ) :
    ℕ → ℝ × ℝ × ℝ
  | 0 => (PuInit, ηInit,
      uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh ηInit PuInit)
  | r + 1 =>
    let st := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit r
    let step := uavDinkelbachExactStep Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh st.2.1
    (step.1, sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (step.1 * gkLSq k / σkSq k)) εkTh Pb PB step.1 PU,
      step.2)

/-- Base equation (`r = 0`) for `uavDinkelbachIter`. -/
theorem uavDinkelbachIter_zero {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit : ℝ) :
    uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit 0 =
      (PuInit, ηInit,
        uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh ηInit PuInit) := by rfl

/-- Successor step identity for `uavDinkelbachIter`. -/
theorem uavDinkelbachIter_succ {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit : ℝ) (r : ℕ) :
    uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit (r + 1) =
      (let st := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit r
       let step := uavDinkelbachExactStep Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh st.2.1
       (step.1, sysEnergyEfficiency Ru Rk εu εuTh
         (fun k ↦ highSnrExpectedDep (γ k) (step.1 * gkLSq k / σkSq k)) εkTh Pb PB step.1 PU,
         step.2)) := by rfl

private lemma uavDinkelbach_convergence_core {K : Type*} [Fintype K] [Nonempty K]
    {Ru εu εuTh Pb PB PU : ℝ} (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit : ℝ)
    (hRk : ∀ k, 0 < Rk k) (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k)
    (hg : ∀ k, 0 < gkLSq k) (hTh : ∀ k, 0 < εkTh k)
    (hPb : 0 ≤ Pb) (hPB : 0 < PB) (hPU : 0 < PU)
    (hFeasInit : IsFeasiblePower PU PuInit ∧
      ∀ k, highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k) ≤ εkTh k)
    (hηInit : ηInit ≤ sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k)) εkTh Pb PB PuInit PU) :
    let iter := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit
    let obj := fun Pu : ℝ ↦ sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU
    (∀ r : ℕ,
      (IsFeasiblePower PU (iter r).1 ∧
        ∀ k, highSnrExpectedDep (γ k) ((iter r).1 * gkLSq k / σkSq k) ≤ εkTh k) ∧
      (iter r).2.1 ≤ obj (iter r).1 ∧
      0 ≤ (iter (r + 1)).2.2 ∧
      (iter r).2.1 ≤ (iter (r + 1)).2.1) ∧
    Monotone (fun r ↦ (iter r).2.1) ∧
    Tendsto (fun r ↦ (iter (r + 1)).2.2) atTop (𝓝 0) ∧
    ∃ L : ℝ,
      (∀ r : ℕ, (iter r).2.1 ≤ L) ∧
      Tendsto (fun r ↦ (iter r).2.1) atTop (𝓝 L) ∧
      (∀ Pu : ℝ, IsFeasiblePower PU Pu →
        (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        obj Pu ≤ L) := by
  intro iter obj
  let pMin := uavMinFeasiblePower γ σkSq gkLSq εkTh
  let S : Set ℝ := Set.Icc pMin PU
  let num : ℝ → ℝ := fun q ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦
    Ru * (1 - normDep εu εuTh) +
      Rk k * (1 - normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower q PU) PU (εkTh k))
  let den : ℝ → ℝ := fun q ↦ normPower Pb PB + normPower q PU
  have hpMin : 0 < pMin := uavMinFeasiblePower_pos hγ hσ hg hTh
  have hExFeas : ∃ Pu, IsFeasiblePower PU Pu ∧
      ∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k := ⟨PuInit, hFeasInit⟩
  have hFeas : ∀ r : ℕ, (iter r).1 ∈ S := by
    intro r
    refine (mem_Icc_uavMinFeasiblePower_iff hγ hσ hg hTh PU _).mpr ?_
    cases r with
    | zero => exact hFeasInit
    | succ r =>
      have hsp := uavDinkelbachExactStep_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
        (iter r).2.1 hγ hσ hg hTh hPU hExFeas
      exact ⟨hsp.1, hsp.2.1⟩
  have hden_pos : ∀ q ∈ S, 0 < den q := fun q hq ↦ by
    dsimp only [den]; rw [normPower_def, normPower_def]
    exact add_pos_of_nonneg_of_pos (div_nonneg hPb hPB.le)
      (div_pos (lt_of_lt_of_le hpMin hq.1) hPU)
  have hobj_eq : ∀ q ∈ S, obj q = fractionalRatio num den q := fun q hq ↦ by
    dsimp only [obj]
    rw [uavSysEnergyEfficiency_eq_minRatioObj Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
      (fun k ↦ (hσ k).ne') hPU.ne' q,
      minRatioObj_eq_inf_div _ (fun pBarU ↦ normPower Pb PB + pBarU)
        (by dsimp only [den] at hden_pos; exact hden_pos q hq),
      fractionalRatio_apply]
  have hgap_eq : ∀ η q, uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh η q =
      dinkelbachGap num den η q := fun η q ↦ by
    rw [uavDinkelbachObjective_def, dinkelbachGap_apply]
    simp only [uavDinkelbachRobotTerm_def]
    exact dinkelbachParamObj_eq_inf_sub
      (fun k r ↦ Ru * (1 - normDep εu εuTh) + Rk k *
        (1 - normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower r PU) PU (εkTh k)))
      den η q
  have hLeObj : ∀ r : ℕ, (iter r).2.1 ≤ obj (iter r).1 := fun r ↦ by
    cases r with
    | zero => exact hηInit
    | succ r => exact le_rfl
  let x : ℕ → ℝ := fun k ↦ (iter (k + 1)).1
  have hx : ∀ k, x k ∈ S := fun k ↦ hFeas (k + 1)
  have hiter_succ_η : ∀ k, (iter (k + 1)).2.1 = fractionalRatio num den (x k) := fun k ↦ by
    rw [← hobj_eq (x k) (hx k)]; rfl
  let g : ℕ → ℝ → ℝ := fun k y ↦ dinkelbachGap num den (fractionalRatio num den (x k)) y
  have hstep_g : ∀ k, g k (x k) ≤ g k (x (k + 1)) := fun k ↦ by
    dsimp only [g]
    rw [← hgap_eq, ← hgap_eq, ← hiter_succ_η k]
    have hsp := uavDinkelbachExactStep_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
      (iter (k + 1)).2.1 hγ hσ hg hTh hPU hExFeas
    have hxk := (mem_Icc_uavMinFeasiblePower_iff hγ hσ hg hTh PU (x k)).mp (hx k)
    have hle := hsp.2.2.2 (x k) hxk.1 hxk.2
    rw [hsp.2.2.1] at hle
    exact hle
  have hmono_succ : Monotone fun k ↦ fractionalRatio num den (x k) :=
    dinkelbach_surrogate_monotone hden_pos hx (fun _ _ _ ↦ le_rfl) (fun _ ↦ rfl) hstep_g
  have hStep0 : (iter 0).2.1 ≤ (iter 1).2.1 := by
    have hden0 := hden_pos (iter 0).1 (hFeas 0)
    have hgap0 : 0 ≤ dinkelbachGap num den (iter 0).2.1 (iter 0).1 := by
      rw [dinkelbachGap_nonneg_iff_ratio_ge hden0, ← hobj_eq _ (hFeas 0)]
      exact hηInit
    have hsp := uavDinkelbachExactStep_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
      (iter 0).2.1 hγ hσ hg hTh hPU hExFeas
    have hgap1 : 0 ≤ dinkelbachGap num den (iter 0).2.1 (iter 1).1 := by
      rw [← hgap_eq]
      refine le_trans (hgap_eq _ _ ▸ hgap0) ?_
      have hle := hsp.2.2.2 PuInit hFeasInit.1 hFeasInit.2
      rw [hsp.2.2.1] at hle
      exact hle
    rw [show (iter 1).2.1 = obj (iter 1).1 from rfl, hobj_eq _ (hFeas 1)]
    exact (dinkelbachGap_nonneg_iff_ratio_ge (hden_pos _ (hFeas 1))).mp hgap1
  have hstep_all : ∀ r : ℕ, (iter r).2.1 ≤ (iter (r + 1)).2.1 := fun r ↦ by
    cases r with
    | zero => exact hStep0
    | succ k => simpa only [hiter_succ_η] using hmono_succ (Nat.le_succ k)
  have hmono : Monotone fun r ↦ (iter r).2.1 := monotone_nat_of_le_succ hstep_all
  have hy_nonneg : ∀ r : ℕ, 0 ≤ (iter (r + 1)).2.2 := fun r ↦ by
    have hdenr := hden_pos (iter r).1 (hFeas r)
    have hgapr : 0 ≤ dinkelbachGap num den (iter r).2.1 (iter r).1 := by
      rw [dinkelbachGap_nonneg_iff_ratio_ge hdenr, ← hobj_eq _ (hFeas r)]
      exact hLeObj r
    have hsp := uavDinkelbachExactStep_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
      (iter r).2.1 hγ hσ hg hTh hPU hExFeas
    have hfr := (mem_Icc_uavMinFeasiblePower_iff hγ hσ hg hTh PU (iter r).1).mp (hFeas r)
    have hle := hsp.2.2.2 (iter r).1 hfr.1 hfr.2
    rw [hgap_eq] at hle
    exact le_trans hgapr hle
  have hMain : ∀ r : ℕ,
      (IsFeasiblePower PU (iter r).1 ∧
        ∀ k, highSnrExpectedDep (γ k) ((iter r).1 * gkLSq k / σkSq k) ≤ εkTh k) ∧
      (iter r).2.1 ≤ obj (iter r).1 ∧ 0 ≤ (iter (r + 1)).2.2 ∧ (iter r).2.1 ≤ (iter (r + 1)).2.1 :=
    fun r ↦ ⟨(mem_Icc_uavMinFeasiblePower_iff hγ hσ hg hTh PU _).mp (hFeas r),
      hLeObj r, hy_nonneg r, hstep_all r⟩
  let k0 : K := Classical.arbitrary K
  let M : ℝ := max 0 (Ru * (1 - normDep εu εuTh) + Rk k0)
  let U : ℝ := M / (pMin / PU)
  have hU : ∀ q ∈ S, fractionalRatio num den q ≤ U := fun q hq ↦ by
    rw [fractionalRatio_apply]
    have hq_pos : 0 < q := lt_of_lt_of_le hpMin hq.1
    have hnorm_pos : 0 < normalizedHighSnrDep (γ k0) (σkSq k0) (gkLSq k0)
        (normPower q PU) PU (εkTh k0) := by
      rw [normalizedHighSnrDep_def, normPower_def]
      exact div_pos (mul_pos (mul_pos two_pos (hγ k0)) (hσ k0))
        (mul_pos (mul_pos (mul_pos (hg k0) (div_pos hq_pos hPU)) hPU) (hTh k0))
    have hnum_le : num q ≤ M := by
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ k0)) (le_trans ?_ (le_max_right _ _))
      nlinarith [hRk k0]
    have hden_ge : pMin / PU ≤ den q := by
      dsimp only [den]; rw [normPower_def, normPower_def]
      linarith [div_nonneg hPb hPB.le, div_le_div_of_nonneg_right hq.1 hPU.le]
    exact div_le_div₀ (le_max_left _ _) hnum_le (div_pos hpMin hPU) hden_ge
  rcases dinkelbach_surrogate_tendsto hden_pos hx (fun _ _ _ ↦ le_rfl) (fun _ ↦ rfl) hstep_g hU
      with ⟨L, _, hTs⟩
  have hT : Tendsto (fun r ↦ (iter r).2.1) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa only [hiter_succ_η] using hTs)
  have hLeL : ∀ r : ℕ, (iter r).2.1 ≤ L := fun r ↦
    ge_of_tendsto hT (eventually_atTop.mpr ⟨r, fun _ hm ↦ hmono hm⟩)
  have hTs_diff : Tendsto (fun r ↦ (iter (r + 1)).2.1 - (iter r).2.1) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hT
    simpa only [sub_self] using h1.sub hT
  have hy_to_0 : Tendsto (fun r ↦ (iter (r + 1)).2.2) atTop (𝓝 0) := by
    have hden_bdd : ∀ r : ℕ, den (iter (r + 1)).1 ≤ normPower Pb PB + 1 := fun r ↦ by
      dsimp only [den]
      have hle : normPower (iter (r + 1)).1 PU ≤ 1 := by
        rw [normPower_def, div_le_one hPU]; exact (hFeas (r + 1)).2
      linarith
    have hy_ub : ∀ r : ℕ, (iter (r + 1)).2.2 ≤
        ((iter (r + 1)).2.1 - (iter r).2.1) * (normPower Pb PB + 1) := fun r ↦ by
      have hsp := uavDinkelbachExactStep_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
        (iter r).2.1 hγ hσ hg hTh hPU hExFeas
      have hy_eq : (iter (r + 1)).2.2 = dinkelbachGap num den (iter r).2.1 (iter (r + 1)).1 := by
        rw [← hgap_eq]; exact hsp.2.2.1
      rw [hy_eq, dinkelbachGap_apply]
      have hratio : fractionalRatio num den (iter (r + 1)).1 = (iter (r + 1)).2.1 := by
        rw [← hobj_eq _ (hFeas (r + 1))]; rfl
      have hmul : num (iter (r + 1)).1 - (iter r).2.1 * den (iter (r + 1)).1 =
          ((iter (r + 1)).2.1 - (iter r).2.1) * den (iter (r + 1)).1 := by
        rw [← hratio, fractionalRatio_apply, sub_mul,
          div_mul_cancel₀ _ (hden_pos _ (hFeas (r + 1))).ne']
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (hden_bdd r) (sub_nonneg.mpr (hstep_all r))
    have hmul0 : Tendsto (fun r ↦ ((iter (r + 1)).2.1 - (iter r).2.1) * (normPower Pb PB + 1))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hTs_diff.mul_const (normPower Pb PB + 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0 hy_nonneg hy_ub
  have hL_max : ∀ Pu : ℝ, IsFeasiblePower PU Pu →
      (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) → obj Pu ≤ L := by
    intro Pu hPu hdep
    have hPuS : Pu ∈ S := (mem_Icc_uavMinFeasiblePower_iff hγ hσ hg hTh PU Pu).mpr ⟨hPu, hdep⟩
    have hgap_le : ∀ r : ℕ, dinkelbachGap num den (iter r).2.1 Pu ≤ (iter (r + 1)).2.2 := fun r ↦ by
      have hsp := uavDinkelbachExactStep_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
        (iter r).2.1 hγ hσ hg hTh hPU hExFeas
      rw [← hgap_eq]; exact hsp.2.2.2 Pu hPu hdep
    have hgap_lim : Tendsto (fun r ↦ dinkelbachGap num den (iter r).2.1 Pu) atTop
        (𝓝 (dinkelbachGap num den L Pu)) := by
      simp only [dinkelbachGap_apply]
      exact tendsto_const_nhds.sub (hT.mul_const (den Pu))
    have hle0 : dinkelbachGap num den L Pu ≤ 0 := le_of_tendsto_of_tendsto' hgap_lim hy_to_0 hgap_le
    rw [hobj_eq Pu hPuS]
    exact (dinkelbachGap_le_zero_iff_ratio_le (hden_pos Pu hPuS)).mp hle0
  exact ⟨hMain, hmono, hy_to_0, L, hLeL, hT, hL_max⟩

/-- Constructive Algorithm 2 monotonicity and feasibility invariance: starting from feasible
`(PuInit, ηInit)` with `ηInit ≤ sysEnergyEfficiency(PuInit)`, every iterate `(iter r).1` remains
feasible, `0 ≤ (iter (r + 1)).2.2`, `(iter r).2.1 ≤ (iter (r + 1)).2.1`, and
`r ↦ (iter r).2.1` is monotone non-decreasing. -/
theorem monotone_uavDinkelbachIter {K : Type*} [Fintype K] [Nonempty K]
    {Ru εu εuTh Pb PB PU : ℝ} (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit : ℝ)
    (hRk : ∀ k, 0 < Rk k) (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k)
    (hg : ∀ k, 0 < gkLSq k) (hTh : ∀ k, 0 < εkTh k)
    (hPb : 0 ≤ Pb) (hPB : 0 < PB) (hPU : 0 < PU)
    (hFeasInit : IsFeasiblePower PU PuInit ∧
      ∀ k, highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k) ≤ εkTh k)
    (hηInit : ηInit ≤ sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k)) εkTh Pb PB PuInit PU) :
    let iter := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit
    (∀ r : ℕ,
      (IsFeasiblePower PU (iter r).1 ∧
        ∀ k, highSnrExpectedDep (γ k) ((iter r).1 * gkLSq k / σkSq k) ≤ εkTh k) ∧
      (iter r).2.1 ≤ sysEnergyEfficiency Ru Rk εu εuTh
        (fun k ↦ highSnrExpectedDep (γ k) ((iter r).1 * gkLSq k / σkSq k))
        εkTh Pb PB (iter r).1 PU ∧
      0 ≤ (iter (r + 1)).2.2 ∧
      (iter r).2.1 ≤ (iter (r + 1)).2.1) ∧
    Monotone (fun r ↦ (iter r).2.1) :=
  let h := uavDinkelbach_convergence_core Rk γ σkSq gkLSq εkTh PuInit ηInit
    hRk hγ hσ hg hTh hPb hPB hPU hFeasInit hηInit
  ⟨h.1, h.2.1⟩

/-- If `ηInit < sysEnergyEfficiency(PuInit)`, then the first Algorithm 2 iterate strictly
exceeds `ηInit`. -/
theorem uavDinkelbachIter_one_gt_of_lt {K : Type*} [Fintype K] [Nonempty K]
    {Ru εu εuTh Pb PB PU : ℝ} (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit : ℝ)
    (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k) (hg : ∀ k, 0 < gkLSq k)
    (hTh : ∀ k, 0 < εkTh k) (hPb : 0 ≤ Pb) (hPB : 0 < PB) (hPU : 0 < PU)
    (hFeasInit : IsFeasiblePower PU PuInit ∧
      ∀ k, highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k) ≤ εkTh k)
    (hηLt : ηInit < sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k)) εkTh Pb PB PuInit PU) :
    ηInit <
      (uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit 1).2.1 := by
  have hsp := uavDinkelbachExactStep_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh ηInit
    hγ hσ hg hTh hPU ⟨PuInit, hFeasInit⟩
  have hden0 : 0 < normPower Pb PB + normPower PuInit PU := by
    rw [normPower_def, normPower_def]
    exact add_pos_of_nonneg_of_pos (div_nonneg hPb hPB.le)
      (div_pos ((isFeasiblePower_iff PU PuInit).mp hFeasInit.1).1 hPU)
  have hden1 : 0 < normPower Pb PB + normPower
      (uavDinkelbachExactStep Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh ηInit).1 PU := by
    rw [normPower_def, normPower_def]
    exact add_pos_of_nonneg_of_pos (div_nonneg hPb hPB.le)
      (div_pos ((isFeasiblePower_iff PU _).mp hsp.1).1 hPU)
  have hsub0 := uavSysEnergyEfficiency_dinkelbach_step_sub_eq
    (Ru := Ru) (εu := εu) (εuTh := εuTh) Rk γ σkSq gkLSq εkTh ηInit
    (fun k ↦ (hσ k).ne') hPU.ne' hden0
  have hy0_pos : 0 < uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
      ηInit PuInit := by
    rw [uavDinkelbachObjective_def]
    have hmul : 0 < (sysEnergyEfficiency Ru Rk εu εuTh
        (fun k ↦ highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k))
        εkTh Pb PB PuInit PU - ηInit) * (normPower Pb PB + normPower PuInit PU) :=
      mul_pos (sub_pos.mpr hηLt) hden0
    simpa only [uavDinkelbachRobotTerm_def, hsub0, div_mul_cancel₀ _ hden0.ne'] using hmul
  have hy1_pos : 0 <
      (uavDinkelbachExactStep Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh ηInit).2 :=
    lt_of_lt_of_le hy0_pos (hsp.2.2.2 PuInit hFeasInit.1 hFeasInit.2)
  have hsub1 := uavSysEnergyEfficiency_dinkelbach_step_sub_eq
    (Ru := Ru) (εu := εu) (εuTh := εuTh) Rk γ σkSq gkLSq εkTh ηInit
    (fun k ↦ (hσ k).ne') hPU.ne' hden1
  have hpos_div :
      0 < (uavDinkelbachExactStep Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh ηInit).2 /
        (normPower Pb PB + normPower
          (uavDinkelbachExactStep Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh ηInit).1 PU) :=
    div_pos hy1_pos hden1
  rw [hsp.2.2.1, uavDinkelbachObjective_def, ← hsub1] at hpos_div
  rw [uavDinkelbachIter_succ, uavDinkelbachIter_zero]; dsimp only
  linarith

/-- Global optimality at Algorithm 2 termination: if step `r + 1` achieves exact zero
Dinkelbach gap `y^(r+1) = 0`, then `η_EE^(r+1) = η_EE^(r)` and `P_u^(r+1)` globally maximizes
`sysEnergyEfficiency` over all feasible powers. -/
theorem uavDinkelbachIter_y_eq_zero_optimal {K : Type*} [Fintype K] [Nonempty K]
    {Ru εu εuTh Pb PB PU : ℝ} (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit : ℝ) (r : ℕ)
    (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k) (hg : ∀ k, 0 < gkLSq k)
    (hTh : ∀ k, 0 < εkTh k) (hPb : 0 ≤ Pb) (hPB : 0 < PB) (hPU : 0 < PU)
    (hFeasInit : IsFeasiblePower PU PuInit ∧
      ∀ k, highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k) ≤ εkTh k)
    (hy0 : (uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit (r + 1)).2.2 =
      0) :
    let iter := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit
    (iter (r + 1)).2.1 = (iter r).2.1 ∧
      ∀ Pu, IsFeasiblePower PU Pu →
        (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        sysEnergyEfficiency Ru Rk εu εuTh
          (fun k ↦ highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU ≤
          (iter (r + 1)).2.1 := by
  intro iter
  have hsp := uavDinkelbachExactStep_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh (iter r).2.1
    hγ hσ hg hTh hPU ⟨PuInit, hFeasInit⟩
  have hden1 : 0 < normPower Pb PB + normPower (iter (r + 1)).1 PU := by
    rw [normPower_def, normPower_def]
    exact add_pos_of_nonneg_of_pos (div_nonneg hPb hPB.le)
      (div_pos ((isFeasiblePower_iff PU _).mp hsp.1).1 hPU)
  have hsub := uavSysEnergyEfficiency_dinkelbach_step_sub_eq
    (Ru := Ru) (εu := εu) (εuTh := εuTh) Rk γ σkSq gkLSq εkTh (iter r).2.1
    (fun k ↦ (hσ k).ne') hPU.ne' hden1
  have hy' : (uavDinkelbachExactStep Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh (iter r).2.1).2 =
      0 := hy0
  have hηeq : (iter (r + 1)).2.1 = (iter r).2.1 := by
    have hinf0 : uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh
        (iter r).2.1 (iter (r + 1)).1 = 0 := by
      change uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh (iter r).2.1
        (uavDinkelbachExactStep Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh (iter r).2.1).1 = 0
      rw [← hsp.2.2.1]; exact hy'
    rw [uavDinkelbachObjective_def] at hinf0
    change sysEnergyEfficiency _ _ _ _ _ _ _ _ _ _ = _
    rw [hinf0, zero_div] at hsub; exact sub_eq_zero.mp hsub
  refine ⟨hηeq, fun Pu hPu hdep ↦ ?_⟩
  have hden : 0 < normPower Pb PB + normPower Pu PU := by
    rw [normPower_def, normPower_def]
    exact add_pos_of_nonneg_of_pos (div_nonneg hPb hPB.le)
      (div_pos ((isFeasiblePower_iff PU Pu).mp hPu).1 hPU)
  have hsubPu := uavSysEnergyEfficiency_dinkelbach_step_sub_eq
    (Ru := Ru) (εu := εu) (εuTh := εuTh) Rk γ σkSq gkLSq εkTh (iter r).2.1
    (fun k ↦ (hσ k).ne') hPU.ne' hden
  have hle0 : uavDinkelbachObjective Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh (iter r).2.1 Pu ≤
      0 := by rw [← hy']; exact hsp.2.2.2 Pu hPu hdep
  rw [uavDinkelbachObjective_def] at hle0
  have hdiv : sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU -
      (iter r).2.1 ≤ 0 := hsubPu ▸ div_nonpos_of_nonpos_of_nonneg hle0 hden.le
  linarith

/-- Convergence of constructive Algorithm 2 iterates `uavDinkelbachIter` to the global feasible
supremum `L` of `sysEnergyEfficiency`. -/
theorem tendsto_uavDinkelbachIter {K : Type*} [Fintype K] [Nonempty K]
    {Ru εu εuTh Pb PB PU : ℝ} (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit : ℝ)
    (hRk : ∀ k, 0 < Rk k) (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k)
    (hg : ∀ k, 0 < gkLSq k) (hTh : ∀ k, 0 < εkTh k)
    (hPb : 0 ≤ Pb) (hPB : 0 < PB) (hPU : 0 < PU)
    (hFeasInit : IsFeasiblePower PU PuInit ∧
      ∀ k, highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k) ≤ εkTh k)
    (hηInit : ηInit ≤ sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k)) εkTh Pb PB PuInit PU) :
    let iter := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit
    ∃ L : ℝ,
      (∀ r : ℕ, (iter r).2.1 ≤ L) ∧
      Tendsto (fun r ↦ (iter r).2.1) atTop (𝓝 L) ∧
      (∀ Pu : ℝ, IsFeasiblePower PU Pu →
        (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        sysEnergyEfficiency Ru Rk εu εuTh
          (fun k ↦ highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU ≤ L) :=
  (uavDinkelbach_convergence_core Rk γ σkSq gkLSq εkTh PuInit ηInit
    hRk hγ hσ hg hTh hPb hPB hPU hFeasInit hηInit).2.2.2

/-- First step index `1 ≤ k ≤ rMax` at which Algorithm 2's residual difference satisfies
$|y^{(k)} - y^{(k-1)}| \le \mathrm{tol}$, defaulting to `rMax` if no such step occurs (and `0` when
`rMax = 0`). -/ @[nolint defsWithUnderscore]
noncomputable def uavDinkelbachStopIdx {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ)
    (PuInit ηInit tol : ℝ) (rMax : ℕ) : ℕ :=
  let iter := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit
  let S := @Finset.filter ℕ (fun k ↦ |(iter k).2.2 - (iter (k - 1)).2.2| ≤ tol)
    (Classical.decPred _) (Finset.Icc 1 rMax)
  if hS : S.Nonempty then S.min' hS else rMax

/-- Bounded Algorithm 2 runner with stopping criterion $|y^{(r+1)} - y^{(r)}| \le \Delta_r$ (`rMax`
step cap, executing at least one step when `0 < rMax` and stopping at the first step
`1 ≤ k ≤ rMax` with $|y^{(k)} - y^{(k-1)}| \le \mathrm{tol}$). -/
@[nolint defsWithUnderscore] noncomputable def uavDinkelbachRun {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ)
    (PuInit ηInit tol : ℝ) (rMax : ℕ) : ℝ × ℝ × ℝ :=
  uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit
    (uavDinkelbachStopIdx Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit tol rMax)

/-- Base equation (`rMax = 0`) for `uavDinkelbachRun`. -/
theorem uavDinkelbachRun_zero {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit tol : ℝ) :
    uavDinkelbachRun Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit tol 0 =
      uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit 0 := by
  simp [uavDinkelbachRun, uavDinkelbachStopIdx]

/-- Exact Algorithm 2 stopping characterization: for `0 < rMax`, `uavDinkelbachRun ... rMax`
equals `uavDinkelbachIter ... k` at `k = uavDinkelbachStopIdx ... rMax` with `1 ≤ k ≤ rMax` such
that every earlier step `1 ≤ j < k` had `tol < |y^(j) - y^(j-1)|`, and if `k < rMax` then
`|y^(k) - y^(k-1)| ≤ tol`. -/
theorem uavDinkelbachRun_stop_spec {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ)
    (PuInit ηInit tol : ℝ) {rMax : ℕ} (hr : 0 < rMax) :
    let iter := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit
    let k := uavDinkelbachStopIdx Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit tol rMax
    1 ≤ k ∧ k ≤ rMax ∧
      uavDinkelbachRun Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit tol rMax = iter k ∧
      (∀ j, 1 ≤ j → j < k → tol < |(iter j).2.2 - (iter (j - 1)).2.2|) ∧
      (k < rMax → |(iter k).2.2 - (iter (k - 1)).2.2| ≤ tol) := by
  intro iter k
  let S := @Finset.filter ℕ (fun i ↦ |(iter i).2.2 - (iter (i - 1)).2.2| ≤ tol)
    (Classical.decPred _) (Finset.Icc 1 rMax)
  change 1 ≤ (if hS : S.Nonempty then S.min' hS else rMax) ∧
    (if hS : S.Nonempty then S.min' hS else rMax) ≤ rMax ∧
    uavDinkelbachRun Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit tol rMax = iter k ∧
    (∀ j, 1 ≤ j → j < (if hS : S.Nonempty then S.min' hS else rMax) →
      tol < |(iter j).2.2 - (iter (j - 1)).2.2|) ∧
    ((if hS : S.Nonempty then S.min' hS else rMax) < rMax →
      |(iter (if hS : S.Nonempty then S.min' hS else rMax)).2.2 -
        (iter ((if hS : S.Nonempty then S.min' hS else rMax) - 1)).2.2| ≤ tol)
  by_cases hS : S.Nonempty
  · have hmem : S.min' hS ∈ Finset.Icc 1 rMax ∧
        |(iter (S.min' hS)).2.2 - (iter (S.min' hS - 1)).2.2| ≤ tol := by
      simpa only [S, Finset.mem_filter] using Finset.min'_mem S hS
    simp only [dite_eq_left hS]
    refine ⟨(Finset.mem_Icc.mp hmem.1).1, (Finset.mem_Icc.mp hmem.1).2, rfl, fun j hj1 hjlt ↦ ?_,
      fun _ ↦ hmem.2⟩
    by_contra hle
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hj1, hjlt.le.trans (Finset.mem_Icc.mp hmem.1).2⟩, not_lt.mp hle⟩
    exact (Finset.min'_le S j hjS).not_gt hjlt
  · simp only [dite_eq_right hS]
    refine ⟨hr, le_rfl, rfl, fun j hj1 hjlt ↦ ?_, fun hlt ↦ False.elim ((lt_irrefl rMax) hlt)⟩
    by_contra hle
    exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjlt.le⟩, not_lt.mp hle⟩⟩

/-- For `0 < rMax`, `uavDinkelbachRun ... rMax` equals `uavDinkelbachIter ... k` at some step
`1 ≤ k ≤ rMax`. -/
theorem uavDinkelbachRun_eq_iter {K : Type*} [Fintype K] [Nonempty K]
    (Ru εu εuTh Pb PB PU : ℝ) (Rk γ σkSq gkLSq εkTh : K → ℝ)
    (PuInit ηInit tol : ℝ) {rMax : ℕ} (hr : 0 < rMax) :
    ∃ k, 1 ≤ k ∧ k ≤ rMax ∧
      uavDinkelbachRun Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit tol rMax =
        uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit k :=
  have h := uavDinkelbachRun_stop_spec Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit tol hr
  ⟨_, h.1, h.2.1, h.2.2.1⟩

/-- Under the convergence hypotheses of `tendsto_uavDinkelbachIter` and any positive tolerance
`0 < tol`, the Dinkelbach residual difference $|y^{(r+1)} - y^{(r)}|$ eventually falls below
`tol`, so `uavDinkelbachRun`'s stopping criterion is guaranteed to trigger for sufficiently large
`rMax`. -/
theorem eventually_abs_sub_le_uavDinkelbachIter {K : Type*} [Fintype K] [Nonempty K]
    {Ru εu εuTh Pb PB PU : ℝ} (Rk γ σkSq gkLSq εkTh : K → ℝ) (PuInit ηInit tol : ℝ)
    (htol : 0 < tol)
    (hRk : ∀ k, 0 < Rk k) (hγ : ∀ k, 0 < γ k) (hσ : ∀ k, 0 < σkSq k)
    (hg : ∀ k, 0 < gkLSq k) (hTh : ∀ k, 0 < εkTh k)
    (hPb : 0 ≤ Pb) (hPB : 0 < PB) (hPU : 0 < PU)
    (hFeasInit : IsFeasiblePower PU PuInit ∧
      ∀ k, highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k) ≤ εkTh k)
    (hηInit : ηInit ≤ sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (PuInit * gkLSq k / σkSq k)) εkTh Pb PB PuInit PU) :
    let iter := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh PuInit ηInit
    ∃ r0 : ℕ, ∀ r ≥ r0, |(iter (r + 1)).2.2 - (iter r).2.2| ≤ tol := by
  intro iter
  have hy_to_0 := (uavDinkelbach_convergence_core Rk γ σkSq gkLSq εkTh PuInit ηInit
    hRk hγ hσ hg hTh hPb hPB hPU hFeasInit hηInit).2.2.1
  have hy_diff_to_0 : Tendsto (fun r ↦ |(iter (r + 2)).2.2 - (iter (r + 1)).2.2|) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hy_to_0
    simpa only [sub_self, abs_zero] using (h1.sub hy_to_0).abs
  rcases eventually_atTop.mp (hy_diff_to_0.eventually (Iic_mem_nhds htol)) with ⟨r0, hr0⟩
  exact ⟨r0 + 1, fun r hr ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hk := hr0 (m + r0) (Nat.le_add_left r0 m)
    simpa only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl] using hk⟩

/-- Non-vacuity and exact global optimality of `uavSysEnergyEfficiency_dinkelbach_optimal_iff`
on Section V.A benchmark parameters (`K = Fin 10`, $F_B = F_k = 80$, $b_u = b_k = 100$,
$\varepsilon_u = 0$, $\varepsilon_u^{\mathrm{th}} = \varepsilon_k^{\mathrm{th}} = 5 \times 10^{-5}$,
$P_b = P_B = 120$, $P_U = 0.5$, $|g_k^L|^2 = 10^{-10}$, $\sigma_k^2 = 10^{-17.3}$): exhibits an
explicit strictly interior optimizer $P_u^\star \in (0, P_U)$ attaining strictly positive system
energy efficiency and jointly satisfying both sides of
`uavSysEnergyEfficiency_dinkelbach_optimal_iff`.
-/
theorem exists_uavDinkelbach_benchmark_optimal :
    let Ru : ℝ := 4 / 5
    let εu : ℝ := 0
    let εuTh : ℝ := 5 / 100000
    let Pb : ℝ := 120
    let PB : ℝ := 120
    let PU : ℝ := 1 / 2
    let Rk : Fin 10 → ℝ := fun _ ↦ codingRate 80 100
    let γ : Fin 10 → ℝ := fun k ↦ shannonThreshold (Rk k)
    let σkSq : Fin 10 → ℝ := fun _ ↦ (10 : ℝ) ^ (-(173 / 10 : ℝ))
    let gkLSq : Fin 10 → ℝ := fun _ ↦ (1 / 100000 : ℝ) ^ 2
    let εkTh : Fin 10 → ℝ := fun _ ↦ 5 / 100000
    let obj := fun Pu : ℝ ↦ sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU
    ∃ PuStar : ℝ,
      IsFeasiblePower PU PuStar ∧
      PuStar < PU ∧
      (∀ k, highSnrExpectedDep (γ k) (PuStar * gkLSq k / σkSq k) ≤ εkTh k) ∧
      0 < obj PuStar ∧
      (∀ Pu : ℝ, IsFeasiblePower PU Pu →
        (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        obj Pu ≤ obj PuStar) ∧
      (∀ (Pu y : ℝ), IsFeasiblePower PU Pu →
        (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        (∀ k, IsUavHypographConstraint Ru (normDep εu εuTh) (Rk k)
          (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower Pu PU) PU (εkTh k))
          (obj PuStar) (normPower Pb PB) (normPower Pu PU) y) →
        y ≤ 0) ∧
      (∀ k, IsUavHypographConstraint Ru (normDep εu εuTh) (Rk k)
        (normalizedHighSnrDep (γ k) (σkSq k) (gkLSq k) (normPower PuStar PU) PU (εkTh k))
        (obj PuStar) (normPower Pb PB) (normPower PuStar PU) 0) := by
  intro Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh obj
  have hRk0 : codingRate 80 100 = 4 / 5 := by rw [codingRate_def]; norm_num
  have hRk_val : ∀ k, Rk k = 4 / 5 := fun _ ↦ hRk0
  let γ0 : ℝ := shannonThreshold (4 / 5)
  have hγ_val : ∀ k, γ k = γ0 := fun k ↦ by dsimp only [γ, Rk, γ0]; rw [hRk0]
  have hγ0_pos : 0 < γ0 := shannonThreshold_pos (by norm_num)
  have hγ0_lt : γ0 < 1 := by
    dsimp only [γ0]
    rw [shannonThreshold_def]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (4 / 5 : ℝ) < 1)
    rw [Real.rpow_one] at hlt
    linarith
  let σ0 : ℝ := (10 : ℝ) ^ (-(173 / 10 : ℝ))
  let g0 : ℝ := (1 / 100000 : ℝ) ^ 2
  let e0 : ℝ := 5 / 100000
  have hσ0_pos : 0 < σ0 := by dsimp only [σ0]; positivity
  have hσ0_le : σ0 ≤ (10 : ℝ) ^ (-17 : ℝ) := by
    dsimp only [σ0]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hg0_pos : 0 < g0 := by dsimp only [g0]; positivity
  have he0_pos : 0 < e0 := by dsimp only [e0]; positivity
  let ck : ℝ := 2 * γ0 * σ0 / (g0 * PU * e0)
  have hck_pos : 0 < ck := by dsimp only [ck]; positivity
  have hnum : 2 * γ0 * σ0 < 2 * 1 * (10 : ℝ) ^ (-17 : ℝ) := by
    have h1 : 2 * γ0 * σ0 < 2 * 1 * σ0 := by nlinarith
    have h2 : 2 * 1 * σ0 ≤ 2 * 1 * (10 : ℝ) ^ (-17 : ℝ) := by nlinarith
    linarith
  have hck_lt : ck < 1 / 125 := by
    dsimp only [ck, PU, g0, e0]
    have hden_pos : 0 < (1 / 100000 : ℝ) ^ 2 * (1 / 2) * (5 / 100000) := by positivity
    have hdiv_lt := div_lt_div_of_pos_right hnum hden_pos
    have hval : 2 * 1 * (10 : ℝ) ^ (-17 : ℝ) / ((1 / 100000 : ℝ) ^ 2 * (1 / 2) * (5 / 100000)) =
        1 / 125 := by
      rw [show (10 : ℝ) ^ (-17 : ℝ) = (10 : ℝ) ^ (-17 : ℤ) by norm_cast]; norm_num
    linarith
  let C : ℝ := 8 / 5
  let D : ℝ := (4 / 5) * ck
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have h3D_lt_C : 3 * D < C := by dsimp only [C, D]; linarith
  let pStar : ℝ := (D + Real.sqrt (D ^ 2 + C * D)) / C
  have hsqrt_gt : D < Real.sqrt (D ^ 2 + C * D) := by
    have hCD : 0 < C * D := mul_pos (by dsimp only [C]; norm_num) hD_pos
    conv_lhs => rw [← Real.sqrt_sq hD_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg D) (lt_add_of_pos_right _ hCD)
  have hck_lt_pStar : ck < pStar := by
    have hCp : C * pStar = D + Real.sqrt (D ^ 2 + C * D) := by dsimp only [pStar, C]; ring
    have hCck : C * ck = 2 * D := by dsimp only [C, D]; ring
    have h1 : C * ck < C * pStar := by linarith
    dsimp only [C] at h1; linarith
  have hpStar_pos : 0 < pStar := lt_trans hck_pos hck_lt_pStar
  have hpStar_lt_one : pStar < 1 := by
    have hCD_pos : 0 < C - D := by linarith [hD_pos, h3D_lt_C]
    have hsq_lt : D ^ 2 + C * D < (C - D) ^ 2 := by
      have hdiff : (C - D) ^ 2 - (D ^ 2 + C * D) = C * (C - 3 * D) := by ring
      have hpos : 0 < C * (C - 3 * D) := mul_pos (by dsimp only [C]; norm_num) (by linarith)
      linarith
    have hsqrt_lt : Real.sqrt (D ^ 2 + C * D) < C - D := (Real.sqrt_lt' hCD_pos).mpr hsq_lt
    have hCp : C * pStar = D + Real.sqrt (D ^ 2 + C * D) := by dsimp only [pStar, C]; ring
    have hCp_lt : C * pStar < C := by linarith
    dsimp only [C] at hCp_lt; linarith
  have hquad_id : C * pStar ^ 2 = 2 * D * pStar + D := by
    have hsub : C * pStar - D = Real.sqrt (D ^ 2 + C * D) := by dsimp only [pStar, C]; ring
    have hsq := congrArg (· ^ 2) hsub
    rw [Real.sq_sqrt (by dsimp only [C]; positivity)] at hsq
    have hfac :
        C * (C * pStar ^ 2 - 2 * D * pStar - D) = (C * pStar - D) ^ 2 - (D ^ 2 + C * D) := by
      ring
    have hz : C * (C * pStar ^ 2 - 2 * D * pStar - D) = 0 := by rw [hfac, hsq, sub_self]
    have hz2 : C * pStar ^ 2 - 2 * D * pStar - D = 0 :=
      (mul_eq_zero.mp hz).resolve_left (by dsimp only [C]; norm_num)
    linarith
  let PuStar : ℝ := pStar * PU
  let ηStar : ℝ := D / pStar ^ 2
  have hPuFeas : IsFeasiblePower PU PuStar := (isFeasiblePower_iff PU PuStar).mpr
    ⟨mul_pos hpStar_pos (by dsimp only [PU]; norm_num),
      by dsimp only [PuStar]; nlinarith [show (0 : ℝ) < PU by dsimp only [PU]; norm_num]⟩
  have hPuStar_lt : PuStar < PU := by dsimp only [PuStar, PU]; linarith
  have hDepStar : ∀ k, highSnrExpectedDep (γ k) (PuStar * gkLSq k / σkSq k) ≤ εkTh k := fun k ↦ by
    rw [hγ_val k]
    have heq : 2 * γ0 * σ0 / (g0 * e0 * PU) = ck := by dsimp only [ck]; ring
    exact (highSnrExpectedDep_le_iff_pBarU_ge hσ0_pos hg0_pos hpStar_pos
      (by dsimp only [PU]; norm_num) he0_pos).mpr (heq ▸ hck_lt_pStar.le)
  have hobj_formula : ∀ {p : ℝ}, 0 < p → obj (p * PU) = (C * p - D) / (p * (1 + p)) := by
    intro p hp; dsimp only [obj]; rw [sysEnergyEfficiency_def]
    have hk_eq : ∀ k : Fin 10, robotEnergyEfficiency Ru (Rk k) εu εuTh
        (highSnrExpectedDep (γ k) ((p * PU) * gkLSq k / σkSq k)) (εkTh k) Pb PB (p * PU) PU =
        (C * p - D) / (p * (1 + p)) := fun k ↦ by
      rw [robotEnergyEfficiency_def, hRk_val k, hγ_val k, normDep_def, normDep_def,
        highSnrExpectedDep_def, normPower_def, normPower_def]
      dsimp only [Ru, εu, εuTh, Pb, PB, PU, C, D, ck, σ0, g0, e0] at hp ⊢
      change (4 / 5 * (1 - 0 / (5 / 100000)) +
          4 / 5 * (1 - 2 * γ0 / (p * (1 / 2) * g0 / σ0) / e0)) /
          (120 / 120 + p * (1 / 2) / (1 / 2)) =
        (8 / 5 * p - 4 / 5 * (2 * γ0 * σ0 / (g0 * (1 / 2) * e0))) / (p * (1 + p))
      field_simp [hp.ne', hσ0_pos.ne', hg0_pos.ne', he0_pos.ne']; ring
    simp_rw [hk_eq]; exact Finset.inf'_const Finset.univ_nonempty _
  have hobj_star : obj PuStar = ηStar := by
    dsimp only [PuStar, ηStar]; rw [hobj_formula hpStar_pos]
    have hnum' : (C * pStar - D) * pStar ^ 2 = D * (pStar * (1 + pStar)) := by
      calc (C * pStar - D) * pStar ^ 2 = C * pStar ^ 2 * pStar - D * pStar ^ 2 := by ring
        _ = (2 * D * pStar + D) * pStar - D * pStar ^ 2 := by rw [hquad_id]
        _ = D * (pStar * (1 + pStar)) := by ring
    exact (div_eq_div_iff (by positivity) (pow_ne_zero 2 hpStar_pos.ne')).mpr hnum'
  have hobj_pos : 0 < obj PuStar := by rw [hobj_star]; dsimp only [ηStar]; positivity
  have hMax : ∀ Pu : ℝ, IsFeasiblePower PU Pu →
      (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) → obj Pu ≤ obj PuStar := by
    intro Pu hPuFeas _
    have hPu_pos : 0 < Pu := ((isFeasiblePower_iff PU Pu).mp hPuFeas).1
    let p : ℝ := normPower Pu PU
    have hp_pos : 0 < p := by
      dsimp only [p]; rw [normPower_def]; exact div_pos hPu_pos (by norm_num)
    have hPu_eq : Pu = p * PU := by
      dsimp only [p]; rw [normPower_def, div_mul_cancel₀ Pu (by dsimp only [PU]; norm_num)]
    rw [hPu_eq, hobj_formula hp_pos, hobj_star]; dsimp only [ηStar]
    have hp1 : p * (1 + p) ≠ 0 := by positivity
    have hps : pStar ^ 2 ≠ 0 := pow_ne_zero 2 hpStar_pos.ne'
    have hsub : (C * p - D) / (p * (1 + p)) - D / pStar ^ 2 =
        -D * (p - pStar) ^ 2 / (p * (1 + p) * pStar ^ 2) := by
      rw [div_sub_div _ _ hp1 hps, div_eq_div_iff (mul_ne_zero hp1 hps) (by positivity)]
      calc ((C * p - D) * pStar ^ 2 - p * (1 + p) * D) * (p * (1 + p) * pStar ^ 2)
          = (p * (C * pStar ^ 2) - D * pStar ^ 2 - D * p - D * p ^ 2) *
              (p * (1 + p) * pStar ^ 2) := by ring
        _ = (p * (2 * D * pStar + D) - D * pStar ^ 2 - D * p - D * p ^ 2) *
              (p * (1 + p) * pStar ^ 2) := by rw [hquad_id]
        _ = -D * (p - pStar) ^ 2 * (p * (1 + p) * pStar ^ 2) := by ring
    have hnonpos : (C * p - D) / (p * (1 + p)) - D / pStar ^ 2 ≤ 0 := hsub ▸
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        (by positivity)
    linarith
  have hIff := (uavSysEnergyEfficiency_dinkelbach_optimal_iff Rk γ σkSq gkLSq εkTh
    (fun k ↦ by rw [hRk_val k]; norm_num) (fun _ ↦ hσ0_pos.ne')
    (by dsimp only [Pb]; norm_num) (by dsimp only [PB]; norm_num)
    (by dsimp only [PU]; norm_num) ⟨hPuFeas, hDepStar⟩).mp hMax
  exact ⟨PuStar, hPuFeas, hPuStar_lt, hDepStar, hobj_pos, hMax, hIff.1, hIff.2⟩

/-- Non-vacuity and monotone convergence of constructive Algorithm 2 iterates
`uavDinkelbachIter` on Section V.A benchmark parameters (`K = Fin 10`, $F_B = F_k = 80$,
$b_u = b_k = 100$, $\varepsilon_u = 0$, $\varepsilon_u^{\mathrm{th}} = \varepsilon_k^{\mathrm{th}}
= 5 \times 10^{-5}$, $P_b = P_B = 120$, $P_U = 0.5$, $|g_k^L|^2 = 10^{-10}$,
$\sigma_k^2 = 10^{-17.3}$), starting from `(PuInit, ηInit) = (PU, 0)`: every iterate remains
feasible, `η_EE^(1) > 0`, `r ↦ (iter r).2.1` is monotone non-decreasing, and `(iter r).2.1`
converges to the global supremum `L` of `sysEnergyEfficiency`. -/
theorem monotone_uavDinkelbachIter_benchmark :
    let Ru : ℝ := 4 / 5
    let εu : ℝ := 0
    let εuTh : ℝ := 5 / 100000
    let Pb : ℝ := 120
    let PB : ℝ := 120
    let PU : ℝ := 1 / 2
    let Rk : Fin 10 → ℝ := fun _ ↦ codingRate 80 100
    let γ : Fin 10 → ℝ := fun k ↦ shannonThreshold (Rk k)
    let σkSq : Fin 10 → ℝ := fun _ ↦ (10 : ℝ) ^ (-(173 / 10 : ℝ))
    let gkLSq : Fin 10 → ℝ := fun _ ↦ (1 / 100000 : ℝ) ^ 2
    let εkTh : Fin 10 → ℝ := fun _ ↦ 5 / 100000
    let iter := uavDinkelbachIter Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh (1 / 2) 0
    (∀ r : ℕ,
      (IsFeasiblePower PU (iter r).1 ∧
        ∀ k, highSnrExpectedDep (γ k) ((iter r).1 * gkLSq k / σkSq k) ≤ εkTh k) ∧
      0 ≤ (iter (r + 1)).2.2 ∧
      (iter r).2.1 ≤ (iter (r + 1)).2.1) ∧
    Monotone (fun r ↦ (iter r).2.1) ∧
    0 < (iter 1).2.1 ∧
    ∃ L : ℝ,
      (∀ r : ℕ, (iter r).2.1 ≤ L) ∧
      Tendsto (fun r ↦ (iter r).2.1) atTop (𝓝 L) ∧
      ∀ Pu : ℝ, IsFeasiblePower PU Pu →
        (∀ k, highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k) ≤ εkTh k) →
        sysEnergyEfficiency Ru Rk εu εuTh
          (fun k ↦ highSnrExpectedDep (γ k) (Pu * gkLSq k / σkSq k)) εkTh Pb PB Pu PU ≤ L := by
  intro Ru εu εuTh Pb PB PU Rk γ σkSq gkLSq εkTh iter
  have hRk : ∀ k : Fin 10, 0 < Rk k := fun _ ↦ by dsimp only [Rk]; rw [codingRate_def]; norm_num
  have hγ : ∀ k : Fin 10, 0 < γ k := fun k ↦ shannonThreshold_pos (hRk k)
  have hσ : ∀ k : Fin 10, 0 < σkSq k := fun _ ↦ by dsimp only [σkSq]; positivity
  have hg : ∀ k : Fin 10, 0 < gkLSq k := fun _ ↦ by dsimp only [gkLSq]; positivity
  have hTh : ∀ k : Fin 10, 0 < εkTh k := fun _ ↦ by dsimp only [εkTh]; norm_num
  have hFeas0 : IsFeasiblePower PU (1 / 2) ∧
      ∀ k, highSnrExpectedDep (γ k) ((1 / 2 : ℝ) * gkLSq k / σkSq k) ≤ εkTh k := by
    refine ⟨(isFeasiblePower_iff PU (1 / 2)).mpr (by dsimp only [PU]; norm_num), fun k ↦ ?_⟩
    have hlt : highSnrExpectedDep (γ k) ((1 / 2 : ℝ) * gkLSq k / σkSq k) <
        (1 / 125 : ℝ) * (5 / 100000) := by
      simpa only [Rk, γ, gkLSq, σkSq, Nat.cast_ofNat] using benchmark_highSnrDep_lt
    exact le_trans hlt.le (by dsimp only [εkTh]; norm_num)
  have hEE0_pos : 0 < sysEnergyEfficiency Ru Rk εu εuTh
      (fun k ↦ highSnrExpectedDep (γ k) ((1 / 2 : ℝ) * gkLSq k / σkSq k))
      εkTh Pb PB (1 / 2) PU := by
    rw [sysEnergyEfficiency_def, Finset.lt_inf'_iff]; intro k _
    rw [robotEnergyEfficiency_def, normDep_def, normDep_def, normPower_def, normPower_def]
    have hRk0 : Rk k = 4 / 5 := by dsimp only [Rk]; rw [codingRate_def]; norm_num
    have hnd : highSnrExpectedDep (γ k) ((1 / 2 : ℝ) * gkLSq k / σkSq k) / εkTh k < 1 / 125 := by
      rw [div_lt_iff₀ (hTh k)]
      simpa only [Rk, γ, gkLSq, σkSq, εkTh, Nat.cast_ofNat] using benchmark_highSnrDep_lt
    dsimp only [Ru, εu, εuTh, Pb, PB, PU] at hnd ⊢; rw [hRk0]; nlinarith
  have hMono := monotone_uavDinkelbachIter Rk γ σkSq gkLSq εkTh (1 / 2) 0
    hRk hγ hσ hg hTh (by norm_num) (by norm_num) (by norm_num) hFeas0 hEE0_pos.le
  have hGt1 := uavDinkelbachIter_one_gt_of_lt Rk γ σkSq gkLSq εkTh (1 / 2) 0
    hγ hσ hg hTh (by norm_num) (by norm_num) (by norm_num) hFeas0 hEE0_pos
  have hConv := tendsto_uavDinkelbachIter Rk γ σkSq gkLSq εkTh (1 / 2) 0
    hRk hγ hσ hg hTh (by norm_num) (by norm_num) (by norm_num) hFeas0 hEE0_pos.le
  exact ⟨fun r ↦ ⟨(hMono.1 r).1, (hMono.1 r).2.2.1, (hMono.1 r).2.2.2⟩, hMono.2, hGt1, hConv⟩

end Papers.arxiv_2304_04163
end
