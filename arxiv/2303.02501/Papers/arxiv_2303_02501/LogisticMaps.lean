module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mark Edelman, Avigayil B. Helman, and Rasa Smidtaite, "Bifurcations and transition to chaos in
generalized fractional maps of the orders 0 < α < 1", arXiv:2303.02501 (v1), DOI
10.1063/5.0151812, https://arxiv.org/abs/2303.02501v1. Original paper copyright (c) 2023 Mark
Edelman, Avigayil B. Helman, and Rasa Smidtaite, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Attractor.Basic
public import Papers.arxiv_2303_02501.BifurcationTheorem
public import Papers.arxiv_2303_02501.KernelEvaluations

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Generalized Fractional and Regular Logistic Maps

Formalizes the generalized fractional logistic map, the asymptotic period-1 and
split period-2 fixed-point and cycle equations, the exact $n = 1$ period-doubling bifurcation
threshold, and concrete specializations to the falling-factorial and power-law kernels
(Tables 1 and 2, , ) from Section 4 of
`arXiv:2303.02501v1`:

* `logisticDefect`, `feigenbaumRatio`: the logistic defect $G_K(x) = x - K x (1 - x)$ and the
  Feigenbaum parameter-ratio sequence
  $\Delta K(n - 2) / \Delta K(n - 1) = (K(n - 1) - K(n - 2)) / (K(n) - K(n - 1))$.
* `isAsymptoticPeriodPoint_one_logisticDefect_iff`, `bifurcationMatrix_one_logisticDefect`:
  fixed points $0$ and $1 - 1 / K$ together with the $n = 1$ bifurcation determinant
  $1 - s (K - 1)$ where $s = (h^\alpha / \Gamma(\alpha)) S_{2, 2}$.
* `logisticPeriodTwoBranch`, `isAsymptoticPeriodPoint_two_logisticPeriodTwoBranch`,
  `no_splitPeriodTwo_logisticDefect_of_Icc`, `logisticDefect_bifurcation_one_branch`: explicit
  split period-2 branch above $K_* = 1 + 1 / s$, nonexistence of split period-2 cycles on
  $[1 - 1 / s, 1 + 1 / s]$ ($K \ne 0$), and full instantiation of `bifurcationPoint_eqs` at
  $n = 1$.
* `fallingFactorial_bifurcation_threshold`, `fallingFactorial_bifurcation_one_witness`,
  `fallingFactorial_one_half_threshold_bounds`: exact threshold $K_* = 1 + 2^\alpha / h^\alpha$,
  joint intended-domain witness for `fallingFactorialKernel α`, and Table 1 bound
  $K_{.5}(1) = 1 + \sqrt{2} \in (2.4142135, 2.4142136)$.
* `regular_logistic_bifurcation_points_table1`: regular logistic bifurcation parameters $K_1(1) = 3$
  and $K_1(2) = 1 + \sqrt{6} \in (3.449489, 3.449490)$ linked with
  `Dynamics.isLogisticStablePeriodicAttractor_subthree` and
  `Dynamics.isLogisticStablePeriodicAttractor_periodTwo`.
* `powerLaw_bifurcation_one_witness`, `powerLaw_one_half_bifurcation_table2`: joint
  intended-domain witness for `powerLawKernel α` and Table 2 bound $K_{.5}(1) \in (3.92, 3.94)$.

## Source correspondence

* `BifurcationsCSMar.tex` (, `arXiv:2303.02501v1`):
  - : `logisticDefect`, `generalizedFractionalOrbit_one_one_logisticMap`.
  - : `feigenbaumRatio`, `fallingFactorial_bifurcation_threshold`,
    `fallingFactorial_one_half_threshold_bounds`, `regular_logistic_bifurcation_points_table1`.
  - : `powerLaw_bifurcation_one_witness`,
    `powerLaw_one_half_bifurcation_table2`.

## Formalization Notes

None for the logistic map formulas and certified $n = 1$ thresholds in this module (both
`fallingFactorialKernel` and `powerLawKernel` vanish at nonpositive integers and tend to zero at
infinity for $0 < \alpha < 1$). See `README.md#formalization-notes` for general kernels in
`isDivergentDiffSpace 0`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2303_02501

/-! ### Generalized Fractional Logistic Map and Feigenbaum Ratios -/

/-- Logistic map defect $G_K(x) = x - K x (1 - x)$. -/
def logisticDefect (K : ℝ) : ℝ → ℝ :=
  mapDefect (Dynamics.logisticMap K)

/-- Definitional unfolding of `logisticDefect`. -/
theorem logisticDefect_def (K : ℝ) :
    logisticDefect K = mapDefect (Dynamics.logisticMap K) := by
  rfl

/-- Pointwise evaluation of `logisticDefect`. -/
@[simp, grind =]
theorem logisticDefect_apply (K x : ℝ) :
    logisticDefect K x = x - K * x * (1 - x) := by
  rw [logisticDefect_def, mapDefect_apply, Dynamics.logisticMap_apply]

/-- Derivative of `logisticDefect K` at `x`: $G_K'(x) = 1 - K (1 - 2 x)$. -/
theorem hasDerivAt_logisticDefect (K x : ℝ) :
    HasDerivAt (logisticDefect K) (1 - K * (1 - 2 * x)) x := by
  have heq : logisticDefect K = fun y : ℝ ↦ y - Dynamics.logisticMap K y := by
    ext y
    rw [logisticDefect_apply, Dynamics.logisticMap_apply]
  have hlog : HasDerivAt (Dynamics.logisticMap K) (K * (1 - 2 * x)) x := by
    rw [← Dynamics.deriv_logisticMap K x]
    exact ((Dynamics.contDiff_logisticMap (n := 1) K).differentiable one_ne_zero x).hasDerivAt
  rw [heq]
  exact (hasDerivAt_id x).sub hlog

/-- Exact derivative value `deriv (logisticDefect K) x = 1 - K * (1 - 2 * x)`. -/
theorem deriv_logisticDefect (K x : ℝ) :
    deriv (logisticDefect K) x = 1 - K * (1 - 2 * x) :=
  (hasDerivAt_logisticDefect K x).deriv

/-- Differentiability of `logisticDefect K` at every real point. -/
theorem differentiableAt_logisticDefect (K x : ℝ) :
    DifferentiableAt ℝ (logisticDefect K) x :=
  (hasDerivAt_logisticDefect K x).differentiableAt

/-- Smoothness (`ContDiff ℝ m`) of `logisticDefect K` for every `m`. -/
theorem contDiff_logisticDefect {m : WithTop ℕ∞} (K : ℝ) :
    ContDiff ℝ m (logisticDefect K) := by
  have heq : logisticDefect K = fun x : ℝ ↦ x - Dynamics.logisticMap K x := by
    ext x
    rw [logisticDefect_apply, Dynamics.logisticMap_apply]
  rw [heq]
  exact contDiff_id.sub (Dynamics.contDiff_logisticMap K)

/-- Continuity of `logisticDefect K`. -/
theorem continuous_logisticDefect (K : ℝ) : Continuous (logisticDefect K) :=
  (contDiff_logisticDefect (m := 0) K).continuous

/-- Joint continuity of `(K, x) ↦ logisticDefect K x`. -/
theorem continuousAt_uncurry_logisticDefect (K₀ x₀ : ℝ) :
    ContinuousAt (Function.uncurry logisticDefect) (K₀, x₀) := by
  have heq : Function.uncurry logisticDefect = fun p : ℝ × ℝ ↦ p.2 - p.1 * p.2 * (1 - p.2) := by
    ext p
    exact logisticDefect_apply p.1 p.2
  rw [heq]
  fun_prop

/-- Joint continuity of `(K, y) ↦ deriv (logisticDefect K) y`. -/
theorem continuousAt_uncurry_deriv_logisticDefect (K₀ x₀ : ℝ) :
    ContinuousAt (Function.uncurry fun K y ↦ deriv (logisticDefect K) y) (K₀, x₀) := by
  have heq : (Function.uncurry fun K y ↦ deriv (logisticDefect K) y) =
      fun p : ℝ × ℝ ↦ 1 - p.1 * (1 - 2 * p.2) := by
    ext p
    exact deriv_logisticDefect p.1 p.2
  rw [heq]
  fun_prop

/-- Regular-map reduction of the generalized fractional logistic orbit at $\alpha = 1, h = 1$
and unit step kernel. -/
theorem generalizedFractionalOrbit_one_one_logisticMap (K x₀ : ℝ) (n : ℕ) :
    generalizedFractionalOrbit 1 1 (logisticDefect K)
        (fun m : ℤ ↦ if 0 < m then 1 else 0) x₀ (n + 1) =
      Dynamics.logisticMap K
        (generalizedFractionalOrbit 1 1 (logisticDefect K)
          (fun m : ℤ ↦ if 0 < m then 1 else 0) x₀ n) := by
  simpa [logisticDefect_def] using
    generalizedFractionalOrbit_one_one_unit (Dynamics.logisticMap K) x₀ n

/-- Every zero `x₀` of `G` produces a constant generalized fractional trajectory. -/
theorem generalizedFractionalOrbit_const_of_defect_zero {h α : ℝ} {G : ℝ → ℝ} {U : ℤ → ℝ}
    {x₀ : ℝ} (hx₀ : G x₀ = 0) (n : ℕ) :
    generalizedFractionalOrbit h α G U x₀ n = x₀ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [generalizedFractionalOrbit_eq]
    have hsum : ∑ k ∈ Finset.range n,
        scaledGenerator h α G (generalizedFractionalOrbit h α G U x₀ k) *
          U ((n : ℤ) - (k : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [ih k (Finset.mem_range.mp hk), scaledGenerator_apply, hx₀, mul_zero, zero_div, zero_mul]
    rw [hsum, sub_zero]

/-- Successive bifurcation-interval ratio:
$(K(n - 1) - K(n - 2)) / (K(n) - K(n - 1))$ (intended for $n \ge 2$ with $K(n) \ne K(n - 1)$). -/
noncomputable def feigenbaumRatio (K : ℕ → ℝ) (n : ℕ) : ℝ :=
  (K (n - 1) - K (n - 2)) / (K n - K (n - 1))

/-- Definitional unfolding of `feigenbaumRatio`. -/
theorem feigenbaumRatio_def (K : ℕ → ℝ) (n : ℕ) :
    feigenbaumRatio K n = (K (n - 1) - K (n - 2)) / (K n - K (n - 1)) := by
  rfl

/-- Pointwise evaluation of `feigenbaumRatio`. -/
@[simp, grind =]
theorem feigenbaumRatio_apply (K : ℕ → ℝ) (n : ℕ) :
    feigenbaumRatio K n = (K (n - 1) - K (n - 2)) / (K n - K (n - 1)) := by
  rfl

/-- Explicit index form of `feigenbaumRatio` for $n = m + 2 \ge 2$. -/
theorem feigenbaumRatio_add_two (K : ℕ → ℝ) (m : ℕ) :
    feigenbaumRatio K (m + 2) = (K (m + 1) - K m) / (K (m + 2) - K (m + 1)) := by
  rw [feigenbaumRatio_apply]
  rfl

/-- On an exact geometric cascade $K(n) = K_\infty - c \delta^{-n}$ ($c \ne 0$, $\delta > 0$,
$\delta \ne 1$), `feigenbaumRatio K (m + 2)` equals $\delta$ at every step $m$. -/
theorem feigenbaumRatio_geometric {K_inf c δ : ℝ} (hc : c ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ ≠ 1)
    (m : ℕ) :
    feigenbaumRatio (fun n ↦ K_inf - c * δ ^ (-(n : ℤ))) (m + 2) = δ := by
  rw [feigenbaumRatio_add_two]
  have h1 : (m + 1 : ℕ) = (m : ℤ) + 1 := by omega
  have h2 : (m + 2 : ℕ) = (m : ℤ) + 2 := by omega
  have hpow1 : δ ^ (-((m + 1 : ℕ) : ℤ)) = δ ^ (-(m : ℤ)) * δ⁻¹ := by
    rw [show -((m + 1 : ℕ) : ℤ) = (-(m : ℤ)) + (-1 : ℤ) by omega, zpow_add₀ hδ0.ne', zpow_neg_one]
  have hpow2 : δ ^ (-((m + 2 : ℕ) : ℤ)) = δ ^ (-(m : ℤ)) * (δ⁻¹) ^ 2 := by
    have hm2 : (-2 : ℤ) = -1 + (-1 : ℤ) := by norm_num
    rw [show -((m + 2 : ℕ) : ℤ) = (-(m : ℤ)) + (-2 : ℤ) by omega, zpow_add₀ hδ0.ne',
      hm2, zpow_add₀ hδ0.ne', zpow_neg_one, sq]
  have hnum : K_inf - c * δ ^ (-((m + 1 : ℕ) : ℤ)) - (K_inf - c * δ ^ (-(m : ℤ))) =
      c * δ ^ (-(m : ℤ)) * (1 - δ⁻¹) := by
    rw [hpow1]
    ring
  have hden : K_inf - c * δ ^ (-((m + 2 : ℕ) : ℤ)) - (K_inf - c * δ ^ (-((m + 1 : ℕ) : ℤ))) =
      c * δ ^ (-(m : ℤ)) * δ⁻¹ * (1 - δ⁻¹) := by
    rw [hpow1, hpow2]
    ring
  have hne_fac : 1 - δ⁻¹ ≠ 0 := by
    intro heq
    have : δ⁻¹ = 1 := by linarith
    exact hδ1 (inv_eq_one.mp this)
  have hne_pow : δ ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ hδ0.ne'
  rw [hnum, hden]
  field_simp [hc, hne_pow, hδ0.ne', hne_fac]

/-! ### Period-1 Fixed Points and Period-2 Bifurcation Threshold -/

/-- For `0 < h` and `0 < α`, a sequence `x` is an asymptotic period-1 point of `G` if and only
if `G (x 1) = 0`. -/
theorem isAsymptoticPeriodPoint_one_iff {h α : ℝ} {G : ℝ → ℝ} {U : ℤ → ℝ} {x : ℕ → ℝ}
    (hh : 0 < h) (hα : 0 < α) :
    IsAsymptoticPeriodPoint h α G U 1 x ↔ G (x 1) = 0 := by
  rw [isAsymptoticPeriodPoint_iff, isCycleEqs_iff]
  have hc_pos : 0 < h ^ α / Real.Gamma α :=
    div_pos (Real.rpow_pos_of_pos hh α) (Real.Gamma_pos_of_pos hα)
  have hcyc : ∀ m : ℕ, 1 ≤ m → m < 1 →
      x (m + 1) - x m =
        periodicCycleCoeff U 1 1 * scaledGenerator h α G (x m) +
          ∑ j ∈ Finset.Ico 1 m,
            periodicCycleCoeff U 1 ((j : ℤ) + 1) * scaledGenerator h α G (x (m - j)) +
          ∑ j ∈ Finset.Ico m 1,
            periodicCycleCoeff U 1 ((j : ℤ) + 1) * scaledGenerator h α G (x (m + 1 - j)) := by
    intro m hm1 hm_lt
    omega
  have hsum_eq : ∑ j ∈ Finset.Icc 1 1, scaledGenerator h α G (x j) =
      (h ^ α / Real.Gamma α) * G (x 1) := by
    rw [Finset.Icc_self, Finset.sum_singleton, scaledGenerator_apply]
    ring
  rw [hsum_eq, mul_eq_zero]
  exact ⟨fun ⟨_, hmul⟩ ↦ hmul.resolve_left hc_pos.ne', fun hx ↦ ⟨hcyc, Or.inr hx⟩⟩

/-- For `0 < h`, `0 < α`, and `K ≠ 0`, `x` is an asymptotic period-1 point of `logisticDefect K`
if and only if `x 1 = 0` or `x 1 = 1 - 1 / K`. -/
theorem isAsymptoticPeriodPoint_one_logisticDefect_iff {h α K : ℝ} {U : ℤ → ℝ} {x : ℕ → ℝ}
    (hh : 0 < h) (hα : 0 < α) (hK : K ≠ 0) :
    IsAsymptoticPeriodPoint h α (logisticDefect K) U 1 x ↔ x 1 = 0 ∨ x 1 = 1 - 1 / K := by
  rw [isAsymptoticPeriodPoint_one_iff hh hα, logisticDefect_apply]
  have hfac : x 1 - K * x 1 * (1 - x 1) = x 1 * (K * (x 1 - (1 - 1 / K))) := by
    field_simp [hK]
    ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (h0 | (rfl | hx))
    · exact Or.inl h0
    · exact absurd rfl hK
    · exact Or.inr (sub_eq_zero.mp hx)
  · rintro (h0 | h1)
    · exact Or.inl h0
    · exact Or.inr (Or.inr (sub_eq_zero.mpr h1))

/-- Derivative of `logisticDefect K` at the nontrivial fixed point `1 - 1 / K` is `K - 1`. -/
theorem deriv_logisticDefect_fixed {K : ℝ} (hK : K ≠ 0) :
    deriv (logisticDefect K) (1 - 1 / K) = K - 1 := by
  rw [deriv_logisticDefect]
  field_simp [hK]
  ring

/-- Explicit $n = 1$ bifurcation determinant of `logisticDefect K` at the nontrivial fixed point
`1 - 1 / K`: $\det(A) = 1 - (h^\alpha / \Gamma(\alpha)) S_{2, 2} (K - 1)$. -/
theorem bifurcationMatrix_one_logisticDefect {h α K : ℝ} {U : ℤ → ℝ} (hK : K ≠ 0)
    (hU0 : U 0 = 0) (hU_diff : isDivergentDiffSpace 0 U)
    (hU_lim : Tendsto (fun k : ℕ ↦ U (k : ℤ)) atTop (𝓝 0))
    {x : ℕ → ℝ} (hx : x 1 = 1 - 1 / K) :
    (bifurcationMatrix h α (logisticDefect K) U 1 x).det =
      1 - (h ^ α / Real.Gamma α) * cycleCoeff U 2 1 * (K - 1) := by
  rw [bifurcationMatrix_one_eq_one_sub h α (logisticDefect K) hU_diff hU0 hU_lim x, hx,
    deriv_scaledGenerator_eq (hasDerivAt_logisticDefect K (1 - 1 / K))]
  have hderiv : 1 - K * (1 - 2 * (1 - 1 / K)) = K - 1 := by
    field_simp [hK]
    ring
  rw [hderiv]
  ring

/-- Determinant-vanishing characterization at the nontrivial fixed point `1 - 1 / K`:
$\det(A) = 0 \iff K = 1 + 1 / s$ where $s = (h^\alpha / \Gamma(\alpha)) S_{2, 2} > 0$. -/
theorem bifurcationMatrix_one_logisticDefect_det_zero_iff {h α K : ℝ} {U : ℤ → ℝ}
    (hK : K ≠ 0) (hU0 : U 0 = 0) (hU_diff : isDivergentDiffSpace 0 U)
    (hU_lim : Tendsto (fun k : ℕ ↦ U (k : ℤ)) atTop (𝓝 0))
    (hs : 0 < (h ^ α / Real.Gamma α) * cycleCoeff U 2 1)
    {x : ℕ → ℝ} (hx : x 1 = 1 - 1 / K) :
    (bifurcationMatrix h α (logisticDefect K) U 1 x).det = 0 ↔
      K = 1 + 1 / ((h ^ α / Real.Gamma α) * cycleCoeff U 2 1) := by
  rw [bifurcationMatrix_one_logisticDefect hK hU0 hU_diff hU_lim hx]
  set s : ℝ := (h ^ α / Real.Gamma α) * cycleCoeff U 2 1
  constructor
  · intro hdet
    have heq1 : s * (K - 1) = 1 := by linarith
    have heq2 : K - 1 = 1 / s := (eq_div_iff hs.ne').mpr (by linarith)
    linarith
  · intro hK_eq
    rw [hK_eq]
    field_simp [hs.ne']
    ring

/-! ### Explicit Split Period-2 Branch and General Kernel Bifurcation -/

/-- Explicit asymptotic period-2 branch of `logisticDefect K` above the bifurcation threshold
$K_* = 1 + 1 / s$: alternates between $u - v$ (odd indices) and $u + v$ (even indices), where
$u = (K - 1 + 1 / s) / (2 K)$ and $v = \sqrt{(K - 1)^2 - (1 / s)^2} / (2 K)$. -/
noncomputable def logisticPeriodTwoBranch (K s : ℝ) (j : ℕ) : ℝ :=
  let u := (K - 1 + 1 / s) / (2 * K)
  let v := Real.sqrt ((K - 1) ^ 2 - (1 / s) ^ 2) / (2 * K)
  if j % 2 = 1 then u - v else u + v

/-- Definitional unfolding of `logisticPeriodTwoBranch`. -/
theorem logisticPeriodTwoBranch_def (K s : ℝ) (j : ℕ) :
    logisticPeriodTwoBranch K s j =
      if j % 2 = 1 then
        (K - 1 + 1 / s) / (2 * K) - Real.sqrt ((K - 1) ^ 2 - (1 / s) ^ 2) / (2 * K)
      else
        (K - 1 + 1 / s) / (2 * K) + Real.sqrt ((K - 1) ^ 2 - (1 / s) ^ 2) / (2 * K) := by
  rfl

/-- Evaluation of `logisticPeriodTwoBranch` at `j = 1`. -/
@[simp, grind =]
theorem logisticPeriodTwoBranch_one (K s : ℝ) :
    logisticPeriodTwoBranch K s 1 =
      (K - 1 + 1 / s) / (2 * K) - Real.sqrt ((K - 1) ^ 2 - (1 / s) ^ 2) / (2 * K) := by
  simp [logisticPeriodTwoBranch_def]

/-- Evaluation of `logisticPeriodTwoBranch` at `j = 2`. -/
@[simp, grind =]
theorem logisticPeriodTwoBranch_two (K s : ℝ) :
    logisticPeriodTwoBranch K s 2 =
      (K - 1 + 1 / s) / (2 * K) + Real.sqrt ((K - 1) ^ 2 - (1 / s) ^ 2) / (2 * K) := by
  simp [logisticPeriodTwoBranch_def]

/-- Strict separation `logisticPeriodTwoBranch K s 1 < logisticPeriodTwoBranch K s 2` for
`0 < s` and `1 + 1 / s < K`. -/
theorem logisticPeriodTwoBranch_lt {K s : ℝ} (hs : 0 < s) (hK : 1 + 1 / s < K) :
    logisticPeriodTwoBranch K s 1 < logisticPeriodTwoBranch K s 2 := by
  rw [logisticPeriodTwoBranch_one, logisticPeriodTwoBranch_two]
  have hK_pos : 0 < K := by
    have : 0 < 1 / s := one_div_pos.mpr hs
    linarith
  have hrad_pos : 0 < (K - 1) ^ 2 - (1 / s) ^ 2 := by
    have hfac : (K - 1) ^ 2 - (1 / s) ^ 2 = (K - 1 - 1 / s) * (K - 1 + 1 / s) := by ring
    rw [hfac]
    exact mul_pos (by linarith) (by linarith [one_div_pos.mpr hs])
  have hv_pos : 0 < Real.sqrt ((K - 1) ^ 2 - (1 / s) ^ 2) / (2 * K) :=
    div_pos (Real.sqrt_pos.mpr hrad_pos) (by linarith)
  linarith

/-- In particular, `logisticPeriodTwoBranch K s 2 ≠ logisticPeriodTwoBranch K s 1` for
`0 < s` and `1 + 1 / s < K`. -/
theorem logisticPeriodTwoBranch_ne {K s : ℝ} (hs : 0 < s) (hK : 1 + 1 / s < K) :
    logisticPeriodTwoBranch K s 2 ≠ logisticPeriodTwoBranch K s 1 :=
  (logisticPeriodTwoBranch_lt hs hK).ne'

/-- Exact split asymptotic period-2 solution of `logisticDefect K` for every parameter
$K > 1 + 1 / s$, where $s = (h^\alpha / \Gamma(\alpha)) S_{2, 2} > 0$. -/
theorem isAsymptoticPeriodPoint_two_logisticPeriodTwoBranch {h α K : ℝ} {U : ℤ → ℝ}
    (hU0 : U 0 = 0) (hU_diff : isDivergentDiffSpace 0 U)
    (hU_lim : Tendsto (fun k : ℕ ↦ U (k : ℤ)) atTop (𝓝 0))
    (hs : 0 < (h ^ α / Real.Gamma α) * cycleCoeff U 2 1)
    (hK : 1 + 1 / ((h ^ α / Real.Gamma α) * cycleCoeff U 2 1) < K) :
    let s := (h ^ α / Real.Gamma α) * cycleCoeff U 2 1
    IsAsymptoticPeriodPoint h α (logisticDefect K) U 2 (logisticPeriodTwoBranch K s) := by
  intro s
  have hU_abs : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|) :=
    abs_fwdDiff_summable_of_isDivergentDiffSpace hU_diff
  have hS_sum := sum_cycleCoeff_eq_zero_of_tendsto_zero hU_abs (l := 2) (by norm_num) hU0 hU_lim
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hS_sum
  have hS0 : cycleCoeff U 2 0 = -cycleCoeff U 2 1 := eq_neg_of_add_eq_zero_left hS_sum
  have hs_pos : 0 < s := hs
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hK_pos : 0 < K := by
    have : 0 < 1 / s := one_div_pos.mpr hs_pos
    linarith
  have hK_ne : K ≠ 0 := hK_pos.ne'
  have hrad_nonneg : 0 ≤ (K - 1) ^ 2 - (1 / s) ^ 2 := by
    have hfac : (K - 1) ^ 2 - (1 / s) ^ 2 = (K - 1 - 1 / s) * (K - 1 + 1 / s) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith [one_div_pos.mpr hs_pos])
  set Δ := Real.sqrt ((K - 1) ^ 2 - (1 / s) ^ 2)
  have hΔ_sq : Δ ^ 2 = (K - 1) ^ 2 - (1 / s) ^ 2 := Real.sq_sqrt hrad_nonneg
  set u := (K - 1 + 1 / s) / (2 * K)
  set v := Δ / (2 * K)
  have hy1 : logisticPeriodTwoBranch K s 1 = u - v := logisticPeriodTwoBranch_one K s
  have hy2 : logisticPeriodTwoBranch K s 2 = u + v := logisticPeriodTwoBranch_two K s
  have hΔ_sq' : s ^ 2 * Δ ^ 2 = ((K - 1) * s) ^ 2 - 1 := by
    calc
      s ^ 2 * Δ ^ 2 = s ^ 2 * ((K - 1) ^ 2 - (1 / s) ^ 2) := by rw [hΔ_sq]
      _ = ((K - 1) * s) ^ 2 - 1 := by field_simp [hs_ne]
  have hG_add : logisticDefect K (u - v) + logisticDefect K (u + v) = 0 := by
    rw [logisticDefect_apply, logisticDefect_apply]
    dsimp only [u, v]
    field_simp [hK_ne, hs_ne]
    linear_combination 2 * hΔ_sq'
  have hG_y1 : logisticDefect K (u - v) = -v / s := by
    rw [logisticDefect_apply]
    dsimp only [u, v]
    field_simp [hK_ne, hs_ne]
    linear_combination hΔ_sq'
  have hG_y2 : logisticDefect K (u + v) = v / s := by
    rw [neg_div] at hG_y1
    linarith
  have hstep : (u + v) - (u - v) =
      cycleCoeff U 2 0 * scaledGenerator h α (logisticDefect K) (u - v) +
        cycleCoeff U 2 1 * scaledGenerator h α (logisticDefect K) (u + v) := by
    rw [hS0, scaledGenerator_apply, scaledGenerator_apply, hG_y1, hG_y2]
    have hcoeff : -cycleCoeff U 2 1 * (h ^ α * (-v / s) / Real.Gamma α) +
        cycleCoeff U 2 1 * (h ^ α * (v / s) / Real.Gamma α) =
        2 * v * (((h ^ α / Real.Gamma α) * cycleCoeff U 2 1) / s) := by
      ring
    have hs_div : ((h ^ α / Real.Gamma α) * cycleCoeff U 2 1) / s = 1 := by
      change s / s = 1
      exact div_self hs_ne
    rw [hcoeff, hs_div, mul_one]
    ring
  rw [isAsymptoticPeriodPoint_iff, isCycleEqs_iff]
  constructor
  · intro m hm1 hm2
    obtain rfl : m = 1 := by omega
    have hIco1 : Finset.Ico 1 1 = ∅ := Finset.Ico_self 1
    have hIco2 : Finset.Ico 1 2 = {1} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hIco1, hIco2, Finset.sum_empty, Finset.sum_singleton, add_zero]
    rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num,
      show 1 + 2 - 1 = 2 by norm_num]
    have hS1 : periodicCycleCoeff U 2 1 = cycleCoeff U 2 0 := by
      simpa using periodicCycleCoeff_of_lt U (l := 2) (j := 0) (by norm_num)
    have hS2 : periodicCycleCoeff U 2 2 = cycleCoeff U 2 1 := by
      simpa using periodicCycleCoeff_of_lt U (l := 2) (j := 1) (by norm_num)
    rw [hS1, hS2, hy1, hy2]
    exact hstep
  · have hIcc : Finset.Icc 1 2 = {1, 2} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_pair (by norm_num), scaledGenerator_apply, scaledGenerator_apply,
      hy1, hy2]
    have heq : h ^ α * logisticDefect K (u - v) / Real.Gamma α +
        h ^ α * logisticDefect K (u + v) / Real.Gamma α =
        (h ^ α / Real.Gamma α) * (logisticDefect K (u - v) + logisticDefect K (u + v)) := by ring
    rw [heq, hG_add, mul_zero]

/-- **Nonexistence of split period-2 cycles on $[1 - 1 / s, 1 + 1 / s]$ ($K \ne 0$)**:
when $0 < s = (h^\alpha / \Gamma(\alpha)) S_{2, 2}$ and
$K \in [1 - 1 / s, 1 + 1 / s] \setminus \{0\}$, every asymptotic period-2 point `y` of
`logisticDefect K` collapses (`y 2 = y 1`). -/
theorem no_splitPeriodTwo_logisticDefect_of_Icc {h α K : ℝ} {U : ℤ → ℝ}
    (hh : 0 < h) (hα : 0 < α) (hU0 : U 0 = 0) (hU_diff : isDivergentDiffSpace 0 U)
    (hU_lim : Tendsto (fun k : ℕ ↦ U (k : ℤ)) atTop (𝓝 0))
    (hs : 0 < (h ^ α / Real.Gamma α) * cycleCoeff U 2 1) (hK_ne : K ≠ 0)
    (hK_lo : 1 - 1 / ((h ^ α / Real.Gamma α) * cycleCoeff U 2 1) ≤ K)
    (hK_hi : K ≤ 1 + 1 / ((h ^ α / Real.Gamma α) * cycleCoeff U 2 1))
    {y : ℕ → ℝ} (hy : IsAsymptoticPeriodPoint h α (logisticDefect K) U 2 y) :
    y 2 = y 1 := by
  by_contra hne
  set s : ℝ := (h ^ α / Real.Gamma α) * cycleCoeff U 2 1
  have hU_abs : Summable (fun m : ℕ ↦ |U ((m : ℤ) + 2) - U ((m : ℤ) + 1)|) :=
    abs_fwdDiff_summable_of_isDivergentDiffSpace hU_diff
  have hS_sum := sum_cycleCoeff_eq_zero_of_tendsto_zero hU_abs (l := 2) (by norm_num) hU0 hU_lim
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hS_sum
  have hS0 : cycleCoeff U 2 0 = -cycleCoeff U 2 1 := eq_neg_of_add_eq_zero_left hS_sum
  rw [isAsymptoticPeriodPoint_iff, isCycleEqs_iff] at hy
  have hcyc := hy.1 1 le_rfl (by norm_num)
  have hIco1 : Finset.Ico 1 1 = ∅ := Finset.Ico_self 1
  have hIco2 : Finset.Ico 1 2 = {1} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hIco1, hIco2, Finset.sum_empty, Finset.sum_singleton, add_zero] at hcyc
  rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, show 1 + 2 - 1 = 2 by norm_num] at hcyc
  have hS1 : periodicCycleCoeff U 2 1 = cycleCoeff U 2 0 := by
    simpa using periodicCycleCoeff_of_lt U (l := 2) (j := 0) (by norm_num)
  have hS2 : periodicCycleCoeff U 2 2 = cycleCoeff U 2 1 := by
    simpa using periodicCycleCoeff_of_lt U (l := 2) (j := 1) (by norm_num)
  rw [hS1, hS2, hS0] at hcyc
  have hsum := hy.2
  have hIcc : Finset.Icc 1 2 = {1, 2} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_pair (by norm_num), scaledGenerator_apply, scaledGenerator_apply] at hsum
  have hc_pos : 0 < h ^ α / Real.Gamma α :=
    div_pos (Real.rpow_pos_of_pos hh α) (Real.Gamma_pos_of_pos hα)
  have hG_add_mul :
      (h ^ α / Real.Gamma α) * (logisticDefect K (y 1) + logisticDefect K (y 2)) = 0 := by
    rw [← hsum]
    ring
  have hG_add : logisticDefect K (y 1) + logisticDefect K (y 2) = 0 :=
    (mul_eq_zero.mp hG_add_mul).resolve_left hc_pos.ne'
  have hG2_eq : logisticDefect K (y 2) = -logisticDefect K (y 1) := by linarith
  have hdiff_eq : y 2 - y 1 = -2 * s * logisticDefect K (y 1) := by
    rw [scaledGenerator_apply, scaledGenerator_apply, hG2_eq] at hcyc
    have hrhs : -cycleCoeff U 2 1 * (h ^ α * logisticDefect K (y 1) / Real.Gamma α) +
        cycleCoeff U 2 1 * (h ^ α * (-logisticDefect K (y 1)) / Real.Gamma α) =
        -2 * s * logisticDefect K (y 1) := by
      dsimp only [s]; ring
    linarith
  let u := (y 1 + y 2) / 2
  let v := (y 2 - y 1) / 2
  have hv_ne : v ≠ 0 := by
    dsimp only [v]
    intro hv0
    exact hne (by linarith)
  have hy1_uv : y 1 = u - v := by dsimp only [u, v]; ring
  have hy2_uv : y 2 = u + v := by dsimp only [u, v]; ring
  have hG_sub_1 : logisticDefect K (y 2) - logisticDefect K (y 1) =
      2 * v * (1 - K + 2 * K * u) := by
    rw [hy1_uv, hy2_uv, logisticDefect_apply, logisticDefect_apply]
    ring
  have hG_sub_2 : logisticDefect K (y 2) - logisticDefect K (y 1) = 2 * v * (1 / s) := by
    have : 2 * v = -2 * s * logisticDefect K (y 1) := by
      dsimp only [v]; linarith
    have h1 : logisticDefect K (y 1) = -v / s := by
      field_simp [hs.ne']
      linarith
    rw [hG2_eq, h1]
    field_simp [hs.ne']
    ring
  have hu_eq : 1 - K + 2 * K * u = 1 / s := by
    have hmul : 2 * v * (1 - K + 2 * K * u) = 2 * v * (1 / s) := hG_sub_1.symm.trans hG_sub_2
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hv_ne) hmul
  have hG_add_uv : 2 * (1 - K) * u + 2 * K * (u ^ 2 + v ^ 2) = 0 := by
    rw [hy1_uv, hy2_uv, logisticDefect_apply, logisticDefect_apply] at hG_add
    linarith
  have h2Ku : 2 * K * u = K - 1 + 1 / s := by linarith
  have hv_sq : 4 * K ^ 2 * v ^ 2 = (K - 1) ^ 2 - (1 / s) ^ 2 := by
    nlinarith [hG_add_uv, h2Ku]
  have hv_sq_pos : 0 < 4 * K ^ 2 * v ^ 2 := by positivity
  have hle0 : (K - 1) ^ 2 - (1 / s) ^ 2 ≤ 0 := by
    have hfac : (K - 1) ^ 2 - (1 / s) ^ 2 = (K - 1 - 1 / s) * (K - 1 + 1 / s) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- **Full $n = 1$ period-doubling bifurcation witness for `logisticDefect`**: for any
`0 < h`, `0 < α`, and kernel `U` with `U 0 = 0`, `U ∈ \mathbb{D}^0(\mathbb{N}_1)`,
`U k → 0`, and $s = (h^\alpha / \Gamma(\alpha)) S_{2, 2} > 0$, the split branch
`(K_seq m, y_seq m)` with $K_m = (1 + 1 / s) + 1 / (m + 1)$ satisfies all hypotheses of
`bifurcationPoint_eqs` at $n = 1$ and converges to $(K_*, x_*) = (1 + 1 / s, 1 - 1 / K_*)$,
where $\det(A) = 0$. -/
theorem logisticDefect_bifurcation_one_branch {h α : ℝ} {U : ℤ → ℝ}
    (hU0 : U 0 = 0) (hU_diff : isDivergentDiffSpace 0 U)
    (hU_lim : Tendsto (fun k : ℕ ↦ U (k : ℤ)) atTop (𝓝 0))
    (hs : 0 < (h ^ α / Real.Gamma α) * cycleCoeff U 2 1) :
    let s := (h ^ α / Real.Gamma α) * cycleCoeff U 2 1
    let K_star := 1 + 1 / s
    let x_star := 1 - 1 / K_star
    let K_seq : ℕ → ℝ := fun m ↦ K_star + 1 / ((m : ℝ) + 1)
    let y_seq : ℕ → ℕ → ℝ := fun m ↦ logisticPeriodTwoBranch (K_seq m) s
    Tendsto K_seq atTop (𝓝 K_star) ∧
      (∀ m : ℕ, IsAsymptoticPeriodPoint h α (logisticDefect (K_seq m)) U 2 (y_seq m)) ∧
      (∀ m : ℕ, y_seq m 2 ≠ y_seq m 1) ∧
      Tendsto (fun m ↦ y_seq m 1) atTop (𝓝 x_star) ∧
      Tendsto (fun m ↦ y_seq m 2) atTop (𝓝 x_star) ∧
      IsAsymptoticPeriodPoint h α (logisticDefect K_star) U 1 (fun _ ↦ x_star) ∧
      (bifurcationMatrix h α (logisticDefect K_star) U 1 (fun _ ↦ x_star)).det = 0 := by
  intro s K_star x_star K_seq y_seq
  have h1_s_pos : 0 < 1 / s := one_div_pos.mpr hs
  have hK_star_gt1 : 1 < K_star := by dsimp only [K_star]; linarith
  have hK_star_ne : K_star ≠ 0 := (zero_lt_one.trans hK_star_gt1).ne'
  have hK_seq_gt : ∀ m : ℕ, K_star < K_seq m := fun m ↦ by
    dsimp only [K_seq]
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hK_tend : Tendsto K_seq atTop (𝓝 K_star) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [K_seq] using tendsto_const_nhds.add hinv
  have hy_per : ∀ m : ℕ,
      IsAsymptoticPeriodPoint h α (logisticDefect (K_seq m)) U 2 (y_seq m) := fun m ↦
    isAsymptoticPeriodPoint_two_logisticPeriodTwoBranch hU0 hU_diff hU_lim hs (hK_seq_gt m)
  have hy_split : ∀ m : ℕ, y_seq m 2 ≠ y_seq m 1 := fun m ↦
    logisticPeriodTwoBranch_ne hs (hK_seq_gt m)
  have hu_tend : Tendsto (fun m : ℕ ↦ (K_seq m - 1 + 1 / s) / (2 * K_seq m)) atTop (𝓝 x_star) := by
    have hlim_val : (K_star - 1 + 1 / s) / (2 * K_star) = x_star := by
      dsimp only [K_star, x_star]
      field_simp [hs.ne', hK_star_ne]
      ring
    rw [← hlim_val]
    refine ((hK_tend.sub_const 1).add_const (1 / s)).div (tendsto_const_nhds.mul hK_tend) ?_
    exact mul_ne_zero two_ne_zero hK_star_ne
  have hv_tend :
      Tendsto (fun m : ℕ ↦ Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s) ^ 2) / (2 * K_seq m))
        atTop (𝓝 0) := by
    have hrad0 : (K_star - 1) ^ 2 - (1 / s) ^ 2 = 0 := by
      dsimp only [K_star]
      ring
    have hsqrt_tend :
        Tendsto (fun m : ℕ ↦ Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s) ^ 2)) atTop (𝓝 0) := by
      have h0 : Real.sqrt ((K_star - 1) ^ 2 - (1 / s) ^ 2) = 0 := by
        rw [hrad0, Real.sqrt_zero]
      rw [← h0]
      exact (((hK_tend.sub_const 1).pow 2).sub_const ((1 / s) ^ 2)).sqrt
    have hdiv :
        Tendsto (fun m : ℕ ↦ Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s) ^ 2) / (2 * K_seq m))
          atTop (𝓝 (0 / (2 * K_star))) :=
      hsqrt_tend.div (tendsto_const_nhds.mul hK_tend) (mul_ne_zero two_ne_zero hK_star_ne)
    rwa [zero_div] at hdiv
  have hy1_tend : Tendsto (fun m ↦ y_seq m 1) atTop (𝓝 x_star) := by
    have heq : (fun m ↦ y_seq m 1) =
        fun m ↦ (K_seq m - 1 + 1 / s) / (2 * K_seq m) -
          Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s) ^ 2) / (2 * K_seq m) := by
      ext m
      exact logisticPeriodTwoBranch_one (K_seq m) s
    rw [heq]
    simpa using hu_tend.sub hv_tend
  have hy2_tend : Tendsto (fun m ↦ y_seq m 2) atTop (𝓝 x_star) := by
    have heq : (fun m ↦ y_seq m 2) =
        fun m ↦ (K_seq m - 1 + 1 / s) / (2 * K_seq m) +
          Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s) ^ 2) / (2 * K_seq m) := by
      ext m
      exact logisticPeriodTwoBranch_two (K_seq m) s
    rw [heq]
    simpa using hu_tend.add hv_tend
  have hbif := bifurcationPoint_eqs (n := 1) le_rfl hU0 hU_diff hU_lim hK_tend
    (fun _ _ ↦ continuousAt_uncurry_logisticDefect K_star x_star)
    ⟨1, zero_lt_one, fun K _ _ _ y _ ↦ differentiableAt_logisticDefect K y⟩
    (fun _ _ ↦ continuousAt_uncurry_deriv_logisticDefect K_star x_star)
    (fun m ↦ by simpa using hy_per m)
    (fun m ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, by simpa using hy_split m⟩)
    (fun j hj ↦ by
      have hj1 : j = 1 := by rw [Finset.mem_Icc] at hj; norm_num at hj; omega
      subst hj1; exact hy1_tend)
    (fun j hj ↦ by
      have hj1 : j = 1 := by rw [Finset.mem_Icc] at hj; norm_num at hj; omega
      subst hj1; simpa using hy2_tend)
  have hper1 : IsAsymptoticPeriodPoint h α (logisticDefect K_star) U 1 (fun _ ↦ x_star) := by
    simpa using hbif.1
  have hdet0 : (bifurcationMatrix h α (logisticDefect K_star) U 1 (fun _ ↦ x_star)).det = 0 := by
    simpa using hbif.2
  exact ⟨hK_tend, hy_per, hy_split, hy1_tend, hy2_tend, hper1, hdet0⟩

/-! ### Specializations to Fractional Difference, Regular, and Fractional Logistic Maps -/

/-- Exact $n = 1$ bifurcation threshold for the Caputo fractional difference logistic map
(`fallingFactorialKernel α`, $0 < \alpha < 1$, $h > 0$):
$K_* = 1 + 2^\alpha / h^\alpha$. -/
theorem fallingFactorial_bifurcation_threshold {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) :
    1 + 1 / ((h ^ α / Real.Gamma α) * cycleCoeff (fallingFactorialKernel α) 2 1) =
      1 + (2 : ℝ) ^ α / h ^ α := by
  rw [cycleCoeff_fallingFactorialKernel_two_one hα0 hα1]
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hh_pow : h ^ α ≠ 0 := (Real.rpow_pos_of_pos hh α).ne'
  have h2_eq : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg zero_le_two α
  rw [h2_eq]
  field_simp [hΓ, hh_pow]

/-- Joint intended-domain witness for `bifurcationPoint_eqs` on `fallingFactorialKernel α`
($0 < \alpha < 1$, $h > 0$) and `logisticDefect` at $K_* = 1 + 2^\alpha / h^\alpha$. -/
theorem fallingFactorial_bifurcation_one_witness {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) :
    let s := (h ^ α / Real.Gamma α) * cycleCoeff (fallingFactorialKernel α) 2 1
    let K_star := 1 + (2 : ℝ) ^ α / h ^ α
    let x_star := 1 - 1 / K_star
    let K_seq : ℕ → ℝ := fun m ↦ K_star + 1 / ((m : ℝ) + 1)
    let y_seq : ℕ → ℕ → ℝ := fun m ↦ logisticPeriodTwoBranch (K_seq m) s
    Tendsto K_seq atTop (𝓝 K_star) ∧
      (∀ m : ℕ, IsAsymptoticPeriodPoint h α (logisticDefect (K_seq m))
        (fallingFactorialKernel α) 2 (y_seq m)) ∧
      (∀ m : ℕ, y_seq m 2 ≠ y_seq m 1) ∧
      Tendsto (fun m ↦ y_seq m 1) atTop (𝓝 x_star) ∧
      Tendsto (fun m ↦ y_seq m 2) atTop (𝓝 x_star) ∧
      IsAsymptoticPeriodPoint h α (logisticDefect K_star)
        (fallingFactorialKernel α) 1 (fun _ ↦ x_star) ∧
      (bifurcationMatrix h α (logisticDefect K_star)
        (fallingFactorialKernel α) 1 (fun _ ↦ x_star)).det = 0 := by
  intro s K_star x_star K_seq y_seq
  have hs_pos : 0 < s := mul_pos (div_pos (Real.rpow_pos_of_pos hh α) (Real.Gamma_pos_of_pos hα0))
    (cycleCoeff_fallingFactorialKernel_two_one_pos hα0 hα1)
  have hthresh : 1 + 1 / s = K_star := fallingFactorial_bifurcation_threshold hh hα0 hα1
  have hgen := logisticDefect_bifurcation_one_branch
    (fallingFactorialKernel_of_nonpos le_rfl)
    (fallingFactorialKernel_mem_divergentDiffSpace hα0 hα1)
    (tendsto_fallingFactorialKernel_zero hα0 hα1) hs_pos
  dsimp only at hgen
  rw [hthresh] at hgen
  exact hgen

/-- **Table 1 half-order fractional difference threshold** (, $n = 1$ entry
$K_{.5}(1) = 2.41421356$): at $\alpha = 1 / 2$ and $h = 1$, $K_* = 1 + \sqrt{2} \in
(2.4142135, 2.4142136)$. -/
theorem fallingFactorial_one_half_threshold_bounds :
    let K_star :=
      1 + 1 / (((1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
        cycleCoeff (fallingFactorialKernel (1 / 2)) 2 1)
    K_star = 1 + Real.sqrt 2 ∧ K_star ∈ Set.Ioo (2.4142135 : ℝ) 2.4142136 := by
  intro K_star
  have hK : K_star = 1 + Real.sqrt 2 := by
    dsimp only [K_star]
    rw [fallingFactorial_bifurcation_threshold zero_lt_one (by norm_num) (by norm_num),
      Real.one_rpow, div_one, Real.sqrt_eq_rpow]
  have hlo : (1.4142135 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < (1.4142136 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨hK, ?_⟩
  rw [hK, Set.mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- **Regular logistic bifurcation parameters in Table 1** (, $n = 1, 2$):
$K_1(1) = 3$ and $K_1(2) = 1 + \sqrt{6} \in (3.449489, 3.449490)$ bound the period-1 and
period-2 attractor regimes (`Dynamics.isLogisticStablePeriodicAttractor_subthree` on $[0, 3]$ and
`Dynamics.isLogisticStablePeriodicAttractor_periodTwo` on $(3, 1 + \sqrt{6})$), and satisfy the
exact flip-multiplier equations $L_3'(1 - 1/3) = -1$ and $(L_{1+\sqrt{6}}^{[2]})'(q_-) = -1$. -/
theorem regular_logistic_bifurcation_points_table1 :
    (∀ r ∈ Set.Icc (0 : ℝ) 3,
      Dynamics.IsLogisticStablePeriodicAttractor r {Dynamics.logisticSubthreeFixedPt r}) ∧
    (∀ r ∈ Set.Ioo (3 : ℝ) (1 + Real.sqrt 6),
      let Δ := Real.sqrt ((r + 1) * (r - 3))
      let qm := (r + 1 - Δ) / (2 * r)
      let qp := (r + 1 + Δ) / (2 * r)
      Function.minimalPeriod (Dynamics.logisticMap r) qm = 2 ∧
        Dynamics.IsLogisticStablePeriodicAttractor r {qm, qp}) ∧
    deriv (Dynamics.logisticMap 3) (1 - 1 / 3) = -1 ∧
    1 + Real.sqrt 6 ∈ Set.Ioo (3.449489 : ℝ) 3.449490 ∧
    (let K₂ := 1 + Real.sqrt 6
     let qm := (K₂ + 1 - Real.sqrt ((K₂ + 1) * (K₂ - 3))) / (2 * K₂)
     deriv ((Dynamics.logisticMap K₂)^[2]) qm = -1) := by
  refine ⟨fun r hr ↦ Dynamics.isLogisticStablePeriodicAttractor_subthree hr.1 hr.2,
    fun r hr ↦ Dynamics.isLogisticStablePeriodicAttractor_periodTwo hr.1 hr.2, ?_, ?_, ?_⟩
  · rw [Dynamics.deriv_logisticMap]
    norm_num
  · have hlo : (2.449489 : ℝ) < Real.sqrt 6 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hhi : Real.sqrt 6 < (2.449490 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact ⟨by linarith, by linarith⟩
  · intro K₂ qm
    set qp := (K₂ + 1 + Real.sqrt ((K₂ + 1) * (K₂ - 3))) / (2 * K₂)
    have hK2_gt3 : (3 : ℝ) < K₂ := by
      dsimp only [K₂]
      have h2 : (2 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hK2_ne : K₂ ≠ 0 := (by linarith : 0 < K₂).ne'
    have hrad_nonneg : 0 ≤ (K₂ + 1) * (K₂ - 3) := mul_nonneg (by linarith) (by linarith)
    have hΔ_sq : Real.sqrt ((K₂ + 1) * (K₂ - 3)) ^ 2 = (K₂ + 1) * (K₂ - 3) :=
      Real.sq_sqrt hrad_nonneg
    have hfqm : Dynamics.logisticMap K₂ qm = qp := by
      rw [Dynamics.logisticMap_apply]
      dsimp only [qm, qp]
      field_simp [hK2_ne]
      nlinarith [hΔ_sq]
    have hd2 : HasDerivAt ((Dynamics.logisticMap K₂)^[2])
        (deriv (Dynamics.logisticMap K₂) (Dynamics.logisticMap K₂ qm) *
          deriv (Dynamics.logisticMap K₂) qm) qm := by
      have hfun : (Dynamics.logisticMap K₂)^[2] =
          Dynamics.logisticMap K₂ ∘ Dynamics.logisticMap K₂ := rfl
      rw [hfun]
      exact (((Dynamics.contDiff_logisticMap (n := 1) K₂).differentiable one_ne_zero
        (Dynamics.logisticMap K₂ qm)).hasDerivAt).comp qm
        (((Dynamics.contDiff_logisticMap (n := 1) K₂).differentiable one_ne_zero qm).hasDerivAt)
    rw [hd2.deriv, hfqm, Dynamics.deriv_logisticMap, Dynamics.deriv_logisticMap]
    have hmul_eq : K₂ * (1 - 2 * qp) * (K₂ * (1 - 2 * qm)) = 4 + 2 * K₂ - K₂ ^ 2 := by
      dsimp only [qm, qp]
      field_simp [hK2_ne]
      nlinarith [hΔ_sq]
    rw [hmul_eq]
    have h6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    dsimp only [K₂]
    nlinarith [h6_sq]

/-- Joint intended-domain witness for `bifurcationPoint_eqs` on `powerLawKernel α`
($0 < \alpha < 1$, $h > 0$) and `logisticDefect` at
$K_* = 1 + \Gamma(\alpha) / (h^\alpha S_{2, 2}^{\mathrm{pow}}(\alpha))$. -/
theorem powerLaw_bifurcation_one_witness {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1) :
    let s := (h ^ α / Real.Gamma α) * cycleCoeff (powerLawKernel α) 2 1
    let K_star := 1 + 1 / s
    let x_star := 1 - 1 / K_star
    let K_seq : ℕ → ℝ := fun m ↦ K_star + 1 / ((m : ℝ) + 1)
    let y_seq : ℕ → ℕ → ℝ := fun m ↦ logisticPeriodTwoBranch (K_seq m) s
    Tendsto K_seq atTop (𝓝 K_star) ∧
      (∀ m : ℕ, IsAsymptoticPeriodPoint h α (logisticDefect (K_seq m))
        (powerLawKernel α) 2 (y_seq m)) ∧
      (∀ m : ℕ, y_seq m 2 ≠ y_seq m 1) ∧
      Tendsto (fun m ↦ y_seq m 1) atTop (𝓝 x_star) ∧
      Tendsto (fun m ↦ y_seq m 2) atTop (𝓝 x_star) ∧
      IsAsymptoticPeriodPoint h α (logisticDefect K_star) (powerLawKernel α) 1 (fun _ ↦ x_star) ∧
      (bifurcationMatrix h α (logisticDefect K_star)
        (powerLawKernel α) 1 (fun _ ↦ x_star)).det = 0 := by
  intro s
  have hs_pos : 0 < s := mul_pos (div_pos (Real.rpow_pos_of_pos hh α) (Real.Gamma_pos_of_pos hα0))
    (cycleCoeff_powerLawKernel_two_one_pos hα0 hα1)
  exact logisticDefect_bifurcation_one_branch (powerLawKernel_of_nonpos le_rfl)
    (powerLawKernel_mem_divergentDiffSpace hα0 hα1) (tendsto_powerLawKernel_zero hα1) hs_pos

/-- **Table 2 half-order fractional logistic threshold** (, $n = 1$ entry
$K_{.5}(1) = 3.93016668194129$): at $\alpha = 1 / 2, h = 1$, the bifurcation parameter satisfies
$K_* = 1 + \Gamma(1 / 2) / S_{2, 2}^{\mathrm{pow}}(1 / 2) \in (3.92, 3.94)$, with a full split
period-2 branch witnessing `bifurcationPoint_eqs`. -/
theorem powerLaw_one_half_bifurcation_table2 :
    let K_star := 1 + Real.Gamma (1 / 2) / cycleCoeff (powerLawKernel (1 / 2)) 2 1
    let x_star := 1 - 1 / K_star
    K_star ∈ Set.Ioo (3.92 : ℝ) 3.94 ∧
      IsAsymptoticPeriodPoint 1 (1 / 2) (logisticDefect K_star)
        (powerLawKernel (1 / 2)) 1 (fun _ ↦ x_star) ∧
      (bifurcationMatrix 1 (1 / 2) (logisticDefect K_star)
        (powerLawKernel (1 / 2)) 1 (fun _ ↦ x_star)).det = 0 := by
  intro K_star x_star
  have hw := powerLaw_bifurcation_one_witness (h := 1) (α := 1 / 2) zero_lt_one
    (by norm_num) (by norm_num)
  have hthresh : 1 + 1 / (((1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
      cycleCoeff (powerLawKernel (1 / 2)) 2 1) = K_star := by
    dsimp only [K_star]
    rw [Real.one_rpow]
    have hΓ : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hS : cycleCoeff (powerLawKernel (1 / 2)) 2 1 ≠ 0 :=
      (cycleCoeff_powerLawKernel_two_one_pos (by norm_num) (by norm_num)).ne'
    field_simp [hΓ, hS]
  dsimp only at hw
  rw [hthresh] at hw
  exact ⟨powerLaw_one_half_bifurcation_param_bounds, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩

/-- **Counterexample to  /  without $\lim_{n \to \infty} U(n) = 0$**:
for $h = 1, \alpha = 1 / 2$, the kernel $U = \mathrm{shiftedPowerLawKernel}(1 / 2)$ vanishes for
$n \le 0$ and lies in $\mathbb{D}^0(\mathbb{N}_1)$, and the logistic family `logisticDefect K`
possesses an explicit split asymptotic period-2 branch `(K_seq, y_seq)` converging to the fixed
point `(K_star, x_star)`, yet `(bifurcationMatrix 1 (1 / 2) (logisticDefect K_star) U 1
(fun _ ↦ x_star)).det ≠ 0`. -/
theorem shiftedPowerLaw_bifurcation_counterexample :
    let U := shiftedPowerLawKernel (1 / 2)
    let S2 := cycleCoeff (powerLawKernel (1 / 2)) 2 1
    let s_eff := (2 * S2 + 1) / (2 * Real.Gamma (1 / 2))
    let K_star := 1 + 1 / s_eff
    let x_star := 1 - 1 / K_star
    let K_seq : ℕ → ℝ := fun m ↦ K_star + 1 / ((m : ℝ) + 1)
    let y_seq : ℕ → ℕ → ℝ := fun m ↦ logisticPeriodTwoBranch (K_seq m) s_eff
    U 0 = 0 ∧
      isDivergentDiffSpace 0 U ∧
      Tendsto K_seq atTop (𝓝 K_star) ∧
      (∀ m : ℕ, IsAsymptoticPeriodPoint 1 (1 / 2) (logisticDefect (K_seq m)) U 2 (y_seq m)) ∧
      (∀ m : ℕ, y_seq m 2 ≠ y_seq m 1) ∧
      Tendsto (fun m ↦ y_seq m 1) atTop (𝓝 x_star) ∧
      Tendsto (fun m ↦ y_seq m 2) atTop (𝓝 x_star) ∧
      IsAsymptoticPeriodPoint 1 (1 / 2) (logisticDefect K_star) U 1 (fun _ ↦ x_star) ∧
      (bifurcationMatrix 1 (1 / 2) (logisticDefect K_star) U 1 (fun _ ↦ x_star)).det ≠ 0 := by
  intro U S2 s_eff K_star x_star K_seq y_seq
  have hS2_pos : 0 < S2 := cycleCoeff_powerLawKernel_two_one_pos (by norm_num) (by norm_num)
  have hΓ_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ_ne : Real.Gamma (1 / 2) ≠ 0 := hΓ_pos.ne'
  have hs_eff_pos : 0 < s_eff := div_pos (by linarith) (by linarith)
  have hs_eff_ne : s_eff ≠ 0 := hs_eff_pos.ne'
  have hK_star_gt1 : 1 < K_star := by
    dsimp only [K_star]
    linarith [one_div_pos.mpr hs_eff_pos]
  have hK_star_ne : K_star ≠ 0 := (zero_lt_one.trans hK_star_gt1).ne'
  have hU_S2 : cycleCoeff U 2 1 = S2 := by
    dsimp only [U, S2]
    rw [cycleCoeff_def, cycleCoeff_def]
    refine tsum_congr fun k ↦ ?_
    rw [shiftedPowerLawKernel_of_pos (by omega), shiftedPowerLawKernel_of_pos (by omega),
      powerLawKernel_of_pos (by omega), powerLawKernel_of_pos (by omega)]
    ring
  have hU_S1 : cycleCoeff U 2 0 = -(S2 + 1) := by
    have hsum := sum_cycleCoeff_shiftedPowerLawKernel_eq_neg_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : 0 < 2)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
    change cycleCoeff U 2 0 + cycleCoeff U 2 1 = -1 at hsum
    rw [hU_S2] at hsum
    linarith
  have hK_seq_gt : ∀ m : ℕ, K_star < K_seq m := fun m ↦ by
    dsimp only [K_seq]
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hK_tend : Tendsto K_seq atTop (𝓝 K_star) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [K_seq] using tendsto_const_nhds.add hinv
  have hy_per : ∀ m : ℕ,
      IsAsymptoticPeriodPoint 1 (1 / 2) (logisticDefect (K_seq m)) U 2 (y_seq m) := by
    intro m
    set K := K_seq m
    have hK_gt : K_star < K := hK_seq_gt m
    have hK_pos : 0 < K := lt_trans (by linarith) hK_gt
    have hK_ne : K ≠ 0 := hK_pos.ne'
    have hrad_nonneg : 0 ≤ (K - 1) ^ 2 - (1 / s_eff) ^ 2 := by
      have hfac : (K - 1) ^ 2 - (1 / s_eff) ^ 2 = (K - 1 - 1 / s_eff) * (K - 1 + 1 / s_eff) := by
        ring
      rw [hfac]
      exact mul_nonneg (by dsimp only [K_star] at hK_gt; linarith)
        (by dsimp only [K_star] at hK_gt; linarith [one_div_pos.mpr hs_eff_pos])
    set Δ := Real.sqrt ((K - 1) ^ 2 - (1 / s_eff) ^ 2)
    have hΔ_sq : Δ ^ 2 = (K - 1) ^ 2 - (1 / s_eff) ^ 2 := Real.sq_sqrt hrad_nonneg
    set u := (K - 1 + 1 / s_eff) / (2 * K)
    set v := Δ / (2 * K)
    have hy1 : y_seq m 1 = u - v := logisticPeriodTwoBranch_one K s_eff
    have hy2 : y_seq m 2 = u + v := logisticPeriodTwoBranch_two K s_eff
    have hΔ_sq' : s_eff ^ 2 * Δ ^ 2 = ((K - 1) * s_eff) ^ 2 - 1 := by
      calc
        s_eff ^ 2 * Δ ^ 2 = s_eff ^ 2 * ((K - 1) ^ 2 - (1 / s_eff) ^ 2) := by rw [hΔ_sq]
        _ = ((K - 1) * s_eff) ^ 2 - 1 := by field_simp [hs_eff_ne]
    have hG_add : logisticDefect K (u - v) + logisticDefect K (u + v) = 0 := by
      rw [logisticDefect_apply, logisticDefect_apply]
      dsimp only [u, v]
      field_simp [hK_ne, hs_eff_ne]
      linear_combination 2 * hΔ_sq'
    have hG_y1 : logisticDefect K (u - v) = -v / s_eff := by
      rw [logisticDefect_apply]
      dsimp only [u, v]
      field_simp [hK_ne, hs_eff_ne]
      linear_combination hΔ_sq'
    have hG_y2 : logisticDefect K (u + v) = v / s_eff := by
      rw [neg_div] at hG_y1
      linarith
    rw [isAsymptoticPeriodPoint_iff, isCycleEqs_iff]
    constructor
    · intro q hq1 hq2
      obtain rfl : q = 1 := by omega
      have hIco1 : Finset.Ico 1 1 = ∅ := Finset.Ico_self 1
      have hIco2 : Finset.Ico 1 2 = {1} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hIco1, hIco2, Finset.sum_empty, Finset.sum_singleton, add_zero]
      rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, show 1 + 2 - 1 = 2 by norm_num]
      have hS1 : periodicCycleCoeff U 2 1 = cycleCoeff U 2 0 := by
        simpa using periodicCycleCoeff_of_lt U (l := 2) (j := 0) (by norm_num)
      have hS2 : periodicCycleCoeff U 2 2 = cycleCoeff U 2 1 := by
        simpa using periodicCycleCoeff_of_lt U (l := 2) (j := 1) (by norm_num)
      rw [hS1, hS2, hy1, hy2, hU_S1, hU_S2, scaledGenerator_apply, scaledGenerator_apply,
        hG_y1, hG_y2]
      dsimp only [s_eff]
      have h2S_ne : 2 * S2 + 1 ≠ 0 := by linarith
      field_simp [hΓ_ne, h2S_ne]
      ring
    · have hIcc : Finset.Icc 1 2 = {1, 2} := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIcc, Finset.sum_pair (by norm_num), scaledGenerator_apply, scaledGenerator_apply,
        hy1, hy2]
      have heq : (1 : ℝ) ^ (1 / 2 : ℝ) * logisticDefect K (u - v) / Real.Gamma (1 / 2) +
          (1 : ℝ) ^ (1 / 2 : ℝ) * logisticDefect K (u + v) / Real.Gamma (1 / 2) =
          ((1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
            (logisticDefect K (u - v) + logisticDefect K (u + v)) := by ring
      rw [heq, hG_add, mul_zero]
  have hy_split : ∀ m : ℕ, y_seq m 2 ≠ y_seq m 1 := fun m ↦
    logisticPeriodTwoBranch_ne hs_eff_pos (hK_seq_gt m)
  have hu_tend :
      Tendsto (fun m : ℕ ↦ (K_seq m - 1 + 1 / s_eff) / (2 * K_seq m)) atTop (𝓝 x_star) := by
    have hlim_val : (K_star - 1 + 1 / s_eff) / (2 * K_star) = x_star := by
      dsimp only [K_star, x_star]
      field_simp [hs_eff_ne, hK_star_ne]
      ring
    rw [← hlim_val]
    refine ((hK_tend.sub_const 1).add_const (1 / s_eff)).div (tendsto_const_nhds.mul hK_tend) ?_
    exact mul_ne_zero two_ne_zero hK_star_ne
  have hv_tend :
      Tendsto (fun m : ℕ ↦ Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s_eff) ^ 2) / (2 * K_seq m))
        atTop (𝓝 0) := by
    have hrad0 : (K_star - 1) ^ 2 - (1 / s_eff) ^ 2 = 0 := by
      dsimp only [K_star]; ring
    have hsqrt_tend :
        Tendsto (fun m : ℕ ↦ Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s_eff) ^ 2)) atTop (𝓝 0) := by
      have h0 : Real.sqrt ((K_star - 1) ^ 2 - (1 / s_eff) ^ 2) = 0 := by
        rw [hrad0, Real.sqrt_zero]
      rw [← h0]
      exact (((hK_tend.sub_const 1).pow 2).sub_const ((1 / s_eff) ^ 2)).sqrt
    have hdiv :
        Tendsto (fun m : ℕ ↦ Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s_eff) ^ 2) / (2 * K_seq m))
          atTop (𝓝 (0 / (2 * K_star))) :=
      hsqrt_tend.div (tendsto_const_nhds.mul hK_tend) (mul_ne_zero two_ne_zero hK_star_ne)
    rwa [zero_div] at hdiv
  have hy1_tend : Tendsto (fun m ↦ y_seq m 1) atTop (𝓝 x_star) := by
    have heq : (fun m ↦ y_seq m 1) =
        fun m ↦ (K_seq m - 1 + 1 / s_eff) / (2 * K_seq m) -
          Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s_eff) ^ 2) / (2 * K_seq m) := by
      ext m; exact logisticPeriodTwoBranch_one (K_seq m) s_eff
    rw [heq]
    simpa using hu_tend.sub hv_tend
  have hy2_tend : Tendsto (fun m ↦ y_seq m 2) atTop (𝓝 x_star) := by
    have heq : (fun m ↦ y_seq m 2) =
        fun m ↦ (K_seq m - 1 + 1 / s_eff) / (2 * K_seq m) +
          Real.sqrt ((K_seq m - 1) ^ 2 - (1 / s_eff) ^ 2) / (2 * K_seq m) := by
      ext m; exact logisticPeriodTwoBranch_two (K_seq m) s_eff
    rw [heq]
    simpa using hu_tend.add hv_tend
  have hper1 : IsAsymptoticPeriodPoint 1 (1 / 2) (logisticDefect K_star) U 1 (fun _ ↦ x_star) := by
    rw [isAsymptoticPeriodPoint_one_logisticDefect_iff zero_lt_one (by norm_num) hK_star_ne]
    exact Or.inr rfl
  have hdet_ne :
      (bifurcationMatrix 1 (1 / 2) (logisticDefect K_star) U 1 (fun _ ↦ x_star)).det ≠ 0 := by
    rw [bifurcationMatrix_one,
      deriv_scaledGenerator_eq (hasDerivAt_logisticDefect K_star x_star), hU_S1]
    have hx_deriv : 1 - K_star * (1 - 2 * x_star) = K_star - 1 := by
      dsimp only [x_star]
      field_simp [hK_star_ne]
      ring
    rw [hx_deriv]
    have hK_sub : K_star - 1 = 1 / s_eff := by dsimp only [K_star]; ring
    rw [hK_sub, Real.one_rpow, one_mul]
    dsimp only [s_eff]
    have h2S_ne : 2 * S2 + 1 ≠ 0 := by linarith
    have hval : 1 / ((2 * S2 + 1) / (2 * Real.Gamma (1 / 2))) / Real.Gamma (1 / 2) *
        -(S2 + 1) + 1 = -1 / (2 * S2 + 1) := by
      field_simp [hΓ_ne, h2S_ne]
      ring
    rw [hval]
    exact div_ne_zero (by norm_num) h2S_ne
  exact ⟨shiftedPowerLawKernel_of_nonpos le_rfl,
    shiftedPowerLawKernel_mem_divergentDiffSpace (by norm_num) (by norm_num),
    hK_tend, hy_per, hy_split, hy1_tend, hy2_tend, hper1, hdet_ne⟩

end Papers.arxiv_2303_02501
