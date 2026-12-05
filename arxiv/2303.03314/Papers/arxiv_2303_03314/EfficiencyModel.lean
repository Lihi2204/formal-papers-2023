module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Efficiency of the
   Multisection Method", arXiv:2303.03314, https://arxiv.org/abs/2303.03314v1, DOI:
   https://doi.org/10.1016/j.jcmds.2024.100106. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.RootFinding.Multisection.Basic

import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Theory of the Multisection Efficiency Model (`arXiv:2303.03314`)

This module formalizes Section 2 and the core cost-model and optimization theory of Section 3
(*Relevant Concepts, Terminology and Notation* and *Theory*) of J. S. C. Prentice, *Efficiency of
the Multisection Method* (`arXiv:2303.03314v1`, lines 55–201), modeling the computational cost of
reducing an initial bracketing interval $[a, b]$ to tolerance $\mu > 0$ (such as IEEE-754 binary64
machine epsilon $2^{-52}$) via the $N$-section method and comparing it against bisection ($N = 2$).
Integer optimality, relative efficiency, asymptotics, numerical witnesses, and the Section 3
infimum/discrepancy analysis are formalized in `Papers.arxiv_2303_03314.RelativeEfficiency`.

## Main declarations (in `Papers.arxiv_2303_03314`)

* Section 2 foundations & Lambert $W$ equations:
  `Papers.arxiv_2303_03314.bisection_subinterval_spec`,
  `Papers.arxiv_2303_03314.multisection_subinterval_spec`,
  `Papers.arxiv_2303_03314.mul_exp_eq_iff_eq_lambertW`,
  `Papers.arxiv_2303_03314.exp_lambertW_eq_div`.
* Iteration counts: `Papers.arxiv_2303_03314.minIterations` (`_def`, `_apply`),
  `isLeast_minIterations`, `isLeast_multisectionBracket_minIterations`,
  `isLeast_bisection_binary64`, `minIterations_bounds`.
* Evaluation-count model: `Papers.arxiv_2303_03314.evalCost` (`_def`, `_apply`),
  `strictMonoOn_sub_one_div_log`, `strictMonoOn_evalCost`, `evalCost_two_le`, `evalCost_two_lt`,
  `evalCost_two_le_nat`, `evalCost_two_lt_nat`.
* Physical execution time and optimal sections: `Papers.arxiv_2303_03314.physicalTime` (`_def`,
  `_apply`), `physicalTime_one_neg_one_eq_evalCost`, `hasDerivAt_physicalTime`,
  `deriv_physicalTime`, `deriv_physicalTime_eq_zero_iff`, `deriv_physicalTime_pos_of_add_nonpos`,
  `strictMonoOn_physicalTime_of_add_nonpos`, `Papers.arxiv_2303_03314.optimalSections` (`_def`,
  `_apply`), `optimalSections_eq_exp_lambertW_add_one`, `exp_one_lt_optimalSections`,
  `two_lt_optimalSections`, `one_lt_optimalSections`, `optimalSections_mul_log_eq_add`,
  `mul_log_eq_add_iff_eq_optimalSections`, `lt_optimalSections_iff`, `optimalSections_lt_iff`,
  `deriv_physicalTime_neg_of_lt`, `deriv_physicalTime_pos_of_gt`, `strictAntiOn_physicalTime`,
  `strictMonoOn_physicalTime`, `isMinOn_physicalTime_optimalSections`,
  `physicalTime_optimalSections_lt`, `physicalTime_optimalSections_eq`,
  `physicalTime_optimalSections_eq_mul`.

## Source correspondence

All references are to `N_Section_efficiency_arXiv.tex`
(`arXiv:2303.03314v1`):

* Lines 57–94 (Section 2, bisection and $N$-section bracketing):
  `bisection_subinterval_spec`, `multisection_subinterval_spec`.
* Lines 96–111 (Section 2, `\label{y*exp(y)=x}` and `\label{Lambert identity}`):
  `mul_exp_eq_iff_eq_lambertW`, `exp_lambertW_eq_div`.
* Lines 115–127 (iteration counts with $\mu = 2^{-52}$):
  `minIterations`, `isLeast_minIterations`, `isLeast_multisectionBracket_minIterations`,
  `isLeast_bisection_binary64`, `minIterations_bounds`.
* Lines 131–145 (function-evaluation count $T_f(N)$ and monotonicity of $(N - 1) / \ln N$):
  `evalCost`, `strictMonoOn_sub_one_div_log`, `strictMonoOn_evalCost`, `evalCost_two_le`,
  `evalCost_two_lt`, `evalCost_two_le_nat`, `evalCost_two_lt_nat`.
* Lines 147–165 (`\label{Tt(N)}`, physical time $T_t(N)$, role of $m$ and $c$, derivative, and
  critical equation): `physicalTime`, `physicalTime_one_neg_one_eq_evalCost`,
  `hasDerivAt_physicalTime`, `deriv_physicalTime`, `deriv_physicalTime_eq_zero_iff`,
  `deriv_physicalTime_pos_of_add_nonpos`, `strictMonoOn_physicalTime_of_add_nonpos`.
* Lines 167–191 (`\label{expression for min N}`, Lambert $W$ solution $N_{\min}(R)$ and global
  minimization on $(1, \infty)$): `optimalSections`, `optimalSections_eq_exp_lambertW_add_one`,
  `exp_one_lt_optimalSections`, `two_lt_optimalSections`, `one_lt_optimalSections`,
  `optimalSections_mul_log_eq_add`, `mul_log_eq_add_iff_eq_optimalSections`,
  `lt_optimalSections_iff`, `optimalSections_lt_iff`, `deriv_physicalTime_neg_of_lt`,
  `deriv_physicalTime_pos_of_gt`, `strictAntiOn_physicalTime`, `strictMonoOn_physicalTime`,
  `isMinOn_physicalTime_optimalSections`, `physicalTime_optimalSections_lt`.
* Lines 194–201 (optimal value $T_t(N_{\min})$):
  `physicalTime_optimalSections_eq`, `physicalTime_optimalSections_eq_mul`.

See `Papers.arxiv_2303_03314.RelativeEfficiency` for lines 191–226 (integer optimality, relative
efficiency $T_t(N_{\min}) / T_t(2)$, asymptotics, numerical witnesses, and the Section 3
infimum/discrepancy analysis).
-/

public section

namespace Papers.arxiv_2303_03314

open Filter Set PaperLib
open scoped Topology

/-! ### Section 2 foundations and Lambert W identities -/

/-- Bisection as the $N = 2$ multisection method: for a continuous function `f` on `[a, b]` with
`a ≤ b` and `f a * f b ≤ 0`, each step selects either `[a_k, (a_k + b_k) / 2]` or
`[(a_k + b_k) / 2, b_k]`, halves the interval length `(b - a) / 2 ^ k`, and traps a root inside
`[a_k, b_k] ⊆ [a, b]`. -/
theorem bisection_subinterval_spec {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) (hsign : f a * f b ≤ 0) (k : ℕ) :
    let ab := NumericalAnalysis.multisectionBracket f 2 a b k
    NumericalAnalysis.multisectionBracket f 2 a b (k + 1) =
        (if f ab.1 * f ((ab.1 + ab.2) / 2) ≤ 0 then (ab.1, (ab.1 + ab.2) / 2)
        else ((ab.1 + ab.2) / 2, ab.2)) ∧
      ab.2 - ab.1 = (b - a) / (2 : ℝ) ^ k ∧
      ∃ p ∈ Set.Icc ab.1 ab.2, f p = 0 :=
  ⟨NumericalAnalysis.multisectionBracket_two_succ hab hsign k,
    NumericalAnalysis.multisectionBracket_length f (by norm_num) a b k,
    NumericalAnalysis.exists_root_mem_multisectionBracket hf hab (by norm_num) hsign k⟩

/-- General $N$-section properties for integers `N ≥ 2`: there are `N - 1` interior nodes inside
`[a, b]`, every subinterval has width `(b - a) / N`, the `k`-th bracket has width `(b - a) / N^k`
and contains a root whenever `f` is continuous with `f a * f b ≤ 0`. -/
theorem multisection_subinterval_spec {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) {N : ℕ} (hN : 2 ≤ N)
    (hsign : f a * f b ≤ 0) (k : ℕ) :
    (∀ j : ℕ, j < N →
      NumericalAnalysis.multisectionNode a b N j ∈ Set.Icc a b ∧
        NumericalAnalysis.multisectionNode a b N (j + 1) -
          NumericalAnalysis.multisectionNode a b N j = (b - a) / (N : ℝ)) ∧
      (NumericalAnalysis.multisectionBracket f N a b k).2 -
        (NumericalAnalysis.multisectionBracket f N a b k).1 = (b - a) / (N : ℝ) ^ k ∧
      ∃ p ∈ Set.Icc (NumericalAnalysis.multisectionBracket f N a b k).1
        (NumericalAnalysis.multisectionBracket f N a b k).2, f p = 0 := by
  have hNpos : 0 < N := by omega
  refine ⟨fun j hj ↦ ⟨NumericalAnalysis.multisectionNode_mem_Icc hab hNpos hj.le,
    NumericalAnalysis.multisectionNode_succ_sub a b N j⟩,
    NumericalAnalysis.multisectionBracket_length f hNpos a b k,
    NumericalAnalysis.exists_root_mem_multisectionBracket hf hab hNpos hsign k⟩

/-- Unique real solution to $y e^y = x$ for $x > 0$ via the principal Lambert $W$ branch
(`Real.lambertW`). -/
theorem mul_exp_eq_iff_eq_lambertW {x y : ℝ} (hx : 0 < x) :
    y * Real.exp y = x ↔ y = Real.lambertW x := by
  have hx_ge : -Real.exp (-1) ≤ x := by linarith [Real.exp_pos (-1)]
  constructor
  · intro hy
    have hy_pos : 0 < y := by
      have hprod : 0 < y * Real.exp y := hy.symm ▸ hx
      exact pos_of_mul_pos_left hprod (Real.exp_pos y).le
    rw [← hy]
    exact (Real.lambertW_mul_exp_self (by linarith : -1 ≤ y)).symm
  · rintro rfl
    exact Real.lambertW_mul_exp hx_ge

/-- Exponential identity for the principal Lambert $W$ branch on $(0, \infty)$:
$e^{W_0(x)} = x / W_0(x)$. -/
theorem exp_lambertW_eq_div {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.lambertW x) = x / Real.lambertW x :=
  Real.exp_lambertW (by linarith [Real.exp_pos (-1)]) (Real.lambertW_pos hx).ne'

/-! ### Iteration count bounds -/

/-- Minimum integer iteration count $\lceil \ln((b - a) / \mu) / \ln N \rceil$ required to
contract an initial bracket $[a, b]$ to tolerance $\mu > 0$ under $N$-section ($N > 1$). -/
noncomputable def minIterations (a b μ N : ℝ) : ℕ :=
  Nat.ceil (Real.log ((b - a) / μ) / Real.log N)

/-- Definitional unfolding of `minIterations`. -/
theorem minIterations_def :
    minIterations = fun a b μ N ↦ Nat.ceil (Real.log ((b - a) / μ) / Real.log N) := by
  rfl

/-- Pointwise evaluation of `minIterations`. -/
@[simp, grind =]
theorem minIterations_apply (a b μ N : ℝ) :
    minIterations a b μ N = Nat.ceil (Real.log ((b - a) / μ) / Real.log N) := by
  rfl

/-- Least natural-number iteration count achieving `(b - a) / N ^ M ≤ μ` when `a < b`, `0 < μ`,
and `1 < N`. -/
theorem isLeast_minIterations {a b μ N : ℝ} (hab : a < b) (hμ : 0 < μ) (hN : 1 < N) :
    IsLeast {M : ℕ | (b - a) / N ^ M ≤ μ} (minIterations a b μ N) := by
  simpa only [minIterations_apply] using NumericalAnalysis.isLeast_div_pow_le_real hab hμ hN

/-- Least iteration count reducing the $N$-section bracket width `b_M - a_M` to at most `μ` for
`2 ≤ N`. -/
theorem isLeast_multisectionBracket_minIterations (f : ℝ → ℝ) {a b μ : ℝ}
    (hab : a < b) (hμ : 0 < μ) {N : ℕ} (hN : 2 ≤ N) :
    IsLeast
      {M : ℕ | (NumericalAnalysis.multisectionBracket f N a b M).2 -
        (NumericalAnalysis.multisectionBracket f N a b M).1 ≤ μ}
      (minIterations a b μ (N : ℝ)) := by
  simpa only [minIterations_apply] using
    NumericalAnalysis.isLeast_multisectionBracket_length_le f hab hμ hN

/-- Bisection (`N = 2`) specialization at IEEE-754 binary64 machine precision
$\mu = 2^{-52}$ (`FloatingPoint.binary64MachineEps`). -/
theorem isLeast_bisection_binary64 (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    FloatingPoint.binary64MachineEps = (2 : ℝ) ^ (-(52 : ℤ)) ∧
      IsLeast
        {M : ℕ | (NumericalAnalysis.multisectionBracket f 2 a b M).2 -
          (NumericalAnalysis.multisectionBracket f 2 a b M).1 ≤
            FloatingPoint.binary64MachineEps}
        (minIterations a b FloatingPoint.binary64MachineEps 2) := by
  have hμ : 0 < FloatingPoint.binary64MachineEps := by
    rw [FloatingPoint.binary64MachineEps_def]
    exact FloatingPoint.machineEps_pos 53
  refine ⟨FloatingPoint.binary64MachineEps_eq, ?_⟩
  simpa using isLeast_multisectionBracket_minIterations f hab hμ le_rfl

/-- Continuous bracketing for `minIterations a b μ N` when `0 < μ ≤ b - a` and `1 < N`:
`log ((b - a) / μ) / log N ≤ minIterations a b μ N < log ((b - a) / μ) / log N + 1`. -/
theorem minIterations_bounds {a b μ N : ℝ} (hμ : 0 < μ) (hba : μ ≤ b - a) (hN : 1 < N) :
    Real.log ((b - a) / μ) / Real.log N ≤ (minIterations a b μ N : ℝ) ∧
      (minIterations a b μ N : ℝ) < Real.log ((b - a) / μ) / Real.log N + 1 ∧
      (b - a) / N ^ minIterations a b μ N ≤ μ := by
  have hab : a < b := sub_pos.mp (hμ.trans_le hba)
  exact ⟨Nat.le_ceil _,
    by
      simpa only [minIterations_apply] using
        NumericalAnalysis.natCeil_log_div_lt_add_one_real hμ hba hN,
    (NumericalAnalysis.div_pow_le_iff_log_div_le hab hμ hN _).mpr (Nat.le_ceil _)⟩

/-! ### Function evaluation count `evalCost` -/

/-- Total number of function evaluations $T_f(N) = \frac{(N - 1) \ln((b - a) / \mu)}{\ln N}$
in the continuous iteration-count approximation of the $N$-section method. -/
noncomputable def evalCost (a b μ N : ℝ) : ℝ :=
  (N - 1) * Real.log ((b - a) / μ) / Real.log N

/-- Definitional unfolding of `evalCost`. -/
theorem evalCost_def :
    evalCost = fun a b μ N ↦ (N - 1) * Real.log ((b - a) / μ) / Real.log N := by
  rfl

/-- Pointwise evaluation of `evalCost`. -/
@[simp, grind =]
theorem evalCost_apply (a b μ N : ℝ) :
    evalCost a b μ N = (N - 1) * Real.log ((b - a) / μ) / Real.log N := by
  rfl

/-- Strict monotonicity of `N ↦ (N - 1) / Real.log N` on `(1, ∞)`, deduced from the
strict monotonicity of `Real.logMean` in its first argument. -/
theorem strictMonoOn_sub_one_div_log :
    StrictMonoOn (fun N : ℝ ↦ (N - 1) / Real.log N) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlt := Real.strictMonoOn_logMean_left zero_lt_one hx0 hy0 hxy
  dsimp only
  rwa [← Real.logMean_one_left (ne_of_gt hx), ← Real.logMean_one_left (ne_of_gt hy)]

/-- `evalCost a b μ` is strictly increasing on `(1, ∞)` whenever `0 < μ < b - a`. -/
theorem strictMonoOn_evalCost {a b μ : ℝ} (hμ : 0 < μ) (hba : μ < b - a) :
    StrictMonoOn (evalCost a b μ) (Set.Ioi 1) := by
  have hlog_pos : 0 < Real.log ((b - a) / μ) := Real.log_pos ((one_lt_div hμ).mpr hba)
  intro N₁ hN₁ N₂ hN₂ hlt
  rw [evalCost_apply, evalCost_apply, mul_div_right_comm, mul_div_right_comm]
  exact mul_lt_mul_of_pos_right (strictMonoOn_sub_one_div_log hN₁ hN₂ hlt) hlog_pos

/-- Bisection (`N = 2`) minimizes `evalCost` among all `N ≥ 2` when `0 < μ ≤ b - a`. -/
theorem evalCost_two_le {a b μ N : ℝ} (hμ : 0 < μ) (hba : μ ≤ b - a) (hN : 2 ≤ N) :
    evalCost a b μ 2 ≤ evalCost a b μ N := by
  have hlog_nonneg : 0 ≤ Real.log ((b - a) / μ) := Real.log_nonneg ((one_le_div hμ).mpr hba)
  have h2 : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
  have hN1 : N ∈ Set.Ioi (1 : ℝ) := lt_of_lt_of_le (by norm_num) hN
  have hmono := strictMonoOn_sub_one_div_log.monotoneOn h2 hN1 hN
  rw [evalCost_apply, evalCost_apply, mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hmono hlog_nonneg

/-- Strict optimality of bisection (`N = 2`) for `evalCost` whenever `0 < μ < b - a` and
`2 < N`. -/
theorem evalCost_two_lt {a b μ N : ℝ} (hμ : 0 < μ) (hba : μ < b - a) (hN : 2 < N) :
    evalCost a b μ 2 < evalCost a b μ N :=
  strictMonoOn_evalCost hμ hba (by norm_num) (lt_trans (by norm_num) hN) hN

/-- Natural-number form of `evalCost_two_le`: `evalCost a b μ 2 ≤ evalCost a b μ N` for `2 ≤ N`. -/
theorem evalCost_two_le_nat {a b μ : ℝ} {N : ℕ} (hμ : 0 < μ) (hba : μ ≤ b - a) (hN : 2 ≤ N) :
    evalCost a b μ 2 ≤ evalCost a b μ N :=
  evalCost_two_le hμ hba (by exact_mod_cast hN)

/-- Natural-number form of `evalCost_two_lt`: `evalCost a b μ 2 < evalCost a b μ N` for `2 < N`. -/
theorem evalCost_two_lt_nat {a b μ : ℝ} {N : ℕ} (hμ : 0 < μ) (hba : μ < b - a) (hN : 2 < N) :
    evalCost a b μ 2 < evalCost a b μ N :=
  evalCost_two_lt hμ hba (by exact_mod_cast hN)

/-! ### Physical time model `physicalTime` and optimal sections `optimalSections` -/

/-- Total physical execution time
$T_t(N) = \frac{(m N + c) \ln((b - a) / \mu)}{\ln N}$ for a loop body with per-section cost $m$
and fixed per-iteration overhead $c$. -/
noncomputable def physicalTime (m c a b μ N : ℝ) : ℝ :=
  (m * N + c) * Real.log ((b - a) / μ) / Real.log N

/-- Definitional unfolding of `physicalTime`. -/
theorem physicalTime_def :
    physicalTime = fun m c a b μ N ↦ (m * N + c) * Real.log ((b - a) / μ) / Real.log N := by
  rfl

/-- Pointwise evaluation of `physicalTime`. -/
@[simp, grind =]
theorem physicalTime_apply (m c a b μ N : ℝ) :
    physicalTime m c a b μ N = (m * N + c) * Real.log ((b - a) / μ) / Real.log N := by
  rfl

/-- Specialization `m = 1`, `c = -1` recovers the evaluation-count cost `evalCost` from
`physicalTime`. -/
theorem physicalTime_one_neg_one_eq_evalCost (a b μ N : ℝ) :
    physicalTime 1 (-1) a b μ N = evalCost a b μ N := by
  rw [physicalTime_apply, evalCost_apply]
  ring

/-- Explicit derivative of `physicalTime m c a b μ` with respect to `N` for `1 < N`. -/
theorem hasDerivAt_physicalTime (m c a b μ : ℝ) {N : ℝ} (hN : 1 < N) :
    HasDerivAt (physicalTime m c a b μ)
      (Real.log ((b - a) / μ) * (m / Real.log N - (m * N + c) / (N * Real.log N ^ 2))) N := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hlog_ne : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  have hlin : HasDerivAt (fun x : ℝ ↦ m * x + c) m N := by
    simpa using ((hasDerivAt_id' N).const_mul m).add_const c
  have hdiv : HasDerivAt (fun x : ℝ ↦ (m * x + c) / Real.log x)
      ((m * Real.log N - (m * N + c) * N⁻¹) / Real.log N ^ 2) N :=
    hlin.div (Real.hasDerivAt_log hN0.ne') hlog_ne
  have hmul := hdiv.const_mul (Real.log ((b - a) / μ))
  have heq : physicalTime m c a b μ =
      fun x : ℝ ↦ Real.log ((b - a) / μ) * ((m * x + c) / Real.log x) := by
    ext x
    rw [physicalTime_apply]
    ring
  rw [heq]
  refine hmul.congr_deriv ?_
  field_simp [hN0.ne', hlog_ne]

/-- Value of `deriv (physicalTime m c a b μ) N` for `1 < N`. -/
theorem deriv_physicalTime (m c a b μ : ℝ) {N : ℝ} (hN : 1 < N) :
    deriv (physicalTime m c a b μ) N =
      Real.log ((b - a) / μ) * (m / Real.log N - (m * N + c) / (N * Real.log N ^ 2)) :=
  (hasDerivAt_physicalTime m c a b μ hN).deriv

private lemma deriv_physicalTime_eq_factor {m c a b μ N : ℝ} (hm : m ≠ 0) (hN : 1 < N) :
    deriv (physicalTime m c a b μ) N =
      Real.log ((b - a) / μ) * m * (N * Real.log N - N - c / m) / (N * Real.log N ^ 2) := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hlog_ne : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  rw [deriv_physicalTime m c a b μ hN]
  field_simp [hm, hN0.ne', hlog_ne]
  ring

/-- Critical-point characterization for `physicalTime`: for `0 < m`, `0 < μ < b - a`, and
`1 < N`, `deriv (physicalTime m c a b μ) N = 0 ↔ N * Real.log N = N + c / m`. -/
theorem deriv_physicalTime_eq_zero_iff {m c a b μ N : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (hba : μ < b - a) (hN : 1 < N) :
    deriv (physicalTime m c a b μ) N = 0 ↔ N * Real.log N = N + c / m := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hlog_ba : 0 < Real.log ((b - a) / μ) := Real.log_pos ((one_lt_div hμ).mpr hba)
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hden : 0 < N * Real.log N ^ 2 := mul_pos hN0 (sq_pos_of_pos hlogN)
  have hpref : Real.log ((b - a) / μ) * m ≠ 0 := mul_ne_zero hlog_ba.ne' hm.ne'
  rw [deriv_physicalTime_eq_factor hm.ne' hN, div_eq_zero_iff, mul_eq_zero]
  simp only [hpref, hden.ne', false_or, or_false]
  constructor <;> intro h <;> linarith

/-- When `0 < m` and `m + c ≤ 0` (covering `evalCost` at `m = 1, c = -1`), the derivative of
`physicalTime m c a b μ` is strictly positive on `(1, ∞)`. -/
theorem deriv_physicalTime_pos_of_add_nonpos {m c a b μ N : ℝ}
    (hm : 0 < m) (hmc : m + c ≤ 0) (hμ : 0 < μ) (hba : μ < b - a) (hN : 1 < N) :
    0 < deriv (physicalTime m c a b μ) N := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hinv_ne : N⁻¹ ≠ 1 := by
    intro h
    have : N = 1 := by simpa using congrArg Inv.inv h
    linarith
  have hlog_inv : Real.log N⁻¹ < N⁻¹ - 1 := Real.log_lt_sub_one_of_pos (inv_pos.mpr hN0) hinv_ne
  rw [Real.log_inv] at hlog_inv
  have hNlog : -1 < N * Real.log N - N := by
    have hmul : N * (1 - N⁻¹) < N * Real.log N := mul_lt_mul_of_pos_left (by linarith) hN0
    have hmul' : N * (1 - N⁻¹) = N - 1 := by field_simp [hN0.ne']
    linarith
  have hcm : c / m ≤ -1 := (div_le_iff₀ hm).mpr (by linarith)
  have hdiff : 0 < N * Real.log N - N - c / m := by linarith
  have hlog_ba : 0 < Real.log ((b - a) / μ) := Real.log_pos ((one_lt_div hμ).mpr hba)
  have hlogN : 0 < Real.log N := Real.log_pos hN
  rw [deriv_physicalTime_eq_factor hm.ne' hN]
  exact div_pos
    (mul_pos (mul_pos hlog_ba hm) hdiff)
    (mul_pos hN0 (sq_pos_of_pos hlogN))

/-- When `0 < m` and `m + c ≤ 0` (in particular for `evalCost`, where `m = 1, c = -1`),
`physicalTime m c a b μ` is strictly increasing on `(1, ∞)` and attains no interior minimum. -/
theorem strictMonoOn_physicalTime_of_add_nonpos {m c a b μ : ℝ}
    (hm : 0 < m) (hmc : m + c ≤ 0) (hμ : 0 < μ) (hba : μ < b - a) :
    StrictMonoOn (physicalTime m c a b μ) (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) ?_ ?_
  · exact fun N hN ↦ (hasDerivAt_physicalTime m c a b μ hN).continuousAt.continuousWithinAt
  · intro N hN
    rw [interior_Ioi] at hN
    exact deriv_physicalTime_pos_of_add_nonpos hm hmc hμ hba hN

/-- Optimal number of sections $N_{\min}(R) = \frac{R}{W_0(R e^{-1})}$ minimizing physical
time $T_t(N)$ as a function of the overhead-to-step-cost ratio $R = c / m$. -/
noncomputable def optimalSections (R : ℝ) : ℝ :=
  R / Real.lambertW (R * Real.exp (-1))

/-- Definitional unfolding of `optimalSections`. -/
theorem optimalSections_def :
    optimalSections = fun R ↦ R / Real.lambertW (R * Real.exp (-1)) := by
  rfl

/-- Pointwise evaluation of `optimalSections`. -/
@[simp, grind =]
theorem optimalSections_apply (R : ℝ) :
    optimalSections R = R / Real.lambertW (R * Real.exp (-1)) := by
  rfl

private lemma optimalSections_eq_exp_one_mul_invMulLog (R : ℝ) :
    optimalSections R = Real.exp 1 * Real.invMulLog (R * Real.exp (-1)) := by
  rw [optimalSections_apply, Real.invMulLog_apply]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    R / Real.lambertW (R * Real.exp (-1))
      = (Real.exp 1 * Real.exp (-1)) * R / Real.lambertW (R * Real.exp (-1)) := by
          rw [hexp, one_mul]
    _ = Real.exp 1 * (R * Real.exp (-1) / Real.lambertW (R * Real.exp (-1))) := by ring

/-- Exponential representation of the optimal section count: for `0 < R`,
`optimalSections R = Real.exp (Real.lambertW (R * Real.exp (-1)) + 1)`. -/
theorem optimalSections_eq_exp_lambertW_add_one {R : ℝ} (hR : 0 < R) :
    optimalSections R = Real.exp (Real.lambertW (R * Real.exp (-1)) + 1) := by
  have hx : 0 < R * Real.exp (-1) := mul_pos hR (Real.exp_pos (-1))
  rw [optimalSections_eq_exp_one_mul_invMulLog, Real.invMulLog_eq_exp_lambertW hx,
    ← Real.exp_add, add_comm]

/-- For every `0 < R`, `Real.exp 1 < optimalSections R`. -/
theorem exp_one_lt_optimalSections {R : ℝ} (hR : 0 < R) :
    Real.exp 1 < optimalSections R := by
  have hx : 0 < R * Real.exp (-1) := mul_pos hR (Real.exp_pos (-1))
  rw [optimalSections_eq_exp_lambertW_add_one hR, Real.exp_lt_exp]
  linarith [Real.lambertW_pos hx]

/-- For every `0 < R`, `2 < optimalSections R` (showing optimal multisection strictly exceeds
bisection). -/
theorem two_lt_optimalSections {R : ℝ} (hR : 0 < R) :
    2 < optimalSections R :=
  Real.exp_one_gt_two.trans (exp_one_lt_optimalSections hR)

/-- For every `0 < R`, `1 < optimalSections R`. -/
theorem one_lt_optimalSections {R : ℝ} (hR : 0 < R) : 1 < optimalSections R :=
  one_lt_two.trans (two_lt_optimalSections hR)

/-- Fixed-point equation satisfied by `optimalSections R` for `0 < R`:
`optimalSections R * Real.log (optimalSections R) = optimalSections R + R`. -/
theorem optimalSections_mul_log_eq_add {R : ℝ} (hR : 0 < R) :
    optimalSections R * Real.log (optimalSections R) = optimalSections R + R := by
  have hx : 0 < R * Real.exp (-1) := mul_pos hR (Real.exp_pos (-1))
  have hx_ge : -Real.exp (-1) ≤ R * Real.exp (-1) := by linarith [Real.exp_pos (-1)]
  have hW : Real.lambertW (R * Real.exp (-1)) *
      Real.exp (Real.lambertW (R * Real.exp (-1))) = R * Real.exp (-1) :=
    Real.lambertW_mul_exp hx_ge
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [optimalSections_eq_exp_lambertW_add_one hR, Real.log_exp]
  calc
    Real.exp (Real.lambertW (R * Real.exp (-1)) + 1) * (Real.lambertW (R * Real.exp (-1)) + 1)
      = Real.exp (Real.lambertW (R * Real.exp (-1)) + 1) +
          (Real.lambertW (R * Real.exp (-1)) *
            Real.exp (Real.lambertW (R * Real.exp (-1)))) * Real.exp 1 := by
          rw [Real.exp_add]; ring
    _ = Real.exp (Real.lambertW (R * Real.exp (-1)) + 1) + R := by
          rw [hW, mul_assoc, hexp, mul_one]

private lemma strictMonoOn_mul_log_sub_id :
    StrictMonoOn (fun y : ℝ ↦ y * Real.log y - y) (Set.Ioi 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) ?_ ?_
  · refine (continuousOn_id.mul (Real.continuousOn_log.mono ?_)).sub continuousOn_id
    intro y hy
    exact (zero_lt_one.trans hy).ne'
  · intro y hy
    rw [interior_Ioi] at hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log y) y := by
      have hmul := (hasDerivAt_id' y).mul (Real.hasDerivAt_log hy0.ne')
      refine (hmul.sub (hasDerivAt_id' y)).congr_deriv ?_
      field_simp [hy0.ne']
      ring
    rw [hd.deriv]
    exact Real.log_pos hy

/-- Order characterization below `optimalSections`: for `1 < N` and `0 < R`,
`N < optimalSections R ↔ N * Real.log N - N < R`. -/
theorem lt_optimalSections_iff {N R : ℝ} (hN : 1 < N) (hR : 0 < R) :
    N < optimalSections R ↔ N * Real.log N - N < R := by
  have hopt : optimalSections R ∈ Set.Ioi (1 : ℝ) := one_lt_optimalSections hR
  have heq : optimalSections R * Real.log (optimalSections R) - optimalSections R = R := by
    linarith [optimalSections_mul_log_eq_add hR]
  have hbase := (strictMonoOn_mul_log_sub_id.lt_iff_lt hN hopt).symm
  rwa [heq] at hbase

/-- Order characterization above `optimalSections`: for `1 < N` and `0 < R`,
`optimalSections R < N ↔ R < N * Real.log N - N`. -/
theorem optimalSections_lt_iff {N R : ℝ} (hN : 1 < N) (hR : 0 < R) :
    optimalSections R < N ↔ R < N * Real.log N - N := by
  have hopt : optimalSections R ∈ Set.Ioi (1 : ℝ) := one_lt_optimalSections hR
  have heq : optimalSections R * Real.log (optimalSections R) - optimalSections R = R := by
    linarith [optimalSections_mul_log_eq_add hR]
  have hbase := (strictMonoOn_mul_log_sub_id.lt_iff_lt hopt hN).symm
  rwa [heq] at hbase

/-- Exact root characterization: for `0 < R` and `1 < N`,
`N * Real.log N = N + R ↔ N = optimalSections R`. -/
theorem mul_log_eq_add_iff_eq_optimalSections {N R : ℝ} (hR : 0 < R) (hN : 1 < N) :
    N * Real.log N = N + R ↔ N = optimalSections R := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(lt_optimalSections_iff hN hR).mp hlt]
    · linarith [(optimalSections_lt_iff hN hR).mp hgt]
  · rintro rfl
    exact optimalSections_mul_log_eq_add hR

/-- Negative derivative of `physicalTime m c a b μ` on `(1, optimalSections (c / m))`. -/
theorem deriv_physicalTime_neg_of_lt {m c a b μ N : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a)
    (hN1 : 1 < N) (hN2 : N < optimalSections (c / m)) :
    deriv (physicalTime m c a b μ) N < 0 := by
  have hR : 0 < c / m := div_pos hc hm
  have hdiff : N * Real.log N - N - c / m < 0 :=
    sub_neg.mpr ((lt_optimalSections_iff hN1 hR).mp hN2)
  have hN0 : 0 < N := zero_lt_one.trans hN1
  have hlog_ba : 0 < Real.log ((b - a) / μ) := Real.log_pos ((one_lt_div hμ).mpr hba)
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  rw [deriv_physicalTime_eq_factor hm.ne' hN1]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos hlog_ba hm) hdiff)
    (mul_pos hN0 (sq_pos_of_pos hlogN))

/-- Positive derivative of `physicalTime m c a b μ` on `(optimalSections (c / m), ∞)`. -/
theorem deriv_physicalTime_pos_of_gt {m c a b μ N : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a)
    (hN : optimalSections (c / m) < N) :
    0 < deriv (physicalTime m c a b μ) N := by
  have hR : 0 < c / m := div_pos hc hm
  have hN1 : 1 < N := (one_lt_optimalSections hR).trans hN
  have hdiff : 0 < N * Real.log N - N - c / m :=
    sub_pos.mpr ((optimalSections_lt_iff hN1 hR).mp hN)
  have hN0 : 0 < N := zero_lt_one.trans hN1
  have hlog_ba : 0 < Real.log ((b - a) / μ) := Real.log_pos ((one_lt_div hμ).mpr hba)
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  rw [deriv_physicalTime_eq_factor hm.ne' hN1]
  exact div_pos
    (mul_pos (mul_pos hlog_ba hm) hdiff)
    (mul_pos hN0 (sq_pos_of_pos hlogN))

/-- `physicalTime m c a b μ` is strictly decreasing on `(1, optimalSections (c / m)]` when
`0 < m`, `0 < c`, and `0 < μ < b - a`. -/
theorem strictAntiOn_physicalTime {m c a b μ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a) :
    StrictAntiOn (physicalTime m c a b μ) (Set.Ioc 1 (optimalSections (c / m))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 1 (optimalSections (c / m))) ?_ ?_
  · exact fun N hN ↦ (hasDerivAt_physicalTime m c a b μ hN.1).continuousAt.continuousWithinAt
  · intro N hN
    rw [interior_Ioc] at hN
    exact deriv_physicalTime_neg_of_lt hm hc hμ hba hN.1 hN.2

/-- `physicalTime m c a b μ` is strictly increasing on `[optimalSections (c / m), ∞)` when
`0 < m`, `0 < c`, and `0 < μ < b - a`. -/
theorem strictMonoOn_physicalTime {m c a b μ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a) :
    StrictMonoOn (physicalTime m c a b μ) (Set.Ici (optimalSections (c / m))) := by
  have h1 : 1 < optimalSections (c / m) := one_lt_optimalSections (div_pos hc hm)
  refine strictMonoOn_of_deriv_pos (convex_Ici (optimalSections (c / m))) ?_ ?_
  · exact fun N hN ↦
      (hasDerivAt_physicalTime m c a b μ (h1.trans_le hN)).continuousAt.continuousWithinAt
  · intro N hN
    rw [interior_Ici] at hN
    exact deriv_physicalTime_pos_of_gt hm hc hμ hba hN

/-- Global minimization of physical time: `optimalSections (c / m)` minimizes
`physicalTime m c a b μ` on `(1, ∞)`. -/
theorem isMinOn_physicalTime_optimalSections {m c a b μ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a) :
    IsMinOn (physicalTime m c a b μ) (Set.Ioi 1) (optimalSections (c / m)) := by
  intro N hN
  rcases le_total N (optimalSections (c / m)) with hle | hge
  · exact (strictAntiOn_physicalTime hm hc hμ hba).antitoneOn ⟨hN, hle⟩
      ⟨one_lt_optimalSections (div_pos hc hm), le_rfl⟩ hle
  · exact (strictMonoOn_physicalTime hm hc hμ hba).monotoneOn le_rfl hge hge

/-- Strict uniqueness of the global minimizer: for any `N > 1` with
`N ≠ optimalSections (c / m)`, `physicalTime m c a b μ (optimalSections (c / m))` is strictly
less than `physicalTime m c a b μ N`. -/
theorem physicalTime_optimalSections_lt {m c a b μ N : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a)
    (hN1 : 1 < N) (hNne : N ≠ optimalSections (c / m)) :
    physicalTime m c a b μ (optimalSections (c / m)) < physicalTime m c a b μ N := by
  rcases lt_or_gt_of_ne hNne with hlt | hgt
  · exact strictAntiOn_physicalTime hm hc hμ hba ⟨hN1, hlt.le⟩
      ⟨one_lt_optimalSections (div_pos hc hm), le_rfl⟩ hlt
  · exact strictMonoOn_physicalTime hm hc hμ hba le_rfl hgt.le hgt

/-- Rewritten optimal-time formula factoring out `c * Real.log ((b - a) / μ)`. -/
theorem physicalTime_optimalSections_eq {m c a b μ : ℝ} (hm : 0 < m) (hc : 0 < c) :
    physicalTime m c a b μ (optimalSections (c / m)) =
      c * Real.log ((b - a) / μ) *
        ((optimalSections (c / m) + c / m) / ((c / m) * Real.log (optimalSections (c / m)))) := by
  rw [physicalTime_apply]
  field_simp [hm.ne', hc.ne']

/-- Simplified optimal-time identity: at `N = optimalSections (c / m)`,
`physicalTime m c a b μ (optimalSections (c / m))` equals
`m * optimalSections (c / m) * Real.log ((b - a) / μ)`. -/
theorem physicalTime_optimalSections_eq_mul {m c a b μ : ℝ} (hm : 0 < m) (hc : 0 < c) :
    physicalTime m c a b μ (optimalSections (c / m)) =
      m * optimalSections (c / m) * Real.log ((b - a) / μ) := by
  have hR : 0 < c / m := div_pos hc hm
  have hlog : Real.log (optimalSections (c / m)) ≠ 0 :=
    (Real.log_pos (one_lt_optimalSections hR)).ne'
  have hmul : optimalSections (c / m) * Real.log (optimalSections (c / m)) =
      optimalSections (c / m) + c / m :=
    optimalSections_mul_log_eq_add hR
  have hnum : m * optimalSections (c / m) + c =
      m * (optimalSections (c / m) * Real.log (optimalSections (c / m))) := by
    rw [hmul]
    field_simp [hm.ne']
  rw [physicalTime_apply, hnum]
  field_simp [hlog]

end Papers.arxiv_2303_03314
