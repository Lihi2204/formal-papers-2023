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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2303_04683.EpigraphAndKKT
public import Papers.arxiv_2303_04683.ParametricSolution
public import Papers.arxiv_2303_04683.TypicalUtilities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Fixed-Point System, Repaired Lemma 8, Envelope Theorem, and Modified Newton Step

This module formalizes the second half of Section 5.1 (`\label{secTransforming}`, lines 1350–1453),
Section 5.2 (`\label{secproveP1v2}`, lines 1455–1564), and Appendix A (`\label{appbothequal}`,
lines 2846–2959) of `arXiv:2303.04683v1`:

1. **Residual Vector and Parametric Fixed-Point Conditions (§5.1)**:
   `FDMANetwork.phi1`, `FDMANetwork.phi2`, `FDMANetwork.phiEqZero_iff`,
   `FDMANetwork.residualSqNorm`, `FDMANetwork.residualNorm`, `FDMANetwork.IsParametricFixedPoint`,
   `FDMANetwork.isParametricFixedPoint_of_isGlobalOptP2`, and
   `FDMANetwork.isParametricFixedPoint_of_isGlobalOptP1`.
2. **Repaired Lemma 8 and Two-User Counterexample (§5.1)**:
   single-user sufficiency (`FDMANetwork.isGlobalOptP1_of_isParametricFixedPoint_subsingleton`,
   `FDMANetwork.lemma8_iff_subsingleton`), general-$N$ equivalence under global-maximum existence
   and fixed-point uniqueness (`FDMANetwork.lemma8_iff_of_unique_fixedPoint`), the 1-user
   negative-utility counterexample refuting unconditional global-maximum existence
   (`exists_counterexample_no_global_max_P1`), and the 2-user Type-2 strictly concave
   counterexample (`exists_counterexample_lemma8_two_users`).
3. **Appendix A Envelope Theorem, Fixed-Primal Partials, and Single-User Varying-Optimum
   Derivatives (§5.2 & App. A)**:
   fixed-primal partial derivatives `FDMANetwork.deriv_phi1_beta` and
   `FDMANetwork.deriv_phi2_nu`, Fermat/Danskin value-function derivatives
   `FDMANetwork.hasDerivAt_objP3_beta_of_isGlobalOptP3` and
   `FDMANetwork.hasDerivAt_objP3_nu_of_isGlobalOptP3` without primal differentiability assumptions,
   single-user (`[Subsingleton (Fin N)]`) varying-optimum residual derivatives
   `FDMANetwork.hasDerivAt_phi1_beta_along_optP3_subsingleton` and
   `FDMANetwork.hasDerivAt_phi2_nu_along_optP3_subsingleton`, and KKT path cancellation
   `FDMANetwork.hasDerivAt_lagrangianUserTerm_along_path`.
4. **Algorithm 1 Initialization, Repaired vs. Inverted Step Directions, and Zero-Residual
   Optimality (§5.1–§5.2)**:
   `FDMANetwork.algo1InitBeta`, `FDMANetwork.algo1InitNu`, repaired Jong modified Newton updates
   (`FDMANetwork.newtonStepBeta`, `FDMANetwork.newtonStepNu`), literal inverted step directions
   (`FDMANetwork.invertedSigma1`, `FDMANetwork.invertedSigma2`) with counterexample
   `exists_counterexample_algo1_inverted_sigma`, and zero-residual KKT/global optimality
   `FDMANetwork.theorem1_kkt_and_opt_of_zero_residual`. Single-user full-step
   convergence and quantitative $\varepsilon$-global optimality are proved in
   `NewtonConvergence`, while the diagonal-Armijo and 2-user `\label{bothequalv2}`
   counterexamples are proved in `NewtonCounterexamples`.

## Main declarations

* `Papers.arxiv_2303_04683.FDMANetwork.phi1`, `FDMANetwork.phi2`, `FDMANetwork.residualNorm`
* `Papers.arxiv_2303_04683.FDMANetwork.IsParametricFixedPoint`
* `Papers.arxiv_2303_04683.FDMANetwork.isGlobalOptP1_of_isParametricFixedPoint_subsingleton`,
  `FDMANetwork.lemma8_iff_subsingleton`, `FDMANetwork.lemma8_iff_of_unique_fixedPoint`
* `Papers.arxiv_2303_04683.FDMANetwork.hasDerivAt_objP3_beta_of_isGlobalOptP3`,
  `FDMANetwork.hasDerivAt_objP3_nu_of_isGlobalOptP3`,
  `FDMANetwork.hasDerivAt_phi1_beta_along_optP3_subsingleton`,
  `FDMANetwork.hasDerivAt_phi2_nu_along_optP3_subsingleton`,
  `FDMANetwork.hasDerivAt_lagrangianUserTerm_along_path`
* `Papers.arxiv_2303_04683.FDMANetwork.algo1InitBeta`, `FDMANetwork.algo1InitNu`,
  `FDMANetwork.newtonStepBeta`, `FDMANetwork.newtonStepNu`,
  `FDMANetwork.theorem1_kkt_and_opt_of_zero_residual`
* `Papers.arxiv_2303_04683.exists_counterexample_no_global_max_P1`,
  `exists_counterexample_lemma8_two_users`, `exists_counterexample_algo1_inverted_sigma`

## Source correspondence

* Section 5.1 (`\label{secTransforming}`, Eqs. 20–23): `FDMANetwork.phi1`,
  `FDMANetwork.phi2`, `FDMANetwork.phiEqZero_iff`, `FDMANetwork.residualNorm`,
  `FDMANetwork.IsParametricFixedPoint`, `FDMANetwork.isParametricFixedPoint_of_isGlobalOptP1`.
* Section 5.1 global-maximum claim (lines 1103 & 1388) & Lemma 8:
  `exists_counterexample_no_global_max_P1`,
  `FDMANetwork.lemma8_iff_subsingleton`, `FDMANetwork.lemma8_iff_of_unique_fixedPoint`,
  `exists_counterexample_lemma8_two_users`.
* Section 5.2 & Appendix A:
  `FDMANetwork.deriv_phi1_beta`, `FDMANetwork.deriv_phi2_nu`,
  `FDMANetwork.hasDerivAt_objP3_beta_of_isGlobalOptP3`,
  `FDMANetwork.hasDerivAt_objP3_nu_of_isGlobalOptP3`,
  `FDMANetwork.hasDerivAt_phi1_beta_along_optP3_subsingleton`,
  `FDMANetwork.hasDerivAt_phi2_nu_along_optP3_subsingleton`,
  `FDMANetwork.hasDerivAt_lagrangianUserTerm_along_path`.
* Algorithm 1 & Theorem 1: `FDMANetwork.algo1InitBeta`, `FDMANetwork.algo1InitNu`,
  `FDMANetwork.newtonStepBeta`, `FDMANetwork.newtonStepNu`,
  `FDMANetwork.theorem1_kkt_and_opt_of_zero_residual`,
  `exists_counterexample_algo1_inverted_sigma`.

## Formalization Notes

1. **Unconditional global-maximum claim for $\mathbb{P}_1$ and $\mathbb{P}_2$ (lines 1103 & 1388)**:
   Footnote 1 (line 675) allows negative utilities $f_n$, under which $\varphi_n < 0$ can approach
   $\sup \varphi_n = 0$ asymptotically as $p_n \to \infty$ without attaining a maximum; see
   `exists_counterexample_no_global_max_P1` and the explicit existence hypothesis `hex` on
   `FDMANetwork.lemma8_iff_of_unique_fixedPoint` and
   `FDMANetwork.theorem1_kkt_and_opt_of_zero_residual`.
2. **Lemma 8 (`\label{lemma:sum-of-ratios_lemmastronger}`, line 1382) and Algorithm 1 Line 6
   (`\label{algo:MN}`, line 1409)**: For $N \ge 2$, strict concavity of $f_n$ gives primal
   uniqueness for $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ at fixed $(\bm{\beta}, \bm{\nu})$, but does
   not force uniqueness of the fixed point $(\bm{\beta}^*, \bm{\nu}^*)$ of $\bm{\phi} = \bm{0}$;
   see `exists_counterexample_lemma8_two_users`, single-user sufficiency
   `FDMANetwork.isGlobalOptP1_of_isParametricFixedPoint_subsingleton`, and general-$N$ repaired
   equivalence `FDMANetwork.lemma8_iff_of_unique_fixedPoint`.
3. **Algorithm 1 step directions (`\label{defsigma1}`–`\label{defsigma2}`, lines 1421 & 1426)**:
   The displayed fractions $-\frac{\partial \phi_{k,n}/\partial \alpha_n}{\phi_{k,n}}$ invert
   numerator and denominator relative to Jong's (2012) modified Newton step; see
   `exists_counterexample_algo1_inverted_sigma` and `FDMANetwork.newtonStepBeta` / `newtonStepNu`.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683

/-! ### 1. Residual Vector $\bm{\phi}(\bm{\beta}, \bm{\nu})$ and Parametric Fixed Points (§5.1) -/

namespace FDMANetwork

variable {N : ℕ}

/-- First residual component $\phi_{1,n}(\bm{\beta}, \bm{\nu}) :=
-F_n(p_n, B_n) + \beta_n (p_n + p_n^{\mathrm{cir}})$. -/
def phi1 (sys : FDMANetwork N) (p B β : Fin N → ℝ) (n : Fin N) : ℝ :=
  -sys.weightedUtility n (p n) (B n) + β n * (p n + sys.circuitPower n)

/-- Definitional unfolding of `FDMANetwork.phi1`. -/
theorem phi1_def (sys : FDMANetwork N) (p B β : Fin N → ℝ) (n : Fin N) :
    sys.phi1 p B β n = -sys.weightedUtility n (p n) (B n) + β n * (p n + sys.circuitPower n) := rfl

/-- Second residual component $\phi_{2,n}(\bm{\beta}, \bm{\nu}) :=
-1 + \nu_n (p_n + p_n^{\mathrm{cir}})$. -/
def phi2 (sys : FDMANetwork N) (p ν : Fin N → ℝ) (n : Fin N) : ℝ :=
  -1 + ν n * (p n + sys.circuitPower n)

/-- Definitional unfolding of `FDMANetwork.phi2`. -/
theorem phi2_def (sys : FDMANetwork N) (p ν : Fin N → ℝ) (n : Fin N) :
    sys.phi2 p ν n = -1 + ν n * (p n + sys.circuitPower n) := rfl

/-- Equivalence between the zero-residual system $\bm{\phi}(\bm{\beta}, \bm{\nu}) = \bm{0}$ and
the parametric fixed-point equations $\beta_n = \beta_n^*(p_n, B_n)$ and $\nu_n = \nu_n^*(p_n)$. -/
theorem phiEqZero_iff (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {p B β ν : Fin N → ℝ} (hp : ∀ n : Fin N, 0 ≤ p n) :
    ((∀ n : Fin N, sys.phi1 p B β n = 0) ∧ (∀ n : Fin N, sys.phi2 p ν n = 0)) ↔
      ((∀ n : Fin N, β n = sys.optimalBeta p B n) ∧ (∀ n : Fin N, ν n = sys.optimalNu p n)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [optimalBeta_def, eq_div_iff (sys.add_circuitPower_pos hwf n (hp n)).ne']
      linarith [h1 n, sys.phi1_def p B β n]
    · rw [optimalNu_def, eq_div_iff (sys.add_circuitPower_pos hwf n (hp n)).ne']
      linarith [h2 n, sys.phi2_def p ν n]
  · rintro ⟨hβ, hν⟩
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · have hden := (sys.add_circuitPower_pos hwf n (hp n)).ne'
      rw [phi1_def, hβ n, optimalBeta_def, div_mul_cancel₀ _ hden]; ring
    · have hden := (sys.add_circuitPower_pos hwf n (hp n)).ne'
      rw [phi2_def, hν n, optimalNu_def, one_div_mul_cancel hden]; ring

/-- Squared Euclidean norm $\|\bm{\phi}(\bm{\beta}, \bm{\nu})\|_2^2 :=
\sum_{n \in \mathcal{N}} (\phi_{1,n}^2 + \phi_{2,n}^2)$. -/
def residualSqNorm (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, (sys.phi1 p B β n ^ 2 + sys.phi2 p ν n ^ 2)

/-- Definitional unfolding of `FDMANetwork.residualSqNorm`. -/
theorem residualSqNorm_def (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) :
    sys.residualSqNorm p B β ν = ∑ n : Fin N, (sys.phi1 p B β n ^ 2 + sys.phi2 p ν n ^ 2) := rfl

/-- Euclidean norm $\|\bm{\phi}(\bm{\beta}, \bm{\nu})\|_2 := \sqrt{\|\bm{\phi}\|_2^2}$. -/
def residualNorm (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) : ℝ :=
  Real.sqrt (sys.residualSqNorm p B β ν)

/-- Definitional unfolding of `FDMANetwork.residualNorm`. -/
theorem residualNorm_def (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) :
    sys.residualNorm p B β ν = Real.sqrt (sys.residualSqNorm p B β ν) := rfl

/-- Non-negativity of `FDMANetwork.residualNorm`. -/
theorem residualNorm_nonneg (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) :
    0 ≤ sys.residualNorm p B β ν := Real.sqrt_nonneg _

/-- The squared Euclidean residual norm vanishes iff all components of $\bm{\phi}_1$ and
$\bm{\phi}_2$ vanish. -/
theorem residualSqNorm_eq_zero_iff (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) :
    sys.residualSqNorm p B β ν = 0 ↔
      (∀ n : Fin N, sys.phi1 p B β n = 0) ∧ (∀ n : Fin N, sys.phi2 p ν n = 0) := by
  rw [residualSqNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)]
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩, fun ⟨h1, h2⟩ n _ ↦ by simp [h1 n, h2 n]⟩
  · nlinarith [h n (Finset.mem_univ n), sq_nonneg (sys.phi1 p B β n), sq_nonneg (sys.phi2 p ν n)]
  · nlinarith [h n (Finset.mem_univ n), sq_nonneg (sys.phi1 p B β n), sq_nonneg (sys.phi2 p ν n)]

/-- The Euclidean residual norm vanishes iff all components of $\bm{\phi}_1$ and $\bm{\phi}_2$
vanish. -/
theorem residualNorm_eq_zero_iff (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) :
    sys.residualNorm p B β ν = 0 ↔
      (∀ n : Fin N, sys.phi1 p B β n = 0) ∧ (∀ n : Fin N, sys.phi2 p ν n = 0) := by
  have hnonneg : 0 ≤ sys.residualSqNorm p B β ν := by
    rw [residualSqNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [residualNorm_def, Real.sqrt_eq_zero hnonneg, sys.residualSqNorm_eq_zero_iff]

/-- Parametric fixed-point predicate requiring primal feasibility for $\mathbb{P}_1$, global
optimality for $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$, and the multiplier relations
$\beta_n = \beta_n^*(p_n, B_n)$ and $\nu_n = \nu_n^*(p_n)$. -/
def IsParametricFixedPoint (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) : Prop :=
  sys.IsFeasibleP1 p B ∧ (∀ n : Fin N, β n = sys.optimalBeta p B n) ∧
    sys.IsGlobalOptP3 β ν p B ∧ (∀ n : Fin N, ν n = sys.optimalNu p n)

/-- Definitional unfolding of `FDMANetwork.IsParametricFixedPoint`. -/
theorem isParametricFixedPoint_def (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) :
    sys.IsParametricFixedPoint p B β ν =
      (sys.IsFeasibleP1 p B ∧ (∀ n : Fin N, β n = sys.optimalBeta p B n) ∧
        sys.IsGlobalOptP3 β ν p B ∧ (∀ n : Fin N, ν n = sys.optimalNu p n)) := rfl

/-- Logical equivalence unfolding `FDMANetwork.IsParametricFixedPoint`. -/
@[simp, grind =]
theorem isParametricFixedPoint_iff (sys : FDMANetwork N) (p B β ν : Fin N → ℝ) :
    sys.IsParametricFixedPoint p B β ν ↔
      sys.IsFeasibleP1 p B ∧ (∀ n : Fin N, β n = sys.optimalBeta p B n) ∧
        sys.IsGlobalOptP3 β ν p B ∧ (∀ n : Fin N, ν n = sys.optimalNu p n) := Iff.rfl

/-- Equivalence between `IsParametricFixedPoint` and global optimality for
$\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ together with $\bm{\phi}(\bm{\beta}, \bm{\nu}) = \bm{0}$. -/
theorem isParametricFixedPoint_iff_isGlobalOptP3_and_phiEqZero (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (p B β ν : Fin N → ℝ) :
    sys.IsParametricFixedPoint p B β ν ↔
      sys.IsGlobalOptP3 β ν p B ∧
        (∀ n : Fin N, sys.phi1 p B β n = 0) ∧ (∀ n : Fin N, sys.phi2 p ν n = 0) := by
  constructor
  · rintro ⟨hfeas, hβ, hopt3, hν⟩
    obtain ⟨h1, h2⟩ := (sys.phiEqZero_iff hwf hfeas.1).mpr ⟨hβ, hν⟩
    exact ⟨hopt3, h1, h2⟩
  · rintro ⟨hopt3, h1, h2⟩
    obtain ⟨hβ, hν⟩ := (sys.phiEqZero_iff hwf hopt3.1.1).mp ⟨h1, h2⟩
    exact ⟨hopt3.1, hβ, hopt3, hν⟩

/-- Necessity of `IsParametricFixedPoint` at any global optimum of Problem $\mathbb{P}_2$. -/
theorem isParametricFixedPoint_of_isGlobalOptP2 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    {p B β : Fin N → ℝ} (hopt2 : sys.IsGlobalOptP2 p B β) :
    sys.IsParametricFixedPoint p B β (sys.optimalNu p) := by
  obtain ⟨hβ, _, hopt3⟩ := sys.lemma7_of_isGlobalOptP2 hwf hcond1 hcond2 hbdry hopt2
  exact ⟨hopt2.1.1, hβ, hopt3, fun _ ↦ rfl⟩

/-- Necessity of `IsParametricFixedPoint` at any global optimum of Problem $\mathbb{P}_1$. -/
theorem isParametricFixedPoint_of_isGlobalOptP1 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    {p B : Fin N → ℝ} (hopt1 : sys.IsGlobalOptP1 p B) :
    sys.IsParametricFixedPoint p B (sys.optimalBeta p B) (sys.optimalNu p) :=
  sys.isParametricFixedPoint_of_isGlobalOptP2 hwf hcond1 hcond2 hbdry
    ((sys.isGlobalOptP1_iff_isGlobalOptP2 hwf p B (sys.optimalBeta p B)).mp ⟨hopt1, rfl⟩)

/-! ### 2. Repaired Lemma 8 and Two-User Counterexample (§5.1) -/

/-- When `[Subsingleton (Fin N)]`, `IsParametricFixedPoint` unconditionally implies global
optimality for both $\mathbb{P}_1$ and $\mathbb{P}_2$, without requiring `Condition1`,
`Condition2`, or strict concavity of $f_n$. -/
theorem isGlobalOptP1_of_isParametricFixedPoint_subsingleton (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) [Subsingleton (Fin N)] {p B β ν : Fin N → ℝ}
    (hfp : sys.IsParametricFixedPoint p B β ν) :
    sys.IsGlobalOptP1 p B ∧ sys.IsGlobalOptP2 p B β := by
  rcases hfp with ⟨hfeas, hβ, hopt3, hν⟩
  have hopt1 : sys.IsGlobalOptP1 p B := by
    refine ⟨hfeas, fun p' B' hfeas' ↦ ?_⟩
    by_cases hne : Nonempty (Fin N)
    · obtain ⟨n₀⟩ := hne
      have huniq_fin : ∀ n : Fin N, n = n₀ := fun n ↦ Subsingleton.elim n n₀
      have hle_sum := hopt3.2 p' B' hfeas'
      have hval_self : sys.objP3 β ν p B = 0 := by
        rw [objP3_def]; refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hden := (sys.add_circuitPower_pos hwf n (hfeas.1 n)).ne'
        rw [parametricTermP3_def, hβ n, optimalBeta_def, div_mul_cancel₀ _ hden, sub_self, mul_zero]
      have hterm' : sys.objP3 β ν p' B' = sys.parametricTermP3 n₀ (β n₀) (ν n₀) (p' n₀) (B' n₀) :=
        Finset.sum_eq_single n₀ (fun n _ hne0 ↦ absurd (huniq_fin n) hne0)
          (fun hnot ↦ absurd (Finset.mem_univ n₀) hnot)
      rw [hval_self, hterm', parametricTermP3_def] at hle_sum
      have hν_pos : 0 < ν n₀ := hν n₀ ▸ sys.optimalNu_pos hwf n₀ (hfeas.1 n₀)
      have hdiff := nonpos_of_mul_nonpos_right hle_sum hν_pos
      have hratio :
          sys.weightedUtility n₀ (p' n₀) (B' n₀) / (p' n₀ + sys.circuitPower n₀) ≤ β n₀ :=
        (div_le_iff₀ (sys.add_circuitPower_pos hwf n₀ (hfeas'.1 n₀))).mpr (by linarith)
      have hobj_eq' : sys.weightedSumUEE p' B' =
          sys.weightedUtility n₀ (p' n₀) (B' n₀) / (p' n₀ + sys.circuitPower n₀) := by
        simp only [weightedSumUEE_def, priorityWeight_mul_userUEE]
        exact Finset.sum_eq_single n₀ (fun n _ hne0 ↦ absurd (huniq_fin n) hne0)
          (fun hnot ↦ absurd (Finset.mem_univ n₀) hnot)
      have hobj_eq : sys.weightedSumUEE p B = β n₀ := by
        simp only [weightedSumUEE_def, priorityWeight_mul_userUEE, ← optimalBeta_def, ← hβ]
        exact Finset.sum_eq_single n₀ (fun n _ hne0 ↦ absurd (huniq_fin n) hne0)
          (fun hnot ↦ absurd (Finset.mem_univ n₀) hnot)
      rwa [hobj_eq', hobj_eq]
    · have _ : IsEmpty (Fin N) := not_nonempty_iff.mp hne
      simp [weightedSumUEE_def]
  exact ⟨hopt1, (sys.isGlobalOptP1_iff_isGlobalOptP2 hwf p B β).mp ⟨hopt1, funext hβ⟩⟩

/-- Single-user equivalence between `IsParametricFixedPoint` and global optimality for
$\mathbb{P}_2$ with $\nu_n = \nu_n^*(p_n)$ when `[Subsingleton (Fin N)]`. -/
theorem lemma8_iff_subsingleton (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    [Subsingleton (Fin N)] (p B β ν : Fin N → ℝ) :
    sys.IsParametricFixedPoint p B β ν ↔
      (sys.IsGlobalOptP2 p B β ∧ ∀ n : Fin N, ν n = sys.optimalNu p n) :=
  ⟨fun hfp ↦ ⟨(sys.isGlobalOptP1_of_isParametricFixedPoint_subsingleton hwf hfp).2, hfp.2.2.2⟩,
   fun ⟨hopt2, hν⟩ ↦
     funext hν ▸ sys.isParametricFixedPoint_of_isGlobalOptP2 hwf hcond1 hcond2 hbdry hopt2⟩

/-- Under `IsWellFormed`, `Condition1`, `Condition2`, `HasBoundaryContinuity`, and strict concavity
of each $f_n$ on $(0, \infty)$, if $\mathbb{P}_1$ admits a global maximum and the fixed-point
parameters $(\bm{\beta}, \bm{\nu})$ of `IsParametricFixedPoint` are unique, then
`IsParametricFixedPoint p B β ν` holds iff `IsGlobalOptP2 p B β` and
`∀ n, ν n = sys.optimalNu p n`. -/
theorem lemma8_iff_of_unique_fixedPoint (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    (hstrict : ∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (hex : ∃ pOpt BOpt : Fin N → ℝ, sys.IsGlobalOptP1 pOpt BOpt)
    (huniq : ∀ p₁ B₁ β₁ ν₁ p₂ B₂ β₂ ν₂ : Fin N → ℝ,
      sys.IsParametricFixedPoint p₁ B₁ β₁ ν₁ →
        sys.IsParametricFixedPoint p₂ B₂ β₂ ν₂ → β₁ = β₂ ∧ ν₁ = ν₂)
    (p B β ν : Fin N → ℝ) :
    sys.IsParametricFixedPoint p B β ν ↔
      (sys.IsGlobalOptP2 p B β ∧ ∀ n : Fin N, ν n = sys.optimalNu p n) := by
  constructor
  · intro hfp
    obtain ⟨pOpt, BOpt, hopt1⟩ := hex
    have hfpOpt := sys.isParametricFixedPoint_of_isGlobalOptP1 hwf hcond1 hcond2 hbdry hopt1
    obtain ⟨hβ_eq, hν_eq⟩ := huniq p B β ν pOpt BOpt (sys.optimalBeta pOpt BOpt)
      (sys.optimalNu pOpt) hfp hfpOpt
    have hν_pos : ∀ n : Fin N, 0 < ν n := fun n ↦
      hfp.2.2.2 n ▸ sys.optimalNu_pos hwf n (hfp.1.1 n)
    have hopt3_opt : sys.IsGlobalOptP3 β ν pOpt BOpt := by
      simpa only [← hβ_eq, ← hν_eq] using hfpOpt.2.2.1
    obtain ⟨rfl, rfl⟩ := sys.isGlobalOptP3_unique hwf hcond1 hcond2 hstrict hbdry hν_pos
      hfp.2.2.1 hopt3_opt
    exact ⟨(sys.isGlobalOptP1_iff_isGlobalOptP2 hwf p B β).mp ⟨hopt1, hβ_eq⟩, hfp.2.2.2⟩
  · rintro ⟨hopt2, hν⟩
    exact funext hν ▸ sys.isParametricFixedPoint_of_isGlobalOptP2 hwf hcond1 hcond2 hbdry hopt2

end FDMANetwork

/-! ### 3. Appendix A Envelope Theorem and Partial Derivatives (§5.2 & App. A) -/

/-- One-dimensional Fermat/Danskin sandwich lemma on a neighborhood: if eventually near $t_0$,
$0 \le V(t) - V(t_0) - (t - t_0) L \le (t - t_0) e(t)$ with $e(t) \to 0$ as $t \to t_0$, then
`HasDerivAt V L t₀`. -/
private lemma hasDerivAt_of_eventually_nonneg_sandwich {V err : ℝ → ℝ} {t₀ L : ℝ}
    (herr : Tendsto err (𝓝 t₀) (𝓝 0))
    (hlo : ∀ᶠ t in 𝓝 t₀, 0 ≤ V t - V t₀ - (t - t₀) * L)
    (hhi : ∀ᶠ t in 𝓝 t₀, V t - V t₀ - (t - t₀) * L ≤ (t - t₀) * err t) :
    HasDerivAt V L t₀ := by
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_zero_iff_norm_tendsto_zero.mp herr) (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hlo, hhi] with t hlo_t hhi_t
  simp only [Real.norm_eq_abs, smul_eq_mul]
  by_cases ht : t = t₀
  · subst ht; simp
  · have ht_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht)
    have habs_le : |V t - V t₀ - (t - t₀) * L| ≤ |t - t₀| * |err t| := by
      rw [abs_of_nonneg hlo_t, ← abs_mul]; exact hhi_t.trans (le_abs_self _)
    exact (mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr ht_pos.le)).trans_eq
      (inv_mul_cancel_left₀ ht_pos.ne' _)

namespace FDMANetwork

variable {N : ℕ}

/-- Fixed-primal partial derivative of $\phi_{1,n}$ with respect to $\beta_n$, holding the primal
allocation $(\bm{p}, \bm{B})$ constant while varying only $\beta_n$. -/
theorem deriv_phi1_beta (sys : FDMANetwork N) (p B β : Fin N → ℝ) (n : Fin N) :
    deriv (fun b : ℝ ↦ sys.phi1 p B (Function.update β n b) n) (β n) =
      p n + sys.circuitPower n := by
  have hfun : (fun b : ℝ ↦ sys.phi1 p B (Function.update β n b) n) =
      fun b : ℝ ↦ -sys.weightedUtility n (p n) (B n) + b * (p n + sys.circuitPower n) := by
    ext b; simp [phi1_def]
  rw [hfun]
  have hd : HasDerivAt
      (fun b : ℝ ↦ -sys.weightedUtility n (p n) (B n) + b * (p n + sys.circuitPower n))
      (p n + sys.circuitPower n) (β n) := by
    simpa using ((hasDerivAt_id (β n)).mul_const (p n + sys.circuitPower n)).const_add
      (-sys.weightedUtility n (p n) (B n))
  exact hd.deriv

/-- Fixed-primal partial derivative of $\phi_{2,n}$ with respect to $\nu_n$, holding the power
vector $\bm{p}$ constant while varying only $\nu_n$. -/
theorem deriv_phi2_nu (sys : FDMANetwork N) (p ν : Fin N → ℝ) (n : Fin N) :
    deriv (fun v : ℝ ↦ sys.phi2 p (Function.update ν n v) n) (ν n) =
      p n + sys.circuitPower n := by
  have hfun : (fun v : ℝ ↦ sys.phi2 p (Function.update ν n v) n) =
      fun v : ℝ ↦ -1 + v * (p n + sys.circuitPower n) := by
    ext v; simp [phi2_def]
  rw [hfun]
  have hd : HasDerivAt (fun v : ℝ ↦ -1 + v * (p n + sys.circuitPower n))
      (p n + sys.circuitPower n) (ν n) := by
    simpa using ((hasDerivAt_id (ν n)).mul_const (p n + sys.circuitPower n)).const_add (-1 : ℝ)
  exact hd.deriv

private lemma objP3_update_beta_sub (sys : FDMANetwork N) (β₀ ν₀ p B : Fin N → ℝ)
    (n : Fin N) (t : ℝ) :
    sys.objP3 (Function.update β₀ n t) ν₀ p B - sys.objP3 β₀ ν₀ p B =
      (t - β₀ n) * (-ν₀ n * (p n + sys.circuitPower n)) := by
  simp only [objP3_def, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [Function.update_of_ne hkn])
    (fun h ↦ absurd (Finset.mem_univ n) h)]
  simp only [Function.update_self, parametricTermP3_def]; ring

private lemma objP3_update_nu_sub (sys : FDMANetwork N) (β₀ ν₀ p B : Fin N → ℝ)
    (n : Fin N) (t : ℝ) :
    sys.objP3 β₀ (Function.update ν₀ n t) p B - sys.objP3 β₀ ν₀ p B =
      (t - ν₀ n) * (sys.weightedUtility n (p n) (B n) - β₀ n * (p n + sys.circuitPower n)) := by
  simp only [objP3_def, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [Function.update_of_ne hkn])
    (fun h ↦ absurd (Finset.mem_univ n) h)]
  simp only [Function.update_self, parametricTermP3_def]; ring

/-- Value-function envelope derivative with respect to $\beta_n$: along any optimal primal
selection $t \mapsto (\bm{p}^{\#}(t), \bm{B}^{\#}(t))$ of
$\mathbb{P}_3(\mathrm{update}\ \bm{\beta}_0\ n\ t, \bm{\nu}_0)$ whose $n$-th power coordinate is
continuous at $\beta_{0,n}$, the optimal value function has derivative
$-\nu_{0,n} (p_n^{\#}(\beta_{0,n}) + p_n^{\mathrm{cir}})$ at $\beta_{0,n}$, without assuming
differentiability of $(\bm{p}^{\#}, \bm{B}^{\#})$. -/
theorem hasDerivAt_objP3_beta_of_isGlobalOptP3 (sys : FDMANetwork N)
    (β₀ ν₀ : Fin N → ℝ) (n : Fin N) {pPath BPath : ℝ → Fin N → ℝ}
    (hopt : ∀ t : ℝ, sys.IsGlobalOptP3 (Function.update β₀ n t) ν₀ (pPath t) (BPath t))
    (hcont_p : ContinuousAt (fun t : ℝ ↦ pPath t n) (β₀ n)) :
    HasDerivAt
      (fun t : ℝ ↦ sys.objP3 (Function.update β₀ n t) ν₀ (pPath t) (BPath t))
      (-ν₀ n * (pPath (β₀ n) n + sys.circuitPower n)) (β₀ n) := by
  have hopt0 : sys.IsGlobalOptP3 β₀ ν₀ (pPath (β₀ n)) (BPath (β₀ n)) := by
    simpa only [Function.update_eq_self] using hopt (β₀ n)
  have herr : Tendsto (fun t : ℝ ↦ -ν₀ n * (pPath t n - pPath (β₀ n) n)) (𝓝 (β₀ n)) (𝓝 0) := by
    simpa using (hcont_p.tendsto.sub_const (pPath (β₀ n) n)).const_mul (-ν₀ n)
  refine hasDerivAt_of_eventually_nonneg_sandwich herr (Eventually.of_forall fun t ↦ ?_)
    (Eventually.of_forall fun t ↦ ?_)
  · have hle := (hopt t).2 (pPath (β₀ n)) (BPath (β₀ n)) hopt0.1
    have hsub := sys.objP3_update_beta_sub β₀ ν₀ (pPath (β₀ n)) (BPath (β₀ n)) n t
    simp only [Function.update_eq_self]; linarith
  · have hle := hopt0.2 (pPath t) (BPath t) (hopt t).1
    have hsub := sys.objP3_update_beta_sub β₀ ν₀ (pPath t) (BPath t) n t
    simp only [Function.update_eq_self]
    linarith [show (t - β₀ n) * (-ν₀ n * (pPath t n + sys.circuitPower n)) -
        (t - β₀ n) * (-ν₀ n * (pPath (β₀ n) n + sys.circuitPower n)) =
      (t - β₀ n) * (-ν₀ n * (pPath t n - pPath (β₀ n) n)) by ring]

/-- Value-function envelope derivative with respect to $\nu_n$: along any optimal primal selection
$t \mapsto (\bm{p}^{\#}(t), \bm{B}^{\#}(t))$ of
$\mathbb{P}_3(\bm{\beta}_0, \mathrm{update}\ \bm{\nu}_0\ n\ t)$ such that $p_n^{\#}(t)$ and
$F_n(p_n^{\#}(t), B_n^{\#}(t))$ are continuous at $\nu_{0,n}$, the optimal value function has
derivative $F_n(p_n^{\#}(\nu_{0,n}), B_n^{\#}(\nu_{0,n})) - \beta_{0,n} (p_n^{\#}(\nu_{0,n}) +
p_n^{\mathrm{cir}})$ at $\nu_{0,n}$, without assuming differentiability of $(\bm{p}^{\#},
\bm{B}^{\#})$. -/
theorem hasDerivAt_objP3_nu_of_isGlobalOptP3 (sys : FDMANetwork N)
    (β₀ ν₀ : Fin N → ℝ) (n : Fin N) {pPath BPath : ℝ → Fin N → ℝ}
    (hopt : ∀ t : ℝ, sys.IsGlobalOptP3 β₀ (Function.update ν₀ n t) (pPath t) (BPath t))
    (hcont_p : ContinuousAt (fun t : ℝ ↦ pPath t n) (ν₀ n))
    (hcont_F : ContinuousAt (fun t : ℝ ↦ sys.weightedUtility n (pPath t n) (BPath t n)) (ν₀ n)) :
    HasDerivAt
      (fun t : ℝ ↦ sys.objP3 β₀ (Function.update ν₀ n t) (pPath t) (BPath t))
      (sys.weightedUtility n (pPath (ν₀ n) n) (BPath (ν₀ n) n) -
        β₀ n * (pPath (ν₀ n) n + sys.circuitPower n)) (ν₀ n) := by
  have hopt0 : sys.IsGlobalOptP3 β₀ ν₀ (pPath (ν₀ n)) (BPath (ν₀ n)) := by
    simpa only [Function.update_eq_self] using hopt (ν₀ n)
  let g : ℝ → ℝ := fun t ↦
    sys.weightedUtility n (pPath t n) (BPath t n) - β₀ n * (pPath t n + sys.circuitPower n)
  have hg_cont : ContinuousAt g (ν₀ n) :=
    hcont_F.sub (continuousAt_const.mul (hcont_p.add continuousAt_const))
  have herr : Tendsto (fun t : ℝ ↦ g t - g (ν₀ n)) (𝓝 (ν₀ n)) (𝓝 0) := by
    simpa using hg_cont.tendsto.sub_const (g (ν₀ n))
  refine hasDerivAt_of_eventually_nonneg_sandwich herr (Eventually.of_forall fun t ↦ ?_)
    (Eventually.of_forall fun t ↦ ?_)
  · have hle := (hopt t).2 (pPath (ν₀ n)) (BPath (ν₀ n)) hopt0.1
    have hsub := sys.objP3_update_nu_sub β₀ ν₀ (pPath (ν₀ n)) (BPath (ν₀ n)) n t
    simp only [Function.update_eq_self]; linarith
  · have hle := hopt0.2 (pPath t) (BPath t) (hopt t).1
    have hsub := sys.objP3_update_nu_sub β₀ ν₀ (pPath t) (BPath t) n t
    simp only [Function.update_eq_self]
    linarith [show (t - ν₀ n) * g t - (t - ν₀ n) * g (ν₀ n) = (t - ν₀ n) * (g t - g (ν₀ n)) by
      ring]

/-- Single-user varying-optimum envelope derivative of $\phi_{1,n}$ with respect to $\beta_n$:
when `[Subsingleton (Fin N)]` and $\nu_{0,n} > 0$, along any primal path
$b \mapsto (\bm{p}^{\#}(b), \bm{B}^{\#}(b))$ that is globally optimal for
$\mathbb{P}_3(\mathrm{update}\ \bm{\beta}_0\ n\ b, \bm{\nu}_0)$ near $\beta_{0,n}$ and has
$p_n^{\#}(b)$ continuous at $\beta_{0,n}$, the composite residual
$b \mapsto \phi_{1,n}(\bm{p}^{\#}(b), \bm{B}^{\#}(b), \mathrm{update}\ \bm{\beta}_0\ n\ b)$ has
derivative $p_n^{\#}(\beta_{0,n}) + p_n^{\mathrm{cir}}$ at $\beta_{0,n}$, without requiring
differentiability of $(\bm{p}^{\#}, \bm{B}^{\#})$. -/
theorem hasDerivAt_phi1_beta_along_optP3_subsingleton (sys : FDMANetwork N)
    [Subsingleton (Fin N)] {β₀ ν₀ : Fin N → ℝ} (n : Fin N) (hν : 0 < ν₀ n)
    {pPath BPath : ℝ → Fin N → ℝ}
    (hopt : ∀ᶠ b in 𝓝 (β₀ n), sys.IsGlobalOptP3 (Function.update β₀ n b) ν₀ (pPath b) (BPath b))
    (hcont_p : ContinuousAt (fun b : ℝ ↦ pPath b n) (β₀ n)) :
    HasDerivAt
      (fun b : ℝ ↦ sys.phi1 (pPath b) (BPath b) (Function.update β₀ n b) n)
      (pPath (β₀ n) n + sys.circuitPower n) (β₀ n) := by
  have hopt0 : sys.IsGlobalOptP3 β₀ ν₀ (pPath (β₀ n)) (BPath (β₀ n)) := by
    simpa only [Function.update_eq_self] using hopt.self_of_nhds
  have herr : Tendsto (fun b : ℝ ↦ -ν₀ n * (pPath b n - pPath (β₀ n) n)) (𝓝 (β₀ n)) (𝓝 0) := by
    simpa using (hcont_p.tendsto.sub_const (pPath (β₀ n) n)).const_mul (-ν₀ n)
  have hobj_deriv : HasDerivAt
      (fun b : ℝ ↦ sys.objP3 (Function.update β₀ n b) ν₀ (pPath b) (BPath b))
      (-ν₀ n * (pPath (β₀ n) n + sys.circuitPower n)) (β₀ n) := by
    refine hasDerivAt_of_eventually_nonneg_sandwich herr ?_ ?_
    · filter_upwards [hopt] with b hb
      have hle := hb.2 (pPath (β₀ n)) (BPath (β₀ n)) hopt0.1
      have hsub := sys.objP3_update_beta_sub β₀ ν₀ (pPath (β₀ n)) (BPath (β₀ n)) n b
      simp only [Function.update_eq_self]; linarith
    · filter_upwards [hopt] with b hb
      have hle := hopt0.2 (pPath b) (BPath b) hb.1
      have hsub := sys.objP3_update_beta_sub β₀ ν₀ (pPath b) (BPath b) n b
      simp only [Function.update_eq_self]
      linarith [show (b - β₀ n) * (-ν₀ n * (pPath b n + sys.circuitPower n)) -
          (b - β₀ n) * (-ν₀ n * (pPath (β₀ n) n + sys.circuitPower n)) =
        (b - β₀ n) * (-ν₀ n * (pPath b n - pPath (β₀ n) n)) by ring]
  have hscale : HasDerivAt
      (fun b : ℝ ↦ -(1 / ν₀ n) * sys.objP3 (Function.update β₀ n b) ν₀ (pPath b) (BPath b))
      (pPath (β₀ n) n + sys.circuitPower n) (β₀ n) :=
    (hobj_deriv.const_mul (-(1 / ν₀ n))).congr_deriv (by field_simp [hν.ne'])
  have hfn :
      (fun b : ℝ ↦ -(1 / ν₀ n) * sys.objP3 (Function.update β₀ n b) ν₀ (pPath b) (BPath b)) =
        fun b : ℝ ↦ sys.phi1 (pPath b) (BPath b) (Function.update β₀ n b) n := by
    ext b
    have hsum : sys.objP3 (Function.update β₀ n b) ν₀ (pPath b) (BPath b) =
        sys.parametricTermP3 n b (ν₀ n) (pPath b n) (BPath b n) := by
      rw [objP3_def, Finset.sum_eq_single n
        (fun k _ hkn ↦ absurd (Subsingleton.elim k n) hkn)
        (fun hnot ↦ absurd (Finset.mem_univ n) hnot)]
      simp
    rw [hsum, parametricTermP3_def, phi1_def, Function.update_self]
    field_simp [hν.ne']; ring
  rwa [hfn] at hscale

/-- Single-user varying-optimum derivative of $\phi_{2,n}$ with respect to $\nu_n$: when
`[Subsingleton (Fin N)]` and $\nu_{0,n} > 0$ under `IsWellFormed`, `Condition1`, `Condition2`,
`HasBoundaryContinuity`, and strict concavity of $f_k$, positive rescaling of $\nu_n$ preserves
the unique global maximizer of $\mathbb{P}_3(\bm{\beta}_0, \mathrm{update}\ \bm{\nu}_0\ n\ v)$, so
$v \mapsto \phi_{2,n}(\bm{p}^{\#}(v), \mathrm{update}\ \bm{\nu}_0\ n\ v)$ has derivative
$p_n^{\#}(\nu_{0,n}) + p_n^{\mathrm{cir}}$ at $\nu_{0,n}$. -/
theorem hasDerivAt_phi2_nu_along_optP3_subsingleton (sys : FDMANetwork N)
    [Subsingleton (Fin N)] (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1)
    (hcond2 : sys.Condition2) (hbdry : sys.HasBoundaryContinuity)
    (hstrict : ∀ k : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun k))
    {β₀ ν₀ : Fin N → ℝ} (n : Fin N) (hν : 0 < ν₀ n) {pPath BPath : ℝ → Fin N → ℝ}
    (hopt : ∀ᶠ v in 𝓝 (ν₀ n), sys.IsGlobalOptP3 β₀ (Function.update ν₀ n v) (pPath v) (BPath v)) :
    HasDerivAt
      (fun v : ℝ ↦ sys.phi2 (pPath v) (Function.update ν₀ n v) n)
      (pPath (ν₀ n) n + sys.circuitPower n) (ν₀ n) := by
  have hopt0 : sys.IsGlobalOptP3 β₀ ν₀ (pPath (ν₀ n)) (BPath (ν₀ n)) := by
    simpa only [Function.update_eq_self] using hopt.self_of_nhds
  have hν_all : ∀ k : Fin N, 0 < ν₀ k := fun k ↦ Subsingleton.elim k n ▸ hν
  have hev : (fun v : ℝ ↦ sys.phi2 (pPath v) (Function.update ν₀ n v) n) =ᶠ[𝓝 (ν₀ n)]
      fun v : ℝ ↦ -1 + v * (pPath (ν₀ n) n + sys.circuitPower n) := by
    filter_upwards [hopt, Ioi_mem_nhds hν] with v hv_opt hv_pos
    have hsingle : ∀ (ν' p B : Fin N → ℝ),
        sys.objP3 β₀ ν' p B =
          ν' n * (sys.weightedUtility n (p n) (B n) - β₀ n * (p n + sys.circuitPower n)) := by
      intro ν' p B
      rw [objP3_def, Finset.sum_eq_single n
        (fun k _ hkn ↦ absurd (Subsingleton.elim k n) hkn)
        (fun hnot ↦ absurd (Finset.mem_univ n) hnot), parametricTermP3_def]
    have hv_opt_base : sys.IsGlobalOptP3 β₀ ν₀ (pPath v) (BPath v) := by
      refine ⟨hv_opt.1, fun p' B' hfeas' ↦ ?_⟩
      have hle := hv_opt.2 p' B' hfeas'
      rw [hsingle, hsingle, Function.update_self] at hle
      have hterm_le :
          sys.weightedUtility n (p' n) (B' n) - β₀ n * (p' n + sys.circuitPower n) ≤
            sys.weightedUtility n (pPath v n) (BPath v n) -
              β₀ n * (pPath v n + sys.circuitPower n) :=
        le_of_mul_le_mul_left hle hv_pos
      rw [hsingle, hsingle]
      exact mul_le_mul_of_nonneg_left hterm_le hν.le
    obtain ⟨hp_eq, _⟩ := sys.isGlobalOptP3_unique hwf hcond1 hcond2 hstrict hbdry hν_all
      hv_opt_base hopt0
    simp [phi2_def, hp_eq]
  have hd_lin : HasDerivAt
      (fun v : ℝ ↦ -1 + v * (pPath (ν₀ n) n + sys.circuitPower n))
      (pPath (ν₀ n) n + sys.circuitPower n) (ν₀ n) := by
    simpa using ((hasDerivAt_id (ν₀ n)).mul_const (pPath (ν₀ n) n + sys.circuitPower n)).const_add
      (-1 : ℝ)
  exact hd_lin.congr_of_eventuallyEq hev

/-- KKT stationarity cancellation for a per-user Lagrangian summand along a differentiable primal
and parameter path $t \mapsto (p_n(t), B_n(t), \beta_n(t), \nu_n(t))$ at fixed dual multipliers
$(\tau_n, \lambda)$. -/
theorem hasDerivAt_lagrangianUserTerm_along_path (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond2 : sys.Condition2) (n : Fin N)
    {βn νn pPath BPath : ℝ → ℝ} {τn lam t₀ βn' νn' pn' Bn' : ℝ}
    (hp_pos : 0 ≤ pPath t₀) (hB_pos : 0 < BPath t₀)
    (hrs : 0 < sys.secrecyRate n (pPath t₀) (BPath t₀))
    (hβ_deriv : HasDerivAt βn βn' t₀) (hν_deriv : HasDerivAt νn νn' t₀)
    (hp_deriv : HasDerivAt pPath pn' t₀) (hB_deriv : HasDerivAt BPath Bn' t₀)
    (hstat_p : deriv (fun pn ↦ sys.lagrangianUserTerm n (βn t₀) (νn t₀) τn lam pn (BPath t₀))
      (pPath t₀) = 0)
    (hstat_B : deriv (fun Bn ↦ sys.lagrangianUserTerm n (βn t₀) (νn t₀) τn lam (pPath t₀) Bn)
      (BPath t₀) = 0) :
    HasDerivAt
      (fun t ↦ sys.lagrangianUserTerm n (βn t) (νn t) τn lam (pPath t) (BPath t))
      (νn' * (-(sys.weightedUtility n (pPath t₀) (BPath t₀) -
          βn t₀ * (pPath t₀ + sys.circuitPower n))) +
        νn t₀ * (βn' * (pPath t₀ + sys.circuitPower n))) t₀ := by
  have hpB : HasDerivAt (fun t : ℝ ↦ (pPath t, BPath t)) (pn', Bn') t₀ :=
    hp_deriv.prodMk hB_deriv
  have hF_diff : DifferentiableAt ℝ
      (fun w : ℝ × ℝ ↦ sys.weightedUtility n w.1 w.2) (pPath t₀, BPath t₀) :=
    (differentiableAt_const (sys.priorityWeight n)).fun_mul
      (sys.differentiableAt_utility_secrecyRate hwf hcond2 n hp_pos hB_pos hrs)
  have hr_diff := sys.differentiableAt_transmissionRate hwf n (z := (pPath t₀, BPath t₀))
    hp_pos hB_pos
  have hF_t := hF_diff.hasFDerivAt.comp_hasDerivAt t₀ hpB
  have hr_t := hr_diff.hasFDerivAt.comp_hasDerivAt t₀ hpB
  have hL_diff := sys.differentiableAt_lagrangianUserTerm hwf hcond2 n (βn t₀) (νn t₀) τn lam
    (z := (pPath t₀, BPath t₀)) hp_pos hB_pos hrs
  have hfd_L0 :
      fderiv ℝ (fun w : ℝ × ℝ ↦ sys.lagrangianUserTerm n (βn t₀) (νn t₀) τn lam w.1 w.2)
        (pPath t₀, BPath t₀) (pn', Bn') = 0 := by
    rw [fderiv_prod_apply_eq_deriv_add_deriv hL_diff]; dsimp only
    rw [hstat_p, hstat_B, zero_mul, zero_mul, add_zero]
  have hterm_diff := hL_diff.hasFDerivAt.comp_hasDerivAt t₀ hpB
  have htau := ((hasDerivAt_const t₀ (sys.minRate n)).sub hr_t).const_mul τn
  have hlam := hB_deriv.const_mul lam
  have hdirect : HasDerivAt
      (fun t ↦ sys.lagrangianUserTerm n (βn t) (νn t) τn lam (pPath t) (BPath t))
      (-(νn' * (sys.weightedUtility n (pPath t₀) (BPath t₀) -
          βn t₀ * (pPath t₀ + sys.circuitPower n)) +
          νn t₀ * (fderiv ℝ (fun w : ℝ × ℝ ↦ sys.weightedUtility n w.1 w.2)
              (pPath t₀, BPath t₀) (pn', Bn') -
            (βn' * (pPath t₀ + sys.circuitPower n) + βn t₀ * pn'))) +
        τn * (0 - fderiv ℝ (fun w : ℝ × ℝ ↦ sys.transmissionRate n w.1 w.2)
          (pPath t₀, BPath t₀) (pn', Bn')) + lam * Bn') t₀ := by
    have hpar := hν_deriv.mul (hF_t.sub (hβ_deriv.mul (hp_deriv.add_const (sys.circuitPower n))))
    convert (hpar.neg.add htau).add hlam using 1
    · ext t; simp [lagrangianUserTerm_def, parametricTermP3_def]
    · simp
  have hL_const : HasDerivAt
      (fun t ↦ sys.lagrangianUserTerm n (βn t₀) (νn t₀) τn lam (pPath t) (BPath t))
      (-(νn t₀ * (fderiv ℝ (fun w : ℝ × ℝ ↦ sys.weightedUtility n w.1 w.2)
          (pPath t₀, BPath t₀) (pn', Bn') - βn t₀ * pn')) +
        τn * (0 - fderiv ℝ (fun w : ℝ × ℝ ↦ sys.transmissionRate n w.1 w.2)
          (pPath t₀, BPath t₀) (pn', Bn')) + lam * Bn') t₀ := by
    have hpar :=
      (hF_t.sub ((hp_deriv.add_const (sys.circuitPower n)).const_mul (βn t₀))).const_mul (νn t₀)
    convert (hpar.neg.add htau).add hlam using 1
    ext t; simp [lagrangianUserTerm_def, parametricTermP3_def]
  have hL_val := hfd_L0 ▸ hterm_diff.unique hL_const
  exact hdirect.congr_deriv (by linarith [hL_val])

/-! ### 4. Algorithm 1 Initialization, Repaired vs. Inverted Step, and Zero-Residual Optimality -/

/-- Initial parameter vector $\bm{\beta}^{(0)} := \bm{\beta}^*(\bm{p}_0, \bm{B}_0)$ from an initial
allocation $(\bm{p}_0, \bm{B}_0)$. -/
def algo1InitBeta (sys : FDMANetwork N) (p₀ B₀ : Fin N → ℝ) : Fin N → ℝ := sys.optimalBeta p₀ B₀

/-- Definitional unfolding of `FDMANetwork.algo1InitBeta`. -/
theorem algo1InitBeta_def (sys : FDMANetwork N) (p₀ B₀ : Fin N → ℝ) :
    sys.algo1InitBeta p₀ B₀ = sys.optimalBeta p₀ B₀ := rfl

/-- Pointwise evaluation of `FDMANetwork.algo1InitBeta`. -/
@[simp]
theorem algo1InitBeta_apply (sys : FDMANetwork N) (p₀ B₀ : Fin N → ℝ) (n : Fin N) :
    sys.algo1InitBeta p₀ B₀ n = sys.optimalBeta p₀ B₀ n := rfl

/-- Initial multiplier vector $\bm{\nu}^{(0)} := \bm{\nu}^*(\bm{p}_0)$ from an initial power
vector $\bm{p}_0$. -/
def algo1InitNu (sys : FDMANetwork N) (p₀ : Fin N → ℝ) : Fin N → ℝ := sys.optimalNu p₀

/-- Definitional unfolding of `FDMANetwork.algo1InitNu`. -/
theorem algo1InitNu_def (sys : FDMANetwork N) (p₀ : Fin N → ℝ) :
    sys.algo1InitNu p₀ = sys.optimalNu p₀ := rfl

/-- Pointwise evaluation of `FDMANetwork.algo1InitNu`. -/
@[simp]
theorem algo1InitNu_apply (sys : FDMANetwork N) (p₀ : Fin N → ℝ) (n : Fin N) :
    sys.algo1InitNu p₀ n = sys.optimalNu p₀ n := rfl

/-- Repaired diagonal modified Newton update for $\beta_n$ with step size $\zeta$:
$\beta_n - \zeta \phi_{1,n} / (p_n + p_n^{\mathrm{cir}})$. -/
def newtonStepBeta (sys : FDMANetwork N) (p B β : Fin N → ℝ) (ζ : ℝ) (n : Fin N) : ℝ :=
  β n - ζ * sys.phi1 p B β n / (p n + sys.circuitPower n)

/-- Definitional unfolding of `FDMANetwork.newtonStepBeta`. -/
theorem newtonStepBeta_def (sys : FDMANetwork N) (p B β : Fin N → ℝ) (ζ : ℝ) (n : Fin N) :
    sys.newtonStepBeta p B β ζ n = β n - ζ * sys.phi1 p B β n / (p n + sys.circuitPower n) := rfl

/-- Repaired diagonal modified Newton update for $\nu_n$ with step size $\zeta$:
$\nu_n - \zeta \phi_{2,n} / (p_n + p_n^{\mathrm{cir}})$. -/
def newtonStepNu (sys : FDMANetwork N) (p ν : Fin N → ℝ) (ζ : ℝ) (n : Fin N) : ℝ :=
  ν n - ζ * sys.phi2 p ν n / (p n + sys.circuitPower n)

/-- Definitional unfolding of `FDMANetwork.newtonStepNu`. -/
theorem newtonStepNu_def (sys : FDMANetwork N) (p ν : Fin N → ℝ) (ζ : ℝ) (n : Fin N) :
    sys.newtonStepNu p ν ζ n = ν n - ζ * sys.phi2 p ν n / (p n + sys.circuitPower n) := rfl

/-- Full repaired diagonal Newton step ($\zeta = 1$) for $\beta_n$ at fixed $(p_n, B_n)$ recovers
`sys.optimalBeta p B n`. -/
theorem newtonStepBeta_one (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (p B β : Fin N → ℝ) (n : Fin N) (hp : 0 ≤ p n) :
    sys.newtonStepBeta p B β 1 n = sys.optimalBeta p B n := by
  have hden := (sys.add_circuitPower_pos hwf n hp).ne'
  simp only [newtonStepBeta_def, phi1_def, optimalBeta_def, one_mul]; field_simp [hden]; ring

/-- Full repaired diagonal Newton step ($\zeta = 1$) for $\nu_n$ at fixed $p_n$ recovers
`sys.optimalNu p n`. -/
theorem newtonStepNu_one (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (p ν : Fin N → ℝ) (n : Fin N) (hp : 0 ≤ p n) :
    sys.newtonStepNu p ν 1 n = sys.optimalNu p n := by
  have hden := (sys.add_circuitPower_pos hwf n hp).ne'
  simp only [newtonStepNu_def, phi2_def, optimalNu_def, one_mul]; field_simp [hden]; ring

/-- Literal inverted step ratio $\bm{\sigma}_1[n] := -(p_n + p_n^{\mathrm{cir}}) / \phi_{1,n}$. -/
def invertedSigma1 (sys : FDMANetwork N) (p B β : Fin N → ℝ) (n : Fin N) : ℝ :=
  -(p n + sys.circuitPower n) / sys.phi1 p B β n

/-- Definitional unfolding of `FDMANetwork.invertedSigma1`. -/
theorem invertedSigma1_def (sys : FDMANetwork N) (p B β : Fin N → ℝ) (n : Fin N) :
    sys.invertedSigma1 p B β n = -(p n + sys.circuitPower n) / sys.phi1 p B β n := rfl

/-- Literal inverted step ratio $\bm{\sigma}_2[n] := -(p_n + p_n^{\mathrm{cir}}) / \phi_{2,n}$. -/
def invertedSigma2 (sys : FDMANetwork N) (p ν : Fin N → ℝ) (n : Fin N) : ℝ :=
  -(p n + sys.circuitPower n) / sys.phi2 p ν n

/-- Definitional unfolding of `FDMANetwork.invertedSigma2`. -/
theorem invertedSigma2_def (sys : FDMANetwork N) (p ν : Fin N → ℝ) (n : Fin N) :
    sys.invertedSigma2 p ν n = -(p n + sys.circuitPower n) / sys.phi2 p ν n := rfl

/-- Zero-residual KKT and global-optimality characterization: when a KKT point
$(\bm{p}, \bm{B}, \bm{\tau}, \lambda)$ of $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ (with
$r_{n,\mathrm{s}}(p_n, B_n) > 0$) achieves zero residual $\|\bm{\phi}(\bm{\beta}, \bm{\nu})\|_2 =
0$, the tuple $(\bm{p}, \bm{B}, \bm{\beta}, \bm{\nu}, \bm{\tau}, \lambda)$ satisfies `IsKKTP2` and
`IsParametricFixedPoint`; moreover, when `Subsingleton (Fin N)` or under global-maximum existence
and fixed-point uniqueness, $(\bm{p}, \bm{B})$ is globally optimal for $\mathbb{P}_1$ and
$(\bm{p}, \bm{B}, \bm{\beta})$ is globally optimal for $\mathbb{P}_2$. -/
theorem theorem1_kkt_and_opt_of_zero_residual (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (hbdry : sys.HasBoundaryContinuity) {p B β ν τ : Fin N → ℝ} {lam : ℝ}
    (hkkt3 : sys.IsKKTP3 β ν p B τ lam)
    (hrs_opt : ∀ n : Fin N, 0 < sys.secrecyRate n (p n) (B n))
    (hres : sys.residualNorm p B β ν = 0) :
    sys.IsKKTP2 p B β ν τ lam ∧
      sys.IsParametricFixedPoint p B β ν ∧
      (Subsingleton (Fin N) → sys.IsGlobalOptP1 p B ∧ sys.IsGlobalOptP2 p B β) ∧
      ((∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) →
        (∃ pOpt BOpt : Fin N → ℝ, sys.IsGlobalOptP1 pOpt BOpt) →
        (∀ p₁ B₁ β₁ ν₁ p₂ B₂ β₂ ν₂ : Fin N → ℝ,
          sys.IsParametricFixedPoint p₁ B₁ β₁ ν₁ →
            sys.IsParametricFixedPoint p₂ B₂ β₂ ν₂ → β₁ = β₂ ∧ ν₁ = ν₂) →
        sys.IsGlobalOptP1 p B ∧ sys.IsGlobalOptP2 p B β) := by
  have hphi := (sys.residualNorm_eq_zero_iff p B β ν).mp hres
  obtain ⟨hβ, hν⟩ := (sys.phiEqZero_iff hwf hkkt3.primal_feasible.1).mp hphi
  have hkkt2 := (sys.isKKTP2_iff_isKKTP3_and_eqs hwf p B β ν τ lam).mpr ⟨hkkt3, hβ, hν⟩
  have hopt3 := sys.isGlobalOptP3_of_isKKTP3 hwf hcond1 hcond2 hbdry hkkt3 hkkt2.nu_nonneg hrs_opt
  have hfp : sys.IsParametricFixedPoint p B β ν := ⟨hkkt3.primal_feasible, hβ, hopt3, hν⟩
  refine ⟨hkkt2, hfp, fun hsub ↦ ?_, fun hstrict hex huniq ↦ ?_⟩
  · exact @isGlobalOptP1_of_isParametricFixedPoint_subsingleton _ sys hwf hsub _ _ _ _ hfp
  · have hopt2 := ((sys.lemma8_iff_of_unique_fixedPoint hwf hcond1 hcond2 hbdry hstrict hex huniq
      p B β ν).mp hfp).1
    exact ⟨((sys.isGlobalOptP1_iff_isGlobalOptP2 hwf p B β).mpr hopt2).1, hopt2⟩

end FDMANetwork

/-! ### 5. Explicit Counterexamples (§5.1–§5.2) -/

/-- Explicit 1-user smooth strictly concave negative-utility counterexample refuting unconditional
global-maximum existence for $\mathbb{P}_1$ and $\mathbb{P}_2$: on a well-formed 1-user network
with $f_0(x) = -2 - e^{-x}$ satisfying `Condition1`, `Condition2`, `HasBoundaryContinuity`, strict
concavity on $(0, \infty)$, $\lim_{x \to \infty} f_0'(x) = 0$, and nonempty `feasibleSetP1`, every
feasible allocation has strictly negative objective `weightedSumUEE p B < 0` while feasible powers
$p \to \infty$ drive `weightedSumUEE` to $0$, so neither $\mathbb{P}_1$ nor $\mathbb{P}_2$ attains
a global maximum. -/
theorem exists_counterexample_no_global_max_P1 :
    ∃ sys : FDMANetwork 1,
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧ sys.HasBoundaryContinuity ∧
      (∀ n : Fin 1, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) ∧
      (∀ n : Fin 1, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) ∧
      sys.feasibleSetP1.Nonempty ∧
      (∀ p B : Fin 1 → ℝ, sys.IsFeasibleP1 p B → sys.weightedSumUEE p B < 0) ∧
      (∀ q : ℝ, 1 ≤ q → sys.IsFeasibleP1 (fun _ ↦ q) (fun _ ↦ 1)) ∧
      Tendsto (fun q : ℝ ↦ sys.weightedSumUEE (fun _ ↦ q) (fun _ ↦ 1)) atTop (𝓝 0) ∧
      (¬ ∃ pOpt BOpt : Fin 1 → ℝ, sys.IsGlobalOptP1 pOpt BOpt) ∧
      (¬ ∃ pOpt BOpt βOpt : Fin 1 → ℝ, sys.IsGlobalOptP2 pOpt BOpt βOpt) := by
  let sys : FDMANetwork 1 :=
    { bTotal := 1, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 1, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ type2Utility (-2) 1 1 }
  have hwf : sys.IsWellFormed :=
    ⟨one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos⟩
  have hcond1 : sys.Condition1 :=
    sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ one_pos)
  obtain ⟨hcond2, hstrict, hcont0, htend0⟩ :=
    sys.strictConcave_and_tendsto_zero_of_heterogeneous_utilities fun _ ↦
      Or.inr (Or.inl ⟨-2, 1, 1, one_pos, one_pos, rfl⟩)
  have hbdry : sys.HasBoundaryContinuity := fun n ↦ Or.inr (hcont0 n)
  have hfeas_ray : ∀ q : ℝ, 1 ≤ q → sys.IsFeasibleP1 (fun _ ↦ q) (fun _ ↦ 1) := by
    intro q hq
    refine ⟨fun _ ↦ by linarith, fun _ ↦ one_pos, by simp [sys], fun n ↦ ?_⟩
    rw [Subsingleton.elim n 0]
    simp only [sys, FDMANetwork.transmissionRate_def, one_mul, div_one]
    have hlog := Real.logb_le_logb_of_le one_lt_two zero_lt_two (by linarith : (2 : ℝ) ≤ 1 + q)
    rwa [show Real.logb 2 2 = (1 : ℝ) from Real.logb_self_eq_one one_lt_two] at hlog
  have hneg : ∀ p B : Fin 1 → ℝ, sys.IsFeasibleP1 p B → sys.weightedSumUEE p B < 0 := by
    intro p B hfeas
    have hden : 0 < p 0 + 1 := by linarith [hfeas.1 0]
    have hnum : (-2 : ℝ) - Real.exp (-sys.secrecyRate 0 (p 0) (B 0)) < 0 := by
      linarith [Real.exp_pos (-sys.secrecyRate 0 (p 0) (B 0))]
    simp only [FDMANetwork.weightedSumUEE_def, Fin.sum_univ_one, FDMANetwork.userUEE_def,
      type2Utility_def, sys, one_mul, neg_one_mul]
    exact div_neg_of_neg_of_pos hnum hden
  have htend : Tendsto (fun q : ℝ ↦ sys.weightedSumUEE (fun _ ↦ q) (fun _ ↦ 1)) atTop (𝓝 0) := by
    have ht0 := sys.tendsto_userUEE_power_atTop_zero hwf hcond2 0 one_pos
    refine ht0.congr fun q ↦ ?_
    simp [FDMANetwork.weightedSumUEE_def, sys]
  have hno_p1 : ¬ ∃ pOpt BOpt : Fin 1 → ℝ, sys.IsGlobalOptP1 pOpt BOpt := by
    rintro ⟨pOpt, BOpt, hopt1⟩
    have hlt0 : sys.weightedSumUEE pOpt BOpt < 0 := hneg pOpt BOpt hopt1.1
    obtain ⟨q, hq1, hq_gt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (htend.eventually (Ioi_mem_nhds hlt0))).exists
    linarith [hopt1.2 (fun _ ↦ q) (fun _ ↦ 1) (hfeas_ray q hq1)]
  have hno_p2 : ¬ ∃ pOpt BOpt βOpt : Fin 1 → ℝ, sys.IsGlobalOptP2 pOpt BOpt βOpt := by
    rintro ⟨pOpt, BOpt, βOpt, hopt2⟩
    exact hno_p1 ⟨pOpt, BOpt, ((sys.isGlobalOptP1_iff_isGlobalOptP2 hwf pOpt BOpt βOpt).mpr
      hopt2).1⟩
  exact ⟨sys, hwf, hcond1, hcond2, hbdry, hstrict, htend0,
    ⟨((fun _ ↦ 1), (fun _ ↦ 1)), hfeas_ray 1 le_rfl⟩, hneg, hfeas_ray, htend, hno_p1, hno_p2⟩

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≠ 1)
  rw [one_div, Real.log_inv] at h; linarith

private lemma counterexample_power_tangent_lb {B : ℝ} (hB : 0 < B) :
    (63 - 384 * Real.log 2) * B + 768 * Real.log 2 ≤ B * ((2 : ℝ) ^ (12 / B) - 1) := by
  have hexp_eq : (2 : ℝ) ^ (12 / B) = Real.exp (12 * Real.log 2 / B) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring
  have hexp0 : Real.exp (6 * Real.log 2) = 64 := by
    rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two]; norm_num
  have hadd := Real.add_one_le_exp (12 * Real.log 2 / B - 6 * Real.log 2)
  have hsplit : Real.exp (12 * Real.log 2 / B) =
      Real.exp (6 * Real.log 2) * Real.exp (12 * Real.log 2 / B - 6 * Real.log 2) := by
    rw [← Real.exp_add]; ring_nf
  have hpow_ge : 64 * (12 * Real.log 2 / B - 6 * Real.log 2 + 1) ≤ (2 : ℝ) ^ (12 / B) := by
    rw [hexp_eq, hsplit, hexp0]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hpow_ge hB.le
  linarith [show B * (64 * (12 * Real.log 2 / B - 6 * Real.log 2 + 1)) =
    (64 - 384 * Real.log 2) * B + 768 * Real.log 2 by field_simp [hB.ne']; ring]

/-- Explicit 2-user strictly concave exponential-utility counterexample refuting multi-user
sufficiency of `IsParametricFixedPoint`: on a well-formed 2-user network satisfying `Condition1`,
`Condition2`, `HasBoundaryContinuity`, strict concavity of $f_n$, and
$\lim_{x \to \infty} f_n'(x) = 0$, the symmetric point `(pSym, BSym, βSym, νSym)` satisfies
`IsParametricFixedPoint`, is the unique global maximizer of
$\mathbb{P}_3(\bm{\beta}_{\mathrm{sym}}, \bm{\nu}_{\mathrm{sym}})$, and has zero residual norm, yet
is neither globally optimal for $\mathbb{P}_1$ nor globally optimal for $\mathbb{P}_2$. -/
theorem exists_counterexample_lemma8_two_users :
    ∃ (sys : FDMANetwork 2) (pSym BSym βSym νSym : Fin 2 → ℝ),
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧ sys.HasBoundaryContinuity ∧
      (∀ n : Fin 2, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) ∧
      (∀ n : Fin 2, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) ∧
      βSym = sys.algo1InitBeta pSym BSym ∧ νSym = sys.algo1InitNu pSym ∧
      sys.IsParametricFixedPoint pSym BSym βSym νSym ∧
      (∀ p' B' : Fin 2 → ℝ, sys.IsGlobalOptP3 βSym νSym p' B' ↔ p' = pSym ∧ B' = BSym) ∧
      sys.residualNorm pSym BSym βSym νSym = 0 ∧
      ¬ sys.IsGlobalOptP1 pSym BSym ∧
      ¬ sys.IsGlobalOptP2 pSym BSym βSym := by
  let sys : FDMANetwork 2 :=
    { bTotal := 4, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 12, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ type2Utility 1 1 1 }
  let pSym : Fin 2 → ℝ := ![126, 126]; let BSym : Fin 2 → ℝ := ![2, 2]
  let βSym : Fin 2 → ℝ := sys.algo1InitBeta pSym BSym
  let νSym : Fin 2 → ℝ := sys.algo1InitNu pSym
  let pAsym : Fin 2 → ℝ := ![4095, 45]; let BAsym : Fin 2 → ℝ := ![1, 3]
  have hwf : sys.IsWellFormed :=
    ⟨by norm_num, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos⟩
  have hcond1 : sys.Condition1 :=
    sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  obtain ⟨hcond2, hstrict, hcont0, htend0⟩ :=
    sys.strictConcave_and_tendsto_zero_of_heterogeneous_utilities fun _ ↦
      Or.inr (Or.inl ⟨1, 1, 1, one_pos, one_pos, rfl⟩)
  have hbdry : sys.HasBoundaryContinuity := fun n ↦ Or.inr (hcont0 n)
  have hpSym_eq : ∀ n : Fin 2, pSym n = 126 := fun n ↦ by fin_cases n <;> rfl
  have hBSym_eq : ∀ n : Fin 2, BSym n = 2 := fun n ↦ by fin_cases n <;> rfl
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two
  have hexp_neg12_le : Real.exp (-12) ≤ 1 / 4096 := by
    have h2 : (2 : ℝ) ^ (12 : ℕ) ≤ Real.exp 12 :=
      calc (2 : ℝ) ^ (12 : ℕ)
          ≤ (Real.exp 1) ^ (12 : ℕ) := by gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
        _ = Real.exp ((12 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 12).symm
        _ = Real.exp 12 := by norm_num
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at h2; exact h2)
  have hslope_bound : Real.exp (-12) / Real.log 2 < (1 - Real.exp (-12)) / 127 := by
    have h1 : Real.exp (-12) / Real.log 2 ≤ (1 / 4096) / (1 / 2) :=
      div_le_div₀ (by positivity) hexp_neg12_le (by norm_num) hlog2_gt.le
    have h2 : (4095 / 4096 : ℝ) / 127 ≤ (1 - Real.exp (-12)) / 127 := by gcongr; linarith
    linarith
  have hsym_rate : ∀ n : Fin 2, sys.transmissionRate n (pSym n) (BSym n) = 12 := fun n ↦ by
    simp only [sys, FDMANetwork.transmissionRate_def, hpSym_eq n, hBSym_eq n]
    rw [show (1 : ℝ) + 1 * 126 / (1 * 2) = (2 : ℝ) ^ (6 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two one_lt_two.ne']; norm_num
  have hfeas_sym : sys.IsFeasibleP1 pSym BSym :=
    ⟨fun n ↦ by rw [hpSym_eq n]; norm_num, fun n ↦ by rw [hBSym_eq n]; norm_num,
      by simp only [Fin.sum_univ_two, hBSym_eq]; norm_num [sys], fun n ↦ by rw [hsym_rate n]⟩
  have hβSym_val : ∀ n : Fin 2, βSym n = (1 - Real.exp (-12)) / 127 := fun n ↦ by
    dsimp only [βSym]
    rw [FDMANetwork.algo1InitBeta_apply, FDMANetwork.optimalBeta_def,
      FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def, hsym_rate n, hpSym_eq n]
    simp only [type2Utility_def, sys]; norm_num
  have hνSym_val : ∀ n : Fin 2, νSym n = 1 / 127 := fun n ↦ by
    simp only [νSym, FDMANetwork.algo1InitNu_apply, FDMANetwork.optimalNu_def, hpSym_eq n, sys]
    norm_num
  have hobj3_sym : sys.objP3 βSym νSym pSym BSym = 0 := by
    rw [FDMANetwork.objP3_def]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hden := (sys.add_circuitPower_pos hwf n (hfeas_sym.1 n)).ne'
    dsimp only [βSym]
    rw [FDMANetwork.parametricTermP3_def, FDMANetwork.algo1InitBeta_apply,
      FDMANetwork.optimalBeta_def, div_mul_cancel₀ _ hden, sub_self, mul_zero]
  have hopt3_sym : sys.IsGlobalOptP3 βSym νSym pSym BSym := by
    refine ⟨hfeas_sym, fun p' B' hfeas' ↦ ?_⟩; rw [hobj3_sym]
    have hpmin_le : ∀ n : Fin 2, B' n * ((2 : ℝ) ^ (12 / B' n) - 1) ≤ p' n := fun n ↦ by
      have hB_pos := hfeas'.2.1 n
      have hrate : 12 ≤ B' n * Real.logb 2 (1 + p' n / B' n) := by
        simpa [sys, FDMANetwork.transmissionRate_def] using hfeas'.2.2.2 n
      have harg := add_pos_of_pos_of_nonneg one_pos (div_nonneg (hfeas'.1 n) hB_pos.le)
      have hpow := (Real.le_logb_iff_rpow_le one_lt_two harg).mp ((div_le_iff₀' hB_pos).mpr hrate)
      simpa [mul_div_cancel₀ _ hB_pos.ne'] using mul_le_mul_of_nonneg_left
        (by linarith : (2 : ℝ) ^ (12 / B' n) - 1 ≤ p' n / B' n) hB_pos.le
    have huser_bound : ∀ n : Fin 2,
        sys.weightedUtility n (p' n) (B' n) - βSym n * (p' n + sys.circuitPower n) ≤
          ((1 - Real.exp (-12)) / 127) * (126 - B' n * ((2 : ℝ) ^ (12 / B' n) - 1)) := fun n ↦ by
      set pmin : ℝ := B' n * ((2 : ℝ) ^ (12 / B' n) - 1)
      set r : ℝ := sys.transmissionRate n (p' n) (B' n)
      have hB_pos := hfeas'.2.1 n
      have hpmin_nonneg : 0 ≤ pmin := mul_nonneg hB_pos.le
        (sub_nonneg.mpr (Real.one_le_rpow one_le_two (div_nonneg (by norm_num) hB_pos.le)))
      have hu0 : 0 < 1 + pmin / B' n := by positivity
      have hu' := add_pos_of_pos_of_nonneg one_pos (div_nonneg (hfeas'.1 n) hB_pos.le)
      have h12_eq : (12 : ℝ) = B' n * Real.log (1 + pmin / B' n) / Real.log 2 := by
        rw [show 1 + pmin / B' n = (2 : ℝ) ^ (12 / B' n) by
          dsimp [pmin]; field_simp [hB_pos.ne']; ring, Real.log_rpow zero_lt_two]
        field_simp [hB_pos.ne', (Real.log_pos one_lt_two).ne']
      have hlog_step : Real.log (1 + p' n / B' n) ≤
          Real.log (1 + pmin / B' n) + (p' n - pmin) / B' n := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu' hu0)
        rw [Real.log_div hu'.ne' hu0.ne'] at h1
        have h2 : (1 + p' n / B' n) / (1 + pmin / B' n) - 1 ≤ (p' n - pmin) / B' n := by
          rw [show (1 + p' n / B' n) / (1 + pmin / B' n) - 1 =
              ((p' n - pmin) / B' n) / (1 + pmin / B' n) by field_simp [hu0.ne', hB_pos.ne']; ring]
          exact div_le_self (div_nonneg (sub_nonneg.mpr (hpmin_le n)) hB_pos.le)
            (by linarith [div_nonneg hpmin_nonneg hB_pos.le])
        linarith
      have hr_diff : r - 12 ≤ (p' n - pmin) / Real.log 2 := by
        have hr_eq : r = B' n * Real.log (1 + p' n / B' n) / Real.log 2 := by
          simp only [r, sys, FDMANetwork.transmissionRate_def, Real.logb, one_mul]; ring
        rw [hr_eq, h12_eq]
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_step hB_pos.le)
          (Real.log_pos one_lt_two).le
        linarith [show B' n * (Real.log (1 + pmin / B' n) + (p' n - pmin) / B' n) / Real.log 2 -
          B' n * Real.log (1 + pmin / B' n) / Real.log 2 = (p' n - pmin) / Real.log 2 by
            field_simp [hB_pos.ne', (Real.log_pos one_lt_two).ne']; ring]
      have hexp_step : 1 - Real.exp (-r) ≤ 1 - Real.exp (-12) + Real.exp (-12) * (r - 12) := by
        have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (12 - r)) (Real.exp_pos (-12)).le
        linarith [show Real.exp (-12) * Real.exp (12 - r) = Real.exp (-r) by
          rw [← Real.exp_add]; ring_nf]
      have hcomb_r : 1 - Real.exp (-r) ≤
          1 - Real.exp (-12) + (Real.exp (-12) / Real.log 2) * (p' n - pmin) := by
        have h1 := mul_le_mul_of_nonneg_left hr_diff (Real.exp_pos (-12)).le
        linarith [show Real.exp (-12) * ((p' n - pmin) / Real.log 2) =
          (Real.exp (-12) / Real.log 2) * (p' n - pmin) by ring]
      have hslope_p := mul_le_mul_of_nonneg_right hslope_bound.le (sub_nonneg.mpr (hpmin_le n))
      have hwut : sys.weightedUtility n (p' n) (B' n) = 1 - Real.exp (-r) := by
        simp [FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def,
          type2Utility_def, sys, r]
      rw [hwut, hβSym_val n]
      change 1 - Real.exp (-r) - (1 - Real.exp (-12)) / 127 * (p' n + 1) ≤ _; linarith
    have hpmin_sum :
        252 ≤ B' 0 * ((2 : ℝ) ^ (12 / B' 0) - 1) + B' 1 * ((2 : ℝ) ^ (12 / B' 1) - 1) := by
      have ht0 := counterexample_power_tangent_lb (hfeas'.2.1 0)
      have ht1 := counterexample_power_tangent_lb (hfeas'.2.1 1)
      have hB_sum : B' 0 + B' 1 ≤ 4 := by simpa [Fin.sum_univ_two, sys] using hfeas'.2.2.1
      nlinarith
    have hb0 := huser_bound 0; have hb1 := huser_bound 1
    simp only [FDMANetwork.objP3_def, Fin.sum_univ_two, FDMANetwork.parametricTermP3_def, hνSym_val]
    have hpos : 0 < (1 - Real.exp (-12)) / (127 * 127) := div_pos (by linarith) (by norm_num)
    exact (by linarith : _ ≤ ((1 - Real.exp (-12)) / (127 * 127)) *
      (252 - (B' 0 * ((2 : ℝ) ^ (12 / B' 0) - 1) + B' 1 * ((2 : ℝ) ^ (12 / B' 1) - 1)))).trans
      (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith))
  have hν_pos : ∀ n : Fin 2, 0 < νSym n := fun n ↦ by rw [hνSym_val n]; norm_num
  have hopt3_iff : ∀ p' B' : Fin 2 → ℝ,
      sys.IsGlobalOptP3 βSym νSym p' B' ↔ p' = pSym ∧ B' = BSym := fun p' B' ↦
    ⟨fun hopt' ↦ sys.isGlobalOptP3_unique hwf hcond1 hcond2 hstrict hbdry hν_pos hopt' hopt3_sym,
     fun ⟨hp, hB⟩ ↦ hp ▸ hB ▸ hopt3_sym⟩
  have hfp_sym : sys.IsParametricFixedPoint pSym BSym βSym νSym :=
    ⟨hfeas_sym, fun _ ↦ rfl, hopt3_sym, fun _ ↦ rfl⟩
  have hres_zero : sys.residualNorm pSym BSym βSym νSym = 0 :=
    (sys.residualNorm_eq_zero_iff _ _ _ _).mpr
      ((sys.phiEqZero_iff hwf hfeas_sym.1).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩)
  have hrate_asym0 : sys.transmissionRate 0 (pAsym 0) (BAsym 0) = 12 := by
    simp only [sys, FDMANetwork.transmissionRate_def, pAsym, BAsym, Matrix.cons_val_zero]
    rw [show (1 : ℝ) + 1 * 4095 / (1 * 1) = (2 : ℝ) ^ (12 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two one_lt_two.ne']; norm_num
  have hrate_asym1 : sys.transmissionRate 1 (pAsym 1) (BAsym 1) = 12 := by
    simp only [sys, FDMANetwork.transmissionRate_def, pAsym, BAsym, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show (1 : ℝ) + 1 * 45 / (1 * 3) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two one_lt_two.ne']; norm_num
  have hfeas_asym : sys.IsFeasibleP1 pAsym BAsym :=
    ⟨fun | 0 => by norm_num [pAsym] | 1 => by norm_num [pAsym],
      fun | 0 => by norm_num [BAsym] | 1 => by norm_num [BAsym],
      by simp only [Fin.sum_univ_two, BAsym, sys]; norm_num,
      fun | 0 => hrate_asym0.ge | 1 => hrate_asym1.ge⟩
  have hobj1_lt : sys.weightedSumUEE pSym BSym < sys.weightedSumUEE pAsym BAsym := by
    have hsym_val : sys.weightedSumUEE pSym BSym = (1 - Real.exp (-12)) * (2 / 127) := by
      rw [FDMANetwork.weightedSumUEE_def, Fin.sum_univ_two, FDMANetwork.userUEE_def,
        FDMANetwork.userUEE_def, FDMANetwork.secrecyRate_def, FDMANetwork.secrecyRate_def,
        hsym_rate 0, hsym_rate 1, hpSym_eq 0, hpSym_eq 1]
      simp only [type2Utility_def, sys]; norm_num; ring
    have hasym_val : sys.weightedSumUEE pAsym BAsym =
        (1 - Real.exp (-12)) * (1 / 4096 + 1 / 46) := by
      rw [FDMANetwork.weightedSumUEE_def, Fin.sum_univ_two, FDMANetwork.userUEE_def,
        FDMANetwork.userUEE_def, FDMANetwork.secrecyRate_def, FDMANetwork.secrecyRate_def,
        hrate_asym0, hrate_asym1]
      simp only [pAsym, type2Utility_def, sys, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; ring
    rw [hsym_val, hasym_val]; exact mul_lt_mul_of_pos_left (by norm_num) (by linarith)
  have hnot_opt1 : ¬ sys.IsGlobalOptP1 pSym BSym := fun hopt1 ↦ by
    linarith [hopt1.2 pAsym BAsym hfeas_asym]
  have hnot_opt2 : ¬ sys.IsGlobalOptP2 pSym BSym βSym := fun hopt2 ↦
    hnot_opt1 ((sys.isGlobalOptP1_iff_isGlobalOptP2 hwf pSym BSym βSym).mpr hopt2).1
  exact ⟨sys, pSym, BSym, βSym, νSym, hwf, hcond1, hcond2, hbdry, hstrict, htend0, rfl, rfl,
    hfp_sym, hopt3_iff, hres_zero, hnot_opt1, hnot_opt2⟩

/-- Explicit 1-user counterexample to the literal inverted step ratios `invertedSigma1` and
`invertedSigma2`: on a well-formed 1-user network satisfying `Condition1`, `Condition2`,
`HasBoundaryContinuity`, strict concavity of $f_0$, and $\lim_{x \to \infty} f_0'(x) = 0$:
1. At positive parameters $(\bm{\beta}_0, \bm{\nu}_0)$ with unique $\mathbb{P}_3$-maximizer
   $(\bm{p}_0, \bm{B}_0)$, $\|\bm{\phi}(\bm{\beta}_0, \bm{\nu}_0)\|_2 \ne 0$, yet $\phi_{2,0} = 0$
   while $\phi_{1,0} \ne 0$, so `invertedSigma2` divides by zero.
2. At nearby positive parameters $(\bm{\beta}_1, \bm{\nu}_1)$ with both $\phi_{1,0} \ne 0$ and
   $\phi_{2,0} \ne 0$, at full step $\zeta = 1$ the repaired step `(newtonStepBeta, newtonStepNu)`
   reaches the exact global-optimum root in one step, whereas the literal inverted step produces
   $\beta_{1,0} + \sigma_{1,0} \le 0$ and $\nu_{1,0} + \sigma_{2,0} \le 0$ outside $(0, \infty)$. -/
theorem exists_counterexample_algo1_inverted_sigma :
    ∃ (sys : FDMANetwork 1) (p₀ B₀ β₀ ν₀ β₁ ν₁ : Fin 1 → ℝ),
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧ sys.HasBoundaryContinuity ∧
      (∀ n : Fin 1, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) ∧
      (∀ n : Fin 1, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) ∧
      (∀ n : Fin 1, 0 < β₀ n ∧ 0 < ν₀ n ∧ 0 < β₁ n ∧ 0 < ν₁ n) ∧
      (∀ p' B' : Fin 1 → ℝ, sys.IsGlobalOptP3 β₀ ν₀ p' B' ↔ p' = p₀ ∧ B' = B₀) ∧
      (∀ p' B' : Fin 1 → ℝ, sys.IsGlobalOptP3 β₁ ν₁ p' B' ↔ p' = p₀ ∧ B' = B₀) ∧
      sys.residualNorm p₀ B₀ β₀ ν₀ ≠ 0 ∧
      sys.phi1 p₀ B₀ β₀ 0 ≠ 0 ∧ sys.phi2 p₀ ν₀ 0 = 0 ∧
      sys.residualNorm p₀ B₀ β₁ ν₁ ≠ 0 ∧
      sys.phi1 p₀ B₀ β₁ 0 ≠ 0 ∧ sys.phi2 p₀ ν₁ 0 ≠ 0 ∧
      (let βStar := sys.newtonStepBeta p₀ B₀ β₁ 1
       let νStar := sys.newtonStepNu p₀ ν₁ 1
       (∀ n : Fin 1, 0 < βStar n ∧ 0 < νStar n) ∧
       (∀ p' B' : Fin 1 → ℝ, sys.IsGlobalOptP3 βStar νStar p' B' ↔ p' = p₀ ∧ B' = B₀) ∧
       sys.residualNorm p₀ B₀ βStar νStar = 0 ∧
       sys.IsGlobalOptP1 p₀ B₀) ∧
      β₁ 0 + sys.invertedSigma1 p₀ B₀ β₁ 0 ≤ 0 ∧
      ν₁ 0 + sys.invertedSigma2 p₀ ν₁ 0 ≤ 0 := by
  let sys : FDMANetwork 1 :=
    { bTotal := 1, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 2, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ type2Utility 1 1 1 }
  let p₀ : Fin 1 → ℝ := fun _ ↦ 3; let B₀ : Fin 1 → ℝ := fun _ ↦ 1
  let β₀ : Fin 1 → ℝ := fun _ ↦ 1 / 4; let ν₀ : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let β₁ : Fin 1 → ℝ := fun _ ↦ 1 / 4; let ν₁ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hwf : sys.IsWellFormed :=
    ⟨one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos⟩
  have hcond1 : sys.Condition1 :=
    sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  obtain ⟨hcond2, hstrict, hcont0, htend0⟩ :=
    sys.strictConcave_and_tendsto_zero_of_heterogeneous_utilities fun _ ↦
      Or.inr (Or.inl ⟨1, 1, 1, one_pos, one_pos, rfl⟩)
  have hbdry : sys.HasBoundaryContinuity := fun n ↦ Or.inr (hcont0 n)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := one_half_lt_log_two
  have hexp2_ge_4 : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul := mul_le_mul he1 he1 (by norm_num) (by linarith)
    rw [← Real.exp_add] at hmul; norm_num at hmul; exact hmul
  have hexp_neg2_le : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp2_ge_4
  have hrate0 : sys.transmissionRate 0 3 1 = 2 := by
    simp only [sys, FDMANetwork.transmissionRate_def]
    rw [show (1 : ℝ) + 1 * 3 / (1 * 1) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two one_lt_two.ne']; norm_num
  have hfeas0 : sys.IsFeasibleP1 p₀ B₀ :=
    ⟨fun _ ↦ by norm_num [p₀], fun _ ↦ by norm_num [B₀], by simp [B₀, sys],
      fun n ↦ by rw [Subsingleton.elim n 0]; simp [p₀, B₀, hrate0, sys]⟩
  have hopt3_of_ge : ∀ (β ν : Fin 1 → ℝ), 3 / 16 ≤ β 0 → 0 < ν 0 →
      ∀ p' B' : Fin 1 → ℝ, sys.IsGlobalOptP3 β ν p' B' ↔ p' = p₀ ∧ B' = B₀ := by
    intro β ν hβ_ge hν0
    have hopt0 : sys.IsGlobalOptP3 β ν p₀ B₀ := by
      refine ⟨hfeas0, fun p' B' hfeas' ↦ ?_⟩
      have hB_pos : 0 < B' 0 := hfeas'.2.1 0
      have hB_le1 : B' 0 ≤ 1 := by simpa [Fin.sum_univ_one, sys] using hfeas'.2.2.1
      have hrate' : 2 ≤ B' 0 * Real.logb 2 (1 + p' 0 / B' 0) := by
        simpa [sys, FDMANetwork.transmissionRate_def] using hfeas'.2.2.2 0
      have hp'_ge3 : 3 ≤ p' 0 := by
        set t : ℝ := 1 / B' 0
        have ht_ge1 : 1 ≤ t := (one_le_div hB_pos).mpr hB_le1
        have harg := add_pos_of_pos_of_nonneg one_pos (div_nonneg (hfeas'.1 0) hB_pos.le)
        have hpow := (Real.le_logb_iff_rpow_le one_lt_two harg).mp
          ((div_le_iff₀' hB_pos).mpr hrate')
        rw [show 2 / B' 0 = 2 * t by dsimp [t]; ring,
          show p' 0 / B' 0 = p' 0 * t by dsimp [t]; ring] at hpow
        have hexp_pow : (2 : ℝ) ^ (2 * t) =
            Real.exp (2 * Real.log 2) * Real.exp (2 * (t - 1) * Real.log 2) := by
          rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]; congr 1; ring
        have hexp4 : Real.exp (2 * Real.log 2) = 4 := by
          rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two]; norm_num
        have hlb1 := Real.add_one_le_exp (2 * (t - 1) * Real.log 2)
        have h4t : 1 + 3 * t ≤ (2 : ℝ) ^ (2 * t) := by rw [hexp_pow, hexp4]; nlinarith
        nlinarith
      have hlog_conc : B' 0 * Real.log (1 + p' 0 / B' 0) ≤ Real.log (1 + p' 0) := by
        have hx : 1 + p' 0 / B' 0 ∈ Ioi (0 : ℝ) :=
          add_pos_of_pos_of_nonneg one_pos (div_nonneg (hfeas'.1 0) hB_pos.le)
        have hineq := strictConcaveOn_log_Ioi.concaveOn.2 hx (one_pos : (1 : ℝ) ∈ Ioi 0)
          hB_pos.le (sub_nonneg.mpr hB_le1) (add_sub_cancel (B' 0) 1)
        rw [show B' 0 • (1 + p' 0 / B' 0) + (1 - B' 0) • (1 : ℝ) = 1 + p' 0 by
          simp only [smul_eq_mul]; field_simp [hB_pos.ne']; ring] at hineq
        simpa [smul_eq_mul] using hineq
      have hlog_step : Real.log (1 + p' 0) ≤ 2 * Real.log 2 + (p' 0 - 3) / 4 := by
        have h1p : 0 < 1 + p' 0 := by linarith
        have h1 := Real.log_le_sub_one_of_pos (div_pos h1p (by norm_num : (0 : ℝ) < 4))
        rw [Real.log_div h1p.ne' (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
        norm_num at h1 ⊢; linarith
      have hr_diff : sys.transmissionRate 0 (p' 0) (B' 0) - 2 ≤
          (p' 0 - 3) / (4 * Real.log 2) := by
        have hlog2 := Real.log_pos one_lt_two
        have hdiv := div_le_div_of_nonneg_right (hlog_conc.trans hlog_step) hlog2.le
        have hr_eq : sys.transmissionRate 0 (p' 0) (B' 0) =
            B' 0 * Real.log (1 + p' 0 / B' 0) / Real.log 2 := by
          simp only [sys, FDMANetwork.transmissionRate_def, Real.logb, one_mul]; ring
        linarith [show (2 * Real.log 2 + (p' 0 - 3) / 4) / Real.log 2 =
          2 + (p' 0 - 3) / (4 * Real.log 2) by field_simp [hlog2.ne']]
      set r' : ℝ := sys.transmissionRate 0 (p' 0) (B' 0)
      have hexp_step : 1 - Real.exp (-r') ≤ 1 - Real.exp (-2) + Real.exp (-2) * (r' - 2) := by
        have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 - r')) (Real.exp_pos (-2)).le
        linarith [show Real.exp (-2) * Real.exp (2 - r') = Real.exp (-r') by
          rw [← Real.exp_add]; ring_nf]
      have hslope_le : Real.exp (-2) / (4 * Real.log 2) ≤ 1 / 8 :=
        (div_le_div₀ (by positivity) hexp_neg2_le (by norm_num : (0 : ℝ) < 2)
          (by linarith)).trans_eq (by norm_num)
      have hutil_diff : (1 - Real.exp (-r')) - (1 - Real.exp (-2)) ≤ β 0 * (p' 0 - 3) := by
        have h1 := mul_le_mul_of_nonneg_left hr_diff (Real.exp_pos (-2)).le
        have h2 := mul_le_mul_of_nonneg_right (hslope_le.trans (by linarith : (1 / 8 : ℝ) ≤ β 0))
          (show 0 ≤ p' 0 - 3 by linarith)
        linarith [show Real.exp (-2) * ((p' 0 - 3) / (4 * Real.log 2)) =
          (Real.exp (-2) / (4 * Real.log 2)) * (p' 0 - 3) by ring]
      simp only [FDMANetwork.objP3_def, Fin.sum_univ_one, FDMANetwork.parametricTermP3_def,
        FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def, type2Utility_def, p₀, B₀,
        hrate0, sys, one_mul, sub_zero, neg_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) hν0.le
    have hν_all : ∀ n : Fin 1, 0 < ν n := fun n ↦ by rw [Subsingleton.elim n 0]; exact hν0
    exact fun p' B' ↦
      ⟨fun hopt' ↦ sys.isGlobalOptP3_unique hwf hcond1 hcond2 hstrict hbdry hν_all hopt' hopt0,
       fun ⟨hp, hB⟩ ↦ hp ▸ hB ▸ hopt0⟩
  have hphi1_0 : sys.phi1 p₀ B₀ β₀ 0 = Real.exp (-2) := by
    simp only [FDMANetwork.phi1_def, FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def,
      type2Utility_def, p₀, B₀, β₀, hrate0, sys]; norm_num
  have hphi2_0 : sys.phi2 p₀ ν₀ 0 = 0 := by simp only [FDMANetwork.phi2_def, p₀, ν₀, sys]; norm_num
  have hphi2_1 : sys.phi2 p₀ ν₁ 0 = 1 := by simp only [FDMANetwork.phi2_def, p₀, ν₁, sys]; norm_num
  have hphi1_ne : sys.phi1 p₀ B₀ β₀ 0 ≠ 0 := hphi1_0 ▸ (Real.exp_pos (-2)).ne'
  have hres0_ne : sys.residualNorm p₀ B₀ β₀ ν₀ ≠ 0 := fun h0 ↦
    hphi1_ne (((sys.residualNorm_eq_zero_iff p₀ B₀ β₀ ν₀).mp h0).1 0)
  have hres1_ne : sys.residualNorm p₀ B₀ β₁ ν₁ ≠ 0 := fun h0 ↦
    hphi1_ne (((sys.residualNorm_eq_zero_iff p₀ B₀ β₁ ν₁).mp h0).1 0)
  let βStar : Fin 1 → ℝ := sys.newtonStepBeta p₀ B₀ β₁ 1
  let νStar : Fin 1 → ℝ := sys.newtonStepNu p₀ ν₁ 1
  have hβStar_eq : ∀ n : Fin 1, βStar n = sys.optimalBeta p₀ B₀ n := fun n ↦
    sys.newtonStepBeta_one hwf p₀ B₀ β₁ n (hfeas0.1 n)
  have hνStar_eq : ∀ n : Fin 1, νStar n = sys.optimalNu p₀ n := fun n ↦
    sys.newtonStepNu_one hwf p₀ ν₁ n (hfeas0.1 n)
  have hβStar0 : βStar 0 = (1 - Real.exp (-2)) / 4 := by
    rw [hβStar_eq 0]; simp only [FDMANetwork.optimalBeta_def, FDMANetwork.weightedUtility_def,
      FDMANetwork.secrecyRate_def, type2Utility_def, p₀, B₀, hrate0, sys]; norm_num
  have hνStar0 : νStar 0 = 1 / 4 := by
    rw [hνStar_eq 0]; simp only [FDMANetwork.optimalNu_def, p₀, sys]; norm_num
  have hβStar_ge : 3 / 16 ≤ βStar 0 := by rw [hβStar0]; linarith
  have hStar_pos : ∀ n : Fin 1, 0 < βStar n ∧ 0 < νStar n := fun n ↦ by
    rw [Subsingleton.elim n 0]; exact ⟨by linarith, by rw [hνStar0]; norm_num⟩
  have hopt3_Star := hopt3_of_ge βStar νStar hβStar_ge (by rw [hνStar0]; norm_num)
  have hres_Star : sys.residualNorm p₀ B₀ βStar νStar = 0 :=
    (sys.residualNorm_eq_zero_iff _ _ _ _).mpr
      ((sys.phiEqZero_iff hwf hfeas0.1).mpr ⟨hβStar_eq, hνStar_eq⟩)
  have hfp_Star : sys.IsParametricFixedPoint p₀ B₀ βStar νStar :=
    ⟨hfeas0, hβStar_eq, (hopt3_Star p₀ B₀).mpr ⟨rfl, rfl⟩, hνStar_eq⟩
  have hopt1_0 := (sys.isGlobalOptP1_of_isParametricFixedPoint_subsingleton hwf hfp_Star).1
  have hinv1_nonpos : β₁ 0 + sys.invertedSigma1 p₀ B₀ β₁ 0 ≤ 0 := by
    rw [FDMANetwork.invertedSigma1_def, show sys.phi1 p₀ B₀ β₁ 0 = Real.exp (-2) from hphi1_0]
    simp only [p₀, β₁, sys]
    linarith [show -(3 + 1 : ℝ) / Real.exp (-2) = -4 * Real.exp 2 by
      rw [Real.exp_neg, div_inv_eq_mul]; ring]
  have hinv2_nonpos : ν₁ 0 + sys.invertedSigma2 p₀ ν₁ 0 ≤ 0 := by
    rw [FDMANetwork.invertedSigma2_def, hphi2_1]; simp only [p₀, ν₁, sys]; norm_num
  exact ⟨sys, p₀, B₀, β₀, ν₀, β₁, ν₁, hwf, hcond1, hcond2, hbdry, hstrict, htend0,
    fun n ↦ by rw [Subsingleton.elim n 0]; norm_num [β₀, ν₀, β₁, ν₁],
    hopt3_of_ge β₀ ν₀ (by norm_num [β₀]) (by norm_num [ν₀]),
    hopt3_of_ge β₁ ν₁ (by norm_num [β₁]) (by norm_num [ν₁]),
    hres0_ne, hphi1_ne, hphi2_0, hres1_ne, hphi1_ne, by rw [hphi2_1]; exact one_ne_zero,
    ⟨hStar_pos, hopt3_Star, hres_Star, hopt1_0⟩, hinv1_nonpos, hinv2_nonpos⟩

end Papers.arxiv_2303_04683
