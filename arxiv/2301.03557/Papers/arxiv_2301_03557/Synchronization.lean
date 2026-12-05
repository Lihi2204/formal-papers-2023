module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Dwivedi, Nitu Kumari, Ranjit
   Kumar Upadhyay, "Chaos synchronization: Using prey abundance to synchronize two chaotic GLV
   models", arXiv:2301.03557 (v1), https://arxiv.org/abs/2301.03557. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BarbalatSplit
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_03557.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Complete Replacement Synchronization via Active and Adaptive Control

This module formalizes Section 4 of Dwivedi, Kumari, and Upadhyay (`arXiv:2301.03557v1`):
complete replacement synchronization of two identical 3D chaotic generalized Lotka–Volterra
(GLV) systems driven by the prey abundance signal $x_{1d}$, using both linear active control
(Section 4.1) and nonlinear adaptive control with unknown parameters $p, q$ (Section 4.2).

## Main declarations

* `Papers.arxiv_2301_03557.active_error_derivs`, `hasDerivAt_activeLyap`: exact synchronization
  error ODEs and quadratic Lyapunov derivative under active linear feedback.
* `Papers.arxiv_2301_03557.active_sync_global_exp_stable`, `active_sync_of_bounded_prey`,
  `active_sync_witness`: global exponential synchronization under active control and an explicit
  nontrivial closed-form witness.
* `Papers.arxiv_2301_03557.IsAdaptiveSyncSolution`, `IsPrintedAdaptiveSyncSolution`: solution
  predicates for the repaired and literally printed adaptive drive–response–estimator systems.
* `Papers.arxiv_2301_03557.adaptive_error_derivs`, `hasDerivAt_adaptiveLyap`: error dynamics
  and Lyapunov derivative under the repaired adaptive update law.
* `Papers.arxiv_2301_03557.erratum_printed_adaptive_update_diverges`: exact global solution of
  the printed adaptive system with constant nonzero error $e_3 \equiv -1$.
* `Papers.arxiv_2301_03557.erratum_repaired_adaptive_not_always_exponential`: bounded-prey
  solution of the repaired adaptive error–parameter ODEs decaying algebraically as $(t+1)^{-1}$
  rather than exponentially.
* `Papers.arxiv_2301_03557.adaptive_sync_global_asymptotic_stability`, `adaptive_sync_witness`:
  global asymptotic synchronization via Barbalat's lemma, monotone parameter convergence, and an
  explicit closed-form nontrivial witness for all $p, q, r, \mu_1, \mu_2 > 0$.

## Source correspondence

- `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), Section
  `\label{sec4}` (L643–893):
  - Section `\label{sec4.1}` (Eqs. (50)–(58), L661–718): `active_error_derivs`,
    `hasDerivAt_activeLyap`, `active_sync_global_exp_stable`, `active_sync_of_bounded_prey`,
    `active_sync_witness`.
  - Section `\label{sec:level7}` (Eqs. (61)–(78), L775–893): `IsAdaptiveSyncSolution`,
    `IsPrintedAdaptiveSyncSolution`, `adaptive_error_derivs`, `hasDerivAt_adaptiveLyap`,
    `erratum_printed_adaptive_update_diverges`,
    `erratum_repaired_adaptive_not_always_exponential`,
    `adaptive_sync_global_asymptotic_stability`, `adaptive_sync_witness`.

## Formalization Notes

In `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`), Section `\label{sec:level7}`:
1. Equation (72) (L859) omits the factor $e_3$ in $e_p x_{1d}^2 e_3^2$, leading to the printed
   parameter update law $\dot{P} = x_{1d}^2 e_3$ in Eq. (74) (L869) rather than
   $\dot{P} = x_{1d}^2 e_3^2$. Under the printed law, `erratum_printed_adaptive_update_diverges`
   constructs an exact global solution with $e_3(t) = -1$ for all $t \ge 0$.
2. Line 891 concludes from Barbalat's lemma that $e(t) \to 0$ *exponentially*; Barbalat's lemma
   gives asymptotic convergence only, and `erratum_repaired_adaptive_not_always_exponential`
   exhibits a bounded-prey solution of the repaired error–parameter ODEs with $e_3(t) = (t+1)^{-1}$.
-/

public section

namespace Papers.arxiv_2301_03557

open Filter MeasureTheory Set Topology

private lemma hasDerivAt_pi_iff {ι : Type*} [Finite ι] {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  let _ := Fintype.ofFinite ι
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by
    ext i; simp
  simp only [hasDerivAt_iff_hasFDerivAt]
  rw [hpi, hasFDerivAt_pi]

/-! ### 1. Section 4.1: Active Control Complete Replacement Synchronization -/

/-- Exact synchronization error ODEs (Eq. (53)) for a solution of the 5D active-controlled
drive–response system `activeCoupledField`. -/
theorem active_error_derivs {p q r μ₁ μ₂ : ℝ} {y : ℝ → Fin 5 → ℝ} {t : ℝ}
    (hy : HasDerivAt y (activeCoupledField p q r μ₁ μ₂ (y t)) t) :
    HasDerivAt (fun s ↦ y s 3 - y s 1) ((-1 - μ₁ + y t 0) * (y t 3 - y t 1)) t ∧
    HasDerivAt (fun s ↦ y s 4 - y s 2) ((-q - μ₂ + p * (y t 0) ^ 2) * (y t 4 - y t 2)) t := by
  have hcoord := hasDerivAt_pi_iff.mp hy
  refine ⟨?_, ?_⟩
  · refine ((hcoord 3).sub (hcoord 1)).congr_deriv ?_
    simp only [Fin.isValue, activeCoupledField_three, activeCoupledField_one]
    ring
  · refine ((hcoord 4).sub (hcoord 2)).congr_deriv ?_
    simp only [Fin.isValue, activeCoupledField_four, activeCoupledField_two]
    ring

/-- Exact derivative of the quadratic active-control Lyapunov function
$L(t) = \frac{1}{2}(e_2(t)^2 + e_3(t)^2)$ along a trajectory of `activeCoupledField` (Eq. (57)). -/
theorem hasDerivAt_activeLyap {p q r μ₁ μ₂ : ℝ} {y : ℝ → Fin 5 → ℝ} {t : ℝ}
    (hy : HasDerivAt y (activeCoupledField p q r μ₁ μ₂ (y t)) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ((y s 3 - y s 1) ^ 2 + (y s 4 - y s 2) ^ 2))
      (-((μ₁ + 1 - y t 0) * (y t 3 - y t 1) ^ 2 +
        (μ₂ + q - p * (y t 0) ^ 2) * (y t 4 - y t 2) ^ 2)) t := by
  obtain ⟨he₂, he₃⟩ := active_error_derivs hy
  have hsq₂ := he₂.pow 2
  have hsq₃ := he₃.pow 2
  refine ((hsq₂.add hsq₃).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

private lemma tendsto_zero_of_sq_le_mul_exp {f : ℝ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ t ≥ (0 : ℝ), (f t) ^ 2 ≤ C * Real.exp (-2 * δ * t)) :
    Tendsto f atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ C * Real.exp (-2 * δ * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (-2 * δ) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa [Function.comp_def, mul_assoc] using (Real.tendsto_exp_atBot.comp h1).const_mul C
  have hsq : Tendsto (fun t ↦ (f t) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨0, hbd⟩) hexp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hlt : (f t) ^ 2 < ε ^ 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg (f t))] using hT t ht
  rw [Real.dist_eq, sub_zero]
  nlinarith [sq_abs (f t), abs_nonneg (f t)]

/-- **Global exponential synchronization under active linear control**: if a trajectory of
`activeCoupledField p q r μ₁ μ₂` on $[0, \infty)$ satisfies the uniform positive margin
$\delta \le \mu_1 + 1 - x_{1d}(t)$ and $\delta \le \mu_2 + q - p x_{1d}(t)^2$ with $\delta > 0$,
then the squared synchronization error decays at rate $e^{-2\delta t}$ and both $e_2(t), e_3(t)$
tend to $0$ as $t \to \infty$. -/
theorem active_sync_global_exp_stable {p q r μ₁ μ₂ δ : ℝ} {y : ℝ → Fin 5 → ℝ}
    (hsol : ∀ t ≥ (0 : ℝ), HasDerivAt y (activeCoupledField p q r μ₁ μ₂ (y t)) t)
    (hδ : 0 < δ)
    (hmargin : ∀ t ≥ (0 : ℝ), δ ≤ μ₁ + 1 - y t 0 ∧ δ ≤ μ₂ + q - p * (y t 0) ^ 2) :
    (∀ t ≥ (0 : ℝ), (y t 3 - y t 1) ^ 2 + (y t 4 - y t 2) ^ 2 ≤
      ((y 0 3 - y 0 1) ^ 2 + (y 0 4 - y 0 2) ^ 2) * Real.exp (-2 * δ * t)) ∧
    Tendsto (fun t ↦ y t 3 - y t 1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ y t 4 - y t 2) atTop (𝓝 0) := by
  let V : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ((y s 3 - y s 1) ^ 2 + (y s 4 - y s 2) ^ 2)
  let V' : ℝ → ℝ := fun s ↦
    -((μ₁ + 1 - y s 0) * (y s 3 - y s 1) ^ 2 +
      (μ₂ + q - p * (y s 0) ^ 2) * (y s 4 - y s 2) ^ 2)
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt V (V' s) s :=
    fun s hs ↦ hasDerivAt_activeLyap (hsol s hs)
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) :=
    fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt
  have hV_le : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -(2 * δ) * V s := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := hmargin s hs
    dsimp [V, V']
    nlinarith [sq_nonneg (y s 3 - y s 1), sq_nonneg (y s 4 - y s 2)]
  have hexp : ∀ t ≥ (0 : ℝ), (y t 3 - y t 1) ^ 2 + (y t 4 - y t 2) ^ 2 ≤
      ((y 0 3 - y 0 1) ^ 2 + (y 0 4 - y 0 2) ^ 2) * Real.exp (-2 * δ * t) := fun t ht ↦ by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont
      (fun s hs ↦ (hVd s hs).hasDerivWithinAt) hV_le ht
    dsimp [V] at h
    rw [sub_zero, show -(2 * δ) * t = -2 * δ * t by ring] at h
    linarith
  refine ⟨hexp, ?_, ?_⟩
  · exact tendsto_zero_of_sq_le_mul_exp hδ fun t ht ↦
      le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hexp t ht)
  · exact tendsto_zero_of_sq_le_mul_exp hδ fun t ht ↦
      le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hexp t ht)

/-- **Bounded-prey corollary for active control**: if the prey abundance satisfies
$|x_{1d}(t)| \le M$ for all $t \ge 0$ with $M \ge 0$, $p \ge 0$, $M < \mu_1 + 1$, and
$p M^2 < \mu_2 + q$, then the active-controlled drive–response system synchronizes exponentially. -/
theorem active_sync_of_bounded_prey {p q r μ₁ μ₂ M : ℝ} {y : ℝ → Fin 5 → ℝ}
    (hsol : ∀ t ≥ (0 : ℝ), HasDerivAt y (activeCoupledField p q r μ₁ μ₂ (y t)) t)
    (hp : 0 ≤ p) (hM : 0 ≤ M)
    (hprey : ∀ t ≥ (0 : ℝ), |y t 0| ≤ M)
    (hμ₁ : M < μ₁ + 1) (hμ₂ : p * M ^ 2 < μ₂ + q) :
    ∃ δ > (0 : ℝ),
      (∀ t ≥ (0 : ℝ), (y t 3 - y t 1) ^ 2 + (y t 4 - y t 2) ^ 2 ≤
        ((y 0 3 - y 0 1) ^ 2 + (y 0 4 - y 0 2) ^ 2) * Real.exp (-2 * δ * t)) ∧
      Tendsto (fun t ↦ y t 3 - y t 1) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ y t 4 - y t 2) atTop (𝓝 0) := by
  let δ : ℝ := min (μ₁ + 1 - M) (μ₂ + q - p * M ^ 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, active_sync_global_exp_stable hsol hδ fun t ht ↦ ?_⟩
  have habs := hprey t ht
  have hle : y t 0 ≤ M := (le_abs_self _).trans habs
  have hsq : (y t 0) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (y t 0)]
    nlinarith [abs_nonneg (y t 0)]
  exact ⟨le_trans (min_le_left _ _) (by linarith),
    le_trans (min_le_right _ _) (by nlinarith)⟩

/-- **Non-vacuity witness for active control synchronization**: an explicit global solution of
`activeCoupledField glvBenchP glvBenchQ glvBenchR 1 1` with the drive at the axial equilibrium
$X_1^* = (1, 3, 0)$ and nontrivial initial synchronization errors $e_2(0) = 1$, $e_3(0) = 2$,
satisfying all hypotheses of `active_sync_global_exp_stable` with margin $\delta = 1$. -/
theorem active_sync_witness :
    ∃ y : ℝ → Fin 5 → ℝ,
      (∀ t : ℝ, HasDerivAt y (activeCoupledField glvBenchP glvBenchQ glvBenchR 1 1 (y t)) t) ∧
      (∀ t : ℝ, ![y t 0, y t 1, y t 2] = eqX1 glvBenchR) ∧
      y 0 3 - y 0 1 = 1 ∧ y 0 4 - y 0 2 = 2 ∧
      (∀ t ≥ (0 : ℝ), (1 : ℝ) ≤ 1 + 1 - y t 0 ∧
        (1 : ℝ) ≤ 1 + glvBenchQ - glvBenchP * (y t 0) ^ 2) ∧
      (∀ t ≥ (0 : ℝ), (y t 3 - y t 1) ^ 2 + (y t 4 - y t 2) ^ 2 ≤
        5 * Real.exp (-2 * t)) ∧
      Tendsto (fun t ↦ y t 3 - y t 1) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ y t 4 - y t 2) atTop (𝓝 0) := by
  let y : ℝ → Fin 5 → ℝ := fun t ↦
    ![1, 3, 0, 3 + Real.exp (-t), 2 * Real.exp ((glvBenchP - 4) * t)]
  have hsol : ∀ t : ℝ,
      HasDerivAt y (activeCoupledField glvBenchP glvBenchQ glvBenchR 1 1 (y t)) t := fun t ↦ by
    rw [hasDerivAt_pi_iff]
    intro i
    fin_cases i
    · refine (hasDerivAt_const t (1 : ℝ)).congr_deriv ?_
      simp [y, glvBenchR_def]; norm_num
    · refine (hasDerivAt_const t (3 : ℝ)).congr_deriv ?_
      simp [y]
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp [y]
    · have hd := (hasDerivAt_const t (3 : ℝ)).add
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
      refine hd.congr_deriv ?_
      simp [y]
    · change HasDerivAt (fun s ↦ y s 4)
        (activeCoupledField glvBenchP glvBenchQ glvBenchR 1 1 (y t) 4) t
      have hd := ((Real.hasDerivAt_exp ((glvBenchP - 4) * t)).comp t
        ((hasDerivAt_id t).const_mul (glvBenchP - 4))).const_mul 2
      refine hd.congr_deriv ?_
      rw [activeCoupledField_four, glvBenchQ_def]
      simp [y]
      ring
  have hmargin : ∀ t ≥ (0 : ℝ), (1 : ℝ) ≤ 1 + 1 - y t 0 ∧
      (1 : ℝ) ≤ 1 + glvBenchQ - glvBenchP * (y t 0) ^ 2 := fun t _ ↦ by
    simp only [y, Matrix.cons_val_zero, glvBenchP_def, glvBenchQ_def]
    norm_num
  obtain ⟨hexp, ht₂, ht₃⟩ := active_sync_global_exp_stable (fun t _ ↦ hsol t) one_pos hmargin
  refine ⟨y, hsol, fun t ↦ by
      ext i
      fin_cases i
      · simp [y]
      · simp [y, glvBenchR_def]; norm_num
      · simp [y],
    by simp [y], by simp [y], hmargin, fun t ht ↦ ?_, ht₂, ht₃⟩
  have h := hexp t ht
  have hinit : (y 0 3 - y 0 1) ^ 2 + (y 0 4 - y 0 2) ^ 2 = 5 := by simp [y]; norm_num
  rw [hinit] at h
  simpa [mul_one] using h

/-! ### 2. Section 4.2: Adaptive Control Complete Replacement Synchronization -/

/-- A trajectory `(x₁d, x₂d, x₃d, x₂r, x₃r, P, Q)` on $[0, \infty)$ solving the 5D adaptive
drive–response GLV system (Eqs. (61), (62), (65)) with the **repaired** parameter update law
$\dot{P}(t) = x_{1d}(t)^2 (x_{3r}(t) - x_{3d}(t))^2$ and
$\dot{Q}(t) = -(x_{3r}(t) - x_{3d}(t))^2$. -/
def IsAdaptiveSyncSolution (p q r μ₁ μ₂ : ℝ) (x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ),
    HasDerivAt x₁d (x₁d t * (1 - x₂d t + r * x₁d t - p * x₃d t * x₁d t)) t ∧
    HasDerivAt x₂d (x₂d t * (-1 + x₁d t)) t ∧
    HasDerivAt x₃d (x₃d t * (-q + p * (x₁d t) ^ 2)) t ∧
    HasDerivAt x₂r (x₂r t * (-1 + x₁d t) +
      ((x₂r t - x₂d t) - x₁d t * (x₂r t - x₂d t) - μ₁ * (x₂r t - x₂d t))) t ∧
    HasDerivAt x₃r (x₃r t * (-q + p * (x₁d t) ^ 2) +
      (Q t * (x₃r t - x₃d t) - P t * (x₁d t) ^ 2 * (x₃r t - x₃d t) - μ₂ * (x₃r t - x₃d t))) t ∧
    HasDerivAt P ((x₁d t) ^ 2 * (x₃r t - x₃d t) ^ 2) t ∧
    HasDerivAt Q (-(x₃r t - x₃d t) ^ 2) t

lemma isAdaptiveSyncSolution_def (p q r μ₁ μ₂ : ℝ) (x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ) :
    IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q =
      (∀ t ≥ (0 : ℝ),
        HasDerivAt x₁d (x₁d t * (1 - x₂d t + r * x₁d t - p * x₃d t * x₁d t)) t ∧
        HasDerivAt x₂d (x₂d t * (-1 + x₁d t)) t ∧
        HasDerivAt x₃d (x₃d t * (-q + p * (x₁d t) ^ 2)) t ∧
        HasDerivAt x₂r (x₂r t * (-1 + x₁d t) +
          ((x₂r t - x₂d t) - x₁d t * (x₂r t - x₂d t) - μ₁ * (x₂r t - x₂d t))) t ∧
        HasDerivAt x₃r (x₃r t * (-q + p * (x₁d t) ^ 2) +
          (Q t * (x₃r t - x₃d t) - P t * (x₁d t) ^ 2 * (x₃r t - x₃d t) -
            μ₂ * (x₃r t - x₃d t))) t ∧
        HasDerivAt P ((x₁d t) ^ 2 * (x₃r t - x₃d t) ^ 2) t ∧
        HasDerivAt Q (-(x₃r t - x₃d t) ^ 2) t) := by rfl

lemma isAdaptiveSyncSolution_iff {p q r μ₁ μ₂ : ℝ} {x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ} :
    IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q ↔
      ∀ t ≥ (0 : ℝ),
        HasDerivAt x₁d (x₁d t * (1 - x₂d t + r * x₁d t - p * x₃d t * x₁d t)) t ∧
        HasDerivAt x₂d (x₂d t * (-1 + x₁d t)) t ∧
        HasDerivAt x₃d (x₃d t * (-q + p * (x₁d t) ^ 2)) t ∧
        HasDerivAt x₂r (x₂r t * (-1 + x₁d t) +
          ((x₂r t - x₂d t) - x₁d t * (x₂r t - x₂d t) - μ₁ * (x₂r t - x₂d t))) t ∧
        HasDerivAt x₃r (x₃r t * (-q + p * (x₁d t) ^ 2) +
          (Q t * (x₃r t - x₃d t) - P t * (x₁d t) ^ 2 * (x₃r t - x₃d t) -
            μ₂ * (x₃r t - x₃d t))) t ∧
        HasDerivAt P ((x₁d t) ^ 2 * (x₃r t - x₃d t) ^ 2) t ∧
        HasDerivAt Q (-(x₃r t - x₃d t) ^ 2) t := by exact Iff.rfl

/-- A trajectory `(x₁d, x₂d, x₃d, x₂r, x₃r, P, Q)` on $[0, \infty)$ solving Eqs. (61), (62), (65)
with the **literally printed** parameter update law
$\dot{P}(t) = x_{1d}(t)^2 (x_{3r}(t) - x_{3d}(t))$ of Eq. (74) (L869) and
$\dot{Q}(t) = -(x_{3r}(t) - x_{3d}(t))^2$. -/
def IsPrintedAdaptiveSyncSolution (p q r μ₁ μ₂ : ℝ) (x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ),
    HasDerivAt x₁d (x₁d t * (1 - x₂d t + r * x₁d t - p * x₃d t * x₁d t)) t ∧
    HasDerivAt x₂d (x₂d t * (-1 + x₁d t)) t ∧
    HasDerivAt x₃d (x₃d t * (-q + p * (x₁d t) ^ 2)) t ∧
    HasDerivAt x₂r (x₂r t * (-1 + x₁d t) +
      ((x₂r t - x₂d t) - x₁d t * (x₂r t - x₂d t) - μ₁ * (x₂r t - x₂d t))) t ∧
    HasDerivAt x₃r (x₃r t * (-q + p * (x₁d t) ^ 2) +
      (Q t * (x₃r t - x₃d t) - P t * (x₁d t) ^ 2 * (x₃r t - x₃d t) - μ₂ * (x₃r t - x₃d t))) t ∧
    HasDerivAt P ((x₁d t) ^ 2 * (x₃r t - x₃d t)) t ∧
    HasDerivAt Q (-(x₃r t - x₃d t) ^ 2) t

lemma isPrintedAdaptiveSyncSolution_def (p q r μ₁ μ₂ : ℝ) (x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ) :
    IsPrintedAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q =
      (∀ t ≥ (0 : ℝ),
        HasDerivAt x₁d (x₁d t * (1 - x₂d t + r * x₁d t - p * x₃d t * x₁d t)) t ∧
        HasDerivAt x₂d (x₂d t * (-1 + x₁d t)) t ∧
        HasDerivAt x₃d (x₃d t * (-q + p * (x₁d t) ^ 2)) t ∧
        HasDerivAt x₂r (x₂r t * (-1 + x₁d t) +
          ((x₂r t - x₂d t) - x₁d t * (x₂r t - x₂d t) - μ₁ * (x₂r t - x₂d t))) t ∧
        HasDerivAt x₃r (x₃r t * (-q + p * (x₁d t) ^ 2) +
          (Q t * (x₃r t - x₃d t) - P t * (x₁d t) ^ 2 * (x₃r t - x₃d t) -
            μ₂ * (x₃r t - x₃d t))) t ∧
        HasDerivAt P ((x₁d t) ^ 2 * (x₃r t - x₃d t)) t ∧
        HasDerivAt Q (-(x₃r t - x₃d t) ^ 2) t) := by rfl

lemma isPrintedAdaptiveSyncSolution_iff {p q r μ₁ μ₂ : ℝ} {x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ} :
    IsPrintedAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q ↔
      ∀ t ≥ (0 : ℝ),
        HasDerivAt x₁d (x₁d t * (1 - x₂d t + r * x₁d t - p * x₃d t * x₁d t)) t ∧
        HasDerivAt x₂d (x₂d t * (-1 + x₁d t)) t ∧
        HasDerivAt x₃d (x₃d t * (-q + p * (x₁d t) ^ 2)) t ∧
        HasDerivAt x₂r (x₂r t * (-1 + x₁d t) +
          ((x₂r t - x₂d t) - x₁d t * (x₂r t - x₂d t) - μ₁ * (x₂r t - x₂d t))) t ∧
        HasDerivAt x₃r (x₃r t * (-q + p * (x₁d t) ^ 2) +
          (Q t * (x₃r t - x₃d t) - P t * (x₁d t) ^ 2 * (x₃r t - x₃d t) -
            μ₂ * (x₃r t - x₃d t))) t ∧
        HasDerivAt P ((x₁d t) ^ 2 * (x₃r t - x₃d t)) t ∧
        HasDerivAt Q (-(x₃r t - x₃d t) ^ 2) t := by exact Iff.rfl

/-- Exact synchronization error and parameter estimation error ODEs (Eqs. (66), (68), (69)) along
a repaired adaptive synchronization solution. -/
theorem adaptive_error_derivs {p q r μ₁ μ₂ : ℝ} {x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ}
    (hsol : IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ x₂r s - x₂d s) (-μ₁ * (x₂r t - x₂d t)) t ∧
    HasDerivAt (fun s ↦ x₃r s - x₃d s)
      (-(q - Q t) * (x₃r t - x₃d t) + (p - P t) * (x₁d t) ^ 2 * (x₃r t - x₃d t) -
        μ₂ * (x₃r t - x₃d t)) t ∧
    HasDerivAt (fun s ↦ p - P s) (-(x₁d t) ^ 2 * (x₃r t - x₃d t) ^ 2) t ∧
    HasDerivAt (fun s ↦ q - Q s) ((x₃r t - x₃d t) ^ 2) t := by
  obtain ⟨_, hx₂d, hx₃d, hx₂r, hx₃r, hP, hQ⟩ := isAdaptiveSyncSolution_iff.mp hsol t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hx₂r.sub hx₂d).congr_deriv ?_; ring
  · refine (hx₃r.sub hx₃d).congr_deriv ?_; ring
  · refine ((hasDerivAt_const t p).sub hP).congr_deriv ?_; ring
  · refine ((hasDerivAt_const t q).sub hQ).congr_deriv ?_; ring

/-- Exact derivative of the quadratic adaptive Lyapunov function
$L(t) = \frac{1}{2}(e_2^2 + e_3^2 + e_p^2 + e_q^2)$ along a repaired adaptive solution (Eq. (75)):
$\dot{L}(t) = -\mu_1 e_2(t)^2 - \mu_2 e_3(t)^2$. -/
theorem hasDerivAt_adaptiveLyap {p q r μ₁ μ₂ : ℝ} {x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ}
    (hsol : IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) *
        ((x₂r s - x₂d s) ^ 2 + (x₃r s - x₃d s) ^ 2 + (p - P s) ^ 2 + (q - Q s) ^ 2))
      (-μ₁ * (x₂r t - x₂d t) ^ 2 - μ₂ * (x₃r t - x₃d t) ^ 2) t := by
  obtain ⟨he₂, he₃, hep, heq⟩ := adaptive_error_derivs hsol ht
  refine ((((he₂.pow 2).add (he₃.pow 2)).add (hep.pow 2)).add (heq.pow 2)
    |>.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

/-- **Erratum counterexample #1 (printed update law $\dot{P} = x_{1d}^2 e_3$, Eq. (74), L869)**:
for every choice of parameters $p, q, r, \mu_1, \mu_2 \in \mathbb{R}$ (in particular for all
positive feedback gains $\mu_1, \mu_2 > 0$), there is an exact global solution of
`IsPrintedAdaptiveSyncSolution` with drive at the axial equilibrium $X_1^* = (1, 1 + r, 0)$,
constant synchronization error $e_3(t) = -1$ for all $t$, and linearly diverging parameter
estimates $P(t) = p - \mu_2 - t$, $Q(t) = q - t$; hence $e_3(t) \not\to 0$ as $t \to \infty$. -/
theorem erratum_printed_adaptive_update_diverges (p q r μ₁ μ₂ : ℝ) :
    ∃ x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ,
      IsPrintedAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q ∧
      (∀ t : ℝ, ![x₁d t, x₂d t, x₃d t] = eqX1 r) ∧
      (∀ t : ℝ, x₃r t - x₃d t = -1) ∧
      ¬ Tendsto (fun t ↦ x₃r t - x₃d t) atTop (𝓝 0) := by
  let x₁d : ℝ → ℝ := fun _ ↦ 1
  let x₂d : ℝ → ℝ := fun _ ↦ 1 + r
  let x₃d : ℝ → ℝ := fun _ ↦ 0
  let x₂r : ℝ → ℝ := fun _ ↦ 1 + r
  let x₃r : ℝ → ℝ := fun _ ↦ -1
  let P : ℝ → ℝ := fun t ↦ p - μ₂ - t
  let Q : ℝ → ℝ := fun t ↦ q - t
  refine ⟨x₁d, x₂d, x₃d, x₂r, x₃r, P, Q, ?_, ?_, fun _ ↦ by simp [x₃r, x₃d], ?_⟩
  · rw [isPrintedAdaptiveSyncSolution_iff]
    intro t _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hasDerivAt_const t (1 : ℝ)).congr_deriv ?_; dsimp [x₁d, x₂d, x₃d]; ring
    · refine (hasDerivAt_const t (1 + r)).congr_deriv ?_; dsimp [x₁d, x₂d]; ring
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_; dsimp [x₁d, x₃d]; ring
    · refine (hasDerivAt_const t (1 + r)).congr_deriv ?_; dsimp [x₁d, x₂d, x₂r]; ring
    · refine (hasDerivAt_const t (-1 : ℝ)).congr_deriv ?_; dsimp [x₁d, x₃d, x₃r, P, Q]; ring
    · refine ((hasDerivAt_const t (p - μ₂)).sub (hasDerivAt_id t)).congr_deriv ?_
      dsimp [x₁d, x₃d, x₃r]; ring
    · refine ((hasDerivAt_const t q).sub (hasDerivAt_id t)).congr_deriv ?_
      dsimp [x₃d, x₃r]; ring
  · intro t
    ext i
    fin_cases i <;> simp [x₁d, x₂d, x₃d]
  · intro htend
    have hconst : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) atTop (𝓝 (-1 : ℝ)) := tendsto_const_nhds
    have heq : (fun t : ℝ ↦ x₃r t - x₃d t) = fun _ ↦ (-1 : ℝ) := by funext _; simp [x₃r, x₃d]
    rw [heq] at htend
    have h01 : (-1 : ℝ) = 0 := tendsto_nhds_unique hconst htend
    norm_num at h01

/-- **Erratum counterexample #2 (non-exponential decay of the repaired adaptive error system,
L891)**: even after repairing the update law to $\dot{P} = x_{1d}^2 e_3^2$, the error–parameter
ODEs (Eqs. (68)–(69) with repaired Eq. (74)) with $\mu_2 = 1$ admit an explicit solution on
$[0, \infty)$ with strictly positive uniformly bounded driving signal $0 < x_{1d}(t) \le 2$ whose
synchronization error $e_3(t) = (t + 1)^{-1}$ tends to $0$ only algebraically, not exponentially. -/
theorem erratum_repaired_adaptive_not_always_exponential (μ₁ : ℝ) :
    ∃ x₁d e₂ e₃ e_p e_q : ℝ → ℝ,
      (∀ t ≥ (0 : ℝ), 0 < x₁d t ∧ x₁d t ≤ 2) ∧
      (∀ t ≥ (0 : ℝ),
        HasDerivAt e₂ (-μ₁ * e₂ t) t ∧
        HasDerivAt e₃ (-e_q t * e₃ t + e_p t * (x₁d t) ^ 2 * e₃ t - 1 * e₃ t) t ∧
        HasDerivAt e_p (-(x₁d t) ^ 2 * (e₃ t) ^ 2) t ∧
        HasDerivAt e_q ((e₃ t) ^ 2) t) ∧
      Tendsto e₃ atTop (𝓝 0) ∧
      ¬ ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ t ≥ (0 : ℝ), |e₃ t| ≤ C * Real.exp (-α * t) := by
  let u : ℝ → ℝ := fun t ↦ 4 - 2 / (t + 1) ^ 2
  let x₁d : ℝ → ℝ := fun t ↦ Real.sqrt (2 / ((t + 1) * Real.sqrt (u t)))
  let e₂ : ℝ → ℝ := fun _ ↦ 0
  let e₃ : ℝ → ℝ := fun t ↦ (t + 1)⁻¹
  let e_p : ℝ → ℝ := fun t ↦ -Real.sqrt (u t)
  let e_q : ℝ → ℝ := fun t ↦ -1 - (t + 1)⁻¹
  have hu_ge : ∀ t ≥ (0 : ℝ), 2 ≤ u t := fun t ht ↦ by
    have ht1 : 1 ≤ t + 1 := by linarith
    have hsq : 1 ≤ (t + 1) ^ 2 := by nlinarith
    have hdiv : 2 / (t + 1) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    dsimp [u]
    linarith
  have hu_pos : ∀ t ≥ (0 : ℝ), 0 < u t := fun t ht ↦ lt_of_lt_of_le two_pos (hu_ge t ht)
  have hsu_ge : ∀ t ≥ (0 : ℝ), 1 ≤ Real.sqrt (u t) := fun t ht ↦ by
    have : 1 ≤ u t := by linarith [hu_ge t ht]
    simpa using Real.sqrt_le_sqrt this
  have hx₁d_sq : ∀ t ≥ (0 : ℝ), (x₁d t) ^ 2 = 2 / ((t + 1) * Real.sqrt (u t)) := fun t ht ↦ by
    have hpos : 0 ≤ 2 / ((t + 1) * Real.sqrt (u t)) := by
      have ht1 : 0 < t + 1 := by linarith
      have hsu : 0 < Real.sqrt (u t) := Real.sqrt_pos.mpr (hu_pos t ht)
      positivity
    exact Real.sq_sqrt hpos
  refine ⟨x₁d, e₂, e₃, e_p, e_q, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht1 : 1 ≤ t + 1 := by linarith
    have hsu_pos : 0 < Real.sqrt (u t) := Real.sqrt_pos.mpr (hu_pos t ht)
    have hrad_pos : 0 < 2 / ((t + 1) * Real.sqrt (u t)) := by positivity
    have hrad_le : 2 / ((t + 1) * Real.sqrt (u t)) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hsu_ge t ht]
    refine ⟨Real.sqrt_pos.mpr hrad_pos, ?_⟩
    have hsqrt := Real.sqrt_le_sqrt hrad_le
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at hsqrt
  · intro t ht
    have ht1_pos : 0 < t + 1 := by linarith
    have ht1_ne : t + 1 ≠ 0 := ht1_pos.ne'
    have hu_p : 0 < u t := hu_pos t ht
    have hsu_ne : Real.sqrt (u t) ≠ 0 := (Real.sqrt_pos.mpr hu_p).ne'
    have hinv' : HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (-((t + 1) ^ 2)⁻¹) t := by
      have h := ((hasDerivAt_id t).add_const (1 : ℝ)).inv ht1_ne
      refine h.congr_deriv ?_
      dsimp only [id]
      ring
    have hu_deriv : HasDerivAt u (4 / (t + 1) ^ 3) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2) (2 * (t + 1)) t := by
        have h := (hasDerivAt_pow 2 (t + 1)).comp t ((hasDerivAt_id t).add_const (1 : ℝ))
        refine h.congr_deriv ?_
        ring
      have hinvsq : HasDerivAt (fun s : ℝ ↦ ((s + 1) ^ 2)⁻¹)
          (-(2 * (t + 1)) / ((t + 1) ^ 2) ^ 2) t := hsq.inv (pow_ne_zero 2 ht1_ne)
      have hdiv : HasDerivAt (fun s : ℝ ↦ 2 / (s + 1) ^ 2)
          (2 * (-(2 * (t + 1)) / ((t + 1) ^ 2) ^ 2)) t := by
        simpa [div_eq_mul_inv] using hinvsq.const_mul (2 : ℝ)
      refine ((hasDerivAt_const t (4 : ℝ)).sub hdiv).congr_deriv ?_
      field_simp [ht1_ne]
      ring
    have hep_deriv : HasDerivAt e_p (-((4 / (t + 1) ^ 3) / (2 * Real.sqrt (u t)))) t := by
      have hsq := hu_deriv.sqrt hu_p.ne'
      refine hsq.neg.congr_deriv ?_
      field_simp [hsu_ne]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_; simp [e₂]
    · refine hinv'.congr_deriv ?_
      rw [hx₁d_sq t ht]
      dsimp [e₃, e_p, e_q]
      field_simp [ht1_ne, hsu_ne]
      ring
    · refine hep_deriv.congr_deriv ?_
      rw [hx₁d_sq t ht]
      dsimp [e₃]
      field_simp [ht1_ne, hsu_ne]
      ring
    · refine ((hasDerivAt_const t (-1 : ℝ)).sub hinv').congr_deriv ?_
      dsimp [e₃]
      field_simp [ht1_ne]
      ring
  · have hadd : Tendsto (fun t : ℝ ↦ t + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    exact tendsto_inv_atTop_zero.comp hadd
  · rintro ⟨C, hC, α, hα, hbd⟩
    let t : ℝ := max 1 (4 * C / α ^ 2 + 1)
    have ht0 : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_big : 4 * C / α ^ 2 + 1 ≤ t := le_max_right _ _
    have hle := hbd t ht0
    have he₃_pos : 0 < (t + 1)⁻¹ := inv_pos.mpr (by linarith)
    rw [abs_of_pos he₃_pos] at hle
    have hmul_exp : Real.exp (α * t) ≤ C * (t + 1) := by
      have hexp_pos : 0 < Real.exp (α * t) := Real.exp_pos _
      have h1 : (t + 1)⁻¹ * Real.exp (α * t) ≤ C := by
        calc (t + 1)⁻¹ * Real.exp (α * t)
            ≤ (C * Real.exp (-α * t)) * Real.exp (α * t) :=
              mul_le_mul_of_nonneg_right hle hexp_pos.le
          _ = C * (Real.exp (-α * t) * Real.exp (α * t)) := by ring
          _ = C * Real.exp (-α * t + α * t) := by rw [← Real.exp_add]
          _ = C := by simp
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t + 1 by linarith)
      rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at h2
      linarith
    have hquad : (α * t) ^ 2 / 2 ≤ Real.exp (α * t) := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hα.le ht0) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith [mul_nonneg hα.le ht0]
    have h2Ct : C * (t + 1) ≤ 2 * C * t := by nlinarith
    have hgt : 2 * C * t < (α * t) ^ 2 / 2 := by
      have hαsq : 0 < α ^ 2 := sq_pos_of_pos hα
      have h1 : 4 * C + α ^ 2 ≤ α ^ 2 * t := by
        have := mul_le_mul_of_nonneg_left ht_big hαsq.le
        field_simp [hαsq.ne'] at this
        linarith
      nlinarith
    linarith

private lemma adaptive_lyap_int_bound {p q r μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ}
    (hsol : IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q) :
    let e₂ : ℝ → ℝ := fun t ↦ x₂r t - x₂d t
    let e₃ : ℝ → ℝ := fun t ↦ x₃r t - x₃d t
    let L : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * (e₂ t ^ 2 + e₃ t ^ 2 + (p - P t) ^ 2 + (q - Q t) ^ 2)
    (∀ t ≥ (0 : ℝ), L t ≤ L 0) ∧
    (∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, min μ₁ μ₂ * (e₂ τ ^ 2 + e₃ τ ^ 2) ≤ L 0 - L t) ∧
    IntegrableOn (fun t ↦ e₂ t ^ 2 + e₃ t ^ 2) (Ici 0) volume := by
  dsimp only
  set e₂ : ℝ → ℝ := fun t ↦ x₂r t - x₂d t
  set e₃ : ℝ → ℝ := fun t ↦ x₃r t - x₃d t
  set L : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (e₂ t ^ 2 + e₃ t ^ 2 + (p - P t) ^ 2 + (q - Q t) ^ 2)
  have hL_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt L (-μ₁ * e₂ t ^ 2 - μ₂ * e₃ t ^ 2) t :=
    fun t ht ↦ hasDerivAt_adaptiveLyap hsol ht
  have hL_anti : AntitoneOn L (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hL_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hL_deriv t (interior_subset ht)).deriv]
    nlinarith [sq_nonneg (e₂ t), sq_nonneg (e₃ t)]
  have hL_le : ∀ t ≥ (0 : ℝ), L t ≤ L 0 := fun t ht ↦ hL_anti (by exact le_rfl) ht ht
  have hL_nonneg : ∀ t : ℝ, 0 ≤ L t := fun t ↦ by dsimp [L]; positivity
  have he₂_cont : ContinuousOn e₂ (Ici 0) :=
    fun t ht ↦ (adaptive_error_derivs hsol ht).1.continuousAt.continuousWithinAt
  have he₃_cont : ContinuousOn e₃ (Ici 0) :=
    fun t ht ↦ (adaptive_error_derivs hsol ht).2.1.continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn (fun t ↦ e₂ t ^ 2 + e₃ t ^ 2) (Ici 0) :=
    (he₂_cont.pow 2).add (he₃_cont.pow 2)
  have hint_bound : ∀ t ≥ (0 : ℝ),
      ∫ τ in (0 : ℝ)..t, min μ₁ μ₂ * (e₂ τ ^ 2 + e₃ τ ^ 2) ≤ L 0 - L t := fun t ht ↦ by
    have hsub : uIcc (0 : ℝ) t ⊆ Ici 0 := by
      rw [uIcc_of_le ht]
      exact fun τ hτ ↦ hτ.1
    have hL'_cont : ContinuousOn (fun τ ↦ -μ₁ * e₂ τ ^ 2 - μ₂ * e₃ τ ^ 2) (uIcc 0 t) :=
      ((continuousOn_const.mul (he₂_cont.pow 2)).sub
        (continuousOn_const.mul (he₃_cont.pow 2))).mono hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hL_deriv τ (hsub hτ)) (hL'_cont.intervalIntegrable)
    have hneg_eq : ∫ τ in (0 : ℝ)..t, (μ₁ * e₂ τ ^ 2 + μ₂ * e₃ τ ^ 2) = L 0 - L t := by
      have hfun : (fun τ ↦ μ₁ * e₂ τ ^ 2 + μ₂ * e₃ τ ^ 2) =
          fun τ ↦ -(-μ₁ * e₂ τ ^ 2 - μ₂ * e₃ τ ^ 2) := by funext τ; ring
      rw [hfun, intervalIntegral.integral_neg, hftc]
      ring
    have hmono : ∫ τ in (0 : ℝ)..t, min μ₁ μ₂ * (e₂ τ ^ 2 + e₃ τ ^ 2) ≤
        ∫ τ in (0 : ℝ)..t, (μ₁ * e₂ τ ^ 2 + μ₂ * e₃ τ ^ 2) := by
      refine intervalIntegral.integral_mono_on ht
        ((continuousOn_const.mul hu_cont).mono hsub).intervalIntegrable
        (((continuousOn_const.mul (he₂_cont.pow 2)).add
          (continuousOn_const.mul (he₃_cont.pow 2))).mono hsub).intervalIntegrable
        fun τ _ ↦ ?_
      nlinarith [min_le_left μ₁ μ₂, min_le_right μ₁ μ₂, sq_nonneg (e₂ τ), sq_nonneg (e₃ τ)]
    linarith
  have hu_int : IntegrableOn (fun t ↦ e₂ t ^ 2 + e₃ t ^ 2) (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hμ_pos : 0 < min μ₁ μ₂ := lt_min hμ₁ hμ₂
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := L 0 / min μ₁ μ₂)
      (a := (0 : ℝ)) (b := fun n : ℕ ↦ (n : ℝ)) (l := atTop) ?_ tendsto_natCast_atTop_atTop ?_
    · intro n
      have hsub : Icc (0 : ℝ) (n : ℝ) ⊆ Ici 0 := fun τ hτ ↦ hτ.1
      exact (hu_cont.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards with n
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 := hint_bound (n : ℝ) hn
      rw [intervalIntegral.integral_const_mul] at h1
      have hnorm : ∫ τ in (0 : ℝ)..(n : ℝ), ‖e₂ τ ^ 2 + e₃ τ ^ 2‖ =
          ∫ τ in (0 : ℝ)..(n : ℝ), (e₂ τ ^ 2 + e₃ τ ^ 2) := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
      rw [hnorm, le_div_iff₀' hμ_pos]
      linarith [hL_nonneg (n : ℝ)]
  exact ⟨hL_le, hint_bound, hu_int⟩

private lemma adaptive_error_sq_barbalat {p q r μ₁ μ₂ M : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ}
    (hsol : IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q)
    (hM : ∀ t ≥ (0 : ℝ), |x₁d t| ≤ M)
    (hL_le : ∀ t ≥ (0 : ℝ),
      (1 / 2 : ℝ) * ((x₂r t - x₂d t) ^ 2 + (x₃r t - x₃d t) ^ 2 + (p - P t) ^ 2 + (q - Q t) ^ 2) ≤
      (1 / 2 : ℝ) * ((x₂r 0 - x₂d 0) ^ 2 + (x₃r 0 - x₃d 0) ^ 2 + (p - P 0) ^ 2 + (q - Q 0) ^ 2))
    (hu_int : IntegrableOn (fun t ↦ (x₂r t - x₂d t) ^ 2 + (x₃r t - x₃d t) ^ 2) (Ici 0) volume) :
    UniformContinuousOn (fun t ↦ (x₂r t - x₂d t) ^ 2 + (x₃r t - x₃d t) ^ 2) (Ici 0) ∧
    Tendsto (fun t ↦ (x₂r t - x₂d t) ^ 2 + (x₃r t - x₃d t) ^ 2) atTop (𝓝 0) := by
  set e₂ : ℝ → ℝ := fun t ↦ x₂r t - x₂d t
  set e₃ : ℝ → ℝ := fun t ↦ x₃r t - x₃d t
  set e_p : ℝ → ℝ := fun t ↦ p - P t
  set e_q : ℝ → ℝ := fun t ↦ q - Q t
  set L0 : ℝ := (1 / 2 : ℝ) * (e₂ 0 ^ 2 + e₃ 0 ^ 2 + e_p 0 ^ 2 + e_q 0 ^ 2)
  set B : ℝ := Real.sqrt (2 * L0)
  have habs_le : ∀ t ≥ (0 : ℝ), |e₂ t| ≤ B ∧ |e₃ t| ≤ B ∧ |e_p t| ≤ B ∧ |e_q t| ≤ B :=
    fun t ht ↦ by
      have h := hL_le t ht
      have h1 : e₂ t ^ 2 ≤ 2 * L0 := by
        nlinarith [sq_nonneg (e₃ t), sq_nonneg (e_p t), sq_nonneg (e_q t)]
      have h2 : e₃ t ^ 2 ≤ 2 * L0 := by
        nlinarith [sq_nonneg (e₂ t), sq_nonneg (e_p t), sq_nonneg (e_q t)]
      have h3 : e_p t ^ 2 ≤ 2 * L0 := by
        nlinarith [sq_nonneg (e₂ t), sq_nonneg (e₃ t), sq_nonneg (e_q t)]
      have h4 : e_q t ^ 2 ≤ 2 * L0 := by
        nlinarith [sq_nonneg (e₂ t), sq_nonneg (e₃ t), sq_nonneg (e_p t)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h3
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h4
  have hx₁d_cont : ContinuousOn x₁d (Ici 0) :=
    fun t ht ↦ (isAdaptiveSyncSolution_iff.mp hsol t ht).1.continuousAt.continuousWithinAt
  have he₂_cont : ContinuousOn e₂ (Ici 0) :=
    fun t ht ↦ (adaptive_error_derivs hsol ht).1.continuousAt.continuousWithinAt
  have he₃_cont : ContinuousOn e₃ (Ici 0) :=
    fun t ht ↦ (adaptive_error_derivs hsol ht).2.1.continuousAt.continuousWithinAt
  have hep_cont : ContinuousOn e_p (Ici 0) :=
    fun t ht ↦ (adaptive_error_derivs hsol ht).2.2.1.continuousAt.continuousWithinAt
  have heq_cont : ContinuousOn e_q (Ici 0) :=
    fun t ht ↦ (adaptive_error_derivs hsol ht).2.2.2.continuousAt.continuousWithinAt
  let ν : ℝ → ℝ := fun t ↦
    2 * e₂ t * (-μ₁ * e₂ t) +
      2 * e₃ t * (-(e_q t) * e₃ t + e_p t * (x₁d t) ^ 2 * e₃ t - μ₂ * e₃ t)
  let K : ℝ := 2 * μ₁ * B ^ 2 + 2 * (B + B * M ^ 2 + μ₂) * B ^ 2
  have hν_cont : ContinuousOn ν (Ici 0) :=
    ((continuousOn_const.mul he₂_cont).mul (continuousOn_const.mul he₂_cont)).add
      ((continuousOn_const.mul he₃_cont).mul
        (((heq_cont.neg.mul he₃_cont).add
          ((hep_cont.mul (hx₁d_cont.pow 2)).mul he₃_cont)).sub
          (continuousOn_const.mul he₃_cont)))
  have hν_bd : ∀ t ≥ (0 : ℝ), ‖ν t‖ ≤ K := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    obtain ⟨hb₂, hb₃, hbp, hbq⟩ := habs_le t ht
    have hx1 : (x₁d t) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (x₁d t)]
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM t ht)
      nlinarith [hM t ht, abs_nonneg (x₁d t)]
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have h1 : |2 * e₂ t * (-μ₁ * e₂ t)| ≤ 2 * μ₁ * B ^ 2 := by
      rw [show 2 * e₂ t * (-μ₁ * e₂ t) = -(2 * μ₁ * e₂ t ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      have h2 : e₂ t ^ 2 ≤ B ^ 2 := by rw [← sq_abs (e₂ t)]; nlinarith [abs_nonneg (e₂ t)]
      nlinarith
    have h2 : |2 * e₃ t * (-(e_q t) * e₃ t + e_p t * (x₁d t) ^ 2 * e₃ t - μ₂ * e₃ t)| ≤
        2 * (B + B * M ^ 2 + μ₂) * B ^ 2 := by
      rw [show 2 * e₃ t * (-(e_q t) * e₃ t + e_p t * (x₁d t) ^ 2 * e₃ t - μ₂ * e₃ t) =
          2 * (-e_q t + e_p t * (x₁d t) ^ 2 - μ₂) * e₃ t ^ 2 by ring,
        abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg (e₃ t))]
      have hcoeff : |-e_q t + e_p t * (x₁d t) ^ 2 - μ₂| ≤ B + B * M ^ 2 + μ₂ := by
        calc |-e_q t + e_p t * (x₁d t) ^ 2 - μ₂|
            ≤ |-e_q t + e_p t * (x₁d t) ^ 2| + |μ₂| := abs_sub _ _
          _ ≤ |-e_q t| + |e_p t * (x₁d t) ^ 2| + |μ₂| := by gcongr; exact abs_add_le _ _
          _ = |e_q t| + |e_p t| * (x₁d t) ^ 2 + μ₂ := by
              rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (x₁d t)), abs_of_pos hμ₂]
          _ ≤ B + B * M ^ 2 + μ₂ := by gcongr
      have he₃sq : e₃ t ^ 2 ≤ B ^ 2 := by rw [← sq_abs (e₃ t)]; nlinarith [abs_nonneg (e₃ t)]
      have hnonneg : 0 ≤ B + B * M ^ 2 + μ₂ := by positivity
      nlinarith
    have htri : |ν t| ≤ |2 * e₂ t * (-μ₁ * e₂ t)| +
        |2 * e₃ t * (-(e_q t) * e₃ t + e_p t * (x₁d t) ^ 2 * e₃ t - μ₂ * e₃ t)| :=
      abs_add_le _ _
    dsimp [K]
    linarith
  exact ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound
    (ξ := fun _ ↦ (0 : ℝ)) (ν := ν) (M := K) hu_int
    (fun t ht ↦ by
      obtain ⟨he₂, he₃, _, _⟩ := adaptive_error_derivs hsol ht
      refine ((he₂.pow 2).add (he₃.pow 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, zero_add, ν]
      ring)
    integrableOn_zero (hν_cont.aestronglyMeasurable measurableSet_Ici) hν_bd

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℝ → ℝ}
    (hf : Tendsto (fun t ↦ f t ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hf (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hlt : f t ^ 2 < ε ^ 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg (f t))] using hT t ht
  rw [Real.dist_eq, sub_zero]
  nlinarith [sq_abs (f t), abs_nonneg (f t)]

private lemma adaptive_param_tendsto {p q r μ₁ μ₂ : ℝ} {x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ}
    (hsol : IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q)
    (hL_le : ∀ t ≥ (0 : ℝ),
      (1 / 2 : ℝ) * ((x₂r t - x₂d t) ^ 2 + (x₃r t - x₃d t) ^ 2 + (p - P t) ^ 2 + (q - Q t) ^ 2) ≤
      (1 / 2 : ℝ) * ((x₂r 0 - x₂d 0) ^ 2 + (x₃r 0 - x₃d 0) ^ 2 + (p - P 0) ^ 2 + (q - Q 0) ^ 2)) :
    (∃ P_lim : ℝ, Tendsto P atTop (𝓝 P_lim)) ∧ (∃ Q_lim : ℝ, Tendsto Q atTop (𝓝 Q_lim)) := by
  set L0 : ℝ := (1 / 2 : ℝ) *
    ((x₂r 0 - x₂d 0) ^ 2 + (x₃r 0 - x₃d 0) ^ 2 + (p - P 0) ^ 2 + (q - Q 0) ^ 2)
  set B : ℝ := Real.sqrt (2 * L0)
  have hbp : ∀ t ≥ (0 : ℝ), |p - P t| ≤ B := fun t ht ↦ by
    have h := hL_le t ht
    have hsq : (p - P t) ^ 2 ≤ 2 * L0 := by
      nlinarith [sq_nonneg (x₂r t - x₂d t), sq_nonneg (x₃r t - x₃d t), sq_nonneg (q - Q t)]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hbq : ∀ t ≥ (0 : ℝ), |q - Q t| ≤ B := fun t ht ↦ by
    have h := hL_le t ht
    have hsq : (q - Q t) ^ 2 ≤ 2 * L0 := by
      nlinarith [sq_nonneg (x₂r t - x₂d t), sq_nonneg (x₃r t - x₃d t), sq_nonneg (p - P t)]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  constructor
  · have hP_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt P ((x₁d t) ^ 2 * (x₃r t - x₃d t) ^ 2) t :=
      fun t ht ↦ (isAdaptiveSyncSolution_iff.mp hsol t ht).2.2.2.2.2.1
    have hP_mono : MonotoneOn P (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht ↦ (hP_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hP_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [(hP_deriv t (interior_subset ht)).deriv]
      positivity
    let Pf : ℝ → ℝ := fun t ↦ P (max t 0)
    have hPf_mono : Monotone Pf := fun a b hab ↦
      hP_mono (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    have hPf_bdd : BddAbove (range Pf) := by
      refine ⟨p + B, ?_⟩
      rintro _ ⟨t, rfl⟩
      linarith [(abs_le.mp (hbp (max t 0) (le_max_right t 0))).1]
    refine ⟨⨆ t, Pf t, ?_⟩
    refine (tendsto_atTop_ciSup hPf_mono hPf_bdd).congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    simp [Pf, max_eq_left ht]
  · have hQ_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt Q (-(x₃r t - x₃d t) ^ 2) t :=
      fun t ht ↦ (isAdaptiveSyncSolution_iff.mp hsol t ht).2.2.2.2.2.2
    have hQ_anti : AntitoneOn Q (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t ht ↦ (hQ_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hQ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [(hQ_deriv t (interior_subset ht)).deriv]
      nlinarith [sq_nonneg (x₃r t - x₃d t)]
    let Qf : ℝ → ℝ := fun t ↦ Q (max t 0)
    have hQf_anti : Antitone Qf := fun a b hab ↦
      hQ_anti (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    have hQf_bdd : BddBelow (range Qf) := by
      refine ⟨q - B, ?_⟩
      rintro _ ⟨t, rfl⟩
      linarith [(abs_le.mp (hbq (max t 0) (le_max_right t 0))).2]
    refine ⟨⨅ t, Qf t, ?_⟩
    refine (tendsto_atTop_ciInf hQf_anti hQf_bdd).congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    simp [Qf, max_eq_left ht]

/-- **Repaired Theorem 8 — global asymptotic synchronization under adaptive control**: for all
$p, q, r \in \mathbb{R}$ and positive feedback gains $\mu_1, \mu_2 > 0$, any trajectory of the
repaired adaptive system `IsAdaptiveSyncSolution` on $[0, \infty)$ with uniformly bounded prey
signal $|x_{1d}(t)| \le M$ satisfies:
1. global Lyapunov monotonicity $L(t) \le L(0)$ (hence global $L^\infty$ boundedness of
   $e_2, e_3, e_p, e_q$);
2. the $L^2$ dissipation bound $\int_0^t \min(\mu_1, \mu_2)(e_2^2 + e_3^2)\,d\tau \le L(0) - L(t)$
   and global integrability $e_2^2 + e_3^2 \in L^1([0, \infty))$;
3. uniform continuity of $e_2^2 + e_3^2$ on $[0, \infty)$;
4. exact exponential decay $e_2(t) = e_2(0) e^{-\mu_1 t}$;
5. global asymptotic synchronization $e_2(t) \to 0$ and $e_3(t) \to 0$ via Barbalat's lemma; and
6. monotone convergence of the parameter estimates $P(t)$ and $Q(t)$ to finite limits. -/
theorem adaptive_sync_global_asymptotic_stability {p q r μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ}
    (hsol : IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q)
    (hprey_bdd : ∃ M : ℝ, ∀ t ≥ (0 : ℝ), |x₁d t| ≤ M) :
    let e₂ : ℝ → ℝ := fun t ↦ x₂r t - x₂d t
    let e₃ : ℝ → ℝ := fun t ↦ x₃r t - x₃d t
    let e_p : ℝ → ℝ := fun t ↦ p - P t
    let e_q : ℝ → ℝ := fun t ↦ q - Q t
    let L : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (e₂ t ^ 2 + e₃ t ^ 2 + e_p t ^ 2 + e_q t ^ 2)
    (∀ t ≥ (0 : ℝ), L t ≤ L 0) ∧
    (∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, min μ₁ μ₂ * (e₂ τ ^ 2 + e₃ τ ^ 2) ≤ L 0 - L t) ∧
    IntegrableOn (fun t ↦ e₂ t ^ 2 + e₃ t ^ 2) (Ici 0) volume ∧
    UniformContinuousOn (fun t ↦ e₂ t ^ 2 + e₃ t ^ 2) (Ici 0) ∧
    (∀ t ≥ (0 : ℝ), e₂ t = e₂ 0 * Real.exp (-μ₁ * t)) ∧
    (Tendsto e₂ atTop (𝓝 0) ∧ Tendsto e₃ atTop (𝓝 0)) ∧
    ((∃ P_lim : ℝ, Tendsto P atTop (𝓝 P_lim)) ∧ (∃ Q_lim : ℝ, Tendsto Q atTop (𝓝 Q_lim))) := by
  dsimp only
  set e₂ : ℝ → ℝ := fun t ↦ x₂r t - x₂d t
  set e₃ : ℝ → ℝ := fun t ↦ x₃r t - x₃d t
  obtain ⟨M, hM⟩ := hprey_bdd
  obtain ⟨hL_le, hint_bound, hu_int⟩ := adaptive_lyap_int_bound hμ₁ hμ₂ hsol
  obtain ⟨hu_uc, hu_tend⟩ := adaptive_error_sq_barbalat hμ₁ hμ₂ hsol hM hL_le hu_int
  have he₂_exact : ∀ t ≥ (0 : ℝ), e₂ t = e₂ 0 * Real.exp (-μ₁ * t) := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ e₂ s * Real.exp (μ₁ * s)
    have hg_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g 0 s := fun s hs ↦ by
      have he := (adaptive_error_derivs hsol hs).1
      have hexp : HasDerivAt (fun τ ↦ Real.exp (μ₁ * τ)) (μ₁ * Real.exp (μ₁ * s)) s := by
        have h := (Real.hasDerivAt_exp (μ₁ * s)).comp s ((hasDerivAt_id s).const_mul μ₁)
        simpa [Function.comp_def, mul_comm] using h
      refine (he.mul hexp).congr_deriv ?_
      ring
    have hg_const : g t = g 0 := Convex.is_const_of_fderivWithin_eq_zero (convex_Ici 0)
      (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have h := (hg_deriv s hs).hasDerivWithinAt (s := Ici 0)
        rw [h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
        ext
        simp)
      ht (by exact le_rfl)
    have hmul : e₂ t * Real.exp (μ₁ * t) = e₂ 0 := by simpa [g] using hg_const
    calc e₂ t = (e₂ t * Real.exp (μ₁ * t)) * Real.exp (-μ₁ * t) := by
          rw [mul_assoc, ← Real.exp_add, show μ₁ * t + -μ₁ * t = 0 by ring, Real.exp_zero, mul_one]
      _ = e₂ 0 * Real.exp (-μ₁ * t) := by rw [hmul]
  have htend_e₂ : Tendsto e₂ atTop (𝓝 0) :=
    tendsto_zero_of_sq_tendsto_zero <|
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ le_add_of_nonneg_right (sq_nonneg _)) hu_tend
  have htend_e₃ : Tendsto e₃ atTop (𝓝 0) :=
    tendsto_zero_of_sq_tendsto_zero <|
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ le_add_of_nonneg_left (sq_nonneg _)) hu_tend
  exact ⟨hL_le, hint_bound, hu_int, hu_uc, he₂_exact, ⟨htend_e₂, htend_e₃⟩,
    adaptive_param_tendsto hsol hL_le⟩

/-- **Intended-domain non-vacuity witness for repaired adaptive synchronization**: for every choice
of parameters $p, q \in \mathbb{R}$ and $r, \mu_1, \mu_2 > 0$, there is an explicit closed-form
nontrivial solution of `IsAdaptiveSyncSolution` with ecologically feasible drive at
$X_1^* = (1, 1 + r, 0) \in \mathbb{R}_+^3$, strictly positive response states, initial errors
$e_2(0) = 1$, $e_3(0) = 1$, uniformly bounded prey signal, and asymptotic synchronization
$e_2(t), e_3(t) \to 0$. -/
theorem adaptive_sync_witness (p q : ℝ) {r μ₁ μ₂ : ℝ} (hr : 0 < r)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∃ x₁d x₂d x₃d x₂r x₃r P Q : ℝ → ℝ,
      IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q ∧
      (∀ t : ℝ, ![x₁d t, x₂d t, x₃d t] = eqX1 r) ∧
      (∀ t : ℝ, ![x₁d t, x₂d t, x₃d t] ∈ nonnegOctant ∧ 0 < x₂r t ∧ 0 < x₃r t) ∧
      x₂r 0 - x₂d 0 = 1 ∧ x₃r 0 - x₃d 0 = 1 ∧
      (∃ M : ℝ, ∀ t ≥ (0 : ℝ), |x₁d t| ≤ M) ∧
      Tendsto (fun t ↦ x₂r t - x₂d t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ x₃r t - x₃d t) atTop (𝓝 0) := by
  let s₂ : ℝ := Real.sqrt 2
  have hs₂_sq : s₂ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let x₁d : ℝ → ℝ := fun _ ↦ 1
  let x₂d : ℝ → ℝ := fun _ ↦ 1 + r
  let x₃d : ℝ → ℝ := fun _ ↦ 0
  let x₂r : ℝ → ℝ := fun t ↦ (1 + r) + Real.exp (-μ₁ * t)
  let x₃r : ℝ → ℝ := fun t ↦ (Real.cosh (s₂ * t))⁻¹
  let P : ℝ → ℝ := fun t ↦ p + (s₂ / 2) * Real.tanh (s₂ * t)
  let Q : ℝ → ℝ := fun t ↦ q + μ₂ - (s₂ / 2) * Real.tanh (s₂ * t)
  have hsol : IsAdaptiveSyncSolution p q r μ₁ μ₂ x₁d x₂d x₃d x₂r x₃r P Q := by
    rw [isAdaptiveSyncSolution_iff]
    intro t _
    have hcosh_ne : Real.cosh (s₂ * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hlin : HasDerivAt (fun τ : ℝ ↦ s₂ * τ) s₂ t := by
      simpa using (hasDerivAt_id t).const_mul s₂
    have htanh_d : HasDerivAt (fun τ ↦ Real.tanh (s₂ * τ)) (s₂ / Real.cosh (s₂ * t) ^ 2) t := by
      have h := (Real.hasDerivAt_tanh (s₂ * t)).comp t hlin
      refine h.congr_deriv ?_
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hasDerivAt_const t (1 : ℝ)).congr_deriv ?_; dsimp [x₁d, x₂d, x₃d]; ring
    · refine (hasDerivAt_const t (1 + r)).congr_deriv ?_; dsimp [x₁d, x₂d]; ring
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_; dsimp [x₁d, x₃d]; ring
    · have hexp : HasDerivAt (fun τ ↦ Real.exp (-μ₁ * τ)) (-μ₁ * Real.exp (-μ₁ * t)) t := by
        have h := (Real.hasDerivAt_exp (-μ₁ * t)).comp t ((hasDerivAt_id t).const_mul (-μ₁))
        simpa [Function.comp_def, mul_comm] using h
      refine ((hasDerivAt_const t (1 + r)).add hexp).congr_deriv ?_
      dsimp [x₁d, x₂d, x₂r]; ring
    · have hcosh_d : HasDerivAt (fun τ ↦ Real.cosh (s₂ * τ)) (Real.sinh (s₂ * t) * s₂) t :=
        (Real.hasDerivAt_cosh (s₂ * t)).comp t hlin
      refine (hcosh_d.inv hcosh_ne).congr_deriv ?_
      dsimp [x₁d, x₃d, x₃r, P, Q]
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hcosh_ne]
      ring
    · refine ((hasDerivAt_const t p).add (htanh_d.const_mul (s₂ / 2))).congr_deriv ?_
      dsimp [x₁d, x₃d, x₃r]
      have hhalf :
          s₂ / 2 * (s₂ / Real.cosh (s₂ * t) ^ 2) = (s₂ ^ 2 / 2) / Real.cosh (s₂ * t) ^ 2 := by
        ring
      rw [zero_add, hhalf, hs₂_sq]
      field_simp [hcosh_ne]
      ring
    · refine ((hasDerivAt_const t (q + μ₂)).sub (htanh_d.const_mul (s₂ / 2))).congr_deriv ?_
      dsimp [x₃d, x₃r]
      have hhalf :
          s₂ / 2 * (s₂ / Real.cosh (s₂ * t) ^ 2) = (s₂ ^ 2 / 2) / Real.cosh (s₂ * t) ^ 2 := by
        ring
      rw [zero_sub, hhalf, hs₂_sq]
      field_simp [hcosh_ne]
      ring
  have hprey : ∃ M : ℝ, ∀ t ≥ (0 : ℝ), |x₁d t| ≤ M := ⟨1, fun _ _ ↦ by simp [x₁d]⟩
  have hmain := adaptive_sync_global_asymptotic_stability hμ₁ hμ₂ hsol hprey
  have hdrive : ∀ t : ℝ, ![x₁d t, x₂d t, x₃d t] = eqX1 r := fun t ↦ by
    ext i; fin_cases i <;> simp [x₁d, x₂d, x₃d]
  refine ⟨x₁d, x₂d, x₃d, x₂r, x₃r, P, Q, hsol, hdrive, fun t ↦ ?_,
    by simp [x₂r, x₂d], by simp [x₃r, x₃d], hprey, hmain.2.2.2.2.2.1.1, hmain.2.2.2.2.2.1.2⟩
  refine ⟨?_, ?_, inv_pos.mpr (Real.cosh_pos _)⟩
  · rw [hdrive t, mem_nonnegOctant_iff]
    intro i
    fin_cases i
    · simp
    · simp; linarith
    · simp
  · dsimp [x₂r]
    linarith [Real.exp_pos (-μ₁ * t)]

end Papers.arxiv_2301_03557
