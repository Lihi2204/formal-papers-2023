module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Mohamed Maghenem,
and Emmanuel Witrant, "On the Intelligent Proportional Controller Applied to Linear Systems",
arXiv:2309.06992, https://arxiv.org/abs/2309.06992. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_06992.Instability
public import Papers.arxiv_2309_06992.Stability

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Numerical Examples and Experimental Model Verification for Delayed iP Control

Formalization of Section V (`\label{numerical_examples}`, Examples 1--3) and the algebraic/model
claims of Section VI (`\label{experiments}`, `\eqref{model}`) of Mohamed Camil Belhadjoudja,
Mohamed Maghenem, and Emmanuel Witrant, *On the Intelligent Proportional Controller Applied to
Linear Systems* (`arXiv:2309.06992v1`, `MFC.tex`):

* **Example 1**: First-order unstable plant $\dot{y} = y + u$. Exact
  characterization $|1 / (1 + 1/\alpha)| > 1 \iff \alpha < -1/2 \wedge \alpha \neq -1$,
  instability for all $\alpha < -1/2$ and $(\alpha, K) \neq (-1, -1)$, advanced-type reduction
  $\dot{y}_\tau = -(1 + K) y + y_\tau$ at $\alpha = -1$ ($K = 100, \tau = 0.01$), and neutral
  reduction $\dot{y} - 2\dot{y}_\tau = (2 + K) y - 2 y_\tau$ at $\alpha = -2$ ($K = 10$).
* **Example 2**: Second-order plant $\ddot{y} = y + u$ ($a = 2 > b + 1 = 1$),
  lack of exponential stability for all $\alpha \neq 0$, $K \in \mathbb{R}$, $\tau > 0$ (including
  $\alpha = 0.1, K = 5, \tau = 0.1$), and neutral closed-loop equation.
* **Example 3 (`\label{exptun}`, `\eqref{lastsystem}`, `\eqref{preprelast}`)**: First-order plant
  $\dot{y} + \alpha_2 y = \beta_1 u$ ($\beta_1 \neq 0$). Explicit parameter tuning
  $\alpha = \theta \mathrm{sign}(\beta_1)$ ($\theta > 0, K > 0, \tau |\alpha_2| \theta <
  |\beta_1|$) proving exponential stability via Theorem 2, universal
  stabilizability for any fixed delay $\tau > 0$, concrete verification for $\alpha_2 = -1,
  \beta_1 = 2, \tau = 0.1, \alpha = 0.01, K \in \{1, 2, 3\}$, and a counterexample to the printed
  sign/modulus expression `\eqref{eqexplast}` when $\beta_1 < 0$.
* **Section VI (`\label{experiments}`, `\eqref{model}`)**: Algebraic equivalence of the
  backward-Euler discrete-time iP controller recurrence and verification that the identified
  electronic throttle-valve model $\ddot{y} + 32.16\dot{y} + 1875 y = 65.82\dot{u} - 85.89 u$
  violates condition `\eqref{prop2condition3}` of Theorem 2 at $\alpha = 2000, K = 4000,
  \tau = 0.05$.

## Source correspondence

* `MFC.tex` (`arXiv:2309.06992v1`):
  * Section V, Example 1: `example1_alpha_criterion_iff`,
    `example1_unstable_of_lt_neg_half`, `example1_advanced_closedLoop_eq`,
    `example1_advanced_benchmark_unstable`, `example1_neutral_closedLoop_eq`,
    `example1_neutral_benchmark_unstable`.
  * Section V, Example 2: `example2_not_expStable`,
    `example2_benchmark_not_expStable`, `example2_closedLoop_neutral_eq`.
  * Section V, Example 3 (`\label{exptun}`, `\eqref{lastsystem}`, `\eqref{preprelast}`,
    `\eqref{eqexplast}`): `example3_closedLoop_neutral_eq`, `example3_expStable_of_tuned_params`,
    `exists_ip_gains_expStable_order_one`, `example3_benchmark_expStable`,
    `example3_eqexplast_erratum_counterexample`.
  * Section VI (`\label{experiments}`, `\eqref{model}`): `discreteBackwardEulerIP`,
    `discreteBackwardEulerIP_eq`, `throttleValveModel_violates_prop2condition3`.

## Formalization Notes

* In Example 3 (`\eqref{eqexplast}`, `MFC.tex:766-768`), the printed inequality writes
  `-(1 + |\beta_1|/\theta)(\alpha_2 + (\beta_1/\theta)K) + \tau |\alpha_2| |\alpha_2 +
  (|\beta_1|/\theta)K| + |\alpha_2| < 0` with an un-absoluted `\beta_1/\theta` and an extra
  `\alpha_2` shift from omitting `+\alpha_2` in `A_2 = (-\bar{\alpha}_2 + \alpha_2)/\bar{\alpha}_1`.
  For $\alpha_2 = 1, \beta_1 = -2, \theta = 1, K = 1, \tau = 0.1$ ($\alpha = -1$), the printed
  expression equals $4.3 > 0$, whereas condition `\eqref{prop2condition4}` holds ($-3.8/3 < 0$) and
  the closed-loop system is exponentially stable (`example3_eqexplast_erratum_counterexample`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2309_06992

private lemma orderOne_closedLoop_eq {α₂ β₁ αCtrl K τ : ℝ} (hαCtrl : αCtrl ≠ 0) (hτ : 0 < τ)
    {y u : ℝ → ℝ}
    (hsol : IsIPClosedLoopSol (![1, α₂] : Fin 2 → ℝ) (![β₁] : Fin 1 → ℝ) αCtrl K τ y u) :
    ∀ t : ℝ, 0 ≤ t →
      (1 + β₁ / αCtrl) * deriv y t - deriv y (t - τ) =
        (-α₂ - (β₁ / αCtrl) * K) * y t + α₂ * y (t - τ) := by
  have hpd := isNeutralPDSol_of_isIPClosedLoopSol (by omega : 0 < 1) hαCtrl hτ hsol
  intro t ht
  have heq := hpd.2 t ht
  rw [linearDiffOp_fin_two, linearDiffOp_fin_two, linearDiffOp_fin_two] at heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.last_zero, ipEquivalentPDGains_def,
    Fin.val_zero, ↓reduceDIte, Fin.val_one, one_ne_zero] at heq
  have hd_shift : deriv (fun s ↦ y (s - τ)) t = deriv y (t - τ) := by
    simpa [iteratedDeriv_one] using congrFun (iteratedDeriv_comp_sub_const 1 y τ) t
  rw [hd_shift] at heq
  have h1 : -(1 / αCtrl) * β₁ * K = -(β₁ / αCtrl * K) := by ring
  have h2 : -(1 / αCtrl) * β₁ = -(β₁ / αCtrl) := by ring
  rw [h1, h2] at heq
  linarith

section ExampleOne

/-- In Example 1, for $\alpha \notin \{0, -1\}$, the supercritical neutral
instability inequality $|1 / (1 + 1/\alpha)| > 1$ holds iff $\alpha \in (-\infty, -1/2) \setminus
\{-1\}$. -/
theorem example1_alpha_criterion_iff {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (hne1 : αCtrl ≠ -1) :
    1 < |(1 : ℝ) / (1 + 1 / αCtrl)| ↔ αCtrl < -1 / 2 ∧ αCtrl ≠ -1 := by
  have hsimp : (1 : ℝ) / (1 + 1 / αCtrl) = αCtrl / (αCtrl + 1) := by
    have hα1 : αCtrl + 1 ≠ 0 := by intro h; exact hne1 (by linarith)
    field_simp [hαCtrl, hα1]
  rw [hsimp, abs_div, one_lt_div (abs_pos.mpr (by intro h; exact hne1 (by linarith)))]
  have hneg_half : (-1 / 2 : ℝ) < 0 := by norm_num
  constructor
  · intro hlt
    refine ⟨?_, hne1⟩
    by_cases hpos : 0 ≤ αCtrl + 1
    · have hpos' : 0 < αCtrl + 1 := lt_of_le_of_ne hpos (by intro h; exact hne1 (by linarith))
      rw [abs_of_pos hpos'] at hlt
      by_cases hα_nn : 0 ≤ αCtrl
      · rw [abs_of_nonneg hα_nn] at hlt; linarith
      · push Not at hα_nn; rw [abs_of_neg hα_nn] at hlt; linarith
    · push Not at hpos
      rw [abs_of_neg hpos, abs_of_neg (by linarith)] at hlt
      linarith
  · rintro ⟨hlt, _⟩
    have hα_neg : αCtrl < 0 := by linarith
    rw [abs_of_neg hα_neg]
    by_cases h1 : αCtrl + 1 < 0
    · rw [abs_of_neg h1]; linarith
    · push Not at h1
      have h1_pos : 0 < αCtrl + 1 := lt_of_le_of_ne h1 (by intro h; exact hne1 (by linarith))
      rw [abs_of_pos h1_pos]; linarith

/-- **Example 1, instability across $(-\infty, -1/2)$**: for the first-order
plant $\dot{y} = y + u$, whenever $\alpha < -1/2$, $(\alpha, K) \neq (-1, -1)$, and $\tau > 0$,
the closed-loop origin is unstable (and not exponentially stable). -/
theorem example1_unstable_of_lt_neg_half {αCtrl K τ : ℝ} (hα_lt : αCtrl < -1 / 2)
    (hne_pair : αCtrl ≠ -1 ∨ K ≠ -1) (hτ : 0 < τ) :
    ¬ IsStableIPClosedLoop (![1, -1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) αCtrl K τ ∧
      ¬ IsExpStableIPClosedLoop (![1, -1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) αCtrl K τ := by
  let α : Fin 2 → ℝ := ![1, -1]
  let β : Fin 1 → ℝ := ![1]
  have hαCtrl : αCtrl ≠ 0 := by linarith [show (-1 / 2 : ℝ) < 0 by norm_num]
  have hαβ : α 0 * β 0 ≠ 0 := by simp [α, β]
  by_cases h1 : αCtrl = -1
  · have hK : K ≠ -1 := hne_pair.resolve_left (not_not.mpr h1)
    have hmatch0 : αCtrl = -β 0 / α 0 := by simp [α, β, h1]
    have hex : ∃ i : Fin 2, 1 ≤ (i : ℕ) ∧
        α i ≠ ipEquivalentPDGains β αCtrl K ⟨(i : ℕ), by omega⟩ := by
      refine ⟨1, le_rfl, ?_⟩
      rw [show (⟨(1 : Fin 2), by omega⟩ : Fin 2) = Fin.last 1 from rfl, ipEquivalentPDGains_last]
      simp only [α, β, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.last_zero, h1]
      intro heq
      apply hK
      linarith
    exact ⟨not_isStableIPClosedLoop_of_advanced rfl hαβ hαCtrl K hτ hmatch0 hex,
      not_isExpStableIPClosedLoop_of_advanced rfl hαβ hαCtrl K hτ hmatch0 hex⟩
  · have hne0 : αCtrl ≠ -β 0 / α 0 := by simpa [α, β] using h1
    have hsuper : 1 < |α 0 / (α 0 + β 0 / αCtrl)| := by
      simpa [α, β] using (example1_alpha_criterion_iff hαCtrl h1).mpr ⟨hα_lt, h1⟩
    exact ⟨not_isStableIPClosedLoop_of_neutral_supercritical rfl hαβ hαCtrl K hτ hne0 hsuper,
      not_isExpStableIPClosedLoop_of_neutral_supercritical rfl hαβ hαCtrl K hτ hne0 hsuper⟩

/-- **Example 1, advanced-type equation at $\alpha = -1$**: every closed-loop
solution of $\dot{y} = y + u$ with $\alpha = -1$ satisfies $\dot{y}(t - \tau) = -(1 + K) y(t) +
y(t - \tau)$ for all $t \ge 0$. -/
theorem example1_advanced_closedLoop_eq {K τ : ℝ} (hτ : 0 < τ) {y u : ℝ → ℝ}
    (hsol : IsIPClosedLoopSol (![1, -1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) (-1) K τ y u) :
    ∀ t : ℝ, 0 ≤ t → deriv y (t - τ) = -(1 + K) * y t + y (t - τ) := by
  intro t ht
  have h := orderOne_closedLoop_eq (by norm_num) hτ hsol t ht
  linarith

/-- **Example 1, concrete benchmark ($\alpha = -1, K = 100, \tau = 0.01$)**:
the closed-loop origin is unstable. -/
theorem example1_advanced_benchmark_unstable :
    ¬ IsStableIPClosedLoop (![1, -1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) (-1) 100 (1 / 100) :=
  (example1_unstable_of_lt_neg_half (by norm_num) (Or.inr (by norm_num)) (by norm_num)).1

/-- **Example 1, neutral equation at $\alpha = -2$**: every closed-loop
solution of $\dot{y} = y + u$ with $\alpha = -2$ satisfies $\dot{y}(t) - 2\dot{y}(t - \tau) =
(2 + K) y(t) - 2 y(t - τ)$ for all $t \ge 0$. -/
theorem example1_neutral_closedLoop_eq {K τ : ℝ} (hτ : 0 < τ) {y u : ℝ → ℝ}
    (hsol : IsIPClosedLoopSol (![1, -1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) (-2) K τ y u) :
    ∀ t : ℝ, 0 ≤ t →
      deriv y t - 2 * deriv y (t - τ) = (2 + K) * y t - 2 * y (t - τ) := by
  intro t ht
  have h := orderOne_closedLoop_eq (by norm_num) hτ hsol t ht
  linarith

/-- **Example 1, concrete neutral benchmark ($\alpha = -2, K = 10, \tau > 0$)**:
the closed-loop origin is unstable for every $\tau > 0$. -/
theorem example1_neutral_benchmark_unstable {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsStableIPClosedLoop (![1, -1] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ) (-2) 10 τ :=
  (example1_unstable_of_lt_neg_half (by norm_num) (Or.inl (by norm_num)) hτ).1

end ExampleOne

section ExampleTwo

/-- **Example 2**: for the second-order plant $\ddot{y} = y + u$
($a = 2 > b + 1 = 1$), the closed-loop origin is not exponentially stable for any
$\alpha \in \mathbb{R}^*$, $K \in \mathbb{R}$, and $\tau > 0$. -/
theorem example2_not_expStable {αCtrl : ℝ} (hαCtrl : αCtrl ≠ 0) (K : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsExpStableIPClosedLoop (![1, 0, -1] : Fin 3 → ℝ) (![1] : Fin 1 → ℝ) αCtrl K τ :=
  not_isExpStableIPClosedLoop_of_gt_succ (by omega : 0 + 1 < 2) (by simp) hαCtrl K hτ

/-- **Example 2, concrete benchmark ($\alpha = 0.1, K = 5, \tau = 0.1$)**:
the closed-loop origin is not exponentially stable. -/
theorem example2_benchmark_not_expStable :
    ¬ IsExpStableIPClosedLoop (![1, 0, -1] : Fin 3 → ℝ) (![1] : Fin 1 → ℝ) (1 / 10) 5 (1 / 10) :=
  example2_not_expStable (by norm_num) 5 (by norm_num)

/-- **Example 2, neutral closed-loop equation**: every closed-loop solution of
$\ddot{y} = y + u$ satisfies $\ddot{y}(t) - \ddot{y}(t - \tau) + \frac{1}{\alpha}\dot{y}(t) +
(-1 + \frac{K}{\alpha}) y(t) + y(t - τ) = 0$ for all $t \ge 0$. -/
theorem example2_closedLoop_neutral_eq {αCtrl K τ : ℝ} (hαCtrl : αCtrl ≠ 0) (hτ : 0 < τ)
    {y u : ℝ → ℝ}
    (hsol : IsIPClosedLoopSol (![1, 0, -1] : Fin 3 → ℝ) (![1] : Fin 1 → ℝ) αCtrl K τ y u) :
    ∀ t : ℝ, 0 ≤ t →
      iteratedDeriv 2 y t - iteratedDeriv 2 y (t - τ) + (1 / αCtrl) * deriv y t +
        (-1 + K / αCtrl) * y t + y (t - τ) = 0 := by
  have hpd := isNeutralPDSol_of_isIPClosedLoopSol (by omega : 0 < 2) hαCtrl hτ hsol
  intro t ht
  have heq := hpd.2 t ht
  rw [linearDiffOp_fin_three, linearDiffOp_fin_three, linearDiffOp_fin_two] at heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.last_zero, ipEquivalentPDGains_def,
    Fin.val_zero, ↓reduceDIte, Fin.val_one, one_ne_zero] at heq
  have h2_val : (![1, 0, -1] : Fin 3 → ℝ) 2 = -1 := rfl
  rw [h2_val] at heq
  have hd2_shift : iteratedDeriv 2 (fun s ↦ y (s - τ)) t = iteratedDeriv 2 y (t - τ) :=
    congrFun (iteratedDeriv_comp_sub_const 2 y τ) t
  rw [hd2_shift] at heq
  have h1 : -(1 / αCtrl) * 1 * K = -(K / αCtrl) := by ring
  rw [h1] at heq
  linarith

end ExampleTwo

section ExampleThree

/-- **Example 3 (`\eqref{lastsystem}`, `\eqref{preprelast}`)**: for the first-order plant
$\dot{y} + \alpha_2 y = \beta_1 u$, every closed-loop solution satisfies
$(1 + \frac{\beta_1}{\alpha}) \dot{y}(t) - \dot{y}(t - \tau) = (-\alpha_2 - \frac{\beta_1}{\alpha}
K) y(t) + \alpha_2 y(t - \tau)$ for all $t \ge 0$. -/
theorem example3_closedLoop_neutral_eq (α₂ β₁ : ℝ) {αCtrl K τ : ℝ} (hαCtrl : αCtrl ≠ 0)
    (hτ : 0 < τ) {y u : ℝ → ℝ}
    (hsol : IsIPClosedLoopSol (![1, α₂] : Fin 2 → ℝ) (![β₁] : Fin 1 → ℝ) αCtrl K τ y u) :
    ∀ t : ℝ, 0 ≤ t →
      (1 + β₁ / αCtrl) * deriv y t - deriv y (t - τ) =
        (-α₂ - (β₁ / αCtrl) * K) * y t + α₂ * y (t - τ) :=
  orderOne_closedLoop_eq hαCtrl hτ hsol

/-- **Example 3, explicit parameter tuning**: for $\dot{y} + \alpha_2 y =
\beta_1 u$ with $\beta_1 \neq 0$ and $\tau > 0$, setting
$\alpha = \theta \mathrm{sign}(\beta_1)$ with $\theta > 0$, $K > 0$, and
$\tau |\alpha_2| \theta < |\beta_1|$ satisfies all four conditions
`\eqref{prop2condition1}`--`\eqref{prop2condition4}` of Theorem 2 and renders
the closed-loop origin exponentially stable. -/
theorem example3_expStable_of_tuned_params (α₂ : ℝ) {β₁ : ℝ} (hβ₁ : β₁ ≠ 0) {θ K τ : ℝ}
    (hθ : 0 < θ) (hK : 0 < K) (hτ : 0 < τ) (hsmall : τ * |α₂| * θ < |β₁|) :
    IsExpStableIPClosedLoop (![1, α₂] : Fin 2 → ℝ) (![β₁] : Fin 1 → ℝ)
      (θ * SignType.sign β₁) K τ := by
  let α : Fin 2 → ℝ := ![1, α₂]
  let β : Fin 1 → ℝ := ![β₁]
  let sgn : ℝ := (SignType.sign β₁ : ℝ)
  have hsgn_sq : sgn * sgn = 1 := by
    dsimp only [sgn]
    rcases lt_trichotomy β₁ 0 with hneg | rfl | hpos
    · simp [hneg]
    · exact absurd rfl hβ₁
    · simp [hpos]
  have hsgn_mul : β₁ * sgn = |β₁| := by
    dsimp only [sgn]
    rcases lt_trichotomy β₁ 0 with hneg | rfl | hpos
    · simp [hneg, abs_of_neg hneg]
    · exact absurd rfl hβ₁
    · simp [hpos, abs_of_pos hpos]
  let αCtrl : ℝ := θ * sgn
  have hsgn_ne : sgn ≠ 0 := by intro h; rw [h, mul_zero] at hsgn_sq; norm_num at hsgn_sq
  have hαCtrl : αCtrl ≠ 0 := mul_ne_zero hθ.ne' hsgn_ne
  have hratio : β₁ / αCtrl = |β₁| / θ := by
    dsimp only [αCtrl]
    rw [div_mul_eq_div_div, div_eq_iff hsgn_ne, div_mul_eq_mul_div, ← hsgn_mul, mul_assoc,
      hsgn_sq, mul_one]
  have hden_pos : 0 < 1 + |β₁| / θ := by positivity
  have hαbar0 : neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0 = 1 + |β₁| / θ := by
    rw [ipClosedLoop_coeff_zero_eq]
    simpa [α, β] using hratio
  have hαbar1 : neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 1 =
      α₂ + (|β₁| / θ) * K := by
    rw [neutralPDClosedLoopCoeff_of_eq (rfl : 1 = 0 + 1),
      show (1 : Fin 2) = Fin.last 1 from rfl, ipEquivalentPDGains_last]
    simp only [α, β, Matrix.cons_val_zero, Fin.last_zero]
    change α₂ - -(1 / αCtrl) * β₁ * K = α₂ + (|β₁| / θ) * K
    have h1 : α₂ - -(1 / αCtrl) * β₁ * K = α₂ + (β₁ / αCtrl) * K := by ring
    rw [h1, hratio]
  have hαCtrl_ne : αCtrl ≠ -β 0 / α 0 := by
    intro h
    have h0 : neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0 = 0 := by
      rw [ipClosedLoop_coeff_zero_eq, h]
      simp only [α, β, Matrix.cons_val_zero]
      field_simp [hβ₁]
      ring
    rw [hαbar0] at h0
    linarith
  have htail_norm : ‖WithLp.toLp 2 (ipTailVec α)‖ = |α₂| := by
    have heq : WithLp.toLp 2 (ipTailVec α) = PiLp.single 2 (0 : Fin 1) α₂ := by
      ext j; fin_cases j; simp [ipTailVec_apply, α]
    rw [heq, PiLp.norm_single, Real.norm_eq_abs]
  let a2_entry : ℝ := -((|β₁| / θ) * K) / (1 + |β₁| / θ)
  have ha2_neg : a2_entry < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hden_pos
  have hrow_entry : ipCompanionARow α β αCtrl K 0 = a2_entry := by
    simp only [ipCompanionARow_apply, Fin.val_zero, Nat.sub_zero]
    rw [show (⟨0 + 1, by omega⟩ : Fin 2) = 1 from rfl, hαbar0, hαbar1]
    simp only [α, Matrix.cons_val_one, Matrix.cons_val_zero, a2_entry]
    ring
  have hrow_norm : ‖WithLp.toLp 2 (ipCompanionARow α β αCtrl K)‖ = -a2_entry := by
    have heq : WithLp.toLp 2 (ipCompanionARow α β αCtrl K) =
        PiLp.single 2 (0 : Fin 1) a2_entry := by
      ext j; fin_cases j
      simp only [PiLp.single_apply]
      exact hrow_entry
    rw [heq, PiLp.norm_single, Real.norm_eq_abs, abs_of_neg ha2_neg]
  have hAHat_eq : ipCompanionAHat α β αCtrl K = a2_entry • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [ipCompanionAHat_apply, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_one]
    exact hrow_entry
  have hspec : Matrix.spectralAbscissa (ipCompanionAHat α β αCtrl K) < 0 := by
    rw [PaperLib.ODE.spectralAbscissa_fin_one, hAHat_eq]
    simpa using ha2_neg
  have hlog : (ipCompanionAHat α β αCtrl K).lpLogNorm 2 = a2_entry := by
    rw [Matrix.lpLogNorm_def, hAHat_eq, Matrix.toLpCLM_smul, Matrix.toLpCLM_one,
      ContinuousLinearMap.logNorm_smul_one]
  refine ipClosedLoop_expStable_of_order_one α β (by simp [α]) hαCtrl hαCtrl_ne hτ ?_ hspec ?_ ?_
  · simp only [α, β, Matrix.cons_val_zero]
    rw [hratio, abs_div, abs_of_pos zero_lt_one, abs_of_pos hden_pos, div_lt_one hden_pos]
    linarith [show 0 < |β₁| / θ by positivity]
  · rw [htail_norm, hαbar0, abs_of_pos hden_pos]
    simp only [α, Matrix.cons_val_zero, abs_one]
    have hdiv_lt : τ * |α₂| < |β₁| / θ := (lt_div_iff₀ hθ).mpr hsmall
    linarith
  · rw [hrow_norm, htail_norm, hαbar0, abs_of_pos hden_pos, hlog]
    simp only [α, Matrix.cons_val_zero, abs_one]
    have hdiv_lt : τ * |α₂| < |β₁| / θ := (lt_div_iff₀ hθ).mpr hsmall
    have hneg_a2 : 0 < -a2_entry := neg_pos.mpr ha2_neg
    have hsub : 1 + τ * |α₂| < 1 + |β₁| / θ := by linarith
    have hmul := mul_lt_mul_of_pos_left hsub hneg_a2
    linarith

/-- **Universal fixed-delay exponential stabilizability of first-order plants**:
for every first-order plant $\dot{y} + \alpha_2 y = \beta_1 u$ ($\beta_1 \neq 0$) and every fixed
delay $\tau > 0$, there exist iP gains $(\alpha_{\mathrm{ctrl}}, K)$ achieving exponential
stability. -/
theorem exists_ip_gains_expStable_order_one (α₂ : ℝ) {β₁ : ℝ} (hβ₁ : β₁ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ αCtrl K : ℝ, αCtrl ≠ 0 ∧ 0 < K ∧
      IsExpStableIPClosedLoop (![1, α₂] : Fin 2 → ℝ) (![β₁] : Fin 1 → ℝ) αCtrl K τ := by
  let θ : ℝ := |β₁| / (2 * (τ * |α₂| + 1))
  have hθ : 0 < θ := div_pos (abs_pos.mpr hβ₁) (by positivity)
  have hsmall : τ * |α₂| * θ < |β₁| := by
    dsimp only [θ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have hnn : 0 ≤ τ * |α₂| * |β₁| := mul_nonneg (mul_nonneg hτ.le (abs_nonneg α₂)) (abs_nonneg β₁)
    nlinarith [abs_pos.mpr hβ₁]
  let sgn : ℝ := (SignType.sign β₁ : ℝ)
  have hsgn_ne : sgn ≠ 0 := by
    dsimp only [sgn]
    rcases lt_trichotomy β₁ 0 with hneg | rfl | hpos
    · simp [hneg]
    · exact absurd rfl hβ₁
    · simp [hpos]
  exact ⟨θ * sgn, 1, mul_ne_zero hθ.ne' hsgn_ne, zero_lt_one,
    example3_expStable_of_tuned_params α₂ hβ₁ hθ zero_lt_one hτ hsmall⟩

/-- **Example 3, concrete benchmark ($\alpha_2 = -1, \beta_1 = 2, \tau = 0.1,
\alpha = 0.01, K \in \{1, 2, 3\}$)**: exponential stability holds for all $K > 0$, and in
particular for $K \in \{1, 2, 3\}$. -/
theorem example3_benchmark_expStable {K : ℝ} (hK : K = 1 ∨ K = 2 ∨ K = 3) :
    IsExpStableIPClosedLoop (![1, -1] : Fin 2 → ℝ) (![2] : Fin 1 → ℝ) (1 / 100) K (1 / 10) := by
  have hK_pos : 0 < K := by rcases hK with rfl | rfl | rfl <;> norm_num
  have h := example3_expStable_of_tuned_params (-1) (by norm_num : (2 : ℝ) ≠ 0)
    (by norm_num : (0 : ℝ) < 1 / 100) hK_pos (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have hsgn : (SignType.sign (2 : ℝ) : ℝ) = 1 := by simp [show (0 : ℝ) < 2 by norm_num]
  simpa [hsgn] using h

/-- **Counterexample to `\eqref{eqexplast}` (`MFC.tex:766-768`)**: for $\alpha_2 = 1, \beta_1 = -2,
\theta = 1, K = 1, \tau = 0.1$ ($\alpha = -1$), the printed expression in `\eqref{eqexplast}` is
strictly positive ($4.3 > 0$), yet the closed-loop system satisfies all hypotheses of Theorem 2 and
is exponentially stable. -/
theorem example3_eqexplast_erratum_counterexample :
    let α₂ : ℝ := 1
    let β₁ : ℝ := -2
    let θ : ℝ := 1
    let K : ℝ := 1
    let τ : ℝ := 1 / 10
    0 < -(1 + |β₁| / θ) * (α₂ + (β₁ / θ) * K) +
        τ * |α₂| * |α₂ + (|β₁| / θ) * K| + |α₂| ∧
      IsExpStableIPClosedLoop (![1, α₂] : Fin 2 → ℝ) (![β₁] : Fin 1 → ℝ)
        (θ * SignType.sign β₁) K τ :=
  ⟨by norm_num,
    example3_expStable_of_tuned_params 1 (by norm_num) (by norm_num) zero_lt_one (by norm_num)
      (by norm_num)⟩

end ExampleThree

section ExperimentalModel

/-- Discrete-time backward-Euler iP control law $u_k = u_{k-1} + (\alpha\tau)^{-1}(-(K\tau + 1)
y_k + y_{k-1})$ from Section VI. -/
noncomputable def discreteBackwardEulerIP (αCtrl K τ u_prev y_curr y_prev : ℝ) : ℝ :=
  u_prev + (1 / (αCtrl * τ)) * (-(K * τ + 1) * y_curr + y_prev)

theorem discreteBackwardEulerIP_def (αCtrl K τ u_prev y_curr y_prev : ℝ) :
    discreteBackwardEulerIP αCtrl K τ u_prev y_curr y_prev =
      u_prev + (1 / (αCtrl * τ)) * (-(K * τ + 1) * y_curr + y_prev) := rfl

/-- Substituting the backward-Euler derivative approximation $\dot{y}_k = (y_k - y_{k-1})/\tau$
into $u_k = \alpha^{-1}(-K y_k - (\dot{y}_k - \alpha u_{k-1}))$ yields `discreteBackwardEulerIP`.
-/
theorem discreteBackwardEulerIP_eq {αCtrl τ : ℝ} (hαCtrl : αCtrl ≠ 0) (hτ : τ ≠ 0)
    (K u_prev y_curr y_prev : ℝ) :
    (1 / αCtrl) * (-K * y_curr - ((y_curr - y_prev) / τ - αCtrl * u_prev)) =
      discreteBackwardEulerIP αCtrl K τ u_prev y_curr y_prev := by
  rw [discreteBackwardEulerIP_def]
  field_simp [hαCtrl, hτ]
  ring

/-- **Section VI (`\label{experiments}`, `\eqref{model}`)**: the identified second-order throttle
valve model $\ddot{y} + 32.16\dot{y} + 1875 y = 65.82\dot{u} - 85.89 u$ with $\alpha = 2000,
K = 4000, \tau = 0.05$ violates condition `\eqref{prop2condition3}` of Theorem 2.
-/
theorem throttleValveModel_violates_prop2condition3 :
    let α : Fin 3 → ℝ := ![1, 3216 / 100, 1875]
    let β : Fin 2 → ℝ := ![6582 / 100, -8589 / 100]
    let αCtrl : ℝ := 2000
    let K : ℝ := 4000
    let τ : ℝ := 5 / 100
    |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0| ≤
      τ * ‖WithLp.toLp 2 (ipTailVec α)‖ + |α 0| := by
  intro α β αCtrl K τ
  have hαbar0 :
      |neutralPDClosedLoopCoeff α (ipEquivalentPDGains β αCtrl K) 0| = 1 + 6582 / 200000 := by
    rw [ipClosedLoop_coeff_zero_eq]
    have hval : (α 0 + β 0 / αCtrl : ℝ) = 1 + 6582 / 200000 := by
      simp only [α, β, αCtrl, Matrix.cons_val_zero]
      norm_num
    rw [hval, abs_of_pos (by norm_num)]
  have htail_ge : (1875 : ℝ) ≤ ‖WithLp.toLp 2 (ipTailVec α)‖ := by
    calc (1875 : ℝ) ≤ |WithLp.toLp 2 (ipTailVec α) 0| := by simp [ipTailVec_apply, α]
      _ ≤ ‖WithLp.toLp 2 (ipTailVec α)‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (WithLp.toLp 2 (ipTailVec α)) 0
  rw [hαbar0]
  have hα0 : |α 0| = 1 := by simp [α]
  rw [hα0]
  dsimp only [τ]
  linarith

end ExperimentalModel

end Papers.arxiv_2309_06992
