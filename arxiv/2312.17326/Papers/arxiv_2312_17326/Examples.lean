module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On a Dini
   type blow-up condition for nonlinear higher order differential inequalities",
   arXiv:2312.17326v1, https://arxiv.org/abs/2312.17326. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17326.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Examples of Dini-Type Blow-Up Conditions for Power-Law and Logarithmic Nonlinearities

Formalizes the two main illustrative examples of Kon'kov and Shishkov (`arXiv:2312.17326v1`,
Section 2):

1. **Power-law nonlinearity**: $g(\zeta) = c_0 \zeta^\lambda$ with $c_0 > 0$
   and $1 < \lambda \le \frac{n}{n - m}$ satisfies admissibility, the upper Keller–Osserman
   integral condition, and the lower Dini blow-up condition, yielding nonexistence of nontrivial
   global weak solutions from the general blow-up theorem.
2. **Critical logarithmic perturbation**:
   $g(\zeta) = c_0 \zeta^{n/(n-m)} \log^\mu(e + 1/\zeta)$ with $c_0 > 0$ and $\mu \ge -1$.
   - For $-1 \le \mu \le 0$, $g$ is directly admissible ($g' > 0$ and $g'' > 0$ on $(0, \infty)$)
     and satisfies both Dini integral conditions.
   - For $\mu > 0$, convexity on $[0, \infty)$ can fail (demonstrated explicitly for $\mu = 1$,
     $n = 21$, $m = 1$), yet every global weak solution for $\mu \ge 0$ is also a global weak
     solution for the critical power-law nonlinearity $\lambda = \frac{n}{n - m}$ since
     $\log(e + 1/\zeta) > 1$ on $(0, \infty)$, so nonexistence holds for all $\mu \ge -1$.

## Main declarations

- `Papers.arxiv_2312_17326.powerNonlinearity`: power-law nonlinearity
  $g(\zeta) = c_0 \zeta^\lambda$.
- `Papers.arxiv_2312_17326.admissibleNonlinearity_powerNonlinearity`: admissibility of
  `powerNonlinearity c₀ lam` for $c_0 > 0$ and $1 < \lambda \le \frac{n}{n - m}$.
- `Papers.arxiv_2312_17326.diniUpperCondition_powerNonlinearity`: convergence of the upper
  Keller–Osserman integral for `powerNonlinearity c₀ lam` when $1 < \lambda$.
- `Papers.arxiv_2312_17326.diniLowerBlowupCondition_powerNonlinearity`: divergence of the
  lower Dini integral for `powerNonlinearity c₀ lam` when $\lambda \le \frac{n}{n - m}$.
- `Papers.arxiv_2312_17326.example_2_1_of_blowup`: Example 2.1 deduced from Theorem 2.1.
- `Papers.arxiv_2312_17326.criticalLogNonlinearity`: critical logarithmic nonlinearity
  $g(\zeta) = c_0 \zeta^p \log^\mu(e + 1/\zeta)$.
- `Papers.arxiv_2312_17326.admissibleNonlinearity_criticalLogNonlinearity_of_mem_Icc`: direct
  admissibility of `criticalLogNonlinearity c₀ p μ` for $-1 \le \mu \le 0$.
- `Papers.arxiv_2312_17326.not_convexOn_criticalLogNonlinearity_witness`: failure of convexity on
  $[0, \infty)$ for $\mu = 1$, $n = 21$, $m = 1$.
- `Papers.arxiv_2312_17326.diniUpperCondition_criticalLogNonlinearity`: upper integral condition
  for all $\mu \in \mathbb{R}$.
- `Papers.arxiv_2312_17326.diniLowerBlowupCondition_criticalLogNonlinearity`: lower Dini
  blow-up condition for all $\mu \ge -1$.
- `Papers.arxiv_2312_17326.example_2_2_of_blowup`: sharp nonexistence proof for Example 2.2
  across all $\mu \ge -1$.

## Source correspondence

- `main.tex`, Section 2, Example 2.1 and
  Example 2.2.
- Target source version: `arXiv:2312.17326v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Real Topology

namespace Papers.arxiv_2312_17326

/-! ### Private Helpers: Parameter Bounds and Logarithmic Auxiliary Functions -/

private theorem sub_pos_of_lt {m n : ℕ} (hnm : m < n) : (0 : ℝ) < (n : ℝ) - m :=
  sub_pos.mpr (Nat.cast_lt.mpr hnm)

private theorem one_lt_critExp {m n : ℕ} (hm : 1 ≤ m) (hnm : m < n) :
    (1 : ℝ) < (n : ℝ) / (n - m) := by
  have hsub : (0 : ℝ) < (n : ℝ) - m := sub_pos_of_lt hnm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [one_lt_div hsub]
  linarith

private noncomputable def logAux (ζ : ℝ) : ℝ :=
  Real.log (Real.exp 1 + 1 / ζ)

private noncomputable def ratAux (ζ : ℝ) : ℝ :=
  1 / (Real.exp 1 * ζ + 1)

private theorem one_lt_logAux {ζ : ℝ} (hζ : 0 < ζ) : 1 < logAux ζ := by
  unfold logAux
  conv_lhs => rw [← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ?_
  linarith [one_div_pos.mpr hζ]

private theorem logAux_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < logAux ζ :=
  zero_lt_one.trans (one_lt_logAux hζ)

private theorem logAux_le_two {ζ : ℝ} (hζ : 1 ≤ ζ) : logAux ζ ≤ 2 := by
  unfold logAux
  have h1 : 1 / ζ ≤ 1 := div_le_one_of_le₀ hζ (zero_le_one.trans hζ)
  have h2 : Real.exp 1 + 1 / ζ ≤ Real.exp 2 := by
    have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc
    Real.log (Real.exp 1 + 1 / ζ) ≤ Real.log (Real.exp 2) :=
      Real.log_le_log (by positivity) h2
    _ = 2 := Real.log_exp 2

private theorem rpow_le_rpow_of_nonpos_exp {x y r : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hr : r ≤ 0) :
    y ^ r ≤ x ^ r := by
  have hy : 0 < y := hx.trans_le hxy
  rw [Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hx]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Real.log_le_log hx hxy) hr)

private theorem ratAux_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < ratAux ζ := by
  unfold ratAux
  have : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

private theorem exp_mul_ratAux {ζ : ℝ} (hζ : 0 < ζ) :
    Real.exp 1 * ζ * ratAux ζ = 1 - ratAux ζ := by
  unfold ratAux
  have hden : Real.exp 1 * ζ + 1 ≠ 0 := by
    have : 0 < Real.exp 1 := Real.exp_pos 1
    positivity
  field_simp [hden]
  ring

private theorem hasDerivAt_logAux {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt logAux (-(ζ ^ (-1 : ℝ) * ratAux ζ)) ζ := by
  have hu : HasDerivAt (fun t : ℝ ↦ Real.exp 1 + t⁻¹) (-ζ ^ (-2 : ℝ)) ζ := by
    simpa [sub_eq_add_neg] using (hasDerivAt_inv hζ.ne').const_add (Real.exp 1)
  have hu_pos : 0 < Real.exp 1 + ζ⁻¹ := by
    have : 0 < Real.exp 1 := Real.exp_pos 1
    positivity
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp 1 + t⁻¹))
      (-ζ ^ (-2 : ℝ) / (Real.exp 1 + ζ⁻¹)) ζ :=
    hu.log hu_pos.ne'
  rw [show (fun t : ℝ ↦ Real.log (Real.exp 1 + t⁻¹)) = logAux by
    ext t; simp [logAux, one_div]] at hlog
  refine hlog.congr_deriv ?_
  unfold ratAux
  have hden : Real.exp 1 * ζ + 1 ≠ 0 := by
    have : 0 < Real.exp 1 := Real.exp_pos 1
    positivity
  have hζne : ζ ≠ 0 := hζ.ne'
  have hr1 : ζ ^ (-1 : ℝ) = ζ⁻¹ := by rw [Real.rpow_neg hζ.le, Real.rpow_one]
  have hr2 : ζ ^ (-2 : ℝ) = (ζ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hζ.le, Real.rpow_two]
  rw [hr1, hr2]
  field_simp [hζne, hden]

private theorem hasDerivAt_ratAux {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt ratAux (-Real.exp 1 * (ratAux ζ) ^ 2) ζ := by
  have hden_pos : 0 < Real.exp 1 * ζ + 1 := by
    have : 0 < Real.exp 1 := Real.exp_pos 1
    positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.exp 1 * t + 1) (Real.exp 1) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (Real.exp 1)).add_const 1
  have hinv := hlin.inv hden_pos.ne'
  refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [ratAux, one_div]
  · unfold ratAux
    field_simp [hden_pos.ne']

/-! ### Example 2.1: Power-Law Nonlinearity $g(\zeta) = c_0 \zeta^\lambda$ -/

/-- Power-law nonlinearity `g(ζ) = c₀ * ζ ^ lam` for `ζ > 0`, extended by `0` for `ζ ≤ 0`. -/
def powerNonlinearity (c₀ lam : ℝ) (ζ : ℝ) : ℝ :=
  if ζ ≤ 0 then 0 else c₀ * ζ ^ lam

/-- Definitional unfolding of `powerNonlinearity`. -/
theorem powerNonlinearity_def (c₀ lam : ℝ) :
    powerNonlinearity c₀ lam = fun ζ ↦ if ζ ≤ 0 then 0 else c₀ * ζ ^ lam := by
  funext ζ
  rfl

@[simp]
theorem powerNonlinearity_of_nonpos (c₀ lam : ℝ) {ζ : ℝ} (hζ : ζ ≤ 0) :
    powerNonlinearity c₀ lam ζ = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hζ h

@[simp]
theorem powerNonlinearity_of_pos (c₀ lam : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    powerNonlinearity c₀ lam ζ = c₀ * ζ ^ lam :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hζ)

theorem powerNonlinearity_zero (c₀ lam : ℝ) :
    powerNonlinearity c₀ lam 0 = 0 :=
  powerNonlinearity_of_nonpos c₀ lam le_rfl

@[simp]
theorem powerNonlinearity_abs (c₀ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    powerNonlinearity c₀ lam |t| = c₀ * |t| ^ lam := by
  rcases eq_or_lt_of_le (abs_nonneg t) with ht | ht
  · rw [← ht, powerNonlinearity_zero, Real.zero_rpow hlam, mul_zero]
  · exact powerNonlinearity_of_pos c₀ lam ht

private theorem powerNonlinearity_of_nonneg (c₀ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    powerNonlinearity c₀ lam ζ = c₀ * ζ ^ lam := by
  rcases eq_or_lt_of_le hζ with rfl | hpos
  · rw [powerNonlinearity_zero, Real.zero_rpow hlam.ne', mul_zero]
  · exact powerNonlinearity_of_pos c₀ lam hpos

/-- For `c₀ > 0` and `1 < lam ≤ n / (n - m)`, the power-law nonlinearity `g(ζ) = c₀ * ζ ^ lam`
is admissible in the sense of Kon'kov–Shishkov. -/
theorem admissibleNonlinearity_powerNonlinearity {m n : ℕ} (hm : 1 ≤ m) (hnm : m < n)
    {c₀ lam : ℝ} (hc₀ : 0 < c₀) (hlam₁ : 1 < lam) (hlam₂ : lam ≤ (n : ℝ) / (n - m)) :
    AdmissibleNonlinearity (powerNonlinearity c₀ lam) := by
  have _ := hm
  have _ := hnm
  have _ := hlam₂
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [powerNonlinearity_of_nonneg c₀ hlam_pos hx, powerNonlinearity_of_nonneg c₀ hlam_pos hy]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hlam_pos.le) hc₀.le
  · refine ((convexOn_rpow hlam₁.le).smul hc₀.le).congr fun x hx ↦ ?_
    exact (powerNonlinearity_of_nonneg c₀ hlam_pos hx).symm
  · refine (((continuous_const (y := c₀)).mul
      (continuous_id.rpow_const fun _ ↦ Or.inr hlam_pos.le)).continuousOn).congr fun x hx ↦ ?_
    exact powerNonlinearity_of_nonneg c₀ hlam_pos hx
  · intro ζ hζ
    rw [powerNonlinearity_of_pos c₀ lam hζ]
    exact mul_pos hc₀ (Real.rpow_pos_of_pos hζ lam)

/-- For `1 ≤ m`, `c₀ > 0`, and `lam > 1`, `powerNonlinearity c₀ lam` satisfies the upper
Keller–Osserman integral condition. -/
theorem diniUpperCondition_powerNonlinearity {m : ℕ} (hm : 1 ≤ m)
    {c₀ lam : ℝ} (hc₀ : 0 < c₀) (hlam : 1 < lam) :
    DiniUpperCondition m (powerNonlinearity c₀ lam) := by
  rw [diniUpperCondition_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hexp : lam * (-(1 : ℝ) / m) + ((1 : ℝ) / m - 1) < -1 := by
    have : (lam - 1) / (m : ℝ) > 0 := div_pos (sub_pos.mpr hlam) hm_pos
    linarith [show lam * (-(1 : ℝ) / m) + ((1 : ℝ) / m - 1) = -1 - (lam - 1) / (m : ℝ) by ring]
  refine IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (c₀ ^ (-(1 : ℝ) / m)))
    (fun ζ hζ ↦ ?_) measurableSet_Ioi
  have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
  rw [powerNonlinearity_of_pos c₀ lam hζ_pos,
    Real.mul_rpow hc₀.le (Real.rpow_nonneg hζ_pos.le _),
    ← Real.rpow_mul hζ_pos.le, mul_assoc, ← Real.rpow_add hζ_pos]

/-- For `m < n`, `c₀ > 0`, and `lam ≤ n / (n - m)`, `powerNonlinearity c₀ lam` satisfies the lower
Dini blow-up integral condition. -/
theorem diniLowerBlowupCondition_powerNonlinearity {m n : ℕ} (hnm : m < n)
    {c₀ lam : ℝ} (hc₀ : 0 < c₀) (hlam : lam ≤ (n : ℝ) / (n - m)) :
    DiniLowerBlowupCondition m n (powerNonlinearity c₀ lam) := by
  have _ := hnm
  rw [diniLowerBlowupCondition_def]
  intro hint
  have hint_oo : IntegrableOn
      (fun r : ℝ ↦ powerNonlinearity c₀ lam r / r ^ (1 + (n : ℝ) / (n - m)))
      (Ioo 0 1) volume :=
    hint.mono_set Ioo_subset_Ioc_self
  have hint_rpow : IntegrableOn
      (fun r : ℝ ↦ r ^ (lam - (1 + (n : ℝ) / (n - m)))) (Ioo 0 1) volume := by
    refine IntegrableOn.congr_fun (hint_oo.const_mul c₀⁻¹) (fun r hr ↦ ?_) measurableSet_Ioo
    have hr_pos : 0 < r := hr.1
    rw [powerNonlinearity_of_pos c₀ lam hr_pos, mul_div_assoc, inv_mul_cancel_left₀ hc₀.ne',
      Real.rpow_sub hr_pos]
  have hlt : -1 < lam - (1 + (n : ℝ) / (n - m)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint_rpow
  linarith

/-- **Example 2.1**: Given any blow-up theorem of the form of Theorem 2.1,
for `n > m ≥ 1`, `c₀ > 0`, and `1 < lam ≤ n / (n - m)`, every global weak solution of
`∑_{|α| = m} ∂^α a_α(x, u) ≥ c₀ |u|^lam` in `ℝⁿ` is trivial (`u = 0` a.e.). -/
theorem example_2_1_of_blowup {n m : ℕ} (hm : 1 ≤ m) (hnm : m < n)
    {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₀ lam : ℝ} (hc₀ : 0 < c₀) (hlam₁ : 1 < lam) (hlam₂ : lam ≤ (n : ℝ) / (n - m))
    (hT21 : ∀ {g : ℝ → ℝ}, AdmissibleNonlinearity g → DiniUpperCondition m g →
      DiniLowerBlowupCondition m n g → IsGlobalWeakSolution m a g u → IsTrivialSolution u)
    (hu : IsGlobalWeakSolution m a (powerNonlinearity c₀ lam) u) :
    IsTrivialSolution u :=
  hT21 (admissibleNonlinearity_powerNonlinearity hm hnm hc₀ hlam₁ hlam₂)
    (diniUpperCondition_powerNonlinearity hm hc₀ hlam₁)
    (diniLowerBlowupCondition_powerNonlinearity hnm hc₀ hlam₂) hu

/-! ### Example 2.2: Critical Logarithmic Nonlinearity -/

/-- Critical logarithmic nonlinearity `g(ζ) = c₀ * ζ ^ p * (log (exp 1 + 1 / ζ)) ^ μ` for `ζ > 0`,
extended by continuity as `0` for `ζ ≤ 0`. -/
def criticalLogNonlinearity (c₀ p μ : ℝ) (ζ : ℝ) : ℝ :=
  if ζ ≤ 0 then 0 else c₀ * ζ ^ p * (Real.log (Real.exp 1 + 1 / ζ)) ^ μ

/-- Definitional unfolding of `criticalLogNonlinearity`. -/
theorem criticalLogNonlinearity_def (c₀ p μ : ℝ) :
    criticalLogNonlinearity c₀ p μ =
      fun ζ ↦ if ζ ≤ 0 then 0 else c₀ * ζ ^ p * (Real.log (Real.exp 1 + 1 / ζ)) ^ μ := by
  funext ζ
  rfl

@[simp]
theorem criticalLogNonlinearity_of_nonpos (c₀ p μ : ℝ) {ζ : ℝ} (hζ : ζ ≤ 0) :
    criticalLogNonlinearity c₀ p μ ζ = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hζ h

@[simp]
theorem criticalLogNonlinearity_of_pos (c₀ p μ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    criticalLogNonlinearity c₀ p μ ζ = c₀ * ζ ^ p * (Real.log (Real.exp 1 + 1 / ζ)) ^ μ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hζ)

theorem criticalLogNonlinearity_zero (c₀ p μ : ℝ) :
    criticalLogNonlinearity c₀ p μ 0 = 0 :=
  criticalLogNonlinearity_of_nonpos c₀ p μ le_rfl

@[simp]
theorem criticalLogNonlinearity_abs (c₀ : ℝ) {p : ℝ} (hp : p ≠ 0) (μ : ℝ) (t : ℝ) :
    criticalLogNonlinearity c₀ p μ |t| =
      c₀ * |t| ^ p * (Real.log (Real.exp 1 + 1 / |t|)) ^ μ := by
  rcases eq_or_lt_of_le (abs_nonneg t) with ht | ht
  · rw [← ht, criticalLogNonlinearity_zero, Real.zero_rpow hp, mul_zero, zero_mul]
  · exact criticalLogNonlinearity_of_pos c₀ p μ ht

private noncomputable def criticalLogDeriv1 (c₀ p μ ζ : ℝ) : ℝ :=
  c₀ * ζ ^ (p - 1) * (logAux ζ) ^ (μ - 1) * (p * logAux ζ - μ * ratAux ζ)

private noncomputable def criticalLogDeriv2 (c₀ p μ ζ : ℝ) : ℝ :=
  c₀ * ζ ^ (p - 2) * (logAux ζ) ^ (μ - 2) *
    (p * (p - 1) * (logAux ζ) ^ 2 - μ * (2 * p - 2 + ratAux ζ) * ratAux ζ * logAux ζ +
      μ * (μ - 1) * (ratAux ζ) ^ 2)

private theorem hasDerivAt_criticalLogNonlinearity {c₀ p μ ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (criticalLogNonlinearity c₀ p μ) (criticalLogDeriv1 c₀ p μ ζ) ζ := by
  have hζne : ζ ≠ 0 := hζ.ne'
  have hL : 0 < logAux ζ := logAux_pos hζ
  have hLne : logAux ζ ≠ 0 := hL.ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ p) (1 * p * ζ ^ (p - 1)) ζ :=
    (hasDerivAt_id ζ).rpow_const (Or.inl hζne)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (logAux t) ^ μ)
      (-(ζ ^ (-1 : ℝ) * ratAux ζ) * μ * (logAux ζ) ^ (μ - 1)) ζ :=
    (hasDerivAt_logAux hζ).rpow_const (Or.inl hLne)
  have hprod : HasDerivAt (fun t : ℝ ↦ c₀ * t ^ p * (logAux t) ^ μ)
      (c₀ * (1 * p * ζ ^ (p - 1)) * (logAux ζ) ^ μ +
        c₀ * ζ ^ p * (-(ζ ^ (-1 : ℝ) * ratAux ζ) * μ * (logAux ζ) ^ (μ - 1))) ζ :=
    (hd1.const_mul c₀).mul hd2
  have hev : (fun t : ℝ ↦ c₀ * t ^ p * (logAux t) ^ μ) =ᶠ[𝓝 ζ]
      criticalLogNonlinearity c₀ p μ := by
    filter_upwards [eventually_gt_nhds hζ] with t ht
    rw [criticalLogNonlinearity_of_pos c₀ p μ ht, logAux]
  refine (hprod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hζ_split : ζ ^ p * ζ ^ (-1 : ℝ) = ζ ^ (p - 1) := by
    rw [← Real.rpow_add hζ, sub_eq_add_neg]
  have hL_split : (logAux ζ) ^ μ = (logAux ζ) ^ (μ - 1) * logAux ζ := by
    rw [← Real.rpow_add_one hLne, sub_add_cancel]
  unfold criticalLogDeriv1
  calc
    c₀ * (1 * p * ζ ^ (p - 1)) * (logAux ζ) ^ μ +
        c₀ * ζ ^ p * (-(ζ ^ (-1 : ℝ) * ratAux ζ) * μ * (logAux ζ) ^ (μ - 1))
      = c₀ * p * ζ ^ (p - 1) * ((logAux ζ) ^ (μ - 1) * logAux ζ) -
          c₀ * μ * (ζ ^ p * ζ ^ (-1 : ℝ)) * (logAux ζ) ^ (μ - 1) * ratAux ζ := by
        rw [hL_split]; ring
    _ = c₀ * ζ ^ (p - 1) * (logAux ζ) ^ (μ - 1) * (p * logAux ζ - μ * ratAux ζ) := by
        rw [hζ_split]; ring

private theorem hasDerivAt_criticalLogDeriv1 {c₀ p μ ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (criticalLogDeriv1 c₀ p μ) (criticalLogDeriv2 c₀ p μ ζ) ζ := by
  have hζne : ζ ≠ 0 := hζ.ne'
  have hL : 0 < logAux ζ := logAux_pos hζ
  have hLne : logAux ζ ≠ 0 := hL.ne'
  have hA : HasDerivAt (fun t : ℝ ↦ c₀ * t ^ (p - 1))
      (c₀ * (1 * (p - 1) * ζ ^ (p - 1 - 1))) ζ :=
    ((hasDerivAt_id ζ).rpow_const (Or.inl hζne)).const_mul c₀
  have hB : HasDerivAt (fun t : ℝ ↦ (logAux t) ^ (μ - 1))
      (-(ζ ^ (-1 : ℝ) * ratAux ζ) * (μ - 1) * (logAux ζ) ^ (μ - 1 - 1)) ζ :=
    (hasDerivAt_logAux hζ).rpow_const (Or.inl hLne)
  have hC : HasDerivAt (fun t : ℝ ↦ p * logAux t - μ * ratAux t)
      (p * (-(ζ ^ (-1 : ℝ) * ratAux ζ)) - μ * (-Real.exp 1 * (ratAux ζ) ^ 2)) ζ :=
    ((hasDerivAt_logAux hζ).const_mul p).sub ((hasDerivAt_ratAux hζ).const_mul μ)
  have hABC := (hA.mul hB).mul hC
  refine (hABC.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hζ1 : ζ ^ (p - 1 - 1) = ζ ^ (p - 2) := by ring_nf
  have hζ2 : ζ ^ (p - 1) * ζ ^ (-1 : ℝ) = ζ ^ (p - 2) := by
    rw [← Real.rpow_add hζ]; ring_nf
  have hζ3 : ζ ^ (p - 1) = ζ ^ (p - 2) * ζ := by
    rw [← Real.rpow_add_one hζne]; ring_nf
  have hL1 : (logAux ζ) ^ (μ - 1 - 1) = (logAux ζ) ^ (μ - 2) := by ring_nf
  have hL2 : (logAux ζ) ^ (μ - 1) = (logAux ζ) ^ (μ - 2) * logAux ζ := by
    rw [← Real.rpow_add_one hLne]; ring_nf
  have heq : Real.exp 1 * ζ * ratAux ζ = 1 - ratAux ζ := exp_mul_ratAux hζ
  unfold criticalLogDeriv2
  calc
    (c₀ * (1 * (p - 1) * ζ ^ (p - 1 - 1)) * (logAux ζ) ^ (μ - 1) +
        c₀ * ζ ^ (p - 1) * (-(ζ ^ (-1 : ℝ) * ratAux ζ) * (μ - 1) *
          (logAux ζ) ^ (μ - 1 - 1))) * (p * logAux ζ - μ * ratAux ζ) +
      c₀ * ζ ^ (p - 1) * (logAux ζ) ^ (μ - 1) *
        (p * (-(ζ ^ (-1 : ℝ) * ratAux ζ)) - μ * (-Real.exp 1 * (ratAux ζ) ^ 2))
      = (c₀ * (p - 1) * ζ ^ (p - 2) * ((logAux ζ) ^ (μ - 2) * logAux ζ) -
          c₀ * (μ - 1) * (ζ ^ (p - 1) * ζ ^ (-1 : ℝ)) * (logAux ζ) ^ (μ - 2) * ratAux ζ) *
        (p * logAux ζ - μ * ratAux ζ) -
        c₀ * p * (ζ ^ (p - 1) * ζ ^ (-1 : ℝ)) * ((logAux ζ) ^ (μ - 2) * logAux ζ) * ratAux ζ +
        c₀ * μ * Real.exp 1 * ζ ^ (p - 1) * ((logAux ζ) ^ (μ - 2) * logAux ζ) *
          (ratAux ζ) ^ 2 := by
        rw [hζ1, hL1, hL2]; ring
    _ = (c₀ * (p - 1) * ζ ^ (p - 2) * ((logAux ζ) ^ (μ - 2) * logAux ζ) -
          c₀ * (μ - 1) * ζ ^ (p - 2) * (logAux ζ) ^ (μ - 2) * ratAux ζ) *
        (p * logAux ζ - μ * ratAux ζ) -
        c₀ * p * ζ ^ (p - 2) * ((logAux ζ) ^ (μ - 2) * logAux ζ) * ratAux ζ +
        c₀ * μ * Real.exp 1 * (ζ ^ (p - 2) * ζ) * ((logAux ζ) ^ (μ - 2) * logAux ζ) *
          (ratAux ζ) ^ 2 := by
        rw [hζ2, hζ3]
    _ = c₀ * ζ ^ (p - 2) * (logAux ζ) ^ (μ - 2) *
          ((p - 1) * logAux ζ * (p * logAux ζ - μ * ratAux ζ) -
            (μ - 1) * ratAux ζ * (p * logAux ζ - μ * ratAux ζ) -
            p * ratAux ζ * logAux ζ +
            μ * (Real.exp 1 * ζ * ratAux ζ) * ratAux ζ * logAux ζ) := by
        ring
    _ = c₀ * ζ ^ (p - 2) * (logAux ζ) ^ (μ - 2) *
          (p * (p - 1) * (logAux ζ) ^ 2 - μ * (2 * p - 2 + ratAux ζ) * ratAux ζ * logAux ζ +
            μ * (μ - 1) * (ratAux ζ) ^ 2) := by
        rw [heq]; ring

private theorem criticalLogDeriv1_pos {c₀ p μ ζ : ℝ} (hc₀ : 0 < c₀) (hp : 1 < p)
    (hμ : μ ≤ 0) (hζ : 0 < ζ) :
    0 < criticalLogDeriv1 c₀ p μ ζ := by
  unfold criticalLogDeriv1
  have hL : 0 < logAux ζ := logAux_pos hζ
  have hq : 0 < ratAux ζ := ratAux_pos hζ
  have h1 : 0 < c₀ * ζ ^ (p - 1) * (logAux ζ) ^ (μ - 1) := by positivity
  have h2 : 0 < p * logAux ζ - μ * ratAux ζ := by
    have : 0 ≤ (-μ) * ratAux ζ := mul_nonneg (neg_nonneg.mpr hμ) hq.le
    have : 0 < p * logAux ζ := mul_pos (zero_lt_one.trans hp) hL
    linarith
  exact mul_pos h1 h2

private theorem criticalLogDeriv2_pos {c₀ p μ ζ : ℝ} (hc₀ : 0 < c₀) (hp : 1 < p)
    (hμ : μ ≤ 0) (hζ : 0 < ζ) :
    0 < criticalLogDeriv2 c₀ p μ ζ := by
  unfold criticalLogDeriv2
  have hL : 0 < logAux ζ := logAux_pos hζ
  have hq : 0 < ratAux ζ := ratAux_pos hζ
  have h1 : 0 < c₀ * ζ ^ (p - 2) * (logAux ζ) ^ (μ - 2) := by positivity
  have h2 : 0 < p * (p - 1) * (logAux ζ) ^ 2 := by
    have : 0 < p - 1 := sub_pos.mpr hp
    positivity
  have h3 : 0 ≤ -μ * (2 * p - 2 + ratAux ζ) * ratAux ζ * logAux ζ := by
    have : 0 ≤ -μ := neg_nonneg.mpr hμ
    have : 0 < 2 * p - 2 + ratAux ζ := by linarith
    positivity
  have h4 : 0 ≤ μ * (μ - 1) * (ratAux ζ) ^ 2 := by
    have hneg1 : 0 ≤ -μ := neg_nonneg.mpr hμ
    have hneg2 : 0 ≤ 1 - μ := by linarith
    have heq : μ * (μ - 1) = (-μ) * (1 - μ) := by ring
    rw [heq]
    positivity
  exact mul_pos h1 (by linarith)

private theorem continuousOn_criticalLogNonlinearity_of_nonpos {c₀ p μ : ℝ}
    (hc₀ : 0 < c₀) (hp : 0 < p) (hμ : μ ≤ 0) :
    ContinuousOn (criticalLogNonlinearity c₀ p μ) (Ici 0) := by
  have hIoi : ∀ ζ ∈ Ioi (0 : ℝ), ContinuousAt (criticalLogNonlinearity c₀ p μ) ζ := by
    intro ζ hζ
    exact (hasDerivAt_criticalLogNonlinearity hζ).continuousAt
  have h0_nhds : Tendsto (criticalLogNonlinearity c₀ p μ) (𝓝[>] 0)
      (𝓝 (criticalLogNonlinearity c₀ p μ 0)) := by
    rw [criticalLogNonlinearity_zero]
    have hpow : Tendsto (fun ζ : ℝ ↦ c₀ * ζ ^ p) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ζ : ℝ ↦ ζ ^ p) (𝓝[>] 0) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const hp.le).continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
        rwa [ContinuousWithinAt, Real.zero_rpow hp.ne'] at hc
      simpa using h1.const_mul c₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) hpow ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      rw [criticalLogNonlinearity_of_pos c₀ p μ hζ]
      have hL : 0 < logAux ζ := logAux_pos hζ
      change 0 ≤ c₀ * ζ ^ p * (logAux ζ) ^ μ
      exact mul_nonneg (mul_nonneg hc₀.le (Real.rpow_nonneg hζ.le p)) (Real.rpow_nonneg hL.le μ)
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      rw [criticalLogNonlinearity_of_pos c₀ p μ hζ]
      have hL1 : 1 ≤ logAux ζ := (one_lt_logAux hζ).le
      have hrpow_le : (logAux ζ) ^ μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 hμ
      change c₀ * ζ ^ p * (logAux ζ) ^ μ ≤ c₀ * ζ ^ p
      have hbase : 0 ≤ c₀ * ζ ^ p := mul_nonneg hc₀.le (Real.rpow_nonneg hζ.le p)
      simpa using mul_le_mul_of_nonneg_left hrpow_le hbase
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    exact h0_nhds
  · exact (hIoi x hpos).continuousWithinAt

/-- For `c₀ > 0`, `p = n / (n - m)`, and `-1 ≤ μ ≤ 0`, the critical logarithmic nonlinearity
`g(ζ) = c₀ * ζ^p * log^μ(e + 1/ζ)` is directly admissible (`g' > 0` and `g'' > 0` on `(0, ∞)`). -/
theorem admissibleNonlinearity_criticalLogNonlinearity_of_mem_Icc {m n : ℕ}
    (hm : 1 ≤ m) (hnm : m < n) {c₀ μ : ℝ} (hc₀ : 0 < c₀) (hμ₁ : -1 ≤ μ) (hμ₂ : μ ≤ 0) :
    AdmissibleNonlinearity (criticalLogNonlinearity c₀ ((n : ℝ) / (n - m)) μ) := by
  have _ := hμ₁
  set p : ℝ := (n : ℝ) / (n - m)
  have hp : 1 < p := one_lt_critExp hm hnm
  have hcont : ContinuousOn (criticalLogNonlinearity c₀ p μ) (Ici 0) :=
    continuousOn_criticalLogNonlinearity_of_nonpos hc₀ (zero_lt_one.trans hp) hμ₂
  have hderiv1 : ∀ ζ ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt (criticalLogNonlinearity c₀ p μ)
        (criticalLogDeriv1 c₀ p μ ζ) (interior (Ici (0 : ℝ))) ζ := by
    intro ζ hζ
    rw [interior_Ici] at hζ
    exact (hasDerivAt_criticalLogNonlinearity hζ).hasDerivWithinAt
  have hderiv2 : ∀ ζ ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt (criticalLogDeriv1 c₀ p μ)
        (criticalLogDeriv2 c₀ p μ ζ) (interior (Ici (0 : ℝ))) ζ := by
    intro ζ hζ
    rw [interior_Ici] at hζ
    exact (hasDerivAt_criticalLogDeriv1 hζ).hasDerivWithinAt
  have hEq1 : (interior (Ici (0 : ℝ))).EqOn
      (deriv (criticalLogNonlinearity c₀ p μ)) (criticalLogDeriv1 c₀ p μ) :=
    deriv_eqOn isOpen_interior hderiv1
  have hEq2 : (interior (Ici (0 : ℝ))).EqOn
      (deriv^[2] (criticalLogNonlinearity c₀ p μ)) (criticalLogDeriv2 c₀ p μ) := by
    intro ζ hζ
    change deriv (deriv (criticalLogNonlinearity c₀ p μ)) ζ = criticalLogDeriv2 c₀ p μ ζ
    rw [deriv_eqOn isOpen_interior (fun y hy ↦ (hderiv2 y hy).congr hEq1 (hEq1 hy)) hζ]
  refine ⟨?_, ?_, hcont, ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]
      intro ζ hζ
      exact (hasDerivAt_criticalLogNonlinearity hζ).differentiableAt.differentiableWithinAt
    · intro ζ hζ
      rw [hEq1 hζ]
      rw [interior_Ici] at hζ
      exact (criticalLogDeriv1_pos hc₀ hp hμ₂ hζ).le
  · refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont ?_ ?_ ?_
    · rw [interior_Ici]
      intro ζ hζ
      exact (hasDerivAt_criticalLogNonlinearity hζ).differentiableAt.differentiableWithinAt
    · rw [differentiableOn_congr hEq1, interior_Ici]
      intro ζ hζ
      exact (hasDerivAt_criticalLogDeriv1 hζ).differentiableAt.differentiableWithinAt
    · intro ζ hζ
      rw [hEq2 hζ]
      rw [interior_Ici] at hζ
      exact (criticalLogDeriv2_pos hc₀ hp hμ₂ hζ).le
  · intro ζ hζ
    rw [criticalLogNonlinearity_of_pos c₀ p μ hζ]
    have hL : 0 < logAux ζ := logAux_pos hζ
    change 0 < c₀ * ζ ^ p * (logAux ζ) ^ μ
    positivity

private theorem rpow_21_20_half_lt : ((1 : ℝ) / 2) ^ ((21 : ℝ) / 20) < 483 / 1000 := by
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ ((21 : ℝ) / 20) := by positivity
  refine (pow_lt_pow_iff_left₀ hpos.le (by norm_num) (by norm_num : 20 ≠ 0)).mp ?_
  rw [← Real.rpow_natCast (((1 : ℝ) / 2) ^ ((21 : ℝ) / 20)) 20,
    ← Real.rpow_mul (by norm_num)]
  norm_num

private theorem rpow_21_20_three_halves_lt : ((3 : ℝ) / 2) ^ ((21 : ℝ) / 20) < 1531 / 1000 := by
  have hpos : (0 : ℝ) < ((3 : ℝ) / 2) ^ ((21 : ℝ) / 20) := by positivity
  refine (pow_lt_pow_iff_left₀ hpos.le (by norm_num) (by norm_num : 20 ≠ 0)).mp ?_
  rw [← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((21 : ℝ) / 20)) 20,
    ← Real.rpow_mul (by norm_num)]
  norm_num

private theorem log_exp_add_one_gt : (1313 : ℝ) / 1000 < Real.log (Real.exp 1 + 1) := by
  have hdecomp : Real.log (Real.exp 1 + 1) =
      5 * Real.log 3 - 6 * Real.log 2 - Real.log (243 / (64 * (Real.exp 1 + 1))) := by
    have hprod : Real.exp 1 + 1 =
        (3 : ℝ) ^ 5 / (2 : ℝ) ^ 6 / (243 / (64 * (Real.exp 1 + 1))) := by
      field_simp [show Real.exp 1 + 1 ≠ 0 by positivity]
      ring
    conv_lhs => rw [hprod]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hrem : Real.log (243 / (64 * (Real.exp 1 + 1))) ≤
      243 / (64 * (Real.exp 1 + 1)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hrem_num : 243 / (64 * (Real.exp 1 + 1)) - 1 < (2114 : ℝ) / 100000 := by
    rw [div_sub_one (by positivity), div_lt_iff₀ (by positivity)]
    linarith [Real.exp_one_gt_d9]
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

private theorem log_exp_add_two_lt : Real.log (Real.exp 1 + 2) < (15526 : ℝ) / 10000 := by
  have hdecomp : Real.log (Real.exp 1 + 2) =
      2 * Real.log 3 - Real.log 2 + Real.log (2 * (Real.exp 1 + 2) / 9) := by
    have hprod : Real.exp 1 + 2 = (3 : ℝ) ^ 2 / 2 * (2 * (Real.exp 1 + 2) / 9) := by
      ring
    conv_lhs => rw [hprod]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have hrem : Real.log (2 * (Real.exp 1 + 2) / 9) ≤ 2 * (Real.exp 1 + 2) / 9 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9, Real.log_three_lt_d9]

private theorem log_exp_add_two_thirds_lt :
    Real.log (Real.exp 1 + 2 / 3) < (12194 : ℝ) / 10000 := by
  have hdecomp : Real.log (Real.exp 1 + 2 / 3) =
      3 * Real.log 3 - 3 * Real.log 2 + Real.log (8 * (Real.exp 1 + 2 / 3) / 27) := by
    have hprod : Real.exp 1 + 2 / 3 =
        (3 : ℝ) ^ 3 / (2 : ℝ) ^ 3 * (8 * (Real.exp 1 + 2 / 3) / 27) := by
      ring
    conv_lhs => rw [hprod]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hrem : Real.log (8 * (Real.exp 1 + 2 / 3) / 27) ≤ 8 * (Real.exp 1 + 2 / 3) / 27 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- For `μ > 0`, `criticalLogNonlinearity` need not be convex on `[0, ∞)`: when `n = 21`, `m = 1`,
`c₀ = 1`, and `μ = 1` (`p = 21/20`), Jensen's midpoint inequality fails at `x = 1/2, y = 3/2`. -/
theorem not_convexOn_criticalLogNonlinearity_witness :
    ¬ ConvexOn ℝ (Ici 0) (criticalLogNonlinearity 1 ((21 : ℝ) / 20) 1) := by
  intro hconv
  have hmid := hconv.2 (show (1 : ℝ) / 2 ∈ Ici (0 : ℝ) by norm_num)
    (show (3 : ℝ) / 2 ∈ Ici (0 : ℝ) by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at hmid
  norm_num at hmid
  have hb1 : ((1 : ℝ) / 2) ^ ((21 : ℝ) / 20) * Real.log (Real.exp 1 + 2) <
      (483 / 1000) * (15526 / 10000) := by
    have hlog_pos : 0 < Real.log (Real.exp 1 + 2) :=
      Real.log_pos (by linarith [Real.exp_one_gt_two])
    nlinarith [rpow_21_20_half_lt, log_exp_add_two_lt]
  have hb2 : ((3 : ℝ) / 2) ^ ((21 : ℝ) / 20) * Real.log (Real.exp 1 + 2 / 3) <
      (1531 / 1000) * (12194 / 10000) := by
    have hlog_pos : 0 < Real.log (Real.exp 1 + 2 / 3) :=
      Real.log_pos (by linarith [Real.exp_one_gt_two])
    nlinarith [rpow_21_20_three_halves_lt, log_exp_add_two_thirds_lt]
  linarith [log_exp_add_one_gt]

/-- For ALL `μ : ℝ`, `1 ≤ m`, `c₀ > 0`, and `p > 1`, `criticalLogNonlinearity c₀ p μ` satisfies
the upper Keller–Osserman integral condition. -/
theorem diniUpperCondition_criticalLogNonlinearity {m : ℕ} (hm : 1 ≤ m)
    {c₀ p μ : ℝ} (hc₀ : 0 < c₀) (hp : 1 < p) :
    DiniUpperCondition m (criticalLogNonlinearity c₀ p μ) := by
  rw [diniUpperCondition_def]
  set C₁ : ℝ := min 1 ((2 : ℝ) ^ μ)
  have hC₁_pos : 0 < C₁ := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two μ)
  have hupper_pow : IntegrableOn
      (fun ζ : ℝ ↦ (powerNonlinearity c₀ p ζ) ^ (-(1 : ℝ) / m) * ζ ^ ((1 : ℝ) / m - 1))
      (Ioi 1) volume :=
    diniUpperCondition_powerNonlinearity hm hc₀ hp
  refine (hupper_pow.const_mul (C₁ ^ (-(1 : ℝ) / m))).mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable (fun ζ hζ ↦ ?_) measurableSet_Ioi)
    have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
    have hL : 0 < logAux ζ := logAux_pos hζ_pos
    have hcongr : EqOn
        (fun t : ℝ ↦ (criticalLogNonlinearity c₀ p μ t) ^ (-(1 : ℝ) / m) * t ^ ((1 : ℝ) / m - 1))
        (fun t : ℝ ↦ (c₀ * t ^ p * (logAux t) ^ μ) ^ (-(1 : ℝ) / m) * t ^ ((1 : ℝ) / m - 1))
        (Ioi 1) := by
      intro t ht
      dsimp only
      rw [criticalLogNonlinearity_of_pos c₀ p μ (zero_lt_one.trans ht), logAux]
    refine ContinuousWithinAt.congr ?_ (fun t ht ↦ hcongr ht) (hcongr hζ)
    have hg_pos : 0 < c₀ * ζ ^ p * (logAux ζ) ^ μ := by positivity
    have hcont_L : ContinuousAt logAux ζ :=
      (hasDerivAt_logAux hζ_pos).continuousAt
    refine (((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hζ_pos.ne'))).mul
      (hcont_L.rpow_const (Or.inl hL.ne'))).rpow_const (Or.inl hg_pos.ne')).mul
      (continuousAt_id.rpow_const (Or.inl hζ_pos.ne')) |>.continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
    have hL1 : 1 ≤ logAux ζ := (one_lt_logAux hζ_pos).le
    have hL2 : logAux ζ ≤ 2 := logAux_le_two hζ.le
    have hLμ_ge : C₁ ≤ (logAux ζ) ^ μ := by
      rcases le_or_gt 0 μ with hμ | hμ
      · exact (min_le_left _ _).trans (Real.one_le_rpow hL1 hμ)
      · exact (min_le_right _ _).trans
          (rpow_le_rpow_of_nonpos_exp (zero_lt_one.trans_le hL1) hL2 hμ.le)
    have hg_ge : C₁ * (c₀ * ζ ^ p) ≤ criticalLogNonlinearity c₀ p μ ζ := by
      rw [criticalLogNonlinearity_of_pos c₀ p μ hζ_pos]
      change C₁ * (c₀ * ζ ^ p) ≤ c₀ * ζ ^ p * (logAux ζ) ^ μ
      have hbase : 0 ≤ c₀ * ζ ^ p := mul_nonneg hc₀.le (Real.rpow_nonneg hζ_pos.le p)
      calc
        C₁ * (c₀ * ζ ^ p) = (c₀ * ζ ^ p) * C₁ := mul_comm _ _
        _ ≤ (c₀ * ζ ^ p) * (logAux ζ) ^ μ := mul_le_mul_of_nonneg_left hLμ_ge hbase
    have hexp_nonpos : -(1 : ℝ) / m ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg m)
    have hrpow_le : (criticalLogNonlinearity c₀ p μ ζ) ^ (-(1 : ℝ) / m) ≤
        (C₁ * (c₀ * ζ ^ p)) ^ (-(1 : ℝ) / m) :=
      rpow_le_rpow_of_nonpos_exp (by positivity) hg_ge hexp_nonpos
    have hnonneg : 0 ≤ (criticalLogNonlinearity c₀ p μ ζ) ^ (-(1 : ℝ) / m) *
        ζ ^ ((1 : ℝ) / m - 1) := by
      rw [criticalLogNonlinearity_of_pos c₀ p μ hζ_pos]
      have : 0 < logAux ζ := logAux_pos hζ_pos
      change 0 ≤ (c₀ * ζ ^ p * (logAux ζ) ^ μ) ^ (-(1 : ℝ) / m) * ζ ^ ((1 : ℝ) / m - 1)
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, powerNonlinearity_of_pos c₀ p hζ_pos]
    calc
      (criticalLogNonlinearity c₀ p μ ζ) ^ (-(1 : ℝ) / m) * ζ ^ ((1 : ℝ) / m - 1)
        ≤ (C₁ * (c₀ * ζ ^ p)) ^ (-(1 : ℝ) / m) * ζ ^ ((1 : ℝ) / m - 1) :=
          mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hζ_pos.le _)
      _ = C₁ ^ (-(1 : ℝ) / m) * ((c₀ * ζ ^ p) ^ (-(1 : ℝ) / m) * ζ ^ ((1 : ℝ) / m - 1)) := by
          rw [Real.mul_rpow hC₁_pos.le (by positivity), mul_assoc]

/-- For ALL `μ ≥ -1`, `1 ≤ m < n`, and `c₀ > 0`, `criticalLogNonlinearity c₀ (n / (n - m)) μ`
satisfies the lower Dini blow-up integral condition. -/
theorem diniLowerBlowupCondition_criticalLogNonlinearity {m n : ℕ} (hm : 1 ≤ m) (hnm : m < n)
    {c₀ μ : ℝ} (hc₀ : 0 < c₀) (hμ : -1 ≤ μ) :
    DiniLowerBlowupCondition m n (criticalLogNonlinearity c₀ ((n : ℝ) / (n - m)) μ) := by
  have _ := hm
  have _ := hnm
  set p : ℝ := (n : ℝ) / (n - m)
  rw [diniLowerBlowupCondition_def]
  intro hint
  let fDeriv : ℝ → ℝ := fun r ↦ 1 / (r * (Real.exp 1 * r + 1) * logAux r)
  have hfDeriv_nonneg : ∀ r ∈ Ioc (0 : ℝ) 1, 0 ≤ fDeriv r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hL : 0 < logAux r := logAux_pos hr_pos
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    dsimp only [fDeriv]
    positivity
  have hint_fDeriv : IntegrableOn fDeriv (Ioc 0 1) volume := by
    refine (hint.const_mul c₀⁻¹).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_Ioc
      have hr_pos : 0 < r := hr.1
      have hL : 0 < logAux r := logAux_pos hr_pos
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      have hden_ne : r * (Real.exp 1 * r + 1) * logAux r ≠ 0 := by positivity
      have hcont_L : ContinuousAt logAux r := (hasDerivAt_logAux hr_pos).continuousAt
      refine (continuousAt_const.div
        ((continuousAt_id.mul ((continuousAt_const.mul continuousAt_id).add continuousAt_const)).mul
          hcont_L) hden_ne).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_pos : 0 < r := hr.1
      have hL1 : 1 < logAux r := one_lt_logAux hr_pos
      have hL_pos : 0 < logAux r := zero_lt_one.trans hL1
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      have hden1 : 1 ≤ Real.exp 1 * r + 1 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (hfDeriv_nonneg r hr),
        criticalLogNonlinearity_of_pos c₀ p μ hr_pos]
      have hrpow_split : r ^ (1 + p) = r * r ^ p := by
        rw [Real.rpow_add hr_pos, Real.rpow_one]
      have hLμ : (logAux r)⁻¹ ≤ (logAux r) ^ μ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hL1.le hμ
      have hsimp : c₀⁻¹ * (c₀ * r ^ p * (logAux r) ^ μ / r ^ (1 + p)) =
          (logAux r) ^ μ / r := by
        rw [hrpow_split]
        have hrp_ne : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr_pos p).ne'
        field_simp [hc₀.ne', hr_pos.ne', hrp_ne]
      change fDeriv r ≤ c₀⁻¹ * (c₀ * r ^ p * (logAux r) ^ μ / r ^ (1 + p))
      rw [hsimp]
      dsimp only [fDeriv]
      calc
        1 / (r * (Real.exp 1 * r + 1) * logAux r)
          ≤ 1 / (r * 1 * logAux r) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            have hstep : r * 1 ≤ r * (Real.exp 1 * r + 1) :=
              mul_le_mul_of_nonneg_left hden1 hr_pos.le
            exact mul_le_mul_of_nonneg_right hstep hL_pos.le
        _ = (logAux r)⁻¹ / r := by ring
        _ ≤ (logAux r) ^ μ / r := div_le_div_of_nonneg_right hLμ hr_pos.le
  let F : ℝ → ℝ := fun r ↦ -Real.log (logAux r)
  have hF_deriv : ∀ {r : ℝ}, 0 < r → HasDerivAt F (fDeriv r) r := by
    intro r hr_pos
    have hL : 0 < logAux r := logAux_pos hr_pos
    have hlog := ((hasDerivAt_logAux hr_pos).log hL.ne').neg
    refine hlog.congr_deriv ?_
    dsimp only [fDeriv]
    unfold ratAux
    have hden : Real.exp 1 * r + 1 ≠ 0 := by
      have : 0 < Real.exp 1 := Real.exp_pos 1
      positivity
    rw [Real.rpow_neg hr_pos.le, Real.rpow_one]
    field_simp [hr_pos.ne', hden, hL.ne']
  let M : ℝ := ∫ r in Ioc (0 : ℝ) 1, fDeriv r
  have hFTC : ∀ a ∈ Ioo (0 : ℝ) 1,
      Real.log (logAux a) ≤ M + Real.log (logAux 1) := by
    intro a ha
    have ha_pos : 0 < a := ha.1
    have ha_le : a ≤ 1 := ha.2.le
    have hsub : ∫ r in Ioc a 1, fDeriv r ≤ M :=
      setIntegral_mono_set hint_fDeriv
        (ae_restrict_of_forall_mem measurableSet_Ioc hfDeriv_nonneg)
        (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioc_left ha_pos.le hx)
    have hftc_eq : ∫ r in Ioc a 1, fDeriv r = F 1 - F a := by
      rw [← intervalIntegral.integral_of_le ha_le]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ ?_)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le).mpr
          (hint_fDeriv.mono_set (Ioc_subset_Ioc_left ha_pos.le)))
      rw [uIcc_of_le ha_le] at hr
      exact hF_deriv (ha_pos.trans_le hr.1)
    have hdiff : F 1 - F a = Real.log (logAux a) - Real.log (logAux 1) := by
      dsimp only [F]
      ring
    linarith
  have htend_inv : Tendsto (fun a : ℝ ↦ Real.exp 1 + 1 / a) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun a : ℝ ↦ a⁻¹ + Real.exp 1) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.atTop_add tendsto_const_nhds
    refine h1.congr fun a ↦ ?_
    rw [one_div, add_comm]
  have htend_log2 : Tendsto (fun a : ℝ ↦ Real.log (logAux a)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp htend_inv)
  have hev_gt : ∀ᶠ a : ℝ in 𝓝[>] 0, M + Real.log (logAux 1) < Real.log (logAux a) :=
    htend_log2.eventually (eventually_gt_atTop (M + Real.log (logAux 1)))
  obtain ⟨a, ha_gt, ha_mem⟩ := (hev_gt.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact not_lt.mpr (hFTC a ha_mem) ha_gt

/-- For `μ ≥ 0`, every global weak solution of the critical logarithmic inequality
`∑_{|α| = m} ∂^α a_α(x, u) ≥ c₀ |u|^{n/(n-m)} log^μ(e + 1/|u|)` is also a global weak
solution of the critical power-law inequality `λ = n / (n - m)`. -/
theorem isGlobalWeakSolution_power_of_criticalLog {n m : ℕ} (hm : 1 ≤ m) (hnm : m < n)
    {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₀ μ : ℝ} (hc₀ : 0 < c₀) (hμ : 0 ≤ μ)
    (hu : IsGlobalWeakSolution m a
      (criticalLogNonlinearity c₀ ((n : ℝ) / (n - m)) μ) u) :
    IsGlobalWeakSolution m a (powerNonlinearity c₀ ((n : ℝ) / (n - m))) u := by
  set p : ℝ := (n : ℝ) / (n - m)
  have hp : 1 < p := one_lt_critExp hm hnm
  have hadm_pow : AdmissibleNonlinearity (powerNonlinearity c₀ p) :=
    admissibleNonlinearity_powerNonlinearity hm hnm hc₀ hp le_rfl
  have hpointwise : ∀ t : ℝ,
      powerNonlinearity c₀ p |t| ≤ criticalLogNonlinearity c₀ p μ |t| := by
    intro t
    rcases eq_or_lt_of_le (abs_nonneg t) with ht | ht
    · rw [← ht, powerNonlinearity_zero, criticalLogNonlinearity_zero]
    · rw [powerNonlinearity_of_pos c₀ p ht, criticalLogNonlinearity_of_pos c₀ p μ ht]
      have hL1 : 1 ≤ logAux |t| := (one_lt_logAux ht).le
      have hLμ : 1 ≤ (logAux |t|) ^ μ := Real.one_le_rpow hL1 hμ
      change c₀ * |t| ^ p ≤ c₀ * |t| ^ p * (logAux |t|) ^ μ
      have hbase : 0 ≤ c₀ * |t| ^ p := mul_nonneg hc₀.le (Real.rpow_nonneg ht.le p)
      simpa using mul_le_mul_of_nonneg_left hLμ hbase
  have hloc_pow : LocallyIntegrable (fun x ↦ powerNonlinearity c₀ p |u x|) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    refine (hu.2.1.integrableOn_isCompact hK).mono'
      (hadm_pow.aestronglyMeasurable_comp_abs hu.1.aestronglyMeasurable).restrict ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hadm_pow.nonneg_abs (u x))]
    exact hpointwise (u x)
  rw [isGlobalWeakSolution_def]
  refine ⟨hu.1, hloc_pow, fun φ hφ ↦ ?_⟩
  have hint_pow : Integrable (fun x ↦ powerNonlinearity c₀ p |u x| * φ x) volume :=
    hloc_pow.integrable_smul_right_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hint_log : Integrable (fun x ↦ criticalLogNonlinearity c₀ p μ |u x| * φ x) volume :=
    hu.2.1.integrable_smul_right_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  refine (integral_mono hint_pow hint_log fun x ↦ ?_).trans (hu.2.2 φ hφ)
  exact mul_le_mul_of_nonneg_right (hpointwise (u x)) (hφ x)

/-- **Example 2.2**: Given any blow-up theorem of the form of Theorem 2.1,
for `n > m ≥ 1`, `c₀ > 0`, and `μ ≥ -1`, every global weak solution of
`∑_{|α| = m} ∂^α a_α(x, u) ≥ c₀ |u|^{n/(n-m)} log^μ(e + 1/|u|)` in `ℝⁿ` is trivial. -/
theorem example_2_2_of_blowup {n m : ℕ} (hm : 1 ≤ m) (hnm : m < n)
    {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₀ μ : ℝ} (hc₀ : 0 < c₀) (hμ : -1 ≤ μ)
    (hT21 : ∀ {g : ℝ → ℝ}, AdmissibleNonlinearity g → DiniUpperCondition m g →
      DiniLowerBlowupCondition m n g → IsGlobalWeakSolution m a g u → IsTrivialSolution u)
    (hu : IsGlobalWeakSolution m a
      (criticalLogNonlinearity c₀ ((n : ℝ) / (n - m)) μ) u) :
    IsTrivialSolution u := by
  set p : ℝ := (n : ℝ) / (n - m)
  have hp : 1 < p := one_lt_critExp hm hnm
  rcases le_or_gt μ 0 with hμ_nonpos | hμ_pos
  · exact hT21 (admissibleNonlinearity_criticalLogNonlinearity_of_mem_Icc hm hnm hc₀ hμ hμ_nonpos)
      (diniUpperCondition_criticalLogNonlinearity hm hc₀ hp)
      (diniLowerBlowupCondition_criticalLogNonlinearity hm hnm hc₀ hμ) hu
  · exact example_2_1_of_blowup hm hnm hc₀ hp le_rfl hT21
      (isGlobalWeakSolution_power_of_criticalLog hm hnm hc₀ hμ_pos.le hu)

end Papers.arxiv_2312_17326
