module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Rajmane, Jayvant Patade, M. T.
   Gophane, "Existence and Uniqueness Theorems for Differential Equations with Proportional
   Delay", arXiv:2303.09543, https://arxiv.org/abs/2303.09543. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2303_09543.FractionalSystem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional Pantograph and Ambartsumian Systems and Illustrative Example

Formalizes Subsections 8.1–8.2 and Section 9 of Rajmane, Patade, and Gophane, *Existence and
Uniqueness Theorems for Differential Equations with Proportional Delay* (`arXiv:2303.09543v1`),
building on the general fractional proportional-delay system framework in
`Papers.«arxiv-2303.09543».FractionalSystem`:
1. Matrix power series solution for the system of fractional-order pantograph equations
   $({}^C D_{0^+}^\alpha y)(t) = A y(t) + B y(qt)$, $y(0) = \lambda$ ($0 < \alpha \le 1$,
   $0 < q < 1$), including a counterexample to the literal negative-exponent factor
   $q^{-(k-j)\alpha}$ in Eq. (27) and proof of absolute and uniform convergence, Picard
   recurrence, and integral-equation satisfaction for the corrected factor $q^{(k-j)\alpha}$.
2. Matrix power series solution for the system of fractional-order Ambartsumian equations
   $({}^C D_{0^+}^\alpha y)(t) = -I y(t) + B y(t / q)$, $y(0) = \lambda$ ($0 < \alpha \le 1$,
   $q > 1$, $B = q^{-1} I$), obtained via reduction to the fractional pantograph system with
   delay parameter $1 / q \in (0, 1)$, including uniform convergence on compact intervals.
3. Exact sine solution and explicit Picard polynomial iterates $\phi_0, \phi_1, \phi_2, \phi_3,
   \phi_4$ for the nonlinear proportional-delay equation $y'(t) = 1 - 2 y(t / 2)^2$, $y(0) = 0$.

## Main declarations

- Pantograph system (`Papers.«arxiv-2303.09543»`): `sysPantographFactor`, `sysPantographTerm`,
  `sysPantographPartialSum`, `sysPantographSeries`, `sysPantographSeries_zero`,
  `sysPantographPaperNegExpFactor`, `sysPantographPaperNegExpTerm`,
  `counterexample_sysPantograph_neg_exp_not_summable`, `summable_norm_sysPantographTerm`,
  `summable_sysPantographSeries`, `tendstoUniformlyOn_sysPantographPartialSum`,
  `sysPantographPartialSum_eq_approx`, `sysPantographSeries_integral_eq`,
  `sysPantographSeries_riemannLiouvilleDeriv`.
- Ambartsumian system (`Papers.«arxiv-2303.09543»`): `sysAmbartsumianFactor`,
  `sysAmbartsumianTerm`, `sysAmbartsumianPartialSum`, `sysAmbartsumianSeries`,
  `sysAmbartsumianSeries_zero`, `sysAmbartsumianFactor_eq_pantograph`,
  `summable_norm_sysAmbartsumianTerm`, `summable_sysAmbartsumianSeries`,
  `tendstoUniformlyOn_sysAmbartsumianPartialSum`, `sysAmbartsumianPartialSum_eq_approx`,
  `sysAmbartsumianSeries_integral_eq`, `sysAmbartsumianSeries_riemannLiouvilleDeriv`.
- Example 1 (`Papers.«arxiv-2303.09543»`): `example1RHS`, `example1_exact_sin`,
  `example1_approx_zero`, `example1_approx_one`, `example1_approx_two`, `example1_approx_three`,
  `example1_approx_four`.

## Source correspondence

* `Manuscript.tex`:
  - Subsection 8.1 (System of fractional-order pantograph equation, Eq. (8.5)):
    `sysPantographFactor`, `sysPantographTerm`, `sysPantographPartialSum`,
    `sysPantographSeries`, `sysPantographSeries_zero`, `sysPantographPaperNegExpFactor`,
    `sysPantographPaperNegExpTerm`, `counterexample_sysPantograph_neg_exp_not_summable`,
    `summable_norm_sysPantographTerm`, `summable_sysPantographSeries`,
    `tendstoUniformlyOn_sysPantographPartialSum`, `sysPantographPartialSum_eq_approx`,
    `sysPantographSeries_integral_eq`, `sysPantographSeries_riemannLiouvilleDeriv`.
  - Subsection 8.2 (System of fractional-order Ambartsumian equations, Eq. (8.10)):
    `sysAmbartsumianFactor`, `sysAmbartsumianTerm`, `sysAmbartsumianPartialSum`,
    `sysAmbartsumianSeries`, `sysAmbartsumianSeries_zero`, `sysAmbartsumianFactor_eq_pantograph`,
    `summable_norm_sysAmbartsumianTerm`, `summable_sysAmbartsumianSeries`,
    `tendstoUniformlyOn_sysAmbartsumianPartialSum`, `sysAmbartsumianPartialSum_eq_approx`,
    `sysAmbartsumianSeries_integral_eq`, `sysAmbartsumianSeries_riemannLiouvilleDeriv`.
  - Section 9 (Example 1, Eq. (9.1)):
    `example1RHS`, `example1_exact_sin`, `example1_approx_zero`, `example1_approx_one`,
    `example1_approx_two`, `example1_approx_three`, `example1_approx_four`.

## Formalization Notes

In Subsection 8.1 (`Manuscript.tex`, Eq. (8.5), Theorem 22), the matrix
product inside the series for $D^\alpha y(t) = A y(t) + B y(qt)$ ($0 < q < 1$) is printed with a
negative exponent $\prod_{j=1}^k (A + B q^{-(k-j)\alpha})$, whereas substituting $y(qt)$ into the
successive approximation recurrence produces the positive exponent
$\prod_{j=1}^k (A + B q^{(k-j)\alpha})$ (matching Subsection 8.2 with $q^{-1}$ in place of $q$).
For $n = 1$, $A = 0$, $B = I$, $q = 1/2$, $\alpha = 1$, $\lambda = 1$, and $t = 1$, the $k$-th term
of the negative-exponent series has norm $2^{k(k-1)/2} / k! \ge 1$ for all $k \ge 3$ and therefore
diverges (`counterexample_sysPantograph_neg_exp_not_summable`), whereas the corrected positive
exponent converges for all $t \ge 0$ and solves the integral equation
(`sysPantographSeries_integral_eq`).
-/

public section

namespace Papers.arxiv_2303_09543

open Filter MeasureTheory Set
open scoped Matrix Topology

private lemma mul_mem_Icc_zero_interval {T q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht : t ∈ Set.Icc 0 T) : q * t ∈ Set.Icc 0 T :=
  ⟨mul_nonneg hq0 ht.1, (mul_le_of_le_one_left ht.1 hq1).trans ht.2⟩

private lemma tendsto_riemannLiouvilleIntegral_of_lip {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α t L : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (hL : 0 ≤ L)
    {g : ℝ → E} {gk : ℕ → ℝ → E}
    (hg : ContinuousOn g (Set.Icc 0 t)) (hgk : ∀ k, ContinuousOn (gk k) (Set.Icc 0 t))
    (hlip : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ Set.Ioo 0 t, ‖gk k x - g x‖ ≤ L * ε) :
    Tendsto (fun k ↦ MeasureTheory.riemannLiouvilleIntegral α 0 (gk k) t)
      atTop (𝓝 (MeasureTheory.riemannLiouvilleIntegral α 0 g t)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let K : ℝ := L * (t ^ α / Real.Gamma (α + 1)) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hL
    (div_nonneg (Real.rpow_nonneg ht _) (Real.Gamma_pos_of_pos (by linarith)).le)) zero_lt_one
  filter_upwards [hlip (ε / K) (div_pos hε hK)] with k hk
  rw [dist_eq_norm, ← MeasureTheory.riemannLiouvilleIntegral_sub
    ((hgk k).riemannLiouvilleIntegrable hα) (hg.riemannLiouvilleIntegrable hα)]
  have hnorm := MeasureTheory.norm_riemannLiouvilleIntegral_le
    (f := fun x ↦ gk k x - g x) (a := 0) (x := t) (M := L * (ε / K)) hα ht hk
  rw [sub_zero] at hnorm
  calc ‖MeasureTheory.riemannLiouvilleIntegral α 0 (gk k - g) t‖
      ≤ L * (ε / K) * t ^ α / Real.Gamma (α + 1) := hnorm
    _ = (L * (t ^ α / Real.Gamma (α + 1))) / K * ε := by ring
    _ < 1 * ε := by gcongr; rw [div_lt_one hK]; dsimp only [K]; linarith
    _ = ε := one_mul ε

/-! ### Subsection 8.1: System of Fractional-Order Pantograph Equation -/

section Pantograph

open scoped Matrix.Norms.Operator

/-- Left-descending matrix product $\prod_{j=1}^k (A + B q^{(k-j)\alpha})$ for the system
fractional pantograph equation, defined recursively by $P_0 = I$ and
$P_{m+1} = (A + q^{m\alpha} B) P_m$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysPantographFactor {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | m + 1 => (A + (q ^ ((m : ℝ) * α)) • B) * sysPantographFactor A B q α m

/-- Base case $P_0 = I$ of `sysPantographFactor`. -/
@[simp, grind =] theorem sysPantographFactor_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) : sysPantographFactor A B q α 0 = 1 := rfl

/-- Recursive step $P_{m+1} = (A + q^{m\alpha} B) P_m$ of `sysPantographFactor`. -/
theorem sysPantographFactor_succ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) (m : ℕ) :
    sysPantographFactor A B q α (m + 1) =
      (A + (q ^ ((m : ℝ) * α)) • B) * sysPantographFactor A B q α m := rfl

/-- $k$-th term $\frac{t^{k\alpha}}{\Gamma(k\alpha + 1)} P_k \lambda$ of the repaired system
fractional pantograph power series. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysPantographTerm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) (lam : Fin n → ℝ) (t : ℝ) (k : ℕ) : Fin n → ℝ :=
  (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) •
    (sysPantographFactor A B q α k).mulVec lam

/-- Definitional unfolding of `sysPantographTerm`. -/
lemma sysPantographTerm_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) (lam : Fin n → ℝ) (t : ℝ) (k : ℕ) :
    sysPantographTerm A B q α lam t k =
      (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) •
        (sysPantographFactor A B q α k).mulVec lam := rfl

/-- $k$-th partial sum $\sum_{m=0}^k \frac{t^{m\alpha}}{\Gamma(m\alpha + 1)} P_m \lambda$ of the
system fractional pantograph power series. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysPantographPartialSum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) (lam : Fin n → ℝ) (k : ℕ) (t : ℝ) : Fin n → ℝ :=
  ∑ m ∈ Finset.range (k + 1), sysPantographTerm A B q α lam t m

/-- Definitional unfolding of `sysPantographPartialSum`. -/
lemma sysPantographPartialSum_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) (lam : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    sysPantographPartialSum A B q α lam k t =
      ∑ m ∈ Finset.range (k + 1), sysPantographTerm A B q α lam t m := rfl

/-- Infinite power series $\sum_{k=0}^\infty \frac{t^{k\alpha}}{\Gamma(k\alpha + 1)} P_k \lambda$
for the system fractional pantograph equation. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysPantographSeries {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) (lam : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  ∑' k : ℕ, sysPantographTerm A B q α lam t k

/-- Definitional unfolding of `sysPantographSeries`. -/
lemma sysPantographSeries_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) (lam : Fin n → ℝ) (t : ℝ) :
    sysPantographSeries A B q α lam t = ∑' k : ℕ, sysPantographTerm A B q α lam t k := rfl

/-- Origin evaluation $y(0) = \lambda$ for the system fractional pantograph power series when
$\alpha > 0$. -/
theorem sysPantographSeries_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) :
    sysPantographSeries A B q α lam 0 = lam := by
  rw [sysPantographSeries_def, tsum_eq_single 0]
  · simp [sysPantographTerm_def]
  · intro k hk
    have hpos : (0 : ℝ) < (k : ℝ) * α := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hα
    simp [sysPantographTerm_def, Real.zero_rpow hpos.ne']

/-- Literal matrix product $\prod_{j=1}^k (A + B q^{-(k-j)\alpha})$ with negative exponent
$-(k - j)\alpha$, defined recursively by $Q_0 = I$ and $Q_{m+1} = (A + q^{-m\alpha} B) Q_m$. -/
@[nolint defsWithUnderscore]
noncomputable def sysPantographPaperNegExpFactor {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | m + 1 => (A + (q ^ (-((m : ℝ) * α))) • B) * sysPantographPaperNegExpFactor A B q α m

/-- $k$-th term of the literal negative-exponent pantograph power series. -/
@[nolint defsWithUnderscore]
noncomputable def sysPantographPaperNegExpTerm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q α : ℝ) (lam : Fin n → ℝ) (t : ℝ) (k : ℕ) : Fin n → ℝ :=
  (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) •
    (sysPantographPaperNegExpFactor A B q α k).mulVec lam

private lemma tri_succ (k : ℕ) : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  cases k with
  | zero => rfl
  | succ m =>
      rw [Nat.add_sub_cancel, show (m + 1 + 1) * (m + 1) = (m + 1) * m + (m + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by omega : 0 < 2), add_comm]

private lemma factorial_le_two_pow_tri (k : ℕ) (hk : 3 ≤ k) :
    k.factorial ≤ 2 ^ (k * (k - 1) / 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      calc (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
        _ ≤ 2 ^ k * 2 ^ (k * (k - 1) / 2) :=
            Nat.mul_le_mul (Nat.succ_le_of_lt Nat.lt_two_pow_self) ih
        _ = 2 ^ ((k + 1) * k / 2) := by rw [← Nat.pow_add, tri_succ]

/-- **Erratum Counterexample**: with the literal negative exponent $q^{-(k-j)\alpha}$, for
$n = 1$, $A = 0$, $B = I$, $q = 1/2$, $\alpha = 1$, $\lambda = 1$, and $t = 1$, the $k$-th term
has norm $2^{k(k-1)/2} / k! \ge 1$ for all $k \ge 3$, so the series diverges. -/
theorem counterexample_sysPantograph_neg_exp_not_summable :
    ¬ Summable (sysPantographPaperNegExpTerm (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) 1 (fun _ ↦ 1) 1) := by
  have hfac : ∀ k : ℕ, sysPantographPaperNegExpFactor (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) 1 k 0 0 = (2 : ℝ) ^ (k * (k - 1) / 2) := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
        have hpow : ((1 / 2 : ℝ) ^ (-((m : ℝ) * 1))) = (2 : ℝ) ^ m := by
          rw [mul_one, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]
        simp only [sysPantographPaperNegExpFactor, zero_add, Matrix.smul_mul, one_mul,
          Matrix.smul_apply, smul_eq_mul, ih, hpow, Nat.add_sub_cancel]
        rw [← pow_add, tri_succ]
  intro hsum
  let f := sysPantographPaperNegExpTerm (0 : Matrix (Fin 1) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) 1 (fun _ ↦ 1) 1
  have htend : Tendsto (fun k : ℕ ↦ ‖f k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (((tendsto_order.mp htend).2 1 zero_lt_one).and (eventually_ge_atTop 3))
  rcases hk k le_rfl with ⟨hlt1, hk_ge3⟩
  have hterm0 : f k 0 = (2 : ℝ) ^ (k * (k - 1) / 2) / (k.factorial : ℝ) := by
    simp only [f, sysPantographPaperNegExpTerm, Pi.smul_apply, smul_eq_mul, Real.one_rpow,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, mul_one, hfac k]
    rw [Real.Gamma_nat_eq_factorial, one_div, div_eq_inv_mul, mul_comm]
  have hge1 : (1 : ℝ) ≤ ‖f k‖ := by
    have hcomp := norm_le_pi_norm (f k) 0
    rw [hterm0, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hcomp
    exact ((one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr
      (by exact_mod_cast factorial_le_two_pow_tri k hk_ge3)).trans hcomp
  linarith

private lemma norm_sysPantographFactor_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α : ℝ} (hα : 0 ≤ α) (hq0 : 0 < q) (hq1 : q ≤ 1) (k : ℕ) :
    ‖sysPantographFactor A B q α k‖ ≤ (‖A‖ + ‖B‖) ^ k := by
  induction k with
  | zero =>
      rw [sysPantographFactor_zero, pow_zero, Matrix.linfty_opNorm_def]
      refine NNReal.coe_le_one.mpr (Finset.sup_le fun i _ ↦ ?_)
      simp [Matrix.one_apply, apply_ite nnNorm]
  | succ m ih =>
      rw [sysPantographFactor_succ, pow_succ']
      have hq_nn : 0 ≤ q ^ ((m : ℝ) * α) := Real.rpow_nonneg hq0.le _
      have hq_le1 : q ^ ((m : ℝ) * α) ≤ 1 :=
        Real.rpow_le_one hq0.le hq1 (mul_nonneg (Nat.cast_nonneg m) hα)
      have hstep : ‖A + (q ^ ((m : ℝ) * α)) • B‖ ≤ ‖A‖ + ‖B‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq_nn]; nlinarith [norm_nonneg B])
      exact (norm_mul_le _ _).trans (mul_le_mul hstep ih (norm_nonneg _) (by positivity))

private lemma norm_sysPantographTerm_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α t : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (ht : 0 ≤ t) (k : ℕ) :
    ‖sysPantographTerm A B q α lam t k‖ ≤
      ‖lam‖ * (((‖A‖ + ‖B‖) * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
  rw [sysPantographTerm_def, norm_smul, Real.norm_eq_abs]
  have hG : 0 < Real.Gamma ((k : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have ht_nn : 0 ≤ t ^ ((k : ℝ) * α) := Real.rpow_nonneg ht _
  rw [abs_of_nonneg (div_nonneg ht_nn hG.le)]
  have hvec : ‖(sysPantographFactor A B q α k).mulVec lam‖ ≤ (‖A‖ + ‖B‖) ^ k * ‖lam‖ :=
    (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (norm_sysPantographFactor_le A B hα.le hq0 hq1 k) (norm_nonneg _))
  calc (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) *
        ‖(sysPantographFactor A B q α k).mulVec lam‖
      ≤ (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) * ((‖A‖ + ‖B‖) ^ k * ‖lam‖) :=
        mul_le_mul_of_nonneg_left hvec (div_nonneg ht_nn hG.le)
    _ = ‖lam‖ * (((‖A‖ + ‖B‖) * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 1)) := by
        rw [show t ^ ((k : ℝ) * α) = (t ^ α) ^ k by
          rw [mul_comm, Real.rpow_mul ht, Real.rpow_natCast], mul_pow, mul_comm (k : ℝ) α]; ring

/-- Absolute summability of the repaired system fractional pantograph power series for all
$t \ge 0$ when $\alpha > 0$ and $0 < q \le 1$. -/
theorem summable_norm_sysPantographTerm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α t : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (ht : 0 ≤ t) :
    Summable (fun k : ℕ ↦ ‖sysPantographTerm A B q α lam t k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_sysPantographTerm_le A B lam hα hq0 hq1 ht)
    ((Real.hasSum_mittagLeffler hα 1 ((‖A‖ + ‖B‖) * t ^ α)).summable.mul_left ‖lam‖)

/-- Convergence of the repaired system fractional pantograph power series for all $t \ge 0$ when
$\alpha > 0$ and $0 < q \le 1$. -/
theorem summable_sysPantographSeries {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α t : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (ht : 0 ≤ t) :
    Summable (sysPantographTerm A B q α lam t) :=
  (summable_norm_sysPantographTerm A B lam hα hq0 hq1 ht).of_norm

/-- Uniform convergence of the partial sums of the repaired system fractional pantograph power
series on every compact interval $[0, T]$ when $\alpha > 0$ and $0 < q \le 1$. -/
theorem tendstoUniformlyOn_sysPantographPartialSum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (T : ℝ) :
    TendstoUniformlyOn (sysPantographPartialSum A B q α lam)
      (sysPantographSeries A B q α lam) atTop (Set.Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · let bound : ℕ → ℝ := fun m ↦
      ‖lam‖ * (((‖A‖ + ‖B‖) * T ^ α) ^ m / Real.Gamma (α * (m : ℝ) + 1))
    have hsum : Summable bound :=
      (Real.hasSum_mittagLeffler hα 1 ((‖A‖ + ‖B‖) * T ^ α)).summable.mul_left ‖lam‖
    have hb : ∀ (m : ℕ) {x : ℝ}, x ∈ Set.Icc 0 T → ‖sysPantographTerm A B q α lam x m‖ ≤ bound m :=
      fun m x hx ↦ (norm_sysPantographTerm_le A B lam hα hq0 hq1 hx.1 m).trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.rpow_nonneg hx.1 _))
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 hα.le) (by positivity)) m)
          (Real.Gamma_pos_of_pos
            (by linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) m)])).le) (norm_nonneg _))
    have htend : Tendsto (fun k : ℕ ↦ ∑' m : ℕ, bound (m + (k + 1))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun k : ℕ ↦ (∑' m : ℕ, bound m) - ∑ m ∈ Finset.range (k + 1), bound m)
          atTop (𝓝 ((∑' m : ℕ, bound m) - ∑' m : ℕ, bound m)) :=
        tendsto_const_nhds.sub (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      rw [sub_self] at hlim
      exact hlim.congr fun k ↦ by linarith [hsum.sum_add_tsum_nat_add (k + 1)]
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(tendsto_order.mp htend).2 ε hε] with k hk x hx
    have hux := summable_sysPantographSeries A B lam hα hq0 hq1 hx.1
    rw [dist_eq_norm, sysPantographSeries_def, sysPantographPartialSum_def,
      ← hux.sum_add_tsum_nat_add (k + 1), add_sub_cancel_left]
    have hsub : Summable (fun m ↦ sysPantographTerm A B q α lam x (m + (k + 1))) :=
      (hsum.comp_injective (add_left_injective (k + 1))).of_norm_bounded fun m ↦ hb _ hx
    exact (norm_tsum_le_tsum_norm hsub.norm).trans_lt
      ((hsub.norm.tsum_le_tsum (fun m ↦ hb _ hx)
        (hsum.comp_injective (add_left_injective (k + 1)))).trans_lt hk)
  · rw [Set.Icc_eq_empty_of_lt (not_le.mp hT)]; exact tendstoUniformlyOn_empty

private lemma continuousOn_mat_delay {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q t T : ℝ} (hq0 : 0 ≤ q) (ht1 : t ≤ T) (ht2 : q * t ≤ T)
    {u : ℝ → Fin n → ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) :
    ContinuousOn (fun x : ℝ ↦ A.mulVec (u x) + B.mulVec (u (q * x))) (Set.Icc 0 t) :=
  ((Matrix.mulVecLin A).toContinuousLinearMap.continuous.comp_continuousOn
    (hu.mono (Set.Icc_subset_Icc_right ht1))).add
    ((Matrix.mulVecLin B).toContinuousLinearMap.continuous.comp_continuousOn
      (hu.comp (continuous_const.mul continuous_id).continuousOn fun _ hx ↦
        ⟨mul_nonneg hq0 hx.1, (mul_le_mul_of_nonneg_left hx.2 hq0).trans ht2⟩))

private lemma riemannLiouvilleIntegral_sysPantographTerm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α t : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) (hq0 : 0 < q) (ht : 0 ≤ t) (m : ℕ) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun x ↦ A.mulVec (sysPantographTerm A B q α lam x m) +
        B.mulVec (sysPantographTerm A B q α lam (q * x) m)) t =
      sysPantographTerm A B q α lam t (m + 1) := by
  let v : Fin n → ℝ := ((A + (q ^ ((m : ℝ) * α)) • B) * sysPantographFactor A B q α m).mulVec lam
  have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ A.mulVec (sysPantographTerm A B q α lam x m) +
          B.mulVec (sysPantographTerm A B q α lam (q * x) m)) t =
      (MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x : ℝ ↦ (Real.Gamma ((m : ℝ) * α + 1))⁻¹ * x ^ ((m : ℝ) * α)) t) • v := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    ext i
    simp only [sysPantographTerm_def, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_smul,
      smul_eq_mul, Real.mul_rpow hq0.le hx.1.le]
    have hmat : v i = A.mulVec ((sysPantographFactor A B q α m).mulVec lam) i +
        q ^ ((m : ℝ) * α) * B.mulVec ((sysPantographFactor A B q α m).mulVec lam) i := by
      dsimp only [v]; rw [Matrix.add_mul, Matrix.add_mulVec, Matrix.smul_mul, Matrix.smul_mulVec]
      simp [Pi.add_apply, smul_eq_mul]
    rw [hmat]; ring
  rw [hcongr, show (fun x : ℝ ↦ (Real.Gamma ((m : ℝ) * α + 1))⁻¹ * x ^ ((m : ℝ) * α)) =
      (Real.Gamma ((m : ℝ) * α + 1))⁻¹ • (fun x : ℝ ↦ x ^ ((m : ℝ) * α)) by ext; rfl,
    MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_rpow_zero_of_nonneg hα (mul_nonneg (Nat.cast_nonneg m) hα.le) ht,
    sysPantographTerm_def, sysPantographFactor_succ]
  have hGm_ne : Real.Gamma ((m : ℝ) * α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  congr 1; rw [show (m : ℝ) * α + α = ((m + 1 : ℕ) : ℝ) * α by push_cast; ring]; field_simp [hGm_ne]

/-- **Picard Recurrence for System Pantograph Partial Sums**: for $\alpha > 0$, $q > 0$, and
$t \ge 0$, the partial sums $\phi_k(t) = \sum_{m=0}^k \frac{t^{m\alpha}}{\Gamma(m\alpha + 1)}
P_m \lambda$ satisfy $\phi_0(t) = \lambda$ and
$\phi_{k+1}(t) = \lambda + (I_{0^+}^\alpha (x \mapsto A \phi_k(x) + B \phi_k(qx)))(t)$. -/
theorem sysPantographPartialSum_eq_approx {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) (hq0 : 0 < q) :
    (∀ t : ℝ, sysPantographPartialSum A B q α lam 0 t = lam) ∧
      (∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
        sysPantographPartialSum A B q α lam (k + 1) t =
          lam + MeasureTheory.riemannLiouvilleIntegral α 0
            (fun x ↦ A.mulVec (sysPantographPartialSum A B q α lam k x) +
              B.mulVec (sysPantographPartialSum A B q α lam k (q * x))) t) := by
  refine ⟨fun t ↦ by simp [sysPantographPartialSum_def, sysPantographTerm_def], fun k {t} ht ↦ ?_⟩
  rw [sysPantographPartialSum_def, Finset.sum_range_succ',
    show sysPantographTerm A B q α lam t 0 = lam by simp [sysPantographTerm_def], add_comm]
  congr 1
  let F : ℕ → ℝ → Fin n → ℝ := fun m x ↦
    A.mulVec (sysPantographTerm A B q α lam x m) +
      B.mulVec (sysPantographTerm A B q α lam (q * x) m)
  have hsum_fn : (fun x : ℝ ↦ A.mulVec (sysPantographPartialSum A B q α lam k x) +
        B.mulVec (sysPantographPartialSum A B q α lam k (q * x))) =
      ∑ m ∈ Finset.range (k + 1), F m := by
    ext x i
    simp only [F, sysPantographPartialSum_def, Pi.add_apply, Finset.sum_apply, Matrix.mulVec,
      dotProduct, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm]; congr 1; rw [Finset.sum_comm]
  have hint_m : ∀ m : ℕ, MeasureTheory.RiemannLiouvilleIntegrable α 0 (F m) t := fun m ↦
    (continuousOn_mat_delay A B hq0.le (le_max_left _ _) (le_max_right _ _)
      ((ContinuousOn.div_const (continuousOn_id.rpow_const fun _ _ ↦
        Or.inr (mul_nonneg (Nat.cast_nonneg m) hα.le)) _).smul
        continuousOn_const)).riemannLiouvilleIntegrable hα
  have hrl_sum : ∀ s : Finset ℕ, MeasureTheory.RiemannLiouvilleIntegrable α 0 (∑ m ∈ s, F m) t ∧
      MeasureTheory.riemannLiouvilleIntegral α 0 (∑ m ∈ s, F m) t =
        ∑ m ∈ s, MeasureTheory.riemannLiouvilleIntegral α 0 (F m) t := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact ⟨(hint_m a).add ihs.1,
          (MeasureTheory.riemannLiouvilleIntegral_add (hint_m a) ihs.1).trans (by rw [ihs.2])⟩
  rw [hsum_fn, (hrl_sum _).2]
  exact Finset.sum_congr rfl fun m _ ↦
    (riemannLiouvilleIntegral_sysPantographTerm A B lam hα hq0 ht m).symm

private lemma continuousOn_sysPantographPartialSum {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ) {α : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) (T : ℝ) (k : ℕ) :
    ContinuousOn (sysPantographPartialSum A B q α lam k) (Set.Icc 0 T) := by
  have ht : ∀ m : ℕ, ContinuousOn (fun x ↦ sysPantographTerm A B q α lam x m) (Set.Icc 0 T) :=
    fun m ↦ (ContinuousOn.div_const (continuousOn_id.rpow_const fun _ _ ↦
      Or.inr (mul_nonneg (Nat.cast_nonneg m) hα.le)) _).smul continuousOn_const
  induction k with
  | zero => exact (ht 0).congr fun x _ ↦ by simp [sysPantographPartialSum_def]
  | succ k ih =>
      exact (ih.add (ht (k + 1))).congr fun x _ ↦ by
        simp [sysPantographPartialSum_def, Finset.sum_range_succ]

private lemma continuousOn_sysPantographSeries {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (T : ℝ) :
    ContinuousOn (sysPantographSeries A B q α lam) (Set.Icc 0 T) :=
  (tendstoUniformlyOn_sysPantographPartialSum A B lam hα hq0 hq1 T).continuousOn
    (Eventually.of_forall (continuousOn_sysPantographPartialSum A B q lam hα T)).frequently

/-- **Global Fractional Volterra Solution for the System Pantograph Equation**: for $\alpha > 0$,
$0 < q \le 1$, and all $t \ge 0$, the power series $y(t) = \sum_{k=0}^\infty \frac{t^{k\alpha}}
{\Gamma(k\alpha + 1)} P_k \lambda$ solves
$y(t) = \lambda + (I_{0^+}^\alpha (x \mapsto A y(x) + B y(qx)))(t)$. -/
theorem sysPantographSeries_integral_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α t : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (ht : 0 ≤ t) :
    sysPantographSeries A B q α lam t =
      lam + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ A.mulVec (sysPantographSeries A B q α lam x) +
          B.mulVec (sysPantographSeries A B q α lam (q * x))) t := by
  let φk := sysPantographPartialSum A B q α lam
  let φ := sysPantographSeries A B q α lam
  have hunif := tendstoUniformlyOn_sysPantographPartialSum A B lam hα hq0 hq1 t
  let g : ℝ → Fin n → ℝ := fun x ↦ A.mulVec (φ x) + B.mulVec (φ (q * x))
  let gk : ℕ → ℝ → Fin n → ℝ := fun k x ↦ A.mulVec (φk k x) + B.mulVec (φk k (q * x))
  have hqt : q * t ≤ t := mul_le_of_le_one_left ht hq1
  have htend_lhs : Tendsto (fun k : ℕ ↦ φk (k + 1) t) atTop (𝓝 (φ t)) :=
    (hunif.tendsto_at ⟨ht, le_rfl⟩).comp (tendsto_add_atTop_nat 1)
  have htend_rhs : Tendsto (fun k : ℕ ↦ lam + MeasureTheory.riemannLiouvilleIntegral α 0 (gk k) t)
      atTop (𝓝 (lam + MeasureTheory.riemannLiouvilleIntegral α 0 g t)) := by
    refine tendsto_const_nhds.add (tendsto_riemannLiouvilleIntegral_of_lip hα ht
      (by positivity : 0 ≤ ‖A‖ + ‖B‖)
      (continuousOn_mat_delay A B hq0.le le_rfl hqt
        (continuousOn_sysPantographSeries A B lam hα hq0 hq1 t))
      (fun k ↦ continuousOn_mat_delay A B hq0.le le_rfl hqt
        (continuousOn_sysPantographPartialSum A B q lam hα t k)) fun ε hε ↦ ?_)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with k hk x hx
    have hxI : x ∈ Set.Icc 0 t := ⟨hx.1.le, hx.2.le⟩
    have hd1 : ‖φk k x - φ x‖ ≤ ε := by rw [← dist_eq_norm, dist_comm]; exact (hk x hxI).le
    have hd2 : ‖φk k (q * x) - φ (q * x)‖ ≤ ε := by
      rw [← dist_eq_norm, dist_comm]
      exact (hk (q * x) (mul_mem_Icc_zero_interval hq0.le hq1 hxI)).le
    rw [show gk k x - g x = A.mulVec (φk k x - φ x) + B.mulVec (φk k (q * x) - φ (q * x)) by
      dsimp only [gk, g]; rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; abel]
    exact (norm_add_le _ _).trans ((add_le_add (Matrix.linfty_opNorm_mulVec _ _)
      (Matrix.linfty_opNorm_mulVec _ _)).trans (by nlinarith [norm_nonneg A, norm_nonneg B]))
  rw [show (fun k : ℕ ↦ φk (k + 1) t) =
      fun k : ℕ ↦ lam + MeasureTheory.riemannLiouvilleIntegral α 0 (gk k) t from
    funext fun k ↦ (sysPantographPartialSum_eq_approx A B lam hα hq0).2 k ht] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- **Regularized Caputo Differential System Satisfaction for the System Pantograph Series**:
for $0 < \alpha < 1$, $0 < q \le 1$, and $t > 0$, the matrix power series $y(t)$ satisfies the
componentwise regularized Caputo system
$({}^R D_{0^+}^\alpha (y_i - \lambda_i))(t) = (A y(t) + B y(qt))_i$. -/
theorem sysPantographSeries_riemannLiouvilleDeriv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q α t : ℝ} (lam : Fin n → ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ht : 0 < t) (i : Fin n) :
    MeasureTheory.riemannLiouvilleDeriv α 0
      (fun s ↦ sysPantographSeries A B q α lam s i - lam i) t =
      (A.mulVec (sysPantographSeries A B q α lam t) +
        B.mulVec (sysPantographSeries A B q α lam (q * t))) i := by
  let φ := sysPantographSeries A B q α lam
  let T : ℝ := t + 1; let q' : ℝ := if q < 1 then q else 1 / 2
  let f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun _ u v ↦ A.mulVec u + B.mulVec (if q < 1 then v else u)
  have hq'0 : 0 < q' := by dsimp only [q']; split_ifs <;> linarith
  have hq'1 : q' < 1 := by dsimp only [q']; split_ifs <;> linarith
  have hf_eq : ∀ x : ℝ, f x (φ x) (φ (q' * x)) = A.mulVec (φ x) + B.mulVec (φ (q * x)) := fun x ↦ by
    dsimp only [f, q']; split_ifs with h
    · rfl
    · rw [le_antisymm hq1 (not_lt.mp h), one_mul]
  have hφ_cont := continuousOn_sysPantographSeries A B lam hα0 hq0 hq1 T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ_cont.sub continuousOn_const)
  have hφR : ∀ s ∈ Set.Icc 0 T, (s, φ s, φ (q' * s)) ∈ sysPropDelayRect T (fun _ ↦ C) lam :=
    fun s hs ↦ ⟨(abs_of_nonneg hs.1).trans_le hs.2,
      fun j ↦ (norm_le_pi_norm (φ s - lam) j).trans (hC s hs),
      fun j ↦ (norm_le_pi_norm (φ (q' * s) - lam) j).trans
        (hC (q' * s) (mul_mem_Icc_zero_interval hq'0.le hq'1.le hs))⟩
  have hf_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (sysPropDelayRect T (fun _ ↦ C) lam) :=
    ((Matrix.mulVecLin A).toContinuousLinearMap.continuous.comp
      (continuous_fst.comp continuous_snd)).continuousOn.add (by
      split_ifs
      · exact ((Matrix.mulVecLin B).toContinuousLinearMap.continuous.comp
          (continuous_snd.comp continuous_snd)).continuousOn
      · exact ((Matrix.mulVecLin B).toContinuousLinearMap.continuous.comp
          (continuous_fst.comp continuous_snd)).continuousOn)
  have hφ_int : IsSysFracPropDelayIntegralSolOn (fun _ ↦ α) f q' lam (Set.Icc 0 T) φ := by
    refine ⟨⟨le_rfl, by linarith⟩, hφ_cont, fun s hs j ↦ ?_⟩
    have hrl_int : MeasureTheory.RiemannLiouvilleIntegrable α 0
        (fun x ↦ A.mulVec (φ x) + B.mulVec (φ (q * x))) s :=
      (continuousOn_mat_delay A B hq0.le hs.2 ((mul_le_of_le_one_left hs.1 hq1).trans hs.2)
        hφ_cont).riemannLiouvilleIntegrable hα0
    have heq : φ s j = lam j + (MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ A.mulVec (φ x) + B.mulVec (φ (q * x))) s) j :=
      congrFun (sysPantographSeries_integral_eq A B lam hα0 hq0 hq1 hs.1) j
    rw [heq, MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    congr 1
    simpa only [ContinuousLinearMap.proj_apply, Pi.smul_apply, hf_eq] using
      ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm hrl_int).symm
  have hderiv := isSysFracPropDelayIntegralSolOn_riemannLiouvilleDeriv
    (fun _ ↦ ⟨hα0, hα1⟩) hq'0 hq'1 hf_cont hφR hφ_int t ⟨ht, by linarith⟩ i
  rwa [hf_eq t] at hderiv

end Pantograph

/-! ### Subsection 8.2: System of Fractional-Order Ambartsumian Equations -/

/-- Matrix product $\prod_{j=1}^k (-I + B q^{-(k-j)\alpha})$ with $B = q^{-1} I$ for the system
of fractional-order Ambartsumian equations, defined recursively by $Q_0 = I$ and
$Q_{m+1} = (-I + q^{-m\alpha} (q^{-1} I)) Q_m$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysAmbartsumianFactor (n : ℕ) (q α : ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | m + 1 =>
      (-(1 : Matrix (Fin n) (Fin n) ℝ) +
        (q ^ (-((m : ℝ) * α))) • ((1 / q) • (1 : Matrix (Fin n) (Fin n) ℝ))) *
        sysAmbartsumianFactor n q α m

/-- Base case $Q_0 = I$ of `sysAmbartsumianFactor`. -/
@[simp, grind =] theorem sysAmbartsumianFactor_zero (n : ℕ) (q α : ℝ) :
    sysAmbartsumianFactor n q α 0 = 1 := rfl

/-- Recursive step of `sysAmbartsumianFactor`. -/
theorem sysAmbartsumianFactor_succ (n : ℕ) (q α : ℝ) (m : ℕ) :
    sysAmbartsumianFactor n q α (m + 1) =
      (-(1 : Matrix (Fin n) (Fin n) ℝ) +
        (q ^ (-((m : ℝ) * α))) • ((1 / q) • (1 : Matrix (Fin n) (Fin n) ℝ))) *
        sysAmbartsumianFactor n q α m := rfl

/-- $k$-th term of the system fractional Ambartsumian power series. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysAmbartsumianTerm {n : ℕ} (q α : ℝ) (lam : Fin n → ℝ) (t : ℝ) (k : ℕ) :
    Fin n → ℝ :=
  (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) •
    (sysAmbartsumianFactor n q α k).mulVec lam

/-- Definitional unfolding of `sysAmbartsumianTerm`. -/
lemma sysAmbartsumianTerm_def {n : ℕ} (q α : ℝ) (lam : Fin n → ℝ) (t : ℝ) (k : ℕ) :
    sysAmbartsumianTerm q α lam t k =
      (t ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) •
        (sysAmbartsumianFactor n q α k).mulVec lam := rfl

/-- $k$-th partial sum of the system fractional Ambartsumian power series. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysAmbartsumianPartialSum {n : ℕ} (q α : ℝ) (lam : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    Fin n → ℝ :=
  ∑ m ∈ Finset.range (k + 1), sysAmbartsumianTerm q α lam t m

/-- Definitional unfolding of `sysAmbartsumianPartialSum`. -/
lemma sysAmbartsumianPartialSum_def {n : ℕ} (q α : ℝ) (lam : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    sysAmbartsumianPartialSum q α lam k t =
      ∑ m ∈ Finset.range (k + 1), sysAmbartsumianTerm q α lam t m := rfl

/-- Infinite power series for the system fractional Ambartsumian equation. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sysAmbartsumianSeries {n : ℕ} (q α : ℝ) (lam : Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  ∑' k : ℕ, sysAmbartsumianTerm q α lam t k

/-- Definitional unfolding of `sysAmbartsumianSeries`. -/
lemma sysAmbartsumianSeries_def {n : ℕ} (q α : ℝ) (lam : Fin n → ℝ) (t : ℝ) :
    sysAmbartsumianSeries q α lam t = ∑' k : ℕ, sysAmbartsumianTerm q α lam t k := rfl

/-- Origin evaluation $y(0) = \lambda$ for the system fractional Ambartsumian power series when
$\alpha > 0$. -/
theorem sysAmbartsumianSeries_zero {n : ℕ} {q α : ℝ} (lam : Fin n → ℝ) (hα : 0 < α) :
    sysAmbartsumianSeries q α lam 0 = lam := by
  rw [sysAmbartsumianSeries_def, tsum_eq_single 0]
  · simp [sysAmbartsumianTerm_def]
  · intro k hk
    have hpos : (0 : ℝ) < (k : ℝ) * α := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hα
    simp [sysAmbartsumianTerm_def, Real.zero_rpow hpos.ne']

/-- Reduction of the Ambartsumian matrix factor with delay $q > 0$ to the pantograph matrix factor
with delay $1 / q$, $A = -I$, and $B = q^{-1} I$. -/
theorem sysAmbartsumianFactor_eq_pantograph (n : ℕ) {q : ℝ} (hq : 0 < q) (α : ℝ) (k : ℕ) :
    sysAmbartsumianFactor n q α k = sysPantographFactor (-1) ((1 / q) • 1) (1 / q) α k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [sysAmbartsumianFactor_succ, sysPantographFactor_succ, ih,
        one_div, Real.inv_rpow hq.le, Real.rpow_neg hq.le]

private lemma sysAmbartsumianTerm_eq_pantograph {n : ℕ} {q : ℝ} (hq : 0 < q) (α : ℝ)
    (lam : Fin n → ℝ) (t : ℝ) (k : ℕ) :
    sysAmbartsumianTerm q α lam t k = sysPantographTerm (-1) ((1 / q) • 1) (1 / q) α lam t k := by
  rw [sysAmbartsumianTerm_def, sysPantographTerm_def, sysAmbartsumianFactor_eq_pantograph n hq α k]

private lemma sysAmbartsumianPartialSum_eq_pantograph {n : ℕ} {q : ℝ} (hq : 0 < q) (α : ℝ)
    (lam : Fin n → ℝ) : sysAmbartsumianPartialSum q α lam =
      sysPantographPartialSum (-1) ((1 / q) • 1) (1 / q) α lam :=
  funext fun _ ↦ funext fun _ ↦ by
    simp only [sysAmbartsumianPartialSum_def, sysPantographPartialSum_def,
      sysAmbartsumianTerm_eq_pantograph hq]

private lemma sysAmbartsumianSeries_eq_pantograph {n : ℕ} {q : ℝ} (hq : 0 < q) (α : ℝ)
    (lam : Fin n → ℝ) : sysAmbartsumianSeries q α lam =
      sysPantographSeries (-1) ((1 / q) • 1) (1 / q) α lam :=
  funext fun _ ↦ by
    simp only [sysAmbartsumianSeries_def, sysPantographSeries_def,
      sysAmbartsumianTerm_eq_pantograph hq]

/-- Absolute summability of the system fractional Ambartsumian power series for all $t \ge 0$
when $\alpha > 0$ and $q > 1$. -/
theorem summable_norm_sysAmbartsumianTerm {n : ℕ} {q α t : ℝ} (lam : Fin n → ℝ)
    (hα : 0 < α) (hq : 1 < q) (ht : 0 ≤ t) :
    Summable (fun k : ℕ ↦ ‖sysAmbartsumianTerm q α lam t k‖) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  simp_rw [sysAmbartsumianTerm_eq_pantograph hq0]
  exact summable_norm_sysPantographTerm (-1) ((1 / q) • 1) lam hα
    (one_div_pos.mpr hq0) ((div_le_one hq0).mpr hq.le) ht

/-- Convergence of the system fractional Ambartsumian power series for all $t \ge 0$ when
$\alpha > 0$ and $q > 1$. -/
theorem summable_sysAmbartsumianSeries {n : ℕ} {q α t : ℝ} (lam : Fin n → ℝ)
    (hα : 0 < α) (hq : 1 < q) (ht : 0 ≤ t) :
    Summable (sysAmbartsumianTerm q α lam t) :=
  (summable_norm_sysAmbartsumianTerm lam hα hq ht).of_norm

/-- Uniform convergence of the partial sums of the system fractional Ambartsumian power series
on every compact interval $[0, T]$ when $\alpha > 0$ and $q > 1$. -/
theorem tendstoUniformlyOn_sysAmbartsumianPartialSum {n : ℕ} {q α : ℝ} (lam : Fin n → ℝ)
    (hα : 0 < α) (hq : 1 < q) (T : ℝ) :
    TendstoUniformlyOn (sysAmbartsumianPartialSum q α lam)
      (sysAmbartsumianSeries q α lam) atTop (Set.Icc 0 T) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [sysAmbartsumianPartialSum_eq_pantograph hq0, sysAmbartsumianSeries_eq_pantograph hq0]
  exact tendstoUniformlyOn_sysPantographPartialSum (-1) ((1 / q) • 1) lam hα
    (one_div_pos.mpr hq0) ((div_le_one hq0).mpr hq.le) T

/-- **Picard Recurrence for System Ambartsumian Partial Sums**: for $\alpha > 0$, $q > 1$, and
$t \ge 0$, the partial sums $\phi_k$ satisfy $\phi_0(t) = \lambda$ and
$\phi_{k+1}(t) = \lambda + (I_{0^+}^\alpha (x \mapsto -\phi_k(x) + (q^{-1} I)\phi_k(x / q)))(t)$. -/
theorem sysAmbartsumianPartialSum_eq_approx {n : ℕ} {q α : ℝ} (lam : Fin n → ℝ)
    (hα : 0 < α) (hq : 1 < q) :
    (∀ t : ℝ, sysAmbartsumianPartialSum q α lam 0 t = lam) ∧
      (∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
        sysAmbartsumianPartialSum q α lam (k + 1) t =
          lam + MeasureTheory.riemannLiouvilleIntegral α 0
            (fun x ↦ -(sysAmbartsumianPartialSum q α lam k x) +
              ((1 / q) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec
                (sysAmbartsumianPartialSum q α lam k (x / q))) t) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [sysAmbartsumianPartialSum_eq_pantograph hq0]
  obtain ⟨h0, hsucc⟩ := sysPantographPartialSum_eq_approx (-1) ((1 / q) • 1) lam hα
    (one_div_pos.mpr hq0)
  refine ⟨h0, fun k {t} ht ↦ ?_⟩
  rw [hsucc k ht]; congr 1
  refine MeasureTheory.riemannLiouvilleIntegral_congr fun x _ ↦ ?_
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, div_mul_eq_mul_div, one_mul]

/-- **Global Fractional Volterra Solution for the System Ambartsumian Equation**: for $\alpha > 0$,
$q > 1$, and all $t \ge 0$, the power series $y(t)$ solves
$y(t) = \lambda + (I_{0^+}^\alpha (x \mapsto -y(x) + (q^{-1} I) y(x / q)))(t)$. -/
theorem sysAmbartsumianSeries_integral_eq {n : ℕ} {q α t : ℝ} (lam : Fin n → ℝ)
    (hα : 0 < α) (hq : 1 < q) (ht : 0 ≤ t) :
    sysAmbartsumianSeries q α lam t =
      lam + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun x ↦ -(sysAmbartsumianSeries q α lam x) +
          ((1 / q) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec
            (sysAmbartsumianSeries q α lam (x / q))) t := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [sysAmbartsumianSeries_eq_pantograph hq0,
    sysPantographSeries_integral_eq (-1) ((1 / q) • 1) lam hα
      (one_div_pos.mpr hq0) ((div_le_one hq0).mpr hq.le) ht]
  congr 1; refine MeasureTheory.riemannLiouvilleIntegral_congr fun x _ ↦ ?_
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, div_mul_eq_mul_div, one_mul]

/-- **Regularized Caputo Differential System Satisfaction for the System Ambartsumian Series**:
for $0 < \alpha < 1$, $q > 1$, and $t > 0$, the matrix power series $y(t)$ satisfies
$({}^R D_{0^+}^\alpha (y_i - \lambda_i))(t) = (-y(t) + (q^{-1} I) y(t / q))_i$. -/
theorem sysAmbartsumianSeries_riemannLiouvilleDeriv {n : ℕ} {q α t : ℝ} (lam : Fin n → ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 < q) (ht : 0 < t) (i : Fin n) :
    MeasureTheory.riemannLiouvilleDeriv α 0
      (fun s ↦ sysAmbartsumianSeries q α lam s i - lam i) t =
      (-(sysAmbartsumianSeries q α lam t) +
        ((1 / q) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec
          (sysAmbartsumianSeries q α lam (t / q))) i := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [sysAmbartsumianSeries_eq_pantograph hq0]
  have h := sysPantographSeries_riemannLiouvilleDeriv (-1) ((1 / q) • 1) lam hα0 hα1
    (one_div_pos.mpr hq0) ((div_le_one hq0).mpr hq.le) ht i
  rwa [Matrix.neg_mulVec, Matrix.one_mulVec, div_mul_eq_mul_div, one_mul] at h

/-! ### Section 9: Illustrative Example 1 -/

/-- Right-hand side $f(t, u, v) = 1 - 2 v^2$ of the nonlinear proportional-delay initial value
problem $y'(t) = 1 - 2 y(t / 2)^2$, $y(0) = 0$. -/
@[expose, nolint defsWithUnderscore]
def example1RHS : ℝ → ℝ → ℝ → ℝ := fun _ _ v ↦ 1 - 2 * v ^ 2

/-- Definitional unfolding of `example1RHS`. -/
lemma example1RHS_def (t u v : ℝ) : example1RHS t u v = 1 - 2 * v ^ 2 := rfl

/-- Exact solution $y(t) = \sin t$ of $y'(t) = 1 - 2 y(t / 2)^2$, $y(0) = 0$ on $\mathbb{R}$. -/
theorem example1_exact_sin : IsPropDelayIVPSolOn example1RHS (1 / 2) 0 Set.univ Real.sin := by
  refine ⟨Set.mem_univ 0, Real.sin_zero, Real.continuous_sin.continuousOn, fun t _ ↦ ?_⟩
  rw [example1RHS_def, ← show Real.cos t = 1 - 2 * (Real.sin ((1 / 2) * t)) ^ 2 by
    conv_lhs => rw [show t = 2 * ((1 / 2) * t) by ring, Real.cos_two_mul, Real.cos_sq']
    ring]
  exact (Real.hasDerivAt_sin t).hasDerivWithinAt

/-- Zeroth successive approximation $\phi_0(t) = 0$ for $y'(t) = 1 - 2 y(t / 2)^2$, $y(0) = 0$. -/
theorem example1_approx_zero (t : ℝ) : propDelayApprox example1RHS (1 / 2) 0 0 t = 0 := rfl

/-- First successive approximation $\phi_1(t) = t$ for $y'(t) = 1 - 2 y(t / 2)^2$, $y(0) = 0$. -/
theorem example1_approx_one (t : ℝ) : propDelayApprox example1RHS (1 / 2) 0 1 t = t := by
  rw [propDelayApprox_succ, show (fun x : ℝ ↦ example1RHS x
      (propDelayApprox example1RHS (1 / 2) 0 0 x)
      (propDelayApprox example1RHS (1 / 2) 0 0 ((1 / 2) * x))) = fun _ ↦ (1 : ℝ) by
    ext x; simp [example1RHS_def],
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, zero_add]

/-- Second successive approximation $\phi_2(t) = t - \frac{t^3}{6}$ for
$y'(t) = 1 - 2 y(t / 2)^2$, $y(0) = 0$. -/
theorem example1_approx_two (t : ℝ) :
    propDelayApprox example1RHS (1 / 2) 0 2 t = t - t ^ 3 / 6 := by
  rw [propDelayApprox_succ, zero_add]
  have hf : ∀ x, HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (example1RHS x
      (propDelayApprox example1RHS (1 / 2) 0 1 x)
      (propDelayApprox example1RHS (1 / 2) 0 1 ((1 / 2) * x))) x := fun x ↦
    ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const (6 : ℝ))).congr_deriv
      (by simp only [example1RHS_def, example1_approx_one]; norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
    (Continuous.intervalIntegrable (by simp only [example1RHS_def, example1_approx_one]; fun_prop)
      0 t)]
  ring

/-- Third successive approximation $\phi_3(t) = t - \frac{t^3}{6} + \frac{t^5}{120} -
\frac{t^7}{8064}$ for $y'(t) = 1 - 2 y(t / 2)^2$, $y(0) = 0$. -/
theorem example1_approx_three (t : ℝ) :
    propDelayApprox example1RHS (1 / 2) 0 3 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 8064 := by
  rw [propDelayApprox_succ, zero_add]
  have hf : ∀ x, HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 8064)
      (example1RHS x (propDelayApprox example1RHS (1 / 2) 0 2 x)
        (propDelayApprox example1RHS (1 / 2) 0 2 ((1 / 2) * x))) x := fun x ↦
    ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const (6 : ℝ))).add
      ((hasDerivAt_pow 5 x).div_const (120 : ℝ))).sub
      ((hasDerivAt_pow 7 x).div_const (8064 : ℝ))).congr_deriv
      (by simp only [example1RHS_def, example1_approx_two]; norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
    (Continuous.intervalIntegrable (by simp only [example1RHS_def, example1_approx_two]; fun_prop)
      0 t)]
  ring

/-- Fourth successive approximation
$\phi_4(t) = t - \frac{t^3}{6} + \frac{t^5}{120} - \frac{t^7}{5040} + \frac{61 t^9}{23224320} -
\frac{67 t^{11}}{3406233600} + \frac{t^{13}}{12881756160} - \frac{t^{15}}{7990652436480}$
for $y'(t) = 1 - 2 y(t / 2)^2$, $y(0) = 0$. -/
theorem example1_approx_four (t : ℝ) :
    propDelayApprox example1RHS (1 / 2) 0 4 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + 61 * t ^ 9 / 23224320 -
        67 * t ^ 11 / 3406233600 + t ^ 13 / 12881756160 - t ^ 15 / 7990652436480 := by
  rw [propDelayApprox_succ, zero_add]
  have hf : ∀ x, HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 +
      61 * s ^ 9 / 23224320 - 67 * s ^ 11 / 3406233600 +
      s ^ 13 / 12881756160 - s ^ 15 / 7990652436480)
      (example1RHS x (propDelayApprox example1RHS (1 / 2) 0 3 x)
        (propDelayApprox example1RHS (1 / 2) 0 3 ((1 / 2) * x))) x := fun x ↦
    ((((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const (6 : ℝ))).add
      ((hasDerivAt_pow 5 x).div_const (120 : ℝ))).sub
      ((hasDerivAt_pow 7 x).div_const (5040 : ℝ))).add
      (((hasDerivAt_pow 9 x).const_mul (61 : ℝ)).div_const (23224320 : ℝ))).sub
      (((hasDerivAt_pow 11 x).const_mul (67 : ℝ)).div_const (3406233600 : ℝ))).add
      ((hasDerivAt_pow 13 x).div_const (12881756160 : ℝ))).sub
      ((hasDerivAt_pow 15 x).div_const (7990652436480 : ℝ))).congr_deriv
      (by simp only [example1RHS_def, example1_approx_three]; norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x)
    (Continuous.intervalIntegrable (by simp only [example1RHS_def, example1_approx_three]; fun_prop)
      0 t)]
  ring

end Papers.arxiv_2303_09543
