module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomi Tanabe, Nawapan Wattanawanichkul, "An
   Alternative Approach to Computing $\beta(2k+1)$", arXiv:2309.13134,
   https://arxiv.org/abs/2309.13134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_13134.DirichletBeta
public import Papers.arxiv_2309_13134.EulerProperties
public import Papers.arxiv_2309_13134.SmoothQuotient

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Integral Representation of $\beta(2k)$ via Euler Polynomials

This module formalizes Section 4 and the repaired Theorem 3 of Tanabe and Wattanawanichkul
(`arXiv:2309.13134v1`), deriving the integral representation of the Dirichlet $\beta$-function at
every positive even integer $2k$ ($1 \le k$):
$$\beta(2k) = \frac{(-1)^k \pi^{2k}}{2 (2k - 1)!}
  \int_0^{1/2} E_{2k - 1}(t) (\cos(\pi t))^{-1}\,\mathrm{d}t.$$

## Main declarations

- `auxIntegralJ`, `auxIntegralJ_zero`, `auxIntegralJ_succ`, `auxIntegralJ_eq`: the auxiliary
  integral $J(k, m) = \int_0^{1/2} E_{2k+1}(t) \cos((2m+1)\pi t)\,\mathrm{d}t$, its recurrence,
  and its closed form $\frac{(-1)^{k+1} (2k+1)!}{((2m+1)\pi)^{2k+2}}$
- `hasSum_auxIntegralJ`, `tendsto_sum_auxIntegralJ`: series and partial-sum convergence
  $\sum_{m=0}^N (-1)^m J(k - 1, m) \to \frac{(-1)^k (2k-1)!}{\pi^{2k}} \beta_{\mathbb{R}}(2k)$
  for $1 \le k$
- `intervalIntegrable_eulerFun_mul_cos_inv`, `sum_auxIntegralJ_eq_integral_add`,
  `tendsto_integral_eulerFun_mul_cos_inv`: telescoping cosine sum and Riemann–Lebesgue
  evaluation $\sum_{m=0}^N (-1)^m J(k - 1, m) \to
  \frac{1}{2} \int_0^{1/2} E_{2k-1}(t) (\cos(\pi t))^{-1}\,\mathrm{d}t$
- `dirichletBetaReal_two_mul`, `dirichletBeta_two_mul`: repaired Theorem 3 for $\beta(2k)$
  ($1 \le k$) with the true sign factor $(-1)^k$

## Source correspondence

- `main.tex`, Section 4, Eq., Eq., Eq., Eq.: `auxIntegralJ`, `auxIntegralJ_zero`,
  `auxIntegralJ_succ`,
  `auxIntegralJ_eq`, `hasSum_auxIntegralJ`, `tendsto_sum_auxIntegralJ`
- `main.tex`, Section 4, Eq., Eq., Eq.:
  `intervalIntegrable_eulerFun_mul_cos_inv`, `sum_auxIntegralJ_eq_integral_add`,
  `tendsto_integral_eulerFun_mul_cos_inv`
- `main.tex`, Section 1, Theorem 3 (`\label{thm:beta_even}`, Eq.
  `\label{eq:thm_beta_even}`): `dirichletBetaReal_two_mul`, `dirichletBeta_two_mul`
-/

@[expose] public section

namespace Papers.arxiv_2309_13134

open Complex Filter Finset MeasureTheory Set Topology
open scoped Interval Real

private lemma cos_odd_pi_div_two_even (m : ℕ) :
    Real.cos ((2 * m + 1) * Real.pi * (1 / 2)) = 0 := by
  have harg : (2 * (m : ℝ) + 1) * Real.pi * (1 / 2) = (m : ℝ) * Real.pi + Real.pi / 2 := by
    ring
  rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
  ring

private lemma integral_mul_sin_eq_even {F F' : ℝ → ℝ}
    (hF : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt F (F' t) t)
    (hF' : IntervalIntegrable F' volume 0 (1 / 2)) {c : ℝ} (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..(1 / 2), F t * Real.sin (c * t)) =
      (F 0 - F (1 / 2) * Real.cos (c * (1 / 2))) / c +
        (∫ t in (0 : ℝ)..(1 / 2), F' t * Real.cos (c * t)) / c := by
  have hv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ -Real.cos (c * t) / c) (Real.sin (c * t)) t := by
    intro t _
    refine (((hasDerivAt_id t).const_mul c).cos.neg.div_const c).congr_deriv ?_
    simp only [id_eq]
    field_simp [hc]
  have hv' : IntervalIntegrable (fun t : ℝ ↦ Real.sin (c * t)) volume 0 (1 / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (c * t)).intervalIntegrable 0 (1 / 2)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hv hF' hv'
  simp only [mul_zero, Real.cos_zero] at parts
  have hint : (∫ t in (0 : ℝ)..(1 / 2), F' t * (-Real.cos (c * t) / c)) =
      -(∫ t in (0 : ℝ)..(1 / 2), F' t * Real.cos (c * t)) / c := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [parts, hint]
  field_simp [hc]
  ring

private lemma integral_mul_cos_eq_even {F F' : ℝ → ℝ}
    (hF : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt F (F' t) t)
    (hF' : IntervalIntegrable F' volume 0 (1 / 2)) {c : ℝ} (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..(1 / 2), F t * Real.cos (c * t)) =
      (F (1 / 2) * Real.sin (c * (1 / 2))) / c -
        (∫ t in (0 : ℝ)..(1 / 2), F' t * Real.sin (c * t)) / c := by
  have hv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) / c) (Real.cos (c * t)) t := by
    intro t _
    refine (((hasDerivAt_id t).const_mul c).sin.div_const c).congr_deriv ?_
    simp only [id_eq]
    field_simp [hc]
  have hv' : IntervalIntegrable (fun t : ℝ ↦ Real.cos (c * t)) volume 0 (1 / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (c * t)).intervalIntegrable 0 (1 / 2)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hv hF' hv'
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero] at parts
  have hint : (∫ t in (0 : ℝ)..(1 / 2), F' t * (Real.sin (c * t) / c)) =
      (∫ t in (0 : ℝ)..(1 / 2), F' t * Real.sin (c * t)) / c := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [parts, hint]
  ring

/-- Auxiliary integral $J(k, m) = \int_0^{1/2} E_{2k+1}(t) \cos((2m+1)\pi t)\,\mathrm{d}t$ for
nonnegative integers $k, m \in \mathbb{N}$. -/
noncomputable def auxIntegralJ (k m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k + 1) t * Real.cos ((2 * m + 1) * Real.pi * t)

/-- Definitional formula for `auxIntegralJ`. -/
theorem auxIntegralJ_def (k m : ℕ) :
    auxIntegralJ k m =
      ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k + 1) t * Real.cos ((2 * m + 1) * Real.pi * t) :=
  rfl

/-- Base value $J(0, m) = -\frac{1}{((2m + 1)\pi)^2}$ for all $m \in \mathbb{N}$. -/
@[simp]
theorem auxIntegralJ_zero (m : ℕ) :
    auxIntegralJ 0 m = -1 / ((2 * m + 1) * Real.pi) ^ 2 := by
  rw [auxIntegralJ_def]
  simp only [mul_zero, zero_add]
  set c : ℝ := (2 * m + 1) * Real.pi
  have hc : c ≠ 0 := by positivity
  have hF : ∀ t ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (eulerFun 1) ((fun _ : ℝ ↦ (1 : ℝ)) t) t := by
    intro t _
    simpa using hasDerivAt_eulerFun_succ 0 t
  have hF' : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (1 / 2) :=
    intervalIntegrable_const
  have step1 := integral_mul_cos_eq_even hF hF' hc
  rw [eulerFun_two_mul_add_one_half 0, zero_mul, zero_div, zero_sub] at step1
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ -Real.cos (c * t) / c) (1 * Real.sin (c * t)) t := by
    intro t _
    refine (((hasDerivAt_id t).const_mul c).cos.neg.div_const c).congr_deriv ?_
    simp only [id_eq]
    field_simp [hc]
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 * Real.sin (c * t)) volume 0 (1 / 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 * Real.sin (c * t)).intervalIntegrable 0 (1 / 2)
  rw [step1, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    cos_odd_pi_div_two_even m, mul_zero, Real.cos_zero]
  field_simp [hc]
  ring

/-- Recurrence relation $J(k + 1, m) = -\frac{(2k + 3)(2k + 2)}{((2m + 1)\pi)^2} J(k, m)$
obtained by integrating by parts twice. -/
theorem auxIntegralJ_succ (k m : ℕ) :
    auxIntegralJ (k + 1) m =
      -((2 * k + 3 : ℝ) * (2 * k + 2 : ℝ)) / (((2 * m + 1) * Real.pi) ^ 2) *
        auxIntegralJ k m := by
  rw [auxIntegralJ_def (k + 1) m, auxIntegralJ_def k m]
  set c : ℝ := (2 * m + 1) * Real.pi
  have hc : c ≠ 0 := by positivity
  have hF1 : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (eulerFun (2 * (k + 1) + 1))
        (((2 * (k + 1) + 1 : ℕ) : ℝ) * eulerFun (2 * k + 2) t) t := by
    intro t _
    simpa [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega] using
      hasDerivAt_eulerFun_succ (2 * k + 2) t
  have hF1' : IntervalIntegrable
      (fun t : ℝ ↦ ((2 * (k + 1) + 1 : ℕ) : ℝ) * eulerFun (2 * k + 2) t) volume 0 (1 / 2) :=
    (continuous_const.mul (continuous_eulerFun (2 * k + 2))).intervalIntegrable 0 (1 / 2)
  have step1 := integral_mul_cos_eq_even hF1 hF1' hc
  rw [eulerFun_two_mul_add_one_half (k + 1), zero_mul, zero_div, zero_sub] at step1
  have hF2 : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (eulerFun (2 * k + 2))
        (((2 * k + 2 : ℕ) : ℝ) * eulerFun (2 * k + 1) t) t := by
    intro t _
    simpa [show 2 * k + 2 = (2 * k + 1) + 1 by omega] using
      hasDerivAt_eulerFun_succ (2 * k + 1) t
  have hF2' : IntervalIntegrable
      (fun t : ℝ ↦ ((2 * k + 2 : ℕ) : ℝ) * eulerFun (2 * k + 1) t) volume 0 (1 / 2) :=
    (continuous_const.mul (continuous_eulerFun (2 * k + 1))).intervalIntegrable 0 (1 / 2)
  have step2 := integral_mul_sin_eq_even hF2 hF2' hc
  have h0 : eulerFun (2 * k + 2) 0 = 0 := by
    simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using
      eulerFun_two_mul_zero (by omega : 1 ≤ k + 1)
  have hcos : Real.cos (c * (1 / 2)) = 0 := cos_odd_pi_div_two_even m
  rw [h0, hcos, mul_zero, sub_zero, zero_div, zero_add] at step2
  have hint1 :
      (∫ t in (0 : ℝ)..(1 / 2),
        ((2 * (k + 1) + 1 : ℕ) : ℝ) * eulerFun (2 * k + 2) t * Real.sin (c * t)) =
      ((2 * (k + 1) + 1 : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k + 2) t * Real.sin (c * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hint2 :
      (∫ t in (0 : ℝ)..(1 / 2),
        ((2 * k + 2 : ℕ) : ℝ) * eulerFun (2 * k + 1) t * Real.cos (c * t)) =
      ((2 * k + 2 : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k + 1) t * Real.cos (c * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [step1, hint1, step2, hint2]
  push_cast
  field_simp [hc]
  ring

/-- Closed-form evaluation $J(k, m) = \frac{(-1)^{k + 1} (2k + 1)!}{((2m + 1)\pi)^{2k + 2}}$ for
all $k, m \in \mathbb{N}$. -/
theorem auxIntegralJ_eq (k m : ℕ) :
    auxIntegralJ k m =
      (-1 : ℝ) ^ (k + 1) * ((2 * k + 1).factorial : ℝ) /
        ((2 * m + 1) * Real.pi) ^ (2 * k + 2) := by
  induction k with
  | zero =>
    simp [auxIntegralJ_zero]
  | succ k ih =>
    rw [auxIntegralJ_succ, ih]
    have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
        ((2 * k + 3 : ℝ) * (2 * k + 2 : ℝ)) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hc : ((2 * (m : ℝ) + 1) * Real.pi) ≠ 0 := by positivity
    rw [hfac, pow_succ' (-1 : ℝ) (k + 1),
      show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega,
      pow_add ((2 * (m : ℝ) + 1) * Real.pi) (2 * k + 2) 2]
    field_simp [hc]

/-- Unconditional infinite series relation
$\sum_{m=0}^\infty (-1)^m J(k - 1, m) = \frac{(-1)^k (2k - 1)!}{\pi^{2k}} \beta_{\mathbb{R}}(2k)$
for all $1 \le k$. -/
theorem hasSum_auxIntegralJ {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * auxIntegralJ (k - 1) m)
      ((-1 : ℝ) ^ k * ((2 * k - 1).factorial : ℝ) / Real.pi ^ (2 * k) *
        dirichletBetaReal (2 * k)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsub1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  have hs : (1 : ℝ) < 2 * ((k' + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < 2 * (k' + 1))
  have hsum := (hasSum_dirichletBetaReal hs).mul_left
    ((-1 : ℝ) ^ (k' + 1) * ((2 * k' + 1).factorial : ℝ) / Real.pi ^ (2 * (k' + 1)))
  rw [hsub1]
  refine hsum.congr_fun fun m ↦ ?_
  have hcast : ((2 * (k' + 1) : ℕ) : ℝ) = 2 * ((k' + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [Nat.succ_sub_one, auxIntegralJ_eq k' m, mul_pow, ← hcast, Real.rpow_natCast]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpi, hm]
  ring

/-- Partial-sum convergence relating $\sum_{m=0}^N (-1)^m J(k - 1, m)$ to
$\beta_{\mathbb{R}}(2k)$ for all $1 \le k$. -/
theorem tendsto_sum_auxIntegralJ {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralJ (k - 1) m)
      atTop
      (𝓝 ((-1 : ℝ) ^ k * ((2 * k - 1).factorial : ℝ) / Real.pi ^ (2 * k) *
        dirichletBetaReal (2 * k))) :=
  (hasSum_auxIntegralJ hk).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private noncomputable def oddEulerDeriv (k : ℕ) (t : ℝ) : ℝ :=
  ((2 * k - 1 : ℕ) : ℝ) * eulerFun (2 * k - 2) t

private lemma hasDerivAt_eulerFun_sub_one {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (eulerFun (2 * k - 1)) (oddEulerDeriv k t) t := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsub1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  have hsub2 : 2 * (k' + 1) - 2 = 2 * k' := by omega
  rw [hsub1]
  refine (hasDerivAt_eulerFun_succ (2 * k') t).congr_deriv ?_
  simp [oddEulerDeriv, hsub1, hsub2]

private lemma hasDerivAt_oddEulerDeriv {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (oddEulerDeriv k)
      (if k = 1 then (0 : ℝ)
        else ((2 * k - 1 : ℕ) : ℝ) * ((2 * k - 2 : ℕ) : ℝ) * eulerFun (2 * k - 3) t) t := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rcases k' with _ | k''
  · have hfun : oddEulerDeriv 1 = fun _ : ℝ ↦ (1 : ℝ) := by
      funext x
      simp [oddEulerDeriv]
    rw [hfun]
    simpa using hasDerivAt_const t (1 : ℝ)
  · have hsub1 : 2 * (k'' + 1 + 1) - 1 = 2 * k'' + 3 := by omega
    have hsub2 : 2 * (k'' + 1 + 1) - 2 = 2 * k'' + 2 := by omega
    have hsub3 : 2 * (k'' + 1 + 1) - 3 = 2 * k'' + 1 := by omega
    have hfun : oddEulerDeriv (k'' + 1 + 1) = fun x : ℝ ↦
        ((2 * k'' + 3 : ℕ) : ℝ) * eulerFun (2 * k'' + 2) x := by
      funext x
      simp [oddEulerDeriv, hsub1, hsub2]
    rw [hfun]
    have hE := (hasDerivAt_eulerFun_succ (2 * k'' + 1) t).const_mul ((2 * k'' + 3 : ℕ) : ℝ)
    refine hE.congr_deriv ?_
    simp [hsub1, hsub2, hsub3]
    ring

private lemma continuous_oddEulerSecondDeriv (k : ℕ) :
    Continuous (fun t : ℝ ↦ if k = 1 then (0 : ℝ)
      else ((2 * k - 1 : ℕ) : ℝ) * ((2 * k - 2 : ℕ) : ℝ) * eulerFun (2 * k - 3) t) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [↓reduceIte]
    exact continuous_const
  · simp only [hk1, ↓reduceIte]
    fun_prop

/-- Interval integrability of $E_{2k-1}(t) (\cos(\pi t))^{-1}$ on $[0, 1/2]$ for every $1 \le k$
(removable singularity at $t = 1/2$). -/
theorem intervalIntegrable_eulerFun_mul_cos_inv {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun t : ℝ ↦ eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹)
      volume 0 (1 / 2) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk1 : 1 ≤ k' + 1 := by omega
  have hF'cont : Continuous (oddEulerDeriv (k' + 1)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_oddEulerDeriv hk1 t).continuousAt
  obtain ⟨Q', _, hQ'_deriv⟩ := hasDerivAt_smoothHalfQuot
    (hasDerivAt_oddEulerDeriv hk1) (continuous_oddEulerSecondDeriv (k' + 1))
  have hQ_cont : ContinuousOn (smoothHalfQuot (oddEulerDeriv (k' + 1))) (Icc 0 (1 / 2)) :=
    fun t ht ↦ (hQ'_deriv t ht).continuousAt.continuousWithinAt
  have hQ_int : IntervalIntegrable
      (fun t : ℝ ↦ 2 * smoothHalfQuot (oddEulerDeriv (k' + 1)) t) volume 0 (1 / 2) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (continuousOn_const.mul hQ_cont).integrableOn_Icc)
  refine hQ_int.congr_ae ?_
  change ∀ᵐ t ∂volume.restrict (Ι 0 (1 / 2)),
    2 * smoothHalfQuot (oddEulerDeriv (k' + 1)) t =
      eulerFun (2 * (k' + 1) - 1) t * (Real.cos (Real.pi * t))⁻¹
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 := ae_iff.mpr (by simp)
  filter_upwards [hne] with t ht_ne ht
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : t < 1 / 2 := lt_of_le_of_ne ht.2 ht_ne
  have hhalf : eulerFun (2 * (k' + 1) - 1) (1 / 2) = 0 := by
    rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega]
    exact eulerFun_two_mul_add_one_half k'
  rw [smoothHalfQuot_eq_div (hasDerivAt_eulerFun_sub_one hk1) hF'cont hhalf ht0 ht1]
  have hcos : 0 < Real.cos (Real.pi * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  field_simp [hcos.ne']

/-- Telescoping decomposition of $\sum_{m=0}^N (-1)^m J(k - 1, m)$ into
$\frac{1}{2} \int_0^{1/2} E_{2k-1}(t)(\cos(\pi t))^{-1}\,\mathrm{d}t$ plus a vanishing
oscillatory boundary integral for all $1 \le k$ and $N \in \mathbb{N}$. -/
theorem sum_auxIntegralJ_eq_integral_add {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralJ (k - 1) m) =
      (1 / 2 : ℝ) *
          (∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹) +
        (-1 : ℝ) ^ N *
          ∫ t in (0 : ℝ)..(1 / 2),
            smoothHalfQuot (fun x ↦ ((2 * k - 1 : ℕ) : ℝ) * eulerFun (2 * k - 2) x) t *
              Real.cos ((2 * N + 2) * Real.pi * t) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk1 : 1 ≤ k' + 1 := by omega
  have hF'cont : Continuous (oddEulerDeriv (k' + 1)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_oddEulerDeriv hk1 t).continuousAt
  obtain ⟨Q', _, hQ'_deriv⟩ := hasDerivAt_smoothHalfQuot
    (hasDerivAt_oddEulerDeriv hk1) (continuous_oddEulerSecondDeriv (k' + 1))
  have hQ_cont : ContinuousOn (smoothHalfQuot (oddEulerDeriv (k' + 1))) (Icc 0 (1 / 2)) :=
    fun t ht ↦ (hQ'_deriv t ht).continuousAt.continuousWithinAt
  have hint_m : ∀ m ∈ Finset.range (N + 1),
      IntervalIntegrable
        (fun t : ℝ ↦ (-1 : ℝ) ^ m *
          (eulerFun (2 * k' + 1) t * Real.cos ((2 * m + 1) * Real.pi * t)))
        volume 0 (1 / 2) := fun m _ ↦
    (continuous_const.mul
      ((continuous_eulerFun (2 * k' + 1)).mul (by fun_prop))).intervalIntegrable 0 (1 / 2)
  have hsum_int :
      (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralJ k' m) =
      ∫ t in (0 : ℝ)..(1 / 2),
        eulerFun (2 * k' + 1) t *
          (∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * Real.cos ((2 * m + 1) * Real.pi * t)) := by
    simp_rw [auxIntegralJ_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum hint_m]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (eulerFun (2 * (k' + 1) - 1) t * (Real.cos (Real.pi * t))⁻¹))
      volume 0 (1 / 2) :=
    (intervalIntegrable_eulerFun_mul_cos_inv hk1).const_mul (1 / 2)
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ smoothHalfQuot (oddEulerDeriv (k' + 1)) t *
        ((-1 : ℝ) ^ N * Real.cos ((2 * N + 2) * Real.pi * t)))
      volume 0 (1 / 2) := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr ?_
    exact (hQ_cont.mul (by fun_prop : ContinuousOn
      (fun t : ℝ ↦ (-1 : ℝ) ^ N * Real.cos ((2 * N + 2) * Real.pi * t))
      (Icc 0 (1 / 2)))).integrableOn_Icc
  have hrhs_eq :
      (1 / 2 : ℝ) *
          (∫ t in (0 : ℝ)..(1 / 2),
            eulerFun (2 * (k' + 1) - 1) t * (Real.cos (Real.pi * t))⁻¹) +
        (-1 : ℝ) ^ N *
          ∫ t in (0 : ℝ)..(1 / 2),
            smoothHalfQuot (oddEulerDeriv (k' + 1)) t * Real.cos ((2 * N + 2) * Real.pi * t) =
      ∫ t in (0 : ℝ)..(1 / 2),
        ((1 / 2 : ℝ) * (eulerFun (2 * (k' + 1) - 1) t * (Real.cos (Real.pi * t))⁻¹) +
          smoothHalfQuot (oddEulerDeriv (k' + 1)) t *
            ((-1 : ℝ) ^ N * Real.cos ((2 * N + 2) * Real.pi * t))) := by
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hodd_fun : oddEulerDeriv (k' + 1) =
      fun x ↦ ((2 * (k' + 1) - 1 : ℕ) : ℝ) * eulerFun (2 * (k' + 1) - 2) x :=
    rfl
  rw [Nat.succ_sub_one, hsum_int, ← hodd_fun, hrhs_eq]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 := ae_iff.mpr (by simp)
  filter_upwards [hne] with t ht_ne ht
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : t < 1 / 2 := lt_of_le_of_ne ht.2 ht_ne
  have hhalf : eulerFun (2 * (k' + 1) - 1) (1 / 2) = 0 := by
    rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega]
    exact eulerFun_two_mul_add_one_half k'
  rw [smoothHalfQuot_eq_div (hasDerivAt_eulerFun_sub_one hk1) hF'cont hhalf ht0 ht1,
    sum_neg_one_pow_cos_two_mul_add_one ht0 ht1 N]
  have hsub : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  rw [hsub]
  have hcos : 0 < Real.cos (Real.pi * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  field_simp [hcos.ne']

/-- Convergence of the alternating partial sums of $J(k - 1, m)$ to
$\frac{1}{2} \int_0^{1/2} E_{2k-1}(t)(\cos(\pi t))^{-1}\,\mathrm{d}t$ for every $1 \le k$. -/
theorem tendsto_integral_eulerFun_mul_cos_inv {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * auxIntegralJ (k - 1) m)
      atTop
      (𝓝 ((1 / 2 : ℝ) *
        ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹)) := by
  obtain ⟨Q', hQ'_cont, hQ'_deriv⟩ :=
    hasDerivAt_smoothHalfQuot (hasDerivAt_oddEulerDeriv hk) (continuous_oddEulerSecondDeriv k)
  have hRL := tendsto_neg_one_pow_integral_mul_cos hQ'_deriv hQ'_cont
  have hadd := hRL.const_add
    ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹)
  rw [add_zero] at hadd
  refine hadd.congr fun N ↦ ?_
  exact (sum_auxIntegralJ_eq_integral_add hk N).symm

/-- Repaired Theorem 3 over $\mathbb{R}$: for every positive integer
$1 \le k$,
$\beta_{\mathbb{R}}(2k) = \frac{(-1)^k \pi^{2k}}{2 (2k - 1)!}
\int_0^{1/2} E_{2k - 1}(t) (\cos(\pi t))^{-1}\,\mathrm{d}t$. -/
theorem dirichletBetaReal_two_mul {k : ℕ} (hk : 1 ≤ k) :
    dirichletBetaReal (2 * k) =
      (-1 : ℝ) ^ k * Real.pi ^ (2 * k) / (2 * ((2 * k - 1).factorial : ℝ)) *
        ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹ := by
  have heq := tendsto_nhds_unique (tendsto_sum_auxIntegralJ hk)
    (tendsto_integral_eulerFun_mul_cos_inv hk)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfac : ((2 * k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k - 1))
  have hm1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc dirichletBetaReal (2 * k)
      = ((-1 : ℝ) ^ k * Real.pi ^ (2 * k) / ((2 * k - 1).factorial : ℝ)) *
          ((-1 : ℝ) ^ k * ((2 * k - 1).factorial : ℝ) / Real.pi ^ (2 * k) *
            dirichletBetaReal (2 * k)) := by
          have hassoc :
              ((-1 : ℝ) ^ k * Real.pi ^ (2 * k) / ((2 * k - 1).factorial : ℝ)) *
                ((-1 : ℝ) ^ k * ((2 * k - 1).factorial : ℝ) / Real.pi ^ (2 * k) *
                  dirichletBetaReal (2 * k)) =
              ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
                ((Real.pi ^ (2 * k) / ((2 * k - 1).factorial : ℝ)) *
                  (((2 * k - 1).factorial : ℝ) / Real.pi ^ (2 * k))) *
                dirichletBetaReal (2 * k) := by ring
          rw [hassoc, hm1]
          field_simp [hpi, hfac]
    _ = ((-1 : ℝ) ^ k * Real.pi ^ (2 * k) / ((2 * k - 1).factorial : ℝ)) *
          ((1 / 2 : ℝ) *
            ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹) := by
          rw [heq]
    _ = (-1 : ℝ) ^ k * Real.pi ^ (2 * k) / (2 * ((2 * k - 1).factorial : ℝ)) *
          ∫ t in (0 : ℝ)..(1 / 2), eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹ := by
          ring

/-- Repaired Theorem 3 over $\mathbb{C}$: for every positive integer
$1 \le k$,
$\beta(2k) = \frac{(-1)^k \pi^{2k}}{2 (2k - 1)!}
\int_0^{1/2} E_{2k - 1}(t) (\cos(\pi t))^{-1}\,\mathrm{d}t$. -/
theorem dirichletBeta_two_mul {k : ℕ} (hk : 1 ≤ k) :
    dirichletBeta (2 * k) =
      (-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) / (2 * (((2 * k - 1).factorial : ℕ) : ℂ)) *
        ((∫ t in (0 : ℝ)..(1 / 2),
          eulerFun (2 * k - 1) t * (Real.cos (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  have hs : (1 : ℝ) < 2 * (k : ℝ) := by
    exact_mod_cast (by omega : 1 < 2 * k)
  have hrealC := ofReal_dirichletBetaReal_of_one_lt hs
  have hcastC : ((2 * (k : ℝ) : ℝ) : ℂ) = 2 * (k : ℂ) := by push_cast; rfl
  rw [hcastC] at hrealC
  have hC := congrArg Complex.ofReal (dirichletBetaReal_two_mul hk)
  push_cast at hC ⊢
  rw [← hrealC, hC]

end Papers.arxiv_2309_13134
