module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayad Al-Saidi, Alexey Kuznetsov, Mikhail
   Nediak, "On ordered beta distribution and the generalized incomplete beta function",
   arXiv:2305.00846 (v1), https://arxiv.org/abs/2305.00846. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00846.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Chebyshev Expansion Method and Backward Recurrence Matrix Stability

This module formalizes Section 4.2 of Al-Saidi,
Kuznetsov, and Nediak (`arXiv:2305.00846v1`) under standard Lean axioms:

* The shifted Chebyshev basis $T_k(4z - 1)$ on $[0, 1/2]$, its trigonometric characterization,
  multiplicative identities, antiderivative formulas, and Chebyshev–Fourier cosine coefficients
  $\xi_k^{(n)}$ (`shiftedChebyshevT`, `chebCoeff`, `chebBetaCoeff`).
* The discrete cosine / backward recurrence algorithm (Initial step and Steps 1–4) producing
  the approximations $\{\hat{\xi}_k^{(n)}\}_{0 \le k \le N}$ (`chebNode`, `chebAlgoInit`,
  `chebAlgoStep1`, `chebAlgoStep2`, `chebAlgoStep3`, `chebAlgoStep4`, `chebAlgoApprox`).
* Exact recurrence relations linking the Chebyshev coefficients $\theta_k$ and $\nu_k$ derived
  from the differential equation $A_m F(z) + z F'(z) = (1 - z)^{b_m - 1} f(z)$
  (`cheb_ode_coeff_zero`, `cheb_ode_coeff_succ`, `cheb_ode_coeff_rec`).
* Matrix formulation of the homogeneous backward recurrence via $Q_k$, similarity conjugation
  $R_k = V^{-1} Q_k V$ into class $\mathcal{D}$, and the linear-growth stability bound
  $\max(|y_k|, |y_{k+1}|) \le 6(1 + N - k) \max(|y_N|, |y_{N+1}|)$ (`chebRecMat`, `chebConjMat`,
  `chebUpperMat`, `cheb_backward_stability`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00846

open MeasureTheory Set
open scoped BigOperators

/-! ### Shifted Chebyshev Basis and Chebyshev–Fourier Coefficients -/

/-- The shifted Chebyshev polynomial of the first kind $T_k(4z - 1)$ mapping $[0, 1/2]$ onto
$[-1, 1]$ (Equation `expansion_beta_n`). -/
noncomputable def shiftedChebyshevT (k : ℕ) (z : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ k).eval (4 * z - 1)

theorem shiftedChebyshevT_def (k : ℕ) (z : ℝ) :
    shiftedChebyshevT k z = (Polynomial.Chebyshev.T ℝ k).eval (4 * z - 1) :=
  rfl

@[simp]
theorem shiftedChebyshevT_zero (z : ℝ) : shiftedChebyshevT 0 z = 1 := by
  simp [shiftedChebyshevT]

@[simp]
theorem shiftedChebyshevT_one (z : ℝ) : shiftedChebyshevT 1 z = 4 * z - 1 := by
  simp [shiftedChebyshevT]

theorem shiftedChebyshevT_two (z : ℝ) : shiftedChebyshevT 2 z = 2 * (4 * z - 1) ^ 2 - 1 := by
  have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [shiftedChebyshevT_def, h2, Polynomial.Chebyshev.T_two]
  simp

theorem shiftedChebyshevT_add_two (k : ℕ) (z : ℝ) :
    shiftedChebyshevT (k + 2) z =
      2 * (4 * z - 1) * shiftedChebyshevT (k + 1) z - shiftedChebyshevT k z := by
  simp [shiftedChebyshevT]

/-- Trigonometric identity $T_k(4 \cdot \frac{1 + \cos\theta}{4} - 1) = \cos(k\theta)$. -/
theorem shiftedChebyshevT_cos (k : ℕ) (θ : ℝ) :
    shiftedChebyshevT k ((1 + Real.cos θ) / 4) = Real.cos (k * θ) := by
  have hx : 4 * ((1 + Real.cos θ) / 4) - 1 = Real.cos θ := by ring
  rw [shiftedChebyshevT_def, hx]
  simp

/-- Linear coordinate identity $z = \frac{1}{4}(T_1(4z - 1) + 1)$ (Section 4.2, line 938). -/
theorem z_eq_shiftedChebyshevT (z : ℝ) : z = (shiftedChebyshevT 1 z + 1) / 4 := by
  rw [shiftedChebyshevT_one]
  ring

/-- Three-term product identity $z T_k(4z - 1) = \frac{1}{8}(T_{k+1}(4z - 1) + 2 T_k(4z - 1) +
T_{k-1}(4z - 1))$ for $k \ge 1$ (Section 4.2, line 939). -/
theorem z_mul_shiftedChebyshevT (k : ℕ) (hk : 1 ≤ k) (z : ℝ) :
    z * shiftedChebyshevT k z =
      (shiftedChebyshevT (k + 1) z + 2 * shiftedChebyshevT k z +
        shiftedChebyshevT (k - 1) z) / 8 := by
  have hrec := congr_arg (fun p : Polynomial ℝ ↦ p.eval (4 * z - 1))
    (Polynomial.Chebyshev.T_add_one ℝ (k : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at hrec
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk
  have h0 : shiftedChebyshevT (k + 1) z =
      2 * (4 * z - 1) * shiftedChebyshevT k z - shiftedChebyshevT (k - 1) z := by
    simpa [shiftedChebyshevT, Int.natCast_add, hk1] using hrec
  rw [h0]
  ring

/-- Derivative of the shifted Chebyshev polynomial $z \mapsto T_k(4z - 1)$. -/
theorem hasDerivAt_shiftedChebyshevT (k : ℕ) (z : ℝ) :
    HasDerivAt (shiftedChebyshevT k)
      (((Polynomial.derivative (Polynomial.Chebyshev.T ℝ k)).eval (4 * z - 1)) * 4) z := by
  have hp := (Polynomial.Chebyshev.T ℝ k).hasDerivAt (4 * z - 1)
  have hl : HasDerivAt (fun t : ℝ ↦ 4 * t - 1) 4 z := by
    simpa using ((hasDerivAt_id z).const_mul 4).sub_const 1
  exact hp.comp z hl

/-- Antiderivative formula for $T_0(4z - 1) = 1$: $\frac{d}{dz}(T_1(4z - 1)/4) = T_0(4z - 1)$
(Section 4.2, line 929). -/
theorem hasDerivAt_shiftedChebyshevT_antideriv_zero (z : ℝ) :
    HasDerivAt (fun t ↦ shiftedChebyshevT 1 t / 4) (shiftedChebyshevT 0 z) z := by
  have hl : HasDerivAt (fun t : ℝ ↦ 4 * t - 1) 4 z := by
    simpa using ((hasDerivAt_id z).const_mul 4).sub_const 1
  have hdiv : HasDerivAt (fun t : ℝ ↦ (4 * t - 1) / 4) (4 / 4) z := hl.div_const 4
  have hfun : (fun t ↦ shiftedChebyshevT 1 t / 4) = fun t ↦ (4 * t - 1) / 4 := by
    ext t; simp [shiftedChebyshevT_one]
  rw [hfun, shiftedChebyshevT_zero]
  simpa using hdiv

/-- Antiderivative formula for $T_1(4z - 1)$: $\frac{d}{dz}(T_2(4z - 1)/16) = T_1(4z - 1)$
(Section 4.2, line 929). -/
theorem hasDerivAt_shiftedChebyshevT_antideriv_one (z : ℝ) :
    HasDerivAt (fun t ↦ shiftedChebyshevT 2 t / 16) (shiftedChebyshevT 1 z) z := by
  have hd := (hasDerivAt_shiftedChebyshevT 2 z).div_const 16
  have hpoly : Polynomial.derivative (Polynomial.Chebyshev.T ℝ (2 : ℕ)) =
      4 * Polynomial.X := by
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, Polynomial.Chebyshev.T_two]
    simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
    ring
  rw [hpoly] at hd
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hd
  have hval : 4 * (4 * z - 1) * 4 / 16 = shiftedChebyshevT 1 z := by
    rw [shiftedChebyshevT_one]; ring
  rwa [hval] at hd

/-- Antiderivative formula for $T_k(4z - 1)$ ($k \ge 2$):
$\frac{d}{dz}\left[\frac{1}{8}\left(\frac{T_{k+1}(4z - 1)}{k + 1} -
\frac{T_{k-1}(4z - 1)}{k - 1}\right)\right] = T_k(4z - 1)$ (Section 4.2, line 925). -/
theorem hasDerivAt_shiftedChebyshevT_antideriv (k : ℕ) (hk : 2 ≤ k) (z : ℝ) :
    HasDerivAt
      (fun t ↦ (shiftedChebyshevT (k + 1) t / (k + 1 : ℝ) -
        shiftedChebyshevT (k - 1) t / (k - 1 : ℝ)) / 8)
      (shiftedChebyshevT k z) z := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hd1 := (hasDerivAt_shiftedChebyshevT (k + 1) z).div_const ((k : ℝ) + 1)
  have hd2 := (hasDerivAt_shiftedChebyshevT (k - 1) z).div_const ((k : ℝ) - 1)
  have hsub := (hd1.sub hd2).div_const 8
  have hder1 : Polynomial.derivative (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)) =
      (((k + 1 : ℕ) : ℤ) : Polynomial ℝ) * Polynomial.Chebyshev.U ℝ (k : ℤ) := by
    have h := Polynomial.Chebyshev.T_derivative_eq_U (R := ℝ) ((k + 1 : ℕ) : ℤ)
    simpa [Int.natCast_add] using h
  have hk_sub1 : ((k - 1 : ℕ) : ℤ) - 1 = (k : ℤ) - 2 := by
    have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub (by omega)
    omega
  have hder2 : Polynomial.derivative (Polynomial.Chebyshev.T ℝ (k - 1 : ℕ)) =
      (((k - 1 : ℕ) : ℤ) : Polynomial ℝ) * Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2) := by
    have h := Polynomial.Chebyshev.T_derivative_eq_U (R := ℝ) ((k - 1 : ℕ) : ℤ)
    rwa [hk_sub1] at h
  have hU : 2 * Polynomial.Chebyshev.T ℝ (k : ℤ) =
      Polynomial.Chebyshev.U ℝ (k : ℤ) - Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2) := by
    simpa [sub_add_cancel] using Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ ((k : ℤ) - 2)
  have hU_eval := congr_arg (fun p : Polynomial ℝ ↦ p.eval (4 * z - 1)) hU
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_sub] at hU_eval
  rw [hder1, hder2] at hsub
  have hcast1 :
      ((((k + 1 : ℕ) : ℤ) : Polynomial ℝ) * Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (4 * z - 1) =
      ((k : ℝ) + 1) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (4 * z - 1) := by
    simp
  have hcast2 :
      ((((k - 1 : ℕ) : ℤ) : Polynomial ℝ) * Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2)).eval
        (4 * z - 1) =
      ((k : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2)).eval (4 * z - 1) := by
    simp [Nat.cast_sub (by omega : 1 ≤ k)]
  rw [hcast1, hcast2] at hsub
  have hval :
      ((((k : ℝ) + 1) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (4 * z - 1)) * 4 /
          ((k : ℝ) + 1) -
        (((k : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2)).eval (4 * z - 1)) * 4 /
          ((k : ℝ) - 1)) / 8 = shiftedChebyshevT k z := by
    have h1 : (((k : ℝ) + 1) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (4 * z - 1)) * 4 /
        ((k : ℝ) + 1) = 4 * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (4 * z - 1) := by
      field_simp [hk_pos.ne']
    have h2 : (((k : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2)).eval (4 * z - 1)) * 4 /
        ((k : ℝ) - 1) = 4 * (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2)).eval (4 * z - 1) := by
      field_simp [hkm1_pos.ne']
    rw [h1, h2, shiftedChebyshevT_def]
    linarith
  rwa [hval] at hsub

/-- The $k$-th Chebyshev–Fourier cosine coefficient
$\frac{2}{\pi} \int_0^\pi g\bigl(\frac{1 + \cos\theta}{4}\bigr) \cos(k\theta)\,d\theta$
of a function $g : \mathbb{R} \to \mathbb{R}$ on $[0, 1/2]$. -/
noncomputable def chebCoeff (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g ((1 + Real.cos θ) / 4) * Real.cos (k * θ)

theorem chebCoeff_def (g : ℝ → ℝ) (k : ℕ) :
    chebCoeff g k =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g ((1 + Real.cos θ) / 4) * Real.cos (k * θ) :=
  rfl

/-- The $k$-th Chebyshev expansion coefficient $\xi^{(n)}_k$ of the normalized generalized
incomplete beta function $\beta(a; b \mid z)$ on $[0, 1/2]$ (Equation `expansion_beta_n`). -/
noncomputable def chebBetaCoeff {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) : ℝ :=
  chebCoeff (genBetaReg a b) k

theorem chebBetaCoeff_def {n : ℕ} (a b : Fin n → ℝ) (k : ℕ) :
    chebBetaCoeff a b k = chebCoeff (genBetaReg a b) k :=
  rfl

/-- Orthogonality of shifted Chebyshev polynomials under `chebCoeff`. -/
theorem chebCoeff_shiftedChebyshevT (m k : ℕ) :
    chebCoeff (shiftedChebyshevT m) k =
      if m = k then (if k = 0 then 2 else 1) else 0 := by
  rw [chebCoeff_def]
  have hint :
      ∫ θ in (0 : ℝ)..Real.pi,
        shiftedChebyshevT m ((1 + Real.cos θ) / 4) * Real.cos (k * θ) =
      ∫ x, (Polynomial.Chebyshev.T ℝ m).eval x * (Polynomial.Chebyshev.T ℝ k).eval x
        ∂Polynomial.Chebyshev.measureT := by
    rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [shiftedChebyshevT_cos]
    simp
  rw [hint]
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte]
      have h0 := Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero
      have h0_cast : ((0 : ℕ) : ℤ) = 0 := rfl
      rw [h0_cast, h0]
      field_simp [Real.pi_ne_zero]
    · simp only [hm0, ↓reduceIte]
      have hpos := Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hm0
      norm_cast at hpos
      rw [hpos]
      field_simp [Real.pi_ne_zero]
  · simp only [hmk, ↓reduceIte]
    have hne := Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hmk
    norm_cast at hne
    rw [hne, mul_zero]

/-- Chebyshev–Fourier coefficients of the constant function $1$. -/
theorem chebCoeff_one (k : ℕ) :
    chebCoeff (fun _ ↦ 1) k = if k = 0 then 2 else 0 := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) = shiftedChebyshevT 0 := by
    ext z; simp
  rw [h1, chebCoeff_shiftedChebyshevT]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

private lemma cos_map_mem_Icc (θ : ℝ) : (1 + Real.cos θ) / 4 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hc1 := Real.neg_one_le_cos θ
  have hc2 := Real.cos_le_one θ
  constructor <;> linarith

private lemma intervalIntegrable_cheb_mul {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2))) (m : ℕ) :
    IntervalIntegrable (fun θ ↦ g ((1 + Real.cos θ) / 4) * Real.cos ((m : ℝ) * θ))
      volume 0 Real.pi := by
  have hcont_map : Continuous fun θ : ℝ ↦ (1 + Real.cos θ) / 4 := by fun_prop
  exact ContinuousOn.intervalIntegrable
    ((hg.comp hcont_map.continuousOn fun θ _ ↦ cos_map_mem_Icc θ).mul (by fun_prop))

private lemma chebCoeff_congr_on_Icc {f g : ℝ → ℝ}
    (hfg : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), f z = g z) (k : ℕ) :
    chebCoeff f k = chebCoeff g k := by
  rw [chebCoeff_def, chebCoeff_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [hfg _ (cos_map_mem_Icc θ)]

/-- Linearity of `chebCoeff` under addition of continuous functions on $[0, 1/2]$. -/
theorem chebCoeff_add {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 (1 / 2)))
    (hg : ContinuousOn g (Set.Icc 0 (1 / 2))) (k : ℕ) :
    chebCoeff (fun z ↦ f z + g z) k = chebCoeff f k + chebCoeff g k := by
  rw [chebCoeff_def, chebCoeff_def, chebCoeff_def]
  have hfun : (fun θ ↦ (f ((1 + Real.cos θ) / 4) + g ((1 + Real.cos θ) / 4)) * Real.cos (k * θ)) =
      fun θ ↦ f ((1 + Real.cos θ) / 4) * Real.cos (k * θ) +
        g ((1 + Real.cos θ) / 4) * Real.cos (k * θ) := by
    ext θ; ring
  rw [hfun, intervalIntegral.integral_add
    (intervalIntegrable_cheb_mul hf k) (intervalIntegrable_cheb_mul hg k), mul_add]

/-- Homogeneity of `chebCoeff` under scalar multiplication. -/
theorem chebCoeff_const_mul (c : ℝ) (g : ℝ → ℝ) (k : ℕ) :
    chebCoeff (fun z ↦ c * g z) k = c * chebCoeff g k := by
  rw [chebCoeff_def, chebCoeff_def]
  have hfun : (fun θ ↦ (c * g ((1 + Real.cos θ) / 4)) * Real.cos (k * θ)) =
      fun θ ↦ c * (g ((1 + Real.cos θ) / 4) * Real.cos (k * θ)) := by
    ext θ; ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-! ### Chebyshev Expansion Algorithm (Initial Step and Steps 1–4) -/

/-- The $j$-th Chebyshev node $x_j = \cos\bigl(\frac{\pi(j + 1/2)}{N + 1}\bigr)$ for
$j \in \{0, \dots, N\}$ (Section 4.2, Step 2). -/
noncomputable def chebNode (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))

theorem chebNode_def (N : ℕ) (j : Fin (N + 1)) :
    chebNode N j = Real.cos (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) :=
  rfl

/-- Every Chebyshev node $x_j$ lies strictly inside $(-1, 1)$. -/
theorem chebNode_mem_Ioo (N : ℕ) (j : Fin (N + 1)) :
    chebNode N j ∈ Set.Ioo (-1) 1 := by
  have hden : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hj_lt : (j : ℝ) + 1 ≤ (N + 1 : ℝ) := by exact_mod_cast j.isLt
  have hθ_pos : 0 < Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ) := by
    have : 0 < (j : ℝ) + 1 / 2 := by linarith
    positivity
  have hθ_lt_pi : Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hden]
    nlinarith [Real.pi_pos]
  rw [chebNode_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le le_rfl hθ_lt_pi
  · exact lt_of_lt_of_eq
      (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt_pi.le hθ_pos) Real.cos_zero

/-- Initial step of the Chebyshev expansion algorithm: $\hat{\xi}_0^{(0)} = 2$ and
$\hat{\xi}_k^{(0)} = 0$ for $1 \le k \le N$ (Section 4.2, Initial step). -/
def chebAlgoInit (N : ℕ) : Fin (N + 1) → ℝ :=
  fun k ↦ if k.1 = 0 then 2 else 0

theorem chebAlgoInit_def (N : ℕ) :
    chebAlgoInit N = fun k ↦ if k.1 = 0 then 2 else 0 :=
  rfl

@[simp]
theorem chebAlgoInit_apply (N : ℕ) (k : Fin (N + 1)) :
    chebAlgoInit N k = if k.1 = 0 then 2 else 0 :=
  rfl

/-- At $n = 0$, the exact Chebyshev coefficients of $\beta(-; - \mid z) \equiv 1$ equal
`chebAlgoInit` with zero approximation error (Section 4.2, line 883). -/
theorem chebBetaCoeff_zero_params (k : ℕ) :
    chebBetaCoeff Fin.elim0 Fin.elim0 k = if k = 0 then 2 else 0 := by
  have hfun : genBetaReg (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → ℝ) = fun _ ↦ 1 := by
    ext z; exact genBetaReg_zero Fin.elim0 Fin.elim0 z
  rw [chebBetaCoeff_def, hfun, chebCoeff_one]

theorem chebBetaCoeff_zero_params_eq_init (N : ℕ) (k : Fin (N + 1)) :
    chebBetaCoeff Fin.elim0 Fin.elim0 k.1 = chebAlgoInit N k := by
  rw [chebBetaCoeff_zero_params]
  rfl

/-- Step 1 of the Chebyshev expansion algorithm: discrete cosine evaluation
$v_j = \frac{1}{2}\xi_0 + \sum_{k=1}^N \xi_k \cos\bigl(\frac{\pi k (j + 1/2)}{N + 1}\bigr)$
at the Chebyshev nodes (Equation `eqn_vj`). -/
noncomputable def chebAlgoStep1 (N : ℕ) (ξ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  ∑ k : Fin (N + 1),
    (if k.1 = 0 then (1 / 2 : ℝ) else 1) * ξ k *
      Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))

theorem chebAlgoStep1_def (N : ℕ) (ξ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    chebAlgoStep1 N ξ j =
      ∑ k : Fin (N + 1),
        (if k.1 = 0 then (1 / 2 : ℝ) else 1) * ξ k *
          Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) :=
  rfl

/-- Explicit split of `chebAlgoStep1` into the $k = 0$ half-term and the $1 \le k \le N$ sum
(Equation `eqn_vj`). -/
theorem chebAlgoStep1_eq_half_add_sum (N : ℕ) (ξ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    chebAlgoStep1 N ξ j =
      ξ ⟨0, Nat.succ_pos N⟩ / 2 +
        ∑ k ∈ (Finset.Icc 1 N).attach,
          ξ ⟨k.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp k.2).2⟩ *
            Real.cos (Real.pi * (k.1 : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) := by
  rw [chebAlgoStep1, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
    mul_one, Fin.val_succ, Nat.succ_ne_zero, one_mul]
  congr 1
  · have h0 : (0 : Fin (N + 1)) = ⟨0, Nat.succ_pos N⟩ := rfl
    rw [h0]
    ring
  · refine Finset.sum_bij (fun (i : Fin N) _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_attach _ _
    · intro i₁ _ i₂ _ h
      have hval : i₁.1 + 1 = i₂.1 + 1 := congr_arg Subtype.val h
      exact Fin.ext (by omega)
    · intro k _
      have hk1 : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
      have hkN : k.1 ≤ N := (Finset.mem_Icc.mp k.2).2
      refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
    · intro i _
      rfl

/-- Step 2 of the Chebyshev expansion algorithm: discrete cosine transform coefficients
$\eta_k = \frac{2}{N + 1} \sum_{j=0}^N (1 - (1 + x_j)/4)^{b_m - 1} v_j
\cos\bigl(\frac{\pi k (j + 1/2)}{N + 1}\bigr)$ (Equation `eqn_etak`). -/
noncomputable def chebAlgoStep2 (N : ℕ) (bm : ℝ) (v : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : ℝ :=
  (2 / (N + 1 : ℝ)) *
    ∑ j : Fin (N + 1),
      (1 - (1 + chebNode N j) / 4) ^ (bm - 1) * v j *
        Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))

theorem chebAlgoStep2_def (N : ℕ) (bm : ℝ) (v : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    chebAlgoStep2 N bm v k =
      (2 / (N + 1 : ℝ)) *
        ∑ j : Fin (N + 1),
          (1 - (1 + chebNode N j) / 4) ^ (bm - 1) * v j *
            Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) :=
  rfl

/-- Downward recursion helper computing $\mu_{N - d}$ from $\mu_N = \mu_{N+1} = 0$. -/
noncomputable def chebAlgoStep3Aux (N : ℕ) (Am : ℝ) (η : Fin (N + 1) → ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    if hd : d < N then
      let k := N - d
      have hk : k < N + 1 := by omega
      (1 + Am / (k : ℝ))⁻¹ *
        (8 * η ⟨k, hk⟩ - 2 * chebAlgoStep3Aux N Am η d -
          (if d = 0 then 0 else chebAlgoStep3Aux N Am η (d - 1)) * (1 - Am / (k : ℝ)))
    else 0

/-- Step 3 of the Chebyshev expansion algorithm: backward recurrence sequence $\mu_k$
initialized with $\mu_N = \mu_{N+1} = 0$ and satisfying Equation `c_n-1_recusion` for
$k = N, N-1, \dots, 1$. -/
noncomputable def chebAlgoStep3 (N : ℕ) (Am : ℝ) (η : Fin (N + 1) → ℝ) (idx : ℕ) : ℝ :=
  if idx < N then chebAlgoStep3Aux N Am η (N - idx) else 0

theorem chebAlgoStep3_of_ge (N : ℕ) (Am : ℝ) (η : Fin (N + 1) → ℝ) {idx : ℕ} (h : N ≤ idx) :
    chebAlgoStep3 N Am η idx = 0 := by
  simp [chebAlgoStep3, not_lt.mpr h]

theorem chebAlgoStep3_self (N : ℕ) (Am : ℝ) (η : Fin (N + 1) → ℝ) :
    chebAlgoStep3 N Am η N = 0 :=
  chebAlgoStep3_of_ge N Am η le_rfl

theorem chebAlgoStep3_succ_self (N : ℕ) (Am : ℝ) (η : Fin (N + 1) → ℝ) :
    chebAlgoStep3 N Am η (N + 1) = 0 :=
  chebAlgoStep3_of_ge N Am η (Nat.le_succ N)

theorem chebAlgoStep3_step (N : ℕ) (Am : ℝ) (η : Fin (N + 1) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    chebAlgoStep3 N Am η (k - 1) =
      (1 + Am / (k : ℝ))⁻¹ *
        (8 * η ⟨k, Nat.lt_succ_of_le hkN⟩ - 2 * chebAlgoStep3 N Am η k -
          chebAlgoStep3 N Am η (k + 1) * (1 - Am / (k : ℝ))) := by
  have hkm1_lt : k - 1 < N := by omega
  have hdiff : N - (k - 1) = (N - k) + 1 := by omega
  have hd_lt : N - k < N := by omega
  have hN_sub : N - (N - k) = k := by omega
  have h_mu_k : chebAlgoStep3Aux N Am η (N - k) = chebAlgoStep3 N Am η k := by
    by_cases hk_eq : k = N
    · subst hk_eq; simp [chebAlgoStep3Aux, chebAlgoStep3_self]
    · simp [chebAlgoStep3, show k < N by omega]
  have h_mu_k1 :
      (if N - k = 0 then (0 : ℝ) else chebAlgoStep3Aux N Am η (N - k - 1)) =
        chebAlgoStep3 N Am η (k + 1) := by
    by_cases hk_eq : k = N
    · subst hk_eq; simp [chebAlgoStep3_succ_self]
    · have hne0 : N - k ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      by_cases hk_eq1 : k + 1 = N
      · have hd1 : N - k - 1 = 0 := by omega
        rw [hd1, hk_eq1, chebAlgoStep3Aux, chebAlgoStep3_self]
      · have hdiff1 : N - (k + 1) = N - k - 1 := by omega
        simp [chebAlgoStep3, show k + 1 < N by omega, hdiff1]
  conv_lhs =>
    simp only [chebAlgoStep3, hkm1_lt, ↓reduceIte, hdiff, chebAlgoStep3Aux, hd_lt, ↓reduceDIte]
  simp only [hN_sub, h_mu_k, h_mu_k1]

/-- Step 4 of the Chebyshev expansion algorithm: computing the updated Chebyshev coefficients
$\hat{\xi}_0^{(m)}$ and $\hat{\xi}_k^{(m)}$ ($1 \le k \le N$) from $\eta$ and $\mu$
(Equations `formula_g0` and `formula_g_n`). -/
noncomputable def chebAlgoStep4 (N : ℕ) (Am : ℝ) (η : Fin (N + 1) → ℝ) (μ : ℕ → ℝ)
    (k : Fin (N + 1)) : ℝ :=
  if k.1 = 0 then
    Am⁻¹ * (η ⟨0, Nat.succ_pos N⟩ - (1 / 4 : ℝ) * (μ 0 + μ 1))
  else
    (μ (k.1 - 1) - μ (k.1 + 1)) / (8 * (k : ℝ))

theorem chebAlgoStep4_zero (N : ℕ) (Am : ℝ) (η : Fin (N + 1) → ℝ) (μ : ℕ → ℝ) :
    chebAlgoStep4 N Am η μ ⟨0, Nat.succ_pos N⟩ =
      Am⁻¹ * (η ⟨0, Nat.succ_pos N⟩ - (1 / 4 : ℝ) * (μ 0 + μ 1)) := by
  simp [chebAlgoStep4]

theorem chebAlgoStep4_of_pos (N : ℕ) (Am : ℝ) (η : Fin (N + 1) → ℝ) (μ : ℕ → ℝ)
    (k : Fin (N + 1)) (hk : 1 ≤ k.1) :
    chebAlgoStep4 N Am η μ k = (μ (k.1 - 1) - μ (k.1 + 1)) / (8 * (k : ℝ)) := by
  simp [chebAlgoStep4, show k.1 ≠ 0 by omega]

/-- One outer iteration ($m - 1 \mapsto m$) of the Chebyshev expansion algorithm combining
Steps 1–4. -/
noncomputable def chebAlgoStep (N : ℕ) (Am bm : ℝ) (ξ : Fin (N + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  let v := chebAlgoStep1 N ξ
  let η := chebAlgoStep2 N bm v
  let μ := chebAlgoStep3 N Am η
  chebAlgoStep4 N Am η μ

theorem chebAlgoStep_def (N : ℕ) (Am bm : ℝ) (ξ : Fin (N + 1) → ℝ) :
    chebAlgoStep N Am bm ξ =
      let v := chebAlgoStep1 N ξ
      let η := chebAlgoStep2 N bm v
      let μ := chebAlgoStep3 N Am η
      chebAlgoStep4 N Am η μ :=
  rfl

/-- The Chebyshev expansion approximation $\{\hat{\xi}_k^{(n)}\}_{0 \le k \le N}$ obtained by
initializing with `chebAlgoInit N` and iterating Steps 1–4 for $m = 1, \dots, n$
(Section 4.2, lines 789–836). -/
noncomputable def chebAlgoApprox : {n : ℕ} → (a b : Fin n → ℝ) → (N : ℕ) → Fin (N + 1) → ℝ
  | 0, _, _, N => chebAlgoInit N
  | n + 1, a, b, N =>
    let prev := chebAlgoApprox (Fin.init a) (Fin.init b) N
    chebAlgoStep N (∑ i : Fin (n + 1), a i) (b (Fin.last n)) prev

theorem chebAlgoApprox_zero (a b : Fin 0 → ℝ) (N : ℕ) :
    chebAlgoApprox a b N = chebAlgoInit N :=
  rfl

theorem chebAlgoApprox_succ {n : ℕ} (a b : Fin (n + 1) → ℝ) (N : ℕ) :
    chebAlgoApprox a b N =
      chebAlgoStep N (∑ i : Fin (n + 1), a i) (b (Fin.last n))
        (chebAlgoApprox (Fin.init a) (Fin.init b) N) :=
  rfl

/-! ### Exact Chebyshev Coefficient Recurrences from the ODE -/

/-- Integration-by-parts relation between the Chebyshev–Fourier coefficients of $F$ and $F'$ on
$[0, 1/2]$: $\mathrm{chebCoeff}(F)_k = \frac{\mathrm{chebCoeff}(F')_{k-1} -
\mathrm{chebCoeff}(F')_{k+1}}{8k}$ for $k \ge 1$ (Equation `expansion_F2`). -/
theorem chebCoeff_antideriv_rel {F F' : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (1 / 2)))
    (hF_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt F (F' z) z)
    (hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) (1 / 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    chebCoeff F k = (chebCoeff F' (k - 1) - chebCoeff F' (k + 1)) / (8 * (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmap_ioo : ∀ θ ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max 0 Real.pi),
      (1 + Real.cos θ) / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    intro θ hθ
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
    have hc1 : -1 < Real.cos θ := by
      rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
    have hc2 : Real.cos θ < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
    constructor <;> linarith
  have hcont_map : Continuous fun θ : ℝ ↦ (1 + Real.cos θ) / 4 := by fun_prop
  let u : ℝ → ℝ := fun θ ↦ F ((1 + Real.cos θ) / 4)
  let u' : ℝ → ℝ := fun θ ↦ F' ((1 + Real.cos θ) / 4) * (-Real.sin θ / 4)
  let v : ℝ → ℝ := fun θ ↦ Real.sin ((k : ℝ) * θ) / (k : ℝ)
  let v' : ℝ → ℝ := fun θ ↦ Real.cos ((k : ℝ) * θ)
  have hu_cont : ContinuousOn u (Set.uIcc 0 Real.pi) :=
    hF_cont.comp hcont_map.continuousOn fun θ _ ↦ cos_map_mem_Icc θ
  have hv_cont : ContinuousOn v (Set.uIcc 0 Real.pi) := by fun_prop
  have hu_deriv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max 0 Real.pi), HasDerivAt u (u' θ) θ := by
    intro θ hθ
    have h1 := hF_deriv ((1 + Real.cos θ) / 4) (hmap_ioo θ hθ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + Real.cos t) / 4) (-Real.sin θ / 4) θ := by
      simpa [neg_div] using ((Real.hasDerivAt_cos θ).const_add 1).div_const 4
    exact h1.comp θ h2
  have hv_deriv : ∀ θ ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max 0 Real.pi), HasDerivAt v (v' θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t))
        (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ h1
    have h3 := h2.div_const (k : ℝ)
    have hval : Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ) = v' θ := by
      dsimp [v']; field_simp [hk_ne]
    rwa [hval] at h3
  have hu'_int : IntervalIntegrable u' volume 0 Real.pi :=
    ContinuousOn.intervalIntegrable
      ((hF'_cont.comp hcont_map.continuousOn fun θ _ ↦ cos_map_mem_Icc θ).mul (by fun_prop))
  have hv'_int : IntervalIntegrable v' volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hv_pi : v Real.pi = 0 := by
    dsimp [v]; rw [Real.sin_nat_mul_pi, zero_div]
  have hv_0 : v 0 = 0 := by
    dsimp [v]; simp
  rw [hv_pi, hv_0, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have htrig : ∀ θ : ℝ, -(u' θ * v θ) =
      (1 / (8 * (k : ℝ))) *
        (F' ((1 + Real.cos θ) / 4) * Real.cos (((k - 1 : ℕ) : ℝ) * θ) -
          F' ((1 + Real.cos θ) / 4) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by
    intro θ
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    have hcos_sub : Real.cos (((k : ℝ) - 1) * θ) =
        Real.cos ((k : ℝ) * θ) * Real.cos θ + Real.sin ((k : ℝ) * θ) * Real.sin θ := by
      have : ((k : ℝ) - 1) * θ = (k : ℝ) * θ - θ := by ring
      rw [this, Real.cos_sub]
    have hcos_add : Real.cos (((k : ℝ) + 1) * θ) =
        Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
      have : ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ := by ring
      rw [this, Real.cos_add]
    dsimp [u', v]
    rw [hcos_sub, hcos_add]
    field_simp [hk_ne]
    ring
  have hneg_int : -∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ =
      (1 / (8 * (k : ℝ))) *
        ((∫ θ in (0 : ℝ)..Real.pi,
            F' ((1 + Real.cos θ) / 4) * Real.cos (((k - 1 : ℕ) : ℝ) * θ)) -
          (∫ θ in (0 : ℝ)..Real.pi,
            F' ((1 + Real.cos θ) / 4) * Real.cos (((k + 1 : ℕ) : ℝ) * θ))) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr (fun θ _ ↦ htrig θ),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (intervalIntegrable_cheb_mul hF'_cont (k - 1))
        (intervalIntegrable_cheb_mul hF'_cont (k + 1))]
  rw [chebCoeff_def, chebCoeff_def, chebCoeff_def]
  change (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ = _
  rw [hibp, hneg_int]
  ring

/-- Helper identity for the $0$-th Chebyshev–Fourier coefficient of $z \mapsto z g(z)$. -/
theorem chebCoeff_mul_id_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2))) :
    chebCoeff (fun z ↦ z * g z) 0 = (chebCoeff g 0 + chebCoeff g 1) / 4 := by
  rw [chebCoeff_def, chebCoeff_def, chebCoeff_def]
  have hfun : (fun θ ↦ ((1 + Real.cos θ) / 4 * g ((1 + Real.cos θ) / 4)) *
      Real.cos (((0 : ℕ) : ℝ) * θ)) =
      fun θ ↦ (1 / 4 : ℝ) *
        (g ((1 + Real.cos θ) / 4) * Real.cos (((0 : ℕ) : ℝ) * θ) +
          g ((1 + Real.cos θ) / 4) * Real.cos (((1 : ℕ) : ℝ) * θ)) := by
    ext θ; simp; ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (intervalIntegrable_cheb_mul hg 0) (intervalIntegrable_cheb_mul hg 1)]
  ring

/-- Helper identity for the $k$-th ($k \ge 1$) Chebyshev–Fourier coefficient of
$z \mapsto z g(z)$. -/
theorem chebCoeff_mul_id_succ {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    chebCoeff (fun z ↦ z * g z) k =
      (chebCoeff g (k - 1) + 2 * chebCoeff g k + chebCoeff g (k + 1)) / 8 := by
  have hint_km1 := intervalIntegrable_cheb_mul hg (k - 1)
  have hint_k := intervalIntegrable_cheb_mul hg k
  have hint_kp1 := intervalIntegrable_cheb_mul hg (k + 1)
  rw [chebCoeff_def, chebCoeff_def, chebCoeff_def, chebCoeff_def]
  have hfun : (fun θ ↦ ((1 + Real.cos θ) / 4 * g ((1 + Real.cos θ) / 4)) * Real.cos ((k : ℝ) * θ)) =
      fun θ ↦ (1 / 8 : ℝ) *
        ((g ((1 + Real.cos θ) / 4) * Real.cos (((k - 1 : ℕ) : ℝ) * θ) +
            2 * (g ((1 + Real.cos θ) / 4) * Real.cos ((k : ℝ) * θ))) +
          g ((1 + Real.cos θ) / 4) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by
    ext θ
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    have hcos_sub : Real.cos (((k : ℝ) - 1) * θ) =
        Real.cos ((k : ℝ) * θ) * Real.cos θ + Real.sin ((k : ℝ) * θ) * Real.sin θ := by
      have : ((k : ℝ) - 1) * θ = (k : ℝ) * θ - θ := by ring
      rw [this, Real.cos_sub]
    have hcos_add : Real.cos (((k : ℝ) + 1) * θ) =
        Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
      have : ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ := by ring
      rw [this, Real.cos_add]
    rw [hcos_sub, hcos_add]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint_km1.add (hint_k.const_mul 2)) hint_kp1,
    intervalIntegral.integral_add hint_km1 (hint_k.const_mul 2),
    intervalIntegral.integral_const_mul]
  ring

/-- Zeroth Chebyshev coefficient identity $2 A_m Q + \frac{1}{4}(\nu_0 + \nu_1) = \theta_0$
(Equation `eqn_xi1`), where $Q = \mathrm{chebCoeff}(F)_0 / 2$. -/
theorem cheb_ode_coeff_zero {Am bm : ℝ} {F F' f : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (1 / 2)))
    (hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) (1 / 2)))
    (hode : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), Am * F z + z * F' z = (1 - z) ^ (bm - 1) * f z) :
    let Q := chebCoeff F 0 / 2
    let ν := chebCoeff F'
    let θ := chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z)
    2 * Am * Q + (ν 0 + ν 1) / 4 = θ 0 := by
  intro Q ν θ
  have hcoeff_eq := chebCoeff_congr_on_Icc hode 0
  have hmul_cont : ContinuousOn (fun z : ℝ ↦ z * F' z) (Set.Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_id.mul hF'_cont
  rw [chebCoeff_add (hF_cont.const_mul Am) hmul_cont 0, chebCoeff_const_mul Am F 0,
    chebCoeff_mul_id_zero hF'_cont] at hcoeff_eq
  dsimp [Q, ν, θ] at hcoeff_eq ⊢
  linarith

/-- Higher Chebyshev coefficient identity
$A_m \frac{\nu_{k-1} - \nu_{k+1}}{8k} + \frac{1}{8}(\nu_{k-1} + 2\nu_k + \nu_{k+1}) = \theta_k$
for $k \ge 1$ (Equation `eqn_xi2`). -/
theorem cheb_ode_coeff_succ {Am bm : ℝ} {F F' f : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (1 / 2)))
    (hF_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt F (F' z) z)
    (hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) (1 / 2)))
    (hode : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), Am * F z + z * F' z = (1 - z) ^ (bm - 1) * f z)
    {k : ℕ} (hk : 1 ≤ k) :
    let ν := chebCoeff F'
    let θ := chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z)
    Am * (ν (k - 1) - ν (k + 1)) / (8 * (k : ℝ)) +
      (ν (k - 1) + 2 * ν k + ν (k + 1)) / 8 = θ k := by
  intro ν θ
  have hcoeff_eq := chebCoeff_congr_on_Icc hode k
  have hmul_cont : ContinuousOn (fun z : ℝ ↦ z * F' z) (Set.Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_id.mul hF'_cont
  rw [chebCoeff_add (hF_cont.const_mul Am) hmul_cont k, chebCoeff_const_mul Am F k,
    chebCoeff_antideriv_rel hF_cont hF_deriv hF'_cont hk,
    chebCoeff_mul_id_succ hF'_cont hk] at hcoeff_eq
  dsimp [ν, θ] at hcoeff_eq ⊢
  linarith [show Am * ((chebCoeff F' (k - 1) - chebCoeff F' (k + 1)) / (8 * (k : ℝ))) =
    Am * (chebCoeff F' (k - 1) - chebCoeff F' (k + 1)) / (8 * (k : ℝ)) by ring]

/-- Equivalent backward recurrence form of `eqn_xi2`:
$\nu_{k-1} = (1 + A_m / k)^{-1} \bigl(8 \theta_k - 2 \nu_k - \nu_{k+1}(1 - A_m / k)\bigr)$
for $k \ge 1$ and $A_m > 0$ (Equation `eqn_xi3`). -/
theorem cheb_ode_coeff_rec {Am : ℝ} {θ ν : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hAm : 0 < Am)
    (h : Am * (ν (k - 1) - ν (k + 1)) / (8 * (k : ℝ)) +
      (ν (k - 1) + 2 * ν k + ν (k + 1)) / 8 = θ k) :
    ν (k - 1) =
      (1 + Am / (k : ℝ))⁻¹ * (8 * θ k - 2 * ν k - ν (k + 1) * (1 - Am / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 1 + Am / (k : ℝ) := by positivity
  rw [eq_inv_mul_iff_mul_eq₀ hden_pos.ne']
  have h8 : Am * (ν (k - 1) - ν (k + 1)) / (k : ℝ) + (ν (k - 1) + 2 * ν k + ν (k + 1)) =
      8 * θ k := by
    linarith [show 8 * (Am * (ν (k - 1) - ν (k + 1)) / (8 * (k : ℝ))) =
      Am * (ν (k - 1) - ν (k + 1)) / (k : ℝ) by field_simp [hk_pos.ne']]
  have hsplit : Am * (ν (k - 1) - ν (k + 1)) / (k : ℝ) =
      (Am / (k : ℝ)) * ν (k - 1) - (Am / (k : ℝ)) * ν (k + 1) := by ring
  linarith

/-! ### Matrix Backward Recurrence Stability -/

/-- Companion matrix $Q_k$ of the homogeneous backward recurrence (Section 4.2, line 974). -/
noncomputable def chebRecMat (Am : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => -2 / (1 + Am / (k : ℝ))
    | 0, 1 => -(1 - Am / (k : ℝ)) / (1 + Am / (k : ℝ))
    | 1, 0 => 1
    | _, _ => 0

/-- Similarity transformation matrix $V$ diagonalizing the leading part of $Q_k$
(Section 4.2, line 989). -/
def chebConjMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => -2
    | 0, 1 => 1
    | 1, 0 => 2
    | _, _ => 0

/-- Explicit inverse $V^{-1} = \begin{bmatrix} 0 & 1/2 \\ 1 & 1 \end{bmatrix}$ of
`chebConjMat`. -/
noncomputable def chebConjMatInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => 0
    | 0, 1 => 1 / 2
    | 1, 0 => 1
    | _, _ => 1

/-- Upper-triangular transformed matrix $R_k = V^{-1} Q_k V$ (Section 4.2, line 996). -/
noncomputable def chebUpperMat (Am : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => -1
    | 0, 1 => 1 / 2
    | 1, 0 => 0
    | _, _ => -(1 - Am / (k : ℝ)) / (1 + Am / (k : ℝ))

theorem chebConjMat_mul_inv : chebConjMat * chebConjMatInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chebConjMat, chebConjMatInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem chebConjMatInv_mul : chebConjMatInv * chebConjMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chebConjMat, chebConjMatInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Similarity relation $V^{-1} Q_k V = R_k$ whenever $1 + A_m / k \ne 0$
(Section 4.2, line 996). -/
theorem chebUpperMat_eq {Am : ℝ} {k : ℕ} (hden : 1 + Am / (k : ℝ) ≠ 0) :
    chebConjMatInv * chebRecMat Am k * chebConjMat = chebUpperMat Am k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [chebConjMatInv, chebRecMat, chebConjMat, chebUpperMat,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.val_zero, Fin.val_one] <;>
    field_simp [hden] <;>
    ring

theorem chebRecMat_eq_conj {Am : ℝ} {k : ℕ} (hden : 1 + Am / (k : ℝ) ≠ 0) :
    chebRecMat Am k = chebConjMat * chebUpperMat Am k * chebConjMatInv := by
  calc
    chebRecMat Am k
      = 1 * chebRecMat Am k * 1 := by simp
    _ = (chebConjMat * chebConjMatInv) * chebRecMat Am k * (chebConjMat * chebConjMatInv) := by
          rw [chebConjMat_mul_inv]
    _ = chebConjMat * (chebConjMatInv * chebRecMat Am k * chebConjMat) * chebConjMatInv := by
          simp [Matrix.mul_assoc]
    _ = chebConjMat * chebUpperMat Am k * chebConjMatInv := by
          rw [chebUpperMat_eq hden]

/-- For $A_m > 0$ and $k \ge 1$, the lower-right entry $d_{2,2} = -\frac{1 - A_m / k}{1 + A_m / k}$
of $R_k$ satisfies $|d_{2,2}| < 1$ (Section 4.2, line 1008). -/
theorem abs_chebUpperMat_one_one_lt_one {Am : ℝ} (hAm : 0 < Am) {k : ℕ} (hk : 1 ≤ k) :
    |chebUpperMat Am k 1 1| < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < Am / (k : ℝ) := div_pos hAm hk_pos
  have hden_pos : 0 < 1 + Am / (k : ℝ) := by linarith
  simp only [chebUpperMat, Matrix.of_apply, Fin.val_one]
  rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos, abs_lt]
  constructor <;> linarith

/-- Class $\mathcal{D}_l$ of $2 \times 2$ upper-triangular matrices
$\begin{bmatrix} (-1)^l & d_{1,2} \\ 0 & d_{2,2} \end{bmatrix}$ with $|d_{1,2}| \le l / 2$,
$|d_{2,2}| \le 1$, and $|d_{2,2}| < 1$ when $l \ge 1$ (Section 4.2, lines 1008–1015). -/
def IsChebClassD (l : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M 0 0 = (-1 : ℝ) ^ l ∧
    M 1 0 = 0 ∧
    |M 0 1| ≤ (l : ℝ) / 2 ∧
    |M 1 1| ≤ 1 ∧
    (1 ≤ l → |M 1 1| < 1)

theorem isChebClassD_one : IsChebClassD 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨by simp, by simp, by simp, by simp, fun h ↦ by omega⟩

theorem isChebClassD_mul_upper {l : ℕ} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsChebClassD l M)
    {Am : ℝ} (hAm : 0 < Am) {k : ℕ} (hk : 1 ≤ k) :
    IsChebClassD (l + 1) (M * chebUpperMat Am k) := by
  rcases hM with ⟨h00, h10, h01, h11_le, _⟩
  have hr11_lt : |chebUpperMat Am k 1 1| < 1 := abs_chebUpperMat_one_one_lt_one hAm hk
  have hr11_le : |chebUpperMat Am k 1 1| ≤ 1 := hr11_lt.le
  have hr00 : chebUpperMat Am k 0 0 = -1 := by simp [chebUpperMat]
  have hr01 : chebUpperMat Am k 0 1 = 1 / 2 := by simp [chebUpperMat]
  have hr10 : chebUpperMat Am k 1 0 = 0 := by simp [chebUpperMat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h00, hr00, hr10, pow_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h10, hr00, hr10]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, hr01]
    calc
      |(-1 : ℝ) ^ l * (1 / 2) + M 0 1 * chebUpperMat Am k 1 1|
        ≤ |(-1 : ℝ) ^ l * (1 / 2)| + |M 0 1 * chebUpperMat Am k 1 1| := abs_add_le _ _
      _ = 1 / 2 + |M 0 1| * |chebUpperMat Am k 1 1| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul]
      _ ≤ 1 / 2 + ((l : ℝ) / 2) * 1 := by
            gcongr
      _ = ((l + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, hr01, zero_mul, zero_add, abs_mul]
    nlinarith [abs_nonneg (M 1 1), abs_nonneg (chebUpperMat Am k 1 1)]
  · intro _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, hr01, zero_mul, zero_add, abs_mul]
    calc
      |M 1 1| * |chebUpperMat Am k 1 1|
        ≤ 1 * |chebUpperMat Am k 1 1| := by
            exact mul_le_mul_of_nonneg_right h11_le (abs_nonneg _)
      _ < 1 := by simpa using hr11_lt

/-- Any product of $l$ upper-triangular matrices $R_{k + 1} R_{k + 2} \cdots R_{k + l}$ with
$A_m > 0$ belongs to class $\mathcal{D}_l$ (Section 4.2, lines 1008–1015). -/
theorem isChebClassD_prod_upper (Am : ℝ) (hAm : 0 < Am) (k l : ℕ) :
    IsChebClassD l
      ((List.range l).foldl (fun acc j ↦ acc * chebUpperMat Am (k + 1 + j)) 1) := by
  induction l with
  | zero => exact isChebClassD_one
  | succ l ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact isChebClassD_mul_upper ih hAm (by omega)

/-- Operator $\ell_\infty$ bound for any matrix in class $\mathcal{D}_l$:
$\|M w\|_\infty \le (1 + l) \|w\|_\infty$ (Section 4.2, line 1015). -/
theorem isChebClassD_mulVec_norm_le {l : ℕ} {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsChebClassD l M)
    (w : Fin 2 → ℝ) :
    max |(M.mulVec w) 0| |(M.mulVec w) 1| ≤ (1 + (l : ℝ)) * max |w 0| |w 1| := by
  rcases hM with ⟨h00, h10, h01, h11_le, _⟩
  set W := max |w 0| |w 1|
  have hw0 : |w 0| ≤ W := le_max_left _ _
  have hw1 : |w 1| ≤ W := le_max_right _ _
  have hW_nn : 0 ≤ W := le_trans (abs_nonneg _) hw0
  have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  refine max_le ?_ ?_
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00]
    calc
      |(-1 : ℝ) ^ l * w 0 + M 0 1 * w 1|
        ≤ |(-1 : ℝ) ^ l * w 0| + |M 0 1 * w 1| := abs_add_le _ _
      _ = |w 0| + |M 0 1| * |w 1| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
      _ ≤ W + ((l : ℝ) / 2) * W := by gcongr
      _ ≤ (1 + (l : ℝ)) * W := by nlinarith
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, zero_mul, zero_add, abs_mul]
    calc
      |M 1 1| * |w 1| ≤ 1 * W := by gcongr
      _ ≤ (1 + (l : ℝ)) * W := by nlinarith

/-- $\ell_\infty$ operator norm bound $\|V x\|_\infty \le 3 \|x\|_\infty$ (line 1020). -/
theorem chebConjMat_mulVec_norm_le (x : Fin 2 → ℝ) :
    max |(chebConjMat.mulVec x) 0| |(chebConjMat.mulVec x) 1| ≤ 3 * max |x 0| |x 1| := by
  set X := max |x 0| |x 1|
  have hx0 : |x 0| ≤ X := le_max_left _ _
  have hx1 : |x 1| ≤ X := le_max_right _ _
  refine max_le ?_ ?_
  · simp only [chebConjMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one]
    calc
      |-2 * x 0 + 1 * x 1| ≤ |-2 * x 0| + |1 * x 1| := abs_add_le _ _
      _ = 2 * |x 0| + |x 1| := by
            rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul]
      _ ≤ 2 * X + X := by linarith
      _ = 3 * X := by ring
  · simp only [chebConjMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one]
    calc
      |2 * x 0 + 0 * x 1| = 2 * |x 0| := by
            rw [zero_mul, add_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 3 * X := by linarith [abs_nonneg (x 0)]

/-- $\ell_\infty$ operator norm bound $\|V^{-1} u\|_\infty \le 2 \|u\|_\infty$ (line 1020). -/
theorem chebConjMatInv_mulVec_norm_le (u : Fin 2 → ℝ) :
    max |(chebConjMatInv.mulVec u) 0| |(chebConjMatInv.mulVec u) 1| ≤ 2 * max |u 0| |u 1| := by
  set U := max |u 0| |u 1|
  have hu0 : |u 0| ≤ U := le_max_left _ _
  have hu1 : |u 1| ≤ U := le_max_right _ _
  refine max_le ?_ ?_
  · simp only [chebConjMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one]
    calc
      |0 * u 0 + (1 / 2) * u 1| = (1 / 2) * |u 1| := by
            rw [zero_mul, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 2 * U := by linarith [abs_nonneg (u 1)]
  · simp only [chebConjMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.val_zero, Fin.val_one]
    calc
      |1 * u 0 + 1 * u 1| ≤ |1 * u 0| + |1 * u 1| := abs_add_le _ _
      _ = |u 0| + |u 1| := by simp
      _ ≤ 2 * U := by linarith

/-- Matrix-vector step for the homogeneous backward recurrence (Equation `eqn_y`). -/
theorem chebRecMat_mulVec_step {Am : ℝ} {y : ℕ → ℝ} {m : ℕ}
    (hy : y (m - 1) = (1 + Am / (m : ℝ))⁻¹ * (-2 * y m - y (m + 1) * (1 - Am / (m : ℝ)))) :
    (chebRecMat Am m).mulVec ![y m, y (m + 1)] = ![y (m - 1), y m] := by
  ext i
  fin_cases i
  · simp [chebRecMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy]
    ring
  · simp [chebRecMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma foldl_map_succ_mat {α : Type*} [Monoid α] (f : ℕ → α) (l : ℕ) (M : α) :
    ((List.range l).map Nat.succ).foldl (fun acc j ↦ acc * f j) M =
      M * (List.range l).foldl (fun acc j ↦ acc * f (j + 1)) 1 := by
  induction l generalizing M with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, ih M, mul_assoc]

/-- Vector-matrix propagation over $l$ steps from $k + l$ down to $k$ (Equation `formula_y`). -/
theorem chebRecMat_foldl_mulVec {Am : ℝ} {y : ℕ → ℝ} (k l : ℕ)
    (hy : ∀ m : ℕ, 1 ≤ m → m ≤ k + l →
      y (m - 1) = (1 + Am / (m : ℝ))⁻¹ * (-2 * y m - y (m + 1) * (1 - Am / (m : ℝ)))) :
    ((List.range l).foldl (fun acc j ↦ acc * chebRecMat Am (k + 1 + j)) 1).mulVec
      ![y (k + l), y (k + l + 1)] = ![y k, y (k + 1)] := by
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, Matrix.one_mul]
    have hshift :
        ((List.range l).map Nat.succ).foldl (fun acc j ↦ acc * chebRecMat Am (k + 1 + j))
          (chebRecMat Am (k + 1 + 0)) =
        chebRecMat Am (k + 1) *
          (List.range l).foldl (fun acc j ↦ acc * chebRecMat Am ((k + 1) + 1 + j)) 1 := by
      have h := foldl_map_succ_mat (fun j ↦ chebRecMat Am (k + 1 + j)) l (chebRecMat Am (k + 1))
      have hfn : (fun acc j ↦ acc * chebRecMat Am (k + 1 + (j + 1))) =
          (fun acc j ↦ acc * chebRecMat Am (k + 1 + 1 + j)) := by
        funext acc j
        exact congrArg (fun m : ℕ ↦ acc * chebRecMat Am m)
          (show k + 1 + (j + 1) = k + 1 + 1 + j by omega)
      rwa [hfn] at h
    rw [hshift, ← Matrix.mulVec_mulVec]
    have hrec_ih := ih (k + 1) (fun m hm1 hm2 ↦ hy m hm1 (by omega))
    have hidx1 : k + (l + 1) = k + 1 + l := by omega
    rw [hidx1, hrec_ih]
    have hstep := chebRecMat_mulVec_step (Am := Am) (y := y) (m := k + 1)
      (hy (k + 1) (by omega) (by omega))
    simpa [Nat.add_sub_cancel] using hstep

/-- Conjugation identity for the product of $Q_{k+1} \cdots Q_{k+l}$:
$Q_{k+1} \cdots Q_{k+l} = V (R_{k+1} \cdots R_{k+l}) V^{-1}$ (Section 4.2, line 1018). -/
theorem chebRecMat_foldl_eq_conj {Am : ℝ} (hAm : 0 < Am) (k l : ℕ) :
    (List.range l).foldl (fun acc j ↦ acc * chebRecMat Am (k + 1 + j)) 1 =
      chebConjMat *
        ((List.range l).foldl (fun acc j ↦ acc * chebUpperMat Am (k + 1 + j)) 1) *
        chebConjMatInv := by
  induction l with
  | zero =>
    simp [chebConjMat_mul_inv]
  | succ l ih =>
    have hl_rec :
        (List.range (l + 1)).foldl (fun acc j ↦ acc * chebRecMat Am (k + 1 + j)) 1 =
        ((List.range l).foldl (fun acc j ↦ acc * chebRecMat Am (k + 1 + j)) 1) *
          chebRecMat Am (k + 1 + l) := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hl_upp :
        (List.range (l + 1)).foldl (fun acc j ↦ acc * chebUpperMat Am (k + 1 + j)) 1 =
        ((List.range l).foldl (fun acc j ↦ acc * chebUpperMat Am (k + 1 + j)) 1) *
          chebUpperMat Am (k + 1 + l) := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hl_rec, hl_upp, ih]
    have hden : 1 + Am / ((k + 1 + l : ℕ) : ℝ) ≠ 0 := by positivity
    rw [chebRecMat_eq_conj hden]
    calc
      (chebConjMat *
          (List.range l).foldl (fun acc j ↦ acc * chebUpperMat Am (k + 1 + j)) 1 *
          chebConjMatInv) *
          (chebConjMat * chebUpperMat Am (k + 1 + l) * chebConjMatInv)
        = chebConjMat *
            ((List.range l).foldl (fun acc j ↦ acc * chebUpperMat Am (k + 1 + j)) 1 *
              (chebConjMatInv * chebConjMat) * chebUpperMat Am (k + 1 + l)) *
            chebConjMatInv := by
              simp only [Matrix.mul_assoc]
      _ = chebConjMat *
            ((List.range l).foldl (fun acc j ↦ acc * chebUpperMat Am (k + 1 + j)) 1 *
              chebUpperMat Am (k + 1 + l)) *
            chebConjMatInv := by
              rw [chebConjMatInv_mul, Matrix.mul_one]

/-- **Backward recurrence stability bound** (Section 4.2, line 1020): for $A_m > 0$ and
$0 \le k \le N$, any solution $y$ to the homogeneous backward recurrence `\label{eqn_y}` satisfies
$\max(|y_k|, |y_{k+1}|) \le 6(1 + N - k) \max(|y_N|, |y_{N+1}|)$. -/
theorem cheb_backward_stability {Am : ℝ} (hAm : 0 < Am) {N k : ℕ} (hkN : k ≤ N) {y : ℕ → ℝ}
    (hy : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      y (m - 1) = (1 + Am / (m : ℝ))⁻¹ * (-2 * y m - y (m + 1) * (1 - Am / (m : ℝ)))) :
    max |y k| |y (k + 1)| ≤ 6 * (1 + ((N : ℝ) - (k : ℝ))) * max |y N| |y (N + 1)| := by
  let l := N - k
  have hkl : k + l = N := Nat.add_sub_of_le hkN
  have hl_cast : (l : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN
  let uN : Fin 2 → ℝ := ![y N, y (N + 1)]
  let uk : Fin 2 → ℝ := ![y k, y (k + 1)]
  let P_R := (List.range l).foldl (fun acc j ↦ acc * chebUpperMat Am (k + 1 + j)) 1
  have huk_eq : uk = chebConjMat.mulVec (P_R.mulVec (chebConjMatInv.mulVec uN)) := by
    have hfold := chebRecMat_foldl_mulVec k l (fun m hm1 hm2 ↦ hy m hm1 (by omega))
    have hN1 : y (k + l) = y N := by rw [hkl]
    have hN2 : y (k + l + 1) = y (N + 1) := by rw [hkl]
    rw [hN1, hN2] at hfold
    change ((List.range l).foldl (fun acc j ↦ acc * chebRecMat Am (k + 1 + j)) 1).mulVec uN = uk
      at hfold
    rw [← hfold, chebRecMat_foldl_eq_conj hAm k l, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hD : IsChebClassD l P_R := isChebClassD_prod_upper Am hAm k l
  have h1 := chebConjMat_mulVec_norm_le (P_R.mulVec (chebConjMatInv.mulVec uN))
  have h2 := isChebClassD_mulVec_norm_le hD (chebConjMatInv.mulVec uN)
  have h3 := chebConjMatInv_mulVec_norm_le uN
  have hl_nn : (0 : ℝ) ≤ 1 + (l : ℝ) := by positivity
  have hcomb : max |uk 0| |uk 1| ≤ 6 * (1 + (l : ℝ)) * max |uN 0| |uN 1| := by
    calc
      max |uk 0| |uk 1|
        = max |(chebConjMat.mulVec (P_R.mulVec (chebConjMatInv.mulVec uN))) 0|
            |(chebConjMat.mulVec (P_R.mulVec (chebConjMatInv.mulVec uN))) 1| := by
              rw [huk_eq]
      _ ≤ 3 * max |(P_R.mulVec (chebConjMatInv.mulVec uN)) 0|
            |(P_R.mulVec (chebConjMatInv.mulVec uN)) 1| := h1
      _ ≤ 3 * ((1 + (l : ℝ)) * max |(chebConjMatInv.mulVec uN) 0|
            |(chebConjMatInv.mulVec uN) 1|) := by gcongr
      _ ≤ 3 * ((1 + (l : ℝ)) * (2 * max |uN 0| |uN 1|)) := by gcongr
      _ = 6 * (1 + (l : ℝ)) * max |uN 0| |uN 1| := by ring
  simpa [uk, uN, hl_cast] using hcomb

end Papers.arxiv_2305_00846
