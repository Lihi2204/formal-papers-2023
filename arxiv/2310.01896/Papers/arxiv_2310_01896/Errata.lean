module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João R. Cardoso, "Computing the
   Mittag-Leffler Function of a Matrix Argument", arXiv:2310.01896,
   https://arxiv.org/abs/2310.01896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01896.Defs
public import Papers.arxiv_2310_01896.TaylorBounds
public import Papers.arxiv_2310_01896.ContourBounds
public import Papers.arxiv_2310_01896.ResolventBounds
public import Papers.arxiv_2310_01896.SchurParlettTrapezoid

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Source Discrepancy Counterexamples and Sharp Repairs (`arXiv:2310.01896`)

Formalizes concrete genuine-carrier counterexamples and sharp repairs for the four mathematical
errors present in João R. Cardoso, *Computing the Mittag-Leffler Function of a Matrix Argument*,
`arXiv:2310.01896`:

1. **Proposition 3.2 (`\label{prop-taylor-2}`, Section 3)**:
   - Printed claim: for $\|A\| < 1$, $\mu > 0$, and
     $\|A^{m+1}\| / \Gamma(\alpha(m+1)+\beta) \le \mu$, $R_m(A) \le \mu \|A\| / (1 - \|A\|)$.
   - Failure 1 (`prop32_printed_bound_false`): drops the leading $k = m+1$ term $\mu$, omitting a
     factor of $1/\|A\|$; on $A = [[1/2]] \in \mathbb{C}^{1\times 1}$ with $\alpha = 1, \beta = 2,
     m = 0, \mu = 1/4$, $R_0(A) = 2 e^{1/2} - 3 \ge 7/24 > 1/4 = \mu \|A\| / (1 - \|A\|)$.
   - Failure 2 (`prop32_gamma_monotonicity_false`): the proof claims
     $\Gamma(\alpha(m+1)+\beta) < \Gamma(\alpha(m+2)+\beta)$ for all $\alpha, \beta > 0$, which
     fails on $(0, 2)$ where $\Gamma$ is not monotone
     ($\Gamma(3/4) > \frac{3}{4}\Gamma(3/4) = \Gamma(7/4)$).
   - Sharp repair (`prop32_sharp_repair`): for $2 \le \alpha(m+1)+\beta$ and any subordinate
     matrix norm $\|\cdot\|$, $R_m(A) \le \mu / (1 - \|A\|)$.

2. **Equations `(4.9)`–`(4.10)` (`\label{der-g-2}`, `\label{bound-der-2}`, Section 4)**:
   - Printed claim: the first bracketed coefficient of $g_3(t)$ in $g''(t)$ is
     $g_1(t)g''_2(t) + 2g'_1(t)g'_2(t) + g_1(t)g''_2(t)$ with $g_1(t)g''_2(t)$ duplicated.
   - Counterexample (`eq49_printed_second_deriv_false`): at $T = 0 \in \mathbb{C}^{1\times 1}$,
     $\alpha = \beta = 1$, $r = 1, t = 0$, the printed formula evaluates to $[[(2i - 1)e]]$,
     whereas the true second derivative is $g''(0) = [[(-1 + i)e]]$.
   - Sharp repair (`eq49_sharp_repair`): replace the duplicate $g_1(t)g''_2(t)$ with
     $g''_1(t)g_2(t)$.

3. **Algorithm 5.2, Equation `(5.7)` (`\label{T-2m}`, Section 5.2)**:
   - Printed claim: $\mathcal{T}_{2m}(g) = \mathcal{T}_m(g) + \sum_{k=0}^{m-1} g(t_{2k+1})$.
   - Counterexample (`eq57_printed_trapezoid_false`): omits the $\frac{1}{2}$ rescaling of
     $\mathcal{T}_m(g)$ and the step size $\frac{\pi}{m}$ multiplying the odd-node sum; for
     $T = 0 \in \mathbb{C}^{1\times 1}$, $\alpha = \beta = 1$, $r = 1, m = 1$,
     $\mathcal{T}_2(g) = [[\pi(e^{-1} + e)]] \ne [[(2\pi + 1)e + e^{-1}]]$.
   - Sharp repair (`eq57_sharp_repair`):
     $\mathcal{T}_{2m}(g) = \frac{1}{2}\mathcal{T}_m(g) +
       \frac{\pi}{m}\sum_{k=0}^{m-1} g(t_{2k+1})$.

4. **Algorithm 5.3 (`\label{algorithm3}`, Section 5.3, Steps 3(a)–(b) vs. Steps 3(c), 4, 5)**:
   - Printed claim: Steps 3(a)–(b) set $F_{kk} = E_{\alpha,\beta}(T_{kk})$ for $1\times 1$ and
     $2\times 2$ blocks, while Step 3(c) sets $F_{kk} \approx \int_0^{2\pi} G_k(t)\,dt =
     2\pi E_{\alpha,\beta}(T_{kk})$ and Step 5 outputs $\frac{1}{2\pi} U F U^\ast$.
   - Counterexample (`alg53_printed_scaling_false`): for $A = 0 \in \mathbb{C}^{1\times 1}$ and
     $\alpha = \beta = 1$, Steps 3(a) and 5 produce $[[(2\pi)^{-1}]] \ne [[1]] = E_{1,1}(0)$.
   - Sharp repair (`alg53_sharp_repair`): scaling $1\times 1$ and $2\times 2$ blocks by $2\pi$
     (or dividing Step 3(c) by $2\pi$) restores exact recovery
     $E_{\alpha,\beta}(A) = U E_{\alpha,\beta}(T) U^\ast$.
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal Real Matrix.Norms.Elementwise

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace Papers.arxiv_2310_01896

section Erratum1_Proposition32

/-- Genuine $1\times 1$ complex matrix $A = [[1/2]]$ used in the Proposition 3.2 counterexample. -/
def errataMatHalf : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ ↦ (1 / 2 : ℂ)

/-- Elementwise supremum norm of `errataMatHalf` is $1/2$. -/
lemma norm_errataMatHalf : ‖errataMatHalf‖ = 1 / 2 := by
  simp [Matrix.norm_def, errataMatHalf]

/-- Exact evaluation of $E_{1,2}([[1/2]])$: since $E_{1,1}(z) = e^z = 1 + z E_{1,2}(z)$, we have
$E_{1,2}(1/2) = 2(e^{1/2} - 1)$. -/
lemma matrixMittagLeffler_one_two_errataMatHalf :
    matrixMittagLeffler 1 2 errataMatHalf 0 0 = 2 * (Real.exp (1 / 2) - 1) := by
  have h11 : Complex.mittagLeffler 1 1 (1 / 2 : ℂ) = Complex.exp (1 / 2 : ℂ) :=
    Complex.mittagLeffler_one_one (1 / 2 : ℂ)
  rw [matrixMittagLeffler_finOne_apply (by norm_num)]
  simp only [errataMatHalf]
  have hexp_eq : Complex.mittagLeffler 1 1 (1 / 2 : ℂ) =
      1 + (1 / 2 : ℂ) * Complex.mittagLeffler 1 2 (1 / 2 : ℂ) := by
    rw [Complex.mittagLeffler_def, Complex.mittagLeffler_def]
    have hsum : Summable fun k : ℕ ↦ (1 / 2 : ℂ) ^ k / Complex.Gamma (1 * (k : ℂ) + 1) := by
      have hnorm : Summable fun k : ℕ ↦
          ‖(1 / 2 : ℂ) ^ k / Complex.Gamma (1 * (k : ℂ) + 1)‖ := by
        simpa [norm_div, norm_pow] using
          Complex.summable_pow_div_norm_Gamma (by norm_num : (0 : ℝ) < (1 : ℂ).re) (1 : ℂ)
            (norm_nonneg (1 / 2 : ℂ))
      exact hnorm.of_norm
    rw [hsum.tsum_eq_zero_add]
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, Complex.Gamma_one, div_one]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have harg : (1 : ℂ) * ((k + 1 : ℕ) : ℂ) + 1 = (1 : ℂ) * (k : ℂ) + 2 := by
      push_cast
      ring
    rw [harg, pow_succ', mul_div_assoc]
  rw [h11] at hexp_eq
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hre : Complex.exp (1 / 2 : ℂ) = ((Real.exp (1 / 2) : ℝ) : ℂ) := by
    rw [hhalf, ← Complex.ofReal_exp]
  rw [hre] at hexp_eq
  linear_combination -2 * hexp_eq

/-- **Erratum 1(a) (`prop-taylor-2`, eq. `(3.3)` counterexample)**:
Under all standing hypotheses of Proposition 3.2 ($\alpha = 1 > 0$, $\beta = 2 > 0$, subordinate
matrix norm $\|A\| = 1/2 < 1$, $\mu = 1/4 > 0$, $m = 0$, and
$\|A^{m+1}\| / \Gamma(\alpha(m+1)+\beta) = 1/4 \le 1/4 = \mu$), the printed bound
$R_0(A) \le \mu \|A\| / (1 - \|A\|) = 1/4$ is strictly violated:
$R_0(A) = 2 e^{1/2} - 3 \ge 7/24 > 1/4$. -/
theorem prop32_printed_bound_false :
    let A : Matrix (Fin 1) (Fin 1) ℂ := errataMatHalf
    let α : ℝ := 1
    let β : ℝ := 2
    let μ : ℝ := 1 / 4
    let m : ℕ := 0
    ‖A‖ < 1 ∧ 0 < μ ∧
      ‖A ^ (m + 1)‖ / Real.Gamma (α * (m + 1) + β) ≤ μ ∧
      ¬ (‖taylorRemainder α β m A‖ ≤ μ * (‖A‖ / (1 - ‖A‖))) := by
  dsimp only
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · rw [norm_errataMatHalf]
    norm_num
  · rw [zero_add, pow_one, norm_errataMatHalf]
    have harg : (1 : ℝ) * (((0 : ℕ) : ℝ) + 1) + 2 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [harg, Real.Gamma_nat_eq_factorial]
    norm_num
  · have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial] at hexp
    norm_num at hexp
    have hg2 : (Complex.Gamma ((2 : ℝ) : ℂ))⁻¹ = (1 : ℂ) := by
      have h2 : ((2 : ℝ) : ℂ) = ((1 : ℕ) : ℂ) + 1 := by norm_num
      rw [h2, Complex.Gamma_nat_eq_factorial]
      norm_num
    have hrem : ‖taylorRemainder 1 2 0 errataMatHalf‖ = 2 * Real.exp (1 / 2) - 3 := by
      have h00 : taylorRemainder 1 2 0 errataMatHalf 0 0 =
          ((2 * Real.exp (1 / 2) - 3 : ℝ) : ℂ) := by
        rw [taylorRemainder_def, taylorPartialSum_def]
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, mul_zero,
          zero_add, Complex.ofReal_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one, matrixMittagLeffler_one_two_errataMatHalf]
        rw [hg2]
        push_cast
        ring
      have hnorm_eq : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, ‖M‖ = ‖M 0 0‖ := by
        intro M
        have hM : M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          ext i j
          fin_cases i
          fin_cases j
          simp
        have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by simp
        conv_lhs => rw [hM]
        rw [norm_smul, h1, mul_one]
      rw [hnorm_eq, h00, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hrem, norm_errataMatHalf]
    linarith

/-- **Erratum 1(b) (`prop-taylor-2` proof step)**:
The inequality $\Gamma(\alpha(m+1)+\beta) < \Gamma(\alpha(m+2)+\beta)$ claimed in the proof of
Proposition 3.2 for arbitrary $\alpha, \beta > 0$ fails on $(0, 2)$: for $\alpha = 1/2, \beta = 1/2,
m = 0$, $\Gamma(1) = 1 > \Gamma(3/2)$. -/
theorem prop32_gamma_monotonicity_false :
    ∃ (α β : ℝ) (m : ℕ), 0 < α ∧ 0 < β ∧
      ¬ (Real.Gamma (α * (m + 1) + β) < Real.Gamma (α * (m + 2) + β)) := by
  refine ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, ?_⟩
  have h1 : (1 / 2 : ℝ) * (((0 : ℕ) : ℝ) + 1) + 1 / 2 = 1 := by simp only [Nat.cast_zero]; norm_num
  have h2 : (1 / 2 : ℝ) * (((0 : ℕ) : ℝ) + 2) + 1 / 2 = 3 / 2 := by
    simp only [Nat.cast_zero]; norm_num
  rw [h1, h2, Real.Gamma_one]
  exact not_lt.mpr Real.Gamma_three_div_two_lt_one.le

/-- **Sharp repair of Proposition 3.2**:
Under the additional threshold $2 \le \alpha(m+1)+\beta$ and any subordinate matrix norm
$\|\cdot\|$, $R_m(A) \le \mu / (1 - \|A\|)$. -/
theorem prop32_sharp_repair {n : Type*} [Fintype n] [DecidableEq n]
    (normFn : Matrix n n ℂ → ℝ) [IsSubordinateMatrixNorm normFn]
    {α β μ : ℝ} (hα : 0 < α) (hβ : 0 < β) {A : Matrix n n ℂ}
    (hA : normFn A < 1) (m : ℕ)
    (hγ : 2 ≤ α * (m + 1 : ℕ) + β)
    (hm : normFn (A ^ (m + 1)) / Real.Gamma (α * (m + 1 : ℕ) + β) ≤ μ) :
    normFn (taylorRemainder α β m A) ≤ μ / (1 - normFn A) :=
  norm_taylorRemainder_le_of_term_bound_of_two_le normFn hα hβ hA m hγ hm

end Erratum1_Proposition32

section Erratum2_Equation49

/-- The erroneous printed second-derivative formula in equation `(4.9)` of `arXiv:2310.01896`,
which duplicates $g_1(t)g''_2(t)$ in place of $g''_1(t)g_2(t)$ in the first bracket. -/
def printedCauchyIntegrandDeriv2 {n : ℕ}
    (α β : ℝ) (z₀ : ℂ) (r : ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let g₁ := cauchyFactor1 r t
  let g₁' := cauchyFactor1Deriv r t
  let g₂ := cauchyFactor2 α β z₀ r t
  let g₂' := cauchyFactor2Deriv α β z₀ r t
  let g₂'' := cauchyFactor2Deriv2 α β z₀ r t
  let g₃ := cauchyFactor3 z₀ r T t
  let g₃' := cauchyFactor3Deriv z₀ r T t
  let g₃'' := cauchyFactor3Deriv2 z₀ r T t
  (g₁ * g₂'' + 2 * g₁' * g₂' + g₁ * g₂'') • g₃ +
    (2 * (g₁' * g₂ + g₁ * g₂')) • g₃' +
    (g₁ * g₂) • g₃''

/-- **Erratum 2 (`der-g-2`, eq. `(4.9)` counterexample)**:
For $T = 0 \in \mathbb{C}^{1\times 1}$, $\alpha = 1, \beta = 1$, $r = 1, t = 0$, the printed
formula `printedCauchyIntegrandDeriv2` disagrees with the true second derivative
`cauchyIntegrandDeriv2` because $g_1(0)g''_2(0) = (-1 + i)e \ne -e = g''_1(0)g_2(0)$. -/
theorem eq49_printed_second_deriv_false :
    let T : Matrix (Fin 1) (Fin 1) ℂ := 0
    printedCauchyIntegrandDeriv2 1 1 (contourCenter T) 1 T 0 ≠
      cauchyIntegrandDeriv2 1 1 (contourCenter T) 1 T 0 := by
  intro T h_eq
  rw [printedCauchyIntegrandDeriv2, cauchyIntegrandDeriv2_def] at h_eq
  have h1 := add_right_cancel (add_right_cancel h_eq)
  have h00 := congr_fun (congr_fun h1 0) 0
  have hz0 : contourCenter T = 0 := by simp [T, contourCenter_def]
  have hg3 : cauchyFactor3 (contourCenter T) 1 T 0 = 1 := by
    rw [cauchyFactor3_def, cauchyFactor1_def, hz0]
    simp [T]
  rw [hg3] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hcancel : cauchyFactor1 1 0 * cauchyFactor2Deriv2 1 1 (contourCenter T) 1 0 =
      cauchyFactor1Deriv2 1 0 * cauchyFactor2 1 1 (contourCenter T) 1 0 := by
    linear_combination h00
  have hml11 : Complex.mittagLeffler 1 1 = Complex.exp := funext Complex.mittagLeffler_one_one
  have hd1 : deriv Complex.exp = Complex.exp := funext fun z ↦ by simp
  simp only [cauchyFactor1_def, cauchyFactor1Deriv_def, cauchyFactor1Deriv2_def,
    cauchyFactor2_def, cauchyFactor2Deriv2_def, hz0,
    Complex.ofReal_zero, Complex.ofReal_one, zero_mul, Complex.exp_zero, mul_one,
    one_mul, zero_add, hml11, hd1] at hcancel
  have hexp_ne : Complex.exp 1 ≠ 0 := Complex.exp_ne_zero 1
  have hi2_ne : (Complex.I : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 Complex.I_ne_zero
  apply hi2_ne
  apply mul_left_cancel₀ hexp_ne
  linear_combination hcancel

/-- **Sharp repair of eq. `(4.9)`**:
Replacing the duplicated $g_1(t)g''_2(t)$ with $g''_1(t)g_2(t)$ yields the exact second
derivative of $g(t)$. -/
theorem eq49_sharp_repair {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {α : ℝ} (hα : 0 < α) (β : ℝ) (z₀ : ℂ) (r t : ℝ)
    (hz : ∀ i : Fin n, T i i ≠ z₀ + cauchyFactor1 r t) :
    HasDerivAt (cauchyIntegrandDeriv α β z₀ r T)
      (cauchyIntegrandDeriv2 α β z₀ r T t) t :=
  hasDerivAt_cauchyIntegrandDeriv hT hα β z₀ r t hz

end Erratum2_Equation49

section Erratum3_Equation57

/-- The erroneous printed doubling formula in Algorithm 5.2, equation `(5.7)` of
`arXiv:2310.01896`, which omits the $\frac{1}{2}$ factor in front of $\mathcal{T}_m(g)$ and the
$\frac{\pi}{m}$ step-size factor in front of the odd-node sum. -/
def printedTrapezoidalDouble {n : Type*} (g : ℝ → Matrix n n ℂ) (m : ℕ) : Matrix n n ℂ :=
  trapezoidalSum g m +
    ∑ k ∈ Finset.range m, g (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ))

/-- **Erratum 3 (`T-2m`, eq. `(5.7)` counterexample)**:
For $T = 0 \in \mathbb{C}^{1\times 1}$, $\alpha = 1, \beta = 1$, $r = 1$, and $m = 1$, the printed
formula `printedTrapezoidalDouble` evaluates to $[[(2\pi + 1)e + e^{-1}]]$, whereas
$\mathcal{T}_2(g) = [[\pi(e^{-1} + e)]]$. -/
theorem eq57_printed_trapezoid_false :
    let T : Matrix (Fin 1) (Fin 1) ℂ := 0
    let g := cauchyIntegrand 1 1 (contourCenter T) 1 T
    printedTrapezoidalDouble g 1 ≠ trapezoidalSum g 2 := by
  intro T g h_eq
  have h00 := congr_fun (congr_fun h_eq 0) 0
  have hz0 : contourCenter T = 0 := by simp [T, contourCenter_def]
  have hg_val : ∀ t : ℝ, g t 0 0 = Complex.exp (Complex.exp ((t : ℂ) * Complex.I)) := by
    intro t
    dsimp only [g]
    rw [cauchyIntegrand_def, hz0]
    let M : Matrix (Fin 1) (Fin 1) ℂ :=
      ((0 : ℂ) + (1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ) - T
    have hM00 : M 0 0 = Complex.exp ((t : ℂ) * Complex.I) := by
      simp [M, T]
    have hdet : IsUnit M.det := by
      rw [Matrix.det_fin_one, hM00]
      exact (Complex.exp_ne_zero _).isUnit
    have hmul : (M * M⁻¹) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
      rw [Matrix.mul_nonsing_inv M hdet]
    rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hM00, Matrix.one_apply_eq] at hmul
    have hinv00 : M⁻¹ 0 0 = (Complex.exp ((t : ℂ) * Complex.I))⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    change (((1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I) *
      Complex.mittagLeffler 1 1 (0 + (1 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) • M⁻¹) 0 0 = _
    rw [Matrix.smul_apply, smul_eq_mul, hinv00]
    simp only [one_mul, zero_add, Complex.mittagLeffler_one_one]
    rw [mul_comm (Complex.exp _), mul_inv_cancel_right₀ (Complex.exp_ne_zero _)]
  dsimp only [printedTrapezoidalDouble] at h00
  rw [trapezoidalSum_def, trapezoidalSum_def] at h00
  simp only [Finset.range_one, Finset.sum_singleton, Finset.sum_range_succ,
    Nat.cast_one, Nat.cast_ofNat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hg_val] at h00
  have h2pi : ((2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / 1 : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I := by
    push_cast
    ring
  have h2pi' : ((2 * Real.pi * ((1 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I := by
    push_cast
    ring
  have hpi : ((2 * Real.pi * ((2 * 0 + 1 : ℕ) : ℝ) / ((2 * 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
      Real.pi * Complex.I := by
    push_cast
    ring
  have hpi' : ((2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * Complex.I =
      Real.pi * Complex.I := by
    push_cast
    ring
  rw [h2pi, h2pi', hpi, hpi', Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I] at h00
  have hre := congr_arg Complex.re h00
  have h1 : (2 * Real.pi / 1 : ℝ) = 2 * Real.pi := by ring
  have h2 : (2 * Real.pi / 2 : ℝ) = Real.pi := by ring
  rw [h1, h2] at hre
  rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hre
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hre
  have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
  have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_neg_lt : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  nlinarith

/-- **Sharp repair of eq. `(5.7)`**:
$\mathcal{T}_{2m}(g) = \frac{1}{2}\mathcal{T}_m(g) + \frac{\pi}{m}\sum_{k=0}^{m-1} g(t_{2k+1})$. -/
theorem eq57_sharp_repair {n : Type*} (g : ℝ → Matrix n n ℂ) (m : ℕ) :
    trapezoidalSum g (2 * m) =
      ((1 / 2 : ℝ) : ℂ) • trapezoidalSum g m +
        ((Real.pi / (m : ℝ) : ℝ) : ℂ) •
          ∑ k ∈ Finset.range m,
            g (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) :=
  trapezoidalSum_two_mul g m

end Erratum3_Equation57

section Erratum4_Algorithm53

/-- Unscaled $1\times 1$ output of Algorithm 5.3 (`\label{algorithm3}`), where Step 3(a) sets
$F_{11} = E_{\alpha,\beta}(T_{11})$ without the $2\pi$ factor assumed by Step 5
($E_{\alpha,\beta}(A) \approx \frac{1}{2\pi} U F U^\ast$). -/
def printedAlg53FinOneOutput (α β : ℝ) (U : Matrix.unitaryGroup (Fin 1) ℂ)
    (T : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  let F : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ Complex.mittagLeffler α β (T 0 0)
  ((1 / (2 * Real.pi) : ℝ) : ℂ) • schurReconstruct U F

/-- **Erratum 4 (`algorithm3`, Steps 3(a)–(b) vs. Steps 3(c), 4, 5 counterexample)**:
For $A = T = 0 \in \mathbb{C}^{1\times 1}$, $U = I_1$, and $\alpha = \beta = 1$, Algorithm 5.3
produces $\frac{1}{2\pi} [[1]] \ne [[1]] = E_{1,1}(0)$. -/
theorem alg53_printed_scaling_false :
    printedAlg53FinOneOutput 1 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) ≠
      matrixMittagLeffler 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro h_eq
  have hF : (fun _ _ : Fin 1 ↦
      Complex.mittagLeffler ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0)) =
      matrixMittagLeffler 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    change Complex.mittagLeffler ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) =
      matrixMittagLeffler 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    rw [matrixMittagLeffler_finOne_apply (by norm_num)]
  have h00 : printedAlg53FinOneOutput 1 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      matrixMittagLeffler 1 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 :=
    congr_fun (congr_fun h_eq 0) 0
  simp only [printedAlg53FinOneOutput, hF] at h00
  rw [schurReconstruct_exact (by norm_num) 1 (A := (0 : Matrix (Fin 1) (Fin 1) ℂ)) (by simp)] at h00
  have hml0 : Complex.mittagLeffler ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) 0 = 1 := by simp
  simp only [Matrix.smul_apply, smul_eq_mul,
    matrixMittagLeffler_finOne_apply (by norm_num : (0 : ℝ) < 1),
    Matrix.zero_apply, hml0, mul_one] at h00
  have hre := congr_arg Complex.re h00
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  have hpi : 4 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hlt : 1 / (2 * Real.pi) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- **Sharp repair of Algorithm 5.3**:
Scaling the $1\times 1$ diagonal block by $2\pi$ (so $F_{11} = 2\pi E_{\alpha,\beta}(T_{11})$,
matching Step 3(c) and Step 4) makes Step 5 recover $E_{\alpha,\beta}(A)$ exactly. -/
theorem alg53_sharp_repair {α : ℝ} (hα : 0 < α) (β : ℝ)
    {U : Matrix.unitaryGroup (Fin 1) ℂ} {A T : Matrix (Fin 1) (Fin 1) ℂ}
    (hA : A = (U : Matrix (Fin 1) (Fin 1) ℂ) * T * (U : Matrix (Fin 1) (Fin 1) ℂ)ᴴ) :
    let F : Matrix (Fin 1) (Fin 1) ℂ :=
      ((2 * Real.pi : ℝ) : ℂ) • (fun _ _ : Fin 1 ↦ Complex.mittagLeffler α β (T 0 0))
    ((1 / (2 * Real.pi) : ℝ) : ℂ) • schurReconstruct U F = matrixMittagLeffler α β A := by
  dsimp only
  have hF : (((2 * Real.pi : ℝ) : ℂ) •
      (fun _ _ : Fin 1 ↦ Complex.mittagLeffler α β (T 0 0))) =
      ((2 * Real.pi : ℝ) : ℂ) • matrixMittagLeffler α β T := by
    ext i j
    fin_cases i
    fin_cases j
    change ((2 * Real.pi : ℝ) : ℂ) * Complex.mittagLeffler α β (T 0 0) =
      ((2 * Real.pi : ℝ) : ℂ) * matrixMittagLeffler α β T 0 0
    rw [matrixMittagLeffler_finOne_apply hα]
  rw [hF, schurReconstruct_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul]
  have hpi : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by
    field_simp [Real.pi_ne_zero]
  rw [hpi, Complex.ofReal_one, one_smul, ← schurReconstruct_def]
  exact schurReconstruct_exact hα β hA

end Erratum4_Algorithm53

end Papers.arxiv_2310_01896
