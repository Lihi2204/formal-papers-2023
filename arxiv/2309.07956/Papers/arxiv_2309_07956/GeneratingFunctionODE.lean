module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2309_07956.GeneratingFunctionSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Non-Slater Ansatz Generating Function ODE and Analytic Taylor-Coefficient Uniqueness

Closed-form integral representation of the non-Slater ansatz generating function
$F(x_1, \dots, x_k)$ and its rescaled univariate trajectory $f(\lambda) = F(x_1\lambda, \dots,
x_k\lambda^k)$ from Theorem 3 (`arXiv:2309.07956v1`, main text Eq. (21) and Appendix I
Eqs. (83), (95)–(100)), together with local smoothness on $(-\delta, \delta)$ and the iterated
derivative Taylor-coefficient uniqueness theorem identifying `ansatzScaledFunc` with
`degreeTaylorCoeff` and `wickTaylorCoeff`.
-/

public section

namespace Papers.arxiv_2309_07956

/-! ### 1. Rescaled polynomial, parity decomposition, and local positivity -/

section AnsatzPolynomials

variable {k : ℕ}

/-- The rescaled polynomial $p(\mu) = \sum_{k'=1}^k x_{k'} \mu^{k'}$ (Appendix I, Eq. (96)). -/
def ansatzPoly (x : Fin k → ℝ) (μ : ℝ) : ℝ := ∑ i : Fin k, x i * μ ^ ((i : ℕ) + 1)
/-- Function-valued defining equation for `ansatzPoly`. -/
theorem ansatzPoly_def (x : Fin k → ℝ) :
    ansatzPoly x = fun μ ↦ ∑ i : Fin k, x i * μ ^ ((i : ℕ) + 1) := by ext μ; rw [ansatzPoly]
/-- Pointwise evaluation formula for `ansatzPoly`. -/
@[simp] theorem ansatzPoly_apply (x : Fin k → ℝ) (μ : ℝ) :
    ansatzPoly x μ = ∑ i : Fin k, x i * μ ^ ((i : ℕ) + 1) := by rw [ansatzPoly]

/-- The antisymmetric part $a(\mu) = x_1 \mu + x_3 \mu^3 + \dots$ of $p(\mu)$
(Appendix I, Eq. (97)). -/
def ansatzOddPoly (x : Fin k → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Odd ((i : ℕ) + 1)), x i * μ ^ ((i : ℕ) + 1)
/-- Function-valued defining equation for `ansatzOddPoly`. -/
theorem ansatzOddPoly_def (x : Fin k → ℝ) : ansatzOddPoly x = fun μ ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Odd ((i : ℕ) + 1)),
      x i * μ ^ ((i : ℕ) + 1) := by ext μ; rw [ansatzOddPoly]
/-- Pointwise evaluation formula for `ansatzOddPoly`. -/
@[simp] theorem ansatzOddPoly_apply (x : Fin k → ℝ) (μ : ℝ) : ansatzOddPoly x μ =
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Odd ((i : ℕ) + 1)),
      x i * μ ^ ((i : ℕ) + 1) := by rw [ansatzOddPoly]

/-- The shifted symmetric part $s(\mu) = \frac{1}{2} + x_2 \mu^2 + x_4 \mu^4 + \dots$ of
$p(\mu)$ (Appendix I, Eq. (97)). -/
noncomputable def ansatzEvenPoly (x : Fin k → ℝ) (μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Even ((i : ℕ) + 1)), x i * μ ^ ((i : ℕ) + 1)
/-- Function-valued defining equation for `ansatzEvenPoly`. -/
theorem ansatzEvenPoly_def (x : Fin k → ℝ) : ansatzEvenPoly x = fun μ ↦ (1 / 2 : ℝ) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Even ((i : ℕ) + 1)),
      x i * μ ^ ((i : ℕ) + 1) := by ext μ; rw [ansatzEvenPoly]
/-- Pointwise evaluation formula for `ansatzEvenPoly`. -/
@[simp] theorem ansatzEvenPoly_apply (x : Fin k → ℝ) (μ : ℝ) : ansatzEvenPoly x μ = (1 / 2 : ℝ) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Even ((i : ℕ) + 1)),
      x i * μ ^ ((i : ℕ) + 1) := by rw [ansatzEvenPoly]

/-- The derivative $a'(\mu) = x_1 + 3 x_3 \mu^2 + 5 x_5 \mu^4 + \dots$ of `ansatzOddPoly`. -/
def ansatzOddDeriv (x : Fin k → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Odd ((i : ℕ) + 1)),
    (((i : ℕ) + 1 : ℕ) : ℝ) * x i * μ ^ (i : ℕ)
/-- Function-valued defining equation for `ansatzOddDeriv`. -/
theorem ansatzOddDeriv_def (x : Fin k → ℝ) : ansatzOddDeriv x = fun μ ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Odd ((i : ℕ) + 1)),
      (((i : ℕ) + 1 : ℕ) : ℝ) * x i * μ ^ (i : ℕ) := by ext μ; rw [ansatzOddDeriv]
/-- Pointwise evaluation formula for `ansatzOddDeriv`. -/
@[simp] theorem ansatzOddDeriv_apply (x : Fin k → ℝ) (μ : ℝ) : ansatzOddDeriv x μ =
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Odd ((i : ℕ) + 1)),
      (((i : ℕ) + 1 : ℕ) : ℝ) * x i * μ ^ (i : ℕ) := by rw [ansatzOddDeriv]

/-- The derivative $s'(\mu) = 2 x_2 \mu + 4 x_4 \mu^3 + \dots$ of `ansatzEvenPoly`. -/
def ansatzEvenDeriv (x : Fin k → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Even ((i : ℕ) + 1)),
    (((i : ℕ) + 1 : ℕ) : ℝ) * x i * μ ^ (i : ℕ)
/-- Function-valued defining equation for `ansatzEvenDeriv`. -/
theorem ansatzEvenDeriv_def (x : Fin k → ℝ) : ansatzEvenDeriv x = fun μ ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Even ((i : ℕ) + 1)),
      (((i : ℕ) + 1 : ℕ) : ℝ) * x i * μ ^ (i : ℕ) := by ext μ; rw [ansatzEvenDeriv]
/-- Pointwise evaluation formula for `ansatzEvenDeriv`. -/
@[simp] theorem ansatzEvenDeriv_apply (x : Fin k → ℝ) (μ : ℝ) : ansatzEvenDeriv x μ =
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ Even ((i : ℕ) + 1)),
      (((i : ℕ) + 1 : ℕ) : ℝ) * x i * μ ^ (i : ℕ) := by rw [ansatzEvenDeriv]

/-- The derivative $p'(\mu) = \sum_{k'=1}^k k' x_{k'} \mu^{k'-1}$ of `ansatzPoly`. -/
def ansatzPolyDeriv (x : Fin k → ℝ) (μ : ℝ) : ℝ :=
  ∑ i : Fin k, (((i : ℕ) + 1 : ℕ) : ℝ) * x i * μ ^ (i : ℕ)
/-- Function-valued defining equation for `ansatzPolyDeriv`. -/
theorem ansatzPolyDeriv_def (x : Fin k → ℝ) : ansatzPolyDeriv x = fun μ ↦
    ∑ i : Fin k, (((i : ℕ) + 1 : ℕ) : ℝ) * x i * μ ^ (i : ℕ) := by ext μ; rw [ansatzPolyDeriv]
/-- Pointwise evaluation formula for `ansatzPolyDeriv`. -/
@[simp] theorem ansatzPolyDeriv_apply (x : Fin k → ℝ) (μ : ℝ) : ansatzPolyDeriv x μ =
    ∑ i : Fin k, (((i : ℕ) + 1 : ℕ) : ℝ) * x i * μ ^ (i : ℕ) := by rw [ansatzPolyDeriv]

private lemma filter_not_odd_eq_filter_even :
    Finset.univ.filter (fun i : Fin k ↦ ¬Odd ((i : ℕ) + 1)) =
      Finset.univ.filter (fun i : Fin k ↦ Even ((i : ℕ) + 1)) := by
  ext i; simp [Nat.not_odd_iff_even]

/-- Decomposition of $p(\mu)$ into $a(\mu) + (s(\mu) - 1/2)$ (Appendix I, Eqs. (96)–(97)). -/
theorem ansatzPoly_eq_odd_add_even (x : Fin k → ℝ) (μ : ℝ) :
    ansatzPoly x μ = ansatzOddPoly x μ + (ansatzEvenPoly x μ - 1 / 2) := by
  rw [ansatzPoly_apply, ansatzOddPoly_apply, ansatzEvenPoly_apply, add_sub_cancel_left,
    ← filter_not_odd_eq_filter_even, Finset.sum_filter_add_sum_filter_not]

/-- Decomposition of $p'(\mu)$ into $a'(\mu) + s'(\mu)$. -/
theorem ansatzPolyDeriv_eq_odd_add_even (x : Fin k → ℝ) (μ : ℝ) :
    ansatzPolyDeriv x μ = ansatzOddDeriv x μ + ansatzEvenDeriv x μ := by
  rw [ansatzPolyDeriv_apply, ansatzOddDeriv_apply, ansatzEvenDeriv_apply,
    ← filter_not_odd_eq_filter_even, Finset.sum_filter_add_sum_filter_not]

/-- The polynomial $a(\mu)$ is odd: $a(-\mu) = -a(\mu)$. -/
theorem ansatzOddPoly_neg (x : Fin k → ℝ) (μ : ℝ) :
    ansatzOddPoly x (-μ) = -ansatzOddPoly x μ := by
  rw [ansatzOddPoly_apply, ansatzOddPoly_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.neg_pow, mul_neg]

/-- The polynomial $s(\mu)$ is even: $s(-\mu) = s(\mu)$. -/
theorem ansatzEvenPoly_neg (x : Fin k → ℝ) (μ : ℝ) :
    ansatzEvenPoly x (-μ) = ansatzEvenPoly x μ := by
  rw [ansatzEvenPoly_apply, ansatzEvenPoly_apply]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.neg_pow]

/-- The derivative $a'(\mu)$ is even: $a'(-\mu) = a'(\mu)$. -/
theorem ansatzOddDeriv_neg (x : Fin k → ℝ) (μ : ℝ) :
    ansatzOddDeriv x (-μ) = ansatzOddDeriv x μ := by
  rw [ansatzOddDeriv_apply, ansatzOddDeriv_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have heven : Even (i : ℕ) :=
    Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (Finset.mem_filter.mp hi).2)
  rw [heven.neg_pow]

/-- The derivative $s'(\mu)$ is odd: $s'(-\mu) = -s'(\mu)$. -/
theorem ansatzEvenDeriv_neg (x : Fin k → ℝ) (μ : ℝ) :
    ansatzEvenDeriv x (-μ) = -ansatzEvenDeriv x μ := by
  rw [ansatzEvenDeriv_apply, ansatzEvenDeriv_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hodd : Odd (i : ℕ) :=
    Nat.not_even_iff_odd.mp (Nat.even_add_one.mp (Finset.mem_filter.mp hi).2)
  rw [hodd.neg_pow, mul_neg]

/-- Value of $s(0)$: $s(0) = 1/2$. -/
theorem ansatzEvenPoly_zero (x : Fin k → ℝ) : ansatzEvenPoly x 0 = 1 / 2 := by
  rw [ansatzEvenPoly_apply]; simp

/-- Value of $s(\mu)$ at $\mathbf{x} = \mathbf{0}$. -/
theorem ansatzEvenPoly_zero_vec (μ : ℝ) : ansatzEvenPoly (0 : Fin k → ℝ) μ = 1 / 2 := by
  rw [ansatzEvenPoly_apply]; simp

/-- Value of $a'(\mu)$ at $\mathbf{x} = \mathbf{0}$. -/
theorem ansatzOddDeriv_zero_vec (μ : ℝ) : ansatzOddDeriv (0 : Fin k → ℝ) μ = 0 := by
  rw [ansatzOddDeriv_apply]; simp

private lemma hasDerivAt_monomial_term (c : ℝ) (n : ℕ) (μ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ (n + 1)) ((((n + 1 : ℕ) : ℝ) * c) * μ ^ n) μ := by
  convert (hasDerivAt_pow (n + 1) μ).const_mul c using 1
  simp only [Nat.add_sub_cancel]; ring

/-- The derivative of `ansatzOddPoly x` at `μ` is `ansatzOddDeriv x μ`. -/
theorem hasDerivAt_ansatzOddPoly (x : Fin k → ℝ) (μ : ℝ) :
    HasDerivAt (ansatzOddPoly x) (ansatzOddDeriv x μ) μ := by
  rw [ansatzOddPoly_def, ansatzOddDeriv_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_monomial_term (x i) (i : ℕ) μ

/-- The derivative of `ansatzEvenPoly x` at `μ` is `ansatzEvenDeriv x μ`. -/
theorem hasDerivAt_ansatzEvenPoly (x : Fin k → ℝ) (μ : ℝ) :
    HasDerivAt (ansatzEvenPoly x) (ansatzEvenDeriv x μ) μ := by
  rw [ansatzEvenPoly_def, ansatzEvenDeriv_apply]
  exact (HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_monomial_term (x i) (i : ℕ) μ).const_add (1 / 2 : ℝ)

/-- The derivative of `ansatzPoly x` at `μ` is `ansatzPolyDeriv x μ`. -/
theorem hasDerivAt_ansatzPoly (x : Fin k → ℝ) (μ : ℝ) :
    HasDerivAt (ansatzPoly x) (ansatzPolyDeriv x μ) μ := by
  rw [ansatzPoly_def, ansatzPolyDeriv_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_monomial_term (x i) (i : ℕ) μ

/-- Continuity of `ansatzOddDeriv x`. -/
theorem continuous_ansatzOddDeriv (x : Fin k → ℝ) : Continuous (ansatzOddDeriv x) := by
  rw [ansatzOddDeriv_def]; fun_prop

/-- Continuity of `ansatzEvenPoly x`. -/
theorem continuous_ansatzEvenPoly (x : Fin k → ℝ) : Continuous (ansatzEvenPoly x) := by
  rw [ansatzEvenPoly_def]; fun_prop

/-- Arbitrary-order smoothness of `ansatzOddDeriv x`. -/
theorem contDiff_ansatzOddDeriv (x : Fin k → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (ansatzOddDeriv x) := by
  rw [ansatzOddDeriv_def]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)

/-- Arbitrary-order smoothness of `ansatzEvenPoly x`. -/
theorem contDiff_ansatzEvenPoly (x : Fin k → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (ansatzEvenPoly x) := by
  rw [ansatzEvenPoly_def]
  exact contDiff_const.add (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _))

/-- Arbitrary-order smoothness of `ansatzPolyDeriv x`. -/
theorem contDiff_ansatzPolyDeriv (x : Fin k → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (ansatzPolyDeriv x) := by
  rw [ansatzPolyDeriv_def]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)

/-- For any `x : Fin k → ℝ`, since $2 s(0) = 1 > 0$ and $s$ is continuous, there exists
$\delta > 0$ such that $2 s(\mu) > 0$ on $(-\delta, \delta)$. -/
theorem exists_pos_ansatzEvenPoly_pos (x : Fin k → ℝ) :
    ∃ δ > 0, ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ := by
  have hopen : IsOpen {μ : ℝ | 0 < 2 * ansatzEvenPoly x μ} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_ansatzEvenPoly x))
  have hmem : (0 : ℝ) ∈ {μ : ℝ | 0 < 2 * ansatzEvenPoly x μ} := by simp
  rcases Metric.isOpen_iff.mp hopen 0 hmem with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun μ hμ ↦ hball ?_⟩
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]

end AnsatzPolynomials

/-! ### 2. Closed-form generating function, scaling, and local/global ODEs -/

section ClosedFormGeneratingFunction

variable {k : ℕ}

/-- The closed-form rescaled generating function from Appendix I, Eq. (99):
$$f(\lambda) = \sqrt{2 s(\lambda)}
  \exp\left(\int_0^\lambda \frac{a'(\mu)}{2 s(\mu)} d\mu\right).$$ -/
noncomputable def ansatzScaledFunc (x : Fin k → ℝ) (lam : ℝ) : ℝ :=
  Real.sqrt (2 * ansatzEvenPoly x lam) *
    Real.exp (∫ μ in (0 : ℝ)..lam, ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ))
/-- Function-valued defining equation for `ansatzScaledFunc`. -/
theorem ansatzScaledFunc_def (x : Fin k → ℝ) : ansatzScaledFunc x = fun lam ↦
    Real.sqrt (2 * ansatzEvenPoly x lam) *
      Real.exp (∫ μ in (0 : ℝ)..lam, ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)) := by
  ext lam; rw [ansatzScaledFunc]
/-- Pointwise evaluation formula for `ansatzScaledFunc`. -/
@[simp] theorem ansatzScaledFunc_apply (x : Fin k → ℝ) (lam : ℝ) : ansatzScaledFunc x lam =
    Real.sqrt (2 * ansatzEvenPoly x lam) *
      Real.exp (∫ μ in (0 : ℝ)..lam, ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)) := by
  rw [ansatzScaledFunc]

/-- The closed-form non-Slater ansatz generating function $F(x_1, \dots, x_k) = f(1)$
from main text Eq. (21) and Appendix I Eqs. (83) and (100). -/
noncomputable def ansatzFunc (x : Fin k → ℝ) : ℝ := ansatzScaledFunc x 1
/-- Function-valued defining equation for `ansatzFunc`. -/
theorem ansatzFunc_def : (ansatzFunc : (Fin k → ℝ) → ℝ) = fun x ↦ ansatzScaledFunc x 1 := by
  ext x; rw [ansatzFunc]
/-- Pointwise evaluation formula for `ansatzFunc`. -/
@[simp] theorem ansatzFunc_apply (x : Fin k → ℝ) : ansatzFunc x = ansatzScaledFunc x 1 := by
  rw [ansatzFunc]
/-- Explicit integral formula for $F(x_1, \dots, x_k)$ (Eqs. (21), (83), (100)). -/
theorem ansatzFunc_eq (x : Fin k → ℝ) : ansatzFunc x = Real.sqrt (2 * ansatzEvenPoly x 1) *
    Real.exp (∫ μ in (0 : ℝ)..1, ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)) := by
  rw [ansatzFunc, ansatzScaledFunc]

/-- Initial condition $f(0) = 1$ at $\lambda = 0$ (Appendix I). -/
theorem ansatzScaledFunc_zero (x : Fin k → ℝ) : ansatzScaledFunc x 0 = 1 := by simp
/-- Initial condition $F(0, \dots, 0) = 1$ (Appendix I). -/
theorem ansatzFunc_zero : ansatzFunc (0 : Fin k → ℝ) = 1 := by simp

private lemma ansatzEvenPoly_scaled_eq (x : Fin k → ℝ) (lam μ : ℝ) :
    ansatzEvenPoly (fun i ↦ x i * lam ^ ((i : ℕ) + 1)) μ = ansatzEvenPoly x (lam * μ) := by
  rw [ansatzEvenPoly_apply, ansatzEvenPoly_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← mul_pow]

private lemma ansatzOddDeriv_scaled_eq (x : Fin k → ℝ) (lam μ : ℝ) :
    ansatzOddDeriv (fun i ↦ x i * lam ^ ((i : ℕ) + 1)) μ =
      lam * ansatzOddDeriv x (lam * μ) := by
  rw [ansatzOddDeriv_apply, ansatzOddDeriv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', mul_pow]; ring

/-- Scaling identity $f(\lambda) = F(x_1 \lambda, x_2 \lambda^2, \dots, x_k \lambda^k)$ for all
parameters `x : Fin k → ℝ` and all `lam : ℝ`. -/
theorem ansatzScaledFunc_eq_ansatzFunc_scaled (x : Fin k → ℝ) (lam : ℝ) :
    ansatzScaledFunc x lam = ansatzFunc (fun i ↦ x i * lam ^ ((i : ℕ) + 1)) := by
  rw [ansatzScaledFunc_apply, ansatzFunc_eq, ansatzEvenPoly_scaled_eq, mul_one]
  congr 2
  have hint_eq :
      (∫ μ in (0 : ℝ)..1, ansatzOddDeriv (fun i ↦ x i * lam ^ ((i : ℕ) + 1)) μ /
          (2 * ansatzEvenPoly (fun i ↦ x i * lam ^ ((i : ℕ) + 1)) μ)) =
        ∫ μ in (0 : ℝ)..1,
          lam * (ansatzOddDeriv x (lam * μ) / (2 * ansatzEvenPoly x (lam * μ))) :=
    intervalIntegral.integral_congr fun μ _ ↦ by
      rw [ansatzOddDeriv_scaled_eq, ansatzEvenPoly_scaled_eq, mul_div_assoc']
  rw [hint_eq, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (fun t ↦ ansatzOddDeriv x t / (2 * ansatzEvenPoly x t)) lam (a := (0 : ℝ)) (b := 1)
  simp only [smul_eq_mul, mul_zero, mul_one] at hcomp
  exact hcomp.symm

/-- For $k = 1$, the rescaled generating function reduces to $f(\lambda) = e^{x_1 \lambda}$. -/
theorem ansatzScaledFunc_fin_one (x : Fin 1 → ℝ) (lam : ℝ) :
    ansatzScaledFunc x lam = Real.exp (x 0 * lam) := by
  have heven : ∀ μ : ℝ, 2 * ansatzEvenPoly x μ = 1 := fun μ ↦ by
    have hf : Finset.univ.filter (fun i : Fin 1 ↦ Even ((i : ℕ) + 1)) = ∅ := by decide
    rw [ansatzEvenPoly_apply, hf]; norm_num
  have hodd : ∀ μ : ℝ, ansatzOddDeriv x μ = x 0 := fun μ ↦ by
    have hf : Finset.univ.filter (fun i : Fin 1 ↦ Odd ((i : ℕ) + 1)) = {0} := by decide
    rw [ansatzOddDeriv_apply, hf, Finset.sum_singleton]; simp
  rw [ansatzScaledFunc_apply, heven lam, Real.sqrt_one, one_mul]
  simp_rw [hodd, heven, div_one, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm]

/-- For $k = 1$, the non-Slater generating function reduces to $F(x_1) = e^{x_1}$. -/
theorem ansatzFunc_fin_one (x : Fin 1 → ℝ) : ansatzFunc x = Real.exp (x 0) := by
  rw [ansatzFunc_apply, ansatzScaledFunc_fin_one, mul_one]

/-- Local positivity of `ansatzScaledFunc x lam` on `(-δ, δ)`. -/
theorem ansatzScaledFunc_pos_on (x : Fin k → ℝ) {δ : ℝ}
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-δ) δ) : 0 < ansatzScaledFunc x lam := by
  rw [ansatzScaledFunc_apply]; exact mul_pos (Real.sqrt_pos.mpr (hpos lam hlam)) (Real.exp_pos _)

/-- Local nonvanishing of `ansatzScaledFunc x lam` on `(-δ, δ)`. -/
theorem ansatzScaledFunc_ne_zero_on (x : Fin k → ℝ) {δ : ℝ}
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-δ) δ) : ansatzScaledFunc x lam ≠ 0 :=
  (ansatzScaledFunc_pos_on x hpos hlam).ne'

/-- Global positivity of `ansatzScaledFunc x lam`. -/
theorem ansatzScaledFunc_pos (x : Fin k → ℝ) (lam : ℝ)
    (hpos : ∀ μ, 0 < 2 * ansatzEvenPoly x μ) : 0 < ansatzScaledFunc x lam :=
  ansatzScaledFunc_pos_on (δ := |lam| + 1) x (fun μ _ ↦ hpos μ)
    ⟨by linarith [neg_abs_le lam], by linarith [le_abs_self lam]⟩

/-- Global nonvanishing of `ansatzScaledFunc x lam`. -/
theorem ansatzScaledFunc_ne_zero (x : Fin k → ℝ) (lam : ℝ)
    (hpos : ∀ μ, 0 < 2 * ansatzEvenPoly x μ) : ansatzScaledFunc x lam ≠ 0 :=
  (ansatzScaledFunc_pos x lam hpos).ne'

/-- Local functional reflection identity $f(\lambda) f(-\lambda) = 2 s(\lambda)$ on `(-δ, δ)`. -/
theorem ansatzScaledFunc_mul_neg_on (x : Fin k → ℝ) {δ : ℝ} (_hδ : 0 < δ)
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-δ) δ) :
    ansatzScaledFunc x lam * ansatzScaledFunc x (-lam) = 2 * ansatzEvenPoly x lam := by
  rw [ansatzScaledFunc_apply, ansatzScaledFunc_apply, ansatzEvenPoly_neg]
  have hint_neg :
      (∫ μ in (0 : ℝ)..(-lam), ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)) =
        -(∫ μ in (0 : ℝ)..lam, ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun μ ↦ ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)) (a := (0 : ℝ)) (b := -lam)
    simp only [ansatzOddDeriv_neg, ansatzEvenPoly_neg, neg_neg, neg_zero] at hcomp
    rw [hcomp, intervalIntegral.integral_symm]
  calc
    Real.sqrt (2 * ansatzEvenPoly x lam) *
        Real.exp (∫ μ in (0 : ℝ)..lam, ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)) *
      (Real.sqrt (2 * ansatzEvenPoly x lam) *
        Real.exp (∫ μ in (0 : ℝ)..(-lam), ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ))) =
      (Real.sqrt (2 * ansatzEvenPoly x lam) * Real.sqrt (2 * ansatzEvenPoly x lam)) *
        (Real.exp (∫ μ in (0 : ℝ)..lam, ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)) *
          Real.exp (∫ μ in (0 : ℝ)..(-lam), ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ))) := by
      ring
    _ = 2 * ansatzEvenPoly x lam := by
      rw [Real.mul_self_sqrt (hpos lam hlam).le, ← Real.exp_add, hint_neg, add_neg_cancel,
        Real.exp_zero, mul_one]

/-- Functional reflection identity $f(\lambda) f(-\lambda) = 2 s(\lambda)$ (Appendix I). -/
theorem ansatzScaledFunc_mul_neg (x : Fin k → ℝ) (lam : ℝ)
    (hpos : ∀ μ, 0 < 2 * ansatzEvenPoly x μ) :
    ansatzScaledFunc x lam * ansatzScaledFunc x (-lam) = 2 * ansatzEvenPoly x lam :=
  ansatzScaledFunc_mul_neg_on (δ := |lam| + 1) x (by positivity) (fun μ _ ↦ hpos μ)
    ⟨by linarith [neg_abs_le lam], by linarith [le_abs_self lam]⟩

/-- Local differential identity $\frac{d}{d\lambda}(f(\lambda) f(-\lambda)) = 2 s'(\lambda)$ on
`(-δ, δ)`. -/
theorem hasDerivAt_ansatzScaledFunc_mul_neg_on (x : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-δ) δ) :
    HasDerivAt (fun t ↦ ansatzScaledFunc x t * ansatzScaledFunc x (-t))
      (2 * ansatzEvenDeriv x lam) lam := by
  have hev : (fun t ↦ ansatzScaledFunc x t * ansatzScaledFunc x (-t)) =ᶠ[nhds lam]
      fun t ↦ 2 * ansatzEvenPoly x t :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hlam) fun t ht ↦
      ansatzScaledFunc_mul_neg_on x hδ hpos ht
  exact ((hasDerivAt_ansatzEvenPoly x lam).const_mul 2).congr_of_eventuallyEq hev

/-- Differential identity $\frac{d}{d\lambda}(f(\lambda) f(-\lambda)) = 2 s'(\lambda)$
(Appendix I, Eq. (98)). -/
theorem hasDerivAt_ansatzScaledFunc_mul_neg (x : Fin k → ℝ) (lam : ℝ)
    (hpos : ∀ μ, 0 < 2 * ansatzEvenPoly x μ) :
    HasDerivAt (fun t ↦ ansatzScaledFunc x t * ansatzScaledFunc x (-t))
      (2 * ansatzEvenDeriv x lam) lam :=
  hasDerivAt_ansatzScaledFunc_mul_neg_on (δ := |lam| + 1) x (by positivity) (fun μ _ ↦ hpos μ)
    ⟨by linarith [neg_abs_le lam], by linarith [le_abs_self lam]⟩

private lemma uIcc_zero_subset_Ioo {δ lam : ℝ} (hδ : 0 < δ) (hlam : lam ∈ Set.Ioo (-δ) δ) :
    Set.uIcc (0 : ℝ) lam ⊆ Set.Ioo (-δ) δ := fun _ hμ ↦ by
  rw [Set.uIcc, Set.mem_Icc] at hμ
  exact ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr hδ) hlam.1) hμ.1,
    lt_of_le_of_lt hμ.2 (max_lt hδ hlam.2)⟩

private lemma hasDerivAt_integral_ansatzOddDeriv_div (x : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-δ) δ) :
    HasDerivAt (fun t ↦ ∫ μ in (0 : ℝ)..t, ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ))
      (ansatzOddDeriv x lam / (2 * ansatzEvenPoly x lam)) lam := by
  let g : ℝ → ℝ := fun μ ↦ ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)
  have hg_cont : ContinuousOn g (Set.Ioo (-δ) δ) :=
    (continuous_ansatzOddDeriv x).continuousOn.div
      (continuous_const.mul (continuous_ansatzEvenPoly x)).continuousOn
      fun μ hμ ↦ (hpos μ hμ).ne'
  exact intervalIntegral.integral_hasDerivAt_right
    ((hg_cont.mono (uIcc_zero_subset_Ioo hδ hlam)).intervalIntegrable)
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo lam hlam)
    (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hlam))

/-- Local explicit derivative of $f(\lambda)$ on `(-δ, δ)`:
$f'(\lambda) = f(\lambda) \frac{s'(\lambda) + a'(\lambda)}{2 s(\lambda)}$. -/
theorem hasDerivAt_ansatzScaledFunc_on (x : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-δ) δ) :
    HasDerivAt (ansatzScaledFunc x)
      (ansatzScaledFunc x lam *
        ((ansatzEvenDeriv x lam + ansatzOddDeriv x lam) / (2 * ansatzEvenPoly x lam))) lam := by
  let g : ℝ → ℝ := fun μ ↦ ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)
  have hexp : HasDerivAt (fun t ↦ Real.exp (∫ μ in (0 : ℝ)..t, g μ))
      (Real.exp (∫ μ in (0 : ℝ)..lam, g μ) * g lam) lam :=
    (hasDerivAt_integral_ansatzOddDeriv_div x hδ hpos hlam).exp
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (2 * ansatzEvenPoly x t))
      ((2 * ansatzEvenDeriv x lam) / (2 * Real.sqrt (2 * ansatzEvenPoly x lam))) lam :=
    ((hasDerivAt_ansatzEvenPoly x lam).const_mul 2).sqrt (hpos lam hlam).ne'
  have hmul : HasDerivAt (ansatzScaledFunc x)
      ((2 * ansatzEvenDeriv x lam) / (2 * Real.sqrt (2 * ansatzEvenPoly x lam)) *
          Real.exp (∫ μ in (0 : ℝ)..lam, g μ) +
        Real.sqrt (2 * ansatzEvenPoly x lam) *
          (Real.exp (∫ μ in (0 : ℝ)..lam, g μ) * g lam)) lam := by
    simpa only [ansatzScaledFunc_def, g] using hsqrt.fun_mul hexp
  convert hmul using 1
  rw [ansatzScaledFunc_apply]
  have hsq : Real.sqrt (2 * ansatzEvenPoly x lam) * Real.sqrt (2 * ansatzEvenPoly x lam) =
      2 * ansatzEvenPoly x lam := Real.mul_self_sqrt (hpos lam hlam).le
  have hsqrt_ne : Real.sqrt (2 * ansatzEvenPoly x lam) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos lam hlam)).ne'
  set R := Real.sqrt (2 * ansatzEvenPoly x lam)
  set E := Real.exp (∫ μ in (0 : ℝ)..lam, ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ))
  change (R * E) * ((ansatzEvenDeriv x lam + ansatzOddDeriv x lam) / (2 * ansatzEvenPoly x lam)) =
    (2 * ansatzEvenDeriv x lam) / (2 * R) * E + R * (E * g lam)
  dsimp [g]; rw [← hsq]; field_simp [hsqrt_ne]

/-- Explicit derivative of $f(\lambda)$:
$f'(\lambda) = f(\lambda) \frac{s'(\lambda) + a'(\lambda)}{2 s(\lambda)}$. -/
theorem hasDerivAt_ansatzScaledFunc (x : Fin k → ℝ) (lam : ℝ)
    (hpos : ∀ μ, 0 < 2 * ansatzEvenPoly x μ) :
    HasDerivAt (ansatzScaledFunc x)
      (ansatzScaledFunc x lam *
        ((ansatzEvenDeriv x lam + ansatzOddDeriv x lam) / (2 * ansatzEvenPoly x lam))) lam :=
  hasDerivAt_ansatzScaledFunc_on (δ := |lam| + 1) x (by positivity) (fun μ _ ↦ hpos μ)
    ⟨by linarith [neg_abs_le lam], by linarith [le_abs_self lam]⟩

/-- Local explicit formula for `deriv (ansatzScaledFunc x) lam` on `(-δ, δ)`. -/
theorem deriv_ansatzScaledFunc_on (x : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-δ) δ) :
    deriv (ansatzScaledFunc x) lam = ansatzScaledFunc x lam *
      ((ansatzEvenDeriv x lam + ansatzOddDeriv x lam) / (2 * ansatzEvenPoly x lam)) :=
  (hasDerivAt_ansatzScaledFunc_on x hδ hpos hlam).deriv

/-- Explicit formula for `deriv (ansatzScaledFunc x) lam`. -/
theorem deriv_ansatzScaledFunc (x : Fin k → ℝ) (lam : ℝ)
    (hpos : ∀ μ, 0 < 2 * ansatzEvenPoly x μ) :
    deriv (ansatzScaledFunc x) lam = ansatzScaledFunc x lam *
      ((ansatzEvenDeriv x lam + ansatzOddDeriv x lam) / (2 * ansatzEvenPoly x lam)) :=
  (hasDerivAt_ansatzScaledFunc x lam hpos).deriv

/-- Local logarithmic derivative equation
$\frac{2 s(\lambda)}{f(\lambda)} f'(\lambda) = s'(\lambda) + a'(\lambda)$ on `(-δ, δ)`. -/
theorem ansatzScaledFunc_log_deriv_eq_on (x : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-δ) δ) :
    (2 * ansatzEvenPoly x lam / ansatzScaledFunc x lam) * deriv (ansatzScaledFunc x) lam =
      ansatzEvenDeriv x lam + ansatzOddDeriv x lam := by
  rw [deriv_ansatzScaledFunc_on x hδ hpos hlam]
  have hf : ansatzScaledFunc x lam ≠ 0 := ansatzScaledFunc_ne_zero_on x hpos hlam
  have hs : ansatzEvenPoly x lam ≠ 0 := by linarith [hpos lam hlam]
  field_simp [hf, hs]

/-- Logarithmic derivative equation
$\frac{2 s(\lambda)}{f(\lambda)} f'(\lambda) = s'(\lambda) + a'(\lambda)$
(Appendix I, Eq. (99)). -/
theorem ansatzScaledFunc_log_deriv_eq (x : Fin k → ℝ) (lam : ℝ)
    (hpos : ∀ μ, 0 < 2 * ansatzEvenPoly x μ) :
    (2 * ansatzEvenPoly x lam / ansatzScaledFunc x lam) * deriv (ansatzScaledFunc x) lam =
      ansatzEvenDeriv x lam + ansatzOddDeriv x lam :=
  ansatzScaledFunc_log_deriv_eq_on (δ := |lam| + 1) x (by positivity) (fun μ _ ↦ hpos μ)
    ⟨by linarith [neg_abs_le lam], by linarith [le_abs_self lam]⟩

/-- Local ODE $f(-\lambda) f'(\lambda) = p'(\lambda)$ on `(-δ, δ)`. -/
theorem ansatzScaledFunc_ode_eq_on (x : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-δ) δ) :
    ansatzScaledFunc x (-lam) * deriv (ansatzScaledFunc x) lam = ansatzPolyDeriv x lam := by
  have hneg : ansatzScaledFunc x (-lam) = 2 * ansatzEvenPoly x lam / ansatzScaledFunc x lam := by
    have hf : ansatzScaledFunc x lam ≠ 0 := ansatzScaledFunc_ne_zero_on x hpos hlam
    rw [eq_div_iff hf, mul_comm, ansatzScaledFunc_mul_neg_on x hδ hpos hlam]
  rw [hneg, ansatzScaledFunc_log_deriv_eq_on x hδ hpos hlam,
    ansatzPolyDeriv_eq_odd_add_even, add_comm]

/-- Ordinary differential equation $f(-\lambda) f'(\lambda) = p'(\lambda)$ satisfied by the
rescaled generating function $f(\lambda)$ (Appendix I, Eq. (95)). -/
theorem ansatzScaledFunc_ode_eq (x : Fin k → ℝ) (lam : ℝ)
    (hpos : ∀ μ, 0 < 2 * ansatzEvenPoly x μ) :
    ansatzScaledFunc x (-lam) * deriv (ansatzScaledFunc x) lam = ansatzPolyDeriv x lam :=
  ansatzScaledFunc_ode_eq_on (δ := |lam| + 1) x (by positivity) (fun μ _ ↦ hpos μ)
    ⟨by linarith [neg_abs_le lam], by linarith [le_abs_self lam]⟩

end ClosedFormGeneratingFunction

/-! ### 3. $C^\infty$ regularity and analytic Taylor-coefficient uniqueness -/

section TaylorUniqueness

variable {k : ℕ}

/-- Smoothness (`C^∞`) of `ansatzScaledFunc x` on any symmetric open interval `(-δ, δ)` where
`2 * ansatzEvenPoly x` stays positive. -/
theorem contDiffOn_ansatzScaledFunc (x : Fin k → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ μ ∈ Set.Ioo (-δ) δ, 0 < 2 * ansatzEvenPoly x μ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ansatzScaledFunc x) (Set.Ioo (-δ) δ) := by
  let g : ℝ → ℝ := fun μ ↦ ansatzOddDeriv x μ / (2 * ansatzEvenPoly x μ)
  let I : ℝ → ℝ := fun t ↦ ∫ μ in (0 : ℝ)..t, g μ
  have hg_smooth : ∀ n : ℕ∞, ContDiffOn ℝ n g (Set.Ioo (-δ) δ) := fun n ↦
    (contDiff_ansatzOddDeriv x n).contDiffOn.div
      (contDiff_const.mul (contDiff_ansatzEvenPoly x n)).contDiffOn
      fun μ hμ ↦ (hpos μ hμ).ne'
  have hI_hasDeriv : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt I (g t) t :=
    fun t ht ↦ hasDerivAt_integral_ansatzOddDeriv_div x hδ hpos ht
  have hI_diff : DifferentiableOn ℝ I (Set.Ioo (-δ) δ) :=
    fun t ht ↦ (hI_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hI_nat : ∀ n : ℕ, ContDiffOn ℝ n I (Set.Ioo (-δ) δ) := fun n ↦ by
    cases n with
    | zero => exact contDiffOn_zero.mpr hI_diff.continuousOn
    | succ m =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨hI_diff, fun h ↦ by simp at h, ?_⟩
      exact (hg_smooth m).congr fun t ht ↦ (hI_hasDeriv t ht).deriv
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ Real.sqrt (2 * ansatzEvenPoly x t))
      (Set.Ioo (-δ) δ) :=
    ((contDiff_const.mul (contDiff_ansatzEvenPoly x (⊤ : ℕ∞))).contDiffOn).sqrt
      fun μ hμ ↦ (hpos μ hμ).ne'
  simpa only [ansatzScaledFunc_def, I, g] using hsqrt.mul (contDiffOn_infty.mpr hI_nat).exp

/-- For every `N : ℕ`, `ansatzScaledFunc x` is `C^N` at `0`. -/
theorem contDiffAt_ansatzScaledFunc_zero (k N : ℕ) (x : Fin k → ℝ) :
    ContDiffAt ℝ N (ansatzScaledFunc x) 0 := by
  rcases exists_pos_ansatzEvenPoly_pos x with ⟨δ, hδ, hpos⟩
  exact ((contDiffOn_ansatzScaledFunc x hδ hpos).of_le
    (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩)

/-- For every `N : ℕ`, `deriv (ansatzScaledFunc x)` is `C^N` at `0`. -/
theorem contDiffAt_deriv_ansatzScaledFunc_zero (k N : ℕ) (x : Fin k → ℝ) :
    ContDiffAt ℝ N (deriv (ansatzScaledFunc x)) 0 := by
  rcases exists_pos_ansatzEvenPoly_pos x with ⟨δ, hδ, hpos⟩
  have hle : ((N + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  rw [Nat.cast_add, Nat.cast_one] at hle
  exact ((contDiffOn_ansatzScaledFunc x hδ hpos).deriv_of_isOpen isOpen_Ioo hle).contDiffAt
    (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩)

private lemma iteratedDeriv_ansatzPolyDeriv_zero (k N : ℕ) (x : Fin k → ℝ) :
    iteratedDeriv N (ansatzPolyDeriv x) 0 / (N.factorial : ℝ) =
      if h : N + 1 ≤ k then (N + 1 : ℝ) * x ⟨N, h⟩ else 0 := by
  have hsum : iteratedDeriv N (ansatzPolyDeriv x) 0 = ∑ i : Fin k,
      (((i : ℕ) + 1 : ℕ) : ℝ) * x i * iteratedDeriv N (fun μ : ℝ ↦ μ ^ (i : ℕ)) 0 := by
    rw [ansatzPolyDeriv_def, iteratedDeriv_fun_sum]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_const_mul_field]
    · exact fun i _ ↦ (contDiff_const.mul (contDiff_id.pow _)).contDiffAt
  rw [hsum]
  simp only [iteratedDeriv_fun_pow_zero, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  by_cases hk : N + 1 ≤ k
  · simp only [hk, ↓reduceDIte]
    have hfac : (N.factorial : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_eq_single ⟨N, hk⟩]
    · simp only [↓reduceIte]; field_simp [hfac]; push_cast; ring
    · intro i _ hi; simp [show N ≠ (i : ℕ) from fun heq ↦ hi (Fin.ext heq.symm)]
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · simp only [hk, ↓reduceDIte]
    have hzero : (∑ i : Fin k, if N = (i : ℕ) then
        (((i : ℕ) + 1 : ℕ) : ℝ) * x i * ((i : ℕ).factorial : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by have hi := i.isLt; simp [show N ≠ (i : ℕ) by omega]
    rw [hzero, zero_div]

private lemma iteratedDeriv_ansatzScaledFunc_ode_sum (k N : ℕ) (x : Fin k → ℝ) :
    ∑ j ∈ Finset.range (N + 1),
        ((j + 1 : ℝ) *
          (iteratedDeriv (j + 1) (ansatzScaledFunc x) 0 / ((j + 1).factorial : ℝ))) *
          ((-1 : ℝ) ^ (N - j) *
            (iteratedDeriv (N - j) (ansatzScaledFunc x) 0 / ((N - j).factorial : ℝ))) =
      if h : N + 1 ≤ k then (N + 1 : ℝ) * x ⟨N, h⟩ else 0 := by
  rcases exists_pos_ansatzEvenPoly_pos x with ⟨δ, hδ, hpos⟩
  have hev : (fun lam ↦ deriv (ansatzScaledFunc x) lam * ansatzScaledFunc x (-lam)) =ᶠ[nhds 0]
      ansatzPolyDeriv x := Filter.eventuallyEq_of_mem
    (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩) fun lam hlam ↦ by
      rw [mul_comm, ansatzScaledFunc_ode_eq_on x hδ hpos hlam]
  have hderiv_eq := hev.iteratedDeriv_eq N
  have hcont_neg : ContDiffAt ℝ N (fun lam ↦ ansatzScaledFunc x (-lam)) 0 :=
    (((contDiffOn_ansatzScaledFunc x hδ hpos).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      contDiff_neg.contDiffOn fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩)
  rw [iteratedDeriv_fun_mul (contDiffAt_deriv_ansatzScaledFunc_zero k N x) hcont_neg] at hderiv_eq
  have hlhs :
      (∑ j ∈ Finset.range (N + 1),
          (N.choose j : ℝ) * iteratedDeriv j (deriv (ansatzScaledFunc x)) 0 *
            iteratedDeriv (N - j) (fun lam ↦ ansatzScaledFunc x (-lam)) 0) /
          (N.factorial : ℝ) =
        ∑ j ∈ Finset.range (N + 1),
          ((j + 1 : ℝ) *
            (iteratedDeriv (j + 1) (ansatzScaledFunc x) 0 / ((j + 1).factorial : ℝ))) *
            ((-1 : ℝ) ^ (N - j) *
              (iteratedDeriv (N - j) (ansatzScaledFunc x) 0 / ((N - j).factorial : ℝ))) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsucc : iteratedDeriv j (deriv (ansatzScaledFunc x)) 0 =
        iteratedDeriv (j + 1) (ansatzScaledFunc x) 0 :=
      (congrFun (iteratedDeriv_succ' (f := ansatzScaledFunc x) (n := j)) 0).symm
    have hneg : iteratedDeriv (N - j) (fun lam ↦ ansatzScaledFunc x (-lam)) 0 =
        (-1 : ℝ) ^ (N - j) * iteratedDeriv (N - j) (ansatzScaledFunc x) 0 := by
      simpa only [smul_eq_mul, neg_zero] using
        iteratedDeriv_comp_neg (N - j) (ansatzScaledFunc x) (0 : ℝ)
    have hfac_eq : (N.factorial : ℝ) =
        (N.choose j : ℝ) * (j.factorial : ℝ) * ((N - j).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj_le).symm
    have hchoose0 : (N.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj_le).ne'
    have hjfac0 : (j.factorial : ℝ) ≠ 0 := by positivity
    have hnjfac0 : ((N - j).factorial : ℝ) ≠ 0 := by positivity
    have hj1fac : ((j + 1).factorial : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hsucc, hneg, hfac_eq, hj1fac]; field_simp [hchoose0, hjfac0, hnjfac0]
  rw [← hlhs, hderiv_eq, iteratedDeriv_ansatzPolyDeriv_zero]

/-- Analytic Taylor-coefficient uniqueness theorem: for all $k, N \in \mathbb{N}$ and all
parameters `x : Fin k → ℝ`, the $N$-th Taylor coefficient $f^{(N)}(0) / N!$ of
`ansatzScaledFunc x` equals `degreeTaylorCoeff k N x`. -/
theorem iteratedDeriv_ansatzScaledFunc_zero (k N : ℕ) (x : Fin k → ℝ) :
    iteratedDeriv N (ansatzScaledFunc x) 0 / (N.factorial : ℝ) = degreeTaylorCoeff k N x := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [iteratedDeriv_zero, ansatzScaledFunc_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        degreeTaylorCoeff_zero]
    | succ m =>
      have hode := iteratedDeriv_ansatzScaledFunc_ode_sum k m x
      rw [Finset.sum_range_succ] at hode
      have hlast :
          ((m + 1 : ℝ) *
            (iteratedDeriv (m + 1) (ansatzScaledFunc x) 0 / ((m + 1).factorial : ℝ))) *
            ((-1 : ℝ) ^ (m - m) *
              (iteratedDeriv (m - m) (ansatzScaledFunc x) 0 / ((m - m).factorial : ℝ))) =
            (m + 1 : ℝ) *
              (iteratedDeriv (m + 1) (ansatzScaledFunc x) 0 / ((m + 1).factorial : ℝ)) := by
        rw [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_zero, ansatzScaledFunc_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      have hprev :
          ∑ j ∈ Finset.range m,
              ((j + 1 : ℝ) *
                (iteratedDeriv (j + 1) (ansatzScaledFunc x) 0 / ((j + 1).factorial : ℝ))) *
                ((-1 : ℝ) ^ (m - j) *
                  (iteratedDeriv (m - j) (ansatzScaledFunc x) 0 / ((m - j).factorial : ℝ))) =
            ∑ j ∈ Finset.range m,
              ((j + 1 : ℝ) * degreeTaylorCoeff k (j + 1) x) *
                ((-1 : ℝ) ^ (m - j) * degreeTaylorCoeff k (m - j) x) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjm : j < m := Finset.mem_range.mp hj
          rw [ih (j + 1) (by omega), ih (m - j) (by omega)]
      rw [hlast, hprev] at hode
      have hrec := degreeTaylorCoeff_recurrence k m x
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hm1 (by linarith)

/-- Taylor-coefficient uniqueness in terms of `ansatzFunc`: the $N$-th Taylor coefficient at
$\lambda = 0$ of $\lambda \mapsto F(x_1\lambda, \dots, x_k\lambda^k)$ equals
`degreeTaylorCoeff k N x`. -/
theorem iteratedDeriv_ansatzFunc_scaled_zero (k N : ℕ) (x : Fin k → ℝ) :
    iteratedDeriv N (fun lam ↦ ansatzFunc (fun i ↦ x i * lam ^ ((i : ℕ) + 1))) 0 /
        (N.factorial : ℝ) =
      degreeTaylorCoeff k N x := by
  have hfun : (fun lam ↦ ansatzFunc (fun i ↦ x i * lam ^ ((i : ℕ) + 1))) = ansatzScaledFunc x :=
    funext fun lam ↦ (ansatzScaledFunc_eq_ansatzFunc_scaled x lam).symm
  rw [hfun, iteratedDeriv_ansatzScaledFunc_zero]

/-- Direct expansion of $f^{(N)}(0) / N!$ in terms of `wickTaylorCoeff m`. -/
theorem iteratedDeriv_ansatzScaledFunc_zero_eq_sum_wickTaylorCoeff (k N : ℕ) (x : Fin k → ℝ) :
    iteratedDeriv N (ansatzScaledFunc x) 0 / (N.factorial : ℝ) =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic N).filter
          (fun m ↦ multiplicityWeight m = N),
        wickTaylorCoeff m * ∏ i : Fin k, x i ^ (m i) := by
  rw [iteratedDeriv_ansatzScaledFunc_zero, degreeTaylorCoeff_def]

/-- Exact equality of iterated derivatives at $\lambda = 0$ between `ansatzScaledFunc x` and
the truncated Wick generating polynomial `ansatzTaylorTrunc M` for all orders $N \le M$. -/
theorem iteratedDeriv_ansatzScaledFunc_zero_eq_ansatzTaylorTrunc
    {k M N : ℕ} (hNM : N ≤ M) (x : Fin k → ℝ) :
    iteratedDeriv N (ansatzScaledFunc x) 0 =
      iteratedDeriv N
        (fun lam ↦ ansatzTaylorTrunc M (fun i ↦ x i * lam ^ ((i : ℕ) + 1))) 0 := by
  have hpoly :
      (fun lam ↦ ansatzTaylorTrunc M (fun i ↦ x i * lam ^ ((i : ℕ) + 1))) =
        fun lam ↦ ∑ n ∈ Finset.range (M + 1), degreeTaylorCoeff k n x * lam ^ n :=
    funext fun lam ↦ ansatzTaylorTrunc_scaled_eq M x lam
  rw [hpoly, iteratedDeriv_fun_sum]
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Nat.cast_ite,
      Nat.cast_zero, mul_ite, mul_zero]
    rw [Finset.sum_eq_single N]
    · simp only [↓reduceIte]
      have hfac0 : (N.factorial : ℝ) ≠ 0 := by positivity
      rw [← iteratedDeriv_ansatzScaledFunc_zero k N x, div_mul_cancel₀ _ hfac0]
    · intro n _ hn; simp [hn.symm]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hNM)) hnot
  · exact fun n _ ↦ (contDiff_const.mul (contDiff_id.pow n)).contDiffAt

/-- Asymptotic Taylor approximation: as $\lambda \to 0$, `ansatzScaledFunc x lam` matches the
degree-$N$ truncated Wick series `ansatzTaylorTrunc N (x₁ λ, ..., xₖ λ^k)` up to
$o(\lambda^N)$. -/
theorem ansatzScaledFunc_sub_ansatzTaylorTrunc_isLittleO (k N : ℕ) (x : Fin k → ℝ) :
    (fun lam ↦
        ansatzScaledFunc x lam - ansatzTaylorTrunc N (fun i ↦ x i * lam ^ ((i : ℕ) + 1))) =o[
      nhds (0 : ℝ)] fun lam ↦ lam ^ N := by
  rcases exists_pos_ansatzEvenPoly_pos x with ⟨δ, hδ, hpos⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hsmooth : ContDiffOn ℝ (N + 1 : ℕ) (ansatzScaledFunc x) (Set.Ioo (-δ) δ) :=
    (contDiffOn_ansatzScaledFunc x hδ hpos).of_le (WithTop.coe_le_coe.mpr le_top)
  have htaylor :
      (fun lam ↦ ansatzScaledFunc x lam -
          taylorWithinEval (ansatzScaledFunc x) (N + 1) (Set.Ioo (-δ) δ) 0 lam) =o[
        nhds (0 : ℝ)] fun lam ↦ (lam - 0) ^ (N + 1) := by
    simpa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds h0)] using
      taylor_isLittleO (convex_Ioo (-δ) δ) h0 hsmooth
  have hpow_o : (fun lam : ℝ ↦ (lam - 0) ^ (N + 1)) =o[nhds (0 : ℝ)] fun lam ↦ lam ^ N := by
    have hid : (fun lam : ℝ ↦ lam) =o[nhds (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr Filter.tendsto_id
    simpa [sub_zero, pow_succ, mul_one] using
      (Asymptotics.isBigO_refl (fun lam : ℝ ↦ lam ^ N) (nhds (0 : ℝ))).mul_isLittleO hid
  have htrunc_eq :
      ∀ lam : ℝ, ansatzTaylorTrunc N (fun i ↦ x i * lam ^ ((i : ℕ) + 1)) =
        taylorWithinEval (ansatzScaledFunc x) N (Set.Ioo (-δ) δ) 0 lam := fun lam ↦ by
    rw [ansatzTaylorTrunc_scaled_eq, taylor_within_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo h0, smul_eq_mul, sub_zero,
        ← iteratedDeriv_ansatzScaledFunc_zero k j x]; ring
  let c := (((N + 1 : ℝ) * (N.factorial : ℝ))⁻¹ *
    iteratedDerivWithin (N + 1) (ansatzScaledFunc x) (Set.Ioo (-δ) δ) 0)
  have hrem_o : (fun lam : ℝ ↦ c * lam ^ (N + 1)) =o[nhds (0 : ℝ)] fun lam ↦ lam ^ N :=
    ((Asymptotics.isBigO_refl (fun lam : ℝ ↦ lam ^ (N + 1))
      (nhds (0 : ℝ))).const_mul_left c).trans_isLittleO (by simpa [sub_zero] using hpow_o)
  refine ((htaylor.trans hpow_o).add hrem_o).congr'
    (Filter.Eventually.of_forall fun lam ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [htrunc_eq, taylorWithinEval_succ, smul_eq_mul, sub_zero, c]; ring

/-- Specialization of `iteratedDeriv_ansatzScaledFunc_zero` to $k = 1$, verifying
$(d^N / d\lambda^N)|_{\lambda=0} e^{x_0 \lambda} / N! = x_0^N / N!$. -/
theorem iteratedDeriv_ansatzScaledFunc_fin_one_zero (N : ℕ) (x : Fin 1 → ℝ) :
    iteratedDeriv N (ansatzScaledFunc x) 0 / (N.factorial : ℝ) =
      x 0 ^ N / (N.factorial : ℝ) := by
  rw [iteratedDeriv_ansatzScaledFunc_zero, degreeTaylorCoeff_fin_one]

end TaylorUniqueness

end Papers.arxiv_2309_07956
