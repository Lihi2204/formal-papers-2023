module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Aycock, "On Euler's Solution of
   the simple Difference Equation", arXiv:2308.16312 (v1), https://arxiv.org/abs/2308.16312,
   DOI: https://doi.org/10.56031/2693-9908.1058. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euler's Finite-Order ODE Method and the Difference Operator

Formalization of Section 2 of Alexander Aycock, *"On Euler's Solution of the simple Difference
Equation"* (`arXiv:2308.16312v1`).

## Main declarations

- `Papers.«arxiv-2308.16312».diffOp`: constant-coefficient linear differential operator
  $P(\frac{d}{dx}) f(x) = \sum_{m=0}^{\deg P} a_m f^{(m)}(x)$ associated to $P \in \mathbb{C}[X]$.
- `Papers.«arxiv-2308.16312».simpleRootKernel`: Euler's simple-root integral kernel
  $f_k(x) = \frac{e^{kx}}{P'(k)} \int_a^x e^{-kt} g(t)\,dt$.
- `Papers.«arxiv-2308.16312».diffOp_simpleRootKernel`: for a simple root $k$ of $P$ with
  $P(z) = (z - k) Q(z)$, $P(\frac{d}{dx}) f_k(x) = \frac{1}{P'(k)} Q(\frac{d}{dx}) g(x)$.
- `Papers.«arxiv-2308.16312».diffOp_sum_simpleRootKernel`: when $P \in \mathbb{C}[X]$ splits with
  $\deg P \ge 1$ distinct roots, summing $f_k$ over all roots $k$ solves $P(\frac{d}{dx}) f = g$.
- `Papers.«arxiv-2308.16312».forwardDiff`: forward difference $\Delta f(x) = f(x+1) - f(x)$.
- `Papers.«arxiv-2308.16312».expSubOne_zeros_simple`: all zeros of $P(z) = e^z - 1$ are
  $z = 2\pi i k$ ($k \in \mathbb{Z}$) and each is simple with derivative $1$.

## Source correspondence

- `eq: Simple Difference Equation` (`main.tex:59`): `forwardDiff`.
- `eq: Inhomogeneous Finite` (`main.tex:77`): `diffOp`.
- `eq: Inhomogeneous Finite Solution` (`main.tex:88`): `simpleRootKernel`,
  `diffOp_simpleRootKernel`, `diffOp_sum_simpleRootKernel`.
- `eq: P(z) infinite` (`main.tex:107`): `expSubOne`, `expSubOne_eq_zero_iff`,
  `expSubOne_zeros_simple`.
-/

namespace Papers.arxiv_2308_16312

open scoped BigOperators
open Polynomial Complex MeasureTheory intervalIntegral

public section

/-- Constant-coefficient linear differential operator $P(\frac{d}{dx})$ associated to a
complex polynomial $P \in \mathbb{C}[X]$, acting on $f : \mathbb{R} \to \mathbb{C}$ by
$\sum_{m=0}^{\deg P} P_m f^{(m)}(x)$. -/
@[expose] noncomputable def diffOp (P : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * iteratedDeriv m f x

lemma diffOp_def (P : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) :
    diffOp P f x = ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * iteratedDeriv m f x := rfl

lemma diffOp_eq_sum_of_natDegree_le {P : ℂ[X]} {N : ℕ} (hN : P.natDegree ≤ N)
    (f : ℝ → ℂ) (x : ℝ) :
    diffOp P f x = ∑ m ∈ Finset.range (N + 1), P.coeff m * iteratedDeriv m f x := by
  rw [diffOp_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro m _ hm
  rw [Finset.mem_range, not_lt] at hm
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hm)]

@[simp]
lemma diffOp_zero (f : ℝ → ℂ) (x : ℝ) : diffOp 0 f x = 0 := by
  simp [diffOp_def]

@[simp]
lemma diffOp_C (c : ℂ) (f : ℝ → ℂ) (x : ℝ) : diffOp (C c) f x = c * f x := by
  simp [diffOp_def]

@[simp]
lemma diffOp_one (f : ℝ → ℂ) (x : ℝ) : diffOp 1 f x = f x := by
  rw [← map_one C, diffOp_C, one_mul]

@[simp]
lemma diffOp_X (f : ℝ → ℂ) (x : ℝ) : diffOp X f x = deriv f x := by
  rw [diffOp_def, natDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp [iteratedDeriv_one]

@[simp]
lemma diffOp_add (P Q : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (P + Q) f x = diffOp P f x + diffOp Q f x := by
  have hP : (P + Q).natDegree ≤ max P.natDegree Q.natDegree := natDegree_add_le P Q
  rw [diffOp_eq_sum_of_natDegree_le hP,
    diffOp_eq_sum_of_natDegree_le (le_max_left _ _),
    diffOp_eq_sum_of_natDegree_le (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_add, add_mul]

@[simp]
lemma diffOp_smul (c : ℂ) (P : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (c • P) f x = c * diffOp P f x := by
  have hP : (c • P).natDegree ≤ P.natDegree := natDegree_smul_le c P
  rw [diffOp_eq_sum_of_natDegree_le hP, diffOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_C_mul, coeff_C_mul, mul_assoc]

@[simp]
lemma diffOp_sub (P Q : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (P - Q) f x = diffOp P f x - diffOp Q f x := by
  rw [sub_eq_add_neg, diffOp_add, ← neg_one_smul ℂ Q, diffOp_smul]
  ring

private lemma iteratedDeriv_comp_iteratedDeriv (m k : ℕ) (f : ℝ → ℂ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

private lemma contDiff_iteratedDeriv_top {f : ℝ → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv m f) := by
  induction m generalizing f with
  | zero => simpa using hf
  | succ m ih =>
    rw [iteratedDeriv_succ']
    exact ih ((contDiff_infty_iff_deriv (𝕜 := ℝ)).mp hf).2

private lemma iteratedDeriv_diffOp (P : ℂ[X]) {f : ℝ → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (diffOp P f) x = diffOp P (iteratedDeriv k f) x := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (diffOp P f) = diffOp P (iteratedDeriv k f) :=
      funext fun y ↦ ih hf y
    rw [hfun]
    have hsum : HasDerivAt (fun y ↦ ∑ m ∈ Finset.range (P.natDegree + 1),
        P.coeff m * iteratedDeriv m (iteratedDeriv k f) y)
        (∑ m ∈ Finset.range (P.natDegree + 1),
          P.coeff m * deriv (iteratedDeriv m (iteratedDeriv k f)) x) x := by
      convert HasDerivAt.sum (u := Finset.range (P.natDegree + 1))
        (A := fun m y ↦ P.coeff m * iteratedDeriv m (iteratedDeriv k f) y) fun m _ ↦ ?_ using 1
      · ext y
        simp
      · have hd : DifferentiableAt ℝ (iteratedDeriv m (iteratedDeriv k f)) x :=
          ((contDiff_infty_iff_deriv (𝕜 := ℝ)).mp
            (contDiff_iteratedDeriv_top (contDiff_iteratedDeriv_top hf k) m)).1.differentiableAt
        exact hd.hasDerivAt.const_mul (P.coeff m)
    have heq : diffOp P (iteratedDeriv k f) = fun y ↦ ∑ m ∈ Finset.range (P.natDegree + 1),
        P.coeff m * iteratedDeriv m (iteratedDeriv k f) y :=
      funext (diffOp_def P (iteratedDeriv k f))
    rw [heq, hsum.deriv, diffOp_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hstep : deriv (iteratedDeriv m (iteratedDeriv k f)) x =
        iteratedDeriv (m + 1) (iteratedDeriv k f) x :=
      (congrFun (iteratedDeriv_succ :
        iteratedDeriv (m + 1) (iteratedDeriv k f) =
          deriv (iteratedDeriv m (iteratedDeriv k f))) x).symm
    rw [hstep, iteratedDeriv_comp_iteratedDeriv, iteratedDeriv_comp_iteratedDeriv,
      Nat.add_right_comm, Nat.add_assoc]

private lemma diffOp_X_mul (Q : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (X * Q) f x = diffOp Q (deriv f) x := by
  have hdeg : (X * Q).natDegree ≤ Q.natDegree + 1 := by
    calc (X * Q).natDegree ≤ X.natDegree + Q.natDegree := natDegree_mul_le
      _ = Q.natDegree + 1 := by simp [Nat.add_comm]
  have hsum : ∑ m ∈ Finset.range (Q.natDegree + 1 + 1), (X * Q).coeff m * iteratedDeriv m f x =
      (∑ m ∈ Finset.range (Q.natDegree + 1),
        (X * Q).coeff (m + 1) * iteratedDeriv (m + 1) f x) +
      (X * Q).coeff 0 * iteratedDeriv 0 f x :=
    Finset.sum_range_succ' _ _
  rw [diffOp_eq_sum_of_natDegree_le hdeg, hsum, diffOp_def]
  simp only [coeff_X_mul, mul_coeff_zero, coeff_X_zero, zero_mul, iteratedDeriv_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hstep : iteratedDeriv (m + 1) f x = iteratedDeriv m (deriv f) x :=
    congrFun (iteratedDeriv_succ' : iteratedDeriv (m + 1) f = iteratedDeriv m (deriv f)) x
  rw [hstep]

private lemma diffOp_X_pow_mul (n : ℕ) (Q : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (X ^ n * Q) f x = diffOp Q (iteratedDeriv n f) x := by
  induction n generalizing Q f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, ih (X * Q), diffOp_X_mul Q]
    congr 1
    funext y
    exact (congrFun iteratedDeriv_succ y).symm

/-- Multiplicativity of constant-coefficient differential operators on smooth functions:
$(P Q)(\frac{d}{dx}) f = P(\frac{d}{dx})(Q(\frac{d}{dx}) f)$. -/
theorem diffOp_mul (P Q : ℂ[X]) {f : ℝ → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (x : ℝ) :
    diffOp (P * Q) f x = diffOp P (diffOp Q f) x := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, diffOp_add, diffOp_add, ih₁, ih₂]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul,
      diffOp_smul, ← smul_eq_C_mul, diffOp_smul, diffOp_X_pow_mul n Q f]
    refine congrArg (c * ·) ?_
    symm
    rw [diffOp_def, natDegree_X_pow, Finset.sum_range_succ]
    have hzero :
        ∑ m ∈ Finset.range n, (X ^ n : ℂ[X]).coeff m * iteratedDeriv m (diffOp Q f) x = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [coeff_X_pow, (Finset.mem_range.mp hm).ne]
    rw [hzero, zero_add, coeff_X_pow_self, one_mul, iteratedDeriv_diffOp Q hf n x]

private lemma iteratedDeriv_cexp_const_mul (k : ℂ) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ Complex.exp (k * (t : ℂ))) x =
      k ^ m * Complex.exp (k * (x : ℂ)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun t : ℝ ↦ Complex.exp (k * (t : ℂ))) =
        fun t : ℝ ↦ k ^ m * Complex.exp (k * (t : ℂ)) := funext ih
    rw [heq]
    have hderiv : HasDerivAt (fun t : ℝ ↦ k ^ m * Complex.exp (k * (t : ℂ)))
        (k ^ (m + 1) * Complex.exp (k * (x : ℂ))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) (k * 1) x :=
        ((hasDerivAt_id x).ofReal_comp).const_mul k
      rw [mul_one] at h1
      have h2 : HasDerivAt (fun t : ℝ ↦ k ^ m * Complex.exp (k * (t : ℂ)))
          (k ^ m * (Complex.exp (k * (x : ℂ)) * k)) x :=
        ((Complex.hasDerivAt_exp (k * (x : ℂ))).comp x h1).const_mul (k ^ m)
      have hval : k ^ m * (Complex.exp (k * (x : ℂ)) * k) =
          k ^ (m + 1) * Complex.exp (k * (x : ℂ)) := by ring
      rwa [hval] at h2
    exact hderiv.deriv

/-- Action of $P(\frac{d}{dx})$ on the exponential function $x \mapsto e^{kx}$:
$P(\frac{d}{dx})(e^{kx}) = P(k) e^{kx}$. -/
theorem diffOp_exp (P : ℂ[X]) (k : ℂ) (x : ℝ) :
    diffOp P (fun t : ℝ ↦ Complex.exp (k * (t : ℂ))) x = P.eval k * Complex.exp (k * (x : ℂ)) := by
  rw [diffOp_def, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_cexp_const_mul]
  ring

/-- Euler's simple-root integral kernel
$f_k(x) = \frac{e^{kx}}{P'(k)} \int_a^x e^{-kt} g(t)\,dt$
for a simple root $k$ of $P \in \mathbb{C}[X]$. -/
@[expose] noncomputable def simpleRootKernel (P : ℂ[X]) (k : ℂ) (a : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (k * (x : ℂ)) / P.derivative.eval k *
    ∫ t in a..x, Complex.exp (-k * (t : ℂ)) * g t

lemma simpleRootKernel_def (P : ℂ[X]) (k : ℂ) (a : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    simpleRootKernel P k a g x =
      Complex.exp (k * (x : ℂ)) / P.derivative.eval k *
        ∫ t in a..x, Complex.exp (-k * (t : ℂ)) * g t := rfl

/-- Derivative identity $(D - k) f_k(x) = \frac{g(x)}{P'(k)}$ for Euler's simple-root kernel. -/
theorem hasDerivAt_simpleRootKernel (P : ℂ[X]) (k : ℂ) (a : ℝ) {g : ℝ → ℂ} (hg : Continuous g)
    (x : ℝ) :
    HasDerivAt (simpleRootKernel P k a g)
      (k * simpleRootKernel P k a g x + g x / P.derivative.eval k) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (k * (t : ℂ)) / P.derivative.eval k)
      (k * Complex.exp (k * (x : ℂ)) / P.derivative.eval k) x := by
    have hkx : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) (k * 1) x :=
      ((hasDerivAt_id x).ofReal_comp).const_mul k
    rw [mul_one] at hkx
    have h1' : HasDerivAt (fun t : ℝ ↦ Complex.exp (k * (t : ℂ)) / P.derivative.eval k)
        (Complex.exp (k * (x : ℂ)) * k / P.derivative.eval k) x :=
      ((Complex.hasDerivAt_exp (k * (x : ℂ))).comp x hkx).div_const (P.derivative.eval k)
    have h1val : Complex.exp (k * (x : ℂ)) * k / P.derivative.eval k =
        k * Complex.exp (k * (x : ℂ)) / P.derivative.eval k := by ring
    rwa [h1val] at h1'
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-k * (t : ℂ)) * g t) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hg
  have h2 : HasDerivAt (fun u : ℝ ↦ ∫ t in a..u, Complex.exp (-k * (t : ℂ)) * g t)
      (Complex.exp (-k * (x : ℂ)) * g x) x :=
    integral_hasDerivAt_right (hcont.intervalIntegrable a x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hprod := h1.mul h2
  have hexp : Complex.exp (k * (x : ℂ)) * Complex.exp (-k * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hval : (k * Complex.exp (k * (x : ℂ)) / P.derivative.eval k) *
      (∫ t in a..x, Complex.exp (-k * (t : ℂ)) * g t) +
      (Complex.exp (k * (x : ℂ)) / P.derivative.eval k) * (Complex.exp (-k * (x : ℂ)) * g x) =
      k * simpleRootKernel P k a g x + g x / P.derivative.eval k := by
    calc
      (k * Complex.exp (k * (x : ℂ)) / P.derivative.eval k) *
          (∫ t in a..x, Complex.exp (-k * (t : ℂ)) * g t) +
          (Complex.exp (k * (x : ℂ)) / P.derivative.eval k) *
          (Complex.exp (-k * (x : ℂ)) * g x)
        = k * simpleRootKernel P k a g x +
            (Complex.exp (k * (x : ℂ)) * Complex.exp (-k * (x : ℂ))) * g x /
              P.derivative.eval k := by
          rw [simpleRootKernel_def]
          ring
      _ = k * simpleRootKernel P k a g x + g x / P.derivative.eval k := by
          rw [hexp, one_mul]
  rw [hval] at hprod
  exact hprod

private lemma contDiff_simpleRootKernel_top (P : ℂ[X]) (k : ℂ) (a : ℝ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) : ContDiff ℝ (↑(⊤ : ℕ∞)) (simpleRootKernel P k a g) := by
  have heq : simpleRootKernel P k a g = fun x : ℝ ↦
      (Complex.exp (k * (x : ℂ)) / P.derivative.eval k) *
        ∫ t in a..x, Complex.exp (-k * (t : ℂ)) * g t :=
    funext (simpleRootKernel_def P k a g)
  rw [heq]
  have hcexp : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ ↦ Complex.exp (k * (x : ℂ))) :=
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le le_top
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-k * (t : ℂ)) * g t) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      hg.continuous
  have hint :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ ↦ ∫ t in a..x, Complex.exp (-k * (t : ℂ)) * g t) := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun x ↦
      (integral_hasDerivAt_right (hcont.intervalIntegrable a x)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).differentiableAt, ?_⟩
    have hderiv : deriv (fun x : ℝ ↦ ∫ t in a..x, Complex.exp (-k * (t : ℂ)) * g t) =
        fun x : ℝ ↦ Complex.exp (-k * (x : ℂ)) * g x := funext fun x ↦
      (integral_hasDerivAt_right (hcont.intervalIntegrable a x)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).deriv
    rw [hderiv]
    have hcexp' : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ ↦ Complex.exp (-k * (x : ℂ))) :=
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le le_top
    exact hcexp'.mul hg
  exact (hcexp.div_const _).mul hint

/-- Factoring $P(z) = (z - k) Q(z)$ at a simple root $k$, Euler's kernel satisfies
$P(\frac{d}{dx}) f_k(x) = \frac{1}{P'(k)} Q(\frac{d}{dx}) g(x)$. -/
theorem diffOp_simpleRootKernel {P Q : ℂ[X]} {k : ℂ} (hPQ : P = (X - C k) * Q)
    (a : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (x : ℝ) :
    diffOp P (simpleRootKernel P k a g) x = (1 / P.derivative.eval k) * diffOp Q g x := by
  have hQeval : P.derivative.eval k = Q.eval k := by
    rw [hPQ, derivative_mul]
    simp
  have hmul : diffOp (Q * (X - C k)) (simpleRootKernel P k a g) x =
      diffOp Q (diffOp (X - C k) (simpleRootKernel P k a g)) x :=
    diffOp_mul Q (X - C k) (contDiff_simpleRootKernel_top P k a hg) x
  rw [mul_comm Q (X - C k), ← hPQ] at hmul
  rw [hmul]
  have hlin : diffOp (X - C k) (simpleRootKernel P k a g) =
      fun y : ℝ ↦ (1 / P.derivative.eval k) * g y := by
    funext y
    rw [diffOp_sub, diffOp_X, diffOp_C,
      (hasDerivAt_simpleRootKernel P k a hg.continuous y).deriv]
    ring
  rw [hlin]
  have hsmul : diffOp Q (fun y : ℝ ↦ (1 / P.derivative.eval k) * g y) x =
      (1 / P.derivative.eval k) * diffOp Q g x := by
    simp only [diffOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hiter : iteratedDeriv m (fun y : ℝ ↦ (1 / P.derivative.eval k) * g y) x =
        (1 / P.derivative.eval k) * iteratedDeriv m g x := by
      have heq : (fun y : ℝ ↦ (1 / P.derivative.eval k) * g y) =
          fun y : ℝ ↦ g y * (1 / P.derivative.eval k) := funext fun y ↦ mul_comm _ _
      rw [heq, iteratedDeriv_mul_const_field, mul_comm]
    rw [hiter]
    ring
  exact hsmul

/-- Superposition of Euler's simple-root solutions (`eq: Inhomogeneous Finite Solution`): if
$P \in \mathbb{C}[X]$ has degree $n \ge 1$ and $n$ distinct roots $S \subseteq \mathbb{C}$, then
$f(x) = \sum_{k \in S} \frac{e^{kx}}{P'(k)} \int_a^x e^{-kt} g(t)\,dt$ solves
$P(\frac{d}{dx}) f(x) = g(x)$. -/
theorem diffOp_sum_simpleRootKernel {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) {S : Finset ℂ}
    (hcard : S.card = P.natDegree) (hroots : ∀ k ∈ S, P.eval k = 0)
    (a : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (x : ℝ) :
    diffOp P (fun y ↦ ∑ k ∈ S, simpleRootKernel P k a g y) x = g x := by
  classical
  have hPne : P ≠ 0 := by
    intro h0
    simp [h0] at hdeg
  let prodS : ℂ[X] := ∏ r ∈ S, (X - C r)
  have hprod_monic : prodS.Monic := monic_prod_of_monic S _ fun r _ ↦ monic_X_sub_C r
  have hprod_deg : prodS.natDegree = S.card := by
    dsimp [prodS]
    rw [natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]
    simp
  have hdvd : prodS ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun r hr ↦ dvd_iff_isRoot.mpr (hroots r hr)
    intro r _ s _ hrs
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hrs).isUnit
  obtain ⟨U, hPU⟩ := hdvd
  have hUne : U ≠ 0 := fun hU ↦ hPne (by simp [hPU, hU])
  have hUdeg : U.natDegree = 0 := by
    have h1 := natDegree_mul hprod_monic.ne_zero hUne
    rw [← hPU, hprod_deg, hcard] at h1
    omega
  obtain ⟨c, hcU⟩ := natDegree_eq_zero.mp hUdeg
  have hcne : c ≠ 0 := fun hc ↦ hUne (by simp [← hcU, hc])
  have hPform : P = C c * ∏ r ∈ S, (X - C r) := by
    rw [hPU, ← hcU, mul_comm]
  let Q : ℂ → ℂ[X] := fun k ↦ C c * ∏ r ∈ S.erase k, (X - C r)
  have hPQ : ∀ k ∈ S, P = (X - C k) * Q k := by
    intro k hk
    rw [hPform, ← Finset.mul_prod_erase S _ hk]
    dsimp [Q]
    ring
  have hsum_op : diffOp P (fun y ↦ ∑ k ∈ S, simpleRootKernel P k a g y) x =
      ∑ k ∈ S, diffOp P (simpleRootKernel P k a g) x := by
    rw [diffOp_def]
    have hfn : (fun y ↦ ∑ k ∈ S, simpleRootKernel P k a g y) =
        ∑ k ∈ S, simpleRootKernel P k a g :=
      funext fun y ↦ (Finset.sum_apply y S _).symm
    have hiter : ∀ m ∈ Finset.range (P.natDegree + 1),
        P.coeff m * iteratedDeriv m (fun y ↦ ∑ k ∈ S, simpleRootKernel P k a g y) x =
          ∑ k ∈ S, P.coeff m * iteratedDeriv m (simpleRootKernel P k a g) x := by
      intro m _
      rw [hfn, iteratedDeriv_sum fun k _ ↦
        (contDiff_simpleRootKernel_top P k a hg).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
        Finset.mul_sum]
    rw [Finset.sum_congr rfl hiter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ (diffOp_def P (simpleRootKernel P k a g) x).symm
  rw [hsum_op]
  have hterm : ∀ k ∈ S, diffOp P (simpleRootKernel P k a g) x =
      diffOp ((1 / P.derivative.eval k) • Q k) g x := by
    intro k hk
    rw [diffOp_simpleRootKernel (hPQ k hk) a hg x, diffOp_smul]
  rw [Finset.sum_congr rfl hterm]
  have hpoly_sum : ∀ T : Finset ℂ,
      diffOp (∑ k ∈ T, (1 / P.derivative.eval k) • Q k) g x =
        ∑ k ∈ T, diffOp ((1 / P.derivative.eval k) • Q k) g x := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, diffOp_add, ih, Finset.sum_insert hks]
  rw [← hpoly_sum S]
  have hlagrange : (∑ k ∈ S, (1 / P.derivative.eval k) • Q k) = 1 := by
    have hdeg_lhs : (∑ k ∈ S, (1 / P.derivative.eval k) • Q k).natDegree < S.card := by
      refine lt_of_le_of_lt (natDegree_sum_le S _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun k hk ↦ ?_⟩
      refine lt_of_le_of_lt (natDegree_smul_le _ _) ?_
      dsimp [Q]
      refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
      rw [natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_lt_card (Finset.erase_ssubset hk)
    have hdeg_one : (1 : ℂ[X]).natDegree < S.card := by
      rw [natDegree_one, hcard]
      omega
    refine eq_of_natDegree_lt_card_of_eval_eq (ι := S) _ _ Subtype.val_injective (fun s ↦ ?_)
      (by simpa [Fintype.card_coe] using max_lt hdeg_lhs hdeg_one)
    have hs : s.1 ∈ S := s.2
    change evalRingHom s.1 (∑ k ∈ S, (1 / P.derivative.eval k) • Q k) = evalRingHom s.1 1
    rw [map_sum, map_one, Finset.sum_eq_single s.1]
    · have hPs : P.derivative.eval s.1 = (Q s.1).eval s.1 := by
        rw [hPQ s.1 hs, derivative_mul]
        simp
      have hQs_ne : (Q s.1).eval s.1 ≠ 0 := by
        dsimp [Q]
        rw [eval_mul, eval_C, eval_prod]
        refine mul_ne_zero hcne (Finset.prod_ne_zero_iff.mpr fun r hr ↦ ?_)
        simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hr).symm
      change ((1 / P.derivative.eval s.1) • Q s.1).eval s.1 = 1
      rw [smul_eq_C_mul, eval_mul, eval_C, hPs, one_div_mul_cancel hQs_ne]
    · intro k hk hks
      change ((1 / P.derivative.eval k) • Q k).eval s.1 = 0
      rw [smul_eq_C_mul, eval_mul, eval_C]
      dsimp [Q]
      rw [eval_mul, eval_C, eval_prod]
      have hzero : ∏ r ∈ S.erase k, (X - C r).eval s.1 = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hks.symm, hs⟩) ?_
        simp
      rw [hzero, mul_zero, mul_zero]
    · intro hns
      exact absurd hs hns
  rw [hlagrange, diffOp_one]

/-- Forward difference operator $\Delta f(x) = f(x + 1) - f(x)$
(`eq: Simple Difference Equation`). -/
@[expose] def forwardDiff (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  f (x + 1) - f x

lemma forwardDiff_def (f : ℝ → ℂ) (x : ℝ) :
    forwardDiff f x = f (x + 1) - f x := rfl

@[simp]
lemma forwardDiff_add (f g : ℝ → ℂ) (x : ℝ) :
    forwardDiff (fun t ↦ f t + g t) x = forwardDiff f x + forwardDiff g x := by
  simp only [forwardDiff_def]
  ring

@[simp]
lemma forwardDiff_sub (f g : ℝ → ℂ) (x : ℝ) :
    forwardDiff (fun t ↦ f t - g t) x = forwardDiff f x - forwardDiff g x := by
  simp only [forwardDiff_def]
  ring

@[simp]
lemma forwardDiff_smul (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    forwardDiff (fun t ↦ c * f t) x = c * forwardDiff f x := by
  simp only [forwardDiff_def]
  ring

/-- Unit periodicity predicate $h(x + 1) = h(x)$ for homogeneous solutions of the simple
difference equation. -/
@[expose] def IsPeriodicOne (h : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, h (x + 1) = h x

lemma isPeriodicOne_iff (h : ℝ → ℂ) :
    IsPeriodicOne h ↔ ∀ x : ℝ, h (x + 1) = h x := Iff.rfl

/-- Two functions have the same forward difference if and only if their difference is
$1$-periodic. -/
theorem forwardDiff_eq_iff_isPeriodicOne_sub (f₁ f₂ : ℝ → ℂ) :
    (∀ x : ℝ, forwardDiff f₁ x = forwardDiff f₂ x) ↔
      IsPeriodicOne (fun x ↦ f₁ x - f₂ x) := by
  simp only [forwardDiff_def, isPeriodicOne_iff]
  constructor
  · intro h x
    have hx := h x
    linear_combination hx
  · intro h x
    have hx := h x
    linear_combination hx

/-- Characteristic entire function $P(z) = e^z - 1$ associated to the formal Taylor series
$f(x + 1) - f(x) = (e^{d/dx} - 1) f(x)$ (`eq: P(z) infinite`). -/
@[expose] noncomputable def expSubOne (z : ℂ) : ℂ :=
  Complex.exp z - 1

lemma expSubOne_def (z : ℂ) : expSubOne z = Complex.exp z - 1 := rfl

/-- The zeros of $P(z) = e^z - 1$ are precisely $z = 2\pi i k$ for $k \in \mathbb{Z}$. -/
theorem expSubOne_eq_zero_iff (z : ℂ) :
    expSubOne z = 0 ↔ ∃ k : ℤ, z = 2 * Real.pi * Complex.I * (k : ℂ) := by
  rw [expSubOne_def, sub_eq_zero, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; ring⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; ring⟩⟩

/-- Every zero $z = 2\pi i k$ of $P(z) = e^z - 1$ is simple, with $P'(2\pi i k) = 1$. -/
theorem expSubOne_zeros_simple (k : ℤ) :
    expSubOne (2 * Real.pi * Complex.I * (k : ℂ)) = 0 ∧
      HasDerivAt expSubOne 1 (2 * Real.pi * Complex.I * (k : ℂ)) := by
  refine ⟨(expSubOne_eq_zero_iff _).mpr ⟨k, rfl⟩, ?_⟩
  have hzero : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
    have h := (expSubOne_eq_zero_iff (2 * Real.pi * Complex.I * (k : ℂ))).mpr ⟨k, rfl⟩
    rw [expSubOne_def, sub_eq_zero] at h
    exact h
  have hd : HasDerivAt expSubOne (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)))
      (2 * Real.pi * Complex.I * (k : ℂ)) := by
    have heq : expSubOne = fun z : ℂ ↦ Complex.exp z - 1 := funext expSubOne_def
    rw [heq]
    exact (Complex.hasDerivAt_exp _).sub_const 1
  rwa [hzero] at hd

end

end Papers.arxiv_2308_16312
