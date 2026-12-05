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

public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2308_16312.DifferenceCorrection

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Monomial Difference Equation and Polynomial Representations

Formalization of Subsection 4.1 and the Faulhaber polynomial representation in Subsection 4.2 of
Alexander Aycock, *"On Euler's Solution of the simple Difference Equation"* (`arXiv:2308.16312v1`).

## Main declarations

- `Papers.«arxiv-2308.16312».iteratedDeriv_exp_neg_mul_inv`: parametric differentiation
  $\frac{d^n}{da^n}(e^{-ax} a^{-1}) =
  e^{-ax} \frac{(-1)^n}{a^{n+1}} \sum_{k=0}^n \frac{n!}{k!} (ax)^k$.
- `Papers.«arxiv-2308.16312».exp_mul_integral_pow_mul_exp`: definite exponential-monomial integral
  $e^{ax} \int_0^x e^{-at} t^n\,dt =
  -\frac{1}{a^{n+1}} \sum_{k=0}^n \frac{n!}{k!} a^k x^k + e^{ax}\frac{n!}{a^{n+1}}$.
- `Papers.«arxiv-2308.16312».monomialDiffCoeffA`: coefficients $A(n, j)$ from the series solution.
- `Papers.«arxiv-2308.16312».orderedPolySol`: polynomial part of Euler's corrected series for
  $g(x) = x^n$.
- `Papers.«arxiv-2308.16312».correctedEulerSolution_pow_eq`: decomposition of
  `correctedEulerSolution` at $g(t) = t^n$ ($n \ge 1$) into `orderedPolySol n` plus a
  $1$-periodic remainder.
- `Papers.«arxiv-2308.16312».monomialDiffCoeffB`: Bernoulli coefficients $B(n, j)$.
- `Papers.«arxiv-2308.16312».faulhaberSol`: Faulhaber polynomial solution of $f(x+1) - f(x) = x^n$.

## Source correspondence

- `eq: Case x^0` (`main.tex:273–288`): `iteratedDeriv_exp_neg_mul_inv`.
- `main.tex:291`: `exp_mul_integral_pow_mul_exp`.
- `eq: Solution x^n` (`main.tex:296`), `eq: Ordered x^n` (`main.tex:320`):
  `orderedPolySol`, `periodicRemainderPow`, `correctedEulerSolution_pow_eq`,
  `forwardDiff_orderedPolySol`.
- `eq: Faulhaber` (`main.tex:311–317`): `faulhaberSol`, `faulhaberSol_nat_eq_sum_Ico`,
  `forwardDiff_faulhaberSol`.
- `eq: Definition Coefficients B` (`main.tex:326`), `eq: Definition Coefficients A`
  (`main.tex:332`): `monomialDiffCoeffB`, `monomialDiffCoeffA`.
-/

namespace Papers.arxiv_2308_16312

open scoped BigOperators Topology
open Complex Filter MeasureTheory Set intervalIntegral

public section

/-! ### Subsection 4.1: Parametric Differentiation and Exponential-Monomial Integrals -/

private lemma hasDerivAt_mul_const_pow (k : ℕ) (c a : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (z * c) ^ k) ((k : ℂ) * (a * c) ^ (k - 1) * c) a := by
  induction k with
  | zero => simpa using hasDerivAt_const a (1 : ℂ)
  | succ k ih =>
    have hmul := ih.fun_mul ((hasDerivAt_id a).mul_const c)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, id_eq] at hmul ⊢
    convert hmul using 1
    · ext z; rw [pow_succ]
    · cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ (a * c) k]
        ring

private lemma hasDerivAt_ofReal_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ k) ((k : ℂ) * (t : ℂ) ^ (k - 1)) t := by
  induction k with
  | zero => simpa using hasDerivAt_const t (1 : ℂ)
  | succ k ih =>
    have hmul := ih.fun_mul ((hasDerivAt_id t).ofReal_comp)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, id_eq, ofReal_one] at hmul ⊢
    convert hmul using 1
    · ext s; rw [pow_succ]
    · cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ (t : ℂ) k]
        ring

/-- Parametric differentiation (`eq: Case x^0`, `main.tex:273–288`): for $a \ne 0$ and
$n \in \mathbb{N}$,
$\frac{d^n}{da^n}(e^{-ax} a^{-1}) =
e^{-ax} \frac{(-1)^n}{a^{n+1}} \sum_{k=0}^n \frac{n!}{k!} (ax)^k$. -/
theorem iteratedDeriv_exp_neg_mul_inv (n : ℕ) (x : ℝ) {a : ℂ} (ha : a ≠ 0) :
    iteratedDeriv n (fun z : ℂ ↦ Complex.exp (-z * (x : ℂ)) * z⁻¹) a =
      Complex.exp (-a * (x : ℂ)) * ((-1 : ℂ) ^ n / a ^ (n + 1)) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * (a * (x : ℂ)) ^ k := by
  induction n generalizing a with
  | zero =>
    simp [div_eq_mul_inv]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    let G : ℂ → ℂ := fun z ↦
      Complex.exp (-z * (x : ℂ)) * ((-1 : ℂ) ^ n / z ^ (n + 1)) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * (z * (x : ℂ)) ^ k
    have hev : iteratedDeriv n (fun z : ℂ ↦ Complex.exp (-z * (x : ℂ)) * z⁻¹) =ᶠ[𝓝 a] G := by
      filter_upwards [isOpen_ne.mem_nhds ha] with z hz
      exact ih hz
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * (x : ℂ)))
        (Complex.exp (-a * (x : ℂ)) * (-(x : ℂ))) a := by
      have hl : HasDerivAt (fun z : ℂ ↦ -z * (x : ℂ)) (-1 * (x : ℂ)) a :=
        ((hasDerivAt_id a).neg).mul_const (x : ℂ)
      rw [neg_one_mul] at hl
      exact (Complex.hasDerivAt_exp (-a * (x : ℂ))).comp a hl
    have hpow_ne : a ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) ha
    have hpow : HasDerivAt (fun z : ℂ ↦ z ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * a ^ n) a := by
      simpa using hasDerivAt_mul_const_pow (n + 1) 1 a
    have h2 : HasDerivAt (fun z : ℂ ↦ (-1 : ℂ) ^ n / z ^ (n + 1))
        ((-1 : ℂ) ^ n * (-(((n + 1 : ℕ) : ℂ) * a ^ n) / (a ^ (n + 1)) ^ 2)) a := by
      convert (HasDerivAt.inv hpow hpow_ne).const_mul ((-1 : ℂ) ^ n) using 1
      ext z; simp [div_eq_mul_inv]
    have h3 : HasDerivAt (fun z : ℂ ↦ ∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * (z * (x : ℂ)) ^ k)
        (∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) *
            ((k : ℂ) * (a * (x : ℂ)) ^ (k - 1) * (x : ℂ))) a := by
      convert HasDerivAt.sum (u := Finset.range (n + 1)) fun k _ ↦
        (hasDerivAt_mul_const_pow k (x : ℂ) a).const_mul
          ((n.factorial : ℂ) / (k.factorial : ℂ)) using 1
      ext z; simp
    have hprod := (h1.mul h2).mul h3
    have hGderiv : deriv G a = _ := hprod.deriv
    rw [hGderiv]
    set S : ℂ := ∑ k ∈ Finset.range (n + 1),
      ((n.factorial : ℂ) / (k.factorial : ℂ)) * (a * (x : ℂ)) ^ k
    have hsum_split : ∑ k ∈ Finset.range (n + 1),
        ((n.factorial : ℂ) / (k.factorial : ℂ)) *
          ((k : ℂ) * (a * (x : ℂ)) ^ (k - 1) * (x : ℂ)) =
        (x : ℂ) * ∑ m ∈ Finset.range n,
          ((n.factorial : ℂ) / (m.factorial : ℂ)) * (a * (x : ℂ)) ^ m := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfact : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ m
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [hfact]
      field_simp [hm1]
      push_cast
      ring
    rw [hsum_split]
    have hcancel : (a * (x : ℂ)) * S -
        a * ((x : ℂ) * ∑ m ∈ Finset.range n,
          ((n.factorial : ℂ) / (m.factorial : ℂ)) * (a * (x : ℂ)) ^ m) =
        (a * (x : ℂ)) ^ (n + 1) := by
      have h1' : (a * (x : ℂ)) * S = ∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * (a * (x : ℂ)) ^ (k + 1) := by
        dsimp [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      have h2' : a * ((x : ℂ) * ∑ m ∈ Finset.range n,
          ((n.factorial : ℂ) / (m.factorial : ℂ)) * (a * (x : ℂ)) ^ m) =
          ∑ m ∈ Finset.range n,
            ((n.factorial : ℂ) / (m.factorial : ℂ)) * (a * (x : ℂ)) ^ (m + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ]; ring
      rw [h1', h2', Finset.sum_range_succ, add_sub_cancel_left]
      have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [div_self hfn, one_mul]
    have hcoeff_b : ((n + 1 : ℕ) : ℂ) * S + (a * (x : ℂ)) ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 2),
          (((n + 1).factorial : ℂ) / (k.factorial : ℂ)) * (a * (x : ℂ)) ^ k := by
      rw [Finset.sum_range_succ]
      have hfn1 : ((n + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      rw [div_self hfn1, one_mul]
      congr 1
      dsimp [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfact : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ n
      rw [hfact]
      ring
    rw [← hcoeff_b, ← hcancel]
    have hpow_step : a ^ (n + 2) = a ^ (n + 1) * a := by ring
    have hpow_step' : a ^ (n + 1) = a ^ n * a := by ring
    have hneg_pow : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by ring
    rw [hpow_step, hpow_step', hneg_pow]
    dsimp only [Pi.mul_apply]
    field_simp [ha, pow_ne_zero n ha]
    ring

/-- Exponential-monomial integral identity (`main.tex:291`): for $a \ne 0$ and $n \in \mathbb{N}$,
$e^{ax} \int_0^x e^{-at} t^n\,dt =
-\frac{1}{a^{n+1}} \sum_{k=0}^n \frac{n!}{k!} a^k x^k + e^{ax}\frac{n!}{a^{n+1}}$. -/
theorem exp_mul_integral_pow_mul_exp (n : ℕ) {a : ℂ} (ha : a ≠ 0) (x : ℝ) :
    Complex.exp (a * (x : ℂ)) *
        ∫ t in (0 : ℝ)..x, Complex.exp (-a * (t : ℂ)) * (t : ℂ) ^ n =
      -(1 / a ^ (n + 1)) * ∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (x : ℂ) ^ k +
        Complex.exp (a * (x : ℂ)) * ((n.factorial : ℂ) / a ^ (n + 1)) := by
  let F : ℝ → ℂ := fun t ↦
    -Complex.exp (-a * (t : ℂ)) *
      (∑ k ∈ Finset.range (n + 1),
        ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (t : ℂ) ^ k) / a ^ (n + 1)
  have hpow_ne : a ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) ha
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt F (Complex.exp (-a * (t : ℂ)) * (t : ℂ) ^ n) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.exp (-a * (s : ℂ)))
        (a * Complex.exp (-a * (t : ℂ))) t := by
      have hl : HasDerivAt (fun s : ℝ ↦ -a * (s : ℂ)) (-a * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul (-a)
      rw [mul_one] at hl
      have hd := ((Complex.hasDerivAt_exp (-a * (t : ℂ))).comp t hl).neg
      have hv : -(Complex.exp (-a * (t : ℂ)) * -a) = a * Complex.exp (-a * (t : ℂ)) := by ring
      rwa [hv] at hd
    have h2 : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (s : ℂ) ^ k)
        (∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k *
            ((k : ℂ) * (t : ℂ) ^ (k - 1))) t := by
      convert HasDerivAt.sum (u := Finset.range (n + 1)) fun k _ ↦
        (hasDerivAt_ofReal_pow k t).const_mul
          (((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k) using 1
      ext s; simp
    have hprod := (h1.mul h2).div_const (a ^ (n + 1))
    have htel : a * (∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (t : ℂ) ^ k) -
        (∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k *
            ((k : ℂ) * (t : ℂ) ^ (k - 1))) =
        a ^ (n + 1) * (t : ℂ) ^ n := by
      have hs1 : a * (∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (t : ℂ) ^ k) =
          ∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ (k + 1) * (t : ℂ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      have hs2 : (∑ k ∈ Finset.range (n + 1),
          ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k *
            ((k : ℂ) * (t : ℂ) ^ (k - 1))) =
          ∑ m ∈ Finset.range n,
            ((n.factorial : ℂ) / (m.factorial : ℂ)) * a ^ (m + 1) * (t : ℂ) ^ m := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hfact : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
          exact_mod_cast Nat.factorial_succ m
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [hfact]
        field_simp [hm1]
        push_cast
        ring
      rw [hs1, hs2, Finset.sum_range_succ, add_sub_cancel_left]
      have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [div_self hfn, one_mul]
    have hval : (a * Complex.exp (-a * (t : ℂ)) *
          (∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (t : ℂ) ^ k) +
        -Complex.exp (-a * (t : ℂ)) *
          (∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k *
              ((k : ℂ) * (t : ℂ) ^ (k - 1)))) / a ^ (n + 1) =
        Complex.exp (-a * (t : ℂ)) * (t : ℂ) ^ n := by
      have hfac : a * Complex.exp (-a * (t : ℂ)) *
          (∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (t : ℂ) ^ k) +
        -Complex.exp (-a * (t : ℂ)) *
          (∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k *
              ((k : ℂ) * (t : ℂ) ^ (k - 1))) =
        Complex.exp (-a * (t : ℂ)) *
          (a * (∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (t : ℂ) ^ k) -
          (∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k *
              ((k : ℂ) * (t : ℂ) ^ (k - 1)))) := by ring
      rw [hfac, htel]
      field_simp [hpow_ne]
    rwa [hval] at hprod
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ)) * (t : ℂ) ^ n) volume 0 x :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.pow n)).intervalIntegrable 0 x
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = -((n.factorial : ℂ) / a ^ (n + 1)) := by
    dsimp [F]
    rw [mul_zero, Complex.exp_zero, Finset.sum_range_succ']
    have hzero_sum : ∑ m ∈ Finset.range n,
        ((n.factorial : ℂ) / ((m + 1).factorial : ℂ)) *
          a ^ (m + 1) * (0 : ℂ) ^ (m + 1) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [zero_pow (Nat.succ_ne_zero m)]
    rw [hzero_sum, zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    ring
  rw [hF0]
  dsimp [F]
  have hexp_mul : Complex.exp (a * (x : ℂ)) * Complex.exp (-a * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : a * (x : ℂ) + -a * (x : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  calc
    Complex.exp (a * (x : ℂ)) *
        (-Complex.exp (-a * (x : ℂ)) *
          (∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (x : ℂ) ^ k) / a ^ (n + 1) -
          -((n.factorial : ℂ) / a ^ (n + 1)))
      = -(1 / a ^ (n + 1)) * (Complex.exp (a * (x : ℂ)) * Complex.exp (-a * (x : ℂ))) *
          (∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (x : ℂ) ^ k) +
        Complex.exp (a * (x : ℂ)) * ((n.factorial : ℂ) / a ^ (n + 1)) := by ring
    _ = -(1 / a ^ (n + 1)) *
          (∑ k ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (k.factorial : ℂ)) * a ^ k * (x : ℂ) ^ k) +
        Complex.exp (a * (x : ℂ)) * ((n.factorial : ℂ) / a ^ (n + 1)) := by
        rw [hexp_mul, mul_one]

/-! ### Series and Polynomial Solutions for $g(x) = x^n$ -/

/-- Series coefficients $A(n, j) = -\frac{n!}{j!} \sum_{k \in \mathbb{Z} \setminus \{0\}}
(2\pi i k)^{j - (n + 1)}$ (`eq: Definition Coefficients A`, `main.tex:332`), grouped symmetrically
over $k \in \mathbb{N}^+$. -/
@[expose] noncomputable def monomialDiffCoeffA (n j : ℕ) : ℂ :=
  -((n.factorial : ℂ) / (j.factorial : ℂ)) *
    ∑' k : ℕ+,
      ((2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) +
        (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)))

lemma monomialDiffCoeffA_def (n j : ℕ) :
    monomialDiffCoeffA n j =
      -((n.factorial : ℂ) / (j.factorial : ℂ)) *
        ∑' k : ℕ+,
          ((2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) +
            (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) :=
  rfl

/-- At $j = n$, the odd exponent $-1$ cancels between $+k$ and $-k$, so $A(n, n) = 0$. -/
@[simp]
lemma monomialDiffCoeffA_self (n : ℕ) : monomialDiffCoeffA n n = 0 := by
  rw [monomialDiffCoeffA_def]
  have hexp : (n : ℤ) - ((n + 1 : ℕ) : ℤ) = -1 := by omega
  have hzero : (fun k : ℕ+ ↦
      (2 * Real.pi * Complex.I * (k : ℂ)) ^ ((n : ℤ) - ((n + 1 : ℕ) : ℤ)) +
        (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((n : ℤ) - ((n + 1 : ℕ) : ℤ))) =
      fun _ ↦ 0 := by
    ext k
    have hneg : -2 * Real.pi * Complex.I * (k : ℂ) = -(2 * Real.pi * Complex.I * (k : ℂ)) := by ring
    rw [hexp, zpow_neg_one, zpow_neg_one, hneg, inv_neg, add_neg_cancel]
  rw [hzero, tsum_zero, mul_zero]

/-- Polynomial part of Euler's ordered series solution for $g(x) = x^n$
(`eq: Ordered x^n`, `main.tex:320`). -/
@[expose] noncomputable def orderedPolySol (n : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) - (x : ℂ) ^ n / 2 +
    ∑ j ∈ Finset.range (n + 1), monomialDiffCoeffA n j * (x : ℂ) ^ j

lemma orderedPolySol_def (n : ℕ) (x : ℝ) :
    orderedPolySol n x =
      (x : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) - (x : ℂ) ^ n / 2 +
        ∑ j ∈ Finset.range (n + 1), monomialDiffCoeffA n j * (x : ℂ) ^ j :=
  rfl

/-- $1$-periodic lower-endpoint remainder from integrating $e^{\pm 2\pi i k t} t^n$ on $[0, x]$
(`eq: Solution x^n`, `main.tex:296`). -/
@[expose] noncomputable def periodicRemainderPow (n : ℕ) (x : ℝ) : ℂ :=
  ∑' k : ℕ+,
    ((n.factorial : ℂ) / (2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
      (n.factorial : ℂ) / (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))

lemma periodicRemainderPow_def (n : ℕ) (x : ℝ) :
    periodicRemainderPow n x =
      ∑' k : ℕ+,
        ((n.factorial : ℂ) / (2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
          (n.factorial : ℂ) / (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) :=
  rfl

/-- The lower-endpoint oscillatory series `periodicRemainderPow n` is $1$-periodic. -/
theorem isPeriodicOne_periodicRemainderPow (n : ℕ) :
    IsPeriodicOne (periodicRemainderPow n) := by
  rw [isPeriodicOne_iff]
  intro x
  rw [periodicRemainderPow_def, periodicRemainderPow_def]
  refine tsum_congr fun k ↦ ?_
  have hp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
    have hs : 2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) +
          ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hs, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (k : ℤ), mul_one]
  have hm : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
    have hs : -2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) +
          -(((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      simp only [Int.cast_natCast, ofReal_add, ofReal_one]; ring
    have he1 : Complex.exp (-(((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I))) = 1 := by
      rw [Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I (k : ℤ), inv_one]
    rw [hs, Complex.exp_add, he1, mul_one]
  rw [hp, hm]

private lemma summable_two_pi_i_zpow {m : ℤ} (hm : m ≤ -2) :
    Summable (fun k : ℕ+ ↦
      (2 * Real.pi * Complex.I * (k : ℂ)) ^ m +
        (-2 * Real.pi * Complex.I * (k : ℂ)) ^ m) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, m = -((r + 2 : ℕ) : ℤ) := ⟨(-m - 2).toNat, by omega⟩
  have hdom : Summable (fun k : ℕ+ ↦ 2 / ((2 * Real.pi) ^ (r + 2) * (k : ℝ) ^ 2)) := by
    have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hp : Summable (fun k : ℕ+ ↦ (1 : ℝ) / ((k : ℕ) : ℝ) ^ 2) :=
      h0.comp_injective PNat.coe_injective
    convert hp.mul_left (2 / (2 * Real.pi) ^ (r + 2)) using 1
    ext k; ring
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  rw [hr, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hn1 : ‖(2 * Real.pi * Complex.I * (k : ℂ)) ^ (r + 2)‖ =
      (2 * Real.pi) ^ (r + 2) * (k : ℝ) ^ (r + 2) := by
    rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast, mul_one, mul_pow]
  have hn2 : ‖(-2 * Real.pi * Complex.I * (k : ℂ)) ^ (r + 2)‖ =
      (2 * Real.pi) ^ (r + 2) * (k : ℝ) ^ (r + 2) := by
    have hneg : -2 * Real.pi * Complex.I * (k : ℂ) = -(2 * Real.pi * Complex.I * (k : ℂ)) := by ring
    rw [hneg, norm_pow, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      Complex.norm_natCast, mul_one, mul_pow]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.pos
  have hkpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (r + 2) :=
    pow_le_pow_right₀ hk1 (by omega)
  have hden_le : (2 * Real.pi) ^ (r + 2) * (k : ℝ) ^ 2 ≤
      (2 * Real.pi) ^ (r + 2) * (k : ℝ) ^ (r + 2) :=
    mul_le_mul_of_nonneg_left hkpow (by positivity)
  calc ‖((2 * Real.pi * Complex.I * (k : ℂ)) ^ (r + 2))⁻¹ +
          ((-2 * Real.pi * Complex.I * (k : ℂ)) ^ (r + 2))⁻¹‖
      ≤ ‖((2 * Real.pi * Complex.I * (k : ℂ)) ^ (r + 2))⁻¹‖ +
          ‖((-2 * Real.pi * Complex.I * (k : ℂ)) ^ (r + 2))⁻¹‖ := norm_add_le _ _
    _ = 2 / ((2 * Real.pi) ^ (r + 2) * (k : ℝ) ^ (r + 2)) := by
        rw [norm_inv, norm_inv, hn1, hn2]; ring
    _ ≤ 2 / ((2 * Real.pi) ^ (r + 2) * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) hden_le

private lemma summable_periodicRemainderPow {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Summable (fun k : ℕ+ ↦
      (n.factorial : ℂ) / (2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
        (n.factorial : ℂ) / (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) := by
  have hdom : Summable (fun k : ℕ+ ↦
      2 * (n.factorial : ℝ) / ((2 * Real.pi) ^ (n + 1) * (k : ℝ) ^ 2)) := by
    have h0 : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hp : Summable (fun k : ℕ+ ↦ (1 : ℝ) / ((k : ℕ) : ℝ) ^ 2) :=
      h0.comp_injective PNat.coe_injective
    convert hp.mul_left (2 * (n.factorial : ℝ) / (2 * Real.pi) ^ (n + 1)) using 1
    ext k; ring
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  have he1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
        ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have he2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
    have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
        ((-2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hn1 : ‖(2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1)‖ =
      (2 * Real.pi) ^ (n + 1) * (k : ℝ) ^ (n + 1) := by
    rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast, mul_one, mul_pow]
  have hn2 : ‖(-2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1)‖ =
      (2 * Real.pi) ^ (n + 1) * (k : ℝ) ^ (n + 1) := by
    have hneg : -2 * Real.pi * Complex.I * (k : ℂ) = -(2 * Real.pi * Complex.I * (k : ℂ)) := by ring
    rw [hneg, norm_pow, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      Complex.norm_natCast, mul_one, mul_pow]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.pos
  have hkpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (n + 1) := pow_le_pow_right₀ hk1 (by omega)
  have hden_le : (2 * Real.pi) ^ (n + 1) * (k : ℝ) ^ 2 ≤
      (2 * Real.pi) ^ (n + 1) * (k : ℝ) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left hkpow (by positivity)
  calc ‖(n.factorial : ℂ) / (2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
        (n.factorial : ℂ) / (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖
      ≤ ‖(n.factorial : ℂ) / (2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ +
          ‖(n.factorial : ℂ) / (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ := norm_add_le _ _
    _ = 2 * (n.factorial : ℝ) / ((2 * Real.pi) ^ (n + 1) * (k : ℝ) ^ (n + 1)) := by
        rw [norm_mul, norm_mul, norm_div, norm_div, he1, he2, hn1, hn2, Complex.norm_natCast]
        ring
    _ ≤ 2 * (n.factorial : ℝ) / ((2 * Real.pi) ^ (n + 1) * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

/-- Evaluation of `correctedEulerSolution` on $g(t) = t^n$ ($n \ge 1$) (`eq: Solution x^n` and
`eq: Ordered x^n`, `main.tex:296, 320`):
$f(x) = \frac{x^{n+1}}{n+1} - \frac{x^n}{2} + \sum_{j=0}^n A(n, j) x^j + h(x)$ with
$h(x+1) = h(x)$. -/
theorem correctedEulerSolution_pow_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    correctedEulerSolution (fun t : ℝ ↦ (t : ℂ) ^ n) x =
      orderedPolySol n x + periodicRemainderPow n x := by
  have hcd : ContDiff ℝ 2 (fun t : ℝ ↦ (t : ℂ) ^ n) :=
    Complex.ofRealCLM.contDiff.pow n
  have hg0 : ((0 : ℝ) : ℂ) ^ n = 0 := by
    rw [ofReal_zero, zero_pow (by omega)]
  have hsum := summable_correctedEulerTerm_of_zero hcd hg0 x
  rw [correctedEulerSolution_eq_tsum_of_summable hsum]
  have hint_pow : ∫ t in (0 : ℝ)..x, (t : ℂ) ^ n = (x : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) ((t : ℂ) ^ n) t := by
      intro t _
      have hp := (hasDerivAt_ofReal_pow (n + 1) t).div_const ((n + 1 : ℕ) : ℂ)
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hp
      have hv : ((n + 1 : ℂ) * (t : ℂ) ^ n) / (n + 1 : ℂ) = (t : ℂ) ^ n := by
        field_simp [hn1]
      convert hp using 1
      · ext s; push_cast; rfl
      · exact hv.symm
    rw [integral_eq_sub_of_hasDerivAt hd ((Complex.continuous_ofReal.pow n).intervalIntegrable 0 x)]
    simp [zero_pow (Nat.succ_ne_zero n)]
  rw [hint_pow]
  have hterm : ∀ k : ℕ+, correctedEulerTerm (fun t : ℝ ↦ (t : ℂ) ^ n) k x =
      (∑ j ∈ Finset.range (n + 1),
        -((n.factorial : ℂ) / (j.factorial : ℂ)) *
          ((2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) +
            (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) *
          (x : ℂ) ^ j) +
      ((n.factorial : ℂ) / (2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
        (n.factorial : ℂ) / (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) := by
    intro k
    rw [correctedEulerTerm_def]
    have ha1 : 2 * Real.pi * Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
        I_ne_zero) (Nat.cast_ne_zero.mpr k.ne_zero)
    have ha2 : -2 * Real.pi * Complex.I * (k : ℂ) ≠ 0 := by
      have hneg : -2 * Real.pi * Complex.I * (k : ℂ) =
          -(2 * Real.pi * Complex.I * (k : ℂ)) := by ring
      rw [hneg]
      exact neg_ne_zero.mpr ha1
    have hi1 := exp_mul_integral_pow_mul_exp n ha1 x
    have hi2 := exp_mul_integral_pow_mul_exp n ha2 x
    have hneg1 : (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ)) *
        (t : ℂ) ^ n) =
        fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * (t : ℂ) ^ n := by
      ext t; congr 2; ring
    have hneg2 : (fun t : ℝ ↦ Complex.exp (-(-2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ)) *
        (t : ℂ) ^ n) =
        fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * (t : ℂ) ^ n := by
      ext t; congr 2; ring
    rw [hneg1] at hi1
    rw [hneg2] at hi2
    rw [hi1, hi2]
    have hsum_eq : ∑ j ∈ Finset.range (n + 1),
        (-((n.factorial : ℂ) / (j.factorial : ℂ)) *
          ((2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) +
            (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) *
          (x : ℂ) ^ j) =
        -(1 / (2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1)) *
          ∑ j ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (j.factorial : ℂ)) *
              (2 * Real.pi * Complex.I * (k : ℂ)) ^ j * (x : ℂ) ^ j +
        -(1 / (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1)) *
          ∑ j ∈ Finset.range (n + 1),
            ((n.factorial : ℂ) / (j.factorial : ℂ)) *
              (-2 * Real.pi * Complex.I * (k : ℂ)) ^ j * (x : ℂ) ^ j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hz1 : (2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) =
          (2 * Real.pi * Complex.I * (k : ℂ)) ^ j /
            (2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) := by
        rw [zpow_sub₀ ha1, zpow_natCast, zpow_natCast]
      have hz2 : (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) =
          (-2 * Real.pi * Complex.I * (k : ℂ)) ^ j /
            (-2 * Real.pi * Complex.I * (k : ℂ)) ^ (n + 1) := by
        rw [zpow_sub₀ ha2, zpow_natCast, zpow_natCast]
      rw [hz1, hz2]
      ring
    rw [hsum_eq]
    ring
  simp_rw [hterm]
  have hsum_poly : Summable (fun k : ℕ+ ↦ ∑ j ∈ Finset.range (n + 1),
      -((n.factorial : ℂ) / (j.factorial : ℂ)) *
        ((2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) +
          (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) *
        (x : ℂ) ^ j) := by
    refine summable_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hcoeff_sum : Summable (fun k : ℕ+ ↦
        (2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) +
          (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) := by
      by_cases hjn : j = n
      · subst hjn
        have hexp : (j : ℤ) - ((j + 1 : ℕ) : ℤ) = -1 := by omega
        have h0 : (fun k : ℕ+ ↦
            (2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((j + 1 : ℕ) : ℤ)) +
              (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((j + 1 : ℕ) : ℤ))) =
            fun _ ↦ 0 := by
          ext k
          have hneg : -2 * Real.pi * Complex.I * (k : ℂ) =
              -(2 * Real.pi * Complex.I * (k : ℂ)) := by ring
          rw [hexp, zpow_neg_one, zpow_neg_one, hneg, inv_neg, add_neg_cancel]
        rw [h0]
        exact summable_zero
      · exact summable_two_pi_i_zpow (by omega)
    exact (hcoeff_sum.mul_left (-((n.factorial : ℂ) / (j.factorial : ℂ)))).mul_right ((x : ℂ) ^ j)
  rw [Summable.tsum_add hsum_poly (summable_periodicRemainderPow hn x)]
  have htsum_swap : (∑' k : ℕ+, ∑ j ∈ Finset.range (n + 1),
      -((n.factorial : ℂ) / (j.factorial : ℂ)) *
        ((2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) +
          (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) *
        (x : ℂ) ^ j) =
      ∑ j ∈ Finset.range (n + 1), monomialDiffCoeffA n j * (x : ℂ) ^ j := by
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [monomialDiffCoeffA_def, ← tsum_mul_left, ← tsum_mul_right]
    · intro j hj
      rw [Finset.mem_range] at hj
      have hcoeff_sum : Summable (fun k : ℕ+ ↦
          (2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) +
            (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) := by
        by_cases hjn : j = n
        · subst hjn
          have hexp : (j : ℤ) - ((j + 1 : ℕ) : ℤ) = -1 := by omega
          have h0 : (fun k : ℕ+ ↦
              (2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((j + 1 : ℕ) : ℤ)) +
                (-2 * Real.pi * Complex.I * (k : ℂ)) ^ ((j : ℤ) - ((j + 1 : ℕ) : ℤ))) =
              fun _ ↦ 0 := by
            ext k
            have hneg : -2 * Real.pi * Complex.I * (k : ℂ) =
                -(2 * Real.pi * Complex.I * (k : ℂ)) := by ring
            rw [hexp, zpow_neg_one, zpow_neg_one, hneg, inv_neg, add_neg_cancel]
          rw [h0]
          exact summable_zero
        · exact summable_two_pi_i_zpow (by omega)
      exact (hcoeff_sum.mul_left (-((n.factorial : ℂ) / (j.factorial : ℂ)))).mul_right
        ((x : ℂ) ^ j)
  rw [htsum_swap, orderedPolySol_def, periodicRemainderPow_def]
  ring

/-- The polynomial part `orderedPolySol n` solves $f(x + 1) - f(x) = x^n$ for all
$x \in \mathbb{R}$. -/
theorem forwardDiff_orderedPolySol {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    forwardDiff (orderedPolySol n) x = (x : ℂ) ^ n := by
  have hcd : ContDiff ℝ 2 (fun t : ℝ ↦ (t : ℂ) ^ n) :=
    Complex.ofRealCLM.contDiff.pow n
  have hmain := (forwardDiff_correctedEulerSolution hcd x).2
  have hper := (isPeriodicOne_iff _).mp (isPeriodicOne_periodicRemainderPow n) x
  rw [forwardDiff_def, correctedEulerSolution_pow_eq hn (x + 1),
    correctedEulerSolution_pow_eq hn x] at hmain
  rw [forwardDiff_def]
  linear_combination hmain - hper

/-! ### Subsection 4.2: Faulhaber Polynomial Solution -/

/-- Bernoulli polynomial coefficients $B(n, j) = \frac{1}{n + 1}\binom{n + 1}{j} B_j$ for $j \ge 2$
and $0$ otherwise (`eq: Definition Coefficients B`, `main.tex:326–329`). -/
@[expose] def monomialDiffCoeffB (n j : ℕ) : ℚ :=
  if 2 ≤ j then
    (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1).choose j : ℚ) * bernoulli j
  else 0

lemma monomialDiffCoeffB_def (n j : ℕ) :
    monomialDiffCoeffB n j =
      if 2 ≤ j then
        (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1).choose j : ℚ) * bernoulli j
      else 0 :=
  rfl

/-- Faulhaber polynomial solution of $f(x + 1) - f(x) = x^n$
(`eq: Faulhaber`, `main.tex:311–315`). -/
@[expose] noncomputable def faulhaberSol (n : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) - (x : ℂ) ^ n / 2 +
    ∑ j ∈ Finset.Icc 2 n, (monomialDiffCoeffB n j : ℂ) * (x : ℂ) ^ (n + 1 - j)

lemma faulhaberSol_def (n : ℕ) (x : ℝ) :
    faulhaberSol n x =
      (x : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) - (x : ℂ) ^ n / 2 +
        ∑ j ∈ Finset.Icc 2 n, (monomialDiffCoeffB n j : ℂ) * (x : ℂ) ^ (n + 1 - j) :=
  rfl

/-- At natural numbers $m \in \mathbb{N}$, `faulhaberSol n m` equals the discrete power sum
$\sum_{k=1}^{m-1} k^n$ (`main.tex:306, 311`). -/
theorem faulhaberSol_nat_eq_sum_Ico {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    faulhaberSol n (m : ℝ) = ∑ k ∈ Finset.Ico 1 m, (k : ℂ) ^ n := by
  have hfaul := sum_range_pow m n
  have hsplit : ∑ i ∈ Finset.range (n + 1),
      bernoulli i * ((n + 1).choose i : ℚ) * (m : ℚ) ^ (n + 1 - i) / (n + 1) =
      (m : ℚ) ^ (n + 1) / ((n + 1 : ℕ) : ℚ) - (m : ℚ) ^ n / 2 +
        ∑ j ∈ Finset.Icc 2 n, monomialDiffCoeffB n j * (m : ℚ) ^ (n + 1 - j) := by
    have hn_sub : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [Finset.sum_range_succ' _ n, hn_sub, Finset.sum_range_succ' _ (n - 1)]
    simp only [bernoulli_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.add_sub_cancel]
    rw [bernoulli_one, Nat.choose_one_right]
    have hn1 : (((n - 1) + 1 + 1 : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hshift : ∑ x ∈ Finset.range (n - 1),
        bernoulli (x + 1 + 1) * (((n - 1) + 1 + 1).choose (x + 1 + 1) : ℚ) *
          (m : ℚ) ^ ((n - 1) + 1 + 1 - (x + 1 + 1)) / (((n - 1) + 1 : ℕ) + 1) =
        ∑ j ∈ Finset.Icc 2 ((n - 1) + 1),
          monomialDiffCoeffB ((n - 1) + 1) j * (m : ℚ) ^ ((n - 1) + 1 + 1 - j) := by
      refine Finset.sum_bij (fun x _ ↦ x + 2) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_range] at hx
        rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x _
        rw [monomialDiffCoeffB_def]
        split_ifs
        · have hidx : x + 1 + 1 = x + 2 := by omega
          rw [hidx]
          push_cast
          ring
        · omega
    rw [hshift]
    have hterm1 : (-1 / 2 : ℚ) * (((n - 1) + 1 + 1 : ℕ) : ℚ) * (m : ℚ) ^ ((n - 1) + 1) /
        (((n - 1) + 1 : ℕ) + 1) = -(m : ℚ) ^ ((n - 1) + 1) / 2 := by
      push_cast at hn1 ⊢
      field_simp [hn1]
    push_cast at hterm1 ⊢
    linarith
  have hcast : ((∑ k ∈ Finset.range m, (k : ℚ) ^ n : ℚ) : ℂ) =
      ((m : ℚ) ^ (n + 1) / ((n + 1 : ℕ) : ℚ) - (m : ℚ) ^ n / 2 +
        ∑ j ∈ Finset.Icc 2 n, monomialDiffCoeffB n j * (m : ℚ) ^ (n + 1 - j) : ℚ) := by
    rw [hfaul, hsplit]
  simp only [Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub, Rat.cast_add,
    Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul] at hcast
  rw [faulhaberSol_def, ofReal_natCast, ← hcast]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 m := by simp
    rw [hrange, Finset.sum_insert hnot0, Nat.cast_zero, zero_pow (by omega), zero_add]

/-- The Faulhaber polynomial `faulhaberSol n` satisfies $f(x + 1) - f(x) = x^n$ for all
$x \in \mathbb{R}$ (`main.tex:317`). -/
theorem forwardDiff_faulhaberSol {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    forwardDiff (faulhaberSol n) x = (x : ℂ) ^ n := by
  let P : Polynomial ℂ :=
    Polynomial.C (1 / ((n + 1 : ℕ) : ℂ)) * (Polynomial.X + 1) ^ (n + 1) -
      Polynomial.C (1 / ((n + 1 : ℕ) : ℂ)) * Polynomial.X ^ (n + 1) -
    Polynomial.C (1 / 2 : ℂ) * ((Polynomial.X + 1) ^ n - Polynomial.X ^ n) +
    ∑ j ∈ Finset.Icc 2 n,
      Polynomial.C (monomialDiffCoeffB n j : ℂ) *
        ((Polynomial.X + 1) ^ (n + 1 - j) - Polynomial.X ^ (n + 1 - j)) -
    Polynomial.X ^ n
  have hPeval : ∀ y : ℝ, P.eval (y : ℂ) = forwardDiff (faulhaberSol n) y - (y : ℂ) ^ n := by
    intro y
    rw [forwardDiff_def, faulhaberSol_def, faulhaberSol_def]
    dsimp [P]
    change (Polynomial.evalRingHom (y : ℂ)) _ = _
    simp only [map_sub, map_add, map_mul, map_pow, map_sum, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, ofReal_add, ofReal_one]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  have hPsucc : ∀ m : ℕ, P.eval (((m + 1 : ℕ) : ℂ)) = 0 := by
    intro m
    have hm := hPeval ((m + 1 : ℕ) : ℝ)
    simp only [ofReal_natCast] at hm
    rw [hm, forwardDiff_def]
    have hm1 : (((m + 1 : ℕ) : ℝ) + 1 : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hm1, faulhaberSol_nat_eq_sum_Ico hn (m + 2), faulhaberSol_nat_eq_sum_Ico hn (m + 1)]
    have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotm : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    rw [hIco, Finset.sum_insert hnotm, add_sub_cancel_right, sub_self]
  have hPzero : P = 0 := by
    by_contra hne
    have hinj : Function.Injective (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ)) := by
      intro a b hab
      have := Nat.cast_injective hab
      omega
    have hinf : Set.Infinite {z : ℂ | P.eval z = 0} :=
      Set.infinite_of_injective_forall_mem hinj hPsucc
    exact hinf (Polynomial.finite_setOfPred_isRoot hne)
  have hx := hPeval x
  rw [hPzero, Polynomial.eval_zero] at hx
  linear_combination -hx

end

end Papers.arxiv_2308_16312
