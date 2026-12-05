module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Liu, Xinhua Xiong, "Values and
   recurrence relations for integrals of powers of arctan and logarithm and associated
   Euler-like sums", arXiv:2308.01583, https://arxiv.org/abs/2308.01583. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01583/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogRationalIntegral
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2308_01583.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2308_01583.ArctanLogIntegrals
import Papers.arxiv_2308_01583.ArctanLogSqIntegrals
import Papers.arxiv_2308_01583.ClosedFormIntegrals
import Papers.arxiv_2308_01583.MixedClosedFormIntegrals
import Papers.arxiv_2308_01583.PolylogBase
import Papers.arxiv_2308_01583.WeightedIntegrals

/-!
# Higher Closed-Form Arctan–Logarithmic Integrals in Section 2

Closed-form evaluations and integration-by-parts reductions for higher-degree arctan–logarithmic
unit-interval integrals $I(a, p, q, r)$ from Section 2 of Xiaoyu Liu and Xinhua Xiong, *Values
and recurrence relations for integrals of powers of arctan and logarithm and associated Euler-like
sums* (`1-6.05.tex`, `arXiv:2308.01583v1`, lines 381–552;
public-domain dedication `CC0 1.0`):

* `lemma_PTH6` (`\eqref{EQPTH6}`, lines 381–431) and `lemma_PTH6_source_rhs_zero_ne`: closed-form
  evaluation of $I(2k + 4, 3, 1, 0) = \int_0^1 x^{2k+1} (\arctan x)^3 \log x\,dx$, with the sign
  correction on the $W(3)$ bracket from line 404 together with a counterexample at $k = 0$
  showing that the unedited sign on line 404 does not match the integral.
* `lemma_PTH7_even` (`\eqref{EQPTH7.1}`, lines 433–447) and `lemma_PTH7_odd`
  (`\eqref{EQPTH7.2}`, lines 449–463): closed-form evaluations of $I(2k + 1, 1, 2, 1)$ and
  $I(2k + 2, 1, 2, 1)$ in terms of polygamma values $\psi^{(0)}, \psi^{(1)}, \psi^{(2)}$,
  $\mathrm{Re}\,\zeta(2), \mathrm{Re}\,\zeta(3), \mathrm{Re}\,\zeta(4)$, $\beta(4)$, and
  $\mathrm{Li}_4(1/2)$.
* `lemma_PTH8_even` (`\eqref{EQPTH8.1}`, lines 492–520) and `lemma_PTH8_odd`
  (`\eqref{EQPTH8.2}`, lines 521–546): closed-form evaluations of $I(2k + 2, 2, 2, 0)$ and
  $I(2k + 3, 2, 2, 0)$.

## Main declarations

- `Papers.arxiv_2308_01583.lemma_PTH6`, `Papers.arxiv_2308_01583.lemma_PTH6_source_rhs_zero_ne`
- `Papers.arxiv_2308_01583.lemma_PTH7_even`, `Papers.arxiv_2308_01583.lemma_PTH7_odd`
- `Papers.arxiv_2308_01583.lemma_PTH8_even`, `Papers.arxiv_2308_01583.lemma_PTH8_odd`
- `Papers.arxiv_2308_01583.paperI_add_two_two_two_zero`,
  `Papers.arxiv_2308_01583.paperI_add_three_three_one_zero`

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 2:
  - Lemma `\label{PTH6}` (lines 381–431, `\eqref{EQPTH6}`): `paperI_add_three_three_one_zero`,
    `lemma_PTH6`, `lemma_PTH6_source_rhs_zero_ne`.
  - Lemma `\label{PTH7}` (lines 432–488, `\eqref{EQPTH7.1}`–`\eqref{EQPTH7.2}`):
    `lemma_PTH7_even`, `lemma_PTH7_odd`.
  - Lemma `\label{PTH8}` (lines 491–552, `\eqref{EQPTH8.1}`–`\eqref{EQPTH8.2}`):
    `paperI_add_two_two_two_zero`, `lemma_PTH8_even`, `lemma_PTH8_odd`.

## Formalization Notes

- On line 404 of `1-6.05.tex` in `\eqref{EQPTH6}` (Lemma `\label{PTH6}`), when expanding
  $-2\bigl[\sum \cdots + \frac{(-1)^{k+1-j}}{96}(3\pi^3 + 6\pi(\ln 2)^2 - 192 W(3))\bigr]$ from
  `\eqref{EQPTH5}` (line 361) without outer brackets, the source writes
  $+\frac{(-1)^{k+1-j}}{48}\times(3\pi^3 + 6\pi(\ln 2)^2 - 192 W(3))$ instead of
  $-\frac{(-1)^{k+1-j}}{48}\times(3\pi^3 + 6\pi(\ln 2)^2 - 192 W(3))$. At $k = 0$, the literal
  printed right-hand side exceeds $I(4, 3, 1, 0) = \int_0^1 x (\arctan x)^3 \log x\,dx$ by
  $-6 \int_0^1 \frac{x \log x \arctan x}{1 + x^2}\,dx > 0$ (`lemma_PTH6_source_rhs_zero_ne`),
  whereas `lemma_PTH6` holds for all $k \in \mathbb{N}$ with the minus sign.
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set PaperLib
open scoped BigOperators Topology

/-! ### Partial-Fraction and Asymptotic Helpers -/

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume 0 1 := by
  convert IntervalIntegrable.sum s hf using 1
  ext x
  simp

private lemma intervalIntegral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_pow_even_mul_div_one_add_sq (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ m : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ m * f x) volume 0 1)
    (hf1 : IntervalIntegrable (fun x : ℝ ↦ f x / (1 + x ^ 2)) volume 0 1) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k) * f x / (1 + x ^ 2) =
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * ∫ x in (0 : ℝ)..1, x ^ (2 * k - 2 * j) * f x) +
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, f x / (1 + x ^ 2) := by
  cases k with
  | zero => simp
  | succ k =>
    have hcongr : ∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1)) * f x / (1 + x ^ 2) =
        ∫ x in (0 : ℝ)..1,
          ((∑ j ∈ Finset.Icc 1 (k + 1),
              (-1 : ℝ) ^ (j + 1) * (x ^ (2 * (k + 1) - 2 * j) * f x)) +
            (-1 : ℝ) ^ (k + 1) * (f x / (1 + x ^ 2))) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hodd := pow_two_mul_add_two_div_one_add_sq k x
      rw [show 2 * k + 2 = 2 * (k + 1) by omega] at hodd
      have hmul := congrArg (fun t : ℝ ↦ t * f x) hodd
      rw [div_mul_eq_mul_div, add_mul, Finset.sum_mul] at hmul
      rw [hmul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    have hint_sum : IntervalIntegrable
        (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (k + 1),
          (-1 : ℝ) ^ (j + 1) * (x ^ (2 * (k + 1) - 2 * j) * f x)) volume 0 1 :=
      intervalIntegrable_finset_sum_fun (Finset.Icc 1 (k + 1)) fun j _ ↦
        (hf (2 * (k + 1) - 2 * j)).const_mul _
    rw [hcongr, intervalIntegral.integral_add hint_sum (hf1.const_mul _),
      intervalIntegral_finset_sum_fun (Finset.Icc 1 (k + 1)) fun j _ ↦
        (hf (2 * (k + 1) - 2 * j)).const_mul _,
      intervalIntegral.integral_const_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

private lemma integral_pow_odd_mul_div_one_add_sq (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ m : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ m * f x) volume 0 1)
    (hfx1 : IntervalIntegrable (fun x : ℝ ↦ x * f x / (1 + x ^ 2)) volume 0 1) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * f x / (1 + x ^ 2) =
      (∑ j ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (j + 1) * ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1 - 2 * j) * f x) +
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, x * f x / (1 + x ^ 2) := by
  have hcongr : ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * f x / (1 + x ^ 2) =
      ∫ x in (0 : ℝ)..1,
        ((∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 1 - 2 * j) * f x)) +
          (-1 : ℝ) ^ k * (x * f x / (1 + x ^ 2))) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hmul := congrArg (fun t : ℝ ↦ t * f x) (pow_two_mul_add_one_div_one_add_sq k x)
    rw [div_mul_eq_mul_div, add_mul, Finset.sum_mul] at hmul
    rw [hmul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  have hint_sum : IntervalIntegrable
      (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 1 - 2 * j) * f x))
      volume 0 1 :=
    intervalIntegrable_finset_sum_fun (Finset.Icc 1 k) fun j _ ↦
      (hf (2 * k + 1 - 2 * j)).const_mul _
  rw [hcongr, intervalIntegral.integral_add hint_sum (hfx1.const_mul _),
    intervalIntegral_finset_sum_fun (Finset.Icc 1 k) fun j _ ↦
      (hf (2 * k + 1 - 2 * j)).const_mul _,
    intervalIntegral.integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

private lemma tendsto_pow_mul_log_pow_nhdsGT_zero' {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * (Real.log x) ^ r) (𝓝[>] 0) (𝓝 0) := by
  cases r with
  | zero =>
    have ht := (continuous_pow k (M := ℝ)).continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [zero_pow (by omega : k ≠ 0)] at ht
    simpa only [pow_zero, mul_one] using ht
  | succ r =>
    have hlog := (_root_.tendsto_log_mul_rpow_nhdsGT_zero
      (by positivity : (0 : ℝ) < (k : ℝ) / ((r + 1 : ℕ) : ℝ))).pow (r + 1)
    rw [zero_pow (Nat.succ_ne_zero r)] at hlog
    refine hlog.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    rw [mul_pow, mul_comm, ← Real.rpow_natCast (x ^ ((k : ℝ) / ((r + 1 : ℕ) : ℝ))) (r + 1),
      ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0),
      Real.rpow_natCast]

private lemma intervalIntegrable_pow_mul_arctan_mul_log_sq (m : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ m * (Real.arctan x * (Real.log x) ^ 2)) volume 0 1 :=
  (intervalIntegrable_paperI_integrand (m + 1) 1 2 0).congr fun _ _ ↦ by
    simp only [Nat.add_sub_cancel, pow_one, pow_zero, div_one]; ring

/-! ### Lemma `\label{PTH7}` (`\eqref{EQPTH7.1}` and `\eqref{EQPTH7.2}`, Lines 432–488) -/

/-- Lemma `\label{PTH7}` (even index case, `\eqref{EQPTH7.1}`, lines 433–447):
closed-form evaluation of $I(2k + 1, 1, 2, 1) = \int_0^1 \frac{x^{2k} \arctan x (\log x)^2}
{1 + x^2}\,dx$ for $k \in \mathbb{N}$. -/
theorem lemma_PTH7_even (k : ℕ) :
    paperI (2 * k + 1) 1 2 1 =
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (64 * (1 + 2 * (k : ℝ) - 2 * (j : ℝ)) ^ 3) *
          (32 * Real.pi - 32 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) +
            32 * Real.polygamma 0 ((1 + (k : ℝ) - (j : ℝ)) / 2) +
            8 * (1 + 2 * (k : ℝ) - 2 * (j : ℝ)) *
              Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
            8 * (1 + 2 * (k : ℝ) - 2 * (j : ℝ)) *
              Real.polygamma 1 ((1 + (k : ℝ) - (j : ℝ)) / 2) -
            (1 + 2 * (k : ℝ) - 2 * (j : ℝ)) ^ 2 *
              (Real.polygamma 2 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
                Real.polygamma 2 ((1 + (k : ℝ) - (j : ℝ)) / 2)))) +
        (-1 : ℝ) ^ k *
          (1 / 2 *
              (11 / 4 * (riemannZeta 4).re - 7 / 4 * (riemannZeta 3).re * Real.log 2 +
                1 / 2 * (riemannZeta 2).re * (Real.log 2) ^ 2 - 1 / 12 * (Real.log 2) ^ 4 -
                2 * MultipleZeta.polylog 4 (1 / 2 : ℝ)) -
            25 / 128 * (riemannZeta 4).re) := by
  have hrew : paperI (2 * k + 1) 1 2 1 =
      ∫ x in (0 : ℝ)..1, x ^ (2 * k) * (Real.arctan x * (Real.log x) ^ 2) / (1 + x ^ 2) := by
    rw [paperI_add_eq_integral (2 * k) 1 2 1]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [pow_one]; ring
  have hf1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.arctan x * (Real.log x) ^ 2 / (1 + x ^ 2)) volume 0 1 :=
    (intervalIntegrable_paperI_integrand 1 1 2 1).congr fun _ _ ↦ by
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one]; ring
  rw [hrew, integral_pow_even_mul_div_one_add_sq k intervalIntegrable_pow_mul_arctan_mul_log_sq hf1,
    integral_arctan_mul_log_sq_div_one_add_sq]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk := (Finset.mem_Icc.mp hj).2
  have hmul : ∀ x : ℝ, x ^ (2 * k - 2 * j) * (Real.arctan x * (Real.log x) ^ 2) =
      x ^ (2 * k - 2 * j) * Real.arctan x * (Real.log x) ^ 2 := fun _ ↦ by ring
  simp_rw [hmul]
  rw [integral_pow_mul_arctan_mul_log_sq (2 * k - 2 * j),
    Nat.cast_sub (by omega : 2 * j ≤ 2 * k), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    show (2 * (k : ℝ) - 2 * (j : ℝ) + 4) / 4 = ((k : ℝ) + 2 - (j : ℝ)) / 2 by ring,
    show (2 + (2 * (k : ℝ) - 2 * (j : ℝ))) / 4 = (1 + (k : ℝ) - (j : ℝ)) / 2 by ring]
  ring

/-- Lemma `\label{PTH7}` (odd index case, `\eqref{EQPTH7.2}`, lines 449–463):
closed-form evaluation of $I(2k + 2, 1, 2, 1) = \int_0^1 \frac{x^{2k+1} \arctan x (\log x)^2}
{1 + x^2}\,dx$ for $k \in \mathbb{N}$. -/
theorem lemma_PTH7_odd (k : ℕ) :
    paperI (2 * k + 2) 1 2 1 =
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (512 * (1 + (k : ℝ) - (j : ℝ)) ^ 3) *
          (32 * Real.pi - 32 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
            32 * Real.polygamma 0 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4) +
            16 * (1 + (k : ℝ) - (j : ℝ)) *
              Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
            16 * (1 + (k : ℝ) - (j : ℝ)) *
              Real.polygamma 1 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4) -
            4 * (1 + (k : ℝ) - (j : ℝ)) ^ 2 *
              Real.polygamma 2 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
            4 * (1 + (k : ℝ) - (j : ℝ)) ^ 2 *
              Real.polygamma 2 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4))) +
        (-1 : ℝ) ^ k *
          (7 * Real.pi / 64 * (riemannZeta 3).re + (DirichletBeta.dirichletBeta 4).re -
            Real.pi ^ 3 / 16 * Real.log 2) := by
  have hrew : paperI (2 * k + 2) 1 2 1 =
      ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * (Real.arctan x * (Real.log x) ^ 2) / (1 + x ^ 2) := by
    rw [paperI_add_eq_integral (2 * k + 1) 1 2 1]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [pow_one]; ring
  have hfx1 : IntervalIntegrable
      (fun x : ℝ ↦ x * (Real.arctan x * (Real.log x) ^ 2) / (1 + x ^ 2)) volume 0 1 :=
    (intervalIntegrable_paperI_integrand 2 1 2 1).congr fun _ _ ↦ by simp only [pow_one]; ring
  rw [hrew, integral_pow_odd_mul_div_one_add_sq k intervalIntegrable_pow_mul_arctan_mul_log_sq hfx1,
    show (∫ x in (0 : ℝ)..1, x * (Real.arctan x * (Real.log x) ^ 2) / (1 + x ^ 2)) =
      ∫ x in (0 : ℝ)..1, x * Real.arctan x * (Real.log x) ^ 2 / (1 + x ^ 2) from
      intervalIntegral.integral_congr fun _ _ ↦ by ring,
    integral_mul_arctan_mul_log_sq_div_one_add_sq]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk := (Finset.mem_Icc.mp hj).2
  have hmul : ∀ x : ℝ, x ^ (2 * k + 1 - 2 * j) * (Real.arctan x * (Real.log x) ^ 2) =
      x ^ (2 * k + 1 - 2 * j) * Real.arctan x * (Real.log x) ^ 2 := fun _ ↦ by ring
  simp_rw [hmul]
  rw [integral_pow_mul_arctan_mul_log_sq (2 * k + 1 - 2 * j),
    Nat.cast_sub (by omega : 2 * j ≤ 2 * k + 1), Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat,
    show 1 + (2 * (k : ℝ) + 1 - 2 * (j : ℝ)) = 2 * (1 + (k : ℝ) - (j : ℝ)) by ring,
    show (2 * (k : ℝ) + 1 - 2 * (j : ℝ) + 4) / 4 = (2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4 by ring,
    show (2 + (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) / 4 = (3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4 by ring]
  ring

/-! ### Integration-by-Parts Reductions for `PTH6` and `PTH8` -/

/-- Integration-by-parts recurrence for $I(a + 2, 2, 2, 0)$ (line 550 of `1-6.05.tex`):
$I(a + 2, 2, 2, 0) = -\frac{2}{a + 1} I(a + 2, 1, 2, 1) - \frac{2}{a + 1} I(a + 2, 2, 1, 0)$. -/
theorem paperI_add_two_two_two_zero (a : ℕ) :
    paperI (a + 2) 2 2 0 =
      -2 / ((a : ℝ) + 1) * paperI (a + 2) 1 2 1 -
        2 / ((a : ℝ) + 1) * paperI (a + 2) 2 1 0 := by
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦
    (x ^ (a + 1) / ((a : ℝ) + 1)) * (Real.arctan x) ^ 2 * (Real.log x) ^ 2
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F
      (x ^ a * (Real.log x) ^ 2 * (Real.arctan x) ^ 2 +
        2 / ((a : ℝ) + 1) * (x ^ (a + 1) * (Real.log x) ^ 2 * Real.arctan x / (1 + x ^ 2)) +
        2 / ((a : ℝ) + 1) * (x ^ a * Real.log x * (Real.arctan x) ^ 2)) x := fun x hx ↦ by
    have h1x : 1 + x ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (a + 1) / ((a : ℝ) + 1)) (x ^ a) x := by
      simpa [Nat.add_sub_cancel, mul_div_cancel_left₀ _ ha1] using
        (hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.arctan t) ^ 2)
        (2 * Real.arctan x * (1 + x ^ 2)⁻¹) x :=
      ((Real.hasDerivAt_arctan x).pow 2).congr_deriv
        (by simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring)
    have hd3 : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2) (2 * Real.log x * x⁻¹) x :=
      ((Real.hasDerivAt_log hx.1.ne').pow 2).congr_deriv
        (by simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat])
    refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    rw [pow_succ x a]
    field_simp [hx.1.ne', ha1, h1x]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ x ^ a * (Real.log x) ^ 2 * (Real.arctan x) ^ 2) volume 0 1 :=
    (intervalIntegrable_paperI_integrand (a + 2) 2 2 0).congr fun _ _ ↦ by
      simp only [Nat.add_sub_cancel, pow_zero, div_one]
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ 2 / ((a : ℝ) + 1) *
        (x ^ (a + 1) * (Real.log x) ^ 2 * Real.arctan x / (1 + x ^ 2))) volume 0 1 :=
    ((intervalIntegrable_paperI_integrand (a + 2) 1 2 1).congr fun _ _ ↦ by
      simp only [show a + 2 - 1 = a + 1 by omega, pow_one]).const_mul _
  have hint3 : IntervalIntegrable
      (fun x : ℝ ↦ 2 / ((a : ℝ) + 1) * (x ^ a * Real.log x * (Real.arctan x) ^ 2)) volume 0 1 :=
    ((intervalIntegrable_paperI_integrand (a + 2) 2 1 0).congr fun _ _ ↦ by
      simp only [Nat.add_sub_cancel, pow_one, pow_zero, div_one]).const_mul _
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog := tendsto_pow_mul_log_pow_nhdsGT_zero' (Nat.succ_pos a) 2
    have hc : Tendsto (fun x : ℝ ↦ 1 / ((a : ℝ) + 1) * (Real.arctan x) ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((show ContinuousAt (fun x : ℝ ↦ 1 / ((a : ℝ) + 1) * (Real.arctan x) ^ 2) 0 by
        fun_prop (disch := exact ha1)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp)
    simpa [F, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hc.mul hlog
  have h1 : Tendsto F (𝓝[<] 1) (𝓝 0) :=
    (((((continuous_pow (a + 1)).continuousAt.div_const _).mul
      (Real.continuous_arctan.continuousAt.pow 2)).mul
      ((Real.continuousAt_log one_ne_zero).pow 2)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((hint1.add hint2).add hint3) h0 h1
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sub_zero] at hftc
  rw [paperI_add_eq_integral a 2 2 0, paperI_add_eq_integral (a + 1) 1 2 1,
    paperI_add_eq_integral a 2 1 0]
  simp only [pow_zero, div_one, pow_one]
  rw [neg_div]
  linarith

/-- Integration-by-parts recurrence for $I(a + 3, 3, 1, 0)$ (lines 425–429 of `1-6.05.tex`):
$I(a + 3, 3, 1, 0) = \frac{a}{a + 1} I(a + 3, 3, 0, 0) - \frac{\pi^3}{64(a + 1)} +
\frac{3}{a + 1} I(a + 3, 2, 0, 1) - \frac{3}{a + 1} I(a + 3, 2, 1, 1)$. -/
theorem paperI_add_three_three_one_zero (a : ℕ) :
    paperI (a + 3) 3 1 0 =
      (a : ℝ) / ((a : ℝ) + 1) * paperI (a + 3) 3 0 0 - Real.pi ^ 3 / (64 * ((a : ℝ) + 1)) +
        3 / ((a : ℝ) + 1) * paperI (a + 3) 2 0 1 -
        3 / ((a : ℝ) + 1) * paperI (a + 3) 2 1 1 := by
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have hstep1 : paperI (a + 3) 3 1 0 =
      -1 / ((a : ℝ) + 1) * paperI (a + 3) 3 0 0 - 3 / ((a : ℝ) + 1) * paperI (a + 3) 2 1 1 := by
    let F : ℝ → ℝ := fun x ↦
      (x ^ (a + 1) / ((a : ℝ) + 1)) * (Real.arctan x) ^ 3 * Real.log x
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F
        (x ^ a * Real.log x * (Real.arctan x) ^ 3 +
          1 / ((a : ℝ) + 1) * (x ^ a * (Real.arctan x) ^ 3) +
          3 / ((a : ℝ) + 1) * (x ^ (a + 1) * Real.log x * (Real.arctan x) ^ 2 / (1 + x ^ 2)))
        x := fun x hx ↦ by
      have h1x : 1 + x ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (a + 1) / ((a : ℝ) + 1)) (x ^ a) x := by
        simpa [Nat.add_sub_cancel, mul_div_cancel_left₀ _ ha1] using
          (hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.arctan t) ^ 3)
          (3 * (Real.arctan x) ^ 2 * (1 + x ^ 2)⁻¹) x :=
        ((Real.hasDerivAt_arctan x).pow 3).congr_deriv
          (by simp only [show 3 - 1 = 2 by rfl, Nat.cast_ofNat]; ring)
      refine ((hd1.mul hd2).mul (Real.hasDerivAt_log hx.1.ne')).congr_deriv ?_
      dsimp only [Pi.mul_apply]
      rw [pow_succ x a]
      field_simp [hx.1.ne', ha1, h1x]
      ring
    have hint1 : IntervalIntegrable
        (fun x : ℝ ↦ x ^ a * Real.log x * (Real.arctan x) ^ 3) volume 0 1 :=
      (intervalIntegrable_paperI_integrand (a + 3) 3 1 0).congr fun _ _ ↦ by
        simp only [Nat.add_sub_cancel, pow_one, pow_zero, div_one]
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ 1 / ((a : ℝ) + 1) * (x ^ a * (Real.arctan x) ^ 3)) volume 0 1 :=
      ((intervalIntegrable_paperI_integrand (a + 3) 3 0 0).congr fun _ _ ↦ by
        simp only [Nat.add_sub_cancel, pow_zero, mul_one, div_one]).const_mul _
    have hint3 : IntervalIntegrable
        (fun x : ℝ ↦ 3 / ((a : ℝ) + 1) *
          (x ^ (a + 1) * Real.log x * (Real.arctan x) ^ 2 / (1 + x ^ 2))) volume 0 1 :=
      ((intervalIntegrable_paperI_integrand (a + 3) 2 1 1).congr fun _ _ ↦ by
        simp only [show a + 3 - 2 = a + 1 by omega, pow_one]).const_mul _
    have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hlog := tendsto_pow_mul_log_pow_nhdsGT_zero' (Nat.succ_pos a) 1
      have hc : Tendsto (fun x : ℝ ↦ 1 / ((a : ℝ) + 1) * (Real.arctan x) ^ 3) (𝓝[>] 0) (𝓝 0) :=
        ((show ContinuousAt (fun x : ℝ ↦ 1 / ((a : ℝ) + 1) * (Real.arctan x) ^ 3) 0 by
          fun_prop (disch := exact ha1)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
          (by simp)
      simpa [F, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hc.mul hlog
    have h1 : Tendsto F (𝓝[<] 1) (𝓝 0) :=
      (((((continuous_pow (a + 1)).continuousAt.div_const _).mul
        (Real.continuous_arctan.continuousAt.pow 3)).mul
        (Real.continuousAt_log one_ne_zero)).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by simp)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
      ((hint1.add hint2).add hint3) h0 h1
    rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, sub_zero] at hftc
    rw [paperI_add_eq_integral a 3 1 0, paperI_add_eq_integral a 3 0 0,
      paperI_add_eq_integral (a + 1) 2 1 1]
    simp only [pow_zero, div_one, pow_one, mul_one]
    rw [neg_div]
    linarith
  have hstep2 : paperI (a + 3) 3 0 0 + 3 / ((a : ℝ) + 1) * paperI (a + 3) 2 0 1 =
      Real.pi ^ 3 / (64 * ((a : ℝ) + 1)) := by
    let G : ℝ → ℝ := fun x ↦ (x ^ (a + 1) / ((a : ℝ) + 1)) * (Real.arctan x) ^ 3
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G
        (x ^ a * (Real.arctan x) ^ 3 +
          3 / ((a : ℝ) + 1) * (x ^ (a + 1) * (Real.arctan x) ^ 2 / (1 + x ^ 2))) x := fun x _ ↦ by
      have h1x : 1 + x ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (a + 1) / ((a : ℝ) + 1)) (x ^ a) x := by
        simpa [Nat.add_sub_cancel, mul_div_cancel_left₀ _ ha1] using
          (hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.arctan t) ^ 3)
          (3 * (Real.arctan x) ^ 2 * (1 + x ^ 2)⁻¹) x :=
        ((Real.hasDerivAt_arctan x).pow 3).congr_deriv
          (by simp only [show 3 - 1 = 2 by rfl, Nat.cast_ofNat]; ring)
      refine (hd1.mul hd2).congr_deriv ?_
      rw [pow_succ x a]
      field_simp [ha1, h1x]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ x ^ a * (Real.arctan x) ^ 3) volume 0 1 :=
      (intervalIntegrable_paperI_integrand (a + 3) 3 0 0).congr fun _ _ ↦ by
        simp only [Nat.add_sub_cancel, pow_zero, mul_one, div_one]
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ 3 / ((a : ℝ) + 1) *
          (x ^ (a + 1) * (Real.arctan x) ^ 2 / (1 + x ^ 2))) volume 0 1 :=
      ((intervalIntegrable_paperI_integrand (a + 3) 2 0 1).congr fun _ _ ↦ by
        simp only [show a + 3 - 2 = a + 1 by omega, pow_zero, mul_one, pow_one]).const_mul _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    dsimp only [G] at hftc
    rw [one_pow, Real.arctan_one, zero_pow (Nat.succ_ne_zero a), Real.arctan_zero] at hftc
    rw [paperI_add_eq_integral a 3 0 0, paperI_add_eq_integral (a + 1) 2 0 1]
    simp only [pow_zero, mul_one, div_one, pow_one]
    have hpi : 1 / ((a : ℝ) + 1) * (Real.pi / 4) ^ 3 - 0 / ((a : ℝ) + 1) * 0 ^ 3 =
        Real.pi ^ 3 / (64 * ((a : ℝ) + 1)) := by
      field_simp [ha1]
      ring
    linarith
  have hcoeff : -1 / ((a : ℝ) + 1) = (a : ℝ) / ((a : ℝ) + 1) - 1 := by
    field_simp [ha1]
    ring
  rw [hcoeff] at hstep1
  linarith

/-! ### Lemma `\label{PTH8}` (`\eqref{EQPTH8.1}` and `\eqref{EQPTH8.2}`, Lines 491–552) -/

/-- Lemma `\label{PTH8}` (even index case, `\eqref{EQPTH8.1}`, lines 492–520):
closed-form evaluation of $I(2k + 2, 2, 2, 0) = \int_0^1 x^{2k} (\arctan x)^2 (\log x)^2\,dx$
for $k \in \mathbb{N}$. -/
theorem lemma_PTH8_even (k : ℕ) :
    paperI (2 * k + 2) 2 2 0 =
      -2 / (2 * (k : ℝ) + 1) *
          ((∑ j ∈ Finset.Icc 1 k,
              (-1 : ℝ) ^ (j + 1) / ((k : ℝ) + 1 - (j : ℝ)) ^ 3 *
                (1 / 512 *
                  (32 * Real.pi - 32 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
                    32 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) +
                    16 * ((k : ℝ) + 1 - (j : ℝ)) *
                      (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                        Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4)) -
                    4 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2 *
                      (Real.polygamma 2 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                        Real.polygamma 2 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4))))) +
            (-1 : ℝ) ^ k *
              (7 * Real.pi / 64 * (riemannZeta 3).re + (DirichletBeta.dirichletBeta 4).re -
                Real.pi ^ 3 / 16 * Real.log 2)) -
        2 / (2 * (k : ℝ) + 1) ^ 2 *
          (-Real.pi ^ 2 / 16 +
            (k : ℝ) / (2 * (k : ℝ) + 1) *
              (Real.pi ^ 2 / 8 -
                (∑ j ∈ Finset.Icc 1 k,
                  (-1 : ℝ) ^ (j + 1) *
                    (Real.pi + fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
                    (2 * ((k : ℝ) + 1 - (j : ℝ)))) -
                (-1 : ℝ) ^ k * 2 * DirichletBeta.catalanConstant +
                (-1 : ℝ) ^ k * (Real.pi * Real.log 2 / 2)) -
            2 *
              ((∑ j ∈ Finset.Icc 1 k,
                  (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
                    (4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                      4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
                      4 * Real.pi -
                      2 * ((k : ℝ) + 1 - (j : ℝ)) *
                        (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                          Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4)))) +
                (-1 : ℝ) ^ k / 96 *
                  (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3)) +
            2 *
              ((∑ j ∈ Finset.Icc 1 k,
                  (-1 : ℝ) ^ (j + 1) *
                    (Real.pi + fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
                      fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) / 4)) /
                    (8 * ((k : ℝ) + 1 - (j : ℝ)))) +
                (-1 : ℝ) ^ k / 8 *
                  (4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2))) := by
  have hk21 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  rw [paperI_add_two_two_two_zero (2 * k), lemma_PTH7_odd k, lemma_PTH4_even k]
  push_cast
  have hsum1 :
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (512 * (1 + (k : ℝ) - (j : ℝ)) ^ 3) *
          (32 * Real.pi - 32 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
            32 * Real.polygamma 0 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4) +
            16 * (1 + (k : ℝ) - (j : ℝ)) *
              Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
            16 * (1 + (k : ℝ) - (j : ℝ)) *
              Real.polygamma 1 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4) -
            4 * (1 + (k : ℝ) - (j : ℝ)) ^ 2 *
              Real.polygamma 2 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
            4 * (1 + (k : ℝ) - (j : ℝ)) ^ 2 *
              Real.polygamma 2 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4))) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / ((k : ℝ) + 1 - (j : ℝ)) ^ 3 *
          (1 / 512 *
            (32 * Real.pi - 32 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
              32 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) +
              16 * ((k : ℝ) + 1 - (j : ℝ)) *
                (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                  Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4)) -
              4 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2 *
                (Real.polygamma 2 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                  Real.polygamma 2 ((3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4)))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (3 + 2 * (k : ℝ) - 2 * (j : ℝ)) / 4 = (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4 by ring,
      show 1 + (k : ℝ) - (j : ℝ) = (k : ℝ) + 1 - (j : ℝ) by ring,
      div_mul_eq_div_div ((-1 : ℝ) ^ (j + 1)) 512]
    ring
  have hsum2 :
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
        ((Real.pi +
            fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
            fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
          (2 + 2 * (k : ℝ) - 2 * (j : ℝ)))) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) *
          (Real.pi + fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
            fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
          (2 * ((k : ℝ) + 1 - (j : ℝ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4 = (2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4 by ring,
      show 2 + 2 * (k : ℝ) - 2 * (j : ℝ) = 2 * ((k : ℝ) + 1 - (j : ℝ)) by ring]
    ring
  have hsum3 :
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
          (-4 * Real.pi +
            4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
            4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
            2 * ((k : ℝ) + 1 - (j : ℝ)) *
              Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
            2 * ((k : ℝ) + 1 - (j : ℝ)) *
              Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4))) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
          (4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
            4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
            4 * Real.pi -
            2 * ((k : ℝ) + 1 - (j : ℝ)) *
              (Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum4 :
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
        ((Real.pi +
            fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
            fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) / 4)) /
          (8 * ((k : ℝ) + 1 - (j : ℝ))))) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) *
          (Real.pi + fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
            fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) / 4)) /
          (8 * ((k : ℝ) + 1 - (j : ℝ))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum1, hsum2, hsum3, hsum4]
  generalize (∑ j ∈ Finset.Icc 1 k, (_ : ℝ)) = S1
  generalize (∑ j ∈ Finset.Icc 1 k, (_ : ℝ)) = S2
  generalize (∑ j ∈ Finset.Icc 1 k, (_ : ℝ)) = S3
  generalize (∑ j ∈ Finset.Icc 1 k, (_ : ℝ)) = S4
  field_simp [hk21]

/-- Lemma `\label{PTH8}` (odd index case, `\eqref{EQPTH8.2}`, lines 521–546):
closed-form evaluation of $I(2k + 3, 2, 2, 0) = \int_0^1 x^{2k+1} (\arctan x)^2 (\log x)^2\,dx$
for $k \in \mathbb{N}$. -/
theorem lemma_PTH8_odd (k : ℕ) :
    paperI (2 * k + 3) 2 2 0 =
      -1 / ((k : ℝ) + 1) *
          ((∑ j ∈ Finset.Icc 1 (k + 1),
              (-1 : ℝ) ^ (j + 1) / (64 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 3) *
                (32 * Real.pi - 32 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
                  32 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) +
                  8 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                    (Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                      Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2)) -
                  (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2 *
                    (Real.polygamma 2 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                      Real.polygamma 2 ((2 + (k : ℝ) - (j : ℝ)) / 2)))) +
            (-1 : ℝ) ^ (k + 1) *
              (1 / 2 *
                  (11 / 4 * (riemannZeta 4).re - 7 / 4 * (riemannZeta 3).re * Real.log 2 +
                    1 / 2 * (riemannZeta 2).re * (Real.log 2) ^ 2 - 1 / 12 * (Real.log 2) ^ 4 -
                    2 * MultipleZeta.polylog 4 (1 / 2 : ℝ)) -
                25 / 128 * (riemannZeta 4).re)) -
        1 / (2 * ((k : ℝ) + 1) ^ 2) *
          (-Real.pi ^ 2 / 16 +
            (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) *
              (Real.pi ^ 2 / 8 -
                (∑ j ∈ Finset.Icc 1 (k + 1),
                  (-1 : ℝ) ^ (j + 1) *
                    (Real.pi + fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                      fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
                    (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) +
                (-1 : ℝ) ^ k * Real.pi ^ 2 / 8) -
            2 *
              ((∑ j ∈ Finset.Icc 1 (k + 1),
                  (-1 : ℝ) ^ (j + 1) *
                    (1 / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2)) *
                    (-4 * Real.pi + 4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                      4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
                      (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                        Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
                      (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                        Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2))) +
                (-1 : ℝ) ^ (k + 1) / 16 *
                  (-4 * DirichletBeta.catalanConstant * Real.pi + 7 * (riemannZeta 3).re)) +
            2 *
              ((∑ j ∈ Finset.Icc 1 (k + 1),
                  (-1 : ℝ) ^ (j + 1) *
                    (Real.pi + fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                      fracHarmonic (((k : ℝ) + 1 - (j : ℝ)) / 2)) /
                    (4 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)))) +
                (-1 : ℝ) ^ (k + 1) * Real.pi ^ 2 / 32)) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, paperI_add_two_two_two_zero (2 * k + 1),
    show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, lemma_PTH7_even (k + 1),
    show 2 * (k + 1) + 1 = 2 * k + 3 by omega, lemma_PTH4_odd k]
  push_cast
  have hsum1 :
      (∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (64 * (1 + 2 * ((k : ℝ) + 1) - 2 * (j : ℝ)) ^ 3) *
          (32 * Real.pi - 32 * Real.polygamma 0 ((((k : ℝ) + 1) + 2 - (j : ℝ)) / 2) +
            32 * Real.polygamma 0 ((1 + ((k : ℝ) + 1) - (j : ℝ)) / 2) +
            8 * (1 + 2 * ((k : ℝ) + 1) - 2 * (j : ℝ)) *
              Real.polygamma 1 ((((k : ℝ) + 1) + 2 - (j : ℝ)) / 2) -
            8 * (1 + 2 * ((k : ℝ) + 1) - 2 * (j : ℝ)) *
              Real.polygamma 1 ((1 + ((k : ℝ) + 1) - (j : ℝ)) / 2) -
            (1 + 2 * ((k : ℝ) + 1) - 2 * (j : ℝ)) ^ 2 *
              (Real.polygamma 2 ((((k : ℝ) + 1) + 2 - (j : ℝ)) / 2) -
                Real.polygamma 2 ((1 + ((k : ℝ) + 1) - (j : ℝ)) / 2)))) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (64 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 3) *
          (32 * Real.pi - 32 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
            32 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) +
            8 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              (Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2)) -
            (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2 *
              (Real.polygamma 2 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                Real.polygamma 2 ((2 + (k : ℝ) - (j : ℝ)) / 2))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 1 + 2 * ((k : ℝ) + 1) - 2 * (j : ℝ) = 2 * (k : ℝ) + 3 - 2 * (j : ℝ) by ring,
      show (((k : ℝ) + 1) + 2 - (j : ℝ)) / 2 = ((k : ℝ) + 3 - (j : ℝ)) / 2 by ring,
      show (1 + ((k : ℝ) + 1) - (j : ℝ)) / 2 = ((k : ℝ) + 2 - (j : ℝ)) / 2 by ring,
      show (2 + (k : ℝ) - (j : ℝ)) / 2 = ((k : ℝ) + 2 - (j : ℝ)) / 2 by ring]
    ring
  have hsum2 :
      (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
        ((Real.pi +
            fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
            fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
          (2 * (k : ℝ) - 2 * (j : ℝ) + 3))) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) *
          (Real.pi + fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
            fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
          (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * (k : ℝ) - 2 * (j : ℝ) + 3 = 2 * (k : ℝ) + 3 - 2 * (j : ℝ) by ring]
    ring
  have hsum3 :
      (∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2) *
          (-4 * Real.pi +
            4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
            4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
            (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
            (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2))) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) *
          (1 / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2)) *
          (-4 * Real.pi + 4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
            4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
            (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
            (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum4 :
      (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
        ((Real.pi +
            fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
            fracHarmonic (((k : ℝ) + 1 - (j : ℝ)) / 2)) /
          (4 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))))) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) *
          (Real.pi + fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
            fracHarmonic (((k : ℝ) + 1 - (j : ℝ)) / 2)) /
          (4 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum1, hsum2, hsum3, hsum4, pow_succ (-1 : ℝ) k,
    show 2 * (k : ℝ) + 1 + 1 = 2 * ((k : ℝ) + 1) by ring]
  generalize (∑ j ∈ Finset.Icc 1 (k + 1), (_ : ℝ)) = S1
  generalize (∑ j ∈ Finset.Icc 1 (k + 1), (_ : ℝ)) = S2
  generalize (∑ j ∈ Finset.Icc 1 (k + 1), (_ : ℝ)) = S3
  generalize (∑ j ∈ Finset.Icc 1 (k + 1), (_ : ℝ)) = S4
  field_simp [hk1]
  ring

/-! ### Lemma `\label{PTH6}` (`\eqref{EQPTH6}`, Lines 381–431) -/

private lemma paperI_even_add_two_two_zero_one (k : ℕ) :
    paperI (2 * k + 4) 2 0 1 =
      (∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
          (Real.pi ^ 2 / 8 -
            (-1 : ℝ) ^ (k + 1 - j) * 2 * DirichletBeta.catalanConstant -
            (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
              (-1 : ℝ) ^ (j' + 1) *
                (Real.pi +
                  fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                  fracHarmonic ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                (2 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)))) +
            (-1 : ℝ) ^ (k + 1 - j) / 2 * Real.pi * Real.log 2)) +
        (-1 : ℝ) ^ (k + 1) * (Real.pi ^ 3 / 192) := by
  have hrew : paperI (2 * k + 4) 2 0 1 =
      ∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1)) * (Real.arctan x) ^ 2 / (1 + x ^ 2) := by
    rw [paperI_add_eq_integral (2 * k + 2) 2 0 1]
    simp only [pow_zero, mul_one, pow_one, show 2 * (k + 1) = 2 * k + 2 by omega]
  have hf : ∀ m : ℕ, IntervalIntegrable
      (fun x : ℝ ↦ x ^ m * (Real.arctan x) ^ 2) volume 0 1 := fun m ↦
    (intervalIntegrable_paperI_integrand (m + 2) 2 0 0).congr fun _ _ ↦ by
      simp only [Nat.add_sub_cancel, pow_zero, mul_one, div_one]
  have hf1 : IntervalIntegrable
      (fun x : ℝ ↦ (Real.arctan x) ^ 2 / (1 + x ^ 2)) volume 0 1 :=
    (intervalIntegrable_paperI_integrand 2 2 0 1).congr fun _ _ ↦ by
      simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
  rw [hrew, integral_pow_even_mul_div_one_add_sq (k + 1) hf hf1, integral_arctan_sq_div_one_add_sq]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk := (Finset.mem_Icc.mp hj).2
  have heq : (∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1) - 2 * j) * (Real.arctan x) ^ 2) =
      paperI (2 * (k + 1 - j) + 2) 2 0 0 := by
    rw [paperI_add_eq_integral (2 * (k + 1 - j)) 2 0 0,
      show 2 * (k + 1 - j) = 2 * (k + 1) - 2 * j by omega]
    simp only [pow_zero, mul_one, div_one]
  rw [heq, lemma_PTH1_even (k + 1 - j), Nat.cast_sub (by omega : j ≤ k + 1), Nat.cast_add,
    Nat.cast_one]
  have hsum :
      (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
        ((Real.pi +
            fracHarmonic ((2 * ((k : ℝ) + 1 - (j : ℝ)) - 2 * (j' : ℝ) - 1) / 4) -
            fracHarmonic ((2 * ((k : ℝ) + 1 - (j : ℝ)) - 2 * (j' : ℝ) + 1) / 4)) /
          (2 * ((k : ℝ) + 1 - (j : ℝ)) - 2 * (j' : ℝ) + 2))) =
      ∑ j' ∈ Finset.Icc 1 (k + 1 - j),
        (-1 : ℝ) ^ (j' + 1) *
          (Real.pi +
            fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
            fracHarmonic ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
          (2 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ))) := by
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [show (2 * ((k : ℝ) + 1 - (j : ℝ)) - 2 * (j' : ℝ) - 1) / 4 =
          (2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 by ring,
      show (2 * ((k : ℝ) + 1 - (j : ℝ)) - 2 * (j' : ℝ) + 1) / 4 =
          (2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 by ring,
      show 2 * ((k : ℝ) + 1 - (j : ℝ)) - 2 * (j' : ℝ) + 2 =
          2 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)) by ring]
    ring
  rw [hsum]
  ring

/-- Lemma `\label{PTH6}` (`\eqref{EQPTH6}`, lines 381–431):
closed-form evaluation of $I(2k + 4, 3, 1, 0) = \int_0^1 x^{2k+1} (\arctan x)^3 \log x\,dx$
for $k \in \mathbb{N}$ (with the corrected minus sign on the $W(3)$ bracket from line 404). -/
theorem lemma_PTH6 (k : ℕ) :
    paperI (2 * k + 4) 3 1 0 =
      -Real.pi ^ 3 / (128 * ((k : ℝ) + 1)) +
        (2 * (k : ℝ) + 1) * Real.pi ^ 3 / (256 * ((k : ℝ) + 1) ^ 2) -
        3 * (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1) ^ 2) *
          (∑ j ∈ Finset.Icc 1 (k + 1),
            (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
              (Real.pi ^ 2 / 8 -
                (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                  (-1 : ℝ) ^ (j' + 1) *
                    (Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                    (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4)) -
                (-1 : ℝ) ^ (k + 1 - j) * 2 * DirichletBeta.catalanConstant +
                (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2)) -
        (2 * (k : ℝ) + 1) * Real.pi ^ 3 / (256 * ((k : ℝ) + 1) ^ 2) * (-1 : ℝ) ^ (k + 1) -
        3 / (2 * ((k : ℝ) + 1)) *
          (∑ j ∈ Finset.Icc 1 (k + 1),
            (-1 : ℝ) ^ (j + 1) / (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              (-Real.pi ^ 2 / 16 +
                ((k : ℝ) + 1 - (j : ℝ)) / (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                  (Real.pi ^ 2 / 8 -
                    (-1 : ℝ) ^ (k + 1 - j) * 2 * DirichletBeta.catalanConstant +
                    (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2 -
                    ∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                      (-1 : ℝ) ^ (j' + 1) *
                        (Real.pi +
                          fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                          fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                        (2 * ((k : ℝ) - (j : ℝ) - (j' : ℝ) + 2))) -
                2 *
                  (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                    (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)) ^ 2) *
                      (-4 * Real.pi +
                        4 *
                          Real.polygamma 0 ((2 * (k : ℝ) + 7 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                        4 *
                          Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                        2 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)) *
                          (Real.polygamma 1 ((2 * (k : ℝ) + 7 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                            Real.polygamma 1
                              ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)))) -
                (-1 : ℝ) ^ (k + 1 - j) / 48 *
                  (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3) +
                2 *
                  ((∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                      (-1 : ℝ) ^ (j' + 1) *
                        (Real.pi +
                          fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                          fracHarmonic ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                        (8 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)))) +
                    (-1 : ℝ) ^ (k + 1 - j) *
                      ((4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) / 8)))) -
        (-1 : ℝ) ^ (k + 1) *
          ((-3 * DirichletBeta.catalanConstant * Real.pi ^ 2 +
              24 * (DirichletBeta.dirichletBeta 4).re) /
            (32 * ((k : ℝ) + 1))) +
        3 / (2 * ((k : ℝ) + 1)) *
          ((∑ j ∈ Finset.Icc 1 (k + 1),
              (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
                (Real.pi ^ 2 / 8 -
                  (-1 : ℝ) ^ (k + 1 - j) * 2 * DirichletBeta.catalanConstant -
                  (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                    (-1 : ℝ) ^ (j' + 1) *
                      (Real.pi +
                        fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                        fracHarmonic ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                      (2 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)))) +
                  (-1 : ℝ) ^ (k + 1 - j) / 2 * Real.pi * Real.log 2)) +
            (-1 : ℝ) ^ (k + 1) * (Real.pi ^ 3 / 192)) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have ha : 2 * k + 4 = (2 * k + 1) + 3 := by omega
  rw [ha, paperI_add_three_three_one_zero (2 * k + 1), show 2 * k + 1 + 3 = 2 * k + 4 by omega,
    lemma_PTH2_odd k, paperI_even_add_two_two_zero_one k,
    show 2 * k + 4 = 2 * (k + 1) + 2 by omega, lemma_PTH5 (k + 1)]
  push_cast
  have hsum_pth2 :
      (∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
          (Real.pi ^ 2 / 8 -
            (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
              ((Real.pi +
                  fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                  fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4))) -
            (-1 : ℝ) ^ (k + 1 - j) * (2 * DirichletBeta.catalanConstant) +
            (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2)) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
          (Real.pi ^ 2 / 8 -
            (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
              (-1 : ℝ) ^ (j' + 1) *
                (Real.pi +
                  fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                  fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4)) -
            (-1 : ℝ) ^ (k + 1 - j) * 2 * DirichletBeta.catalanConstant +
            (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner :
        (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
          ((Real.pi +
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
            (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4))) =
        ∑ j' ∈ Finset.Icc 1 (k + 1 - j),
          (-1 : ℝ) ^ (j' + 1) *
            (Real.pi +
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
            (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner]
    ring
  have hsum_pth5 :
      (∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (2 * ((k : ℝ) + 1) - 2 * (j : ℝ) + 1) *
          (-Real.pi ^ 2 / 16 +
            (((k : ℝ) + 1) - (j : ℝ)) / (2 * ((k : ℝ) + 1) - 2 * (j : ℝ) + 1) *
              (Real.pi ^ 2 / 8 -
                (-1 : ℝ) ^ (k + 1 - j) * (2 * DirichletBeta.catalanConstant) +
                (-1 : ℝ) ^ (k + 1 - j) / 2 * Real.pi * Real.log 2 -
                ∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * ((k : ℝ) + 1) - 2 * (j : ℝ) - 2 * (j' : ℝ) - 1) / 4) -
                      fracHarmonic ((2 * ((k : ℝ) + 1) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4)) /
                    (2 * ((k : ℝ) + 1) + 2 - 2 * (j : ℝ) - 2 * (j' : ℝ)))) -
            2 *
              ((∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                  (-1 : ℝ) ^ (j' + 1) / (64 * (((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ)) ^ 2) *
                    (-4 * Real.pi +
                      4 * Real.polygamma 0
                        ((2 * ((k : ℝ) + 1) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      4 * Real.polygamma 0
                        ((2 * ((k : ℝ) + 1) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      2 * (((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ)) *
                        Real.polygamma 1
                          ((2 * ((k : ℝ) + 1) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) +
                      2 * (((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ)) *
                        Real.polygamma 1
                          ((2 * ((k : ℝ) + 1) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4))) +
                (-1 : ℝ) ^ (k + 1 - j) / 96 *
                  (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3)) +
            2 *
              ((∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * ((k : ℝ) + 1) - 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      fracHarmonic ((2 * ((k : ℝ) + 1) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                    (8 * (((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ))))) +
                (-1 : ℝ) ^ (k + 1 - j) *
                  ((4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) / 8)))) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ (j + 1) / (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
          (-Real.pi ^ 2 / 16 +
            ((k : ℝ) + 1 - (j : ℝ)) / (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
              (Real.pi ^ 2 / 8 -
                (-1 : ℝ) ^ (k + 1 - j) * 2 * DirichletBeta.catalanConstant +
                (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2 -
                ∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                  (-1 : ℝ) ^ (j' + 1) *
                    (Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                    (2 * ((k : ℝ) - (j : ℝ) - (j' : ℝ) + 2))) -
            2 *
              (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)) ^ 2) *
                  (-4 * Real.pi +
                    4 *
                      Real.polygamma 0 ((2 * (k : ℝ) + 7 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                    4 *
                      Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                    2 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)) *
                      (Real.polygamma 1 ((2 * (k : ℝ) + 7 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                        Real.polygamma 1
                          ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)))) -
            (-1 : ℝ) ^ (k + 1 - j) / 48 *
              (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3) +
            2 *
              ((∑ j' ∈ Finset.Icc 1 (k + 1 - j),
                  (-1 : ℝ) ^ (j' + 1) *
                    (Real.pi +
                      fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      fracHarmonic ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                    (8 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)))) +
                (-1 : ℝ) ^ (k + 1 - j) *
                  ((4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) / 8))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi1 :
        (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
          ((Real.pi +
              fracHarmonic ((2 * ((k : ℝ) + 1) - 2 * (j : ℝ) - 2 * (j' : ℝ) - 1) / 4) -
              fracHarmonic ((2 * ((k : ℝ) + 1) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4)) /
            (2 * ((k : ℝ) + 1) + 2 - 2 * (j : ℝ) - 2 * (j' : ℝ)))) =
        ∑ j' ∈ Finset.Icc 1 (k + 1 - j),
          (-1 : ℝ) ^ (j' + 1) *
            (Real.pi +
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
            (2 * ((k : ℝ) - (j : ℝ) - (j' : ℝ) + 2)) := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [show (2 * ((k : ℝ) + 1) - 2 * (j : ℝ) - 2 * (j' : ℝ) - 1) / 4 =
            (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4 by ring,
        show (2 * ((k : ℝ) + 1) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4 =
            (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4 by ring,
        show 2 * ((k : ℝ) + 1) + 2 - 2 * (j : ℝ) - 2 * (j' : ℝ) =
            2 * ((k : ℝ) - (j : ℝ) - (j' : ℝ) + 2) by ring]
      ring
    have hi2 :
        (∑ j' ∈ Finset.Icc 1 (k + 1 - j),
          (-1 : ℝ) ^ (j' + 1) / (64 * (((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ)) ^ 2) *
            (-4 * Real.pi +
              4 * Real.polygamma 0
                ((2 * ((k : ℝ) + 1) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              4 * Real.polygamma 0
                ((2 * ((k : ℝ) + 1) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              2 * (((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ)) *
                Real.polygamma 1
                  ((2 * ((k : ℝ) + 1) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) +
              2 * (((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ)) *
                Real.polygamma 1
                  ((2 * ((k : ℝ) + 1) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4))) =
        ∑ j' ∈ Finset.Icc 1 (k + 1 - j),
          (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)) ^ 2) *
            (-4 * Real.pi +
              4 * Real.polygamma 0 ((2 * (k : ℝ) + 7 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              2 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ)) *
                (Real.polygamma 1 ((2 * (k : ℝ) + 7 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                  Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4))) := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [show (2 * ((k : ℝ) + 1) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 =
            (2 * (k : ℝ) + 7 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 by ring,
        show (2 * ((k : ℝ) + 1) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 =
            (2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 by ring,
        show ((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ) = (k : ℝ) + 2 - (j : ℝ) - (j' : ℝ) by ring]
      ring
    have hi3 :
        (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
          ((Real.pi +
              fracHarmonic ((2 * ((k : ℝ) + 1) - 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              fracHarmonic ((2 * ((k : ℝ) + 1) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
            (8 * (((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ))))) =
        ∑ j' ∈ Finset.Icc 1 (k + 1 - j),
          (-1 : ℝ) ^ (j' + 1) *
            (Real.pi +
              fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
              fracHarmonic ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
            (8 * ((k : ℝ) + 2 - (j : ℝ) - (j' : ℝ))) := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [show (2 * ((k : ℝ) + 1) - 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 =
            (2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 by ring,
        show (2 * ((k : ℝ) + 1) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 =
            (2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 by ring,
        show ((k : ℝ) + 1) + 1 - (j : ℝ) - (j' : ℝ) = (k : ℝ) + 2 - (j : ℝ) - (j' : ℝ) by ring]
      ring
    rw [hi1, hi2, hi3,
      show 2 * ((k : ℝ) + 1) - 2 * (j : ℝ) + 1 = 2 * (k : ℝ) + 3 - 2 * (j : ℝ) by ring]
    ring
  rw [hsum_pth2, hsum_pth5,
    show 2 * (k : ℝ) + 1 + 1 = 2 * ((k : ℝ) + 1) by ring,
    show 2 * (k : ℝ) + 2 = 2 * ((k : ℝ) + 1) by ring]
  generalize (∑ j ∈ Finset.Icc 1 (k + 1), (_ : ℝ)) = SA
  generalize (∑ j ∈ Finset.Icc 1 (k + 1), (_ : ℝ)) = SC
  generalize (∑ j ∈ Finset.Icc 1 (k + 1), (_ : ℝ)) = SB
  field_simp [hk1]
  ring

/-- Counterexample at $k = 0$ showing that the literal unedited sign
$+\frac{(-1)^{k+1-j}}{48}(3\pi^3 + 6\pi(\ln 2)^2 - 192 W(3))$ on line 404 of `1-6.05.tex` in
`\eqref{EQPTH6}` does not equal $I(4, 3, 1, 0)$: the printed right-hand side exceeds
$I(4, 3, 1, 0)$ by $-\frac{1}{16}(3\pi^3 + 6\pi(\ln 2)^2 - 192 W(3)) > 0$. -/
theorem lemma_PTH6_source_rhs_zero_ne :
    paperI 4 3 1 0 ≠
      -Real.pi ^ 3 / 128 + Real.pi ^ 3 / 256 -
        3 / 4 *
          (1 / 2 *
            (Real.pi ^ 2 / 8 - 2 * DirichletBeta.catalanConstant + Real.pi * Real.log 2 / 2)) -
        Real.pi ^ 3 / 256 * (-1 : ℝ) -
        3 / 2 *
          (-Real.pi ^ 2 / 16 +
            1 / 48 * (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3) +
            2 * ((4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) / 8)) -
        (-1 : ℝ) *
          ((-3 * DirichletBeta.catalanConstant * Real.pi ^ 2 +
              24 * (DirichletBeta.dirichletBeta 4).re) / 32) +
        3 / 2 *
          (1 / 2 *
              (Real.pi ^ 2 / 8 - 2 * DirichletBeta.catalanConstant + Real.pi * Real.log 2 / 2) -
            Real.pi ^ 3 / 192) := by
  have htrue := lemma_PTH6 0
  simp only [Nat.cast_zero, zero_add, sub_zero, Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, pow_one, mul_one,
    mul_zero] at htrue
  norm_num at htrue
  have hneg_int :
      ∫ x in (0 : ℝ)..1, x * Real.log x * Real.arctan x / (1 + x ^ 2) < 0 := by
    have hint_neg : IntervalIntegrable
        (fun x : ℝ ↦ -(x * Real.log x * Real.arctan x / (1 + x ^ 2))) volume 0 1 :=
      ((intervalIntegrable_paperI_integrand 2 1 1 1).congr fun _ _ ↦ by
        simp only [show 2 - 1 = 1 by rfl, pow_one]).neg
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hint_neg
      (fun x hx ↦ by
        have h1 : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
        have h2 : 0 < Real.arctan x := Real.arctan_pos.mpr hx.1
        have h3 : 0 < x := hx.1
        have heq : -(x * Real.log x * Real.arctan x / (1 + x ^ 2)) =
            x * (-Real.log x) * Real.arctan x / (1 + x ^ 2) := by ring
        rw [heq]
        positivity)
      zero_lt_one
    rw [intervalIntegral.integral_neg] at hpos
    linarith
  rw [integral_mul_log_mul_arctan_div_one_add_sq] at hneg_int
  intro heq
  rw [htrue] at heq
  linarith

end Papers.arxiv_2308_01583
