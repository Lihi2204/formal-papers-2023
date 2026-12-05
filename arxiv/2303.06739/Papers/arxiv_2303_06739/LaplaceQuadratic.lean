/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, Daodao Yang, "Extreme
   values of Dirichlet polynomials with multiplicative coefficients", arXiv:2303.06739 (v1),
   https://arxiv.org/abs/2303.06739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.ResonanceInequality

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hough's Laplace-Transform Quadratic-Form Lower Bound and Coprime GCD Reduction

Formalizes the analytic and combinatorial core of Lemma 2.2 (`lem: main`, borrowing Hough's
Lemma 4.5) in Xu–Yang, *Extreme values of Dirichlet polynomials with multiplicative
coefficients* (`main.tex`):

- **Hough's Laplace quadratic-form lower bound**
  (`Papers.arxiv_2303_06739.sum_max_cube_inv_ge_of_nonneg`):
  For every $z \ge 1$ and every sequence $t : \mathbb{N} \to \mathbb{R}$ nonnegative on
  $[1, \lfloor z \rfloor]$,
  $$\frac{4}{4 + 3 \log z} \Bigl(\sum_{1 \le m \le z} \frac{t(m)}{\sqrt{m}}\Bigr)^2 \le
    \sum_{1 \le m_1, m_2 \le z} \frac{t(m_1)\, t(m_2)\, m_1 m_2}{\max(m_1, m_2)^3}.$$
  The bound holds uniformly for all $z \ge 1$ (evaluating cleanly to $(\sum)^2$ at $z = 1$ with no
  division by $\log 1 = 0$) via the $L^2([0, \log z])$ Laplace kernel representation of
  $e^{-\frac{3}{2} |u - v|}$.
- **Coprime GCD reduction for squarefree multiplicative weights**
  (`Papers.arxiv_2303_06739.sum_sqfreeMultR_max_cube_inv_le_prod_coprime`,
  `Papers.arxiv_2303_06739.prod_one_add_sq_div_pos`,
  `Papers.arxiv_2303_06739.sum_coprime_sqfreeMultR_max_cube_inv_ge`):
  For any finite set of primes $P$ and any weight $g : \mathbb{N} \to \mathbb{R}$ nonnegative on
  $P$ and supported on $P$ at primes, factoring out $d = \gcd(m_1, m_2)$ reduces the full double
  sum to the coprime double sum multiplied by $\prod_{p \in P} (1 + g(p)^2 / p)$, yielding the
  coprime quadratic lower bound needed for Lemma 2.2.

## Main declarations

- `Papers.arxiv_2303_06739.sum_max_cube_inv_ge_of_nonneg`: Hough's Laplace quadratic-form lower
  bound on $\sum_{1 \le m_1, m_2 \le z} t(m_1) t(m_2) m_1 m_2 / \max(m_1, m_2)^3$.
- `Papers.arxiv_2303_06739.sum_sqfreeMultR_max_cube_inv_le_prod_coprime`: Euler-product coprime
  reduction for `AnalyticNumberTheory.sqfreeMultR g`.
- `Papers.arxiv_2303_06739.prod_one_add_sq_div_pos`: strict positivity of
  $\prod_{p \in P} (1 + g(p)^2 / p)$.
- `Papers.arxiv_2303_06739.sum_coprime_sqfreeMultR_max_cube_inv_ge`: combined coprime quadratic
  lower bound for `AnalyticNumberTheory.sqfreeMultR g`.

## Source correspondence

- `main.tex` (`\label{lem: main}`, lines 233–237; citing
  Hough, Lemma 4.5):
  `Papers.arxiv_2303_06739.sum_max_cube_inv_ge_of_nonneg`,
  `Papers.arxiv_2303_06739.sum_sqfreeMultR_max_cube_inv_le_prod_coprime`,
  `Papers.arxiv_2303_06739.prod_one_add_sq_div_pos`,
  `Papers.arxiv_2303_06739.sum_coprime_sqfreeMultR_max_cube_inv_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06739

open AnalyticNumberTheory

/-! ### Laplace-Kernel Integral Identities and Quadratic-Form Lower Bound -/

section LaplaceQuadraticForm

private noncomputable def laplacePhi (a u x : ℝ) : ℝ :=
  Real.exp (-a * |x - u|)

private noncomputable def laplacePsi (a u x : ℝ) : ℝ :=
  if x ≤ u then a * Real.exp (-a * (u - x)) else -a * Real.exp (-a * (x - u))

private lemma laplacePhi_of_le {a u x : ℝ} (hx : x ≤ u) :
    laplacePhi a u x = Real.exp (-a * (u - x)) := by
  rw [laplacePhi, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]

private lemma laplacePhi_of_ge {a u x : ℝ} (hx : u ≤ x) :
    laplacePhi a u x = Real.exp (-a * (x - u)) := by
  rw [laplacePhi, abs_of_nonneg (sub_nonneg.mpr hx)]

private lemma laplacePsi_of_le {a u x : ℝ} (hx : x ≤ u) :
    laplacePsi a u x = a * Real.exp (-a * (u - x)) := by
  simp [laplacePsi, hx]

private lemma laplacePsi_of_gt {a u x : ℝ} (hx : u < x) :
    laplacePsi a u x = -a * Real.exp (-a * (x - u)) := by
  simp [laplacePsi, not_le.mpr hx]

private lemma continuous_laplacePhi (a u : ℝ) : Continuous (laplacePhi a u) := by
  change Continuous fun x ↦ Real.exp (-a * |x - u|)
  fun_prop

private lemma measurable_laplacePsi (a u : ℝ) : Measurable (laplacePsi a u) := by
  change Measurable fun x ↦
    if x ≤ u then a * Real.exp (-a * (u - x)) else -a * Real.exp (-a * (x - u))
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

private lemma abs_laplacePhi_le_one {a : ℝ} (ha : 0 ≤ a) (u x : ℝ) :
    |laplacePhi a u x| ≤ 1 := by
  rw [laplacePhi, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (abs_nonneg _)

private lemma abs_laplacePsi_le {a : ℝ} (ha : 0 ≤ a) (u x : ℝ) :
    |laplacePsi a u x| ≤ a := by
  by_cases h : x ≤ u
  · rw [laplacePsi_of_le h, abs_mul, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-a * (u - x)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr h))
    exact mul_le_of_le_one_right ha hexp
  · have hx : u < x := lt_of_not_ge h
    rw [laplacePsi_of_gt hx, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-a * (x - u)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr hx.le))
    exact mul_le_of_le_one_right ha hexp

private lemma intervalIntegrable_of_measurable_bound {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x : ℝ, |f x| ≤ C) (p q : ℝ) :
    IntervalIntegrable f MeasureTheory.volume p q := by
  have hlt : MeasureTheory.volume (Set.uIcc p q) < ⊤ := by
    rw [Set.uIcc, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  exact (MeasureTheory.IntegrableOn.of_bound hlt hf.aestronglyMeasurable.restrict C
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)).intervalIntegrable

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {p q : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume p q) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume p q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_eq_of_eqOn_Ioo {p q : ℝ} (hpq : p ≤ q) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ioo p q, f x = g x) :
    ∫ x in p..q, f x = ∫ x in p..q, g x := by
  rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfg

private lemma hasDerivAt_mul_exp_linear (k r d x : ℝ) :
    HasDerivAt (fun t ↦ k * Real.exp (r * t + d)) (k * r * Real.exp (r * x + d)) x := by
  have h1 : HasDerivAt (fun t ↦ r * t + d) r x := by
    simpa using ((hasDerivAt_id x).const_mul r).add_const d
  exact (h1.exp.const_mul k).congr_deriv (by ring)

private lemma intervalIntegral_mul_exp_linear (k r d p q : ℝ) :
    ∫ x in p..q, k * r * Real.exp (r * x + d) =
      k * Real.exp (r * q + d) - k * Real.exp (r * p + d) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_mul_exp_linear k r d x)
    ((by fun_prop : Continuous _).intervalIntegrable p q)

private lemma intervalIntegral_laplace_pair_of_le {a L u v : ℝ} (ha : 0 ≤ a)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hvL : v ≤ L) :
    (∫ x in (0 : ℝ)..L,
        (laplacePsi a u x * laplacePsi a v x + a ^ 2 * laplacePhi a u x * laplacePhi a v x)) +
      a * laplacePhi a u 0 * laplacePhi a v 0 + a * laplacePhi a u L * laplacePhi a v L =
      2 * a * Real.exp (-a * |u - v|) := by
  let K : ℝ → ℝ := fun x ↦
    laplacePsi a u x * laplacePsi a v x + a ^ 2 * laplacePhi a u x * laplacePhi a v x
  have hK_meas : Measurable K := by
    have hphi_u : Measurable (laplacePhi a u) := (continuous_laplacePhi a u).measurable
    have hphi_v : Measurable (laplacePhi a v) := (continuous_laplacePhi a v).measurable
    exact ((measurable_laplacePsi a u).mul (measurable_laplacePsi a v)).add
      ((measurable_const.mul hphi_u).mul hphi_v)
  have hK_bd : ∀ x : ℝ, |K x| ≤ 2 * a ^ 2 := fun x ↦ by
    dsimp [K]
    calc |laplacePsi a u x * laplacePsi a v x + a ^ 2 * laplacePhi a u x * laplacePhi a v x|
        ≤ |laplacePsi a u x * laplacePsi a v x| +
            |a ^ 2 * laplacePhi a u x * laplacePhi a v x| := abs_add_le _ _
      _ = |laplacePsi a u x| * |laplacePsi a v x| +
            a ^ 2 * |laplacePhi a u x| * |laplacePhi a v x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)]
      _ ≤ a * a + a ^ 2 * 1 * 1 := by
          gcongr
          · exact abs_laplacePsi_le ha u x
          · exact abs_laplacePsi_le ha v x
          · exact abs_laplacePhi_le_one ha u x
          · exact abs_laplacePhi_le_one ha v x
      _ = 2 * a ^ 2 := by ring
  have hK_int : ∀ p q : ℝ, IntervalIntegrable K MeasureTheory.volume p q :=
    intervalIntegrable_of_measurable_bound hK_meas hK_bd
  have h0u : ∫ x in (0 : ℝ)..u, K x =
      a * Real.exp (-a * (v - u)) - a * laplacePhi a u 0 * laplacePhi a v 0 := by
    have hIoo : ∫ x in (0 : ℝ)..u, K x =
        ∫ x in (0 : ℝ)..u, a * (2 * a) * Real.exp (2 * a * x + (-a * u - a * v)) := by
      refine intervalIntegral_eq_of_eqOn_Ioo hu0 fun x hx ↦ ?_
      have hxu : x ≤ u := hx.2.le
      have hxv : x ≤ v := hxu.trans huv
      dsimp [K]
      rw [laplacePsi_of_le hxu, laplacePsi_of_le hxv, laplacePhi_of_le hxu, laplacePhi_of_le hxv]
      have hexp : Real.exp (-a * (u - x)) * Real.exp (-a * (v - x)) =
          Real.exp (2 * a * x + (-a * u - a * v)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (a * Real.exp (-a * (u - x))) * (a * Real.exp (-a * (v - x))) +
            a ^ 2 * Real.exp (-a * (u - x)) * Real.exp (-a * (v - x))
          = a * (2 * a) * (Real.exp (-a * (u - x)) * Real.exp (-a * (v - x))) := by ring
        _ = a * (2 * a) * Real.exp (2 * a * x + (-a * u - a * v)) := by rw [hexp]
    rw [hIoo, intervalIntegral_mul_exp_linear a (2 * a) (-a * u - a * v) 0 u,
      laplacePhi_of_le hu0, laplacePhi_of_le (hu0.trans huv)]
    have h1 : Real.exp (2 * a * u + (-a * u - a * v)) = Real.exp (-a * (v - u)) := by
      congr 1; ring
    have h2 : Real.exp (2 * a * 0 + (-a * u - a * v)) =
        Real.exp (-a * (u - 0)) * Real.exp (-a * (v - 0)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2]; ring
  have huv_int : ∫ x in u..v, K x = 0 := by
    have hIoo : ∫ x in u..v, K x = ∫ _ in u..v, (0 : ℝ) := by
      refine intervalIntegral_eq_of_eqOn_Ioo huv fun x hx ↦ ?_
      dsimp [K]
      rw [laplacePsi_of_gt hx.1, laplacePsi_of_le hx.2.le,
        laplacePhi_of_ge hx.1.le, laplacePhi_of_le hx.2.le]
      ring
    rw [hIoo, intervalIntegral.integral_zero]
  have hvL_int : ∫ x in v..L, K x =
      a * Real.exp (-a * (v - u)) - a * laplacePhi a u L * laplacePhi a v L := by
    have hIoo : ∫ x in v..L, K x =
        ∫ x in v..L, (-a) * (-2 * a) * Real.exp (-2 * a * x + (a * u + a * v)) := by
      refine intervalIntegral_eq_of_eqOn_Ioo hvL fun x hx ↦ ?_
      have hvx : v < x := hx.1
      have hux : u < x := huv.trans_lt hvx
      dsimp [K]
      rw [laplacePsi_of_gt hux, laplacePsi_of_gt hvx,
        laplacePhi_of_ge hux.le, laplacePhi_of_ge hvx.le]
      have hexp : Real.exp (-a * (x - u)) * Real.exp (-a * (x - v)) =
          Real.exp (-2 * a * x + (a * u + a * v)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (-a * Real.exp (-a * (x - u))) * (-a * Real.exp (-a * (x - v))) +
            a ^ 2 * Real.exp (-a * (x - u)) * Real.exp (-a * (x - v))
          = (-a) * (-2 * a) * (Real.exp (-a * (x - u)) * Real.exp (-a * (x - v))) := by ring
        _ = (-a) * (-2 * a) * Real.exp (-2 * a * x + (a * u + a * v)) := by rw [hexp]
    rw [hIoo, intervalIntegral_mul_exp_linear (-a) (-2 * a) (a * u + a * v) v L,
      laplacePhi_of_ge (huv.trans hvL), laplacePhi_of_ge hvL]
    have h1 : Real.exp (-2 * a * L + (a * u + a * v)) =
        Real.exp (-a * (L - u)) * Real.exp (-a * (L - v)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-2 * a * v + (a * u + a * v)) = Real.exp (-a * (v - u)) := by
      congr 1; ring
    rw [h1, h2]; ring
  have hsplit : ∫ x in (0 : ℝ)..L, K x =
      (∫ x in (0 : ℝ)..u, K x) + (∫ x in u..v, K x) + ∫ x in v..L, K x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hK_int 0 u) (hK_int u v),
      intervalIntegral.integral_add_adjacent_intervals (hK_int 0 v) (hK_int v L)]
  have habs : |u - v| = v - u := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
  change (∫ x in (0 : ℝ)..L, K x) + _ + _ = _
  rw [hsplit, h0u, huv_int, hvL_int, habs]
  ring

private lemma intervalIntegral_laplace_pair {a L u v : ℝ} (ha : 0 ≤ a)
    (hu0 : 0 ≤ u) (huL : u ≤ L) (hv0 : 0 ≤ v) (hvL : v ≤ L) :
    (∫ x in (0 : ℝ)..L,
        (laplacePsi a u x * laplacePsi a v x + a ^ 2 * laplacePhi a u x * laplacePhi a v x)) +
      a * laplacePhi a u 0 * laplacePhi a v 0 + a * laplacePhi a u L * laplacePhi a v L =
      2 * a * Real.exp (-a * |u - v|) := by
  rcases le_total u v with huv | hvu
  · exact intervalIntegral_laplace_pair_of_le ha hu0 huv hvL
  · have hsym := intervalIntegral_laplace_pair_of_le ha hv0 hvu huL
    have hint_sym :
        ∫ x in (0 : ℝ)..L,
          (laplacePsi a u x * laplacePsi a v x + a ^ 2 * laplacePhi a u x * laplacePhi a v x) =
        ∫ x in (0 : ℝ)..L,
          (laplacePsi a v x * laplacePsi a u x + a ^ 2 * laplacePhi a v x * laplacePhi a u x) := by
      congr 1; ext x; ring
    calc (∫ x in (0 : ℝ)..L,
            (laplacePsi a u x * laplacePsi a v x + a ^ 2 * laplacePhi a u x * laplacePhi a v x)) +
          a * laplacePhi a u 0 * laplacePhi a v 0 + a * laplacePhi a u L * laplacePhi a v L
        = (∫ x in (0 : ℝ)..L,
            (laplacePsi a v x * laplacePsi a u x + a ^ 2 * laplacePhi a v x * laplacePhi a u x)) +
          a * laplacePhi a v 0 * laplacePhi a u 0 + a * laplacePhi a v L * laplacePhi a u L := by
            rw [hint_sym]; ring
      _ = 2 * a * Real.exp (-a * |v - u|) := hsym
      _ = 2 * a * Real.exp (-a * |u - v|) := by rw [abs_sub_comm]

private lemma intervalIntegral_laplacePhi_eq {a L u : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ L) :
    a * (∫ x in (0 : ℝ)..L, laplacePhi a u x) + laplacePhi a u 0 + laplacePhi a u L = 2 := by
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun x ↦ a * laplacePhi a u x)
      MeasureTheory.volume p q := fun p q ↦
    ((continuous_laplacePhi a u).const_mul a).intervalIntegrable p q
  have h0u : ∫ x in (0 : ℝ)..u, a * laplacePhi a u x = 1 - laplacePhi a u 0 := by
    have hIoo : ∫ x in (0 : ℝ)..u, a * laplacePhi a u x =
        ∫ x in (0 : ℝ)..u, 1 * a * Real.exp (a * x + (-a * u)) := by
      refine intervalIntegral_eq_of_eqOn_Ioo hu0 fun x hx ↦ ?_
      rw [laplacePhi_of_le hx.2.le, show -a * (u - x) = a * x + (-a * u) by ring, one_mul]
    rw [hIoo, intervalIntegral_mul_exp_linear 1 a (-a * u) 0 u, laplacePhi_of_le hu0]
    have h1 : Real.exp (a * u + (-a * u)) = 1 := by simp
    have h2 : Real.exp (a * 0 + (-a * u)) = Real.exp (-a * (u - 0)) := by congr 1; ring
    rw [h1, h2]; ring
  have huL_int : ∫ x in u..L, a * laplacePhi a u x = 1 - laplacePhi a u L := by
    have hIoo : ∫ x in u..L, a * laplacePhi a u x =
        ∫ x in u..L, (-1) * (-a) * Real.exp (-a * x + a * u) := by
      refine intervalIntegral_eq_of_eqOn_Ioo huL fun x hx ↦ ?_
      rw [laplacePhi_of_ge hx.1.le, show -a * (x - u) = -a * x + a * u by ring]
      ring
    rw [hIoo, intervalIntegral_mul_exp_linear (-1) (-a) (a * u) u L, laplacePhi_of_ge huL]
    have h1 : Real.exp (-a * L + a * u) = Real.exp (-a * (L - u)) := by congr 1; ring
    have h2 : Real.exp (-a * u + a * u) = 1 := by simp
    rw [h1, h2]; ring
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u L), h0u, huL_int]
  ring

private lemma exp_laplace_kernel_eq_max_cube {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (1 / Real.sqrt (m₁ : ℝ)) * (1 / Real.sqrt (m₂ : ℝ)) *
        Real.exp (-(3 / 2 : ℝ) * |Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)|) =
      ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3) := by
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  let s₁ : ℝ := Real.sqrt (m₁ : ℝ)
  let s₂ : ℝ := Real.sqrt (m₂ : ℝ)
  have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr hm1_pos
  have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr hm2_pos
  have hs1_sq : s₁ ^ 2 = (m₁ : ℝ) := Real.sq_sqrt hm1_pos.le
  have hs2_sq : s₂ ^ 2 = (m₂ : ℝ) := Real.sq_sqrt hm2_pos.le
  have hlog1 : Real.log (m₁ : ℝ) = 2 * Real.log s₁ := by
    rw [← hs1_sq, Real.log_pow]; norm_num
  have hlog2 : Real.log (m₂ : ℝ) = 2 * Real.log s₂ := by
    rw [← hs2_sq, Real.log_pow]; norm_num
  rcases le_total m₁ m₂ with hle | hle
  · have hmax : (max (m₁ : ℝ) (m₂ : ℝ)) = (m₂ : ℝ) := max_eq_right (Nat.cast_le.mpr hle)
    have hs_le : s₁ ≤ s₂ := Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)
    have hlog_le : Real.log s₁ ≤ Real.log s₂ := Real.log_le_log hs1_pos hs_le
    have habs : |Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)| =
        2 * (Real.log s₂ - Real.log s₁) := by
      rw [hlog1, hlog2, abs_sub_comm, abs_of_nonneg (by linarith)]
      ring
    have hexp : Real.exp (-(3 / 2 : ℝ) * |Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)|) =
        s₁ ^ 3 / s₂ ^ 3 := by
      rw [habs, show -(3 / 2 : ℝ) * (2 * (Real.log s₂ - Real.log s₁)) =
        Real.log (s₁ ^ 3) - Real.log (s₂ ^ 3) by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring,
        Real.exp_sub, Real.exp_log (pow_pos hs1_pos 3), Real.exp_log (pow_pos hs2_pos 3)]
    calc (1 / Real.sqrt (m₁ : ℝ)) * (1 / Real.sqrt (m₂ : ℝ)) *
            Real.exp (-(3 / 2 : ℝ) * |Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)|)
        = (1 / s₁) * (1 / s₂) * (s₁ ^ 3 / s₂ ^ 3) := by rw [hexp]
      _ = (s₁ ^ 2 * s₂ ^ 2) / (s₂ ^ 2) ^ 3 := by field_simp [hs1_pos.ne', hs2_pos.ne']
      _ = ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3) := by rw [hs1_sq, hs2_sq, hmax]
  · have hmax : (max (m₁ : ℝ) (m₂ : ℝ)) = (m₁ : ℝ) := max_eq_left (Nat.cast_le.mpr hle)
    have hs_le : s₂ ≤ s₁ := Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)
    have hlog_le : Real.log s₂ ≤ Real.log s₁ := Real.log_le_log hs2_pos hs_le
    have habs : |Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)| =
        2 * (Real.log s₁ - Real.log s₂) := by
      rw [hlog1, hlog2, abs_of_nonneg (by linarith)]
      ring
    have hexp : Real.exp (-(3 / 2 : ℝ) * |Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)|) =
        s₂ ^ 3 / s₁ ^ 3 := by
      rw [habs, show -(3 / 2 : ℝ) * (2 * (Real.log s₁ - Real.log s₂)) =
        Real.log (s₂ ^ 3) - Real.log (s₁ ^ 3) by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring,
        Real.exp_sub, Real.exp_log (pow_pos hs2_pos 3), Real.exp_log (pow_pos hs1_pos 3)]
    calc (1 / Real.sqrt (m₁ : ℝ)) * (1 / Real.sqrt (m₂ : ℝ)) *
            Real.exp (-(3 / 2 : ℝ) * |Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)|)
        = (1 / s₁) * (1 / s₂) * (s₂ ^ 3 / s₁ ^ 3) := by rw [hexp]
      _ = (s₁ ^ 2 * s₂ ^ 2) / (s₁ ^ 2) ^ 3 := by field_simp [hs1_pos.ne', hs2_pos.ne']
      _ = ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3) := by rw [hs1_sq, hs2_sq, hmax]

private lemma laplace_pair_finset_sum_eq {S : Finset ℕ} {c x : ℕ → ℝ} {a L : ℝ}
    (ha : 0 ≤ a) (hx : ∀ m ∈ S, 0 ≤ x m ∧ x m ≤ L) :
    let A : ℝ → ℝ := fun s ↦ ∑ m ∈ S, c m * laplacePhi a (x m) s
    let B : ℝ → ℝ := fun s ↦ ∑ m ∈ S, c m * laplacePsi a (x m) s
    (∫ s in (0 : ℝ)..L, (B s ^ 2 + a ^ 2 * A s ^ 2)) + a * A 0 ^ 2 + a * A L ^ 2 =
      2 * a * ∑ m₁ ∈ S, ∑ m₂ ∈ S, c m₁ * c m₂ * Real.exp (-a * |x m₁ - x m₂|) := by
  intro A B
  have hphi_int : ∀ m₁ m₂ : ℕ, IntervalIntegrable
      (fun s ↦ laplacePhi a (x m₁) s * laplacePhi a (x m₂) s) MeasureTheory.volume 0 L :=
    fun m₁ m₂ ↦ ((continuous_laplacePhi a (x m₁)).mul
      (continuous_laplacePhi a (x m₂))).intervalIntegrable 0 L
  have hpsi_int : ∀ m₁ m₂ : ℕ, IntervalIntegrable
      (fun s ↦ laplacePsi a (x m₁) s * laplacePsi a (x m₂) s) MeasureTheory.volume 0 L :=
    fun m₁ m₂ ↦ intervalIntegrable_of_measurable_bound
      (show Measurable (fun s ↦ laplacePsi a (x m₁) s * laplacePsi a (x m₂) s) from
        (measurable_laplacePsi a (x m₁)).mul (measurable_laplacePsi a (x m₂)))
      (fun s ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_laplacePsi_le ha (x m₁) s) (abs_laplacePsi_le ha (x m₂) s)
          (abs_nonneg _) ha) 0 L
  let K_pair : ℕ → ℕ → ℝ → ℝ := fun m₁ m₂ s ↦
    laplacePsi a (x m₁) s * laplacePsi a (x m₂) s +
      a ^ 2 * (laplacePhi a (x m₁) s * laplacePhi a (x m₂) s)
  have hsum_sq (f : ℕ → ℝ) :
      (∑ m ∈ S, f m) ^ 2 = ∑ m₁ ∈ S, ∑ m₂ ∈ S, f m₁ * f m₂ := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.mul_sum ..
  have hfun_eq : (fun s ↦ B s ^ 2 + a ^ 2 * A s ^ 2) = fun s ↦
      ∑ m₁ ∈ S, ∑ m₂ ∈ S, (c m₁ * c m₂) * K_pair m₁ m₂ s := by
    ext s; dsimp only [A, B, K_pair]
    rw [hsum_sq, hsum_sq, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m₂ _ ↦ by ring
  have hA0_eq : a * A 0 ^ 2 = ∑ m₁ ∈ S, ∑ m₂ ∈ S,
      (c m₁ * c m₂) * (a * laplacePhi a (x m₁) 0 * laplacePhi a (x m₂) 0) := by
    dsimp only [A]; rw [hsum_sq, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring
  have hAL_eq : a * A L ^ 2 = ∑ m₁ ∈ S, ∑ m₂ ∈ S,
      (c m₁ * c m₂) * (a * laplacePhi a (x m₁) L * laplacePhi a (x m₂) L) := by
    dsimp only [A]; rw [hsum_sq, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring
  have hpair_int : ∀ m₁ m₂ : ℕ, IntervalIntegrable (fun s ↦ (c m₁ * c m₂) * K_pair m₁ m₂ s)
      MeasureTheory.volume 0 L := fun m₁ m₂ ↦
    ((hpsi_int m₁ m₂).add ((hphi_int m₁ m₂).const_mul (a ^ 2))).const_mul (c m₁ * c m₂)
  have hterm_int : ∀ m₁ ∈ S, IntervalIntegrable
      (fun s ↦ ∑ m₂ ∈ S, (c m₁ * c m₂) * K_pair m₁ m₂ s) MeasureTheory.volume 0 L :=
    fun m₁ _ ↦ intervalIntegrable_finset_sum S fun m₂ _ ↦ hpair_int m₁ m₂
  rw [hfun_eq, intervalIntegral.integral_finsetSum hterm_int]
  have hinner_int : ∀ m₁ ∈ S,
      ∫ s in (0 : ℝ)..L, (∑ m₂ ∈ S, (c m₁ * c m₂) * K_pair m₁ m₂ s) =
        ∑ m₂ ∈ S, (c m₁ * c m₂) * ∫ s in (0 : ℝ)..L, K_pair m₁ m₂ s := fun m₁ _ ↦ by
    rw [intervalIntegral.integral_finsetSum fun m₂ _ ↦ hpair_int m₁ m₂]
    exact Finset.sum_congr rfl fun m₂ _ ↦ intervalIntegral.integral_const_mul _ _
  rw [Finset.sum_congr rfl hinner_int, hA0_eq, hAL_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  obtain ⟨hm1_0, hm1_L⟩ := hx m₁ hm₁
  obtain ⟨hm2_0, hm2_L⟩ := hx m₂ hm₂
  have hpair : (∫ s in (0 : ℝ)..L, K_pair m₁ m₂ s) +
      a * laplacePhi a (x m₁) 0 * laplacePhi a (x m₂) 0 +
      a * laplacePhi a (x m₁) L * laplacePhi a (x m₂) L =
      2 * a * Real.exp (-a * |x m₁ - x m₂|) := by
    simpa only [K_pair, mul_assoc] using intervalIntegral_laplace_pair ha hm1_0 hm1_L hm2_0 hm2_L
  calc ((c m₁ * c m₂) * ∫ s in (0 : ℝ)..L, K_pair m₁ m₂ s) +
        (c m₁ * c m₂) * (a * laplacePhi a (x m₁) 0 * laplacePhi a (x m₂) 0) +
        (c m₁ * c m₂) * (a * laplacePhi a (x m₁) L * laplacePhi a (x m₂) L)
      = (c m₁ * c m₂) * ((∫ s in (0 : ℝ)..L, K_pair m₁ m₂ s) +
          a * laplacePhi a (x m₁) 0 * laplacePhi a (x m₂) 0 +
          a * laplacePhi a (x m₁) L * laplacePhi a (x m₂) L) := by ring
    _ = (c m₁ * c m₂) * (2 * a * Real.exp (-a * |x m₁ - x m₂|)) := by rw [hpair]
    _ = 2 * a * (c m₁ * c m₂ * Real.exp (-a * |x m₁ - x m₂|)) := by ring

private lemma laplace_l2_cauchy_schwarz_lb {A : ℝ → ℝ} (hA_cont : Continuous A)
    {a L M : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hlin : a * (∫ s in (0 : ℝ)..L, A s) + A 0 + A L = 2 * M) :
    (4 * M ^ 2) / (L + 2 / a) ≤
      a ^ 2 * (∫ s in (0 : ℝ)..L, A s ^ 2) + a * A 0 ^ 2 + a * A L ^ 2 := by
  have hA_int : IntervalIntegrable A MeasureTheory.volume 0 L := hA_cont.intervalIntegrable 0 L
  have hAsq_int : IntervalIntegrable (fun s ↦ A s ^ 2) MeasureTheory.volume 0 L :=
    (hA_cont.pow 2).intervalIntegrable 0 L
  let k : ℝ := 2 * M / (L + 2 / a)
  have hden_pos : 0 < L + 2 / a := by positivity
  have hsq_nonneg : 0 ≤ (∫ s in (0 : ℝ)..L, (a * A s - k) ^ 2) +
      a * (A 0 - k / a) ^ 2 + a * (A L - k / a) ^ 2 := by
    refine add_nonneg (add_nonneg ?_ (mul_nonneg ha.le (sq_nonneg _)))
      (mul_nonneg ha.le (sq_nonneg _))
    exact intervalIntegral.integral_nonneg hL fun s _ ↦ sq_nonneg _
  have hsq_expand : ∫ s in (0 : ℝ)..L, (a * A s - k) ^ 2 =
      a ^ 2 * (∫ s in (0 : ℝ)..L, A s ^ 2) - 2 * k * a * (∫ s in (0 : ℝ)..L, A s) + k ^ 2 * L := by
    have hfun : (fun s ↦ (a * A s - k) ^ 2) =
        fun s ↦ (a ^ 2 * A s ^ 2 - 2 * k * a * A s) + k ^ 2 := by ext s; ring
    rw [hfun, intervalIntegral.integral_add
      ((hAsq_int.const_mul (a ^ 2)).sub (hA_int.const_mul (2 * k * a))) intervalIntegrable_const,
      intervalIntegral.integral_sub (hAsq_int.const_mul (a ^ 2)) (hA_int.const_mul (2 * k * a)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_comm L (k ^ 2)]
  have hbd_expand :
      a * (A 0 - k / a) ^ 2 + a * (A L - k / a) ^ 2 =
        a * A 0 ^ 2 + a * A L ^ 2 - 2 * k * (A 0 + A L) + 2 * k ^ 2 / a := by
    field_simp [ha.ne']; ring
  have hdiff : (a ^ 2 * (∫ s in (0 : ℝ)..L, A s ^ 2) + a * A 0 ^ 2 + a * A L ^ 2) -
      (2 * k * (a * (∫ s in (0 : ℝ)..L, A s) + A 0 + A L) - k ^ 2 * (L + 2 / a)) =
      (∫ s in (0 : ℝ)..L, (a * A s - k) ^ 2) + a * (A 0 - k / a) ^ 2 + a * (A L - k / a) ^ 2 := by
    rw [hsq_expand]; simp only [add_assoc]; rw [hbd_expand]; field_simp [ha.ne']; ring
  have hcomb : 2 * k * (2 * M) - k ^ 2 * (L + 2 / a) ≤
      a ^ 2 * (∫ s in (0 : ℝ)..L, A s ^ 2) + a * A 0 ^ 2 + a * A L ^ 2 := by
    rw [hlin] at hdiff; linarith [hsq_nonneg, hdiff]
  have hcs_lhs : 2 * k * (2 * M) - k ^ 2 * (L + 2 / a) = (4 * M ^ 2) / (L + 2 / a) := by
    dsimp [k]; field_simp [hden_pos.ne']; ring
  linarith [hcomb, hcs_lhs]

/-- **Hough's Laplace-transform quadratic-form lower bound** (uniformly in $z \ge 1$):
for every $z \ge 1$ and $t : \mathbb{N} \to \mathbb{R}$ nonnegative on $[1, \lfloor z \rfloor]$,
$$\frac{4}{4 + 3 \log z} \Bigl(\sum_{1 \le m \le z} \frac{t(m)}{\sqrt{m}}\Bigr)^2 \le
  \sum_{1 \le m_1, m_2 \le z} \frac{t(m_1)\, t(m_2)\, m_1 m_2}{\max(m_1, m_2)^3}.$$ -/
theorem sum_max_cube_inv_ge_of_nonneg {z : ℝ} (hz : 1 ≤ z) {t : ℕ → ℝ}
    (ht : ∀ m ∈ Finset.Icc 1 ⌊z⌋₊, 0 ≤ t m) :
    (4 / (4 + 3 * Real.log z)) * (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, t m / Real.sqrt (m : ℝ)) ^ 2 ≤
      ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
        t m₁ * t m₂ * ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3) := by
  let S : Finset ℕ := Finset.Icc 1 ⌊z⌋₊
  let c : ℕ → ℝ := fun m ↦ t m / Real.sqrt (m : ℝ)
  by_cases hsum_zero : ∑ m ∈ S, c m = 0
  · change (4 / (4 + 3 * Real.log z)) * (∑ m ∈ S, c m) ^ 2 ≤ _
    rw [hsum_zero, sq, mul_zero, mul_zero]
    refine Finset.sum_nonneg fun m₁ hm₁ ↦ Finset.sum_nonneg fun m₂ hm₂ ↦ ?_
    exact div_nonneg (mul_nonneg (mul_nonneg (ht m₁ hm₁) (ht m₂ hm₂)) (by positivity))
      (by positivity)
  have hL : 0 ≤ Real.log z := Real.log_nonneg hz
  let L : ℝ := Real.log z
  let a : ℝ := 3 / 2
  have ha_pos : 0 < a := by norm_num [a]
  let x : ℕ → ℝ := fun m ↦ Real.log (m : ℝ)
  have hx_mem : ∀ m ∈ S, 0 ≤ x m ∧ x m ≤ L := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    have hmz : (m : ℝ) ≤ z := (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by linarith))
    exact ⟨Real.log_nonneg hm1, Real.log_le_log (by linarith) hmz⟩
  have hquad_rewrite :
      ∑ m₁ ∈ S, ∑ m₂ ∈ S, t m₁ * t m₂ * ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3) =
        ∑ m₁ ∈ S, ∑ m₂ ∈ S, c m₁ * c m₂ * Real.exp (-a * |x m₁ - x m₂|) := by
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
    have hm1 : 0 < m₁ := (Finset.mem_Icc.mp hm₁).1
    have hm2 : 0 < m₂ := (Finset.mem_Icc.mp hm₂).1
    have hkern := exp_laplace_kernel_eq_max_cube hm1 hm2
    calc t m₁ * t m₂ * ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
        = t m₁ * t m₂ * (((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)) := by ring
      _ = t m₁ * t m₂ * ((1 / Real.sqrt (m₁ : ℝ)) * (1 / Real.sqrt (m₂ : ℝ)) *
            Real.exp (-(3 / 2 : ℝ) * |Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)|)) := by rw [hkern]
      _ = c m₁ * c m₂ * Real.exp (-a * |x m₁ - x m₂|) := by dsimp [c, a, x]; ring
  let A : ℝ → ℝ := fun s ↦ ∑ m ∈ S, c m * laplacePhi a (x m) s
  let B : ℝ → ℝ := fun s ↦ ∑ m ∈ S, c m * laplacePsi a (x m) s
  have hA_cont : Continuous A := continuous_finsetSum S fun m _ ↦
    continuous_const.mul (continuous_laplacePhi a (x m))
  have hAsq_int : IntervalIntegrable (fun s ↦ A s ^ 2) MeasureTheory.volume 0 L :=
    (hA_cont.pow 2).intervalIntegrable 0 L
  have hB_meas : Measurable B := Finset.measurable_sum S fun m _ ↦
    measurable_const.mul (measurable_laplacePsi a (x m))
  have hB_bd : ∀ s : ℝ, |B s| ≤ ∑ m ∈ S, |c m| * a := fun s ↦ by
    dsimp [B]
    calc |∑ m ∈ S, c m * laplacePsi a (x m) s|
        ≤ ∑ m ∈ S, |c m * laplacePsi a (x m) s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ S, |c m| * a := Finset.sum_le_sum fun m _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_laplacePsi_le ha_pos.le (x m) s) (abs_nonneg _)
  have hBsq_int : IntervalIntegrable (fun s ↦ B s ^ 2) MeasureTheory.volume 0 L :=
    intervalIntegrable_of_measurable_bound (hB_meas.pow_const 2) (fun s ↦ by
      have hbd_nn : 0 ≤ ∑ m ∈ S, |c m| * a :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) ha_pos.le
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (B s), sq]
      exact mul_le_mul (hB_bd s) (hB_bd s) (abs_nonneg _) hbd_nn) 0 L
  have hpair_sum_eq := laplace_pair_finset_sum_eq (c := c) ha_pos.le hx_mem
  have hlower_L2 :
      a ^ 2 * (∫ s in (0 : ℝ)..L, A s ^ 2) + a * A 0 ^ 2 + a * A L ^ 2 ≤
        2 * a * ∑ m₁ ∈ S, ∑ m₂ ∈ S, c m₁ * c m₂ * Real.exp (-a * |x m₁ - x m₂|) := by
    rw [← hpair_sum_eq]
    have hmono : a ^ 2 * ∫ s in (0 : ℝ)..L, A s ^ 2 ≤
        ∫ s in (0 : ℝ)..L, (B s ^ 2 + a ^ 2 * A s ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hL (hAsq_int.const_mul (a ^ 2))
        (hBsq_int.add (hAsq_int.const_mul (a ^ 2))) fun s _ ↦ le_add_of_nonneg_left (sq_nonneg _)
    linarith
  have hlin_sum_eq : a * (∫ s in (0 : ℝ)..L, A s) + A 0 + A L = 2 * ∑ m ∈ S, c m := by
    have hA_int_eq : ∫ s in (0 : ℝ)..L, A s =
        ∑ m ∈ S, c m * ∫ s in (0 : ℝ)..L, laplacePhi a (x m) s := by
      dsimp [A]
      rw [intervalIntegral.integral_finsetSum fun m _ ↦
        ((continuous_laplacePhi a (x m)).intervalIntegrable 0 L).const_mul (c m)]
      exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hA_int_eq, Finset.mul_sum, Finset.mul_sum]
    dsimp [A]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm0, hmL⟩ := hx_mem m hm
    have hphi := intervalIntegral_laplacePhi_eq (a := a) hm0 hmL
    calc a * (c m * ∫ s in (0 : ℝ)..L, laplacePhi a (x m) s) +
          c m * laplacePhi a (x m) 0 + c m * laplacePhi a (x m) L
        = c m * (a * (∫ s in (0 : ℝ)..L, laplacePhi a (x m) s) +
            laplacePhi a (x m) 0 + laplacePhi a (x m) L) := by ring
      _ = 2 * c m := by rw [hphi]; ring
  have hfinal_2a : (4 * (∑ m ∈ S, c m) ^ 2) / (L + 2 / a) ≤
      2 * a * ∑ m₁ ∈ S, ∑ m₂ ∈ S, c m₁ * c m₂ * Real.exp (-a * |x m₁ - x m₂|) :=
    (laplace_l2_cauchy_schwarz_lb hA_cont ha_pos hL hlin_sum_eq).trans hlower_L2
  have hconst_eq : (4 / (4 + 3 * L)) * (∑ m ∈ S, c m) ^ 2 =
      ((4 * (∑ m ∈ S, c m) ^ 2) / (L + 2 / a)) / (2 * a) := by
    have h43L : 4 + 3 * L ≠ 0 := by linarith
    dsimp [a]; rw [show L + 2 / (3 / 2 : ℝ) = (4 + 3 * L) / 3 by ring]; field_simp [h43L]
  rw [hquad_rewrite]
  change (4 / (4 + 3 * L)) * (∑ m ∈ S, c m) ^ 2 ≤ _
  rw [hconst_eq]
  exact (div_le_iff₀' (by positivity : 0 < 2 * a)).mpr hfinal_2a

end LaplaceQuadraticForm

/-! ### Coprime GCD Reduction for Squarefree Multiplicative Functions -/

section CoprimeReduction

private lemma mem_sqfreeNumbersOfPrimes_of_sqfreeMultR_ne_zero {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ} (hsupp : ∀ p, p.Prime → p ∉ P → g p = 0)
    {n : ℕ} (hn : sqfreeMultR g n ≠ 0) :
    n ∈ sqfreeNumbersOfPrimes P := by
  have hsq : Squarefree n := by
    by_contra hnsq
    exact hn (sqfreeMultR_eq_zero_of_not_squarefree g hnsq)
  refine (mem_sqfreeNumbersOfPrimes_iff hP).mpr ⟨hsq, fun p hp ↦ ?_⟩
  by_contra hpP
  have hgp : g p = 0 := hsupp p (Nat.prime_of_mem_primeFactors hp) hpP
  apply hn
  rw [sqfreeMultR_def, ite_eq_left hsq]
  exact Finset.prod_eq_zero hp hgp

private lemma sqfreeMultR_sq_div_eq {g : ℕ → ℝ} {d : ℕ} (hd : Squarefree d) :
    (sqfreeMultR g d) ^ 2 / (d : ℝ) = sqfreeMultR (fun p ↦ (g p) ^ 2 / (p : ℝ)) d := by
  rw [sqfreeMultR_def, ite_eq_left hd, sqfreeMultR_def, ite_eq_left hd]
  conv_lhs =>
    rhs
    rw [← Nat.prod_primeFactors_of_squarefree hd]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]

private lemma sqfreeMultR_nonneg_of_support {P : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p) (hsupp : ∀ p, p.Prime → p ∉ P → g p = 0) (n : ℕ) :
    0 ≤ sqfreeMultR g n := by
  refine sqfreeMultR_nonneg (fun p hp ↦ ?_) n
  by_cases hpP : p ∈ P
  · exact hg p hpP
  · rw [hsupp p hp hpP]

private lemma max_cube_inv_scale (d u v : ℕ) (hd : 0 < d) :
    ((d * u : ℕ) : ℝ) * ((d * v : ℕ) : ℝ) / (max ((d * u : ℕ) : ℝ) ((d * v : ℕ) : ℝ) ^ 3) =
      (1 / (d : ℝ)) * (((u : ℝ) * (v : ℝ)) / (max (u : ℝ) (v : ℝ) ^ 3)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_max_of_nonneg (u : ℝ) (v : ℝ) hd_pos.le]
  field_simp [hd_pos.ne']

/-- **Coprime GCD reduction** for squarefree multiplicative weights: for any finite set of
primes $P$, any $g : \mathbb{N} \to \mathbb{R}$ nonnegative on $P$ and vanishing on primes
outside $P$, and any $M \in \mathbb{N}$, factoring out $d = \gcd(m_1, m_2)$ bounds the full
quadratic form by $\prod_{p \in P} (1 + g(p)^2 / p)$ times the coprime quadratic form. -/
theorem sum_sqfreeMultR_max_cube_inv_le_prod_coprime {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p) (hsupp : ∀ p, p.Prime → p ∉ P → g p = 0) (M : ℕ) :
    ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
      sqfreeMultR g m₁ * sqfreeMultR g m₂ * ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3) ≤
      (∏ p ∈ P, (1 + (g p) ^ 2 / (p : ℝ))) *
        ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
          if Nat.Coprime m₁ m₂ then
            sqfreeMultR g m₁ * sqfreeMultR g m₂ * ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
          else 0 := by
  classical
  let term : ℕ → ℕ → ℝ := fun m₁ m₂ ↦
    sqfreeMultR g m₁ * sqfreeMultR g m₂ * ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
  let w : ℕ → ℝ := sqfreeMultR (fun p ↦ (g p) ^ 2 / (p : ℝ))
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun x ↦ sqfreeMultR g x.1 ≠ 0 ∧ sqfreeMultR g x.2 ≠ 0)
  let T : Finset (ℕ × (ℕ × ℕ)) :=
    sqfreeNumbersOfPrimes P ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)
  let phi : ℕ × ℕ → ℕ × (ℕ × ℕ) :=
    fun x ↦ (Nat.gcd x.1 x.2, (x.1 / Nat.gcd x.1 x.2, x.2 / Nat.gcd x.1 x.2))
  let F : ℕ × (ℕ × ℕ) → ℝ :=
    fun z ↦ w z.1 * (if Nat.Coprime z.2.1 z.2.2 then term z.2.1 z.2.2 else 0)
  have hlhs_eq : ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M, term m₁ m₂ =
      ∑ x ∈ S, term x.1 x.2 := by
    rw [← Finset.sum_product']
    refine (Finset.sum_filter_of_ne fun x _ hx ↦ ?_).symm
    by_contra hnot
    rw [not_and_or, not_not, not_not] at hnot
    rcases hnot with h1 | h2
    · exact hx (by dsimp [term]; rw [h1, zero_mul, zero_mul, zero_div])
    · exact hx (by dsimp [term]; rw [h2, mul_zero, zero_mul, zero_div])
  have hphi_mem : ∀ x ∈ S, phi x ∈ T := fun x hx ↦ by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨hm1_pos, hm1_M⟩, ⟨hm2_pos, hm2_M⟩⟩, hg1, _⟩
    have hm1_ne : x.1 ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1_pos).ne'
    have hm1_sq : Squarefree x.1 := by
      by_contra h
      exact hg1 (sqfreeMultR_eq_zero_of_not_squarefree g h)
    have hm1_mem : x.1 ∈ sqfreeNumbersOfPrimes P :=
      mem_sqfreeNumbersOfPrimes_of_sqfreeMultR_ne_zero hP hsupp hg1
    have hm1_supp := ((mem_sqfreeNumbersOfPrimes_iff hP).mp hm1_mem).2
    let d : ℕ := Nat.gcd x.1 x.2
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left x.2 hm1_pos
    have hd_dvd1 : d ∣ x.1 := Nat.gcd_dvd_left x.1 x.2
    have hd_dvd2 : d ∣ x.2 := Nat.gcd_dvd_right x.1 x.2
    have hd_sq : Squarefree d := hm1_sq.squarefree_of_dvd hd_dvd1
    have hd_mem : d ∈ sqfreeNumbersOfPrimes P := by
      refine (mem_sqfreeNumbersOfPrimes_iff hP).mpr ⟨hd_sq, fun p hp ↦ ?_⟩
      exact hm1_supp p (Nat.primeFactors_mono hd_dvd1 hm1_ne hp)
    have hu_pos : 1 ≤ x.1 / d := Nat.div_pos (Nat.le_of_dvd hm1_pos hd_dvd1) hd_pos
    have hu_M : x.1 / d ≤ M := (Nat.div_le_self x.1 d).trans hm1_M
    have hv_pos : 1 ≤ x.2 / d := Nat.div_pos (Nat.le_of_dvd hm2_pos hd_dvd2) hd_pos
    have hv_M : x.2 / d ≤ M := (Nat.div_le_self x.2 d).trans hm2_M
    exact Finset.mem_product.mpr ⟨hd_mem,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_M⟩,
        Finset.mem_Icc.mpr ⟨hv_pos, hv_M⟩⟩⟩
  have hphi_inj : Set.InjOn phi (S : Set (ℕ × ℕ)) := fun x _ y _ hxy ↦ by
    have hd1 : Nat.gcd x.1 x.2 ∣ x.1 := Nat.gcd_dvd_left x.1 x.2
    have hd2 : Nat.gcd x.1 x.2 ∣ x.2 := Nat.gcd_dvd_right x.1 x.2
    have he1 : Nat.gcd y.1 y.2 ∣ y.1 := Nat.gcd_dvd_left y.1 y.2
    have he2 : Nat.gcd y.1 y.2 ∣ y.2 := Nat.gcd_dvd_right y.1 y.2
    have hgcd : Nat.gcd x.1 x.2 = Nat.gcd y.1 y.2 := congrArg Prod.fst hxy
    have hq1 : x.1 / Nat.gcd x.1 x.2 = y.1 / Nat.gcd y.1 y.2 := congrArg (fun z ↦ z.2.1) hxy
    have hq2 : x.2 / Nat.gcd x.1 x.2 = y.2 / Nat.gcd y.1 y.2 := congrArg (fun z ↦ z.2.2) hxy
    ext
    · rw [← Nat.mul_div_cancel' hd1, hq1, hgcd, Nat.mul_div_cancel' he1]
    · rw [← Nat.mul_div_cancel' hd2, hq2, hgcd, Nat.mul_div_cancel' he2]
  have hphi_val : ∀ x ∈ S, term x.1 x.2 = F (phi x) := fun x hx ↦ by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨hm1_pos, _⟩, _⟩, hg1, hg2⟩
    have hm1_sq : Squarefree x.1 := by
      by_contra h
      exact hg1 (sqfreeMultR_eq_zero_of_not_squarefree g h)
    have hm2_sq : Squarefree x.2 := by
      by_contra h
      exact hg2 (sqfreeMultR_eq_zero_of_not_squarefree g h)
    let d : ℕ := Nat.gcd x.1 x.2
    let u : ℕ := x.1 / d
    let v : ℕ := x.2 / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left x.2 hm1_pos
    have hx1_eq : x.1 = d * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 x.2)).symm
    have hx2_eq : x.2 = d * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x.1 x.2)).symm
    have hcop_uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcop_du : Nat.Coprime d u := Nat.coprime_of_squarefree_mul (hx1_eq ▸ hm1_sq)
    have hcop_dv : Nat.Coprime d v := Nat.coprime_of_squarefree_mul (hx2_eq ▸ hm2_sq)
    have hd_sq : Squarefree d := hm1_sq.squarefree_of_dvd (Nat.gcd_dvd_left x.1 x.2)
    have hmult1 : sqfreeMultR g x.1 = sqfreeMultR g d * sqfreeMultR g u := by
      rw [hx1_eq, sqfreeMultR_mul_of_coprime g hcop_du]
    have hmult2 : sqfreeMultR g x.2 = sqfreeMultR g d * sqfreeMultR g v := by
      rw [hx2_eq, sqfreeMultR_mul_of_coprime g hcop_dv]
    have hscale : ((x.1 : ℝ) * (x.2 : ℝ)) / ((max x.1 x.2 : ℝ) ^ 3) =
        (1 / (d : ℝ)) * (((u : ℝ) * (v : ℝ)) / ((max u v : ℝ) ^ 3)) := by
      conv_lhs => rw [hx1_eq, hx2_eq]
      exact max_cube_inv_scale d u v hd_pos
    have hw_eq : w d = (sqfreeMultR g d) ^ 2 / (d : ℝ) := (sqfreeMultR_sq_div_eq hd_sq).symm
    dsimp [F, phi, term]
    rw [ite_eq_left hcop_uv, hw_eq]
    calc sqfreeMultR g x.1 * sqfreeMultR g x.2 * ((x.1 : ℝ) * (x.2 : ℝ)) / ((max x.1 x.2 : ℝ) ^ 3)
        = (sqfreeMultR g x.1 * sqfreeMultR g x.2) *
            (((x.1 : ℝ) * (x.2 : ℝ)) / ((max x.1 x.2 : ℝ) ^ 3)) := by ring
      _ = (sqfreeMultR g d * sqfreeMultR g u * (sqfreeMultR g d * sqfreeMultR g v)) *
            ((1 / (d : ℝ)) * (((u : ℝ) * (v : ℝ)) / ((max u v : ℝ) ^ 3))) := by
            rw [hmult1, hmult2, hscale]
      _ = (sqfreeMultR g d) ^ 2 / (d : ℝ) *
            (sqfreeMultR g u * sqfreeMultR g v * ((u : ℝ) * (v : ℝ)) / ((max u v : ℝ) ^ 3)) := by
            ring
  have hF_nn : ∀ z ∈ T, 0 ≤ F z := fun z _ ↦ by
    dsimp [F]
    have hw_nn : 0 ≤ w z.1 :=
      sqfreeMultR_nonneg (fun p _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) z.1
    refine mul_nonneg hw_nn ?_
    split_ifs
    · refine div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (by positivity)) (by positivity)
      · exact sqfreeMultR_nonneg_of_support hg hsupp z.2.1
      · exact sqfreeMultR_nonneg_of_support hg hsupp z.2.2
    · exact le_rfl
  have hrhs_eq : ∑ z ∈ T, F z =
      (∏ p ∈ P, (1 + (g p) ^ 2 / (p : ℝ))) *
        ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
          if Nat.Coprime m₁ m₂ then term m₁ m₂ else 0 := by
    dsimp only [T, F]
    rw [Finset.sum_product]
    dsimp only
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul (sqfreeNumbersOfPrimes P) w
        (∑ y ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
          if Nat.Coprime y.1 y.2 then term y.1 y.2 else 0),
      sum_sqfreeNumbersOfPrimes_sqfreeMultR hP (fun p ↦ (g p) ^ 2 / (p : ℝ)),
      Finset.sum_product]
  calc ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M, term m₁ m₂
      = ∑ x ∈ S, term x.1 x.2 := hlhs_eq
    _ = ∑ x ∈ S, F (phi x) := Finset.sum_congr rfl hphi_val
    _ = ∑ z ∈ S.image phi, F z := (Finset.sum_image (fun x hx y hy ↦ hphi_inj hx hy)).symm
    _ ≤ ∑ z ∈ T, F z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hphi_mem)
          fun z hz _ ↦ hF_nn z hz
    _ = (∏ p ∈ P, (1 + (g p) ^ 2 / (p : ℝ))) *
          ∑ m₁ ∈ Finset.Icc 1 M, ∑ m₂ ∈ Finset.Icc 1 M,
            if Nat.Coprime m₁ m₂ then term m₁ m₂ else 0 := hrhs_eq

/-- Strict positivity of the finite Euler product $\prod_{p \in P} (1 + g(p)^2 / p)$ over any
finite set of primes $P$. -/
theorem prod_one_add_sq_div_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (g : ℕ → ℝ) :
    0 < ∏ p ∈ P, (1 + (g p) ^ 2 / (p : ℝ)) := by
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp).pos
  exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg _) hp_pos.le)

/-- **Combined coprime quadratic lower bound** for squarefree multiplicative weights: for any
$z \ge 1$, any finite set of primes $P$, and any $g : \mathbb{N} \to \mathbb{R}$ nonnegative on
$P$ and vanishing on primes outside $P$,
$$\frac{4}{4 + 3 \log z} \Bigl(\prod_{p \in P} \bigl(1 + \frac{g(p)^2}{p}\bigr)\Bigr)^{-1}
  \Bigl(\sum_{1 \le m \le z} \frac{f_g(m)}{\sqrt{m}}\Bigr)^2 \le
  \sum_{\substack{1 \le m_1, m_2 \le z \\ (m_1, m_2) = 1}}
    \frac{f_g(m_1)\, f_g(m_2)\, m_1 m_2}{\max(m_1, m_2)^3}.$$ -/
theorem sum_coprime_sqfreeMultR_max_cube_inv_ge {z : ℝ} (hz : 1 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p)
    (hsupp : ∀ p, p.Prime → p ∉ P → g p = 0) :
    (4 / (4 + 3 * Real.log z)) * (∏ p ∈ P, (1 + (g p) ^ 2 / (p : ℝ)))⁻¹ *
        (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, sqfreeMultR g m / Real.sqrt (m : ℝ)) ^ 2 ≤
      ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
        if Nat.Coprime m₁ m₂ then
          sqfreeMultR g m₁ * sqfreeMultR g m₂ * ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
        else 0 := by
  have hprod_pos : 0 < ∏ p ∈ P, (1 + (g p) ^ 2 / (p : ℝ)) := prod_one_add_sq_div_pos hP g
  have hquad := sum_max_cube_inv_ge_of_nonneg hz
    (fun m _ ↦ sqfreeMultR_nonneg_of_support hg hsupp m)
  have hred := sum_sqfreeMultR_max_cube_inv_le_prod_coprime hP hg hsupp ⌊z⌋₊
  have hcomb : (4 / (4 + 3 * Real.log z)) *
      (∑ m ∈ Finset.Icc 1 ⌊z⌋₊, sqfreeMultR g m / Real.sqrt (m : ℝ)) ^ 2 ≤
      (∏ p ∈ P, (1 + (g p) ^ 2 / (p : ℝ))) *
        ∑ m₁ ∈ Finset.Icc 1 ⌊z⌋₊, ∑ m₂ ∈ Finset.Icc 1 ⌊z⌋₊,
          if Nat.Coprime m₁ m₂ then
            sqfreeMultR g m₁ * sqfreeMultR g m₂ * ((m₁ : ℝ) * (m₂ : ℝ)) / ((max m₁ m₂ : ℝ) ^ 3)
          else 0 := hquad.trans hred
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hprod_pos.le)
  rw [inv_mul_cancel_left₀ hprod_pos.ne'] at hmul
  refine le_trans (le_of_eq ?_) hmul
  ring

end CoprimeReduction

end Papers.arxiv_2303_06739
