module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "On Some Series Involving
   Harmonic and Skew-Harmonic Numbers", arXiv:2304.11614, https://arxiv.org/abs/2304.11614, DOI:
   https://doi.org/10.7153/jca-2023-22-03. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11614.Defs

import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
import PaperLib.NumberTheory.MultipleZeta.Trilogarithm
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Harmonic Series Weighted by the $\zeta(2)$ Tail

This module formalizes Section 2.1 (Lemmas 1 and 2, and Theorem 2.1) of `arXiv:2304.11614v1`:
- `integral_arctanh_mul_log_one_sub_sq_div` (Lemma 1):
  $\int_0^1 \frac{\mathrm{arctanh}(x)\log(1 - x^2)}{x}\,dx = -\frac{7}{8}\zeta(3)$.
- `integral_log_one_sub_sq_div` (Lemma 2):
  $\int_0^1 \frac{\log(1 - x^2)}{x}\,dx = -\frac{\pi^2}{12}$.
- `hasSum_harmonic_two_mul_zeta_two_tail` and `tsum_harmonic_two_mul_zeta_two_tail` (Theorem 2.1):
  $\sum_{n=1}^\infty H_{2n}\left(\zeta(2) - H_n^{(2)} - \frac{1}{n}\right) =
  \log 2 - \frac{7}{8}\zeta(3) - 1$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_11614

open Filter Topology Set MeasureTheory Harmonic MultipleZeta

/-! ### Auxiliary Logarithmic Integrals on $[0, 1]$ -/

private lemma intervalIntegrable_log_one_add_sq_div :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + x) ^ 2 / x) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [MultipleZeta.integral_log_one_add_sq_div_self]
  have hz3 : 0 < (riemannZeta 3).re := by
    simpa using Harmonic.riemannZeta_nat_re_pos (n := 3) (by omega)
  linarith

private lemma intervalIntegrable_log_one_sub_sq_div_self :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x) ^ 2 / x) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [MultipleZeta.integral_log_one_sub_sq_div_self]
  have hz3 : 0 < (riemannZeta 3).re := by
    simpa using Harmonic.riemannZeta_nat_re_pos (n := 3) (by omega)
  linarith

/-- Closed-form evaluation of the inverse hyperbolic tangent logarithmic integral
$\int_0^1 \frac{\mathrm{arctanh}(x)\log(1 - x^2)}{x}\,dx = -\frac{7}{8}\mathrm{Re}\,\zeta(3)$. -/
theorem integral_arctanh_mul_log_one_sub_sq_div :
    ∫ x in (0 : ℝ)..1, Real.artanh x * Real.log (1 - x ^ 2) / x =
      -(7 / 8) * (riemannZeta 3).re := by
  have heq : EqOn (fun x : ℝ ↦ Real.artanh x * Real.log (1 - x ^ 2) / x)
      (fun x : ℝ ↦ (1 / 2) * (Real.log (1 + x) ^ 2 / x - Real.log (1 - x) ^ 2 / x))
      (Ioo 0 1) := fun x hx ↦ by
    dsimp only
    have htwo := two_mul_artanh_mul_log_one_sub_sq (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)
    have hprod : Real.artanh x * Real.log (1 - x ^ 2) =
        (Real.log (1 + x) ^ 2 - Real.log (1 - x) ^ 2) / 2 := by linarith
    rw [hprod]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one heq,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_log_one_add_sq_div
      intervalIntegrable_log_one_sub_sq_div_self,
    MultipleZeta.integral_log_one_add_sq_div_self,
    MultipleZeta.integral_log_one_sub_sq_div_self]
  ring

private lemma image_sq_Ioo_zero_one : (fun x : ℝ ↦ x ^ 2) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  ext u
  simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hx⟩ ↦ ⟨hx ▸ sq_pos_of_pos hx0, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
    ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, by simpa using Real.sqrt_lt_sqrt hu0.le hu1⟩,
      Real.sq_sqrt hu0.le⟩⟩

/-- Closed-form evaluation of the quadratic logarithmic integral
$\int_0^1 \frac{\log(1 - x^2)}{x}\,dx = -\frac{\pi^2}{12}$. -/
theorem integral_log_one_sub_sq_div :
    ∫ x in (0 : ℝ)..1, Real.log (1 - x ^ 2) / x = -(Real.pi ^ 2 / 12) := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ ↦ y ^ 2) (2 * x) (Ioo 0 1) x := fun x _ ↦
    ((hasDerivAt_pow 2 x).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ ↦ x ^ 2) (Ioo (0 : ℝ) 1) := fun _ hx _ hy _ ↦ by
    nlinarith [hx.1, hy.1]
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u : ℝ ↦ -Real.log (1 - u) / u)
  rw [image_sq_Ioo_zero_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    MultipleZeta.intervalIntegral_neg_log_one_sub_div zero_le_one le_rfl,
    MultipleZeta.polylog_two_one] at hsub
  have hlhs : (∫ x in Ioo (0 : ℝ) 1, |2 * x| • (-Real.log (1 - x ^ 2) / x ^ 2)) =
      -2 * ∫ x in (0 : ℝ)..1, Real.log (1 - x ^ 2) / x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp only [smul_eq_mul, abs_of_pos (show (0 : ℝ) < 2 * x by linarith [hx.1])]
    field_simp [hx.1.ne']
  linarith

/-! ### Generating Series for the $\zeta(2)$ Tail -/

private lemma genHarmonic_succ_two (M : ℕ) :
    genHarmonic (M + 1 + 1) 2 = genHarmonic (M + 1) 2 + 1 / ((M : ℝ) + 2) ^ 2 := by
  rw [Harmonic.genHarmonic_succ (M + 1) 2]
  have hc : ((M + 1 + 1 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; ring
  rw [hc, Real.rpow_neg (by positivity), Real.rpow_two, one_div]

private lemma tendsto_one_div_nat_add_const (c : ℝ) :
    Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + c)) atTop (𝓝 0) := by
  have hc : Tendsto (fun N : ℕ ↦ (N : ℝ) + c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hc

private lemma tendsto_mul_zeta_two_sub_genHarmonic :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * ((riemannZeta 2).re - genHarmonic (N + 1) 2))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun N : ℕ ↦ ((N : ℝ) + 1) / ((N : ℝ) + 2))
      (h := fun _ : ℕ ↦ (1 : ℝ)) ?_ tendsto_const_nhds (fun N ↦ ?_) (fun N ↦ ?_)
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_nat_add_const 2)
    rw [sub_zero] at h
    refine h.congr fun N ↦ ?_
    have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hN2]
    ring
  · have htail2 : (∑' k : ℕ, 1 / ((k : ℝ) + ((N + 1 : ℕ) : ℝ) + 1) ^ 2) =
        (riemannZeta 2).re - genHarmonic (N + 1) 2 := by
      simpa using Harmonic.tsum_one_div_nat_add_pow (n := 2) le_rfl (N + 1)
    have htele := Real.tsum_one_div_nat_add_mul_sub_one (M := N + 3) (by omega)
    rw [show N + 3 - 1 = N + 2 by omega] at htele
    have hle : 1 / ((N : ℝ) + 2) ≤ (riemannZeta 2).re - genHarmonic (N + 1) 2 := by
      rw [← htail2, show ((N : ℝ) + 2) = ((N + 2 : ℕ) : ℝ) by push_cast; ring, ← htele]
      refine ((Real.summable_one_div_nat_add_mul_sub_one (M := N + 3) (by omega)).tsum_le_tsum
        (fun k ↦ ?_) (Harmonic.hasSum_one_div_nat_add_pow (n := 2) le_rfl (N + 1)).summable)
      rw [show k + (N + 3) - 1 = k + (N + 2) by omega]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hc1 : ((k + (N + 3) : ℕ) : ℝ) = (k : ℝ) + (N : ℝ) + 3 := by push_cast; ring
      have hc2 : ((k + (N + 2) : ℕ) : ℝ) = (k : ℝ) + (N : ℝ) + 2 := by push_cast; ring
      have hc3 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hc1, hc2, hc3]
      nlinarith
    calc
      ((N : ℝ) + 1) / ((N : ℝ) + 2) = ((N : ℝ) + 1) * (1 / ((N : ℝ) + 2)) := by ring
      _ ≤ ((N : ℝ) + 1) * ((riemannZeta 2).re - genHarmonic (N + 1) 2) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
  · have hle := Harmonic.riemannZeta_two_re_le_genHarmonic_add_inv (n := N + 1) (by omega)
    rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring] at hle
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    calc
      ((N : ℝ) + 1) * ((riemannZeta 2).re - genHarmonic (N + 1) 2)
          ≤ ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp [hN1]

private lemma zeta_two_tail_nonneg (n : ℕ) :
    0 ≤ 1 / ((n : ℝ) + 1) + genHarmonic (n + 1) 2 - (riemannZeta 2).re := by
  have h := Harmonic.riemannZeta_two_re_le_genHarmonic_add_inv (n := n + 1) (by omega)
  rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at h
  linarith

private lemma hasSum_inv_add_genHarmonic_sub_zeta_two :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) + genHarmonic (n + 1) 2 - (riemannZeta 2).re)
      ((riemannZeta 2).re - 1) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg zeta_two_tail_nonneg _).mpr ?_
  have htele : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1),
        (1 / ((n : ℝ) + 1) + genHarmonic (n + 1) 2 - (riemannZeta 2).re)) =
      (1 - 1 / ((N : ℝ) + 2)) -
        ((N : ℝ) + 2) * ((riemannZeta 2).re - genHarmonic (N + 2) 2) +
        ((riemannZeta 2).re - 1) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_add]
      rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, genHarmonic_succ_two 0,
        Harmonic.genHarmonic_one_left]
      norm_num
      ring
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show M + 1 + 2 = M + 1 + 1 + 1 by omega,
        genHarmonic_succ_two (M + 1)]
      have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
      have hM3 : (M : ℝ) + 3 ≠ 0 := by positivity
      push_cast
      field_simp [hM2, hM3]
      ring
  suffices hshift : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
      (1 / ((n : ℝ) + 1) + genHarmonic (n + 1) 2 - (riemannZeta 2).re))
      atTop (𝓝 ((riemannZeta 2).re - 1)) from
    (tendsto_add_atTop_iff_nat 1).mp hshift
  simp_rw [htele]
  have hm : Tendsto
      (fun N : ℕ ↦ ((N : ℝ) + 2) * ((riemannZeta 2).re - genHarmonic (N + 2) 2))
      atTop (𝓝 1) := by
    refine (tendsto_mul_zeta_two_sub_genHarmonic.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
    ring_nf
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_nat_add_const 2)).sub hm).add
    (tendsto_const_nhds (x := (riemannZeta 2).re - 1))

private lemma hasSum_zeta_two_sub_genHarmonic_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ ↦ ((riemannZeta 2).re - genHarmonic (n + 1) 2) * u ^ (n + 1))
      ((u * (riemannZeta 2).re - polylog 2 u) / (1 - u)) := by
  have h1u : 1 - u ≠ 0 := by linarith
  have habs : |u| < 1 := abs_lt.mpr ⟨by linarith, hu1⟩
  suffices hmul : HasSum
      (fun n : ℕ ↦ (1 - u) * (((riemannZeta 2).re - genHarmonic (n + 1) 2) * u ^ (n + 1)))
      (u * (riemannZeta 2).re - polylog 2 u) by
    exact (hmul.div_const (1 - u)).congr_fun fun n ↦ by field_simp [h1u]
  refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr ?_
  · refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hu0 hu1).mul_left
      (|1 - u| * (riemannZeta 2).re)) fun n ↦ ?_
    have hlt : genHarmonic (n + 1) 2 < (riemannZeta 2).re := by
      simpa using Harmonic.genHarmonic_lt_riemannZeta_re (p := 2) le_rfl (n + 1)
    have hnn := Harmonic.genHarmonic_nonneg (n + 1) 2
    have hdiff_nn : 0 ≤ (riemannZeta 2).re - genHarmonic (n + 1) 2 := by linarith
    rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hdiff_nn, abs_pow,
      abs_of_nonneg hu0]
    have hpow : u ^ (n + 1) ≤ u ^ n := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hu1.le (pow_nonneg hu0 n)
    calc
      |1 - u| * (((riemannZeta 2).re - genHarmonic (n + 1) 2) * u ^ (n + 1))
          ≤ |1 - u| * ((riemannZeta 2).re * u ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith) hpow (pow_nonneg hu0 _) (by linarith)) (abs_nonneg _)
      _ = |1 - u| * (riemannZeta 2).re * u ^ n := by ring
  · have htele : ∀ N : ℕ,
        (∑ n ∈ Finset.range (N + 1),
          (1 - u) * (((riemannZeta 2).re - genHarmonic (n + 1) 2) * u ^ (n + 1))) =
        u * (riemannZeta 2).re -
          (∑ k ∈ Finset.range (N + 2), u ^ (k + 1) / ((k : ℝ) + 1) ^ 2) -
          ((riemannZeta 2).re - genHarmonic (N + 2) 2) * u ^ (N + 2) := by
      intro N
      induction N with
      | zero =>
        rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
          show (2 : ℕ) = 0 + 1 + 1 from rfl, genHarmonic_succ_two 0,
          Harmonic.genHarmonic_one_left]
        norm_num
        ring
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (M + 2),
          show M + 1 + 2 = M + 1 + 1 + 1 by omega, genHarmonic_succ_two (M + 1)]
        push_cast
        ring
    suffices hshift : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        (1 - u) * (((riemannZeta 2).re - genHarmonic (n + 1) 2) * u ^ (n + 1)))
        atTop (𝓝 (u * (riemannZeta 2).re - polylog 2 u)) from
      (tendsto_add_atTop_iff_nat 1).mp hshift
    simp_rw [htele]
    have hpoly : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 2), u ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
        atTop (𝓝 (polylog 2 u)) :=
      (MultipleZeta.hasSum_polylog 2 habs).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    have hrem : Tendsto (fun N : ℕ ↦ ((riemannZeta 2).re - genHarmonic (N + 2) 2) * u ^ (N + 2))
        atTop (𝓝 0) := by
      have hg : Tendsto (fun N : ℕ ↦ genHarmonic (N + 2) 2) atTop (𝓝 (riemannZeta 2).re) := by
        simpa [Function.comp_def] using
          (Harmonic.tendsto_genHarmonic_natCast_atTop (n := 2) le_rfl).comp
            (tendsto_add_atTop_nat 2)
      have hd : Tendsto (fun N : ℕ ↦ (riemannZeta 2).re - genHarmonic (N + 2) 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (riemannZeta 2).re)).sub hg
      simpa using hd.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).comp (tendsto_add_atTop_nat 2))
    simpa using (tendsto_const_nhds.sub hpoly).sub hrem

private lemma hasSum_euler_integrand_zeta_two_tail {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (1 - x ^ (2 * (n + 1))) / (1 - x) *
        (1 / ((n : ℝ) + 1) + genHarmonic (n + 1) 2 - (riemannZeta 2).re))
      (-((1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
        Real.log (1 - x ^ 2)) / (1 - x))) := by
  have hx2_1 : x ^ 2 < 1 := by nlinarith
  have h1x : 1 - x ≠ 0 := by linarith
  have h1x2 : 1 - x ^ 2 ≠ 0 := by linarith
  have hs1 := hasSum_inv_add_genHarmonic_sub_zeta_two
  have hs2 := hasSum_zeta_two_sub_genHarmonic_mul_pow (sq_nonneg x) hx2_1
  have hs3 : HasSum (fun n : ℕ ↦ (x ^ 2) ^ (n + 1) / ((n : ℝ) + 1))
      (-Real.log (1 - x ^ 2)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by nlinarith, hx2_1⟩)
  refine ((((hs1.add hs2).sub hs3).div_const (1 - x)).congr_fun fun n ↦ ?_).trans_eq
    (congrArg 𝓝 ?_)
  · rw [pow_mul]
    ring
  · field_simp [h1x, h1x2]
    ring

/-! ### Antiderivative and Boundary Limits for $S_1$ -/

private noncomputable def zetaTwoTailAux (t : ℝ) : ℝ :=
  Real.artanh t / 2 * (polylog 2 (t ^ 2) - (riemannZeta 2).re) +
    (polylog 2 (t ^ 2) - t * (riemannZeta 2).re - 2 * (1 - t) * Real.log (1 - t)) /
      (2 * (1 - t))

private lemma continuousAt_polylog_two_sq {x : ℝ} (hx : |x| < 1) :
    ContinuousAt (fun y : ℝ ↦ polylog 2 (y ^ 2)) x := by
  have hx2 : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
  exact ContinuousAt.comp (f := fun y : ℝ ↦ y ^ 2)
    ((MultipleZeta.continuousOn_polylog_of_two_le le_rfl).continuousAt
      (Icc_mem_nhds (by nlinarith [sq_nonneg x]) (by linarith)))
    ((continuous_pow 2).continuousAt (x := x))

private lemma continuousOn_zetaTwoTailAux {t : ℝ} (ht1 : t < 1) :
    ContinuousOn zetaTwoTailAux (Icc 0 t) := by
  intro x hx
  have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
  have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx1⟩
  have hc_atanh : ContinuousAt Real.artanh x := Real.continuousAt_artanh (abs_lt.mp habs)
  have hc_poly := continuousAt_polylog_two_sq habs
  have hc_log : ContinuousAt (fun y : ℝ ↦ Real.log (1 - y)) x :=
    ContinuousAt.comp (Real.continuousAt_log (by linarith))
      ((continuous_const.sub continuous_id).continuousAt (x := x))
  have hc_num : ContinuousAt
      (fun y : ℝ ↦ polylog 2 (y ^ 2) - y * (riemannZeta 2).re - 2 * (1 - y) * Real.log (1 - y))
      x :=
    (hc_poly.sub (by fun_prop)).sub
      ((by fun_prop : ContinuousAt (fun y ↦ 2 * (1 - y)) x).mul hc_log)
  exact (((hc_atanh.div_const 2).mul (hc_poly.sub continuousAt_const)).add
    (hc_num.div (by fun_prop) (by linarith))).continuousWithinAt

private lemma zetaTwoTailAux_zero : zetaTwoTailAux 0 = 0 := by
  simp [zetaTwoTailAux, Real.artanh_zero]

private lemma hasDerivAt_zetaTwoTailAux {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt zetaTwoTailAux
      ((1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
          Real.log (1 - x ^ 2)) / (1 - x) -
        Real.log (1 - x ^ 2) / x -
        Real.artanh x * Real.log (1 - x ^ 2) / x) x := by
  have habs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
  have hx2_abs : |x ^ 2| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have h1x : 1 - x ≠ 0 := by linarith
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hd_atanh : HasDerivAt (fun y : ℝ ↦ Real.artanh y / 2) (1 / (2 * (1 - x ^ 2))) x :=
    ((Real.hasDerivAt_artanh (abs_lt.mp habs)).div_const 2).congr_deriv
      (by field_simp [h1x2])
  have hd_poly : HasDerivAt (fun y : ℝ ↦ polylog 2 (y ^ 2))
      (-2 * Real.log (1 - x ^ 2) / x) x :=
    (HasDerivAt.comp (h := fun y : ℝ ↦ y ^ 2) x
      (MultipleZeta.hasDerivAt_polylog_two hx2_ne hx2_abs) (hasDerivAt_pow 2 x)).congr_deriv
      (by field_simp [hx0.ne']; ring)
  have hd_part1 := hd_atanh.mul (hd_poly.sub_const (riemannZeta 2).re)
  have hd_quot : HasDerivAt
      (fun y : ℝ ↦ (polylog 2 (y ^ 2) - y * (riemannZeta 2).re) / (2 * (1 - y)))
      (((-2 * Real.log (1 - x ^ 2) / x - (riemannZeta 2).re) * (2 * (1 - x)) -
        (polylog 2 (x ^ 2) - x * (riemannZeta 2).re) * (-2)) / (2 * (1 - x)) ^ 2) x := by
    have hid : HasDerivAt (fun y : ℝ ↦ y * (riemannZeta 2).re) (riemannZeta 2).re x := by
      simpa using (hasDerivAt_id x).mul_const (riemannZeta 2).re
    have hd_den : HasDerivAt (fun y : ℝ ↦ 2 * (1 - y)) (-2) x :=
      (((hasDerivAt_id' x).const_sub 1).const_mul 2).congr_deriv (by ring)
    exact (hd_poly.fun_sub hid).div hd_den (by positivity)
  have hd_log : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y)) (1 / (1 - x)) x :=
    ((((hasDerivAt_id' x).const_sub 1).log h1x).fun_neg).congr_deriv (by field_simp [h1x])
  have heq : zetaTwoTailAux =ᶠ[𝓝 x] fun y : ℝ ↦
      Real.artanh y / 2 * (polylog 2 (y ^ 2) - (riemannZeta 2).re) +
        ((polylog 2 (y ^ 2) - y * (riemannZeta 2).re) / (2 * (1 - y)) + (-Real.log (1 - y))) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
    have h1y : 1 - y ≠ 0 := by linarith [hy.2]
    dsimp only [zetaTwoTailAux]
    field_simp [h1y]
    ring
  refine ((hd_part1.fun_add (hd_quot.fun_add hd_log)).congr_of_eventuallyEq heq).congr_deriv ?_
  have h1px : 1 + x ≠ 0 := by linarith
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  field_simp [hx0.ne', h1x, h1px]
  ring

private lemma tendsto_one_sub_mul_log_nhdsLT_one :
    Tendsto (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt (fun u : ℝ ↦ u * Real.log u) 0 := Real.continuous_mul_log.continuousAt
  rw [ContinuousAt, zero_mul] at hc
  have h0 : ContinuousAt (fun t : ℝ ↦ 1 - t) 1 := by fun_prop
  rw [ContinuousAt, sub_self] at h0
  exact hc.comp (h0.mono_left nhdsWithin_le_nhds)

private lemma tendsto_artanh_mul_polylog_sub_zeta_two :
    Tendsto (fun t : ℝ ↦ Real.artanh t / 2 * (polylog 2 (t ^ 2) - (riemannZeta 2).re))
      (𝓝[<] 1) (𝓝 0) := by
  have hm2 : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - t) * Real.log (Real.sqrt (1 - t)))
      (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ ↦ u * Real.log u) 0 := Real.continuous_mul_log.continuousAt
    rw [ContinuousAt, zero_mul] at hc
    have h0 : ContinuousAt (fun t : ℝ ↦ Real.sqrt (1 - t)) 1 := by fun_prop
    rw [ContinuousAt, sub_self, Real.sqrt_zero] at h0
    exact hc.comp (h0.mono_left nhdsWithin_le_nhds)
  have hm_sq : Tendsto (fun t : ℝ ↦ (1 - t) * (Real.log (1 - t)) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have hmul4 : Tendsto
        (fun t : ℝ ↦ 4 * ((Real.sqrt (1 - t) * Real.log (Real.sqrt (1 - t))) *
          (Real.sqrt (1 - t) * Real.log (Real.sqrt (1 - t))))) (𝓝[<] 1) (𝓝 0) := by
      simpa using (hm2.mul hm2).const_mul 4
    refine hmul4.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    calc
      4 * ((Real.sqrt (1 - t) * Real.log (Real.sqrt (1 - t))) *
          (Real.sqrt (1 - t) * Real.log (Real.sqrt (1 - t))))
          = 4 * ((Real.sqrt (1 - t) * Real.sqrt (1 - t)) *
              (Real.log (Real.sqrt (1 - t))) ^ 2) := by ring
      _ = (1 - t) * (Real.log (1 - t)) ^ 2 := by
        rw [Real.mul_self_sqrt h1t.le, Real.log_sqrt h1t.le]
        ring
  have hdom : Tendsto (fun t : ℝ ↦
      2 * (1 - t) - 3 * ((1 - t) * Real.log (1 - t)) +
        (1 - t) * (Real.log (1 - t)) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 2 * (1 - t)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ 2 * (1 - t)) 1 := by fun_prop
      rw [ContinuousAt, sub_self, mul_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    simpa using ((h1.sub (tendsto_one_sub_mul_log_nhdsLT_one.const_mul 3)).add hm_sq)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : t < 1 := ht.2
  have habs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht1⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1pt : 0 < 1 + t := by linarith
  have href := MultipleZeta.polylog_two_add_polylog_two_one_sub
    (show 0 < t ^ 2 by positivity) (show t ^ 2 < 1 by nlinarith)
  rw [← Harmonic.riemannZeta_two_re] at href
  have hdiff : polylog 2 (t ^ 2) - (riemannZeta 2).re =
      -(polylog 2 (1 - t ^ 2) + Real.log (t ^ 2) * Real.log (1 - t ^ 2)) := by linarith
  have hatanh_le : |Real.artanh t / 2| ≤ (1 - Real.log (1 - t)) / 4 := by
    rw [abs_of_nonneg (by positivity [Real.artanh_nonneg ht0.le]), artanh_eq_sub_log habs]
    linarith [Real.log_le_sub_one_of_pos h1pt]
  have hpoly_le : |polylog 2 (1 - t ^ 2)| ≤ 4 * (1 - t) := by
    have hu0 : 0 ≤ 1 - t ^ 2 := by nlinarith
    have hp_ub := MultipleZeta.polylog_two_sub_sum_Icc_le hu0 (by nlinarith) (n := 1) le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, one_pow,
      div_one] at hp_ub
    rw [show (1 - t ^ 2) ^ (1 + 1) = (1 - t ^ 2) ^ 2 from rfl] at hp_ub
    rw [abs_of_nonneg (MultipleZeta.polylog_nonneg 2 hu0)]
    nlinarith
  have hlog_t2 : |Real.log (t ^ 2)| ≤ 4 * (1 - t) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
    rw [Real.log_inv] at hinv
    have hinv_ub : t⁻¹ - 1 ≤ 2 * (1 - t) := by
      rw [show t⁻¹ - 1 = (1 - t) / t by field_simp [ht0.ne'], div_le_iff₀ ht0]
      nlinarith [ht.1]
    rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by nlinarith))]
    linarith [show Real.log (t ^ 2) = 2 * Real.log t by simp]
  have hlog_1t2 : |Real.log (1 - t ^ 2)| ≤ 1 - Real.log (1 - t) := by
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.log_mul h1t.ne' h1pt.ne']
    have hl1 : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t.le (by linarith)
    have hl2 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    calc
      |Real.log (1 - t) + Real.log (1 + t)|
          ≤ |Real.log (1 - t)| + |Real.log (1 + t)| := abs_add_le _ _
      _ = -Real.log (1 - t) + Real.log (1 + t) := by rw [abs_of_nonpos hl1, abs_of_nonneg hl2]
      _ ≤ 1 - Real.log (1 - t) := by linarith [Real.log_le_sub_one_of_pos h1pt]
  rw [Real.norm_eq_abs, hdiff, abs_mul, abs_neg]
  have hsum_le : |polylog 2 (1 - t ^ 2) + Real.log (t ^ 2) * Real.log (1 - t ^ 2)| ≤
      4 * (1 - t) + 4 * (1 - t) * (1 - Real.log (1 - t)) := by
    calc
      |polylog 2 (1 - t ^ 2) + Real.log (t ^ 2) * Real.log (1 - t ^ 2)|
          ≤ |polylog 2 (1 - t ^ 2)| + |Real.log (t ^ 2)| * |Real.log (1 - t ^ 2)| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      _ ≤ 4 * (1 - t) + (4 * (1 - t)) * (1 - Real.log (1 - t)) := by gcongr
  calc
    |Real.artanh t / 2| * |polylog 2 (1 - t ^ 2) + Real.log (t ^ 2) * Real.log (1 - t ^ 2)|
        ≤ ((1 - Real.log (1 - t)) / 4) *
            (4 * (1 - t) + 4 * (1 - t) * (1 - Real.log (1 - t))) :=
      mul_le_mul hatanh_le hsum_le (abs_nonneg _)
        (by linarith [Real.log_nonpos h1t.le (by linarith)])
    _ = 2 * (1 - t) - 3 * ((1 - t) * Real.log (1 - t)) + (1 - t) * (Real.log (1 - t)) ^ 2 := by
      ring

private lemma tendsto_polylog_sub_zeta_two_log_div :
    Tendsto (fun t : ℝ ↦
        (polylog 2 (t ^ 2) - t * (riemannZeta 2).re - 2 * (1 - t) * Real.log (1 - t)) /
          (2 * (1 - t)))
      (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 12 - 1 + Real.log 2)) := by
  have hpoly_lim : Tendsto (fun t : ℝ ↦ polylog 2 (1 - t ^ 2) / (2 * (1 - t)))
      (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun t : ℝ ↦ (1 + t) / 2)
        (h := fun t : ℝ ↦ (1 + t) / 2 + (1 - t) * (1 + t) ^ 2 / 2) ?_ ?_ ?_ ?_
    · have hc : ContinuousAt (fun t : ℝ ↦ (1 + t) / 2) 1 := by fun_prop
      rw [ContinuousAt, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · have hc : ContinuousAt (fun t : ℝ ↦ (1 + t) / 2 + (1 - t) * (1 + t) ^ 2 / 2) 1 := by
        fun_prop
      rw [ContinuousAt, show ((1 : ℝ) + 1) / 2 + (1 - 1) * (1 + 1) ^ 2 / 2 = 1 by norm_num] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      rw [le_div_iff₀ (show 0 < 2 * (1 - t) by linarith [ht.2])]
      nlinarith [MultipleZeta.self_le_polylog_two (x := 1 - t ^ 2)
        (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1])]
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have hub := MultipleZeta.polylog_two_sub_sum_Icc_le (x := 1 - t ^ 2)
        (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1]) (n := 1) le_rfl
      simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, one_pow,
        div_one] at hub
      rw [show (1 - t ^ 2) ^ (1 + 1) = (1 - t ^ 2) ^ 2 from rfl] at hub
      rw [div_le_iff₀ (show 0 < 2 * (1 - t) by linarith [ht.2])]
      nlinarith
  have hslope_log : Tendsto (fun t : ℝ ↦ -Real.log t / (1 - t)) (𝓝[<] 1) (𝓝 1) := by
    have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Iio (1 : ℝ)) fun _ ht ↦ ne_of_lt ht)
    refine hs.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have ht1 : t - 1 ≠ 0 := by linarith [ht.2]
    simp only [slope_def_field, Real.log_one, sub_zero]
    field_simp [h1t, ht1]
    ring
  have hlog_1pt : Tendsto (fun t : ℝ ↦ (-Real.log t / (1 - t)) * Real.log (1 + t))
      (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ Real.log (1 + t)) 1 :=
      ContinuousAt.comp (f := fun t : ℝ ↦ 1 + t) (Real.continuousAt_log (by norm_num))
        (by fun_prop)
    rw [ContinuousAt, show (1 : ℝ) + 1 = 2 by norm_num] at h0
    simpa using hslope_log.mul (h0.mono_left nhdsWithin_le_nhds)
  have hlog_rem : Tendsto (fun t : ℝ ↦ (Real.log t / (1 - t) + 1) * Real.log (1 - t))
      (𝓝[<] 1) (𝓝 0) := by
    have hm1 : Tendsto (fun t : ℝ ↦ -(2 * ((1 - t) * Real.log (1 - t)))) (𝓝[<] 1) (𝓝 0) := by
      simpa using (tendsto_one_sub_mul_log_nhdsLT_one.const_mul 2).neg
    refine squeeze_zero_norm' ?_ hm1
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hl_lb : -(1 - t) / t ≤ Real.log t := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
      rw [Real.log_inv, show t⁻¹ - 1 = (1 - t) / t by field_simp [ht0.ne']] at h
      rw [show -(1 - t) / t = -((1 - t) / t) from neg_div _ _]
      linarith
    have hq_nonpos : Real.log t / (1 - t) + 1 ≤ 0 := by
      have hdiv : Real.log t / (1 - t) ≤ -1 :=
        (div_le_iff₀ h1t).mpr (by linarith [Real.log_le_sub_one_of_pos ht0])
      linarith
    have hq_lb : -2 * (1 - t) ≤ Real.log t / (1 - t) + 1 := by
      rw [show Real.log t / (1 - t) + 1 = (Real.log t + (1 - t)) / (1 - t) by
        field_simp [h1t.ne'], le_div_iff₀ h1t]
      have h2 : -2 * (1 - t) * (1 - t) ≤ -(1 - t) * (1 - t) / t := by
        rw [le_div_iff₀ ht0]
        nlinarith [ht.1, sq_nonneg (1 - t)]
      have h3 : -(1 - t) / t + (1 - t) = -(1 - t) * (1 - t) / t := by
        field_simp [ht0.ne']
        ring
      linarith
    have hl1_neg : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t.le (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hq_nonpos, abs_of_nonpos hl1_neg]
    linarith [mul_le_mul_of_nonneg_right (neg_le_neg hq_lb) (neg_nonneg.mpr hl1_neg)]
  have hcomb : Tendsto (fun t : ℝ ↦
      Real.pi ^ 2 / 12 - polylog 2 (1 - t ^ 2) / (2 * (1 - t)) +
        (-Real.log t / (1 - t)) * Real.log (1 + t) -
        (Real.log t / (1 - t) + 1) * Real.log (1 - t))
      (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 12 - 1 + Real.log 2)) := by
    simpa using (((tendsto_const_nhds (x := Real.pi ^ 2 / 12)).sub hpoly_lim).add
      hlog_1pt).sub hlog_rem
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have h1t : 1 - t ≠ 0 := by linarith [ht.2]
  have href := MultipleZeta.polylog_two_add_polylog_two_one_sub
    (show 0 < t ^ 2 by positivity [ht.1]) (show t ^ 2 < 1 by nlinarith [ht.1, ht.2])
  rw [show Real.log (t ^ 2) = 2 * Real.log t by simp,
    show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.log_mul h1t (by linarith [ht.1])] at href
  rw [Harmonic.riemannZeta_two_re,
    show polylog 2 (t ^ 2) = Real.pi ^ 2 / 6 - polylog 2 ((1 - t) * (1 + t)) -
      2 * Real.log t * (Real.log (1 - t) + Real.log (1 + t)) by linarith,
    show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]
  field_simp [h1t]
  ring

private lemma tendsto_zetaTwoTailAux_nhdsLT_one :
    Tendsto zetaTwoTailAux (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 12 - 1 + Real.log 2)) := by
  have h := tendsto_artanh_mul_polylog_sub_zeta_two.add tendsto_polylog_sub_zeta_two_log_div
  rwa [zero_add] at h

/-! ### Closed-Form Evaluation of $S_1$ -/

private lemma integral_Ioo_euler_sum_zeta_two_tail :
    (∫ x in Ioo (0 : ℝ) 1,
      -((1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
          Real.log (1 - x ^ 2)) / (1 - x))) =
      1 - Real.log 2 + 7 / 8 * (riemannZeta 3).re := by
  let g : ℝ → ℝ := fun x ↦
    -((1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
        Real.log (1 - x ^ 2)) / (1 - x))
  have hg_nn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x := fun x hx ↦ by
    dsimp only [g]
    rw [← (hasSum_euler_integrand_zeta_two_tail hx.1 hx.2).tsum_eq]
    exact tsum_nonneg fun n ↦ mul_nonneg
      (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le)) (sub_nonneg.mpr hx.2.le))
      (zeta_two_tail_nonneg n)
  have hint_atanh_Ioo : IntegrableOn
      (fun x : ℝ ↦ Real.artanh x * Real.log (1 - x ^ 2) / x) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
    rw [integral_arctanh_mul_log_one_sub_sq_div]
    have hz3 : 0 < (riemannZeta 3).re := by
      simpa using Harmonic.riemannZeta_nat_re_pos (n := 3) (by omega)
    linarith
  have hint_log2_Ioo : IntegrableOn
      (fun x : ℝ ↦ Real.log (1 - x ^ 2) / x) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
    rw [integral_log_one_sub_sq_div]
    have hp : 0 < Real.pi ^ 2 / 12 := by positivity
    linarith
  let b : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hb0 : ∀ k : ℕ, 0 < b k := fun k ↦ by
    dsimp only [b]
    have hlt : 1 / ((k : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hb1 : ∀ k : ℕ, b k < 1 := fun k ↦ by
    dsimp only [b]
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hb_lim : Tendsto b atTop (𝓝 1) := by
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_nat_add_const 2)
  have hb_lt : Tendsto b atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b hb_lim
      (Filter.Eventually.of_forall hb1)
  have hcover : AECover (volume.restrict (Ioo (0 : ℝ) 1)) atTop (fun k : ℕ ↦ Ioc 0 (b k)) :=
    aecover_Ioo_of_Ioc tendsto_const_nhds hb_lim
  let f_aux : ℝ → ℝ := fun x ↦
    (1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
        Real.log (1 - x ^ 2)) / (1 - x) -
      Real.log (1 - x ^ 2) / x -
      Real.artanh x * Real.log (1 - x ^ 2) / x
  have hf_aux_int : ∀ t : ℝ, 0 ≤ t → t < 1 → IntegrableOn f_aux (Ioo 0 t) := fun t _ ht1 ↦ by
    have hcont : ContinuousOn f_aux (Ioo 0 t) := fun x hx ↦ by
      have hx1 : x < 1 := lt_trans hx.2 ht1
      have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx1⟩
      have hc_poly := continuousAt_polylog_two_sq habs
      have hc_log : ContinuousAt (fun y : ℝ ↦ Real.log (1 - y ^ 2)) x :=
        ContinuousAt.comp (f := fun y : ℝ ↦ 1 - y ^ 2)
          (Real.continuousAt_log (by nlinarith [hx.1])) (by fun_prop)
      have hc_atanh : ContinuousAt Real.artanh x := Real.continuousAt_artanh (abs_lt.mp habs)
      have hc1 : ContinuousAt
          (fun y : ℝ ↦ (1 - ((riemannZeta 2).re - polylog 2 (y ^ 2)) / (1 - y ^ 2) -
            Real.log (1 - y ^ 2)) / (1 - y)) x :=
        ((continuousAt_const.sub ((continuousAt_const.sub hc_poly).div (by fun_prop)
          (by nlinarith [hx.1]))).sub hc_log).div (by fun_prop) (by linarith)
      exact ((hc1.sub (hc_log.div continuousAt_id hx.1.ne')).sub
        ((hc_atanh.mul hc_log).div continuousAt_id hx.1.ne')).continuousWithinAt
    have hdom : IntegrableOn
        (fun x : ℝ ↦ ((riemannZeta 2).re / (1 - t ^ 2) - Real.log (1 - t ^ 2)) / (1 - t) +
          |Real.log (1 - x ^ 2) / x| + |Real.artanh x * Real.log (1 - x ^ 2) / x|) (Ioo 0 t) :=
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add
        (hint_log2_Ioo.mono_set (Ioo_subset_Ioo_right ht1.le)).norm).add
        (hint_atanh_Ioo.mono_set (Ioo_subset_Ioo_right ht1.le)).norm
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    have hx1 : x < 1 := lt_trans hx.2 ht1
    have hg_pos : 0 ≤ g x := hg_nn x ⟨hx.1, hx1⟩
    have hg_ub : g x ≤ ((riemannZeta 2).re / (1 - t ^ 2) - Real.log (1 - t ^ 2)) / (1 - t) := by
      dsimp only [g]
      have h1x : 0 < 1 - x := by linarith
      have h1t : 0 < 1 - t := by linarith
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [hx.1, hx.2]
      have hz2_pos : 0 ≤ (riemannZeta 2).re := by rw [Harmonic.riemannZeta_two_re]; positivity
      have hq_ub : ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) ≤
          (riemannZeta 2).re / (1 - t ^ 2) :=
        div_le_div₀ hz2_pos (by linarith [MultipleZeta.polylog_nonneg 2 (sq_nonneg x)])
          h1t2 (by nlinarith [hx.1, hx.2])
      have hlog_le : -Real.log (1 - x ^ 2) ≤ -Real.log (1 - t ^ 2) :=
        neg_le_neg (Real.log_le_log h1t2 (by nlinarith [hx.1, hx.2]))
      have hnum_ub : -(1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
          Real.log (1 - x ^ 2)) ≤
          (riemannZeta 2).re / (1 - t ^ 2) - Real.log (1 - t ^ 2) := by
        have hlx_neg : Real.log (1 - x ^ 2) ≤ 0 :=
          Real.log_nonpos (by nlinarith [hx.1]) (by nlinarith [hx.1])
        have hlt_neg : Real.log (1 - t ^ 2) ≤ 0 := Real.log_nonpos h1t2.le (by nlinarith)
        have hid : -(1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
            Real.log (1 - x ^ 2)) =
            ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) +
              Real.log (1 - x ^ 2) - 1 := by ring
        rw [hid]
        linarith
      have h1x_nn : 0 ≤ -(1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
          Real.log (1 - x ^ 2)) := by
        have hmul := mul_nonneg hg_pos h1x.le
        have hcancel : g x * (1 - x) =
            -(1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
              Real.log (1 - x ^ 2)) := by dsimp only [g]; field_simp [h1x.ne']
        rwa [hcancel] at hmul
      rw [(neg_div _ _).symm]
      exact div_le_div₀ (le_trans h1x_nn hnum_ub) hnum_ub h1t (by linarith [hx.2])
    rw [Real.norm_eq_abs, show f_aux x =
      -g x - Real.log (1 - x ^ 2) / x - Real.artanh x * Real.log (1 - x ^ 2) / x by
      dsimp only [f_aux, g]; ring]
    calc
      |-g x - Real.log (1 - x ^ 2) / x - Real.artanh x * Real.log (1 - x ^ 2) / x|
          ≤ |-g x| + |Real.log (1 - x ^ 2) / x| + |Real.artanh x * Real.log (1 - x ^ 2) / x| := by
        linarith [abs_sub (-g x - Real.log (1 - x ^ 2) / x)
            (Real.artanh x * Real.log (1 - x ^ 2) / x),
          abs_sub (-g x) (Real.log (1 - x ^ 2) / x)]
      _ = g x + |Real.log (1 - x ^ 2) / x| + |Real.artanh x * Real.log (1 - x ^ 2) / x| := by
        rw [abs_neg, abs_of_nonneg hg_pos]
      _ ≤ ((riemannZeta 2).re / (1 - t ^ 2) - Real.log (1 - t ^ 2)) / (1 - t) +
            |Real.log (1 - x ^ 2) / x| + |Real.artanh x * Real.log (1 - x ^ 2) / x| := by linarith
  have hg_int_sub : ∀ k : ℕ, IntegrableOn g (Ioc 0 (b k)) (volume.restrict (Ioo 0 1)) := fun k ↦ by
    have hbk0 : 0 ≤ b k := (hb0 k).le
    have hsub : Ioo 0 (b k) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (hb1 k).le
    have hg_Ioo : IntegrableOn g (Ioo 0 (b k)) := by
      refine IntegrableOn.congr_fun
        (Integrable.neg (Integrable.add
          (Integrable.add (hf_aux_int (b k) hbk0 (hb1 k)) (hint_log2_Ioo.mono_set hsub))
          (hint_atanh_Ioo.mono_set hsub))) (fun x _ ↦ ?_) measurableSet_Ioo
      simp only [Pi.neg_apply, Pi.add_apply, f_aux, g]
      ring
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbk0).mp
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hbk0).mpr hg_Ioo)).mono_set
      inter_subset_left
  have hg_eval_sub : ∀ k : ℕ,
      (∫ x in Ioc 0 (b k), g x ∂(volume.restrict (Ioo (0 : ℝ) 1))) =
      -zetaTwoTailAux (b k) -
        (∫ x in Ioc 0 (b k), Real.log (1 - x ^ 2) / x ∂(volume.restrict (Ioo (0 : ℝ) 1))) -
        (∫ x in Ioc 0 (b k), Real.artanh x * Real.log (1 - x ^ 2) / x
          ∂(volume.restrict (Ioo (0 : ℝ) 1))) := fun k ↦ by
    have hbk0 : 0 ≤ b k := (hb0 k).le
    have hbk1 : b k < 1 := hb1 k
    have hinter : Ioc 0 (b k) ∩ Ioo (0 : ℝ) 1 = Ioc 0 (b k) :=
      inter_eq_left.mpr fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hbk1⟩
    rw [Measure.restrict_restrict measurableSet_Ioc, hinter,
      ← intervalIntegral.integral_of_le hbk0, ← intervalIntegral.integral_of_le hbk0,
      ← intervalIntegral.integral_of_le hbk0]
    have hsub : Ioo 0 (b k) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hbk1.le
    have hint_f : IntervalIntegrable f_aux volume 0 (b k) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hbk0).mpr (hf_aux_int (b k) hbk0 hbk1)
    have hint_l : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x ^ 2) / x) volume 0 (b k) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hbk0).mpr (hint_log2_Ioo.mono_set hsub)
    have hint_a : IntervalIntegrable
        (fun x : ℝ ↦ Real.artanh x * Real.log (1 - x ^ 2) / x) volume 0 (b k) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hbk0).mpr (hint_atanh_Ioo.mono_set hsub)
    have hftc : (∫ x in (0 : ℝ)..(b k), f_aux x) = zetaTwoTailAux (b k) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbk0
        (continuousOn_zetaTwoTailAux hbk1)
        (fun x hx ↦ hasDerivAt_zetaTwoTailAux hx.1 (lt_trans hx.2 hbk1)) hint_f,
        zetaTwoTailAux_zero, sub_zero]
    have hint_nf : IntervalIntegrable (fun x : ℝ ↦ -f_aux x) volume 0 (b k) := hint_f.neg
    have hint_sub1 : IntervalIntegrable
        (fun x : ℝ ↦ -f_aux x - Real.log (1 - x ^ 2) / x) volume 0 (b k) := hint_nf.sub hint_l
    have hcongr : g = fun x : ℝ ↦ (-f_aux x - Real.log (1 - x ^ 2) / x) -
        Real.artanh x * Real.log (1 - x ^ 2) / x := by ext x; dsimp only [f_aux, g]; ring
    rw [hcongr, intervalIntegral.integral_sub hint_sub1 hint_a,
      intervalIntegral.integral_sub hint_nf hint_l, intervalIntegral.integral_neg, hftc]
  have hlim_sub : Tendsto
      (fun k : ℕ ↦ ∫ x in Ioc 0 (b k), g x ∂(volume.restrict (Ioo (0 : ℝ) 1)))
      atTop (𝓝 (1 - Real.log 2 + 7 / 8 * (riemannZeta 3).re)) := by
    have hlim_l := hcover.integral_tendsto_of_countably_generated hint_log2_Ioo
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_log_one_sub_sq_div] at hlim_l
    have hlim_a := hcover.integral_tendsto_of_countably_generated hint_atanh_Ioo
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_arctanh_mul_log_one_sub_sq_div] at hlim_a
    have hcomb := (((tendsto_zetaTwoTailAux_nhdsLT_one.comp hb_lt).neg).sub hlim_l).sub hlim_a
    rw [show -(Real.pi ^ 2 / 12 - 1 + Real.log 2) - -(Real.pi ^ 2 / 12) -
      -(7 / 8) * (riemannZeta 3).re = 1 - Real.log 2 + 7 / 8 * (riemannZeta 3).re by ring] at hcomb
    exact hcomb.congr fun k ↦ (hg_eval_sub k).symm
  exact hcover.integral_eq_of_tendsto_of_nonneg_ae _
    (ae_restrict_of_forall_mem measurableSet_Ioo hg_nn) hg_int_sub hlim_sub

/-- Closed-form `HasSum` evaluation of the harmonic series weighted by the $\zeta(2)$ tail:
$\sum_{n=1}^\infty H_{2n}\left(\mathrm{Re}\,\zeta(2) - H_n^{(2)} - \frac{1}{n}\right) =
\log 2 - \frac{7}{8}\mathrm{Re}\,\zeta(3) - 1$. -/
theorem hasSum_harmonic_two_mul_zeta_two_tail :
    HasSum (fun n : ℕ ↦ (harmonic (2 * (n + 1)) : ℝ) *
      ((riemannZeta 2).re - Harmonic.genHarmonic (n + 1) 2 - 1 / ((n : ℝ) + 1)))
      (Real.log 2 - 7 / 8 * (riemannZeta 3).re - 1) := by
  let c : ℕ → ℝ := fun n ↦
    1 / ((n : ℝ) + 1) + Harmonic.genHarmonic (n + 1) 2 - (riemannZeta 2).re
  let F : ℕ → ℝ → ℝ := fun n x ↦ (1 - x ^ (2 * (n + 1))) / (1 - x) * c n
  let g : ℝ → ℝ := fun x ↦
    -((1 - ((riemannZeta 2).re - polylog 2 (x ^ 2)) / (1 - x ^ 2) -
        Real.log (1 - x ^ 2)) / (1 - x))
  suffices hneg : HasSum (fun n : ℕ ↦ (harmonic (2 * (n + 1)) : ℝ) * c n)
      (1 - Real.log 2 + 7 / 8 * (riemannZeta 3).re) by
    exact (hneg.neg.congr_fun fun n ↦ by dsimp only [c]; ring).trans_eq (congrArg 𝓝 (by ring))
  have hF_nn : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F n x := fun n x hx ↦
    mul_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le))
      (sub_nonneg.mpr hx.2.le)) (zeta_two_tail_nonneg n)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 1) := fun n ↦ by
    have hgeom : ContinuousOn (fun x : ℝ ↦ ∑ k ∈ Finset.range (2 * (n + 1)), x ^ k * c n)
        (Icc 0 1) := by fun_prop
    refine (hgeom.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only [F]
    rw [← Finset.sum_mul, ← geom_sum_mul_neg x (2 * (n + 1)),
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx.2.ne')]
  have hF_eval : ∀ n : ℕ, (∫ x in Ioo (0 : ℝ) 1, F n x) =
      (harmonic (2 * (n + 1)) : ℝ) * c n := fun n ↦ by
    dsimp only [F]
    rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← Harmonic.harmonic_eq_integral]
  have hg_int : IntegrableOn g (Ioo 0 1) := by
    have hne : (∫ x in Ioo (0 : ℝ) 1, g x) ≠ 0 := by
      rw [integral_Ioo_euler_sum_zeta_two_tail]
      have hz3 : 0 < (riemannZeta 3).re := by
        simpa using Harmonic.riemannZeta_nat_re_pos (n := 3) (by omega)
      linarith [Real.log_le_sub_one_of_pos two_pos]
    by_contra hnot
    exact hne (integral_undef hnot)
  have hsum_c : Summable (fun n : ℕ ↦ (harmonic (2 * (n + 1)) : ℝ) * c n) := by
    refine summable_of_sum_range_le (c := 1 - Real.log 2 + 7 / 8 * (riemannZeta 3).re)
      (fun n ↦ mul_nonneg
        (by rw [← Harmonic.genHarmonic_one]; exact Harmonic.genHarmonic_nonneg _ _)
        (zeta_two_tail_nonneg n)) (fun N ↦ ?_)
    have hsum_eq : (∑ n ∈ Finset.range N, (harmonic (2 * (n + 1)) : ℝ) * c n) =
        ∫ x in Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range N, F n x := by
      rw [integral_finsetSum _ (fun n _ ↦ hF_int n)]
      exact Finset.sum_congr rfl fun n _ ↦ (hF_eval n).symm
    rw [hsum_eq, ← integral_Ioo_euler_sum_zeta_two_tail]
    refine setIntegral_mono_on (integrable_finsetSum _ fun n _ ↦ hF_int n) hg_int
      measurableSet_Ioo fun x hx ↦ ?_
    have hs := hasSum_euler_integrand_zeta_two_tail hx.1 hx.2
    change ∑ n ∈ Finset.range N, F n x ≤ g x
    dsimp only [g]
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (Finset.range N) fun n _ ↦ hF_nn n x hx
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, ‖F n x‖) :=
    hsum_c.congr fun n ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ Real.norm_of_nonneg (hF_nn n x hx)),
        hF_eval n]
  have htsum_eq : (∑' n : ℕ, (harmonic (2 * (n + 1)) : ℝ) * c n) =
      1 - Real.log 2 + 7 / 8 * (riemannZeta 3).re := by
    simp_rw [← hF_eval]
    rw [integral_tsum_of_summable_integral_norm hF_int hsum_norm,
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        (hasSum_euler_integrand_zeta_two_tail hx.1 hx.2).tsum_eq,
      integral_Ioo_euler_sum_zeta_two_tail]
  exact htsum_eq ▸ hsum_c.hasSum

/-- Closed-form `tsum` evaluation of the harmonic series weighted by the $\zeta(2)$ tail:
$\sum_{n=1}^\infty H_{2n}\left(\mathrm{Re}\,\zeta(2) - H_n^{(2)} - \frac{1}{n}\right) =
\log 2 - \frac{7}{8}\mathrm{Re}\,\zeta(3) - 1$. -/
theorem tsum_harmonic_two_mul_zeta_two_tail :
    (∑' n : ℕ, (harmonic (2 * (n + 1)) : ℝ) *
      ((riemannZeta 2).re - Harmonic.genHarmonic (n + 1) 2 - 1 / ((n : ℝ) + 1))) =
      Real.log 2 - 7 / 8 * (riemannZeta 3).re - 1 :=
  hasSum_harmonic_two_mul_zeta_two_tail.tsum_eq

end Papers.arxiv_2304_11614
