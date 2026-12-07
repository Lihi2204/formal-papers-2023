module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v2, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03261.Example3
public import Papers.arxiv_2312_03261.HypergeometricSeries
public import Papers.arxiv_2312_03261.Kernel

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Papers.arxiv_2312_03261.ContourAndGamma

/-!
# Example 4: Rational Cosecant Double-Series Representation

This module formalizes the general rational `r = p / q` double-series representation in Example 4
of Alexey Kuznetsov, *Series expansions for the Riemann zeta function* (`arXiv:2312.03261v2`),
working under standard Lean axioms.

## Main declarations

* **Example 4 double-series definitions**:
  `ratCosecFirstSeriesLog`, `ratCosecSecondSeriesLog`,
  `ratCosecFirstSeries`, `ratCosecSecondSeries`.
* **General rational `r = p / q` contour-shift representation**:
  `example_4_seriesLog_eq`, `example_4_mellinKernelLog_eq`, `example_4_mellinKernel_eq`.

## Source correspondence

* Section 2, Example 4 (lines 494–531) of `arXiv:2312.03261v2`.

## Formalization notes

* In `arXiv:2312.03261v2`, Section 2, Example 4 (lines 497–501), the kernel
  `g(z) = π r / sin(π r z)` satisfies Theorem 1's condition `a = 1 / r > 1 / 2` only for
  `0 < r < 2` (see `not_isKuznetsovKernel_ratCosec_two` in `Example3`).
-/

public section

noncomputable section

open Complex Real Filter Finset Set MeasureTheory Topology
open scoped Nat

namespace Papers.arxiv_2312_03261

/-! ### Section 1: Example 4 Residue Series Definitions -/

/-- First infinite residue series in Example 4 on the logarithmic sheet (`x = exp u`):
`-\pi r \sum_{n \ge 0} \frac{(-1)^n}{\sin(\pi r (2 n + s))} \frac{(e^u)^n}{n!}`. -/
def ratCosecFirstSeriesLog (r : ℝ) (s u : ℂ) : ℂ :=
  -((Real.pi * r : ℝ) : ℂ) * ∑' n : ℕ,
    (-1 : ℂ) ^ n / Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (n : ℂ) + s)) *
      ((Complex.exp u) ^ n / (n ! : ℂ))

/-- Unfolding identity for `ratCosecFirstSeriesLog`. -/
theorem ratCosecFirstSeriesLog_def (r : ℝ) (s u : ℂ) :
    ratCosecFirstSeriesLog r s u =
      -((Real.pi * r : ℝ) : ℂ) * ∑' n : ℕ,
        (-1 : ℂ) ^ n / Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (n : ℂ) + s)) *
          ((Complex.exp u) ^ n / (n ! : ℂ)) := by rfl

/-- Second infinite residue series in Example 4 on the logarithmic sheet (`x = exp u`):
`\frac{\pi}{2} e^{-s u / 2} \sum_{m \ge 0} \frac{(-1)^m}{\sin(\pi (s - m / r) / 2)}
\frac{e^{(m / (2 r)) u}}{\Gamma(1 - s / 2 + m / (2 r))}`. -/
def ratCosecSecondSeriesLog (r : ℝ) (s u : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.exp (-s * u / 2) * ∑' m : ℕ,
    (-1 : ℂ) ^ m / Complex.sin ((Real.pi : ℂ) * (s - (m : ℂ) / (r : ℂ)) / 2) *
      (Complex.exp ((m : ℂ) / (2 * (r : ℂ)) * u) /
        Complex.Gamma (1 - s / 2 + (m : ℂ) / (2 * (r : ℂ))))

/-- Unfolding identity for `ratCosecSecondSeriesLog`. -/
theorem ratCosecSecondSeriesLog_def (r : ℝ) (s u : ℂ) :
    ratCosecSecondSeriesLog r s u =
      (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.exp (-s * u / 2) * ∑' m : ℕ,
        (-1 : ℂ) ^ m / Complex.sin ((Real.pi : ℂ) * (s - (m : ℂ) / (r : ℂ)) / 2) *
          (Complex.exp ((m : ℂ) / (2 * (r : ℂ)) * u) /
            Complex.Gamma (1 - s / 2 + (m : ℂ) / (2 * (r : ℂ)))) := by rfl

/-- Principal-branch first infinite residue series in Example 4. -/
def ratCosecFirstSeries (r : ℝ) (s x : ℂ) : ℂ :=
  -((Real.pi * r : ℝ) : ℂ) * ∑' n : ℕ,
    (-1 : ℂ) ^ n / Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (n : ℂ) + s)) *
      (x ^ n / (n ! : ℂ))

/-- Unfolding identity for `ratCosecFirstSeries`. -/
theorem ratCosecFirstSeries_def (r : ℝ) (s x : ℂ) :
    ratCosecFirstSeries r s x =
      -((Real.pi * r : ℝ) : ℂ) * ∑' n : ℕ,
        (-1 : ℂ) ^ n / Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (n : ℂ) + s)) *
          (x ^ n / (n ! : ℂ)) := by rfl

/-- Principal-branch second infinite residue series in Example 4. -/
def ratCosecSecondSeries (r : ℝ) (s x : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (Real.pi : ℂ) * x ^ (-s / 2) * ∑' m : ℕ,
    (-1 : ℂ) ^ m / Complex.sin ((Real.pi : ℂ) * (s - (m : ℂ) / (r : ℂ)) / 2) *
      (x ^ ((m : ℂ) / (2 * (r : ℂ))) /
        Complex.Gamma (1 - s / 2 + (m : ℂ) / (2 * (r : ℂ))))

/-- Unfolding identity for `ratCosecSecondSeries`. -/
theorem ratCosecSecondSeries_def (r : ℝ) (s x : ℂ) :
    ratCosecSecondSeries r s x =
      (1 / 2 : ℂ) * (Real.pi : ℂ) * x ^ (-s / 2) * ∑' m : ℕ,
        (-1 : ℂ) ^ m / Complex.sin ((Real.pi : ℂ) * (s - (m : ℂ) / (r : ℂ)) / 2) *
          (x ^ ((m : ℂ) / (2 * (r : ℂ))) /
            Complex.Gamma (1 - s / 2 + (m : ℂ) / (2 * (r : ℂ)))) := by rfl

/-! ### Section 2: Summability, Pole, Residue, and Contour-Shift Helpers -/

private def example4Integrand (r : ℝ) (s u w : ℂ) : ℂ :=
  Complex.Gamma w * ratCosecKernel r (2 * w - s) * Complex.exp (-(w * u))

private def example4Res1 (r : ℝ) (s u : ℂ) (n : ℕ) : ℂ :=
  -((Real.pi * r : ℝ) : ℂ) *
    ((-1 : ℂ) ^ n / Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (n : ℂ) + s)) *
      ((Complex.exp u) ^ n / (n ! : ℂ)))

private def example4Res2 (r : ℝ) (s u : ℂ) (m : ℕ) : ℂ :=
  (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.exp (-s * u / 2) *
    ((-1 : ℂ) ^ m / Complex.sin ((Real.pi : ℂ) * (s - (m : ℂ) / (r : ℂ)) / 2) *
      (Complex.exp ((m : ℂ) / (2 * (r : ℂ)) * u) /
        Complex.Gamma (1 - s / 2 + (m : ℂ) / (2 * (r : ℂ)))))

private lemma integrable_exp_neg_mul_abs_cosec {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |y|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hc 0).congr_fun (fun y hy ↦ by
      rw [abs_of_nonpos hy]; congr 1; ring) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi)

private lemma exists_rpow_mul_exp_neg_le_cosec (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      (1 + |y|) ^ r * Real.exp (-δ * |y|) ≤ C * Real.exp (-(δ / 2) * |y|) := by
  by_cases hr : r ≤ 0
  · exact ⟨1, zero_lt_one, fun y ↦ mul_le_mul
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg y]) hr)
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg y])) (Real.exp_pos _).le zero_le_one⟩
  · replace hr : 0 < r := not_le.mp hr
    let ε : ℝ := δ / (2 * r); have hε : 0 < ε := by positivity
    let M : ℝ := max 1 (1 / ε)
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨M ^ r, Real.rpow_pos_of_pos hMpos r, fun y ↦ ?_⟩
    have hεM : 1 ≤ M * ε := by
      have := (div_le_iff₀ hε).mp (le_max_right (1 : ℝ) (1 / ε)); linarith
    have hbase : 1 + |y| ≤ M * Real.exp (ε * |y|) :=
      (show 1 + |y| ≤ M * (1 + ε * |y|) by
        have := le_max_left (1 : ℝ) (1 / ε); nlinarith [abs_nonneg y]).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε * |y|)]) hMpos.le)
    have hpow : (1 + |y|) ^ r ≤ M ^ r * Real.exp ((δ / 2) * |y|) :=
      (Real.rpow_le_rpow (by positivity) hbase hr.le).trans_eq <| by
        rw [Real.mul_rpow hMpos.le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; dsimp only [ε]; field_simp [hr.ne']
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq <| by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tendsto_add_nat_mul_Gamma (n : ℕ) :
    Tendsto (fun w : ℂ ↦ (w + (n : ℂ)) * Complex.Gamma w)
      (𝓝[≠] (-(n : ℂ))) (𝓝 ((-1 : ℂ) ^ n / (n ! : ℂ))) := by
  induction n with
  | zero => simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    have hmap : Tendsto (fun w : ℂ ↦ w + 1)
        (𝓝[≠] (-((n + 1 : ℕ) : ℂ))) (𝓝[≠] (-(n : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : ContinuousAt (fun w : ℂ ↦ w + 1) (-((n + 1 : ℕ) : ℂ)) := by fun_prop
        have heq : (-((n + 1 : ℕ) : ℂ)) + 1 = -(n : ℂ) := by push_cast; ring
        simpa only [heq] using this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        intro h
        apply hw
        rw [Set.mem_singleton_iff] at h ⊢
        push_cast
        linear_combination h
    have hne : (-((n + 1 : ℕ) : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hdiv := (ih.comp hmap).div
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({-((n + 1 : ℕ) : ℂ)}ᶜ : Set ℂ)))) hne
    have hval : (-1 : ℂ) ^ n / (n ! : ℂ) / -((n + 1 : ℕ) : ℂ) =
        (-1 : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    have hne0 : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 (-((n + 1 : ℕ) : ℂ)) :=
      isOpen_compl_singleton.mem_nhds hne
    filter_upwards [nhdsWithin_le_nhds hne0] with w hw
    have hw0 : w ≠ 0 := hw
    simp only [Pi.div_apply, Function.comp_apply, id_eq]
    rw [Complex.Gamma_add_one w hw0]
    have hadd : w + 1 + (n : ℂ) = w + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hadd]
    field_simp [hw0]

private lemma sin_sub_nat_mul_pi_cosec (z : ℂ) (m : ℕ) :
    Complex.sin (z - (m : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ m * Complex.sin z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show z - ((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) =
        (z - (m : ℂ) * (Real.pi : ℂ)) - (Real.pi : ℂ) by push_cast; ring,
      Complex.sin_sub_pi, ih, pow_succ]
    ring

private lemma tendsto_sub_mul_ratCosecKernel_shifted {r : ℝ} (hr : 0 < r) (s : ℂ) (m : ℕ) :
    Tendsto (fun w : ℂ ↦ (w - (s - (m : ℂ) / (r : ℂ)) / 2) * ratCosecKernel r (2 * w - s))
      (𝓝[≠] ((s - (m : ℂ) / (r : ℂ)) / 2)) (𝓝 ((-1 : ℂ) ^ m / 2)) := by
  set w₀ : ℂ := (s - (m : ℂ) / (r : ℂ)) / 2
  have hmap : Tendsto (fun w : ℂ ↦ 2 * (w - w₀)) (𝓝[≠] w₀) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : ContinuousAt (fun w : ℂ ↦ 2 * (w - w₀)) w₀ := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hw)
  have hbase := ((tendsto_mul_ratCosecKernel_nhdsNE_zero hr).comp hmap).const_mul
    ((-1 : ℂ) ^ m / 2)
  rw [mul_one] at hbase
  refine hbase.congr' (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have harg : ((Real.pi * r : ℝ) : ℂ) * (2 * w - s) =
      ((Real.pi * r : ℝ) : ℂ) * (2 * (w - w₀)) - (m : ℂ) * (Real.pi : ℂ) := by
    simp only [w₀]; push_cast; field_simp [hr0]; ring
  rw [ratCosecKernel_def, ratCosecKernel_def, harg, sin_sub_nat_mul_pi_cosec]
  have hpm : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpm_ne : (-1 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  calc ((-1 : ℂ) ^ m / 2) *
          (2 * (w - w₀) *
            (((Real.pi * r : ℝ) : ℂ) / Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (w - w₀)))))
      = ((w - w₀) * ((Real.pi * r : ℝ) : ℂ) * (-1 : ℂ) ^ m) /
          Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (w - w₀))) := by ring
    _ = ((w - w₀) * ((Real.pi * r : ℝ) : ℂ) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m)) /
          ((-1 : ℂ) ^ m * Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (w - w₀)))) := by
          rw [show (w - w₀) * ((Real.pi * r : ℝ) : ℂ) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) =
            (-1 : ℂ) ^ m * ((w - w₀) * ((Real.pi * r : ℝ) : ℂ) * (-1 : ℂ) ^ m) by ring,
            mul_div_mul_left _ _ hpm_ne]
    _ = (w - w₀) * (((Real.pi * r : ℝ) : ℂ) /
          ((-1 : ℂ) ^ m * Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (w - w₀))))) := by
          rw [hpm]; ring

private lemma norm_sin_first_ge {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0) (n : ℕ) :
    Real.sin (min (Real.pi * (((p : ℝ) / (q : ℝ)) * (-s.re))) (Real.pi / 2)) ≤
      ‖Complex.sin (((Real.pi * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ) * (2 * (n : ℂ) + s))‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hr : 0 < r := div_pos hp_pos hq_pos
  refine sin_min_le_norm_sin_of_dist_int_mul_pi
    (mul_pos Real.pi_pos (mul_pos hr (neg_pos.mpr hs_hi))) fun k ↦ ?_
  have hre : ((((Real.pi * r : ℝ) : ℂ) * (2 * (n : ℂ) + s)).re - (k : ℝ) * Real.pi) =
      Real.pi * (((2 * (p : ℤ) * (n : ℤ) - k * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) + r * s.re) := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.natCast_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, r]
    push_cast; field_simp [hq_pos.ne']; ring
  rw [hre, abs_mul, abs_of_pos Real.pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  set M : ℤ := 2 * (p : ℤ) * (n : ℤ) - k * (q : ℤ)
  have hrs_lo : -(1 / (2 * (q : ℝ))) < r * s.re := by
    have : r * (-1 / (2 * (p : ℝ))) < r * s.re := mul_lt_mul_of_pos_left hs_lo hr
    have heq : r * (-1 / (2 * (p : ℝ))) = -(1 / (2 * (q : ℝ))) := by
      dsimp only [r]; field_simp [hp_pos.ne', hq_pos.ne']
    linarith
  by_cases hM : M = 0
  · rw [hM]; simp only [Int.cast_zero, zero_div, zero_add]
    rw [abs_of_neg (mul_neg_of_pos_of_neg hr hs_hi)]; linarith
  · have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by
      have : (1 : ℤ) ≤ |M| := Int.one_le_abs hM
      exact_mod_cast this
    have hMq : 1 / (q : ℝ) ≤ |(M : ℝ) / (q : ℝ)| := by
      rw [abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right hM1 hq_pos.le
    have htri : |(M : ℝ) / (q : ℝ)| - |r * s.re| ≤ |(M : ℝ) / (q : ℝ) + r * s.re| := by
      have := abs_sub_abs_le_abs_sub ((M : ℝ) / (q : ℝ)) (-(r * s.re))
      simpa [sub_neg_eq_add, abs_neg] using this
    have habs_rs : |r * s.re| = r * (-s.re) := by
      rw [abs_of_neg (mul_neg_of_pos_of_neg hr hs_hi)]; ring
    have hq_half : 1 / (2 * (q : ℝ)) = (1 / (q : ℝ)) / 2 := by ring
    linarith

private lemma norm_sin_second_ge {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0) (m : ℕ) :
    Real.sin (min (Real.pi * (-s.re / 2)) (Real.pi / 2)) ≤
      ‖Complex.sin ((Real.pi : ℂ) * (s - (m : ℂ) / (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) / 2)‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set r : ℝ := (p : ℝ) / (q : ℝ)
  refine sin_min_le_norm_sin_of_dist_int_mul_pi (by nlinarith [Real.pi_pos, hs_hi]) fun k ↦ ?_
  have hre : (((Real.pi : ℂ) * (s - (m : ℂ) / (r : ℂ)) / 2).re - (k : ℝ) * Real.pi) =
      Real.pi * (s.re / 2 - (((m : ℤ) * (q : ℤ) + 2 * k * (p : ℤ) : ℤ) : ℝ) / (2 * (p : ℝ))) := by
    have hsub : (s - (m : ℂ) / (r : ℂ)).re = s.re - (m : ℝ) / r := by
      rw [Complex.sub_re, show (m : ℂ) / (r : ℂ) = (((m : ℝ) / r : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    rw [show (Real.pi : ℂ) * (s - (m : ℂ) / (r : ℂ)) / 2 =
        (((Real.pi / 2 : ℝ) : ℂ) * (s - (m : ℂ) / (r : ℂ))) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsub]
    dsimp only [r]
    push_cast; field_simp [hp_pos.ne', hq_pos.ne']; ring
  rw [hre, abs_mul, abs_of_pos Real.pi_pos]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  set M : ℤ := (m : ℤ) * (q : ℤ) + 2 * k * (p : ℤ)
  by_cases hM : M = 0
  · rw [hM]; simp only [Int.cast_zero, zero_div, sub_zero]
    rw [abs_of_neg (by linarith)]; linarith
  · have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by
      have : (1 : ℤ) ≤ |M| := Int.one_le_abs hM
      exact_mod_cast this
    have hMp : 1 / (2 * (p : ℝ)) ≤ |(M : ℝ) / (2 * (p : ℝ))| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
      exact div_le_div_of_nonneg_right hM1 (by positivity)
    have htri : |(M : ℝ) / (2 * (p : ℝ))| - |s.re / 2| ≤
        |s.re / 2 - (M : ℝ) / (2 * (p : ℝ))| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub ((M : ℝ) / (2 * (p : ℝ))) (s.re / 2)
    have habs_s : |s.re / 2| = -s.re / 2 := by
      rw [abs_of_neg (by linarith)]; ring
    have hneg_p : -(1 / (2 * (p : ℝ))) = -1 / (2 * (p : ℝ)) := by ring
    linarith

private lemma summable_ratCosecFirstSeriesLog_term {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0) (u : ℂ) :
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n /
      Complex.sin (((Real.pi * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ) * (2 * (n : ℂ) + s)) *
        ((Complex.exp u) ^ n / (n ! : ℂ))) := by
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hr : 0 < r := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  set c : ℝ := Real.sin (min (Real.pi * (r * (-s.re))) (Real.pi / 2))
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi
    (lt_min (mul_pos Real.pi_pos (mul_pos hr (neg_pos.mpr hs_hi))) (by linarith [Real.pi_pos]))
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖Complex.exp u‖).mul_left c⁻¹)
    fun n ↦ ?_
  have hsin := norm_sin_first_ge hp hq hs_lo hs_hi n
  rw [norm_mul, norm_div, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow,
    Complex.norm_natCast]
  calc 1 / ‖Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (n : ℂ) + s))‖ *
          (‖Complex.exp u‖ ^ n / (n ! : ℝ))
      ≤ (1 / c) * (‖Complex.exp u‖ ^ n / (n ! : ℝ)) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hc hsin) (by positivity)
    _ = c⁻¹ * (‖Complex.exp u‖ ^ n / (n ! : ℝ)) := by rw [one_div]

private lemma summable_comp_div_nat {P : ℕ} (hP : 0 < P) {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hg : Summable g) : Summable (fun m : ℕ ↦ g (m / P)) := by
  refine summable_of_sum_range_le (fun m ↦ hg_nn (m / P)) (c := (P : ℝ) * ∑' k, g k) fun N ↦ ?_
  have hpart : ∑ m ∈ Finset.range N, g (m / P) ≤
      ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Ico (P * k) (P * (k + 1)), g (m / P) := by
    have hsub : Finset.range N ⊆
        (Finset.range N).biUnion (fun k ↦ Finset.Ico (P * k) (P * (k + 1))) := by
      intro m hm
      rw [Finset.mem_biUnion]
      refine ⟨m / P, Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self m P)
        (Finset.mem_range.mp hm)), Finset.mem_Ico.mpr ⟨Nat.mul_div_le m P, ?_⟩⟩
      have := Nat.lt_mul_div_succ m hP
      linarith
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun k ↦ Finset.Ico (P * k) (P * (k + 1))) := by
      intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      rw [Finset.mem_Ico] at hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : P * (a + 1) ≤ P * b := Nat.mul_le_mul_left P hlt
        omega
      · have : P * (b + 1) ≤ P * a := Nat.mul_le_mul_left P hgt
        omega
    calc ∑ m ∈ Finset.range N, g (m / P)
        ≤ ∑ m ∈ (Finset.range N).biUnion (fun k ↦ Finset.Ico (P * k) (P * (k + 1))), g (m / P) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ hg_nn _)
      _ = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Ico (P * k) (P * (k + 1)), g (m / P) :=
          Finset.sum_biUnion hdisj
  have hinner : ∀ k : ℕ, ∑ m ∈ Finset.Ico (P * k) (P * (k + 1)), g (m / P) = (P : ℝ) * g k := by
    intro k
    have hconst : ∀ m ∈ Finset.Ico (P * k) (P * (k + 1)), g (m / P) = g k := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hdiv : m / P = k := by
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hP).mpr (by rw [mul_comm]; exact hm.2))
        · exact (Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm]; exact hm.1)
      rw [hdiv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico,
      show P * (k + 1) - P * k = P by rw [mul_add, mul_one, Nat.add_sub_cancel_left],
      nsmul_eq_mul]
  calc ∑ m ∈ Finset.range N, g (m / P)
      ≤ ∑ k ∈ Finset.range N, (P : ℝ) * g k := by
        simpa only [hinner] using hpart
    _ = (P : ℝ) * ∑ k ∈ Finset.range N, g k := by rw [← Finset.mul_sum]
    _ ≤ (P : ℝ) * ∑' k, g k :=
        mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun k _ ↦ hg_nn k)) (Nat.cast_nonneg P)

private lemma summable_ratCosecSecondSeriesLog_term {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0) (u : ℂ) :
    Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m /
      Complex.sin ((Real.pi : ℂ) * (s - (m : ℂ) / (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) / 2) *
        (Complex.exp ((m : ℂ) / (2 * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) * u) /
          Complex.Gamma (1 - s / 2 + (m : ℂ) / (2 * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ))))) := by
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr : 0 < r := div_pos hp_pos hq_pos
  set c_s : ℝ := Real.sin (min (Real.pi * (-s.re / 2)) (Real.pi / 2))
  have hc_s : 0 < c_s := Real.sin_pos_of_pos_of_lt_pi
    (lt_min (by nlinarith [Real.pi_pos, hs_hi]) (by linarith [Real.pi_pos]))
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
  set P : ℕ := 2 * p
  have hP : 0 < P := by omega
  have hG_lb : ∃ c_g : ℝ, 0 < c_g ∧ ∀ j < P,
      c_g ≤ ‖Complex.Gamma (1 - s / 2 + (j : ℂ) / (2 * (r : ℂ)))‖ := by
    have hne : (Finset.range P).Nonempty := ⟨0, Finset.mem_range.mpr hP⟩
    obtain ⟨j₀, _, hmin⟩ := (Finset.range P).exists_min_image
      (fun j : ℕ ↦ ‖Complex.Gamma (1 - s / 2 + (j : ℂ) / (2 * (r : ℂ)))‖) hne
    refine ⟨‖Complex.Gamma (1 - s / 2 + (j₀ : ℂ) / (2 * (r : ℂ)))‖, ?_, fun j hj ↦
      hmin j (Finset.mem_range.mpr hj)⟩
    refine norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos ?_)
    have hre : (1 - s / 2 + (j₀ : ℂ) / (2 * (r : ℂ))).re = 1 - s.re / 2 + (j₀ : ℝ) / (2 * r) := by
      rw [Complex.add_re, Complex.sub_re, Complex.one_re,
        show (j₀ : ℂ) / (2 * (r : ℂ)) = (((j₀ : ℝ) / (2 * r) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
      simp
    rw [hre]
    have : 0 ≤ (j₀ : ℝ) / (2 * r) := by positivity
    linarith
  obtain ⟨c_g, hc_g, hG_j⟩ := hG_lb
  set A : ℝ := Real.exp ((q : ℝ) * |u.re|)
  set K : ℝ := c_s⁻¹ * c_g⁻¹ * A
  have hdom : Summable (fun m : ℕ ↦ K * (A ^ (m / P) / ((m / P)! : ℝ))) :=
    summable_comp_div_nat hP (fun k ↦ by positivity)
      ((Real.summable_pow_div_factorial A).mul_left K)
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  set k : ℕ := m / P
  set j : ℕ := m % P
  have hm_eq : m = P * k + j := (Nat.div_add_mod m P).symm
  have hj_lt : j < P := Nat.mod_lt m hP
  have hsin := norm_sin_second_ge hp hq hs_lo hs_hi m
  set z_j : ℂ := 1 - s / 2 + (j : ℂ) / (2 * (r : ℂ))
  have hz_eq : 1 - s / 2 + (m : ℂ) / (2 * (r : ℂ)) = z_j + ((k * q : ℕ) : ℂ) := by
    have hmc : (m : ℂ) = 2 * (p : ℂ) * (k : ℂ) + (j : ℂ) := by
      have : m = 2 * p * k + j := hm_eq
      exact_mod_cast this
    simp only [z_j, hmc, r]
    push_cast
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp0, hq0]
    ring
  have hz_re : 1 < z_j.re := by
    have hre : z_j.re = 1 - s.re / 2 + (j : ℝ) / (2 * r) := by
      simp only [z_j]
      rw [Complex.add_re, Complex.sub_re, Complex.one_re,
        show (j : ℂ) / (2 * (r : ℂ)) = (((j : ℝ) / (2 * r) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
      simp
    rw [hre]
    have : 0 ≤ (j : ℝ) / (2 * r) := by positivity
    linarith
  have hpoch_lb : (k ! : ℝ) ≤ ‖(ascPochhammer ℂ (k * q)).eval z_j‖ := by
    have hprod : ∀ N : ℕ, (N ! : ℝ) ≤ ‖(ascPochhammer ℂ N).eval z_j‖ := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul]
        have hfac : ((N + 1 : ℕ) : ℝ) ≤ ‖z_j + (N : ℂ)‖ := by
          calc ((N + 1 : ℕ) : ℝ) = 1 + (N : ℝ) := by push_cast; ring
            _ ≤ z_j.re + (N : ℝ) := by linarith
            _ = (z_j + (N : ℂ)).re := by simp
            _ ≤ ‖z_j + (N : ℂ)‖ := Complex.re_le_norm _
        calc ((N + 1 : ℕ) : ℝ) * (N ! : ℝ)
            ≤ ‖z_j + (N : ℂ)‖ * ‖(ascPochhammer ℂ N).eval z_j‖ :=
              mul_le_mul hfac ih (by positivity) (norm_nonneg _)
          _ = ‖(ascPochhammer ℂ N).eval z_j‖ * ‖z_j + (N : ℂ)‖ := mul_comm _ _
    have hk_le : k ≤ k * q := Nat.le_mul_of_pos_right k (by omega)
    exact (Nat.cast_le.mpr (Nat.factorial_le hk_le)).trans (hprod (k * q))
  have hG_m_lb : c_g * (k ! : ℝ) ≤ ‖Complex.Gamma (1 - s / 2 + (m : ℂ) / (2 * (r : ℂ)))‖ := by
    rw [hz_eq, gamma_add_nat_eq_ascPochhammer_mul (fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]), norm_mul]
    calc c_g * (k ! : ℝ)
        = (k ! : ℝ) * c_g := mul_comm _ _
      _ ≤ ‖(ascPochhammer ℂ (k * q)).eval z_j‖ * ‖Complex.Gamma z_j‖ :=
          mul_le_mul hpoch_lb (hG_j j hj_lt) hc_g.le (norm_nonneg _)
  have hexp_ub : ‖Complex.exp ((m : ℂ) / (2 * (r : ℂ)) * u)‖ ≤ A * A ^ k := by
    rw [Complex.norm_exp]
    have hre : ((m : ℂ) / (2 * (r : ℂ)) * u).re = ((m : ℝ) / (2 * r)) * u.re := by
      rw [show (m : ℂ) / (2 * (r : ℂ)) = (((m : ℝ) / (2 * r) : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre]
    have hm_le : (m : ℝ) / (2 * r) ≤ (q : ℝ) * ((k : ℝ) + 1) := by
      have h1 : (m : ℝ) ≤ (2 * (p : ℝ)) * ((k : ℝ) + 1) := by
        have hnat : m ≤ P * (k + 1) := by
          have : m = P * k + j := hm_eq
          have : P * (k + 1) = P * k + P := by ring
          omega
        have hcast : (m : ℝ) ≤ (P : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hnat
        simpa only [P, Nat.cast_mul, Nat.cast_ofNat] using hcast
      have : (m : ℝ) / (2 * r) = (m : ℝ) * (q : ℝ) / (2 * (p : ℝ)) := by
        dsimp only [r]; field_simp [hp_pos.ne', hq_pos.ne']
      rw [this, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
      nlinarith
    have hprod_le :
        ((m : ℝ) / (2 * r)) * u.re ≤ (q : ℝ) * |u.re| + (k : ℝ) * ((q : ℝ) * |u.re|) := by
      calc ((m : ℝ) / (2 * r)) * u.re
          ≤ ((m : ℝ) / (2 * r)) * |u.re| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ ((q : ℝ) * ((k : ℝ) + 1)) * |u.re| :=
            mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)
        _ = (q : ℝ) * |u.re| + (k : ℝ) * ((q : ℝ) * |u.re|) := by ring
    calc Real.exp (((m : ℝ) / (2 * r)) * u.re)
        ≤ Real.exp ((q : ℝ) * |u.re| + (k : ℝ) * ((q : ℝ) * |u.re|)) :=
          Real.exp_le_exp.mpr hprod_le
      _ = A * A ^ k := by rw [Real.exp_add, ← Real.exp_nat_mul]
  rw [norm_mul, norm_div, norm_div, norm_pow, norm_neg, norm_one, one_pow]
  calc 1 / ‖Complex.sin ((Real.pi : ℂ) * (s - (m : ℂ) / (r : ℂ)) / 2)‖ *
          (‖Complex.exp ((m : ℂ) / (2 * (r : ℂ)) * u)‖ /
            ‖Complex.Gamma (1 - s / 2 + (m : ℂ) / (2 * (r : ℂ)))‖)
      ≤ (1 / c_s) * ((A * A ^ k) / (c_g * (k ! : ℝ))) :=
        mul_le_mul (one_div_le_one_div_of_le hc_s hsin)
          (div_le_div₀ (by positivity) hexp_ub (by positivity) hG_m_lb)
          (by positivity) (by positivity)
    _ = K * (A ^ k / (k ! : ℝ)) := by simp only [K]; ring

private lemma example4_poles_disjoint {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0) (n : ℕ) (m : ℤ) :
    -(n : ℂ) ≠ (s - (m : ℂ) / (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set r : ℝ := (p : ℝ) / (q : ℝ)
  intro h
  have hre := congrArg Complex.re h
  have hsub : (s - (m : ℂ) / (r : ℂ)).re = s.re - (m : ℝ) / r := by
    rw [Complex.sub_re, show (m : ℂ) / (r : ℂ) = (((m : ℝ) / r : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have heq : -(n : ℝ) = (s.re - (m : ℝ) / r) / 2 := by
    simpa only [Complex.neg_re, Complex.natCast_re, Complex.div_ofNat_re, hsub] using hre
  set M : ℤ := m * (q : ℤ) - 2 * (n : ℤ) * (p : ℤ)
  have hM_real : (M : ℝ) = s.re * (p : ℝ) := by
    dsimp only [M, r] at heq ⊢
    push_cast; field_simp [hp_pos.ne', hq_pos.ne'] at heq ⊢; linarith
  have hM_lt : (M : ℝ) < 0 := by nlinarith
  have hM_gt : -(1 / 2 : ℝ) < (M : ℝ) := by
    have : (-1 / (2 * (p : ℝ))) * (p : ℝ) < s.re * (p : ℝ) :=
      mul_lt_mul_of_pos_right hs_lo hp_pos
    have : (-1 / (2 * (p : ℝ))) * (p : ℝ) = -(1 / 2 : ℝ) := by field_simp [hp_pos.ne']
    linarith
  have hM_lt0 : M < 0 := by exact_mod_cast hM_lt
  have hM_ge0 : (-1 : ℤ) < M := by
    have : (-1 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this
  omega

private lemma example4_neg_pole_gt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) {γ : ℝ} (hγ_hi : γ < 1 / (4 * (p : ℝ)))
    (m : ℤ) (hm : m < 0) :
    γ < (s.re - (m : ℝ) / ((p : ℝ) / (q : ℝ))) / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdiv : 1 / (p : ℝ) ≤ -(m : ℝ) / ((p : ℝ) / (q : ℝ)) := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ hp_pos hp_pos]
    have hmq : (1 : ℝ) ≤ -(m : ℝ) * (q : ℝ) := by nlinarith
    nlinarith
  have hneg : -(m : ℝ) / ((p : ℝ) / (q : ℝ)) = -((m : ℝ) / ((p : ℝ) / (q : ℝ))) := neg_div _ _
  have h2p : -1 / (2 * (p : ℝ)) = -(1 / (p : ℝ)) / 2 := by ring
  have h4p : 1 / (4 * (p : ℝ)) = (1 / (p : ℝ)) / 4 := by ring
  linarith

private lemma example4_ratCosec_shift_bound {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (s : ℂ) :
    ∃ C_rat : ℝ, 0 < C_rat ∧ ∀ (γ₀ : ℝ),
      (∀ m : ℤ, d ≤ |γ₀ - (s.re - (m : ℝ) / r) / 2|) → ∀ y : ℝ,
        ‖ratCosecKernel r (2 * ((γ₀ : ℂ) + (y : ℂ) * Complex.I) - s)‖ ≤
          C_rat * Real.exp (-2 * Real.pi * r * |y|) := by
  obtain ⟨C_g, hC_g, hrat_im⟩ := exists_norm_ratCosecKernel_le_exp_of_one_lt_abs_im hr
  set c_sin : ℝ := Real.sin (min (2 * Real.pi * r * d) (Real.pi / 2))
  have hc_sin : 0 < c_sin := Real.sin_pos_of_pos_of_lt_pi
    (lt_min (by positivity) (by linarith [Real.pi_pos]))
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
  set C_rat : ℝ := max (C_g * Real.exp (Real.pi * r * |s.im|))
    ((Real.pi * r) * c_sin⁻¹ * Real.exp (Real.pi * r * (1 + |s.im|)))
  refine ⟨C_rat, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun γ₀ hdist y ↦ ?_⟩
  set z : ℂ := 2 * ((γ₀ : ℂ) + (y : ℂ) * Complex.I) - s
  have hzim : z.im = 2 * y - s.im := by simp [z]
  by_cases h1 : 1 < |z.im|
  · have hb := (hrat_im z h1).le
    have htri : 2 * |y| - |s.im| ≤ |z.im| := by
      rw [hzim]
      have := abs_sub_abs_le_abs_sub (2 * y) s.im
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    have hexp : Real.exp ((-2 * Real.pi * r) * |z.im| / 2) ≤
        Real.exp (Real.pi * r * |s.im|) * Real.exp (-2 * Real.pi * r * |y|) := by
      rw [← Real.exp_add]
      have hpr : 0 < Real.pi * r := mul_pos Real.pi_pos hr
      exact Real.exp_le_exp.mpr (by nlinarith [hpr, htri])
    calc ‖ratCosecKernel r z‖
        ≤ C_g * Real.exp ((-2 * Real.pi * r) * |z.im| / 2) := hb
      _ ≤ C_g * (Real.exp (Real.pi * r * |s.im|) * Real.exp (-2 * Real.pi * r * |y|)) :=
          mul_le_mul_of_nonneg_left hexp hC_g.le
      _ = (C_g * Real.exp (Real.pi * r * |s.im|)) * Real.exp (-2 * Real.pi * r * |y|) := by ring
      _ ≤ C_rat * Real.exp (-2 * Real.pi * r * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at h1
    have hinv := norm_inv_sin_shifted_le_of_dist_poles hr hd (s := s)
      (w := (γ₀ : ℂ) + (y : ℂ) * Complex.I) (by simpa using hdist)
    have h2y : 2 * |y| ≤ 1 + |s.im| := by
      rw [hzim] at h1
      have := abs_sub_abs_le_abs_sub (2 * y) s.im
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
      linarith
    have h1exp : 1 ≤ Real.exp (Real.pi * r * (1 + |s.im|)) *
        Real.exp (-2 * Real.pi * r * |y|) := by
      rw [← Real.exp_add]
      have hpr : 0 < Real.pi * r := mul_pos Real.pi_pos hr
      exact Real.one_le_exp (by nlinarith [hpr, h2y])
    have hnorm : ‖ratCosecKernel r z‖ ≤ (Real.pi * r) * c_sin⁻¹ := by
      rw [ratCosecKernel_def, div_eq_mul_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    calc ‖ratCosecKernel r z‖
        ≤ (Real.pi * r) * c_sin⁻¹ * 1 := by linarith
      _ ≤ ((Real.pi * r) * c_sin⁻¹) *
          (Real.exp (Real.pi * r * (1 + |s.im|)) * Real.exp (-2 * Real.pi * r * |y|)) :=
          mul_le_mul_of_nonneg_left h1exp (by positivity)
      _ = ((Real.pi * r) * c_sin⁻¹ * Real.exp (Real.pi * r * (1 + |s.im|))) *
          Real.exp (-2 * Real.pi * r * |y|) := by ring
      _ ≤ C_rat * Real.exp (-2 * Real.pi * r * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma example4_res1_tendsto {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0) (u : ℂ) (n : ℕ) :
    Tendsto (fun w : ℂ ↦ (w - -(n : ℂ)) * example4Integrand ((p : ℝ) / (q : ℝ)) s u w)
      (𝓝[≠] (-(n : ℂ))) (𝓝 (example4Res1 ((p : ℝ) / (q : ℝ)) s u n)) := by
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hr : 0 < r := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have hG := tendsto_add_nat_mul_Gamma n
  have hsin_ne : Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (n : ℂ) + s)) ≠ 0 := by
    have hlb := norm_sin_first_ge hp hq hs_lo hs_hi n
    have hpos : 0 < Real.sin (min (Real.pi * (r * (-s.re))) (Real.pi / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi
        (lt_min (mul_pos Real.pi_pos (mul_pos hr (neg_pos.mpr hs_hi))) (by linarith [Real.pi_pos]))
        (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
    exact norm_pos_iff.mp (lt_of_lt_of_le hpos hlb)
  have hsin_neg_ne :
      Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * (-(n : ℂ)) - s)) ≠ 0 := by
    rw [show ((Real.pi * r : ℝ) : ℂ) * (2 * (-(n : ℂ)) - s) =
        -(((Real.pi * r : ℝ) : ℂ) * (2 * (n : ℂ) + s)) by ring, Complex.sin_neg]
    exact neg_ne_zero.mpr hsin_ne
  have hcont : ContinuousAt
      (fun w : ℂ ↦ ratCosecKernel r (2 * w - s) * Complex.exp (-(w * u))) (-(n : ℂ)) := by
    have hfun : (fun w : ℂ ↦ ratCosecKernel r (2 * w - s) * Complex.exp (-(w * u))) =
        fun w ↦ (((Real.pi * r : ℝ) : ℂ) /
          Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * w - s))) * Complex.exp (-(w * u)) := by
      ext w; rw [ratCosecKernel_def]
    rw [hfun]
    exact (continuousAt_const.div
      (Complex.continuous_sin.continuousAt.comp
        (f := fun w : ℂ ↦ ((Real.pi * r : ℝ) : ℂ) * (2 * w - s)) (by fun_prop))
      hsin_neg_ne).mul (by fun_prop)
  have hmul := hG.mul (hcont.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({-(n : ℂ)}ᶜ : Set ℂ))))
  have hval : ((-1 : ℂ) ^ n / (n ! : ℂ)) *
      (ratCosecKernel r (2 * (-(n : ℂ)) - s) * Complex.exp (-(-(n : ℂ) * u))) =
      example4Res1 r s u n := by
    rw [show 2 * (-(n : ℂ)) - s = -(2 * (n : ℂ) + s) by ring, ratCosecKernel_neg,
      ratCosecKernel_def, show -(-(n : ℂ) * u) = (n : ℂ) * u by ring, Complex.exp_nat_mul]
    simp only [example4Res1]; ring
  rw [hval] at hmul
  refine hmul.congr fun w ↦ ?_
  simp only [example4Integrand]; ring

private lemma example4_res2_tendsto {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0) (u : ℂ) (m : ℕ) :
    Tendsto
      (fun w : ℂ ↦
        (w - (s - (m : ℂ) / (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) / 2) *
          example4Integrand ((p : ℝ) / (q : ℝ)) s u w)
      (𝓝[≠] ((s - (m : ℂ) / (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) / 2))
      (𝓝 (example4Res2 ((p : ℝ) / (q : ℝ)) s u m)) := by
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hr : 0 < r := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  set w_m : ℂ := (s - (m : ℂ) / (r : ℂ)) / 2
  have hrat := tendsto_sub_mul_ratCosecKernel_shifted hr s m
  have hG_cont : ContinuousAt (fun w : ℂ ↦ Complex.Gamma w * Complex.exp (-(w * u))) w_m :=
    ((Complex.differentiableAt_Gamma w_m fun n h ↦
      example4_poles_disjoint hp hq hs_lo hs_hi n (m : ℤ) h.symm).continuousAt).mul (by fun_prop)
  have hmul := hrat.mul (hG_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({w_m}ᶜ : Set ℂ))))
  have hval : ((-1 : ℂ) ^ m / 2) * (Complex.Gamma w_m * Complex.exp (-(w_m * u))) =
      example4Res2 r s u m := by
    have href := Complex.Gamma_mul_Gamma_one_sub w_m
    have h1w : 1 - w_m = 1 - s / 2 + (m : ℂ) / (2 * (r : ℂ)) := by simp only [w_m]; ring
    have hGne : Complex.Gamma (1 - w_m) ≠ 0 := by
      rw [h1w]
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      have hre : (1 - s / 2 + (m : ℂ) / (2 * (r : ℂ))).re = 1 - s.re / 2 + (m : ℝ) / (2 * r) := by
        rw [Complex.add_re, Complex.sub_re, Complex.one_re,
          show (m : ℂ) / (2 * (r : ℂ)) = (((m : ℝ) / (2 * r) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
        simp
      rw [hre]
      have : 0 ≤ (m : ℝ) / (2 * r) := by positivity
      linarith
    have hGw : Complex.Gamma w_m =
        (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * w_m) * Complex.Gamma (1 - w_m)) := by
      apply mul_right_cancel₀ hGne
      calc Complex.Gamma w_m * Complex.Gamma (1 - w_m)
          = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w_m) := href
        _ = (Real.pi : ℂ) /
              (Complex.sin ((Real.pi : ℂ) * w_m) * Complex.Gamma (1 - w_m)) *
              Complex.Gamma (1 - w_m) := by
            rw [div_mul_eq_div_div, div_mul_cancel₀ _ hGne]
    have hexp : Complex.exp (-(w_m * u)) =
        Complex.exp (-s * u / 2) * Complex.exp ((m : ℂ) / (2 * (r : ℂ)) * u) := by
      rw [← Complex.exp_add]; congr 1; simp only [w_m]; ring
    have harg : (Real.pi : ℂ) * w_m = (Real.pi : ℂ) * (s - (m : ℂ) / (r : ℂ)) / 2 := by
      simp only [w_m]; ring
    rw [hGw, h1w, harg, hexp]
    simp only [example4Res2]; ring
  rw [hval] at hmul
  refine hmul.congr fun w ↦ ?_
  simp only [example4Integrand]; ring

private lemma example4_strip_tail_bound {r : ℝ} (hr : 0 < r) {s u : ℂ}
    (hu : |u.im| < Real.pi / 2 + 2 * Real.pi * r) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    ∃ (Y₀ C_strip : ℝ), 0 < C_strip ∧
      ∀ x ∈ Set.Icc γ₁ γ₂, ∀ y : ℝ, Y₀ ≤ |y| →
        ‖example4Integrand r s u ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          C_strip * Real.exp (-((Real.pi / 2 + 2 * Real.pi * r - |u.im|) / 2) * |y|) := by
  set δ : ℝ := Real.pi / 2 + 2 * Real.pi * r - |u.im|
  have hδ : 0 < δ := sub_pos.mpr hu
  obtain ⟨C_g, hC_g, hrat_im⟩ := exists_norm_ratCosecKernel_le_exp_of_one_lt_abs_im hr
  obtain ⟨_, C_Gs, _, hC_Gs, hGamma_strip⟩ :=
    exists_norm_Gamma_vertical_bounds_of_one_le_abs hγ
  set M_exp : ℝ := max 0 (γ₂ - 1 / 2)
  obtain ⟨C_pow, hC_pow, hpow_dec⟩ := exists_rpow_mul_exp_neg_le_cosec M_exp hδ
  set Y₀ : ℝ := max 1 ((1 + |s.im|) / 2 + 1)
  set E_re : ℝ := Real.exp (max |γ₁| |γ₂| * |u.re|)
  set C_strip : ℝ := C_Gs * C_g * Real.exp (Real.pi * r * |s.im|) * E_re * C_pow
  refine ⟨Y₀, C_strip, by positivity, fun x hx y hy ↦ ?_⟩
  have hy1 : 1 ≤ |y| := (le_max_left _ _).trans hy
  have hzim : 1 < |(2 * ((x : ℂ) + (y : ℂ) * Complex.I) - s).im| := by
    have him : (2 * ((x : ℂ) + (y : ℂ) * Complex.I) - s).im = 2 * y - s.im := by simp
    rw [him]
    have htri := abs_sub_abs_le_abs_sub (2 * y) s.im
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    have := (le_max_right (1 : ℝ) _).trans hy
    linarith
  have hG := (hGamma_strip x hx y hy1).2
  have hGpow : (1 + |y|) ^ (x - 1 / 2) ≤ (1 + |y|) ^ M_exp :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y])
      (le_trans (by linarith [hx.2]) (le_max_right 0 _))
  have hG2 : ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C_Gs * (1 + |y|) ^ M_exp * Real.exp (-(Real.pi * |y| / 2)) :=
    hG.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGpow hC_Gs.le) (Real.exp_pos _).le)
  have hrat := (hrat_im _ hzim).le
  have hrat2 : ‖ratCosecKernel r (2 * ((x : ℂ) + (y : ℂ) * Complex.I) - s)‖ ≤
      C_g * Real.exp (Real.pi * r * |s.im|) * Real.exp (-2 * Real.pi * r * |y|) := by
    have him : (2 * ((x : ℂ) + (y : ℂ) * Complex.I) - s).im = 2 * y - s.im := by simp
    rw [him] at hrat
    have htri := abs_sub_abs_le_abs_sub (2 * y) s.im
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    calc ‖ratCosecKernel r (2 * ((x : ℂ) + (y : ℂ) * Complex.I) - s)‖
        ≤ C_g * Real.exp ((-2 * Real.pi * r) * |2 * y - s.im| / 2) := hrat
      _ ≤ C_g * (Real.exp (Real.pi * r * |s.im|) * Real.exp (-2 * Real.pi * r * |y|)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_g.le
          rw [← Real.exp_add]
          have hpr : 0 < Real.pi * r := mul_pos Real.pi_pos hr
          exact Real.exp_le_exp.mpr (by nlinarith [hpr, htri])
      _ = C_g * Real.exp (Real.pi * r * |s.im|) * Real.exp (-2 * Real.pi * r * |y|) := by ring
  have hexp : ‖Complex.exp (-(((x : ℂ) + (y : ℂ) * Complex.I) * u))‖ ≤
      E_re * Real.exp (|u.im| * |y|) := by
    rw [Complex.norm_exp]
    have hre : (-(((x : ℂ) + (y : ℂ) * Complex.I) * u)).re = -x * u.re + y * u.im := by
      simp; ring
    rw [hre, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hxabs : |x| ≤ max |γ₁| |γ₂| := by
      rcases le_total x 0 with hx0 | hx0
      · rw [abs_of_nonpos hx0]
        exact (show -x ≤ |γ₁| by
          have : -γ₁ ≤ |γ₁| := neg_le_abs _; linarith [hx.1]).trans (le_max_left _ _)
      · rw [abs_of_nonneg hx0]
        exact (hx.2.trans (le_abs_self γ₂)).trans (le_max_right _ _)
    have h1 : -x * u.re ≤ max |γ₁| |γ₂| * |u.re| :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hxabs (abs_nonneg _))
    have h2 : y * u.im ≤ |u.im| * |y| :=
      (le_abs_self _).trans (by rw [abs_mul, mul_comm])
    linarith
  calc ‖example4Integrand r s u ((x : ℂ) + (y : ℂ) * Complex.I)‖
      = ‖Complex.Gamma ((x : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖ratCosecKernel r (2 * ((x : ℂ) + (y : ℂ) * Complex.I) - s)‖ *
          ‖Complex.exp (-(((x : ℂ) + (y : ℂ) * Complex.I) * u))‖ := by
        simp only [example4Integrand, norm_mul]
    _ ≤ (C_Gs * (1 + |y|) ^ M_exp * Real.exp (-(Real.pi * |y| / 2))) *
          (C_g * Real.exp (Real.pi * r * |s.im|) * Real.exp (-2 * Real.pi * r * |y|)) *
          (E_re * Real.exp (|u.im| * |y|)) :=
        mul_le_mul (mul_le_mul hG2 hrat2 (norm_nonneg _) (by positivity)) hexp
          (norm_nonneg _) (by positivity)
    _ = (C_Gs * C_g * Real.exp (Real.pi * r * |s.im|) * E_re) *
          ((1 + |y|) ^ M_exp * Real.exp (-δ * |y|)) := by
        have he : Real.exp (-(Real.pi * |y| / 2)) * Real.exp (-2 * Real.pi * r * |y|) *
            Real.exp (|u.im| * |y|) = Real.exp (-δ * |y|) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [δ]; ring
        calc _ = (C_Gs * C_g * Real.exp (Real.pi * r * |s.im|) * E_re) * ((1 + |y|) ^ M_exp *
                (Real.exp (-(Real.pi * |y| / 2)) * Real.exp (-2 * Real.pi * r * |y|) *
                  Real.exp (|u.im| * |y|))) := by ring
          _ = _ := by rw [he]
    _ ≤ (C_Gs * C_g * Real.exp (Real.pi * r * |s.im|) * E_re) *
          (C_pow * Real.exp (-(δ / 2) * |y|)) :=
        mul_le_mul_of_nonneg_left (hpow_dec y) (by positivity)
    _ = C_strip * Real.exp (-(δ / 2) * |y|) := by simp only [C_strip]; ring

private lemma example4_differentiableAt_off_poles {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s u : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) {γ₁ γ₂ : ℝ} (hγ₂_hi : γ₂ < 1 / (4 * (p : ℝ)))
    {w : ℂ} (hw_strip : w.re ∈ Set.Icc γ₁ γ₂)
    (hw_not1 : ∀ n : ℕ, n < Nat.floor (-γ₁) + 1 → w ≠ -(n : ℂ))
    (hw_not2 : ∀ m : ℕ, m < Nat.floor (((p : ℝ) / (q : ℝ)) * (s.re - 2 * γ₁)) + 1 →
      w ≠ (s - (m : ℂ) / (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) / 2) :
    DifferentiableAt ℂ (example4Integrand ((p : ℝ) / (q : ℝ)) s u) w := by
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hr : 0 < r := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hG_diff : DifferentiableAt ℂ Complex.Gamma w := by
    refine Complex.differentiableAt_Gamma w fun n hn ↦ ?_
    have hwre : w.re = -(n : ℝ) := by rw [hn]; simp
    have hle : (n : ℝ) ≤ -γ₁ := by linarith [hw_strip.1]
    exact hw_not1 n (Nat.lt_succ_of_le (Nat.le_floor hle)) hn
  have hsin_ne : Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * w - s)) ≠ 0 := by
    intro hzero
    obtain ⟨k', hk'⟩ := Complex.sin_eq_zero_iff.mp hzero
    set m : ℤ := -k'
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw_eq : w = (s - (m : ℂ) / (r : ℂ)) / 2 := by
      have h2 : (r : ℂ) * (2 * w - s) = (k' : ℂ) := by
        apply mul_left_cancel₀ hpi0
        calc (Real.pi : ℂ) * ((r : ℂ) * (2 * w - s))
            = ((Real.pi * r : ℝ) : ℂ) * (2 * w - s) := by push_cast; ring
          _ = (k' : ℂ) * (Real.pi : ℂ) := hk'
          _ = (Real.pi : ℂ) * (k' : ℂ) := mul_comm _ _
      have h3 : 2 * w - s = -(m : ℂ) / (r : ℂ) := by
        rw [eq_div_iff hr0]
        have : -(m : ℂ) = (k' : ℂ) := by simp [m]
        rw [this, mul_comm]; exact h2
      linear_combination (1 / 2 : ℂ) * h3
    have hwre : w.re = (s.re - (m : ℝ) / r) / 2 := by
      rw [hw_eq, Complex.div_ofNat_re, Complex.sub_re,
        show (m : ℂ) / (r : ℂ) = (((m : ℝ) / r : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hm_nn : 0 ≤ m := by
      by_contra hlt
      push Not at hlt
      have hgt := example4_neg_pole_gt hp hq hs_lo hγ₂_hi m hlt
      dsimp only [r] at hwre
      linarith [hw_strip.2]
    obtain ⟨m₀, hm₀⟩ := Int.eq_ofNat_of_zero_le hm_nn
    have hle : (m₀ : ℝ) ≤ r * (s.re - 2 * γ₁) := by
      rw [hm₀, Int.cast_natCast] at hwre
      exact (div_le_iff₀' hr).mp (by linarith [hw_strip.1])
    exact hw_not2 m₀ (Nat.lt_succ_of_le (Nat.le_floor hle))
      (by rw [hm₀] at hw_eq; simpa using hw_eq)
  have hrat_diff : DifferentiableAt ℂ (fun z : ℂ ↦ ratCosecKernel r (2 * z - s)) w := by
    have hfun : (fun z : ℂ ↦ ratCosecKernel r (2 * z - s)) =
        fun z ↦ ((Real.pi * r : ℝ) : ℂ) /
          Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * z - s)) := by
      ext z; exact ratCosecKernel_def r (2 * z - s)
    rw [hfun]
    exact (differentiableAt_const _).div
      (Complex.differentiable_sin.differentiableAt.comp w (by fun_prop)) hsin_ne
  exact (hG_diff.mul hrat_diff).mul (by fun_prop)

private lemma example4_contour_shift_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s u : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0)
    {γ γ₁ : ℝ} (hγ_pos : 0 < γ) (hγ_hi : γ < 1 / (4 * (p : ℝ)))
    (hγ₁_neg : γ₁ < -1 / (2 * (p : ℝ)))
    (hdist_nat : ∀ n : ℕ, 1 / (8 * (p : ℝ)) ≤ |γ₁ - -(n : ℝ)|)
    (hdist_sin : ∀ m : ℤ,
      1 / (8 * (p : ℝ)) ≤ |γ₁ - (s.re - (m : ℝ) / ((p : ℝ) / (q : ℝ))) / 2|)
    (hu : |u.im| < Real.pi / 2 + 2 * Real.pi * ((p : ℝ) / (q : ℝ))) :
    mellinKernelLogAt (ratCosecKernel ((p : ℝ) / (q : ℝ))) γ s u -
      mellinKernelLogAt (ratCosecKernel ((p : ℝ) / (q : ℝ))) γ₁ s u =
    (∑ n ∈ Finset.range (Nat.floor (-γ₁) + 1), example4Res1 ((p : ℝ) / (q : ℝ)) s u n) +
      ∑ m ∈ Finset.range (Nat.floor (((p : ℝ) / (q : ℝ)) * (s.re - 2 * γ₁)) + 1),
        example4Res2 ((p : ℝ) / (q : ℝ)) s u m := by
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hr : 0 < r := div_pos hp_pos (by exact_mod_cast hq)
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set d : ℝ := 1 / (8 * (p : ℝ))
  have hd : 0 < d := by positivity
  set δ : ℝ := Real.pi / 2 + 2 * Real.pi * r - |u.im|
  have hδ : 0 < δ := sub_pos.mpr hu
  have hγ₁_lt0 : γ₁ < 0 :=
    lt_trans hγ₁_neg (by rw [neg_div]; linarith [show (0 : ℝ) < 1 / (2 * (p : ℝ)) by positivity])
  have hγ₁_lt : γ₁ < γ := lt_trans hγ₁_lt0 hγ_pos
  have hpos_arg2 : 0 < r * (s.re - 2 * γ₁) := mul_pos hr (by linarith)
  set N₁ : ℕ := Nat.floor (-γ₁) + 1
  set N₂ : ℕ := Nat.floor (r * (s.re - 2 * γ₁)) + 1
  set P₁ : Finset ℂ := (Finset.range N₁).image (fun n : ℕ ↦ -(n : ℂ))
  set P₂ : Finset ℂ := (Finset.range N₂).image (fun m : ℕ ↦ (s - (m : ℂ) / (r : ℂ)) / 2)
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨n, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨m, _, hm⟩
    exact example4_poles_disjoint hp hq hs_lo hs_hi n (m : ℤ) hm.symm
  have hP_strip : ∀ w₀ ∈ P₁ ∪ P₂, w₀.re ∈ Set.Ioo γ₁ γ := by
    intro w₀ hw₀
    rcases Finset.mem_union.mp hw₀ with hw1 | hw2
    · rcases Finset.mem_image.mp hw1 with ⟨n, hn, rfl⟩
      have hn_le : (n : ℝ) ≤ -γ₁ :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans
          (Nat.floor_le (by linarith))
      have hne : γ₁ ≠ -(n : ℝ) := fun heq ↦ by
        have := hdist_nat n; rw [heq, sub_self, abs_zero] at this; linarith
      exact ⟨by
          simp only [Complex.neg_re, Complex.natCast_re]
          exact lt_of_le_of_ne (by linarith) hne,
        by simp only [Complex.neg_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    · rcases Finset.mem_image.mp hw2 with ⟨m, hm, rfl⟩
      have hm_le : (m : ℝ) ≤ r * (s.re - 2 * γ₁) :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans
          (Nat.floor_le hpos_arg2.le)
      have hre : ((s - (m : ℂ) / (r : ℂ)) / 2).re = (s.re - (m : ℝ) / r) / 2 := by
        rw [Complex.div_ofNat_re, Complex.sub_re,
          show (m : ℂ) / (r : ℂ) = (((m : ℝ) / r : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      rw [hre]
      have hne : γ₁ ≠ (s.re - (m : ℝ) / r) / 2 := fun heq ↦ by
        have := hdist_sin (m : ℤ); rw [Int.cast_natCast, heq, sub_self, abs_zero] at this; linarith
      have hle : γ₁ ≤ (s.re - (m : ℝ) / r) / 2 := by
        have : (m : ℝ) / r ≤ s.re - 2 * γ₁ := (div_le_iff₀ hr).mpr (by linarith)
        linarith
      exact ⟨lt_of_le_of_ne hle hne,
        by have hmr : 0 ≤ (m : ℝ) / r := div_nonneg (Nat.cast_nonneg m) hr.le; linarith⟩
  have hΦ_diff : DifferentiableOn ℂ (example4Integrand r s u)
      ({z : ℂ | z.re ∈ Set.Icc γ₁ γ} \ ((P₁ ∪ P₂ : Finset ℂ) : Set ℂ)) := by
    intro w hw
    have hw_notP : w ∉ (P₁ ∪ P₂ : Finset ℂ) := by simpa [Finset.mem_coe] using hw.2
    refine (example4_differentiableAt_off_poles hp hq hs_lo hγ_hi hw.1
      (fun n hn heq ↦ hw_notP (Finset.mem_union_left P₂
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, heq.symm⟩)))
      (fun m hm heq ↦ hw_notP (Finset.mem_union_right P₁
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, heq.symm⟩)))).differentiableWithinAt
  classical
  let resFn : ℂ → ℂ := fun w₀ ↦
    if h₁ : ∃ n : ℕ, w₀ = -(n : ℂ) then example4Res1 r s u h₁.choose
    else if h₂ : ∃ m : ℕ, w₀ = (s - (m : ℂ) / (r : ℂ)) / 2 then example4Res2 r s u h₂.choose
    else 0
  have hresFn_P₁ : ∀ n : ℕ, resFn (-(n : ℂ)) = example4Res1 r s u n := by
    intro n
    have hex : ∃ n' : ℕ, -(n : ℂ) = -(n' : ℂ) := ⟨n, rfl⟩
    simp only [resFn, hex, ↓reduceDIte]
    have heq : hex.choose = n := Nat.cast_injective (neg_inj.mp hex.choose_spec.symm)
    rw [heq]
  have hresFn_P₂ : ∀ m : ℕ, resFn ((s - (m : ℂ) / (r : ℂ)) / 2) = example4Res2 r s u m := by
    intro m
    have hnot : ¬ ∃ n : ℕ, (s - (m : ℂ) / (r : ℂ)) / 2 = -(n : ℂ) := by
      rintro ⟨n, hn⟩; exact example4_poles_disjoint hp hq hs_lo hs_hi n (m : ℤ) hn.symm
    have hex : ∃ m' : ℕ, (s - (m : ℂ) / (r : ℂ)) / 2 = (s - (m' : ℂ) / (r : ℂ)) / 2 := ⟨m, rfl⟩
    simp only [resFn, hnot, ↓reduceDIte, hex]
    have heq : hex.choose = m := by
      have h1 : (hex.choose : ℂ) / (r : ℂ) = (m : ℂ) / (r : ℂ) := by
        linear_combination 2 * hex.choose_spec
      exact Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hr0)
        (by simpa [div_eq_mul_inv] using h1))
    rw [heq]
  have hΦ_res : ∀ w₀ ∈ P₁ ∪ P₂,
      Tendsto (fun w : ℂ ↦ (w - w₀) * example4Integrand r s u w) (𝓝[≠] w₀) (𝓝 (resFn w₀)) := by
    intro w₀ hw₀
    rcases Finset.mem_union.mp hw₀ with hw1 | hw2
    · rcases Finset.mem_image.mp hw1 with ⟨n, _, rfl⟩
      rw [hresFn_P₁ n]
      exact example4_res1_tendsto hp hq hs_lo hs_hi u n
    · rcases Finset.mem_image.mp hw2 with ⟨m, _, rfl⟩
      rw [hresFn_P₂ m]
      exact example4_res2_tendsto hp hq hs_lo hs_hi u m
  obtain ⟨Y₀, C_strip, hC_strip, hstrip_tail⟩ := example4_strip_tail_bound hr hu hγ₁_lt.le
  have hvanish : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Set.Icc γ₁ γ, ∀ y : ℝ, T₀ ≤ |y| →
      ‖example4Integrand r s u ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε := by
    intro ε hε
    refine ⟨max Y₀ ((2 / δ) * Real.log (C_strip / ε)), fun x hx y hy ↦ ?_⟩
    have h1 := hstrip_tail x hx y ((le_max_left _ _).trans hy)
    have h2 : (2 / δ) * Real.log (C_strip / ε) ≤ |y| := (le_max_right _ _).trans hy
    have hlog : Real.log (C_strip / ε) ≤ (δ / 2) * |y| := by
      have : (δ / 2) * ((2 / δ) * Real.log (C_strip / ε)) = Real.log (C_strip / ε) := by
        field_simp [hδ.ne']
      nlinarith
    have hexp : Real.exp (-(δ / 2) * |y|) ≤ ε / C_strip := by
      rw [← Real.exp_log (div_pos hε hC_strip), Real.exp_le_exp,
        Real.log_div hε.ne' hC_strip.ne']
      rw [Real.log_div hC_strip.ne' hε.ne'] at hlog
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hexp hC_strip.le).trans_eq
      (by field_simp [hC_strip.ne']))
  have hint_vert : ∀ c : ℝ, c ∈ Set.Icc γ₁ γ → (∀ w₀ ∈ P₁ ∪ P₂, w₀.re ≠ c) →
      Integrable (fun y : ℝ ↦ example4Integrand r s u ((c : ℂ) + (y : ℂ) * Complex.I)) volume := by
    intro c hc havoid
    have hcont :
        Continuous (fun y : ℝ ↦ example4Integrand r s u ((c : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [continuous_iff_continuousAt]
      intro y
      have hdiff_y : DifferentiableAt ℂ (example4Integrand r s u) ((c : ℂ) + (y : ℂ) * Complex.I) :=
        example4_differentiableAt_off_poles hp hq hs_lo hγ_hi (by simpa using hc)
          (fun n hn heq ↦ havoid (-(n : ℂ))
            (Finset.mem_union_left P₂ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
            (by rw [← heq]; simp))
          (fun m hm heq ↦ havoid ((s - (m : ℂ) / (r : ℂ)) / 2)
            (Finset.mem_union_right P₁ (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩))
            (by rw [← heq]; simp))
      exact hdiff_y.continuousAt.comp
        (f := fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
    obtain ⟨M_mid, hM_mid⟩ := (isCompact_Icc (a := -Y₀) (b := Y₀)).exists_bound_of_continuousOn
      hcont.continuousOn
    set M_all : ℝ := max (max M_mid 0 * Real.exp ((δ / 2) * Y₀)) C_strip
    refine ((integrable_exp_neg_mul_abs_cosec (half_pos hδ)).const_mul M_all).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : Y₀ ≤ |y|
    · exact (hstrip_tail c hc y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · push Not at hy
      have h1 : ‖example4Integrand r s u ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ max M_mid 0 :=
        (hM_mid y (abs_le.mp hy.le)).trans (le_max_left _ _)
      have h2 : 1 ≤ Real.exp ((δ / 2) * Y₀) * Real.exp (-(δ / 2) * |y|) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hδ, hy])
      calc ‖example4Integrand r s u ((c : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ max M_mid 0 * 1 := by linarith
        _ ≤ max M_mid 0 * (Real.exp ((δ / 2) * Y₀) * Real.exp (-(δ / 2) * |y|)) :=
            mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
        _ = (max M_mid 0 * Real.exp ((δ / 2) * Y₀)) * Real.exp (-(δ / 2) * |y|) := by ring
        _ ≤ M_all * Real.exp (-(δ / 2) * |y|) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hint1 := hint_vert γ₁ ⟨le_rfl, hγ₁_lt.le⟩ (fun w₀ hw₀ ↦ (hP_strip w₀ hw₀).1.ne')
  have hint2 := hint_vert γ ⟨hγ₁_lt.le, le_rfl⟩ (fun w₀ hw₀ ↦ (hP_strip w₀ hw₀).2.ne)
  have hres_thm := integral_vertical_sub_eq_two_pi_mul_sum_residues hγ₁_lt hP_strip hΦ_diff
    hΦ_res hint1 hint2 hvanish
  have hsum_split : ∑ w₀ ∈ P₁ ∪ P₂, resFn w₀ =
      (∑ n ∈ Finset.range N₁, example4Res1 r s u n) +
        ∑ m ∈ Finset.range N₂, example4Res2 r s u m := by
    rw [Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image (fun a _ b _ hab ↦ Nat.cast_injective (neg_inj.mp hab))]
      exact Finset.sum_congr rfl fun n _ ↦ hresFn_P₁ n
    · rw [Finset.sum_image (fun a _ b _ hab ↦ by
        have h1 : (a : ℂ) / (r : ℂ) = (b : ℂ) / (r : ℂ) := by linear_combination -2 * hab
        exact Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hr0)
          (by simpa [div_eq_mul_inv] using h1)))]
      exact Finset.sum_congr rfl fun m _ ↦ hresFn_P₂ m
  rw [mellinKernelLogAt_def, mellinKernelLogAt_def, ← mul_sub]
  exact hres_thm.trans hsum_split

private lemma example4_shifted_integral_tendsto_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {s u : ℂ} (hu : |u.im| < Real.pi / 2 + 2 * Real.pi * ((p : ℝ) / (q : ℝ)))
    {γ_k : ℕ → ℝ} (hγ_bot : Tendsto γ_k atTop atBot)
    (hdist_nat : ∀ k n : ℕ, 1 / (8 * (p : ℝ)) ≤ |γ_k k - -(n : ℝ)|)
    (hdist_sin : ∀ k : ℕ, ∀ m : ℤ,
      1 / (8 * (p : ℝ)) ≤ |γ_k k - (s.re - (m : ℝ) / ((p : ℝ) / (q : ℝ))) / 2|) :
    Tendsto (fun k : ℕ ↦ mellinKernelLogAt (ratCosecKernel ((p : ℝ) / (q : ℝ))) (γ_k k) s u)
      atTop (𝓝 0) := by
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hr : 0 < r := div_pos hp_pos (by exact_mod_cast hq)
  set d : ℝ := 1 / (8 * (p : ℝ))
  have hd : 0 < d := by positivity
  have hd_half : d ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    dsimp only [d]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set δ : ℝ := Real.pi / 2 + 2 * Real.pi * r - |u.im|
  have hδ : 0 < δ := sub_pos.mpr hu
  obtain ⟨C_Gn, hC_Gn, hGamma_neg⟩ := exists_norm_Gamma_neg_shift_le hd hd_half
  obtain ⟨C_rat, hC_rat, hrat_shift⟩ := example4_ratCosec_shift_bound hr hd s
  obtain ⟨C_dec, _, hdec⟩ := exists_rpow_mul_exp_neg_le_cosec (1 / 2 : ℝ) hδ
  have hint_dec : Integrable (fun y : ℝ ↦
      (1 + |y|) ^ (1 / 2 : ℝ) * Real.exp (-δ * |y|)) volume := by
    refine ((integrable_exp_neg_mul_abs_cosec (half_pos hδ)).const_mul C_dec).mono'
      (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdec y
  set B_u : ℝ := Real.exp |u.re|
  set I_dec : ℝ := ∫ y : ℝ, (1 + |y|) ^ (1 / 2 : ℝ) * Real.exp (-δ * |y|)
  set K_sh : ℝ := (2 * Real.pi)⁻¹ * (C_Gn * C_rat * B_u / d * I_dec)
  have hbound : ∀ᶠ k in atTop,
      ‖mellinKernelLogAt (ratCosecKernel r) (γ_k k) s u‖ ≤
        K_sh * (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ)) := by
    filter_upwards [hγ_bot.eventually (Iio_mem_atBot (0 : ℝ))] with k hk0
    have hpt : ∀ y : ℝ, ‖example4Integrand r s u ((γ_k k : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (C_Gn * C_rat * B_u / d * (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ))) *
          ((1 + |y|) ^ (1 / 2 : ℝ) * Real.exp (-δ * |y|)) := by
      intro y
      have hG := hGamma_neg (γ_k k) hk0 (hdist_nat k) y
      have hR := hrat_shift (γ_k k) (hdist_sin k) y
      have hE : ‖Complex.exp (-(((γ_k k : ℂ) + (y : ℂ) * Complex.I) * u))‖ ≤
          B_u * B_u ^ (Nat.floor (-γ_k k)) * Real.exp (|u.im| * |y|) := by
        rw [Complex.norm_exp]
        have hre : (-(((γ_k k : ℂ) + (y : ℂ) * Complex.I) * u)).re =
            -(γ_k k) * u.re + y * u.im := by simp; ring
        rw [hre]
        have hfl : -γ_k k ≤ (Nat.floor (-γ_k k) : ℝ) + 1 := (Nat.lt_floor_add_one _).le
        have h1 : -(γ_k k) * u.re ≤ |u.re| + (Nat.floor (-γ_k k) : ℝ) * |u.re| := by
          calc -(γ_k k) * u.re ≤ (-γ_k k) * |u.re| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
            _ ≤ ((Nat.floor (-γ_k k) : ℝ) + 1) * |u.re| :=
                mul_le_mul_of_nonneg_right hfl (abs_nonneg _)
            _ = |u.re| + (Nat.floor (-γ_k k) : ℝ) * |u.re| := by ring
        have h2 : y * u.im ≤ |u.im| * |y| :=
          (le_abs_self _).trans (by rw [abs_mul, mul_comm])
        calc Real.exp (-(γ_k k) * u.re + y * u.im)
            ≤ Real.exp ((|u.re| + (Nat.floor (-γ_k k) : ℝ) * |u.re|) + |u.im| * |y|) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = B_u * B_u ^ (Nat.floor (-γ_k k)) * Real.exp (|u.im| * |y|) := by
              rw [Real.exp_add, Real.exp_add, ← Real.exp_nat_mul]
      calc ‖example4Integrand r s u ((γ_k k : ℂ) + (y : ℂ) * Complex.I)‖
          = ‖Complex.Gamma ((γ_k k : ℂ) + (y : ℂ) * Complex.I)‖ *
              ‖ratCosecKernel r (2 * ((γ_k k : ℂ) + (y : ℂ) * Complex.I) - s)‖ *
              ‖Complex.exp (-(((γ_k k : ℂ) + (y : ℂ) * Complex.I) * u))‖ := by
            simp only [example4Integrand, norm_mul]
        _ ≤ (C_Gn * (1 + |y|) ^ (1 / 2 : ℝ) * Real.exp (-(Real.pi * |y| / 2)) /
              (d * ((Nat.floor (-γ_k k))! : ℝ))) *
              (C_rat * Real.exp (-2 * Real.pi * r * |y|)) *
              (B_u * B_u ^ (Nat.floor (-γ_k k)) * Real.exp (|u.im| * |y|)) :=
            mul_le_mul (mul_le_mul hG hR (norm_nonneg _) (by positivity)) hE
              (norm_nonneg _) (by positivity)
        _ = (C_Gn * C_rat * B_u / d *
              (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ))) *
              ((1 + |y|) ^ (1 / 2 : ℝ) * Real.exp (-δ * |y|)) := by
            have he : Real.exp (-(Real.pi * |y| / 2)) * Real.exp (-2 * Real.pi * r * |y|) *
                Real.exp (|u.im| * |y|) = Real.exp (-δ * |y|) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [δ]; ring
            calc _ = (C_Gn * C_rat * B_u / d *
                    (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ))) *
                    ((1 + |y|) ^ (1 / 2 : ℝ) * (Real.exp (-(Real.pi * |y| / 2)) *
                      Real.exp (-2 * Real.pi * r * |y|) * Real.exp (|u.im| * |y|))) := by ring
              _ = _ := by rw [he]
    rw [mellinKernelLogAt_def, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hint_le : ‖∫ y : ℝ, example4Integrand r s u ((γ_k k : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (C_Gn * C_rat * B_u / d * (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ))) *
          I_dec := by
      calc ‖∫ y : ℝ, example4Integrand r s u ((γ_k k : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ ∫ y : ℝ, ‖example4Integrand r s u ((γ_k k : ℂ) + (y : ℂ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, (C_Gn * C_rat * B_u / d *
              (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ))) *
              ((1 + |y|) ^ (1 / 2 : ℝ) * Real.exp (-δ * |y|)) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hint_dec.const_mul _) (Eventually.of_forall hpt)
        _ = (C_Gn * C_rat * B_u / d *
              (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ))) * I_dec :=
            integral_const_mul _ _
    calc (2 * Real.pi)⁻¹ *
            ‖∫ y : ℝ, example4Integrand r s u ((γ_k k : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * ((C_Gn * C_rat * B_u / d *
            (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ))) * I_dec) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = K_sh * (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ)) := by
          simp only [K_sh]; ring
  have hfl_top : Tendsto (fun k : ℕ ↦ Nat.floor (-γ_k k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K₀, hK₀⟩ := (tendsto_atBot.mp hγ_bot (-(M : ℝ))).exists_forall_of_atTop
    exact ⟨K₀, fun k hk ↦ Nat.le_floor (by linarith [hK₀ k hk])⟩
  have hpow_zero : Tendsto
      (fun k : ℕ ↦ K_sh * (B_u ^ (Nat.floor (-γ_k k)) / ((Nat.floor (-γ_k k))! : ℝ)))
      atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial B_u).tendsto_atTop_zero.comp hfl_top
    simpa only [mul_zero, Function.comp_apply] using h0.const_mul K_sh
  exact squeeze_zero_norm' hbound hpow_zero

/-! ### Section 3: Example 4 Double-Series Theorems -/

/-- **Example 4** double-series representation (equation (17) of `arXiv:2312.03261v2`) for any
positive rational `r = p / q` (`1 ≤ p`, `1 ≤ q`), `-1 / (2p) < Re s < 0`, `0 < γ < 1 / (4p)`,
and `|Im u| < π / 2 + 2πr`. -/
theorem example_4_seriesLog_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {s u : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_hi : γ < 1 / (4 * (p : ℝ)))
    (hu : |u.im| < Real.pi / 2 + 2 * Real.pi * ((p : ℝ) / (q : ℝ))) :
    mellinKernelLogAt (ratCosecKernel ((p : ℝ) / (q : ℝ))) γ s u =
      ratCosecFirstSeriesLog ((p : ℝ) / (q : ℝ)) s u +
        ratCosecSecondSeriesLog ((p : ℝ) / (q : ℝ)) s u := by
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hr : 0 < r := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  obtain ⟨γ_k, hγ_bot, _, hdist_nat, hdist_sin⟩ :=
    exists_contour_shift_seq_avoiding_poles hp hq s γ hγ_pos
  set N₁ : ℕ → ℕ := fun k ↦ Nat.floor (-γ_k k) + 1
  set N₂ : ℕ → ℕ := fun k ↦ Nat.floor (r * (s.re - 2 * γ_k k)) + 1
  have htend_zero := example4_shifted_integral_tendsto_zero hp hq hu hγ_bot hdist_nat hdist_sin
  have hN1_top : Tendsto N₁ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K₀, hK₀⟩ := (tendsto_atBot.mp hγ_bot (-(M : ℝ))).exists_forall_of_atTop
    exact ⟨K₀, fun k hk ↦ (Nat.le_floor (by linarith [hK₀ k hk])).trans (Nat.le_succ _)⟩
  have hN2_top : Tendsto N₂ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K₀, hK₀⟩ :=
      (tendsto_atBot.mp hγ_bot ((s.re - (M : ℝ) / r) / 2)).exists_forall_of_atTop
    refine ⟨K₀, fun k hk ↦ (Nat.le_floor ?_).trans (Nat.le_succ _)⟩
    exact (div_le_iff₀' hr).mp (by linarith [hK₀ k hk])
  have hsum1 : Summable (example4Res1 r s u) :=
    (summable_ratCosecFirstSeriesLog_term hp hq hs_lo hs_hi u).mul_left _
  have hsum2 : Summable (example4Res2 r s u) :=
    (summable_ratCosecSecondSeriesLog_term hp hq hs_lo hs_hi u).mul_left _
  have htend_rhs : Tendsto (fun k : ℕ ↦
      (∑ n ∈ Finset.range (N₁ k), example4Res1 r s u n) +
        ∑ m ∈ Finset.range (N₂ k), example4Res2 r s u m)
      atTop (𝓝 (ratCosecFirstSeriesLog r s u + ratCosecSecondSeriesLog r s u)) := by
    have h1 : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range (N₁ k), example4Res1 r s u n)
        atTop (𝓝 (ratCosecFirstSeriesLog r s u)) := by
      have hts := hsum1.hasSum.tendsto_sum_nat.comp hN1_top
      have heq : ∑' n : ℕ, example4Res1 r s u n = ratCosecFirstSeriesLog r s u := by
        rw [ratCosecFirstSeriesLog_def, ← tsum_mul_left]; rfl
      rwa [heq] at hts
    have h2 : Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.range (N₂ k), example4Res2 r s u m)
        atTop (𝓝 (ratCosecSecondSeriesLog r s u)) := by
      have hts := hsum2.hasSum.tendsto_sum_nat.comp hN2_top
      have heq : ∑' m : ℕ, example4Res2 r s u m = ratCosecSecondSeriesLog r s u := by
        rw [ratCosecSecondSeriesLog_def, ← tsum_mul_left]; rfl
      rwa [heq] at hts
    exact h1.add h2
  have htend_lhs : Tendsto (fun k : ℕ ↦
      mellinKernelLogAt (ratCosecKernel r) γ s u -
        mellinKernelLogAt (ratCosecKernel r) (γ_k k) s u)
      atTop (𝓝 (mellinKernelLogAt (ratCosecKernel r) γ s u)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htend_zero
  have hev_eq : (fun k : ℕ ↦ mellinKernelLogAt (ratCosecKernel r) γ s u -
      mellinKernelLogAt (ratCosecKernel r) (γ_k k) s u) =ᶠ[atTop]
      fun k : ℕ ↦ (∑ n ∈ Finset.range (N₁ k), example4Res1 r s u n) +
        ∑ m ∈ Finset.range (N₂ k), example4Res2 r s u m := by
    filter_upwards [hγ_bot.eventually (Iio_mem_atBot (-1 / (2 * (p : ℝ))))] with k hk
    exact example4_contour_shift_eq hp hq hs_lo hs_hi hγ_pos hγ_hi hk
      (hdist_nat k) (hdist_sin k) hu
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr' hev_eq.symm)

/-- **Example 4** double-series representation for the canonical Kuznetsov kernel
`mellinKernelLog (1 / r) (ratCosecKernel r)` when `0 < r = p / q < 2`. -/
theorem example_4_mellinKernelLog_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr2 : (p : ℝ) / (q : ℝ) < 2) {s u : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0)
    (hu : |u.im| < Real.pi / 2 + 2 * Real.pi * ((p : ℝ) / (q : ℝ))) :
    mellinKernelLog (1 / ((p : ℝ) / (q : ℝ))) (ratCosecKernel ((p : ℝ) / (q : ℝ))) s u =
      ratCosecFirstSeriesLog ((p : ℝ) / (q : ℝ)) s u +
        ratCosecSecondSeriesLog ((p : ℝ) / (q : ℝ)) s u := by
  set r : ℝ := (p : ℝ) / (q : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr : 0 < r := div_pos hp_pos hq_pos
  set γ : ℝ := 1 / (8 * (p : ℝ))
  have hγ_pos : 0 < γ := by positivity
  have hγ_hi : γ < 1 / (4 * (p : ℝ)) := by
    dsimp only [γ]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hinv_r : 1 / (p : ℝ) ≤ 1 / r := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [r]; rw [one_div_div, div_le_div_iff₀ hp_pos hp_pos]; nlinarith
  have h2p : -1 / (2 * (p : ℝ)) = -(1 / (p : ℝ)) / 2 := by ring
  have h4p : 1 / (4 * (p : ℝ)) = (1 / (p : ℝ)) / 4 := by ring
  have h1p_pos : 0 < 1 / (p : ℝ) := by positivity
  have hdom : (s, u) ∈ kuznetsovLogDomain (1 / r) (-2 * Real.pi * r) := by
    rw [mem_kuznetsovLogDomain]
    exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  have hγ_mem : γ ∈ Set.Ioo (max 0 s.re / 2) ((1 / r + s.re) / 2) := by
    refine ⟨?_, ?_⟩
    · rw [max_eq_left hs_hi.le]; simpa using hγ_pos
    · linarith
  rw [mellinKernelLog_eq_at (isKuznetsovKernel_ratCosec hr hr2) hdom hγ_mem]
  exact example_4_seriesLog_eq hp hq hs_lo hs_hi hγ_pos hγ_hi hu

/-- Principal-branch **Example 4** double-series representation for `x ≠ 0` with
`|arg x| < π / 2 + 2πr` and `0 < r = p / q < 2`. -/
theorem example_4_mellinKernel_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr2 : (p : ℝ) / (q : ℝ) < 2) {s x : ℂ}
    (hs_lo : -1 / (2 * (p : ℝ)) < s.re) (hs_hi : s.re < 0)
    (hx : x ≠ 0) (hx_arg : |Complex.arg x| < Real.pi / 2 + 2 * Real.pi * ((p : ℝ) / (q : ℝ))) :
    mellinKernel (1 / ((p : ℝ) / (q : ℝ))) (ratCosecKernel ((p : ℝ) / (q : ℝ))) s x =
      ratCosecFirstSeries ((p : ℝ) / (q : ℝ)) s x +
        ratCosecSecondSeries ((p : ℝ) / (q : ℝ)) s x := by
  have hu : |(Complex.log x).im| < Real.pi / 2 + 2 * Real.pi * ((p : ℝ) / (q : ℝ)) := by
    rwa [Complex.log_im]
  rw [mellinKernel_def, example_4_mellinKernelLog_eq hp hq hr2 hs_lo hs_hi hu]
  congr 1
  · rw [ratCosecFirstSeriesLog_def, ratCosecFirstSeries_def, Complex.exp_log hx]
  · rw [ratCosecSecondSeriesLog_def, ratCosecSecondSeries_def]
    have h1 : Complex.exp (-s * Complex.log x / 2) = x ^ (-s / 2) := by
      rw [Complex.cpow_def_of_ne_zero hx]; congr 1; ring
    rw [h1]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have h2 : Complex.exp ((m : ℂ) / (2 * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)) * Complex.log x) =
        x ^ ((m : ℂ) / (2 * (((p : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero hx]; congr 1; ring
    rw [h2]

end Papers.arxiv_2312_03261
