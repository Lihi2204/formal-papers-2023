module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, Zenan Šabanac,
   "Discrete Bessel functions and discrete wave equation", arXiv:2306.14656v1,
   https://arxiv.org/abs/2306.14656v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14656.Defs
public import Papers.arxiv_2306_14656.GeneratingFunctions

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Papers.arxiv_2306_14656.DoubleBinomial
import TauCeti.Analysis.Complex.Sqrt

/-!
# Discrete Laplace Transforms of Forward and Backward Discrete Bessel Functions

Formalization of Theorem 1.3 (`\label{thm: Laplace tr}`) and Section 4.3 of *Discrete Bessel
functions and discrete wave equation* (`arXiv:2306.14656` by Amar Bašić, Lejla Smajlović, and
Zenan Šabanac) on their exact convergence domains, together with formal counterexample theorems
documenting all statement discrepancies in Theorem 1.3 and Section 4.3:

1. **Forward discrete Laplace transforms** (`laplaceForward_discreteI`, `laplaceForward_discreteJ`,
   `laplaceForward_discreteJ_of_im_zero`):
   - $\mathcal{L}_{\partial_t}\{I_n^c\}(z)$ on $\max(\|1 - c\|, \|1 + c\|) < \|1 + z\|$ and
     $|c.\mathrm{re}| < z.\mathrm{re}$.
   - $\mathcal{L}_{\partial_t}\{J_n^c\}(z)$ on $\max(\|1 - ic\|, \|1 + ic\|) < \|1 + z\|$ and
     $|c.\mathrm{im}| < z.\mathrm{re}$ (which equals $\sqrt{1 + \|c\|^2} < \|1 + z\|$ and
     $0 < z.\mathrm{re}$ for real $c \neq 0$).
2. **Backward discrete Laplace transforms** (`laplaceBackward_backDiscreteI`,
   `laplaceBackward_backDiscreteI_zero`, `laplaceBackward_backDiscreteJ`,
   `laplaceBackward_backDiscreteJ_of_im_zero`, `laplaceBackward_backDiscreteJ_zero`):
   - $\mathcal{L}_{\overline{\partial}_t}\{\overline{I}_n^c\}(z)$ on
     $\|1 - z\| < \min(\|1 - c\|, \|1 + c\|)$ ($|c.\mathrm{re}| < 1$, $1 - z \neq 0$), with the
     $t = 0$ pole $(1 - z)^{-1}$ at $n = 0$.
   - $\mathcal{L}_{\overline{\partial}_t}\{\overline{J}_n^c\}(z)$ on
     $\|1 - z\| < \min(\|1 - ic\|, \|1 + ic\|)$ ($|c.\mathrm{im}| < 1$, $1 - z \neq 0$, reducing to
     $\|1 - z\| < \sqrt{1 + \|c\|^2}$ for real $c \neq 0$), with the $t = 0$ pole $(1 - z)^{-1}$
     at $n = 0$.
3. **Sharpness and statement-discrepancy counterexamples**:
   - $n = 0$ backward Laplace transform and generating function counterexamples
     (`laplaceBackward_backDiscreteJ_zero_counterexample`,
     `laplaceBackward_backDiscreteI_zero_counterexample`,
     `hasSum_backDiscreteJ_zero_genFunc_counterexample`,
     `hasSum_backDiscreteI_zero_genFunc_counterexample`).
   - Exact convergence radius $1 / \max(\|1 - ic\|, \|1 + ic\|)$ and non-real $c$ counterexamples
     (`not_summable_discreteJ_zero_genFunc_of_gt_radius`, `discreteJ_abs_bound_counterexample`,
     `not_summable_discreteJ_genFunc_at_I`,
     `laplaceForward_discreteJ_complex_radius_counterexample`).
   - Left-half-plane and split-root principal-branch counterexamples
     (`laplaceForward_discreteJ_neg_halfPlane_counterexample`,
     `hasSum_discreteJ_genFunc_neg_re_counterexample`,
     `hasSum_backDiscreteI_genFunc_neg_re_counterexample`,
     `hasSum_backDiscreteJ_genFunc_neg_re_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Complex Filter Finset Topology
open scoped Nat NNReal ENNReal

/-! ### 1. Right-Half-Plane Principal Square-Root Factoring -/

section Helpers

private lemma sqrt_mul_rightHalf_eq {c z : ℂ} (hre : |c.re| < z.re) :
    Complex.sqrt ((1 + z)⁻¹ ^ 2 * (z ^ 2 - c ^ 2)) = (1 + z)⁻¹ * Complex.sqrt (z ^ 2 - c ^ 2) := by
  have hz_re : 0 < z.re := lt_of_le_of_lt (abs_nonneg c.re) hre
  have h1z_re : 0 < (1 + z).re := by simp only [add_re, one_re]; linarith
  have h1z_ne : 1 + z ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at h1z_re; exact lt_irrefl 0 h1z_re
  obtain ⟨hslit, hinner⟩ := re_mul_sqrt_sub_sq_pos hre
  set S := Complex.sqrt (z ^ 2 - c ^ 2)
  have hS_sq : S ^ 2 = z ^ 2 - c ^ 2 := Complex.sq_sqrt (z ^ 2 - c ^ 2)
  have hS_re : 0 < S.re := (Complex.sqrt_re_pos_iff _).mpr hslit
  refine complex_sqrt_eq_of_sq_eq (by rw [mul_pow, hS_sq]) (Or.inl ?_)
  rw [Complex.inv_def, Complex.ofReal_inv, ← div_eq_mul_inv, div_mul_eq_mul_div,
    Complex.div_ofReal_re]
  refine div_pos ?_ (Complex.normSq_pos.mpr h1z_ne)
  simp only [mul_re, conj_re, conj_im, add_re, add_im, one_re, one_im, zero_add]
  linarith

private lemma laplaceBackward_eq_of_hasSum {f : ℕ → ℂ} {z S : ℂ} (hz1 : 1 - z ≠ 0)
    (hgen : HasSum (fun t : ℕ ↦ f t * (1 - z) ^ t) S) :
    laplaceBackward f z = S * (1 - z)⁻¹ := by
  have hmul := hgen.mul_right ((1 - z)⁻¹)
  have hterm :
      (fun t : ℕ ↦ f t * (1 - z) ^ t * (1 - z)⁻¹) =
        (fun t : ℕ ↦ f t * (1 - z) ^ ((t : ℤ) - 1)) := by
    ext t; rw [zpow_sub_one₀ hz1, zpow_natCast]; ring
  rw [hterm] at hmul
  rw [laplaceBackward_def, hmul.tsum_eq]

private lemma norm_one_sub_add_I_mul_of_im_zero {c : ℂ} (hc_im : c.im = 0) :
    ‖1 - Complex.I * c‖ = Real.sqrt (1 + ‖c‖ ^ 2) ∧
      ‖1 + Complex.I * c‖ = Real.sqrt (1 + ‖c‖ ^ 2) := by
  have hnsq : ‖c‖ ^ 2 = c.re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hc_im]; ring
  constructor
  · rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnsq]
    congr 1; simp [sub_re, sub_im, mul_re, mul_im, hc_im]; ring
  · rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hnsq]
    congr 1; simp [add_re, add_im, mul_re, mul_im, hc_im]; ring

end Helpers

/-! ### 2. Discrete Laplace Transforms (Theorem 1.3) -/

section LaplaceTransforms

/-- **Theorem 1.3 (`\eqref{eq. Lapl I}` for `\mathcal{L}_{\partial_t}`)**: for `n : ℕ`, `c ≠ 0`,
and `z : ℂ` in the right half-plane `|c.re| < z.re` outside both singularities
`max ‖1 - c‖ ‖1 + c‖ < ‖1 + z‖`,
$$\mathcal{L}_{\partial_t}\{I_n^c\}(z) =
  \frac{c^{-n} (z - \sqrt{z^2 - c^2})^n}{\sqrt{z^2 - c^2}}.$$ -/
theorem laplaceForward_discreteI (n : ℕ) {c z : ℂ} (hc : c ≠ 0) (hre : |c.re| < z.re)
    (hz : max ‖1 - c‖ ‖1 + c‖ < ‖1 + z‖) :
    laplaceForward (fun t : ℕ ↦ discreteI n c t) z =
      c ^ (-(n : ℤ)) * (z - Complex.sqrt (z ^ 2 - c ^ 2)) ^ n /
        Complex.sqrt (z ^ 2 - c ^ 2) := by
  have hmax_ge1 : 1 ≤ max ‖1 - c‖ ‖1 + c‖ := one_le_max_norm_one_sub_add c
  have h1z_gt1 : 1 < ‖1 + z‖ := lt_of_le_of_lt hmax_ge1 hz
  have h1z_ne : 1 + z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1z_gt1; linarith
  have hw_norm : ‖(1 + z)⁻¹‖ < 1 / max ‖1 - c‖ ‖1 + c‖ := by
    rw [norm_inv, one_div]; exact inv_strictAnti₀ (by linarith) hz
  have hgen := (hasSum_discreteI_genFunc n hc hw_norm).mul_right ((1 + z)⁻¹)
  have hterm :
      (fun t : ℕ ↦ discreteI n c t * (1 + z)⁻¹ ^ t * (1 + z)⁻¹) =
        (fun t : ℕ ↦ discreteI n c t / (1 + z) ^ (t + 1)) := by
    ext t; rw [pow_succ, div_eq_mul_inv, mul_inv, mul_assoc, inv_pow]
  rw [hterm] at hgen
  rw [laplaceForward_def, hgen.tsum_eq]
  have h1w : 1 - (1 + z)⁻¹ = z * (1 + z)⁻¹ := by field_simp [h1z_ne]; ring
  have hquad :
      (1 - (1 + z)⁻¹) ^ 2 - c ^ 2 * (1 + z)⁻¹ ^ 2 = (1 + z)⁻¹ ^ 2 * (z ^ 2 - c ^ 2) := by
    rw [h1w]; ring
  have hsqrt := sqrt_mul_rightHalf_eq hre
  rw [hquad, hsqrt, h1w]
  have hw_ne : (1 + z)⁻¹ ≠ 0 := inv_ne_zero h1z_ne
  have hbase :
      (z * (1 + z)⁻¹ - (1 + z)⁻¹ * Complex.sqrt (z ^ 2 - c ^ 2)) / (c * (1 + z)⁻¹) =
        c⁻¹ * (z - Complex.sqrt (z ^ 2 - c ^ 2)) := by
    field_simp [hc, hw_ne]
  rw [hbase, zpow_neg, zpow_natCast, mul_pow]
  field_simp [hw_ne]
  rw [one_div, ← mul_pow c⁻¹ (z - Complex.sqrt (z ^ 2 - c ^ 2)) n,
    ← mul_pow (c⁻¹ * (z - Complex.sqrt (z ^ 2 - c ^ 2))) c n]
  have hcancel :
      c⁻¹ * (z - Complex.sqrt (z ^ 2 - c ^ 2)) * c = z - Complex.sqrt (z ^ 2 - c ^ 2) := by
    rw [mul_right_comm, inv_mul_cancel₀ hc, one_mul]
  rw [hcancel]

/-- **Theorem 1.3 (`\eqref{eq. Lapl J}` for `\mathcal{L}_{\partial_t}`)**: for `n : ℕ`, `c ≠ 0`,
and `z : ℂ` in the right half-plane `|c.im| < z.re` outside the exact convergence boundary
`max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ < ‖1 + z‖`,
$$\mathcal{L}_{\partial_t}\{J_n^c\}(z) =
  \frac{c^{-n} (\sqrt{z^2 + c^2} - z)^n}{\sqrt{z^2 + c^2}}.$$ -/
theorem laplaceForward_discreteJ (n : ℕ) {c z : ℂ} (hc : c ≠ 0) (hre : |c.im| < z.re)
    (hz : max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ < ‖1 + z‖) :
    laplaceForward (fun t : ℕ ↦ discreteJ n c t) z =
      c ^ (-(n : ℤ)) * (Complex.sqrt (z ^ 2 + c ^ 2) - z) ^ n /
        Complex.sqrt (z ^ 2 + c ^ 2) := by
  have hic_ne : -Complex.I * c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc
  have hic_re : |(-Complex.I * c).re| < z.re := by simpa [mul_re] using hre
  have hmax_eq : max ‖1 - (-Complex.I * c)‖ ‖1 + (-Complex.I * c)‖ =
      max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ := by
    rw [show 1 - (-Complex.I * c) = 1 + Complex.I * c by ring,
      show 1 + (-Complex.I * c) = 1 - Complex.I * c by ring, max_comm]
  have hz' : max ‖1 - (-Complex.I * c)‖ ‖1 + (-Complex.I * c)‖ < ‖1 + z‖ := by rwa [hmax_eq]
  have hI := laplaceForward_discreteI n hic_ne hic_re hz'
  have hfun :
      (fun t : ℕ ↦ discreteJ n c t) =
        (fun t : ℕ ↦ Complex.I ^ n * discreteI n (-Complex.I * c) t) := by
    ext t; exact discreteJ_nat_eq_mul_discreteI n t c
  rw [hfun, laplaceForward_def]
  have hsum :
      (∑' t : ℕ, Complex.I ^ n * discreteI n (-Complex.I * c) t / (1 + z) ^ (t + 1)) =
        Complex.I ^ n * laplaceForward (fun t : ℕ ↦ discreteI n (-Complex.I * c) t) z := by
    rw [laplaceForward_def, ← tsum_mul_left]; refine tsum_congr fun t ↦ by ring
  rw [hsum, hI]
  have hquad : z ^ 2 - (-Complex.I * c) ^ 2 = z ^ 2 + c ^ 2 := by
    calc
      z ^ 2 - (-Complex.I * c) ^ 2 = z ^ 2 - ((-Complex.I) ^ 2) * c ^ 2 := by ring
      _ = z ^ 2 + c ^ 2 := by simp
  rw [hquad, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  have hinv : (-Complex.I * c)⁻¹ = Complex.I * c⁻¹ := by
    apply mul_left_cancel₀ hic_ne
    calc
      (-Complex.I * c) * (-Complex.I * c)⁻¹ = 1 := mul_inv_cancel₀ hic_ne
      _ = (-(Complex.I ^ 2)) * (c * c⁻¹) := by rw [Complex.I_sq, mul_inv_cancel₀ hc]; ring
      _ = (-Complex.I * c) * (Complex.I * c⁻¹) := by ring
  have hbase :
      Complex.I * ((-Complex.I * c)⁻¹ * (z - Complex.sqrt (z ^ 2 + c ^ 2))) =
        c⁻¹ * (Complex.sqrt (z ^ 2 + c ^ 2) - z) := by
    rw [hinv]
    calc
      Complex.I * (Complex.I * c⁻¹ * (z - Complex.sqrt (z ^ 2 + c ^ 2))) =
          Complex.I ^ 2 * (c⁻¹ * (z - Complex.sqrt (z ^ 2 + c ^ 2))) := by ring
      _ = c⁻¹ * (Complex.sqrt (z ^ 2 + c ^ 2) - z) := by rw [Complex.I_sq]; ring
  rw [← mul_div_assoc', ← inv_pow, ← mul_assoc (Complex.I ^ n),
    ← mul_pow Complex.I ((-Complex.I * c)⁻¹) n, mul_div_assoc',
    ← mul_pow (Complex.I * (-Complex.I * c)⁻¹) (z - Complex.sqrt (z ^ 2 + c ^ 2)) n,
    mul_assoc Complex.I, hbase, mul_pow, inv_pow]

/-- **Theorem 1.3 (`\eqref{eq. Lapl J}` for `\mathcal{L}_{\partial_t}`, real `c.im = 0`)**:
for real `c ≠ 0`, the exact exterior convergence condition reduces to
`Real.sqrt (1 + ‖c‖ ^ 2) < ‖1 + z‖` on `0 < z.re` (`main.tex`, line 1040). -/
theorem laplaceForward_discreteJ_of_im_zero (n : ℕ) {c z : ℂ} (hc : c ≠ 0) (hc_im : c.im = 0)
    (hre : 0 < z.re) (hz : Real.sqrt (1 + ‖c‖ ^ 2) < ‖1 + z‖) :
    laplaceForward (fun t : ℕ ↦ discreteJ n c t) z =
      c ^ (-(n : ℤ)) * (Complex.sqrt (z ^ 2 + c ^ 2) - z) ^ n /
        Complex.sqrt (z ^ 2 + c ^ 2) := by
  obtain ⟨h1, h2⟩ := norm_one_sub_add_I_mul_of_im_zero hc_im
  exact laplaceForward_discreteJ n hc (by simpa [hc_im] using hre) (by rwa [h1, h2, max_self])

/-- **Theorem 1.3 (`\eqref{eq. Lapl I}` for `\mathcal{L}_{\overline{\partial}_t}`)** for `1 ≤ n`,
`c ≠ 0`, `|c.re| < 1`, `1 - z ≠ 0`, and `‖1 - z‖ < min ‖1 - c‖ ‖1 + c‖`:
$$\mathcal{L}_{\overline{\partial}_t}\{\overline{I}_n^c\}(z) =
  \frac{c^{-n} (z - \sqrt{z^2 - c^2})^n}{\sqrt{z^2 - c^2}}.$$ -/
theorem laplaceBackward_backDiscreteI {n : ℕ} (hn : 1 ≤ n) {c z : ℂ} (hc0 : c ≠ 0)
    (hc1 : |c.re| < 1) (hz1 : 1 - z ≠ 0) (hz : ‖1 - z‖ < min ‖1 - c‖ ‖1 + c‖) :
    laplaceBackward (fun t : ℕ ↦ backDiscreteI n c t) z =
      c ^ (-(n : ℤ)) * (z - Complex.sqrt (z ^ 2 - c ^ 2)) ^ n /
        Complex.sqrt (z ^ 2 - c ^ 2) := by
  rw [laplaceBackward_eq_of_hasSum hz1 (hasSum_backDiscreteI_genFunc_of_one_le hn hc0 hc1 hz)]
  have h1w : 1 - (1 - z) = z := by ring
  rw [h1w, zpow_neg, zpow_natCast, div_pow]
  field_simp [hz1, hc0]

/-- **Backward discrete Laplace transform of `\overline{I}_0^c`** (including the `t = 0` pole
`(1 - z)⁻¹` omitted in Theorem 1.3):
$$\mathcal{L}_{\overline{\partial}_t}\{\overline{I}_0^c\}(z) =
  (1 - z)^{-1} + \frac{1}{\sqrt{z^2 - c^2}}.$$ -/
theorem laplaceBackward_backDiscreteI_zero {c z : ℂ} (hc0 : c ≠ 0) (hc1 : |c.re| < 1)
    (hz1 : 1 - z ≠ 0) (hz : ‖1 - z‖ < min ‖1 - c‖ ‖1 + c‖) :
    laplaceBackward (fun t : ℕ ↦ backDiscreteI 0 c t) z =
      (1 - z)⁻¹ + 1 / Complex.sqrt (z ^ 2 - c ^ 2) := by
  rw [laplaceBackward_eq_of_hasSum hz1 (hasSum_backDiscreteI_zero_genFunc hc0 hc1 hz)]
  have h1w : 1 - (1 - z) = z := by ring
  rw [h1w]
  field_simp [hz1]

/-- **Theorem 1.3 (`\eqref{eq. Lapl J}` for `\mathcal{L}_{\overline{\partial}_t}`)** for `1 ≤ n`,
`c ≠ 0`, `|c.im| < 1`, `1 - z ≠ 0`, and `‖1 - z‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖`:
$$\mathcal{L}_{\overline{\partial}_t}\{\overline{J}_n^c\}(z) =
  \frac{c^{-n} (\sqrt{z^2 + c^2} - z)^n}{\sqrt{z^2 + c^2}}.$$ -/
theorem laplaceBackward_backDiscreteJ {n : ℕ} (hn : 1 ≤ n) {c z : ℂ} (hc0 : c ≠ 0)
    (hc1 : |c.im| < 1) (hz1 : 1 - z ≠ 0)
    (hz : ‖1 - z‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    laplaceBackward (fun t : ℕ ↦ backDiscreteJ n c t) z =
      c ^ (-(n : ℤ)) * (Complex.sqrt (z ^ 2 + c ^ 2) - z) ^ n /
        Complex.sqrt (z ^ 2 + c ^ 2) := by
  rw [laplaceBackward_eq_of_hasSum hz1 (hasSum_backDiscreteJ_genFunc_of_one_le hn hc0 hc1 hz)]
  have h1w : (1 - z) - 1 = -z := by ring
  have hquad : (-z) ^ 2 + c ^ 2 = z ^ 2 + c ^ 2 := by ring
  rw [h1w, hquad, zpow_neg, zpow_natCast, div_pow]
  field_simp [hz1, hc0]
  rw [neg_add_eq_sub]

/-- **Theorem 1.3 (`\eqref{eq. Lapl J}` for `\mathcal{L}_{\overline{\partial}_t}`, real parameter
`c.im = 0`)**: for `1 ≤ n` and real `c ≠ 0`, `laplaceBackward` converges on the full punctured disk
`‖1 - z‖ < Real.sqrt (1 + ‖c‖ ^ 2)` (`1 - z ≠ 0`, `main.tex`, line 1072). -/
theorem laplaceBackward_backDiscreteJ_of_im_zero {n : ℕ} (hn : 1 ≤ n) {c z : ℂ} (hc0 : c ≠ 0)
    (hc_im : c.im = 0) (hz1 : 1 - z ≠ 0) (hz : ‖1 - z‖ < Real.sqrt (1 + ‖c‖ ^ 2)) :
    laplaceBackward (fun t : ℕ ↦ backDiscreteJ n c t) z =
      c ^ (-(n : ℤ)) * (Complex.sqrt (z ^ 2 + c ^ 2) - z) ^ n /
        Complex.sqrt (z ^ 2 + c ^ 2) := by
  obtain ⟨h1, h2⟩ := norm_one_sub_add_I_mul_of_im_zero hc_im
  exact laplaceBackward_backDiscreteJ hn hc0 (by simp [hc_im]) hz1 (by rwa [h1, h2, min_self])

/-- **Backward discrete Laplace transform of `\overline{J}_0^c`** (including the `t = 0` pole
`(1 - z)⁻¹` omitted in Theorem 1.3):
$$\mathcal{L}_{\overline{\partial}_t}\{\overline{J}_0^c\}(z) =
  (1 - z)^{-1} + \frac{1}{\sqrt{z^2 + c^2}}.$$ -/
theorem laplaceBackward_backDiscreteJ_zero {c z : ℂ} (hc0 : c ≠ 0) (hc1 : |c.im| < 1)
    (hz1 : 1 - z ≠ 0) (hz : ‖1 - z‖ < min ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖) :
    laplaceBackward (fun t : ℕ ↦ backDiscreteJ 0 c t) z =
      (1 - z)⁻¹ + 1 / Complex.sqrt (z ^ 2 + c ^ 2) := by
  rw [laplaceBackward_eq_of_hasSum hz1 (hasSum_backDiscreteJ_zero_genFunc hc0 hc1 hz)]
  have h1w : (1 - z) - 1 = -z := by ring
  have hquad : (-z) ^ 2 + c ^ 2 = z ^ 2 + c ^ 2 := by ring
  rw [h1w, hquad]
  field_simp [hz1]

end LaplaceTransforms

/-! ### 3. Sharpness and Statement-Discrepancy Counterexamples (Theorem 1.3 & Section 4.3) -/

section Counterexamples

/-- **Exact radius of convergence of `∑_{t=0}^∞ J_0^c(t) w^t`**: for any `c ≠ 0` and any `w₀ : ℂ`
strictly outside the closed disk `‖w₀‖ ≤ 1 / max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖`, the
generating series diverges (`¬ Summable`). -/
theorem not_summable_discreteJ_zero_genFunc_of_gt_radius {c w₀ : ℂ} (hc : c ≠ 0)
    (hw₀ : 1 / max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖ < ‖w₀‖) :
    ¬ Summable (fun t : ℕ ↦ discreteJ 0 c t * w₀ ^ t) := by
  intro hsumm
  set M : ℝ := max ‖1 - Complex.I * c‖ ‖1 + Complex.I * c‖
  have hM_ge1 : 1 ≤ M := one_le_max_norm_one_sub_add (Complex.I * c)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hR_pos : 0 < 1 / M := one_div_pos.mpr hM_pos
  have hw₀_pos : 0 < ‖w₀‖ := lt_trans hR_pos hw₀
  let p := FormalMultilinearSeries.ofScalars ℂ (fun t : ℕ ↦ discreteJ 0 c t)
  have hev_le : ∀ᶠ t in atTop, ‖p t‖ * (‖w₀‖₊ : ℝ) ^ t ≤ 1 := by
    have hlim : Tendsto (fun t : ℕ ↦ ‖discreteJ 0 c t * w₀ ^ t‖) atTop (𝓝 0) := by
      have h0 := (continuous_norm.tendsto (0 : ℂ)).comp hsumm.tendsto_atTop_zero
      rwa [norm_zero] at h0
    filter_upwards [(tendsto_order.mp hlim).2 1 zero_lt_one] with t ht
    change ‖discreteJ 0 c t * w₀ ^ t‖ < 1 at ht
    rw [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, ← norm_pow, ← norm_mul]
    exact ht.le
  have hrad_ge : (‖w₀‖₊ : ℝ≥0∞) ≤ p.radius := p.le_radius_of_eventually_le 1 hev_le
  let U : Set ℂ := Metric.ball 0 ‖w₀‖
  have hU_sub : U ⊆ Metric.eball (0 : ℂ) p.radius := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    have hlt : ENNReal.ofReal ‖u‖ < (‖w₀‖₊ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_lt_ofReal_iff hw₀_pos |>.mpr hu
    exact lt_of_lt_of_le hlt hrad_ge
  have hp_ana : AnalyticOnNhd ℂ p.sum U := p.analyticOnNhd.mono hU_sub
  let G : ℂ → ℂ := fun u ↦ (p.sum u) ^ 2 * ((u - 1) ^ 2 + c ^ 2 * u ^ 2) - 1
  have hG_ana : AnalyticOnNhd ℂ G U := by
    intro u hu
    have hp_u : AnalyticAt ℂ p.sum u := hp_ana u hu
    have hpoly_u : AnalyticAt ℂ (fun v : ℂ ↦ (v - 1) ^ 2 + c ^ 2 * v ^ 2) u :=
      ((analyticAt_id.sub analyticAt_const).pow 2).add
        (analyticAt_const.mul (analyticAt_id.pow 2))
    exact ((hp_u.pow 2).mul hpoly_u).sub analyticAt_const
  have hrad_pos : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.mpr (nnNorm_pos.mpr (norm_pos_iff.mp hw₀_pos))) hrad_ge
  have hG_ev : G =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR_pos] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu_U : u ∈ U := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hu hw₀
    have hp_sum := (p.hasFPowerSeriesOnBall hrad_pos).hasSum_sub (hU_sub hu_U)
    simp only [sub_zero, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hp_sum
    have hgen := hasSum_discreteJ_genFunc_unexpanded 0 hc hu
    simp only [pow_zero, mul_one] at hgen
    have heq_sum : p.sum u = 1 / Complex.sqrt ((u - 1) ^ 2 + c ^ 2 * u ^ 2) :=
      hp_sum.unique hgen
    have hslit : (u - 1) ^ 2 + c ^ 2 * u ^ 2 ∈ slitPlane := by
      have h := fwdDisk_slitPlane (d := Complex.I * c) hu
      simpa [show (1 - u) ^ 2 - (Complex.I * c) ^ 2 * u ^ 2 = (u - 1) ^ 2 + c ^ 2 * u ^ 2 by
        rw [mul_pow, Complex.I_sq]; ring] using h
    have hS_re : 0 < (Complex.sqrt ((u - 1) ^ 2 + c ^ 2 * u ^ 2)).re :=
      (Complex.sqrt_re_pos_iff _).mpr hslit
    have hS_ne : Complex.sqrt ((u - 1) ^ 2 + c ^ 2 * u ^ 2) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_re] at hS_re; exact lt_irrefl 0 hS_re
    have hsq_ne : (u - 1) ^ 2 + c ^ 2 * u ^ 2 ≠ 0 := slitPlane_ne_zero hslit
    dsimp [G]
    rw [heq_sum, div_pow, one_pow, Complex.sq_sqrt, one_div_mul_cancel hsq_ne, sub_self]
  have h0U : (0 : ℂ) ∈ U := Metric.mem_ball_self hw₀_pos
  have hG_zero := hG_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) ‖w₀‖).isPreconnected h0U hG_ev
  let d : ℂ := if ‖1 + Complex.I * c‖ ≤ ‖1 - Complex.I * c‖ then
      1 - Complex.I * c
    else
      1 + Complex.I * c
  have hd_norm : ‖d‖ = M := by
    dsimp [d, M]
    split_ifs with hle
    · exact (max_eq_left hle).symm
    · exact (max_eq_right (le_of_not_ge hle)).symm
  have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd_norm]; exact hM_pos.ne')
  have hu_mem : d⁻¹ ∈ U := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv, hd_norm, ← one_div]
    exact hw₀
  have hquad_zero : (d⁻¹ - 1) ^ 2 + c ^ 2 * (d⁻¹) ^ 2 = 0 := by
    have hfac : (d⁻¹ - 1) ^ 2 + c ^ 2 * (d⁻¹) ^ 2 =
        (1 - (1 - Complex.I * c) * d⁻¹) * (1 - (1 + Complex.I * c) * d⁻¹) := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (c ^ 2 * (d⁻¹) ^ 2) * hI2
    rw [hfac]
    dsimp [d] at hd_ne ⊢
    split_ifs with hle
    · have hne1 : 1 - Complex.I * c ≠ 0 := by simpa [hle] using hd_ne
      rw [mul_inv_cancel₀ hne1, sub_self, zero_mul]
    · have hne2 : 1 + Complex.I * c ≠ 0 := by simpa [hle] using hd_ne
      rw [mul_inv_cancel₀ hne2, sub_self, mul_zero]
  have hval := hG_zero hu_mem
  dsimp [G] at hval
  rw [hquad_zero, mul_zero, zero_sub] at hval
  exact neg_ne_zero.mpr one_ne_zero hval

/-- **Counterexample to `|J_n^c(t)| ≤ J_n^{|c|}(t)` for non-real `c` (`main.tex`, line 1016)**:
at `n = 0`, `c = i` (`‖c‖ = 1`), and `t = 2`, `J_0^i(2) = 3 / 2` whereas `J_0^1(2) = 1 / 2`. -/
theorem discreteJ_abs_bound_counterexample :
    discreteJ 0 Complex.I 2 = 3 / 2 ∧
      discreteJ 0 (‖Complex.I‖ : ℂ) 2 = 1 / 2 ∧
      ¬ ‖discreteJ 0 Complex.I 2‖ ≤ ‖discreteJ 0 (‖Complex.I‖ : ℂ) 2‖ := by
  have hI : discreteJ 0 Complex.I (2 : ℕ) = 3 / 2 := by
    rw [discreteJ_nat_eq_mul_discreteI 0 2 Complex.I, pow_zero, one_mul,
      show -Complex.I * Complex.I = (1 : ℂ) by simp, discreteI_nat_eq_sum]
    simp only [zero_le, ↓reduceIte, tsub_zero, Nat.reduceDiv, Nat.reduceAdd,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have h1 : discreteJ 0 (‖Complex.I‖ : ℂ) (2 : ℕ) = 1 / 2 := by
    rw [Complex.norm_I, Complex.ofReal_one, discreteJ_nat_eq_mul_discreteI 0 2 1, pow_zero,
      one_mul, mul_one, discreteI_nat_eq_sum]
    simp only [zero_le, ↓reduceIte, tsub_zero, Nat.reduceDiv, Nat.reduceAdd,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [show (-Complex.I / 2) ^ (0 + 2 * 1) = -1 / 4 by
      rw [show 0 + 2 * 1 = 2 from rfl, div_pow, neg_sq, Complex.I_sq]; norm_num]
    norm_num
  refine ⟨by simpa using hI, by simpa using h1, ?_⟩
  have hI' : discreteJ 0 Complex.I 2 = 3 / 2 := by simpa using hI
  have h1' : discreteJ 0 (‖Complex.I‖ : ℂ) 2 = 1 / 2 := by simpa using h1
  rw [hI', h1']
  have hn1 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  rw [hn1, hn2]
  norm_num

/-- **Counterexample to convergence radius `1 / √(1 + |c|^2)` for non-real `c` (`main.tex`,
line 1023)**: at `c = i` and `w = 3 / 5`, `‖w‖ = 3 / 5 < 1 / √2 = 1 / √(1 + ‖c‖^2)` yet
`∑_{t=0}^∞ J_0^i(t) w^t` diverges. -/
theorem not_summable_discreteJ_genFunc_at_I :
    ‖(3 / 5 : ℂ)‖ < 1 / Real.sqrt (1 + ‖Complex.I‖ ^ 2) ∧
      ¬ Summable (fun t : ℕ ↦ discreteJ 0 Complex.I t * (3 / 5 : ℂ) ^ t) := by
  have hw_norm : ‖(3 / 5 : ℂ)‖ = 3 / 5 := by
    rw [show (3 / 5 : ℂ) = ((3 / 5 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [hw_norm, Complex.norm_I]
    have hsq : (3 / 5 : ℝ) ^ 2 < (1 / Real.sqrt (1 + 1 ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  · refine not_summable_discreteJ_zero_genFunc_of_gt_radius Complex.I_ne_zero ?_
    have hmax : max ‖1 - Complex.I * Complex.I‖ ‖1 + Complex.I * Complex.I‖ = 2 := by
      rw [Complex.I_mul_I, show (1 : ℂ) - -1 = ((2 : ℝ) : ℂ) by norm_num,
        show (1 : ℂ) + -1 = 0 by ring, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        norm_zero]
      norm_num
    rw [hmax, hw_norm]
    norm_num

/-- **Counterexample to non-real `c` exterior condition `|1 + z| > √(1 + |c|^2)` in Section 4.3
(`main.tex`, line 1040)**: at `c = 1 + 2i` and `z = 21 / 10`, both `|c.im| = 2 < 21 / 10 = z.re`
and `√(1 + ‖c‖^2) = √6 < 31 / 10 = ‖1 + z‖` hold, yet the series defining
`laplaceForward (fun t : ℕ ↦ discreteJ 0 (1 + 2 * Complex.I) t) (21 / 10)` diverges and its `tsum`
does not equal `(z^2 + c^2)^{-1/2}`. -/
theorem laplaceForward_discreteJ_complex_radius_counterexample :
    let c : ℂ := 1 + 2 * Complex.I
    let z : ℂ := 21 / 10
    |c.im| < z.re ∧
      Real.sqrt (1 + ‖c‖ ^ 2) < ‖1 + z‖ ∧
      ¬ Summable (fun t : ℕ ↦ discreteJ 0 c t / (1 + z) ^ (t + 1)) ∧
      laplaceForward (fun t : ℕ ↦ discreteJ 0 c t) z ≠ 1 / Complex.sqrt (z ^ 2 + c ^ 2) := by
  intro c z
  have hc_im : c.im = 2 := by simp [c]
  have hz_re : z.re = 21 / 10 := by norm_num [z]
  have hc_nsq : ‖c‖ ^ 2 = 5 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num [c]
  have h1z_eq : 1 + z = ((31 / 10 : ℝ) : ℂ) := by norm_num [z]
  have h1z_norm : ‖1 + z‖ = 31 / 10 := by
    rw [h1z_eq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hdiv : ¬ Summable (fun t : ℕ ↦ discreteJ 0 c t / (1 + z) ^ (t + 1)) := by
    intro hs
    have h1z_ne : 1 + z ≠ 0 := by rw [h1z_eq]; norm_num
    have hs' : Summable (fun t : ℕ ↦ discreteJ 0 c t * ((1 + z)⁻¹) ^ t) := by
      refine (hs.mul_right (1 + z)).congr fun t ↦ ?_
      rw [pow_succ, div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ h1z_ne,
        mul_one, inv_pow]
    refine not_summable_discreteJ_zero_genFunc_of_gt_radius
      (by intro h0; have := congrArg Complex.im h0; simp [c] at this) ?_ hs'
    have h1 : ‖1 - Complex.I * c‖ = Real.sqrt 10 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 1; simp [c, sub_re, sub_im, mul_re, mul_im]; norm_num
    have h2 : ‖1 + Complex.I * c‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 1; simp [c, add_re, add_im, mul_re, mul_im]; norm_num
    have hle : Real.sqrt 2 ≤ Real.sqrt 10 := Real.sqrt_le_sqrt (by norm_num)
    rw [h1, h2, max_eq_left hle, norm_inv, h1z_norm]
    have hsq : (1 / Real.sqrt 10) ^ 2 < ((31 / 10 : ℝ)⁻¹) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
  refine ⟨by rw [hc_im, hz_re]; norm_num, ?_, hdiv, ?_⟩
  · rw [hc_nsq, h1z_norm]
    have hsq : (Real.sqrt (1 + 5)) ^ 2 < (31 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
  · rw [laplaceForward_def, tsum_eq_zero_of_not_summable hdiv]
    intro heq
    have hne : (1 / Complex.sqrt (z ^ 2 + c ^ 2)) ≠ 0 := by
      refine one_div_ne_zero ?_
      intro hs0
      have hsq := Complex.sq_sqrt (z ^ 2 + c ^ 2)
      rw [hs0, zero_pow two_ne_zero] at hsq
      have him := congrArg Complex.im hsq
      simp [c, z, sq, mul_im] at him
      norm_num at him
    exact hne heq.symm

/-- **Counterexample to Theorem 1.3 (`\eqref{eq. Lapl J}`) at `n = 0` (`main.tex`,
lines 291–300)**: at `c = 1 / 2` and `z = 3 / 4` (where `‖1 - z‖ = 1 / 4 < √(5 / 4)` and
`‖1 + z‖ = 7 / 4 > √(5 / 4)`), `\mathcal{L}_{\overline{\partial}_t}\{\overline{J}_0^c\}(z)` differs
from both `(z^2 + c^2)^{-1/2}` and `\mathcal{L}_{\partial_t}\{J_0^c\}(z)` by the omitted `t = 0`
pole `(1 - z)^{-1} = 4`. -/
theorem laplaceBackward_backDiscreteJ_zero_counterexample :
    laplaceBackward (fun t : ℕ ↦ backDiscreteJ 0 (1 / 2) t) (3 / 4) ≠
        (1 / 2 : ℂ) ^ (-(0 : ℤ)) *
          (Complex.sqrt ((3 / 4 : ℂ) ^ 2 + (1 / 2) ^ 2) - (3 / 4)) ^ 0 /
          Complex.sqrt ((3 / 4 : ℂ) ^ 2 + (1 / 2) ^ 2) ∧
      laplaceBackward (fun t : ℕ ↦ backDiscreteJ 0 (1 / 2) t) (3 / 4) ≠
        laplaceForward (fun t : ℕ ↦ discreteJ 0 (1 / 2) t) (3 / 4) := by
  have hc0 : (1 / 2 : ℂ) ≠ 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by norm_num)
  have hc_im : (1 / 2 : ℂ).im = 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  have hc1 : |(1 / 2 : ℂ).im| < 1 := by rw [hc_im]; norm_num
  have hz1 : (1 : ℂ) - 3 / 4 ≠ 0 := by
    rw [show (1 : ℂ) - 3 / 4 = ((1 / 4 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by norm_num)
  have hz_back : ‖(1 : ℂ) - 3 / 4‖ <
      min ‖1 - Complex.I * (1 / 2 : ℂ)‖ ‖1 + Complex.I * (1 / 2 : ℂ)‖ := by
    have hnorm : ‖(1 : ℂ) - 3 / 4‖ = 1 / 4 := by
      rw [show (1 : ℂ) - 3 / 4 = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have hge : 1 - |(1 / 2 : ℂ).im| ≤
        min ‖1 - Complex.I * (1 / 2 : ℂ)‖ ‖1 + Complex.I * (1 / 2 : ℂ)‖ :=
      sub_im_le_min_norm (1 / 2)
    rw [hc_im, abs_zero, sub_zero] at hge
    linarith
  have hback := laplaceBackward_backDiscreteJ_zero hc0 hc1 hz1 hz_back
  have hfwd : laplaceForward (fun t : ℕ ↦ discreteJ 0 (1 / 2) t) (3 / 4) =
      (1 / 2 : ℂ) ^ (-(0 : ℤ)) *
        (Complex.sqrt ((3 / 4 : ℂ) ^ 2 + (1 / 2) ^ 2) - (3 / 4)) ^ 0 /
        Complex.sqrt ((3 / 4 : ℂ) ^ 2 + (1 / 2) ^ 2) := by
    have hz_re : 0 < (3 / 4 : ℂ).re := by
      rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      norm_num
    refine laplaceForward_discreteJ_of_im_zero 0 hc0 hc_im hz_re ?_
    have hc_n : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]; norm_num
    have hz_n : ‖(1 : ℂ) + 3 / 4‖ = 7 / 4 := by
      rw [show (1 : ℂ) + 3 / 4 = ((7 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [hc_n, hz_n]
    have hsq : (Real.sqrt (1 + 1 / 4)) ^ 2 < (7 / 4 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
  have hne : laplaceBackward (fun t : ℕ ↦ backDiscreteJ 0 (1 / 2) t) (3 / 4) ≠
      (1 / 2 : ℂ) ^ (-(0 : ℤ)) *
        (Complex.sqrt ((3 / 4 : ℂ) ^ 2 + (1 / 2) ^ 2) - (3 / 4)) ^ 0 /
        Complex.sqrt ((3 / 4 : ℂ) ^ 2 + (1 / 2) ^ 2) := by
    rw [hback]
    simp only [zpow_neg, zpow_zero, inv_one, pow_zero, one_mul]
    intro heq
    exact inv_ne_zero hz1 (by linear_combination heq)
  exact ⟨hne, by rwa [hfwd]⟩

/-- **Counterexample to Theorem 1.3 (`\eqref{eq. Lapl I}`) at `n = 0` (`main.tex`,
lines 301–305)**: at `c = 1 / 2` and `z = 3 / 4` (where `‖1 - z‖ = 1 / 4 < 1 / 2` and
`‖1 + z‖ = 7 / 4 > 3 / 2`, `|c.re| = 1 / 2 < 3 / 4 = z.re`),
`\mathcal{L}_{\overline{\partial}_t}\{\overline{I}_0^c\}(z)` differs from both
`(z^2 - c^2)^{-1/2}` and `\mathcal{L}_{\partial_t}\{I_0^c\}(z)` by `(1 - z)^{-1} = 4`. -/
theorem laplaceBackward_backDiscreteI_zero_counterexample :
    laplaceBackward (fun t : ℕ ↦ backDiscreteI 0 (1 / 2) t) (3 / 4) ≠
        (1 / 2 : ℂ) ^ (-(0 : ℤ)) *
          ((3 / 4 : ℂ) - Complex.sqrt ((3 / 4 : ℂ) ^ 2 - (1 / 2) ^ 2)) ^ 0 /
          Complex.sqrt ((3 / 4 : ℂ) ^ 2 - (1 / 2) ^ 2) ∧
      laplaceBackward (fun t : ℕ ↦ backDiscreteI 0 (1 / 2) t) (3 / 4) ≠
        laplaceForward (fun t : ℕ ↦ discreteI 0 (1 / 2) t) (3 / 4) := by
  have hc0 : (1 / 2 : ℂ) ≠ 0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by norm_num)
  have hc_re : (1 / 2 : ℂ).re = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hc1 : |(1 / 2 : ℂ).re| < 1 := by rw [hc_re]; norm_num
  have hz1 : (1 : ℂ) - 3 / 4 ≠ 0 := by
    rw [show (1 : ℂ) - 3 / 4 = ((1 / 4 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by norm_num)
  have h1c : ‖(1 : ℂ) - 1 / 2‖ = 1 / 2 := by
    rw [show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have h2c : ‖(1 : ℂ) + 1 / 2‖ = 3 / 2 := by
    rw [show (1 : ℂ) + 1 / 2 = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hz_back : ‖(1 : ℂ) - 3 / 4‖ < min ‖(1 : ℂ) - 1 / 2‖ ‖(1 : ℂ) + 1 / 2‖ := by
    rw [h1c, h2c, show (1 : ℂ) - 3 / 4 = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hback := laplaceBackward_backDiscreteI_zero hc0 hc1 hz1 hz_back
  have hfwd : laplaceForward (fun t : ℕ ↦ discreteI 0 (1 / 2) t) (3 / 4) =
      (1 / 2 : ℂ) ^ (-(0 : ℤ)) *
        ((3 / 4 : ℂ) - Complex.sqrt ((3 / 4 : ℂ) ^ 2 - (1 / 2) ^ 2)) ^ 0 /
        Complex.sqrt ((3 / 4 : ℂ) ^ 2 - (1 / 2) ^ 2) := by
    have hre : |(1 / 2 : ℂ).re| < (3 / 4 : ℂ).re := by
      rw [hc_re, show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      norm_num
    refine laplaceForward_discreteI 0 hc0 hre ?_
    rw [h1c, h2c, show (1 : ℂ) + 3 / 4 = ((7 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hne : laplaceBackward (fun t : ℕ ↦ backDiscreteI 0 (1 / 2) t) (3 / 4) ≠
      (1 / 2 : ℂ) ^ (-(0 : ℤ)) *
        ((3 / 4 : ℂ) - Complex.sqrt ((3 / 4 : ℂ) ^ 2 - (1 / 2) ^ 2)) ^ 0 /
        Complex.sqrt ((3 / 4 : ℂ) ^ 2 - (1 / 2) ^ 2) := by
    rw [hback]
    simp only [zpow_neg, zpow_zero, inv_one, pow_zero, one_mul]
    intro heq
    exact inv_ne_zero hz1 (by linear_combination heq)
  exact ⟨hne, by rwa [hfwd]⟩

/-- **Counterexample to `\overline{f}_0^c(w)` without `+ 1` (`main.tex`, line 1068)**: at
`c = 1 / 2` and `w = 1 / 4`, omitting the `t = 0` term `1` fails by `1`. -/
theorem hasSum_backDiscreteJ_zero_genFunc_counterexample :
    ¬ HasSum (fun t : ℕ ↦ backDiscreteJ 0 (1 / 2) t * (1 / 4 : ℂ) ^ t)
      (((1 / 4 : ℂ) / Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 + (1 / 2) ^ 2)) *
        (((1 / 4 : ℂ) - 1) / (1 / 2) +
          Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 / (1 / 2) ^ 2 + 1)) ^ 0) := by
  intro hbad
  have hc0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hc1 : |(1 / 2 : ℂ).im| < 1 := by norm_num
  have hw : ‖(1 / 4 : ℂ)‖ <
      min ‖1 - Complex.I * (1 / 2 : ℂ)‖ ‖1 + Complex.I * (1 / 2 : ℂ)‖ := by
    have hnorm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have hge := sub_im_le_min_norm (1 / 2 : ℂ)
    have him0 : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [him0, abs_zero, sub_zero] at hge
    linarith
  have htrue := hasSum_backDiscreteJ_zero_genFunc hc0 hc1 hw
  have heq := htrue.unique hbad
  simp only [pow_zero, mul_one] at heq
  exact one_ne_zero (by linear_combination heq)

/-- **Counterexample to `\overline{g}_0^c(w)` without `+ 1` (`main.tex`, line 1053)**: at
`c = 1 / 2` and `w = 1 / 4`, omitting the `t = 0` term `1` fails by `1`. -/
theorem hasSum_backDiscreteI_zero_genFunc_counterexample :
    ¬ HasSum (fun t : ℕ ↦ backDiscreteI 0 (1 / 2) t * (1 / 4 : ℂ) ^ t)
      (((1 / 4 : ℂ) / Complex.sqrt ((1 - (1 / 4 : ℂ)) ^ 2 - (1 / 2) ^ 2)) *
        ((1 - (1 / 4 : ℂ)) / (1 / 2) -
          Complex.sqrt (((1 - (1 / 4 : ℂ)) ^ 2 - (1 / 2) ^ 2) / (1 / 2) ^ 2)) ^ 0) := by
  intro hbad
  have hc0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hc1 : |(1 / 2 : ℂ).re| < 1 := by norm_num
  have hw : ‖(1 / 4 : ℂ)‖ < min ‖(1 : ℂ) - 1 / 2‖ ‖(1 : ℂ) + 1 / 2‖ := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) + 1 / 2 = ((3 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have htrue := hasSum_backDiscreteI_zero_genFunc hc0 hc1 hw
  have heq := htrue.unique hbad
  simp only [pow_zero, mul_one] at heq
  exact one_ne_zero (by linear_combination heq)

/-- **Split-root branch-cut counterexample for `\eqref{genfunc}` when `Re(c * w) < 0` (`main.tex`,
line 1032)**: at `n = 1`, `c = -1`, and `w = 1 / 4` (`‖w‖ < 1 / √2`), pulling `c * w = -1 / 4`
inside the principal square root flips the sign of the radical term. -/
theorem hasSum_discreteJ_genFunc_neg_re_counterexample :
    ¬ HasSum (fun t : ℕ ↦ discreteJ 1 (-1) t * (1 / 4 : ℂ) ^ t)
      ((1 / Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 + (-1 : ℂ) ^ 2 * (1 / 4) ^ 2)) *
        (((1 / 4 : ℂ) - 1) / ((-1 : ℂ) * (1 / 4)) +
          Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 / ((-1 : ℂ) ^ 2 * (1 / 4) ^ 2) + 1)) ^ 1) := by
  intro hbad
  have hc : (-1 : ℂ) ≠ 0 := by norm_num
  have hc_im : (-1 : ℂ).im = 0 := by norm_num
  have hw : ‖(1 / 4 : ℂ)‖ < 1 / Real.sqrt (1 + ‖(-1 : ℂ)‖ ^ 2) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), norm_neg, norm_one]
    have hsq : (1 / 4 : ℝ) ^ 2 < (1 / Real.sqrt (1 + 1 ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  have htrue := hasSum_discreteJ_genFunc_unexpanded_of_im_zero 1 hc hc_im hw
  have heq := htrue.unique hbad
  set X : ℂ := ((1 / 4 : ℂ) - 1) ^ 2 + (-1 : ℂ) ^ 2 * (1 / 4) ^ 2
  have hX_eq : X = ((5 / 8 : ℝ) : ℂ) := by dsimp [X]; norm_num
  have hS_eq : Complex.sqrt X = ((Real.sqrt (5 / 8) : ℝ) : ℂ) := by
    rw [hX_eq]
    exact complex_sqrt_eq_of_sq_eq (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)])
      (Or.inl (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by norm_num)))
  have hY_eq : ((1 / 4 : ℂ) - 1) ^ 2 / ((-1 : ℂ) ^ 2 * (1 / 4) ^ 2) + 1 = ((10 : ℝ) : ℂ) := by
    norm_num
  have hS2_eq : Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 / ((-1 : ℂ) ^ 2 * (1 / 4) ^ 2) + 1) =
      ((Real.sqrt 10 : ℝ) : ℂ) := by
    rw [hY_eq]
    exact complex_sqrt_eq_of_sq_eq (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)])
      (Or.inl (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by norm_num)))
  change (1 / Complex.sqrt X) * (((1 / 4 : ℂ) - 1 + Complex.sqrt X) / ((-1 : ℂ) * (1 / 4))) ^ 1 =
    (1 / Complex.sqrt X) *
      (((1 / 4 : ℂ) - 1) / ((-1 : ℂ) * (1 / 4)) +
        Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 / ((-1 : ℂ) ^ 2 * (1 / 4) ^ 2) + 1)) ^ 1 at heq
  rw [hS_eq, hS2_eq, pow_one, pow_one] at heq
  have hS_ne : ((Real.sqrt (5 / 8) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcancel := mul_left_cancel₀ (one_div_ne_zero hS_ne) heq
  have hre := congrArg Complex.re hcancel
  have hr1 : (((1 / 4 : ℂ) - 1 + ((Real.sqrt (5 / 8) : ℝ) : ℂ)) / ((-1 : ℂ) * (1 / 4))).re =
      3 - 4 * Real.sqrt (5 / 8) := by
    rw [show ((-1 : ℂ) * (1 / 4)) = ((-1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 4 : ℂ) - 1 = ((-3 / 4 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
    ring
  have hr2 : (((1 / 4 : ℂ) - 1) / ((-1 : ℂ) * (1 / 4)) + ((Real.sqrt 10 : ℝ) : ℂ)).re =
      3 + Real.sqrt 10 := by
    rw [show ((1 / 4 : ℂ) - 1) / ((-1 : ℂ) * (1 / 4)) = ((3 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_add, Complex.ofReal_re]
  rw [hr1, hr2] at hre
  have hp1 : 0 < Real.sqrt (5 / 8) := Real.sqrt_pos.mpr (by norm_num)
  have hp2 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Split-root branch-cut counterexample for `\overline{g}_n^c(w)` when `c.re < 0` (`main.tex`,
line 1053)**: at `n = 1`, `c = -1 / 2`, and `w = 1 / 4`, pulling `c < 0` inside the principal
square root flips the sign of the radical term. -/
theorem hasSum_backDiscreteI_genFunc_neg_re_counterexample :
    ¬ HasSum (fun t : ℕ ↦ backDiscreteI 1 (-1 / 2) t * (1 / 4 : ℂ) ^ t)
      (((1 / 4 : ℂ) / Complex.sqrt ((1 - (1 / 4 : ℂ)) ^ 2 - (-1 / 2) ^ 2)) *
        ((1 - (1 / 4 : ℂ)) / (-1 / 2) -
          Complex.sqrt (((1 - (1 / 4 : ℂ)) ^ 2 - (-1 / 2) ^ 2) / (-1 / 2) ^ 2)) ^ 1) := by
  intro hbad
  have hc0 : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have hc1 : |(-1 / 2 : ℂ).re| < 1 := by norm_num
  have hw : ‖(1 / 4 : ℂ)‖ < min ‖(1 : ℂ) - (-1 / 2)‖ ‖(1 : ℂ) + (-1 / 2)‖ := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) - (-1 / 2) = ((3 / 2 : ℝ) : ℂ) by norm_num,
      show (1 : ℂ) + (-1 / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have htrue := hasSum_backDiscreteI_genFunc_of_one_le (le_refl 1) hc0 hc1 hw
  have heq := htrue.unique hbad
  set X : ℂ := (1 - (1 / 4 : ℂ)) ^ 2 - (-1 / 2 : ℂ) ^ 2
  have hX_eq : X = ((5 / 16 : ℝ) : ℂ) := by dsimp [X]; norm_num
  have hS_eq : Complex.sqrt X = ((Real.sqrt (5 / 16) : ℝ) : ℂ) := by
    rw [hX_eq]
    exact complex_sqrt_eq_of_sq_eq (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)])
      (Or.inl (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by norm_num)))
  have hY_eq : X / (-1 / 2 : ℂ) ^ 2 = ((5 / 4 : ℝ) : ℂ) := by dsimp [X]; norm_num
  have hS2_eq : Complex.sqrt (X / (-1 / 2 : ℂ) ^ 2) = ((Real.sqrt (5 / 4) : ℝ) : ℂ) := by
    rw [hY_eq]
    exact complex_sqrt_eq_of_sq_eq (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)])
      (Or.inl (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by norm_num)))
  change ((1 / 4 : ℂ) / Complex.sqrt X) * ((1 - (1 / 4 : ℂ) - Complex.sqrt X) / (-1 / 2)) ^ 1 =
    ((1 / 4 : ℂ) / Complex.sqrt X) *
      ((1 - (1 / 4 : ℂ)) / (-1 / 2) - Complex.sqrt (X / (-1 / 2 : ℂ) ^ 2)) ^ 1 at heq
  rw [hS_eq, hS2_eq, pow_one, pow_one] at heq
  have hfac_ne : (1 / 4 : ℂ) / ((Real.sqrt (5 / 16) : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hcancel := mul_left_cancel₀ hfac_ne heq
  have hre := congrArg Complex.re hcancel
  have hr1 : ((1 - (1 / 4 : ℂ) - ((Real.sqrt (5 / 16) : ℝ) : ℂ)) / (-1 / 2)).re =
      -3 / 2 + 2 * Real.sqrt (5 / 16) := by
    rw [show (1 : ℂ) - 1 / 4 = ((3 / 4 : ℝ) : ℂ) by norm_num,
      show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    ring
  have hr2 : ((1 - (1 / 4 : ℂ)) / (-1 / 2) - ((Real.sqrt (5 / 4) : ℝ) : ℂ)).re =
      -3 / 2 - Real.sqrt (5 / 4) := by
    rw [show (1 - (1 / 4 : ℂ)) / (-1 / 2) = ((-3 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [hr1, hr2] at hre
  have hp1 : 0 < Real.sqrt (5 / 16) := Real.sqrt_pos.mpr (by norm_num)
  have hp2 : 0 < Real.sqrt (5 / 4) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Split-root branch-cut counterexample for `\overline{f}_n^c(w)` when `c.re < 0` (`main.tex`,
line 1068)**: at `n = 1`, `c = -1 / 2`, and `w = 1 / 4`, pulling `c < 0` inside the principal
square root flips the sign of the radical term. -/
theorem hasSum_backDiscreteJ_genFunc_neg_re_counterexample :
    ¬ HasSum (fun t : ℕ ↦ backDiscreteJ 1 (-1 / 2) t * (1 / 4 : ℂ) ^ t)
      (((1 / 4 : ℂ) / Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 + (-1 / 2) ^ 2)) *
        (((1 / 4 : ℂ) - 1) / (-1 / 2) +
          Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 / (-1 / 2) ^ 2 + 1)) ^ 1) := by
  intro hbad
  have hc0 : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have hc_im : (-1 / 2 : ℂ).im = 0 := by norm_num
  have hw : ‖(1 / 4 : ℂ)‖ < Real.sqrt (1 + ‖(-1 / 2 : ℂ)‖ ^ 2) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    have hge : 1 ≤ Real.sqrt (1 + ‖(-1 / 2 : ℂ)‖ ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖(-1 / 2 : ℂ)‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(-1 / 2 : ℂ)‖])
    linarith
  have htrue := hasSum_backDiscreteJ_genFunc_of_im_zero (le_refl 1) hc0 hc_im hw
  have heq := htrue.unique hbad
  set X : ℂ := ((1 / 4 : ℂ) - 1) ^ 2 + (-1 / 2 : ℂ) ^ 2
  have hX_eq : X = ((13 / 16 : ℝ) : ℂ) := by dsimp [X]; norm_num
  have hS_eq : Complex.sqrt X = ((Real.sqrt (13 / 16) : ℝ) : ℂ) := by
    rw [hX_eq]
    exact complex_sqrt_eq_of_sq_eq (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)])
      (Or.inl (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by norm_num)))
  have hY_eq : ((1 / 4 : ℂ) - 1) ^ 2 / (-1 / 2 : ℂ) ^ 2 + 1 = ((13 / 4 : ℝ) : ℂ) := by
    norm_num
  have hS2_eq : Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 / (-1 / 2 : ℂ) ^ 2 + 1) =
      ((Real.sqrt (13 / 4) : ℝ) : ℂ) := by
    rw [hY_eq]
    exact complex_sqrt_eq_of_sq_eq (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)])
      (Or.inl (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by norm_num)))
  change ((1 / 4 : ℂ) / Complex.sqrt X) * (((1 / 4 : ℂ) - 1 + Complex.sqrt X) / (-1 / 2)) ^ 1 =
    ((1 / 4 : ℂ) / Complex.sqrt X) *
      (((1 / 4 : ℂ) - 1) / (-1 / 2) +
        Complex.sqrt (((1 / 4 : ℂ) - 1) ^ 2 / (-1 / 2 : ℂ) ^ 2 + 1)) ^ 1 at heq
  rw [hS_eq, hS2_eq, pow_one, pow_one] at heq
  have hfac_ne : (1 / 4 : ℂ) / ((Real.sqrt (13 / 16) : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hcancel := mul_left_cancel₀ hfac_ne heq
  have hre := congrArg Complex.re hcancel
  have hr1 : (((1 / 4 : ℂ) - 1 + ((Real.sqrt (13 / 16) : ℝ) : ℂ)) / (-1 / 2)).re =
      3 / 2 - 2 * Real.sqrt (13 / 16) := by
    rw [show (1 / 4 : ℂ) - 1 = ((-3 / 4 : ℝ) : ℂ) by norm_num,
      show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
    ring
  have hr2 : (((1 / 4 : ℂ) - 1) / (-1 / 2) + ((Real.sqrt (13 / 4) : ℝ) : ℂ)).re =
      3 / 2 + Real.sqrt (13 / 4) := by
    rw [show ((1 / 4 : ℂ) - 1) / (-1 / 2) = ((3 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_add, Complex.ofReal_re]
  rw [hr1, hr2] at hre
  have hp1 : 0 < Real.sqrt (13 / 16) := Real.sqrt_pos.mpr (by norm_num)
  have hp2 : 0 < Real.sqrt (13 / 4) := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Left-half-plane branch-cut counterexample to unconditional Theorem 1.3 (`main.tex`,
lines 291–300)**: for `c = 1`, `n = 0`, and `z = -5` (where `‖1 + z‖ = 4 > √2`), the series
defining `laplaceForward (fun t : ℕ ↦ discreteJ 0 1 t) (-5)` converges to `-1 / √26`, whereas the
principal-branch formula in Theorem 1.3 evaluates to `+1 / √26`. -/
theorem laplaceForward_discreteJ_neg_halfPlane_counterexample :
    laplaceForward (fun t : ℕ ↦ discreteJ 0 1 t) (-5) ≠
      (1 : ℂ) ^ (-(0 : ℤ)) * (Complex.sqrt ((-5 : ℂ) ^ 2 + 1 ^ 2) - (-5)) ^ 0 /
        Complex.sqrt ((-5 : ℂ) ^ 2 + 1 ^ 2) := by
  have hw_norm : ‖(1 + (-5 : ℂ))⁻¹‖ < 1 / Real.sqrt (1 + ‖(1 : ℂ)‖ ^ 2) := by
    rw [show (1 + (-5 : ℂ)) = ((-4 : ℝ) : ℂ) by norm_num, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, norm_one]
    have hsq : (|-4|⁻¹ : ℝ) ^ 2 < (1 / Real.sqrt (1 + 1 ^ 2)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  have hgen := (hasSum_discreteJ_genFunc_unexpanded_of_im_zero 0 one_ne_zero Complex.one_im
    hw_norm).mul_right ((1 + (-5 : ℂ))⁻¹)
  have hterm :
      (fun t : ℕ ↦ discreteJ 0 1 t * (1 + (-5 : ℂ))⁻¹ ^ t * (1 + (-5 : ℂ))⁻¹) =
        (fun t : ℕ ↦ discreteJ 0 1 t / (1 + (-5 : ℂ)) ^ (t + 1)) := by
    ext t; rw [pow_succ, div_eq_mul_inv, mul_inv, mul_assoc, inv_pow]
  rw [hterm] at hgen
  rw [laplaceForward_def, hgen.tsum_eq]
  have hquad1 : ((1 + (-5 : ℂ))⁻¹ - 1) ^ 2 + 1 ^ 2 * (1 + (-5 : ℂ))⁻¹ ^ 2 = ((26 / 16 : ℝ) : ℂ) :=
    by norm_num
  have hquad2 : (-5 : ℂ) ^ 2 + 1 ^ 2 = ((26 : ℝ) : ℂ) := by norm_num
  have hsqrt1 : Complex.sqrt ((26 / 16 : ℝ) : ℂ) = ((Real.sqrt (26 / 16) : ℝ) : ℂ) :=
    complex_sqrt_eq_of_sq_eq (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)])
      (Or.inl (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by norm_num)))
  have hsqrt2 : Complex.sqrt ((26 : ℝ) : ℂ) = ((Real.sqrt 26 : ℝ) : ℂ) :=
    complex_sqrt_eq_of_sq_eq (by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)])
      (Or.inl (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr (by norm_num)))
  rw [hquad1, hquad2, hsqrt1, hsqrt2]
  intro heq
  have hre := congrArg Complex.re heq
  have hrhs : ((1 : ℂ) ^ (-(0 : ℤ)) * (((Real.sqrt 26 : ℝ) : ℂ) - (-5)) ^ 0 /
      ((Real.sqrt 26 : ℝ) : ℂ)).re = (Real.sqrt 26)⁻¹ := by simp [← Complex.ofReal_inv]
  rw [hrhs] at hre
  simp only [pow_zero, mul_one, one_div] at hre
  have h15 : ((1 + (-5 : ℂ))⁻¹).re = -1 / 4 ∧ ((1 + (-5 : ℂ))⁻¹).im = 0 := by
    rw [show (1 + (-5 : ℂ))⁻¹ = ((-1 / 4 : ℝ) : ℂ) by norm_num]; simp
  have hinv1 : (((Real.sqrt (26 / 16) : ℝ) : ℂ)⁻¹).re = (Real.sqrt (26 / 16))⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [Complex.mul_re, h15.1, h15.2, hinv1, mul_zero, sub_zero] at hre
  have hpos1 : 0 < (Real.sqrt (26 / 16))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hpos2 : 0 < (Real.sqrt 26)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  linarith

end Counterexamples

end Papers.arxiv_2306_14656
