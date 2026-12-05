module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyu Tang, "A Simple Observation on
   Heisenberg-Like Uncertainty Principles", arXiv:2304.13450, https://arxiv.org/abs/2304.13450,
   DOI: https://doi.org/10.1007/s10958-022-06221-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13450.Basic

/-!
# Self-Dual Gaussian Family and $L^p$ Ratio Bounds

This module formalizes the one-parameter self-dual Gaussian family
$g_c(x) = c^{-1/2}\mathrm{e}^{-\pi x^2 / c^2} + c^{1/2}\mathrm{e}^{-\pi c^2 x^2}$
($c > 0$) on $\mathscr{S}(\mathbb{R}, \mathbb{C})$, verifies Fourier self-duality
$\hat{g}_c = g_c$, computes its exact $L^2$ norm squared, proves upper and lower $L^q$ bounds
for $0 < q < 2$ and $2 < q$, and deduces both unboundedness of $F_q(g_c)$ as $c \to \infty$
for $q > 2$ and quantitative decay of $F_{q,p}(g_c)$ to $0$ when $1 < q < p$ and
$1/p + 1/q < 1$.

## Main declarations

* `Papers.arxiv_2304_13450.selfDualGaussian`: the Schwartz function
  $x \mapsto c^{-1/2}\mathrm{e}^{-\pi x^2 / c^2} + c^{1/2}\mathrm{e}^{-\pi c^2 x^2}$ for $c > 0$.
* `Papers.arxiv_2304_13450.selfDualGaussian_apply`: pointwise evaluation lemma for
  `selfDualGaussian`.
* `Papers.arxiv_2304_13450.selfDualGaussian_ne_zero`: `selfDualGaussian hc` is nonzero for
  every $c > 0$.
* `Papers.arxiv_2304_13450.fourier_selfDualGaussian`: Fourier self-duality $\hat{g}_c = g_c$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_selfDualGaussian`: simplification of $F_{q,p}(g_c)$
  to $\|g_c\|_q^2 / \|g_c\|_p^2$.
* `Papers.arxiv_2304_13450.heisenbergRatio_selfDualGaussian`: simplification of $F_q(g_c)$ to
  $\|g_c\|_q^2 / \|g_c\|_2^2$.
* `Papers.arxiv_2304_13450.norm_toLp_two_selfDualGaussian_sq`: exact formula
  $\|g_c\|_2^2 = \sqrt{2} + 2c / \sqrt{c^4 + 1}$.
* `Papers.arxiv_2304_13450.selfDualGaussian_threeTerm_lower_le_norm_toLp_sq`:
  three-term lower bound for $\|g_c\|_q^2$ when $2 < q$.
* `Papers.arxiv_2304_13450.le_norm_toLp_sq_selfDualGaussian_of_two_lt`:
  single-term lower bound $(1/q)^{1/q} c^{1 - 2/q} \le \|g_c\|_q^2$ for $2 < q$.
* `Papers.arxiv_2304_13450.le_heisenbergRatio_selfDualGaussian_of_two_lt`:
  explicit lower bound for $F_q(g_c)$ when $2 < q$.
* `Papers.arxiv_2304_13450.exists_heisenbergRatio_selfDualGaussian_gt`:
  $F_q(g_c)$ attains arbitrarily large values for $2 < q$.
* `Papers.arxiv_2304_13450.norm_toLp_two_selfDualGaussian_sq_le_four`:
  uniform upper bound $\|g_c\|_2^2 \le 4$ for $c > 0$.
* `Papers.arxiv_2304_13450.norm_toLp_two_selfDualGaussian_erratum_counterexample`:
  $c = 1$ witness showing the printed $q = 2$ three-term expression is strictly smaller than
  $\|g_1\|_2^2$.
* `Papers.arxiv_2304_13450.norm_toLp_sq_selfDualGaussian_le_of_lt_two`:
  three-term upper bound for $\|g_c\|_q^2$ when $0 < q < 2$.
* `Papers.arxiv_2304_13450.norm_toLp_sq_selfDualGaussian_le_of_two_lt`:
  three-term upper bound for $\|g_c\|_q^2$ with factor $3^{1 - 2/q}$ when $2 < q$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_selfDualGaussian_le_of_le_two`:
  quantitative decay $F_{q,p}(g_c) \le C c^{2(1/q + 1/p - 1)}$ for $1 < q \le 2 < p$ and
  $c \ge 1$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_selfDualGaussian_le_of_two_lt`:
  quantitative decay $F_{q,p}(g_c) \le C c^{2(1/p - 1/q)}$ for $2 < q < p$ and $c \ge 1$.
* `Papers.arxiv_2304_13450.exists_heisenbergLpRatio_selfDualGaussian_lt`:
  $F_{q,p}(g_c)$ attains values below any $\varepsilon > 0$ when $1 < q < p$ and
  $1/p + 1/q < 1$.

## Source correspondence

Formalizes Section 3 and Section 5.2 of Yiyu Tang,
*A solution to a question by A.Wigderson and Y.Wigderson* (`arXiv:2304.13450v1`):
* Section 3 (lines 137–169), definition of $g_c$, `\eqref{L2norm}`, `\eqref{keyineq}`, and
  `\eqref{Lqnorm}`: `Papers.arxiv_2304_13450.selfDualGaussian`,
  `Papers.arxiv_2304_13450.fourier_selfDualGaussian`,
  `Papers.arxiv_2304_13450.norm_toLp_two_selfDualGaussian_sq`,
  `Papers.arxiv_2304_13450.selfDualGaussian_threeTerm_lower_le_norm_toLp_sq`,
  `Papers.arxiv_2304_13450.le_norm_toLp_sq_selfDualGaussian_of_two_lt`,
  `Papers.arxiv_2304_13450.le_heisenbergRatio_selfDualGaussian_of_two_lt`,
  `Papers.arxiv_2304_13450.exists_heisenbergRatio_selfDualGaussian_gt`.
* Section 5.2 (lines 251–268), upper estimates and asymptotic decay of $F_{q,p}(g_c)$:
  `Papers.arxiv_2304_13450.norm_toLp_two_selfDualGaussian_sq_le_four`,
  `Papers.arxiv_2304_13450.norm_toLp_sq_selfDualGaussian_le_of_lt_two`,
  `Papers.arxiv_2304_13450.norm_toLp_sq_selfDualGaussian_le_of_two_lt`,
  `Papers.arxiv_2304_13450.heisenbergLpRatio_selfDualGaussian_le_of_le_two`,
  `Papers.arxiv_2304_13450.heisenbergLpRatio_selfDualGaussian_le_of_two_lt`,
  `Papers.arxiv_2304_13450.exists_heisenbergLpRatio_selfDualGaussian_lt`.

## Formalization Notes

* `arXiv:2304.13450v1`, Section 5.2 (line 263): when specializing the three-term upper bound for
  $\|g_c\|_q^2$ to $q = 2$, the third term is printed as $(2 / \sqrt{2})\, c / \sqrt{c^4 + 1}$
  instead of $(2^{(2+1)/2} / \sqrt{2})\, c / \sqrt{c^4 + 1} = 2c / \sqrt{c^4 + 1}$. At $c = 1$,
  the printed expression evaluates to $\sqrt{2} + 1$, whereas the exact formula from line 145 gives
  $\|g_1\|_2^2 = 2\sqrt{2}$. The final upper bound $\|g_c\|_2^2 \le 4$ on the same line remains
  valid for all $c > 0$.
  `Papers.arxiv_2304_13450.norm_toLp_two_selfDualGaussian_erratum_counterexample` records the
  $c = 1$ discrepancy, and `Papers.arxiv_2304_13450.norm_toLp_two_selfDualGaussian_sq_le_four`
  proves the bound $4$.
-/

public section

namespace Papers.arxiv_2304_13450

open MeasureTheory Filter SchwartzMap
open scoped ENNReal FourierTransform SchwartzMap Topology

private lemma gaussianParam_div_pos {c : ℝ} (hc : 0 < c) :
    0 < ((Real.pi / c ^ 2 : ℝ) : ℂ).re := by
  rw [Complex.ofReal_re]
  exact div_pos Real.pi_pos (sq_pos_of_pos hc)

private lemma gaussianParam_mul_pos {c : ℝ} (hc : 0 < c) :
    0 < ((Real.pi * c ^ 2 : ℝ) : ℂ).re := by
  rw [Complex.ofReal_re]
  exact mul_pos Real.pi_pos (sq_pos_of_pos hc)

/-- For `c > 0`, the Fourier-self-dual Schwartz function
`x ↦ (1 / √c) * exp (-π x² / c²) + √c * exp (-π c² x²)`. -/
noncomputable def selfDualGaussian {c : ℝ} (hc : 0 < c) : 𝓢(ℝ, ℂ) :=
  (1 / Real.sqrt c : ℂ) • gaussian (gaussianParam_div_pos hc) +
    (Real.sqrt c : ℂ) • gaussian (gaussianParam_mul_pos hc)

/-- Pointwise evaluation formula for `Papers.arxiv_2304_13450.selfDualGaussian`. -/
@[simp]
theorem selfDualGaussian_apply {c : ℝ} (hc : 0 < c) (x : ℝ) :
    selfDualGaussian hc x =
      (1 / Real.sqrt c : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2 / c ^ 2) +
        Real.sqrt c * Complex.exp (-Real.pi * c ^ 2 * (x : ℂ) ^ 2) := by
  simp only [selfDualGaussian, add_apply, smul_apply, smul_eq_mul, gaussian_apply,
    Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_div, Complex.ofReal_mul]
  congr 2 <;> ring_nf

/-- For every `c > 0`, `selfDualGaussian hc` is a nonzero Schwartz function. -/
theorem selfDualGaussian_ne_zero {c : ℝ} (hc : 0 < c) : selfDualGaussian hc ≠ 0 := by
  intro h0
  have hval := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ (f 0).re) h0
  simp only [selfDualGaussian_apply, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_div, Complex.exp_zero, mul_one,
    zero_apply, Complex.zero_re] at hval
  have hpos : 0 < 1 / Real.sqrt c + Real.sqrt c := by positivity
  have hre : (1 / (Real.sqrt c : ℂ) + (Real.sqrt c : ℂ)).re = 1 / Real.sqrt c + Real.sqrt c := by
    norm_cast
  linarith

private lemma fourier_gaussian_pi_real {a : ℝ} (ha : 0 < a) :
    𝓕 (gaussian (V := ℝ) (b := ((Real.pi * a : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; exact mul_pos Real.pi_pos ha)) =
      (1 / Real.sqrt a : ℂ) •
        gaussian (V := ℝ) (b := ((Real.pi / a : ℝ) : ℂ))
          (by rw [Complex.ofReal_re]; exact div_pos Real.pi_pos ha) := by
  ext t
  rw [fourier_coe]
  have hfun : (⇑(gaussian (V := ℝ) (b := ((Real.pi * a : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; exact mul_pos Real.pi_pos ha)) : ℝ → ℂ) =
      fun x : ℝ ↦ Complex.exp (-Real.pi * (a : ℂ) * (x : ℂ) ^ 2) := by
    ext x
    simp only [gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_mul]
    ring_nf
  rw [hfun, fourier_gaussian_pi (show 0 < (a : ℂ).re from ha)]
  simp only [smul_apply, smul_eq_mul, gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow,
    sq_abs, Complex.ofReal_div]
  have hsqrt : (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    norm_num
  rw [hsqrt]
  ring_nf

/-- For every `c > 0`, `selfDualGaussian hc` is invariant under the Fourier transform. -/
@[simp]
theorem fourier_selfDualGaussian {c : ℝ} (hc : 0 < c) :
    𝓕 (selfDualGaussian hc) = selfDualGaussian hc := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hinv : 0 < (c ^ 2)⁻¹ := inv_pos.mpr hc2
  have h1 : 𝓕 (gaussian (V := ℝ) (gaussianParam_div_pos hc)) =
      (c : ℂ) • gaussian (V := ℝ) (gaussianParam_mul_pos hc) := by
    convert fourier_gaussian_pi_real hinv using 2
    · congr 1
    · rw [Real.sqrt_inv, Real.sqrt_sq hc.le, one_div, Complex.ofReal_inv, inv_inv]
    · congr 1
      simp [div_eq_mul_inv]
  have h2 : 𝓕 (gaussian (V := ℝ) (gaussianParam_mul_pos hc)) =
      (1 / c : ℂ) • gaussian (V := ℝ) (gaussianParam_div_pos hc) := by
    simpa [Real.sqrt_sq hc.le] using fourier_gaussian_pi_real hc2
  conv_lhs => rw [selfDualGaussian]
  rw [FourierAdd.fourier_add, FourierSMul.fourier_smul, FourierSMul.fourier_smul, h1, h2,
    smul_smul, smul_smul]
  have hcoeff1 : (1 / Real.sqrt c : ℂ) * (c : ℂ) = (Real.sqrt c : ℂ) := by
    simp_rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    calc
      (1 / Real.sqrt c) * c = (1 / Real.sqrt c) * (Real.sqrt c * Real.sqrt c) := by
        rw [Real.mul_self_sqrt hc.le]
      _ = Real.sqrt c := by field_simp [hs]
  have hcoeff2 : (Real.sqrt c : ℂ) * (1 / c : ℂ) = (1 / Real.sqrt c : ℂ) := by
    simp_rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    calc
      Real.sqrt c * (1 / c) = Real.sqrt c * (1 / (Real.sqrt c * Real.sqrt c)) := by
        rw [Real.mul_self_sqrt hc.le]
      _ = 1 / Real.sqrt c := by field_simp [hs]
  rw [hcoeff1, hcoeff2, add_comm]
  rfl

/-- Because `selfDualGaussian hc` is Fourier self-dual, `heisenbergLpRatio` simplifies to the
ratio of squared `L^q` and `L^p` norms. -/
theorem heisenbergLpRatio_selfDualGaussian {c q p : ℝ} (hc : 0 < c) :
    heisenbergLpRatio (selfDualGaussian hc) (ENNReal.ofReal q) (ENNReal.ofReal p) =
      ‖(selfDualGaussian hc).toLp (ENNReal.ofReal q) volume‖ ^ 2 /
        ‖(selfDualGaussian hc).toLp (ENNReal.ofReal p) volume‖ ^ 2 := by
  rw [heisenbergLpRatio_def, fourier_selfDualGaussian hc, sq, sq]

/-- Because `selfDualGaussian hc` is Fourier self-dual, `heisenbergRatio` simplifies to
`‖g_c‖_q^2 / ‖g_c‖_2^2`. -/
theorem heisenbergRatio_selfDualGaussian {c : ℝ} (hc : 0 < c) (q : ℝ) :
    heisenbergRatio (selfDualGaussian hc) (ENNReal.ofReal q) =
      ‖(selfDualGaussian hc).toLp (ENNReal.ofReal q) volume‖ ^ 2 /
        ‖(selfDualGaussian hc).toLp 2 volume‖ ^ 2 := by
  rw [heisenbergRatio_eq_div, fourier_selfDualGaussian hc, ← sq]

private noncomputable def sdgTerm1 (c x : ℝ) : ℝ :=
  (1 / c) * Real.exp (-(2 * Real.pi / c ^ 2) * x ^ 2)

private noncomputable def sdgTerm2 (c x : ℝ) : ℝ :=
  c * Real.exp (-(2 * Real.pi * c ^ 2) * x ^ 2)

private noncomputable def sdgTerm3 (c x : ℝ) : ℝ :=
  2 * Real.exp (-(Real.pi * (c ^ 2 + 1 / c ^ 2)) * x ^ 2)

private noncomputable def sdgThreeTermSum (c q : ℝ) : ℝ :=
  c ^ (1 - q / 2) / Real.sqrt q + c ^ (q / 2 - 1) / Real.sqrt q +
    2 ^ ((q + 1) / 2) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1))

private lemma sdgTerm1_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ sdgTerm1 c x := by
  unfold sdgTerm1
  positivity

private lemma sdgTerm2_nonneg {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 ≤ sdgTerm2 c x := by
  unfold sdgTerm2
  positivity

private lemma sdgTerm3_nonneg (c x : ℝ) : 0 ≤ sdgTerm3 c x := by
  unfold sdgTerm3
  positivity

private lemma sdgThreeTermSum_pos {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    0 < sdgThreeTermSum c q := by
  unfold sdgThreeTermSum
  positivity

private lemma selfDualGaussian_eq_ofReal {c : ℝ} (hc : 0 < c) (x : ℝ) :
    selfDualGaussian hc x =
      ((1 / Real.sqrt c * Real.exp (-Real.pi * x ^ 2 / c ^ 2) +
        Real.sqrt c * Real.exp (-Real.pi * c ^ 2 * x ^ 2) : ℝ) : ℂ) := by
  rw [selfDualGaussian_apply]
  push_cast
  congr 2

private lemma norm_selfDualGaussian_sq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ‖selfDualGaussian hc x‖ ^ 2 = sdgTerm1 c x + sdgTerm2 c x + sdgTerm3 c x := by
  rw [selfDualGaussian_eq_ofReal hc x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set A := 1 / Real.sqrt c * Real.exp (-Real.pi * x ^ 2 / c ^ 2)
  set B := Real.sqrt c * Real.exp (-Real.pi * c ^ 2 * x ^ 2)
  have hA2 : A ^ 2 = sdgTerm1 c x := by
    simp only [A, sdgTerm1, mul_pow, div_pow, one_pow, Real.sq_sqrt hc.le, ← Real.exp_nat_mul]
    congr 2
    ring
  have hB2 : B ^ 2 = sdgTerm2 c x := by
    simp only [B, sdgTerm2, mul_pow, Real.sq_sqrt hc.le, ← Real.exp_nat_mul]
    congr 2
    ring
  have h2AB : 2 * A * B = sdgTerm3 c x := by
    have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hcoeff : 2 * (1 / Real.sqrt c) * Real.sqrt c = 2 := by field_simp [hs]
    calc
      2 * A * B = (2 * (1 / Real.sqrt c) * Real.sqrt c) *
          (Real.exp (-Real.pi * x ^ 2 / c ^ 2) * Real.exp (-Real.pi * c ^ 2 * x ^ 2)) := by
        simp only [A, B]; ring
      _ = 2 * Real.exp (-Real.pi * x ^ 2 / c ^ 2 + -Real.pi * c ^ 2 * x ^ 2) := by
        rw [hcoeff, ← Real.exp_add]
      _ = sdgTerm3 c x := by
        simp only [sdgTerm3]
        congr 2
        ring
  calc
    (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B := by ring
    _ = sdgTerm1 c x + sdgTerm2 c x + sdgTerm3 c x := by rw [hA2, hB2, h2AB]

private lemma norm_selfDualGaussian_rpow {c : ℝ} (hc : 0 < c) (q x : ℝ) :
    ‖selfDualGaussian hc x‖ ^ q = (sdgTerm1 c x + sdgTerm2 c x + sdgTerm3 c x) ^ (q / 2) := by
  rw [← norm_selfDualGaussian_sq hc x, ← Real.rpow_natCast ‖selfDualGaussian hc x‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

private lemma norm_toLp_ofReal_sq {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ‖(selfDualGaussian hc).toLp (ENNReal.ofReal q) volume‖ ^ 2 =
      (∫ x : ℝ, ‖selfDualGaussian hc x‖ ^ q) ^ (2 / q) := by
  have hq1 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hq2 : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [norm_toLp' hq1 hq2, ENNReal.toReal_ofReal hq.le, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  congr 1
  simp [div_eq_mul_inv, mul_comm]

private lemma integrable_norm_rpow_selfDualGaussian {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Integrable (fun x : ℝ ↦ ‖selfDualGaussian hc x‖ ^ q) volume := by
  have hq1 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hq2 : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := ((selfDualGaussian hc).memLp (ENNReal.ofReal q) volume).integrable_norm_rpow hq1 hq2
  simpa [ENNReal.toReal_ofReal hq.le] using h

private lemma sdgTerm1_rpow_eq {c q : ℝ} (hc : 0 < c) (x : ℝ) :
    sdgTerm1 c x ^ (q / 2) = c ^ (-q / 2) * Real.exp (-(Real.pi * q / c ^ 2) * x ^ 2) := by
  unfold sdgTerm1
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  congr 2
  · ring
  · ring

private lemma sdgTerm2_rpow_eq {c q : ℝ} (hc : 0 < c) (x : ℝ) :
    sdgTerm2 c x ^ (q / 2) = c ^ (q / 2) * Real.exp (-(Real.pi * q * c ^ 2) * x ^ 2) := by
  unfold sdgTerm2
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

private lemma sdgTerm3_rpow_eq (c q x : ℝ) :
    sdgTerm3 c x ^ (q / 2) =
      2 ^ (q / 2) * Real.exp (-(Real.pi * q * (c ^ 2 + 1 / c ^ 2) / 2) * x ^ 2) := by
  unfold sdgTerm3
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

private lemma integrable_sdgTerm1_rpow {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Integrable (fun x : ℝ ↦ sdgTerm1 c x ^ (q / 2)) volume := by
  simp_rw [sdgTerm1_rpow_eq hc]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

private lemma integrable_sdgTerm2_rpow {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Integrable (fun x : ℝ ↦ sdgTerm2 c x ^ (q / 2)) volume := by
  simp_rw [sdgTerm2_rpow_eq hc]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

private lemma integrable_sdgTerm3_rpow {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Integrable (fun x : ℝ ↦ sdgTerm3 c x ^ (q / 2)) volume := by
  simp_rw [sdgTerm3_rpow_eq]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

private lemma integral_sdgTerm1_rpow {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∫ x : ℝ, sdgTerm1 c x ^ (q / 2) = c ^ (1 - q / 2) / Real.sqrt q := by
  simp_rw [sdgTerm1_rpow_eq hc, integral_const_mul, integral_gaussian]
  have hpi : Real.pi / (Real.pi * q / c ^ 2) = c ^ 2 / q := by
    field_simp [Real.pi_ne_zero, hc.ne', hq.ne']
  rw [hpi, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq hc.le, ← mul_div_assoc]
  congr 1
  calc
    c ^ (-q / 2) * c = c ^ (-q / 2) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = c ^ (-q / 2 + 1) := (Real.rpow_add hc _ _).symm
    _ = c ^ (1 - q / 2) := by ring_nf

private lemma integral_sdgTerm2_rpow {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∫ x : ℝ, sdgTerm2 c x ^ (q / 2) = c ^ (q / 2 - 1) / Real.sqrt q := by
  simp_rw [sdgTerm2_rpow_eq hc, integral_const_mul, integral_gaussian]
  have hpi : Real.pi / (Real.pi * q * c ^ 2) = 1 / (q * c ^ 2) := by
    field_simp [Real.pi_ne_zero, hc.ne', hq.ne']
  rw [hpi, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul hq.le, Real.sqrt_sq hc.le]
  calc
    c ^ (q / 2) * (1 / (Real.sqrt q * c)) = (c ^ (q / 2) * c ^ (-1 : ℝ)) / Real.sqrt q := by
      rw [Real.rpow_neg_one]; ring
    _ = c ^ (q / 2 - 1) / Real.sqrt q := by
      rw [← Real.rpow_add hc, sub_eq_add_neg]

private lemma integral_sdgTerm3_rpow {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∫ x : ℝ, sdgTerm3 c x ^ (q / 2) =
      2 ^ ((q + 1) / 2) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1)) := by
  simp_rw [sdgTerm3_rpow_eq, integral_const_mul, integral_gaussian]
  have hpi : Real.pi / (Real.pi * q * (c ^ 2 + 1 / c ^ 2) / 2) =
      (2 / q) * (c ^ 2 / (c ^ 4 + 1)) := by
    field_simp [Real.pi_ne_zero, hc.ne', hq.ne']
  rw [hpi, Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
    Real.sqrt_div (sq_nonneg c), Real.sqrt_sq hc.le, Real.sqrt_eq_rpow 2]
  have h2 : (2 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((q + 1) / 2) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  calc
    2 ^ (q / 2) * (2 ^ (1 / 2 : ℝ) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1))) =
        (2 ^ (q / 2) * 2 ^ (1 / 2 : ℝ)) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1)) := by ring
    _ = 2 ^ ((q + 1) / 2) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1)) := by rw [h2]

private lemma integral_sdgThreeTermSum {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∫ x : ℝ, (sdgTerm1 c x ^ (q / 2) + sdgTerm2 c x ^ (q / 2) + sdgTerm3 c x ^ (q / 2)) =
      sdgThreeTermSum c q := by
  have hi1 := integrable_sdgTerm1_rpow hc hq
  have hi2 := integrable_sdgTerm2_rpow hc hq
  have hi3 := integrable_sdgTerm3_rpow hc hq
  rw [integral_add (f := fun x ↦ sdgTerm1 c x ^ (q / 2) + sdgTerm2 c x ^ (q / 2))
      (hi1.add hi2) hi3,
    integral_add (f := fun x ↦ sdgTerm1 c x ^ (q / 2)) hi1 hi2,
    integral_sdgTerm1_rpow hc hq, integral_sdgTerm2_rpow hc hq, integral_sdgTerm3_rpow hc hq]
  rfl

private lemma integrable_sdgThreeTerm {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Integrable (fun x : ℝ ↦
      sdgTerm1 c x ^ (q / 2) + sdgTerm2 c x ^ (q / 2) + sdgTerm3 c x ^ (q / 2)) volume :=
  ((integrable_sdgTerm1_rpow hc hq).add (integrable_sdgTerm2_rpow hc hq)).add
    (integrable_sdgTerm3_rpow hc hq)

/-- Exact formula for the squared `L^2` norm of `selfDualGaussian hc`. -/
theorem norm_toLp_two_selfDualGaussian_sq {c : ℝ} (hc : 0 < c) :
    ‖(selfDualGaussian hc).toLp 2 volume‖ ^ 2 = Real.sqrt 2 + 2 * c / Real.sqrt (c ^ 4 + 1) := by
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2eq, norm_toLp_ofReal_sq hc zero_lt_two]
  simp_rw [norm_selfDualGaussian_rpow hc 2, div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]
  have hint := integral_sdgThreeTermSum hc zero_lt_two
  simp_rw [div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one] at hint
  rw [hint]
  unfold sdgThreeTermSum
  have h2pow : (2 : ℝ) ^ ((2 + 1) / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show ((2 + 1) / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, show (2 / 2 - 1 : ℝ) = 0 by norm_num, Real.rpow_zero,
    h2pow]
  field_simp [hs2]
  calc
    (1 + 1) * Real.sqrt (c ^ 4 + 1) + Real.sqrt 2 * 2 * c =
        Real.sqrt 2 ^ 2 * Real.sqrt (c ^ 4 + 1) + Real.sqrt 2 * 2 * c := by
      rw [Real.sq_sqrt (by norm_num)]
      ring
    _ = Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (c ^ 4 + 1) + 2 * c) := by ring

/-- Three-term lower bound for `‖selfDualGaussian hc‖_q^2` when `2 < q`. -/
theorem selfDualGaussian_threeTerm_lower_le_norm_toLp_sq {c q : ℝ} (hc : 0 < c) (hq : 2 < q) :
    (c ^ (1 - q / 2) / Real.sqrt q + c ^ (q / 2 - 1) / Real.sqrt q +
        2 ^ ((q + 1) / 2) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1))) ^ (2 / q) ≤
      ‖(selfDualGaussian hc).toLp (ENNReal.ofReal q) volume‖ ^ 2 := by
  have hq0 : 0 < q := lt_trans zero_lt_two hq
  have hq2 : 1 ≤ q / 2 := by linarith
  rw [norm_toLp_ofReal_sq hc hq0]
  change sdgThreeTermSum c q ^ (2 / q) ≤ _
  refine Real.rpow_le_rpow (sdgThreeTermSum_pos hc hq0).le ?_ (by positivity)
  rw [← integral_sdgThreeTermSum hc hq0]
  refine integral_mono (integrable_sdgThreeTerm hc hq0)
    (integrable_norm_rpow_selfDualGaussian hc hq0) fun x ↦ ?_
  rw [norm_selfDualGaussian_rpow hc q x]
  have h12 : sdgTerm1 c x ^ (q / 2) + sdgTerm2 c x ^ (q / 2) ≤
      (sdgTerm1 c x + sdgTerm2 c x) ^ (q / 2) :=
    Real.add_rpow_le_rpow_add (sdgTerm1_nonneg hc x) (sdgTerm2_nonneg hc x) hq2
  have h123 : (sdgTerm1 c x + sdgTerm2 c x) ^ (q / 2) + sdgTerm3 c x ^ (q / 2) ≤
      (sdgTerm1 c x + sdgTerm2 c x + sdgTerm3 c x) ^ (q / 2) :=
    Real.add_rpow_le_rpow_add (add_nonneg (sdgTerm1_nonneg hc x) (sdgTerm2_nonneg hc x))
      (sdgTerm3_nonneg c x) hq2
  linarith

/-- Single-term polynomial lower bound `(1/q)^{1/q} c^{1 - 2/q} ≤ ‖g_c‖_q^2` for `2 < q`. -/
theorem le_norm_toLp_sq_selfDualGaussian_of_two_lt {c q : ℝ} (hc : 0 < c) (hq : 2 < q) :
    (1 / q) ^ (1 / q) * c ^ (1 - 2 / q) ≤
      ‖(selfDualGaussian hc).toLp (ENNReal.ofReal q) volume‖ ^ 2 := by
  have hq0 : 0 < q := lt_trans zero_lt_two hq
  refine le_trans ?_ (selfDualGaussian_threeTerm_lower_le_norm_toLp_sq hc hq)
  change (1 / q) ^ (1 / q) * c ^ (1 - 2 / q) ≤ sdgThreeTermSum c q ^ (2 / q)
  have hmid : c ^ (q / 2 - 1) / Real.sqrt q ≤ sdgThreeTermSum c q := by
    unfold sdgThreeTermSum
    have ht1 : 0 ≤ c ^ (1 - q / 2) / Real.sqrt q := by positivity
    have ht3 : 0 ≤ 2 ^ ((q + 1) / 2) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1)) := by positivity
    linarith
  have hrpow : (c ^ (q / 2 - 1) / Real.sqrt q) ^ (2 / q) ≤ sdgThreeTermSum c q ^ (2 / q) :=
    Real.rpow_le_rpow (by positivity) hmid (by positivity)
  refine le_trans (le_of_eq ?_) hrpow
  have hqne : q ≠ 0 := hq0.ne'
  have hexp1 : (q / 2 - 1) * (2 / q) = 1 - 2 / q := by field_simp [hqne]
  have hexp2 : (1 / 2 : ℝ) * (2 / q) = 1 / q := by field_simp [hqne]
  rw [Real.div_rpow (Real.rpow_nonneg hc.le _) (Real.sqrt_nonneg q),
    ← Real.rpow_mul hc.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le, hexp1, hexp2,
    Real.div_rpow zero_le_one hq0.le, Real.one_rpow, div_mul_eq_mul_div, one_mul]

/-- Explicit lower bound for `heisenbergRatio (ENNReal.ofReal q)` on `selfDualGaussian hc` when
`2 < q`. -/
theorem le_heisenbergRatio_selfDualGaussian_of_two_lt {c q : ℝ} (hc : 0 < c) (hq : 2 < q) :
    (1 / q) ^ (1 / q) * c ^ (1 - 2 / q) / (Real.sqrt 2 + 2 * c / Real.sqrt (c ^ 4 + 1)) ≤
      heisenbergRatio (selfDualGaussian hc) (ENNReal.ofReal q) := by
  rw [heisenbergRatio_selfDualGaussian hc q, norm_toLp_two_selfDualGaussian_sq hc]
  exact div_le_div_of_nonneg_right (le_norm_toLp_sq_selfDualGaussian_of_two_lt hc hq)
    (by positivity)

private lemma two_mul_div_sqrt_le_two {c : ℝ} (hc : 0 < c) :
    2 * c / Real.sqrt (c ^ 4 + 1) ≤ 2 := by
  have hsq : c ^ 2 ≤ c ^ 4 + 1 := by
    nlinarith [sq_nonneg (c ^ 2 - 1), sq_nonneg c]
  have hle : c ≤ Real.sqrt (c ^ 4 + 1) := Real.le_sqrt_of_sq_le hsq
  have hdiv : c / Real.sqrt (c ^ 4 + 1) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hle
  rw [mul_div_assoc]
  linarith

/-- For every `2 < q`, `heisenbergRatio (ENNReal.ofReal q)` is unbounded above along
`selfDualGaussian hc`. -/
theorem exists_heisenbergRatio_selfDualGaussian_gt {q : ℝ} (hq : 2 < q) (M : ℝ) :
    ∃ c : ℝ, ∃ hc : 0 < c, M < heisenbergRatio (selfDualGaussian hc) (ENNReal.ofReal q) := by
  have hq0 : 0 < q := lt_trans zero_lt_two hq
  have hexp : 0 < 1 - 2 / q := by
    rw [sub_pos, div_lt_one hq0]
    exact hq
  set K : ℝ := (1 / q) ^ (1 / q) / 4
  have hK : 0 < K := by positivity
  have htend : Tendsto (fun c : ℝ ↦ K * c ^ (1 - 2 / q)) atTop atTop :=
    (tendsto_rpow_atTop hexp).const_mul_atTop hK
  obtain ⟨c, hc1, hcM⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (htend.eventually_gt_atTop M)).exists
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  refine ⟨c, hc0, lt_of_lt_of_le hcM ?_⟩
  refine le_trans ?_ (le_heisenbergRatio_selfDualGaussian_of_two_lt hc0 hq)
  have hden_pos : 0 < Real.sqrt 2 + 2 * c / Real.sqrt (c ^ 4 + 1) := by positivity
  have hden_le : Real.sqrt 2 + 2 * c / Real.sqrt (c ^ 4 + 1) ≤ 4 := by
    have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith [two_mul_div_sqrt_le_two hc0]
  have hnum_nn : 0 ≤ (1 / q) ^ (1 / q) * c ^ (1 - 2 / q) := by positivity
  calc
    K * c ^ (1 - 2 / q) = (1 / q) ^ (1 / q) * c ^ (1 - 2 / q) / 4 := by
      simp only [K]; ring
    _ ≤ (1 / q) ^ (1 / q) * c ^ (1 - 2 / q) /
          (Real.sqrt 2 + 2 * c / Real.sqrt (c ^ 4 + 1)) :=
      div_le_div_of_nonneg_left hnum_nn hden_pos hden_le

/-- Uniform upper bound `‖selfDualGaussian hc‖_2^2 ≤ 4` for all `c > 0`. -/
theorem norm_toLp_two_selfDualGaussian_sq_le_four {c : ℝ} (hc : 0 < c) :
    ‖(selfDualGaussian hc).toLp 2 volume‖ ^ 2 ≤ 4 := by
  rw [norm_toLp_two_selfDualGaussian_sq hc]
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith [two_mul_div_sqrt_le_two hc]

/-- Counterexample at `c = 1` to the printed `q = 2` three-term upper bound in Section 5.2
(line 263) of `arXiv:2304.13450v1`. -/
theorem norm_toLp_two_selfDualGaussian_erratum_counterexample :
    1 / Real.sqrt 2 + 1 / Real.sqrt 2 + (2 / Real.sqrt 2) * (1 / Real.sqrt ((1 : ℝ) ^ 4 + 1)) <
      ‖(selfDualGaussian zero_lt_one).toLp 2 volume‖ ^ 2 := by
  rw [norm_toLp_two_selfDualGaussian_sq zero_lt_one]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
  have hs2_gt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  have hlhs : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 +
      (2 / Real.sqrt 2) * (1 / Real.sqrt ((1 : ℝ) ^ 4 + 1)) = Real.sqrt 2 + 1 := by
    norm_num
    field_simp [hs2_ne]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hrhs :
      Real.sqrt 2 + 2 * (1 : ℝ) / Real.sqrt ((1 : ℝ) ^ 4 + 1) = Real.sqrt 2 + Real.sqrt 2 := by
    norm_num
  rw [hlhs, hrhs]
  linarith

/-- Three-term upper bound for `‖selfDualGaussian hc‖_q^2` when `0 < q < 2`. -/
theorem norm_toLp_sq_selfDualGaussian_le_of_lt_two {c q : ℝ} (hc : 0 < c) (hq0 : 0 < q)
    (hq2 : q < 2) :
    ‖(selfDualGaussian hc).toLp (ENNReal.ofReal q) volume‖ ^ 2 ≤
      (c ^ (1 - q / 2) / Real.sqrt q + c ^ (q / 2 - 1) / Real.sqrt q +
          2 ^ ((q + 1) / 2) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1))) ^ (2 / q) := by
  have hq2_nn : 0 ≤ q / 2 := by positivity
  have hq2_le : q / 2 ≤ 1 := by linarith
  rw [norm_toLp_ofReal_sq hc hq0]
  change _ ≤ sdgThreeTermSum c q ^ (2 / q)
  refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)
  rw [← integral_sdgThreeTermSum hc hq0]
  refine integral_mono (integrable_norm_rpow_selfDualGaussian hc hq0)
    (integrable_sdgThreeTerm hc hq0) fun x ↦ ?_
  rw [norm_selfDualGaussian_rpow hc q x]
  have h123 : (sdgTerm1 c x + sdgTerm2 c x + sdgTerm3 c x) ^ (q / 2) ≤
      (sdgTerm1 c x + sdgTerm2 c x) ^ (q / 2) + sdgTerm3 c x ^ (q / 2) :=
    Real.rpow_add_le_add_rpow (add_nonneg (sdgTerm1_nonneg hc x) (sdgTerm2_nonneg hc x))
      (sdgTerm3_nonneg c x) hq2_nn hq2_le
  have h12 : (sdgTerm1 c x + sdgTerm2 c x) ^ (q / 2) ≤
      sdgTerm1 c x ^ (q / 2) + sdgTerm2 c x ^ (q / 2) :=
    Real.rpow_add_le_add_rpow (sdgTerm1_nonneg hc x) (sdgTerm2_nonneg hc x) hq2_nn hq2_le
  linarith

/-- Three-term upper bound for `‖selfDualGaussian hc‖_q^2` when `2 < q`. -/
theorem norm_toLp_sq_selfDualGaussian_le_of_two_lt {c q : ℝ} (hc : 0 < c) (hq : 2 < q) :
    ‖(selfDualGaussian hc).toLp (ENNReal.ofReal q) volume‖ ^ 2 ≤
      3 ^ (1 - 2 / q) *
        (c ^ (1 - q / 2) / Real.sqrt q + c ^ (q / 2 - 1) / Real.sqrt q +
            2 ^ ((q + 1) / 2) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1))) ^ (2 / q) := by
  have hq0 : 0 < q := lt_trans zero_lt_two hq
  have hq2 : 1 ≤ q / 2 := by linarith
  rw [norm_toLp_ofReal_sq hc hq0]
  change _ ≤ 3 ^ (1 - 2 / q) * sdgThreeTermSum c q ^ (2 / q)
  have hpow3 : (3 : ℝ) ^ (1 - 2 / q) = ((3 : ℝ) ^ (q / 2 - 1)) ^ (2 / q) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    have hqne : q ≠ 0 := hq0.ne'
    field_simp [hqne]
  rw [hpow3, ← Real.mul_rpow (by positivity) (sdgThreeTermSum_pos hc hq0).le]
  refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) ?_ (by positivity)
  rw [← integral_sdgThreeTermSum hc hq0, ← integral_const_mul]
  refine integral_mono (integrable_norm_rpow_selfDualGaussian hc hq0)
    ((integrable_sdgThreeTerm hc hq0).const_mul _) fun x ↦ ?_
  rw [norm_selfDualGaussian_rpow hc q x]
  let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let z : Fin 3 → ℝ := ![3 * sdgTerm1 c x, 3 * sdgTerm2 c x, 3 * sdgTerm3 c x]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun _ _ ↦ by norm_num [w]
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    simp [w]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ z i := fun i _ ↦ by
    fin_cases i
    · exact mul_nonneg (by norm_num) (sdgTerm1_nonneg hc x)
    · exact mul_nonneg (by norm_num) (sdgTerm2_nonneg hc x)
    · exact mul_nonneg (by norm_num) (sdgTerm3_nonneg c x)
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w z hw hw1 hz hq2
  simp only [Fin.sum_univ_three, w, z, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hmean
  have hlhs : (1 / 3 * (3 * sdgTerm1 c x) + 1 / 3 * (3 * sdgTerm2 c x) +
      1 / 3 * (3 * sdgTerm3 c x)) = sdgTerm1 c x + sdgTerm2 c x + sdgTerm3 c x := by ring
  have hrhs : 1 / 3 * (3 * sdgTerm1 c x) ^ (q / 2) + 1 / 3 * (3 * sdgTerm2 c x) ^ (q / 2) +
      1 / 3 * (3 * sdgTerm3 c x) ^ (q / 2) =
      3 ^ (q / 2 - 1) * (sdgTerm1 c x ^ (q / 2) + sdgTerm2 c x ^ (q / 2) +
        sdgTerm3 c x ^ (q / 2)) := by
    simp only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sdgTerm1_nonneg hc x),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sdgTerm2_nonneg hc x),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (sdgTerm3_nonneg c x)]
    have h3 : (1 / 3 : ℝ) * (3 : ℝ) ^ (q / 2) = (3 : ℝ) ^ (q / 2 - 1) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
      ring
    calc
      1 / 3 * ((3 : ℝ) ^ (q / 2) * sdgTerm1 c x ^ (q / 2)) +
          1 / 3 * ((3 : ℝ) ^ (q / 2) * sdgTerm2 c x ^ (q / 2)) +
          1 / 3 * ((3 : ℝ) ^ (q / 2) * sdgTerm3 c x ^ (q / 2)) =
          (1 / 3 * (3 : ℝ) ^ (q / 2)) * (sdgTerm1 c x ^ (q / 2) + sdgTerm2 c x ^ (q / 2) +
            sdgTerm3 c x ^ (q / 2)) := by ring
      _ = 3 ^ (q / 2 - 1) * (sdgTerm1 c x ^ (q / 2) + sdgTerm2 c x ^ (q / 2) +
            sdgTerm3 c x ^ (q / 2)) := by rw [h3]
  rwa [hlhs, hrhs] at hmean

private lemma div_sqrt_pow4_add_one_le_one {c : ℝ} (hc : 0 < c) :
    c / Real.sqrt (c ^ 4 + 1) ≤ 1 := by
  have hsq : c ^ 2 ≤ c ^ 4 + 1 := by
    nlinarith [sq_nonneg (c ^ 2 - 1), sq_nonneg c]
  exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (Real.le_sqrt_of_sq_le hsq)

private lemma sdgThreeTermSum_le_of_lt_two {c q : ℝ} (hc : 1 ≤ c) (hq0 : 0 < q) (hq2 : q < 2) :
    sdgThreeTermSum c q ≤ ((2 + 2 ^ ((q + 1) / 2)) / Real.sqrt q) * c ^ (1 - q / 2) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hexp_pos : 0 ≤ 1 - q / 2 := by linarith
  have h_one_le : 1 ≤ c ^ (1 - q / 2) := Real.one_le_rpow hc hexp_pos
  have h_t2 : c ^ (q / 2 - 1) ≤ c ^ (1 - q / 2) :=
    Real.rpow_le_rpow_of_exponent_le hc (by linarith)
  have h_t3 : c / Real.sqrt (c ^ 4 + 1) ≤ c ^ (1 - q / 2) :=
    (div_sqrt_pow4_add_one_le_one hc0).trans h_one_le
  unfold sdgThreeTermSum
  calc
    c ^ (1 - q / 2) / Real.sqrt q + c ^ (q / 2 - 1) / Real.sqrt q +
        2 ^ ((q + 1) / 2) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1))
      ≤ c ^ (1 - q / 2) / Real.sqrt q + c ^ (1 - q / 2) / Real.sqrt q +
          2 ^ ((q + 1) / 2) / Real.sqrt q * c ^ (1 - q / 2) := by gcongr
    _ = ((2 + 2 ^ ((q + 1) / 2)) / Real.sqrt q) * c ^ (1 - q / 2) := by ring

private lemma sdgThreeTermSum_le_of_two_lt {c q : ℝ} (hc : 1 ≤ c) (hq : 2 < q) :
    sdgThreeTermSum c q ≤ ((2 + 2 ^ ((q + 1) / 2)) / Real.sqrt q) * c ^ (q / 2 - 1) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hexp_pos : 0 ≤ q / 2 - 1 := by linarith
  have h_one_le : 1 ≤ c ^ (q / 2 - 1) := Real.one_le_rpow hc hexp_pos
  have h_t1 : c ^ (1 - q / 2) ≤ c ^ (q / 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_le hc (by linarith)
  have h_t3 : c / Real.sqrt (c ^ 4 + 1) ≤ c ^ (q / 2 - 1) :=
    (div_sqrt_pow4_add_one_le_one hc0).trans h_one_le
  unfold sdgThreeTermSum
  calc
    c ^ (1 - q / 2) / Real.sqrt q + c ^ (q / 2 - 1) / Real.sqrt q +
        2 ^ ((q + 1) / 2) / Real.sqrt q * (c / Real.sqrt (c ^ 4 + 1))
      ≤ c ^ (q / 2 - 1) / Real.sqrt q + c ^ (q / 2 - 1) / Real.sqrt q +
          2 ^ ((q + 1) / 2) / Real.sqrt q * c ^ (q / 2 - 1) := by gcongr
    _ = ((2 + 2 ^ ((q + 1) / 2)) / Real.sqrt q) * c ^ (q / 2 - 1) := by ring

/-- Quantitative decay bound for `F_{q,p}(g_c)` when `1 < q ≤ 2 < p` and `c ≥ 1`. -/
theorem heisenbergLpRatio_selfDualGaussian_le_of_le_two {q p : ℝ} (hq0 : 1 < q) (hq2 : q ≤ 2)
    (hp : 2 < p) :
    ∃ C > 0, ∀ {c : ℝ} (hc : 1 ≤ c),
      heisenbergLpRatio (selfDualGaussian (lt_of_lt_of_le zero_lt_one hc))
          (ENNReal.ofReal q) (ENNReal.ofReal p) ≤
        C * c ^ (2 * (1 / q + 1 / p - 1)) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq0
  have hp_pos : 0 < p := lt_trans zero_lt_two hp
  rcases lt_or_eq_of_le hq2 with hq_lt | rfl
  · set Kq : ℝ := ((2 + 2 ^ ((q + 1) / 2)) / Real.sqrt q) ^ (2 / q)
    refine ⟨Kq / (1 / p) ^ (1 / p), by positivity, fun {c} hc ↦ ?_⟩
    have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
    rw [heisenbergLpRatio_selfDualGaussian hc0]
    have hnum : ‖(selfDualGaussian hc0).toLp (ENNReal.ofReal q) volume‖ ^ 2 ≤
        Kq * c ^ (2 / q - 1) := by
      refine (norm_toLp_sq_selfDualGaussian_le_of_lt_two hc0 hq_pos hq_lt).trans ?_
      have hsum := sdgThreeTermSum_le_of_lt_two hc hq_pos hq_lt
      have hrpow := Real.rpow_le_rpow (sdgThreeTermSum_pos hc0 hq_pos).le hsum
        (by positivity : 0 ≤ 2 / q)
      refine hrpow.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le]
      congr 2
      have hqne : q ≠ 0 := hq_pos.ne'
      field_simp [hqne]
    have hden : (1 / p) ^ (1 / p) * c ^ (1 - 2 / p) ≤
        ‖(selfDualGaussian hc0).toLp (ENNReal.ofReal p) volume‖ ^ 2 :=
      le_norm_toLp_sq_selfDualGaussian_of_two_lt hc0 hp
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    refine hdiv.trans_eq ?_
    rw [mul_div_mul_comm, ← Real.rpow_sub hc0]
    congr 2
    ring
  · refine ⟨4 / (1 / p) ^ (1 / p), by positivity, fun {c} hc ↦ ?_⟩
    have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
    rw [heisenbergLpRatio_selfDualGaussian hc0]
    have hnum : ‖(selfDualGaussian hc0).toLp (ENNReal.ofReal 2) volume‖ ^ 2 ≤ 4 := by
      have h2eq : ENNReal.ofReal 2 = 2 := by norm_num
      rw [h2eq]
      exact norm_toLp_two_selfDualGaussian_sq_le_four hc0
    have hden : (1 / p) ^ (1 / p) * c ^ (1 - 2 / p) ≤
        ‖(selfDualGaussian hc0).toLp (ENNReal.ofReal p) volume‖ ^ 2 :=
      le_norm_toLp_sq_selfDualGaussian_of_two_lt hc0 hp
    have hdiv := div_le_div₀ (by norm_num) hnum (by positivity) hden
    refine hdiv.trans_eq ?_
    rw [div_mul_eq_div_mul_one_div, one_div (c ^ (1 - 2 / p)), ← Real.rpow_neg hc0.le]
    congr 2
    ring

/-- Quantitative decay bound for `F_{q,p}(g_c)` when `2 < q < p` and `c ≥ 1`. -/
theorem heisenbergLpRatio_selfDualGaussian_le_of_two_lt {q p : ℝ} (hq : 2 < q) (hqp : q < p) :
    ∃ C > 0, ∀ {c : ℝ} (hc : 1 ≤ c),
      heisenbergLpRatio (selfDualGaussian (lt_of_lt_of_le zero_lt_one hc))
          (ENNReal.ofReal q) (ENNReal.ofReal p) ≤
        C * c ^ (2 * (1 / p - 1 / q)) := by
  have hq0 : 0 < q := lt_trans zero_lt_two hq
  have hp : 2 < p := lt_trans hq hqp
  set Kq : ℝ := 3 ^ (1 - 2 / q) * ((2 + 2 ^ ((q + 1) / 2)) / Real.sqrt q) ^ (2 / q)
  refine ⟨Kq / (1 / p) ^ (1 / p), by positivity, fun {c} hc ↦ ?_⟩
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  rw [heisenbergLpRatio_selfDualGaussian hc0]
  have hnum : ‖(selfDualGaussian hc0).toLp (ENNReal.ofReal q) volume‖ ^ 2 ≤
      Kq * c ^ (1 - 2 / q) := by
    refine (norm_toLp_sq_selfDualGaussian_le_of_two_lt hc0 hq).trans ?_
    have hsum := sdgThreeTermSum_le_of_two_lt hc hq
    have hrpow := Real.rpow_le_rpow (sdgThreeTermSum_pos hc0 hq0).le hsum
      (by positivity : 0 ≤ 2 / q)
    refine (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hc0.le _), ← Real.rpow_mul hc0.le]
    have hexp : (q / 2 - 1) * (2 / q) = 1 - 2 / q := by
      have hqne : q ≠ 0 := hq0.ne'
      field_simp [hqne]
    rw [hexp]
    simp only [Kq]
    ring
  have hden : (1 / p) ^ (1 / p) * c ^ (1 - 2 / p) ≤
      ‖(selfDualGaussian hc0).toLp (ENNReal.ofReal p) volume‖ ^ 2 :=
    le_norm_toLp_sq_selfDualGaussian_of_two_lt hc0 hp
  have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
  refine hdiv.trans_eq ?_
  rw [mul_div_mul_comm, ← Real.rpow_sub hc0]
  congr 2
  ring

private lemma exists_ge_one_mul_rpow_lt {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ c : ℝ, 1 ≤ c ∧ C * c ^ α < ε := by
  have htend : Tendsto (fun c : ℝ ↦ C * c ^ α) atTop (𝓝 0) := by
    have h0 : Tendsto (fun c : ℝ ↦ c ^ (-(-α))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (neg_pos.mpr hα)
    simpa [neg_neg, mul_zero] using h0.const_mul C
  exact ((eventually_ge_atTop (1 : ℝ)).and (htend.eventually_lt_const hε)).exists

/-- When `1 < q < p` and `1 / p + 1 / q < 1`, `heisenbergLpRatio` attains arbitrarily small
positive values along `selfDualGaussian hc`. -/
theorem exists_heisenbergLpRatio_selfDualGaussian_lt {q p : ℝ} (hq1 : 1 < q) (hqp : q < p)
    (hsum : 1 / p + 1 / q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∃ hc : 0 < c,
      heisenbergLpRatio (selfDualGaussian hc) (ENNReal.ofReal q) (ENNReal.ofReal p) < ε := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hp0 : 0 < p := lt_trans hq0 hqp
  rcases le_or_gt q 2 with hq2 | hq2
  · have hp : 2 < p := by
      have h1q : 1 / 2 ≤ 1 / q := one_div_le_one_div_of_le hq0 hq2
      have h1p : 1 / p < 1 / 2 := by linarith
      exact (one_div_lt_one_div hp0 zero_lt_two).mp h1p
    obtain ⟨C, -, hbd⟩ := heisenbergLpRatio_selfDualGaussian_le_of_le_two hq1 hq2 hp
    have hα : 2 * (1 / q + 1 / p - 1) < 0 := by linarith
    obtain ⟨c, hc1, hlt⟩ := exists_ge_one_mul_rpow_lt hα hε
    exact ⟨c, lt_of_lt_of_le zero_lt_one hc1, lt_of_le_of_lt (hbd hc1) hlt⟩
  · obtain ⟨C, -, hbd⟩ := heisenbergLpRatio_selfDualGaussian_le_of_two_lt hq2 hqp
    have hα : 2 * (1 / p - 1 / q) < 0 := by
      have h1 : 1 / p < 1 / q := one_div_lt_one_div_of_lt hq0 hqp
      linarith
    obtain ⟨c, hc1, hlt⟩ := exists_ge_one_mul_rpow_lt hα hε
    exact ⟨c, lt_of_lt_of_le zero_lt_one hc1, lt_of_le_of_lt (hbd hc1) hlt⟩

end Papers.arxiv_2304_13450
