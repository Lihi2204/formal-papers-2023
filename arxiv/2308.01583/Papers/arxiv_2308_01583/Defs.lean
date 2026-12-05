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

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog

/-!
# Core Definitions and Section 1 Identities for Arctan–Logarithmic Integrals

Core definitions and introductory identities from Xiaoyu Liu and Xinhua Xiong, *Values and
recurrence relations for integrals of powers of arctan and logarithm and associated Euler-like
sums* (`1-6.05.tex`, `arXiv:2308.01583v1`, lines 125–180;
public-domain dedication `CC0 1.0`):

* `paperI`: the integral family
  $I(a, p, q, r) = \int_0^1 \frac{x^{a-p} (\log x)^q (\arctan x)^p}{(1 + x^2)^r}\,dx$,
  interval integrability on $[0, 1]$, power-shift and $(\arctan x / x)^p$ rewritings, sign
  property $(-1)^q I(a, p, q, r) \ge 0$, and strict positivity for even $q$.
* `paperW3`: the trilogarithmic constant
  $W(3) = \mathrm{Im}\,\mathrm{Li}_3((1 + i)/2)$, its sine-series expansion
  $\sum_{n=1}^\infty \frac{\sin(n\pi/4)}{2^{n/2} n^3}$, its grouped alternating series
  $\sum_{n=0}^\infty \frac{(-1)^n}{2^{2n+2}} \left(\frac{2}{(4n+1)^3} + \frac{2}{(4n+2)^3} +
  \frac{1}{(4n+3)^3}\right)$, and the enclosure $0 < W(3) < 1$.
* `fracHarmonic`: the fractional-index harmonic number
  $H_x = \psi(x + 1) + \gamma$, its agreement with classical harmonic numbers at natural indices,
  shift recurrence $H_{x+1} = H_x + \frac{1}{x+1}$ for $x > -1$, difference formula, and the
  value $H_{-1/2} = -2\log 2$.
* `oddHarmonic_eq_harmonic_two_mul_sub`: the dyadic odd-harmonic identity
  $h_n = H_{2n} - \frac{1}{2} H_n$.

## Main declarations

- `Papers.arxiv_2308_01583.paperI`, `Papers.arxiv_2308_01583.paperI_def`,
  `Papers.arxiv_2308_01583.intervalIntegrable_paperI_integrand`,
  `Papers.arxiv_2308_01583.paperI_add_eq_integral`,
  `Papers.arxiv_2308_01583.paperI_add_eq_integral_div_pow`,
  `Papers.arxiv_2308_01583.paperI_eq_integral_div_pow`,
  `Papers.arxiv_2308_01583.paperI_nonneg_neg_one_pow`,
  `Papers.arxiv_2308_01583.paperI_pos_of_even`.
- `Papers.arxiv_2308_01583.paperW3`, `Papers.arxiv_2308_01583.paperW3_def`,
  `Papers.arxiv_2308_01583.hasSum_paperW3_sin`, `Papers.arxiv_2308_01583.paperW3_eq_tsum_sin`,
  `Papers.arxiv_2308_01583.hasSum_paperW3_grouped`,
  `Papers.arxiv_2308_01583.paperW3_eq_tsum_grouped`,
  `Papers.arxiv_2308_01583.paperW3_pos`, `Papers.arxiv_2308_01583.paperW3_lt_one`.
- `Papers.arxiv_2308_01583.fracHarmonic`, `Papers.arxiv_2308_01583.fracHarmonic_def`,
  `Papers.arxiv_2308_01583.fracHarmonic_natCast`, `Papers.arxiv_2308_01583.fracHarmonic_zero`,
  `Papers.arxiv_2308_01583.fracHarmonic_sub_fracHarmonic`,
  `Papers.arxiv_2308_01583.fracHarmonic_add_one`,
  `Papers.arxiv_2308_01583.fracHarmonic_neg_half`.
- `Papers.arxiv_2308_01583.oddHarmonic_eq_harmonic_two_mul_sub`.

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 1 (lines 125–180):
  - Line 148 ($h_n = H_{2n} - \frac{1}{2} H_n$): `oddHarmonic_eq_harmonic_two_mul_sub`.
  - Line 150 ($I(a, p, q, r)$): `paperI`, `paperI_def`,
    `intervalIntegrable_paperI_integrand`, `paperI_add_eq_integral`,
    `paperI_nonneg_neg_one_pow`, `paperI_pos_of_even`, together with the $(\arctan x / x)^p$
    rewriting `paperI_eq_integral_div_pow` and `paperI_add_eq_integral_div_pow` (used on line 186).
  - Lines 172–175 ($W(3)$): `paperW3`, `paperW3_def`, `hasSum_paperW3_sin`,
    `paperW3_eq_tsum_sin`, `hasSum_paperW3_grouped`, `paperW3_eq_tsum_grouped`, `paperW3_pos`,
    `paperW3_lt_one`.
  - Fractional harmonic numbers $H_x = \psi(x + 1) + \gamma$ (used throughout Sections 2–3):
    `fracHarmonic`, `fracHarmonic_def`, `fracHarmonic_natCast`, `fracHarmonic_zero`,
    `fracHarmonic_sub_fracHarmonic`, `fracHarmonic_add_one`, `fracHarmonic_neg_half`.

## Formalization Notes

- On line 172 of `1-6.05.tex`, $W(3)$ is written as $\mathrm{Im}(\mathrm{Li}_3((1 \pm i)/2))$,
  whereas $\mathrm{Im}(\mathrm{Li}_3((1 - i)/2)) = -\mathrm{Im}(\mathrm{Li}_3((1 + i)/2))$;
  the series on lines 173–174 correspond to $(1 + i)/2$, which `paperW3` uses.
- Line 186 of `1-6.05.tex` rewrites $I(a, p, q, r)$ using $x^a (\arctan x / x)^p$, matching
  `paperI_eq_integral_div_pow` under $p \le a$ (or `paperI_add_eq_integral_div_pow` at $(a + p)$
  with prefactor $x^{a+p}$).
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set
open scoped Topology

/-! ### The Integral Family `paperI` -/

/-- The arctan–logarithmic integral family
$I(a, p, q, r) = \int_0^1 \frac{x^{a-p} (\log x)^q (\arctan x)^p}{(1 + x^2)^r}\,dx$
for $a, p, q, r \in \mathbb{N}$ (with natural subtraction `a - p`). -/
noncomputable def paperI (a p q r : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (a - p) * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r

/-- Definitional unfolding of `Papers.arxiv_2308_01583.paperI`. -/
theorem paperI_def (a p q r : ℕ) :
    paperI a p q r =
      ∫ x in (0 : ℝ)..1,
        x ^ (a - p) * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r := rfl

private lemma neg_log_pow_le_rpow_neg_half {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (q : ℕ) :
    (-Real.log x) ^ q ≤ (2 : ℝ) ^ q * (q.factorial : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
  have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)
  have hexp : ((-Real.log x) / 2) ^ q / (q.factorial : ℝ) ≤ Real.exp ((-Real.log x) / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (-Real.log x) / 2) (q + 1)
    exact (Finset.single_le_sum (fun j _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self q))).trans hsum
  have hrpow : Real.exp ((-Real.log x) / 2) = x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  rw [hrpow, div_pow, div_div, div_le_iff₀ (by positivity)] at hexp
  linarith

/-- For all $a, p, q, r \in \mathbb{N}$, the defining integrand of `paperI a p q r` is interval
integrable on $[0, 1]$. -/
theorem intervalIntegrable_paperI_integrand (a p q r : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (a - p) * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r)
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hcont : ContinuousOn
      (fun x : ℝ ↦ x ^ (a - p) * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r)
      (Ioo 0 1) := by
    refine ((ContinuousOn.pow continuousOn_id (a - p) |>.mul
      (ContinuousOn.pow (Real.continuousOn_log.mono
        fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne') q)).mul
        (Real.continuous_arctan.continuousOn.pow p)).div
      ((continuousOn_const.add (continuousOn_id.pow 2)).pow r) fun x _ ↦ by positivity
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioo 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  let C : ℝ := (2 : ℝ) ^ q * (q.factorial : ℝ) * (Real.pi / 2) ^ p
  refine (hpow.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ ?_))
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2.le
  have hxpow : x ^ (a - p) ≤ 1 := pow_le_one₀ hx0.le hx1
  have harc : |Real.arctan x| ≤ Real.pi / 2 := (abs_lt.mpr (Real.arctan_mem_Ioo x)).le
  have hden : (1 : ℝ) ≤ (1 + x ^ 2) ^ r := one_le_pow₀ (by linarith [sq_nonneg x])
  have hlog : |Real.log x| ^ q ≤ (2 : ℝ) ^ q * (q.factorial : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1)]
    exact neg_log_pow_le_rpow_neg_half hx0 hx1 q
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ r)]
  refine (div_le_self (by positivity) hden).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0.le _), abs_pow, abs_pow]
  calc
    x ^ (a - p) * |Real.log x| ^ q * |Real.arctan x| ^ p
      ≤ 1 * ((2 : ℝ) ^ q * (q.factorial : ℝ) * x ^ (-(1 / 2 : ℝ))) * (Real.pi / 2) ^ p := by
        gcongr
    _ = C * x ^ (-(1 / 2 : ℝ)) := by dsimp [C]; ring

/-- Shifting `a` to `a + p` cancels the natural subtraction `a - p` in `paperI`. -/
theorem paperI_add_eq_integral (a p q r : ℕ) :
    paperI (a + p) p q r =
      ∫ x in (0 : ℝ)..1,
        x ^ a * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r := by
  rw [paperI_def, Nat.add_sub_cancel]

/-- Expressing `paperI a p q r` via `(Real.arctan x / x) ^ p` whenever `p ≤ a`. -/
theorem paperI_eq_integral_div_pow {a p q r : ℕ} (hpa : p ≤ a) :
    paperI a p q r =
      ∫ x in (0 : ℝ)..1,
        x ^ a * (Real.log x) ^ q * (Real.arctan x / x) ^ p / (1 + x ^ 2) ^ r := by
  rw [paperI_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  by_cases hx : x = 0
  · subst hx
    cases p with
    | zero => simp
    | succ p' => simp [zero_pow (Nat.succ_ne_zero p')]
  · have hpow : x ^ a = x ^ (a - p) * x ^ p := by
      rw [← pow_add, Nat.sub_add_cancel hpa]
    rw [hpow, div_pow]
    have hxp : x ^ p ≠ 0 := pow_ne_zero p hx
    field_simp [hxp]

/-- Expressing `paperI (a + p) p q r` with prefactor `x ^ (a + p)` and `(Real.arctan x / x) ^ p`.
-/
theorem paperI_add_eq_integral_div_pow (a p q r : ℕ) :
    paperI (a + p) p q r =
      ∫ x in (0 : ℝ)..1,
        x ^ (a + p) * (Real.log x) ^ q * (Real.arctan x / x) ^ p / (1 + x ^ 2) ^ r :=
  paperI_eq_integral_div_pow (Nat.le_add_left p a)

private lemma paperI_mul_neg_one_pow_pos (a p q r : ℕ) :
    0 < (-1 : ℝ) ^ q * paperI a p q r := by
  rw [paperI_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_paperI_integrand a p q r).const_mul ((-1 : ℝ) ^ q)) (fun x hx ↦ ?_)
    zero_lt_one
  have hx0 : 0 < x := hx.1
  have hlog : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx0 hx.2)
  have harc : 0 < Real.arctan x := Real.arctan_pos.mpr hx0
  have heq : (-1 : ℝ) ^ q *
      (x ^ (a - p) * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r) =
      x ^ (a - p) * (-Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r := by
    rw [neg_eq_neg_one_mul (Real.log x), mul_pow]; ring
  rw [heq]
  positivity

/-- Sign property of `paperI`: `(-1) ^ q * paperI a p q r ≥ 0` for all `a, p, q, r : ℕ`. -/
theorem paperI_nonneg_neg_one_pow (a p q r : ℕ) :
    0 ≤ (-1 : ℝ) ^ q * paperI a p q r :=
  (paperI_mul_neg_one_pow_pos a p q r).le

/-- For even `q`, `paperI a p q r` is strictly positive. -/
theorem paperI_pos_of_even {a p q r : ℕ} (hq : Even q) :
    0 < paperI a p q r := by
  simpa only [hq.neg_one_pow, one_mul] using paperI_mul_neg_one_pow_pos a p q r

/-! ### The Trilogarithmic Constant `paperW3` -/

/-- The trilogarithmic constant $W(3) = \mathrm{Im}\,\mathrm{Li}_3((1 + i) / 2)$. -/
noncomputable def paperW3 : ℝ :=
  (TauCeti.Polylog.polylog 3 ((1 + Complex.I) / 2)).im

/-- Definitional unfolding of `Papers.arxiv_2308_01583.paperW3`. -/
theorem paperW3_def :
    paperW3 = (TauCeti.Polylog.polylog 3 ((1 + Complex.I) / 2)).im := rfl

private lemma one_add_I_div_two_eq :
    (1 + Complex.I) / 2 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [mul_comm Complex.I ((Real.pi / 4 : ℝ) : ℂ), Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrhs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((↑(Real.sqrt 2 / 2) : ℂ) +
      (↑(Real.sqrt 2 / 2) : ℂ) * Complex.I) =
      (((Real.sqrt 2)⁻¹ * (Real.sqrt 2 / 2) : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ * (Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hval : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 / 2) = 1 / 2 := by
    field_simp [hs]
  rw [hrhs, hval]
  push_cast; ring

private lemma norm_one_add_I_div_two_lt_one : ‖(1 + Complex.I) / 2‖ < 1 := by
  rw [one_add_I_div_two_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_comm Complex.I ((Real.pi / 4 : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact inv_lt_one_of_one_lt₀ (by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num))

/-- `HasSum` sine-series expansion for `paperW3`:
$W(3) = \sum_{n=0}^\infty \frac{\sin((n+1)\pi/4)}{2^{(n+1)/2} (n+1)^3}$. -/
theorem hasSum_paperW3_sin :
    HasSum (fun n : ℕ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi / 4) /
      ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ 3)) paperW3 := by
  let z : ℂ := (1 + Complex.I) / 2
  have hz : ‖z‖ < 1 := norm_one_add_I_div_two_lt_one
  have hsum_c : Summable (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ 3)) := by
    have h := MultipleZeta.summable_multipleHarmonicUnit_mul_pow_div_pow
      (k := 3) (Or.inl ⟨by decide, hz.le⟩) 0
    exact h.congr fun n ↦ by simp
  have hval : (∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℂ) ^ 3)) = TauCeti.Polylog.polylog 3 z := by
    rw [← MultipleZeta.multiplePolylog_singleton 3 z]
    exact MultipleZeta.multiplePolylog_singleton_eq_tauCeti hz
  have him : HasSum (fun n : ℕ ↦ (z ^ (n + 1) / ((n + 1 : ℂ) ^ 3)).im) paperW3 := by
    rw [paperW3_def, ← hval]
    exact Complex.hasSum_im hsum_c.hasSum
  refine him.congr_fun fun n ↦ ?_
  have hz_eq : z = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := one_add_I_div_two_eq
  rw [hz_eq, mul_pow, ← Complex.exp_nat_mul]
  have hexp : ((n + 1 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((((n + 1 : ℕ) : ℝ) * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hden : ((n + 1 : ℂ) ^ 3) = ((((n + 1 : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
  have hsqrt : ((Real.sqrt 2)⁻¹ : ℝ) ^ (n + 1) = ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))⁻¹ := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul zero_le_two]
    congr 2; ring
  rw [hexp, Complex.exp_ofReal_mul_I, ← Complex.ofReal_pow, hden, Complex.div_ofReal_im]
  have him_prod :
      ((((Real.sqrt 2)⁻¹ : ℝ) ^ (n + 1) : ℝ) : ℂ) *
        ((Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi / 4) : ℂ) +
          (Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi / 4) : ℂ) * Complex.I) =
      (((Real.sqrt 2)⁻¹ ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi / 4) : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi / 4) : ℝ) : ℂ) *
          Complex.I := by
    push_cast; ring
  rw [him_prod, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im,
    Complex.ofReal_re, hsqrt, inv_mul_eq_div, div_div]

/-- Sine-series expansion for `paperW3`:
$W(3) = \sum_{n=0}^\infty \frac{\sin((n+1)\pi/4)}{2^{(n+1)/2} (n+1)^3}$. -/
theorem paperW3_eq_tsum_sin :
    paperW3 =
      ∑' n : ℕ, Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi / 4) /
        ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ^ 3) :=
  hasSum_paperW3_sin.tsum_eq.symm

private lemma paperW3_sin_block (n : ℕ) :
    (Real.sin (((4 * n + 1 : ℕ) : ℝ) * Real.pi / 4) /
        ((2 : ℝ) ^ (((4 * n + 1 : ℕ) : ℝ) / 2) * ((4 * n + 1 : ℕ) : ℝ) ^ 3) +
      Real.sin (((4 * n + 2 : ℕ) : ℝ) * Real.pi / 4) /
        ((2 : ℝ) ^ (((4 * n + 2 : ℕ) : ℝ) / 2) * ((4 * n + 2 : ℕ) : ℝ) ^ 3) +
      Real.sin (((4 * n + 3 : ℕ) : ℝ) * Real.pi / 4) /
        ((2 : ℝ) ^ (((4 * n + 3 : ℕ) : ℝ) / 2) * ((4 * n + 3 : ℕ) : ℝ) ^ 3) +
      Real.sin (((4 * n + 4 : ℕ) : ℝ) * Real.pi / 4) /
        ((2 : ℝ) ^ (((4 * n + 4 : ℕ) : ℝ) / 2) * ((4 * n + 4 : ℕ) : ℝ) ^ 3)) =
      (-1 : ℝ) ^ n / (2 : ℝ) ^ (2 * n + 2) *
        (2 / (4 * (n : ℝ) + 1) ^ 3 + 2 / (4 * (n : ℝ) + 2) ^ 3 + 1 / (4 * (n : ℝ) + 3) ^ 3) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsin1 :
      Real.sin (((4 * n + 1 : ℕ) : ℝ) * Real.pi / 4) = (-1 : ℝ) ^ n * (Real.sqrt 2 / 2) := by
    rw [show (((4 * n + 1 : ℕ) : ℝ) * Real.pi / 4) = Real.pi / 4 + (n : ℤ) * Real.pi by
      push_cast; ring, Real.sin_add_int_mul_pi, Real.sin_pi_div_four, zpow_natCast, mul_comm]
  have hsin2 : Real.sin (((4 * n + 2 : ℕ) : ℝ) * Real.pi / 4) = (-1 : ℝ) ^ n := by
    rw [show (((4 * n + 2 : ℕ) : ℝ) * Real.pi / 4) = Real.pi / 2 + (n : ℤ) * Real.pi by
      push_cast; ring, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, zpow_natCast, mul_one]
  have hsin3 :
      Real.sin (((4 * n + 3 : ℕ) : ℝ) * Real.pi / 4) = (-1 : ℝ) ^ n * (Real.sqrt 2 / 2) := by
    rw [show (((4 * n + 3 : ℕ) : ℝ) * Real.pi / 4) = (Real.pi - Real.pi / 4) + (n : ℤ) * Real.pi by
      push_cast; ring, Real.sin_add_int_mul_pi, Real.sin_pi_sub, Real.sin_pi_div_four,
      zpow_natCast, mul_comm]
  have hsin4 : Real.sin (((4 * n + 4 : ℕ) : ℝ) * Real.pi / 4) = 0 := by
    rw [show (((4 * n + 4 : ℕ) : ℝ) * Real.pi / 4) = ((n + 1 : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_nat_mul_pi]
  have hpow1 : (2 : ℝ) ^ (((4 * n + 1 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (2 * n) * Real.sqrt 2 := by
    rw [show (((4 * n + 1 : ℕ) : ℝ) / 2) = ((2 * n : ℕ) : ℝ) + (1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_add zero_lt_two, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hpow2 : (2 : ℝ) ^ (((4 * n + 2 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (2 * n + 1) := by
    rw [show (((4 * n + 2 : ℕ) : ℝ) / 2) = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hpow3 : (2 : ℝ) ^ (((4 * n + 3 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (2 * n + 1) * Real.sqrt 2 := by
    rw [show (((4 * n + 3 : ℕ) : ℝ) / 2) = ((2 * n + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_add zero_lt_two, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hsin1, hsin2, hsin3, hsin4, hpow1, hpow2, hpow3, zero_div, add_zero]
  push_cast
  have h2n : (2 : ℝ) ^ (2 * n + 2) = (2 : ℝ) ^ (2 * n) * 4 := by rw [pow_add]; norm_num
  have h2n1 : (2 : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ (2 * n) * 2 := by rw [pow_succ]
  have h2ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have d1 : (4 * (n : ℝ) + 1) ^ 3 ≠ 0 := by positivity
  have d2 : (4 * (n : ℝ) + 2) ^ 3 ≠ 0 := by positivity
  have d3 : (4 * (n : ℝ) + 3) ^ 3 ≠ 0 := by positivity
  rw [h2n, h2n1]
  field_simp [hs, h2ne, d1, d2, d3]
  nlinarith [hsq]

private lemma paperW3_grouped_summable :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 : ℝ) ^ (2 * n + 2) *
      (2 / (4 * (n : ℝ) + 1) ^ 3 + 2 / (4 * (n : ℝ) + 2) ^ 3 + 1 / (4 * (n : ℝ) + 3) ^ 3)) := by
  have hgeom : Summable (fun n : ℕ ↦ 5 * (1 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 5
  refine hgeom.of_norm_bounded fun n ↦ ?_
  have h1 : (1 : ℝ) ≤ (4 * (n : ℝ) + 1) ^ 3 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : (1 : ℝ) ≤ (4 * (n : ℝ) + 2) ^ 3 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h3 : (1 : ℝ) ≤ (4 * (n : ℝ) + 3) ^ 3 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsum : 2 / (4 * (n : ℝ) + 1) ^ 3 + 2 / (4 * (n : ℝ) + 2) ^ 3 +
      1 / (4 * (n : ℝ) + 3) ^ 3 ≤ 5 := by
    have ha : 2 / (4 * (n : ℝ) + 1) ^ 3 ≤ 2 := div_le_self (by norm_num) h1
    have hb : 2 / (4 * (n : ℝ) + 2) ^ 3 ≤ 2 := div_le_self (by norm_num) h2
    have hc : 1 / (4 * (n : ℝ) + 3) ^ 3 ≤ 1 := div_le_self (by norm_num) h3
    linarith
  have hnonneg : 0 ≤ 2 / (4 * (n : ℝ) + 1) ^ 3 + 2 / (4 * (n : ℝ) + 2) ^ 3 +
      1 / (4 * (n : ℝ) + 3) ^ 3 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (2 * n + 2)), abs_of_nonneg hnonneg]
  have hpow : 1 / (2 : ℝ) ^ (2 * n + 2) ≤ (1 / 4 : ℝ) ^ n := by
    have h4 : (2 : ℝ) ^ (2 * n + 2) = (4 : ℝ) ^ n * 4 := by
      rw [pow_add, pow_mul]; norm_num
    rw [h4, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [pow_pos (by norm_num : (0 : ℝ) < 4) n])
  calc
    1 / (2 : ℝ) ^ (2 * n + 2) *
        (2 / (4 * (n : ℝ) + 1) ^ 3 + 2 / (4 * (n : ℝ) + 2) ^ 3 + 1 / (4 * (n : ℝ) + 3) ^ 3)
      ≤ (1 / 4 : ℝ) ^ n * 5 := mul_le_mul hpow hsum hnonneg (by positivity)
    _ = 5 * (1 / 4 : ℝ) ^ n := by ring

/-- `HasSum` grouped alternating series for `paperW3`:
$W(3) = \sum_{n=0}^\infty \frac{(-1)^n}{2^{2n+2}}
\left(\frac{2}{(4n+1)^3} + \frac{2}{(4n+2)^3} + \frac{1}{(4n+3)^3}\right)$. -/
theorem hasSum_paperW3_grouped :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 : ℝ) ^ (2 * n + 2) *
      (2 / (4 * (n : ℝ) + 1) ^ 3 + 2 / (4 * (n : ℝ) + 2) ^ 3 + 1 / (4 * (n : ℝ) + 3) ^ 3))
      paperW3 := by
  let f : ℕ → ℝ := fun k ↦ Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / 4) /
    ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) * ((k + 1 : ℕ) : ℝ) ^ 3)
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / (2 : ℝ) ^ (2 * n + 2) *
    (2 / (4 * (n : ℝ) + 1) ^ 3 + 2 / (4 * (n : ℝ) + 2) ^ 3 + 1 / (4 * (n : ℝ) + 3) ^ 3)
  have hpart (N : ℕ) : ∑ n ∈ Finset.range N, g n = ∑ k ∈ Finset.range (4 * N), f k := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 4 * (N + 1) = 4 * N + 4 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have hb := paperW3_sin_block N
      dsimp only [g, f]
      linarith
  have h4 : Tendsto (fun N : ℕ ↦ 4 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have ht : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g n) atTop (𝓝 paperW3) := by
    simp_rw [hpart]
    exact hasSum_paperW3_sin.tendsto_sum_nat.comp h4
  have htsum : ∑' n : ℕ, g n = paperW3 :=
    tendsto_nhds_unique paperW3_grouped_summable.hasSum.tendsto_sum_nat ht
  exact htsum ▸ paperW3_grouped_summable.hasSum

/-- Grouped alternating series for `paperW3`:
$W(3) = \sum_{n=0}^\infty \frac{(-1)^n}{2^{2n+2}}
\left(\frac{2}{(4n+1)^3} + \frac{2}{(4n+2)^3} + \frac{1}{(4n+3)^3}\right)$. -/
theorem paperW3_eq_tsum_grouped :
    paperW3 = ∑' n : ℕ, (-1 : ℝ) ^ n / (2 : ℝ) ^ (2 * n + 2) *
      (2 / (4 * (n : ℝ) + 1) ^ 3 + 2 / (4 * (n : ℝ) + 2) ^ 3 + 1 / (4 * (n : ℝ) + 3) ^ 3) :=
  hasSum_paperW3_grouped.tsum_eq.symm

private noncomputable def paperW3BlockMag (n : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (2 * n + 2) *
    (2 / (4 * (n : ℝ) + 1) ^ 3 + 2 / (4 * (n : ℝ) + 2) ^ 3 + 1 / (4 * (n : ℝ) + 3) ^ 3)

private lemma paperW3BlockMag_antitone : Antitone paperW3BlockMag := by
  intro m n hmn
  have hm : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  dsimp only [paperW3BlockMag]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · refine add_le_add (add_le_add ?_ ?_) ?_ <;>
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 3)

private lemma paperW3BlockMag_zero : paperW3BlockMag 0 = 247 / 432 := by
  dsimp [paperW3BlockMag]; norm_num

/-- Strict positivity $0 < W(3)$. -/
theorem paperW3_pos : 0 < paperW3 := by
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * paperW3BlockMag n
  have hsum : HasSum g paperW3 := by
    refine hasSum_paperW3_grouped.congr_fun fun n ↦ ?_
    dsimp [g, paperW3BlockMag]; ring
  have h2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have ht : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), g k) atTop (𝓝 paperW3) :=
    hsum.tendsto_sum_nat.comp h2
  have hpair (N : ℕ) : ∑ k ∈ Finset.range (2 * N), g k =
      ∑ m ∈ Finset.range N, (paperW3BlockMag (2 * m) - paperW3BlockMag (2 * m + 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      dsimp only [g]
      rw [(even_two_mul N).neg_one_pow, (odd_two_mul_add_one N).neg_one_pow]
      ring
  have hlow : ∀ᶠ N in atTop, paperW3BlockMag 0 - paperW3BlockMag 1 ≤
      ∑ k ∈ Finset.range (2 * N), g k := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hpair]
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    have hsub : paperW3BlockMag (2 * 0) - paperW3BlockMag (2 * 0 + 1) ≤
        ∑ m ∈ Finset.range N, (paperW3BlockMag (2 * m) - paperW3BlockMag (2 * m + 1)) :=
      Finset.single_le_sum (f := fun m ↦ paperW3BlockMag (2 * m) - paperW3BlockMag (2 * m + 1))
        (fun m _ ↦ sub_nonneg.mpr (paperW3BlockMag_antitone (Nat.le_succ (2 * m)))) h0
    simpa only [mul_zero, zero_add] using hsub
  have hle : paperW3BlockMag 0 - paperW3BlockMag 1 ≤ paperW3 := ge_of_tendsto ht hlow
  have hb1 : paperW3BlockMag 1 < 1 / 16 := by
    dsimp [paperW3BlockMag]; norm_num
  have hb0 : 1 / 2 < paperW3BlockMag 0 := by
    rw [paperW3BlockMag_zero]; norm_num
  linarith

/-- Upper bound $W(3) < 1$. -/
theorem paperW3_lt_one : paperW3 < 1 := by
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * paperW3BlockMag n
  have hsum : HasSum g paperW3 := by
    refine hasSum_paperW3_grouped.congr_fun fun n ↦ ?_
    dsimp [g, paperW3BlockMag]; ring
  have h2 : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have ht : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N + 1), g k) atTop (𝓝 paperW3) :=
    hsum.tendsto_sum_nat.comp h2
  have hpair (N : ℕ) : ∑ k ∈ Finset.range (2 * N + 1), g k =
      paperW3BlockMag 0 -
        ∑ m ∈ Finset.range N, (paperW3BlockMag (2 * m + 1) - paperW3BlockMag (2 * m + 2)) := by
    induction N with
    | zero => simp [g]
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 2 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      dsimp only [g]
      rw [(odd_two_mul_add_one N).neg_one_pow,
        show 2 * N + 1 + 1 = 2 * (N + 1) by omega, (even_two_mul (N + 1)).neg_one_pow]
      ring
  have hup : ∀ᶠ N in atTop, ∑ k ∈ Finset.range (2 * N + 1), g k ≤ paperW3BlockMag 0 := by
    filter_upwards with N
    rw [hpair]
    have hs : 0 ≤ ∑ m ∈ Finset.range N,
        (paperW3BlockMag (2 * m + 1) - paperW3BlockMag (2 * m + 2)) :=
      Finset.sum_nonneg fun m _ ↦
        sub_nonneg.mpr (paperW3BlockMag_antitone (Nat.le_succ (2 * m + 1)))
    linarith
  have hle : paperW3 ≤ paperW3BlockMag 0 := le_of_tendsto ht hup
  rw [paperW3BlockMag_zero] at hle
  linarith

/-! ### Fractional-Index Harmonic Numbers and Odd Harmonic Numbers -/

/-- Fractional-index harmonic number $H_x = \psi(x + 1) + \gamma$, extending classical harmonic
numbers $H_n$ to real indices $x > -1$. -/
noncomputable def fracHarmonic (x : ℝ) : ℝ :=
  Real.digamma (x + 1) + Real.eulerMascheroniConstant

/-- Definitional unfolding of `Papers.arxiv_2308_01583.fracHarmonic`. -/
theorem fracHarmonic_def (x : ℝ) :
    fracHarmonic x = Real.digamma (x + 1) + Real.eulerMascheroniConstant := rfl

/-- At natural numbers $n \in \mathbb{N}$, `fracHarmonic (n : ℝ)` agrees with `harmonic n`. -/
@[simp, grind =]
theorem fracHarmonic_natCast (n : ℕ) :
    fracHarmonic (n : ℝ) = (harmonic n : ℝ) := by
  rw [fracHarmonic_def]
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.digamma_ofReal]
  have h := Complex.digamma_nat_add_one n
  push_cast at h ⊢
  rw [h]
  ring

/-- At $x = 0$, `fracHarmonic 0 = 0`. -/
@[simp, grind =]
theorem fracHarmonic_zero : fracHarmonic 0 = 0 := by
  simpa using fracHarmonic_natCast 0

/-- Difference of two fractional harmonic numbers in terms of `Real.digamma`:
$H_x - H_y = \psi(x + 1) - \psi(y + 1)$. -/
theorem fracHarmonic_sub_fracHarmonic (x y : ℝ) :
    fracHarmonic x - fracHarmonic y = Real.digamma (x + 1) - Real.digamma (y + 1) := by
  rw [fracHarmonic_def, fracHarmonic_def]; ring

/-- Shift recurrence for `fracHarmonic`: for $x > -1$, $H_{x+1} = H_x + \frac{1}{x+1}$. -/
theorem fracHarmonic_add_one {x : ℝ} (hx : -1 < x) :
    fracHarmonic (x + 1) = fracHarmonic x + 1 / (x + 1) := by
  rw [fracHarmonic_def, fracHarmonic_def]
  have hx1 : ∀ m : ℕ, x + 1 ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [add_right_comm x 1 1, Real.digamma_apply_add_one hx1]
  ring

/-- Half-integer evaluation $H_{-1/2} = -2 \log 2$. -/
theorem fracHarmonic_neg_half :
    fracHarmonic (-1 / 2 : ℝ) = -2 * Real.log 2 := by
  rw [fracHarmonic_def]
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.digamma_ofReal, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
    Complex.digamma_one_half, ← Complex.ofReal_ofNat 2,
    ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- Odd harmonic number identity $h_n = H_{2n} - \frac{1}{2} H_n$. -/
theorem oddHarmonic_eq_harmonic_two_mul_sub (n : ℕ) :
    Harmonic.oddHarmonic n 1 = (harmonic (2 * n) : ℝ) - 1 / 2 * (harmonic n : ℝ) := by
  have h := Harmonic.genHarmonic_two_mul n 1
  rw [Harmonic.genHarmonic_one, Harmonic.genHarmonic_one, Real.rpow_neg_one] at h
  linarith

end Papers.arxiv_2308_01583
