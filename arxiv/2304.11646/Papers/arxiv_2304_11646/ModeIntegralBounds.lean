module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Papers.arxiv_2304_11646.Feldman

/-!
# Single-Mode Weierstrass Iterated Integrals and Frequency-Gap Regime Estimates

Complete formalization of the single-mode cosine and sine iterated integrals $J^{n,\ell}(s, t)$ and
$J_{\sin}^{n,\ell}(s, t)$, their algebraic identities (Chen's relation, step-two shuffle symmetry,
and integration by parts), and Bounds (i)–(iv) across resonant, multiplicatively independent, and
multiplicatively dependent frequency pairs (including the $n = 0$ and $\ell = 0$ boundary modes)
for `arXiv:2304.11646` (`main.tex`).

## Main declarations

- **Single-mode cosine and sine iterated integrals**: `weierstrassModeIntegral`,
  `weierstrassModeIntegral_eq_integral`, `weierstrassModeIntegral_self`,
  `weierstrassModeIntegral_sub_sub_eq`, `weierstrassModeIntegral_add_swap_eq`,
  `weierstrassSinModeIntegral`, `weierstrassSinModeIntegral_eq_integral`,
  `weierstrassSinModeIntegral_self`, `weierstrassSinModeIntegral_sub_sub_eq`,
  `weierstrassSinModeIntegral_add_swap_eq`.
- **Bounds (i)–(iii) and integration by parts**: `abs_weierstrassModeIntegral_le_sq`,
  `abs_weierstrassSinModeIntegral_le_sq`, `abs_weierstrassModeIntegral_le_mul_abs_sub_right`,
  `abs_weierstrassSinModeIntegral_le_mul_abs_sub_right`, `weierstrassModeIntegral_eq_add_integral`,
  `weierstrassSinModeIntegral_eq_sub_integral`, `abs_weierstrassModeIntegral_le_mul_abs_sub_left`,
  `abs_weierstrassSinModeIntegral_le_mul_abs_sub_left`.
- **Bound (iv) across resonance and frequency-gap regimes**:
  `weierstrassModeIntegral_eq_of_pow_eq`, `abs_weierstrassModeIntegral_le_two_of_pow_eq`,
  `weierstrassSinModeIntegral_eq_of_pow_eq`, `abs_weierstrassSinModeIntegral_le_two_of_pow_eq`,
  `weierstrassModeIntegral_eq_of_pow_ne`, `abs_weierstrassModeIntegral_le_div_add_three`,
  `weierstrassSinModeIntegral_eq_of_pow_ne`, `abs_weierstrassSinModeIntegral_le_div_add_three`,
  `exists_abs_weierstrassModeIntegral_le_rpow_max_of_irrational`,
  `abs_weierstrassModeIntegral_le_five_of_not_irrational`,
  `abs_weierstrassSinModeIntegral_le_five_of_not_irrational`,
  `exists_abs_weierstrassModeIntegral_and_sin_le_mul_rpow`,
  `exists_abs_weierstrassModeIntegral_le_mul_rpow`,
  `exists_abs_weierstrassSinModeIntegral_le_mul_rpow`.

## Source correspondence

- Prop. 3.2 proof, Eq. (3.7) (line 246): `weierstrassModeIntegral`,
  `weierstrassModeIntegral_eq_integral`.
- Prop. 3.2 proof, Bounds (i)–(iii) (lines 251–278): `abs_weierstrassModeIntegral_le_sq`,
  `abs_weierstrassSinModeIntegral_le_sq`, `abs_weierstrassModeIntegral_le_mul_abs_sub_right`,
  `abs_weierstrassSinModeIntegral_le_mul_abs_sub_right`, `weierstrassModeIntegral_eq_add_integral`,
  `weierstrassSinModeIntegral_eq_sub_integral`, `abs_weierstrassModeIntegral_le_mul_abs_sub_left`,
  `abs_weierstrassSinModeIntegral_le_mul_abs_sub_left`.
- Prop. 3.2 proof, Bound (iv) & `\label{eq:bound-iv}` (lines 282–333):
  `weierstrassModeIntegral_eq_of_pow_eq`, `abs_weierstrassModeIntegral_le_two_of_pow_eq`,
  `weierstrassSinModeIntegral_eq_of_pow_eq`, `abs_weierstrassSinModeIntegral_le_two_of_pow_eq`,
  `weierstrassModeIntegral_eq_of_pow_ne`, `abs_weierstrassModeIntegral_le_div_add_three`,
  `weierstrassSinModeIntegral_eq_of_pow_ne`, `abs_weierstrassSinModeIntegral_le_div_add_three`,
  `exists_abs_weierstrassModeIntegral_le_rpow_max_of_irrational`,
  `abs_weierstrassModeIntegral_le_five_of_not_irrational`,
  `abs_weierstrassSinModeIntegral_le_five_of_not_irrational`,
  `exists_abs_weierstrassModeIntegral_and_sin_le_mul_rpow`,
  `exists_abs_weierstrassModeIntegral_le_mul_rpow`,
  `exists_abs_weierstrassSinModeIntegral_le_mul_rpow`.

## Formalization Notes

1. In the proof of Proposition 3.2 (line 295), the antiderivative omits $\pi$ inside the cosine
   arguments; the outer $\pi$ cancels upon differentiating, leaving line 304 unaffected
   (`weierstrassModeIntegral_eq_of_pow_ne`).
2. In Case 2 (lines 308–313), Fel'dman's lemma requires $n, \ell \ge 1$; the boundary modes
   $n = 0$ or $\ell = 0$ satisfy $|J^{n,\ell}(s, t)| \le 5$ directly
   (`exists_abs_weierstrassModeIntegral_and_sin_le_mul_rpow`).
-/

@[expose] public section

namespace Papers.arxiv_2304_11646

/-! ### 1. Private `C¹` single-mode iterated-integral kernel -/

private noncomputable def modeKernel (f g : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ r in s..t, (f r - f s) * deriv g r

private lemma modeKernel_eq_integral {f g g' : ℝ → ℝ} (hg : ∀ r, HasDerivAt g (g' r) r)
    (s t : ℝ) : modeKernel f g s t = ∫ r in s..t, (f r - f s) * g' r := by
  simp only [modeKernel, (hg _).deriv]

private lemma modeKernel_eq_sub_basepoint {f f' g g' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r)
    (hg'_cont : Continuous g') (s t : ℝ) :
    modeKernel f g s t = (∫ r in s..t, f r * g' r) - f s * (g t - g s) := by
  have hf_cont : Continuous f := Differentiable.continuous fun r ↦ (hf r).differentiableAt
  have hint1 : IntervalIntegrable (fun r ↦ f r * g' r) MeasureTheory.volume s t :=
    (hf_cont.mul hg'_cont).intervalIntegrable s t
  have hint2 : IntervalIntegrable (fun r ↦ f s * g' r) MeasureTheory.volume s t :=
    (continuous_const.mul hg'_cont).intervalIntegrable s t
  have hconst : ∫ r in s..t, f s * g' r = f s * (g t - g s) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hg r)
        (hg'_cont.intervalIntegrable s t)]
  rw [modeKernel_eq_integral hg, ← hconst, ← intervalIntegral.integral_sub hint1 hint2]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma modeKernel_sub_sub_eq {f f' g g' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r)
    (hg'_cont : Continuous g') (s u t : ℝ) :
    modeKernel f g s t - modeKernel f g s u - modeKernel f g u t =
      (f u - f s) * (g t - g u) := by
  have hf_cont : Continuous f := Differentiable.continuous fun r ↦ (hf r).differentiableAt
  have hcont : Continuous (fun r ↦ f r * g' r) := hf_cont.mul hg'_cont
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) s u)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) u t)
  rw [modeKernel_eq_sub_basepoint hf hg hg'_cont s t,
    modeKernel_eq_sub_basepoint hf hg hg'_cont s u,
    modeKernel_eq_sub_basepoint hf hg hg'_cont u t, ← hadj]
  ring

private lemma modeKernel_add_swap_eq {f f' g g' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r)
    (hf'_cont : Continuous f') (hg'_cont : Continuous g') (s t : ℝ) :
    modeKernel f g s t + modeKernel g f s t = (f t - f s) * (g t - g s) := by
  have hf_cont : Continuous f := Differentiable.continuous fun r ↦ (hf r).differentiableAt
  have hg_cont : Continuous g := Differentiable.continuous fun r ↦ (hg r).differentiableAt
  have hint1 : IntervalIntegrable (fun r ↦ (f r - f s) * g' r) MeasureTheory.volume s t :=
    ((hf_cont.sub continuous_const).mul hg'_cont).intervalIntegrable s t
  have hint2 : IntervalIntegrable (fun r ↦ (g r - g s) * f' r) MeasureTheory.volume s t :=
    ((hg_cont.sub continuous_const).mul hf'_cont).intervalIntegrable s t
  rw [modeKernel_eq_integral hg, modeKernel_eq_integral hf,
    ← intervalIntegral.integral_add hint1 hint2]
  let h : ℝ → ℝ := fun r ↦ (f r - f s) * (g r - g s)
  have hh : ∀ r ∈ Set.uIcc s t,
      HasDerivAt h ((f r - f s) * g' r + (g r - g s) * f' r) r := fun r _ ↦ by
    convert ((hf r).sub_const (f s)).mul ((hg r).sub_const (g s)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh (hint1.add hint2)]; simp [h]

private lemma modeKernel_self_func_eq {f f' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hf'_cont : Continuous f') (s t : ℝ) :
    modeKernel f f s t = (1 / 2 : ℝ) * (f t - f s) ^ 2 := by
  linarith [modeKernel_add_swap_eq hf hf hf'_cont hf'_cont s t, sq (f t - f s)]

private lemma modeKernel_ibp_eq {f f' g g' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r)
    (hf'_cont : Continuous f') (hg'_cont : Continuous g') (s t : ℝ) :
    modeKernel f g s t = (f t - f s) * g t - ∫ r in s..t, g r * f' r := by
  have hf_cont : Continuous f := Differentiable.continuous fun r ↦ (hf r).differentiableAt
  have hg_cont : Continuous g := Differentiable.continuous fun r ↦ (hg r).differentiableAt
  have hint1 : IntervalIntegrable (fun r ↦ (f r - f s) * g' r) MeasureTheory.volume s t :=
    ((hf_cont.sub continuous_const).mul hg'_cont).intervalIntegrable s t
  have hint2 : IntervalIntegrable (fun r ↦ g r * f' r) MeasureTheory.volume s t :=
    (hg_cont.mul hf'_cont).intervalIntegrable s t
  let h : ℝ → ℝ := fun r ↦ (f r - f s) * g r
  have hh : ∀ r ∈ Set.uIcc s t,
      HasDerivAt h ((f r - f s) * g' r + g r * f' r) r := fun r _ ↦ by
    convert ((hf r).sub_const (f s)).mul (hg r) using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  simp only [h, sub_self, zero_mul, sub_zero] at hftc
  rw [modeKernel_eq_integral hg]; linarith

private lemma abs_sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hf'_le : ∀ r, |f' r| ≤ L) (x y : ℝ) :
    |f x - f y| ≤ L * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun r _ ↦ (hf r).differentiableAt)
      (fun r _ ↦ by rw [(hf r).deriv, Real.norm_eq_abs]; exact hf'_le r)
      (Set.mem_univ y) (Set.mem_univ x)

private lemma abs_sub_left_le_on_uIoc {s t r : ℝ} (hr : r ∈ Set.uIoc s t) :
    |r - s| ≤ |t - s| := by
  rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hr) with ⟨hsr, hrt⟩ | ⟨htr, hrs⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hsr), abs_of_nonneg (sub_nonneg.mpr (hsr.trans hrt))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hrs), abs_of_nonpos (sub_nonpos.mpr (htr.trans hrs))]
    linarith

private lemma abs_modeKernel_le_sq {f f' g g' : ℝ → ℝ} {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁)
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r)
    (hf'_le : ∀ r, |f' r| ≤ ω₁) (hg'_le : ∀ r, |g' r| ≤ ω₂) (s t : ℝ) :
    |modeKernel f g s t| ≤ ω₁ * ω₂ * (t - s) ^ 2 := by
  rw [modeKernel_eq_integral hg]
  have hbound : ∀ r ∈ Set.uIoc s t, ‖(f r - f s) * g' r‖ ≤ ω₁ * ω₂ * |t - s| := fun r hr ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |f r - f s| ≤ ω₁ * |t - s| :=
      (abs_sub_le_of_hasDerivAt_le hf hf'_le r s).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_le_on_uIoc hr) hω₁)
    calc
      |f r - f s| * |g' r| ≤ (ω₁ * |t - s|) * ω₂ :=
        mul_le_mul h1 (hg'_le r) (abs_nonneg _) (mul_nonneg hω₁ (abs_nonneg _))
      _ = ω₁ * ω₂ * |t - s| := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hint
  calc
    |∫ r in s..t, (f r - f s) * g' r| ≤ ω₁ * ω₂ * |t - s| * |t - s| := hint
    _ = ω₁ * ω₂ * |t - s| ^ 2 := by ring
    _ = ω₁ * ω₂ * (t - s) ^ 2 := by rw [sq_abs]

private lemma abs_modeKernel_le_right {f g g' : ℝ → ℝ} {ω₂ : ℝ}
    (hg : ∀ r, HasDerivAt g (g' r) r) (hf_le : ∀ r, |f r| ≤ 1)
    (hg'_le : ∀ r, |g' r| ≤ ω₂) (s t : ℝ) :
    |modeKernel f g s t| ≤ 2 * ω₂ * |t - s| := by
  rw [modeKernel_eq_integral hg]
  have hbound : ∀ r ∈ Set.uIoc s t, ‖(f r - f s) * g' r‖ ≤ 2 * ω₂ := fun r _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have hsub : |f r - f s| ≤ 2 := (abs_sub _ _).trans (by linarith [hf_le r, hf_le s])
    exact mul_le_mul hsub (hg'_le r) (abs_nonneg _) zero_le_two
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma abs_modeKernel_le_left {f f' g g' : ℝ → ℝ} {ω₁ : ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r)
    (hf'_cont : Continuous f') (hg'_cont : Continuous g')
    (hg_le : ∀ r, |g r| ≤ 1) (hf'_le : ∀ r, |f' r| ≤ ω₁) (s t : ℝ) :
    |modeKernel f g s t| ≤ 2 * ω₁ * |t - s| := by
  have hω₁ : 0 ≤ ω₁ := (abs_nonneg (f' 0)).trans (hf'_le 0)
  rw [modeKernel_ibp_eq hf hg hf'_cont hg'_cont s t]
  have hterm1 : |(f t - f s) * g t| ≤ ω₁ * |t - s| := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_sub_le_of_hasDerivAt_le hf hf'_le t s) (hg_le t)
      (abs_nonneg _) (mul_nonneg hω₁ (abs_nonneg _))
  have hterm2 : |∫ r in s..t, g r * f' r| ≤ ω₁ * |t - s| := by
    have hbound : ∀ r ∈ Set.uIoc s t, ‖g r * f' r‖ ≤ ω₁ := fun r _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      simpa using mul_le_mul (hg_le r) (hf'_le r) (abs_nonneg _) zero_le_one
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  linarith [abs_sub ((f t - f s) * g t) (∫ r in s..t, g r * f' r)]

private lemma hasDerivAt_cos_mul (ω r : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (ω * u)) (-ω * Real.sin (ω * r)) r :=
  (((hasDerivAt_id' r).const_mul ω).cos).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (ω r : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (ω * u)) (ω * Real.cos (ω * r)) r :=
  (((hasDerivAt_id' r).const_mul ω).sin).congr_deriv (by ring)

private lemma abs_cos_sub_cos_le_two (x y : ℝ) : |Real.cos x - Real.cos y| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y])

private lemma abs_sin_sub_sin_le_two (x y : ℝ) : |Real.sin x - Real.sin y| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one y])

/-! ### 2. Single-mode cosine and sine iterated integrals and structural identities -/

/-- Single-mode cosine iterated integral
$J^{n,\ell}(s, t) = \int_s^t (\cos(b_1^n \pi r) - \cos(b_1^n \pi s))
\frac{\mathrm{d}}{\mathrm{d}r}\cos(b_2^\ell \pi r)\,\mathrm{d}r$. -/
noncomputable def weierstrassModeIntegral (b₁ b₂ n ℓ : ℕ) (s t : ℝ) : ℝ :=
  ∫ r in s..t,
    (Real.cos ((b₁ : ℝ) ^ n * Real.pi * r) - Real.cos ((b₁ : ℝ) ^ n * Real.pi * s)) *
      deriv (fun u ↦ Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * u)) r

theorem weierstrassModeIntegral_def (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassModeIntegral b₁ b₂ n ℓ s t =
      ∫ r in s..t,
        (Real.cos ((b₁ : ℝ) ^ n * Real.pi * r) - Real.cos ((b₁ : ℝ) ^ n * Real.pi * s)) *
          deriv (fun u ↦ Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * u)) r := rfl

private lemma weierstrassModeIntegral_eq_modeKernel (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassModeIntegral b₁ b₂ n ℓ s t =
      modeKernel (fun u ↦ Real.cos ((b₁ : ℝ) ^ n * Real.pi * u))
        (fun u ↦ Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * u)) s t := rfl

/-- Explicit derivative form of the single-mode cosine iterated integral. -/
theorem weierstrassModeIntegral_eq_integral (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassModeIntegral b₁ b₂ n ℓ s t =
      ∫ r in s..t,
        (Real.cos ((b₁ : ℝ) ^ n * Real.pi * r) - Real.cos ((b₁ : ℝ) ^ n * Real.pi * s)) *
          (-(b₂ : ℝ) ^ ℓ * Real.pi * Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * r)) := by
  rw [weierstrassModeIntegral_eq_modeKernel,
    modeKernel_eq_integral (hasDerivAt_cos_mul ((b₂ : ℝ) ^ ℓ * Real.pi))]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

@[simp, grind =]
theorem weierstrassModeIntegral_self (b₁ b₂ n ℓ : ℕ) (t : ℝ) :
    weierstrassModeIntegral b₁ b₂ n ℓ t t = 0 :=
  intervalIntegral.integral_same

/-- Chen's multiplicative relation for a single cosine mode pair across all $s, u, t \in
\mathbb{R}$. -/
theorem weierstrassModeIntegral_sub_sub_eq (b₁ b₂ n ℓ : ℕ) (s u t : ℝ) :
    weierstrassModeIntegral b₁ b₂ n ℓ s t - weierstrassModeIntegral b₁ b₂ n ℓ s u -
        weierstrassModeIntegral b₁ b₂ n ℓ u t =
      (Real.cos ((b₁ : ℝ) ^ n * Real.pi * u) - Real.cos ((b₁ : ℝ) ^ n * Real.pi * s)) *
        (Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * t) - Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * u)) :=
  modeKernel_sub_sub_eq (hasDerivAt_cos_mul ((b₁ : ℝ) ^ n * Real.pi))
    (hasDerivAt_cos_mul ((b₂ : ℝ) ^ ℓ * Real.pi)) (by fun_prop) s u t

/-- Step-two shuffle identity for a single cosine mode pair across all $s, t \in \mathbb{R}$. -/
theorem weierstrassModeIntegral_add_swap_eq (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassModeIntegral b₁ b₂ n ℓ s t + weierstrassModeIntegral b₂ b₁ ℓ n s t =
      (Real.cos ((b₁ : ℝ) ^ n * Real.pi * t) - Real.cos ((b₁ : ℝ) ^ n * Real.pi * s)) *
        (Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * t) - Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * s)) :=
  modeKernel_add_swap_eq (hasDerivAt_cos_mul ((b₁ : ℝ) ^ n * Real.pi))
    (hasDerivAt_cos_mul ((b₂ : ℝ) ^ ℓ * Real.pi)) (by fun_prop) (by fun_prop) s t

/-- Single-mode sine iterated integral
$J_{\sin}^{n,\ell}(s, t) = \int_s^t (\sin(b_1^n \pi r) - \sin(b_1^n \pi s))
\frac{\mathrm{d}}{\mathrm{d}r}\sin(b_2^\ell \pi r)\,\mathrm{d}r$. -/
noncomputable def weierstrassSinModeIntegral (b₁ b₂ n ℓ : ℕ) (s t : ℝ) : ℝ :=
  ∫ r in s..t,
    (Real.sin ((b₁ : ℝ) ^ n * Real.pi * r) - Real.sin ((b₁ : ℝ) ^ n * Real.pi * s)) *
      deriv (fun u ↦ Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * u)) r

theorem weierstrassSinModeIntegral_def (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassSinModeIntegral b₁ b₂ n ℓ s t =
      ∫ r in s..t,
        (Real.sin ((b₁ : ℝ) ^ n * Real.pi * r) - Real.sin ((b₁ : ℝ) ^ n * Real.pi * s)) *
          deriv (fun u ↦ Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * u)) r := rfl

private lemma weierstrassSinModeIntegral_eq_modeKernel (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassSinModeIntegral b₁ b₂ n ℓ s t =
      modeKernel (fun u ↦ Real.sin ((b₁ : ℝ) ^ n * Real.pi * u))
        (fun u ↦ Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * u)) s t := rfl

/-- Explicit derivative form of the single-mode sine iterated integral. -/
theorem weierstrassSinModeIntegral_eq_integral (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassSinModeIntegral b₁ b₂ n ℓ s t =
      ∫ r in s..t,
        (Real.sin ((b₁ : ℝ) ^ n * Real.pi * r) - Real.sin ((b₁ : ℝ) ^ n * Real.pi * s)) *
          ((b₂ : ℝ) ^ ℓ * Real.pi * Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * r)) := by
  rw [weierstrassSinModeIntegral_eq_modeKernel,
    modeKernel_eq_integral (hasDerivAt_sin_mul ((b₂ : ℝ) ^ ℓ * Real.pi))]

@[simp, grind =]
theorem weierstrassSinModeIntegral_self (b₁ b₂ n ℓ : ℕ) (t : ℝ) :
    weierstrassSinModeIntegral b₁ b₂ n ℓ t t = 0 :=
  intervalIntegral.integral_same

/-- Chen's multiplicative relation for a single sine mode pair across all $s, u, t \in
\mathbb{R}$. -/
theorem weierstrassSinModeIntegral_sub_sub_eq (b₁ b₂ n ℓ : ℕ) (s u t : ℝ) :
    weierstrassSinModeIntegral b₁ b₂ n ℓ s t - weierstrassSinModeIntegral b₁ b₂ n ℓ s u -
        weierstrassSinModeIntegral b₁ b₂ n ℓ u t =
      (Real.sin ((b₁ : ℝ) ^ n * Real.pi * u) - Real.sin ((b₁ : ℝ) ^ n * Real.pi * s)) *
        (Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * t) - Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * u)) :=
  modeKernel_sub_sub_eq (hasDerivAt_sin_mul ((b₁ : ℝ) ^ n * Real.pi))
    (hasDerivAt_sin_mul ((b₂ : ℝ) ^ ℓ * Real.pi)) (by fun_prop) s u t

/-- Step-two shuffle identity for a single sine mode pair across all $s, t \in \mathbb{R}$. -/
theorem weierstrassSinModeIntegral_add_swap_eq (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassSinModeIntegral b₁ b₂ n ℓ s t + weierstrassSinModeIntegral b₂ b₁ ℓ n s t =
      (Real.sin ((b₁ : ℝ) ^ n * Real.pi * t) - Real.sin ((b₁ : ℝ) ^ n * Real.pi * s)) *
        (Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * t) - Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * s)) :=
  modeKernel_add_swap_eq (hasDerivAt_sin_mul ((b₁ : ℝ) ^ n * Real.pi))
    (hasDerivAt_sin_mul ((b₂ : ℝ) ^ ℓ * Real.pi)) (by fun_prop) (by fun_prop) s t

/-! ### 3. Bounds (i), (ii), and (iii) and integration by parts -/

private lemma abs_neg_freq_mul_sin_le (b k : ℕ) (r : ℝ) :
    |-((b : ℝ) ^ k * Real.pi) * Real.sin ((b : ℝ) ^ k * Real.pi * r)| ≤
      (b : ℝ) ^ k * Real.pi := by
  have hnn : 0 ≤ (b : ℝ) ^ k * Real.pi := by positivity
  rw [abs_mul, abs_neg, abs_of_nonneg hnn]
  exact mul_le_of_le_one_right hnn (Real.abs_sin_le_one _)

private lemma abs_freq_mul_cos_le (b k : ℕ) (r : ℝ) :
    |((b : ℝ) ^ k * Real.pi) * Real.cos ((b : ℝ) ^ k * Real.pi * r)| ≤
      (b : ℝ) ^ k * Real.pi := by
  have hnn : 0 ≤ (b : ℝ) ^ k * Real.pi := by positivity
  rw [abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)

/-- Short-time quadratic estimate $|J^{n,\ell}(s, t)| \le \pi^2 b_1^n b_2^\ell (t - s)^2$ for all
$b_1, b_2, n, \ell \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem abs_weierstrassModeIntegral_le_sq (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤
      Real.pi ^ 2 * (b₁ : ℝ) ^ n * (b₂ : ℝ) ^ ℓ * (t - s) ^ 2 := by
  have h := abs_modeKernel_le_sq (by positivity)
    (hasDerivAt_cos_mul ((b₁ : ℝ) ^ n * Real.pi)) (hasDerivAt_cos_mul ((b₂ : ℝ) ^ ℓ * Real.pi))
    (abs_neg_freq_mul_sin_le b₁ n) (abs_neg_freq_mul_sin_le b₂ ℓ) s t
  rw [weierstrassModeIntegral_eq_modeKernel]
  linarith [show ((b₁ : ℝ) ^ n * Real.pi) * ((b₂ : ℝ) ^ ℓ * Real.pi) * (t - s) ^ 2 =
    Real.pi ^ 2 * (b₁ : ℝ) ^ n * (b₂ : ℝ) ^ ℓ * (t - s) ^ 2 by ring]

/-- Short-time quadratic estimate $|J_{\sin}^{n,\ell}(s, t)| \le \pi^2 b_1^n b_2^\ell (t - s)^2$
for all $b_1, b_2, n, \ell \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem abs_weierstrassSinModeIntegral_le_sq (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤
      Real.pi ^ 2 * (b₁ : ℝ) ^ n * (b₂ : ℝ) ^ ℓ * (t - s) ^ 2 := by
  have h := abs_modeKernel_le_sq (by positivity)
    (hasDerivAt_sin_mul ((b₁ : ℝ) ^ n * Real.pi)) (hasDerivAt_sin_mul ((b₂ : ℝ) ^ ℓ * Real.pi))
    (abs_freq_mul_cos_le b₁ n) (abs_freq_mul_cos_le b₂ ℓ) s t
  rw [weierstrassSinModeIntegral_eq_modeKernel]
  linarith [show ((b₁ : ℝ) ^ n * Real.pi) * ((b₂ : ℝ) ^ ℓ * Real.pi) * (t - s) ^ 2 =
    Real.pi ^ 2 * (b₁ : ℝ) ^ n * (b₂ : ℝ) ^ ℓ * (t - s) ^ 2 by ring]

/-- Integrator-frequency linear estimate $|J^{n,\ell}(s, t)| \le 2 \pi b_2^\ell |t - s|$ for all
$b_1, b_2, n, \ell \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem abs_weierstrassModeIntegral_le_mul_abs_sub_right (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤ 2 * Real.pi * (b₂ : ℝ) ^ ℓ * |t - s| := by
  have h := abs_modeKernel_le_right (hasDerivAt_cos_mul ((b₂ : ℝ) ^ ℓ * Real.pi))
    (fun _ ↦ Real.abs_cos_le_one _) (abs_neg_freq_mul_sin_le b₂ ℓ)
    (f := fun u ↦ Real.cos ((b₁ : ℝ) ^ n * Real.pi * u)) s t
  rw [weierstrassModeIntegral_eq_modeKernel]
  linarith [show 2 * ((b₂ : ℝ) ^ ℓ * Real.pi) * |t - s| =
    2 * Real.pi * (b₂ : ℝ) ^ ℓ * |t - s| by ring]

/-- Integrator-frequency linear estimate $|J_{\sin}^{n,\ell}(s, t)| \le 2 \pi b_2^\ell |t - s|$ for
all $b_1, b_2, n, \ell \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem abs_weierstrassSinModeIntegral_le_mul_abs_sub_right (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤ 2 * Real.pi * (b₂ : ℝ) ^ ℓ * |t - s| := by
  have h := abs_modeKernel_le_right (hasDerivAt_sin_mul ((b₂ : ℝ) ^ ℓ * Real.pi))
    (fun _ ↦ Real.abs_sin_le_one _) (abs_freq_mul_cos_le b₂ ℓ)
    (f := fun u ↦ Real.sin ((b₁ : ℝ) ^ n * Real.pi * u)) s t
  rw [weierstrassSinModeIntegral_eq_modeKernel]
  linarith [show 2 * ((b₂ : ℝ) ^ ℓ * Real.pi) * |t - s| =
    2 * Real.pi * (b₂ : ℝ) ^ ℓ * |t - s| by ring]

/-- Integration-by-parts identity rewriting the cosine mode integral so that differentiation falls
on $\cos(b_1^n \pi r)$. -/
theorem weierstrassModeIntegral_eq_add_integral (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassModeIntegral b₁ b₂ n ℓ s t =
      (Real.cos ((b₁ : ℝ) ^ n * Real.pi * t) - Real.cos ((b₁ : ℝ) ^ n * Real.pi * s)) *
          Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * t) +
        (b₁ : ℝ) ^ n * Real.pi *
          ∫ r in s..t, Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * r) *
            Real.sin ((b₁ : ℝ) ^ n * Real.pi * r) := by
  rw [weierstrassModeIntegral_eq_modeKernel,
    modeKernel_ibp_eq (hasDerivAt_cos_mul ((b₁ : ℝ) ^ n * Real.pi))
      (hasDerivAt_cos_mul ((b₂ : ℝ) ^ ℓ * Real.pi)) (by fun_prop) (by fun_prop) s t]
  have hint :
      (∫ r in s..t, Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * r) *
          (-((b₁ : ℝ) ^ n * Real.pi) * Real.sin ((b₁ : ℝ) ^ n * Real.pi * r))) =
        -((b₁ : ℝ) ^ n * Real.pi *
          ∫ r in s..t, Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * r) *
            Real.sin ((b₁ : ℝ) ^ n * Real.pi * r)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

/-- Integration-by-parts identity rewriting the sine mode integral so that differentiation falls on
$\sin(b_1^n \pi r)$. -/
theorem weierstrassSinModeIntegral_eq_sub_integral (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    weierstrassSinModeIntegral b₁ b₂ n ℓ s t =
      (Real.sin ((b₁ : ℝ) ^ n * Real.pi * t) - Real.sin ((b₁ : ℝ) ^ n * Real.pi * s)) *
          Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * t) -
        (b₁ : ℝ) ^ n * Real.pi *
          ∫ r in s..t, Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * r) *
            Real.cos ((b₁ : ℝ) ^ n * Real.pi * r) := by
  rw [weierstrassSinModeIntegral_eq_modeKernel,
    modeKernel_ibp_eq (hasDerivAt_sin_mul ((b₁ : ℝ) ^ n * Real.pi))
      (hasDerivAt_sin_mul ((b₂ : ℝ) ^ ℓ * Real.pi)) (by fun_prop) (by fun_prop) s t]
  have hint :
      (∫ r in s..t, Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * r) *
          (((b₁ : ℝ) ^ n * Real.pi) * Real.cos ((b₁ : ℝ) ^ n * Real.pi * r))) =
        (b₁ : ℝ) ^ n * Real.pi *
          ∫ r in s..t, Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * r) *
            Real.cos ((b₁ : ℝ) ^ n * Real.pi * r) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

/-- Integrand-frequency linear estimate $|J^{n,\ell}(s, t)| \le 2 \pi b_1^n |t - s|$ via
integration by parts for all $b_1, b_2, n, \ell \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem abs_weierstrassModeIntegral_le_mul_abs_sub_left (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤ 2 * Real.pi * (b₁ : ℝ) ^ n * |t - s| := by
  have h := abs_modeKernel_le_left (hasDerivAt_cos_mul ((b₁ : ℝ) ^ n * Real.pi))
    (hasDerivAt_cos_mul ((b₂ : ℝ) ^ ℓ * Real.pi)) (by fun_prop) (by fun_prop)
    (fun _ ↦ Real.abs_cos_le_one _) (abs_neg_freq_mul_sin_le b₁ n) s t
  rw [weierstrassModeIntegral_eq_modeKernel]
  linarith [show 2 * ((b₁ : ℝ) ^ n * Real.pi) * |t - s| =
    2 * Real.pi * (b₁ : ℝ) ^ n * |t - s| by ring]

/-- Integrand-frequency linear estimate $|J_{\sin}^{n,\ell}(s, t)| \le 2 \pi b_1^n |t - s|$ via
integration by parts for all $b_1, b_2, n, \ell \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem abs_weierstrassSinModeIntegral_le_mul_abs_sub_left (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤ 2 * Real.pi * (b₁ : ℝ) ^ n * |t - s| := by
  have h := abs_modeKernel_le_left (hasDerivAt_sin_mul ((b₁ : ℝ) ^ n * Real.pi))
    (hasDerivAt_sin_mul ((b₂ : ℝ) ^ ℓ * Real.pi)) (by fun_prop) (by fun_prop)
    (fun _ ↦ Real.abs_sin_le_one _) (abs_freq_mul_cos_le b₁ n) s t
  rw [weierstrassSinModeIntegral_eq_modeKernel]
  linarith [show 2 * ((b₁ : ℝ) ^ n * Real.pi) * |t - s| =
    2 * Real.pi * (b₁ : ℝ) ^ n * |t - s| by ring]

/-! ### 4. Bound (iv): resonant evaluation, off-resonance antiderivative, and unified bound -/

/-- Exact evaluation $J^{n,\ell}(s, t) = \frac{1}{2}(\cos(b_1^n \pi t) - \cos(b_1^n \pi s))^2$ in
the resonant case $b_1^n = b_2^\ell$. -/
theorem weierstrassModeIntegral_eq_of_pow_eq {b₁ b₂ n ℓ : ℕ} (h : b₁ ^ n = b₂ ^ ℓ) (s t : ℝ) :
    weierstrassModeIntegral b₁ b₂ n ℓ s t =
      (1 / 2 : ℝ) * (Real.cos ((b₁ : ℝ) ^ n * Real.pi * t) -
        Real.cos ((b₁ : ℝ) ^ n * Real.pi * s)) ^ 2 := by
  have hR : (b₂ : ℝ) ^ ℓ = (b₁ : ℝ) ^ n := by exact_mod_cast h.symm
  rw [weierstrassModeIntegral_eq_modeKernel]; simp only [hR]
  exact modeKernel_self_func_eq (hasDerivAt_cos_mul ((b₁ : ℝ) ^ n * Real.pi)) (by fun_prop) s t

/-- Uniform bound $|J^{n,\ell}(s, t)| \le 2$ in the resonant case $b_1^n = b_2^\ell$. -/
theorem abs_weierstrassModeIntegral_le_two_of_pow_eq {b₁ b₂ n ℓ : ℕ} (h : b₁ ^ n = b₂ ^ ℓ)
    (s t : ℝ) : |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤ 2 := by
  rw [weierstrassModeIntegral_eq_of_pow_eq h s t, abs_of_nonneg (by positivity)]
  have hdiff := abs_cos_sub_cos_le_two ((b₁ : ℝ) ^ n * Real.pi * t) ((b₁ : ℝ) ^ n * Real.pi * s)
  have hsq : (Real.cos ((b₁ : ℝ) ^ n * Real.pi * t) -
      Real.cos ((b₁ : ℝ) ^ n * Real.pi * s)) ^ 2 ≤ 2 ^ 2 :=
    sq_le_sq.mpr (by simpa using hdiff)
  linarith

/-- Exact evaluation $J_{\sin}^{n,\ell}(s, t) =
\frac{1}{2}(\sin(b_1^n \pi t) - \sin(b_1^n \pi s))^2$ in the resonant case $b_1^n = b_2^\ell$. -/
theorem weierstrassSinModeIntegral_eq_of_pow_eq {b₁ b₂ n ℓ : ℕ} (h : b₁ ^ n = b₂ ^ ℓ)
    (s t : ℝ) :
    weierstrassSinModeIntegral b₁ b₂ n ℓ s t =
      (1 / 2 : ℝ) * (Real.sin ((b₁ : ℝ) ^ n * Real.pi * t) -
        Real.sin ((b₁ : ℝ) ^ n * Real.pi * s)) ^ 2 := by
  have hR : (b₂ : ℝ) ^ ℓ = (b₁ : ℝ) ^ n := by exact_mod_cast h.symm
  rw [weierstrassSinModeIntegral_eq_modeKernel]; simp only [hR]
  exact modeKernel_self_func_eq (hasDerivAt_sin_mul ((b₁ : ℝ) ^ n * Real.pi)) (by fun_prop) s t

/-- Uniform bound $|J_{\sin}^{n,\ell}(s, t)| \le 2$ in the resonant case $b_1^n = b_2^\ell$. -/
theorem abs_weierstrassSinModeIntegral_le_two_of_pow_eq {b₁ b₂ n ℓ : ℕ} (h : b₁ ^ n = b₂ ^ ℓ)
    (s t : ℝ) : |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤ 2 := by
  rw [weierstrassSinModeIntegral_eq_of_pow_eq h s t, abs_of_nonneg (by positivity)]
  have hdiff := abs_sin_sub_sin_le_two ((b₁ : ℝ) ^ n * Real.pi * t) ((b₁ : ℝ) ^ n * Real.pi * s)
  have hsq : (Real.sin ((b₁ : ℝ) ^ n * Real.pi * t) -
      Real.sin ((b₁ : ℝ) ^ n * Real.pi * s)) ^ 2 ≤ 2 ^ 2 :=
    sq_le_sq.mpr (by simpa using hdiff)
  linarith

private lemma hasDerivAt_offResonance_cos {p q : ℝ} (hsub : q - p ≠ 0) (hadd : q + p ≠ 0)
    (r : ℝ) :
    HasDerivAt
      (fun u ↦ q / (2 * (q - p)) * Real.cos ((q - p) * Real.pi * u) +
        q / (2 * (q + p)) * Real.cos ((q + p) * Real.pi * u))
      (Real.cos (p * Real.pi * r) * (-(q * Real.pi) * Real.sin (q * Real.pi * r))) r := by
  have hd1 := (hasDerivAt_cos_mul ((q - p) * Real.pi) r).const_mul (q / (2 * (q - p)))
  have hd2 := (hasDerivAt_cos_mul ((q + p) * Real.pi) r).const_mul (q / (2 * (q + p)))
  convert hd1.add hd2 using 1
  have htrig : Real.sin ((q - p) * Real.pi * r) + Real.sin ((q + p) * Real.pi * r) =
      2 * Real.cos (p * Real.pi * r) * Real.sin (q * Real.pi * r) := by
    rw [show (q - p) * Real.pi * r = q * Real.pi * r - p * Real.pi * r by ring,
      show (q + p) * Real.pi * r = q * Real.pi * r + p * Real.pi * r by ring,
      Real.sin_sub, Real.sin_add]
    ring
  have h1 : q / (2 * (q - p)) * (-((q - p) * Real.pi) * Real.sin ((q - p) * Real.pi * r)) =
      -(q * Real.pi / 2) * Real.sin ((q - p) * Real.pi * r) := by field_simp [hsub]
  have h2 : q / (2 * (q + p)) * (-((q + p) * Real.pi) * Real.sin ((q + p) * Real.pi * r)) =
      -(q * Real.pi / 2) * Real.sin ((q + p) * Real.pi * r) := by field_simp [hadd]
  rw [h1, h2, ← mul_add, htrig]; ring

private lemma hasDerivAt_offResonance_sin {p q : ℝ} (hsub : q - p ≠ 0) (hadd : q + p ≠ 0)
    (r : ℝ) :
    HasDerivAt
      (fun u ↦ q / (2 * (q - p)) * Real.cos ((q - p) * Real.pi * u) -
        q / (2 * (q + p)) * Real.cos ((q + p) * Real.pi * u))
      (Real.sin (p * Real.pi * r) * ((q * Real.pi) * Real.cos (q * Real.pi * r))) r := by
  have hd1 := (hasDerivAt_cos_mul ((q - p) * Real.pi) r).const_mul (q / (2 * (q - p)))
  have hd2 := (hasDerivAt_cos_mul ((q + p) * Real.pi) r).const_mul (q / (2 * (q + p)))
  convert hd1.sub hd2 using 1
  have htrig : Real.sin ((q + p) * Real.pi * r) - Real.sin ((q - p) * Real.pi * r) =
      2 * Real.sin (p * Real.pi * r) * Real.cos (q * Real.pi * r) := by
    rw [show (q - p) * Real.pi * r = q * Real.pi * r - p * Real.pi * r by ring,
      show (q + p) * Real.pi * r = q * Real.pi * r + p * Real.pi * r by ring,
      Real.sin_sub, Real.sin_add]
    ring
  have h1 : q / (2 * (q - p)) * (-((q - p) * Real.pi) * Real.sin ((q - p) * Real.pi * r)) =
      -(q * Real.pi / 2) * Real.sin ((q - p) * Real.pi * r) := by field_simp [hsub]
  have h2 : q / (2 * (q + p)) * (-((q + p) * Real.pi) * Real.sin ((q + p) * Real.pi * r)) =
      -(q * Real.pi / 2) * Real.sin ((q + p) * Real.pi * r) := by field_simp [hadd]
  rw [h1, h2]; linarith [congr_arg (fun z ↦ (q * Real.pi / 2) * z) htrig]

/-- Off-resonance antiderivative evaluation of the cosine mode integral for $b_1, b_2 \ge 1$ and
$b_1^n \ne b_2^\ell$. -/
theorem weierstrassModeIntegral_eq_of_pow_ne {b₁ b₂ n ℓ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hne : (b₁ : ℝ) ^ n ≠ (b₂ : ℝ) ^ ℓ) (s t : ℝ) :
    weierstrassModeIntegral b₁ b₂ n ℓ s t =
      (b₂ : ℝ) ^ ℓ / (2 * ((b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n)) *
          (Real.cos (((b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n) * Real.pi * t) -
            Real.cos (((b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n) * Real.pi * s)) +
        (b₂ : ℝ) ^ ℓ / (2 * ((b₂ : ℝ) ^ ℓ + (b₁ : ℝ) ^ n)) *
          (Real.cos (((b₂ : ℝ) ^ ℓ + (b₁ : ℝ) ^ n) * Real.pi * t) -
            Real.cos (((b₂ : ℝ) ^ ℓ + (b₁ : ℝ) ^ n) * Real.pi * s)) -
        Real.cos ((b₁ : ℝ) ^ n * Real.pi * s) *
          (Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * t) - Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * s)) := by
  set p : ℝ := (b₁ : ℝ) ^ n; set q : ℝ := (b₂ : ℝ) ^ ℓ
  have hp : 1 ≤ p := one_le_pow₀ (by exact_mod_cast hb₁)
  have hq : 1 ≤ q := one_le_pow₀ (by exact_mod_cast hb₂)
  rw [weierstrassModeIntegral_eq_modeKernel,
    modeKernel_eq_sub_basepoint (hasDerivAt_cos_mul (p * Real.pi))
      (hasDerivAt_cos_mul (q * Real.pi)) (by fun_prop) s t,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_offResonance_cos (sub_ne_zero.mpr hne.symm) (by linarith) r)
      ((by fun_prop : Continuous _).intervalIntegrable s t)]
  ring

/-- Off-resonance antiderivative evaluation of the sine mode integral for $b_1, b_2 \ge 1$ and
$b_1^n \ne b_2^\ell$. -/
theorem weierstrassSinModeIntegral_eq_of_pow_ne {b₁ b₂ n ℓ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hne : (b₁ : ℝ) ^ n ≠ (b₂ : ℝ) ^ ℓ) (s t : ℝ) :
    weierstrassSinModeIntegral b₁ b₂ n ℓ s t =
      (b₂ : ℝ) ^ ℓ / (2 * ((b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n)) *
          (Real.cos (((b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n) * Real.pi * t) -
            Real.cos (((b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n) * Real.pi * s)) -
        (b₂ : ℝ) ^ ℓ / (2 * ((b₂ : ℝ) ^ ℓ + (b₁ : ℝ) ^ n)) *
          (Real.cos (((b₂ : ℝ) ^ ℓ + (b₁ : ℝ) ^ n) * Real.pi * t) -
            Real.cos (((b₂ : ℝ) ^ ℓ + (b₁ : ℝ) ^ n) * Real.pi * s)) -
        Real.sin ((b₁ : ℝ) ^ n * Real.pi * s) *
          (Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * t) - Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * s)) := by
  set p : ℝ := (b₁ : ℝ) ^ n; set q : ℝ := (b₂ : ℝ) ^ ℓ
  have hp : 1 ≤ p := one_le_pow₀ (by exact_mod_cast hb₁)
  have hq : 1 ≤ q := one_le_pow₀ (by exact_mod_cast hb₂)
  rw [weierstrassSinModeIntegral_eq_modeKernel,
    modeKernel_eq_sub_basepoint (hasDerivAt_sin_mul (p * Real.pi))
      (hasDerivAt_sin_mul (q * Real.pi)) (by fun_prop) s t,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_offResonance_sin (sub_ne_zero.mpr hne.symm) (by linarith) r)
      ((by fun_prop : Continuous _).intervalIntegrable s t)]
  ring

private lemma abs_offResonance_terms_le {p q a₁ a₂ b : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ha₁ : |a₁| ≤ 2) (ha₂ : |a₂| ≤ 2) (hb : |b| ≤ 2) :
    |q / (2 * (q - p)) * a₁| + |q / (2 * (q + p)) * a₂| + |b| ≤ q / |q - p| + 3 := by
  have hq_nn : 0 ≤ q := by linarith
  have hadd_pos : 0 < q + p := by linarith
  have h1 : |q / (2 * (q - p)) * a₁| ≤ q / |q - p| := by
    by_cases hsub : q - p = 0
    · simp [hsub]
    · rw [abs_mul, abs_div, abs_of_nonneg hq_nn, abs_mul, abs_of_nonneg zero_le_two]
      calc
        q / (2 * |q - p|) * |a₁| ≤ q / (2 * |q - p|) * 2 :=
          mul_le_mul_of_nonneg_left ha₁ (by positivity)
        _ = q / |q - p| := by field_simp [abs_ne_zero.mpr hsub]
  have h2 : |q / (2 * (q + p)) * a₂| ≤ 1 := by
    rw [abs_mul, abs_div, abs_of_nonneg hq_nn, abs_of_pos (mul_pos zero_lt_two hadd_pos)]
    calc
      q / (2 * (q + p)) * |a₂| ≤ q / (2 * (q + p)) * 2 :=
        mul_le_mul_of_nonneg_left ha₂ (by positivity)
      _ = q / (q + p) := by field_simp [hadd_pos.ne']
      _ ≤ 1 := (div_le_one hadd_pos).mpr (by linarith)
  linarith

private lemma abs_offResonance_add_le {p q a₁ a₂ b : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ha₁ : |a₁| ≤ 2) (ha₂ : |a₂| ≤ 2) (hb : |b| ≤ 2) :
    |q / (2 * (q - p)) * a₁ + q / (2 * (q + p)) * a₂ - b| ≤ q / |q - p| + 3 := by
  linarith [abs_sub (q / (2 * (q - p)) * a₁ + q / (2 * (q + p)) * a₂) b,
    abs_add_le (q / (2 * (q - p)) * a₁) (q / (2 * (q + p)) * a₂),
    abs_offResonance_terms_le hp hq ha₁ ha₂ hb]

private lemma abs_offResonance_sub_le {p q a₁ a₂ b : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ha₁ : |a₁| ≤ 2) (ha₂ : |a₂| ≤ 2) (hb : |b| ≤ 2) :
    |q / (2 * (q - p)) * a₁ - q / (2 * (q + p)) * a₂ - b| ≤ q / |q - p| + 3 := by
  linarith [abs_sub (q / (2 * (q - p)) * a₁ - q / (2 * (q + p)) * a₂) b,
    abs_sub (q / (2 * (q - p)) * a₁) (q / (2 * (q + p)) * a₂),
    abs_offResonance_terms_le hp hq ha₁ ha₂ hb]

/-- Off-resonance frequency-gap bound $|J^{n,\ell}(s, t)| \le b_2^\ell / |b_2^\ell - b_1^n| + 3$
for $b_1, b_2 \ge 1$ with $b_1^n \ne b_2^\ell$ and all $s, t \in \mathbb{R}$. -/
theorem abs_weierstrassModeIntegral_le_div_add_three {b₁ b₂ n ℓ : ℕ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hne : (b₁ : ℝ) ^ n ≠ (b₂ : ℝ) ^ ℓ) (s t : ℝ) :
    |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤
      (b₂ : ℝ) ^ ℓ / |(b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n| + 3 := by
  rw [weierstrassModeIntegral_eq_of_pow_ne hb₁ hb₂ hne s t]
  refine abs_offResonance_add_le (one_le_pow₀ (by exact_mod_cast hb₁))
    (one_le_pow₀ (by exact_mod_cast hb₂)) (abs_cos_sub_cos_le_two _ _)
    (abs_cos_sub_cos_le_two _ _) ?_
  rw [abs_mul]
  simpa using mul_le_mul (Real.abs_cos_le_one _) (abs_cos_sub_cos_le_two _ _)
    (abs_nonneg _) zero_le_one

/-- Off-resonance frequency-gap bound $|J_{\sin}^{n,\ell}(s, t)| \le
b_2^\ell / |b_2^\ell - b_1^n| + 3$ for $b_1, b_2 \ge 1$ with $b_1^n \ne b_2^\ell$ and all
$s, t \in \mathbb{R}$. -/
theorem abs_weierstrassSinModeIntegral_le_div_add_three {b₁ b₂ n ℓ : ℕ}
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) (hne : (b₁ : ℝ) ^ n ≠ (b₂ : ℝ) ^ ℓ) (s t : ℝ) :
    |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤
      (b₂ : ℝ) ^ ℓ / |(b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n| + 3 := by
  rw [weierstrassSinModeIntegral_eq_of_pow_ne hb₁ hb₂ hne s t]
  refine abs_offResonance_sub_le (one_le_pow₀ (by exact_mod_cast hb₁))
    (one_le_pow₀ (by exact_mod_cast hb₂)) (abs_cos_sub_cos_le_two _ _)
    (abs_cos_sub_cos_le_two _ _) ?_
  rw [abs_mul]
  simpa using mul_le_mul (Real.abs_sin_le_one _) (abs_sin_sub_sin_le_two _ _)
    (abs_nonneg _) zero_le_one

private lemma div_abs_pow_sub_pow_le_two_of_zero {b₁ b₂ n ℓ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    (hzero : n = 0 ∨ ℓ = 0) (hne : b₁ ^ n ≠ b₂ ^ ℓ) :
    (b₂ : ℝ) ^ ℓ / |(b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n| ≤ 2 := by
  rcases hzero with rfl | rfl
  · have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
    have hb₂R : (2 : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb₂
    have hq2 : (2 : ℝ) ≤ (b₂ : ℝ) ^ ℓ :=
      (pow_one (b₂ : ℝ) ▸ hb₂R).trans (pow_le_pow_right₀ (by linarith) hℓ)
    have hpos : 0 < (b₂ : ℝ) ^ ℓ - 1 := by linarith
    rw [pow_zero, abs_of_pos hpos, div_le_iff₀ hpos]; linarith
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
    have hb₁R : (2 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb₁
    have hp2 : (2 : ℝ) ≤ (b₁ : ℝ) ^ n :=
      (pow_one (b₁ : ℝ) ▸ hb₁R).trans (pow_le_pow_right₀ (by linarith) hn)
    have hpos : 0 < (b₁ : ℝ) ^ n - 1 := by linarith
    rw [pow_zero, abs_sub_comm, abs_of_pos hpos, div_le_iff₀ hpos]; linarith

/-- Polynomial growth bound on the cosine and sine mode integrals when $\log b_1 / \log b_2$ is
irrational: there exists $P > 0$ depending only on $(b_1, b_2)$ such that
$|J^{n,\ell}(s, t)| \le (\max(3, n, \ell))^P + 5$ and
$|J_{\sin}^{n,\ell}(s, t)| \le (\max(3, n, \ell))^P + 5$ for all $n, \ell \in \mathbb{N}$ and
$s, t \in \mathbb{R}$. -/
theorem exists_abs_weierstrassModeIntegral_le_rpow_max_of_irrational {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    (hindep : Irrational (Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ))) :
    ∃ P : ℝ, 0 < P ∧ ∀ (n ℓ : ℕ) (s t : ℝ),
      |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤
          (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P + 5 ∧
        |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤
          (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P + 5 := by
  obtain ⟨P, hP, hfeld⟩ := feldman_abs_pow_sub_pow_ge hb₁ hb₂ hindep
  refine ⟨P, hP, fun n ℓ s t ↦ ?_⟩
  have hB_nn : 0 ≤ (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P := Real.rpow_nonneg (by positivity) P
  by_cases heq : b₁ ^ n = b₂ ^ ℓ
  · exact ⟨(abs_weierstrassModeIntegral_le_two_of_pow_eq heq s t).trans (by linarith),
      (abs_weierstrassSinModeIntegral_le_two_of_pow_eq heq s t).trans (by linarith)⟩
  · have hneR : (b₁ : ℝ) ^ n ≠ (b₂ : ℝ) ^ ℓ := by exact_mod_cast heq
    have hratio : (b₂ : ℝ) ^ ℓ / |(b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n| ≤
        (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P + 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (by positivity) P)
          (div_abs_pow_sub_pow_le_two_of_zero hb₁ hb₂ (Or.inl rfl) heq)
      · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
        · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (by positivity) P)
            (div_abs_pow_sub_pow_le_two_of_zero hb₁ hb₂ (Or.inr rfl) heq)
        · have hf := hfeld hn hℓ
          set B : ℝ := max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))
          have hBP_pos : 0 < B ^ P := Real.rpow_pos_of_pos (by positivity) P
          have hdiff_pos : 0 < |(b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n| :=
            abs_pos.mpr (sub_ne_zero.mpr hneR.symm)
          rw [abs_sub_comm] at hf
          have hle_BP : (b₂ : ℝ) ^ ℓ / |(b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n| ≤ B ^ P := by
            rw [div_le_iff₀ hdiff_pos]
            have hdiv_le := (div_le_iff₀ hBP_pos).mp hf
            exact (le_max_right ((b₁ : ℝ) ^ n) ((b₂ : ℝ) ^ ℓ)).trans
              (by linarith [mul_comm (|(b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n|) (B ^ P)])
          linarith
    exact ⟨(abs_weierstrassModeIntegral_le_div_add_three (by omega) (by omega) hneR s t).trans
        (by linarith),
      (abs_weierstrassSinModeIntegral_le_div_add_three (by omega) (by omega) hneR s t).trans
        (by linarith)⟩

/-- Uniform bound $|J^{n,\ell}(s, t)| \le 5$ across all $n, \ell \in \mathbb{N}$ and $s, t \in
\mathbb{R}$ when $b_1, b_2 \ge 2$ have rational logarithm ratio $\log b_1 / \log b_2$. -/
theorem abs_weierstrassModeIntegral_le_five_of_not_irrational {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    (hdep : ¬ Irrational (Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ))) (n ℓ : ℕ) (s t : ℝ) :
    |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤ 5 := by
  by_cases heq : b₁ ^ n = b₂ ^ ℓ
  · exact (abs_weierstrassModeIntegral_le_two_of_pow_eq heq s t).trans (by norm_num)
  · have hneR : (b₁ : ℝ) ^ n ≠ (b₂ : ℝ) ^ ℓ := by exact_mod_cast heq
    linarith [abs_weierstrassModeIntegral_le_div_add_three (by omega) (by omega) hneR s t,
      div_abs_pow_sub_pow_le_two_of_not_irrational hb₁ hb₂ hdep heq]

/-- Uniform bound $|J_{\sin}^{n,\ell}(s, t)| \le 5$ across all $n, \ell \in \mathbb{N}$ and
$s, t \in \mathbb{R}$ when $b_1, b_2 \ge 2$ have rational logarithm ratio $\log b_1 / \log b_2$. -/
theorem abs_weierstrassSinModeIntegral_le_five_of_not_irrational {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    (hdep : ¬ Irrational (Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ))) (n ℓ : ℕ) (s t : ℝ) :
    |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤ 5 := by
  by_cases heq : b₁ ^ n = b₂ ^ ℓ
  · exact (abs_weierstrassSinModeIntegral_le_two_of_pow_eq heq s t).trans (by norm_num)
  · have hneR : (b₁ : ℝ) ^ n ≠ (b₂ : ℝ) ^ ℓ := by exact_mod_cast heq
    linarith [abs_weierstrassSinModeIntegral_le_div_add_three (by omega) (by omega) hneR s t,
      div_abs_pow_sub_pow_le_two_of_not_irrational hb₁ hb₂ hdep heq]

/-- Unified subexponential frequency bound: for any integers $b_1, b_2 \ge 2$ and $\varepsilon >
0$, there exists $C > 0$ depending only on $(b_1, b_2, \varepsilon)$ such that
$|J^{n,\ell}(s, t)| \le C b_1^{\varepsilon n} b_2^{\varepsilon \ell}$ and
$|J_{\sin}^{n,\ell}(s, t)| \le C b_1^{\varepsilon n} b_2^{\varepsilon \ell}$ for all
$n, \ell \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem exists_abs_weierstrassModeIntegral_and_sin_le_mul_rpow {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ : ℕ) (s t : ℝ),
      |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤
          C * ((b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) ∧
        |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤
          C * ((b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) := by
  have hone_le : ∀ n ℓ : ℕ,
      1 ≤ (b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ)) := fun n ℓ ↦ by
    have h1 := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ b₁ by omega) : (1 : ℝ) ≤ b₁)
      (mul_nonneg hε.le (Nat.cast_nonneg n))
    have h2 := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ b₂ by omega) : (1 : ℝ) ≤ b₂)
      (mul_nonneg hε.le (Nat.cast_nonneg ℓ))
    nlinarith
  by_cases hindep : Irrational (Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ))
  · obtain ⟨P, hP, hpoly⟩ :=
      exists_abs_weierstrassModeIntegral_le_rpow_max_of_irrational hb₁ hb₂ hindep
    obtain ⟨C₀, hC₀, hdom⟩ := exists_rpow_max_three_le_mul_rpow hb₁ hb₂ hε hP.le
    refine ⟨C₀ + 5, by linarith, fun n ℓ s t ↦ ?_⟩
    obtain ⟨hcos, hsin⟩ := hpoly n ℓ s t
    exact ⟨by nlinarith [hdom n ℓ, hone_le n ℓ], by nlinarith [hdom n ℓ, hone_le n ℓ]⟩
  · refine ⟨5, by norm_num, fun n ℓ s t ↦ ?_⟩
    have hcos := abs_weierstrassModeIntegral_le_five_of_not_irrational hb₁ hb₂ hindep n ℓ s t
    have hsin := abs_weierstrassSinModeIntegral_le_five_of_not_irrational hb₁ hb₂ hindep n ℓ s t
    exact ⟨by nlinarith [hone_le n ℓ], by nlinarith [hone_le n ℓ]⟩

/-- Unified subexponential frequency bound for the cosine mode integral $J^{n,\ell}(s, t)$ across
all $n, \ell \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem exists_abs_weierstrassModeIntegral_le_mul_rpow {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ : ℕ) (s t : ℝ),
      |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤
        C * ((b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) := by
  obtain ⟨C, hC, h⟩ := exists_abs_weierstrassModeIntegral_and_sin_le_mul_rpow hb₁ hb₂ hε
  exact ⟨C, hC, fun n ℓ s t ↦ (h n ℓ s t).1⟩

/-- Unified subexponential frequency bound for the sine mode integral $J_{\sin}^{n,\ell}(s, t)$
across all $n, \ell \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem exists_abs_weierstrassSinModeIntegral_le_mul_rpow {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ : ℕ) (s t : ℝ),
      |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤
        C * ((b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) := by
  obtain ⟨C, hC, h⟩ := exists_abs_weierstrassModeIntegral_and_sin_le_mul_rpow hb₁ hb₂ hε
  exact ⟨C, hC, fun n ℓ s t ↦ (h n ℓ s t).2⟩

end Papers.arxiv_2304_11646
