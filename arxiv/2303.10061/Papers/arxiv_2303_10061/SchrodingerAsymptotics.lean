module

public import Papers.arxiv_2303_10061.SchrodingerDensity

/-!
# Asymptotic Space-Time Dilation and Long-Time Behavior of Free Schrödinger Density

This module formalizes the asymptotic far-field estimates for the one-dimensional free Schrödinger
probability density $\rho(x, t)$ from Section 2 of Glenn Webb, *"The nonlocal advection diffusion
equation and the two-slit experiment in quantum mechanics"* (`arXiv:2303.10061v1`):

1. **Asymptotic space-time dilation inequality (`\label{Eq2.4}`)**: uniformly for all
   $x \in \mathbb{R}$, $T > 0$, and $t \ge 1$,
   $$\left|\rho(x, tT) - \frac{1}{t}\rho\left(\frac{x}{t}, T\right)\right| \le
     \frac{\sqrt{2}}{\pi t T^2}
     \left(\int_{-\infty}^\infty y^2 |\psi_0(y)|\,dy\right)
     \left(\int_{-\infty}^\infty |\psi_0(y)|\,dy\right).$$
2. **Asymptotic time-scaled density limit (`\label{Eq2.5}`)**: for all $x \in \mathbb{R}$,
   $$\lim_{t \to \infty} t\,\rho(x, t) = \lim_{T \to \infty} t T\,\rho(x, t T) =
     \frac{1}{2\pi}\left|\int_{-\infty}^\infty \psi_0(y)\,dy\right|^2,$$
   holding uniformly on every bounded interval $[-M, M] \subset \mathbb{R}$ when
   $\psi_0 \in L^1((\mathbb{R}; \mathbb{C}), y^2\,dy)$, while failing to hold globally uniformly on
   all of $\mathbb{R}$ whenever $\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap L^2(\mathbb{R};
   \mathbb{C})$ has nonzero total integral $\int_{-\infty}^\infty \psi_0(y)\,dy \neq 0$.

## Main declarations

* `Papers.«arxiv-2303.10061».norm_exp_I_mul_ofReal_sub_le`: chordal phase bound
  $\|e^{i\theta_1} - e^{i\theta_2}\| \le |\theta_1 - \theta_2|$.
* `Papers.«arxiv-2303.10061».abs_freeSchrodingerDensity1D_mul_sub_div_le`,
  `MemSchrodingerWeightedDomain1D.abs_freeSchrodingerDensity1D_mul_sub_div_le`:
  uniform quantitative space-time dilation error estimate (`\label{Eq2.4}`).
* `Papers.«arxiv-2303.10061».tendsto_mul_freeSchrodingerDensity1D`,
  `Papers.«arxiv-2303.10061».tendsto_mul_freeSchrodingerDensity1D_mul`: pointwise asymptotic limit
  for $t\,\rho(x, t)$ and $(tT)\,\rho(x, tT)$ (`\label{Eq2.5}`).
* `Papers.«arxiv-2303.10061».abs_mul_freeSchrodingerDensity1D_sub_le_on_Icc`,
  `Papers.«arxiv-2303.10061».tendstoUniformlyOn_mul_freeSchrodingerDensity1D_Icc`,
  `Papers.«arxiv-2303.10061».tendstoUniformlyOn_mul_freeSchrodingerDensity1D_mul_Icc`: quantitative
  convergence rate and uniform convergence on bounded intervals $[-M, M]$ as $t \to \infty$ and as
  $T \to \infty$.
* `Papers.«arxiv-2303.10061».not_tendstoUniformly_mul_freeSchrodingerDensity1D`,
  `Papers.«arxiv-2303.10061».not_tendstoUniformly_mul_freeSchrodingerDensity1D_mul`: refutation of
  global uniform convergence on all of $\mathbb{R}$ when $\int_{\mathbb{R}} \psi_0 \neq 0$.

## Source correspondence

* `QM-November21,2022.tex`:
  - Section 2 (`\label{s:SE}`), Eq. (`\label{Eq2.4}`):
    `abs_freeSchrodingerDensity1D_mul_sub_div_le`,
    `MemSchrodingerWeightedDomain1D.abs_freeSchrodingerDensity1D_mul_sub_div_le`.
  - Section 2, Eq. (`\label{Eq2.5}`):
    `tendsto_mul_freeSchrodingerDensity1D`, `tendsto_mul_freeSchrodingerDensity1D_mul`,
    `abs_mul_freeSchrodingerDensity1D_sub_le_on_Icc`,
    `tendstoUniformlyOn_mul_freeSchrodingerDensity1D_Icc`,
    `tendstoUniformlyOn_mul_freeSchrodingerDensity1D_mul_Icc`,
    `not_tendstoUniformly_mul_freeSchrodingerDensity1D`,
    `not_tendstoUniformly_mul_freeSchrodingerDensity1D_mul`.
-/

public section

noncomputable section

open scoped ENNReal Topology
open Filter Complex MeasureTheory

namespace Papers.arxiv_2303_10061

/-! ### 1. Chordal Phase Estimate and Asymptotic Space-Time Dilation Inequality -/

/-- For real phases $\theta_1, \theta_2 \in \mathbb{R}$, the chordal distance between unit complex
exponentials satisfies $\|e^{i\theta_1} - e^{i\theta_2}\| \le |\theta_1 - \theta_2|$. -/
theorem norm_exp_I_mul_ofReal_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤
      |θ₁ - θ₂| := by
  set δ : ℝ := θ₁ - θ₂
  have hfac : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (((θ₂ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((δ : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    · simp only [δ]
      push_cast
      ring
    · ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (((δ : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
      (2 * |Real.sin (δ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.cos_ofReal_im, Complex.one_im, mul_zero, mul_one, sub_zero, zero_add]
    have htrig1 : (Real.cos δ - 1) ^ 2 + Real.sin δ ^ 2 = 2 * (1 - Real.cos δ) := by
      have hcs := Real.cos_sq_add_sin_sq δ
      linarith
    have htrig2 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have h2 : δ = 2 * (δ / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul', Real.cos_sq']
      ring
    rw [mul_pow, sq_abs]
    linarith
  have hnorm_eq : ‖Complex.exp (((δ : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (δ / 2)| := by
    have h1 := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  rw [hnorm_eq]
  have hsin : 2 * |Real.sin (δ / 2)| ≤ 2 * |δ / 2| :=
    mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
  have habs : 2 * |δ / 2| = |δ| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    ring
  exact hsin.trans_eq habs

private lemma norm_integral_exp_I_add_phase (ψ₀ : ℝ → ℂ) (a : ℝ) (φ : ℝ → ℝ) :
    ‖∫ y : ℝ, Complex.exp (Complex.I * ((a + φ y : ℝ) : ℂ)) * ψ₀ y‖ =
      ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ y : ℝ) : ℂ)) * ψ₀ y‖ := by
  have hpull : (∫ y : ℝ, Complex.exp (Complex.I * ((a + φ y : ℝ) : ℂ)) * ψ₀ y) =
      Complex.exp (((a : ℝ) : ℂ) * Complex.I) *
        ∫ y : ℝ, Complex.exp (Complex.I * ((φ y : ℝ) : ℂ)) * ψ₀ y := by
    rw [← integral_const_mul]
    congr 1
    ext y
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hpull, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma integrable_exp_I_phase_mul {ψ₀ : ℝ → ℂ} (hL1 : Integrable ψ₀ volume)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun y : ℝ ↦ Complex.exp (Complex.I * ((φ y : ℝ) : ℂ)) * ψ₀ y) volume := by
  have hcont : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * ((φ y : ℝ) : ℂ))) := by
    fun_prop
  refine hL1.norm.mono' (hcont.aestronglyMeasurable.mul hL1.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_integral_exp_I_phase_mul_le {ψ₀ : ℝ → ℂ} (hL1 : Integrable ψ₀ volume)
    (φ : ℝ → ℝ) :
    ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ y : ℝ) : ℂ)) * ψ₀ y‖ ≤ ∫ y : ℝ, ‖ψ₀ y‖ := by
  refine norm_integral_le_of_norm_le hL1.norm (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma abs_norm_sq_integral_exp_phase_sub_le {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (φ₁ φ₂ : ℝ → ℝ)
    (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    {g : ℝ → ℝ} (hg : Integrable g volume)
    (hbound : ∀ y : ℝ, |φ₁ y - φ₂ y| * ‖ψ₀ y‖ ≤ g y) :
    |‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2 -
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2| ≤
      (2 * ∫ y : ℝ, ‖ψ₀ y‖) * (∫ y : ℝ, g y) := by
  set I₁ : ℂ := ∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y
  set I₂ : ℂ := ∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y
  have hI₁ : ‖I₁‖ ≤ ∫ y : ℝ, ‖ψ₀ y‖ := norm_integral_exp_I_phase_mul_le hL1 φ₁
  have hI₂ : ‖I₂‖ ≤ ∫ y : ℝ, ‖ψ₀ y‖ := norm_integral_exp_I_phase_mul_le hL1 φ₂
  have hdiff_sq : |‖I₁‖ ^ 2 - ‖I₂‖ ^ 2| ≤ (‖I₁‖ + ‖I₂‖) * ‖I₁ - I₂‖ := by
    have hfac : ‖I₁‖ ^ 2 - ‖I₂‖ ^ 2 = (‖I₁‖ + ‖I₂‖) * (‖I₁‖ - ‖I₂‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le I₁ I₂) (by positivity)
  have hsub_int : I₁ - I₂ =
      ∫ y : ℝ, (Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ))) * ψ₀ y := by
    simp only [I₁, I₂, sub_mul]
    exact (integral_sub (integrable_exp_I_phase_mul hL1 hφ₁)
      (integrable_exp_I_phase_mul hL1 hφ₂)).symm
  have hdiff_le : ‖I₁ - I₂‖ ≤ ∫ y : ℝ, g y := by
    rw [hsub_int]
    refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_exp_I_mul_ofReal_sub_le (φ₁ y) (φ₂ y))
      (norm_nonneg _)).trans (hbound y)
  have hsum_le : ‖I₁‖ + ‖I₂‖ ≤ 2 * ∫ y : ℝ, ‖ψ₀ y‖ := by linarith
  exact hdiff_sq.trans (mul_le_mul hsum_le hdiff_le (norm_nonneg _)
    (mul_nonneg zero_le_two (integral_nonneg fun y ↦ norm_nonneg _)))

/-- **Asymptotic space-time dilation inequality**: for $\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap
L^1((\mathbb{R}; \mathbb{C}), y^2\,dy)$, uniformly for all $x \in \mathbb{R}$, $T > 0$, and
$t \ge 1$, the probability density $\rho(x, t)$ satisfies
$|\rho(x, tT) - t^{-1}\rho(x/t, T)| \le \frac{\sqrt{2}}{\pi t T^2}
(\int_{\mathbb{R}} y^2 \|\psi_0(y)\|\,dy)(\int_{\mathbb{R}} \|\psi_0(y)\|\,dy)$. -/
theorem abs_freeSchrodingerDensity1D_mul_sub_div_le {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume)
    (hW1 : Integrable (fun y : ℝ ↦ (y ^ 2 : ℝ) • ψ₀ y) volume)
    (x : ℝ) {T t : ℝ} (hT : 0 < T) (ht : 1 ≤ t) :
    |freeSchrodingerDensity1D ψ₀ x (t * T) -
        (1 / t) * freeSchrodingerDensity1D ψ₀ (x / t) T| ≤
      (Real.sqrt 2 / (Real.pi * t * T ^ 2)) *
        (∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖) * (∫ y : ℝ, ‖ψ₀ y‖) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have htT_pos : 0 < t * T := mul_pos ht_pos hT
  rw [freeSchrodingerDensity1D_of_pos ψ₀ x htT_pos, freeSchrodingerDensity1D_of_pos ψ₀ (x / t) hT]
  set φ₁ : ℝ → ℝ := fun y ↦ -x * y / (t * T) + y ^ 2 / (2 * (t * T))
  set φ₂ : ℝ → ℝ := fun y ↦ -x * y / (t * T) + y ^ 2 / (2 * T)
  have h1 : ‖∫ y : ℝ, Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 /
        (2 * ((t * T : ℝ) : ℂ))) * ψ₀ y‖ =
      ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ := by
    rw [← norm_integral_exp_I_add_phase ψ₀ (x ^ 2 / (2 * (t * T))) φ₁]
    congr 2
    ext y
    congr 2
    simp only [φ₁]
    push_cast
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht_pos.ne'
    have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    field_simp [ht', hT']
    ring
  have h2 : ‖∫ y : ℝ, Complex.exp (Complex.I * ((x / t - y : ℝ) : ℂ) ^ 2 /
        (2 * (T : ℂ))) * ψ₀ y‖ =
      ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ := by
    rw [← norm_integral_exp_I_add_phase ψ₀ ((x / t) ^ 2 / (2 * T)) φ₂]
    congr 2
    ext y
    congr 2
    simp only [φ₂]
    push_cast
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht_pos.ne'
    have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    field_simp [ht', hT']
    ring
  rw [h1, h2]
  have hfactor : (1 / (2 * Real.pi * (t * T))) *
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2 -
      (1 / t) * ((1 / (2 * Real.pi * T)) *
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2) =
      (1 / (2 * Real.pi * (t * T))) *
        (‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2 -
         ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2) := by
    ring
  rw [hfactor, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi * (t * T)))]
  have hW1_norm : Integrable (fun y : ℝ ↦ y ^ 2 * ‖ψ₀ y‖) volume := by
    have h := hW1.norm
    refine h.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
  have hg_int : Integrable (fun y : ℝ ↦ (1 / (2 * T)) * (y ^ 2 * ‖ψ₀ y‖)) volume :=
    hW1_norm.const_mul (1 / (2 * T))
  have hcore := abs_norm_sq_integral_exp_phase_sub_le hL1 φ₁ φ₂ (by fun_prop) (by fun_prop) hg_int
    fun y ↦ by
      have hdiff : φ₁ y - φ₂ y = -(y ^ 2 / (2 * T)) * (1 - 1 / t) := by
        simp only [φ₁, φ₂]
        have ht0 : t ≠ 0 := ht_pos.ne'
        have hT0 : T ≠ 0 := hT.ne'
        field_simp [ht0, hT0]
        ring
      have h1t : 0 ≤ 1 - 1 / t := by
        rw [sub_nonneg, div_le_iff₀ ht_pos, one_mul]
        exact ht
      have h1t_le : 1 - 1 / t ≤ 1 := sub_le_self 1 (by positivity)
      rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg h1t]
      calc (y ^ 2 / (2 * T)) * (1 - 1 / t) * ‖ψ₀ y‖
          ≤ (y ^ 2 / (2 * T)) * 1 * ‖ψ₀ y‖ := by
            gcongr
        _ = (1 / (2 * T)) * (y ^ 2 * ‖ψ₀ y‖) := by ring
  rw [integral_const_mul] at hcore
  have hstep1 : (1 / (2 * Real.pi * (t * T))) *
      |‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2 -
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2| ≤
      (1 / (2 * Real.pi * t * T ^ 2)) *
        (∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖) * (∫ y : ℝ, ‖ψ₀ y‖) := by
    calc (1 / (2 * Real.pi * (t * T))) *
          |‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2 -
            ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2|
        ≤ (1 / (2 * Real.pi * (t * T))) *
          ((2 * ∫ y : ℝ, ‖ψ₀ y‖) * ((1 / (2 * T)) * ∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = (1 / (2 * Real.pi * t * T ^ 2)) *
          (∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖) * (∫ y : ℝ, ‖ψ₀ y‖) := by ring
  refine hstep1.trans ?_
  have hI_nonneg : 0 ≤ (∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖) * (∫ y : ℝ, ‖ψ₀ y‖) :=
    mul_nonneg (integral_nonneg fun y ↦ by positivity) (integral_nonneg fun y ↦ norm_nonneg _)
  rw [mul_assoc (1 / (2 * Real.pi * t * T ^ 2)), mul_assoc (Real.sqrt 2 / (Real.pi * t * T ^ 2))]
  refine mul_le_mul_of_nonneg_right ?_ hI_nonneg
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt one_le_two
  have hdenom : 0 < Real.pi * t * T ^ 2 := by positivity
  calc 1 / (2 * Real.pi * t * T ^ 2)
      ≤ 1 / (Real.pi * t * T ^ 2) :=
        one_div_le_one_div_of_le hdenom (by linarith)
    _ ≤ Real.sqrt 2 / (Real.pi * t * T ^ 2) :=
        div_le_div_of_nonneg_right h1 hdenom.le

/-- Space-time dilation estimate for initial data $\psi_0$ in the weighted domain
`MemSchrodingerWeightedDomain1D`. -/
theorem MemSchrodingerWeightedDomain1D.abs_freeSchrodingerDensity1D_mul_sub_div_le {ψ₀ : ℝ → ℂ}
    (hψ₀ : MemSchrodingerWeightedDomain1D ψ₀) (x : ℝ) {T t : ℝ} (hT : 0 < T) (ht : 1 ≤ t) :
    |freeSchrodingerDensity1D ψ₀ x (t * T) -
        (1 / t) * freeSchrodingerDensity1D ψ₀ (x / t) T| ≤
      (Real.sqrt 2 / (Real.pi * t * T ^ 2)) *
        (∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖) * (∫ y : ℝ, ‖ψ₀ y‖) :=
  Papers.arxiv_2303_10061.abs_freeSchrodingerDensity1D_mul_sub_div_le hψ₀.integrable
    ((memSchrodingerWeightedDomain1D_iff ψ₀).mp hψ₀).1 x hT ht

/-! ### 2. Asymptotic Time-Scaled Density Limit -/

/-- As $t \to \infty$, the time-scaled probability density $t\,\rho(x, t)$ converges pointwise at
every $x \in \mathbb{R}$ to $\frac{1}{2\pi} \|\int_{\mathbb{R}} \psi_0(y)\,dy\|^2$. -/
theorem tendsto_mul_freeSchrodingerDensity1D {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ t * freeSchrodingerDensity1D ψ₀ x t)
      atTop (𝓝 ((1 / (2 * Real.pi)) * ‖∫ y : ℝ, ψ₀ y‖ ^ 2)) := by
  have hint_lim : Tendsto
      (fun t : ℝ ↦ ∫ y : ℝ, Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) * ψ₀ y)
      atTop (𝓝 (∫ y : ℝ, ψ₀ y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖ψ₀ y‖)
      (Eventually.of_forall fun t ↦ (integrable_exp_phase_mul hL1 x t).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ Eventually.of_forall fun y ↦ ?_) hL1.norm
      (Eventually.of_forall fun y ↦ ?_)
    · have hphase : Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)) =
          ((((x - y) ^ 2 / (2 * t) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [norm_mul, hphase, Complex.norm_exp_ofReal_mul_I, one_mul]
    · have h0 : Tendsto (fun t : ℝ ↦ (x - y) ^ 2 / (2 * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ (2 * t)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop two_pos tendsto_id)
        simpa [div_eq_mul_inv] using h1.const_mul ((x - y) ^ 2)
      have hexp : Tendsto
          (fun t : ℝ ↦ Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))))
          atTop (𝓝 1) := by
        have hrew : (fun t : ℝ ↦ Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ)))) =
            fun t : ℝ ↦ Complex.exp (Complex.I * (((x - y) ^ 2 / (2 * t) : ℝ) : ℂ)) := by
          ext t
          congr 1
          push_cast
          ring
        rw [hrew, ← Complex.exp_zero, ← mul_zero Complex.I]
        exact (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).tendsto 0 |>.comp h0
      simpa using hexp.mul_const (ψ₀ y)
  have hnorm_lim : Tendsto
      (fun t : ℝ ↦ (1 / (2 * Real.pi)) *
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) * ψ₀ y‖ ^ 2)
      atTop (𝓝 ((1 / (2 * Real.pi)) * ‖∫ y : ℝ, ψ₀ y‖ ^ 2)) :=
    ((hint_lim.norm.pow 2).const_mul (1 / (2 * Real.pi)))
  refine hnorm_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [freeSchrodingerDensity1D_of_pos ψ₀ x ht]
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [ht0]

/-- For any fixed $t > 0$, as $T \to \infty$, the rescaled density $(tT)\,\rho(x, tT)$ converges to
$\frac{1}{2\pi} \|\int_{\mathbb{R}} \psi_0(y)\,dy\|^2$. -/
theorem tendsto_mul_freeSchrodingerDensity1D_mul {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun T : ℝ ↦ (t * T) * freeSchrodingerDensity1D ψ₀ x (t * T))
      atTop (𝓝 ((1 / (2 * Real.pi)) * ‖∫ y : ℝ, ψ₀ y‖ ^ 2)) :=
  (tendsto_mul_freeSchrodingerDensity1D hL1 x).comp (Tendsto.const_mul_atTop ht tendsto_id)

/-- Quantitative uniform convergence bound on bounded intervals $[-M, M]$: for all $t > 0$ and
$|x| \le M$,
$|t\,\rho(x, t) - \frac{1}{2\pi} \|\int_{\mathbb{R}} \psi_0(y)\,dy\|^2| \le
\frac{1}{\pi t} (M^2 \int_{\mathbb{R}} \|\psi_0(y)\|\,dy +
\int_{\mathbb{R}} y^2 \|\psi_0(y)\|\,dy)(\int_{\mathbb{R}} \|\psi_0(y)\|\,dy)$. -/
theorem abs_mul_freeSchrodingerDensity1D_sub_le_on_Icc {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume)
    (hW1 : Integrable (fun y : ℝ ↦ (y ^ 2 : ℝ) • ψ₀ y) volume)
    {M x t : ℝ} (hx : x ∈ Set.Icc (-M) M) (ht : 0 < t) :
    |t * freeSchrodingerDensity1D ψ₀ x t -
        (1 / (2 * Real.pi)) * ‖∫ y : ℝ, ψ₀ y‖ ^ 2| ≤
      (1 / (Real.pi * t)) *
        (M ^ 2 * (∫ y : ℝ, ‖ψ₀ y‖) + ∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖) *
        (∫ y : ℝ, ‖ψ₀ y‖) := by
  have hM : 0 ≤ M := by
    rcases hx with ⟨h1, h2⟩
    linarith
  rw [freeSchrodingerDensity1D_of_pos ψ₀ x ht]
  set φ₁ : ℝ → ℝ := fun y ↦ (x - y) ^ 2 / (2 * t)
  set φ₂ : ℝ → ℝ := fun _ ↦ 0
  have h1 : ‖∫ y : ℝ, Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) ^ 2 / (2 * (t : ℂ))) * ψ₀ y‖ =
      ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ := by
    congr 2
    ext y
    congr 2
    simp only [φ₁]
    push_cast
    ring
  have h2 : ‖∫ y : ℝ, ψ₀ y‖ =
      ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ := by
    simp [φ₂]
  rw [h1, h2]
  have hfactor : t * ((1 / (2 * Real.pi * t)) *
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2) -
      (1 / (2 * Real.pi)) *
        ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2 =
      (1 / (2 * Real.pi)) *
        (‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2 -
         ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2) := by
    have ht0 : t ≠ 0 := ht.ne'
    field_simp [ht0]
  rw [hfactor, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hW1_norm : Integrable (fun y : ℝ ↦ y ^ 2 * ‖ψ₀ y‖) volume := by
    refine hW1.norm.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
  have hg_int : Integrable
      (fun y : ℝ ↦ (1 / t) * (M ^ 2 * ‖ψ₀ y‖ + y ^ 2 * ‖ψ₀ y‖)) volume :=
    ((hL1.norm.const_mul (M ^ 2)).add hW1_norm).const_mul (1 / t)
  have hx_sq : x ^ 2 ≤ M ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hM]
    exact abs_le.2 hx
  have hcore := abs_norm_sq_integral_exp_phase_sub_le hL1 φ₁ φ₂ (by fun_prop) (by fun_prop) hg_int
    fun y ↦ by
      simp only [φ₁, φ₂, sub_zero]
      rw [abs_of_nonneg (by positivity)]
      have hxy : (x - y) ^ 2 ≤ 2 * M ^ 2 + 2 * y ^ 2 := by
        have h0 : 0 ≤ (x + y) ^ 2 := sq_nonneg (x + y)
        nlinarith
      have hdiv : (x - y) ^ 2 / (2 * t) ≤ (1 / t) * (M ^ 2 + y ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        calc (x - y) ^ 2 ≤ 2 * M ^ 2 + 2 * y ^ 2 := hxy
          _ = (1 / t) * (M ^ 2 + y ^ 2) * (2 * t) := by
            have ht0 : t ≠ 0 := ht.ne'
            field_simp [ht0]
      calc ((x - y) ^ 2 / (2 * t)) * ‖ψ₀ y‖
          ≤ ((1 / t) * (M ^ 2 + y ^ 2)) * ‖ψ₀ y‖ :=
            mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
        _ = (1 / t) * (M ^ 2 * ‖ψ₀ y‖ + y ^ 2 * ‖ψ₀ y‖) := by ring
  rw [integral_const_mul, integral_add (hL1.norm.const_mul (M ^ 2)) hW1_norm,
    integral_const_mul] at hcore
  calc (1 / (2 * Real.pi)) *
        |‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₁ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2 -
          ‖∫ y : ℝ, Complex.exp (Complex.I * ((φ₂ y : ℝ) : ℂ)) * ψ₀ y‖ ^ 2|
      ≤ (1 / (2 * Real.pi)) *
        ((2 * ∫ y : ℝ, ‖ψ₀ y‖) *
          ((1 / t) * (M ^ 2 * (∫ y : ℝ, ‖ψ₀ y‖) + ∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖))) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = (1 / (Real.pi * t)) *
        (M ^ 2 * (∫ y : ℝ, ‖ψ₀ y‖) + ∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖) *
        (∫ y : ℝ, ‖ψ₀ y‖) := by ring

/-- As $t \to \infty$, the time-scaled probability density $t\,\rho(x, t)$ converges uniformly on
every bounded interval $[-M, M] \subset \mathbb{R}$ to
$\frac{1}{2\pi} \|\int_{\mathbb{R}} \psi_0(y)\,dy\|^2$ whenever
$\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap L^1((\mathbb{R}; \mathbb{C}), y^2\,dy)$. -/
theorem tendstoUniformlyOn_mul_freeSchrodingerDensity1D_Icc {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume)
    (hW1 : Integrable (fun y : ℝ ↦ (y ^ 2 : ℝ) • ψ₀ y) volume) (M : ℝ) :
    TendstoUniformlyOn (fun t x ↦ t * freeSchrodingerDensity1D ψ₀ x t)
      (fun _ ↦ (1 / (2 * Real.pi)) * ‖∫ y : ℝ, ψ₀ y‖ ^ 2) atTop (Set.Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set C : ℝ :=
    (1 / Real.pi) * (M ^ 2 * (∫ y : ℝ, ‖ψ₀ y‖) + ∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖) * (∫ y : ℝ, ‖ψ₀ y‖)
  have hlim : Tendsto (fun t : ℝ ↦ C / t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_order.1 hlim).2 ε hε] with t ht hCt x hx
  rw [Real.dist_eq, abs_sub_comm]
  refine (abs_mul_freeSchrodingerDensity1D_sub_le_on_Icc hL1 hW1 hx ht).trans_lt ?_
  have hCeq : (1 / (Real.pi * t)) *
      (M ^ 2 * (∫ y : ℝ, ‖ψ₀ y‖) + ∫ y : ℝ, y ^ 2 * ‖ψ₀ y‖) * (∫ y : ℝ, ‖ψ₀ y‖) = C / t := by
    simp only [C]
    ring
  rwa [hCeq]

/-- On all of $\mathbb{R}$, global uniform convergence of $t\,\rho(x, t)$ to
$\frac{1}{2\pi} \|\int_{\mathbb{R}} \psi_0(y)\,dy\|^2$ fails whenever
$\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap L^2(\mathbb{R}; \mathbb{C})$ has non-zero total
integral $\int_{\mathbb{R}} \psi_0(y)\,dy \neq 0$. -/
theorem not_tendstoUniformly_mul_freeSchrodingerDensity1D {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (hL2 : MemLp ψ₀ 2 volume)
    (hInt : ∫ y : ℝ, ψ₀ y ≠ 0) :
    ¬ TendstoUniformly (fun t x ↦ t * freeSchrodingerDensity1D ψ₀ x t)
      (fun _ ↦ (1 / (2 * Real.pi)) * ‖∫ y : ℝ, ψ₀ y‖ ^ 2) atTop := by
  intro hunif
  set c : ℝ := (1 / (2 * Real.pi)) * ‖∫ y : ℝ, ψ₀ y‖ ^ 2
  have hc_pos : 0 < c := by
    have hnorm_pos : 0 < ‖∫ y : ℝ, ψ₀ y‖ := norm_pos_iff.2 hInt
    positivity
  rw [Metric.tendstoUniformly_iff] at hunif
  have hev := (hunif (c / 2) (half_pos hc_pos)).and (eventually_ge_atTop (1 : ℝ))
  rcases hev.exists with ⟨t, ht_unif, ht_ge⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge
  have hlower : ∀ x : ℝ, c / 2 ≤ t * freeSchrodingerDensity1D ψ₀ x t := fun x ↦ by
    have hdist := ht_unif x
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.1]
  set I0 : ℝ := ∫ x : ℝ, freeSchrodingerDensity1D ψ₀ x 0
  have hI0_nonneg : 0 ≤ I0 :=
    integral_nonneg fun x ↦ freeSchrodingerDensity1D_nonneg ψ₀ x 0
  set M : ℝ := (2 * t * I0) / c + 2
  have hM_pos : 0 < M := by positivity
  have hset_le : ∫ x in Set.Icc 0 M, (c / 2 : ℝ) ≤
      ∫ x in Set.Icc 0 M, t * freeSchrodingerDensity1D ψ₀ x t := by
    refine setIntegral_mono (integrableOn_const (by simp [Real.volume_Icc]))
      ((integrable_freeSchrodingerDensity1D hL1 hL2 t).const_mul t).integrableOn hlower
  have hconst_int : (∫ x in Set.Icc 0 M, (c / 2 : ℝ)) = M * (c / 2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hM_pos.le, smul_eq_mul]
  have hupper : (∫ x in Set.Icc 0 M, t * freeSchrodingerDensity1D ψ₀ x t) ≤ t * I0 := by
    dsimp only [I0]
    rw [integral_const_mul, ← integral_freeSchrodingerDensity1D_eq hL1 hL2 ht_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
    exact setIntegral_le_integral (integrable_freeSchrodingerDensity1D hL1 hL2 t)
      (Eventually.of_forall fun x ↦ freeSchrodingerDensity1D_nonneg ψ₀ x t)
  have hle : M * (c / 2) ≤ t * I0 := by
    linarith [hset_le, hconst_int, hupper]
  have hgt : t * I0 < M * (c / 2) := by
    have hcalc : M * (c / 2) = t * I0 + c := by
      simp only [M]
      field_simp [hc_pos.ne']
    linarith
  linarith

/-- For any fixed $t > 0$, as $T \to \infty$, the rescaled probability density
$(tT)\,\rho(x, tT)$ converges uniformly on every bounded interval $[-M, M] \subset \mathbb{R}$ to
$\frac{1}{2\pi} \|\int_{\mathbb{R}} \psi_0(y)\,dy\|^2$ whenever
$\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap L^1((\mathbb{R}; \mathbb{C}), y^2\,dy)$. -/
theorem tendstoUniformlyOn_mul_freeSchrodingerDensity1D_mul_Icc {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume)
    (hW1 : Integrable (fun y : ℝ ↦ (y ^ 2 : ℝ) • ψ₀ y) volume)
    {t : ℝ} (ht : 0 < t) (M : ℝ) :
    TendstoUniformlyOn (fun T x ↦ (t * T) * freeSchrodingerDensity1D ψ₀ x (t * T))
      (fun _ ↦ (1 / (2 * Real.pi)) * ‖∫ y : ℝ, ψ₀ y‖ ^ 2) atTop (Set.Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact (Tendsto.const_mul_atTop ht tendsto_id).eventually
    ((Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_mul_freeSchrodingerDensity1D_Icc hL1 hW1 M)) ε hε)

/-- For any fixed $t > 0$, global uniform convergence of $(tT)\,\rho(x, tT)$ to
$\frac{1}{2\pi} \|\int_{\mathbb{R}} \psi_0(y)\,dy\|^2$ as $T \to \infty$ on all of $\mathbb{R}$
fails whenever $\psi_0 \in L^1(\mathbb{R}; \mathbb{C}) \cap L^2(\mathbb{R}; \mathbb{C})$ has
non-zero total integral $\int_{\mathbb{R}} \psi_0(y)\,dy \neq 0$. -/
theorem not_tendstoUniformly_mul_freeSchrodingerDensity1D_mul {ψ₀ : ℝ → ℂ}
    (hL1 : Integrable ψ₀ volume) (hL2 : MemLp ψ₀ 2 volume)
    (hInt : ∫ y : ℝ, ψ₀ y ≠ 0) {t : ℝ} (ht : 0 < t) :
    ¬ TendstoUniformly (fun T x ↦ (t * T) * freeSchrodingerDensity1D ψ₀ x (t * T))
      (fun _ ↦ (1 / (2 * Real.pi)) * ‖∫ y : ℝ, ψ₀ y‖ ^ 2) atTop := by
  intro hunif
  refine not_tendstoUniformly_mul_freeSchrodingerDensity1D hL1 hL2 hInt ?_
  rw [Metric.tendstoUniformly_iff] at hunif ⊢
  intro ε hε
  filter_upwards [(Tendsto.atTop_div_const ht tendsto_id).eventually (hunif ε hε)] with u hu x
  simpa only [id_eq, mul_div_cancel₀ u ht.ne'] using hu x

end Papers.arxiv_2303_10061
