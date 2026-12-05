module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.SpecialFunctions.RieszMellin
public import Papers.arxiv_2301_02015.DirichletKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One-Dimensional Sinc, Dirichlet Scaling Bounds, and Fractional Oscillatory Integrals

Formalizes 1D sinc-squared, Dirichlet-kernel dominated bounds, fractional-power oscillatory,
and FBM covariance kernel integrals (`\eqref{kappa}`, `\eqref{kappa1}`, `\eqref{kappa2}`) for
Donatas Surgailis, *Scaling transition for singular linear random fields on $\mathbb{Z}^2$:
spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `integrable_normSq_one_sub_exp_div`, `integral_normSq_one_sub_exp_div`,
  `integrable_normSq_one_sub_exp_mul_div`, `integral_normSq_one_sub_exp_mul_div`,
  `integral_one_sub_exp_pair`.
- `norm_inv_mul_dirichletSum_le`, `normSq_inv_mul_dirichletSum_le`.
- `fbmSpectralConst`, `fbmSpectralConst_pos`, `fbmSpectralConst_half`,
  `integrable_normSq_one_sub_exp_div_mul_rpow`, `integral_normSq_one_sub_exp_div_mul_rpow`,
  `integrable_normSq_one_sub_exp_mul_div_rpow`, `integral_normSq_one_sub_exp_mul_div_rpow`,
  `integral_one_sub_exp_pair_rpow`, `two_pi_mul_fbmSpectralConst_half_one_add`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{kappa}`,
  `\eqref{kappa1}`, `\eqref{kappa2}`.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped Topology

/-! ### 1. 1D Sinc-Squared Integrals -/

private lemma normSq_one_sub_exp_I_mul (u : ℝ) :
    Complex.normSq (1 - Complex.exp (Complex.I * (u : ℂ))) = 2 * (1 - Real.cos u) := by
  have harg : Complex.I * (u : ℂ) = (u : ℂ) * Complex.I := mul_comm _ _
  rw [harg, Complex.exp_ofReal_mul_I]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.add_im,
    Complex.mul_I_im, zero_sub]
  have hsc := Real.sin_sq_add_cos_sq u
  nlinarith

private lemma normSq_one_sub_exp_div_eq_sinc_sq {u : ℝ} (hu : u ≠ 0) :
    Complex.normSq ((1 - Complex.exp (Complex.I * (u : ℂ))) / (u : ℂ)) =
      (Real.sinc (u * (1 / 2))) ^ 2 := by
  rw [map_div₀, normSq_one_sub_exp_I_mul, Complex.normSq_ofReal]
  have hcos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have hsin := Real.sin_sq_eq_half_sub (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at hsin
    linarith
  rw [hcos, Real.sinc_of_ne_zero (mul_ne_zero hu (by norm_num))]
  have hdiv : u * (1 / 2) = u / 2 := by ring
  rw [hdiv]
  field_simp [hu]

/-- Integrability of $|(1 - e^{\mathrm{i} u}) / u|^2$ on $\mathbb{R}$. -/
theorem integrable_normSq_one_sub_exp_div :
    Integrable
      (fun u : ℝ ↦ Complex.normSq ((1 - Complex.exp (Complex.I * (u : ℂ))) / (u : ℂ)))
      volume := by
  have hsinc_sq : Integrable (fun v : ℝ ↦ (Real.sinc v) ^ 2) volume :=
    memLp_two_sinc.integrable_sq
  have hscaled : Integrable (fun u : ℝ ↦ (Real.sinc (u * (1 / 2))) ^ 2) volume :=
    hsinc_sq.comp_mul_right' (by norm_num : (1 / 2 : ℝ) ≠ 0)
  refine hscaled.congr ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
  exact (normSq_one_sub_exp_div_eq_sinc_sq hu).symm

/-- Fundamental sinc-squared integral `\eqref{kappa1}`:
$\int_{\mathbb{R}} |(1 - e^{\mathrm{i} u}) / u|^2 \, \mathrm{d}u = 2\pi$. -/
theorem integral_normSq_one_sub_exp_div :
    ∫ u : ℝ, Complex.normSq ((1 - Complex.exp (Complex.I * (u : ℂ))) / (u : ℂ)) =
      2 * Real.pi := by
  have hae :
      (fun u : ℝ ↦ Complex.normSq ((1 - Complex.exp (Complex.I * (u : ℂ))) / (u : ℂ)))
        =ᵐ[volume] (fun u : ℝ ↦ (Real.sinc (u * (1 / 2))) ^ 2) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
    exact normSq_one_sub_exp_div_eq_sinc_sq hu
  rw [integral_congr_ae hae,
    Measure.integral_comp_mul_right (fun v : ℝ ↦ (Real.sinc v) ^ 2) (1 / 2 : ℝ),
    integral_sinc_sq, smul_eq_mul]
  norm_num [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Integrability of $|(1 - e^{\mathrm{i} x u}) / u|^2$ on $\mathbb{R}$. -/
theorem integrable_normSq_one_sub_exp_mul_div (x : ℝ) :
    Integrable
      (fun u : ℝ ↦
        Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (u : ℂ)))
      volume := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hscaled : Integrable (fun u : ℝ ↦
        (x ^ 2) * Complex.normSq ((1 - Complex.exp (Complex.I * ((x * u : ℝ) : ℂ))) /
          ((x * u : ℝ) : ℂ))) volume :=
      (integrable_normSq_one_sub_exp_div.comp_mul_left' hx).const_mul (x ^ 2)
    refine hscaled.congr ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
    have harg : Complex.I * ((x * u : ℝ) : ℂ) = Complex.I * (x : ℂ) * (u : ℂ) := by
      push_cast; ring
    rw [harg, Complex.ofReal_mul, map_div₀, map_div₀, map_mul, Complex.normSq_ofReal,
      Complex.normSq_ofReal]
    field_simp [hx, hu]

/-- Rescaled sinc-squared integral
$\int_{\mathbb{R}} |(1 - e^{\mathrm{i} x u}) / u|^2 \, \mathrm{d}u = 2\pi |x|$. -/
theorem integral_normSq_one_sub_exp_mul_div (x : ℝ) :
    ∫ u : ℝ, Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (u : ℂ)) =
      2 * Real.pi * |x| := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hae :
        (fun u : ℝ ↦
          Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (u : ℂ)))
          =ᵐ[volume]
          (fun u : ℝ ↦ (x ^ 2) *
            Complex.normSq ((1 - Complex.exp (Complex.I * ((x * u : ℝ) : ℂ))) /
              ((x * u : ℝ) : ℂ))) := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
      have harg : Complex.I * ((x * u : ℝ) : ℂ) = Complex.I * (x : ℂ) * (u : ℂ) := by
        push_cast; ring
      rw [harg, Complex.ofReal_mul, map_div₀, map_div₀, map_mul, Complex.normSq_ofReal,
        Complex.normSq_ofReal]
      field_simp [hx, hu]
    rw [integral_congr_ae hae, integral_const_mul,
      Measure.integral_comp_mul_left
        (fun v : ℝ ↦ Complex.normSq ((1 - Complex.exp (Complex.I * (v : ℂ))) / (v : ℂ))) x,
      integral_normSq_one_sub_exp_div, smul_eq_mul, abs_inv]
    have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
    calc
      x ^ 2 * (|x|⁻¹ * (2 * Real.pi)) = (|x| ^ 2 * |x|⁻¹) * (2 * Real.pi) := by
        rw [sq_abs]; ring
      _ = 2 * Real.pi * |x| := by field_simp [habs]

private lemma re_one_sub_exp_pair_div_sq (x y u : ℝ) :
    (((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))) / ((u : ℂ) ^ 2)).re =
      (1 / 2 : ℝ) *
        (Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (u : ℂ)) +
         Complex.normSq ((1 - Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) / (u : ℂ)) -
         Complex.normSq
           ((1 - Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (u : ℂ))) / (u : ℂ))) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hu2 : (u : ℂ) ^ 2 = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hu2, Complex.div_ofReal_re, map_div₀, map_div₀, map_div₀, Complex.normSq_ofReal, sq]
    have hpol : 2 * ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))).re =
        Complex.normSq (1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) +
        Complex.normSq (1 - Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) -
        Complex.normSq (1 - Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (u : ℂ))) := by
      have hdiff : Complex.normSq (1 - Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (u : ℂ))) =
          Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) -
            (1 - Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))) := by
        have hfac : (1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) -
            (1 - Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) =
            Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)) *
              (1 - Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (u : ℂ))) := by
          rw [mul_sub, mul_one, ← Complex.exp_add,
            show Complex.I * (y : ℂ) * (u : ℂ) + Complex.I * ((x - y : ℝ) : ℂ) * (u : ℂ) =
              Complex.I * (x : ℂ) * (u : ℂ) by push_cast; ring]
          ring
        rw [hfac, map_mul, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp,
          show (Complex.I * (y : ℂ) * (u : ℂ)).re = 0 by simp, Real.exp_zero, one_pow,
          one_mul]
      rw [hdiff, Complex.normSq_sub (1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ)))
        (1 - Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))]
      have hconj : starRingEnd ℂ (1 - Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) =
          1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) := by
        rw [map_sub, map_one, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
          Complex.conj_ofReal, Complex.conj_ofReal]
      rw [hconj]
      ring
    have hu_sq : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    rw [← sq u, ← add_div, ← sub_div, ← hpol]
    field_simp [hu_sq]

/-- Covariance kernel of 1D Fractional Brownian Motion with $H = 1/2$ (`\eqref{R1lim}`):
for $x, y > 0$,
$\int_{\mathbb{R}} \mathrm{Re}((1 - e^{\mathrm{i} x u})(1 - e^{-\mathrm{i} y u}) / u^2) \,
  \mathrm{d}u = 2\pi (x \wedge y)$. -/
theorem integral_one_sub_exp_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ u : ℝ, (((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))) / ((u : ℂ) ^ 2)).re =
      2 * Real.pi * min x y := by
  simp_rw [re_one_sub_exp_pair_div_sq]
  have hx_int := integrable_normSq_one_sub_exp_mul_div x
  have hy_int := integrable_normSq_one_sub_exp_mul_div y
  have hxy_int := integrable_normSq_one_sub_exp_mul_div (x - y)
  rw [integral_const_mul]
  have hsub := integral_sub (hx_int.add hy_int) hxy_int
  have hadd := integral_add hx_int hy_int
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsub hadd
  rw [hsub, hadd, integral_normSq_one_sub_exp_mul_div x, integral_normSq_one_sub_exp_mul_div y,
    integral_normSq_one_sub_exp_mul_div (x - y), abs_of_pos hx, abs_of_pos hy]
  have hmin : x + y - |x - y| = 2 * min x y := by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), min_eq_left hxy]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx), min_eq_right hyx]; ring
  calc
    (1 / 2 : ℝ) * (2 * Real.pi * x + 2 * Real.pi * y - 2 * Real.pi * |x - y|)
      = Real.pi * (x + y - |x - y|) := by ring
    _ = Real.pi * (2 * min x y) := by rw [hmin]
    _ = 2 * Real.pi * min x y := by ring

/-! ### 2. Dirichlet-Kernel Scaling Dominated Bounds -/

/-- Dominated scaling bound for the normalized Dirichlet sum:
$\|\lambda^{-1} D_{\lfloor \lambda x \rfloor}(u/\lambda)\| \le
\frac{2(\pi + 1) x}{1 + (x / 2) |u|}$ for $\lambda \ge \max(1, 2/x)$ and $|u| \le \lambda \pi$. -/
theorem norm_inv_mul_dirichletSum_le {x : ℝ} (hx : 0 < x) {lam u : ℝ}
    (hlam : max 1 (2 / x) ≤ lam) (hu : |u| ≤ lam * Real.pi) :
    ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam)‖ ≤
      2 * (Real.pi + 1) * x / (1 + (x / 2) * |u|) := by
  have hlam1 : 1 ≤ lam := (max_le_iff.mp hlam).1
  have hlam2 : 2 / x ≤ lam := (max_le_iff.mp hlam).2
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hlx2 : 2 ≤ lam * x := (div_le_iff₀ hx).mp hlam2
  have hu_mem : u / lam ∈ Set.Icc (-Real.pi) Real.pi := by
    refine abs_le.mp ?_
    rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
    linarith [mul_comm Real.pi lam]
  set n := ⌊lam * x⌋.toNat
  have hnonneg : 0 ≤ ⌊lam * x⌋ := Int.floor_nonneg.mpr (by linarith)
  have hn_cast : (n : ℝ) = (⌊lam * x⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnonneg
  have hn_le : (n : ℝ) ≤ lam * x := hn_cast ▸ Int.floor_le (lam * x)
  have hn_ge : lam * x / 2 ≤ (n : ℝ) := by
    have hlt := Int.sub_one_lt_floor (lam * x)
    linarith
  have hdiv_le : (n : ℝ) / lam ≤ x := (div_le_iff₀ hlam_pos).mpr (by linarith [mul_comm x lam])
  have hdiv_ge : x / 2 ≤ (n : ℝ) / lam := by
    rw [le_div_iff₀ hlam_pos]
    linarith
  have hdir := norm_dirichletSum_le_mul_div n hu_mem
  have hden_n : 0 < 1 + (n : ℝ) * |u / lam| := by positivity
  have hden_x : 0 < 1 + (x / 2) * |u| := by positivity
  have hmul_den : 1 + (x / 2) * |u| ≤ 1 + (n : ℝ) * |u / lam| := by
    have heq : (n : ℝ) * |u / lam| = ((n : ℝ) / lam) * |u| := by
      rw [abs_div, abs_of_pos hlam_pos]; ring
    rw [heq]
    nlinarith [abs_nonneg u]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
  calc
    lam⁻¹ * ‖dirichletSum n (u / lam)‖
      ≤ lam⁻¹ * ((Real.pi + 1) * (n : ℝ) / (1 + (n : ℝ) * |u / lam|)) :=
        mul_le_mul_of_nonneg_left hdir (inv_nonneg.mpr hlam_pos.le)
    _ = (Real.pi + 1) * ((n : ℝ) / lam) / (1 + (n : ℝ) * |u / lam|) := by ring
    _ ≤ (Real.pi + 1) * x / (1 + (x / 2) * |u|) :=
        div_le_div₀ (by positivity) (by gcongr) hden_x hmul_den
    _ ≤ 2 * (Real.pi + 1) * x / (1 + (x / 2) * |u|) := by
        have hpos : 0 ≤ (Real.pi + 1) * x / (1 + (x / 2) * |u|) := by positivity
        linarith [show 2 * (Real.pi + 1) * x / (1 + (x / 2) * |u|) =
          2 * ((Real.pi + 1) * x / (1 + (x / 2) * |u|)) by ring]

/-- Squared dominated scaling bound for the normalized Dirichlet sum:
$\|\lambda^{-1} D_{\lfloor \lambda x \rfloor}(u/\lambda)\|^2 \le C / (1 + u^2)$ uniformly for
$\lambda \ge \max(1, 2/x)$ and $|u| \le \lambda \pi$. -/
theorem normSq_inv_mul_dirichletSum_le {x : ℝ} (hx : 0 < x) :
    ∃ C > 0, ∀ {lam u : ℝ}, max 1 (2 / x) ≤ lam → |u| ≤ lam * Real.pi →
      Complex.normSq ((lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam)) ≤
        C / (1 + u ^ 2) := by
  set a : ℝ := min 1 (x / 2)
  have ha : 0 < a := lt_min zero_lt_one (by linarith)
  set K : ℝ := 2 * (Real.pi + 1) * x / a
  have hK : 0 < K := by positivity
  refine ⟨K ^ 2, sq_pos_of_pos hK, fun {lam u} hlam hu ↦ ?_⟩
  have hnorm := norm_inv_mul_dirichletSum_le hx hlam hu
  have ha_mul : a * (1 + |u|) ≤ 1 + (x / 2) * |u| := by
    have ha1 : a ≤ 1 := min_le_left _ _
    have ha2 : a ≤ x / 2 := min_le_right _ _
    nlinarith [abs_nonneg u]
  have hbound : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam)‖ ≤ K / (1 + |u|) := by
    refine hnorm.trans ?_
    have hden_a : 0 < a * (1 + |u|) := by positivity
    calc
      2 * (Real.pi + 1) * x / (1 + (x / 2) * |u|)
        ≤ 2 * (Real.pi + 1) * x / (a * (1 + |u|)) :=
          div_le_div_of_nonneg_left (by positivity) hden_a ha_mul
      _ = K / (1 + |u|) := by simp only [K]; field_simp [ha.ne']
  rw [Complex.normSq_eq_norm_sq]
  have hsq : ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam)‖ ^ 2 ≤
      (K / (1 + |u|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have h1u : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by
    have habs : (1 + |u|) ^ 2 = 1 + 2 * |u| + u ^ 2 := by rw [← sq_abs u]; ring
    linarith [abs_nonneg u]
  calc
    ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x⌋.toNat (u / lam)‖ ^ 2
      ≤ K ^ 2 / (1 + |u|) ^ 2 := by simpa [div_pow] using hsq
    _ ≤ K ^ 2 / (1 + u ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg K) (by positivity) h1u

/-! ### 3. Fractional FBM Spectral Integrals (`\eqref{kappa}`, Remark 1 `\eqref{kappa2}`) -/

/-- Spectral normalization constant for 1D fractional Brownian motion of Hurst index $H \in (0, 1)$
(`\eqref{kappa}`): $\kappa_H^2 = \frac{\pi}{H \Gamma(2H) \sin(H\pi)}$. -/
noncomputable def fbmSpectralConst (H : ℝ) : ℝ :=
  Real.pi / (H * Real.Gamma (2 * H) * Real.sin (H * Real.pi))

/-- Definitional unfolding of `fbmSpectralConst`. -/
theorem fbmSpectralConst_def (H : ℝ) :
    fbmSpectralConst H = Real.pi / (H * Real.Gamma (2 * H) * Real.sin (H * Real.pi)) := by
  unfold fbmSpectralConst; rfl

/-- Positivity of `fbmSpectralConst H` for $0 < H < 1$. -/
theorem fbmSpectralConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < fbmSpectralConst H := by
  rw [fbmSpectralConst_def]
  have hG : 0 < Real.Gamma (2 * H) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : 0 < Real.sin (H * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hH0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  positivity

/-- Special value at $H = 1/2$: `fbmSpectralConst (1 / 2) = 2 * Real.pi`. -/
theorem fbmSpectralConst_half : fbmSpectralConst (1 / 2) = 2 * Real.pi := by
  rw [fbmSpectralConst_def, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.Gamma_one,
    show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
  ring

private lemma integrable_and_integral_of_even_Ioi {f : ℝ → ℝ} (heven : ∀ u : ℝ, f (-u) = f u)
    (hIoi : IntegrableOn f (Set.Ioi 0) volume) :
    Integrable f volume ∧ ∫ u : ℝ, f u = 2 * ∫ u in Set.Ioi (0 : ℝ), f u := by
  let g : ℝ → ℝ := (Set.Ioi 0).indicator f
  have hg : Integrable g volume := hIoi.integrable_indicator measurableSet_Ioi
  have hg_neg : Integrable (fun u : ℝ ↦ g (-1 * u)) volume :=
    hg.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)
  have hae : (fun u : ℝ ↦ g u + g (-1 * u)) =ᵐ[volume] f := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
    rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
    · have hu_not : u ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hu_neg.le
      have hneg_mem : -1 * u ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith
      simp only [g, Set.indicator_of_notMem hu_not, Set.indicator_of_mem hneg_mem, zero_add]
      rw [show -1 * u = -u by ring, heven]
    · have hneg_not : -1 * u ∉ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi, not_lt]; linarith
      have hu_mem : u ∈ Set.Ioi (0 : ℝ) := hu_pos
      simp only [g, Set.indicator_of_mem hu_mem, Set.indicator_of_notMem hneg_not, add_zero]
  refine ⟨(hg.add hg_neg).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_add hg hg_neg,
    Measure.integral_comp_mul_left g (-1 : ℝ), smul_eq_mul, abs_inv, abs_neg, abs_one, inv_one,
    one_mul, ← two_mul, integral_indicator measurableSet_Ioi]

private lemma normSq_one_sub_exp_div_mul_rpow_eq {H u : ℝ} (hu : u ≠ 0) :
    Complex.normSq ((1 - Complex.exp (Complex.I * (u : ℂ))) / (u : ℂ)) * |u| ^ (1 - 2 * H) =
      2 * ((1 - Real.cos u) / |u| ^ (1 + 2 * H)) := by
  rw [map_div₀, normSq_one_sub_exp_I_mul, Complex.normSq_ofReal, ← sq, ← sq_abs u,
    ← Real.rpow_two |u|]
  have habs_pos : 0 < |u| := abs_pos.mpr hu
  have hpow : |u| ^ (1 - 2 * H) / |u| ^ (2 : ℝ) = (|u| ^ (1 + 2 * H))⁻¹ := by
    rw [← Real.rpow_sub habs_pos, show (1 - 2 * H) - 2 = -(1 + 2 * H) by ring,
      Real.rpow_neg habs_pos.le]
  calc
    2 * (1 - Real.cos u) / |u| ^ (2 : ℝ) * |u| ^ (1 - 2 * H)
      = 2 * ((1 - Real.cos u) * (|u| ^ (1 - 2 * H) / |u| ^ (2 : ℝ))) := by ring
    _ = 2 * ((1 - Real.cos u) / |u| ^ (1 + 2 * H)) := by rw [hpow, div_eq_mul_inv]

/-- Integrability of $|(1 - e^{\mathrm{i} u}) / u|^2 |u|^{1 - 2H}$ on $\mathbb{R}$
for $0 < H < 1$. -/
theorem integrable_normSq_one_sub_exp_div_mul_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Integrable (fun u : ℝ ↦
      Complex.normSq ((1 - Complex.exp (Complex.I * (u : ℂ))) / (u : ℂ)) * |u| ^ (1 - 2 * H))
      volume := by
  let F : ℝ → ℝ := fun u ↦ 2 * ((1 - Real.cos u) / |u| ^ (1 + 2 * H))
  have heven : ∀ u : ℝ, F (-u) = F u := fun u ↦ by simp only [F, Real.cos_neg, abs_neg]
  have hIoi : IntegrableOn F (Set.Ioi 0) volume := by
    have hR := (Real.integrableOn_one_sub_cos_div_rpow_Ioi
      (show 0 < 2 * H by linarith) (show 2 * H < 2 by linarith)).const_mul 2
    exact IntegrableOn.congr_fun hR (fun u (hu : 0 < u) ↦ by simp only [F, abs_of_pos hu])
      measurableSet_Ioi
  refine (integrable_and_integral_of_even_Ioi heven hIoi).1.congr ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
  exact (normSq_one_sub_exp_div_mul_rpow_eq hu).symm

/-- Fractional FBM 1D spectral normalization `\eqref{kappa}`:
$\int_{\mathbb{R}} |(1 - e^{\mathrm{i} u}) / u|^2 |u|^{1 - 2H} \, \mathrm{d}u = \kappa_H^2$
for $0 < H < 1$. -/
theorem integral_normSq_one_sub_exp_div_mul_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ∫ u : ℝ,
        Complex.normSq ((1 - Complex.exp (Complex.I * (u : ℂ))) / (u : ℂ)) * |u| ^ (1 - 2 * H) =
      fbmSpectralConst H := by
  let F : ℝ → ℝ := fun u ↦ 2 * ((1 - Real.cos u) / |u| ^ (1 + 2 * H))
  have heven : ∀ u : ℝ, F (-u) = F u := fun u ↦ by simp only [F, Real.cos_neg, abs_neg]
  have hIoi : IntegrableOn F (Set.Ioi 0) volume := by
    have hR := (Real.integrableOn_one_sub_cos_div_rpow_Ioi
      (show 0 < 2 * H by linarith) (show 2 * H < 2 by linarith)).const_mul 2
    exact IntegrableOn.congr_fun hR (fun u (hu : 0 < u) ↦ by simp only [F, abs_of_pos hu])
      measurableSet_Ioi
  have hae : (fun u : ℝ ↦
      Complex.normSq ((1 - Complex.exp (Complex.I * (u : ℂ))) / (u : ℂ)) * |u| ^ (1 - 2 * H))
      =ᵐ[volume] F := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
    exact normSq_one_sub_exp_div_mul_rpow_eq hu
  have hIoi_eq : ∫ u in Set.Ioi (0 : ℝ), F u =
      2 * ∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) / u ^ (1 + 2 * H) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    simp only [F, abs_of_pos hu]
  rw [integral_congr_ae hae, (integrable_and_integral_of_even_Ioi heven hIoi).2, hIoi_eq,
    Real.integral_one_sub_cos_div_rpow_Ioi
      (show 0 < 2 * H by linarith) (show 2 * H < 2 by linarith),
    Real.fracLaplacianConst_def, fbmSpectralConst_def]
  have hG2H : Real.Gamma (1 + 2 * H) = (2 * H) * Real.Gamma (2 * H) := by
    rw [add_comm 1 (2 * H), Real.Gamma_add_one (by linarith)]
  have harg : Real.pi * (2 * H) / 2 = H * Real.pi := by ring
  rw [hG2H, harg]
  have hG_ne : Real.Gamma (2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsin_ne : Real.sin (H * Real.pi) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hH0 Real.pi_pos) (by nlinarith [Real.pi_pos])).ne'
  field_simp [hH0.ne', hG_ne, hsin_ne, Real.pi_ne_zero]

/-- Integrability of $|(1 - e^{\mathrm{i} x u}) / u|^2 |u|^{1 - 2H}$ on $\mathbb{R}$
for $0 < H < 1$. -/
theorem integrable_normSq_one_sub_exp_mul_div_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (x : ℝ) :
    Integrable (fun u : ℝ ↦
      Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (u : ℂ)) *
        |u| ^ (1 - 2 * H)) volume := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hscaled : Integrable (fun u : ℝ ↦
        (x ^ 2 * |x| ^ (2 * H - 1)) *
          (Complex.normSq ((1 - Complex.exp (Complex.I * ((x * u : ℝ) : ℂ))) /
            ((x * u : ℝ) : ℂ)) * |x * u| ^ (1 - 2 * H))) volume :=
      ((integrable_normSq_one_sub_exp_div_mul_rpow hH0 hH1).comp_mul_left' hx).const_mul _
    refine hscaled.congr ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
    have harg : Complex.I * ((x * u : ℝ) : ℂ) = Complex.I * (x : ℂ) * (u : ℂ) := by
      push_cast; ring
    have hrpow : |u| ^ (1 - 2 * H) = |x| ^ (2 * H - 1) * |x * u| ^ (1 - 2 * H) := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg u), ← mul_assoc,
        ← Real.rpow_add (abs_pos.mpr hx), show (2 * H - 1) + (1 - 2 * H) = 0 by ring,
        Real.rpow_zero, one_mul]
    rw [harg, Complex.ofReal_mul, map_div₀, map_div₀, map_mul, Complex.normSq_ofReal,
      Complex.normSq_ofReal, hrpow]
    field_simp [hx, hu]

/-- Rescaled fractional FBM spectral integral:
$\int_{\mathbb{R}} |(1 - e^{\mathrm{i} x u}) / u|^2 |u|^{1 - 2H} \, \mathrm{d}u =
  \kappa_H^2 |x|^{2H}$ for $0 < H < 1$. -/
theorem integral_normSq_one_sub_exp_mul_div_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (x : ℝ) :
    ∫ u : ℝ,
        Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (u : ℂ)) *
          |u| ^ (1 - 2 * H) =
      fbmSpectralConst H * |x| ^ (2 * H) := by
  by_cases hx : x = 0
  · subst hx
    simp [Real.zero_rpow (by linarith : (2 : ℝ) * H ≠ 0)]
  · have hae : (fun u : ℝ ↦
        Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (u : ℂ)) *
          |u| ^ (1 - 2 * H)) =ᵐ[volume]
        (fun u : ℝ ↦ (x ^ 2 * |x| ^ (2 * H - 1)) *
          (Complex.normSq ((1 - Complex.exp (Complex.I * ((x * u : ℝ) : ℂ))) /
            ((x * u : ℝ) : ℂ)) * |x * u| ^ (1 - 2 * H))) := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
      have harg : Complex.I * ((x * u : ℝ) : ℂ) = Complex.I * (x : ℂ) * (u : ℂ) := by
        push_cast; ring
      have hrpow : |u| ^ (1 - 2 * H) = |x| ^ (2 * H - 1) * |x * u| ^ (1 - 2 * H) := by
        rw [abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg u), ← mul_assoc,
          ← Real.rpow_add (abs_pos.mpr hx), show (2 * H - 1) + (1 - 2 * H) = 0 by ring,
          Real.rpow_zero, one_mul]
      rw [harg, Complex.ofReal_mul, map_div₀, map_div₀, map_mul, Complex.normSq_ofReal,
        Complex.normSq_ofReal, hrpow]
      field_simp [hx, hu]
    rw [integral_congr_ae hae, integral_const_mul,
      Measure.integral_comp_mul_left (fun v : ℝ ↦
        Complex.normSq ((1 - Complex.exp (Complex.I * (v : ℂ))) / (v : ℂ)) * |v| ^ (1 - 2 * H)) x,
      integral_normSq_one_sub_exp_div_mul_rpow hH0 hH1, smul_eq_mul, abs_inv]
    have habs : 0 < |x| := abs_pos.mpr hx
    have hpow : x ^ 2 * |x| ^ (2 * H - 1) * |x|⁻¹ = |x| ^ (2 * H) := by
      rw [← sq_abs x, show |x| ^ 2 * |x| ^ (2 * H - 1) * |x|⁻¹ = |x| * |x| ^ (2 * H - 1) by
        field_simp [habs.ne']]
      conv_lhs => lhs; rw [← Real.rpow_one |x|]
      rw [← Real.rpow_add habs, show (1 : ℝ) + (2 * H - 1) = 2 * H by ring]
    calc
      (x ^ 2 * |x| ^ (2 * H - 1)) * (|x|⁻¹ * fbmSpectralConst H)
        = fbmSpectralConst H * (x ^ 2 * |x| ^ (2 * H - 1) * |x|⁻¹) := by ring
      _ = fbmSpectralConst H * |x| ^ (2 * H) := by rw [hpow]

/-- Covariance kernel of 1D Fractional Brownian Motion for $0 < H < 1$ (`\eqref{BHH}`,
`\eqref{kappa}`): for $x, y > 0$,
$\int_{\mathbb{R}} \mathrm{Re}((1 - e^{\mathrm{i} x u})(1 - e^{-\mathrm{i} y u}) / u^2)
  |u|^{1 - 2H} \, \mathrm{d}u = \kappa_H^2 r_H(x, y)$. -/
theorem integral_one_sub_exp_pair_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {x y : ℝ} (_hx : 0 < x) (_hy : 0 < y) :
    ∫ u : ℝ, (((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))) / ((u : ℂ) ^ 2)).re *
        |u| ^ (1 - 2 * H) =
      fbmSpectralConst H * fbsKernel1D H x y := by
  have hpoint : ∀ u : ℝ,
      (((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))) / ((u : ℂ) ^ 2)).re *
          |u| ^ (1 - 2 * H) =
      (1 / 2 : ℝ) *
        (Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (u : ℂ)) *
            |u| ^ (1 - 2 * H) +
         Complex.normSq ((1 - Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) / (u : ℂ)) *
            |u| ^ (1 - 2 * H) -
         Complex.normSq ((1 - Complex.exp (Complex.I * ((x - y : ℝ) : ℂ) * (u : ℂ))) / (u : ℂ)) *
            |u| ^ (1 - 2 * H)) := by
    intro u
    rw [re_one_sub_exp_pair_div_sq]
    ring
  simp_rw [hpoint]
  have hx_int := integrable_normSq_one_sub_exp_mul_div_rpow hH0 hH1 x
  have hy_int := integrable_normSq_one_sub_exp_mul_div_rpow hH0 hH1 y
  have hxy_int := integrable_normSq_one_sub_exp_mul_div_rpow hH0 hH1 (x - y)
  rw [integral_const_mul]
  have hsub := integral_sub (hx_int.add hy_int) hxy_int
  have hadd := integral_add hx_int hy_int
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsub hadd
  rw [hsub, hadd, integral_normSq_one_sub_exp_mul_div_rpow hH0 hH1 x,
    integral_normSq_one_sub_exp_mul_div_rpow hH0 hH1 y,
    integral_normSq_one_sub_exp_mul_div_rpow hH0 hH1 (x - y),
    fbsKernel1D_of_ne_zero hH0.ne']
  ring

/-- Remark 1 explicit evaluation (`\eqref{kappa2}`): for $0 < \upsilon_1 < 1$,
$2\pi \kappa_{(1 + \upsilon_1)/2}^2 =
  \frac{(2\pi)^2}{\Gamma(2 + \upsilon_1) \sin((1 + \upsilon_1)\pi / 2)}$. -/
theorem two_pi_mul_fbmSpectralConst_half_one_add {v₁ : ℝ} (hv₁0 : 0 < v₁) (_hv₁1 : v₁ < 1) :
    2 * Real.pi * fbmSpectralConst ((1 + v₁) / 2) =
      (2 * Real.pi) ^ 2 / (Real.Gamma (2 + v₁) * Real.sin ((1 + v₁) * Real.pi / 2)) := by
  rw [fbmSpectralConst_def]
  have h2H : 2 * ((1 + v₁) / 2) = 1 + v₁ := by ring
  have harg : ((1 + v₁) / 2) * Real.pi = (1 + v₁) * Real.pi / 2 := by ring
  have hG : Real.Gamma (2 + v₁) = (1 + v₁) * Real.Gamma (1 + v₁) := by
    rw [show 2 + v₁ = (1 + v₁) + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [h2H, harg, hG]
  have hG_ne : Real.Gamma (1 + v₁) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h1v_ne : (1 + v₁ : ℝ) ≠ 0 := by linarith
  have hsin_ne : Real.sin ((1 + v₁) * Real.pi / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  field_simp [hG_ne, h1v_ne, hsin_ne]

end Papers.arxiv_2301_02015
