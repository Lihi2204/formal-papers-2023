module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Fan Liu, "SNR-Adaptive
   Ranging Waveform Design Based on Ziv-Zakai Bound Optimization", arXiv:2310.02963 (v1),
   https://arxiv.org/abs/2310.02963v1, DOI: https://doi.org/10.1109/LSP.2023.3320893. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02963.VariationalConvexity
public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.EuclideanKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Feasible Autocorrelation Functions and Variational Non-Vacuity

This module proves convexity of the continuous feasible set of normalized baseband autocorrelation
functions `continuousFeasibleSet`, establishes Proposition 1 (convexity and strict convexity of
`zzbFunctional` on `continuousFeasibleSet`), and constructs the canonical bandlimited squared-sinc
autocorrelation family `sincSqACF` via the Euclidean Fejér kernel (`Real.euclideanFejerKernel`),
showing non-emptiness of `continuousFeasibleSet` and joint non-vacuity of the first- and
second-order variational identities from `Papers.arxiv_2310_02963.VariationalConvexity`.

## Main declarations

* `Papers.arxiv_2310_02963.convex_continuousFeasibleSet`: convexity of the continuous feasible
  set $\mathcal{F}_{\mathrm{c}}$ defined by $\widetilde{R}(0) = 1$, $\widetilde{R}(x) \le 1$, and
  a non-negative $B$-bandlimited Fourier spectrum.
* `Papers.arxiv_2310_02963.convexOn_zzbFunctional_continuousFeasibleSet`,
  `Papers.arxiv_2310_02963.strictConvexOn_zzbFunctional_continuousFeasibleSet`: convexity and
  strict convexity of the continuous ZZB objective functional restricted to
  `continuousFeasibleSet`.
* `Papers.arxiv_2310_02963.sincSqACF`, `Papers.arxiv_2310_02963.sincSqACF_lt_one`,
  `Papers.arxiv_2310_02963.sincSqACF_eq_inv_mul_euclideanFejerKernel`: the normalized
  squared-sinc autocorrelation $\widetilde{R}_B(x) = \mathrm{sinc}(B x / 2)^2$ corresponding to
  the triangular (Bartlett) power spectral density on $[-B, B]$.
* `Papers.arxiv_2310_02963.sincSqACF_mem_continuousFeasibleSet`,
  `Papers.arxiv_2310_02963.sincSqACF_mem_continuousFeasibleSet_of_le`,
  `Papers.arxiv_2310_02963.nonempty_continuousFeasibleSet`: membership of `sincSqACF` in
  `continuousFeasibleSet` and non-emptiness for every $B > 0$.
* `Papers.arxiv_2310_02963.exists_feasible_zzb_variation_witness`: joint non-vacuity witness
  exhibiting feasible $R_1, R_2 \in \text{continuousFeasibleSet}$ with $R_1 < 1$ on
  $(0, \epsilon_{\max}]$, bounded relative perturbation $|R_2 - R_1| \le M (1 - R_1)$, exact
  first- and second-order Gâteaux derivatives, and strictly positive second variation.
* `Papers.arxiv_2310_02963.errata_first_variation_factor_outside_integral_ne`,
  `Papers.arxiv_2310_02963.errata_second_variation_printed_ne`: counterexamples on genuine
  feasible normalized autocorrelations `sincSqACF 1` and `sincSqACF (1 / 2)` showing that the
  printed Appendix A Eqs. (17)–(18) displays disagree with the true first and second variations.

## Source correspondence

Anchored to `ZZB.tex` (`arXiv:2310.02963v1`):
* Section III, Proposition 1: `convex_continuousFeasibleSet`,
  `convexOn_zzbFunctional_continuousFeasibleSet`,
  `strictConvexOn_zzbFunctional_continuousFeasibleSet`.
* Section III (, Eq. (6)) and Appendix A (`ZZB.tex:275–282`):
  `sincSqACF_mem_continuousFeasibleSet`, `nonempty_continuousFeasibleSet`,
  `exists_feasible_zzb_variation_witness`, `errata_first_variation_factor_outside_integral_ne`,
  `errata_second_variation_printed_ne`.
-/

public section

open MeasureTheory Set PaperLib

namespace Papers.arxiv_2310_02963

/-! ### Convexity of the Continuous Feasible Set and Objective Restriction -/

section ContinuousFeasibleConvexity

private lemma integrable_fourierKernel {Rtilde : ℝ → ℝ} (hR : Integrable Rtilde) (ω : ℝ) :
    Integrable
      (fun x : ℝ ↦ (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (Rtilde x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hR.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  refine hR.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have harg : -Complex.I * (ω : ℂ) * (x : ℂ) = ((-(ω * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, Complex.norm_real, harg, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Convexity of the continuous variational feasible set `continuousFeasibleSet εMax B`
(Proposition 1). -/
theorem convex_continuousFeasibleSet (εMax B : ℝ) :
    Convex ℝ (continuousFeasibleSet εMax B) := by
  intro R₁ hR₁ R₂ hR₂ a b ha hb hab
  rcases mem_continuousFeasibleSet_iff.mp hR₁ with
    ⟨hc₁, h0₁, hle₁, hint₁, him₁, hre₁, hsupp₁⟩
  rcases mem_continuousFeasibleSet_iff.mp hR₂ with
    ⟨hc₂, h0₂, hle₂, hint₂, him₂, hre₂, hsupp₂⟩
  have hlin : ∀ ω : ℝ,
      (∫ x : ℝ, (((a • R₁ + b • R₂) x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) =
      (a : ℂ) * (∫ x : ℝ, (R₁ x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) +
      (b : ℂ) * (∫ x : ℝ, (R₂ x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) := by
    intro ω
    have hi₁ := (integrable_fourierKernel hint₁ ω).const_mul (a : ℂ)
    have hi₂ := (integrable_fourierKernel hint₂ ω).const_mul (b : ℂ)
    have heq : (fun x : ℝ ↦ (((a • R₁ + b • R₂) x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ (a : ℂ) * ((R₁ x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) +
        (b : ℂ) * ((R₂ x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [heq, integral_add hi₁ hi₂, integral_const_mul, integral_const_mul]
  refine mem_continuousFeasibleSet_iff.mpr ⟨(hc₁.const_smul a).add (hc₂.const_smul b),
    ?_, ?_, (hint₁.smul a).add (hint₂.smul b), ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0₁, h0₂, mul_one]; exact hab
  · intro x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hle₁ x hx, hle₂ x hx]
  · intro ω
    rw [hlin ω]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [him₁ ω, him₂ ω, mul_zero, mul_zero, add_zero]
  · intro ω
    rw [hlin ω]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact add_nonneg (mul_nonneg ha (hre₁ ω)) (mul_nonneg hb (hre₂ ω))
  · intro ω hω
    rw [hlin ω, hsupp₁ ω hω, hsupp₂ ω hω, mul_zero, mul_zero, add_zero]

/-- Proposition 1: for $\mathrm{SNR}_{\rm D} \ge 0$,
$\zeta_{\mathrm{SNR}_{\rm D}}$ is convex on the continuous feasible set
`continuousFeasibleSet εMax B`. -/
theorem convexOn_zzbFunctional_continuousFeasibleSet {snrD : ℝ} (hsnr : 0 ≤ snrD)
    (εMax B : ℝ) :
    ConvexOn ℝ (continuousFeasibleSet εMax B) (zzbFunctional snrD εMax) := by
  have hsub : continuousFeasibleSet εMax B ⊆
      {Rtilde : ℝ → ℝ | Continuous Rtilde ∧ ∀ x ∈ Icc 0 εMax, Rtilde x ≤ 1} := by
    intro R hR
    rcases mem_continuousFeasibleSet_iff.mp hR with ⟨hcont, _, hle, _⟩
    exact ⟨hcont, hle⟩
  exact (convexOn_zzbFunctional hsnr).subset hsub (convex_continuousFeasibleSet εMax B)

/-- Strict convexity of $\zeta_{\mathrm{SNR}_{\rm D}}$ on `continuousFeasibleSet εMax B` for
$\mathrm{SNR}_{\rm D} > 0$ and $\epsilon_{\max} > 0$: any strict convex combination of distinct
feasible autocorrelations on $[0, \epsilon_{\max}]$ achieves a strictly smaller ZZB value. -/
theorem strictConvexOn_zzbFunctional_continuousFeasibleSet {snrD εMax : ℝ}
    (hsnr : 0 < snrD) (hε : 0 < εMax) (B : ℝ) {R₁ R₂ : ℝ → ℝ}
    (hR₁ : R₁ ∈ continuousFeasibleSet εMax B) (hR₂ : R₂ ∈ continuousFeasibleSet εMax B)
    (hne : ¬ EqOn R₁ R₂ (Icc 0 εMax)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    zzbFunctional snrD εMax (a • R₁ + b • R₂) <
      a * zzbFunctional snrD εMax R₁ + b * zzbFunctional snrD εMax R₂ := by
  rcases mem_continuousFeasibleSet_iff.mp hR₁ with ⟨hc₁, _, hle₁, _⟩
  rcases mem_continuousFeasibleSet_iff.mp hR₂ with ⟨hc₂, _, hle₂, _⟩
  exact strictConvexOn_zzbFunctional hsnr hε ⟨hc₁, hle₁⟩ ⟨hc₂, hle₂⟩ hne ha hb hab

end ContinuousFeasibleConvexity

/-! ### Canonical Bandlimited Feasible Autocorrelation via the Euclidean Fejér Kernel -/

section SquaredSincFeasibleACF

/-- Normalized bandlimited squared-sinc autocorrelation function
$\widetilde{R}_B(x) = \mathrm{sinc}(B x / 2)^2$, whose Fourier transform is the non-negative
Bartlett tent spectrum supported on $[-B, B]$. -/
noncomputable def sincSqACF (B x : ℝ) : ℝ :=
  Real.sinc (B * x / 2) ^ 2

/-- Definitional formula for `sincSqACF`. -/
theorem sincSqACF_def (B x : ℝ) :
    sincSqACF B x = Real.sinc (B * x / 2) ^ 2 := by
  rfl

/-- At zero lag, `sincSqACF B 0 = 1`. -/
@[simp, grind =]
theorem sincSqACF_zero (B : ℝ) : sincSqACF B 0 = 1 := by
  simp [sincSqACF_def]

/-- Continuity of `sincSqACF B` on $\mathbb{R}$. -/
theorem continuous_sincSqACF (B : ℝ) : Continuous (sincSqACF B) :=
  (Real.continuous_sinc.comp ((continuous_const.mul continuous_id).div_const 2)).pow 2

/-- Global upper bound `sincSqACF B x ≤ 1`. -/
theorem sincSqACF_le_one (B x : ℝ) : sincSqACF B x ≤ 1 := by
  rw [sincSqACF_def, ← sq_abs]
  nlinarith [Real.abs_sinc_le_one (B * x / 2), abs_nonneg (Real.sinc (B * x / 2))]

/-- Strict bound `sincSqACF B x < 1` for $B \ne 0$ and $x \ne 0$. -/
theorem sincSqACF_lt_one {B x : ℝ} (hB : B ≠ 0) (hx : x ≠ 0) :
    sincSqACF B x < 1 := by
  have hθ : B * x / 2 ≠ 0 := div_ne_zero (mul_ne_zero hB hx) two_ne_zero
  have habs_lt : |Real.sinc (B * x / 2)| < 1 := by
    rw [Real.sinc_of_ne_zero hθ, abs_div]
    exact (div_lt_one (abs_pos.mpr hθ)).mpr (Real.abs_sin_lt_abs hθ)
  rw [sincSqACF_def, ← sq_abs]
  nlinarith [abs_nonneg (Real.sinc (B * x / 2))]

/-- Identification of `sincSqACF B` with the rescaled univariate Euclidean Fejér kernel
`Real.euclideanFejerKernel (B / (2 * Real.pi))`. -/
theorem sincSqACF_eq_inv_mul_euclideanFejerKernel {B : ℝ} (hB : 0 < B) (x : ℝ) :
    sincSqACF B x =
      (B / (2 * Real.pi))⁻¹ * Real.euclideanFejerKernel (B / (2 * Real.pi)) x := by
  have hT : 0 < B / (2 * Real.pi) := by positivity
  rw [sincSqACF_def, Real.euclideanFejerKernel_of_pos hT, ← mul_assoc,
    inv_mul_cancel₀ hT.ne', one_mul]
  congr 2
  field_simp [Real.pi_ne_zero]

/-- For $0 < B_1 \le B_2$, `sincSqACF B₁` belongs to `continuousFeasibleSet εMax B₂`. -/
theorem sincSqACF_mem_continuousFeasibleSet_of_le {B₁ B₂ : ℝ} (hB₁ : 0 < B₁)
    (hB₁₂ : B₁ ≤ B₂) (εMax : ℝ) :
    sincSqACF B₁ ∈ continuousFeasibleSet εMax B₂ := by
  let T : ℝ := B₁ / (2 * Real.pi)
  have hT : 0 < T := by positivity
  have heq : sincSqACF B₁ = fun x : ℝ ↦ T⁻¹ * Real.euclideanFejerKernel T x :=
    funext (sincSqACF_eq_inv_mul_euclideanFejerKernel hB₁)
  have hint : Integrable (sincSqACF B₁) := by
    rw [heq]
    exact (Real.integrable_euclideanFejerKernel T).const_mul T⁻¹
  have hf_int : ∀ ω : ℝ,
      (∫ x : ℝ, (sincSqACF B₁ x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) =
      ((T⁻¹ * Real.euclideanBartlettWeight T (ω / (2 * Real.pi)) : ℝ) : ℂ) := by
    intro ω
    have hfun : (fun x : ℝ ↦
        (sincSqACF B₁ x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ (T⁻¹ : ℂ) *
        ((Real.euclideanFejerKernel T x : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ω / (2 * Real.pi) : ℝ) : ℂ) * (x : ℂ))) := by
      ext x
      have hlhs : (sincSqACF B₁ x : ℂ) = (T⁻¹ : ℂ) * (Real.euclideanFejerKernel T x : ℂ) := by
        rw [sincSqACF_eq_inv_mul_euclideanFejerKernel hB₁ x]
        change ((T⁻¹ * Real.euclideanFejerKernel T x : ℝ) : ℂ) = _
        push_cast; rfl
      have harg : -Complex.I * (ω : ℂ) * (x : ℂ) =
          -2 * Real.pi * Complex.I * ((ω / (2 * Real.pi) : ℝ) : ℂ) * (x : ℂ) := by
        push_cast; field_simp [Real.pi_ne_zero]
      rw [hlhs, harg, mul_assoc]
    rw [hfun, integral_const_mul,
      Real.integral_euclideanFejerKernel_mul_cexp hT (ω / (2 * Real.pi))]
    push_cast; rfl
  refine mem_continuousFeasibleSet_iff.mpr
    ⟨continuous_sincSqACF B₁, sincSqACF_zero B₁, fun x _ ↦ sincSqACF_le_one B₁ x, hint,
      ?_, ?_, ?_⟩
  · intro ω; rw [hf_int ω, Complex.ofReal_im]
  · intro ω; rw [hf_int ω, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr hT.le) (Real.euclideanBartlettWeight_nonneg _ _)
  · intro ω hω
    have hle : T ≤ |ω / (2 * Real.pi)| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact div_le_div_of_nonneg_right (hB₁₂.trans hω.le) (by positivity)
    rw [hf_int ω, Real.euclideanBartlettWeight_of_le_abs hle, mul_zero, Complex.ofReal_zero]

/-- For every $B > 0$ and $\epsilon_{\max} \in \mathbb{R}$, `sincSqACF B` lies in
`continuousFeasibleSet εMax B`. -/
theorem sincSqACF_mem_continuousFeasibleSet {B : ℝ} (hB : 0 < B) (εMax : ℝ) :
    sincSqACF B ∈ continuousFeasibleSet εMax B :=
  sincSqACF_mem_continuousFeasibleSet_of_le hB le_rfl εMax

/-- Non-emptiness of `continuousFeasibleSet εMax B` for every $B > 0$. -/
theorem nonempty_continuousFeasibleSet {B : ℝ} (hB : 0 < B) (εMax : ℝ) :
    (continuousFeasibleSet εMax B).Nonempty :=
  ⟨sincSqACF B, sincSqACF_mem_continuousFeasibleSet hB εMax⟩

end SquaredSincFeasibleACF

/-! ### Joint Non-Vacuity Witness for Feasible First and Second Variations -/

section VariationalNonVacuityWitness

private lemma cos_le_one_sub_sq_add_quartic {y : ℝ} (hy : 0 ≤ y) :
    Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24) using 1
      norm_num; ring
    convert h1.sub (Real.hasDerivAt_cos t) using 1; ring
  have hg_mono : MonotoneOn g (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont.continuousOn
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube ht.le)
  have hg0 : g 0 ≤ g y := hg_mono self_mem_Ici hy hy
  dsimp [g] at hg0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at hg0
  linarith

private lemma sin_le_sub_cube_add_fifth {y : ℝ} (hy : 0 ≤ y) :
    Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
        (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
      convert ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120) using 1
      · ext u; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
      · norm_num; ring
    exact h1.sub (Real.hasDerivAt_sin t)
  have hg_mono : MonotoneOn g (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont.continuousOn
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    exact sub_nonneg.mpr (cos_le_one_sub_sq_add_quartic ht.le)
  have hg0 : g 0 ≤ g y := hg_mono self_mem_Ici hy hy
  dsimp [g] at hg0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Real.sin_zero, sub_self] at hg0
  linarith

private lemma one_sub_sinc_sq_bounds {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    y ^ 2 / 8 ≤ 1 - Real.sinc y ^ 2 ∧ 1 - Real.sinc y ^ 2 ≤ y ^ 2 / 3 := by
  have hsinc_eq : Real.sinc y = Real.sin y / y := Real.sinc_of_ne_zero hy0.ne'
  have hlo_sin : 1 - y ^ 2 / 6 ≤ Real.sinc y := by
    rw [hsinc_eq, le_div_iff₀ hy0]
    calc (1 - y ^ 2 / 6) * y = y - y ^ 3 / 6 := by ring
      _ ≤ Real.sin y := Real.sin_ge_sub_cube hy0.le
  have hlo_nn : 0 ≤ 1 - y ^ 2 / 6 := by nlinarith [sq_nonneg y]
  have hupper : 1 - Real.sinc y ^ 2 ≤ y ^ 2 / 3 := by
    have hsq : (1 - y ^ 2 / 6) ^ 2 ≤ Real.sinc y ^ 2 :=
      pow_le_pow_left₀ hlo_nn hlo_sin 2
    have hy4 : 0 ≤ y ^ 4 := by positivity
    linarith
  have hhi_sin : Real.sinc y ≤ 1 - y ^ 2 / 6 + y ^ 4 / 120 := by
    rw [hsinc_eq, div_le_iff₀ hy0]
    calc Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := sin_le_sub_cube_add_fifth hy0.le
      _ = (1 - y ^ 2 / 6 + y ^ 4 / 120) * y := by ring
  have hy_sq_le : y ^ 2 ≤ 1 := by nlinarith [hy0, hy1]
  have hy4_le : y ^ 4 ≤ y ^ 2 := by
    calc y ^ 4 = y ^ 2 * y ^ 2 := by ring
      _ ≤ y ^ 2 * 1 := mul_le_mul_of_nonneg_left hy_sq_le (sq_nonneg y)
      _ = y ^ 2 := mul_one _
  have h1sub : y ^ 2 / 8 ≤ 1 - Real.sinc y := by linarith
  have hsinc_nn : 0 ≤ Real.sinc y := le_trans hlo_nn hlo_sin
  have hlower : y ^ 2 / 8 ≤ 1 - Real.sinc y ^ 2 := by
    have hfac : 1 - Real.sinc y ^ 2 = (1 - Real.sinc y) * (1 + Real.sinc y) := by ring
    rw [hfac]
    nlinarith [hsinc_nn]
  exact ⟨hlower, hupper⟩

private lemma sincSqACF_diff_pos_and_margin_of_le {B x : ℝ} (hB : 0 < B) (hx : 0 < x)
    (hxB : x ≤ 2 / B) :
    0 < (sincSqACF (B / 2) - sincSqACF B) x ∧
      |(sincSqACF (B / 2) - sincSqACF B) x| ≤ 2 * (1 - sincSqACF B x) := by
  have hy1_pos : 0 < B * x / 2 := by positivity
  have hy1_le : B * x / 2 ≤ 1 := by
    calc B * x / 2 ≤ B * (2 / B) / 2 := by nlinarith
      _ = 1 := by field_simp [hB.ne']
  have hy2_pos : 0 < (B / 2) * x / 2 := by positivity
  have hy2_le : (B / 2) * x / 2 ≤ 1 := by linarith
  have hb1 := (one_sub_sinc_sq_bounds hy1_pos hy1_le).1
  have hb2 := (one_sub_sinc_sq_bounds hy2_pos hy2_le).2
  have hR1_sub : (B * x / 2) ^ 2 / 8 ≤ 1 - sincSqACF B x := by
    simpa [sincSqACF_def] using hb1
  have heq2 : ((B / 2) * x / 2) ^ 2 / 3 = (B * x / 2) ^ 2 / 12 := by ring
  have hR2_b : 1 - sincSqACF (B / 2) x ≤ (B * x / 2) ^ 2 / 12 := by
    rw [← heq2]; simpa [sincSqACF_def] using hb2
  have hsq_pos : 0 < (B * x / 2) ^ 2 := sq_pos_of_pos hy1_pos
  have hpos : 0 < (sincSqACF (B / 2) - sincSqACF B) x := by
    change 0 < sincSqACF (B / 2) x - sincSqACF B x
    linarith
  have hR1_sub_nn : 0 ≤ 1 - sincSqACF B x := sub_nonneg.mpr (sincSqACF_le_one B x)
  have hR2_sub_nn : 0 ≤ 1 - sincSqACF (B / 2) x := sub_nonneg.mpr (sincSqACF_le_one (B / 2) x)
  have habs : |(sincSqACF (B / 2) - sincSqACF B) x| ≤
      (1 - sincSqACF B x) + (1 - sincSqACF (B / 2) x) := by
    have hsub : (sincSqACF (B / 2) - sincSqACF B) x =
        (1 - sincSqACF B x) - (1 - sincSqACF (B / 2) x) := by
      simp only [Pi.sub_apply]; ring
    rw [hsub]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hR1_sub_nn, abs_of_nonneg hR2_sub_nn])
  exact ⟨hpos, by linarith⟩

/-- Joint non-vacuity witness for the continuous ZZB feasibility and variational formulas:
for every $\mathrm{SNR}_{\rm D} > 0$, $\epsilon_{\max} > 0$, and bandwidth $B > 0$, the pair
$R_1 = \widetilde{R}_B$, $R_2 = \widetilde{R}_{B/2}$ lies in `continuousFeasibleSet εMax B`,
satisfies $R_1(x) < 1$ and $|(R_2 - R_1)(x)| \le M (1 - R_1(x))$ on $(0, \epsilon_{\max}]$,
admits exact first and second Gâteaux derivatives along $R_1 + t(R_2 - R_1)$ at $t = 0$, and
has strictly positive second variation $\delta^2\zeta_{\mathrm{SNR}_{\rm D}}[R_1; R_2 - R_1] > 0$.
-/
theorem exists_feasible_zzb_variation_witness {snrD εMax B : ℝ}
    (hsnr : 0 < snrD) (hε : 0 < εMax) (hB : 0 < B) :
    ∃ R₁ R₂ δRtilde : ℝ → ℝ,
      R₁ ∈ continuousFeasibleSet εMax B ∧
      R₂ ∈ continuousFeasibleSet εMax B ∧
      (∀ x ∈ Ioc 0 εMax, R₁ x < 1) ∧
      (∃ M : ℝ, ∀ x ∈ Ioc 0 εMax, |δRtilde x| ≤ M * (1 - R₁ x)) ∧
      HasDerivAt (fun t : ℝ ↦ zzbFunctional snrD εMax (R₁ + t • δRtilde))
        (zzbFirstVariation snrD εMax R₁ δRtilde) 0 ∧
      HasDerivAt (fun t : ℝ ↦ zzbFirstVariation snrD εMax (R₁ + t • δRtilde) δRtilde)
        (zzbSecondVariation snrD εMax R₁ δRtilde) 0 ∧
      0 < zzbSecondVariation snrD εMax R₁ δRtilde := by
  let R₁ : ℝ → ℝ := sincSqACF B
  let R₂ : ℝ → ℝ := sincSqACF (B / 2)
  let δRtilde : ℝ → ℝ := R₂ - R₁
  have hR₁_cont : Continuous R₁ := continuous_sincSqACF B
  have hR₂_cont : Continuous R₂ := continuous_sincSqACF (B / 2)
  have hδ_cont : Continuous δRtilde := hR₂_cont.sub hR₁_cont
  have hR₁_mem : R₁ ∈ continuousFeasibleSet εMax B := sincSqACF_mem_continuousFeasibleSet hB εMax
  have hR₂_mem : R₂ ∈ continuousFeasibleSet εMax B :=
    sincSqACF_mem_continuousFeasibleSet_of_le (half_pos hB) (half_le_self hB.le) εMax
  have hR₁_lt : ∀ x ∈ Ioc 0 εMax, R₁ x < 1 := fun x hx ↦ sincSqACF_lt_one hB.ne' hx.1.ne'
  have hsmall : ∀ x : ℝ, 0 < x → x ≤ 2 / B → |δRtilde x| ≤ 2 * (1 - R₁ x) :=
    fun x hx hxB ↦ (sincSqACF_diff_pos_and_margin_of_le hB hx hxB).2
  have hdom : ∃ M : ℝ, ∀ x ∈ Ioc 0 εMax, |δRtilde x| ≤ M * (1 - R₁ x) := by
    by_cases hεB : εMax ≤ 2 / B
    · exact ⟨2, fun x hx ↦ hsmall x hx.1 (hx.2.trans hεB)⟩
    · have h2B_lt : 2 / B < εMax := lt_of_not_ge hεB
      have hK_ne : (Icc (2 / B) εMax).Nonempty := ⟨2 / B, left_mem_Icc.mpr h2B_lt.le⟩
      obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn hK_ne
        (continuous_const.sub hR₁_cont).continuousOn
      have hxm_pos : 0 < xm := lt_of_lt_of_le (by positivity) hxm_mem.1
      have hc_pos : 0 < 1 - R₁ xm := sub_pos.mpr (sincSqACF_lt_one hB.ne' hxm_pos.ne')
      refine ⟨max 2 (1 / (1 - R₁ xm)), fun x hx ↦ ?_⟩
      by_cases hxB : x ≤ 2 / B
      · exact (hsmall x hx.1 hxB).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (sincSqACF_le_one B x)))
      · have hx_K : x ∈ Icc (2 / B) εMax := ⟨(lt_of_not_ge hxB).le, hx.2⟩
        have hxm_le : 1 - R₁ xm ≤ 1 - R₁ x := hxm_min hx_K
        have hR1_01 : 0 ≤ R₁ x ∧ R₁ x ≤ 1 := ⟨sq_nonneg _, sincSqACF_le_one B x⟩
        have hR2_01 : 0 ≤ R₂ x ∧ R₂ x ≤ 1 := ⟨sq_nonneg _, sincSqACF_le_one (B / 2) x⟩
        have hδ_le1 : |δRtilde x| ≤ 1 := abs_le.mpr
          ⟨by dsimp [δRtilde]; linarith, by dsimp [δRtilde]; linarith⟩
        have h1_le : 1 ≤ (1 / (1 - R₁ xm)) * (1 - R₁ x) := by
          rw [one_div_mul_eq_div, one_le_div hc_pos]; exact hxm_le
        exact hδ_le1.trans (h1_le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hc_pos.le.trans hxm_le)))
  have hδne : ∃ x₀ ∈ Ioc 0 εMax, δRtilde x₀ ≠ 0 := by
    let x₀ : ℝ := min εMax (2 / B)
    have hx₀_pos : 0 < x₀ := lt_min hε (by positivity)
    exact ⟨x₀, ⟨hx₀_pos, min_le_left _ _⟩,
      (sincSqACF_diff_pos_and_margin_of_le hB hx₀_pos (min_le_right _ _)).1.ne'⟩
  exact ⟨R₁, R₂, δRtilde, hR₁_mem, hR₂_mem, hR₁_lt, hdom,
    hasDerivAt_zzbFunctional_line hsnr hR₁_cont hδ_cont hR₁_lt hdom,
    hasDerivAt_zzbFirstVariation_line hsnr hR₁_cont hδ_cont hR₁_lt hdom,
    zzbSecondVariation_pos hsnr hR₁_cont hδ_cont hR₁_lt hdom hδne⟩

end VariationalNonVacuityWitness

/-! ### Source Discrepancy Witnesses for Appendix A Eqs. (17)–(18) -/

section SourceErrata

private lemma witness_R1_lt_one {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    sincSqACF 1 x < 1 :=
  sincSqACF_lt_one one_ne_zero hx.1.ne'

private lemma witness_diff_pos {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 < (sincSqACF (1 / 2) - sincSqACF 1) x :=
  (sincSqACF_diff_pos_and_margin_of_le one_pos hx.1 (hx.2.trans (by norm_num))).1

private lemma witness_diff_margin {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    |(sincSqACF (1 / 2) - sincSqACF 1) x| ≤ 2 * (1 - sincSqACF 1 x) :=
  (sincSqACF_diff_pos_and_margin_of_le one_pos hx.1 (hx.2.trans (by norm_num))).2

/-- Counterexample for Appendix A Eq. (17) (`ZZB.tex:275`) on genuine feasible normalized
autocorrelations $R_1 = \widetilde{R}_1, R_2 = \widetilde{R}_{1/2} \in \mathcal{F}_{\mathrm{c}}$
with $\mathrm{SNR}_{\rm D} = 2$, $\epsilon_{\max} = 1 / 2$, $B = 1$, and admissible variation
$\delta\widetilde{R} = R_2 - R_1$: the true first variation disagrees with the printed Eq. (17)
display evaluated at $x = 1$ outside the integral, with some $x_0 \in (0, \epsilon_{\max}]$
when the outer factor is restricted to $(0, \epsilon_{\max}]$, and even when $x$ is placed inside
the integral while retaining the printed prefactor $\mathrm{SNR}_{\rm D} / (8\sqrt{\pi}) /
\sqrt{\mathrm{SNR}_{\rm D} / 2}$. -/
theorem errata_first_variation_factor_outside_integral_ne :
    let snrD : ℝ := 2
    let εMax : ℝ := 1 / 2
    let B : ℝ := 1
    let R₁ : ℝ → ℝ := sincSqACF B
    let R₂ : ℝ → ℝ := sincSqACF (B / 2)
    let δRtilde : ℝ → ℝ := R₂ - R₁
    R₁ ∈ continuousFeasibleSet εMax B ∧
    R₂ ∈ continuousFeasibleSet εMax B ∧
    (∀ x ∈ Ioc 0 εMax, R₁ x < 1) ∧
    (∃ M : ℝ, ∀ x ∈ Ioc 0 εMax, |δRtilde x| ≤ M * (1 - R₁ x)) ∧
    HasDerivAt (fun t : ℝ ↦ zzbFunctional snrD εMax (R₁ + t • δRtilde))
      (zzbFirstVariation snrD εMax R₁ δRtilde) 0 ∧
    zzbFirstVariation snrD εMax R₁ δRtilde ≠
      (1 * snrD / (8 * Real.sqrt Real.pi)) *
        ∫ x in Ioc 0 εMax,
          (Real.exp (-(snrD / 4) * (1 - R₁ x)) /
            Real.sqrt ((snrD / 2) * (1 - R₁ x))) * δRtilde x ∧
    (∃ x₀ ∈ Ioc 0 εMax,
      zzbFirstVariation snrD εMax R₁ δRtilde ≠
        (x₀ * snrD / (8 * Real.sqrt Real.pi)) *
          ∫ x in Ioc 0 εMax,
            (Real.exp (-(snrD / 4) * (1 - R₁ x)) /
              Real.sqrt ((snrD / 2) * (1 - R₁ x))) * δRtilde x) ∧
    zzbFirstVariation snrD εMax R₁ δRtilde ≠
      ∫ x in Ioc 0 εMax,
        (x * snrD / (8 * Real.sqrt Real.pi)) *
          (Real.exp (-(snrD / 4) * (1 - R₁ x)) /
            Real.sqrt ((snrD / 2) * (1 - R₁ x))) * δRtilde x := by
  dsimp only
  let R₁ : ℝ → ℝ := sincSqACF 1
  let R₂ : ℝ → ℝ := sincSqACF (1 / 2)
  let δRtilde : ℝ → ℝ := R₂ - R₁
  have hR₁_mem : R₁ ∈ continuousFeasibleSet (1 / 2) 1 :=
    sincSqACF_mem_continuousFeasibleSet one_pos (1 / 2)
  have hR₂_mem : R₂ ∈ continuousFeasibleSet (1 / 2) 1 :=
    sincSqACF_mem_continuousFeasibleSet_of_le (by norm_num) (by norm_num) (1 / 2)
  have hR₁_lt : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), R₁ x < 1 := fun _ hx ↦ witness_R1_lt_one hx
  have hdom : ∃ M : ℝ, ∀ x ∈ Ioc (0 : ℝ) (1 / 2), |δRtilde x| ≤ M * (1 - R₁ x) :=
    ⟨2, fun _ hx ↦ witness_diff_margin hx⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ zzbFunctional 2 (1 / 2) (R₁ + t • δRtilde))
      (zzbFirstVariation 2 (1 / 2) R₁ δRtilde) 0 :=
    hasDerivAt_zzbFunctional_line zero_lt_two (continuous_sincSqACF 1)
      ((continuous_sincSqACF (1 / 2)).sub (continuous_sincSqACF 1)) hR₁_lt hdom
  let g : ℝ → ℝ := fun x ↦
    (Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) / Real.sqrt (((2 : ℝ) / 2) * (1 - R₁ x))) *
      δRtilde x
  have hg_pos : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), 0 < g x := by
    intro x hx
    have hu : 0 < 1 - R₁ x := sub_pos.mpr (hR₁_lt x hx)
    have hδ : 0 < δRtilde x := witness_diff_pos hx
    dsimp [g]
    positivity
  have hg_cont : ContinuousOn g (Ioc (0 : ℝ) (1 / 2)) := by
    have hnum : Continuous fun x : ℝ ↦ Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub (continuous_sincSqACF 1)))
    have hden : Continuous fun x : ℝ ↦ Real.sqrt (((2 : ℝ) / 2) * (1 - R₁ x)) :=
      Real.continuous_sqrt.comp
        (continuous_const.mul (continuous_const.sub (continuous_sincSqACF 1)))
    have hden_ne : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), Real.sqrt (((2 : ℝ) / 2) * (1 - R₁ x)) ≠ 0 := by
      intro x hx
      have hu : 0 < 1 - R₁ x := sub_pos.mpr (hR₁_lt x hx)
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    exact (hnum.continuousOn.div hden.continuousOn hden_ne).mul
      ((continuous_sincSqACF (1 / 2)).sub (continuous_sincSqACF 1)).continuousOn
  have hg_bound : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), ‖g x‖ ≤ 2 := by
    intro x hx
    have hu : 0 < 1 - R₁ x := sub_pos.mpr (hR₁_lt x hx)
    have hu1 : 1 - R₁ x ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hδ_le : δRtilde x ≤ 2 * (1 - R₁ x) :=
      (le_abs_self _).trans (witness_diff_margin hx)
    have hdiv2 : ((2 : ℝ) / 2) * (1 - R₁ x) = 1 - R₁ x := by ring
    have hsqrt_div : (1 - R₁ x) / Real.sqrt (1 - R₁ x) = Real.sqrt (1 - R₁ x) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hu).ne', Real.mul_self_sqrt hu.le]
    rw [Real.norm_eq_abs, abs_of_pos (hg_pos x hx)]
    calc g x
        = (Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) / Real.sqrt (1 - R₁ x)) * δRtilde x := by
          dsimp only [g]; rw [hdiv2]
      _ ≤ (1 / Real.sqrt (1 - R₁ x)) * (2 * (1 - R₁ x)) := by
          refine mul_le_mul
            (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith))
              (Real.sqrt_nonneg _))
            hδ_le (witness_diff_pos hx).le (by positivity)
      _ = 2 * ((1 - R₁ x) / Real.sqrt (1 - R₁ x)) := by ring
      _ = 2 * Real.sqrt (1 - R₁ x) := by rw [hsqrt_div]
      _ ≤ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          simpa using Real.sqrt_le_sqrt hu1
      _ = 2 := mul_one 2
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (1 / 2)) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hg_cont.aestronglyMeasurable measurableSet_Ioc) 2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hg_bound x hx
  have hxg_int : IntegrableOn (fun x ↦ x * g x) (Ioc (0 : ℝ) (1 / 2)) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((continuousOn_id.mul hg_cont).aestronglyMeasurable measurableSet_Ioc) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hnx : ‖x‖ ≤ 1 / 2 := by
      rw [Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2
    calc ‖x * g x‖ = ‖x‖ * ‖g x‖ := norm_mul x (g x)
      _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul hnx (hg_bound x hx) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hg_int_pos : 0 < ∫ x in Ioc (0 : ℝ) (1 / 2), g x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hg_int).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hg_pos x hx).le
    · have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Function.support g ∩ Ioc (0 : ℝ) (1 / 2) :=
        fun x hx ↦ ⟨(hg_pos x hx).ne', hx⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hxg_int_pos : 0 < ∫ x in Ioc (0 : ℝ) (1 / 2), x * g x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hxg_int).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact mul_nonneg hx.1.le (hg_pos x hx).le
    · have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Function.support (fun x ↦ x * g x) ∩ Ioc (0 : ℝ) (1 / 2) :=
        fun x hx ↦ ⟨(mul_pos hx.1 (hg_pos x hx)).ne', hx⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hzzb_eq : zzbFirstVariation 2 (1 / 2) R₁ δRtilde =
      (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), x * g x := by
    rw [zzbFirstVariation_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hu : 0 < 1 - R₁ x := sub_pos.mpr (hR₁_lt x hx)
    rw [zzbScalarKernelDeriv_def]
    simp only [g]
    have hsqrt : Real.sqrt (((2 : ℝ) / 2) * (1 - R₁ x)) = (1 - R₁ x) ^ (1 / 2 : ℝ) := by
      rw [show ((2 : ℝ) / 2) * (1 - R₁ x) = 1 - R₁ x by ring, Real.sqrt_eq_rpow]
    rw [hsqrt, show (1 - R₁ x) ^ (-(1 / 2 : ℝ)) = ((1 - R₁ x) ^ (1 / 2 : ℝ))⁻¹ from
      Real.rpow_neg hu.le (1 / 2)]
    ring
  have hle_half : ∫ x in Ioc (0 : ℝ) (1 / 2), x * g x ≤
      (1 / 2 : ℝ) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hxg_int (hg_int.const_mul (1 / 2)) measurableSet_Ioc
      fun x hx ↦ mul_le_mul_of_nonneg_right hx.2 (hg_pos x hx).le
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hne1 : zzbFirstVariation 2 (1 / 2) R₁ δRtilde ≠
      (1 * (2 : ℝ) / (8 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x := by
    have hs2_lt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hlt : zzbFirstVariation 2 (1 / 2) R₁ δRtilde <
        (1 * (2 : ℝ) / (8 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x := by
      have hscaled : (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) *
          ∫ x in Ioc (0 : ℝ) (1 / 2), x * g x ≤
          (Real.sqrt 2 / (8 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x := by
        calc (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), x * g x
            ≤ (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) *
                ((1 / 2 : ℝ) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x) :=
              mul_le_mul_of_nonneg_left hle_half (by positivity)
          _ = (Real.sqrt 2 / (8 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x := by ring
      have hstrict : (Real.sqrt 2 / (8 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x <
          (2 / (8 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x :=
        mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hs2_lt (by positivity)) hg_int_pos
      rw [hzzb_eq]
      linarith
    exact hlt.ne
  have hne_exists : ∃ x₀ ∈ Ioc (0 : ℝ) (1 / 2),
      zzbFirstVariation 2 (1 / 2) R₁ δRtilde ≠
        (x₀ * (2 : ℝ) / (8 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x := by
    by_cases heq : zzbFirstVariation 2 (1 / 2) R₁ δRtilde =
        ((1 / 4 : ℝ) * 2 / (8 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x
    · refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
      intro heq2
      let C := (2 / (8 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), g x
      have hC : 0 < C := by positivity
      have hgt : ((1 / 4 : ℝ) * 2 / (8 * Real.sqrt Real.pi)) *
            ∫ x in Ioc (0 : ℝ) (1 / 2), g x <
          ((1 / 2 : ℝ) * 2 / (8 * Real.sqrt Real.pi)) *
            ∫ x in Ioc (0 : ℝ) (1 / 2), g x := by
        rw [show ((1 / 4 : ℝ) * 2 / (8 * Real.sqrt Real.pi)) *
              ∫ x in Ioc (0 : ℝ) (1 / 2), g x = (1 / 4 : ℝ) * C by dsimp [C]; ring,
            show ((1 / 2 : ℝ) * 2 / (8 * Real.sqrt Real.pi)) *
              ∫ x in Ioc (0 : ℝ) (1 / 2), g x = (1 / 2 : ℝ) * C by dsimp [C]; ring]
        linarith
      exact hgt.ne (heq.symm.trans heq2)
    · exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, heq⟩
  have hne_inside : zzbFirstVariation 2 (1 / 2) R₁ δRtilde ≠
      ∫ x in Ioc (0 : ℝ) (1 / 2), (x * (2 : ℝ) / (8 * Real.sqrt Real.pi)) * g x := by
    have hrhs : ∫ x in Ioc (0 : ℝ) (1 / 2), (x * (2 : ℝ) / (8 * Real.sqrt Real.pi)) * g x =
        (1 / (4 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), x * g x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      ring
    have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hlt : (1 / (4 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), x * g x <
        (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), x * g x :=
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hs2_gt (by positivity)) hxg_int_pos
    rw [hzzb_eq, hrhs]
    exact hlt.ne'
  have hrhs_inside :
      (∫ x in Ioc (0 : ℝ) (1 / 2), (x * (2 : ℝ) / (8 * Real.sqrt Real.pi)) * g x) =
      ∫ x in Ioc (0 : ℝ) (1 / 2),
        (x * (2 : ℝ) / (8 * Real.sqrt Real.pi)) *
          (Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) /
            Real.sqrt (((2 : ℝ) / 2) * (1 - R₁ x))) * δRtilde x :=
    setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by dsimp [g]; ring
  refine ⟨hR₁_mem, hR₂_mem, hR₁_lt, hdom, hderiv, hne1, hne_exists, ?_⟩
  rwa [← hrhs_inside]

/-- Counterexample for Appendix A Eq. (18) (`ZZB.tex:279–280`) on genuine feasible normalized
autocorrelations $R_1 = \widetilde{R}_1, R_2 = \widetilde{R}_{1/2} \in \mathcal{F}_{\mathrm{c}}$
with $\mathrm{SNR}_{\rm D} = 2$, $\epsilon_{\max} = 1 / 2$, $B = 1$, and admissible variation
$\delta\widetilde{R} = R_2 - R_1$: the true second variation disagrees with the printed Eq. (18)
display evaluated at $x = 1$ outside the integral, with some $x_0 \in (0, \epsilon_{\max}]$
when the outer factor is restricted to $(0, \epsilon_{\max}]$, and even when $x$ is placed inside
the integral while retaining the printed prefactor $\sqrt{\mathrm{SNR}_{\rm D}} / (4\sqrt{2\pi})$
and exponent $(1 - \widetilde{R})^{1/2}$. -/
theorem errata_second_variation_printed_ne :
    let snrD : ℝ := 2
    let εMax : ℝ := 1 / 2
    let B : ℝ := 1
    let R₁ : ℝ → ℝ := sincSqACF B
    let R₂ : ℝ → ℝ := sincSqACF (B / 2)
    let δRtilde : ℝ → ℝ := R₂ - R₁
    R₁ ∈ continuousFeasibleSet εMax B ∧
    R₂ ∈ continuousFeasibleSet εMax B ∧
    (∀ x ∈ Ioc 0 εMax, R₁ x < 1) ∧
    (∃ M : ℝ, ∀ x ∈ Ioc 0 εMax, |δRtilde x| ≤ M * (1 - R₁ x)) ∧
    HasDerivAt (fun t : ℝ ↦ zzbFirstVariation snrD εMax (R₁ + t • δRtilde) δRtilde)
      (zzbSecondVariation snrD εMax R₁ δRtilde) 0 ∧
    zzbSecondVariation snrD εMax R₁ δRtilde ≠
      (1 * Real.sqrt snrD / (4 * Real.sqrt (2 * Real.pi))) *
        ∫ x in Ioc 0 εMax,
          Real.exp (-(snrD / 4) * (1 - R₁ x)) * (δRtilde x) ^ 2 *
            ((snrD / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
              (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) ∧
    (∃ x₀ ∈ Ioc 0 εMax,
      zzbSecondVariation snrD εMax R₁ δRtilde ≠
        (x₀ * Real.sqrt snrD / (4 * Real.sqrt (2 * Real.pi))) *
          ∫ x in Ioc 0 εMax,
            Real.exp (-(snrD / 4) * (1 - R₁ x)) * (δRtilde x) ^ 2 *
              ((snrD / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
                (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)))) ∧
    zzbSecondVariation snrD εMax R₁ δRtilde ≠
      ∫ x in Ioc 0 εMax,
        (x * Real.sqrt snrD / (4 * Real.sqrt (2 * Real.pi))) *
          Real.exp (-(snrD / 4) * (1 - R₁ x)) * (δRtilde x) ^ 2 *
            ((snrD / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
              (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) := by
  dsimp only
  let R₁ : ℝ → ℝ := sincSqACF 1
  let R₂ : ℝ → ℝ := sincSqACF (1 / 2)
  let δRtilde : ℝ → ℝ := R₂ - R₁
  have hR₁_mem : R₁ ∈ continuousFeasibleSet (1 / 2) 1 :=
    sincSqACF_mem_continuousFeasibleSet one_pos (1 / 2)
  have hR₂_mem : R₂ ∈ continuousFeasibleSet (1 / 2) 1 :=
    sincSqACF_mem_continuousFeasibleSet_of_le (by norm_num) (by norm_num) (1 / 2)
  have hR₁_lt : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), R₁ x < 1 := fun _ hx ↦ witness_R1_lt_one hx
  have hdom : ∃ M : ℝ, ∀ x ∈ Ioc (0 : ℝ) (1 / 2), |δRtilde x| ≤ M * (1 - R₁ x) :=
    ⟨2, fun _ hx ↦ witness_diff_margin hx⟩
  have hderiv : HasDerivAt (fun t : ℝ ↦ zzbFirstVariation 2 (1 / 2) (R₁ + t • δRtilde) δRtilde)
      (zzbSecondVariation 2 (1 / 2) R₁ δRtilde) 0 :=
    hasDerivAt_zzbFirstVariation_line zero_lt_two (continuous_sincSqACF 1)
      ((continuous_sincSqACF (1 / 2)).sub (continuous_sincSqACF 1)) hR₁_lt hdom
  let h : ℝ → ℝ := fun x ↦
    Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) * (δRtilde x) ^ 2 *
      (((2 : ℝ) / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)))
  have hh_pos : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), 0 < h x := by
    intro x hx
    have hu : 0 < 1 - R₁ x := sub_pos.mpr (hR₁_lt x hx)
    have hδ : 0 < δRtilde x := witness_diff_pos hx
    dsimp [h]
    positivity
  have hh_cont : ContinuousOn h (Ioc (0 : ℝ) (1 / 2)) := by
    have h1r_cont : Continuous fun x : ℝ ↦ 1 - R₁ x :=
      continuous_const.sub (continuous_sincSqACF 1)
    have hexp_cont : Continuous fun x : ℝ ↦ Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) :=
      Real.continuous_exp.comp (continuous_const.mul h1r_cont)
    have hδ_sq_cont : Continuous fun x : ℝ ↦ (δRtilde x) ^ 2 :=
      ((continuous_sincSqACF (1 / 2)).sub (continuous_sincSqACF 1)).pow 2
    have hrpow1 : ContinuousOn (fun x : ℝ ↦ (1 - R₁ x) ^ (1 / 2 : ℝ)) (Ioc 0 (1 / 2)) :=
      fun x hx ↦ ((h1r_cont.continuousAt.rpow_const
        (Or.inl (sub_pos.mpr (hR₁_lt x hx)).ne')).continuousWithinAt)
    have hrpow2 : ContinuousOn (fun x : ℝ ↦ (1 - R₁ x) ^ (-(3 / 2 : ℝ))) (Ioc 0 (1 / 2)) :=
      fun x hx ↦ ((h1r_cont.continuousAt.rpow_const
        (Or.inl (sub_pos.mpr (hR₁_lt x hx)).ne')).continuousWithinAt)
    exact (hexp_cont.continuousOn.mul hδ_sq_cont.continuousOn).mul
      ((continuousOn_const.mul hrpow1).add (continuousOn_const.mul hrpow2))
  have hh_bound : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), ‖h x‖ ≤ 4 := by
    intro x hx
    have hu : 0 < 1 - R₁ x := sub_pos.mpr (hR₁_lt x hx)
    have hu1 : 1 - R₁ x ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hδ_le : δRtilde x ≤ 2 * (1 - R₁ x) := (le_abs_self _).trans (witness_diff_margin hx)
    have hδ_sq : (δRtilde x) ^ 2 ≤ 4 * (1 - R₁ x) ^ 2 := by
      nlinarith [(witness_diff_pos hx)]
    have hhalf_le : (1 - R₁ x) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hu.le hu1 (by norm_num)
    have hsq_le : (1 - R₁ x) ^ 2 ≤ 1 := by nlinarith
    have hprod_eq : (1 - R₁ x) ^ 2 * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) = (1 - R₁ x) ^ (1 / 2 : ℝ) := by
      rw [show (1 - R₁ x) ^ 2 = (1 - R₁ x) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hu]
      norm_num
    rw [Real.norm_eq_abs, abs_of_pos (hh_pos x hx)]
    calc h x
        ≤ 1 * (4 * (1 - R₁ x) ^ 2) *
            (((2 : ℝ) / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
              (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) := by
          refine mul_le_mul
            (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) hδ_sq (sq_nonneg _) zero_le_one)
            le_rfl (by positivity) (by positivity)
      _ = 2 * (1 - R₁ x) ^ 2 * (1 - R₁ x) ^ (1 / 2 : ℝ) +
            2 * ((1 - R₁ x) ^ 2 * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) := by ring
      _ = 2 * (1 - R₁ x) ^ 2 * (1 - R₁ x) ^ (1 / 2 : ℝ) + 2 * (1 - R₁ x) ^ (1 / 2 : ℝ) := by
          rw [hprod_eq]
      _ ≤ 2 * 1 * 1 + 2 * 1 := by nlinarith [sq_nonneg (1 - R₁ x)]
      _ = 4 := by norm_num
  have hh_int : IntegrableOn h (Ioc (0 : ℝ) (1 / 2)) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hh_cont.aestronglyMeasurable measurableSet_Ioc) 4 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hh_bound x hx
  have hh_int_pos : 0 < ∫ x in Ioc (0 : ℝ) (1 / 2), h x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hh_int).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hh_pos x hx).le
    · have hsub : Ioc (0 : ℝ) (1 / 2) ⊆ Function.support h ∩ Ioc (0 : ℝ) (1 / 2) :=
        fun x hx ↦ ⟨(hh_pos x hx).ne', hx⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hzzb_int : IntegrableOn
      (fun x ↦ x * zzbScalarKernelSecondDeriv 2 (R₁ x) * (δRtilde x) ^ 2)
      (Ioc (0 : ℝ) (1 / 2)) := by
    have hcont : ContinuousOn
        (fun x ↦ x * zzbScalarKernelSecondDeriv 2 (R₁ x) * (δRtilde x) ^ 2)
        (Ioc (0 : ℝ) (1 / 2)) := by
      have heq : zzbScalarKernelSecondDeriv 2 = fun y : ℝ ↦
          (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) * Real.exp (-((2 : ℝ) / 4) * (1 - y)) *
            (((2 : ℝ) / 4) * (1 - y) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (1 - y) ^ (-(3 / 2 : ℝ))) :=
        funext (zzbScalarKernelSecondDeriv_def 2)
      have h1r_cont : Continuous fun x : ℝ ↦ 1 - R₁ x :=
        continuous_const.sub (continuous_sincSqACF 1)
      have hrpow1 : ContinuousOn (fun x : ℝ ↦ (1 - R₁ x) ^ (-(1 / 2 : ℝ))) (Ioc 0 (1 / 2)) :=
        fun x hx ↦ ((h1r_cont.continuousAt.rpow_const
          (Or.inl (sub_pos.mpr (hR₁_lt x hx)).ne')).continuousWithinAt)
      have hrpow2 : ContinuousOn (fun x : ℝ ↦ (1 - R₁ x) ^ (-(3 / 2 : ℝ))) (Ioc 0 (1 / 2)) :=
        fun x hx ↦ ((h1r_cont.continuousAt.rpow_const
          (Or.inl (sub_pos.mpr (hR₁_lt x hx)).ne')).continuousWithinAt)
      rw [heq]
      exact (continuousOn_id.mul ((continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul h1r_cont)).continuousOn).mul
        ((continuousOn_const.mul hrpow1).add (continuousOn_const.mul hrpow2)))).mul
        (((continuous_sincSqACF (1 / 2)).sub (continuous_sincSqACF 1)).pow 2).continuousOn
    have hpt : ∀ x ∈ Ioc (0 : ℝ) (1 / 2),
        x * zzbScalarKernelSecondDeriv 2 (R₁ x) * (δRtilde x) ^ 2 ≤
          (5 * Real.sqrt 2 / (32 * Real.sqrt Real.pi)) * h x := by
      intro x hx
      have hu : 0 < 1 - R₁ x := sub_pos.mpr (hR₁_lt x hx)
      have hquad : 4 * ((1 - R₁ x) + 1) ≤ 5 * ((1 - R₁ x) ^ 2 + 1) := by
        nlinarith [sq_nonneg (5 * (1 - R₁ x) - 2)]
      have hpow1 : (1 - R₁ x) ^ (-(1 / 2 : ℝ)) =
          (1 - R₁ x) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) := by
        rw [show (1 - R₁ x) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) =
          (1 - R₁ x) ^ (1 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hu]
        norm_num
      have hpow2 : (1 - R₁ x) ^ (1 / 2 : ℝ) =
          (1 - R₁ x) ^ 2 * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) := by
        rw [show (1 - R₁ x) ^ 2 = (1 - R₁ x) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hu]
        norm_num
      have hbracket : ((2 : ℝ) / 4) * (1 - R₁ x) ^ (-(1 / 2 : ℝ)) +
          (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) ≤
          (5 / 4 : ℝ) * (((2 : ℝ) / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
            (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) := by
        rw [hpow1, hpow2]
        have hfac1 : ((2 : ℝ) / 4) * ((1 - R₁ x) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) +
            (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) =
            ((1 / 2 : ℝ) * ((1 - R₁ x) + 1)) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) := by ring
        have hfac2 : (5 / 4 : ℝ) * (((2 : ℝ) / 4) * ((1 - R₁ x) ^ 2 *
              (1 - R₁ x) ^ (-(3 / 2 : ℝ))) +
            (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) =
            ((5 / 8 : ℝ) * ((1 - R₁ x) ^ 2 + 1)) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) := by ring
        rw [hfac1, hfac2]
        exact mul_le_mul_of_nonneg_right (by linarith [hquad]) (by positivity)
      have hder_le : zzbScalarKernelSecondDeriv 2 (R₁ x) * (δRtilde x) ^ 2 ≤
          (5 * Real.sqrt 2 / (16 * Real.sqrt Real.pi)) * h x := by
        rw [zzbScalarKernelSecondDeriv_def]
        calc (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) *
              Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) *
              (((2 : ℝ) / 4) * (1 - R₁ x) ^ (-(1 / 2 : ℝ)) +
                (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) * (δRtilde x) ^ 2
            ≤ (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) *
                Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) *
                ((5 / 4 : ℝ) * (((2 : ℝ) / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
                  (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)))) * (δRtilde x) ^ 2 := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hbracket (by positivity)) (sq_nonneg _)
          _ = (5 * Real.sqrt 2 / (16 * Real.sqrt Real.pi)) * h x := by simp only [h]; ring
      have hder_nn : 0 ≤ zzbScalarKernelSecondDeriv 2 (R₁ x) * (δRtilde x) ^ 2 :=
        mul_nonneg (zzbScalarKernelSecondDeriv_pos zero_lt_two (hR₁_lt x hx)).le (sq_nonneg _)
      calc x * zzbScalarKernelSecondDeriv 2 (R₁ x) * (δRtilde x) ^ 2
          = x * (zzbScalarKernelSecondDeriv 2 (R₁ x) * (δRtilde x) ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * ((5 * Real.sqrt 2 / (16 * Real.sqrt Real.pi)) * h x) :=
            mul_le_mul hx.2 hder_le hder_nn (by norm_num)
        _ = (5 * Real.sqrt 2 / (32 * Real.sqrt Real.pi)) * h x := by ring
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hcont.aestronglyMeasurable measurableSet_Ioc)
      ((5 * Real.sqrt 2 / (32 * Real.sqrt Real.pi)) * 4) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hnn : 0 ≤ x * zzbScalarKernelSecondDeriv 2 (R₁ x) * (δRtilde x) ^ 2 :=
      mul_nonneg (mul_nonneg hx.1.le (zzbScalarKernelSecondDeriv_pos zero_lt_two (hR₁_lt x hx)).le)
        (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hpt x hx).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self (h x)).trans (hh_bound x hx)) (by positivity))
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpref_eq : (1 * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) =
      1 / (4 * Real.sqrt Real.pi) := by
    rw [Real.sqrt_mul zero_le_two Real.pi]
    field_simp [hs2_ne, hpi_pos.ne']
  have hzzb_pos : 0 < zzbSecondVariation 2 (1 / 2) R₁ δRtilde :=
    zzbSecondVariation_pos zero_lt_two (continuous_sincSqACF 1)
      ((continuous_sincSqACF (1 / 2)).sub (continuous_sincSqACF 1)) hR₁_lt hdom
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩,
        (witness_diff_pos ⟨by norm_num, by norm_num⟩).ne'⟩
  have hne1 : zzbSecondVariation 2 (1 / 2) R₁ δRtilde ≠
      (1 * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) * ∫ x in Ioc (0 : ℝ) (1 / 2), h x := by
    have hmono : zzbSecondVariation 2 (1 / 2) R₁ δRtilde ≤
        (5 * Real.sqrt 2 / (32 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), h x := by
      rw [zzbSecondVariation_def, ← integral_const_mul]
      refine setIntegral_mono_on hzzb_int
        (hh_int.const_mul (5 * Real.sqrt 2 / (32 * Real.sqrt Real.pi)))
        measurableSet_Ioc fun x hx ↦ ?_
      have hu : 0 < 1 - R₁ x := sub_pos.mpr (hR₁_lt x hx)
      have hquad : 4 * ((1 - R₁ x) + 1) ≤ 5 * ((1 - R₁ x) ^ 2 + 1) := by
        nlinarith [sq_nonneg (5 * (1 - R₁ x) - 2)]
      have hpow1 : (1 - R₁ x) ^ (-(1 / 2 : ℝ)) =
          (1 - R₁ x) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) := by
        rw [show (1 - R₁ x) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) =
          (1 - R₁ x) ^ (1 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hu]
        norm_num
      have hpow2 : (1 - R₁ x) ^ (1 / 2 : ℝ) =
          (1 - R₁ x) ^ 2 * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) := by
        rw [show (1 - R₁ x) ^ 2 = (1 - R₁ x) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hu]
        norm_num
      have hbracket : ((2 : ℝ) / 4) * (1 - R₁ x) ^ (-(1 / 2 : ℝ)) +
          (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) ≤
          (5 / 4 : ℝ) * (((2 : ℝ) / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
            (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) := by
        rw [hpow1, hpow2]
        have hfac1 : ((2 : ℝ) / 4) * ((1 - R₁ x) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) +
            (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) =
            ((1 / 2 : ℝ) * ((1 - R₁ x) + 1)) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) := by ring
        have hfac2 : (5 / 4 : ℝ) * (((2 : ℝ) / 4) * ((1 - R₁ x) ^ 2 *
              (1 - R₁ x) ^ (-(3 / 2 : ℝ))) +
            (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) =
            ((5 / 8 : ℝ) * ((1 - R₁ x) ^ 2 + 1)) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) := by ring
        rw [hfac1, hfac2]
        exact mul_le_mul_of_nonneg_right (by linarith [hquad]) (by positivity)
      rw [zzbScalarKernelSecondDeriv_def]
      calc x * ((Real.sqrt 2 / (4 * Real.sqrt Real.pi)) *
              Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) *
              (((2 : ℝ) / 4) * (1 - R₁ x) ^ (-(1 / 2 : ℝ)) +
                (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)))) * (δRtilde x) ^ 2
          ≤ (1 / 2 : ℝ) * ((Real.sqrt 2 / (4 * Real.sqrt Real.pi)) *
              Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) *
              ((5 / 4 : ℝ) * (((2 : ℝ) / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
                (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))))) * (δRtilde x) ^ 2 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hx.2 (mul_le_mul_of_nonneg_left hbracket (by positivity))
                (by positivity) (by norm_num)) (sq_nonneg _)
        _ = (5 * Real.sqrt 2 / (32 * Real.sqrt Real.pi)) * h x := by simp only [h]; ring
    have h5s2_lt : 5 * Real.sqrt 2 < 8 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hstrict : (5 * Real.sqrt 2 / (32 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), h x <
        (1 / (4 * Real.sqrt Real.pi)) * ∫ x in Ioc (0 : ℝ) (1 / 2), h x := by
      rw [show (1 / (4 * Real.sqrt Real.pi)) = 8 / (32 * Real.sqrt Real.pi) by ring]
      exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right h5s2_lt (by positivity)) hh_int_pos
    rw [hpref_eq]
    exact (lt_of_le_of_lt hmono hstrict).ne
  have hne_exists : ∃ x₀ ∈ Ioc (0 : ℝ) (1 / 2),
      zzbSecondVariation 2 (1 / 2) R₁ δRtilde ≠
        (x₀ * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) * ∫ x in Ioc (0 : ℝ) (1 / 2), h x := by
    by_cases heq : zzbSecondVariation 2 (1 / 2) R₁ δRtilde =
        ((1 / 4 : ℝ) * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) *
          ∫ x in Ioc (0 : ℝ) (1 / 2), h x
    · refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
      intro heq2
      let C := (Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) *
        ∫ x in Ioc (0 : ℝ) (1 / 2), h x
      have hC : 0 < C := by positivity
      have hgt : ((1 / 4 : ℝ) * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) *
            ∫ x in Ioc (0 : ℝ) (1 / 2), h x <
          ((1 / 2 : ℝ) * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) *
            ∫ x in Ioc (0 : ℝ) (1 / 2), h x := by
        rw [show ((1 / 4 : ℝ) * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) *
              ∫ x in Ioc (0 : ℝ) (1 / 2), h x = (1 / 4 : ℝ) * C by dsimp [C]; ring,
            show ((1 / 2 : ℝ) * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) *
              ∫ x in Ioc (0 : ℝ) (1 / 2), h x = (1 / 2 : ℝ) * C by dsimp [C]; ring]
        linarith
      exact hgt.ne (heq.symm.trans heq2)
    · exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, heq⟩
  have hne_inside : zzbSecondVariation 2 (1 / 2) R₁ δRtilde ≠
      ∫ x in Ioc (0 : ℝ) (1 / 2), (x * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) * h x := by
    let ψ_in : ℝ → ℝ := fun x ↦ (x * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) * h x
    have hψ_int : IntegrableOn ψ_in (Ioc (0 : ℝ) (1 / 2)) := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (((continuousOn_id.mul continuousOn_const).div_const _).mul hh_cont |>.aestronglyMeasurable
          measurableSet_Ioc)
        ((1 / (4 * Real.sqrt Real.pi)) * 4) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hcoef : x * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi)) =
          x * (1 / (4 * Real.sqrt Real.pi)) := by
        rw [Real.sqrt_mul zero_le_two Real.pi]
        field_simp [hs2_ne, hpi_pos.ne']
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        dsimp [ψ_in]; exact mul_nonneg (by positivity [hx.1.le]) (hh_pos x hx).le)]
      calc ψ_in x = x * (1 / (4 * Real.sqrt Real.pi)) * h x := by dsimp [ψ_in]; rw [hcoef]
        _ ≤ (1 / 2 : ℝ) * (1 / (4 * Real.sqrt Real.pi)) * 4 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hx.2 (by positivity))
            ((le_abs_self _).trans (hh_bound x hx)) (hh_pos x hx).le (by positivity)
        _ ≤ (1 / (4 * Real.sqrt Real.pi)) * 4 := by
          nlinarith [show 0 ≤ (1 / (4 * Real.sqrt Real.pi)) from by positivity]
    have hmono : ∫ x in Ioc (0 : ℝ) (1 / 2), ψ_in x ≤
        (1 / Real.sqrt 2) * zzbSecondVariation 2 (1 / 2) R₁ δRtilde := by
      rw [zzbSecondVariation_def, ← integral_const_mul]
      refine setIntegral_mono_on hψ_int (hzzb_int.const_mul (1 / Real.sqrt 2))
        measurableSet_Ioc fun x hx ↦ ?_
      have hu : 0 < 1 - R₁ x := sub_pos.mpr (hR₁_lt x hx)
      have hu1 : 1 - R₁ x ≤ 1 := sub_le_self _ (sq_nonneg _)
      have hrpow_le : (1 - R₁ x) ^ (1 / 2 : ℝ) ≤ (1 - R₁ x) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num)
      have hcoef : x * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi)) =
          (1 / Real.sqrt 2) * x * (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) := by
        rw [Real.sqrt_mul zero_le_two Real.pi]
        field_simp [hs2_ne, hpi_pos.ne']
      dsimp [ψ_in]
      rw [hcoef, zzbScalarKernelSecondDeriv_def]
      have hsum_le : ((2 : ℝ) / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
          (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) ≤
          ((2 : ℝ) / 4) * (1 - R₁ x) ^ (-(1 / 2 : ℝ)) +
            (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hrpow_le (by norm_num : (0 : ℝ) ≤ 2 / 4)) le_rfl
      have hexp_sq_nn : 0 ≤ Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) * (δRtilde x) ^ 2 := by
        positivity
      have hscale_nn : 0 ≤ (1 / Real.sqrt 2) * x * (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) :=
        mul_nonneg (mul_nonneg (by positivity) hx.1.le) (by positivity)
      calc (1 / Real.sqrt 2) * x * (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) * h x
          ≤ (1 / Real.sqrt 2) * x * (Real.sqrt 2 / (4 * Real.sqrt Real.pi)) *
              (Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) * (δRtilde x) ^ 2 *
                (((2 : ℝ) / 4) * (1 - R₁ x) ^ (-(1 / 2 : ℝ)) +
                  (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_le hexp_sq_nn) hscale_nn
        _ = (1 / Real.sqrt 2) * (x * ((Real.sqrt 2 / (4 * Real.sqrt Real.pi)) *
              Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) *
              (((2 : ℝ) / 4) * (1 - R₁ x) ^ (-(1 / 2 : ℝ)) +
                (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ)))) * (δRtilde x) ^ 2) := by ring
    have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hlt_one : 1 / Real.sqrt 2 < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr hs2_gt
    have hstrict : (1 / Real.sqrt 2) * zzbSecondVariation 2 (1 / 2) R₁ δRtilde <
        zzbSecondVariation 2 (1 / 2) R₁ δRtilde := by
      simpa using mul_lt_mul_of_pos_right hlt_one hzzb_pos
    exact (lt_of_le_of_lt hmono hstrict).ne'
  have hrhs_inside :
      (∫ x in Ioc (0 : ℝ) (1 / 2), (x * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) * h x) =
      ∫ x in Ioc (0 : ℝ) (1 / 2),
        (x * Real.sqrt 2 / (4 * Real.sqrt (2 * Real.pi))) *
          Real.exp (-((2 : ℝ) / 4) * (1 - R₁ x)) * (δRtilde x) ^ 2 *
            (((2 : ℝ) / 4) * (1 - R₁ x) ^ (1 / 2 : ℝ) +
              (1 / 2 : ℝ) * (1 - R₁ x) ^ (-(3 / 2 : ℝ))) :=
    setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by dsimp [h]; ring
  refine ⟨hR₁_mem, hR₂_mem, hR₁_lt, hdom, hderiv, hne1, hne_exists, ?_⟩
  rwa [← hrhs_inside]

end SourceErrata

end Papers.arxiv_2310_02963
