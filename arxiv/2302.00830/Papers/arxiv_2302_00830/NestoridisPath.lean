module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "A note on
   connectedness of Blaschke products", arXiv:2302.00830, https://arxiv.org/abs/2302.00830v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00830.Geometry

import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Analysis.CoronaCauchyBeltrami.StolzBlaschkeDivisor
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Nestoridis Inequality and Cayley Zero-Shift Path (`Lemma 3.1` & `Proposition 3.2`)

This module formalizes V. Nestoridis' Blaschke distance inequality (`Lemma 3.1`), the Cayley
convex-combination zero path $\alpha_n(t)$, and `Proposition 3.2` under standard Lean axioms for
Yue Xin and Bingzhe Hou, *"A note on connectedness of Blaschke products"*
(`arXiv:2302.00830v1`):

1. **Nestoridis' $H^\infty$ distance inequality for Blaschke products**:
   `norm_sub_normalizedBlaschkeFactor_le_nestoridis` and `norm_sub_blaschkeInner_le_nestoridis`
   (`Lemma 3.1`), proving
   $$\|K_1 - K_2\|_\infty \le \sum_{n=0}^\infty \left|\mathrm{arg}\frac{\alpha_n}{\beta_n}\right|
     + 2 \sum_{n=0}^\infty \left|\mathrm{arg}\frac{1 - \alpha_n}{1 - \beta_n}\right|
     + 2 \sup_{y \in \mathbb{R}}
         \sum_{n=0}^\infty \left|\mathrm{arg}\frac{\varphi(\alpha_n) - i y}
           {\varphi(\beta_n) - i y}\right|$$
   for Blaschke products $K_1 = B_{1, \alpha}$ and $K_2 = B_{1, \beta}$ with nonzero zeros.
2. **Cayley convex-combination zero path and Proposition 3.2**:
   `cayleyInterpAt`, `cayleyInterp`, `cayleyInterpSeq`, `IsFineZeroSeqAtOne`,
   `isBlaschkeSeq_cayleyInterp_of_isFineZeroSeqAtOne`, and `prop1_arg_zero_ratio_tsum_le`
   (`Proposition 3.2`), establishing the uniform tail Lipschitz bound
   $\sum_{k=0}^\infty \left|\mathrm{arg}\frac{\alpha_{k + N_1}(t)}{\alpha_{k + N_1}(t')}\right|
   \le K_1 |t' - t|$.

## Main declarations

- `Papers.arxiv_2302_00830.norm_sub_normalizedBlaschkeFactor_le_nestoridis`
- `Papers.arxiv_2302_00830.norm_sub_blaschkeInner_le_nestoridis`
- `Papers.arxiv_2302_00830.cayleyInterpAt`, `Papers.arxiv_2302_00830.cayleyInterp`
- `Papers.arxiv_2302_00830.cayleyInterpSeq`
- `Papers.arxiv_2302_00830.IsFineZeroSeqAtOne`
- `Papers.arxiv_2302_00830.prop1_arg_zero_ratio_tsum_le`

## Source correspondence

- Lemma 3.1 (`\label{Nest}`, p. 11, Lemma 1 of Nestoridis `\cite{Ne79}`):
  `norm_sub_normalizedBlaschkeFactor_le_nestoridis`, `norm_sub_blaschkeInner_le_nestoridis`.
- Cayley zero-shift path (`\eqref{path}`, p. 11): `cayleyInterpAt`, `cayleyInterp`,
  `cayleyInterpSeq`.
- Proposition 3.2 (`\label{prop1}`, pp. 11–13): `prop1_arg_zero_ratio_tsum_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00830

open Set Metric Filter MeasureTheory Topology
open scoped ComplexConjugate

/-! ### 1. Trigonometric, chord-argument, and Nestoridis Lemma 3.1 -/

/-- Chord–angle bound on the unit circle: for every $\theta \in \mathbb{R}$,
$\|e^{i\theta} - 1\| \le |\theta|$. -/
private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have hcos := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos
    nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq (θ / 2)]
  have hsin_le : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
    simpa [abs_div] using Real.abs_sin_le_abs (x := θ / 2)
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg θ), hsq]
  have hsq2 := pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
  rw [sq_abs] at hsq2
  nlinarith

/-- For any two nonzero complex numbers $u, v \neq 0$,
$\left\|\frac{u}{\|u\|} - \frac{v}{\|v\|}\right\| \le \left|\mathrm{arg}\frac{u}{v}\right|$. -/
private lemma norm_unit_sub_unit_le_abs_arg_div {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖u / (‖u‖ : ℂ) - v / (‖v‖ : ℂ)‖ ≤ |Complex.arg (u / v)| := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set w₁ : ℂ := u / (‖u‖ : ℂ)
  set w₂ : ℂ := v / (‖v‖ : ℂ)
  have hw₁_norm : ‖w₁‖ = 1 := by
    dsimp only [w₁]; rw [norm_div, Complex.norm_of_nonneg hu_pos.le, div_self hu_pos.ne']
  have hw₂_norm : ‖w₂‖ = 1 := by
    dsimp only [w₂]; rw [norm_div, Complex.norm_of_nonneg hv_pos.le, div_self hv_pos.ne']
  have hw₂_ne : w₂ ≠ 0 := norm_ne_zero_iff.mp (hw₂_norm.trans_ne one_ne_zero)
  have hratio_norm : ‖w₁ / w₂‖ = 1 := by rw [norm_div, hw₁_norm, hw₂_norm, div_one]
  have hexp : Complex.exp ((Complex.arg (w₁ / w₂) : ℂ) * Complex.I) = w₁ / w₂ := by
    have h := Complex.norm_mul_exp_arg_mul_I (w₁ / w₂)
    rwa [hratio_norm, Complex.ofReal_one, one_mul] at h
  have harg_eq : Complex.arg (w₁ / w₂) = Complex.arg (u / v) := by
    have hrew : w₁ / w₂ = (u / v) * ((‖v‖ / ‖u‖ : ℝ) : ℂ) := by
      dsimp only [w₁, w₂]; push_cast; field_simp [hu_pos.ne', hv_pos.ne']
    rw [hrew, Complex.arg_mul_real (div_pos hv_pos hu_pos)]
  have hdiff : w₁ - w₂ = w₂ * (Complex.exp ((Complex.arg (u / v) : ℂ) * Complex.I) - 1) := by
    rw [← harg_eq, hexp, mul_sub, mul_one, mul_div_cancel₀ _ hw₂_ne]
  rw [hdiff, norm_mul, hw₂_norm, one_mul]
  exact norm_exp_ofReal_mul_I_sub_one_le _

private lemma abs_arg_inv_eq (z : ℂ) : |Complex.arg z⁻¹| = |Complex.arg z| := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Complex.arg_inv]; split_ifs with hpi
    · rw [hpi]
    · rw [abs_neg]

private lemma abs_arg_div_symm (x y : ℂ) : |Complex.arg (x / y)| = |Complex.arg (y / x)| := by
  rw [← inv_div y x, abs_arg_inv_eq]

private lemma abs_arg_conj_eq (z : ℂ) : |Complex.arg (starRingEnd ℂ z)| = |Complex.arg z| := by
  rw [Complex.arg_conj]; split_ifs with hpi
  · rw [hpi]
  · rw [abs_neg]

/-- Subadditivity of the principal complex argument in modulus: for any nonzero $x, y \in
\mathbb{C}$, $|\mathrm{arg}(x y)| \le |\mathrm{arg}\,x| + |\mathrm{arg}\,y|$. -/
lemma abs_arg_mul_le {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    |Complex.arg (x * y)| ≤ |Complex.arg x| + |Complex.arg y| := by
  have hmem_x := Complex.arg_mem_Ioc x
  have hmem_y := Complex.arg_mem_Ioc y
  have hxy : Complex.arg (x * y) =
      toIocMod Real.two_pi_pos (-Real.pi) (Complex.arg x + Complex.arg y) := by
    rw [← Complex.arg_coe_angle_toReal_eq_arg, Complex.arg_mul_coe_angle hx hy,
      ← Real.Angle.coe_add, Real.Angle.toReal_coe]
  rw [hxy]
  set s := Complex.arg x + Complex.arg y
  have hs_lo : -2 * Real.pi < s := by linarith [hmem_x.1, hmem_y.1]
  have hs_hi : s ≤ 2 * Real.pi := by linarith [hmem_x.2, hmem_y.2]
  have htri : |s| ≤ |Complex.arg x| + |Complex.arg y| := abs_add_le _ _
  rcases le_or_gt s (-Real.pi) with hle | hgt
  · have hmod : toIocMod Real.two_pi_pos (-Real.pi) s = s + 2 * Real.pi := by
      rw [toIocMod_eq_iff Real.two_pi_pos]
      exact ⟨⟨by linarith, by linarith⟩, -1, by ring⟩
    rw [hmod]
    have habs_s : |s| = -s := abs_of_neg (hle.trans_lt (by linarith [Real.pi_pos]))
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · rcases le_or_gt s Real.pi with hle' | hgt'
    · have hmod : toIocMod Real.two_pi_pos (-Real.pi) s = s :=
        toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨hgt, by linarith⟩
      rw [hmod]
      exact htri
    · have hmod : toIocMod Real.two_pi_pos (-Real.pi) s = s - 2 * Real.pi := by
        rw [toIocMod_eq_iff Real.two_pi_pos]
        exact ⟨⟨by linarith, by linarith⟩, 1, by ring⟩
      rw [hmod]
      have habs_s : |s| = s := abs_of_pos (by linarith [Real.pi_pos])
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Jordan's inequality bound on $|\mathrm{arg}(u / v)|$ from the imaginary part of $u \overline{v}$
when $\mathrm{Re}(u \overline{v}) > 0$. -/
lemma abs_arg_div_le_pi_div_two_mul_abs_im_of_re_pos {u v : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hre : 0 < (u * starRingEnd ℂ v).re) :
    |Complex.arg (u / v)| ≤
      (Real.pi / 2) * (|(u * starRingEnd ℂ v).im| / (‖u‖ * ‖v‖)) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdiv_re : 0 < (u / v).re := by
    have heq : u / v = (u * starRingEnd ℂ v) * (((‖v‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, mul_assoc]
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hre (inv_pos.mpr (pow_pos hv_pos 2))
  have harg_lt : |Complex.arg (u / v)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hdiv_re)
  have hjordan : (2 / Real.pi) * |Complex.arg (u / v)| ≤ |Real.sin (Complex.arg (u / v))| := by
    have h1 := Real.mul_le_sin (abs_nonneg (Complex.arg (u / v))) harg_lt.le
    rcases le_or_gt 0 (Complex.arg (u / v)) with h0 | h0
    · rw [abs_of_nonneg h0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg h0] at h1 ⊢
      rw [Real.sin_neg] at h1
      exact h1.trans (neg_le_abs _)
  have hsin_eq : |Real.sin (Complex.arg (u / v))| =
      |(u * starRingEnd ℂ v).im| / (‖u‖ * ‖v‖) := by
    rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr (div_ne_zero hu hv))]
    have him : (u / v).im = (u * starRingEnd ℂ v).im / ‖v‖ ^ 2 := by
      have heq : u / v = (u * starRingEnd ℂ v) * (((‖v‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, mul_assoc]
      rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        div_eq_mul_inv]
    rw [him, abs_div, abs_of_pos (pow_pos hv_pos 2), norm_div]
    field_simp [hu_pos.ne', hv_pos.ne']
  rw [hsin_eq] at hjordan
  have hmul := mul_le_mul_of_nonneg_left hjordan (by positivity : 0 ≤ Real.pi / 2)
  rwa [← mul_assoc, div_mul_div_cancel₀ two_ne_zero, div_self Real.pi_ne_zero, one_mul] at hmul

/-- Jordan's inequality chord bound on $|\mathrm{arg}(u / v)|$: if $\|u - v\| < \|v\|$ and
$u \neq 0$, then $|\mathrm{arg}(u / v)| \le \frac{\pi}{2} \frac{\|u - v\|}{\|u\|}$. -/
lemma abs_arg_div_le_pi_div_two_mul_norm_sub {u v : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hclose : ‖u - v‖ < ‖v‖) :
    |Complex.arg (u / v)| ≤ (Real.pi / 2) * (‖u - v‖ / ‖u‖) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hre_pos : 0 < (u * starRingEnd ℂ v).re := by
    have hid : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * starRingEnd ℂ v).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hsq_lt : ‖u - v‖ ^ 2 < ‖v‖ ^ 2 := pow_lt_pow_left₀ hclose (norm_nonneg _) two_ne_zero
    nlinarith [sq_nonneg ‖u‖]
  have him_le : |(u * starRingEnd ℂ v).im| ≤ ‖u - v‖ * ‖v‖ := by
    have heq : (u * starRingEnd ℂ v).im = ((u - v) * starRingEnd ℂ v).im := by
      rw [sub_mul, Complex.mul_conj', Complex.sub_im, ← Complex.ofReal_pow, Complex.ofReal_im,
        sub_zero]
    rw [heq]
    exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  refine (abs_arg_div_le_pi_div_two_mul_abs_im_of_re_pos hu hv hre_pos).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |(u * starRingEnd ℂ v).im| / (‖u‖ * ‖v‖)
      ≤ (‖u - v‖ * ‖v‖) / (‖u‖ * ‖v‖) :=
        div_le_div_of_nonneg_right him_le (by positivity)
    _ = ‖u - v‖ / ‖u‖ := mul_div_mul_right _ _ hv_pos.ne'

/-- Single-factor Nestoridis boundary estimate: for $a, b \in B(0, 1) \setminus \{0\}$ and any
boundary point $\zeta \in \partial\mathbb{D}$ ($\|\zeta\| = 1$, $\zeta \neq 1$),
$$\|b_a(\zeta) - b_b(\zeta)\| \le \left|\mathrm{arg}\frac{a}{b}\right|
  + 2 \left|\mathrm{arg}\frac{1 - a}{1 - b}\right|
  + 2 \left|\mathrm{arg}\frac{\varphi(a) - \varphi(\zeta)}{\varphi(b) - \varphi(\zeta)}\right|.$$ -/
theorem norm_sub_normalizedBlaschkeFactor_le_nestoridis {a b ζ : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hζ : ‖ζ‖ = 1) (hζ1 : ζ ≠ 1) :
    ‖Complex.normalizedBlaschkeFactor a ζ - Complex.normalizedBlaschkeFactor b ζ‖ ≤
      |Complex.arg (a / b)| + 2 * |Complex.arg ((1 - a) / (1 - b))| +
        2 * |Complex.arg ((cayley a - cayley ζ) / (cayley b - cayley ζ))| := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hb_lt : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have ha1 : 1 - a ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one ha
  have hb1 : 1 - b ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hb
  have hζ1' : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have haζ : a - ζ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [h, hζ] at ha_lt; exact lt_irrefl 1 ha_lt
  have hbζ : b - ζ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [h, hζ] at hb_lt; exact lt_irrefl 1 hb_lt
  have hmob_sq : ∀ {c : ℂ}, c ∈ ball (0 : ℂ) 1 → c - ζ ≠ 0 →
      (c - ζ) / (1 - starRingEnd ℂ c * ζ) =
        -(starRingEnd ℂ ζ) * ((c - ζ) / (‖c - ζ‖ : ℂ)) ^ 2 := by
    intro c hc hcζ
    have hc_pos : 0 < ‖c - ζ‖ := norm_pos_iff.mpr hcζ
    have hc_ne : (‖c - ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have hden_ne := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζ.le
      (mem_ball_zero_iff.mp hc)
    have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by
      rw [Complex.mul_conj', hζ, Complex.ofReal_one, one_pow]
    have h1 : 1 - starRingEnd ℂ c * ζ = -ζ * starRingEnd ℂ (c - ζ) := by
      rw [map_sub]; linear_combination -hζ_conj
    have h2 : (c - ζ) * starRingEnd ℂ (c - ζ) = (‖c - ζ‖ : ℂ) ^ 2 := Complex.mul_conj' (c - ζ)
    rw [div_pow, div_eq_iff hden_ne]
    calc c - ζ = 1 * (c - ζ) * ((‖c - ζ‖ : ℂ) ^ 2 / (‖c - ζ‖ : ℂ) ^ 2) := by
          rw [div_self (pow_ne_zero 2 hc_ne), mul_one, one_mul]
      _ = (ζ * starRingEnd ℂ ζ) * (c - ζ) *
            (((c - ζ) * starRingEnd ℂ (c - ζ)) / (‖c - ζ‖ : ℂ) ^ 2) := by rw [hζ_conj, h2]
      _ = -(starRingEnd ℂ ζ) * ((c - ζ) ^ 2 / (‖c - ζ‖ : ℂ) ^ 2) *
            (-ζ * starRingEnd ℂ (c - ζ)) := by ring
      _ = -(starRingEnd ℂ ζ) * ((c - ζ) ^ 2 / (‖c - ζ‖ : ℂ) ^ 2) *
            (1 - starRingEnd ℂ c * ζ) := by rw [h1]
  have hnbf_eq : ∀ {c : ℂ}, c ∈ ball (0 : ℂ) 1 → c ≠ 0 → c - ζ ≠ 0 →
      Complex.normalizedBlaschkeFactor c ζ =
        -(starRingEnd ℂ ζ) * (starRingEnd ℂ c / (‖c‖ : ℂ)) * ((c - ζ) / (‖c - ζ‖ : ℂ)) ^ 2 := by
    intro c hc hc0 hcζ
    rw [normalizedBlaschkeFactor_eq_div_norm hc0, div_norm_eq_conj_div_norm hc0, hmob_sq hc hcζ]
    ring
  rw [hnbf_eq ha ha0 haζ, hnbf_eq hb hb0 hbζ]
  set ua : ℂ := starRingEnd ℂ a / (‖a‖ : ℂ)
  set ub : ℂ := starRingEnd ℂ b / (‖b‖ : ℂ)
  set va : ℂ := (a - ζ) / (‖a - ζ‖ : ℂ)
  set vb : ℂ := (b - ζ) / (‖b - ζ‖ : ℂ)
  have hub_norm : ‖ub‖ = 1 := by
    dsimp only [ub]; rw [norm_div, Complex.norm_conj,
      Complex.norm_of_nonneg (norm_nonneg b), div_self (norm_pos_iff.mpr hb0).ne']
  have hva_norm : ‖va‖ = 1 := by
    dsimp only [va]; rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_pos_iff.mpr haζ).ne']
  have hvb_norm : ‖vb‖ = 1 := by
    dsimp only [vb]; rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_pos_iff.mpr hbζ).ne']
  have hsplit : -(starRingEnd ℂ ζ) * ua * va ^ 2 - -(starRingEnd ℂ ζ) * ub * vb ^ 2 =
      -(starRingEnd ℂ ζ) * ((ua - ub) * va ^ 2 + ub * (va + vb) * (va - vb)) := by ring
  rw [hsplit, norm_mul, norm_neg, Complex.norm_conj, hζ, one_mul]
  have htri1 : ‖(ua - ub) * va ^ 2 + ub * (va + vb) * (va - vb)‖ ≤
      ‖ua - ub‖ + 2 * ‖va - vb‖ := by
    have h1 := norm_add_le ((ua - ub) * va ^ 2) (ub * (va + vb) * (va - vb))
    rw [norm_mul, norm_pow, hva_norm, one_pow, mul_one, norm_mul, norm_mul, hub_norm, one_mul] at h1
    have h2 : ‖va + vb‖ ≤ 2 := (norm_add_le _ _).trans_eq (by rw [hva_norm, hvb_norm]; norm_num)
    nlinarith [norm_nonneg (va - vb)]
  have h_ua_ub : ‖ua - ub‖ ≤ |Complex.arg (a / b)| := by
    have heq : ua - ub =
        starRingEnd ℂ a / (‖starRingEnd ℂ a‖ : ℂ) -
          starRingEnd ℂ b / (‖starRingEnd ℂ b‖ : ℂ) := by
      dsimp only [ua, ub]; rw [Complex.norm_conj, Complex.norm_conj]
    rw [heq]
    refine (norm_unit_sub_unit_le_abs_arg_div (map_ne_zero_iff _ (RingHom.injective _) |>.mpr ha0)
      (map_ne_zero_iff _ (RingHom.injective _) |>.mpr hb0)).trans_eq ?_
    rw [← map_div₀, abs_arg_conj_eq]
  have h_va_vb : ‖va - vb‖ ≤ |Complex.arg ((1 - a) / (1 - b))| +
      |Complex.arg ((cayley a - cayley ζ) / (cayley b - cayley ζ))| := by
    have h1 := norm_unit_sub_unit_le_abs_arg_div haζ hbζ
    have hcay_diff : ∀ {c : ℂ}, 1 - c ≠ 0 →
        cayley c - cayley ζ = 2 * (c - ζ) / ((1 - c) * (1 - ζ)) := fun {c} hc1 ↦ by
      rw [cayley_apply, cayley_apply]
      field_simp [hc1, hζ1']; ring
    have hcay_a_ne : cayley a - cayley ζ ≠ 0 := by
      rw [hcay_diff ha1]
      exact div_ne_zero (mul_ne_zero two_ne_zero haζ) (mul_ne_zero ha1 hζ1')
    have hcay_b_ne : cayley b - cayley ζ ≠ 0 := by
      rw [hcay_diff hb1]
      exact div_ne_zero (mul_ne_zero two_ne_zero hbζ) (mul_ne_zero hb1 hζ1')
    have hquot : (a - ζ) / (b - ζ) =
        ((1 - a) / (1 - b)) * ((cayley a - cayley ζ) / (cayley b - cayley ζ)) := by
      rw [hcay_diff ha1, hcay_diff hb1]
      field_simp [ha1, hb1, hζ1', hbζ]
    rw [hquot] at h1
    exact h1.trans (abs_arg_mul_le (div_ne_zero ha1 hb1) (div_ne_zero hcay_a_ne hcay_b_ne))
  linarith

/-- Poisson integral representation of any bounded holomorphic function $f \in
H^\infty_b(B(0, 1))$ in terms of `Complex.radialBoundaryValue`. -/
private lemma bcfZeroExtend_eq_poissonIntegral_radialBoundaryValue
    (f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.bcfZeroExtend f.1 w =
      ∫ s : UnitAddCircle,
        poissonKernel 0 w (AddCircle.toCircle s : ℂ) • Complex.radialBoundaryValue f s := by
  have hf_diff : DifferentiableOn ℂ (Complex.bcfZeroExtend f.1) (ball (0 : ℂ) 1) :=
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend f).differentiableOn
  have hf_cont : ContinuousOn (Complex.bcfZeroExtend f.1) (ball (0 : ℂ) 1) :=
    hf_diff.continuousOn
  have hw_lt1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set MK : ℝ := 4 / (1 - ‖w‖) ^ 2
  have hMK_pos : 0 < MK := by positivity
  let rad : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrad_tend1 : Tendsto rad atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hrad_tend : Tendsto rad atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrad_tend1
      (Eventually.of_forall fun n ↦ sub_lt_self 1 (by positivity))
  have hrad_gt_w : ∀ᶠ n : ℕ in atTop, ‖w‖ < rad n ∧ (1 + ‖w‖) / 2 ≤ rad n :=
    (hrad_tend1.eventually (lt_mem_nhds hw_lt1)).and
      ((hrad_tend1.eventually (lt_mem_nhds (by linarith : (1 + ‖w‖) / 2 < 1))).mono
        fun _ h ↦ h.le)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hrad_gt_w
  have hpois_n : ∀ n : ℕ, Complex.bcfZeroExtend f.1 w =
      ∫ s : UnitAddCircle,
        poissonKernel 0 w ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)) •
          Complex.bcfZeroExtend f.1 ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)) := by
    intro n
    set r := rad (n + N₀)
    have hr_gt : ‖w‖ < r := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hr_lt1 : r < 1 := sub_lt_self 1 (by positivity)
    have hr_pos : 0 < r := (norm_nonneg w).trans_lt hr_gt
    have hr_c_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let g : ℂ → ℂ := fun z ↦ Complex.bcfZeroExtend f.1 ((r : ℂ) * z)
    have hR_gt1 : 1 < 1 / r := (one_lt_div hr_pos).mpr hr_lt1
    have hg_diff : DifferentiableOn ℂ g (ball 0 (1 / r)) := by
      refine hf_diff.comp ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le]
      have hm := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr_pos
      rwa [mul_one_div_cancel hr_pos.ne'] at hm
    have hw_div : w / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hr_pos.le]
      exact (div_lt_one hr_pos).mpr hr_gt
    have h1 := Complex.holomorphic_eq_circleAverage_poissonKernel_smul hR_gt1 hg_diff hw_div
    have hgw : g (w / (r : ℂ)) = Complex.bcfZeroExtend f.1 w := by
      dsimp only [g]; rw [mul_div_cancel₀ _ hr_c_ne]
    rw [← hgw, h1]
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol]
    have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun z : ℂ ↦ poissonKernel 0 (w / (r : ℂ)) z • g z) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at hhaar
    rw [← hhaar]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    have hP_scale : poissonKernel 0 (w / (r : ℂ)) (AddCircle.toCircle s : ℂ) =
        poissonKernel 0 w ((r : ℂ) * (AddCircle.toCircle s : ℂ)) := by
      rw [poissonKernel_def, poissonKernel_def, sub_zero, sub_zero, sub_zero, sub_zero,
        Circle.norm_coe, one_pow, norm_div, Complex.norm_of_nonneg hr_pos.le,
        norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr_pos.le,
        show (AddCircle.toCircle s : ℂ) - w / (r : ℂ) =
          ((r : ℂ) * (AddCircle.toCircle s : ℂ) - w) / (r : ℂ) by field_simp [hr_c_ne],
        norm_div, Complex.norm_of_nonneg hr_pos.le]
      field_simp [hr_pos.ne']
    dsimp only [g]
    rw [hP_scale]
  let F_seq : ℕ → UnitAddCircle → ℂ := fun n s ↦
    poissonKernel 0 w ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)) •
      Complex.bcfZeroExtend f.1 ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ))
  let F_lim : UnitAddCircle → ℂ := fun s ↦
    poissonKernel 0 w (AddCircle.toCircle s : ℂ) • Complex.radialBoundaryValue f s
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F_seq n) volume := fun n ↦ by
    have hr_gt : ‖w‖ < rad (n + N₀) := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    have hr_lt1 : rad (n + N₀) < 1 := sub_lt_self 1 (by positivity)
    have hr_pos : 0 < rad (n + N₀) := (norm_nonneg w).trans_lt hr_gt
    have hc_emb : Continuous (fun s : UnitAddCircle ↦
        (rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)) :=
      continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)
    have hcK : Continuous (fun s : UnitAddCircle ↦
        poissonKernel 0 w ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ))) :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := w)
        (s := sphere (0 : ℂ) (rad (n + N₀))) fun h ↦
          hr_gt.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous hc_emb fun s ↦ by
        rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg hr_pos.le]
    have hcf : Continuous (fun s : UnitAddCircle ↦
        Complex.bcfZeroExtend f.1 ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ))) :=
      hf_cont.comp_continuous hc_emb fun s ↦ by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg hr_pos.le]
        exact hr_lt1
    exact (hcK.smul hcf).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ s : UnitAddCircle ∂volume, ‖F_seq n s‖ ≤ MK * ‖f‖ := fun n ↦
    Eventually.of_forall fun s ↦ by
      obtain ⟨hr_gt, hr_mid⟩ := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
      have hr_lt1 : rad (n + N₀) < 1 := sub_lt_self 1 (by positivity)
      have hr_pos : 0 < rad (n + N₀) := (norm_nonneg w).trans_lt hr_gt
      set ζ := (rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)
      have hζ_norm : ‖ζ‖ = rad (n + N₀) := by
        dsimp only [ζ]; rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr_pos.le]
      have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ_norm]; exact hr_lt1
      have hK_nn : 0 ≤ poissonKernel 0 w ζ :=
        TauCeti.poissonKernel_nonneg (by simp [hζ_norm, hr_gt.le])
      have hK_le : poissonKernel 0 w ζ ≤ MK := by
        rw [poissonKernel_def, sub_zero, sub_zero, hζ_norm]
        have hden_ge : (1 - ‖w‖) / 2 ≤ ‖ζ - w‖ := by
          have htri := norm_sub_norm_le ζ w; rw [hζ_norm] at htri; linarith
        have hden_sq : ((1 - ‖w‖) / 2) ^ 2 ≤ ‖ζ - w‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) hden_ge 2
        have hnum_le : rad (n + N₀) ^ 2 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        calc (rad (n + N₀) ^ 2 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2
            ≤ 1 / ((1 - ‖w‖) / 2) ^ 2 := div_le_div₀ zero_le_one hnum_le (by positivity) hden_sq
          _ = MK := by dsimp only [MK]; field_simp [(sub_pos.mpr hw_lt1).ne']; ring
      have hf_le : ‖Complex.bcfZeroExtend f.1 ζ‖ ≤ ‖f‖ := by
        rw [Complex.bcfZeroExtend_of_mem f.1 hζ_ball]
        exact BoundedContinuousFunction.norm_coe_le_norm f.1 ⟨ζ, hζ_ball⟩
      dsimp only [F_seq]
      rw [norm_smul, Real.norm_of_nonneg hK_nn]
      exact mul_le_mul hK_le hf_le (norm_nonneg _) hMK_pos.le
  have hF_ae : ∀ᵐ s : UnitAddCircle ∂volume, Tendsto (fun n ↦ F_seq n s) atTop (𝓝 (F_lim s)) := by
    filter_upwards [Complex.fatouRadialLimitProperty f] with s ⟨L, hL⟩
    have hrad_sub : Tendsto (fun n : ℕ ↦ rad (n + N₀)) atTop (𝓝[<] 1) :=
      hrad_tend.comp (tendsto_add_atTop_nat N₀)
    have hK_lim : Tendsto (fun n : ℕ ↦
        poissonKernel 0 w ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)))
        atTop (𝓝 (poissonKernel 0 w (AddCircle.toCircle s : ℂ))) := by
      have hc : ContinuousAt (poissonKernel 0 w) (AddCircle.toCircle s : ℂ) := by
        have hne : (AddCircle.toCircle s : ℂ) ≠ w := fun h ↦ by
          have := Circle.norm_coe (AddCircle.toCircle s); rw [h] at this; linarith
        exact (TauCeti.continuousOn_poissonKernel (c := 0) (w := w)
          (s := ({w}ᶜ : Set ℂ)) fun h ↦ h rfl).continuousAt (isOpen_compl_singleton.mem_nhds hne)
      have hemb : Tendsto (fun n : ℕ ↦ (rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ))
          atTop (𝓝 (AddCircle.toCircle s : ℂ)) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp
          (hrad_tend1.comp (tendsto_add_atTop_nat N₀))).mul tendsto_const_nhds
      exact hc.tendsto.comp hemb
    have hf_lim : Tendsto (fun n : ℕ ↦
        Complex.bcfZeroExtend f.1 ((rad (n + N₀) : ℂ) * (AddCircle.toCircle s : ℂ)))
        atTop (𝓝 (Complex.radialBoundaryValue f s)) := by
      rw [hL.radialBoundaryValue_eq]
      exact (Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp hrad_sub
    exact hK_lim.smul hf_lim
  have hint := tendsto_integral_of_dominated_convergence (fun _ ↦ MK * ‖f‖)
    hF_meas (integrable_const _) hF_bound hF_ae
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ hpois_n n) hint

/-- Finite partial product of normalized Blaschke factors as an element of
`Complex.HInftyBanachAlg (ball (0 : ℂ) 1)` and its $L^1(\mathbb{T})$ approximation to the full
Blaschke product when all zeros are nonzero. -/
private lemma partial_blaschke_radial_L1_error {z : ℕ → ℂ}
    (hz : Complex.IsBlaschkeSeq z) (hz0 : ∀ n, z n ≠ 0) (N : ℕ) :
    ∃ KN : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ s : UnitAddCircle,
        Complex.radialBoundaryValue KN s =
          ∏ k ∈ Finset.range N,
            Complex.normalizedBlaschkeFactor (z k) (AddCircle.toCircle s : ℂ)) ∧
      ∫ s : UnitAddCircle,
          ‖Complex.radialBoundaryValue (Complex.blaschkeSeqHInfty 1 hz) s -
            Complex.radialBoundaryValue KN s‖ ≤
        Real.sqrt (2 * ∑' k : ℕ, (1 - ‖z (k + N)‖)) := by
  have hzN : Complex.IsBlaschkeSeq (fun k : ℕ ↦ z (k + N)) :=
    ⟨fun k ↦ hz.1 (k + N), (summable_nat_add_iff N).mpr hz.2⟩
  let RN : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.blaschkeSeqHInfty 1 hzN
  let uFac : ℕ → Circle := fun k ↦
    ⟨-(starRingEnd ℂ (z k) / (‖z k‖ : ℂ)), by
      simpa [Submonoid.unitSphere] using show ‖-(starRingEnd ℂ (z k) / (‖z k‖ : ℂ))‖ = 1 by
        rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg _),
          div_self (norm_pos_iff.mpr (hz0 k)).ne']⟩
  have huFac_prod : ∀ n : ℕ, ((∏ k ∈ Finset.range n, uFac k : Circle) : ℂ) =
      ∏ k ∈ Finset.range n, (uFac k : ℂ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, Circle.coe_mul, ih]
  let u' : Circle := ∏ k ∈ Finset.range N, uFac k
  let A : Multiset ℂ := (Finset.range N).val.map z
  have hA : ∀ a ∈ A, ‖a‖ < 1 := fun a ha ↦ by
    rcases Multiset.mem_map.mp ha with ⟨k, _, rfl⟩; exact mem_ball_zero_iff.mp (hz.1 k)
  let KN : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.finiteBlaschkeHInfty u' hA
  have hKN_formula : ∀ w : ℂ,
      Complex.blaschkeProduct u' A w =
        ∏ k ∈ Finset.range N, Complex.normalizedBlaschkeFactor (z k) w := fun w ↦ by
    rw [Complex.blaschkeProduct_def, Multiset.map_map, Function.comp_def]
    change (u' : ℂ) * (∏ k ∈ Finset.range N, Complex.blaschkeFactor (z k) w) = _
    rw [show (u' : ℂ) = ∏ k ∈ Finset.range N, (uFac k : ℂ) from huFac_prod N,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [normalizedBlaschkeFactor_eq_div_norm (hz0 k), div_norm_eq_conj_div_norm (hz0 k),
      Complex.blaschkeFactor_def]
    dsimp only [uFac]
    ring
  have hKN_rad : ∀ s : UnitAddCircle,
      Complex.radialBoundaryValue KN s =
        ∏ k ∈ Finset.range N,
          Complex.normalizedBlaschkeFactor (z k) (AddCircle.toCircle s : ℂ) := by
    intro s
    have hcont : ContinuousOn (Complex.blaschkeProduct u' A) (closedBall (0 : ℂ) 1) :=
      Complex.continuousOn_blaschkeProduct u' hA
    have hL : Complex.HasRadialBoundaryLimitAt KN s
        (Complex.blaschkeProduct u' A (AddCircle.toCircle s : ℂ)) := by
      rw [Complex.hasRadialBoundaryLimitAt_iff]
      have hlim_emb : Tendsto (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle s : ℂ))
          (𝓝[<] 1) (𝓝[closedBall (0 : ℂ) 1] (AddCircle.toCircle s : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (Complex.continuous_ofReal.tendsto 1 |>.mono_left nhdsWithin_le_nhds).mul
            tendsto_const_nhds
        · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
          rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_of_nonneg hr0.le]
          exact hr1.le
      refine (hcont _ (by rw [mem_closedBall_zero_iff, Circle.norm_coe])).tendsto.comp hlim_emb
        |>.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      have hball : (r : ℂ) * (AddCircle.toCircle s : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg hr0.le]
        exact hr1
      dsimp only [Function.comp_apply]
      rw [Complex.bcfZeroExtend_of_mem KN.1 hball]
      rfl
    rw [hL.radialBoundaryValue_eq, hKN_formula]
  have hfac : Complex.blaschkeSeqHInfty 1 hz = KN * RN := by
    apply Subtype.ext; ext w
    change Complex.blaschkeSeqMap 1 z w.1 =
      Complex.blaschkeProduct u' A w.1 * Complex.blaschkeSeqMap 1 (fun k ↦ z (k + N)) w.1
    rw [Complex.blaschkeSeqMap_def, Complex.blaschkeSeqMap_def, Circle.coe_one, one_mul, one_mul,
      hKN_formula]
    exact ((Complex.multipliable_normalizedBlaschkeFactor hzN w.2).prod_mul_tprod_nat_mul').symm
  refine ⟨KN, hKN_rad, ?_⟩
  let B₀ := Complex.blaschkeSeqHInfty 1 hz
  let g : UnitAddCircle → ℝ := fun s ↦
    ‖Complex.radialBoundaryValue B₀ s - Complex.radialBoundaryValue KN s‖
  have hg_int : Integrable g volume :=
    ((Complex.integrable_radialBoundaryValue B₀).sub
      (Complex.integrable_radialBoundaryValue KN)).norm
  have hRN_inner : Complex.IsInnerElement RN :=
    Complex.IsBlaschkeElement.isInnerElement (Or.inr ⟨1, _, hzN, rfl⟩)
  have hKN_inner : Complex.IsInnerElement KN := Complex.isInnerElement_finiteBlaschkeHInfty u' hA
  have hg_sq_ae : (fun s ↦ g s ^ 2) =ᵐ[volume]
      fun s ↦ 2 - 2 * Complex.reCLM (Complex.radialBoundaryValue RN s) := by
    filter_upwards [(Complex.isInnerElement_iff.mp hKN_inner).2,
      (Complex.isInnerElement_iff.mp hRN_inner).2] with s ⟨L₁, hL₁, hn₁⟩ ⟨L₂, hL₂, hn₂⟩
    have hmul := hL₁.mul hL₂
    rw [← hfac] at hmul
    dsimp only [g, B₀]
    rw [hmul.radialBoundaryValue_eq, hL₁.radialBoundaryValue_eq, hL₂.radialBoundaryValue_eq,
      show L₁ * L₂ - L₁ = L₁ * (L₂ - 1) by ring, norm_mul, hn₁, one_mul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change (L₂ - 1).re * (L₂ - 1).re + (L₂ - 1).im * (L₂ - 1).im = 2 - 2 * L₂.re
    have hL₂_sq : L₂.re ^ 2 + L₂.im ^ 2 = 1 := by
      have : ‖L₂‖ ^ 2 = 1 := by rw [hn₂, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
      linarith
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    nlinarith
  have hg2_int : Integrable (fun s ↦ g s ^ 2) volume := by
    refine Integrable.congr ?_ hg_sq_ae.symm
    exact (integrable_const 2).sub
      ((Complex.reCLM.integrable_comp (Complex.integrable_radialBoundaryValue RN)).const_mul 2)
  have hcs : (∫ s : UnitAddCircle, g s) ^ 2 ≤ ∫ s : UnitAddCircle, g s ^ 2 := by
    set μ_g : ℝ := ∫ s : UnitAddCircle, g s
    have hvar_nn : 0 ≤ ∫ s : UnitAddCircle, (g s - μ_g) ^ 2 :=
      integral_nonneg fun s ↦ sq_nonneg _
    have hexpand : (fun s : UnitAddCircle ↦ (g s - μ_g) ^ 2) =
        fun s ↦ g s ^ 2 - (2 * μ_g * g s - μ_g ^ 2) := by ext s; ring
    have hint_lin : Integrable (fun s : UnitAddCircle ↦ 2 * μ_g * g s - μ_g ^ 2) volume :=
      (hg_int.const_mul (2 * μ_g)).sub (integrable_const _)
    rw [hexpand, integral_sub hg2_int hint_lin,
      integral_sub (hg_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
    nlinarith
  have hint_g2 : ∫ s : UnitAddCircle, g s ^ 2 =
      2 - 2 * (RN.1 ⟨0, mem_ball_self zero_lt_one⟩).re := by
    rw [integral_congr_ae hg_sq_ae,
      integral_sub (integrable_const 2)
        ((Complex.reCLM.integrable_comp (Complex.integrable_radialBoundaryValue RN)).const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hRN0 := bcfZeroExtend_eq_poissonIntegral_radialBoundaryValue RN (mem_ball_self zero_lt_one)
    rw [Complex.bcfZeroExtend_of_mem RN.1 (mem_ball_self zero_lt_one)] at hRN0
    have hP0 : ∀ s : UnitAddCircle, poissonKernel 0 (0 : ℂ) (AddCircle.toCircle s : ℂ) = 1 :=
      fun _ ↦ by simp [poissonKernel_def, Circle.norm_coe]
    simp_rw [hP0, one_smul] at hRN0
    have hre_int := Complex.reCLM.integral_comp_comm (Complex.integrable_radialBoundaryValue RN)
    rw [hre_int, ← hRN0]
    rfl
  have hRN0_re : 1 - ∑' k : ℕ, (1 - ‖z (k + N)‖) ≤
      (RN.1 ⟨0, mem_ball_self zero_lt_one⟩).re := by
    have hnbf0 : ∀ k : ℕ, Complex.normalizedBlaschkeFactor (z (k + N)) 0 =
        (‖z (k + N)‖ : ℂ) := fun k ↦ by
      rw [normalizedBlaschkeFactor_eq_div_norm (hz0 (k + N)), sub_zero, mul_zero,
        sub_zero, div_one, div_mul_cancel₀ _ (hz0 (k + N))]
    have hm_real : Multipliable (fun k : ℕ ↦ ‖z (k + N)‖) := by
      have hm_ph := Complex.multipliable_pseudoHyperbolicExpr hzN (mem_ball_self zero_lt_one)
      simpa [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm] using hm_ph
    have hhp_coe : HasProd (fun k : ℕ ↦ (‖z (k + N)‖ : ℂ))
        ((∏' k : ℕ, ‖z (k + N)‖ : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.tendsto _).comp hm_real.hasProd |>.congr fun s ↦ by
        simp [Complex.ofReal_prod]
    have hRN0_eq : RN.1 ⟨0, mem_ball_self zero_lt_one⟩ = ((∏' k : ℕ, ‖z (k + N)‖ : ℝ) : ℂ) := by
      change (1 : Circle) * ∏' k : ℕ, Complex.normalizedBlaschkeFactor (z (k + N)) 0 = _
      rw [Circle.coe_one, one_mul]
      simp_rw [hnbf0]
      exact hhp_coe.tprod_eq
    rw [hRN0_eq, Complex.ofReal_re]
    refine ge_of_tendsto hm_real.hasProd (Eventually.of_forall fun s ↦ ?_)
    have hfin : ∀ t : Finset ℕ, 1 - ∑ k ∈ t, (1 - ‖z (k + N)‖) ≤ ∏ k ∈ t, ‖z (k + N)‖ := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hit ih =>
        rw [Finset.sum_insert hit, Finset.prod_insert hit]
        have hi0 : 0 ≤ ‖z (i + N)‖ := norm_nonneg _
        have hi1 : ‖z (i + N)‖ ≤ 1 := (mem_ball_zero_iff.mp (hzN.1 i)).le
        have hprod_le1 : ∏ k ∈ t, ‖z (k + N)‖ ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
            fun k _ ↦ (mem_ball_zero_iff.mp (hzN.1 k)).le
        nlinarith
    have hsum_le := hzN.2.sum_le_tsum s fun k _ ↦
      sub_nonneg.mpr (mem_ball_zero_iff.mp (hzN.1 k)).le
    linarith [hfin s]
  exact Real.le_sqrt_of_sq_le (by linarith [hcs, hint_g2, hRN0_re])

/-- Almost-everywhere circle-boundary form of Nestoridis' Blaschke distance inequality. -/
theorem norm_sub_blaschkeInner_le_of_ae_unitAddCircle {α β : ℕ → ℂ}
    (hα : Complex.IsBlaschkeSeq α) (hβ : Complex.IsBlaschkeSeq β)
    (hα0 : ∀ n, α n ≠ 0) (hβ0 : ∀ n, β n ≠ 0)
    (hsum1 : Summable (fun n ↦ |Complex.arg (α n / β n)|))
    (hsum2 : Summable (fun n ↦ |Complex.arg ((1 - α n) / (1 - β n))|))
    {M₃ : ℝ} (hM₃_nn : 0 ≤ M₃)
    (hbound3_ae : ∀ᵐ s : UnitAddCircle ∂volume, (AddCircle.toCircle s : ℂ) ≠ 1 →
      ∀ N : ℕ, (∑ k ∈ Finset.range N, |Complex.arg
        ((cayley (α k) - Complex.I * (((cayley (AddCircle.toCircle s : ℂ)).im : ℝ) : ℂ)) /
          (cayley (β k) - Complex.I * (((cayley (AddCircle.toCircle s : ℂ)).im : ℝ) : ℂ)))|) ≤
        M₃) :
    ‖(blaschkeInner 1 hα : InnerFunctionSpace).1 -
        (blaschkeInner 1 hβ : InnerFunctionSpace).1‖ ≤
      (∑' n : ℕ, |Complex.arg (α n / β n)|) +
        2 * (∑' n : ℕ, |Complex.arg ((1 - α n) / (1 - β n))|) + 2 * M₃ := by
  let K₁ := Complex.blaschkeSeqHInfty 1 hα
  let K₂ := Complex.blaschkeSeqHInfty 1 hβ
  set R_tot : ℝ := (∑' n : ℕ, |Complex.arg (α n / β n)|) +
    2 * (∑' n : ℕ, |Complex.arg ((1 - α n) / (1 - β n))|) + 2 * M₃
  have hR_nn : 0 ≤ R_tot := by
    dsimp only [R_tot]
    have h1 : 0 ≤ ∑' n : ℕ, |Complex.arg (α n / β n)| := tsum_nonneg fun _ ↦ abs_nonneg _
    have h2 : 0 ≤ ∑' n : ℕ, |Complex.arg ((1 - α n) / (1 - β n))| :=
      tsum_nonneg fun _ ↦ abs_nonneg _
    linarith
  refine (BoundedContinuousFunction.norm_le hR_nn).mpr fun z ↦ ?_
  change ‖K₁.1 z - K₂.1 z‖ ≤ R_tot
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hz_lt1 : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  set MK : ℝ := 2 / (1 - ‖z.1‖) ^ 2
  have hMK_pos : 0 < MK := by positivity
  have hK_le : ∀ s : UnitAddCircle,
      poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ) ≤ MK := fun s ↦ by
    rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow]
    have hden_ge : 1 - ‖z.1‖ ≤ ‖(AddCircle.toCircle s : ℂ) - z.1‖ := by
      have htri := norm_sub_norm_le (AddCircle.toCircle s : ℂ) z.1
      rwa [Circle.norm_coe] at htri
    have hden_sq : (1 - ‖z.1‖) ^ 2 ≤ ‖(AddCircle.toCircle s : ℂ) - z.1‖ ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hz_lt1.le) hden_ge 2
    calc (1 - ‖z.1‖ ^ 2) / ‖(AddCircle.toCircle s : ℂ) - z.1‖ ^ 2
        ≤ 2 / (1 - ‖z.1‖) ^ 2 :=
          div_le_div₀ zero_le_two (by nlinarith [norm_nonneg z.1])
            (pow_pos (sub_pos.mpr hz_lt1) 2) hden_sq
      _ = MK := rfl
  have hK_nn : ∀ s : UnitAddCircle, 0 ≤ poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ) :=
    fun s ↦ TauCeti.poissonKernel_nonneg (by simp [Circle.norm_coe, hz_lt1.le])
  have htail_α : Tendsto (fun N : ℕ ↦ Real.sqrt (2 * ∑' k : ℕ, (1 - ‖α (k + N)‖)))
      atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (by simpa using (tendsto_sum_nat_add fun k ↦ 1 - ‖α k‖).const_mul 2)
  have htail_β : Tendsto (fun N : ℕ ↦ Real.sqrt (2 * ∑' k : ℕ, (1 - ‖β (k + N)‖)))
      atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (by simpa using (tendsto_sum_nat_add fun k ↦ 1 - ‖β k‖).const_mul 2)
  obtain ⟨N, hN_both⟩ := eventually_atTop.mp <|
    (htail_α.eventually (gt_mem_nhds (by positivity : 0 < ε / (2 * MK)))).and
      (htail_β.eventually (gt_mem_nhds (by positivity : 0 < ε / (2 * MK))))
  obtain ⟨hNα, hNβ⟩ := hN_both N le_rfl
  obtain ⟨K₁N, hK₁N_rad, hK₁N_err⟩ := partial_blaschke_radial_L1_error hα hα0 N
  obtain ⟨K₂N, hK₂N_rad, hK₂N_err⟩ := partial_blaschke_radial_L1_error hβ hβ0 N
  have hae_not_one : ∀ᵐ s : UnitAddCircle ∂volume, (AddCircle.toCircle s : ℂ) ≠ 1 := by
    have h0_vol : volume ({(0 : UnitAddCircle)} : Set UnitAddCircle) = 0 := by
      rw [← closedBall_zero (x := (0 : UnitAddCircle)), AddCircle.volume_closedBall]; simp
    filter_upwards [compl_mem_ae_iff.mpr h0_vol] with s hs h1
    apply hs
    have h0_eq : (AddCircle.toCircle (0 : UnitAddCircle) : ℂ) = 1 := by simp
    exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (h1.trans h0_eq.symm))
  have hae_trunc_le : ∀ᵐ s : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue K₁N s - Complex.radialBoundaryValue K₂N s‖ ≤ R_tot := by
    filter_upwards [hae_not_one, hbound3_ae] with s hs1 hs3_fn
    rw [hK₁N_rad s, hK₂N_rad s]
    set ζ : ℂ := (AddCircle.toCircle s : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := Circle.norm_coe _
    have hcay_ζ : cayley ζ = Complex.I * ((cayley ζ).im : ℂ) := by
      have hre0 : (cayley ζ).re = 0 := by
        have h := re_cayleyAt (z := ζ) norm_one
        change (cayley ζ).re = (1 - ‖ζ‖ ^ 2) / ‖(1 : ℂ) - ζ‖ ^ 2 at h
        rw [hζ_norm, one_pow, sub_self, zero_div] at h; exact h
      exact Complex.ext (by rw [hre0]; simp) (by simp)
    set y : ℝ := (cayley ζ).im
    have hprod_diff : ‖(∏ k ∈ Finset.range N, Complex.normalizedBlaschkeFactor (α k) ζ) -
        ∏ k ∈ Finset.range N, Complex.normalizedBlaschkeFactor (β k) ζ‖ ≤
        ∑ k ∈ Finset.range N,
          ‖Complex.normalizedBlaschkeFactor (α k) ζ -
            Complex.normalizedBlaschkeFactor (β k) ζ‖ := by
      refine TauCeti.norm_prod_sub_prod_le_sum_norm_sub (Finset.range N)
        (fun k _ ↦ ?_) (fun k _ ↦ ?_)
      · rw [normalizedBlaschkeFactor_eq_div_norm (hα0 k), norm_mul, norm_div,
          Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr (hα0 k)).ne',
          one_mul, norm_div]
        have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub ζ (α k)
        rw [hζ_norm, one_pow, sub_self, zero_mul, sub_eq_zero, norm_sub_rev ζ (α k)] at hid
        have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          hζ_norm.le (mem_ball_zero_iff.mp (hα.1 k))
        rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid.symm, div_self hden_pos.ne']
      · rw [normalizedBlaschkeFactor_eq_div_norm (hβ0 k), norm_mul, norm_div,
          Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_pos_iff.mpr (hβ0 k)).ne',
          one_mul, norm_div]
        have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub ζ (β k)
        rw [hζ_norm, one_pow, sub_self, zero_mul, sub_eq_zero, norm_sub_rev ζ (β k)] at hid
        have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          hζ_norm.le (mem_ball_zero_iff.mp (hβ.1 k))
        rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hid.symm, div_self hden_pos.ne']
    have hsum_step : (∑ k ∈ Finset.range N,
        ‖Complex.normalizedBlaschkeFactor (α k) ζ -
          Complex.normalizedBlaschkeFactor (β k) ζ‖) ≤
        (∑ k ∈ Finset.range N, |Complex.arg (α k / β k)|) +
          2 * (∑ k ∈ Finset.range N, |Complex.arg ((1 - α k) / (1 - β k))|) +
          2 * (∑ k ∈ Finset.range N, |Complex.arg
            ((cayley (α k) - Complex.I * (y : ℂ)) / (cayley (β k) - Complex.I * (y : ℂ)))|) := by
      have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦
        norm_sub_normalizedBlaschkeFactor_le_nestoridis (hα.1 k) (hβ.1 k) (hα0 k) (hβ0 k)
          hζ_norm hs1
      simp_rw [hcay_ζ, Finset.sum_add_distrib, ← Finset.mul_sum] at h1; exact h1
    have hs1_le := hsum1.sum_le_tsum (Finset.range N) fun _ _ ↦ abs_nonneg _
    have hs2_le := hsum2.sum_le_tsum (Finset.range N) fun _ _ ↦ abs_nonneg _
    have hs3_le := hs3_fn hs1 N
    dsimp only [R_tot]; linarith
  have hP_int : ∫ s : UnitAddCircle, poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ) = 1 := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol]
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 z.1) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at h
    rw [h]; exact TauCeti.circleAverage_poissonKernel (by simp [z.2])
  have hK_cont : Continuous (fun s : UnitAddCircle ↦
      poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ)) :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (w := z.1) (s := sphere 0 1) fun h ↦
      hz_lt1.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
      (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun _ ↦ by
        rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hK_intbl : Integrable (fun s : UnitAddCircle ↦
      poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ)) volume :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsmul_intbl : ∀ f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      Integrable (fun s : UnitAddCircle ↦
        poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ) • Complex.radialBoundaryValue f s) volume :=
    fun f ↦ ((Complex.integrable_radialBoundaryValue f).norm.const_mul MK).mono'
      (hK_cont.aestronglyMeasurable.smul
        (Complex.integrable_radialBoundaryValue f).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hK_nn s)]
        exact mul_le_mul_of_nonneg_right (hK_le s) (norm_nonneg _))
  have hval₁ := bcfZeroExtend_eq_poissonIntegral_radialBoundaryValue K₁ z.2
  have hval₂ := bcfZeroExtend_eq_poissonIntegral_radialBoundaryValue K₂ z.2
  rw [Complex.bcfZeroExtend_of_mem K₁.1 z.2] at hval₁
  rw [Complex.bcfZeroExtend_of_mem K₂.1 z.2] at hval₂
  rw [hval₁, hval₂, ← integral_sub (hsmul_intbl K₁) (hsmul_intbl K₂)]
  let g₁ : UnitAddCircle → ℝ := fun s ↦
    MK * ‖Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₁N s‖
  let g₂ : UnitAddCircle → ℝ := fun s ↦
    poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ) * R_tot
  let g₃ : UnitAddCircle → ℝ := fun s ↦
    MK * ‖Complex.radialBoundaryValue K₂ s - Complex.radialBoundaryValue K₂N s‖
  have hg₁_int : Integrable g₁ volume :=
    ((Complex.integrable_radialBoundaryValue K₁).sub
      (Complex.integrable_radialBoundaryValue K₁N)).norm.const_mul MK
  have hg₂_int : Integrable g₂ volume := hK_intbl.mul_const R_tot
  have hg₃_int : Integrable g₃ volume :=
    ((Complex.integrable_radialBoundaryValue K₂).sub
      (Complex.integrable_radialBoundaryValue K₂N)).norm.const_mul MK
  have htri_pt : ∀ᵐ s : UnitAddCircle ∂volume,
      ‖poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ) • Complex.radialBoundaryValue K₁ s -
        poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ) • Complex.radialBoundaryValue K₂ s‖ ≤
      g₁ s + g₂ s + g₃ s := by
    filter_upwards [hae_trunc_le] with s htrunc
    dsimp only [g₁, g₂, g₃]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hK_nn s)]
    have hsplit : Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₂ s =
        (Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₁N s) +
          ((Complex.radialBoundaryValue K₁N s - Complex.radialBoundaryValue K₂N s) -
            (Complex.radialBoundaryValue K₂ s - Complex.radialBoundaryValue K₂N s)) := by abel
    have hnorm3 : ‖Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₂ s‖ ≤
        ‖Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₁N s‖ +
          ‖Complex.radialBoundaryValue K₁N s - Complex.radialBoundaryValue K₂N s‖ +
          ‖Complex.radialBoundaryValue K₂ s - Complex.radialBoundaryValue K₂N s‖ := by
      rw [hsplit]
      linarith [norm_add_le (Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₁N s)
          ((Complex.radialBoundaryValue K₁N s - Complex.radialBoundaryValue K₂N s) -
            (Complex.radialBoundaryValue K₂ s - Complex.radialBoundaryValue K₂N s)),
        norm_sub_le (Complex.radialBoundaryValue K₁N s - Complex.radialBoundaryValue K₂N s)
          (Complex.radialBoundaryValue K₂ s - Complex.radialBoundaryValue K₂N s)]
    have hm := mul_le_mul_of_nonneg_left hnorm3 (hK_nn s)
    have h1 := mul_le_mul_of_nonneg_right (hK_le s)
      (norm_nonneg (Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₁N s))
    have h2 := mul_le_mul_of_nonneg_left htrunc (hK_nn s)
    have h3 := mul_le_mul_of_nonneg_right (hK_le s)
      (norm_nonneg (Complex.radialBoundaryValue K₂ s - Complex.radialBoundaryValue K₂N s))
    linarith
  have hint_le : ‖∫ s : UnitAddCircle,
      (poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ) • Complex.radialBoundaryValue K₁ s -
        poissonKernel 0 z.1 (AddCircle.toCircle s : ℂ) • Complex.radialBoundaryValue K₂ s)‖ ≤
      ∫ s : UnitAddCircle, (g₁ s + g₂ s + g₃ s) :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono_ae ((hsmul_intbl K₁).sub (hsmul_intbl K₂)).norm
        ((hg₁_int.add hg₂_int).add hg₃_int) htri_pt
  have hint_sum : ∫ s : UnitAddCircle, (g₁ s + g₂ s + g₃ s) =
      MK * (∫ s : UnitAddCircle,
        ‖Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₁N s‖) +
      R_tot +
      MK * (∫ s : UnitAddCircle,
        ‖Complex.radialBoundaryValue K₂ s - Complex.radialBoundaryValue K₂N s‖) := by
    have h12 := integral_add hg₁_int hg₂_int
    have h123 := integral_add (f := fun s ↦ g₁ s + g₂ s) (g := g₃) (hg₁_int.add hg₂_int) hg₃_int
    rw [h123, h12]
    dsimp only [g₁, g₂, g₃]
    rw [integral_const_mul, integral_mul_const, integral_const_mul, hP_int, one_mul]
  have herr1 : MK * ∫ s : UnitAddCircle,
      ‖Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₁N s‖ < ε / 2 := by
    calc MK * ∫ s : UnitAddCircle,
            ‖Complex.radialBoundaryValue K₁ s - Complex.radialBoundaryValue K₁N s‖
        ≤ MK * Real.sqrt (2 * ∑' k : ℕ, (1 - ‖α (k + N)‖)) :=
          mul_le_mul_of_nonneg_left hK₁N_err hMK_pos.le
      _ < MK * (ε / (2 * MK)) := mul_lt_mul_of_pos_left hNα hMK_pos
      _ = ε / 2 := by field_simp [hMK_pos.ne']
  have herr2 : MK * ∫ s : UnitAddCircle,
      ‖Complex.radialBoundaryValue K₂ s - Complex.radialBoundaryValue K₂N s‖ < ε / 2 := by
    calc MK * ∫ s : UnitAddCircle,
            ‖Complex.radialBoundaryValue K₂ s - Complex.radialBoundaryValue K₂N s‖
        ≤ MK * Real.sqrt (2 * ∑' k : ℕ, (1 - ‖β (k + N)‖)) :=
          mul_le_mul_of_nonneg_left hK₂N_err hMK_pos.le
      _ < MK * (ε / (2 * MK)) := mul_lt_mul_of_pos_left hNβ hMK_pos
      _ = ε / 2 := by field_simp [hMK_pos.ne']
  linarith [hint_le, hint_sum, herr1, herr2]

/-- **Nestoridis' Blaschke Distance Inequality**: let
$K_1 = B_{1, \alpha}$ and $K_2 = B_{1, \beta}$ be two infinite Blaschke products with nonzero
zeros $\alpha_n, \beta_n \in B(0, 1) \setminus \{0\}$ ($K_1(0) > 0$, $K_2(0) > 0$). Assume the two
constant argument series converge and the imaginary-axis argument series is uniformly bounded by
$M_3 \ge 0$ for all $y \in \mathbb{R}$:
$$\sum_{n=0}^\infty \left|\mathrm{arg}\frac{\varphi(\alpha_n) - i y}
  {\varphi(\beta_n) - i y}\right| \le M_3.$$
Then in $H^\infty(\mathbb{D})$,
$$\|K_1 - K_2\|_\infty \le \sum_{n=0}^\infty \left|\mathrm{arg}\frac{\alpha_n}{\beta_n}\right|
  + 2 \sum_{n=0}^\infty \left|\mathrm{arg}\frac{1 - \alpha_n}{1 - \beta_n}\right|
  + 2 M_3.$$ -/
theorem norm_sub_blaschkeInner_le_nestoridis {α β : ℕ → ℂ}
    (hα : Complex.IsBlaschkeSeq α) (hβ : Complex.IsBlaschkeSeq β)
    (hα0 : ∀ n, α n ≠ 0) (hβ0 : ∀ n, β n ≠ 0)
    (hsum1 : Summable (fun n ↦ |Complex.arg (α n / β n)|))
    (hsum2 : Summable (fun n ↦ |Complex.arg ((1 - α n) / (1 - β n))|))
    {M₃ : ℝ} (hM₃_nn : 0 ≤ M₃)
    (hbound3 : ∀ y : ℝ,
      Summable (fun n ↦ |Complex.arg
        ((cayley (α n) - Complex.I * (y : ℂ)) / (cayley (β n) - Complex.I * (y : ℂ)))|) ∧
      (∑' n : ℕ, |Complex.arg
        ((cayley (α n) - Complex.I * (y : ℂ)) / (cayley (β n) - Complex.I * (y : ℂ)))|) ≤ M₃) :
    ‖(blaschkeInner 1 hα : InnerFunctionSpace).1 -
        (blaschkeInner 1 hβ : InnerFunctionSpace).1‖ ≤
      (∑' n : ℕ, |Complex.arg (α n / β n)|) +
        2 * (∑' n : ℕ, |Complex.arg ((1 - α n) / (1 - β n))|) + 2 * M₃ :=
  norm_sub_blaschkeInner_le_of_ae_unitAddCircle hα hβ hα0 hβ0 hsum1 hsum2 hM₃_nn <|
    Eventually.of_forall fun _ _ N ↦
      ((hbound3 _).1.sum_le_tsum (Finset.range N) fun _ _ ↦ abs_nonneg _).trans (hbound3 _).2

/-! ### 2. Cayley Convex-Combination Zero Path and Proposition 3.2 -/

/-- Right-half-plane Cayley convex combination
$w_n(t) = (1 - t)\varphi_\xi(a) + t\varphi_\xi(b)$ mapped back to $B(0, 1)$ via
$\varphi_\xi^{-1}$. -/
noncomputable def cayleyInterpAt (ξ a b : ℂ) (t : ℝ) : ℂ :=
  cayleyAtInv ξ (((1 - t : ℝ) : ℂ) * cayleyAt ξ a + (t : ℂ) * cayleyAt ξ b)

/-- Explicit formula for `cayleyInterpAt`. -/
@[simp, grind =]
theorem cayleyInterpAt_apply (ξ a b : ℂ) (t : ℝ) :
    cayleyInterpAt ξ a b t =
      cayleyAtInv ξ (((1 - t : ℝ) : ℂ) * cayleyAt ξ a + (t : ℂ) * cayleyAt ξ b) := rfl

/-- Standard vertex-1 Cayley convex-combination point $\alpha(a, b, t) \in B(0, 1)$ satisfying
$\varphi(\alpha(a, b, t)) = (1 - t)\varphi(a) + t\varphi(b)$. -/
noncomputable def cayleyInterp (a b : ℂ) (t : ℝ) : ℂ :=
  cayleyInterpAt 1 a b t

/-- Explicit definition of `cayleyInterp`. -/
theorem cayleyInterp_def (a b : ℂ) (t : ℝ) :
    cayleyInterp a b t = cayleyInterpAt 1 a b t := rfl

/-- Pointwise evaluation of `cayleyInterp`. -/
@[simp, grind =]
theorem cayleyInterp_apply (a b : ℂ) (t : ℝ) :
    cayleyInterp a b t =
      cayleyAtInv 1 (((1 - t : ℝ) : ℂ) * cayley a + (t : ℂ) * cayley b) := rfl

/-- Cayley zero-shift sequence $\alpha_n(t)$ associated to a zero sequence $z : \mathbb{N} \to
\mathbb{C}$ and vertex $\xi \in \partial\mathbb{D}$:
$\varphi_\xi(\alpha_n(t)) = (1 - t)\varphi_\xi(z_n) + t\varphi_\xi(z_{n+1})$. -/
noncomputable def cayleyInterpSeq (ξ : ℂ) (z : ℕ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  cayleyInterpAt ξ (z n) (z (n + 1)) t

/-- Explicit formula for `cayleyInterpSeq`. -/
@[simp, grind =]
theorem cayleyInterpSeq_apply (ξ : ℂ) (z : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    cayleyInterpSeq ξ z t n = cayleyInterpAt ξ (z n) (z (n + 1)) t := rfl

/-- Rotational covariance $\mathrm{cayleyInterpAt}\;\xi\;a\;b\;t =
\xi \cdot \mathrm{cayleyInterp}\;(\bar{\xi} a)\;(\bar{\xi} b)\;t$ when $|\xi| = 1$. -/
theorem cayleyInterpAt_eq_mul_cayleyInterp {ξ : ℂ} (hξ : ‖ξ‖ = 1) (a b : ℂ) (t : ℝ) :
    cayleyInterpAt ξ a b t = ξ * cayleyInterp (starRingEnd ℂ ξ * a) (starRingEnd ℂ ξ * b) t := by
  simp only [cayleyInterpAt_apply, cayleyInterp_apply, cayleyAtInv_apply, one_mul,
    cayleyAt_eq_cayley_conj_mul hξ, cayley_def]

/-- For $a, b \in B(0, 1)$ and $t \in [0, 1]$, `cayleyInterp a b t` lies in $B(0, 1)$. -/
theorem cayleyInterp_mem_ball {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    cayleyInterp a b t ∈ ball (0 : ℂ) 1 := by
  have hre_a : 0 < (cayley a).re := (bijOn_cayleyAt_ball norm_one).mapsTo ha
  have hre_b : 0 < (cayley b).re := (bijOn_cayleyAt_ball norm_one).mapsTo hb
  set w : ℂ := ((1 - t : ℝ) : ℂ) * cayley a + (t : ℂ) * cayley b
  have hw_re : 0 < w.re := by
    dsimp only [w]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hre_a
    · nlinarith [sub_nonneg.mpr ht.2]
  have hw1 : w + 1 ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
    linarith
  change cayleyAtInv 1 w ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, cayleyAtInv_apply, one_mul, norm_div]
  have hpos_den : 0 < ‖w + 1‖ := norm_pos_iff.mpr hw1
  rw [div_lt_one hpos_den, ← sq_lt_sq₀ (norm_nonneg _) hpos_den.le,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  have h1re : (w - 1).re = w.re - 1 := by simp
  have h1im : (w - 1).im = w.im := by simp
  have h2re : (w + 1).re = w.re + 1 := by simp
  have h2im : (w + 1).im = w.im := by simp
  rw [h1re, h1im, h2re, h2im]
  nlinarith

/-- Cayley evaluation $\varphi(\alpha(a, b, t)) = (1 - t)\varphi(a) + t\varphi(b)$ for
$a, b \in B(0, 1)$ and $t \in [0, 1]$. -/
theorem cayley_cayleyInterp {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    cayley (cayleyInterp a b t) = ((1 - t : ℝ) : ℂ) * cayley a + (t : ℂ) * cayley b := by
  have hre_a : 0 < (cayley a).re := (bijOn_cayleyAt_ball norm_one).mapsTo ha
  have hre_b : 0 < (cayley b).re := (bijOn_cayleyAt_ball norm_one).mapsTo hb
  set w : ℂ := ((1 - t : ℝ) : ℂ) * cayley a + (t : ℂ) * cayley b
  have hw_re : 0 < w.re := by
    dsimp only [w]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hre_a
    · nlinarith [sub_nonneg.mpr ht.2]
  have hw1 : w + 1 ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
    linarith
  exact cayleyAt_cayleyAtInv one_ne_zero hw1

/-- Left endpoint identity $\alpha(a, b, 0) = a$ for $a \in B(0, 1)$. -/
theorem cayleyInterp_zero {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    cayleyInterp a b 0 = a := by
  rw [cayleyInterp_apply]
  simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
  exact cayleyAtInv_cayleyAt one_ne_zero (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one ha)

/-- Right endpoint identity $\alpha(a, b, 1) = b$ for $b \in B(0, 1)$. -/
theorem cayleyInterp_one {a b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    cayleyInterp a b 1 = b := by
  rw [cayleyInterp_apply]
  simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add]
  exact cayleyAtInv_cayleyAt one_ne_zero (sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hb)

/-- Reciprocal formula $1 - \alpha(a, b, t) = \frac{2}{\varphi(\alpha(a, b, t)) + 1}$ for
$a, b \in B(0, 1)$ and $t \in [0, 1]$. -/
theorem one_sub_cayleyInterp {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    1 - cayleyInterp a b t = 2 / (cayley (cayleyInterp a b t) + 1) := by
  have hball := cayleyInterp_mem_ball ha hb ht
  have hsub1 : 1 - cayleyInterp a b t ≠ 0 :=
    sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hball
  rw [cayley_apply, div_add_one hsub1,
    show 1 + cayleyInterp a b t + (1 - cayleyInterp a b t) = (2 : ℂ) by ring,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- Strip-convexity in the right half-plane: if $u, v \in SL(\alpha, c_1, c_2)$ and
$t \in [0, 1]$, then $(1 - t) u + t v \in SL(\alpha, c_1, c_2)$. -/
theorem convex_stripRegion (α c₁ c₂ : ℝ) {u v : ℂ}
    (hu : u ∈ stripRegion α c₁ c₂) (hv : v ∈ stripRegion α c₁ c₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v ∈ stripRegion α c₁ c₂ := by
  rw [mem_stripRegion_iff] at hu hv ⊢
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · simpa using hu.1
    · nlinarith [hu.1, hv.1]
  · simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have hlin : (1 - t) * u.im + t * v.im - Real.tan α * ((1 - t) * u.re + t * v.re) =
        (1 - t) • (u.im - Real.tan α * u.re) + t • (v.im - Real.tan α * v.re) := by
      simp only [smul_eq_mul]; ring
    rw [hlin]
    exact (convex_uIcc c₁ c₂) hu.2 hv.2 ht1 ht0 (sub_add_cancel 1 t)

/-- A sequence $z : \mathbb{N} \to \mathbb{C}$ is *fine at vertex $1$* if it satisfies
`IsFineZeroSeq` in a strip cone $SC(1, \theta, T_1, T_2)$ with vertex $\xi = 1$. -/
def IsFineZeroSeqAtOne (z : ℕ → ℂ) : Prop :=
  ∃ (θ T₁ T₂ : ℝ),
    θ ∈ Set.Ioo 0 Real.pi ∧ T₁ ≠ 0 ∧ T₂ ≠ 0 ∧
      (∀ n, z n ∈ stripCone 1 θ T₁ T₂) ∧
      Antitone (fun n ↦ ‖(1 : ℂ) - z n‖) ∧
      Tendsto (fun n ↦ ‖(1 : ℂ) - z n‖) atTop (𝓝 0) ∧
      (∃ (N : ℕ) (C₁ C₂ : ℝ), 0 < C₁ ∧ C₁ ≤ C₂ ∧ C₂ < 1 ∧
        ∀ n ≥ N, C₁ ≤ ‖((1 : ℂ) - z (n + 1)) / ((1 : ℂ) - z n)‖ ∧
          ‖((1 : ℂ) - z (n + 1)) / ((1 : ℂ) - z n)‖ ≤ C₂) ∧
      Summable (fun n ↦ ‖(1 : ℂ) - z n‖) ∧
      StrictMono (fun n ↦ (cayley (z n)).re) ∧
      Tendsto (fun n ↦ (cayley (z n)).re) atTop atTop ∧
      (∃ Ctilde₁ Ctilde₂ : ℝ, 0 < Ctilde₁ ∧ Ctilde₁ ≤ Ctilde₂ ∧ Ctilde₂ < 1 ∧
        ∀ n, Ctilde₁ ≤ (cayley (z n)).re / (cayley (z (n + 1))).re ∧
          (cayley (z n)).re / (cayley (z (n + 1))).re ≤ Ctilde₂)

/-- Explicit formula for `IsFineZeroSeqAtOne`. -/
theorem isFineZeroSeqAtOne_def (z : ℕ → ℂ) :
    IsFineZeroSeqAtOne z =
      ∃ (θ T₁ T₂ : ℝ),
        θ ∈ Set.Ioo 0 Real.pi ∧ T₁ ≠ 0 ∧ T₂ ≠ 0 ∧
          (∀ n, z n ∈ stripCone 1 θ T₁ T₂) ∧
          Antitone (fun n ↦ ‖(1 : ℂ) - z n‖) ∧
          Tendsto (fun n ↦ ‖(1 : ℂ) - z n‖) atTop (𝓝 0) ∧
          (∃ (N : ℕ) (C₁ C₂ : ℝ), 0 < C₁ ∧ C₁ ≤ C₂ ∧ C₂ < 1 ∧
            ∀ n ≥ N, C₁ ≤ ‖((1 : ℂ) - z (n + 1)) / ((1 : ℂ) - z n)‖ ∧
              ‖((1 : ℂ) - z (n + 1)) / ((1 : ℂ) - z n)‖ ≤ C₂) ∧
          Summable (fun n ↦ ‖(1 : ℂ) - z n‖) ∧
          StrictMono (fun n ↦ (cayley (z n)).re) ∧
          Tendsto (fun n ↦ (cayley (z n)).re) atTop atTop ∧
          (∃ Ctilde₁ Ctilde₂ : ℝ, 0 < Ctilde₁ ∧ Ctilde₁ ≤ Ctilde₂ ∧ Ctilde₂ < 1 ∧
            ∀ n, Ctilde₁ ≤ (cayley (z n)).re / (cayley (z (n + 1))).re ∧
              (cayley (z n)).re / (cayley (z (n + 1))).re ≤ Ctilde₂) := rfl

/-- Rotational reduction: if $z$ satisfies `IsFineZeroSeq` with vertex $\xi$, then
$n \mapsto \bar{\xi} z_n$ satisfies `IsFineZeroSeqAtOne`. -/
theorem exists_rot_isFineZeroSeqAtOne {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    ∃ u : Circle, IsFineZeroSeqAtOne (fun n ↦ starRingEnd ℂ (u : ℂ) * z n) := by
  rcases hz with ⟨ξ, θ, T₁, T₂, hξ, hθ, hT₁, hT₂, hmem, hanti, htend, _,
    ⟨N, C₁, C₂, hC₁, hC₁₂, hC₂, hrat⟩, hsum, hmono, htop,
    ⟨Ct₁, Ct₂, hCt₁, hCt₁₂, hCt₂, hct⟩⟩
  let u : Circle := ⟨ξ, by simpa [Submonoid.unitSphere] using hξ⟩
  have hu : (u : ℂ) = ξ := rfl
  have hnorm_sub : ∀ n, ‖(1 : ℂ) - starRingEnd ℂ (u : ℂ) * z n‖ = ‖ξ - z n‖ := fun n ↦ by
    have hmul : ξ * ((1 : ℂ) - starRingEnd ℂ (u : ℂ) * z n) = ξ - z n := by
      rw [hu, mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hξ, Complex.ofReal_one, one_pow,
        one_mul]
    rw [← hmul, norm_mul, hξ, one_mul]
  have hcay : ∀ n, cayley (starRingEnd ℂ (u : ℂ) * z n) = cayleyAt ξ (z n) := fun n ↦ by
    rw [hu]; exact (cayleyAt_eq_cayley_conj_mul hξ (z n)).symm
  have hfun_norm : (fun n ↦ ‖(1 : ℂ) - starRingEnd ℂ (u : ℂ) * z n‖) = fun n ↦ ‖ξ - z n‖ :=
    funext hnorm_sub
  have hfun_re : (fun n ↦ (cayley (starRingEnd ℂ (u : ℂ) * z n)).re) =
      fun n ↦ (cayleyAt ξ (z n)).re :=
    funext fun n ↦ congrArg Complex.re (hcay n)
  refine ⟨u, θ, T₁, T₂, hθ, hT₁, hT₂,
    fun n ↦ by rw [hu]; exact (mem_stripCone_iff_conj_mul_mem hξ θ T₁ T₂).mp (hmem n),
    hfun_norm ▸ hanti,
    hfun_norm ▸ htend,
    ⟨N, C₁, C₂, hC₁, hC₁₂, hC₂, fun n hn ↦ by
      rw [norm_div, hnorm_sub, hnorm_sub, ← norm_div]; exact hrat n hn⟩,
    hfun_norm ▸ hsum,
    hfun_re ▸ hmono,
    hfun_re ▸ htop,
    ⟨Ct₁, Ct₂, hCt₁, hCt₁₂, hCt₂, fun n ↦ by rw [hcay, hcay]; exact hct n⟩⟩

/-- Every sequence $z$ satisfying `IsFineZeroSeqAtOne` yields a Blaschke sequence
$n \mapsto \alpha_n(t) = \mathrm{cayleyInterp}\;(z_n)\;(z_{n+1})\;t$ for every $t \in [0, 1]$,
with `Summable (fun n ↦ ‖1 - cayleyInterp (z n) (z (n + 1)) t‖)`. -/
theorem isBlaschkeSeq_cayleyInterp_of_isFineZeroSeqAtOne {z : ℕ → ℂ}
    (hz : IsFineZeroSeqAtOne z) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Complex.IsBlaschkeSeq (fun n ↦ cayleyInterp (z n) (z (n + 1)) t) ∧
      Summable (fun n ↦ ‖(1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t‖) := by
  rcases hz with ⟨θ, T₁, T₂, hθ, _, _, hmem, _, _, _, hsum, hmono, htop, _⟩
  have hball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem n).1
  set c₁ := stripLineIntercept θ T₁
  set c₂ := stripLineIntercept θ T₂
  set M_im : ℝ := max |c₁| |c₂|
  have him_le : ∀ n, |(cayley (z n)).im| ≤ |Real.cot θ| * (cayley (z n)).re + M_im := fun n ↦ by
    have hw := ((mem_stripCone_iff_cayleyAt_mem_stripRegion norm_one hθ T₁ T₂).mp (hmem n)).2
    rw [mem_stripRegion_iff, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot] at hw
    change 0 < (cayley (z n)).re ∧
      (cayley (z n)).im - Real.cot θ * (cayley (z n)).re ∈ Set.uIcc c₁ c₂ at hw
    have hbd : |(cayley (z n)).im - Real.cot θ * (cayley (z n)).re| ≤ M_im := by
      rcases Set.mem_uIcc.mp hw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mpr ⟨by dsimp only [M_im]; linarith [neg_abs_le c₁, le_max_left |c₁| |c₂|],
          by dsimp only [M_im]; linarith [le_abs_self c₂, le_max_right |c₁| |c₂|]⟩
      · exact abs_le.mpr ⟨by dsimp only [M_im]; linarith [neg_abs_le c₂, le_max_right |c₁| |c₂|],
          by dsimp only [M_im]; linarith [le_abs_self c₁, le_max_left |c₁| |c₂|]⟩
    have htri := abs_add_le ((cayley (z n)).im - Real.cot θ * (cayley (z n)).re)
      (Real.cot θ * (cayley (z n)).re)
    rw [sub_add_cancel, abs_mul, abs_of_pos hw.1] at htri
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (M_im + 1))
  set R₁ : ℝ := |Real.cot θ| + 2
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; positivity
  have hbound_tail : ∀ n ≥ N₀,
      ‖(1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t‖ ≤ R₁ * ‖(1 : ℂ) - z n‖ := by
    intro n hn
    have hre_ge : M_im + 1 ≤ (cayley (z n)).re := hN₀ n hn
    have hre_pos : 0 < (cayley (z n)).re := by linarith [abs_nonneg c₁, le_max_left |c₁| |c₂|]
    have hre_le : (cayley (z n)).re ≤ (cayley (cayleyInterp (z n) (z (n + 1)) t)).re := by
      rw [cayley_cayleyInterp (hball n) (hball (n + 1)) ht, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have hlt := hmono (Nat.lt_succ_self n)
      nlinarith [ht.1, ht.2]
    have hden_ge : (cayley (z n)).re + 1 ≤ ‖cayley (cayleyInterp (z n) (z (n + 1)) t) + 1‖ := by
      calc (cayley (z n)).re + 1
          ≤ (cayley (cayleyInterp (z n) (z (n + 1)) t)).re + 1 := by linarith
        _ = (cayley (cayleyInterp (z n) (z (n + 1)) t) + 1).re := by simp
        _ ≤ |((cayley (cayleyInterp (z n) (z (n + 1)) t) + 1).re)| := le_abs_self _
        _ ≤ ‖cayley (cayleyInterp (z n) (z (n + 1)) t) + 1‖ := Complex.abs_re_le_norm _
    have hzn1_le : ‖cayley (z n) + 1‖ ≤ R₁ * ((cayley (z n)).re + 1) := by
      have htri := Complex.norm_le_abs_re_add_abs_im (cayley (z n) + 1)
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at htri
      rw [abs_of_pos (by linarith : 0 < (cayley (z n)).re + 1)] at htri
      dsimp only [R₁]; nlinarith [him_le n, abs_nonneg (Real.cot θ)]
    have h1sub_zn : ‖(1 : ℂ) - z n‖ = 2 / ‖cayley (z n) + 1‖ := by
      have h1 := one_sub_cayleyInterp (hball n) (hball (n + 1)) ⟨le_rfl, zero_le_one⟩
      rw [cayleyInterp_zero (hball n)] at h1
      rw [h1, norm_div, Complex.norm_ofNat]
    have h1sub_α : ‖(1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t‖ =
        2 / ‖cayley (cayleyInterp (z n) (z (n + 1)) t) + 1‖ := by
      rw [one_sub_cayleyInterp (hball n) (hball (n + 1)) ht, norm_div, Complex.norm_ofNat]
    have hzn1_pos : 0 < ‖cayley (z n) + 1‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hre0 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
      linarith
    rw [h1sub_α, h1sub_zn]
    calc 2 / ‖cayley (cayleyInterp (z n) (z (n + 1)) t) + 1‖
        ≤ 2 / ((cayley (z n)).re + 1) :=
          div_le_div₀ zero_le_two le_rfl (by linarith) hden_ge
      _ = R₁ * (2 / (R₁ * ((cayley (z n)).re + 1))) := by
          field_simp [hR₁_pos.ne']
      _ ≤ R₁ * (2 / ‖cayley (z n) + 1‖) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_two le_rfl hzn1_pos hzn1_le) hR₁_pos.le
  have hsum_α : Summable (fun n ↦ ‖(1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t‖) := by
    rw [← summable_nat_add_iff N₀]
    refine (((summable_nat_add_iff N₀).mpr hsum).mul_left R₁).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun k ↦ hbound_tail (k + N₀) (Nat.le_add_left N₀ k))
  refine ⟨⟨fun n ↦ cayleyInterp_mem_ball (hball n) (hball (n + 1)) ht, ?_⟩, hsum_α⟩
  refine hsum_α.of_nonneg_of_le
    (fun n ↦ sub_nonneg.mpr
      (mem_ball_zero_iff.mp (cayleyInterp_mem_ball (hball n) (hball (n + 1)) ht)).le)
    (fun n ↦ by
      have htri := norm_sub_norm_le (1 : ℂ) (cayleyInterp (z n) (z (n + 1)) t)
      rwa [norm_one] at htri)

/-- **Tail Zero-Ratio Argument Series Bound**: for any fine zero sequence $z$ in
$SC(1, \theta, T_1, T_2)$, there exist $N_1 \in \mathbb{N}$ and $K_1 > 0$ such that for all
$n \ge N_1$ and $t \in [0, 1]$, $\alpha_n(t) \neq 0$, and for all $t, t' \in [0, 1]$,
$$\sum_{k=0}^\infty
  \left|\mathrm{arg}\frac{\alpha_{k + N_1}(t)}{\alpha_{k + N_1}(t')}\right|
  \le K_1 |t' - t|.$$ -/
theorem prop1_arg_zero_ratio_tsum_le {z : ℕ → ℂ} (hz : IsFineZeroSeqAtOne z) :
    ∃ (N₁ : ℕ) (K₁ : ℝ), 0 < K₁ ∧
      (∀ n ≥ N₁, ∀ t ∈ Set.Icc (0 : ℝ) 1, cayleyInterp (z n) (z (n + 1)) t ≠ 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
        Summable (fun k : ℕ ↦ |Complex.arg
          (cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t /
            cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t')|) ∧
        (∑' k : ℕ, |Complex.arg
          (cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t /
            cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t')|) ≤ K₁ * |t' - t| := by
  rcases hz with ⟨θ, T₁, T₂, hθ, _, _, hmem, hanti, _,
    ⟨N_rat, C₁, _, hC₁_pos, _, _, hrat⟩, hsum, hmono, htop, _⟩
  have hball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem n).1
  set c₁ := stripLineIntercept θ T₁
  set c₂ := stripLineIntercept θ T₂
  set M_im : ℝ := max |c₁| |c₂|
  have him_le : ∀ n, |(cayley (z n)).im| ≤ |Real.cot θ| * (cayley (z n)).re + M_im := fun n ↦ by
    have hw := ((mem_stripCone_iff_cayleyAt_mem_stripRegion norm_one hθ T₁ T₂).mp (hmem n)).2
    rw [mem_stripRegion_iff, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot] at hw
    change 0 < (cayley (z n)).re ∧
      (cayley (z n)).im - Real.cot θ * (cayley (z n)).re ∈ Set.uIcc c₁ c₂ at hw
    have hbd : |(cayley (z n)).im - Real.cot θ * (cayley (z n)).re| ≤ M_im := by
      rcases Set.mem_uIcc.mp hw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mpr ⟨by dsimp only [M_im]; linarith [neg_abs_le c₁, le_max_left |c₁| |c₂|],
          by dsimp only [M_im]; linarith [le_abs_self c₂, le_max_right |c₁| |c₂|]⟩
      · exact abs_le.mpr ⟨by dsimp only [M_im]; linarith [neg_abs_le c₂, le_max_right |c₁| |c₂|],
          by dsimp only [M_im]; linarith [le_abs_self c₁, le_max_left |c₁| |c₂|]⟩
    have htri := abs_add_le ((cayley (z n)).im - Real.cot θ * (cayley (z n)).re)
      (Real.cot θ * (cayley (z n)).re)
    rw [sub_add_cancel, abs_mul, abs_of_pos hw.1] at htri
    linarith
  set R₁ : ℝ := |Real.cot θ| + 2
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; positivity
  set C_lip : ℝ := 2 * R₁ ^ 2 / C₁
  have hClip_pos : 0 < C_lip := by dsimp only [C_lip]; positivity
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      M_im + 4 ≤ (cayley (z n)).re ∧ (C_lip + R₁) * ‖(1 : ℂ) - z n‖ < 1 / 2 :=
    (htop.eventually_ge_atTop (M_im + 4)).and <|
      ((hsum.tendsto_atTop_zero.const_mul (C_lip + R₁)).eventually
        (by rw [mul_zero]; exact gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hsmall_ev
  set N₁ : ℕ := max N_rat N₀
  have hα_props : ∀ n ≥ N₁,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ ‖cayleyInterp (z n) (z (n + 1)) t‖) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
        ‖cayleyInterp (z n) (z (n + 1)) t' - cayleyInterp (z n) (z (n + 1)) t‖ ≤
          C_lip * |t' - t| * ‖(1 : ℂ) - z n‖) := by
    intro n hn
    have hn_rat : N_rat ≤ n := (le_max_left _ _).trans hn
    have hn₀ : N₀ ≤ n := (le_max_right _ _).trans hn
    obtain ⟨hre_ge, hsmall_n⟩ := hN₀ n hn₀
    have hre_pos : 0 < (cayley (z n)).re := by linarith [abs_nonneg c₁, le_max_left |c₁| |c₂|]
    have hden_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (cayley (z n)).re + 1 ≤ ‖cayley (cayleyInterp (z n) (z (n + 1)) t) + 1‖ := by
      intro t ht
      have hre_le : (cayley (z n)).re ≤ (cayley (cayleyInterp (z n) (z (n + 1)) t)).re := by
        rw [cayley_cayleyInterp (hball n) (hball (n + 1)) ht, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        have hlt := hmono (Nat.lt_succ_self n)
        nlinarith [ht.1, ht.2]
      calc (cayley (z n)).re + 1
          ≤ (cayley (cayleyInterp (z n) (z (n + 1)) t)).re + 1 := by linarith
        _ = (cayley (cayleyInterp (z n) (z (n + 1)) t) + 1).re := by simp
        _ ≤ |((cayley (cayleyInterp (z n) (z (n + 1)) t) + 1).re)| := le_abs_self _
        _ ≤ ‖cayley (cayleyInterp (z n) (z (n + 1)) t) + 1‖ := Complex.abs_re_le_norm _
    have hzn1_le : ‖cayley (z n) + 1‖ ≤ R₁ * ((cayley (z n)).re + 1) := by
      have htri := Complex.norm_le_abs_re_add_abs_im (cayley (z n) + 1)
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at htri
      rw [abs_of_pos (by linarith : 0 < (cayley (z n)).re + 1)] at htri
      dsimp only [R₁]; nlinarith [him_le n, abs_nonneg (Real.cot θ)]
    have hzn1_pos : 0 < ‖cayley (z n) + 1‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hre0 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
      linarith
    have h1sub_zn : ‖(1 : ℂ) - z n‖ = 2 / ‖cayley (z n) + 1‖ := by
      have h1 := one_sub_cayleyInterp (hball n) (hball (n + 1)) ⟨le_rfl, zero_le_one⟩
      rw [cayleyInterp_zero (hball n)] at h1
      rw [h1, norm_div, Complex.norm_ofNat]
    constructor
    · intro t ht
      have h1sub_α : ‖(1 : ℂ) - cayleyInterp (z n) (z (n + 1)) t‖ ≤ R₁ * ‖(1 : ℂ) - z n‖ := by
        rw [one_sub_cayleyInterp (hball n) (hball (n + 1)) ht, norm_div, Complex.norm_ofNat,
          h1sub_zn]
        calc 2 / ‖cayley (cayleyInterp (z n) (z (n + 1)) t) + 1‖
            ≤ 2 / ((cayley (z n)).re + 1) :=
              div_le_div₀ zero_le_two le_rfl (by linarith) (hden_ge t ht)
          _ = R₁ * (2 / (R₁ * ((cayley (z n)).re + 1))) := by field_simp [hR₁_pos.ne']
          _ ≤ R₁ * (2 / ‖cayley (z n) + 1‖) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_two le_rfl hzn1_pos hzn1_le) hR₁_pos.le
      have htri := norm_sub_norm_le (1 : ℂ) (cayleyInterp (z n) (z (n + 1)) t)
      rw [norm_one] at htri
      have hlt_half : R₁ * ‖(1 : ℂ) - z n‖ < 1 / 2 := by
        nlinarith [norm_nonneg ((1 : ℂ) - z n)]
      linarith
    · intro t ht t' ht'
      set wt := cayley (cayleyInterp (z n) (z (n + 1)) t)
      set wt' := cayley (cayleyInterp (z n) (z (n + 1)) t')
      have hwt1 : wt + 1 ≠ 0 := by
        intro h0; have := norm_eq_zero.mpr h0; linarith [hden_ge t ht]
      have hwt'1 : wt' + 1 ≠ 0 := by
        intro h0; have := norm_eq_zero.mpr h0; linarith [hden_ge t' ht']
      have hsub_n : (1 : ℂ) - z n ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (hball n)
      have hsub_n1 : (1 : ℂ) - z (n + 1) ≠ 0 :=
        sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one (hball (n + 1))
      have hdiff_eq : cayleyInterp (z n) (z (n + 1)) t' - cayleyInterp (z n) (z (n + 1)) t =
          (4 * ((t' - t : ℝ) : ℂ) * (z (n + 1) - z n)) /
            (((1 : ℂ) - z n) * ((1 : ℂ) - z (n + 1)) * (wt + 1) * (wt' + 1)) := by
        have h1 : cayleyInterp (z n) (z (n + 1)) t' - cayleyInterp (z n) (z (n + 1)) t =
            (1 - cayleyInterp (z n) (z (n + 1)) t) - (1 - cayleyInterp (z n) (z (n + 1)) t') := by
          ring
        rw [h1, one_sub_cayleyInterp (hball n) (hball (n + 1)) ht,
          one_sub_cayleyInterp (hball n) (hball (n + 1)) ht']
        change 2 / (wt + 1) - 2 / (wt' + 1) = _
        have hwt_diff : wt' - wt = ((t' - t : ℝ) : ℂ) * (cayley (z (n + 1)) - cayley (z n)) := by
          dsimp only [wt, wt']
          rw [cayley_cayleyInterp (hball n) (hball (n + 1)) ht,
            cayley_cayleyInterp (hball n) (hball (n + 1)) ht']
          push_cast; ring
        have hcay_diff : cayley (z (n + 1)) - cayley (z n) =
            2 * (z (n + 1) - z n) / (((1 : ℂ) - z n) * ((1 : ℂ) - z (n + 1))) := by
          rw [cayley_apply, cayley_apply]
          field_simp [hsub_n, hsub_n1]; ring
        have hstep1 : 2 / (wt + 1) - 2 / (wt' + 1) = 2 * (wt' - wt) / ((wt + 1) * (wt' + 1)) := by
          field_simp [hwt1, hwt'1]; ring
        rw [hstep1, hwt_diff, hcay_diff]
        field_simp [hsub_n, hsub_n1, hwt1, hwt'1]; ring
      rw [hdiff_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, norm_mul, norm_mul, norm_mul]
      have hnum_zn : ‖z (n + 1) - z n‖ ≤ 2 * ‖(1 : ℂ) - z n‖ := by
        have h1 : z (n + 1) - z n = ((1 : ℂ) - z n) - ((1 : ℂ) - z (n + 1)) := by ring
        rw [h1]
        linarith [norm_sub_le ((1 : ℂ) - z n) ((1 : ℂ) - z (n + 1)),
          hanti (Nat.le_succ n)]
      have hden_wt_prod : (‖cayley (z n) + 1‖ / R₁) ^ 2 ≤ ‖wt + 1‖ * ‖wt' + 1‖ := by
        have h_lo : ‖cayley (z n) + 1‖ / R₁ ≤ (cayley (z n)).re + 1 :=
          (div_le_iff₀' hR₁_pos).mpr hzn1_le
        calc (‖cayley (z n) + 1‖ / R₁) ^ 2
            ≤ ((cayley (z n)).re + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h_lo 2
          _ = ((cayley (z n)).re + 1) * ((cayley (z n)).re + 1) := sq _
          _ ≤ ‖wt + 1‖ * ‖wt' + 1‖ :=
              mul_le_mul (hden_ge t ht) (hden_ge t' ht') (by linarith) (norm_nonneg _)
      have hrat_lo : C₁ * ‖(1 : ℂ) - z n‖ ≤ ‖(1 : ℂ) - z (n + 1)‖ := by
        have h := (hrat n hn_rat).1
        rwa [norm_div, le_div_iff₀ (norm_pos_iff.mpr hsub_n)] at h
      have hsub_n_pos : 0 < ‖(1 : ℂ) - z n‖ := norm_pos_iff.mpr hsub_n
      have hden_all_ge : ‖(1 : ℂ) - z n‖ * (C₁ * ‖(1 : ℂ) - z n‖) *
          (‖cayley (z n) + 1‖ / R₁) ^ 2 ≤
          ‖(1 : ℂ) - z n‖ * ‖(1 : ℂ) - z (n + 1)‖ * ‖wt + 1‖ * ‖wt' + 1‖ := by
        rw [mul_assoc (‖(1 : ℂ) - z n‖ * ‖(1 : ℂ) - z (n + 1)‖)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hrat_lo hsub_n_pos.le) hden_wt_prod
          (by positivity) (by positivity)
      calc 4 * |t' - t| * ‖z (n + 1) - z n‖ /
              (‖(1 : ℂ) - z n‖ * ‖(1 : ℂ) - z (n + 1)‖ * ‖wt + 1‖ * ‖wt' + 1‖)
          ≤ (4 * |t' - t| * (2 * ‖(1 : ℂ) - z n‖)) /
              (‖(1 : ℂ) - z n‖ * (C₁ * ‖(1 : ℂ) - z n‖) * (‖cayley (z n) + 1‖ / R₁) ^ 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hnum_zn (by positivity))
              (by positivity) hden_all_ge
        _ = C_lip * |t' - t| * ‖(1 : ℂ) - z n‖ := by
            dsimp only [C_lip]
            rw [h1sub_zn]
            field_simp [hR₁_pos.ne', hC₁_pos.ne', hzn1_pos.ne']
            ring
  have hsum_tail : Summable (fun k : ℕ ↦ ‖(1 : ℂ) - z (k + N₁)‖) :=
    (summable_nat_add_iff N₁).mpr hsum
  set S_tail : ℝ := ∑' k : ℕ, ‖(1 : ℂ) - z (k + N₁)‖
  have hS_nn : 0 ≤ S_tail := tsum_nonneg fun _ ↦ norm_nonneg _
  set K₁ : ℝ := Real.pi * C_lip * S_tail + 1
  refine ⟨N₁, K₁, by dsimp only [K₁]; positivity, ?_, ?_⟩
  · intro n hn t ht h0
    have hge := (hα_props n hn).1 t ht
    rw [h0, norm_zero] at hge; norm_num at hge
  · intro t ht t' ht'
    have hterm_le : ∀ k : ℕ,
        |Complex.arg (cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t /
            cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t')| ≤
          (Real.pi * C_lip * |t' - t|) * ‖(1 : ℂ) - z (k + N₁)‖ := by
      intro k
      have hk := Nat.le_add_left N₁ k
      set u := cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t
      set v := cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t'
      have hu_ge : 1 / 2 ≤ ‖u‖ := (hα_props (k + N₁) hk).1 t ht
      have hv_ge : 1 / 2 ≤ ‖v‖ := (hα_props (k + N₁) hk).1 t' ht'
      have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
      have hv_ne : v ≠ 0 := norm_pos_iff.mp (by linarith)
      have hdiff_le : ‖u - v‖ ≤ C_lip * |t' - t| * ‖(1 : ℂ) - z (k + N₁)‖ := by
        rw [norm_sub_rev]
        exact (hα_props (k + N₁) hk).2 t ht t' ht'
      have hclose : ‖u - v‖ < ‖v‖ := by
        have ht_le1 : |t' - t| ≤ 1 :=
          abs_le.mpr ⟨by linarith [ht.1, ht.2, ht'.1, ht'.2],
            by linarith [ht.1, ht.2, ht'.1, ht'.2]⟩
        have hn₀ : N₀ ≤ k + N₁ := (le_max_right _ _).trans hk
        have hsmall_k := (hN₀ (k + N₁) hn₀).2
        have h1 : C_lip * |t' - t| * ‖(1 : ℂ) - z (k + N₁)‖ ≤
            C_lip * ‖(1 : ℂ) - z (k + N₁)‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg _) ht_le1) hClip_pos.le
        have h2 : C_lip * ‖(1 : ℂ) - z (k + N₁)‖ < 1 / 2 := by
          nlinarith [norm_nonneg ((1 : ℂ) - z (k + N₁)), hR₁_pos]
        linarith
      calc |Complex.arg (u / v)|
          ≤ (Real.pi / 2) * (‖u - v‖ / ‖u‖) :=
            abs_arg_div_le_pi_div_two_mul_norm_sub hu_ne hv_ne hclose
        _ ≤ (Real.pi / 2) * ((C_lip * |t' - t| * ‖(1 : ℂ) - z (k + N₁)‖) / (1 / 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hdiff_le (by norm_num) hu_ge) (by positivity)
        _ = (Real.pi * C_lip * |t' - t|) * ‖(1 : ℂ) - z (k + N₁)‖ := by ring
    have hsum_arg : Summable (fun k : ℕ ↦ |Complex.arg
        (cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t /
          cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t')|) :=
      (hsum_tail.mul_left (Real.pi * C_lip * |t' - t|)).of_nonneg_of_le
        (fun _ ↦ abs_nonneg _) hterm_le
    refine ⟨hsum_arg, ?_⟩
    calc (∑' k : ℕ, |Complex.arg
            (cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t /
              cayleyInterp (z (k + N₁)) (z (k + N₁ + 1)) t')|)
        ≤ ∑' k : ℕ, (Real.pi * C_lip * |t' - t|) * ‖(1 : ℂ) - z (k + N₁)‖ :=
          hsum_arg.tsum_le_tsum hterm_le (hsum_tail.mul_left _)
      _ = (Real.pi * C_lip * |t' - t|) * S_tail := tsum_mul_left
      _ = (Real.pi * C_lip * S_tail) * |t' - t| := by ring
      _ ≤ K₁ * |t' - t| := by
          dsimp only [K₁]; nlinarith [abs_nonneg (t' - t)]

end Papers.arxiv_2302_00830
