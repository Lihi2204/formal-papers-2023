module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: N. Areshidze, "Lebesgue's test for general
Dirichlet's integrals", arXiv:2311.16212 (v1), https://arxiv.org/abs/2311.16212v1. Original paper
copyright (c) 2023 N. Areshidze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2311_16212/README.md. -/

public import Papers.arxiv_2311_16212.Defs

/-!
# Taberski's Integral Representation and Asymptotic Formula

Integral representation of the scaled Fourier partial sums $S_n^l(x; f)$ via the scaled Dirichlet
kernel $D_n^l$, reduction to the symmetric second difference $\phi_x(t)$, uniform kernel bound on
$[l/2, 3l/2]$, and Taberski's asymptotic formula (equation (2) of N. Areshidze, *Lebesgue's test
for general Dirichlet's integrals*, `arXiv:2311.16212v1`).

## Main declarations

- `Papers.arxiv_2311_16212.scaledFourierPartialSum_eq_mul_inv_integral`:
  $S_n^l(x; f) = l^{-1} \int_{-l}^l f(t) D_n^l(t - x)\,dt$ for locally integrable $f$ and $l > 0$.
- `Papers.arxiv_2311_16212.mul_inv_integral_symmetricSecondDiff_mul_scaledDirichletKernel`:
  $l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt =
  l^{-1} \int_{x-l}^{x+l} f(t) D_n^l(t - x)\,dt - f(x)$.
- `Papers.arxiv_2311_16212.abs_scaledDirichletKernel_le_one_of_mem_Icc`:
  $|D_n^l(u)| \le 1$ whenever $|u| \in [l/2, 3l/2]$ and $l > 0$.
- `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_sub_integral`,
  `Papers.arxiv_2311_16212.tendstoUniformly_scaledFourierPartialSum_sub_integral`,
  `Papers.arxiv_2311_16212.tendsto_scaledFourierPartialSum_sub_integral`:
  Taberski's asymptotic formula
  $S_n^l(x; f) - f(x) - l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt \to 0$ as $l \to +\infty$,
  uniformly in $(x, n) \in [a, b] \times \mathbb{N}$ for every $f \in E$, as well as uniform-in-$n$
  and pointwise forms.

## Source correspondence

- Scaled Fourier partial sum integral (`main.tex:79-88`):
  `Papers.arxiv_2311_16212.scaledFourierPartialSum_eq_mul_inv_integral`,
  `Papers.arxiv_2311_16212.mul_inv_integral_symmetricSecondDiff_mul_scaledDirichletKernel`.
- Taberski's asymptotic formula, Eq. (2) (`main.tex:89-93`):
  `Papers.arxiv_2311_16212.tendstoUniformlyOn_scaledFourierPartialSum_sub_integral` (generalizes
  `main.tex:93` by holding uniformly on $[a, b] \times \mathbb{N}$ for every $f \in E$ without
  assuming boundedness of $f$ on $[a, b]$),
  `Papers.arxiv_2311_16212.tendstoUniformly_scaledFourierPartialSum_sub_integral`,
  `Papers.arxiv_2311_16212.tendsto_scaledFourierPartialSum_sub_integral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_16212

open MeasureTheory Filter
open scoped Topology

noncomputable section

private lemma intervalIntegrable_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma scaledDirichletKernel_sub_ae_eq_sum_cos {l : ℝ} (hl : l ≠ 0) (n : ℕ) (x : ℝ) :
    (fun t : ℝ ↦ scaledDirichletKernel l n (t - x)) =ᵐ[volume]
      fun t : ℝ ↦ 1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (Real.pi * (k : ℝ) * (t - x) / l) :=
  (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp
    (scaledDirichletKernel_ae_eq_sum_cos hl n)

private lemma intervalIntegrable_mul_scaledDirichletKernel_sub {g : ℝ → ℝ}
    {l : ℝ} (hl : l ≠ 0) (n : ℕ) (x a b : ℝ) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ g t * scaledDirichletKernel l n (t - x)) volume a b := by
  have hcont : Continuous (fun t : ℝ ↦
      1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (Real.pi * (k : ℝ) * (t - x) / l)) := by
    refine continuous_const.add (continuous_finsetSum _ fun k _ ↦ ?_)
    exact Real.continuous_cos.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const l)
  have hint := hg.mul_continuousOn hcont.continuousOn
  have hae : (fun t : ℝ ↦
      g t * (1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (Real.pi * (k : ℝ) * (t - x) / l))) =ᵐ[
        volume.restrict (Set.uIoc a b)]
      fun t : ℝ ↦ g t * scaledDirichletKernel l n (t - x) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [scaledDirichletKernel_sub_ae_eq_sum_cos hl n x] with t ht
    rw [ht]
  exact hint.congr_ae hae

/-- Integral representation of the $l$-scaled Fourier partial sum
$S_n^l(x; f) = l^{-1} \int_{-l}^l f(t) D_n^l(t - x)\,dt$ for a locally integrable function $f$
and $l > 0$. -/
theorem scaledFourierPartialSum_eq_mul_inv_integral {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l : ℝ} (hl : 0 < l) (n : ℕ) (x : ℝ) :
    scaledFourierPartialSum f l n x =
      l⁻¹ * ∫ t in (-l)..l, f t * scaledDirichletKernel l n (t - x) := by
  have hf_int : IntervalIntegrable f volume (-l) l :=
    intervalIntegrable_of_locallyIntegrable hf (-l) l
  have hcos_int : ∀ k : ℕ, IntervalIntegrable
      (fun t : ℝ ↦ f t * Real.cos (Real.pi * (k : ℝ) * t / l)) volume (-l) l :=
    fun k ↦ hf_int.mul_continuousOn
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const l)).continuousOn
  have hsin_int : ∀ k : ℕ, IntervalIntegrable
      (fun t : ℝ ↦ f t * Real.sin (Real.pi * (k : ℝ) * t / l)) volume (-l) l :=
    fun k ↦ hf_int.mul_continuousOn
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const l)).continuousOn
  have hsub_int : ∀ k ∈ Finset.Icc 1 n, IntervalIntegrable
      (fun t : ℝ ↦ f t * Real.cos (Real.pi * (k : ℝ) * (t - x) / l)) volume (-l) l :=
    fun k _ ↦ hf_int.mul_continuousOn
      (Real.continuous_cos.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).div_const l)).continuousOn
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, f t * Real.cos (Real.pi * (k : ℝ) * (t - x) / l))
      volume (-l) l := by
    convert IntervalIntegrable.sum (Finset.Icc 1 n) hsub_int using 1
    ext t
    simp only [Finset.sum_apply]
  have hhalf_int : IntervalIntegrable (fun t : ℝ ↦ f t * (1 / 2 : ℝ)) volume (-l) l :=
    hf_int.mul_continuousOn continuousOn_const
  have hterm : ∀ k : ℕ,
      scaledCosCoeff f l k * Real.cos (Real.pi * (k : ℝ) * x / l) +
          scaledSinCoeff f l k * Real.sin (Real.pi * (k : ℝ) * x / l) =
        l⁻¹ * ∫ t in (-l)..l, f t * Real.cos (Real.pi * (k : ℝ) * (t - x) / l) := by
    intro k
    let c : ℝ := Real.cos (Real.pi * (k : ℝ) * x / l)
    let s : ℝ := Real.sin (Real.pi * (k : ℝ) * x / l)
    rw [scaledCosCoeff_apply, scaledSinCoeff_apply]
    change (l⁻¹ * ∫ t in (-l)..l, f t * Real.cos (Real.pi * (k : ℝ) * t / l)) * c +
        (l⁻¹ * ∫ t in (-l)..l, f t * Real.sin (Real.pi * (k : ℝ) * t / l)) * s = _
    rw [mul_assoc, ← intervalIntegral.integral_mul_const c,
      mul_assoc, ← intervalIntegral.integral_mul_const s, ← mul_add,
      ← intervalIntegral.integral_add ((hcos_int k).mul_const c) ((hsin_int k).mul_const s)]
    congr 2
    ext t
    have hcos_sub : Real.cos (Real.pi * (k : ℝ) * (t - x) / l) =
        Real.cos (Real.pi * (k : ℝ) * t / l) * c + Real.sin (Real.pi * (k : ℝ) * t / l) * s := by
      have hang : Real.pi * (k : ℝ) * (t - x) / l =
          Real.pi * (k : ℝ) * t / l - Real.pi * (k : ℝ) * x / l := by ring
      rw [hang, Real.cos_sub]
    rw [hcos_sub]
    ring
  have h0 : scaledCosCoeff f l 0 / 2 = l⁻¹ * ∫ t in (-l)..l, f t * (1 / 2 : ℝ) := by
    rw [scaledCosCoeff_zero_right, intervalIntegral.integral_mul_const]
    ring
  have hcongr : (∫ t in (-l)..l, f t * scaledDirichletKernel l n (t - x)) =
      ∫ t in (-l)..l, (f t * (1 / 2 : ℝ) +
        ∑ k ∈ Finset.Icc 1 n, f t * Real.cos (Real.pi * (k : ℝ) * (t - x) / l)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [scaledDirichletKernel_sub_ae_eq_sum_cos hl.ne' n x] with t ht _
    rw [ht, mul_add, Finset.mul_sum]
  rw [scaledFourierPartialSum_apply, h0]
  calc
    l⁻¹ * (∫ t in (-l)..l, f t * (1 / 2 : ℝ)) +
        ∑ k ∈ Finset.Icc 1 n,
          (scaledCosCoeff f l k * Real.cos (Real.pi * (k : ℝ) * x / l) +
            scaledSinCoeff f l k * Real.sin (Real.pi * (k : ℝ) * x / l))
        = l⁻¹ * (∫ t in (-l)..l, f t * (1 / 2 : ℝ)) +
            ∑ k ∈ Finset.Icc 1 n,
              l⁻¹ * ∫ t in (-l)..l, f t * Real.cos (Real.pi * (k : ℝ) * (t - x) / l) := by
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = l⁻¹ * ((∫ t in (-l)..l, f t * (1 / 2 : ℝ)) +
          ∑ k ∈ Finset.Icc 1 n,
            ∫ t in (-l)..l, f t * Real.cos (Real.pi * (k : ℝ) * (t - x) / l)) := by
          rw [← Finset.mul_sum, mul_add]
    _ = l⁻¹ * ((∫ t in (-l)..l, f t * (1 / 2 : ℝ)) +
          ∫ t in (-l)..l,
            ∑ k ∈ Finset.Icc 1 n, f t * Real.cos (Real.pi * (k : ℝ) * (t - x) / l)) := by
          rw [intervalIntegral.integral_finsetSum hsub_int]
    _ = l⁻¹ * ∫ t in (-l)..l, (f t * (1 / 2 : ℝ) +
          ∑ k ∈ Finset.Icc 1 n, f t * Real.cos (Real.pi * (k : ℝ) * (t - x) / l)) := by
          rw [← intervalIntegral.integral_add hhalf_int hsum_int]
    _ = l⁻¹ * ∫ t in (-l)..l, f t * scaledDirichletKernel l n (t - x) := by
          rw [hcongr]

/-- Reduction of the symmetric-second-difference Dirichlet integral
$l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt$ to
$l^{-1} \int_{x-l}^{x+l} f(t) D_n^l(t - x)\,dt - f(x)$ for locally integrable $f$ and $l > 0$. -/
theorem mul_inv_integral_symmetricSecondDiff_mul_scaledDirichletKernel {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l : ℝ} (hl : 0 < l) (n : ℕ) (x : ℝ) :
    l⁻¹ * (∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l n t) =
      l⁻¹ * (∫ t in (x - l)..(x + l), f t * scaledDirichletKernel l n (t - x)) - f x := by
  have hadd_f : IntervalIntegrable (fun t : ℝ ↦ f (x + t)) volume 0 l := by
    simpa only [add_sub_cancel_left] using
      (intervalIntegrable_of_locallyIntegrable hf (x + 0) (x + l)).comp_add_left x
  have hsub_f : IntervalIntegrable (fun t : ℝ ↦ f (x - t)) volume 0 l := by
    simpa only [sub_sub_cancel] using
      (intervalIntegrable_of_locallyIntegrable hf (x - 0) (x - l)).comp_sub_left x
  have h1 :
      IntervalIntegrable (fun t : ℝ ↦ f (x + t) * scaledDirichletKernel l n t) volume 0 l := by
    simpa only [sub_zero] using
      intervalIntegrable_mul_scaledDirichletKernel_sub hl.ne' n 0 0 l hadd_f
  have h2 :
      IntervalIntegrable (fun t : ℝ ↦ f (x - t) * scaledDirichletKernel l n t) volume 0 l := by
    simpa only [sub_zero] using
      intervalIntegrable_mul_scaledDirichletKernel_sub hl.ne' n 0 0 l hsub_f
  have h3 :
      IntervalIntegrable (fun t : ℝ ↦ (2 * f x) * scaledDirichletKernel l n t) volume 0 l := by
    simpa only [sub_zero] using
      intervalIntegrable_mul_scaledDirichletKernel_sub hl.ne' n 0 0 l intervalIntegrable_const
  have hsplit : (∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l n t) =
      (∫ t in (0 : ℝ)..l, f (x + t) * scaledDirichletKernel l n t) +
        (∫ t in (0 : ℝ)..l, f (x - t) * scaledDirichletKernel l n t) -
        (∫ t in (0 : ℝ)..l, (2 * f x) * scaledDirichletKernel l n t) := by
    have heq : (fun t : ℝ ↦ symmetricSecondDiff f x t * scaledDirichletKernel l n t) =
        fun t ↦ f (x + t) * scaledDirichletKernel l n t +
          f (x - t) * scaledDirichletKernel l n t -
          (2 * f x) * scaledDirichletKernel l n t := by
      ext t
      rw [symmetricSecondDiff_apply]
      ring
    rw [heq, intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2]
  have hi1 : (∫ t in (0 : ℝ)..l, f (x + t) * scaledDirichletKernel l n t) =
      ∫ u in x..(x + l), f u * scaledDirichletKernel l n (u - x) := by
    have hfn : (fun t : ℝ ↦ f (x + t) * scaledDirichletKernel l n t) =
        fun t ↦ f (x + t) * scaledDirichletKernel l n ((x + t) - x) := by
      ext t
      rw [add_sub_cancel_left]
    rw [hfn, intervalIntegral.integral_comp_add_left
      (fun u ↦ f u * scaledDirichletKernel l n (u - x)) x, add_zero]
  have hi2 : (∫ t in (0 : ℝ)..l, f (x - t) * scaledDirichletKernel l n t) =
      ∫ u in (x - l)..x, f u * scaledDirichletKernel l n (u - x) := by
    have hfn : (fun t : ℝ ↦ f (x - t) * scaledDirichletKernel l n t) =
        fun t ↦ f (x - t) * scaledDirichletKernel l n ((x - t) - x) := by
      ext t
      rw [sub_sub_cancel_left, scaledDirichletKernel_neg]
    rw [hfn, intervalIntegral.integral_comp_sub_left
      (fun u ↦ f u * scaledDirichletKernel l n (u - x)) x, sub_zero]
  have hsum_adj : (∫ u in (x - l)..x, f u * scaledDirichletKernel l n (u - x)) +
        (∫ u in x..(x + l), f u * scaledDirichletKernel l n (u - x)) =
      ∫ u in (x - l)..(x + l), f u * scaledDirichletKernel l n (u - x) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_scaledDirichletKernel_sub hl.ne' n x (x - l) x
        (intervalIntegrable_of_locallyIntegrable hf (x - l) x))
      (intervalIntegrable_mul_scaledDirichletKernel_sub hl.ne' n x x (x + l)
        (intervalIntegrable_of_locallyIntegrable hf x (x + l)))
  rw [hsplit, hi1, hi2, add_comm (∫ u in x..(x + l), _), hsum_adj,
    intervalIntegral.integral_const_mul, mul_sub, ← mul_assoc, mul_comm l⁻¹ (2 * f x),
    mul_assoc, mul_inv_integral_scaledDirichletKernel hl n]
  ring

/-- Uniform bound $|D_n^l(u)| \le 1$ on the annular interval $|u| \in [l/2, 3l/2]$ for every
$l > 0$ and $n \in \mathbb{N}$. -/
theorem abs_scaledDirichletKernel_le_one_of_mem_Icc {l u : ℝ} (hl : 0 < l)
    (hu : |u| ∈ Set.Icc (l / 2) (3 * l / 2)) (n : ℕ) :
    |scaledDirichletKernel l n u| ≤ 1 := by
  have hker_abs : scaledDirichletKernel l n |u| = scaledDirichletKernel l n u := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
    · rw [abs_of_nonpos hu0, scaledDirichletKernel_neg]
  rw [← hker_abs, scaledDirichletKernel_apply]
  let θ : ℝ := Real.pi * |u| / (2 * l)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hθ_lower : Real.pi / 4 ≤ θ := by
    dsimp only [θ]
    have hmul : Real.pi * (l / 2) ≤ Real.pi * |u| := mul_le_mul_of_nonneg_left hu.1 hpi_pos.le
    calc
      Real.pi / 4 = Real.pi * (l / 2) / (2 * l) := by field_simp [hl.ne']; norm_num
      _ ≤ Real.pi * |u| / (2 * l) := div_le_div_of_nonneg_right hmul (by positivity)
  have hθ_upper : θ ≤ 3 * Real.pi / 4 := by
    dsimp only [θ]
    have hmul : Real.pi * |u| ≤ Real.pi * (3 * l / 2) := mul_le_mul_of_nonneg_left hu.2 hpi_pos.le
    calc
      Real.pi * |u| / (2 * l) ≤ Real.pi * (3 * l / 2) / (2 * l) :=
        div_le_div_of_nonneg_right hmul (by positivity)
      _ = 3 * Real.pi / 4 := by field_simp [hl.ne']; norm_num
  have hsin_pi_div_four : 1 / 2 ≤ Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  have hsin_θ : 1 / 2 ≤ Real.sin θ := by
    rcases le_total θ (Real.pi / 2) with hle | hle
    · have hmono := Real.monotoneOn_sin ⟨by linarith [hpi_pos], by linarith [hpi_pos]⟩
        ⟨by linarith [hpi_pos], hle⟩ hθ_lower
      exact hsin_pi_div_four.trans hmono
    · have hpi_sub : Real.pi / 4 ≤ Real.pi - θ := by linarith
      have hpi_sub_le : Real.pi - θ ≤ Real.pi / 2 := by linarith
      have hmono := Real.monotoneOn_sin ⟨by linarith [hpi_pos], by linarith [hpi_pos]⟩
        ⟨by linarith [hpi_pos], hpi_sub_le⟩ hpi_sub
      rw [Real.sin_pi_sub] at hmono
      exact hsin_pi_div_four.trans hmono
  have hden : 1 ≤ 2 * Real.sin θ := by linarith
  have hden_pos : 0 < 2 * Real.sin θ := by linarith
  have hnum : |Real.sin ((2 * (n : ℝ) + 1) * Real.pi * |u| / (2 * l))| ≤ 1 :=
    Real.abs_sin_le_one _
  change |Real.sin ((2 * (n : ℝ) + 1) * Real.pi * |u| / (2 * l)) / (2 * Real.sin θ)| ≤ 1
  rw [abs_div, abs_of_pos hden_pos]
  exact (div_le_one hden_pos).mpr (hnum.trans hden)

private lemma abs_integral_mul_scaledDirichletKernel_le {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l x C : ℝ} (hl : 0 < l)
    (hx : |x| ≤ C) (hC : 4 * C < l) (n : ℕ) (s : ℝ) (hs : s = l ∨ s = -l) :
    |∫ t in s..(x + s), f t * scaledDirichletKernel l n (t - x)| ≤
      ∫ t in (s - C)..(s + C), |f t| := by
  have hx_bounds : -C ≤ x ∧ x ≤ C := abs_le.mp hx
  let u : ℝ := min s (x + s)
  let v : ℝ := max s (x + s)
  have huv : u ≤ v := min_le_max
  have hsu : s - C ≤ u := by
    dsimp only [u]
    exact le_min (by linarith) (by linarith [hx_bounds.1])
  have hvs : v ≤ s + C := by
    dsimp only [v]
    exact max_le (by linarith) (by linarith [hx_bounds.2])
  have habs_eq :
      |∫ t in s..(x + s), f t * scaledDirichletKernel l n (t - x)| =
        |∫ t in u..v, f t * scaledDirichletKernel l n (t - x)| := by
    rcases le_total s (x + s) with hle | hle
    · simp only [u, v, min_eq_left hle, max_eq_right hle]
    · simp only [u, v, min_eq_right hle, max_eq_left hle,
        intervalIntegral.integral_symm (x + s) s, abs_neg]
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ f t * scaledDirichletKernel l n (t - x))
      volume u v :=
    intervalIntegrable_mul_scaledDirichletKernel_sub hl.ne' n x u v
      (intervalIntegrable_of_locallyIntegrable hf u v)
  have hg_abs_int : IntervalIntegrable
      (fun t : ℝ ↦ |f t * scaledDirichletKernel l n (t - x)|) volume u v := by
    simpa only [Real.norm_eq_abs] using hg_int.norm
  have hf_abs_int : ∀ a' b' : ℝ, IntervalIntegrable (fun t : ℝ ↦ |f t|) volume a' b' :=
    fun a' b' ↦ by
      simpa only [Real.norm_eq_abs] using (intervalIntegrable_of_locallyIntegrable hf a' b').norm
  have hpt : ∀ t ∈ Set.Icc u v, |f t * scaledDirichletKernel l n (t - x)| ≤ |f t| := by
    intro t ht
    have ht_lo : s - C ≤ t := hsu.trans ht.1
    have ht_hi : t ≤ s + C := ht.2.trans hvs
    have hmem : |t - x| ∈ Set.Icc (l / 2) (3 * l / 2) := by
      rcases hs with rfl | rfl
      · have hpos : 0 ≤ t - x := by linarith [hx_bounds.2]
        rw [abs_of_nonneg hpos]
        exact ⟨by linarith [hx_bounds.2], by linarith [hx_bounds.1]⟩
      · have hneg : t - x ≤ 0 := by linarith [hx_bounds.1]
        rw [abs_of_nonpos hneg]
        exact ⟨by linarith [hx_bounds.1], by linarith [hx_bounds.2]⟩
    have hker := abs_scaledDirichletKernel_le_one_of_mem_Icc hl hmem n
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg (f t)) hker
  calc
    |∫ t in s..(x + s), f t * scaledDirichletKernel l n (t - x)|
        = |∫ t in u..v, f t * scaledDirichletKernel l n (t - x)| := habs_eq
    _ ≤ ∫ t in u..v, |f t * scaledDirichletKernel l n (t - x)| :=
          intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ ∫ t in u..v, |f t| :=
          intervalIntegral.integral_mono_on huv hg_abs_int (hf_abs_int u v) hpt
    _ ≤ ∫ t in (s - C)..(s + C), |f t| :=
          intervalIntegral.integral_mono_interval hsu huv hvs
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (hf_abs_int (s - C) (s + C))

/-- Taberski's asymptotic formula (uniform in $x \in [a, b]$ and $n \in \mathbb{N}$): for every
$f$ in Taberski's class $E$ and $a, b \in \mathbb{R}$,
$S_n^l(x; f) - f(x) - l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt \to 0$ as $l \to +\infty$
uniformly on $[a, b] \times \mathbb{N}$. -/
theorem tendstoUniformlyOn_scaledFourierPartialSum_sub_integral {f : ℝ → ℝ}
    (hf : IsTaberskiClassE f) (a b : ℝ) :
    TendstoUniformlyOn
      (fun (l : ℝ) (p : ℝ × ℕ) ↦
        scaledFourierPartialSum f l p.2 p.1 - f p.1 -
          l⁻¹ * ∫ t in (0 : ℝ)..l,
            symmetricSecondDiff f p.1 t * scaledDirichletKernel l p.2 t)
      0 atTop (Set.Icc a b ×ˢ Set.univ) := by
  let C : ℝ := max |a| |b| + 1
  have hC_pos : 0 < C := by positivity
  have hlim_neg : Tendsto (fun l : ℝ ↦ l⁻¹ * ∫ t in (-l + (-C))..(-l + C), |f t|)
      atTop (𝓝 0) := hf.tendsto_mul_inv_integral_neg_add (-C) C
  have hlim_pos : Tendsto (fun l : ℝ ↦ l⁻¹ * ∫ t in (l + (-C))..(l + C), |f t|)
      atTop (𝓝 0) := hf.tendsto_mul_inv_integral_add_right (-C) C
  have hlim_sum : Tendsto (fun l : ℝ ↦
      l⁻¹ * (∫ t in (-l + (-C))..(-l + C), |f t|) +
        l⁻¹ * (∫ t in (l + (-C))..(l + C), |f t|)) atTop (𝓝 0) := by
    simpa only [add_zero] using hlim_neg.add hlim_pos
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbound_ev : ∀ᶠ l in atTop,
      l⁻¹ * (∫ t in (-l + (-C))..(-l + C), |f t|) +
        l⁻¹ * (∫ t in (l + (-C))..(l + C), |f t|) < ε :=
    hlim_sum.eventually (Iio_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (4 * C), hbound_ev] with l hl_gt hbound p hp
  have hl : 0 < l := by linarith
  let x : ℝ := p.1
  let n : ℕ := p.2
  have hx_mem : x ∈ Set.Icc a b := hp.1
  have hx_abs : |x| ≤ C := by
    have h1 : -(max |a| |b|) ≤ x := by
      linarith [neg_abs_le a, le_max_left |a| |b|, hx_mem.1]
    have h2 : x ≤ max |a| |b| := by
      linarith [le_abs_self b, le_max_right |a| |b|, hx_mem.2]
    exact (abs_le.mpr ⟨h1, h2⟩).trans (by linarith)
  let g : ℝ → ℝ := fun t ↦ f t * scaledDirichletKernel l n (t - x)
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    intervalIntegrable_mul_scaledDirichletKernel_sub hl.ne' n x u v
      (intervalIntegrable_of_locallyIntegrable hf.locallyIntegrable u v)
  have hS := scaledFourierPartialSum_eq_mul_inv_integral hf.locallyIntegrable hl n x
  have hD := mul_inv_integral_symmetricSecondDiff_mul_scaledDirichletKernel
    hf.locallyIntegrable hl n x
  have hsplit1 : (∫ t in (-l)..l, g t) =
      (∫ t in (-l)..(x - l), g t) + ∫ t in (x - l)..l, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int (-l) (x - l)) (hg_int (x - l) l)).symm
  have hsplit2 : (∫ t in (x - l)..(x + l), g t) =
      (∫ t in (x - l)..l, g t) + ∫ t in l..(x + l), g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int (x - l) l) (hg_int l (x + l))).symm
  have hdiff_eq :
      scaledFourierPartialSum f l n x - f x -
          l⁻¹ * ∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l n t =
        l⁻¹ * ((∫ t in (-l)..(x - l), g t) - ∫ t in l..(x + l), g t) := by
    rw [hS, hD, hsplit1, hsplit2]
    ring
  have htail_neg : |∫ t in (-l)..(x - l), g t| ≤ ∫ t in (-l + (-C))..(-l + C), |f t| := by
    have hle := abs_integral_mul_scaledDirichletKernel_le hf.locallyIntegrable hl hx_abs hl_gt n
      (-l) (Or.inr rfl)
    have hsub1 : x + -l = x - l := by ring
    have hsub2 : -l - C = -l + -C := by ring
    simpa only [hsub1, hsub2] using hle
  have htail_pos : |∫ t in l..(x + l), g t| ≤ ∫ t in (l + (-C))..(l + C), |f t| := by
    have hle := abs_integral_mul_scaledDirichletKernel_le hf.locallyIntegrable hl hx_abs hl_gt n
      l (Or.inl rfl)
    have hsub : l - C = l + -C := by ring
    simpa only [hsub] using hle
  have hdist :
      dist (0 : ℝ)
          (scaledFourierPartialSum f l n x - f x -
            l⁻¹ * ∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l n t) ≤
        l⁻¹ * (∫ t in (-l + (-C))..(-l + C), |f t|) +
          l⁻¹ * (∫ t in (l + (-C))..(l + C), |f t|) := by
    rw [Real.dist_eq, zero_sub, abs_neg, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hl)]
    calc
      l⁻¹ * |(∫ t in (-l)..(x - l), g t) - ∫ t in l..(x + l), g t|
          ≤ l⁻¹ * (|∫ t in (-l)..(x - l), g t| + |∫ t in l..(x + l), g t|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hl.le)
      _ ≤ l⁻¹ * ((∫ t in (-l + (-C))..(-l + C), |f t|) +
            ∫ t in (l + (-C))..(l + C), |f t|) :=
            mul_le_mul_of_nonneg_left (add_le_add htail_neg htail_pos) (inv_nonneg.mpr hl.le)
      _ = l⁻¹ * (∫ t in (-l + (-C))..(-l + C), |f t|) +
            l⁻¹ * (∫ t in (l + (-C))..(l + C), |f t|) := mul_add _ _ _
  exact lt_of_le_of_lt hdist hbound

/-- Taberski's asymptotic formula, uniform in $n \in \mathbb{N}$ at a fixed point
$x \in \mathbb{R}$:
$S_n^l(x; f) - f(x) - l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt \to 0$ as $l \to +\infty$
uniformly in $n$. -/
theorem tendstoUniformly_scaledFourierPartialSum_sub_integral {f : ℝ → ℝ}
    (hf : IsTaberskiClassE f) (x : ℝ) :
    TendstoUniformly
      (fun (l : ℝ) (n : ℕ) ↦
        scaledFourierPartialSum f l n x - f x -
          l⁻¹ * ∫ t in (0 : ℝ)..l,
            symmetricSecondDiff f x t * scaledDirichletKernel l n t)
      0 atTop := by
  have hunif := (tendstoUniformlyOn_scaledFourierPartialSum_sub_integral hf x x).comp
    (fun n : ℕ ↦ (x, n))
  rw [← tendstoUniformlyOn_univ]
  refine hunif.mono fun n _ ↦ ?_
  exact ⟨Set.left_mem_Icc.mpr le_rfl, Set.mem_univ n⟩

/-- Taberski's asymptotic formula at fixed $x \in \mathbb{R}$ and $n \in \mathbb{N}$:
$S_n^l(x; f) - f(x) - l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt \to 0$ as $l \to +\infty$. -/
theorem tendsto_scaledFourierPartialSum_sub_integral {f : ℝ → ℝ}
    (hf : IsTaberskiClassE f) (n : ℕ) (x : ℝ) :
    Tendsto
      (fun l : ℝ ↦
        scaledFourierPartialSum f l n x - f x -
          l⁻¹ * ∫ t in (0 : ℝ)..l,
            symmetricSecondDiff f x t * scaledDirichletKernel l n t)
      atTop (𝓝 0) :=
  (tendstoUniformly_scaledFourierPartialSum_sub_integral hf x).tendsto_at n

end

end Papers.arxiv_2311_16212

end
