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

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Kernel Decomposition, Lebesgue-Type Estimates, and Integration by Parts

Kernel decomposition, cotangent-sine pointwise bounds, quantitative Lebesgue-type error estimates,
and Lebesgue integration by parts for N. Areshidze, *Lebesgue's test for general Dirichlet's
integrals* (`arXiv:2311.16212v1`).

## Main declarations

- **Pointwise cotangent-sine bounds**:
  - `Papers.arxiv_2311_16212.abs_half_mul_cot_mul_sin_le`: the uniform bound
    $\bigl|\frac{1}{2} \cot(\pi t / (2l)) \sin(\pi n t / l)\bigr| \le n \pi$.
  - `Papers.arxiv_2311_16212.abs_dirichletCotTerm_mul_sin_le_of_le_half` and
    `Papers.arxiv_2311_16212.abs_dirichletCotTerm_mul_sin_le`: near-endpoint bound
    $|\chi_l(t) \sin(\pi n t / l)| \le |\phi_x(t)|$ on $[l - \eta, l]$.
- **Dirichlet integral decomposition**:
  - `Papers.arxiv_2311_16212.mul_inv_integral_scaledDirichletKernel_eq_add`: splitting
    $l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt = M_n^l(x) + N_n^l(x)$.
- **Lebesgue-type master estimate and boundedness**:
  - `Papers.arxiv_2311_16212.abs_mul_inv_integral_scaledDirichletKernel_le`: exact quantitative
    upper bound for $\bigl|l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt\bigr|$ in terms of the shifted
    difference integral, weighted $\phi_x$ integral, small-interval integral, and $\Phi_x(l) / l$.
  - `Papers.arxiv_2311_16212.tendsto_symmetricSecondDiffIntegral_div_atTop`: asymptotic decay
    $\Phi_x(l) / l \to 0$ as $l \to +\infty$ under $\Phi_x(h) = o(h)$.
  - `Papers.arxiv_2311_16212.isBounded_image_Icc_of_tendstoUniformlyOn_div`: local boundedness of
    $f$ on $[a, b]$ from uniform decay $\Phi_x(h) / h \to 0$ as $h \to +\infty$.
- **Integration by parts**:
  - `Papers.arxiv_2311_16212.mul_integral_abs_symmetricSecondDiff_div_sq` and
    `Papers.arxiv_2311_16212.eta_mul_integral_abs_symmetricSecondDiff_div_sq`: integration by
    parts identity for $\eta \int_\eta^l |\phi_{x_0}(t)| t^{-2}\,dt$.

## Source correspondence

- Kernel decomposition $M_n^l(x) + N_n^l(x)$ (`main.tex:95-100`):
  `Papers.arxiv_2311_16212.mul_inv_integral_scaledDirichletKernel_eq_add`.
- Eq. (3) (`main.tex:103`): `Papers.arxiv_2311_16212.abs_half_mul_cot_mul_sin_le`.
- Eq. (4) (`main.tex:107`): `Papers.arxiv_2311_16212.abs_dirichletCotTerm_mul_sin_le_of_le_half`,
  `Papers.arxiv_2311_16212.abs_dirichletCotTerm_mul_sin_le`.
- Eqs. (5)-(6) (`main.tex:110-124`):
  `Papers.arxiv_2311_16212.abs_mul_inv_integral_scaledDirichletKernel_le`,
  `Papers.arxiv_2311_16212.tendsto_symmetricSecondDiffIntegral_div_atTop`,
  `Papers.arxiv_2311_16212.isBounded_image_Icc_of_tendstoUniformlyOn_div`.
- Integration by parts (`main.tex:144`):
  `Papers.arxiv_2311_16212.mul_integral_abs_symmetricSecondDiff_div_sq`,
  `Papers.arxiv_2311_16212.eta_mul_integral_abs_symmetricSecondDiff_div_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_16212

open MeasureTheory Filter
open scoped Topology

noncomputable section

private lemma abs_sin_nat_mul_le (k : ℕ) (θ : ℝ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : (((k + 1 : ℕ) : ℝ) * θ) = (k : ℝ) * θ + θ := by
      push_cast
      ring
    rw [hadd, Real.sin_add]
    have htri :
        |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ| ≤
          |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| +
            |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
      simpa only [abs_mul] using
        abs_add_le (Real.sin ((k : ℝ) * θ) * Real.cos θ)
          (Real.cos ((k : ℝ) * θ) * Real.sin θ)
    have hc1 : |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| ≤ (k : ℝ) * |Real.sin θ| := by
      calc
        |Real.sin ((k : ℝ) * θ)| * |Real.cos θ|
            ≤ |Real.sin ((k : ℝ) * θ)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
        _ = |Real.sin ((k : ℝ) * θ)| := mul_one _
        _ ≤ (k : ℝ) * |Real.sin θ| := ih
    have hc2 : |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| ≤ 1 * |Real.sin θ| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((k : ℝ) * θ)) (abs_nonneg _)
    calc
      |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
          ≤ |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| +
              |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := htri
      _ ≤ (k : ℝ) * |Real.sin θ| + 1 * |Real.sin θ| := add_le_add hc1 hc2
      _ = ((k + 1 : ℕ) : ℝ) * |Real.sin θ| := by
        push_cast
        ring

/-- Uniform pointwise estimate
$\bigl|\frac{1}{2} \cot(\pi t / (2l)) \sin(\pi n t / l)\bigr| \le n \pi$ for every $l > 0$,
$n \in \mathbb{N}$, and $t \in \mathbb{R}$. -/
theorem abs_half_mul_cot_mul_sin_le {l : ℝ} (hl : 0 < l) (n : ℕ) (t : ℝ) :
    |(1 / 2 : ℝ) * Real.cot (Real.pi * t / (2 * l)) *
      Real.sin (Real.pi * (n : ℝ) * t / l)| ≤ (n : ℝ) * Real.pi := by
  let θ : ℝ := Real.pi * t / (2 * l)
  by_cases hsin : Real.sin θ = 0
  · have hcot : Real.cot θ = 0 := by rw [Real.cot_eq_cos_div_sin, hsin, div_zero]
    change |(1 / 2 : ℝ) * Real.cot θ * Real.sin (Real.pi * (n : ℝ) * t / l)| ≤ (n : ℝ) * Real.pi
    rw [hcot, mul_zero, zero_mul, abs_zero]
    positivity
  · have hsin_pos : 0 < |Real.sin θ| := abs_pos.mpr hsin
    have hmul : Real.pi * (n : ℝ) * t / l = ((2 * n : ℕ) : ℝ) * θ := by
      dsimp only [θ]
      push_cast
      field_simp [hl.ne']
    have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
    have hbound : |(1 / 2 : ℝ) * Real.cot θ * Real.sin (Real.pi * (n : ℝ) * t / l)| ≤ (n : ℝ) := by
      rw [hmul, Real.cot_eq_cos_div_sin, abs_mul, abs_mul, h12, abs_div]
      calc
        (1 / 2 : ℝ) * (|Real.cos θ| / |Real.sin θ|) * |Real.sin (((2 * n : ℕ) : ℝ) * θ)|
            ≤ (1 / 2 : ℝ) * (1 / |Real.sin θ|) * (((2 * n : ℕ) : ℝ) * |Real.sin θ|) := by
              gcongr
              · exact Real.abs_cos_le_one θ
              · exact abs_sin_nat_mul_le (2 * n) θ
        _ = (n : ℝ) := by
          push_cast
          field_simp [hsin_pos.ne']
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    calc
      |(1 / 2 : ℝ) * Real.cot (Real.pi * t / (2 * l)) *
          Real.sin (Real.pi * (n : ℝ) * t / l)|
          ≤ (n : ℝ) := hbound
      _ = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * Real.pi := mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg n)

private lemma abs_dirichletCotTerm_mul_sin_le_mul_pi (f : ℝ → ℝ) {l : ℝ} (hl : 0 < l)
    (n : ℕ) (x t : ℝ) :
    |dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)| ≤
      ((n : ℝ) * Real.pi) * |symmetricSecondDiff f x t| := by
  rw [dirichletCotTerm_apply]
  have hsplit :
      (1 / 2 : ℝ) * symmetricSecondDiff f x t * Real.cot (Real.pi * t / (2 * l)) *
          Real.sin (Real.pi * (n : ℝ) * t / l) =
        symmetricSecondDiff f x t *
          ((1 / 2 : ℝ) * Real.cot (Real.pi * t / (2 * l)) *
            Real.sin (Real.pi * (n : ℝ) * t / l)) := by
    ring
  rw [hsplit, abs_mul, mul_comm ((n : ℝ) * Real.pi)]
  exact mul_le_mul_of_nonneg_left (abs_half_mul_cot_mul_sin_le hl n t) (abs_nonneg _)

private lemma intervalIntegrable_dirichletCotTerm_mul_sin {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l : ℝ} (hl : 0 < l) (n : ℕ) (x a b : ℝ) :
    IntervalIntegrable
      (fun t ↦ dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)) volume a b := by
  have hmeas_cot : Measurable (fun t : ℝ ↦ Real.cot (Real.pi * t / (2 * l))) := by
    have hcot : Real.cot = fun θ ↦ Real.cos θ / Real.sin θ := funext Real.cot_eq_cos_div_sin
    rw [hcot]
    exact (Real.continuous_cos.measurable.div Real.continuous_sin.measurable).comp
      ((measurable_const.mul measurable_id).div_const (2 * l))
  have hmeas_sin : Measurable (fun t : ℝ ↦ Real.sin (Real.pi * (n : ℝ) * t / l)) :=
    Real.continuous_sin.measurable.comp ((measurable_const.mul measurable_id).div_const l)
  have haesm_phi :
      AEStronglyMeasurable (symmetricSecondDiff f x) (volume.restrict (Set.uIoc a b)) :=
    (intervalIntegrable_symmetricSecondDiff hf x a b).aestronglyMeasurable_restrict_uIoc
  have haesm : AEStronglyMeasurable
      (fun t ↦ dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l))
      (volume.restrict (Set.uIoc a b)) := by
    simp only [dirichletCotTerm_apply]
    exact ((aestronglyMeasurable_const.mul haesm_phi).mul
      hmeas_cot.aestronglyMeasurable).mul hmeas_sin.aestronglyMeasurable
  refine ((intervalIntegrable_abs_symmetricSecondDiff hf x a b).const_mul
    ((n : ℝ) * Real.pi)).mono_fun' haesm (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs]
  exact abs_dirichletCotTerm_mul_sin_le_mul_pi f hl n x t

private lemma abs_integral_dirichletCotTerm_mul_sin_le {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l : ℝ} (hl : 0 < l) (n : ℕ) (x : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    |∫ t in a..b, dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)| ≤
      ((n : ℝ) * Real.pi) * ∫ t in a..b, |symmetricSecondDiff f x t| := by
  have hg_int := intervalIntegrable_dirichletCotTerm_mul_sin hf hl n x a b
  rw [← intervalIntegral.integral_const_mul]
  calc
    |∫ t in a..b, dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)|
        ≤ ∫ t in a..b, |dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, ((n : ℝ) * Real.pi) * |symmetricSecondDiff f x t| :=
      intervalIntegral.integral_mono_on hab hg_int.norm
        ((intervalIntegrable_abs_symmetricSecondDiff hf x a b).const_mul _)
        fun t _ ↦ abs_dirichletCotTerm_mul_sin_le_mul_pi f hl n x t

/-- Decomposition of the scaled Dirichlet integral into its cotangent-sine and cosine parts:
$l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt = M_n^l(x) + N_n^l(x)$. -/
theorem mul_inv_integral_scaledDirichletKernel_eq_add {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l : ℝ} (hl : 0 < l) (n : ℕ) (x : ℝ) :
    l⁻¹ * (∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l n t) =
      dirichletSinIntegral f l n x + dirichletCosIntegral f l n x := by
  have hcongr :
      (∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l n t) =
        ∫ t in (0 : ℝ)..l,
          (dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l) +
            (1 / 2 : ℝ) * (symmetricSecondDiff f x t * Real.cos (Real.pi * (n : ℝ) * t / l))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hl.le] at ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp only [symmetricSecondDiff_zero_right, zero_mul, mul_zero,
        dirichletCotTerm_apply, add_zero]
    · have hθ : Real.pi * t / (2 * l) ∈ Set.Ioo 0 Real.pi := by
        constructor
        · positivity
        · have hle : Real.pi * t / (2 * l) ≤ Real.pi / 2 := by
            calc
              Real.pi * t / (2 * l) ≤ Real.pi * l / (2 * l) := by gcongr; exact ht.2
              _ = Real.pi / 2 := by field_simp [hl.ne']
          linarith [Real.pi_pos]
      have hsin : Real.sin (Real.pi * t / (2 * l)) ≠ 0 :=
        (Real.sin_pos_of_mem_Ioo hθ).ne'
      rw [scaledDirichletKernel_eq_cot_sin_add_cos n hsin, dirichletCotTerm_apply]
      ring
  have hint_sin : IntervalIntegrable
      (fun t ↦ dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)) volume 0 l :=
    intervalIntegrable_dirichletCotTerm_mul_sin hf hl n x 0 l
  have hint_cos : IntervalIntegrable
      (fun t ↦ symmetricSecondDiff f x t * Real.cos (Real.pi * (n : ℝ) * t / l)) volume 0 l :=
    (intervalIntegrable_symmetricSecondDiff hf x 0 l).mul_continuousOn
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const l)).continuousOn
  rw [hcongr, intervalIntegral.integral_add hint_sin (hint_cos.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul, mul_add, dirichletSinIntegral_apply,
    dirichletCosIntegral_apply]
  congr 1
  have hinv : l⁻¹ * (1 / 2 : ℝ) = (2 * l)⁻¹ := by field_simp [hl.ne']
  rw [← mul_assoc, hinv]

/-- Near-endpoint bound for $\chi_l(t) \sin(\pi n t / l)$ on $[l - \eta, l]$ whenever
$\eta \le l / 2$ and $l > 0$. -/
theorem abs_dirichletCotTerm_mul_sin_le_of_le_half (f : ℝ → ℝ) {l η : ℝ} (hl : 0 < l)
    (hη : η ≤ l / 2) (n : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (l - η) l) :
    |dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)| ≤
      |symmetricSecondDiff f x t| := by
  let θ : ℝ := Real.pi * t / (2 * l)
  have htl_half : l / 2 ≤ t := by linarith [ht.1]
  have hθ_lo : Real.pi / 4 ≤ θ := by
    dsimp only [θ]
    calc
      Real.pi / 4 = Real.pi * (l / 2) / (2 * l) := by field_simp [hl.ne']; norm_num
      _ ≤ Real.pi * t / (2 * l) := by gcongr
  have hθ_hi : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    calc
      Real.pi * t / (2 * l) ≤ Real.pi * l / (2 * l) := by gcongr; exact ht.2
      _ = Real.pi / 2 := by field_simp [hl.ne']
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_hi⟩
  have hcos_le_sin : Real.cos θ ≤ Real.sin θ := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_hi
      (by linarith)
  have hcot_abs : |Real.cot θ| ≤ 1 := by
    rw [Real.cot_eq_cos_div_sin, abs_of_nonneg (div_nonneg hcos_nonneg hsin_pos.le)]
    exact (div_le_one hsin_pos).mpr hcos_le_sin
  rw [dirichletCotTerm_apply]
  have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
  have hmul :
      |(1 / 2 : ℝ) * symmetricSecondDiff f x t * Real.cot θ *
          Real.sin (Real.pi * (n : ℝ) * t / l)| =
        |symmetricSecondDiff f x t| *
          ((1 / 2 : ℝ) * |Real.cot θ| * |Real.sin (Real.pi * (n : ℝ) * t / l)|) := by
    rw [abs_mul, abs_mul, abs_mul, h12]
    ring
  change |(1 / 2 : ℝ) * symmetricSecondDiff f x t * Real.cot θ *
      Real.sin (Real.pi * (n : ℝ) * t / l)| ≤ |symmetricSecondDiff f x t|
  rw [hmul]
  calc
    |symmetricSecondDiff f x t| *
        ((1 / 2 : ℝ) * |Real.cot θ| * |Real.sin (Real.pi * (n : ℝ) * t / l)|)
        ≤ |symmetricSecondDiff f x t| * ((1 / 2 : ℝ) * 1 * 1) := by
          gcongr
          exact Real.abs_sin_le_one _
    _ ≤ |symmetricSecondDiff f x t| := by linarith [abs_nonneg (symmetricSecondDiff f x t)]

/-- Near-endpoint bound $|\chi_l(t) \sin(\pi n t / l)| \le |\phi_x(t)|$ on $[l - l / n, l]$ for
every $l > 0$ and $n \in \mathbb{N}$. -/
theorem abs_dirichletCotTerm_mul_sin_le (f : ℝ → ℝ) {l : ℝ} (hl : 0 < l) (n : ℕ) (x : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (l - l / (n : ℝ)) l) :
    |dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)| ≤
      |symmetricSecondDiff f x t| := by
  rcases n with _ | _ | m
  · simp
  · rcases ht.1.eq_or_lt with h0 | ht_pos
    · have ht0 : t = 0 := by linarith
      simp [ht0]
    · have ht_pos' : 0 < t := by linarith
      let θ : ℝ := Real.pi * t / (2 * l)
      have hθ_lo : 0 < θ := by dsimp only [θ]; positivity
      have hθ_hi : θ ≤ Real.pi / 2 := by
        dsimp only [θ]
        calc
          Real.pi * t / (2 * l) ≤ Real.pi * l / (2 * l) := by gcongr; exact ht.2
          _ = Real.pi / 2 := by field_simp [hl.ne']
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_mem_Ioo ⟨hθ_lo, by linarith [Real.pi_pos]⟩
      have hang : Real.pi * ((1 : ℕ) : ℝ) * t / l = 2 * θ := by
        dsimp only [θ]
        push_cast
        field_simp [hl.ne']
      rw [dirichletCotTerm_apply, hang, Real.sin_two_mul]
      have hid :
          (1 / 2 : ℝ) * symmetricSecondDiff f x t * Real.cot θ * (2 * Real.sin θ * Real.cos θ) =
            symmetricSecondDiff f x t * (Real.cos θ ^ 2) := by
        rw [Real.cot_eq_cos_div_sin]
        field_simp [hsin_pos.ne']
      change |(1 / 2 : ℝ) * symmetricSecondDiff f x t * Real.cot θ *
          (2 * Real.sin θ * Real.cos θ)| ≤ |symmetricSecondDiff f x t|
      rw [hid, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ))]
      calc
        |symmetricSecondDiff f x t| * Real.cos θ ^ 2
            ≤ |symmetricSecondDiff f x t| * 1 :=
              mul_le_mul_of_nonneg_left (Real.cos_sq_le_one θ) (abs_nonneg _)
        _ = |symmetricSecondDiff f x t| := mul_one _
  · have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hη : l / ((m + 2 : ℕ) : ℝ) ≤ l / 2 :=
      div_le_div_of_nonneg_left hl.le zero_lt_two hm
    exact abs_dirichletCotTerm_mul_sin_le_of_le_half f hl hη (m + 2) x ht

private lemma abs_dirichletCosIntegral_le {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l : ℝ} (hl : 0 < l) (n : ℕ) (x : ℝ) :
    |dirichletCosIntegral f l n x| ≤ symmetricSecondDiffIntegral f x l / (2 * l) := by
  rw [dirichletCosIntegral_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  have hint_cos : IntervalIntegrable
      (fun t ↦ symmetricSecondDiff f x t * Real.cos (Real.pi * (n : ℝ) * t / l)) volume 0 l :=
    (intervalIntegrable_symmetricSecondDiff hf x 0 l).mul_continuousOn
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const l)).continuousOn
  have hint_abs : IntervalIntegrable (fun t ↦ |symmetricSecondDiff f x t|) volume 0 l :=
    intervalIntegrable_abs_symmetricSecondDiff hf x 0 l
  have hmono :
      |∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * Real.cos (Real.pi * (n : ℝ) * t / l)| ≤
        ∫ t in (0 : ℝ)..l, |symmetricSecondDiff f x t| := by
    calc
      |∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * Real.cos (Real.pi * (n : ℝ) * t / l)|
          ≤ ∫ t in (0 : ℝ)..l,
              |symmetricSecondDiff f x t * Real.cos (Real.pi * (n : ℝ) * t / l)| :=
            intervalIntegral.abs_integral_le_integral_abs hl.le
      _ ≤ ∫ t in (0 : ℝ)..l, |symmetricSecondDiff f x t| := by
        refine intervalIntegral.integral_mono_on hl.le hint_cos.norm hint_abs fun t _ ↦ ?_
        rw [abs_mul]
        calc
          |symmetricSecondDiff f x t| * |Real.cos (Real.pi * (n : ℝ) * t / l)|
              ≤ |symmetricSecondDiff f x t| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |symmetricSecondDiff f x t| := mul_one _
  rw [symmetricSecondDiffIntegral_apply, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (by linarith))

private lemma abs_cot_le_div {l t : ℝ} (hl : 0 < l) (ht0 : 0 < t) (htl : t ≤ l) :
    |Real.cot (Real.pi * t / (2 * l))| ≤ l / t := by
  let θ : ℝ := Real.pi * t / (2 * l)
  have hθ0 : 0 < θ := by dsimp only [θ]; positivity
  have hθ_hi : θ ≤ Real.pi / 2 := by
    dsimp only [θ]
    calc
      Real.pi * t / (2 * l) ≤ Real.pi * l / (2 * l) := by gcongr
      _ = Real.pi / 2 := by field_simp [hl.ne']
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ0, by linarith [Real.pi_pos]⟩
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_hi⟩
  have hjordan : t / l ≤ Real.sin θ := by
    have hmul := Real.mul_le_sin hθ0.le hθ_hi
    have heq : (2 / Real.pi) * θ = t / l := by
      dsimp only [θ]
      field_simp [hl.ne', Real.pi_pos.ne']
    rwa [heq] at hmul
  have htl_pos : 0 < t / l := div_pos ht0 hl
  change |Real.cot θ| ≤ l / t
  rw [Real.cot_eq_cos_div_sin, abs_of_nonneg (div_nonneg hcos_nonneg hsin_pos.le)]
  calc
    Real.cos θ / Real.sin θ ≤ 1 / Real.sin θ :=
      div_le_div_of_nonneg_right (Real.cos_le_one θ) hsin_pos.le
    _ ≤ 1 / (t / l) := one_div_le_one_div_of_le htl_pos hjordan
    _ = l / t := one_div_div t l

private lemma abs_cot_sub_cot_le {l η t : ℝ} (hl : 0 < l) (hη : 0 < η) (htη : η ≤ t)
    (htl : t + η ≤ l) :
    |Real.cot (Real.pi * t / (2 * l)) - Real.cot (Real.pi * (t + η) / (2 * l))| ≤
      (Real.pi / 2) * η * l / t ^ 2 := by
  let θ₁ : ℝ := Real.pi * t / (2 * l)
  let θ₂ : ℝ := Real.pi * (t + η) / (2 * l)
  have ht0 : 0 < t := lt_of_lt_of_le hη htη
  have hθ₁_pos : 0 < θ₁ := by dsimp only [θ₁]; positivity
  have hθ₂_pos : 0 < θ₂ := by dsimp only [θ₂]; positivity
  have hθ₂_hi : θ₂ ≤ Real.pi / 2 := by
    dsimp only [θ₂]
    calc
      Real.pi * (t + η) / (2 * l) ≤ Real.pi * l / (2 * l) := by gcongr
      _ = Real.pi / 2 := by field_simp [hl.ne']
  have hθ₁_lt : θ₁ < θ₂ := by
    dsimp only [θ₁, θ₂]
    gcongr
    linarith
  have hsin₁ : 0 < Real.sin θ₁ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ₁_pos, by linarith [Real.pi_pos]⟩
  have hsin₂ : 0 < Real.sin θ₂ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ₂_pos, by linarith [Real.pi_pos]⟩
  have hsub_eq : Real.cot θ₁ - Real.cot θ₂ =
      Real.sin (θ₂ - θ₁) / (Real.sin θ₁ * Real.sin θ₂) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
    field_simp [hsin₁.ne', hsin₂.ne']
  have hdiff_pos : 0 < θ₂ - θ₁ := sub_pos.mpr hθ₁_lt
  have hdiff_lt_pi : θ₂ - θ₁ < Real.pi := by linarith [Real.pi_pos]
  have hsin_diff_pos : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_mem_Ioo ⟨hdiff_pos, hdiff_lt_pi⟩
  have hsin_diff_le : Real.sin (θ₂ - θ₁) ≤ Real.pi * η / (2 * l) := by
    calc
      Real.sin (θ₂ - θ₁) ≤ θ₂ - θ₁ := Real.sin_le hdiff_pos.le
      _ = Real.pi * η / (2 * l) := by dsimp only [θ₁, θ₂]; ring
  have hj₁ : t / l ≤ Real.sin θ₁ := by
    have hmul := Real.mul_le_sin hθ₁_pos.le (by linarith)
    have heq : (2 / Real.pi) * θ₁ = t / l := by
      dsimp only [θ₁]
      field_simp [hl.ne', Real.pi_pos.ne']
    rwa [heq] at hmul
  have hj₂ : t / l ≤ Real.sin θ₂ := by
    have hmul := Real.mul_le_sin hθ₂_pos.le hθ₂_hi
    have heq : (2 / Real.pi) * θ₂ = (t + η) / l := by
      dsimp only [θ₂]
      field_simp [hl.ne', Real.pi_pos.ne']
    have htl : t / l ≤ (t + η) / l := by gcongr; linarith
    linarith [heq]
  have htl_pos : 0 < t / l := div_pos ht0 hl
  have hprod_le : (t / l) * (t / l) ≤ Real.sin θ₁ * Real.sin θ₂ :=
    mul_le_mul hj₁ hj₂ htl_pos.le hsin₁.le
  change |Real.cot θ₁ - Real.cot θ₂| ≤ (Real.pi / 2) * η * l / t ^ 2
  rw [hsub_eq, abs_of_nonneg (div_nonneg hsin_diff_pos.le (mul_pos hsin₁ hsin₂).le)]
  calc
    Real.sin (θ₂ - θ₁) / (Real.sin θ₁ * Real.sin θ₂)
        ≤ (Real.pi * η / (2 * l)) / ((t / l) * (t / l)) :=
          div_le_div₀ (by positivity) hsin_diff_le (mul_pos htl_pos htl_pos) hprod_le
    _ = (Real.pi / 2) * η * l / t ^ 2 := by
      field_simp [hl.ne', ht0.ne']

private lemma intervalIntegrable_abs_symmetricSecondDiff_sub_div {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {η l : ℝ} (hη : 0 < η) (hηl : η ≤ l) (x : ℝ) :
    IntervalIntegrable
      (fun t ↦ |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t)
      volume η l := by
  have h1 : IntervalIntegrable (symmetricSecondDiff f x) volume η l :=
    intervalIntegrable_symmetricSecondDiff hf x η l
  have h2 : IntervalIntegrable (fun t ↦ symmetricSecondDiff f x (t + η)) volume η l := by
    simpa only [add_sub_cancel_right] using
      (intervalIntegrable_symmetricSecondDiff hf x (η + η) (l + η)).comp_add_right η
  have hdiff : IntervalIntegrable
      (fun t ↦ |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)|) volume η l :=
    (h1.sub h2).norm
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.uIcc η l) := by
    rw [Set.uIcc_of_le hηl]
    exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le hη ht.1)
  simpa only [div_eq_mul_inv] using hdiff.mul_continuousOn hcont

private lemma intervalIntegrable_abs_symmetricSecondDiff_div_sq {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {η l : ℝ} (hη : 0 < η) (hηl : η ≤ l) (x : ℝ) :
    IntervalIntegrable (fun t ↦ |symmetricSecondDiff f x t| / t ^ 2) volume η l := by
  have habs : IntervalIntegrable (fun t ↦ |symmetricSecondDiff f x t|) volume η l :=
    intervalIntegrable_abs_symmetricSecondDiff hf x η l
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc η l) := by
    rw [Set.uIcc_of_le hηl]
    refine (continuousOn_pow 2).inv₀ fun t ht ↦ ?_
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hη ht.1))
  simpa only [div_eq_mul_inv] using habs.mul_continuousOn hcont

private lemma abs_dirichletSinIntegral_le_of_two_le {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    |dirichletSinIntegral f l n x| ≤
      (Real.pi / 2) *
        (∫ t in (l / (n : ℝ))..l,
          |symmetricSecondDiff f x t -
            symmetricSecondDiff f x (t + l / (n : ℝ))| / t) +
      (l / (n : ℝ)) *
        (∫ t in (l / (n : ℝ))..l, |symmetricSecondDiff f x t| / t ^ 2) +
      Real.pi * (l / (n : ℝ))⁻¹ *
        (∫ t in (0 : ℝ)..(2 * (l / (n : ℝ))), |symmetricSecondDiff f x t|) +
      symmetricSecondDiffIntegral f x l / (2 * l) := by
  let η : ℝ := l / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη_pos : 0 < η := div_pos hl hn_pos
  have h2η_le : 2 * η ≤ l := by
    dsimp only [η]
    rw [mul_div_assoc', div_le_iff₀ hn_pos]
    linarith [mul_le_mul_of_nonneg_left hn2 hl.le]
  have hη_le_sub : η ≤ l - η := by linarith
  have hsub_le_l : l - η ≤ l := by linarith
  have hη_le_l : η ≤ l := by linarith
  let g : ℝ → ℝ := fun t ↦ dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)
  let h : ℝ → ℝ := fun t ↦ dirichletCotTerm f l x (t + η) * Real.sin (Real.pi * (n : ℝ) * t / l)
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b ↦ intervalIntegrable_dirichletCotTerm_mul_sin hf hl n x a b
  have hsin_shift : ∀ t : ℝ,
      Real.sin (Real.pi * (n : ℝ) * (t + η) / l) = -Real.sin (Real.pi * (n : ℝ) * t / l) := by
    intro t
    have hang : Real.pi * (n : ℝ) * (t + η) / l = Real.pi * (n : ℝ) * t / l + Real.pi := by
      dsimp only [η]
      field_simp [hl.ne', hn_pos.ne']
    rw [hang, Real.sin_add_pi]
  have hh_eq : ∀ t : ℝ, h t = -g (t + η) := by
    intro t
    dsimp only [h, g]
    rw [hsin_shift t, mul_neg, neg_neg]
  have hh_int : ∀ a b : ℝ, IntervalIntegrable h volume a b := by
    intro a b
    have hcomp : IntervalIntegrable (fun t ↦ g (t + η)) volume a b := by
      simpa only [add_sub_cancel_right] using (hg_int (a + η) (b + η)).comp_add_right η
    have hfun : h = -fun t ↦ g (t + η) := funext hh_eq
    rw [hfun]
    exact hcomp.neg
  have hshift_eta_l : ∫ t in η..l, g t = -∫ t in (0 : ℝ)..(l - η), h t := by
    have hcomp := intervalIntegral.integral_comp_add_right g η (a := 0) (b := l - η)
    rw [zero_add, sub_add_cancel] at hcomp
    rw [← hcomp]
    calc
      ∫ t in (0 : ℝ)..(l - η), g (t + η)
          = ∫ t in (0 : ℝ)..(l - η), -h t := by
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            dsimp only [h, g]
            rw [hsin_shift t]
            ring
      _ = -∫ t in (0 : ℝ)..(l - η), h t := intervalIntegral.integral_neg
  have hshift_0_eta : ∫ t in (0 : ℝ)..η, h t = -∫ u in η..(2 * η), g u := by
    have hcomp := intervalIntegral.integral_comp_add_right g η (a := 0) (b := η)
    have heq2 : η + η = 2 * η := by ring
    rw [zero_add, heq2] at hcomp
    calc
      ∫ t in (0 : ℝ)..η, h t
          = ∫ t in (0 : ℝ)..η, -g (t + η) :=
            intervalIntegral.integral_congr fun t _ ↦ hh_eq t
      _ = -∫ t in (0 : ℝ)..η, g (t + η) := intervalIntegral.integral_neg
      _ = -∫ u in η..(2 * η), g u := by rw [hcomp]
  have hsplit_0l : ∫ t in (0 : ℝ)..l, g t =
      (∫ t in (0 : ℝ)..η, g t) +
        (1 / 2 : ℝ) * (∫ t in η..(l - η), (g t - h t)) +
        (1 / 2 : ℝ) * (∫ t in (l - η)..l, g t) +
        (1 / 2 : ℝ) * (∫ u in η..(2 * η), g u) := by
    have h0l : ∫ t in (0 : ℝ)..l, g t = (∫ t in (0 : ℝ)..η, g t) + ∫ t in η..l, g t :=
      (intervalIntegral.integral_add_adjacent_intervals (hg_int 0 η) (hg_int η l)).symm
    have hηl : ∫ t in η..l, g t =
        (∫ t in η..(l - η), g t) + ∫ t in (l - η)..l, g t :=
      (intervalIntegral.integral_add_adjacent_intervals (hg_int η (l - η))
        (hg_int (l - η) l)).symm
    have h0sub : ∫ t in (0 : ℝ)..(l - η), h t =
        (∫ t in (0 : ℝ)..η, h t) + ∫ t in η..(l - η), h t :=
      (intervalIntegral.integral_add_adjacent_intervals (hh_int 0 η)
        (hh_int η (l - η))).symm
    have hsub_int : ∫ t in η..(l - η), (g t - h t) =
        (∫ t in η..(l - η), g t) - ∫ t in η..(l - η), h t :=
      intervalIntegral.integral_sub (hg_int η (l - η)) (hh_int η (l - η))
    linarith [h0l, hηl, h0sub, hsub_int, hshift_eta_l, hshift_0_eta]
  have hM_eq : dirichletSinIntegral f l n x =
      l⁻¹ * (∫ t in (0 : ℝ)..η, g t) +
        (1 / 2 : ℝ) * l⁻¹ * (∫ t in η..(l - η), (g t - h t)) +
        (1 / 2 : ℝ) * l⁻¹ * (∫ t in (l - η)..l, g t) +
        (1 / 2 : ℝ) * l⁻¹ * (∫ u in η..(2 * η), g u) := by
    rw [dirichletSinIntegral_apply]
    change l⁻¹ * (∫ t in (0 : ℝ)..l, g t) = _
    rw [hsplit_0l]
    ring
  have hbound_0eta :
      |l⁻¹ * (∫ t in (0 : ℝ)..η, g t)| ≤
        Real.pi * η⁻¹ * ∫ t in (0 : ℝ)..η, |symmetricSecondDiff f x t| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hl.le)]
    have hmono := abs_integral_dirichletCotTerm_mul_sin_le hf hl n x hη_pos.le
    have hcoeff : l⁻¹ * ((n : ℝ) * Real.pi) = Real.pi * η⁻¹ := by
      dsimp only [η]
      field_simp [hl.ne', hn_pos.ne']
    calc
      l⁻¹ * |∫ t in (0 : ℝ)..η, g t|
          ≤ l⁻¹ * (((n : ℝ) * Real.pi) * ∫ t in (0 : ℝ)..η, |symmetricSecondDiff f x t|) :=
            mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hl.le)
      _ = Real.pi * η⁻¹ * ∫ t in (0 : ℝ)..η, |symmetricSecondDiff f x t| := by
        rw [← mul_assoc, hcoeff]
  have hbound_eta2eta :
      |(1 / 2 : ℝ) * l⁻¹ * (∫ u in η..(2 * η), g u)| ≤
        Real.pi * η⁻¹ * ∫ u in η..(2 * η), |symmetricSecondDiff f x u| := by
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * l⁻¹ := by positivity
    rw [abs_mul, abs_of_nonneg hnonneg]
    have hle : η ≤ 2 * η := by linarith
    have hmono := abs_integral_dirichletCotTerm_mul_sin_le hf hl n x hle
    have hcoeff : (1 / 2 : ℝ) * l⁻¹ * ((n : ℝ) * Real.pi) ≤ Real.pi * η⁻¹ := by
      have heq : (1 / 2 : ℝ) * l⁻¹ * ((n : ℝ) * Real.pi) = (1 / 2 : ℝ) * (Real.pi * η⁻¹) := by
        dsimp only [η]
        field_simp [hl.ne', hn_pos.ne']
      rw [heq]
      have hpi_eta : 0 ≤ Real.pi * η⁻¹ := by positivity
      linarith
    calc
      (1 / 2 : ℝ) * l⁻¹ * |∫ u in η..(2 * η), g u|
          ≤ (1 / 2 : ℝ) * l⁻¹ *
              (((n : ℝ) * Real.pi) * ∫ u in η..(2 * η), |symmetricSecondDiff f x u|) :=
            mul_le_mul_of_nonneg_left hmono hnonneg
      _ = ((1 / 2 : ℝ) * l⁻¹ * ((n : ℝ) * Real.pi)) *
            ∫ u in η..(2 * η), |symmetricSecondDiff f x u| := by ring
      _ ≤ (Real.pi * η⁻¹) * ∫ u in η..(2 * η), |symmetricSecondDiff f x u| :=
        mul_le_mul_of_nonneg_right hcoeff
          (intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _)
  have hbound_tail :
      |(1 / 2 : ℝ) * l⁻¹ * (∫ t in (l - η)..l, g t)| ≤
        symmetricSecondDiffIntegral f x l / (2 * l) := by
    have hcoeff : (1 / 2 : ℝ) * l⁻¹ = (2 * l)⁻¹ := by field_simp [hl.ne']
    have hnonneg : 0 ≤ (2 * l)⁻¹ := by positivity
    rw [hcoeff, abs_mul, abs_of_nonneg hnonneg]
    have hmono : |∫ t in (l - η)..l, g t| ≤
        ∫ t in (l - η)..l, |symmetricSecondDiff f x t| := by
      calc
        |∫ t in (l - η)..l, g t| ≤ ∫ t in (l - η)..l, |g t| :=
          intervalIntegral.abs_integral_le_integral_abs hsub_le_l
        _ ≤ ∫ t in (l - η)..l, |symmetricSecondDiff f x t| :=
          intervalIntegral.integral_mono_on hsub_le_l (hg_int (l - η) l).norm
            (intervalIntegrable_abs_symmetricSecondDiff hf x (l - η) l)
            fun t ht ↦ abs_dirichletCotTerm_mul_sin_le f hl n x ht
    have hmono_0l : ∫ t in (l - η)..l, |symmetricSecondDiff f x t| ≤
        symmetricSecondDiffIntegral f x l := by
      rw [symmetricSecondDiffIntegral_apply]
      exact intervalIntegral.integral_mono_interval (by linarith) hsub_le_l le_rfl
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (intervalIntegrable_abs_symmetricSecondDiff hf x 0 l)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hmono.trans hmono_0l) hnonneg
  have hint_diff : IntervalIntegrable
      (fun t ↦ |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t)
      volume η l :=
    intervalIntegrable_abs_symmetricSecondDiff_sub_div hf hη_pos hη_le_l x
  have hint_sq : IntervalIntegrable (fun t ↦ |symmetricSecondDiff f x t| / t ^ 2) volume η l :=
    intervalIntegrable_abs_symmetricSecondDiff_div_sq hf hη_pos hη_le_l x
  have hbound_mid :
      |(1 / 2 : ℝ) * l⁻¹ * (∫ t in η..(l - η), (g t - h t))| ≤
        (Real.pi / 2) *
          (∫ t in η..l, |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) +
        η * (∫ t in η..l, |symmetricSecondDiff f x t| / t ^ 2) := by
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * l⁻¹ := by positivity
    rw [abs_mul, abs_of_nonneg hnonneg]
    have hint_gh : IntervalIntegrable (fun t ↦ g t - h t) volume η (l - η) :=
      (hg_int η (l - η)).sub (hh_int η (l - η))
    have hsub_set : Set.uIcc η (l - η) ⊆ Set.uIcc η l := by
      rw [Set.uIcc_of_le hη_le_sub, Set.uIcc_of_le hη_le_l]
      exact Set.Icc_subset_Icc_right hsub_le_l
    have hint_diff_sub : IntervalIntegrable
        (fun t ↦ |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t)
        volume η (l - η) :=
      hint_diff.mono_set hsub_set
    have hint_sq_sub : IntervalIntegrable
        (fun t ↦ |symmetricSecondDiff f x t| / t ^ 2) volume η (l - η) :=
      hint_sq.mono_set hsub_set
    have hint_maj : IntervalIntegrable
        (fun t ↦
          (Real.pi / 2) * (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) +
            η * (|symmetricSecondDiff f x t| / t ^ 2))
        volume η (l - η) :=
      (hint_diff_sub.const_mul (Real.pi / 2)).add (hint_sq_sub.const_mul η)
    have hpt : ∀ t ∈ Set.Icc η (l - η),
        (1 / 2 : ℝ) * l⁻¹ * |g t - h t| ≤
          (Real.pi / 2) * (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) +
            η * (|symmetricSecondDiff f x t| / t ^ 2) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hη_pos ht.1
      have htpl : t + η ≤ l := by linarith [ht.2]
      have ht_mid :
          g t - h t =
            (1 / 2 : ℝ) *
              ((symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)) *
                  Real.cot (Real.pi * (t + η) / (2 * l)) +
                symmetricSecondDiff f x t *
                  (Real.cot (Real.pi * t / (2 * l)) -
                    Real.cot (Real.pi * (t + η) / (2 * l)))) *
              Real.sin (Real.pi * (n : ℝ) * t / l) := by
        dsimp only [g, h]
        rw [dirichletCotTerm_apply, dirichletCotTerm_apply]
        ring
      have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
      have habs_gh :
          |g t - h t| ≤
            (1 / 2 : ℝ) *
              (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| *
                  |Real.cot (Real.pi * (t + η) / (2 * l))| +
                |symmetricSecondDiff f x t| *
                  |Real.cot (Real.pi * t / (2 * l)) -
                    Real.cot (Real.pi * (t + η) / (2 * l))|) := by
        rw [ht_mid, abs_mul, abs_mul, h12]
        calc
          (1 / 2 : ℝ) *
              |(symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)) *
                  Real.cot (Real.pi * (t + η) / (2 * l)) +
                symmetricSecondDiff f x t *
                  (Real.cot (Real.pi * t / (2 * l)) -
                    Real.cot (Real.pi * (t + η) / (2 * l)))| *
              |Real.sin (Real.pi * (n : ℝ) * t / l)|
              ≤ (1 / 2 : ℝ) *
                  (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| *
                      |Real.cot (Real.pi * (t + η) / (2 * l))| +
                    |symmetricSecondDiff f x t| *
                      |Real.cot (Real.pi * t / (2 * l)) -
                        Real.cot (Real.pi * (t + η) / (2 * l))|) * 1 := by
                gcongr
                · simpa only [abs_mul] using
                    abs_add_le
                      ((symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)) *
                        Real.cot (Real.pi * (t + η) / (2 * l)))
                      (symmetricSecondDiff f x t *
                        (Real.cot (Real.pi * t / (2 * l)) -
                          Real.cot (Real.pi * (t + η) / (2 * l))))
                · exact Real.abs_sin_le_one _
          _ = _ := mul_one _
      have hcot2 : |Real.cot (Real.pi * (t + η) / (2 * l))| ≤ l / t :=
        (abs_cot_le_div hl (by linarith) htpl).trans
          (div_le_div_of_nonneg_left hl.le ht_pos (by linarith))
      have hcot_diff := abs_cot_sub_cot_le hl hη_pos ht.1 htpl
      have hbound_gh :
          |g t - h t| ≤
            (1 / 2 : ℝ) *
              (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| * (l / t) +
                |symmetricSecondDiff f x t| * ((Real.pi / 2) * η * l / t ^ 2)) := by
        refine habs_gh.trans ?_
        gcongr
      have hstep1 :
          (1 / 2 : ℝ) * l⁻¹ * |g t - h t| ≤
            (1 / 4 : ℝ) *
                (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) +
              (Real.pi / 8) * η * (|symmetricSecondDiff f x t| / t ^ 2) := by
        calc
          (1 / 2 : ℝ) * l⁻¹ * |g t - h t|
              ≤ (1 / 2 : ℝ) * l⁻¹ * ((1 / 2 : ℝ) *
                  (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| * (l / t) +
                    |symmetricSecondDiff f x t| * ((Real.pi / 2) * η * l / t ^ 2))) :=
                mul_le_mul_of_nonneg_left hbound_gh hnonneg
          _ = (1 / 4 : ℝ) *
                  (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) +
                (Real.pi / 8) * η * (|symmetricSecondDiff f x t| / t ^ 2) := by
            field_simp [hl.ne']
            ring
      have h14_le : (1 / 4 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      have hpi8_le : Real.pi / 8 ≤ 1 := by linarith [Real.pi_lt_four]
      have hc1 :
          (1 / 4 : ℝ) *
              (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) ≤
            (Real.pi / 2) *
              (|symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) :=
        mul_le_mul_of_nonneg_right h14_le (div_nonneg (abs_nonneg _) ht_pos.le)
      have hc2 :
          (Real.pi / 8) * η * (|symmetricSecondDiff f x t| / t ^ 2) ≤
            η * (|symmetricSecondDiff f x t| / t ^ 2) := by
        rw [mul_assoc]
        calc
          (Real.pi / 8) * (η * (|symmetricSecondDiff f x t| / t ^ 2))
              ≤ 1 * (η * (|symmetricSecondDiff f x t| / t ^ 2)) :=
                mul_le_mul_of_nonneg_right hpi8_le
                  (mul_nonneg hη_pos.le (div_nonneg (abs_nonneg _) (sq_nonneg t)))
          _ = η * (|symmetricSecondDiff f x t| / t ^ 2) := one_mul _
      exact hstep1.trans (add_le_add hc1 hc2)
    have hint_mid :
        (1 / 2 : ℝ) * l⁻¹ * |∫ t in η..(l - η), (g t - h t)| ≤
          (Real.pi / 2) *
              (∫ t in η..(l - η),
                |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) +
            η * (∫ t in η..(l - η), |symmetricSecondDiff f x t| / t ^ 2) := by
      have hmono := intervalIntegral.integral_mono_on hη_le_sub
        (hint_gh.norm.const_mul ((1 / 2 : ℝ) * l⁻¹)) hint_maj hpt
      rw [intervalIntegral.integral_add (hint_diff_sub.const_mul (Real.pi / 2))
          (hint_sq_sub.const_mul η),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hmono
      calc
        (1 / 2 : ℝ) * l⁻¹ * |∫ t in η..(l - η), (g t - h t)|
            ≤ (1 / 2 : ℝ) * l⁻¹ * ∫ t in η..(l - η), |g t - h t| :=
              mul_le_mul_of_nonneg_left
                (intervalIntegral.abs_integral_le_integral_abs hη_le_sub) hnonneg
        _ ≤ _ := hmono
    have hext1 :
        ∫ t in η..(l - η),
            |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t ≤
          ∫ t in η..l,
            |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t :=
      intervalIntegral.integral_mono_interval le_rfl hη_le_sub hsub_le_l
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          div_nonneg (abs_nonneg _) (hη_pos.trans ht.1).le)
        hint_diff
    have hext2 :
        ∫ t in η..(l - η), |symmetricSecondDiff f x t| / t ^ 2 ≤
          ∫ t in η..l, |symmetricSecondDiff f x t| / t ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hη_le_sub hsub_le_l
        (Eventually.of_forall fun t ↦ div_nonneg (abs_nonneg _) (sq_nonneg t)) hint_sq
    calc
      (1 / 2 : ℝ) * l⁻¹ * |∫ t in η..(l - η), (g t - h t)|
          ≤ (Real.pi / 2) *
              (∫ t in η..(l - η),
                |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) +
            η * (∫ t in η..(l - η), |symmetricSecondDiff f x t| / t ^ 2) := hint_mid
      _ ≤ (Real.pi / 2) *
            (∫ t in η..l,
              |symmetricSecondDiff f x t - symmetricSecondDiff f x (t + η)| / t) +
          η * (∫ t in η..l, |symmetricSecondDiff f x t| / t ^ 2) := by
        gcongr
  have hsum_0_2eta :
      Real.pi * η⁻¹ * (∫ t in (0 : ℝ)..η, |symmetricSecondDiff f x t|) +
        Real.pi * η⁻¹ * (∫ u in η..(2 * η), |symmetricSecondDiff f x u|) =
        Real.pi * η⁻¹ * ∫ t in (0 : ℝ)..(2 * η), |symmetricSecondDiff f x t| := by
    rw [← mul_add,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_abs_symmetricSecondDiff hf x 0 η)
        (intervalIntegrable_abs_symmetricSecondDiff hf x η (2 * η))]
  rw [hM_eq]
  have htri :
      |l⁻¹ * (∫ t in (0 : ℝ)..η, g t) +
          (1 / 2 : ℝ) * l⁻¹ * (∫ t in η..(l - η), (g t - h t)) +
          (1 / 2 : ℝ) * l⁻¹ * (∫ t in (l - η)..l, g t) +
          (1 / 2 : ℝ) * l⁻¹ * (∫ u in η..(2 * η), g u)| ≤
        |l⁻¹ * (∫ t in (0 : ℝ)..η, g t)| +
          |(1 / 2 : ℝ) * l⁻¹ * (∫ t in η..(l - η), (g t - h t))| +
          |(1 / 2 : ℝ) * l⁻¹ * (∫ t in (l - η)..l, g t)| +
          |(1 / 2 : ℝ) * l⁻¹ * (∫ u in η..(2 * η), g u)| := by
    have h1 := abs_add_le
      (l⁻¹ * (∫ t in (0 : ℝ)..η, g t) +
        (1 / 2 : ℝ) * l⁻¹ * (∫ t in η..(l - η), (g t - h t)) +
        (1 / 2 : ℝ) * l⁻¹ * (∫ t in (l - η)..l, g t))
      ((1 / 2 : ℝ) * l⁻¹ * (∫ u in η..(2 * η), g u))
    have h2 := abs_add_le
      (l⁻¹ * (∫ t in (0 : ℝ)..η, g t) +
        (1 / 2 : ℝ) * l⁻¹ * (∫ t in η..(l - η), (g t - h t)))
      ((1 / 2 : ℝ) * l⁻¹ * (∫ t in (l - η)..l, g t))
    have h3 := abs_add_le
      (l⁻¹ * (∫ t in (0 : ℝ)..η, g t))
      ((1 / 2 : ℝ) * l⁻¹ * (∫ t in η..(l - η), (g t - h t)))
    linarith
  linarith [htri, hbound_0eta, hbound_eta2eta, hbound_tail, hbound_mid, hsum_0_2eta]

/-- Quantitative Lebesgue-type estimate for the scaled Dirichlet integral
$l^{-1} \int_0^l \phi_x(t) D_n^l(t)\,dt$ for all $l > 0$ and $n \ge 1$. -/
theorem abs_mul_inv_integral_scaledDirichletKernel_le {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |l⁻¹ * (∫ t in (0 : ℝ)..l,
        symmetricSecondDiff f x t * scaledDirichletKernel l n t)| ≤
      (Real.pi / 2) *
        (∫ t in (l / (n : ℝ))..l,
          |symmetricSecondDiff f x t -
            symmetricSecondDiff f x (t + l / (n : ℝ))| / t) +
      (l / (n : ℝ)) *
        (∫ t in (l / (n : ℝ))..l, |symmetricSecondDiff f x t| / t ^ 2) +
      Real.pi * (l / (n : ℝ))⁻¹ *
        (∫ t in (0 : ℝ)..(2 * (l / (n : ℝ))), |symmetricSecondDiff f x t|) +
      symmetricSecondDiffIntegral f x l / l := by
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · have hcongr :
        (∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l 1 t) =
          ∫ t in (0 : ℝ)..l,
            symmetricSecondDiff f x t * (1 / 2 + Real.cos (Real.pi * t / l)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [scaledDirichletKernel_ae_eq_sum_cos hl.ne' 1] with t ht _
      rw [ht, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one]
    have hint_prod : IntervalIntegrable
        (fun t ↦ symmetricSecondDiff f x t * (1 / 2 + Real.cos (Real.pi * t / l))) volume 0 l :=
      (intervalIntegrable_symmetricSecondDiff hf x 0 l).mul_continuousOn
        (continuous_const.add (Real.continuous_cos.comp
          ((continuous_const.mul continuous_id).div_const l))).continuousOn
    have hmono :
        |∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l 1 t| ≤
          Real.pi * ∫ t in (0 : ℝ)..l, |symmetricSecondDiff f x t| := by
      rw [hcongr, ← intervalIntegral.integral_const_mul]
      calc
        |∫ t in (0 : ℝ)..l,
            symmetricSecondDiff f x t * (1 / 2 + Real.cos (Real.pi * t / l))|
            ≤ ∫ t in (0 : ℝ)..l,
                |symmetricSecondDiff f x t * (1 / 2 + Real.cos (Real.pi * t / l))| :=
              intervalIntegral.abs_integral_le_integral_abs hl.le
        _ ≤ ∫ t in (0 : ℝ)..l, Real.pi * |symmetricSecondDiff f x t| := by
          refine intervalIntegral.integral_mono_on hl.le hint_prod.norm
            ((intervalIntegrable_abs_symmetricSecondDiff hf x 0 l).const_mul Real.pi)
            fun t _ ↦ ?_
          have hcos_bnd : ∀ u : ℝ, |1 / 2 + Real.cos u| ≤ Real.pi := by
            intro u
            have htri : |1 / 2 + Real.cos u| ≤ (1 / 2 : ℝ) + |Real.cos u| := by
              simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
                abs_add_le (1 / 2 : ℝ) (Real.cos u)
            have h32 : (1 / 2 : ℝ) + 1 ≤ Real.pi := by linarith [Real.two_le_pi]
            linarith [htri, Real.abs_cos_le_one u]
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hcos_bnd _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hext : ∫ t in (0 : ℝ)..l, |symmetricSecondDiff f x t| ≤
        ∫ t in (0 : ℝ)..(2 * l), |symmetricSecondDiff f x t| :=
      intervalIntegral.integral_mono_interval le_rfl hl.le (by linarith)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (intervalIntegrable_abs_symmetricSecondDiff hf x 0 (2 * l))
    have hrem : 0 ≤ symmetricSecondDiffIntegral f x l / l :=
      div_nonneg (symmetricSecondDiffIntegral_nonneg x hl.le) hl.le
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hl.le)]
    simp only [Nat.cast_one, div_one, intervalIntegral.integral_same, mul_zero, zero_add]
    have hpi_mul :
        l⁻¹ * |∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l 1 t| ≤
          Real.pi * l⁻¹ * (∫ t in (0 : ℝ)..(2 * l), |symmetricSecondDiff f x t|) := by
      calc
        l⁻¹ * |∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * scaledDirichletKernel l 1 t|
            ≤ l⁻¹ * (Real.pi * ∫ t in (0 : ℝ)..l, |symmetricSecondDiff f x t|) :=
              mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hl.le)
        _ = Real.pi * l⁻¹ * ∫ t in (0 : ℝ)..l, |symmetricSecondDiff f x t| := by ring
        _ ≤ Real.pi * l⁻¹ * ∫ t in (0 : ℝ)..(2 * l), |symmetricSecondDiff f x t| :=
          mul_le_mul_of_nonneg_left hext (by positivity)
    linarith [hpi_mul, hrem]
  · have hn2 : 2 ≤ n := hn_gt
    rw [mul_inv_integral_scaledDirichletKernel_eq_add hf hl n x]
    have hsin := abs_dirichletSinIntegral_le_of_two_le hf hl hn2 x
    have hcos := abs_dirichletCosIntegral_le hf hl n x
    have hphi :
        symmetricSecondDiffIntegral f x l / (2 * l) +
          symmetricSecondDiffIntegral f x l / (2 * l) =
          symmetricSecondDiffIntegral f x l / l := by
      field_simp [hl.ne']
      ring
    linarith [abs_add_le (dirichletSinIntegral f l n x) (dirichletCosIntegral f l n x),
      hsin, hcos, hphi]

/-- Under $\Phi_x(h) = o(h)$ as $h \to +\infty$, the ratio $\Phi_x(l) / l$ converges to $0$ as
$l \to +\infty$. -/
theorem tendsto_symmetricSecondDiffIntegral_div_atTop {f : ℝ → ℝ} {x : ℝ}
    (h5 : symmetricSecondDiffIntegral f x =o[atTop] id) :
    Tendsto (fun l : ℝ ↦ symmetricSecondDiffIntegral f x l / l) atTop (𝓝 0) :=
  h5.tendsto_div_nhds_zero

/-- If $f$ is locally integrable and $\Phi_x(h) / h \to 0$ as $h \to +\infty$ uniformly for
$x \in [a, b]$, then $f$ is bounded on $[a, b]$. -/
theorem isBounded_image_Icc_of_tendstoUniformlyOn_div {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {a b : ℝ}
    (h5 : TendstoUniformlyOn
      (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 atTop (Set.Icc a b)) :
    Bornology.IsBounded (f '' Set.Icc a b) := by
  have hev : ∀ᶠ h : ℝ in atTop,
      ∀ x ∈ Set.Icc a b, dist (0 : ℝ) (symmetricSecondDiffIntegral f x h / h) < 1 :=
    Metric.tendstoUniformlyOn_iff.mp h5 1 zero_lt_one
  obtain ⟨h, hh_unif, hh1⟩ := (hev.and (eventually_ge_atTop (1 : ℝ))).exists
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  let M : ℝ := (2 * h)⁻¹ * (h + 2 * ∫ u in (a - h)..(b + h), |f u|)
  refine isBounded_iff_forall_norm_le.mpr ⟨M, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy
  have hphi_le : symmetricSecondDiffIntegral f x h ≤ h := by
    have hdist := hh_unif x hx
    rw [Real.dist_eq, zero_sub, abs_neg, abs_div, abs_of_pos hh_pos,
      abs_of_nonneg (symmetricSecondDiffIntegral_nonneg x hh_pos.le)] at hdist
    exact ((div_lt_one hh_pos).mp hdist).le
  have hint_f : ∀ u v : ℝ, IntervalIntegrable (fun t ↦ |f t|) volume u v := fun u v ↦ by
    simpa only [Real.norm_eq_abs] using
      (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable.norm
  have hint_add : IntervalIntegrable (fun t ↦ |f (x + t)|) volume 0 h := by
    simpa only [add_sub_cancel_left] using (hint_f (x + 0) (x + h)).comp_add_left x
  have hint_sub : IntervalIntegrable (fun t ↦ |f (x - t)|) volume 0 h := by
    simpa only [sub_sub_cancel] using (hint_f (x - 0) (x - h)).comp_sub_left x
  have hint_phi : IntervalIntegrable (fun t ↦ |symmetricSecondDiff f x t|) volume 0 h :=
    intervalIntegrable_abs_symmetricSecondDiff hf x 0 h
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) h,
      |2 * f x| ≤ |f (x + t)| + |f (x - t)| + |symmetricSecondDiff f x t| := by
    intro t _
    have hid : 2 * f x = f (x + t) + f (x - t) - symmetricSecondDiff f x t := by
      rw [symmetricSecondDiff_apply]
      ring
    calc
      |2 * f x| = |(f (x + t) + f (x - t)) - symmetricSecondDiff f x t| := by rw [hid]
      _ ≤ |f (x + t) + f (x - t)| + |symmetricSecondDiff f x t| := abs_sub _ _
      _ ≤ |f (x + t)| + |f (x - t)| + |symmetricSecondDiff f x t| := by
        gcongr
        exact abs_add_le _ _
  have hint_rhs : IntervalIntegrable
      (fun t ↦ |f (x + t)| + |f (x - t)| + |symmetricSecondDiff f x t|) volume 0 h :=
    (hint_add.add hint_sub).add hint_phi
  have hmono := intervalIntegral.integral_mono_on hh_pos.le intervalIntegrable_const hint_rhs hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_add (hint_add.add hint_sub) hint_phi,
    intervalIntegral.integral_add hint_add hint_sub] at hmono
  have hadd_eq : ∫ t in (0 : ℝ)..h, |f (x + t)| = ∫ u in x..(x + h), |f u| := by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (a := 0) (b := h) (fun u ↦ |f u|) x
  have hsub_eq : ∫ t in (0 : ℝ)..h, |f (x - t)| = ∫ u in (x - h)..x, |f u| := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := h) (fun u ↦ |f u|) x
  have hbound_add : ∫ u in x..(x + h), |f u| ≤ ∫ u in (a - h)..(b + h), |f u| :=
    intervalIntegral.integral_mono_interval (by linarith [hx.1, hh_pos])
      (by linarith [hh_pos]) (by linarith [hx.2])
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_f (a - h) (b + h))
  have hbound_sub : ∫ u in (x - h)..x, |f u| ≤ ∫ u in (a - h)..(b + h), |f u| :=
    intervalIntegral.integral_mono_interval (by linarith [hx.1]) (by linarith [hh_pos])
      (by linarith [hx.2, hh_pos])
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_f (a - h) (b + h))
  rw [hadd_eq, hsub_eq, ← symmetricSecondDiffIntegral_apply] at hmono
  have hconst_eq : h * |2 * f x| = 2 * h * |f x| := by
    rw [abs_mul, abs_of_pos two_pos]
    ring
  have h2fx : 2 * h * |f x| ≤ h + 2 * ∫ u in (a - h)..(b + h), |f u| := by
    linarith [hconst_eq, hmono, hbound_add, hbound_sub, hphi_le]
  rw [Real.norm_eq_abs]
  calc
    |f x| = (2 * h)⁻¹ * (2 * h * |f x|) := by field_simp [hh_pos.ne']
    _ ≤ M := mul_le_mul_of_nonneg_left h2fx (by positivity)

/-- Lebesgue integration by parts for the weighted symmetric second difference integral
$\eta \int_\eta^l |\phi_{x_0}(t)| t^{-2}\,dt$ for $0 < \eta \le l$. -/
theorem mul_integral_abs_symmetricSecondDiff_div_sq {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {η l : ℝ} (hη : 0 < η) (hηl : η ≤ l) (x₀ : ℝ) :
    η * (∫ t in η..l, |symmetricSecondDiff f x₀ t| / t ^ 2) =
      symmetricSecondDiffIntegral f x₀ l * (η / l ^ 2) -
        symmetricSecondDiffIntegral f x₀ η / η +
        2 * η * (∫ t in η..l, symmetricSecondDiffIntegral f x₀ t / t ^ 3) := by
  let u : ℝ → ℝ := symmetricSecondDiffIntegral f x₀
  let v : ℝ → ℝ := fun t ↦ (t ^ 2)⁻¹
  have hu_0l : AbsolutelyContinuousOnInterval u 0 l := by
    simpa only [u, symmetricSecondDiffIntegral_def] using
      (intervalIntegrable_abs_symmetricSecondDiff hf x₀ 0
        l).absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
  have hsub : Set.uIcc η l ⊆ Set.uIcc 0 l := by
    rw [Set.uIcc_of_le hηl, Set.uIcc_of_le (hη.le.trans hηl)]
    exact Set.Icc_subset_Icc_left hη.le
  have hu : AbsolutelyContinuousOnInterval u η l := hu_0l.mono hsub
  have hv_cd : ContDiffOn ℝ 1 v (Set.uIcc η l) := by
    refine (contDiff_id.pow 2).contDiffOn.inv fun t ht ↦ ?_
    rw [Set.uIcc_of_le hηl] at ht
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hη ht.1))
  have hv : AbsolutelyContinuousOnInterval v η l := hv_cd.absolutelyContinuousOnInterval
  have hibp := hu.integral_mul_deriv_eq_deriv_mul hv
  have hv_deriv : ∀ t ∈ Set.uIoc η l, deriv v t = -2 / t ^ 3 := by
    intro t ht
    rw [Set.uIoc_of_le hηl] at ht
    have ht_pos : 0 < t := hη.trans ht.1
    have hderiv : HasDerivAt v (-2 / t ^ 3) t := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hcomp := (hasDerivAt_inv (pow_ne_zero 2 ht_pos.ne')).comp
        (h := fun y : ℝ ↦ y ^ 2) t hsq
      have heq : -((t ^ 2) ^ 2)⁻¹ * (2 * t) = -2 / t ^ 3 := by
        field_simp [ht_pos.ne']
      simpa only [v, Function.comp_def, heq] using hcomp
    rw [hderiv.deriv]
  have hu_deriv : ∀ᵐ t, t ∈ Set.uIoc η l → deriv u t = |symmetricSecondDiff f x₀ t| := by
    have hae := (intervalIntegrable_abs_symmetricSecondDiff hf x₀ 0 l).ae_hasDerivAt_integral
    filter_upwards [hae] with t ht ht_mem
    have ht_mem_0l : t ∈ Set.uIcc 0 l := hsub (Set.uIoc_subset_uIcc ht_mem)
    have h0_mem_0l : (0 : ℝ) ∈ Set.uIcc 0 l := Set.left_mem_uIcc
    have hd := ht ht_mem_0l 0 h0_mem_0l
    have heq_fun : (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, |symmetricSecondDiff f x₀ s|) = u := by
      ext y
      exact (symmetricSecondDiffIntegral_apply f x₀ y).symm
    rw [heq_fun] at hd
    exact hd.deriv
  have hlhs : ∫ t in η..l, u t * deriv v t = -2 * ∫ t in η..l, u t / t ^ 3 := by
    calc
      ∫ t in η..l, u t * deriv v t
          = ∫ t in η..l, -2 * (u t / t ^ 3) := by
            refine intervalIntegral.integral_congr_ae ?_
            exact Eventually.of_forall fun t ht ↦ by
              rw [hv_deriv t ht]
              ring
      _ = -2 * ∫ t in η..l, u t / t ^ 3 := intervalIntegral.integral_const_mul _ _
  have hrhs_int :
      ∫ t in η..l, deriv u t * v t = ∫ t in η..l, |symmetricSecondDiff f x₀ t| / t ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hu_deriv] with t ht ht_mem
    rw [ht ht_mem]
    simp only [v, div_eq_mul_inv]
  rw [hlhs, hrhs_int] at hibp
  have hl_pos : 0 < l := lt_of_lt_of_le hη hηl
  have hsolve :
      ∫ t in η..l, |symmetricSecondDiff f x₀ t| / t ^ 2 =
        u l * v l - u η * v η + 2 * ∫ t in η..l, u t / t ^ 3 := by
    linarith [hibp]
  rw [hsolve]
  change η * (u l * (l ^ 2)⁻¹ - u η * (η ^ 2)⁻¹ + 2 * ∫ t in η..l, u t / t ^ 3) =
    u l * (η / l ^ 2) - u η / η + 2 * η * ∫ t in η..l, u t / t ^ 3
  field_simp [hη.ne', hl_pos.ne']

/-- Integration by parts for $\eta \int_\eta^l |\phi_{x_0}(t)| t^{-2}\,dt$ specialized to
$\eta = l / n$ for $l > 0$ and $n \ge 1$. -/
theorem eta_mul_integral_abs_symmetricSecondDiff_div_sq {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {l : ℝ} (hl : 0 < l) {n : ℕ} (hn : 1 ≤ n) (x₀ : ℝ) :
    (l / (n : ℝ)) * (∫ t in (l / (n : ℝ))..l, |symmetricSecondDiff f x₀ t| / t ^ 2) =
      symmetricSecondDiffIntegral f x₀ l / ((n : ℝ) * l) -
        symmetricSecondDiffIntegral f x₀ (l / (n : ℝ)) / (l / (n : ℝ)) +
        2 * (l / (n : ℝ)) *
          (∫ t in (l / (n : ℝ))..l, symmetricSecondDiffIntegral f x₀ t / t ^ 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη : 0 < l / (n : ℝ) := div_pos hl hn_pos
  have hηl : l / (n : ℝ) ≤ l := div_le_self hl.le hn1
  have hbase := mul_integral_abs_symmetricSecondDiff_div_sq hf hη hηl x₀
  have hcoeff : l / (n : ℝ) / l ^ 2 = ((n : ℝ) * l)⁻¹ := by
    field_simp [hl.ne', hn_pos.ne']
  rw [hbase, hcoeff, ← div_eq_mul_inv]

end

end Papers.arxiv_2311_16212

end
