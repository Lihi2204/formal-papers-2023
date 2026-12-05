module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: N. Areshidze, "Lebesgue's test for general
Dirichlet's integrals", arXiv:2311.16212 (v1), https://arxiv.org/abs/2311.16212v1. Original paper
copyright (c) 2023 N. Areshidze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2311_16212/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Definitions and Elementary Properties for General Dirichlet Integrals

Core analytical definitions, algebraic identities, and closure properties for N. Areshidze,
*Lebesgue's test for general Dirichlet's integrals* (`arXiv:2311.16212v1`).

## Main declarations

- **Taberski's class $E$**:
  - `Papers.arxiv_2311_16212.IsTaberskiClassE`: real-valued locally integrable functions
    $f : \mathbb{R} \to \mathbb{R}$ whose shifted tail averages $T^{-1} \int_T^{T+c} |f(t)|\,dt$ and
    $T^{-1} \int_{-T-c}^{-T} |f(t)|\,dt$ tend to $0$ as $T \to +\infty$ for every $c > 0$.
  - `Papers.arxiv_2311_16212.IsTaberskiClassE.tendsto_mul_inv_integral_add_right`,
    `Papers.arxiv_2311_16212.IsTaberskiClassE.tendsto_mul_inv_integral_neg_add`: decay of
    $l^{-1} \int_{l+a}^{l+b} |f(t)|\,dt$ and $l^{-1} \int_{-l+a}^{-l+b} |f(t)|\,dt$ as
    $l \to +\infty$.
  - `Papers.arxiv_2311_16212.IsTaberskiClassE.of_periodic`,
    `Papers.arxiv_2311_16212.isTaberskiClassE_cos`,
    `Papers.arxiv_2311_16212.isTaberskiClassE_sin`: locally integrable periodic functions belong
    to class $E$.
- **Scaled trigonometric coefficients and partial sums**:
  - `Papers.arxiv_2311_16212.scaledCosCoeff`, `Papers.arxiv_2311_16212.scaledSinCoeff`,
    `Papers.arxiv_2311_16212.scaledFourierPartialSum`: the $l$-scaled Fourier coefficients
    $a_k^l, b_k^l$ and partial sums $S_n^l(x; f)$ on $[-l, l]$.
- **Symmetric second differences and continuity modulus**:
  - `Papers.arxiv_2311_16212.symmetricSecondDiff`,
    `Papers.arxiv_2311_16212.symmetricSecondDiffIntegral`:
    $\phi_x(t) = f(x+t) + f(x-t) - 2f(x)$ and $\Phi_x(h) = \int_0^h |\phi_x(t)|\,dt$.
  - `Papers.arxiv_2311_16212.tendstoUniformlyOn_symmetricSecondDiffIntegral_div_of_continuousOn`:
    uniform $o(h)$ decay of $\Phi_x(h)$ as $h \to 0$ on compact subintervals $[a, b] \subset
    (a', b')$ of continuity.
- **Scaled Dirichlet kernel, cotangent-sine / cosine decomposition, and joint limit filter**:
  - `Papers.arxiv_2311_16212.scaledDirichletKernel`,
    `Papers.arxiv_2311_16212.dirichletCotTerm`, `Papers.arxiv_2311_16212.dirichletSinIntegral`,
    `Papers.arxiv_2311_16212.dirichletCosIntegral`: the kernel $D_n^l(t)$ and decomposition
    pieces $\chi_l(t)$, $M_n^l(x)$, $N_n^l(x)$.
  - `Papers.arxiv_2311_16212.mul_inv_integral_scaledDirichletKernel`,
    `Papers.arxiv_2311_16212.scaledDirichletKernel_eq_cot_sin_add_cos`: normalization
    $l^{-1} \int_0^l D_n^l(t)\,dt = 1/2$ and trigonometric splitting of $D_n^l(t)$.
  - `Papers.arxiv_2311_16212.dirichletJointFilter`,
    `Papers.arxiv_2311_16212.instNeBotDirichletJointFilter`: the nontrivial joint limit filter
    $n \to +\infty$, $l \to +\infty$, $l / n \to 0$.

## Source correspondence

- Definition 1 and Eq. (1) (`main.tex:65-71`): `Papers.arxiv_2311_16212.IsTaberskiClassE`.
- Remark 1 (`main.tex:73-78`): `Papers.arxiv_2311_16212.IsTaberskiClassE.of_periodic`,
  `Papers.arxiv_2311_16212.isTaberskiClassE_cos`,
  `Papers.arxiv_2311_16212.isTaberskiClassE_sin`.
- Scaled Fourier coefficients and partial sums (`main.tex:79-84`):
  `Papers.arxiv_2311_16212.scaledCosCoeff`, `Papers.arxiv_2311_16212.scaledSinCoeff`,
  `Papers.arxiv_2311_16212.scaledFourierPartialSum`.
- Symmetric second difference and Dirichlet kernel (`main.tex:86-88, 95-100, 113, 133`):
  `Papers.arxiv_2311_16212.symmetricSecondDiff`,
  `Papers.arxiv_2311_16212.symmetricSecondDiffIntegral`,
  `Papers.arxiv_2311_16212.scaledDirichletKernel`, `Papers.arxiv_2311_16212.dirichletCotTerm`,
  `Papers.arxiv_2311_16212.dirichletSinIntegral`,
  `Papers.arxiv_2311_16212.dirichletCosIntegral`,
  `Papers.arxiv_2311_16212.dirichletJointFilter`.
- Remark 2 (`main.tex:167-169`):
  `Papers.arxiv_2311_16212.eventually_abs_symmetricSecondDiffIntegral_le_of_continuousOn`,
  `Papers.arxiv_2311_16212.tendstoUniformlyOn_symmetricSecondDiffIntegral_div_of_continuousOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_16212

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-! ### Taberski's Class $E$ -/

/-- Taberski's class $E$ of real-valued locally Lebesgue-integrable functions $f : \mathbb{R} \to
\mathbb{R}$ satisfying $\lim_{T \to +\infty} T^{-1} \int_T^{T+c} |f(t)|\,dt = 0$ and
$\lim_{T \to +\infty} T^{-1} \int_{-T-c}^{-T} |f(t)|\,dt = 0$ for every $c > 0$. -/
def IsTaberskiClassE (f : ℝ → ℝ) : Prop :=
  LocallyIntegrable f volume ∧
    (∀ c > 0, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in T..(T + c), |f t|) atTop (𝓝 0)) ∧
    (∀ c > 0, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (-T - c)..(-T), |f t|) atTop (𝓝 0))

/-- Definitional equality for `IsTaberskiClassE`. -/
theorem isTaberskiClassE_def (f : ℝ → ℝ) :
    IsTaberskiClassE f =
      (LocallyIntegrable f volume ∧
        (∀ c > 0, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in T..(T + c), |f t|) atTop (𝓝 0)) ∧
        (∀ c > 0, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (-T - c)..(-T), |f t|) atTop (𝓝 0))) := by
  rfl

/-- Unfolding equivalence for `IsTaberskiClassE`. -/
@[grind =]
theorem isTaberskiClassE_iff {f : ℝ → ℝ} :
    IsTaberskiClassE f ↔
      LocallyIntegrable f volume ∧
        (∀ c > 0, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in T..(T + c), |f t|) atTop (𝓝 0)) ∧
        (∀ c > 0, Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (-T - c)..(-T), |f t|) atTop (𝓝 0)) := by
  rfl

/-- Every function in Taberski's class $E$ is locally integrable with respect to Lebesgue
measure. -/
theorem IsTaberskiClassE.locallyIntegrable {f : ℝ → ℝ} (hf : IsTaberskiClassE f) :
    LocallyIntegrable f volume := by
  exact hf.1

/-- Right-tail average decay $\lim_{T \to +\infty} T^{-1} \int_T^{T+c} |f(t)|\,dt = 0$ for
functions in Taberski's class $E$. -/
theorem IsTaberskiClassE.tendsto_right {f : ℝ → ℝ} (hf : IsTaberskiClassE f) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in T..(T + c), |f t|) atTop (𝓝 0) := by
  exact hf.2.1 c hc

/-- Left-tail average decay $\lim_{T \to +\infty} T^{-1} \int_{-T-c}^{-T} |f(t)|\,dt = 0$ for
functions in Taberski's class $E$. -/
theorem IsTaberskiClassE.tendsto_left {f : ℝ → ℝ} (hf : IsTaberskiClassE f) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (-T - c)..(-T), |f t|) atTop (𝓝 0) := by
  exact hf.2.2 c hc

private lemma tendsto_add_div_self_atTop (a : ℝ) :
    Tendsto (fun l : ℝ ↦ (l + a) / l) atTop (𝓝 1) := by
  have hlim : Tendsto (fun l : ℝ ↦ 1 + a * l⁻¹) atTop (𝓝 (1 + a * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  have hne : l ≠ 0 := hl.ne'
  field_simp [hne]

/-- For $f$ in Taberski's class $E$ and any $a, b \in \mathbb{R}$, the shifted right-tail average
$l^{-1} \int_{l+a}^{l+b} |f(t)|\,dt$ converges to $0$ as $l \to +\infty$. -/
theorem IsTaberskiClassE.tendsto_mul_inv_integral_add_right {f : ℝ → ℝ} (hf : IsTaberskiClassE f)
    (a b : ℝ) :
    Tendsto (fun l : ℝ ↦ l⁻¹ * ∫ t in (l + a)..(l + b), |f t|) atTop (𝓝 0) := by
  have hle : ∀ u v : ℝ, u ≤ v →
      Tendsto (fun l : ℝ ↦ l⁻¹ * ∫ t in (l + u)..(l + v), |f t|) atTop (𝓝 0) := by
    intro u v huv
    rcases huv.eq_or_lt with rfl | hlt
    · simp only [intervalIntegral.integral_same, mul_zero, tendsto_const_nhds]
    · have hc : 0 < v - u := sub_pos.mpr hlt
      have ht1 : Tendsto (fun l : ℝ ↦ (l + u) / l) atTop (𝓝 1) := tendsto_add_div_self_atTop u
      have ht2 : Tendsto (fun l : ℝ ↦
          (l + u)⁻¹ * ∫ t in (l + u)..(l + u + (v - u)), |f t|) atTop (𝓝 0) :=
        (hf.tendsto_right hc).comp (tendsto_atTop_add_const_right atTop u tendsto_id)
      have hmul := ht1.mul ht2
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 (-u))] with l hl
      have hl0 : l ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hl).ne'
      have hlu : l + u ≠ 0 := by linarith [le_max_right 0 (-u)]
      have hadd : l + u + (v - u) = l + v := by ring
      rw [hadd]
      field_simp [hl0, hlu]
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · have hneg := (hle b a hba).neg
    rw [neg_zero] at hneg
    refine hneg.congr fun l ↦ ?_
    rw [intervalIntegral.integral_symm (l + b) (l + a), mul_neg]

/-- For $f$ in Taberski's class $E$ and any $a, b \in \mathbb{R}$, the shifted left-tail average
$l^{-1} \int_{-l+a}^{-l+b} |f(t)|\,dt$ converges to $0$ as $l \to +\infty$. -/
theorem IsTaberskiClassE.tendsto_mul_inv_integral_neg_add {f : ℝ → ℝ} (hf : IsTaberskiClassE f)
    (a b : ℝ) :
    Tendsto (fun l : ℝ ↦ l⁻¹ * ∫ t in (-l + a)..(-l + b), |f t|) atTop (𝓝 0) := by
  have hle : ∀ u v : ℝ, u ≤ v →
      Tendsto (fun l : ℝ ↦ l⁻¹ * ∫ t in (-l + u)..(-l + v), |f t|) atTop (𝓝 0) := by
    intro u v huv
    rcases huv.eq_or_lt with rfl | hlt
    · simp only [intervalIntegral.integral_same, mul_zero, tendsto_const_nhds]
    · have hc : 0 < v - u := sub_pos.mpr hlt
      have ht1 : Tendsto (fun l : ℝ ↦ (l + (-v)) / l) atTop (𝓝 1) :=
        tendsto_add_div_self_atTop (-v)
      have ht2 : Tendsto (fun l : ℝ ↦
          (l + (-v))⁻¹ * ∫ t in (-(l + (-v)) - (v - u))..(-(l + (-v))), |f t|) atTop (𝓝 0) :=
        (hf.tendsto_left hc).comp (tendsto_atTop_add_const_right atTop (-v) tendsto_id)
      have hmul := ht1.mul ht2
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 v)] with l hl
      have hl0 : l ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hl).ne'
      have hlv : l + (-v) ≠ 0 := by linarith [le_max_right 0 v]
      have h1 : -(l + (-v)) - (v - u) = -l + u := by ring
      have h2 : -(l + (-v)) = -l + v := by ring
      rw [h1, h2]
      field_simp [hl0, hlv]
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · have hneg := (hle b a hba).neg
    rw [neg_zero] at hneg
    refine hneg.congr fun l ↦ ?_
    rw [intervalIntegral.integral_symm (-l + b) (-l + a), mul_neg]

private lemma tendsto_mul_inv_integral_zero_of_le {f g : ℝ → ℝ}
    (hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b) (hle : ∀ t, |f t| ≤ g t)
    {a b : ℝ → ℝ} (hab : ∀ T : ℝ, 0 < T → a T ≤ b T)
    (hg_lim : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (a T)..(b T), g t) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (a T)..(b T), |f t|) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ hg_lim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact mul_nonneg (inv_nonneg.mpr hT.le)
      (intervalIntegral.integral_nonneg (hab T hT) fun t _ ↦ abs_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
    by_cases hint : IntervalIntegrable (fun t ↦ |f t|) volume (a T) (b T)
    · exact intervalIntegral.integral_mono_on (hab T hT) hint (hg_int (a T) (b T))
        fun t _ ↦ hle t
    · rw [intervalIntegral.integral_undef hint]
      exact intervalIntegral.integral_nonneg (hab T hT) fun t _ ↦ (abs_nonneg _).trans (hle t)

private lemma intervalIntegrable_abs_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ |f t|) volume a b := by
  simpa only [Real.norm_eq_abs] using
    (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable.norm

/-- Every constant function $t \mapsto C$ belongs to Taberski's class $E$. -/
@[simp]
theorem isTaberskiClassE_const (C : ℝ) : IsTaberskiClassE (fun _ ↦ C) := by
  refine ⟨locallyIntegrable_const C, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hlim : Tendsto (fun T : ℝ ↦ T⁻¹ * (c * |C|)) atTop (𝓝 (0 * (c * |C|))) :=
      tendsto_inv_atTop_zero.mul_const (c * |C|)
    rw [zero_mul] at hlim
    refine hlim.congr fun T ↦ ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  · have hlim : Tendsto (fun T : ℝ ↦ T⁻¹ * (c * |C|)) atTop (𝓝 (0 * (c * |C|))) :=
      tendsto_inv_atTop_zero.mul_const (c * |C|)
    rw [zero_mul] at hlim
    refine hlim.congr fun T ↦ ?_
    have hsub : -T - (-T - c) = c := by ring
    simp only [intervalIntegral.integral_const, smul_eq_mul, hsub]

/-- The zero function $0 : \mathbb{R} \to \mathbb{R}$ belongs to Taberski's class $E$. -/
@[simp]
theorem isTaberskiClassE_zero : IsTaberskiClassE 0 :=
  isTaberskiClassE_const 0

/-- Taberski's class $E$ is closed under negation. -/
theorem IsTaberskiClassE.neg {f : ℝ → ℝ} (hf : IsTaberskiClassE f) : IsTaberskiClassE (-f) := by
  refine ⟨hf.locallyIntegrable.neg, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · simpa only [Pi.neg_apply, abs_neg] using hf.tendsto_right hc
  · simpa only [Pi.neg_apply, abs_neg] using hf.tendsto_left hc

/-- Taberski's class $E$ is closed under pointwise addition. -/
theorem IsTaberskiClassE.add {f g : ℝ → ℝ} (hf : IsTaberskiClassE f) (hg : IsTaberskiClassE g) :
    IsTaberskiClassE (f + g) := by
  have hf_int := intervalIntegrable_abs_of_locallyIntegrable hf.locallyIntegrable
  have hg_int := intervalIntegrable_abs_of_locallyIntegrable hg.locallyIntegrable
  have hsum_int : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ |f t| + |g t|) volume a b :=
    fun a b ↦ (hf_int a b).add (hg_int a b)
  have hle : ∀ t : ℝ, |(f + g) t| ≤ |f t| + |g t| := fun t ↦ abs_add_le (f t) (g t)
  refine ⟨hf.locallyIntegrable.add hg.locallyIntegrable, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · refine tendsto_mul_inv_integral_zero_of_le hsum_int hle (fun T _ ↦ by linarith) ?_
    have hlim := (hf.tendsto_right hc).add (hg.tendsto_right hc)
    rw [add_zero] at hlim
    refine hlim.congr fun T ↦ ?_
    rw [intervalIntegral.integral_add (hf_int T (T + c)) (hg_int T (T + c)), mul_add]
  · refine tendsto_mul_inv_integral_zero_of_le hsum_int hle (fun T _ ↦ by linarith) ?_
    have hlim := (hf.tendsto_left hc).add (hg.tendsto_left hc)
    rw [add_zero] at hlim
    refine hlim.congr fun T ↦ ?_
    rw [intervalIntegral.integral_add (hf_int (-T - c) (-T)) (hg_int (-T - c) (-T)), mul_add]

/-- Taberski's class $E$ is closed under pointwise subtraction. -/
theorem IsTaberskiClassE.sub {f g : ℝ → ℝ} (hf : IsTaberskiClassE f) (hg : IsTaberskiClassE g) :
    IsTaberskiClassE (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Taberski's class $E$ is closed under left multiplication by a real constant. -/
theorem IsTaberskiClassE.const_mul {f : ℝ → ℝ} (hf : IsTaberskiClassE f) (C : ℝ) :
    IsTaberskiClassE (fun t ↦ C * f t) := by
  refine ⟨hf.locallyIntegrable.smul C, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hlim : Tendsto (fun T : ℝ ↦ |C| * (T⁻¹ * ∫ t in T..(T + c), |f t|))
        atTop (𝓝 (|C| * 0)) :=
      tendsto_const_nhds.mul (hf.tendsto_right hc)
    rw [mul_zero] at hlim
    refine hlim.congr fun T ↦ ?_
    simp only [abs_mul, intervalIntegral.integral_const_mul]
    ring
  · have hlim : Tendsto (fun T : ℝ ↦ |C| * (T⁻¹ * ∫ t in (-T - c)..(-T), |f t|))
        atTop (𝓝 (|C| * 0)) :=
      tendsto_const_nhds.mul (hf.tendsto_left hc)
    rw [mul_zero] at hlim
    refine hlim.congr fun T ↦ ?_
    simp only [abs_mul, intervalIntegral.integral_const_mul]
    ring

/-- Every globally Lebesgue-integrable function $f : \mathbb{R} \to \mathbb{R}$ belongs to
Taberski's class $E$. -/
theorem IsTaberskiClassE.of_integrable {f : ℝ → ℝ} (hf : Integrable f volume) :
    IsTaberskiClassE f := by
  have habs : Integrable (fun t ↦ |f t|) volume := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hbound : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, |f t| ≤ ∫ t, |f t| := by
    intro a b hab
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral habs (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hlim : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t, |f t|) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (∫ t, |f t|)
  refine ⟨hf.locallyIntegrable, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact mul_nonneg (inv_nonneg.mpr hT.le)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact mul_le_mul_of_nonneg_left (hbound T (T + c) (by linarith)) (inv_nonneg.mpr hT.le)
  · refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact mul_nonneg (inv_nonneg.mpr hT.le)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact mul_le_mul_of_nonneg_left (hbound (-T - c) (-T) (by linarith)) (inv_nonneg.mpr hT.le)

/-- Every locally Lebesgue-integrable bounded function $f : \mathbb{R} \to \mathbb{R}$ belongs to
Taberski's class $E$. -/
theorem IsTaberskiClassE.of_abs_le {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) {B : ℝ}
    (hB : ∀ t, |f t| ≤ B) : IsTaberskiClassE f := by
  have hconst := isTaberskiClassE_const (max B 0)
  have hg_int : ∀ a b : ℝ, IntervalIntegrable (fun _ ↦ |max B 0|) volume a b :=
    fun _ _ ↦ intervalIntegrable_const
  have hle : ∀ t, |f t| ≤ |max B 0| := fun t ↦
    (hB t).trans ((le_max_left B 0).trans (le_abs_self _))
  exact ⟨hf,
    fun c hc ↦ tendsto_mul_inv_integral_zero_of_le hg_int hle (fun _ _ ↦ by linarith)
      (hconst.tendsto_right hc),
    fun c hc ↦ tendsto_mul_inv_integral_zero_of_le hg_int hle (fun _ _ ↦ by linarith)
      (hconst.tendsto_left hc)⟩

/-- Every locally Lebesgue-integrable periodic function with a positive period $m > 0$ belongs to
Taberski's class $E$. -/
theorem IsTaberskiClassE.of_periodic {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) {m : ℝ}
    (hper : Function.Periodic f m) (hm : 0 < m) : IsTaberskiClassE f := by
  have hper_abs : Function.Periodic (fun t ↦ |f t|) m := fun t ↦ by simp only [hper t]
  have hint_abs : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ |f t|) volume a b :=
    intervalIntegrable_abs_of_locallyIntegrable hf
  have hperiod_mul : ∀ (k : ℕ) (s : ℝ),
      ∫ t in s..(s + (k : ℝ) * m), |f t| = (k : ℝ) * ∫ t in (0 : ℝ)..m, |f t| := by
    intro k s
    have hz := hper_abs.intervalIntegral_add_zsmul_eq (k : ℤ) s hint_abs
    have heq := hper_abs.intervalIntegral_add_eq s 0
    rw [zero_add] at heq
    simpa only [zsmul_eq_mul, Int.cast_natCast, heq] using hz
  refine ⟨hf, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (c / m)
    have hckm : c ≤ (k : ℝ) * m := le_of_lt ((div_lt_iff₀ hm).mp hk)
    let M : ℝ := (k : ℝ) * ∫ t in (0 : ℝ)..m, |f t|
    have hlim : Tendsto (fun T : ℝ ↦ T⁻¹ * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const M
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact mul_nonneg (inv_nonneg.mpr hT.le)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
      dsimp only [M]
      rw [← hperiod_mul k T]
      exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_abs T (T + (k : ℝ) * m))
  · obtain ⟨k, hk⟩ := exists_nat_gt (c / m)
    have hckm : c ≤ (k : ℝ) * m := le_of_lt ((div_lt_iff₀ hm).mp hk)
    let M : ℝ := (k : ℝ) * ∫ t in (0 : ℝ)..m, |f t|
    have hlim : Tendsto (fun T : ℝ ↦ T⁻¹ * M) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const M
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact mul_nonneg (inv_nonneg.mpr hT.le)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
      have hend : (-T - (k : ℝ) * m) + (k : ℝ) * m = -T := by ring
      dsimp only [M]
      rw [← hperiod_mul k (-T - (k : ℝ) * m), hend]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (hint_abs (-T - (k : ℝ) * m) (-T))

/-- The cosine function $\cos : \mathbb{R} \to \mathbb{R}$ belongs to Taberski's class $E$. -/
theorem isTaberskiClassE_cos : IsTaberskiClassE Real.cos :=
  IsTaberskiClassE.of_periodic Real.continuous_cos.locallyIntegrable Real.cos_periodic
    Real.two_pi_pos

/-- The sine function $\sin : \mathbb{R} \to \mathbb{R}$ belongs to Taberski's class $E$. -/
theorem isTaberskiClassE_sin : IsTaberskiClassE Real.sin :=
  IsTaberskiClassE.of_periodic Real.continuous_sin.locallyIntegrable Real.sin_periodic
    Real.two_pi_pos

/-! ### Scaled Fourier Coefficients and Partial Sums -/

/-- The $l$-scaled cosine coefficient
$a_k^l = l^{-1} \int_{-l}^l f(t) \cos(\pi k t / l)\,dt$. -/
def scaledCosCoeff (f : ℝ → ℝ) (l : ℝ) (k : ℕ) : ℝ :=
  l⁻¹ * ∫ t in (-l)..l, f t * Real.cos (Real.pi * (k : ℝ) * t / l)

/-- Definitional unfolding of `scaledCosCoeff`. -/
theorem scaledCosCoeff_def (f : ℝ → ℝ) (l : ℝ) :
    scaledCosCoeff f l =
      fun k : ℕ ↦ l⁻¹ * ∫ t in (-l)..l, f t * Real.cos (Real.pi * (k : ℝ) * t / l) := by
  rfl

/-- Pointwise evaluation of `scaledCosCoeff`. -/
@[grind =]
theorem scaledCosCoeff_apply (f : ℝ → ℝ) (l : ℝ) (k : ℕ) :
    scaledCosCoeff f l k = l⁻¹ * ∫ t in (-l)..l, f t * Real.cos (Real.pi * (k : ℝ) * t / l) := by
  rfl

/-- The $l$-scaled sine coefficient
$b_k^l = l^{-1} \int_{-l}^l f(t) \sin(\pi k t / l)\,dt$. -/
def scaledSinCoeff (f : ℝ → ℝ) (l : ℝ) (k : ℕ) : ℝ :=
  l⁻¹ * ∫ t in (-l)..l, f t * Real.sin (Real.pi * (k : ℝ) * t / l)

/-- Definitional unfolding of `scaledSinCoeff`. -/
theorem scaledSinCoeff_def (f : ℝ → ℝ) (l : ℝ) :
    scaledSinCoeff f l =
      fun k : ℕ ↦ l⁻¹ * ∫ t in (-l)..l, f t * Real.sin (Real.pi * (k : ℝ) * t / l) := by
  rfl

/-- Pointwise evaluation of `scaledSinCoeff`. -/
@[grind =]
theorem scaledSinCoeff_apply (f : ℝ → ℝ) (l : ℝ) (k : ℕ) :
    scaledSinCoeff f l k = l⁻¹ * ∫ t in (-l)..l, f t * Real.sin (Real.pi * (k : ℝ) * t / l) := by
  rfl

/-- The $l$-scaled $n$-th trigonometric partial sum
$S_n^l(x; f) = a_0^l / 2 + \sum_{k=1}^n (a_k^l \cos(\pi k x / l) + b_k^l \sin(\pi k x / l))$. -/
def scaledFourierPartialSum (f : ℝ → ℝ) (l : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  scaledCosCoeff f l 0 / 2 +
    ∑ k ∈ Finset.Icc 1 n,
      (scaledCosCoeff f l k * Real.cos (Real.pi * (k : ℝ) * x / l) +
        scaledSinCoeff f l k * Real.sin (Real.pi * (k : ℝ) * x / l))

/-- Definitional unfolding of `scaledFourierPartialSum`. -/
theorem scaledFourierPartialSum_def (f : ℝ → ℝ) (l : ℝ) (n : ℕ) :
    scaledFourierPartialSum f l n = fun x : ℝ ↦
      scaledCosCoeff f l 0 / 2 +
        ∑ k ∈ Finset.Icc 1 n,
          (scaledCosCoeff f l k * Real.cos (Real.pi * (k : ℝ) * x / l) +
            scaledSinCoeff f l k * Real.sin (Real.pi * (k : ℝ) * x / l)) := by
  rfl

/-- Pointwise evaluation of `scaledFourierPartialSum`. -/
@[grind =]
theorem scaledFourierPartialSum_apply (f : ℝ → ℝ) (l : ℝ) (n : ℕ) (x : ℝ) :
    scaledFourierPartialSum f l n x =
      scaledCosCoeff f l 0 / 2 +
        ∑ k ∈ Finset.Icc 1 n,
          (scaledCosCoeff f l k * Real.cos (Real.pi * (k : ℝ) * x / l) +
            scaledSinCoeff f l k * Real.sin (Real.pi * (k : ℝ) * x / l)) := by
  rfl

/-- At frequency $k = 0$, the scaled sine coefficient $b_0^l$ vanishes. -/
@[simp, grind =]
theorem scaledSinCoeff_zero_right (f : ℝ → ℝ) (l : ℝ) : scaledSinCoeff f l 0 = 0 := by
  simp [scaledSinCoeff_apply]

/-- At frequency $k = 0$, the scaled cosine coefficient reduces to $l^{-1} \int_{-l}^l f(t)\,dt$. -/
@[simp, grind =]
theorem scaledCosCoeff_zero_right (f : ℝ → ℝ) (l : ℝ) :
    scaledCosCoeff f l 0 = l⁻¹ * ∫ t in (-l)..l, f t := by
  simp [scaledCosCoeff_apply]

/-- At order $n = 0$, the scaled partial sum $S_0^l(x; f)$ reduces to
$(l^{-1} \int_{-l}^l f(t)\,dt) / 2$. -/
@[simp, grind =]
theorem scaledFourierPartialSum_zero_n (f : ℝ → ℝ) (l x : ℝ) :
    scaledFourierPartialSum f l 0 x = (l⁻¹ * ∫ t in (-l)..l, f t) / 2 := by
  simp [scaledFourierPartialSum_apply]

/-- The scaled trigonometric partial sum of the zero function vanishes identically. -/
@[simp, grind =]
theorem scaledFourierPartialSum_zero_fun (l : ℝ) (n : ℕ) (x : ℝ) :
    scaledFourierPartialSum 0 l n x = 0 := by
  simp [scaledFourierPartialSum_apply, scaledCosCoeff_apply, scaledSinCoeff_apply]

/-! ### Symmetric Second Difference $\phi_x(t)$, Integral $\Phi_x(h)$, and Continuity Modulus -/

/-- The symmetric second difference $\phi_x(t) = f(x + t) + f(x - t) - 2 f(x)$ at $x$. -/
def symmetricSecondDiff (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  f (x + t) + f (x - t) - 2 * f x

/-- Definitional unfolding of `symmetricSecondDiff`. -/
theorem symmetricSecondDiff_def (f : ℝ → ℝ) (x : ℝ) :
    symmetricSecondDiff f x = fun t : ℝ ↦ f (x + t) + f (x - t) - 2 * f x := by
  rfl

/-- Pointwise evaluation of `symmetricSecondDiff`. -/
@[grind =]
theorem symmetricSecondDiff_apply (f : ℝ → ℝ) (x t : ℝ) :
    symmetricSecondDiff f x t = f (x + t) + f (x - t) - 2 * f x := by
  rfl

/-- At displacement $t = 0$, the symmetric second difference $\phi_x(0)$ vanishes. -/
@[simp, grind =]
theorem symmetricSecondDiff_zero_right (f : ℝ → ℝ) (x : ℝ) :
    symmetricSecondDiff f x 0 = 0 := by
  rw [symmetricSecondDiff_apply, add_zero, sub_zero]
  ring

/-- The symmetric second difference $\phi_x(t)$ is an even function of $t$. -/
@[simp, grind =]
theorem symmetricSecondDiff_neg (f : ℝ → ℝ) (x t : ℝ) :
    symmetricSecondDiff f x (-t) = symmetricSecondDiff f x t := by
  rw [symmetricSecondDiff_apply, symmetricSecondDiff_apply, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- The integrated absolute symmetric second difference
$\Phi_x(h) = \int_0^h |\phi_x(t)|\,dt$. -/
def symmetricSecondDiffIntegral (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..h, |symmetricSecondDiff f x t|

/-- Definitional unfolding of `symmetricSecondDiffIntegral`. -/
theorem symmetricSecondDiffIntegral_def (f : ℝ → ℝ) (x : ℝ) :
    symmetricSecondDiffIntegral f x =
      fun h : ℝ ↦ ∫ t in (0 : ℝ)..h, |symmetricSecondDiff f x t| := by
  rfl

/-- Pointwise evaluation of `symmetricSecondDiffIntegral`. -/
@[grind =]
theorem symmetricSecondDiffIntegral_apply (f : ℝ → ℝ) (x h : ℝ) :
    symmetricSecondDiffIntegral f x h = ∫ t in (0 : ℝ)..h, |symmetricSecondDiff f x t| := by
  rfl

/-- At $h = 0$, $\Phi_x(0) = 0$. -/
@[simp, grind =]
theorem symmetricSecondDiffIntegral_zero_right (f : ℝ → ℝ) (x : ℝ) :
    symmetricSecondDiffIntegral f x 0 = 0 := by
  simp [symmetricSecondDiffIntegral_apply]

/-- $\Phi_x(h)$ is an odd function of $h$: $\Phi_x(-h) = -\Phi_x(h)$. -/
@[simp, grind =]
theorem symmetricSecondDiffIntegral_neg (f : ℝ → ℝ) (x h : ℝ) :
    symmetricSecondDiffIntegral f x (-h) = -symmetricSecondDiffIntegral f x h := by
  rw [symmetricSecondDiffIntegral_apply, symmetricSecondDiffIntegral_apply]
  have heven : (∫ t in (0 : ℝ)..(-h), |symmetricSecondDiff f x t|) =
      ∫ t in (0 : ℝ)..(-h), |symmetricSecondDiff f x (-t)| := by
    simp only [symmetricSecondDiff_neg]
  rw [heven, intervalIntegral.integral_comp_neg (fun t ↦ |symmetricSecondDiff f x t|), neg_neg,
    neg_zero, intervalIntegral.integral_symm 0 h]

/-- For $h \ge 0$, the integral $\Phi_x(h) = \int_0^h |\phi_x(t)|\,dt$ is nonnegative. -/
theorem symmetricSecondDiffIntegral_nonneg {f : ℝ → ℝ} (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ symmetricSecondDiffIntegral f x h := by
  exact intervalIntegral.integral_nonneg hh fun _ _ ↦ abs_nonneg _

/-- If $f$ is locally integrable on $\mathbb{R}$, then $t \mapsto \phi_x(t)$ is interval-integrable
on every bounded interval $[a, b]$. -/
theorem intervalIntegrable_symmetricSecondDiff {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (x a b : ℝ) :
    IntervalIntegrable (symmetricSecondDiff f x) volume a b := by
  have hint : ∀ u v : ℝ, IntervalIntegrable f volume u v :=
    fun u v ↦ (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have h1 : IntervalIntegrable (fun t ↦ f (x + t)) volume a b := by
    simpa only [add_sub_cancel_left] using (hint (x + a) (x + b)).comp_add_left x
  have h2 : IntervalIntegrable (fun t ↦ f (x - t)) volume a b := by
    simpa only [sub_sub_cancel] using (hint (x - a) (x - b)).comp_sub_left x
  rw [symmetricSecondDiff_def]
  exact (h1.add h2).sub intervalIntegrable_const

/-- If $f$ is locally integrable on $\mathbb{R}$, then $t \mapsto |\phi_x(t)|$ is
interval-integrable on every bounded interval $[a, b]$. -/
theorem intervalIntegrable_abs_symmetricSecondDiff {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (x a b : ℝ) :
    IntervalIntegrable (fun t ↦ |symmetricSecondDiff f x t|) volume a b := by
  simpa only [Real.norm_eq_abs] using (intervalIntegrable_symmetricSecondDiff hf x a b).norm

/-- If $f$ is locally integrable on $\mathbb{R}$, then $t \mapsto \phi_x(t)$ is locally integrable
on $\mathbb{R}$. -/
theorem locallyIntegrable_symmetricSecondDiff {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (x : ℝ) : LocallyIntegrable (symmetricSecondDiff f x) volume := by
  intro t₀
  have hmem : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hint := intervalIntegrable_symmetricSecondDiff hf x (t₀ - 1) (t₀ + 1)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at hint
  exact ⟨Set.Ioo (t₀ - 1) (t₀ + 1), hmem, hint⟩

/-- If $f$ is locally integrable on $\mathbb{R}$, then $t \mapsto |\phi_x(t)|$ is locally
integrable on $\mathbb{R}$. -/
theorem locallyIntegrable_abs_symmetricSecondDiff {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (x : ℝ) : LocallyIntegrable (fun t ↦ |symmetricSecondDiff f x t|) volume := by
  intro t₀
  have hmem : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hint := intervalIntegrable_abs_symmetricSecondDiff hf x (t₀ - 1) (t₀ + 1)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at hint
  exact ⟨Set.Ioo (t₀ - 1) (t₀ + 1), hmem, hint⟩

/-- Monotonicity of $\Phi_x(h)$ for $0 \le h_1 \le h_2$ when $f$ is locally integrable. -/
theorem symmetricSecondDiffIntegral_mono {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (x : ℝ)
    {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    symmetricSecondDiffIntegral f x h₁ ≤ symmetricSecondDiffIntegral f x h₂ := by
  exact intervalIntegral.integral_mono_interval le_rfl hh₁ hh
    (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (intervalIntegrable_abs_symmetricSecondDiff hf x 0 h₂)

/-- Because $\Phi_x(-h) = -\Phi_x(h)$ and $\Phi_x(0) = 0$, the two-sided condition
$\Phi_x(h) = o(h)$ as $h \to 0$ is equivalent to the right-hand condition $\Phi_x(h) = o(h)$ as
$h \to 0^+$. -/
theorem isLittleO_symmetricSecondDiffIntegral_nhds_zero_iff (f : ℝ → ℝ) (x : ℝ) :
    symmetricSecondDiffIntegral f x =o[𝓝 0] id ↔
      symmetricSecondDiffIntegral f x =o[𝓝[>] 0] id := by
  refine ⟨fun h ↦ h.mono nhdsWithin_le_nhds, fun ho ↦ Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_⟩
  have hpos : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < h → ‖symmetricSecondDiffIntegral f x h‖ ≤ c * ‖h‖ :=
    eventually_nhdsWithin_iff.mp (ho.bound hc)
  have hneg_tendsto : Tendsto (fun h : ℝ ↦ -h) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using
      ((continuous_neg : Continuous fun h : ℝ ↦ -h).continuousAt (x := 0)).tendsto
  have hneg : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < -h → ‖symmetricSecondDiffIntegral f x (-h)‖ ≤ c * ‖-h‖ :=
    hneg_tendsto.eventually hpos
  filter_upwards [hpos, hneg] with h hp hn
  rcases lt_trichotomy h 0 with hlt | rfl | hgt
  · simpa only [symmetricSecondDiffIntegral_neg, norm_neg, id_eq] using hn (neg_pos.mpr hlt)
  · simp
  · simpa only [id_eq] using hp hgt

/-- If $f$ is continuous on $(a', b')$ with $a' < a \le b < b'$, then for every $\varepsilon > 0$
one eventually has $|\Phi_x(h)| \le \varepsilon |h|$ as $h \to 0$ uniformly for $x \in [a, b]$. -/
theorem eventually_abs_symmetricSecondDiffIntegral_le_of_continuousOn {f : ℝ → ℝ}
    {a' a b b' : ℝ} (hf : ContinuousOn f (Set.Ioo a' b')) (ha : a' < a) (hab : a ≤ b)
    (hb : b < b') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 0, ∀ x ∈ Set.Icc a b, |symmetricSecondDiffIntegral f x h| ≤ ε * |h| := by
  let r : ℝ := min (a - a') (b' - b) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  have hr_left : a' < a - r := by dsimp only [r]; linarith [min_le_left (a - a') (b' - b)]
  have hr_right : b + r < b' := by dsimp only [r]; linarith [min_le_right (a - a') (b' - b)]
  have hsub : Set.Icc (a - r) (b + r) ⊆ Set.Ioo a' b' :=
    (Set.Icc_subset_Ioo_iff (by linarith)).mpr ⟨hr_left, hr_right⟩
  have hf_Icc : ContinuousOn f (Set.Icc (a - r) (b + r)) := hf.mono hsub
  have huc : UniformContinuousOn f (Set.Icc (a - r) (b + r)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_Icc
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  let δ' : ℝ := min r δ
  have hδ' : 0 < δ' := lt_min hr hδ
  have hnonneg_bound : ∀ h : ℝ, 0 ≤ h → h < δ' → ∀ x ∈ Set.Icc a b,
      |symmetricSecondDiffIntegral f x h| ≤ ε * |h| := by
    intro h hh0 hhδ x hx
    have hhr : h < r := lt_of_lt_of_le hhδ (min_le_left _ _)
    have hhδ_raw : h < δ := lt_of_lt_of_le hhδ (min_le_right _ _)
    have hmap_add : Set.MapsTo (fun t : ℝ ↦ x + t) (Set.Icc 0 h) (Set.Icc (a - r) (b + r)) :=
      fun t ht ↦ ⟨by linarith [hx.1, ht.1, hr], by linarith [hx.2, ht.2, hhr]⟩
    have hmap_sub : Set.MapsTo (fun t : ℝ ↦ x - t) (Set.Icc 0 h) (Set.Icc (a - r) (b + r)) :=
      fun t ht ↦ ⟨by linarith [hx.1, ht.2, hhr], by linarith [hx.2, ht.1, hr]⟩
    have hx_mem : x ∈ Set.Icc (a - r) (b + r) :=
      ⟨by linarith [hx.1, hr], by linarith [hx.2, hr]⟩
    have hcont : ContinuousOn (fun t : ℝ ↦ |symmetricSecondDiff f x t|) (Set.Icc 0 h) := by
      refine ContinuousOn.abs ?_
      rw [symmetricSecondDiff_def]
      exact ((hf_Icc.comp (continuous_const.add continuous_id).continuousOn hmap_add).add
        (hf_Icc.comp (continuous_const.sub continuous_id).continuousOn hmap_sub)).sub
        continuousOn_const
    have hint : IntervalIntegrable (fun t : ℝ ↦ |symmetricSecondDiff f x t|) volume 0 h :=
      hcont.intervalIntegrable_of_Icc hh0
    have hpt : ∀ t ∈ Set.Icc 0 h, |symmetricSecondDiff f x t| ≤ ε := by
      intro t ht
      have hd1 : dist (x + t) x < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt ht.2 hhδ_raw
      have hd2 : dist (x - t) x < δ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg ht.1]
        exact lt_of_le_of_lt ht.2 hhδ_raw
      have hf1 : |f (x + t) - f x| < ε / 2 := by
        simpa only [Real.dist_eq] using hδ_uc (x + t) (hmap_add ht) x hx_mem hd1
      have hf2 : |f (x - t) - f x| < ε / 2 := by
        simpa only [Real.dist_eq] using hδ_uc (x - t) (hmap_sub ht) x hx_mem hd2
      calc
        |symmetricSecondDiff f x t|
            = |(f (x + t) - f x) + (f (x - t) - f x)| := by
              rw [symmetricSecondDiff_apply]; ring_nf
        _ ≤ |f (x + t) - f x| + |f (x - t) - f x| := abs_add_le _ _
        _ ≤ ε := by linarith
    rw [abs_of_nonneg (symmetricSecondDiffIntegral_nonneg x hh0), abs_of_nonneg hh0,
      symmetricSecondDiffIntegral_apply]
    calc
      (∫ t in (0 : ℝ)..h, |symmetricSecondDiff f x t|)
          ≤ ∫ _ in (0 : ℝ)..h, ε :=
            intervalIntegral.integral_mono_on hh0 hint intervalIntegrable_const hpt
      _ = ε * h := by simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ') hδ'] with h hh x hx
  rcases le_or_gt 0 h with hh0 | hhneg
  · exact hnonneg_bound h hh0 hh.2 x hx
  · simpa only [symmetricSecondDiffIntegral_neg, abs_neg] using
      hnonneg_bound (-h) (neg_nonneg.mpr hhneg.le) (neg_lt.mp hh.1) x hx

/-- If $f$ is continuous on $(a', b')$ with $a' < a \le b < b'$, then $\Phi_x(h) / h \to 0$
uniformly for $x \in [a, b]$ as $h \to 0$ ($h \ne 0$). -/
theorem tendstoUniformlyOn_symmetricSecondDiffIntegral_div_of_continuousOn {f : ℝ → ℝ}
    {a' a b b' : ℝ} (hf : ContinuousOn f (Set.Ioo a' b')) (ha : a' < a) (hab : a ≤ b)
    (hb : b < b') :
    TendstoUniformlyOn (fun h x ↦ symmetricSecondDiffIntegral f x h / h) 0 (𝓝[≠] 0)
      (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev := eventually_abs_symmetricSecondDiffIntegral_le_of_continuousOn hf ha hab hb
    (half_pos hε)
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hne x hx
  have hne' : h ≠ 0 := Set.mem_compl_singleton_iff.mp hne
  have habs_pos : 0 < |h| := abs_pos.mpr hne'
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_div]
  have hdiv : |symmetricSecondDiffIntegral f x h| / |h| ≤ ε / 2 :=
    (div_le_iff₀ habs_pos).mpr (hh x hx)
  linarith

/-! ### Scaled Dirichlet Kernel, Decomposition Integrals, and Joint Limit Filter -/

/-- The $l$-scaled Dirichlet kernel
$D_n^l(t) = \dfrac{\sin((2n+1)\pi t / (2l))}{2 \sin(\pi t / (2l))}$. -/
def scaledDirichletKernel (l : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sin ((2 * (n : ℝ) + 1) * Real.pi * t / (2 * l)) /
    (2 * Real.sin (Real.pi * t / (2 * l)))

/-- Definitional unfolding of `scaledDirichletKernel`. -/
theorem scaledDirichletKernel_def (l : ℝ) (n : ℕ) :
    scaledDirichletKernel l n = fun t : ℝ ↦
      Real.sin ((2 * (n : ℝ) + 1) * Real.pi * t / (2 * l)) /
        (2 * Real.sin (Real.pi * t / (2 * l))) := by
  rfl

/-- Pointwise evaluation of `scaledDirichletKernel`. -/
@[grind =]
theorem scaledDirichletKernel_apply (l : ℝ) (n : ℕ) (t : ℝ) :
    scaledDirichletKernel l n t =
      Real.sin ((2 * (n : ℝ) + 1) * Real.pi * t / (2 * l)) /
        (2 * Real.sin (Real.pi * t / (2 * l))) := by
  rfl

/-- The cotangent factor $\chi_l(t) = \frac{1}{2} \phi_x(t) \cot(\pi t / (2l))$ in the Dirichlet
kernel decomposition. -/
def dirichletCotTerm (f : ℝ → ℝ) (l : ℝ) (x t : ℝ) : ℝ :=
  (1 / 2) * symmetricSecondDiff f x t * Real.cot (Real.pi * t / (2 * l))

/-- Definitional unfolding of `dirichletCotTerm`. -/
theorem dirichletCotTerm_def (f : ℝ → ℝ) (l : ℝ) (x : ℝ) :
    dirichletCotTerm f l x =
      fun t : ℝ ↦ (1 / 2) * symmetricSecondDiff f x t * Real.cot (Real.pi * t / (2 * l)) := by
  rfl

/-- Pointwise evaluation of `dirichletCotTerm`. -/
@[grind =]
theorem dirichletCotTerm_apply (f : ℝ → ℝ) (l : ℝ) (x t : ℝ) :
    dirichletCotTerm f l x t =
      (1 / 2) * symmetricSecondDiff f x t * Real.cot (Real.pi * t / (2 * l)) := by
  rfl

/-- The sine component
$M_n^l(x) = l^{-1} \int_0^l \chi_l(t) \sin(\pi n t / l)\,dt$ of the general Dirichlet integral. -/
def dirichletSinIntegral (f : ℝ → ℝ) (l : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  l⁻¹ * ∫ t in (0 : ℝ)..l, dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l)

/-- Definitional unfolding of `dirichletSinIntegral`. -/
theorem dirichletSinIntegral_def (f : ℝ → ℝ) (l : ℝ) (n : ℕ) :
    dirichletSinIntegral f l n = fun x : ℝ ↦
      l⁻¹ * ∫ t in (0 : ℝ)..l,
        dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l) := by
  rfl

/-- Pointwise evaluation of `dirichletSinIntegral`. -/
@[grind =]
theorem dirichletSinIntegral_apply (f : ℝ → ℝ) (l : ℝ) (n : ℕ) (x : ℝ) :
    dirichletSinIntegral f l n x =
      l⁻¹ * ∫ t in (0 : ℝ)..l,
        dirichletCotTerm f l x t * Real.sin (Real.pi * (n : ℝ) * t / l) := by
  rfl

/-- The cosine component
$N_n^l(x) = (2l)^{-1} \int_0^l \phi_x(t) \cos(\pi n t / l)\,dt$ of the general Dirichlet
integral. -/
def dirichletCosIntegral (f : ℝ → ℝ) (l : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (2 * l)⁻¹ * ∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * Real.cos (Real.pi * (n : ℝ) * t / l)

/-- Definitional unfolding of `dirichletCosIntegral`. -/
theorem dirichletCosIntegral_def (f : ℝ → ℝ) (l : ℝ) (n : ℕ) :
    dirichletCosIntegral f l n = fun x : ℝ ↦
      (2 * l)⁻¹ *
        ∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * Real.cos (Real.pi * (n : ℝ) * t / l) := by
  rfl

/-- Pointwise evaluation of `dirichletCosIntegral`. -/
@[grind =]
theorem dirichletCosIntegral_apply (f : ℝ → ℝ) (l : ℝ) (n : ℕ) (x : ℝ) :
    dirichletCosIntegral f l n x =
      (2 * l)⁻¹ *
        ∫ t in (0 : ℝ)..l, symmetricSecondDiff f x t * Real.cos (Real.pi * (n : ℝ) * t / l) := by
  rfl

/-- The joint limit filter on $\mathbb{N} \times \mathbb{R}$ encoding $n \to +\infty$,
$l \to +\infty$, and $\eta = l / n \to 0$. -/
def dirichletJointFilter : Filter (ℕ × ℝ) :=
  (atTop ×ˢ atTop) ⊓ Filter.comap (fun p : ℕ × ℝ ↦ p.2 / (p.1 : ℝ)) (𝓝 0)

/-- Definitional unfolding of `dirichletJointFilter`. -/
theorem dirichletJointFilter_def :
    dirichletJointFilter =
      (atTop ×ˢ atTop) ⊓ Filter.comap (fun p : ℕ × ℝ ↦ p.2 / (p.1 : ℝ)) (𝓝 0) := by
  rfl

/-- The scaled Dirichlet kernel $D_n^l(t)$ is an even function of $t$. -/
@[simp, grind =]
theorem scaledDirichletKernel_neg (l : ℝ) (n : ℕ) (t : ℝ) :
    scaledDirichletKernel l n (-t) = scaledDirichletKernel l n t := by
  rw [scaledDirichletKernel_apply, scaledDirichletKernel_apply]
  have h1 : (2 * (n : ℝ) + 1) * Real.pi * (-t) / (2 * l) =
      -((2 * (n : ℝ) + 1) * Real.pi * t / (2 * l)) := by ring
  have h2 : Real.pi * (-t) / (2 * l) = -(Real.pi * t / (2 * l)) := by ring
  rw [h1, h2, Real.sin_neg, Real.sin_neg, mul_neg, neg_div_neg_eq]

/-- Telescoping sine-cosine identity
$2 \sin(\pi t / (2l)) \bigl(\frac{1}{2} + \sum_{k=1}^n \cos(\pi k t / l)\bigr) =
\sin((2n + 1)\pi t / (2l))$. -/
theorem sin_mul_scaledDirichletKernel (l : ℝ) (n : ℕ) (t : ℝ) :
    2 * Real.sin (Real.pi * t / (2 * l)) *
        (1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (Real.pi * (k : ℝ) * t / l)) =
      Real.sin ((2 * (n : ℝ) + 1) * Real.pi * t / (2 * l)) := by
  let u : ℝ := Real.pi * t / l
  have hu_half : Real.pi * t / (2 * l) = u / 2 := by
    rw [mul_comm (2 : ℝ) l, ← div_div]
  have hu_odd : ∀ m : ℕ, (2 * (m : ℝ) + 1) * Real.pi * t / (2 * l) =
      (2 * (m : ℝ) + 1) * u / 2 := by
    intro m
    rw [mul_comm (2 : ℝ) l, ← div_div]
    ring
  have hu_mul : ∀ k : ℕ, Real.pi * (k : ℝ) * t / l = (k : ℝ) * u := by
    intro k
    dsimp only [u]
    ring
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, add_zero,
      Nat.cast_zero, mul_zero, zero_add, one_mul, hu_half]
    ring
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ← add_assoc, mul_add, ih, hu_half,
      hu_mul (n + 1), hu_odd n, hu_odd (n + 1)]
    have hprod := Real.two_mul_sin_mul_cos (u / 2) (((n + 1 : ℕ) : ℝ) * u)
    have hsub : u / 2 - ((n + 1 : ℕ) : ℝ) * u = -((2 * (n : ℝ) + 1) * u / 2) := by
      push_cast; ring
    have hadd : u / 2 + ((n + 1 : ℕ) : ℝ) * u = (2 * ((n + 1 : ℕ) : ℝ) + 1) * u / 2 := by
      push_cast; ring
    rw [hprod, hsub, hadd, Real.sin_neg]
    ring

/-- Away from the zeros of $\sin(\pi t / (2l))$, the scaled Dirichlet kernel equals the cosine
polynomial $\frac{1}{2} + \sum_{k=1}^n \cos(\pi k t / l)$. -/
theorem scaledDirichletKernel_eq_sum_cos {l : ℝ} (n : ℕ) {t : ℝ}
    (hsin : Real.sin (Real.pi * t / (2 * l)) ≠ 0) :
    scaledDirichletKernel l n t =
      1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (Real.pi * (k : ℝ) * t / l) := by
  rw [scaledDirichletKernel_apply, ← sin_mul_scaledDirichletKernel l n t,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hsin)]

/-- For $l \ne 0$, the scaled Dirichlet kernel $D_n^l$ agrees almost everywhere with
$t \mapsto \frac{1}{2} + \sum_{k=1}^n \cos(\pi k t / l)$ with respect to Lebesgue measure. -/
theorem scaledDirichletKernel_ae_eq_sum_cos {l : ℝ} (hl : l ≠ 0) (n : ℕ) :
    scaledDirichletKernel l n =ᵐ[volume]
      fun t ↦ 1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (Real.pi * (k : ℝ) * t / l) := by
  have hsub : {t : ℝ | Real.sin (Real.pi * t / (2 * l)) = 0} ⊆
      Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * l)) := by
    intro t ht
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ht
    refine ⟨k, ?_⟩
    have h2l : 2 * l ≠ 0 := mul_ne_zero two_ne_zero hl
    have hmul : (k : ℝ) * Real.pi * (2 * l) = Real.pi * t :=
      (eq_div_iff h2l).mp hk
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hnull : volume {t : ℝ | Real.sin (Real.pi * t / (2 * l)) = 0} = 0 :=
    measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  have hae : ∀ᵐ t ∂volume, Real.sin (Real.pi * t / (2 * l)) ≠ 0 :=
    ae_iff.mpr (by simpa only [Classical.not_not] using hnull)
  filter_upwards [hae] with t ht using scaledDirichletKernel_eq_sum_cos n ht

/-- Normalization $l^{-1} \int_0^l D_n^l(t)\,dt = \frac{1}{2}$ of the scaled Dirichlet kernel for
every $l > 0$ and $n \in \mathbb{N}$. -/
theorem mul_inv_integral_scaledDirichletKernel {l : ℝ} (hl : 0 < l) (n : ℕ) :
    l⁻¹ * (∫ t in (0 : ℝ)..l, scaledDirichletKernel l n t) = 1 / 2 := by
  have hcongr : (∫ t in (0 : ℝ)..l, scaledDirichletKernel l n t) =
      ∫ t in (0 : ℝ)..l, (1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (Real.pi * (k : ℝ) * t / l)) :=
    intervalIntegral.integral_congr_ae
      ((scaledDirichletKernel_ae_eq_sum_cos hl.ne' n).mono fun _ ht _ ↦ ht)
  have hterm_int : ∀ k ∈ Finset.Icc 1 n,
      IntervalIntegrable (fun t : ℝ ↦ Real.cos (Real.pi * (k : ℝ) * t / l)) volume 0 l :=
    fun k _ ↦ (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).div_const l)).intervalIntegrable 0 l
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, Real.cos (Real.pi * (k : ℝ) * t / l)) volume 0 l := by
    convert IntervalIntegrable.sum (Finset.Icc 1 n) hterm_int using 1
    ext t
    simp only [Finset.sum_apply]
  have hcos_zero : ∀ k ∈ Finset.Icc 1 n,
      (∫ t in (0 : ℝ)..l, Real.cos (Real.pi * (k : ℝ) * t / l)) = 0 := by
    intro k hk
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    let c : ℝ := Real.pi * (k : ℝ) / l
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hk_pos.ne') hl.ne'
    have heq : (fun t : ℝ ↦ Real.cos (Real.pi * (k : ℝ) * t / l)) = fun t ↦ Real.cos (c * t) := by
      ext t; dsimp only [c]; ring_nf
    have hcl : c * l = (k : ℝ) * Real.pi := by
      dsimp only [c]
      rw [div_mul_cancel₀ _ hl.ne', mul_comm]
    rw [heq, intervalIntegral.integral_comp_mul_left _ hc, mul_zero, hcl, integral_cos,
      Real.sin_nat_mul_pi, Real.sin_zero, sub_self, smul_zero]
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hsum_int,
    intervalIntegral.integral_finsetSum hterm_int, Finset.sum_eq_zero hcos_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [hl.ne']

/-- Trigonometric decomposition
$D_n^l(t) = \frac{1}{2} \cot(\pi t / (2l)) \sin(\pi n t / l) + \frac{1}{2} \cos(\pi n t / l)$
away from the zeros of $\sin(\pi t / (2l))$. -/
theorem scaledDirichletKernel_eq_cot_sin_add_cos {l : ℝ} (n : ℕ) {t : ℝ}
    (hsin : Real.sin (Real.pi * t / (2 * l)) ≠ 0) :
    scaledDirichletKernel l n t =
      (1 / 2) * Real.cot (Real.pi * t / (2 * l)) * Real.sin (Real.pi * (n : ℝ) * t / l) +
        (1 / 2) * Real.cos (Real.pi * (n : ℝ) * t / l) := by
  let α : ℝ := Real.pi * (n : ℝ) * t / l
  let β : ℝ := Real.pi * t / (2 * l)
  have hβ : Real.sin β ≠ 0 := hsin
  have hang : (2 * (n : ℝ) + 1) * Real.pi * t / (2 * l) = α + β := by
    dsimp only [α, β]
    rw [mul_comm (2 : ℝ) l, ← div_div, ← div_div]
    ring
  rw [scaledDirichletKernel_apply, hang]
  change Real.sin (α + β) / (2 * Real.sin β) =
    (1 / 2) * Real.cot β * Real.sin α + (1 / 2) * Real.cos α
  rw [Real.sin_add, Real.cot_eq_cos_div_sin]
  field_simp [hβ]

/-- The joint limit filter `dirichletJointFilter` is nontrivial, witnessed along the sequence
$k \mapsto ((k + 1)^2, k + 1)$. -/
instance instNeBotDirichletJointFilter : Filter.NeBot dirichletJointFilter := by
  have hk_add : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun k : ℕ ↦ (k + 1) ^ 2) atTop atTop :=
    tendsto_atTop_mono
      (fun k ↦ (Nat.le_add_right k 1).trans (Nat.le_self_pow two_ne_zero (k + 1))) tendsto_id
  have h3 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / (((k + 1) ^ 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hk_add).congr fun k ↦ ?_
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [Function.comp_apply]
    push_cast
    field_simp [hpos.ne']
  have htend : Tendsto (fun k : ℕ ↦ ((k + 1) ^ 2, (k : ℝ) + 1)) atTop dirichletJointFilter := by
    rw [dirichletJointFilter_def, tendsto_inf, tendsto_comap_iff]
    exact ⟨h1.prodMk hk_add, h3⟩
  exact htend.neBot

/-- Along `dirichletJointFilter`, the discrete frequency parameter $n = p.1$ tends to $+\infty$. -/
theorem tendsto_fst_dirichletJointFilter : Tendsto Prod.fst dirichletJointFilter atTop := by
  exact tendsto_fst.mono_left inf_le_left

/-- Along `dirichletJointFilter`, the interval half-length $l = p.2$ tends to $+\infty$. -/
theorem tendsto_snd_dirichletJointFilter : Tendsto Prod.snd dirichletJointFilter atTop := by
  exact tendsto_snd.mono_left inf_le_left

/-- Along `dirichletJointFilter`, the ratio $\eta = l / n$ tends to $0$. -/
theorem tendsto_div_dirichletJointFilter :
    Tendsto (fun p : ℕ × ℝ ↦ p.2 / (p.1 : ℝ)) dirichletJointFilter (𝓝 0) := by
  exact tendsto_comap.mono_left inf_le_right

/-- Eventually along `dirichletJointFilter`, one has $1 \le n$ and $0 < l$. -/
theorem eventually_pos_dirichletJointFilter :
    ∀ᶠ p in dirichletJointFilter, 1 ≤ p.1 ∧ 0 < p.2 :=
  (tendsto_fst_dirichletJointFilter.eventually (eventually_ge_atTop 1)).and
    (tendsto_snd_dirichletJointFilter.eventually (eventually_gt_atTop 0))

end

end Papers.arxiv_2311_16212

end
