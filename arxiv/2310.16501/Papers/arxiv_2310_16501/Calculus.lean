module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Li, Tianjiao Feng, Xiudeng Zheng,
   Sabin Lessard, Yi Tao, "Noise-induced stochastic Nash equilibrium", arXiv:2310.16501 (v1),
   https://arxiv.org/abs/2310.16501v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2310_16501.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Stochastic Nash Equilibrium: Parametric Integral Calculus and Strict Concavity

Differentiation under the expectation sign for $Q(u, v) = \langle \log(\mathbf{u} \cdot
\mathbf{A}\mathbf{v}) \rangle$, first- and second-order partial derivatives with respect to $u$
and $v$, strict concavity of $u \mapsto Q(u, v)$ when $\mathbb{P}((\mathbf{A}\mathbf{v})_1 =
(\mathbf{A}\mathbf{v})_2) < 1$, and second-order $v$-derivatives used in the bifurcation analysis.

## Main declarations

- `rowDiff`: payoff difference $(\mathbf{u}^T \mathbf{M})_1 - (\mathbf{u}^T \mathbf{M})_2$.
- `dQdu`, `d2Qdu2`: first and second partial derivatives $\partial Q/\partial u$ and
  $\partial^2 Q/\partial u^2$.
- `dFdv`, `d2Fdv2`: first and second partial derivatives $\partial F/\partial v$ and
  $\partial^2 F/\partial v^2$ of $F(u, v) = \partial Q(u, v)/\partial u$.
- `hasDerivAt_expectedLogPayoff_left`, `hasDerivAt_dQdu_left`: differentiation under the integral
  with respect to $u$ on $[0, 1]$.
- `d2Qdu2_le_bound`, `d2Qdu2_eq_zero_iff`, `strictAntiOn_dQdu`, `strictConcaveOn_expectedLogPayoff`:
  concavity bounds and strict concavity of $u \mapsto Q(u, v)$.
- `hasDerivAt_dQdu_right`, `continuousOn_dQdu_right`, `hasDerivAt_dFdv_right`: $v$-regularity
  and first/second $v$-derivatives of $F(u, v)$.

## Source correspondence

- `Li_etal_Stochastic_Nash_arXiv.tex`, `arXiv:2310.16501v1`:
  - Eq. (A2)–(A5) (lines 393–414): $\partial Q/\partial u$, $\partial^2 Q/\partial u^2$,
    upper bound $-B^{-2} \langle ((\mathbf{A}\mathbf{v})_1 - (\mathbf{A}\mathbf{v})_2)^2 \rangle$,
    and vanishing criterion.
  - Eq. (A15) (lines 499–508): strict concavity of $u \mapsto Q(u, v)$ on $[0, 1]$ when
    $\mathbb{P}((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2) < 1$.
  - Eq. (A19), (A21) (lines 561–570, 600–608): $\partial F/\partial v$ and
    $\partial^2 F/\partial v^2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16501

open MeasureTheory

/-- Row payoff difference $(\mathbf{u}^T \mathbf{M})_1 - (\mathbf{u}^T \mathbf{M})_2 =
u(m_{11} - m_{12}) + (1 - u)(m_{21} - m_{22})$. -/
noncomputable def rowDiff (M : PayoffMatrix2) (u : ℝ) : ℝ :=
  u * (M 0 0 - M 0 1) + (1 - u) * (M 1 0 - M 1 1)

@[simp]
lemma rowDiff_eq (M : PayoffMatrix2) (u : ℝ) :
    rowDiff M u = u * (M 0 0 - M 0 1) + (1 - u) * (M 1 0 - M 1 1) := by
  simp [rowDiff]

lemma strategyPayoff_eq_add_mul_rowDiff (M : PayoffMatrix2) (u v : ℝ) :
    strategyPayoff M u v = strategyPayoff M u 0 + v * rowDiff M u := by
  simp only [strategyPayoff_eq, rowDiff_eq]
  ring

lemma contrastPayoff_mul_strategyPayoff_sub (M : PayoffMatrix2) (u v : ℝ) :
    contrastPayoff M * strategyPayoff M u v - strategyDiff M v * rowDiff M u = M.det := by
  simp only [contrastPayoff_def, strategyPayoff_eq, strategyDiff_eq, rowDiff_eq,
    Matrix.det_fin_two]
  ring

lemma rowDiff_sub_rowDiff (M : PayoffMatrix2) (u v : ℝ) :
    rowDiff M u - rowDiff M v = (u - v) * contrastPayoff M := by
  simp only [rowDiff_eq, contrastPayoff_def]
  ring

lemma IsUniformlyBoundedPos.abs_rowDiff_le {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |rowDiff (A ω) u| ≤ hi - lo := by
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h00_ge := h.entry_ge ω 0 0
  have h00_le := h.entry_le ω 0 0
  have h01_ge := h.entry_ge ω 0 1
  have h01_le := h.entry_le ω 0 1
  have h10_ge := h.entry_ge ω 1 0
  have h10_le := h.entry_le ω 1 0
  have h11_ge := h.entry_ge ω 1 1
  have h11_le := h.entry_le ω 1 1
  rw [rowDiff_eq, abs_le]
  constructor <;> nlinarith

lemma IsUniformlyBoundedPos.abs_det_le {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) :
    |(A ω).det| ≤ hi ^ 2 := by
  have h00_ge := h.entry_ge ω 0 0
  have h00_le := h.entry_le ω 0 0
  have h01_ge := h.entry_ge ω 0 1
  have h01_le := h.entry_le ω 0 1
  have h10_ge := h.entry_ge ω 1 0
  have h10_le := h.entry_le ω 1 0
  have h11_ge := h.entry_ge ω 1 1
  have h11_le := h.entry_le ω 1 1
  have hlo : 0 ≤ lo := le_of_lt h.lo_pos
  rw [Matrix.det_fin_two, abs_le]
  constructor <;> nlinarith

lemma MeasurablePayoff.measurable_rowDiff {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → PayoffMatrix2} (hA : MeasurablePayoff A) (u : ℝ) :
    Measurable (fun ω ↦ rowDiff (A ω) u) := by
  have h00 := hA.measurable_entry 0 0
  have h01 := hA.measurable_entry 0 1
  have h10 := hA.measurable_entry 1 0
  have h11 := hA.measurable_entry 1 1
  simp only [rowDiff_eq]
  fun_prop

/-- Margin radius ensuring $\mathbf{u} \cdot \mathbf{A}(\omega)\mathbf{v} \ge A/2 > 0$ on an
open neighborhood of $[0, 1]$. -/
noncomputable def marginRadius (lo hi : ℝ) : ℝ :=
  lo / (2 * (hi - lo + 1))

lemma marginRadius_pos {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    0 < marginRadius lo hi := by
  unfold marginRadius
  positivity

lemma strategyPayoff_ge_half_lo_left {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (hA : IsUniformlyBoundedPos A lo hi) (ω : Ω) {u₀ u v : ℝ}
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Metric.ball u₀ (marginRadius lo hi)) :
    lo / 2 ≤ strategyPayoff (A ω) u v := by
  have hrad : |u - u₀| < marginRadius lo hi := by
    simpa [Real.dist_eq] using Metric.mem_ball.mp hu
  have hdiff : |strategyDiff (A ω) v| ≤ hi - lo := hA.abs_strategyDiff_le ω hv
  have hpay₀ : lo ≤ strategyPayoff (A ω) u₀ v := hA.strategyPayoff_ge ω hu₀ hv
  have hlohi : lo ≤ hi := hA.lo_le_hi ω
  have hmr : 0 ≤ marginRadius lo hi := le_of_lt (marginRadius_pos hA.lo_pos hlohi)
  have hdecomp : strategyPayoff (A ω) u v =
      strategyPayoff (A ω) u₀ v + (u - u₀) * strategyDiff (A ω) v := by
    rw [strategyPayoff_eq_add_mul_diff (A ω) u v, strategyPayoff_eq_add_mul_diff (A ω) u₀ v]
    ring
  have habs : |(u - u₀) * strategyDiff (A ω) v| ≤ lo / 2 := by
    rw [abs_mul]
    have h1 : |u - u₀| * |strategyDiff (A ω) v| ≤ marginRadius lo hi * (hi - lo) := by
      gcongr
    have h2 : marginRadius lo hi * (hi - lo) ≤ lo / 2 := by
      unfold marginRadius
      have hden : 0 < hi - lo + 1 := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hA.lo_pos]
    exact h1.trans h2
  have hlow := (abs_le.mp habs).1
  linarith

lemma strategyPayoff_ge_half_lo_right {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (hA : IsUniformlyBoundedPos A lo hi) (ω : Ω) {u v₀ v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Metric.ball v₀ (marginRadius lo hi)) :
    lo / 2 ≤ strategyPayoff (A ω) u v := by
  have hrad : |v - v₀| < marginRadius lo hi := by
    simpa [Real.dist_eq] using Metric.mem_ball.mp hv
  have hdiff : |rowDiff (A ω) u| ≤ hi - lo := hA.abs_rowDiff_le ω hu
  have hpay₀ : lo ≤ strategyPayoff (A ω) u v₀ := hA.strategyPayoff_ge ω hu hv₀
  have hlohi : lo ≤ hi := hA.lo_le_hi ω
  have hmr : 0 ≤ marginRadius lo hi := le_of_lt (marginRadius_pos hA.lo_pos hlohi)
  have hdecomp : strategyPayoff (A ω) u v =
      strategyPayoff (A ω) u v₀ + (v - v₀) * rowDiff (A ω) u := by
    rw [strategyPayoff_eq_add_mul_rowDiff (A ω) u v, strategyPayoff_eq_add_mul_rowDiff (A ω) u v₀]
    ring
  have habs : |(v - v₀) * rowDiff (A ω) u| ≤ lo / 2 := by
    rw [abs_mul]
    have h1 : |v - v₀| * |rowDiff (A ω) u| ≤ marginRadius lo hi * (hi - lo) := by
      gcongr
    have h2 : marginRadius lo hi * (hi - lo) ≤ lo / 2 := by
      unfold marginRadius
      have hden : 0 < hi - lo + 1 := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hA.lo_pos]
    exact h1.trans h2
  have hlow := (abs_le.mp habs).1
  linarith

/-- First partial derivative $F(u, v) = \frac{\partial Q(u, v)}{\partial u} =
\left\langle \frac{(\mathbf{A}\mathbf{v})_1 - (\mathbf{A}\mathbf{v})_2}
{\mathbf{u} \cdot \mathbf{A}\mathbf{v}} \right\rangle$. -/
noncomputable def dQdu {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) : ℝ :=
  ∫ ω, (strategyDiff (A ω) v / strategyPayoff (A ω) u v) ∂ℙ

lemma dQdu_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) :
    dQdu ℙ A u v = ∫ ω, (strategyDiff (A ω) v / strategyPayoff (A ω) u v) ∂ℙ := by
  simp [dQdu]

/-- Second partial derivative $\frac{\partial^2 Q(u, v)}{\partial u^2} =
-\left\langle \frac{((\mathbf{A}\mathbf{v})_1 - (\mathbf{A}\mathbf{v})_2)^2}
{(\mathbf{u} \cdot \mathbf{A}\mathbf{v})^2} \right\rangle$. -/
noncomputable def d2Qdu2 {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) : ℝ :=
  -∫ ω, ((strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u v) ^ 2) ∂ℙ

lemma d2Qdu2_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) :
    d2Qdu2 ℙ A u v = -∫ ω, ((strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u v) ^ 2) ∂ℙ := by
  simp [d2Qdu2]

/-- First partial derivative $\frac{\partial F(u, v)}{\partial v} =
\left\langle \frac{\det \mathbf{A}}{(\mathbf{u} \cdot \mathbf{A}\mathbf{v})^2} \right\rangle$
of $F(u, v) = \partial Q(u, v)/\partial u$. -/
noncomputable def dFdv {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) : ℝ :=
  ∫ ω, ((A ω).det / (strategyPayoff (A ω) u v) ^ 2) ∂ℙ

lemma dFdv_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) :
    dFdv ℙ A u v = ∫ ω, ((A ω).det / (strategyPayoff (A ω) u v) ^ 2) ∂ℙ := by
  simp [dFdv]

/-- Literal Eq. (A19) form of $\partial F(u, v)/\partial v$. -/
lemma dFdv_eq_paper_form {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) :
    dFdv ℙ A u v =
      ∫ ω, ((contrastPayoff (A ω) * strategyPayoff (A ω) u v -
          strategyDiff (A ω) v * rowDiff (A ω) u) /
        (strategyPayoff (A ω) u v) ^ 2) ∂ℙ := by
  rw [dFdv_def]
  congr 1
  ext ω
  rw [contrastPayoff_mul_strategyPayoff_sub]

/-- Second partial derivative $\frac{\partial^2 F(u, v)}{\partial v^2} =
-2\left\langle \frac{(\det \mathbf{A}) \cdot ((\mathbf{u}^T \mathbf{A})_1 -
(\mathbf{u}^T \mathbf{A})_2)}{(\mathbf{u} \cdot \mathbf{A}\mathbf{v})^3} \right\rangle$. -/
noncomputable def d2Fdv2 {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) : ℝ :=
  -2 * ∫ ω, ((A ω).det * rowDiff (A ω) u / (strategyPayoff (A ω) u v) ^ 3) ∂ℙ

lemma d2Fdv2_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) :
    d2Fdv2 ℙ A u v =
      -2 * ∫ ω, ((A ω).det * rowDiff (A ω) u / (strategyPayoff (A ω) u v) ^ 3) ∂ℙ := by
  simp [d2Fdv2]

section CalculusProperties

variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
  {A : Ω → PayoffMatrix2} {lo hi : ℝ}

include ℙ in
private lemma lo_le_hi_of_prob (hAb : IsUniformlyBoundedPos A lo hi) : lo ≤ hi := by
  have huniv : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := measure_univ (μ := ℙ)
    rw [h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀, _⟩ := huniv
  exact hAb.lo_le_hi ω₀

lemma integrable_log_strategyPayoff (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ Real.log (strategyPayoff (A ω) u v)) ℙ := by
  have hmeas : Measurable (fun ω ↦ Real.log (strategyPayoff (A ω) u v)) :=
    Real.measurable_log.comp (hAm.measurable_strategyPayoff u v)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max |Real.log lo| |Real.log hi|)
    (ae_of_all _ fun ω ↦ ?_)
  have h1 : Real.log lo ≤ Real.log (strategyPayoff (A ω) u v) :=
    Real.log_le_log hAb.lo_pos (hAb.strategyPayoff_ge ω hu hv)
  have h2 : Real.log (strategyPayoff (A ω) u v) ≤ Real.log hi :=
    Real.log_le_log (hAb.strategyPayoff_pos ω hu hv) (hAb.strategyPayoff_le ω hu hv)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hm : -max |Real.log lo| |Real.log hi| ≤ -|Real.log lo| :=
      neg_le_neg (le_max_left _ _)
    linarith [neg_abs_le (Real.log lo)]
  · exact le_trans h2 (le_trans (le_abs_self _) (le_max_right _ _))

lemma integrable_strategyDiff_div_strategyPayoff (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ strategyDiff (A ω) v / strategyPayoff (A ω) u v) ℙ := by
  have hmeas : Measurable (fun ω ↦ strategyDiff (A ω) v / strategyPayoff (A ω) u v) :=
    (hAm.measurable_strategyDiff v).div (hAm.measurable_strategyPayoff u v)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((hi - lo) / lo) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hAb.strategyPayoff_pos ω hu hv)]
  exact div_le_div₀ (sub_nonneg.mpr (hAb.lo_le_hi ω)) (hAb.abs_strategyDiff_le ω hv)
    hAb.lo_pos (hAb.strategyPayoff_ge ω hu hv)

lemma integrable_sq_strategyDiff_div_sq_strategyPayoff (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ (strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u v) ^ 2) ℙ := by
  have hmeas : Measurable (fun ω ↦ (strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u v) ^ 2) :=
    ((hAm.measurable_strategyDiff v).pow_const 2).div
      ((hAm.measurable_strategyPayoff u v).pow_const 2)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (((hi - lo) / lo) ^ 2)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_pow]
  have hle : |strategyDiff (A ω) v / strategyPayoff (A ω) u v| ≤ (hi - lo) / lo := by
    rw [abs_div, abs_of_pos (hAb.strategyPayoff_pos ω hu hv)]
    exact div_le_div₀ (sub_nonneg.mpr (hAb.lo_le_hi ω)) (hAb.abs_strategyDiff_le ω hv)
      hAb.lo_pos (hAb.strategyPayoff_ge ω hu hv)
  nlinarith [abs_nonneg (strategyDiff (A ω) v / strategyPayoff (A ω) u v),
    abs_le.mp hle]

lemma integrable_sq_strategyDiff (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ (strategyDiff (A ω) v) ^ 2) ℙ := by
  have hmeas : Measurable (fun ω ↦ (strategyDiff (A ω) v) ^ 2) :=
    (hAm.measurable_strategyDiff v).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((hi - lo) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have hle := hAb.abs_strategyDiff_le ω hv
  nlinarith [abs_nonneg (strategyDiff (A ω) v)]

lemma integrable_det_div_sq_strategyPayoff (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ (A ω).det / (strategyPayoff (A ω) u v) ^ 2) ℙ := by
  have hmeas : Measurable (fun ω ↦ (A ω).det / (strategyPayoff (A ω) u v) ^ 2) :=
    hAm.measurable_det.div ((hAm.measurable_strategyPayoff u v).pow_const 2)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (hi ^ 2 / lo ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (hAb.strategyPayoff_pos ω hu hv))]
  have hpay := hAb.strategyPayoff_ge ω hu hv
  have hlo : 0 < lo := hAb.lo_pos
  exact div_le_div₀ (sq_nonneg hi) (hAb.abs_det_le ω) (sq_pos_of_pos hlo) (by nlinarith)

lemma integrable_det_mul_rowDiff_div_cube_strategyPayoff (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ (A ω).det * rowDiff (A ω) u / (strategyPayoff (A ω) u v) ^ 3) ℙ := by
  have hmeas : Measurable
      (fun ω ↦ (A ω).det * rowDiff (A ω) u / (strategyPayoff (A ω) u v) ^ 3) :=
    (hAm.measurable_det.mul (hAm.measurable_rowDiff u)).div
      ((hAm.measurable_strategyPayoff u v).pow_const 3)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (hi ^ 2 * (hi - lo) / lo ^ 3)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (pow_pos (hAb.strategyPayoff_pos ω hu hv) 3)]
  have hpay := hAb.strategyPayoff_ge ω hu hv
  have hlo : 0 < lo := hAb.lo_pos
  have hlohi := hAb.lo_le_hi ω
  have hnum : |(A ω).det| * |rowDiff (A ω) u| ≤ hi ^ 2 * (hi - lo) := by
    gcongr
    · exact hAb.abs_det_le ω
    · exact hAb.abs_rowDiff_le ω hu
  have hden : lo ^ 3 ≤ (strategyPayoff (A ω) u v) ^ 3 := by
    gcongr
  exact div_le_div₀ (by positivity) hnum (pow_pos hlo 3) hden

private lemma hasDerivAt_strategyPayoff_left (M : PayoffMatrix2) (u v : ℝ) :
    HasDerivAt (fun x ↦ strategyPayoff M x v) (strategyDiff M v) u := by
  have hfn : (fun x ↦ strategyPayoff M x v) =
      (fun x ↦ strategyPayoff M 0 v + x * strategyDiff M v) :=
    funext (fun x ↦ strategyPayoff_eq_add_mul_diff M x v)
  rw [hfn]
  simpa using ((hasDerivAt_id u).mul_const (strategyDiff M v)).const_add (strategyPayoff M 0 v)

private lemma hasDerivAt_strategyPayoff_right (M : PayoffMatrix2) (u v : ℝ) :
    HasDerivAt (fun y ↦ strategyPayoff M u y) (rowDiff M u) v := by
  have hfn : (fun y ↦ strategyPayoff M u y) =
      (fun y ↦ strategyPayoff M u 0 + y * rowDiff M u) :=
    funext (fun y ↦ strategyPayoff_eq_add_mul_rowDiff M u y)
  rw [hfn]
  simpa using ((hasDerivAt_id v).mul_const (rowDiff M u)).const_add (strategyPayoff M u 0)

private lemma hasDerivAt_strategyDiff (M : PayoffMatrix2) (v : ℝ) :
    HasDerivAt (fun y ↦ strategyDiff M y) (contrastPayoff M) v := by
  have hfn : (fun y ↦ strategyDiff M y) = (fun y ↦ strategyDiff M 0 + y * contrastPayoff M) := by
    ext y
    linarith [strategyDiff_sub_strategyDiff M y 0]
  rw [hfn]
  simpa using ((hasDerivAt_id v).mul_const (contrastPayoff M)).const_add (strategyDiff M 0)

/-- First-order derivative $\frac{\partial Q(u, v)}{\partial u} = F(u, v)$ on $[0, 1]$ (Eq. A3). -/
theorem hasDerivAt_expectedLogPayoff_left (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u₀ v : ℝ}
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ expectedLogPayoff ℙ A u v) (dQdu ℙ A u₀ v) u₀ := by
  have hr : 0 < marginRadius lo hi := marginRadius_pos hAb.lo_pos (lo_le_hi_of_prob ℙ hAb)
  have hs : Metric.ball u₀ (marginRadius lo hi) ∈ nhds u₀ := Metric.ball_mem_nhds u₀ hr
  have hm0 : Measurable (fun ω ↦ strategyDiff (A ω) v / strategyPayoff (A ω) u₀ v) :=
    (hAm.measurable_strategyDiff v).div (hAm.measurable_strategyPayoff u₀ v)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u ω ↦ Real.log (strategyPayoff (A ω) u v))
    (F' := fun u ω ↦ strategyDiff (A ω) v / strategyPayoff (A ω) u v) hs
    (Filter.Eventually.of_forall fun u ↦
      (Real.measurable_log.comp (hAm.measurable_strategyPayoff u v)).aestronglyMeasurable)
    (integrable_log_strategyPayoff ℙ hAm hAb hu₀ hv)
    hm0.aestronglyMeasurable
    (ae_of_all _ fun ω u hu ↦ by
      have hpay : lo / 2 ≤ strategyPayoff (A ω) u v :=
        strategyPayoff_ge_half_lo_left hAb ω hu₀ hv hu
      have hpos : 0 < strategyPayoff (A ω) u v := by linarith [hAb.lo_pos]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      exact div_le_div₀ (sub_nonneg.mpr (hAb.lo_le_hi ω)) (hAb.abs_strategyDiff_le ω hv)
        (by linarith [hAb.lo_pos]) hpay)
    (integrable_const ((hi - lo) / (lo / 2)))
    (ae_of_all _ fun ω u hu ↦ by
      have hpay : lo / 2 ≤ strategyPayoff (A ω) u v :=
        strategyPayoff_ge_half_lo_left hAb ω hu₀ hv hu
      have hne : strategyPayoff (A ω) u v ≠ 0 := by linarith [hAb.lo_pos]
      exact (hasDerivAt_strategyPayoff_left (A ω) u v).log hne)).2
  have hfun : (fun u ↦ expectedLogPayoff ℙ A u v) =
      (fun u ↦ ∫ ω, Real.log (strategyPayoff (A ω) u v) ∂ℙ) :=
    funext fun u ↦ expectedLogPayoff_def ℙ A u v
  rw [hfun]
  simpa only [dQdu] using hres

/-- Second-order derivative $\frac{\partial^2 Q(u, v)}{\partial u^2}$ on $[0, 1]$ (Eq. A4). -/
theorem hasDerivAt_dQdu_left (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u₀ v : ℝ}
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ dQdu ℙ A u v) (d2Qdu2 ℙ A u₀ v) u₀ := by
  have hr : 0 < marginRadius lo hi := marginRadius_pos hAb.lo_pos (lo_le_hi_of_prob ℙ hAb)
  have hs : Metric.ball u₀ (marginRadius lo hi) ∈ nhds u₀ := Metric.ball_mem_nhds u₀ hr
  have hm0 : Measurable
      (fun ω ↦ -((strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u₀ v) ^ 2)) :=
    (((hAm.measurable_strategyDiff v).pow_const 2).div
      ((hAm.measurable_strategyPayoff u₀ v).pow_const 2)).neg
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u ω ↦ strategyDiff (A ω) v / strategyPayoff (A ω) u v)
    (F' := fun u ω ↦ -((strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u v) ^ 2)) hs
    (Filter.Eventually.of_forall fun u ↦
      ((hAm.measurable_strategyDiff v).div
        (hAm.measurable_strategyPayoff u v)).aestronglyMeasurable)
    (integrable_strategyDiff_div_strategyPayoff ℙ hAm hAb hu₀ hv)
    hm0.aestronglyMeasurable
    (ae_of_all _ fun ω u hu ↦ by
      have hpay : lo / 2 ≤ strategyPayoff (A ω) u v :=
        strategyPayoff_ge_half_lo_left hAb ω hu₀ hv hu
      have hpos : 0 < strategyPayoff (A ω) u v := by linarith [hAb.lo_pos]
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), ← div_pow]
      have hle : |strategyDiff (A ω) v / strategyPayoff (A ω) u v| ≤ (hi - lo) / (lo / 2) := by
        rw [abs_div, abs_of_pos hpos]
        exact div_le_div₀ (sub_nonneg.mpr (hAb.lo_le_hi ω)) (hAb.abs_strategyDiff_le ω hv)
          (by linarith [hAb.lo_pos]) hpay
      nlinarith [abs_nonneg (strategyDiff (A ω) v / strategyPayoff (A ω) u v), abs_le.mp hle])
    (integrable_const (((hi - lo) / (lo / 2)) ^ 2))
    (ae_of_all _ fun ω u hu ↦ by
      have hpay : lo / 2 ≤ strategyPayoff (A ω) u v :=
        strategyPayoff_ge_half_lo_left hAb ω hu₀ hv hu
      have hne : strategyPayoff (A ω) u v ≠ 0 := by linarith [hAb.lo_pos]
      have hinv := ((hasDerivAt_strategyPayoff_left (A ω) u v).inv hne).const_mul
        (strategyDiff (A ω) v)
      have hfn : (fun x ↦ strategyDiff (A ω) v / strategyPayoff (A ω) x v) =
          (fun x ↦ strategyDiff (A ω) v * (strategyPayoff (A ω) x v)⁻¹) := by
        ext x; ring
      rw [hfn]
      convert hinv using 1
      ring)).2
  simpa only [dQdu, d2Qdu2, integral_neg] using hres

/-- Upper bound $\frac{\partial^2 Q(u, v)}{\partial u^2} \le -\frac{1}{B^2}
\left\langle \big((\mathbf{A}\mathbf{v})_1 - (\mathbf{A}\mathbf{v})_2\big)^2 \right\rangle
\le 0$ (Eq. A5). -/
theorem d2Qdu2_le_bound (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    d2Qdu2 ℙ A u v ≤ -(1 / hi ^ 2) * ∫ ω, (strategyDiff (A ω) v) ^ 2 ∂ℙ := by
  have hint1 : Integrable (fun ω ↦ (1 / hi ^ 2) * (strategyDiff (A ω) v) ^ 2) ℙ :=
    (integrable_sq_strategyDiff ℙ hAm hAb hv).const_mul (1 / hi ^ 2)
  have hint2 := integrable_sq_strategyDiff_div_sq_strategyPayoff ℙ hAm hAb hu hv
  have hmono : ∫ ω, (1 / hi ^ 2) * (strategyDiff (A ω) v) ^ 2 ∂ℙ ≤
      ∫ ω, (strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u v) ^ 2 ∂ℙ := by
    refine integral_mono hint1 hint2 fun ω ↦ ?_
    have hpos : 0 < strategyPayoff (A ω) u v := hAb.strategyPayoff_pos ω hu hv
    have hle : strategyPayoff (A ω) u v ≤ hi := hAb.strategyPayoff_le ω hu hv
    have hhi : 0 < hi := lt_of_lt_of_le hpos hle
    have hsq : (strategyPayoff (A ω) u v) ^ 2 ≤ hi ^ 2 := by nlinarith
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos) hsq
  rw [integral_const_mul] at hmono
  unfold d2Qdu2
  linarith

theorem d2Qdu2_nonpos (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    d2Qdu2 ℙ A u v ≤ 0 := by
  have h1 := d2Qdu2_le_bound ℙ hAm hAb hu hv
  have h2 : 0 ≤ ∫ ω, (strategyDiff (A ω) v) ^ 2 ∂ℙ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hhi : 0 ≤ 1 / hi ^ 2 := by positivity
  nlinarith

/-- Vanishing criterion: $\frac{\partial^2 Q(u, v)}{\partial u^2} = 0$ if and only if
$\mathbb{P}\big((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2\big) = 1$. -/
theorem d2Qdu2_eq_zero_iff (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    d2Qdu2 ℙ A u v = 0 ↔ ℙ {ω | strategyDiff (A ω) v = 0} = 1 := by
  unfold d2Qdu2
  rw [neg_eq_zero, integral_eq_zero_iff_of_nonneg (fun ω ↦ by positivity)
    (integrable_sq_strategyDiff_div_sq_strategyPayoff ℙ hAm hAb hu hv)]
  have hae_iff : (fun ω ↦ (strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u v) ^ 2) =ᵐ[ℙ] 0 ↔
      ∀ᵐ ω ∂ℙ, strategyDiff (A ω) v = 0 := by
    refine Filter.eventuallyEq_iff_exists_mem.trans ?_
    constructor
    · rintro ⟨s, hs, hsub⟩
      filter_upwards [hs] with ω hω
      have h0 : (strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u v) ^ 2 = 0 := hsub hω
      have hne : strategyPayoff (A ω) u v ≠ 0 := ne_of_gt (hAb.strategyPayoff_pos ω hu hv)
      have hsq : (strategyDiff (A ω) v) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right
        (pow_ne_zero 2 hne)
      exact sq_eq_zero_iff.mp hsq
    · intro hae
      refine ⟨{ω | strategyDiff (A ω) v = 0}, hae, fun ω hω ↦ ?_⟩
      change (strategyDiff (A ω) v) ^ 2 / (strategyPayoff (A ω) u v) ^ 2 = 0
      rw [show strategyDiff (A ω) v = 0 from hω]
      simp
  have hset : {a | strategyDiff (A a) v = 0} = (fun ω ↦ strategyDiff (A ω) v) ⁻¹' {0} := rfl
  rw [hae_iff, ae_iff, ← Set.compl_ofPred, hset,
    prob_compl_eq_zero_iff (hAm.measurable_strategyDiff v (measurableSet_singleton 0))]

/-- When $\mathbb{P}\big((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2\big) = 1$,
$\frac{\partial Q(u, v)}{\partial u} = 0$ for all $u$ (line 413). -/
theorem dQdu_eq_zero_of_prob_eq_one (hAm : MeasurablePayoff A) {u v : ℝ}
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} = 1) :
    dQdu ℙ A u v = 0 := by
  have hset : {a | strategyDiff (A a) v = 0} = (fun ω ↦ strategyDiff (A ω) v) ⁻¹' {0} := rfl
  have hae : ∀ᵐ ω ∂ℙ, strategyDiff (A ω) v = 0 := by
    rw [ae_iff, ← Set.compl_ofPred, hset,
      prob_compl_eq_zero_iff (hAm.measurable_strategyDiff v (measurableSet_singleton 0))]
    exact hprob
  rw [dQdu_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  change strategyDiff (A ω) v / strategyPayoff (A ω) u v = 0
  rw [hω, zero_div]

theorem d2Qdu2_lt_zero_of_prob_lt_one (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    d2Qdu2 ℙ A u v < 0 := by
  have hle := d2Qdu2_nonpos ℙ hAm hAb hu hv
  have hne : d2Qdu2 ℙ A u v ≠ 0 :=
    mt (d2Qdu2_eq_zero_iff ℙ hAm hAb hu hv).mp (ne_of_lt hprob)
  exact lt_of_le_of_ne hle hne

/-- When $\mathbb{P}\big((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2\big) < 1$,
$u \mapsto F(u, v) = \partial Q(u, v)/\partial u$ is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_dQdu (hAm : MeasurablePayoff A) (hAb : IsUniformlyBoundedPos A lo hi)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    StrictAntiOn (fun u ↦ dQdu ℙ A u v) (Set.Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
  · intro u hu
    exact (hasDerivAt_dQdu_left ℙ hAm hAb hu hv).continuousAt.continuousWithinAt
  · intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
    rw [(hasDerivAt_dQdu_left ℙ hAm hAb hu' hv).deriv]
    exact d2Qdu2_lt_zero_of_prob_lt_one ℙ hAm hAb hu' hv hprob

/-- When $\mathbb{P}\big((\mathbf{A}\mathbf{v})_1 = (\mathbf{A}\mathbf{v})_2\big) < 1$,
$u \mapsto Q(u, v)$ is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_expectedLogPayoff (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hprob : ℙ {ω | strategyDiff (A ω) v = 0} < 1) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u ↦ expectedLogPayoff ℙ A u v) := by
  have hcont : ContinuousOn (fun u ↦ expectedLogPayoff ℙ A u v) (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    exact (hasDerivAt_expectedLogPayoff_left ℙ hAm hAb hu hv).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (deriv (fun u ↦ expectedLogPayoff ℙ A u v))
      (interior (Set.Icc (0 : ℝ) 1)) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
    rw [(hasDerivAt_expectedLogPayoff_left ℙ hAm hAb hx' hv).deriv,
      (hasDerivAt_expectedLogPayoff_left ℙ hAm hAb hy' hv).deriv]
    exact strictAntiOn_dQdu ℙ hAm hAb hv hprob hx' hy' hxy
  exact hanti.strictConcaveOn_of_deriv (convex_Icc 0 1) hcont

/-- First-order $v$-derivative $\frac{\partial F(u, v)}{\partial v}$ on $[0, 1]$ (Eq. A19). -/
theorem hasDerivAt_dQdu_right (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v₀ : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun v ↦ dQdu ℙ A u v) (dFdv ℙ A u v₀) v₀ := by
  have hr : 0 < marginRadius lo hi := marginRadius_pos hAb.lo_pos (lo_le_hi_of_prob ℙ hAb)
  have hs : Metric.ball v₀ (marginRadius lo hi) ∈ nhds v₀ := Metric.ball_mem_nhds v₀ hr
  have hm0 : Measurable (fun ω ↦ (A ω).det / (strategyPayoff (A ω) u v₀) ^ 2) :=
    hAm.measurable_det.div ((hAm.measurable_strategyPayoff u v₀).pow_const 2)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v ω ↦ strategyDiff (A ω) v / strategyPayoff (A ω) u v)
    (F' := fun v ω ↦ (A ω).det / (strategyPayoff (A ω) u v) ^ 2) hs
    (Filter.Eventually.of_forall fun v ↦
      ((hAm.measurable_strategyDiff v).div
        (hAm.measurable_strategyPayoff u v)).aestronglyMeasurable)
    (integrable_strategyDiff_div_strategyPayoff ℙ hAm hAb hu hv₀)
    hm0.aestronglyMeasurable
    (ae_of_all _ fun ω v hv ↦ by
      have hpay : lo / 2 ≤ strategyPayoff (A ω) u v :=
        strategyPayoff_ge_half_lo_right hAb ω hu hv₀ hv
      have hpos : 0 < strategyPayoff (A ω) u v := by linarith [hAb.lo_pos]
      have hlo2 : 0 < lo / 2 := half_pos hAb.lo_pos
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hpos)]
      exact div_le_div₀ (sq_nonneg hi) (hAb.abs_det_le ω) (by positivity) (by nlinarith))
    (integrable_const (hi ^ 2 / (lo / 2) ^ 2))
    (ae_of_all _ fun ω v hv ↦ by
      have hpay : lo / 2 ≤ strategyPayoff (A ω) u v :=
        strategyPayoff_ge_half_lo_right hAb ω hu hv₀ hv
      have hne : strategyPayoff (A ω) u v ≠ 0 := by linarith [hAb.lo_pos]
      have hdiv := (hasDerivAt_strategyDiff (A ω) v).div
        (hasDerivAt_strategyPayoff_right (A ω) u v) hne
      convert hdiv using 1
      rw [contrastPayoff_mul_strategyPayoff_sub])).2
  simpa only [dQdu, dFdv] using hres

theorem continuousOn_dQdu_right (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun v ↦ dQdu ℙ A u v) (Set.Icc (0 : ℝ) 1) := by
  intro v hv
  exact (hasDerivAt_dQdu_right ℙ hAm hAb hu hv).continuousAt.continuousWithinAt

/-- Second-order $v$-derivative $\frac{\partial^2 F(u, v)}{\partial v^2}$ on $[0, 1]$ (Eq. A21). -/
theorem hasDerivAt_dFdv_right (hAm : MeasurablePayoff A)
    (hAb : IsUniformlyBoundedPos A lo hi) {u v₀ : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun v ↦ dFdv ℙ A u v) (d2Fdv2 ℙ A u v₀) v₀ := by
  have hr : 0 < marginRadius lo hi := marginRadius_pos hAb.lo_pos (lo_le_hi_of_prob ℙ hAb)
  have hs : Metric.ball v₀ (marginRadius lo hi) ∈ nhds v₀ := Metric.ball_mem_nhds v₀ hr
  have hm0 : Measurable
      (fun ω ↦ -2 * ((A ω).det * rowDiff (A ω) u / (strategyPayoff (A ω) u v₀) ^ 3)) :=
    ((hAm.measurable_det.mul (hAm.measurable_rowDiff u)).div
      ((hAm.measurable_strategyPayoff u v₀).pow_const 3)).const_mul (-2)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v ω ↦ (A ω).det / (strategyPayoff (A ω) u v) ^ 2)
    (F' := fun v ω ↦ -2 * ((A ω).det * rowDiff (A ω) u / (strategyPayoff (A ω) u v) ^ 3)) hs
    (Filter.Eventually.of_forall fun v ↦
      (hAm.measurable_det.div
        ((hAm.measurable_strategyPayoff u v).pow_const 2)).aestronglyMeasurable)
    (integrable_det_div_sq_strategyPayoff ℙ hAm hAb hu hv₀)
    hm0.aestronglyMeasurable
    (ae_of_all _ fun ω v hv ↦ by
      have hpay : lo / 2 ≤ strategyPayoff (A ω) u v :=
        strategyPayoff_ge_half_lo_right hAb ω hu hv₀ hv
      have hpos : 0 < strategyPayoff (A ω) u v := by linarith [hAb.lo_pos]
      have hlo2 : 0 < lo / 2 := half_pos hAb.lo_pos
      have hlohi : lo ≤ hi := hAb.lo_le_hi ω
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity), abs_div,
        abs_mul, abs_of_pos (pow_pos hpos 3)]
      have hnum : |(A ω).det| * |rowDiff (A ω) u| ≤ hi ^ 2 * (hi - lo) := by
        gcongr
        · exact hAb.abs_det_le ω
        · exact hAb.abs_rowDiff_le ω hu
      have hden : (lo / 2) ^ 3 ≤ (strategyPayoff (A ω) u v) ^ 3 := by
        gcongr
      have hdiv : |(A ω).det| * |rowDiff (A ω) u| / (strategyPayoff (A ω) u v) ^ 3 ≤
          hi ^ 2 * (hi - lo) / (lo / 2) ^ 3 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      linarith)
    (integrable_const (2 * (hi ^ 2 * (hi - lo) / (lo / 2) ^ 3)))
    (ae_of_all _ fun ω v hv ↦ by
      have hpay : lo / 2 ≤ strategyPayoff (A ω) u v :=
        strategyPayoff_ge_half_lo_right hAb ω hu hv₀ hv
      have hne : strategyPayoff (A ω) u v ≠ 0 := by linarith [hAb.lo_pos]
      have hpow := ((hasDerivAt_strategyPayoff_right (A ω) u v).pow 2).inv (pow_ne_zero 2 hne)
      have hmul := hpow.const_mul (A ω).det
      have hfn : (fun y ↦ (A ω).det / (strategyPayoff (A ω) u y) ^ 2) =
          (fun y ↦ (A ω).det * ((strategyPayoff (A ω) u y) ^ 2)⁻¹) := by
        ext y; ring
      rw [hfn]
      convert hmul using 1
      simp only [Pi.pow_apply, Nat.cast_ofNat]
      field_simp
      ring)).2
  have hmul : d2Fdv2 ℙ A u v₀ =
      ∫ ω, (-2 * ((A ω).det * rowDiff (A ω) u / (strategyPayoff (A ω) u v₀) ^ 3)) ∂ℙ := by
    unfold d2Fdv2
    rw [integral_const_mul]
  rw [hmul]
  exact hres

end CalculusProperties

end Papers.arxiv_2310_16501

end
