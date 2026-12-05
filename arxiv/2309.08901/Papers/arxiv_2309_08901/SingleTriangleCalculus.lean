module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Ba, Chao Zheng, "Combinatorial curvature
   flows for generalized hyperbolic circle packings", arXiv:2309.08901,
   https://arxiv.org/abs/2309.08901. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicTriangle
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Triangle Calculus for Generalized Hyperbolic Packings

This module formalizes the single-triangle arc length, vertex geodesic curvature $L_i^{jk}$,
enclosed curvilinear triangle area $\mathrm{Area}(\Omega_{ijk})$, Jacobian sign/symmetry
properties (Lemma 2.1), and area positivity for Te Ba and Chao Zheng, *Combinatorial curvature
flows for generalized hyperbolic circle packings* (`arXiv:2309.08901v1`), proved in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2309_08901.triPoly`, `Papers.arxiv_2309_08901.triArcLenCurv`,
  `Papers.arxiv_2309_08901.triGeodCurvOfCurv`, `Papers.arxiv_2309_08901.triGeodCurv`,
  `Papers.arxiv_2309_08901.triArea`: unified smooth integral representation and closed-form
  evaluations across $k_1 > 1$, $k_1 = 1$, and $0 < k_1 < 1$ for arc lengths, vertex geodesic
  curvatures $L_i^{jk}$, and enclosed curvilinear triangle area $\mathrm{Area}(\Omega_{ijk})$.
- `Papers.arxiv_2309_08901.contDiff_triGeodCurv`, `Papers.arxiv_2309_08901.contDiff_triArea`,
  `Papers.arxiv_2309_08901.triPartialGeodCurv`, `Papers.arxiv_2309_08901.triPartialArea`,
  `Papers.arxiv_2309_08901.triPartialGeodCurv_offDiag_eq`,
  `Papers.arxiv_2309_08901.triPartialGeodCurv_symm`,
  `Papers.arxiv_2309_08901.triPartialGeodCurv_offDiag_neg`,
  `Papers.arxiv_2309_08901.triPartialArea_neg`,
  `Papers.arxiv_2309_08901.triPartialGeodCurv_diag_pos`: $C^\infty$ smoothness, Fréchet
  derivatives, closed-form off-diagonal partials, symmetry, and strict sign properties of the
  single-triangle Jacobian.
- `Papers.arxiv_2309_08901.triArea_pos`, `Papers.arxiv_2309_08901.sum_triGeodCurv_lt_pi`:
  positivity of $\mathrm{Area}(\Omega_{ijk})$ and Gauss–Bonnet bound.

## Source correspondence

Read against `paper_0915.tex`:
- Section 1.2 (lines 150–191): vertex geodesic curvatures $L_i = l_i k_i$.
- Section 2, Lemma 2.1 (`\label{Lem: key}`, lines 350–368): symmetry and negativity of off-diagonal
  derivatives $\partial L_i^{jk} / \partial K_j = \partial L_j^{ik} / \partial K_i < 0$, negativity
  of $\partial \mathrm{Area}(\Omega_{ijk}) / \partial K_i < 0$, and positivity of diagonal
  derivatives $\partial L_i^{jk} / \partial K_i > 0$.

## Formalization Notes

None in the single-triangle section.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2309_08901

/-! ### Unified integral and closed-form formulas for $l_i^{jk}$, $L_i^{jk}$, and $\mathrm{Area}$ -/

/-- Auxiliary polynomial $P(k_1, k_2, k_3, s) = (k_1 + k_2)(k_1 + k_3) + s^2 (1 - k_1^2)$ governing
the unified single-triangle arc-length integral across all three curvature regimes. -/
def triPoly (k₁ k₂ k₃ s : ℝ) : ℝ :=
  (k₁ + k₂) * (k₁ + k₃) + s ^ 2 * (1 - k₁ ^ 2)

/-- Definitional unfolding of `triPoly`. -/
lemma triPoly_def (k₁ k₂ k₃ s : ℝ) :
    triPoly k₁ k₂ k₃ s = (k₁ + k₂) * (k₁ + k₃) + s ^ 2 * (1 - k₁ ^ 2) := rfl

/-- Expanded convex-combination form of `triPoly`. -/
lemma triPoly_eq (k₁ k₂ k₃ s : ℝ) :
    triPoly k₁ k₂ k₃ s = (1 - s ^ 2) * k₁ ^ 2 + k₁ * (k₂ + k₃) + k₂ * k₃ + s ^ 2 := by
  unfold triPoly; ring

/-- Symmetry of `triPoly` in $(k_2, k_3)$. -/
lemma triPoly_comm (k₁ k₂ k₃ s : ℝ) : triPoly k₁ k₂ k₃ s = triPoly k₁ k₃ k₂ s := by
  unfold triPoly; ring

/-- Strict positivity of `triPoly k₁ k₂ k₃ s` on $s \in [0, 1]$ when $k_1, k_2, k_3 > 0$. -/
lemma triPoly_pos {k₁ k₂ k₃ s : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < triPoly k₁ k₂ k₃ s := by
  rw [triPoly_eq]
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h1 : 0 ≤ (1 - s ^ 2) * k₁ ^ 2 := mul_nonneg h1s (sq_nonneg k₁)
  have h2 : 0 < k₁ * (k₂ + k₃) + k₂ * k₃ := by positivity
  linarith [sq_nonneg s]

private lemma triPoly_pos_uIcc {k₁ k₂ k₃ s : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (hs : s ∈ uIcc (0 : ℝ) 1) :
    0 < triPoly k₁ k₂ k₃ s := by
  rw [uIcc_of_le zero_le_one] at hs
  exact triPoly_pos hk₁ hk₂ hk₃ hs

/-- Evaluation of `triPoly` at $s = 1$. -/
lemma triPoly_one (k₁ k₂ k₃ : ℝ) :
    triPoly k₁ k₂ k₃ 1 = k₁ * k₂ + k₂ * k₃ + k₃ * k₁ + 1 := by
  unfold triPoly; ring

/-- Evaluation of `triPoly` at $s = 0$. -/
lemma triPoly_zero (k₁ k₂ k₃ : ℝ) :
    triPoly k₁ k₂ k₃ 0 = (k₁ + k₂) * (k₁ + k₃) := by
  unfold triPoly; ring

/-- Unified arc-length formula $l_1^{23}(k_1, k_2, k_3) = \int_0^1 \frac{2\,ds}{\sqrt{P(k, s)}}$
for the arc of $C_1$ between its tangency points with $C_2$ and $C_3$. -/
noncomputable def triArcLenCurv (k₁ k₂ k₃ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, 2 / Real.sqrt (triPoly k₁ k₂ k₃ s)

/-- Definitional unfolding of `triArcLenCurv`. -/
lemma triArcLenCurv_def (k₁ k₂ k₃ : ℝ) :
    triArcLenCurv k₁ k₂ k₃ = ∫ s in (0 : ℝ)..1, 2 / Real.sqrt (triPoly k₁ k₂ k₃ s) := rfl

/-- Unified vertex geodesic curvature $L_1^{23}(k_1, k_2, k_3) = k_1 \, l_1^{23}(k_1, k_2, k_3)$
contributed by a single three-circle configuration. -/
noncomputable def triGeodCurvOfCurv (k₁ k₂ k₃ : ℝ) : ℝ :=
  k₁ * triArcLenCurv k₁ k₂ k₃

/-- Definitional unfolding of `triGeodCurvOfCurv`. -/
lemma triGeodCurvOfCurv_def (k₁ k₂ k₃ : ℝ) :
    triGeodCurvOfCurv k₁ k₂ k₃ = k₁ * triArcLenCurv k₁ k₂ k₃ := rfl

/-- Symmetry of `triArcLenCurv` in $(k_2, k_3)$. -/
lemma triArcLenCurv_comm (k₁ k₂ k₃ : ℝ) :
    triArcLenCurv k₁ k₂ k₃ = triArcLenCurv k₁ k₃ k₂ := by
  simp only [triArcLenCurv_def, triPoly_comm k₁ k₂ k₃]

/-- Symmetry of `triGeodCurvOfCurv` in $(k_2, k_3)$. -/
lemma triGeodCurvOfCurv_comm (k₁ k₂ k₃ : ℝ) :
    triGeodCurvOfCurv k₁ k₂ k₃ = triGeodCurvOfCurv k₁ k₃ k₂ := by
  rw [triGeodCurvOfCurv_def, triGeodCurvOfCurv_def, triArcLenCurv_comm]

private lemma continuousOn_integrand_triArcLenCurv {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    ContinuousOn (fun s ↦ 2 / Real.sqrt (triPoly k₁ k₂ k₃ s)) (Icc 0 1) := by
  have hpoly : Continuous (fun s ↦ triPoly k₁ k₂ k₃ s) := by unfold triPoly; fun_prop
  refine continuousOn_const.div hpoly.continuousOn.sqrt fun s hs ↦ ?_
  exact (Real.sqrt_pos.mpr (triPoly_pos hk₁ hk₂ hk₃ hs)).ne'

/-- Strict positivity of `triArcLenCurv` for $k_1, k_2, k_3 > 0$. -/
lemma triArcLenCurv_pos {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    0 < triArcLenCurv k₁ k₂ k₃ := by
  rw [triArcLenCurv_def]
  apply intervalIntegral.integral_pos zero_lt_one
    (continuousOn_integrand_triArcLenCurv hk₁ hk₂ hk₃)
  · intro s _
    exact div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
    exact div_pos (by norm_num) (Real.sqrt_pos.mpr (triPoly_pos hk₁ hk₂ hk₃
      (left_mem_Icc.mpr zero_le_one)))

/-- Strict positivity of `triGeodCurvOfCurv` for $k_1, k_2, k_3 > 0$. -/
lemma triGeodCurvOfCurv_pos {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    0 < triGeodCurvOfCurv k₁ k₂ k₃ :=
  mul_pos hk₁ (triArcLenCurv_pos hk₁ hk₂ hk₃)

/-- Closed-form evaluation of `triGeodCurvOfCurv` in the ordinary circle regime $k_1 > 1$:
$L_1^{23} = \frac{2 k_1}{\sqrt{k_1^2 - 1}}
\arcsin\sqrt{\frac{k_1^2 - 1}{(k_1 + k_2)(k_1 + k_3)}}$. -/
theorem triGeodCurvOfCurv_gt_one {k₁ k₂ k₃ : ℝ}
    (hk₁ : 1 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    triGeodCurvOfCurv k₁ k₂ k₃ =
      2 * k₁ / Real.sqrt (k₁ ^ 2 - 1) *
        Real.arcsin (Real.sqrt ((k₁ ^ 2 - 1) / ((k₁ + k₂) * (k₁ + k₃)))) := by
  have hk₁₀ : 0 < k₁ := zero_lt_one.trans hk₁
  have hnum_pos : 0 < k₁ ^ 2 - 1 := by nlinarith
  have hden_pos : 0 < (k₁ + k₂) * (k₁ + k₃) := by positivity
  let α := Real.sqrt ((k₁ ^ 2 - 1) / ((k₁ + k₂) * (k₁ + k₃)))
  have hfrac_pos : 0 < (k₁ ^ 2 - 1) / ((k₁ + k₂) * (k₁ + k₃)) := div_pos hnum_pos hden_pos
  have hfrac_lt_one : (k₁ ^ 2 - 1) / ((k₁ + k₂) * (k₁ + k₃)) < 1 := by
    rw [div_lt_one hden_pos]; nlinarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hfrac_pos
  have hα_lt_one : α < 1 := by
    dsimp only [α]
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    simpa using hfrac_lt_one
  have hα_sq : α ^ 2 = (k₁ ^ 2 - 1) / ((k₁ + k₂) * (k₁ + k₃)) := Real.sq_sqrt hfrac_pos.le
  let F : ℝ → ℝ := fun s ↦ 2 / Real.sqrt (k₁ ^ 2 - 1) * Real.arcsin (α * s)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (2 / Real.sqrt (triPoly k₁ k₂ k₃ s)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hs_mem : α * s ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨by nlinarith [hs.1, hα_pos], ?_⟩
      calc α * s ≤ α * 1 := mul_le_mul_of_nonneg_left hs.2 hα_pos.le
        _ < 1 := by linarith
    have hd_in : HasDerivAt (fun x ↦ α * x) α s := by
      simpa using (hasDerivAt_id s).const_mul α
    have hd_asin : HasDerivAt (fun x ↦ Real.arcsin (α * x))
        ((1 / Real.sqrt (1 - (α * s) ^ 2)) * α) s :=
      (Real.hasDerivAt_arcsin hs_mem.1.ne' hs_mem.2.ne).comp s hd_in
    convert hd_asin.const_mul (2 / Real.sqrt (k₁ ^ 2 - 1)) using 1
    have hpoly_eq : 1 - (α * s) ^ 2 = triPoly k₁ k₂ k₃ s / ((k₁ + k₂) * (k₁ + k₃)) := by
      rw [mul_pow, hα_sq]; unfold triPoly; field_simp; ring
    rw [hpoly_eq, Real.sqrt_div (triPoly_pos hk₁₀ hk₂ hk₃ hs).le]
    dsimp only [α]
    rw [Real.sqrt_div hnum_pos.le]
    have hs1 : Real.sqrt (k₁ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hnum_pos).ne'
    have hs2 : Real.sqrt ((k₁ + k₂) * (k₁ + k₃)) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    have hs3 : Real.sqrt (triPoly k₁ k₂ k₃ s) ≠ 0 :=
      (Real.sqrt_pos.mpr (triPoly_pos hk₁₀ hk₂ hk₃ hs)).ne'
    field_simp
  have hint : IntervalIntegrable (fun s ↦ 2 / Real.sqrt (triPoly k₁ k₂ k₃ s)) volume 0 1 :=
    (continuousOn_integrand_triArcLenCurv hk₁₀ hk₂ hk₃).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [triGeodCurvOfCurv_def, triArcLenCurv_def, hFTC]
  simp only [F, mul_one, mul_zero, Real.arcsin_zero, sub_zero, α]
  ring

/-- Closed-form evaluation of `triGeodCurvOfCurv` in the horocycle regime $k_1 = 1$:
$L_1^{23} = \frac{2}{\sqrt{(1 + k_2)(1 + k_3)}}$. -/
theorem triGeodCurvOfCurv_eq_one {k₂ k₃ : ℝ} (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    triGeodCurvOfCurv 1 k₂ k₃ = 2 / Real.sqrt ((1 + k₂) * (1 + k₃)) := by
  have hk₂₃ : 0 < k₂ + k₃ := add_pos hk₂ hk₃
  have hconst : ∀ s : ℝ, triPoly 1 k₂ k₃ s = (1 + k₂) * (1 + k₃) := fun s ↦ by
    unfold triPoly; ring
  simp [triGeodCurvOfCurv_def, triArcLenCurv_def, hconst]

/-- Benchmark evaluation of `triGeodCurvOfCurv` for three mutually tangent horocycles
($k_1 = k_2 = k_3 = 1$). -/
@[simp]
theorem triGeodCurvOfCurv_one_one_one : triGeodCurvOfCurv 1 1 1 = 1 := by
  rw [triGeodCurvOfCurv_eq_one zero_lt_one zero_lt_one]
  have h4 : (1 + (1 : ℝ)) * (1 + 1) = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]; norm_num

/-- Closed-form evaluation of `triGeodCurvOfCurv` in the hypercycle regime $0 < k_1 < 1$:
$L_1^{23} = \frac{2 k_1}{\sqrt{1 - k_1^2}}
\mathrm{arsinh}\sqrt{\frac{1 - k_1^2}{(k_1 + k_2)(k_1 + k_3)}}$. -/
theorem triGeodCurvOfCurv_lt_one {k₁ k₂ k₃ : ℝ}
    (hk₁₀ : 0 < k₁) (hk₁ : k₁ < 1) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    triGeodCurvOfCurv k₁ k₂ k₃ =
      2 * k₁ / Real.sqrt (1 - k₁ ^ 2) *
        Real.arsinh (Real.sqrt ((1 - k₁ ^ 2) / ((k₁ + k₂) * (k₁ + k₃)))) := by
  have hnum_pos : 0 < 1 - k₁ ^ 2 := by nlinarith
  have hden_pos : 0 < (k₁ + k₂) * (k₁ + k₃) := by positivity
  let β := Real.sqrt ((1 - k₁ ^ 2) / ((k₁ + k₂) * (k₁ + k₃)))
  have hfrac_pos : 0 < (1 - k₁ ^ 2) / ((k₁ + k₂) * (k₁ + k₃)) := div_pos hnum_pos hden_pos
  have hβ_sq : β ^ 2 = (1 - k₁ ^ 2) / ((k₁ + k₂) * (k₁ + k₃)) := Real.sq_sqrt hfrac_pos.le
  let F : ℝ → ℝ := fun s ↦ 2 / Real.sqrt (1 - k₁ ^ 2) * Real.arsinh (β * s)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (2 / Real.sqrt (triPoly k₁ k₂ k₃ s)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hd_in : HasDerivAt (fun x ↦ β * x) β s := by
      simpa using (hasDerivAt_id s).const_mul β
    have hd_asinh : HasDerivAt (fun x ↦ Real.arsinh (β * x))
        ((Real.sqrt (1 + (β * s) ^ 2))⁻¹ * β) s :=
      (Real.hasDerivAt_arsinh (β * s)).comp s hd_in
    convert hd_asinh.const_mul (2 / Real.sqrt (1 - k₁ ^ 2)) using 1
    have hpoly_eq : 1 + (β * s) ^ 2 = triPoly k₁ k₂ k₃ s / ((k₁ + k₂) * (k₁ + k₃)) := by
      rw [mul_pow, hβ_sq]; unfold triPoly; field_simp
    rw [hpoly_eq, Real.sqrt_div (triPoly_pos hk₁₀ hk₂ hk₃ hs).le]
    dsimp only [β]
    rw [Real.sqrt_div hnum_pos.le]
    have hs1 : Real.sqrt (1 - k₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hnum_pos).ne'
    have hs2 : Real.sqrt ((k₁ + k₂) * (k₁ + k₃)) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    have hs3 : Real.sqrt (triPoly k₁ k₂ k₃ s) ≠ 0 :=
      (Real.sqrt_pos.mpr (triPoly_pos hk₁₀ hk₂ hk₃ hs)).ne'
    field_simp
  have hint : IntervalIntegrable (fun s ↦ 2 / Real.sqrt (triPoly k₁ k₂ k₃ s)) volume 0 1 :=
    (continuousOn_integrand_triArcLenCurv hk₁₀ hk₂ hk₃).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [triGeodCurvOfCurv_def, triArcLenCurv_def, hFTC]
  simp only [F, mul_one, mul_zero, Real.arsinh_zero, sub_zero, β]
  ring

/-! ### Log-curvature coordinates $K_i = \ln k_i$, `triGeodCurv`, and `triArea` -/

/-- Single-triangle vertex geodesic curvature $L_i^{jk}(K)$ as a function of log-curvatures
$K : \mathrm{Fin}\, 3 \to \mathbb{R}$ ($k_i = e^{K_i}$). -/
noncomputable def triGeodCurv (K : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  triGeodCurvOfCurv (Real.exp (K i)) (Real.exp (K (DiscreteConformal.triNext i)))
    (Real.exp (K (DiscreteConformal.triPrev i)))

/-- Definitional unfolding of `triGeodCurv`. -/
lemma triGeodCurv_def (K : Fin 3 → ℝ) (i : Fin 3) :
    triGeodCurv K i =
      triGeodCurvOfCurv (Real.exp (K i)) (Real.exp (K (DiscreteConformal.triNext i)))
        (Real.exp (K (DiscreteConformal.triPrev i))) := rfl

/-- Strict positivity of `triGeodCurv K i`. -/
lemma triGeodCurv_pos (K : Fin 3 → ℝ) (i : Fin 3) : 0 < triGeodCurv K i :=
  triGeodCurvOfCurv_pos (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)

/-- Gauss–Bonnet area $\mathrm{Area}(\Omega_{ijk}) = \pi - \sum_{i=0}^2 L_i^{jk}(K)$ of the
curvilinear triangle enclosed by three mutually externally tangent generalized circles. -/
noncomputable def triArea (K : Fin 3 → ℝ) : ℝ :=
  Real.pi - ∑ i : Fin 3, triGeodCurv K i

/-- Definitional unfolding of `triArea`. -/
lemma triArea_def (K : Fin 3 → ℝ) :
    triArea K = Real.pi - ∑ i : Fin 3, triGeodCurv K i := rfl

/-- Permutation equivariance of `triGeodCurv`. -/
@[simp, grind =]
theorem triGeodCurv_perm (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ) (i : Fin 3) :
    triGeodCurv (K ∘ σ) i = triGeodCurv K (σ i) := by
  simp only [triGeodCurv_def, Function.comp_apply]
  rcases DiscreteConformal.unordered_triNext_triPrev_perm σ i with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp, triGeodCurvOfCurv_comm]

/-- Permutation invariance of `triArea`. -/
@[simp, grind =]
theorem triArea_perm (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ) :
    triArea (K ∘ σ) = triArea K := by
  simp only [triArea_def, triGeodCurv_perm]
  congr 1
  exact Equiv.sum_comp σ (fun i ↦ triGeodCurv K i)

/-! ### Smoothness, Fréchet derivatives, and single-triangle Jacobian signs -/

/-- Integrand of the unified single-triangle geodesic curvature integral. -/
noncomputable def triIntegrand (i : Fin 3) (K : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  2 * Real.exp (K i) / Real.sqrt (triPoly (Real.exp (K i))
    (Real.exp (K (DiscreteConformal.triNext i)))
    (Real.exp (K (DiscreteConformal.triPrev i))) s)

/-- Definitional unfolding of `triIntegrand`. -/
lemma triIntegrand_def (i : Fin 3) (K : Fin 3 → ℝ) (s : ℝ) :
    triIntegrand i K s =
      2 * Real.exp (K i) / Real.sqrt (triPoly (Real.exp (K i))
        (Real.exp (K (DiscreteConformal.triNext i)))
        (Real.exp (K (DiscreteConformal.triPrev i))) s) := rfl

/-- Integral representation of `triGeodCurv` in terms of `triIntegrand`. -/
lemma triGeodCurv_eq_integral (K : Fin 3 → ℝ) (i : Fin 3) :
    triGeodCurv K i = ∫ s in (0 : ℝ)..1, triIntegrand i K s := by
  rw [triGeodCurv_def, triGeodCurvOfCurv_def, triArcLenCurv_def,
    ← intervalIntegral.integral_const_mul]
  congr 1; ext s; unfold triIntegrand; ring

private lemma contDiffOn_triIntegrand_uncurry (i : Fin 3) {n : ℕ∞} :
    ContDiffOn ℝ n (triIntegrand i).uncurry (univ ×ˢ [[(0 : ℝ), 1]]) := by
  have hpoly : ContDiff ℝ n (fun p : (Fin 3 → ℝ) × ℝ ↦
      triPoly (Real.exp (p.1 i)) (Real.exp (p.1 (DiscreteConformal.triNext i)))
        (Real.exp (p.1 (DiscreteConformal.triPrev i))) p.2) := by
    unfold triPoly; fun_prop
  have hnum : ContDiff ℝ n (fun p : (Fin 3 → ℝ) × ℝ ↦ 2 * Real.exp (p.1 i)) := by fun_prop
  have hsqrt : ContDiffOn ℝ n (fun p : (Fin 3 → ℝ) × ℝ ↦
      Real.sqrt (triPoly (Real.exp (p.1 i)) (Real.exp (p.1 (DiscreteConformal.triNext i)))
        (Real.exp (p.1 (DiscreteConformal.triPrev i))) p.2)) (univ ×ˢ [[(0 : ℝ), 1]]) :=
    hpoly.contDiffOn.sqrt fun p hp ↦
      (triPoly_pos_uIcc (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) hp.2).ne'
  exact hnum.contDiffOn.div hsqrt fun p hp ↦
    (Real.sqrt_pos.mpr
      (triPoly_pos_uIcc (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) hp.2)).ne'

/-- Smoothness ($C^\infty$) of `triGeodCurv · i` on $\mathbb{R}^3$ across all curvature regimes. -/
theorem contDiff_triGeodCurv (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun K ↦ triGeodCurv K i) := by
  have h := ContDiffOn.parametric_intervalIntegral (μ := volume) (n := (⊤ : ℕ∞)) isOpen_univ
    (contDiffOn_triIntegrand_uncurry i)
  rw [contDiffOn_univ] at h
  simpa only [← triGeodCurv_eq_integral] using h

/-- Smoothness ($C^\infty$) of `triArea` on $\mathbb{R}^3$. -/
theorem contDiff_triArea : ContDiff ℝ (⊤ : ℕ∞) triArea :=
  contDiff_const.sub (ContDiff.sum fun i _ ↦ contDiff_triGeodCurv i)

/-- Partial derivative $\frac{\partial L_i^{jk}}{\partial K_j}(K)$ of the single-triangle vertex
geodesic curvature. -/
noncomputable def triPartialGeodCurv (K : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  fderiv ℝ (fun K' ↦ triGeodCurv K' i) K (Pi.single j 1)

/-- Definitional unfolding of `triPartialGeodCurv`. -/
lemma triPartialGeodCurv_def (K : Fin 3 → ℝ) (i j : Fin 3) :
    triPartialGeodCurv K i j = fderiv ℝ (fun K' ↦ triGeodCurv K' i) K (Pi.single j 1) := rfl

/-- Partial derivative $\frac{\partial \mathrm{Area}(\Omega_{ijk})}{\partial K_i}(K)$ of the
single-triangle area. -/
noncomputable def triPartialArea (K : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  fderiv ℝ triArea K (Pi.single i 1)

/-- Definitional unfolding of `triPartialArea`. -/
lemma triPartialArea_def (K : Fin 3 → ℝ) (i : Fin 3) :
    triPartialArea K i = fderiv ℝ triArea K (Pi.single i 1) := rfl

private lemma clm_eq_sum_proj (L : (Fin 3 → ℝ) →L[ℝ] ℝ) :
    L = ∑ j : Fin 3, L (Pi.single j 1) • ContinuousLinearMap.proj j := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hv : v = ∑ j : Fin 3, v j • Pi.single j (1 : ℝ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L.map_smul, smul_eq_mul, mul_comm]

/-- Fréchet derivative of `triGeodCurv · i` in terms of `triPartialGeodCurv`. -/
theorem hasFDerivAt_triGeodCurv (K : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun K' ↦ triGeodCurv K' i)
      (∑ j : Fin 3, triPartialGeodCurv K i j • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 3 ↦ ℝ) j) K := by
  have hd := ((contDiff_triGeodCurv i).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := K)
  rwa [clm_eq_sum_proj (fderiv ℝ (fun K' ↦ triGeodCurv K' i) K)] at hd

/-- Fréchet derivative of `triArea` in terms of `triPartialArea`. -/
theorem hasFDerivAt_triArea (K : Fin 3 → ℝ) :
    HasFDerivAt triArea (∑ i : Fin 3, triPartialArea K i • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 ↦ ℝ) i) K := by
  have hd := (contDiff_triArea.differentiable (by simp)).differentiableAt.hasFDerivAt (x := K)
  rwa [clm_eq_sum_proj (fderiv ℝ triArea K)] at hd

private lemma hasDerivAt_dir_triGeodCurv (K v : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ triGeodCurv (K + t • v) i)
      (fderiv ℝ (fun K' ↦ triGeodCurv K' i) K v) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ K + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add K
  have hf : HasFDerivAt (fun K' ↦ triGeodCurv K' i)
      (fderiv ℝ (fun K' ↦ triGeodCurv K' i) K) (K + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using
      ((contDiff_triGeodCurv i).differentiable (by simp)).differentiableAt.hasFDerivAt (x := K)
  exact hf.comp_hasDerivAt 0 hlin

/-- Permutation equivariance of `triPartialGeodCurv`. -/
@[simp, grind =]
theorem triPartialGeodCurv_perm (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ) (i j : Fin 3) :
    triPartialGeodCurv (K ∘ σ) i j = triPartialGeodCurv K (σ i) (σ j) := by
  have h1 := hasDerivAt_dir_triGeodCurv (K ∘ σ) (Pi.single j 1) i
  have h2 := hasDerivAt_dir_triGeodCurv K (Pi.single (σ j) 1) (σ i)
  have hfun : (fun t : ℝ ↦ triGeodCurv ((K ∘ σ) + t • Pi.single j 1) i) =
      fun t : ℝ ↦ triGeodCurv (K + t • Pi.single (σ j) 1) (σ i) := by
    ext t
    have harg : (K ∘ σ) + t • Pi.single j (1 : ℝ) = (K + t • Pi.single (σ j) 1) ∘ σ := by
      ext m
      simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, Pi.single_apply,
        σ.injective.eq_iff]
    rw [harg, triGeodCurv_perm]
  rw [hfun] at h1
  exact h1.unique h2

/-- Identity $\frac{\partial \mathrm{Area}(\Omega_{ijk})}{\partial K_i} =
-\sum_{j=0}^2 \frac{\partial L_j^{ik}}{\partial K_i}$. -/
theorem triPartialArea_eq_neg_sum (K : Fin 3 → ℝ) (i : Fin 3) :
    triPartialArea K i = -∑ j : Fin 3, triPartialGeodCurv K j i := by
  have hsum : HasFDerivAt (fun K' ↦ ∑ j : Fin 3, triGeodCurv K' j)
      (∑ j : Fin 3, fderiv ℝ (fun K' ↦ triGeodCurv K' j) K) K := by
    have hs := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun j K' ↦ triGeodCurv K' j)
      (A' := fun j ↦ fderiv ℝ (fun K' ↦ triGeodCurv K' j) K) fun j _ ↦
        ((contDiff_triGeodCurv j).differentiable (by simp)).differentiableAt.hasFDerivAt
    convert hs using 1
    ext K'; simp
  have harea : HasFDerivAt triArea
      (-(∑ j : Fin 3, fderiv ℝ (fun K' ↦ triGeodCurv K' j) K)) K := by
    have hsub := (hasFDerivAt_const Real.pi K).sub hsum
    have hfn : ((fun _ : Fin 3 → ℝ ↦ Real.pi) - fun K' ↦ ∑ j : Fin 3, triGeodCurv K' j) =
        triArea := by
      ext K'; rfl
    rwa [hfn, zero_sub] at hsub
  rw [triPartialArea_def, harea.fderiv]
  simp [triPartialGeodCurv_def]

/-- Permutation equivariance of `triPartialArea`. -/
@[simp, grind =]
theorem triPartialArea_perm (σ : Equiv.Perm (Fin 3)) (K : Fin 3 → ℝ) (i : Fin 3) :
    triPartialArea (K ∘ σ) i = triPartialArea K (σ i) := by
  simp only [triPartialArea_eq_neg_sum, triPartialGeodCurv_perm, neg_inj]
  exact Equiv.sum_comp σ (fun j ↦ triPartialGeodCurv K j (σ i))

private lemma integral_inv_triPoly_sqrt_cube {k₁ k₂ k₃ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    ∫ s in (0 : ℝ)..1, (k₁ + k₂) * (k₁ + k₃) /
        (triPoly k₁ k₂ k₃ s * Real.sqrt (triPoly k₁ k₂ k₃ s)) =
      1 / Real.sqrt (k₁ * k₂ + k₂ * k₃ + k₃ * k₁ + 1) := by
  let G : ℝ → ℝ := fun s ↦ s / Real.sqrt (triPoly k₁ k₂ k₃ s)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G ((k₁ + k₂) * (k₁ + k₃) /
        (triPoly k₁ k₂ k₃ s * Real.sqrt (triPoly k₁ k₂ k₃ s))) s := by
    intro s hs
    have hP_pos : 0 < triPoly k₁ k₂ k₃ s := triPoly_pos_uIcc hk₁ hk₂ hk₃ hs
    have hsqrt_pos : 0 < Real.sqrt (triPoly k₁ k₂ k₃ s) := Real.sqrt_pos.mpr hP_pos
    have hd_poly : HasDerivAt (fun x ↦ triPoly k₁ k₂ k₃ x) (2 * s * (1 - k₁ ^ 2)) s := by
      unfold triPoly
      convert ((hasDerivAt_pow 2 s).mul_const (1 - k₁ ^ 2)).const_add ((k₁ + k₂) * (k₁ + k₃))
        using 1
      ring
    have hd_sqrt := hd_poly.sqrt hP_pos.ne'
    have hd_G := (hasDerivAt_id s).div hd_sqrt hsqrt_pos.ne'
    change HasDerivAt (id / fun y ↦ Real.sqrt (triPoly k₁ k₂ k₃ y)) _ s at hd_G
    have hd_G' : HasDerivAt G
        ((1 * Real.sqrt (triPoly k₁ k₂ k₃ s) -
          id s * (2 * s * (1 - k₁ ^ 2) / (2 * Real.sqrt (triPoly k₁ k₂ k₃ s)))) /
          Real.sqrt (triPoly k₁ k₂ k₃ s) ^ 2) s := hd_G
    have hsq : Real.sqrt (triPoly k₁ k₂ k₃ s) ^ 2 = triPoly k₁ k₂ k₃ s := Real.sq_sqrt hP_pos.le
    have hp_ne : triPoly k₁ k₂ k₃ s ≠ 0 := hP_pos.ne'
    have hs_ne : Real.sqrt (triPoly k₁ k₂ k₃ s) ≠ 0 := hsqrt_pos.ne'
    have htri : triPoly k₁ k₂ k₃ s - s ^ 2 * (1 - k₁ ^ 2) = (k₁ + k₂) * (k₁ + k₃) := by
      unfold triPoly; ring
    have hnum_eq : (k₁ + k₂) * (k₁ + k₃) * Real.sqrt (triPoly k₁ k₂ k₃ s) =
        (1 * Real.sqrt (triPoly k₁ k₂ k₃ s) -
          s * (2 * s * (1 - k₁ ^ 2) / (2 * Real.sqrt (triPoly k₁ k₂ k₃ s)))) *
          triPoly k₁ k₂ k₃ s := by
      have hterm : s * (2 * s * (1 - k₁ ^ 2) / (2 * Real.sqrt (triPoly k₁ k₂ k₃ s))) *
          triPoly k₁ k₂ k₃ s =
          s ^ 2 * (1 - k₁ ^ 2) * Real.sqrt (triPoly k₁ k₂ k₃ s) := by
        calc s * (2 * s * (1 - k₁ ^ 2) / (2 * Real.sqrt (triPoly k₁ k₂ k₃ s))) *
              triPoly k₁ k₂ k₃ s
            = s ^ 2 * (1 - k₁ ^ 2) *
                (triPoly k₁ k₂ k₃ s / Real.sqrt (triPoly k₁ k₂ k₃ s)) := by ring
          _ = s ^ 2 * (1 - k₁ ^ 2) *
                ((Real.sqrt (triPoly k₁ k₂ k₃ s) * Real.sqrt (triPoly k₁ k₂ k₃ s)) /
                  Real.sqrt (triPoly k₁ k₂ k₃ s)) := by
              rw [← sq, hsq]
          _ = s ^ 2 * (1 - k₁ ^ 2) * Real.sqrt (triPoly k₁ k₂ k₃ s) := by
              rw [mul_div_cancel_right₀ _ hs_ne]
      rw [sub_mul, hterm, one_mul]
      nlinarith [htri]
    have hval_eq : (k₁ + k₂) * (k₁ + k₃) / (triPoly k₁ k₂ k₃ s * Real.sqrt (triPoly k₁ k₂ k₃ s)) =
        (1 * Real.sqrt (triPoly k₁ k₂ k₃ s) -
          s * (2 * s * (1 - k₁ ^ 2) / (2 * Real.sqrt (triPoly k₁ k₂ k₃ s)))) /
          Real.sqrt (triPoly k₁ k₂ k₃ s) ^ 2 := by
      rw [div_eq_div_iff (mul_ne_zero hp_ne hs_ne) (pow_ne_zero 2 hs_ne)]
      calc (k₁ + k₂) * (k₁ + k₃) * Real.sqrt (triPoly k₁ k₂ k₃ s) ^ 2
          = (k₁ + k₂) * (k₁ + k₃) * Real.sqrt (triPoly k₁ k₂ k₃ s) *
              Real.sqrt (triPoly k₁ k₂ k₃ s) := by ring
        _ = (1 * Real.sqrt (triPoly k₁ k₂ k₃ s) -
              s * (2 * s * (1 - k₁ ^ 2) / (2 * Real.sqrt (triPoly k₁ k₂ k₃ s)))) *
            triPoly k₁ k₂ k₃ s * Real.sqrt (triPoly k₁ k₂ k₃ s) := by rw [hnum_eq]
        _ = (1 * Real.sqrt (triPoly k₁ k₂ k₃ s) -
              s * (2 * s * (1 - k₁ ^ 2) / (2 * Real.sqrt (triPoly k₁ k₂ k₃ s)))) *
            (triPoly k₁ k₂ k₃ s * Real.sqrt (triPoly k₁ k₂ k₃ s)) := by ring
    exact hd_G'.congr_deriv hval_eq.symm
  have hcont : ContinuousOn (fun s ↦ (k₁ + k₂) * (k₁ + k₃) /
      (triPoly k₁ k₂ k₃ s * Real.sqrt (triPoly k₁ k₂ k₃ s))) (Icc 0 1) := by
    have hpoly : Continuous (fun s ↦ triPoly k₁ k₂ k₃ s) := by unfold triPoly; fun_prop
    refine continuousOn_const.div (hpoly.continuousOn.mul hpoly.continuousOn.sqrt) fun s hs ↦ ?_
    have hP := triPoly_pos hk₁ hk₂ hk₃ hs
    exact (mul_pos hP (Real.sqrt_pos.mpr hP)).ne'
  have hint : IntervalIntegrable (fun s ↦ (k₁ + k₂) * (k₁ + k₃) /
      (triPoly k₁ k₂ k₃ s * Real.sqrt (triPoly k₁ k₂ k₃ s))) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, zero_div, sub_zero, triPoly_one]

private lemma hasDerivAt_zero_integral {f : ℝ → ℝ → ℝ} {f' : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f.uncurry (univ ×ˢ [[(0 : ℝ), 1]]))
    (hd : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun t ↦ f t s) (f' s) 0)
    (hf'_cont : ContinuousOn f' [[(0 : ℝ), 1]]) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..1, f t s) (∫ s in (0 : ℝ)..1, f' s) 0 := by
  have hF := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    Filter.univ_mem hf (x₀ := (0 : ℝ))
  let g : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ fderiv ℝ (fun t ↦ f t s) 0
  let φ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hg_eq : EqOn g (φ ∘ f') [[(0 : ℝ), 1]] := fun s hs ↦ (hd s hs).hasFDerivAt.fderiv
  have hg_cont : ContinuousOn g [[(0 : ℝ), 1]] :=
    (φ.continuous.comp_continuousOn hf'_cont).congr hg_eq
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have heval : eval1 (∫ s in (0 : ℝ)..1, g s) = ∫ s in (0 : ℝ)..1, f' s := by
    rw [← eval1.intervalIntegral_comp_comm hg_cont.intervalIntegrable]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    change (g s) 1 = f' s
    rw [hg_eq hs]
    simp [φ]
  have hD : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..1, f t s)
      (eval1 (∫ s in (0 : ℝ)..1, g s)) 0 := hF.hasDerivAt
  rwa [heval] at hD

private lemma triPartialGeodCurv_zero_one (K : Fin 3 → ℝ) :
    triPartialGeodCurv K 0 1 =
      -Real.exp (K 0 + K 1) / ((Real.exp (K 0) + Real.exp (K 1)) *
        Real.sqrt (Real.exp (K 0 + K 1) + Real.exp (K 1 + K 2) + Real.exp (K 2 + K 0) + 1)) := by
  let k₀ := Real.exp (K 0)
  let k₁ := Real.exp (K 1)
  let k₂ := Real.exp (K 2)
  have hkpos : 0 < k₀ ∧ 0 < k₁ ∧ 0 < k₂ := ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩
  let f : ℝ → ℝ → ℝ := fun t s ↦ triIntegrand 0 (K + t • Pi.single 1 1) s
  let f' : ℝ → ℝ := fun s ↦
    -(k₀ * k₁ * (k₀ + k₂)) / (triPoly k₀ k₁ k₂ s * Real.sqrt (triPoly k₀ k₁ k₂ s))
  have hf_smooth : ContDiffOn ℝ 1 f.uncurry (univ ×ˢ [[(0 : ℝ), 1]]) := by
    have hmap : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (K + p.1 • Pi.single (1 : Fin 3) (1 : ℝ), p.2)) :=
      by fun_prop
    exact (contDiffOn_triIntegrand_uncurry 0 (n := 1)).comp hmap.contDiffOn
      fun p hp ↦ ⟨trivial, hp.2⟩
  have hd_f : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun t ↦ f t s) (f' s) 0 := by
    intro s hs
    have hP_pos : 0 < triPoly k₀ k₁ k₂ s := triPoly_pos_uIcc hkpos.1 hkpos.2.1 hkpos.2.2 hs
    have hsqrt_pos : 0 < Real.sqrt (triPoly k₀ k₁ k₂ s) := Real.sqrt_pos.mpr hP_pos
    have hfun_eq : (fun t ↦ f t s) =
        fun t ↦ 2 * k₀ / Real.sqrt (triPoly k₀ (Real.exp (K 1 + t)) k₂ s) := by
      ext t
      let e₁ : Fin 3 → ℝ := Pi.single (1 : Fin 3) (1 : ℝ)
      have h0 : (K + t • e₁) 0 = K 0 := by simp [e₁]
      have h1 : (K + t • e₁) 1 = K 1 + t := by simp [e₁]
      have h2 : (K + t • e₁) 2 = K 2 := by simp [e₁]
      change 2 * Real.exp ((K + t • e₁) 0) /
          Real.sqrt (triPoly (Real.exp ((K + t • e₁) 0))
            (Real.exp ((K + t • e₁) 1)) (Real.exp ((K + t • e₁) 2)) s) = _
      rw [h0, h1, h2]
    rw [hfun_eq]
    have hd_exp : HasDerivAt (fun t ↦ Real.exp (K 1 + t)) k₁ 0 := by
      simpa [k₁] using ((hasDerivAt_id (0 : ℝ)).const_add (K 1)).exp
    have hd_poly : HasDerivAt (fun t ↦ triPoly k₀ (Real.exp (K 1 + t)) k₂ s)
        (k₁ * (k₀ + k₂)) 0 := by
      unfold triPoly
      convert ((hd_exp.const_add k₀).mul_const (k₀ + k₂)).add_const (s ^ 2 * (1 - k₀ ^ 2))
        using 1
    have hd_sqrt : HasDerivAt (fun t ↦ Real.sqrt (triPoly k₀ (Real.exp (K 1 + t)) k₂ s))
        (k₁ * (k₀ + k₂) / (2 * Real.sqrt (triPoly k₀ k₁ k₂ s))) 0 := by
      have h0 : triPoly k₀ (Real.exp (K 1 + 0)) k₂ s = triPoly k₀ k₁ k₂ s := by simp [k₁]
      simpa [h0] using hd_poly.sqrt (h0.symm ▸ hP_pos.ne')
    have hd_quot := (hasDerivAt_const (0 : ℝ) (2 * k₀)).div hd_sqrt
      (by simpa [k₁] using hsqrt_pos.ne')
    convert hd_quot using 1
    simp only [f', add_zero]
    have hsq : Real.sqrt (triPoly k₀ k₁ k₂ s) ^ 2 = triPoly k₀ k₁ k₂ s := Real.sq_sqrt hP_pos.le
    have hs_ne : Real.sqrt (triPoly k₀ k₁ k₂ s) ≠ 0 := hsqrt_pos.ne'
    have h0eq : triPoly k₀ (Real.exp (K 1)) k₂ s = triPoly k₀ k₁ k₂ s := rfl
    change -(k₀ * k₁ * (k₀ + k₂)) / (triPoly k₀ k₁ k₂ s * Real.sqrt (triPoly k₀ k₁ k₂ s)) =
      (0 * Real.sqrt (triPoly k₀ (Real.exp (K 1)) k₂ s) -
        2 * k₀ * (k₁ * (k₀ + k₂) / (2 * Real.sqrt (triPoly k₀ k₁ k₂ s)))) /
        Real.sqrt (triPoly k₀ (Real.exp (K 1)) k₂ s) ^ 2
    rw [h0eq, hsq, zero_mul, zero_sub]
    field_simp
  have hf'_cont : ContinuousOn f' [[(0 : ℝ), 1]] := by
    have hpoly : Continuous (fun s ↦ triPoly k₀ k₁ k₂ s) := by unfold triPoly; fun_prop
    refine continuousOn_const.div (hpoly.continuousOn.mul hpoly.continuousOn.sqrt) fun s hs ↦ ?_
    have hP := triPoly_pos_uIcc hkpos.1 hkpos.2.1 hkpos.2.2 hs
    exact (mul_pos hP (Real.sqrt_pos.mpr hP)).ne'
  have hd_int := hasDerivAt_zero_integral hf_smooth hd_f hf'_cont
  have hd_dir := hasDerivAt_dir_triGeodCurv K (Pi.single 1 1) 0
  have hfun : (fun t ↦ triGeodCurv (K + t • Pi.single 1 1) 0) =
      fun t ↦ ∫ s in (0 : ℝ)..1, f t s := funext fun t ↦ triGeodCurv_eq_integral _ 0
  rw [hfun] at hd_dir
  have heq : triPartialGeodCurv K 0 1 = ∫ s in (0 : ℝ)..1, f' s := hd_dir.unique hd_int
  rw [heq]
  have hf'_factor : ∀ s : ℝ,
      f' s = (-(k₀ * k₁) / (k₀ + k₁)) *
        ((k₀ + k₁) * (k₀ + k₂) / (triPoly k₀ k₁ k₂ s * Real.sqrt (triPoly k₀ k₁ k₂ s))) := by
    intro s; dsimp only [f']
    have hk01_ne : k₀ + k₁ ≠ 0 := (add_pos hkpos.1 hkpos.2.1).ne'
    field_simp
  simp_rw [hf'_factor, intervalIntegral.integral_const_mul,
    integral_inv_triPoly_sqrt_cube hkpos.1 hkpos.2.1 hkpos.2.2]
  simp only [k₀, k₁, k₂, Real.exp_add]
  field_simp

/-- Closed-form evaluation of every off-diagonal partial derivative of $L^{jk}$:
$\frac{\partial L_i^{jk}}{\partial K_j} = \frac{-e^{K_i + K_j}}{(e^{K_i} + e^{K_j})
\sqrt{e^{K_0 + K_1} + e^{K_1 + K_2} + e^{K_2 + K_0} + 1}}$. -/
theorem triPartialGeodCurv_offDiag_eq (K : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    triPartialGeodCurv K i j =
      -Real.exp (K i + K j) / ((Real.exp (K i) + Real.exp (K j)) *
        Real.sqrt (Real.exp (K 0 + K 1) + Real.exp (K 1 + K 2) + Real.exp (K 2 + K 0) + 1)) := by
  let m := DiscreteConformal.triOther i j
  have hmi : m ≠ i := by revert hij; fin_cases i <;> fin_cases j <;> decide
  have hmj : m ≠ j := by revert hij; fin_cases i <;> fin_cases j <;> decide
  let f : Fin 3 → Fin 3 | 0 => i | 1 => j | 2 => m
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab.symm hmi
    · exact absurd hab.symm hij
    · rfl
    · exact absurd hab.symm hmj
    · exact absurd hab hmi
    · exact absurd hab hmj
    · rfl
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ0 : σ 0 = i := rfl
  have hσ1 : σ 1 = j := rfl
  have hσ2 : σ 2 = m := rfl
  have hperm := triPartialGeodCurv_perm σ K 0 1
  rw [hσ0, hσ1] at hperm
  rw [← hperm, triPartialGeodCurv_zero_one]
  simp only [Function.comp_apply, hσ0, hσ1, hσ2]
  have hsum_eq : Real.exp (K i + K j) + Real.exp (K j + K m) + Real.exp (K m + K i) =
      Real.exp (K 0 + K 1) + Real.exp (K 1 + K 2) + Real.exp (K 2 + K 0) := by
    dsimp only [m]
    revert hij
    fin_cases i <;> fin_cases j <;> intro hij
    · exact absurd rfl hij
    · change Real.exp (K 0 + K 1) + Real.exp (K 1 + K 2) + Real.exp (K 2 + K 0) = _
      rfl
    · change Real.exp (K 0 + K 2) + Real.exp (K 2 + K 1) + Real.exp (K 1 + K 0) = _
      simp only [add_comm]; abel
    · change Real.exp (K 1 + K 0) + Real.exp (K 0 + K 2) + Real.exp (K 2 + K 1) = _
      simp only [add_comm]; abel
    · exact absurd rfl hij
    · change Real.exp (K 1 + K 2) + Real.exp (K 2 + K 0) + Real.exp (K 0 + K 1) = _
      ring
    · change Real.exp (K 2 + K 0) + Real.exp (K 0 + K 1) + Real.exp (K 1 + K 2) = _
      ring
    · change Real.exp (K 2 + K 1) + Real.exp (K 1 + K 0) + Real.exp (K 0 + K 2) = _
      simp only [add_comm]
    · exact absurd rfl hij
  rw [hsum_eq]

/-- Symmetry of off-diagonal partial derivatives of $L^{jk}$. -/
theorem triPartialGeodCurv_symm (K : Fin 3 → ℝ) (i j : Fin 3) :
    triPartialGeodCurv K i j = triPartialGeodCurv K j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [triPartialGeodCurv_offDiag_eq K hij, triPartialGeodCurv_offDiag_eq K (Ne.symm hij),
      add_comm (K i) (K j), add_comm (Real.exp (K i)) (Real.exp (K j))]

/-- Strict negativity of off-diagonal partial derivatives of $L^{jk}$. -/
theorem triPartialGeodCurv_offDiag_neg (K : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    triPartialGeodCurv K i j < 0 := by
  rw [triPartialGeodCurv_offDiag_eq K hij]
  have hnum : 0 < Real.exp (K i + K j) := Real.exp_pos _
  have hsum : 0 < Real.exp (K i) + Real.exp (K j) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hsqrt : 0 < Real.sqrt
      (Real.exp (K 0 + K 1) + Real.exp (K 1 + K 2) + Real.exp (K 2 + K 0) + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (mul_pos hsum hsqrt)

private lemma triPartialGeodCurv_zero_zero_eq (K : Fin 3 → ℝ) :
    triPartialGeodCurv K 0 0 =
      ∫ s in (0 : ℝ)..1,
        Real.exp (K 0) * (Real.exp (K 0) * (Real.exp (K 1) + Real.exp (K 2)) +
          2 * (Real.exp (K 1) * Real.exp (K 2)) + 2 * s ^ 2) /
          (triPoly (Real.exp (K 0)) (Real.exp (K 1)) (Real.exp (K 2)) s *
            Real.sqrt (triPoly (Real.exp (K 0)) (Real.exp (K 1)) (Real.exp (K 2)) s)) := by
  let k₀ := Real.exp (K 0)
  let k₁ := Real.exp (K 1)
  let k₂ := Real.exp (K 2)
  have hk₀ : 0 < k₀ := Real.exp_pos _
  have hk₁ : 0 < k₁ := Real.exp_pos _
  have hk₂ : 0 < k₂ := Real.exp_pos _
  let f : ℝ → ℝ → ℝ := fun t s ↦ triIntegrand 0 (K + t • Pi.single 0 1) s
  let f' : ℝ → ℝ := fun s ↦
    k₀ * (k₀ * (k₁ + k₂) + 2 * (k₁ * k₂) + 2 * s ^ 2) /
      (triPoly k₀ k₁ k₂ s * Real.sqrt (triPoly k₀ k₁ k₂ s))
  have hf_smooth : ContDiffOn ℝ 1 f.uncurry (univ ×ˢ [[(0 : ℝ), 1]]) := by
    have hmap : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (K + p.1 • Pi.single (0 : Fin 3) (1 : ℝ), p.2)) :=
      by fun_prop
    exact (contDiffOn_triIntegrand_uncurry 0 (n := 1)).comp hmap.contDiffOn
      fun p hp ↦ ⟨trivial, hp.2⟩
  have hd_f : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun t ↦ f t s) (f' s) 0 := by
    intro s hs
    have hP_pos : 0 < triPoly k₀ k₁ k₂ s := triPoly_pos_uIcc hk₀ hk₁ hk₂ hs
    have hsqrt_pos : 0 < Real.sqrt (triPoly k₀ k₁ k₂ s) := Real.sqrt_pos.mpr hP_pos
    have hfun_eq : (fun t ↦ f t s) =
        fun t ↦ 2 * Real.exp (K 0 + t) / Real.sqrt (triPoly (Real.exp (K 0 + t)) k₁ k₂ s) := by
      ext t
      let e₀ : Fin 3 → ℝ := Pi.single (0 : Fin 3) (1 : ℝ)
      have h0 : (K + t • e₀) 0 = K 0 + t := by simp [e₀]
      have h1 : (K + t • e₀) 1 = K 1 := by simp [e₀]
      have h2 : (K + t • e₀) 2 = K 2 := by simp [e₀]
      change 2 * Real.exp ((K + t • e₀) 0) /
          Real.sqrt (triPoly (Real.exp ((K + t • e₀) 0))
            (Real.exp ((K + t • e₀) 1)) (Real.exp ((K + t • e₀) 2)) s) = _
      rw [h0, h1, h2]
    rw [hfun_eq]
    have hd_exp : HasDerivAt (fun t ↦ Real.exp (K 0 + t)) k₀ 0 := by
      simpa [k₀] using ((hasDerivAt_id (0 : ℝ)).const_add (K 0)).exp
    have hd_num : HasDerivAt (fun t ↦ 2 * Real.exp (K 0 + t)) (2 * k₀) 0 := hd_exp.const_mul 2
    have hd_poly : HasDerivAt (fun t ↦ triPoly (Real.exp (K 0 + t)) k₁ k₂ s)
        (2 * (1 - s ^ 2) * k₀ ^ 2 + k₀ * (k₁ + k₂)) 0 := by
      have hpoly_eq : (fun t ↦ triPoly (Real.exp (K 0 + t)) k₁ k₂ s) =
          fun t ↦ (1 - s ^ 2) * Real.exp (K 0 + t) ^ 2 +
            Real.exp (K 0 + t) * (k₁ + k₂) + k₁ * k₂ + s ^ 2 := funext fun t ↦ triPoly_eq _ _ _ _
      rw [hpoly_eq]
      have hd_sq : HasDerivAt (fun t ↦ Real.exp (K 0 + t) ^ 2) (2 * k₀ ^ 2) 0 := by
        convert hd_exp.pow 2 using 1
        simp only [k₀, add_zero]; ring
      convert (((hd_sq.const_mul (1 - s ^ 2)).add
        (hd_exp.mul_const (k₁ + k₂))).add_const (k₁ * k₂)).add_const (s ^ 2) using 1
      ring
    have hd_sqrt : HasDerivAt (fun t ↦ Real.sqrt (triPoly (Real.exp (K 0 + t)) k₁ k₂ s))
        ((2 * (1 - s ^ 2) * k₀ ^ 2 + k₀ * (k₁ + k₂)) /
          (2 * Real.sqrt (triPoly k₀ k₁ k₂ s))) 0 := by
      have h0 : triPoly (Real.exp (K 0 + 0)) k₁ k₂ s = triPoly k₀ k₁ k₂ s := by simp [k₀]
      simpa [h0] using hd_poly.sqrt (h0.symm ▸ hP_pos.ne')
    have hd_quot := hd_num.div hd_sqrt (by simpa [k₀] using hsqrt_pos.ne')
    convert hd_quot using 1
    simp only [f', add_zero]
    have hsq : Real.sqrt (triPoly k₀ k₁ k₂ s) ^ 2 = triPoly k₀ k₁ k₂ s := Real.sq_sqrt hP_pos.le
    have h0eq : triPoly (Real.exp (K 0)) k₁ k₂ s = triPoly k₀ k₁ k₂ s := rfl
    have hrexp : Real.exp (K 0) = k₀ := rfl
    change k₀ * (k₀ * (k₁ + k₂) + 2 * (k₁ * k₂) + 2 * s ^ 2) /
        (triPoly k₀ k₁ k₂ s * Real.sqrt (triPoly k₀ k₁ k₂ s)) =
      (2 * k₀ * Real.sqrt (triPoly (Real.exp (K 0)) k₁ k₂ s) -
        2 * Real.exp (K 0) * ((2 * (1 - s ^ 2) * k₀ ^ 2 + k₀ * (k₁ + k₂)) /
          (2 * Real.sqrt (triPoly k₀ k₁ k₂ s)))) /
        Real.sqrt (triPoly (Real.exp (K 0)) k₁ k₂ s) ^ 2
    rw [h0eq, hrexp, hsq]
    have hp_ne : triPoly k₀ k₁ k₂ s ≠ 0 := hP_pos.ne'
    have hs_ne : Real.sqrt (triPoly k₀ k₁ k₂ s) ≠ 0 := hsqrt_pos.ne'
    field_simp
    have hpeq := triPoly_eq k₀ k₁ k₂ s
    linarith [hpeq]
  have hf'_cont : ContinuousOn f' [[(0 : ℝ), 1]] := by
    have hpoly : Continuous (fun s ↦ triPoly k₀ k₁ k₂ s) := by unfold triPoly; fun_prop
    have hnum_c : Continuous (fun s ↦ k₀ * (k₀ * (k₁ + k₂) + 2 * (k₁ * k₂) + 2 * s ^ 2)) := by
      fun_prop
    refine hnum_c.continuousOn.div (hpoly.continuousOn.mul hpoly.continuousOn.sqrt) fun s hs ↦ ?_
    have hP := triPoly_pos_uIcc hk₀ hk₁ hk₂ hs
    exact (mul_pos hP (Real.sqrt_pos.mpr hP)).ne'
  have hd_int := hasDerivAt_zero_integral hf_smooth hd_f hf'_cont
  have hd_dir := hasDerivAt_dir_triGeodCurv K (Pi.single 0 1) 0
  have hfun : (fun t ↦ triGeodCurv (K + t • Pi.single 0 1) 0) =
      fun t ↦ ∫ s in (0 : ℝ)..1, f t s := funext fun t ↦ triGeodCurv_eq_integral _ 0
  rw [hfun] at hd_dir
  exact hd_dir.unique hd_int

/-- Strict positivity of diagonal partial derivatives of $L^{jk}$. -/
theorem triPartialGeodCurv_diag_pos (K : Fin 3 → ℝ) (i : Fin 3) :
    0 < triPartialGeodCurv K i i := by
  let σ := Equiv.swap (0 : Fin 3) i
  have hperm := triPartialGeodCurv_perm σ K 0 0
  simp only [σ, Equiv.swap_apply_left] at hperm
  rw [← hperm, triPartialGeodCurv_zero_zero_eq]
  let K' := K ∘ σ
  let k₀ := Real.exp (K' 0)
  let k₁ := Real.exp (K' 1)
  let k₂ := Real.exp (K' 2)
  have hk₀ : 0 < k₀ := Real.exp_pos _
  have hk₁ : 0 < k₁ := Real.exp_pos _
  have hk₂ : 0 < k₂ := Real.exp_pos _
  apply intervalIntegral.integral_pos zero_lt_one
  · have hpoly : Continuous (fun s ↦ triPoly k₀ k₁ k₂ s) := by unfold triPoly; fun_prop
    have hnum : Continuous (fun s ↦ k₀ * (k₀ * (k₁ + k₂) + 2 * (k₁ * k₂) + 2 * s ^ 2)) := by
      fun_prop
    refine hnum.continuousOn.div (hpoly.continuousOn.mul hpoly.continuousOn.sqrt) fun s hs ↦ ?_
    have hP := triPoly_pos hk₀ hk₁ hk₂ hs
    exact (mul_pos hP (Real.sqrt_pos.mpr hP)).ne'
  · intro s hs
    have hP := triPoly_pos hk₀ hk₁ hk₂ (Ioc_subset_Icc_self hs)
    positivity
  · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
    have hP := triPoly_pos hk₀ hk₁ hk₂ (left_mem_Icc.mpr zero_le_one)
    positivity

private lemma triPartialArea_zero_eq (K : Fin 3 → ℝ) :
    triPartialArea K 0 =
      -∫ s in (0 : ℝ)..1,
        2 * Real.exp (K 0) * s ^ 2 /
          (triPoly (Real.exp (K 0)) (Real.exp (K 1)) (Real.exp (K 2)) s *
            Real.sqrt (triPoly (Real.exp (K 0)) (Real.exp (K 1)) (Real.exp (K 2)) s)) := by
  let k₀ := Real.exp (K 0)
  let k₁ := Real.exp (K 1)
  let k₂ := Real.exp (K 2)
  have hk_pos : 0 < k₀ ∧ 0 < k₁ ∧ 0 < k₂ := ⟨Real.exp_pos _, Real.exp_pos _, Real.exp_pos _⟩
  have h10 : triPartialGeodCurv K 1 0 =
      -(k₀ * k₁) / ((k₀ + k₁) * Real.sqrt (k₀ * k₁ + k₁ * k₂ + k₂ * k₀ + 1)) := by
    rw [triPartialGeodCurv_offDiag_eq K (by decide)]
    simp only [k₀, k₁, k₂, Real.exp_add]
    ring
  have h20 : triPartialGeodCurv K 2 0 =
      -(k₀ * k₂) / ((k₀ + k₂) * Real.sqrt (k₀ * k₁ + k₁ * k₂ + k₂ * k₀ + 1)) := by
    rw [triPartialGeodCurv_offDiag_eq K (by decide)]
    simp only [k₀, k₁, k₂, Real.exp_add]
    ring
  have hsum_off : triPartialGeodCurv K 1 0 + triPartialGeodCurv K 2 0 =
      -(k₀ ^ 2 * (k₁ + k₂) + 2 * (k₀ * k₁ * k₂)) *
        (1 / Real.sqrt (k₀ * k₁ + k₁ * k₂ + k₂ * k₀ + 1)) / ((k₀ + k₁) * (k₀ + k₂)) := by
    rw [h10, h20]
    have h01 : k₀ + k₁ ≠ 0 := (add_pos hk_pos.1 hk_pos.2.1).ne'
    have h02 : k₀ + k₂ ≠ 0 := (add_pos hk_pos.1 hk_pos.2.2).ne'
    have hΔ : Real.sqrt (k₀ * k₁ + k₁ * k₂ + k₂ * k₀ + 1) ≠ 0 :=
      (Real.sqrt_pos.mpr (by have := hk_pos; positivity)).ne'
    field_simp; ring
  have hint_off : triPartialGeodCurv K 1 0 + triPartialGeodCurv K 2 0 =
      ∫ s in (0 : ℝ)..1,
        -(k₀ ^ 2 * (k₁ + k₂) + 2 * (k₀ * k₁ * k₂)) /
          (triPoly k₀ k₁ k₂ s * Real.sqrt (triPoly k₀ k₁ k₂ s)) := by
    rw [hsum_off, ← integral_inv_triPoly_sqrt_cube hk_pos.1 hk_pos.2.1 hk_pos.2.2,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
    congr 1; ext s
    have h01 : k₀ + k₁ ≠ 0 := (add_pos hk_pos.1 hk_pos.2.1).ne'
    have h02 : k₀ + k₂ ≠ 0 := (add_pos hk_pos.1 hk_pos.2.2).ne'
    field_simp
  have hsum3 : ∑ j : Fin 3, triPartialGeodCurv K j 0 =
      triPartialGeodCurv K 0 0 + (triPartialGeodCurv K 1 0 + triPartialGeodCurv K 2 0) := by
    rw [Fin.sum_univ_three, add_assoc]
  rw [triPartialArea_eq_neg_sum, hsum3, triPartialGeodCurv_zero_zero_eq, hint_off]
  have hcont1 : ContinuousOn (fun s ↦
      k₀ * (k₀ * (k₁ + k₂) + 2 * (k₁ * k₂) + 2 * s ^ 2) /
        (triPoly k₀ k₁ k₂ s * Real.sqrt (triPoly k₀ k₁ k₂ s))) (Icc 0 1) := by
    have hpoly : Continuous (fun s ↦ triPoly k₀ k₁ k₂ s) := by unfold triPoly; fun_prop
    have hnum : Continuous (fun s ↦ k₀ * (k₀ * (k₁ + k₂) + 2 * (k₁ * k₂) + 2 * s ^ 2)) := by
      fun_prop
    refine hnum.continuousOn.div (hpoly.continuousOn.mul hpoly.continuousOn.sqrt) fun s hs ↦ ?_
    have hP := triPoly_pos hk_pos.1 hk_pos.2.1 hk_pos.2.2 hs
    exact (mul_pos hP (Real.sqrt_pos.mpr hP)).ne'
  have hcont2 : ContinuousOn (fun s ↦
      -(k₀ ^ 2 * (k₁ + k₂) + 2 * (k₀ * k₁ * k₂)) /
        (triPoly k₀ k₁ k₂ s * Real.sqrt (triPoly k₀ k₁ k₂ s))) (Icc 0 1) := by
    have hpoly : Continuous (fun s ↦ triPoly k₀ k₁ k₂ s) := by unfold triPoly; fun_prop
    refine continuousOn_const.div (hpoly.continuousOn.mul hpoly.continuousOn.sqrt) fun s hs ↦ ?_
    have hP := triPoly_pos hk_pos.1 hk_pos.2.1 hk_pos.2.2 hs
    exact (mul_pos hP (Real.sqrt_pos.mpr hP)).ne'
  rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc zero_le_one)
    (hcont2.intervalIntegrable_of_Icc zero_le_one)]
  congr 1; apply intervalIntegral.integral_congr; intro s _
  dsimp only [k₀, k₁, k₂]
  ring

/-- Strict negativity of partial derivatives of $\mathrm{Area}(\Omega_{ijk})$ with respect to
$K_i$. -/
theorem triPartialArea_neg (K : Fin 3 → ℝ) (i : Fin 3) : triPartialArea K i < 0 := by
  let σ := Equiv.swap (0 : Fin 3) i
  have hperm := triPartialArea_perm σ K 0
  simp only [σ, Equiv.swap_apply_left] at hperm
  rw [← hperm, triPartialArea_zero_eq, neg_lt_zero]
  let K' := K ∘ σ
  let k₀ := Real.exp (K' 0)
  let k₁ := Real.exp (K' 1)
  let k₂ := Real.exp (K' 2)
  have hk₀ : 0 < k₀ := Real.exp_pos _
  have hk₁ : 0 < k₁ := Real.exp_pos _
  have hk₂ : 0 < k₂ := Real.exp_pos _
  apply intervalIntegral.integral_pos zero_lt_one
  · have hpoly : Continuous (fun s ↦ triPoly k₀ k₁ k₂ s) := by unfold triPoly; fun_prop
    have hnum : Continuous (fun s ↦ 2 * k₀ * s ^ 2) := by fun_prop
    refine hnum.continuousOn.div (hpoly.continuousOn.mul hpoly.continuousOn.sqrt) fun s hs ↦ ?_
    have hP := triPoly_pos hk₀ hk₁ hk₂ hs
    exact (mul_pos hP (Real.sqrt_pos.mpr hP)).ne'
  · intro s hs
    have hP := triPoly_pos hk₀ hk₁ hk₂ (Ioc_subset_Icc_self hs)
    positivity
  · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
    have hP := triPoly_pos hk₀ hk₁ hk₂ (right_mem_Icc.mpr zero_le_one)
    positivity

/-! ### Positivity of $\mathrm{Area}(\Omega_{ijk})$ and asymptotic limits -/

private lemma triArea_strictAnti_coord (K : Fin 3 → ℝ) (i : Fin 3) :
    StrictAnti (fun t : ℝ ↦ triArea (Function.update K i t)) := by
  have heq : Function.update K i = fun t : ℝ ↦ Function.update K i 0 + t • Pi.single i 1 := by
    ext t m
    simp only [Pi.add_apply, Pi.smul_apply, Function.update_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring
  refine strictAnti_of_deriv_neg fun t ↦ ?_
  have hd : HasDerivAt (fun x ↦ triArea (Function.update K i x))
      (triPartialArea (Function.update K i t) i) t := by
    have hlin : HasDerivAt (fun x : ℝ ↦ Function.update K i 0 + x • Pi.single i (1 : ℝ))
        (Pi.single i 1) t := by
      simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add
        (Function.update K i 0)
    have hupd' : HasDerivAt (Function.update K i) (Pi.single i 1) t := by
      rwa [← heq] at hlin
    have hf : HasFDerivAt triArea (fderiv ℝ triArea (Function.update K i t))
        (Function.update K i t) :=
      (contDiff_triArea.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact hf.comp_hasDerivAt t hupd'
  rw [hd.deriv]
  exact triPartialArea_neg (Function.update K i t) i

private lemma triArea_mono_le {K₁ K₂ : Fin 3 → ℝ} (h : ∀ i : Fin 3, K₁ i ≤ K₂ i) :
    triArea K₂ ≤ triArea K₁ := by
  let M₀ := K₁
  let M₁ := Function.update M₀ 0 (K₂ 0)
  let M₂ := Function.update M₁ 1 (K₂ 1)
  let M₃ := Function.update M₂ 2 (K₂ 2)
  have hM₃ : M₃ = K₂ := by ext i; fin_cases i <;> simp [M₃, M₂, M₁, M₀]
  have h01 : triArea M₁ ≤ triArea M₀ := (triArea_strictAnti_coord M₀ 0).antitone (h 0)
  have h12 : triArea M₂ ≤ triArea M₁ := (triArea_strictAnti_coord M₁ 1).antitone (h 1)
  have h23 : triArea M₃ ≤ triArea M₂ := (triArea_strictAnti_coord M₂ 2).antitone (h 2)
  rw [← hM₃]
  exact h23.trans (h12.trans h01)

private lemma tendsto_triGeodCurv_diag :
    Tendsto (fun t : ℝ ↦ triGeodCurv (fun _ ↦ t) 0) atTop (𝓝 (Real.pi / 3)) := by
  have hev : ∀ᶠ t : ℝ in atTop,
      triGeodCurv (fun _ ↦ t) 0 =
        2 * Real.exp t / Real.sqrt (Real.exp t ^ 2 - 1) *
          Real.arcsin (Real.sqrt ((Real.exp t ^ 2 - 1) / (4 * Real.exp t ^ 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have he : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    rw [triGeodCurv_def, triGeodCurvOfCurv_gt_one he (Real.exp_pos t) (Real.exp_pos t)]
    congr 3; ring
  rw [tendsto_congr' hev]
  have h_inv_sq : Tendsto (fun t : ℝ ↦ (Real.exp t ^ 2)⁻¹) atTop (𝓝 0) :=
    Tendsto.inv_tendsto_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_exp_atTop)
  have h_one_sub : Tendsto (fun t : ℝ ↦ 1 - (Real.exp t ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h_inv_sq
  have h_pref : Tendsto (fun t : ℝ ↦ 2 / Real.sqrt (1 - (Real.exp t ^ 2)⁻¹)) atTop (𝓝 2) := by
    have hsqrt := h_one_sub.sqrt
    rw [Real.sqrt_one] at hsqrt
    have hdiv : Tendsto (fun t : ℝ ↦ (2 : ℝ) / Real.sqrt (1 - (Real.exp t ^ 2)⁻¹))
        atTop (𝓝 (2 / 1)) :=
      tendsto_const_nhds.div hsqrt one_ne_zero
    simpa only [div_one] using hdiv
  have h_pref_eq : ∀ᶠ t : ℝ in atTop,
      2 * Real.exp t / Real.sqrt (Real.exp t ^ 2 - 1) =
        2 / Real.sqrt (1 - (Real.exp t ^ 2)⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    have he_pos : 0 < Real.exp t := Real.exp_pos t
    have hsub : Real.exp t ^ 2 - 1 = Real.exp t ^ 2 * (1 - (Real.exp t ^ 2)⁻¹) := by field_simp
    rw [hsub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he_pos.le]
    field_simp
  have h_pref' : Tendsto (fun t : ℝ ↦ 2 * Real.exp t / Real.sqrt (Real.exp t ^ 2 - 1))
      atTop (𝓝 2) := h_pref.congr' (EventuallyEq.symm h_pref_eq)
  have h_arg : Tendsto (fun t : ℝ ↦ (Real.exp t ^ 2 - 1) / (4 * Real.exp t ^ 2))
      atTop (𝓝 (1 / 4)) := by
    have h_eq : ∀ᶠ t : ℝ in atTop,
        (Real.exp t ^ 2 - 1) / (4 * Real.exp t ^ 2) = (1 - (Real.exp t ^ 2)⁻¹) / 4 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      field_simp
    rw [tendsto_congr' h_eq]
    simpa using h_one_sub.div_const 4
  have h_asin : Tendsto
      (fun t : ℝ ↦ Real.arcsin (Real.sqrt ((Real.exp t ^ 2 - 1) / (4 * Real.exp t ^ 2))))
      atTop (𝓝 (Real.pi / 6)) := by
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      have h : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      rw [h, Real.sqrt_sq (by norm_num)]
    have hsqrt_arg := h_arg.sqrt
    rw [h14] at hsqrt_arg
    have h_res := (Real.continuous_arcsin.tendsto (1 / 2)).comp hsqrt_arg
    have hasin_half : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    rwa [hasin_half] at h_res
  have hmul := h_pref'.mul h_asin
  have hpi3 : (2 : ℝ) * (Real.pi / 6) = Real.pi / 3 := by ring
  rwa [hpi3] at hmul

private lemma tendsto_triArea_diag :
    Tendsto (fun t : ℝ ↦ triArea (fun _ ↦ t)) atTop (𝓝 0) := by
  have h_eq : ∀ t : ℝ, triArea (fun _ ↦ t) = Real.pi - 3 * triGeodCurv (fun _ ↦ t) 0 := by
    intro t
    rw [triArea_def, Fin.sum_univ_three]
    have h1 : triGeodCurv (fun _ : Fin 3 ↦ t) 1 = triGeodCurv (fun _ : Fin 3 ↦ t) 0 :=
      (triGeodCurv_perm (Equiv.swap (0 : Fin 3) 1) (fun _ : Fin 3 ↦ t) 0).symm
    have h2 : triGeodCurv (fun _ : Fin 3 ↦ t) 2 = triGeodCurv (fun _ : Fin 3 ↦ t) 0 :=
      (triGeodCurv_perm (Equiv.swap (0 : Fin 3) 2) (fun _ : Fin 3 ↦ t) 0).symm
    rw [h1, h2]; ring
  simp_rw [h_eq]
  have hlim : Tendsto (fun t : ℝ ↦ Real.pi - 3 * triGeodCurv (fun _ ↦ t) 0)
      atTop (𝓝 (Real.pi - 3 * (Real.pi / 3))) :=
    tendsto_const_nhds.sub (tendsto_triGeodCurv_diag.const_mul 3)
  have h0 : Real.pi - 3 * (Real.pi / 3) = 0 := by ring
  rwa [h0] at hlim

/-- Strict positivity of the curvilinear triangle area $\mathrm{Area}(\Omega_{ijk}) > 0$ for all
log-curvatures $K \in \mathbb{R}^3$. -/
theorem triArea_pos (K : Fin 3 → ℝ) : 0 < triArea K := by
  let M := max (max (K 0) (K 1)) (K 2)
  have hle : ∀ i : Fin 3, K i ≤ M := fun i ↦ by
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  have hmono_M : triArea (fun _ ↦ M) ≤ triArea K := triArea_mono_le hle
  have hlt_M1 : triArea (fun _ ↦ M + 1) < triArea (fun _ ↦ M) := by
    let M₁ := Function.update (fun _ : Fin 3 ↦ M) 0 (M + 1)
    let M₂ := Function.update M₁ 1 (M + 1)
    let M₃ := Function.update M₂ 2 (M + 1)
    have hM₃ : M₃ = fun _ ↦ M + 1 := by ext i; fin_cases i <;> simp [M₃, M₂, M₁]
    have h01 : triArea M₁ < triArea (fun _ ↦ M) :=
      (triArea_strictAnti_coord (fun _ ↦ M) 0) (lt_add_one M)
    have h12 : triArea M₂ < triArea M₁ := by
      have hlt : M₁ 1 < M + 1 := by simp [M₁]
      exact (triArea_strictAnti_coord M₁ 1) hlt
    have h23 : triArea M₃ < triArea M₂ := by
      have hlt : M₂ 2 < M + 1 := by simp [M₂, M₁]
      exact (triArea_strictAnti_coord M₂ 2) hlt
    rw [← hM₃]
    exact h23.trans (h12.trans h01)
  have h_nonneg : 0 ≤ triArea (fun _ ↦ M + 1) := by
    refine le_of_tendsto (b := triArea (fun _ ↦ M + 1)) tendsto_triArea_diag ?_
    filter_upwards [eventually_ge_atTop (M + 1)] with t ht
    exact triArea_mono_le fun _ ↦ ht
  linarith

/-- Gauss–Bonnet bound $\sum_{i=0}^2 L_i^{jk}(K) < \pi$ for every single three-circle
configuration $K \in \mathbb{R}^3$. -/
theorem sum_triGeodCurv_lt_pi (K : Fin 3 → ℝ) : ∑ i : Fin 3, triGeodCurv K i < Real.pi := by
  have h := triArea_pos K
  rw [triArea_def] at h
  linarith

end Papers.arxiv_2309_08901
