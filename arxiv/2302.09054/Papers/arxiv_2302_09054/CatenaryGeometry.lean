module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Börgers, "Hanging cables and
   spider threads", arXiv:2302.09054 (v1), https://arxiv.org/abs/2302.09054v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09054.SymmetricCatenary
public import Papers.arxiv_2302_09054.ElasticCatenary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Geometry, Force Balance, Scaling, and Arc-Length Parametrization of Catenaries

Formalizes geometric and mechanical properties of the inelastic catenary:
- the arc-length parametrization $(x(s), y(s))$ of the inelastic catenary and its identification
  with the zero-compliance ($\gamma = 0$) elastic catenary;
- arbitrary-segment horizontal and vertical static force balance along any segment $[x_1, x_2]$
  of a hanging catenary;
- non-catenary scaling rigidity (showing in particular that $y = \cosh(2x)$ and weighted
  catenaries with $\lambda_x \ne \lambda_y$ are not catenaries) and the inverted catenary arch
  differential equation.

## Main declarations

- `Papers.arxiv_2302_09054.arcLengthOfX`, `Papers.arxiv_2302_09054.sMin`,
  `Papers.arxiv_2302_09054.inelasticXOfS`, `Papers.arxiv_2302_09054.inelasticYOfS`,
  `Papers.arxiv_2302_09054.arcLengthOfX_eq_integral`,
  `Papers.arxiv_2302_09054.inelasticXOfS_arcLengthOfX`,
  `Papers.arxiv_2302_09054.arcLengthOfX_inelasticXOfS`,
  `Papers.arxiv_2302_09054.cosh_arsinh_eq_sqrt`,
  `Papers.arxiv_2302_09054.catenaryCurve_inelasticXOfS`,
  `Papers.arxiv_2302_09054.elasticX_zero_eq_inelasticXOfS`, and
  `Papers.arxiv_2302_09054.elasticY_zero_eq_inelasticYOfS`: arc-length parametrization of the
  inelastic catenary and identification with the $\gamma = 0$ elastic catenary.
- `Papers.arxiv_2302_09054.catenaryCurve_segment_force_balance`: minimum-tension lower bound
  and horizontal and vertical static force balance on any segment $[x_1, x_2]$ of a catenary.
- `Papers.arxiv_2302_09054.not_catenaryCurve_of_ne_scale`,
  `Papers.arxiv_2302_09054.cosh_two_mul_not_catenaryCurve`,
  `Papers.arxiv_2302_09054.not_neg_catenaryCurve_of_ne_scale`, and
  `Papers.arxiv_2302_09054.second_deriv_neg_catenaryCurve`: scaling rigidity excluding
  anisotropically scaled hyperbolic cosines (including $y = \cosh(2x)$ and weighted catenary
  arches with $\lambda_x \ne \lambda_y$) and the mirror-image differential equation for an
  inverted catenary arch.

## Source correspondence

- `hanging_chains.tex`, Section 1 (lines 70--71), Section 2.5
  Afterthought 1 (lines 350--354), Section 2.6 (lines 379--390), and Section 3.7
  (lines 613--654: , , , ,
  and ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09054

/-! ### Arc-length parametrization of the inelastic catenary -/

/-- Arc length
$s(x) = \lambda \sinh((x - x_{\min})/\lambda) + \lambda \sinh((x_{\min} - A)/\lambda)$
measured along the inelastic catenary from the left endpoint $x = A$ to $x$. -/
@[expose] public noncomputable def arcLengthOfX (A lam x_min x : ℝ) : ℝ :=
  lam * Real.sinh ((x - x_min) / lam) + lam * Real.sinh ((x_min - A) / lam)

/-- Unfolding lemma for `arcLengthOfX`. -/
theorem arcLengthOfX_def (A lam x_min x : ℝ) :
    arcLengthOfX A lam x_min x =
      lam * Real.sinh ((x - x_min) / lam) + lam * Real.sinh ((x_min - A) / lam) :=
  rfl

/-- Evaluation lemma for `arcLengthOfX`. -/
@[simp]
theorem arcLengthOfX_apply (A lam x_min x : ℝ) :
    arcLengthOfX A lam x_min x =
      lam * Real.sinh ((x - x_min) / lam) + lam * Real.sinh ((x_min - A) / lam) :=
  rfl

/-- Signed arc-length coordinate $s_{\min} = \lambda \sinh((x_{\min} - A)/\lambda)$ associated
with the vertex $x_{\min}$. -/
@[expose] public noncomputable def sMin (A lam x_min : ℝ) : ℝ :=
  lam * Real.sinh ((x_min - A) / lam)

/-- Unfolding lemma for `sMin`. -/
theorem sMin_def (A lam x_min : ℝ) :
    sMin A lam x_min = lam * Real.sinh ((x_min - A) / lam) :=
  rfl

/-- Evaluation lemma for `sMin`. -/
@[simp]
theorem sMin_apply (A lam x_min : ℝ) :
    sMin A lam x_min = lam * Real.sinh ((x_min - A) / lam) :=
  rfl

/-- Horizontal coordinate $x(s) = x_{\min} + \lambda \mathrm{arsinh}((s - s_{\min})/\lambda)$
of the inelastic catenary parametrized by arc length $s$. -/
@[expose] public noncomputable def inelasticXOfS (lam s_min x_min s : ℝ) : ℝ :=
  x_min + lam * Real.arsinh ((s - s_min) / lam)

/-- Unfolding lemma for `inelasticXOfS`. -/
theorem inelasticXOfS_def (lam s_min x_min s : ℝ) :
    inelasticXOfS lam s_min x_min s = x_min + lam * Real.arsinh ((s - s_min) / lam) :=
  rfl

/-- Evaluation lemma for `inelasticXOfS`. -/
@[simp]
theorem inelasticXOfS_apply (lam s_min x_min s : ℝ) :
    inelasticXOfS lam s_min x_min s = x_min + lam * Real.arsinh ((s - s_min) / lam) :=
  rfl

/-- Vertical coordinate $y(s) = y_{\min} + \lambda(\sqrt{1 + ((s - s_{\min})/\lambda)^2} - 1)$
of the inelastic catenary parametrized by arc length $s$. -/
@[expose] public noncomputable def inelasticYOfS (lam s_min y_min s : ℝ) : ℝ :=
  y_min + lam * (Real.sqrt (1 + ((s - s_min) / lam) ^ 2) - 1)

/-- Unfolding lemma for `inelasticYOfS`. -/
theorem inelasticYOfS_def (lam s_min y_min s : ℝ) :
    inelasticYOfS lam s_min y_min s =
      y_min + lam * (Real.sqrt (1 + ((s - s_min) / lam) ^ 2) - 1) :=
  rfl

/-- Evaluation lemma for `inelasticYOfS`. -/
@[simp]
theorem inelasticYOfS_apply (lam s_min y_min s : ℝ) :
    inelasticYOfS lam s_min y_min s =
      y_min + lam * (Real.sqrt (1 + ((s - s_min) / lam) ^ 2) - 1) :=
  rfl

/-- At the left endpoint $x = A$, the arc length $s(A)$ equals $0$. -/
theorem arcLengthOfX_at_left (A lam x_min : ℝ) :
    arcLengthOfX A lam x_min A = 0 := by
  simp only [arcLengthOfX_apply]
  have hneg : (A - x_min) / lam = -((x_min - A) / lam) := by ring
  rw [hneg, Real.sinh_neg]
  ring

/-- At the vertex $x = x_{\min}$, the arc length $s(x_{\min})$ equals $s_{\min}$. -/
theorem arcLengthOfX_at_min (A lam x_min : ℝ) :
    arcLengthOfX A lam x_min x_min = sMin A lam x_min := by
  simp

/-- For $\lambda > 0$, the signed arc-length integral $\int_A^x \sqrt{1 + y'(u)^2}\,du$ along
`catenaryCurve lam x_min y_min` equals `arcLengthOfX A lam x_min x`. -/
theorem arcLengthOfX_eq_integral {A lam x_min y_min x : ℝ} (hlam : 0 < lam) :
    ∫ u in A..x, Real.sqrt (1 + (deriv (catenaryCurve lam x_min y_min) u) ^ 2) =
      arcLengthOfX A lam x_min x := by
  rw [catenaryCurve_arcLength hlam]
  simp only [arcLengthOfX_apply]
  have hneg : (A - x_min) / lam = -((x_min - A) / lam) := by ring
  rw [hneg, Real.sinh_neg]
  ring

/-- Left-inverse property `inelasticXOfS` after `arcLengthOfX` for $\lambda \ne 0$. -/
theorem inelasticXOfS_arcLengthOfX {A lam x_min x : ℝ} (hlam : lam ≠ 0) :
    inelasticXOfS lam (sMin A lam x_min) x_min (arcLengthOfX A lam x_min x) = x := by
  simp only [inelasticXOfS_apply, arcLengthOfX_apply, sMin_apply, add_sub_cancel_right]
  rw [mul_div_cancel_left₀ _ hlam, Real.arsinh_sinh, mul_div_cancel₀ _ hlam]
  ring

/-- Right-inverse property `arcLengthOfX` after `inelasticXOfS` for $\lambda \ne 0$. -/
theorem arcLengthOfX_inelasticXOfS {A lam x_min s : ℝ} (hlam : lam ≠ 0) :
    arcLengthOfX A lam x_min (inelasticXOfS lam (sMin A lam x_min) x_min s) = s := by
  simp only [arcLengthOfX_apply, inelasticXOfS_apply, sMin_apply, add_sub_cancel_left]
  rw [mul_div_cancel_left₀ _ hlam, Real.sinh_arsinh, mul_div_cancel₀ _ hlam]
  ring

/-- Hyperbolic identity $\cosh(\mathrm{arsinh}\, u) = \sqrt{1 + u^2}$ for all
$u \in \mathbb{R}$. -/
theorem cosh_arsinh_eq_sqrt (u : ℝ) :
    Real.cosh (Real.arsinh u) = Real.sqrt (1 + u ^ 2) := by
  have hsq : Real.cosh (Real.arsinh u) ^ 2 = 1 + u ^ 2 := by
    have h1 := Real.cosh_sq_sub_sinh_sq (Real.arsinh u)
    rw [Real.sinh_arsinh] at h1
    linarith
  rw [← hsq, Real.sqrt_sq (Real.cosh_pos _).le]

/-- Substituting $x = x(s)$ into the Cartesian catenary profile recovers the vertical arc-length
parametrization $y(s)$ for $\lambda \ne 0$. -/
theorem catenaryCurve_inelasticXOfS {lam s_min x_min y_min s : ℝ} (hlam : lam ≠ 0) :
    catenaryCurve lam x_min y_min (inelasticXOfS lam s_min x_min s) =
      inelasticYOfS lam s_min y_min s := by
  simp only [catenaryCurve_def, inelasticXOfS_apply, inelasticYOfS_apply, add_sub_cancel_left]
  rw [mul_div_cancel_left₀ _ hlam, cosh_arsinh_eq_sqrt]
  ring

/-- At zero compliance $\gamma = 0$, the horizontal elastic catenary parametrization `elasticX`
coincides with the inelastic arc-length parametrization `inelasticXOfS`. -/
theorem elasticX_zero_eq_inelasticXOfS (lam L s_min x_min s : ℝ) :
    elasticX 0 lam L s_min x_min s = inelasticXOfS lam s_min x_min s := by
  simp

/-- At zero compliance $\gamma = 0$, the vertical elastic catenary parametrization `elasticY`
coincides with the inelastic arc-length parametrization `inelasticYOfS`. -/
theorem elasticY_zero_eq_inelasticYOfS (lam L s_min y_min s : ℝ) :
    elasticY 0 lam L s_min y_min s = inelasticYOfS lam s_min y_min s := by
  simp

/-! ### Arbitrary-segment static force balance -/

private lemma sqrt_one_add_sinh_sq_eq_cosh (u : ℝ) :
    Real.sqrt (1 + (Real.sinh u) ^ 2) = Real.cosh u := by
  have hsq : 1 + (Real.sinh u) ^ 2 = (Real.cosh u) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  rw [hsq, Real.sqrt_sq (Real.cosh_pos u).le]

/-- Along any hanging catenary $y(x) = \lambda \cosh((x - x_{\min})/\lambda) - \lambda + y_{\min}$
with $\lambda = T_{\min} / (\rho g)$, tangent inclination $\alpha(x) = \arctan(y'(x))$, and
tension $T(x) = T_{\min} \cosh((x - x_{\min})/\lambda)$:
1. $T_{\min} \le T(x)$ for every $x \in \mathbb{R}$;
2. horizontal tension forces balance on every segment $[x_1, x_2]$;
3. the vertical tension difference across $[x_1, x_2]$ equals the weight
   $\rho g \int_{x_1}^{x_2} \sqrt{1 + y'(u)^2}\,du$ of the segment. -/
theorem catenaryCurve_segment_force_balance {T_min ρ g : ℝ}
    (hT_min : 0 < T_min) (hρ : 0 < ρ) (hg : 0 < g) (x_min y_min x₁ x₂ : ℝ) :
    let lam := T_min / (ρ * g)
    let y := catenaryCurve lam x_min y_min
    let α := fun x ↦ Real.arctan (deriv y x)
    let T := fun x ↦ T_min * Real.cosh ((x - x_min) / lam)
    (∀ x, T_min ≤ T x) ∧
      T x₂ * Real.cos (α x₂) - T x₁ * Real.cos (α x₁) = 0 ∧
      T x₂ * Real.sin (α x₂) - T x₁ * Real.sin (α x₁) =
        ρ * g * ∫ u in x₁..x₂, Real.sqrt (1 + (deriv y u) ^ 2) := by
  intro lam y α T
  have hρg : 0 < ρ * g := mul_pos hρ hg
  have hlam : 0 < lam := div_pos hT_min hρg
  have hhori : ∀ x, T x * Real.cos (α x) = T_min := by
    intro x
    have hcosh_ne : Real.cosh ((x - x_min) / lam) ≠ 0 := (Real.cosh_pos _).ne'
    dsimp [T, α, y]
    rw [deriv_catenaryCurve hlam.ne', Real.cos_arctan, sqrt_one_add_sinh_sq_eq_cosh]
    field_simp [hcosh_ne]
  have hverti : ∀ x, T x * Real.sin (α x) = T_min * Real.sinh ((x - x_min) / lam) := by
    intro x
    have hcosh_ne : Real.cosh ((x - x_min) / lam) ≠ 0 := (Real.cosh_pos _).ne'
    dsimp [T, α, y]
    rw [deriv_catenaryCurve hlam.ne', Real.sin_arctan, sqrt_one_add_sinh_sq_eq_cosh]
    field_simp [hcosh_ne]
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · dsimp [T]
    have h1 : 1 ≤ Real.cosh ((x - x_min) / lam) := Real.one_le_cosh _
    nlinarith
  · rw [hhori x₂, hhori x₁, sub_self]
  · rw [hverti x₂, hverti x₁]
    dsimp [y]
    rw [catenaryCurve_arcLength hlam]
    have hρg_lam : ρ * g * lam = T_min := mul_div_cancel₀ T_min hρg.ne'
    calc
      T_min * Real.sinh ((x₂ - x_min) / lam) - T_min * Real.sinh ((x₁ - x_min) / lam)
        = T_min * (Real.sinh ((x₂ - x_min) / lam) - Real.sinh ((x₁ - x_min) / lam)) := by ring
      _ = ρ * g * (lam * (Real.sinh ((x₂ - x_min) / lam) -
            Real.sinh ((x₁ - x_min) / lam))) := by
          rw [← mul_assoc, hρg_lam]

/-! ### Non-catenary scaling rigidity and inverted catenary arches -/

private lemma hasDerivAt_weighted_cosh (lam_x lam_y x₀ c x : ℝ) :
    HasDerivAt (fun t ↦ lam_y * Real.cosh ((t - x₀) / lam_x) + c)
      ((lam_y / lam_x) * Real.sinh ((x - x₀) / lam_x)) x := by
  have hlin : HasDerivAt (fun t ↦ (t - x₀) / lam_x) (1 / lam_x) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x₀).div_const lam_x
  have hcosh := ((Real.hasDerivAt_cosh ((x - x₀) / lam_x)).comp x hlin).const_mul lam_y
  refine (hcosh.add_const c).congr_deriv ?_
  ring

private lemma hasDerivAt_weighted_sinh (lam_x lam_y x₀ x : ℝ) :
    HasDerivAt (fun t ↦ (lam_y / lam_x) * Real.sinh ((t - x₀) / lam_x))
      ((lam_y / lam_x ^ 2) * Real.cosh ((x - x₀) / lam_x)) x := by
  have hlin : HasDerivAt (fun t ↦ (t - x₀) / lam_x) (1 / lam_x) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x₀).div_const lam_x
  have hsinh := ((Real.hasDerivAt_sinh ((x - x₀) / lam_x)).comp x hlin).const_mul (lam_y / lam_x)
  refine hsinh.congr_deriv ?_
  ring

/-- An anisotropically scaled hyperbolic cosine $y(x) = \lambda_y \cosh((x - x_0)/\lambda_x) + c$
with positive scales $\lambda_x \ne \lambda_y$ cannot coincide with any catenary curve
`catenaryCurve lam x_min y_min` ($\lambda > 0$). -/
theorem not_catenaryCurve_of_ne_scale {lam_x lam_y x₀ c : ℝ}
    (hx : 0 < lam_x) (hy : 0 < lam_y) (hne : lam_x ≠ lam_y) :
    ¬ ∃ lam x_min y_min : ℝ, 0 < lam ∧
      ∀ x, lam_y * Real.cosh ((x - x₀) / lam_x) + c = catenaryCurve lam x_min y_min x := by
  rintro ⟨lam, x_min, y_min, hlam, heq⟩
  let f : ℝ → ℝ := fun t ↦ lam_y * Real.cosh ((t - x₀) / lam_x) + c
  have hf_eq : f = catenaryCurve lam x_min y_min := funext heq
  have hdf : deriv f = fun t ↦ (lam_y / lam_x) * Real.sinh ((t - x₀) / lam_x) :=
    funext fun t ↦ (hasDerivAt_weighted_cosh lam_x lam_y x₀ c t).deriv
  have hd2f : ∀ t, deriv (deriv f) t = (lam_y / lam_x ^ 2) * Real.cosh ((t - x₀) / lam_x) := by
    intro t
    rw [hdf]
    exact (hasDerivAt_weighted_sinh lam_x lam_y x₀ t).deriv
  have hode : ∀ t, deriv (deriv f) t = (1 / lam) * Real.sqrt (1 + (deriv f t) ^ 2) := by
    intro t
    rw [hf_eq]
    exact second_deriv_catenaryCurve hlam t
  have hinv_lam : lam_y / lam_x ^ 2 = 1 / lam := by
    have h0 := (hd2f x₀).symm.trans (hode x₀)
    have hdf0 : deriv f x₀ = 0 := by
      rw [hdf]
      simp
    simp only [sub_self, zero_div, Real.cosh_zero, mul_one, hdf0, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_one] at h0
    exact h0
  have h1 := (hd2f (x₀ + lam_x)).symm.trans (hode (x₀ + lam_x))
  have harg : (x₀ + lam_x - x₀) / lam_x = 1 := by
    have : x₀ + lam_x - x₀ = lam_x := by ring
    rw [this, div_self hx.ne']
  have hdf1 : deriv f (x₀ + lam_x) = (lam_y / lam_x) * Real.sinh 1 := by
    rw [hdf]
    dsimp only
    rw [harg]
  rw [harg, hdf1, ← hinv_lam] at h1
  have hcoeff_pos : 0 < lam_y / lam_x ^ 2 := div_pos hy (sq_pos_of_pos hx)
  have hcosh1 : Real.cosh 1 = Real.sqrt (1 + ((lam_y / lam_x) * Real.sinh 1) ^ 2) :=
    mul_left_cancel₀ hcoeff_pos.ne' h1
  have hsq : Real.cosh 1 ^ 2 = 1 + (lam_y / lam_x) ^ 2 * Real.sinh 1 ^ 2 := by
    have h1sq : Real.cosh 1 ^ 2 = (Real.sqrt (1 + ((lam_y / lam_x) * Real.sinh 1) ^ 2)) ^ 2 :=
      congrArg (· ^ 2) hcosh1
    rw [Real.sq_sqrt (by positivity)] at h1sq
    linarith [show ((lam_y / lam_x) * Real.sinh 1) ^ 2 =
      (lam_y / lam_x) ^ 2 * Real.sinh 1 ^ 2 by ring]
  have hsinh_sq : Real.sinh 1 ^ 2 = (lam_y / lam_x) ^ 2 * Real.sinh 1 ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq 1]
  have hsinh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hratio_sq : (lam_y / lam_x) ^ 2 = 1 := by
    have hmul : (lam_y / lam_x) ^ 2 * Real.sinh 1 ^ 2 = 1 * Real.sinh 1 ^ 2 := by linarith
    exact mul_right_cancel₀ (sq_pos_of_pos hsinh_pos).ne' hmul
  have hratio_pos : 0 < lam_y / lam_x := div_pos hy hx
  have hratio_one : lam_y / lam_x = 1 := by nlinarith
  exact hne ((div_eq_one_iff_eq hx.ne').mp hratio_one).symm

/-- The curve $y = \cosh(2x)$ is not a catenary curve for any positive shape parameter $\lambda$
and vertex $(x_{\min}, y_{\min})$. -/
theorem cosh_two_mul_not_catenaryCurve :
    ¬ ∃ lam x_min y_min : ℝ, 0 < lam ∧
      ∀ x, Real.cosh (2 * x) = catenaryCurve lam x_min y_min x := by
  rintro ⟨lam, x_min, y_min, hlam, heq⟩
  refine not_catenaryCurve_of_ne_scale (lam_x := 1 / 2) (lam_y := 1) (x₀ := 0) (c := 0)
    (by norm_num) one_pos (by norm_num) ⟨lam, x_min, y_min, hlam, fun x ↦ ?_⟩
  have harg : (x - 0) / (1 / 2 : ℝ) = 2 * x := by ring
  rw [one_mul, add_zero, harg]
  exact heq x

/-- A weighted inverted catenary arch $y(x) = -\lambda_y \cosh((x - x_0)/\lambda_x) + c$ with
positive scales $\lambda_x \ne \lambda_y$ (such as the St. Louis Gateway Arch) is not an inverted
catenary arch. -/
theorem not_neg_catenaryCurve_of_ne_scale {lam_x lam_y x₀ c : ℝ}
    (hx : 0 < lam_x) (hy : 0 < lam_y) (hne : lam_x ≠ lam_y) :
    ¬ ∃ lam x_min y_min : ℝ, 0 < lam ∧
      ∀ x, -(lam_y * Real.cosh ((x - x₀) / lam_x)) + c = -catenaryCurve lam x_min y_min x := by
  rintro ⟨lam, x_min, y_min, hlam, heq⟩
  refine not_catenaryCurve_of_ne_scale (x₀ := x₀) (c := -c) hx hy hne
    ⟨lam, x_min, y_min, hlam, fun x ↦ ?_⟩
  linarith [heq x]

/-- Mirror-image differential equation for an inverted catenary arch
$y_{\mathrm{arch}}(t) = -\mathrm{catenaryCurve}(\lambda, x_{\min}, y_{\min}, t)$ when
$\lambda > 0$: $y_{\mathrm{arch}}''(x) = -\lambda^{-1}\sqrt{1 + y_{\mathrm{arch}}'(x)^2}$. -/
theorem second_deriv_neg_catenaryCurve {lam x_min y_min : ℝ} (hlam : 0 < lam) (x : ℝ) :
    deriv (deriv (fun t ↦ -catenaryCurve lam x_min y_min t)) x =
      -(1 / lam) * Real.sqrt (1 + (deriv (fun t ↦ -catenaryCurve lam x_min y_min t) x) ^ 2) := by
  have hd : deriv (fun t ↦ -catenaryCurve lam x_min y_min t) =
      fun t ↦ -deriv (catenaryCurve lam x_min y_min) t := by
    ext t
    exact ((hasDerivAt_catenaryCurve hlam.ne' t).neg).deriv.trans
      (by rw [deriv_catenaryCurve hlam.ne'])
  have hd2 : deriv (deriv (fun t ↦ -catenaryCurve lam x_min y_min t)) x =
      -deriv (deriv (catenaryCurve lam x_min y_min)) x := by
    rw [hd]
    have hfun : deriv (catenaryCurve lam x_min y_min) = fun t ↦ Real.sinh ((t - x_min) / lam) :=
      funext (deriv_catenaryCurve hlam.ne')
    have hlin : HasDerivAt (fun t ↦ (t - x_min) / lam) (1 / lam) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x_min).div_const lam
    have hsinh := (Real.hasDerivAt_sinh ((x - x_min) / lam)).comp x hlin
    rw [hfun]
    exact hsinh.neg.deriv.trans (congrArg Neg.neg hsinh.deriv).symm
  rw [hd2, second_deriv_catenaryCurve hlam x, hd]
  simp only [neg_sq]
  ring

end Papers.arxiv_2302_09054
