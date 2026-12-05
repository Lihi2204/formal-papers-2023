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

public import Papers.arxiv_2302_09054.NewtonConvex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Inelastic Hanging Cable with Endpoints at Equal Height

Formalizes the classical catenary derivation, endpoint parameter determination, existence and
uniqueness of the shape parameter, monotone Newton convergence from above, and taut-cable
asymptotics for a uniform inelastic cable suspended between two supports at equal height.

## Main declarations

- `Papers.arxiv_2302_09054.force_balance_tan`, `Papers.arxiv_2302_09054.tension_ge_min`, and
  `Papers.arxiv_2302_09054.force_balance_tan_of_mem_Ico`: tangent slope and minimum-tension
  lower bound from horizontal and vertical static force balance.
- `Papers.arxiv_2302_09054.catenary_ode_of_arcLength_integral`: differentiation of the
  arc-length slope equation to obtain the second-order catenary ODE.
- `Papers.arxiv_2302_09054.catenaryCurve`: explicit hyperbolic-cosine catenary profile
  $y(x) = \lambda \cosh((x - x_{\min})/\lambda) - \lambda + y_{\min}$.
- `Papers.arxiv_2302_09054.eq_catenaryCurve_of_ode`: uniqueness of the catenary profile
  solving the second-order catenary ODE with horizontal tangent at $(x_{\min}, y_{\min})$.
- `Papers.arxiv_2302_09054.symmetric_catenary_params`: characterization of $(x_{\min}, y_{\min})$
  for symmetric endpoints $(A, H)$ and $(B, H)$.
- `Papers.arxiv_2302_09054.catenaryCurve_arcLength`,
  `Papers.arxiv_2302_09054.catenaryCurve_satisfies_arcLength_integral`, and
  `Papers.arxiv_2302_09054.symmetric_arcLength_eq_iff`: exact arc length of a catenary segment,
  verification of the arc-length slope integral equation, and reduction to
  $\sinh((B - A)/(2\lambda)) = L/(2\lambda)$.
- `Papers.arxiv_2302_09054.xiResidual`, `Papers.arxiv_2302_09054.existsUnique_pos_xiResidual`,
  `Papers.arxiv_2302_09054.existsUnique_pos_symmetric_lambda`, and
  `Papers.arxiv_2302_09054.tendsto_newtonIter_xiResidual`: existence, uniqueness, upper bound,
  and strictly decreasing Newton convergence for the dimensionless shape equation
  $\sinh \xi - \frac{L}{B - A} \xi = 0$.
- `Papers.arxiv_2302_09054.existsUnique_symmetric_catenary` and
  `Papers.arxiv_2302_09054.symmetric_catenary_witness`: existence, uniqueness, and concrete
  non-vacuity witness of $(\lambda, x_{\min}, y_{\min})$ for a sagging symmetric cable.
- `Papers.arxiv_2302_09054.tendsto_symmetric_xi_and_lambda_as_length_tendsto_span`: asymptotic
  behavior $\xi \to 0^+$, $\lambda \to +\infty$, and $T_{\min} = \rho g \lambda \to +\infty$
  as $L \to (B - A)^+$.

## Source correspondence

- `hanging_chains.tex`, Section 2 (,
  lines 110--370), including eqs. (1)--(13), Proposition 1,
  and Figures 2 and 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09054

open Filter Topology

/-! ### Static force balance and second-order catenary ODE -/

/-- Horizontal and vertical force balance $T \cos \alpha = T_{\min}$ and
$T \sin \alpha = \rho g \Delta s$ with $T_{\min} > 0$ implies
$\tan \alpha = \rho g \Delta s / T_{\min}$. -/
theorem force_balance_tan {T α T_min ρ g Δs : ℝ}
    (hhori : T * Real.cos α = T_min)
    (hverti : T * Real.sin α = ρ * g * Δs)
    (hT_min : 0 < T_min) :
    Real.tan α = ρ * g * Δs / T_min := by
  have hT : T ≠ 0 := by
    intro hT0
    rw [hT0, zero_mul] at hhori
    linarith
  rw [Real.tan_eq_sin_div_cos, ← hverti, ← hhori, mul_div_mul_left _ _ hT]

/-- Under horizontal force balance $T \cos \alpha = T_{\min}$ with $T_{\min} > 0$ and
$\alpha \in [0, \pi / 2)$, the tension satisfies $T_{\min} \le T$, with equality if and only if
$\alpha = 0$. -/
theorem tension_ge_min {T α T_min : ℝ}
    (hhori : T * Real.cos α = T_min)
    (hT_min : 0 < T_min)
    (hα : α ∈ Set.Ico 0 (Real.pi / 2)) :
    T_min ≤ T ∧ (T = T_min ↔ α = 0) := by
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hT_pos : 0 < T := pos_of_mul_pos_left (hhori.symm ▸ hT_min) hcos_pos.le
  refine ⟨by nlinarith [Real.cos_le_one α], ?_⟩
  rw [← Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hα.1, Real.pi_pos])
    (by linarith [hα.2, Real.pi_pos])]
  exact ⟨fun hEq ↦ mul_left_cancel₀ hT_pos.ne' (by linarith),
    fun hcos1 ↦ by rw [hcos1, mul_one] at hhori; exact hhori⟩

/-- Force-balance lower bound on tension and tangent slope when the inclination angle satisfies
$\alpha \in [0, \pi / 2)$. -/
theorem force_balance_tan_of_mem_Ico {T α T_min ρ g Δs : ℝ}
    (hhori : T * Real.cos α = T_min)
    (hverti : T * Real.sin α = ρ * g * Δs)
    (hT_min : 0 < T_min)
    (hα : α ∈ Set.Ico 0 (Real.pi / 2)) :
    T_min ≤ T ∧ Real.tan α = ρ * g * Δs / T_min :=
  ⟨(tension_ge_min hhori hT_min hα).1, force_balance_tan hhori hverti hT_min⟩

/-- Differentiating the arc-length slope relation
$y'(x) = \frac{\rho g}{T_{\min}} \int_{x_{\min}}^x \sqrt{1 + y'(u)^2}\,du$ yields the
second-order catenary differential equation
$y''(x) = \frac{1}{\lambda} \sqrt{1 + y'(x)^2}$ with $\lambda = T_{\min} / (\rho g)$. -/
theorem catenary_ode_of_arcLength_integral {y : ℝ → ℝ} {T_min ρ g x_min : ℝ}
    (hy' : Continuous (deriv y))
    (hT_min : 0 < T_min) (hρ : 0 < ρ) (hg : 0 < g)
    (hint_eq : ∀ x, deriv y x =
      (ρ * g / T_min) * ∫ u in x_min..x, Real.sqrt (1 + (deriv y u) ^ 2)) :
    ∀ x, deriv (deriv y) x = (1 / (T_min / (ρ * g))) * Real.sqrt (1 + (deriv y x) ^ 2) := by
  intro x
  let integrand : ℝ → ℝ := fun u ↦ Real.sqrt (1 + (deriv y u) ^ 2)
  have hcont_int : Continuous integrand :=
    (continuous_const.add (hy'.pow 2)).sqrt
  have hint_deriv : HasDerivAt (fun t ↦ ∫ u in x_min..t, integrand u) (integrand x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont_int.intervalIntegrable x_min x)
      (hcont_int.stronglyMeasurableAtFilter _ _)
      hcont_int.continuousAt
  have hscaled : HasDerivAt
      (fun t ↦ (ρ * g / T_min) * ∫ u in x_min..t, integrand u)
      ((ρ * g / T_min) * integrand x) x :=
    hint_deriv.const_mul (ρ * g / T_min)
  have hfun : deriv y = fun t ↦ (ρ * g / T_min) * ∫ u in x_min..t, integrand u :=
    funext hint_eq
  have hderiv_eq : deriv (deriv y) x = (ρ * g / T_min) * integrand x := by
    rw [hfun, hscaled.deriv]
  have hcoeff : ρ * g / T_min = 1 / (T_min / (ρ * g)) := by
    have hT0 : T_min ≠ 0 := hT_min.ne'
    have hρg0 : ρ * g ≠ 0 := (mul_pos hρ hg).ne'
    field_simp [hT0, hρg0]
  rw [hderiv_eq, hcoeff]

/-! ### Explicit catenary curve and uniqueness from the second-order ODE -/

/-- The explicit hyperbolic-cosine catenary profile
$y(x) = \lambda \cosh((x - x_{\min}) / \lambda) - \lambda + y_{\min}$. -/
@[expose] public noncomputable def catenaryCurve (lam x_min y_min x : ℝ) : ℝ :=
  lam * Real.cosh ((x - x_min) / lam) - lam + y_min

/-- Unfolding lemma for `catenaryCurve`. -/
theorem catenaryCurve_def (lam x_min y_min x : ℝ) :
    catenaryCurve lam x_min y_min x =
      lam * Real.cosh ((x - x_min) / lam) - lam + y_min :=
  rfl

/-- At $x = x_{\min}$, the catenary curve passes through $y_{\min}$. -/
@[simp]
theorem catenaryCurve_at_min (lam x_min y_min : ℝ) :
    catenaryCurve lam x_min y_min x_min = y_min := by
  simp [catenaryCurve]

/-- Normalized form $(y(x) - y_{\min}) / \lambda = \cosh((x - x_{\min}) / \lambda) - 1$
for $\lambda \ne 0$. -/
theorem catenaryCurve_normalized_eq {lam x_min y_min x : ℝ} (hlam : lam ≠ 0) :
    (catenaryCurve lam x_min y_min x - y_min) / lam =
      Real.cosh ((x - x_min) / lam) - 1 := by
  simp only [catenaryCurve]
  field_simp [hlam]
  ring

/-- Derivative of `catenaryCurve` at any point $x$ when $\lambda \ne 0$. -/
theorem hasDerivAt_catenaryCurve {lam x_min y_min : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    HasDerivAt (catenaryCurve lam x_min y_min) (Real.sinh ((x - x_min) / lam)) x := by
  have hlin : HasDerivAt (fun t ↦ (t - x_min) / lam) (1 / lam) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x_min).div_const lam
  have hcosh := (Real.hasDerivAt_cosh ((x - x_min) / lam)).comp x hlin
  have hmul := ((hcosh.const_mul lam).sub_const lam).add_const y_min
  have hval : lam * (Real.sinh ((x - x_min) / lam) * (1 / lam)) =
      Real.sinh ((x - x_min) / lam) := by
    field_simp [hlam]
  rw [hval] at hmul
  exact hmul

/-- First derivative formula $y'(x) = \sinh((x - x_{\min}) / \lambda)$ for $\lambda \ne 0$. -/
theorem deriv_catenaryCurve {lam x_min y_min : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    deriv (catenaryCurve lam x_min y_min) x = Real.sinh ((x - x_min) / lam) :=
  (hasDerivAt_catenaryCurve hlam x).deriv

/-- The catenary curve has horizontal tangent at $x = x_{\min}$. -/
@[simp]
theorem deriv_catenaryCurve_at_min (lam x_min y_min : ℝ) :
    deriv (catenaryCurve lam x_min y_min) x_min = 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    have hconst : catenaryCurve 0 x_min y_min = fun _ ↦ y_min := by
      ext x
      simp [catenaryCurve]
    rw [hconst]
    simp
  · simp [deriv_catenaryCurve hlam]

private lemma sqrt_one_add_sinh_sq (u : ℝ) :
    Real.sqrt (1 + (Real.sinh u) ^ 2) = Real.cosh u := by
  have hsq : 1 + (Real.sinh u) ^ 2 = (Real.cosh u) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq u]
  rw [hsq, Real.sqrt_sq (Real.cosh_pos u).le]

/-- Second derivative of `catenaryCurve` when $\lambda > 0$:
$y''(x) = \frac{1}{\lambda}\sqrt{1 + y'(x)^2}$. -/
theorem second_deriv_catenaryCurve {lam x_min y_min : ℝ} (hlam : 0 < lam) (x : ℝ) :
    deriv (deriv (catenaryCurve lam x_min y_min)) x =
      (1 / lam) * Real.sqrt (1 + (deriv (catenaryCurve lam x_min y_min) x) ^ 2) := by
  have hfun : deriv (catenaryCurve lam x_min y_min) =
      fun t ↦ Real.sinh ((t - x_min) / lam) :=
    funext (deriv_catenaryCurve hlam.ne')
  have hlin : HasDerivAt (fun t ↦ (t - x_min) / lam) (1 / lam) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x_min).div_const lam
  have hsinh := (Real.hasDerivAt_sinh ((x - x_min) / lam)).comp x hlin
  have hderiv_sinh : deriv (fun t ↦ Real.sinh ((t - x_min) / lam)) x =
      Real.cosh ((x - x_min) / lam) * (1 / lam) :=
    hsinh.deriv
  rw [hfun, hderiv_sinh, sqrt_one_add_sinh_sq]
  ring

/-- Uniqueness of the catenary solution: any twice-differentiable function
$y : \mathbb{R} \to \mathbb{R}$ satisfying $y''(x) = \lambda^{-1}\sqrt{1 + y'(x)^2}$ with
$y(x_{\min}) = y_{\min}$ and $y'(x_{\min}) = 0$ coincides everywhere with
`catenaryCurve lam x_min y_min`. -/
theorem eq_catenaryCurve_of_ode {lam x_min y_min : ℝ} {y : ℝ → ℝ}
    (hlam : 0 < lam)
    (hy : Differentiable ℝ y)
    (hy' : Differentiable ℝ (deriv y))
    (hy0 : y x_min = y_min)
    (hdy0 : deriv y x_min = 0)
    (hode : ∀ x, deriv (deriv y) x = (1 / lam) * Real.sqrt (1 + (deriv y x) ^ 2)) :
    ∀ x, y x = catenaryCurve lam x_min y_min x := by
  let g : ℝ → ℝ := fun x ↦ Real.arsinh (deriv y x) - (x - x_min) / lam
  have hg_deriv : ∀ x, HasDerivAt g 0 x := by
    intro x
    have harsinh : HasDerivAt (fun t ↦ Real.arsinh (deriv y t))
        ((Real.sqrt (1 + (deriv y x) ^ 2))⁻¹ • deriv (deriv y) x) x :=
      (hy' x).hasDerivAt.arsinh
    have hlin : HasDerivAt (fun t ↦ (t - x_min) / lam) (1 / lam) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x_min).div_const lam
    have hsub := harsinh.fun_sub hlin
    have hpos : 0 < 1 + (deriv y x) ^ 2 := by positivity
    have hsqrt_ne : Real.sqrt (1 + (deriv y x) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hval : (Real.sqrt (1 + (deriv y x) ^ 2))⁻¹ • deriv (deriv y) x - 1 / lam = 0 := by
      rw [smul_eq_mul, hode x]
      field_simp [hsqrt_ne, hlam.ne']
      ring
    rwa [hval] at hsub
  have hg_diff : Differentiable ℝ g := fun x ↦ (hg_deriv x).differentiableAt
  have hg_zero : ∀ x, deriv g x = 0 := fun x ↦ (hg_deriv x).deriv
  have hdy_eq : ∀ x, deriv y x = Real.sinh ((x - x_min) / lam) := by
    intro x
    have hgx : g x = g x_min := is_const_of_deriv_eq_zero hg_diff hg_zero x x_min
    have hgx_min : g x_min = 0 := by
      simp [g, hdy0]
    have harsinh_eq : Real.arsinh (deriv y x) = (x - x_min) / lam := by
      dsimp [g] at hgx
      linarith
    calc deriv y x = Real.sinh (Real.arsinh (deriv y x)) := (Real.sinh_arsinh _).symm
      _ = Real.sinh ((x - x_min) / lam) := by rw [harsinh_eq]
  let h : ℝ → ℝ := fun x ↦ y x - catenaryCurve lam x_min y_min x
  have hh_deriv : ∀ x, HasDerivAt h 0 x := by
    intro x
    have hcat := hasDerivAt_catenaryCurve (lam := lam) (x_min := x_min) (y_min := y_min)
      hlam.ne' x
    have hsub := (hy x).hasDerivAt.fun_sub hcat
    rw [hdy_eq x, sub_self] at hsub
    exact hsub
  have hh_diff : Differentiable ℝ h := fun x ↦ (hh_deriv x).differentiableAt
  have hh_zero : ∀ x, deriv h x = 0 := fun x ↦ (hh_deriv x).deriv
  intro x
  have hhx : h x = h x_min := is_const_of_deriv_eq_zero hh_diff hh_zero x x_min
  have hhx_min : h x_min = 0 := by
    simp [h, hy0]
  dsimp [h] at hhx
  linarith

/-! ### Symmetric boundary conditions and arc-length equation -/

/-- For endpoints $(A, H)$ and $(B, H)$ at equal height with $A < B$ and $\lambda > 0$,
the catenary passes through both endpoints if and only if $x_{\min} = (A + B) / 2$ and
$y_{\min} = H - \lambda \cosh((B - A) / (2\lambda)) + \lambda$. -/
theorem symmetric_catenary_params {A B H lam x_min y_min : ℝ}
    (hAB : A < B) (hlam : 0 < lam) :
    (catenaryCurve lam x_min y_min A = H ∧ catenaryCurve lam x_min y_min B = H) ↔
      (x_min = (A + B) / 2 ∧
        y_min = H - lam * Real.cosh ((B - A) / (2 * lam)) + lam) := by
  constructor
  · rintro ⟨hA, hB⟩
    have hcosh_eq : Real.cosh ((A - x_min) / lam) = Real.cosh ((B - x_min) / lam) := by
      simp only [catenaryCurve] at hA hB
      have hmul : lam * Real.cosh ((A - x_min) / lam) = lam * Real.cosh ((B - x_min) / lam) := by
        linarith
      exact mul_left_cancel₀ hlam.ne' hmul
    have habs : |(A - x_min) / lam| = |(B - x_min) / lam| := by
      apply le_antisymm
      · exact Real.cosh_le_cosh.mp hcosh_eq.le
      · exact Real.cosh_le_cosh.mp hcosh_eq.ge
    have hx_min : x_min = (A + B) / 2 := by
      rcases abs_eq_abs.mp habs with hsame | hopp
      · exfalso
        have : A - x_min = B - x_min := (div_left_inj₀ hlam.ne').mp hsame
        linarith
      · have hneg : (A - x_min) / lam = (-(B - x_min)) / lam := by
          rw [neg_div]
          exact hopp
        have : A - x_min = -(B - x_min) := (div_left_inj₀ hlam.ne').mp hneg
        linarith
    refine ⟨hx_min, ?_⟩
    simp only [catenaryCurve, hx_min] at hB
    have harg : (B - (A + B) / 2) / lam = (B - A) / (2 * lam) := by ring
    rw [harg] at hB
    linarith
  · rintro ⟨rfl, rfl⟩
    have hargB : (B - (A + B) / 2) / lam = (B - A) / (2 * lam) := by ring
    have hargA : (A - (A + B) / 2) / lam = -((B - A) / (2 * lam)) := by ring
    refine ⟨?_, ?_⟩
    · simp only [catenaryCurve, hargA, Real.cosh_neg]
      ring
    · simp only [catenaryCurve, hargB]
      ring

/-- Exact signed arc length of the catenary curve from $A$ to $B$ for $\lambda > 0$. -/
theorem catenaryCurve_arcLength {A B lam x_min y_min : ℝ} (hlam : 0 < lam) :
    ∫ x in A..B, Real.sqrt (1 + (deriv (catenaryCurve lam x_min y_min) x) ^ 2) =
      lam * (Real.sinh ((B - x_min) / lam) - Real.sinh ((A - x_min) / lam)) := by
  have hint_eq : (fun x ↦ Real.sqrt (1 + (deriv (catenaryCurve lam x_min y_min) x) ^ 2)) =
      fun x ↦ Real.cosh ((x - x_min) / lam) := by
    ext x
    rw [deriv_catenaryCurve hlam.ne', sqrt_one_add_sinh_sq]
  rw [hint_eq]
  have hprim : ∀ x ∈ Set.uIcc A B,
      HasDerivAt (fun t ↦ lam * Real.sinh ((t - x_min) / lam))
        (Real.cosh ((x - x_min) / lam)) x := by
    intro x _
    have hlin : HasDerivAt (fun t ↦ (t - x_min) / lam) (1 / lam) x := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x_min).div_const lam
    have hsinh := ((Real.hasDerivAt_sinh ((x - x_min) / lam)).comp x hlin).const_mul lam
    have hval : lam * (Real.cosh ((x - x_min) / lam) * (1 / lam)) =
        Real.cosh ((x - x_min) / lam) := by
      field_simp [hlam.ne']
    rwa [hval] at hsinh
  have hcont : Continuous (fun x ↦ Real.cosh ((x - x_min) / lam)) :=
    Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const lam)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable A B)]
  ring

/-- The explicit catenary profile with $\lambda = T_{\min} / (\rho g)$ satisfies the
arc-length slope integral equation
$y'(x) = \frac{\rho g}{T_{\min}} \int_{x_{\min}}^x \sqrt{1 + y'(u)^2}\,du$ for all $x$. -/
theorem catenaryCurve_satisfies_arcLength_integral {T_min ρ g : ℝ}
    (hT_min : 0 < T_min) (hρ : 0 < ρ) (hg : 0 < g) (x_min y_min : ℝ) :
    ∀ x, deriv (catenaryCurve (T_min / (ρ * g)) x_min y_min) x =
      (ρ * g / T_min) *
        ∫ u in x_min..x,
          Real.sqrt (1 + (deriv (catenaryCurve (T_min / (ρ * g)) x_min y_min) u) ^ 2) := by
  intro x
  have hlam : 0 < T_min / (ρ * g) := by positivity
  rw [catenaryCurve_arcLength hlam, deriv_catenaryCurve hlam.ne']
  simp only [sub_self, zero_div, Real.sinh_zero, sub_zero]
  have hmul : (ρ * g / T_min) * (T_min / (ρ * g)) = 1 := by
    have hT0 : T_min ≠ 0 := hT_min.ne'
    have hρg0 : ρ * g ≠ 0 := (mul_pos hρ hg).ne'
    field_simp [hT0, hρg0]
  rw [← mul_assoc, hmul, one_mul]

/-- Dimensionless transcendental residual $\sinh \xi - \frac{L}{B - A} \xi$ for the symmetric
catenary shape parameter $\xi = (B - A) / (2\lambda)$. -/
@[expose] public noncomputable def xiResidual (A B L xi : ℝ) : ℝ :=
  Real.sinh xi - (L / (B - A)) * xi

/-- Unfolding lemma for `xiResidual`. -/
theorem xiResidual_def (A B L xi : ℝ) :
    xiResidual A B L xi = Real.sinh xi - (L / (B - A)) * xi :=
  rfl

/-- Evaluation lemma for `xiResidual`. -/
@[simp]
theorem xiResidual_apply (A B L xi : ℝ) :
    xiResidual A B L xi = Real.sinh xi - (L / (B - A)) * xi :=
  rfl

/-- For symmetric endpoints $(A, H)$ and $(B, H)$ with $\lambda > 0$, the signed arc-length
constraint equals $L$ if and only if $\sinh((B - A)/(2\lambda)) = L/(2\lambda)$. -/
theorem symmetric_arcLength_eq_iff {A B L lam y_min : ℝ} (hlam : 0 < lam) :
    (∫ x in A..B, Real.sqrt (1 + (deriv (catenaryCurve lam ((A + B) / 2) y_min) x) ^ 2) = L) ↔
      Real.sinh ((B - A) / (2 * lam)) = L / (2 * lam) := by
  rw [catenaryCurve_arcLength hlam]
  have hargB : (B - (A + B) / 2) / lam = (B - A) / (2 * lam) := by ring
  have hargA : (A - (A + B) / 2) / lam = -((B - A) / (2 * lam)) := by ring
  rw [hargB, hargA, Real.sinh_neg]
  have hsimp : lam * (Real.sinh ((B - A) / (2 * lam)) - -Real.sinh ((B - A) / (2 * lam))) =
      Real.sinh ((B - A) / (2 * lam)) * (2 * lam) := by ring
  rw [hsimp]
  have h2lam : 2 * lam ≠ 0 := by linarith
  exact (eq_div_iff h2lam).symm

/-- Equivalence between the symmetric arc-length constraint and the dimensionless equation
$\xi\text{-residual} = 0$ under $\xi = (B - A) / (2\lambda)$. -/
theorem symmetric_arcLength_eq_xiResidual_iff {A B L lam y_min : ℝ}
    (hAB : A < B) (hlam : 0 < lam) :
    (∫ x in A..B, Real.sqrt (1 + (deriv (catenaryCurve lam ((A + B) / 2) y_min) x) ^ 2) = L) ↔
      xiResidual A B L ((B - A) / (2 * lam)) = 0 := by
  rw [symmetric_arcLength_eq_iff hlam, xiResidual_apply, sub_eq_zero]
  have hBA : B - A ≠ 0 := (sub_pos.mpr hAB).ne'
  have hprod : (L / (B - A)) * ((B - A) / (2 * lam)) = L / (2 * lam) := by
    field_simp [hBA, hlam.ne']
  rw [hprod]

/-! ### Existence, uniqueness, and Newton convergence for the shape parameter -/

private lemma pos_of_zero_of_deriv_pos {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t > 0, 0 < f' t) :
    ∀ x > 0, 0 < f x := by
  intro x hx
  have hcont : ContinuousOn f (Set.Icc 0 x) :=
    fun t _ ↦ (hf t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx hcont (fun t _ ↦ hf t)
  rw [hf0, sub_zero, sub_zero] at hslope
  have h1 : f x = f' c * x := (div_eq_iff hx.ne').mp hslope.symm
  rw [h1]
  exact mul_pos (hf' c hc.1) hx

/-- Cubic Taylor lower bound $\xi + \xi^3 / 6 < \sinh \xi$ for all $\xi > 0$. -/
theorem sinh_gt_add_cube_div_six {xi : ℝ} (hxi : 0 < xi) :
    xi + xi ^ 3 / 6 < Real.sinh xi := by
  let f₃ : ℝ → ℝ := fun t ↦ Real.cosh t - 1
  let f₂ : ℝ → ℝ := fun t ↦ Real.sinh t - t
  let f₁ : ℝ → ℝ := fun t ↦ Real.cosh t - 1 - t ^ 2 / 2
  let f₀ : ℝ → ℝ := fun t ↦ Real.sinh t - t - t ^ 3 / 6
  have hf₃ : ∀ t, HasDerivAt f₃ (Real.sinh t) t := fun t ↦
    (Real.hasDerivAt_cosh t).sub_const 1
  have hf₃_pos : ∀ t > 0, 0 < f₃ t :=
    pos_of_zero_of_deriv_pos (by simp [f₃]) hf₃ (fun t ht ↦ Real.sinh_pos_iff.mpr ht)
  have hf₂ : ∀ t, HasDerivAt f₂ (f₃ t) t := fun t ↦
    (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id t)
  have hf₂_pos : ∀ t > 0, 0 < f₂ t :=
    pos_of_zero_of_deriv_pos (by simp [f₂]) hf₂ hf₃_pos
  have hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
    have hsub := ((Real.hasDerivAt_cosh t).sub_const 1).fun_sub hsq
    simpa [f₁, f₂, sub_sub] using hsub
  have hf₁_pos : ∀ t > 0, 0 < f₁ t :=
    pos_of_zero_of_deriv_pos (by simp [f₁]) hf₁ hf₂_pos
  have hf₀ : ∀ t, HasDerivAt f₀ (f₁ t) t := by
    intro t
    have hcube : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (3 * t ^ 2 / 6) t :=
        (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      have hring : 3 * t ^ 2 / 6 = t ^ 2 / 2 := by ring
      rwa [hring] at h3
    have hsub := ((Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id t)).fun_sub hcube
    simpa [f₀, f₁, sub_sub] using hsub
  have hf₀_pos := pos_of_zero_of_deriv_pos (by simp [f₀]) hf₀ hf₁_pos xi hxi
  dsimp [f₀] at hf₀_pos
  linarith

private lemma hasDerivAt_xiResidual (A B L t : ℝ) :
    HasDerivAt (xiResidual A B L) (Real.cosh t - L / (B - A)) t := by
  have hlin : HasDerivAt (fun s ↦ (L / (B - A)) * s) (L / (B - A)) t := by
    simpa using (hasDerivAt_id t).const_mul (L / (B - A))
  exact (Real.hasDerivAt_sinh t).fun_sub hlin

private lemma deriv_xiResidual (A B L t : ℝ) :
    deriv (xiResidual A B L) t = Real.cosh t - L / (B - A) :=
  (hasDerivAt_xiResidual A B L t).deriv

private lemma hasDerivAt_deriv_xiResidual (A B L t : ℝ) :
    HasDerivAt (deriv (xiResidual A B L)) (Real.sinh t) t := by
  have hfun : deriv (xiResidual A B L) = fun s ↦ Real.cosh s - L / (B - A) :=
    funext (deriv_xiResidual A B L)
  rw [hfun]
  exact (Real.hasDerivAt_cosh t).sub_const (L / (B - A))

private lemma deriv_xiResidual_strictMonoOn (A B L : ℝ) :
    StrictMonoOn (deriv (xiResidual A B L)) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [deriv_xiResidual, deriv_xiResidual]
  have habs : |x| < |y| := by
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact hxy
  linarith [Real.cosh_lt_cosh.mpr habs]

/-- For $A < B$ and $B - A < L$, any $\xi \ge \sqrt{6 L / (B - A)}$ satisfies
$\sinh \xi - \frac{L}{B - A}\xi > 0$. -/
theorem xiResidual_pos_of_ge_sqrt {A B L xi : ℝ}
    (hAB : A < B) (hL : B - A < L) (hxi : Real.sqrt (6 * L / (B - A)) ≤ xi) :
    0 < xiResidual A B L xi := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have hL_pos : 0 < L := hBA.trans hL
  have hrad_pos : 0 < 6 * L / (B - A) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (6 * L / (B - A)) := Real.sqrt_pos.mpr hrad_pos
  have hxi_pos : 0 < xi := hsqrt_pos.trans_le hxi
  have hsq : 6 * L / (B - A) ≤ xi ^ 2 := by
    calc 6 * L / (B - A) = (Real.sqrt (6 * L / (B - A))) ^ 2 :=
          (Real.sq_sqrt hrad_pos.le).symm
      _ ≤ xi ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hsqrt_pos, abs_of_pos hxi_pos]; exact hxi)
  have hcube : (L / (B - A)) * xi ≤ xi ^ 3 / 6 := by
    have hmul : (6 * L / (B - A)) * xi ≤ xi ^ 2 * xi :=
      mul_le_mul_of_nonneg_right hsq hxi_pos.le
    linarith [show (6 * L / (B - A)) * xi = 6 * ((L / (B - A)) * xi) by ring,
      show xi ^ 2 * xi = xi ^ 3 by ring]
  have hsinh := sinh_gt_add_cube_div_six hxi_pos
  rw [xiResidual_apply]
  linarith

/-- Any positive root of `xiResidual A B L` is strictly bounded above by $\sqrt{6 L / (B - A)}$. -/
theorem pos_xiResidual_root_lt_sqrt {A B L xi : ℝ}
    (hAB : A < B) (hL : B - A < L) (hroot : xiResidual A B L xi = 0) :
    xi < Real.sqrt (6 * L / (B - A)) := by
  by_contra hge
  push Not at hge
  linarith [xiResidual_pos_of_ge_sqrt hAB hL hge]

/-- Existence and uniqueness of a positive root of $\sinh \xi - \frac{L}{B - A}\xi = 0$
whenever $A < B$ and $B - A < L$. -/
theorem existsUnique_pos_xiResidual {A B L : ℝ}
    (hAB : A < B) (hL : B - A < L) :
    ∃! xi, 0 < xi ∧ xiResidual A B L xi = 0 := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have hL_pos : 0 < L := hBA.trans hL
  have hm_gt_one : 1 < L / (B - A) := (one_lt_div hBA).mpr hL
  let x₀ : ℝ := Real.sqrt (6 * L / (B - A))
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (by positivity)
  have hx₀_val : 0 < xiResidual A B L x₀ := xiResidual_pos_of_ge_sqrt hAB hL le_rfl
  have hf0 : xiResidual A B L 0 = 0 := by simp [xiResidual]
  have hf'0_val : Real.cosh 0 - L / (B - A) < 0 := by
    rw [Real.cosh_zero]
    linarith
  have hslope := (hasDerivAt_xiResidual A B L 0).tendsto_slope_zero
  simp only [zero_add, hf0, sub_zero] at hslope
  have hev_neg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • xiResidual A B L t < 0 :=
    hslope.eventually (Iio_mem_nhds hf'0_val)
  have hev_pos_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Set.Ioo 0 x₀ ∧ t⁻¹ • xiResidual A B L t < 0 := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 x₀ := Ioo_mem_nhdsGT hx₀_pos
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • xiResidual A B L t < 0 :=
      nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht) hev_neg
    exact h1.and h2
  obtain ⟨δ, hδ_mem, hδ_slope⟩ := hev_pos_nhds.exists
  have hδ_neg : xiResidual A B L δ < 0 := by
    rw [smul_eq_mul, inv_mul_lt_iff₀ hδ_mem.1, mul_zero] at hδ_slope
    exact hδ_slope
  have hcont : ContinuousOn (xiResidual A B L) (Set.Icc δ x₀) :=
    fun t _ ↦ (hasDerivAt_xiResidual A B L t).continuousAt.continuousWithinAt
  obtain ⟨xi, hxi_mem, hxi_eq⟩ := intermediate_value_Icc hδ_mem.2.le hcont
    ⟨hδ_neg.le, hx₀_val.le⟩
  refine ⟨xi, ⟨hδ_mem.1.trans_le hxi_mem.1, hxi_eq⟩, ?_⟩
  intro y ⟨hy_pos, hy_eq⟩
  by_contra hne
  have hstrict : ∀ {u v : ℝ}, 0 < u → u < v →
      xiResidual A B L u = 0 → xiResidual A B L v = 0 → False := by
    intro u v hu huv hfu hfv
    have hcont_u : ContinuousOn (xiResidual A B L) (Set.Icc 0 u) :=
      fun t _ ↦ (hasDerivAt_xiResidual A B L t).continuousAt.continuousWithinAt
    have hcont_v : ContinuousOn (xiResidual A B L) (Set.Icc u v) :=
      fun t _ ↦ (hasDerivAt_xiResidual A B L t).continuousAt.continuousWithinAt
    have hderiv_all : ∀ t, HasDerivAt (xiResidual A B L) (deriv (xiResidual A B L) t) t :=
      fun t ↦ (hasDerivAt_xiResidual A B L t).differentiableAt.hasDerivAt
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope (xiResidual A B L)
      (deriv (xiResidual A B L)) hu hcont_u (fun t _ ↦ hderiv_all t)
    obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope (xiResidual A B L)
      (deriv (xiResidual A B L)) huv hcont_v (fun t _ ↦ hderiv_all t)
    rw [hfu, hf0, sub_zero, zero_div] at hs₁
    rw [hfv, hfu, sub_self, zero_div] at hs₂
    have hc₁c₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
    have hmono := deriv_xiResidual_strictMonoOn A B L hc₁.1.le (hc₁.1.le.trans hc₁c₂.le) hc₁c₂
    linarith
  rcases lt_or_gt_of_ne hne with hy_lt | hy_gt
  · exact hstrict hy_pos hy_lt hy_eq hxi_eq
  · exact hstrict (hδ_mem.1.trans_le hxi_mem.1) hy_gt hxi_eq hy_eq

/-- Existence and uniqueness of a positive shape parameter $\lambda > 0$ satisfying
$\sinh((B - A) / (2\lambda)) = L / (2\lambda)$ for $A < B$ and $B - A < L$. -/
theorem existsUnique_pos_symmetric_lambda {A B L : ℝ}
    (hAB : A < B) (hL : B - A < L) :
    ∃! lam, 0 < lam ∧ Real.sinh ((B - A) / (2 * lam)) = L / (2 * lam) := by
  have hBA_pos : 0 < B - A := sub_pos.mpr hAB
  obtain ⟨xi_star, ⟨hxi_pos, hxi_eq⟩, hxi_uniq⟩ := existsUnique_pos_xiResidual hAB hL
  let lam_star : ℝ := (B - A) / (2 * xi_star)
  have hlam_pos : 0 < lam_star := by positivity
  have hinv : (B - A) / (2 * lam_star) = xi_star := by
    dsimp [lam_star]
    field_simp [hBA_pos.ne', hxi_pos.ne']
  have hlam_eq : Real.sinh ((B - A) / (2 * lam_star)) = L / (2 * lam_star) := by
    rw [hinv]
    rw [xiResidual_apply, sub_eq_zero] at hxi_eq
    have hprod : (L / (B - A)) * ((B - A) / (2 * lam_star)) = L / (2 * lam_star) := by
      field_simp [hBA_pos.ne', hlam_pos.ne']
    rw [← hprod, hinv]
    exact hxi_eq
  refine ⟨lam_star, ⟨hlam_pos, hlam_eq⟩, ?_⟩
  intro lam ⟨hlam, hleq⟩
  let xi : ℝ := (B - A) / (2 * lam)
  have hxi_p : 0 < xi := by positivity
  have hxi_e : xiResidual A B L xi = 0 := by
    rw [xiResidual_apply, sub_eq_zero]
    have hprod : (L / (B - A)) * xi = L / (2 * lam) := by
      dsimp [xi]
      field_simp [hBA_pos.ne', hlam.ne']
    rw [hprod]
    exact hleq
  have heq_xi : xi = xi_star := hxi_uniq xi ⟨hxi_p, hxi_e⟩
  calc lam = (B - A) / (2 * xi) := by
        dsimp [xi]
        field_simp [hBA_pos.ne', hlam.ne']
    _ = lam_star := by rw [heq_xi]

/-- Monotone Newton convergence for $\sinh \xi - \frac{L}{B - A} \xi = 0$: starting from
$\xi_0 = \sqrt{6 L / (B - A)}$, the Newton iterates decrease strictly and converge to the
unique positive root $\xi^*$. -/
theorem tendsto_newtonIter_xiResidual {A B L xi_star : ℝ}
    (hAB : A < B) (hL : B - A < L)
    (hxi_pos : 0 < xi_star) (hxi_root : xiResidual A B L xi_star = 0) :
    StrictAnti (newtonIter (xiResidual A B L) (Real.sqrt (6 * L / (B - A)))) ∧
      Tendsto (newtonIter (xiResidual A B L) (Real.sqrt (6 * L / (B - A))))
        atTop (𝓝 xi_star) := by
  let f := xiResidual A B L
  let x₀ := Real.sqrt (6 * L / (B - A))
  have hlt : xi_star < x₀ := pos_xiResidual_root_lt_sqrt hAB hL hxi_root
  have hf_diff : DifferentiableOn ℝ f (Set.Icc xi_star x₀) :=
    fun t _ ↦ (hasDerivAt_xiResidual A B L t).differentiableAt.differentiableWithinAt
  have hf'_diff : DifferentiableOn ℝ (deriv f) (Set.Icc xi_star x₀) :=
    fun t _ ↦ (hasDerivAt_deriv_xiResidual A B L t).differentiableAt.differentiableWithinAt
  have hcont0 : ContinuousOn f (Set.Icc 0 xi_star) :=
    fun t _ ↦ (hasDerivAt_xiResidual A B L t).continuousAt.continuousWithinAt
  have hderiv_all : ∀ t, HasDerivAt f (deriv f t) t :=
    fun t ↦ (hasDerivAt_xiResidual A B L t).differentiableAt.hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hxi_pos hcont0
    (fun t _ ↦ hderiv_all t)
  have hfr : f xi_star = 0 := hxi_root
  have hf0 : f 0 = 0 := by simp [f]
  rw [hfr, hf0, sub_self, zero_div] at hslope
  have hf'_pos : ∀ t ∈ Set.Ioc xi_star x₀, 0 < deriv f t := by
    intro t ht
    have hct : c < t := hc.2.trans ht.1
    have hmono := deriv_xiResidual_strictMonoOn A B L hc.1.le (hc.1.le.trans hct.le) hct
    linarith
  have hf''_pos : ∀ t ∈ Set.Ioo xi_star x₀, 0 < deriv (deriv f) t := by
    intro t ht
    rw [(hasDerivAt_deriv_xiResidual A B L t).deriv]
    exact Real.sinh_pos_iff.mpr (hxi_pos.trans ht.1)
  have hconv := tendsto_newtonIter_of_convex_right hlt hxi_root hf_diff hf'_diff hf'_pos hf''_pos
  exact ⟨hconv.1, hconv.2.2⟩

/-! ### Complete symmetric catenary determination and taut-cable asymptotics -/

/-- For $A < B$, $B - A < L$, and support height $H$, there exists a unique parameter triple
$(\lambda, x_{\min}, y_{\min})$ with $\lambda > 0$ whose catenary curve passes through $(A, H)$
and $(B, H)$ and has arc length $L$ over $[A, B]$. -/
theorem existsUnique_symmetric_catenary {A B H L : ℝ}
    (hAB : A < B) (hL : B - A < L) :
    ∃! p : ℝ × ℝ × ℝ,
      0 < p.1 ∧
      catenaryCurve p.1 p.2.1 p.2.2 A = H ∧
      catenaryCurve p.1 p.2.1 p.2.2 B = H ∧
      ∫ x in A..B, Real.sqrt (1 + (deriv (catenaryCurve p.1 p.2.1 p.2.2) x) ^ 2) = L := by
  obtain ⟨lam_star, ⟨hlam_pos, hlam_eq⟩, hlam_uniq⟩ := existsUnique_pos_symmetric_lambda hAB hL
  let x_star : ℝ := (A + B) / 2
  let y_star : ℝ := H - lam_star * Real.cosh ((B - A) / (2 * lam_star)) + lam_star
  have hends : catenaryCurve lam_star x_star y_star A = H ∧
      catenaryCurve lam_star x_star y_star B = H :=
    (symmetric_catenary_params hAB hlam_pos).mpr ⟨rfl, rfl⟩
  have harc : ∫ x in A..B,
      Real.sqrt (1 + (deriv (catenaryCurve lam_star x_star y_star) x) ^ 2) = L :=
    (symmetric_arcLength_eq_iff hlam_pos).mpr hlam_eq
  refine ⟨(lam_star, x_star, y_star), ⟨hlam_pos, hends.1, hends.2, harc⟩, ?_⟩
  rintro ⟨lam, x_min, y_min⟩ ⟨hlam, hA, hB, hlen⟩
  obtain ⟨hx_eq, hy_eq⟩ := (symmetric_catenary_params hAB hlam).mp ⟨hA, hB⟩
  rw [hx_eq] at hlen
  have hlam_s : Real.sinh ((B - A) / (2 * lam)) = L / (2 * lam) :=
    (symmetric_arcLength_eq_iff hlam).mp hlen
  have hlam_id : lam = lam_star := hlam_uniq lam ⟨hlam, hlam_s⟩
  have hy_star_eq : y_min = y_star := by
    dsimp [y_star]
    rw [← hlam_id]
    exact hy_eq
  exact Prod.ext hlam_id (Prod.ext hx_eq hy_star_eq)

/-- Concrete non-vacuity witness for `existsUnique_symmetric_catenary` with endpoints $(0, 1)$
and $(2, 1)$ and cable length $3$. -/
theorem symmetric_catenary_witness :
    ∃! p : ℝ × ℝ × ℝ,
      0 < p.1 ∧
      catenaryCurve p.1 p.2.1 p.2.2 0 = 1 ∧
      catenaryCurve p.1 p.2.1 p.2.2 2 = 1 ∧
      ∫ x in (0 : ℝ)..2, Real.sqrt (1 + (deriv (catenaryCurve p.1 p.2.1 p.2.2) x) ^ 2) = 3 :=
  existsUnique_symmetric_catenary (by norm_num) (by norm_num)

/-- Taut-cable asymptotics as $L \to (B - A)^+$: for any family of positive roots $\xi(L)$ of
$\sinh \xi - \frac{L}{B - A}\xi = 0$, as $L$ approaches the span $B - A$ from above,
$\xi(L) \to 0^+$, the shape parameter $\lambda(L) = (B - A) / (2 \xi(L)) \to +\infty$, and
the minimum tension $T_{\min}(L) = \rho g \lambda(L) \to +\infty$ for $\rho, g > 0$. -/
theorem tendsto_symmetric_xi_and_lambda_as_length_tendsto_span {A B ρ g : ℝ} {xi : ℝ → ℝ}
    (hAB : A < B) (hρ : 0 < ρ) (hg : 0 < g)
    (hxi : ∀ L, B - A < L → 0 < xi L ∧ xiResidual A B L (xi L) = 0) :
    Tendsto xi (𝓝[>] (B - A)) (𝓝[>] 0) ∧
      Tendsto (fun L ↦ (B - A) / (2 * xi L)) (𝓝[>] (B - A)) atTop ∧
      Tendsto (fun L ↦ ρ * g * ((B - A) / (2 * xi L))) (𝓝[>] (B - A)) atTop := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have hxi_tendsto : Tendsto xi (𝓝[>] (B - A)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within xi ?_ ?_
    · rw [Metric.tendsto_nhds]
      intro ε hε
      let L₁ : ℝ := (B - A) * (Real.sinh ε / ε)
      have hsinh_gt : ε < Real.sinh ε := by
        by_contra hle
        push Not at hle
        linarith [Real.sinh_le_self_iff.mp hle]
      have hratio_gt : 1 < Real.sinh ε / ε := (one_lt_div hε).mpr hsinh_gt
      have hL₁_gt : B - A < L₁ := by
        dsimp [L₁]
        nlinarith
      filter_upwards [Ioo_mem_nhdsGT hL₁_gt] with L hL
      obtain ⟨hxiL_pos, hxiL_root⟩ := hxi L hL.1
      have hL_ratio : L / (B - A) < Real.sinh ε / ε := by
        rw [div_lt_iff₀ hBA, mul_comm]
        exact hL.2
      have hres_ε : 0 < xiResidual A B L ε := by
        rw [xiResidual_apply]
        have hmul : (L / (B - A)) * ε < Real.sinh ε := (lt_div_iff₀ hε).mp hL_ratio
        linarith
      have hderiv_all : ∀ t, HasDerivAt (xiResidual A B L) (deriv (xiResidual A B L) t) t :=
        fun t ↦ (hasDerivAt_xiResidual A B L t).differentiableAt.hasDerivAt
      have hxiL_lt_ε : xi L < ε := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · linarith
        · have hcont : ContinuousOn (xiResidual A B L) (Set.Icc ε (xi L)) :=
            fun t _ ↦ (hasDerivAt_xiResidual A B L t).continuousAt.continuousWithinAt
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (xiResidual A B L)
            (deriv (xiResidual A B L)) hlt hcont (fun t _ ↦ hderiv_all t)
          have hne : xi L - ε ≠ 0 := (sub_pos.mpr hlt).ne'
          have h1 : xiResidual A B L (xi L) - xiResidual A B L ε =
              deriv (xiResidual A B L) c * (xi L - ε) := by
            field_simp [hne] at hslope
            linarith
          have hcont0 : ContinuousOn (xiResidual A B L) (Set.Icc 0 ε) :=
            fun t _ ↦ (hasDerivAt_xiResidual A B L t).continuousAt.continuousWithinAt
          obtain ⟨d, hd, hslope0⟩ := exists_hasDerivAt_eq_slope (xiResidual A B L)
            (deriv (xiResidual A B L)) hε hcont0 (fun t _ ↦ hderiv_all t)
          have hf0 : xiResidual A B L 0 = 0 := by simp [xiResidual]
          rw [hf0, sub_zero, sub_zero] at hslope0
          have hdd : 0 < deriv (xiResidual A B L) d := by
            have hpos_div : 0 < xiResidual A B L ε / ε := div_pos hres_ε hε
            linarith
          have hdc : 0 < deriv (xiResidual A B L) c := by
            have hdc_lt : d < c := hd.2.trans hc.1
            have hmono := deriv_xiResidual_strictMonoOn A B L
              hd.1.le (hd.1.le.trans hdc_lt.le) hdc_lt
            linarith
          have hpos_prod : 0 < deriv (xiResidual A B L) c * (xi L - ε) :=
            mul_pos hdc (sub_pos.mpr hlt)
          linarith
      rw [Real.dist_eq, sub_zero, abs_of_pos hxiL_pos]
      exact hxiL_lt_ε
    · filter_upwards [self_mem_nhdsWithin] with L hL
      exact (hxi L hL).1
  have h2xi_tendsto : Tendsto (fun L ↦ 2 * xi L) (𝓝[>] (B - A)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_nhdsWithin_iff.mp hxi_tendsto).1.const_mul (2 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with L hL
      exact mul_pos two_pos (hxi L hL).1
  have hinv_tendsto : Tendsto (fun L ↦ (2 * xi L)⁻¹) (𝓝[>] (B - A)) atTop :=
    tendsto_inv_nhdsGT_zero.comp h2xi_tendsto
  have hlam_tendsto : Tendsto (fun L ↦ (B - A) / (2 * xi L)) (𝓝[>] (B - A)) atTop := by
    simpa [div_eq_mul_inv] using hinv_tendsto.const_mul_atTop hBA
  have hT_tendsto : Tendsto (fun L ↦ ρ * g * ((B - A) / (2 * xi L))) (𝓝[>] (B - A)) atTop :=
    hlam_tendsto.const_mul_atTop (mul_pos hρ hg)
  exact ⟨hxi_tendsto, hlam_tendsto, hT_tendsto⟩

end Papers.arxiv_2302_09054
