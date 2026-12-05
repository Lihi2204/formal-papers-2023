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

public import Papers.arxiv_2302_09054.ElasticCatenary
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Continuum Equilibrium ODEs and Uniqueness for the Elastic Catenary

Formalizes Sections 4.4--4.5 of Christoph Börgers, *Hanging cables and spider threads*
(`arXiv:2302.09054v1`), solving the continuum equilibrium differential equations of the elastic
catenary for $(dx/ds, dy/ds)$ and establishing global uniqueness of the parametrization
`(elasticX, elasticY)` from both the integrated first-order system and the second-order
continuum equilibrium ODEs.

## Main declarations

- `Papers.arxiv_2302_09054.elastic_stretch_sub_one_eq`: algebraic stretch identities expressing
  $R - 1$ and $(1 - 1 / R)^{-1}$ in terms of $\sqrt{\mu^2 + ((\gamma / L)(s - s_{\min}))^2}$.
- `Papers.arxiv_2302_09054.elastic_deriv_eq_of_integrated_ode`: explicit formulas for $dx/ds$
  and $dy/ds$ solved from the integrated horizontal and vertical equilibrium equations with
  $\lambda = \mu L / \gamma$.
- `Papers.arxiv_2302_09054.eq_elasticX_elasticY_of_integrated_ode`: uniqueness of
  `(elasticX, elasticY)` as the solution of the integrated continuum equilibrium system.
- `Papers.arxiv_2302_09054.eq_elasticX_elasticY_of_second_order_ode`: uniqueness of
  `(elasticX, elasticY)` starting from the second-order continuum equilibrium ODEs and lowest-point
  conditions at $s = s_{\min}$.
- `Papers.arxiv_2302_09054.elasticX_elasticY_satisfies_second_order_ode` and
  `Papers.arxiv_2302_09054.elastic_ode_witness`: verification that `(elasticX, elasticY)`
  satisfies all hypotheses of `eq_elasticX_elasticY_of_second_order_ode`, together with a concrete
  non-vacuity witness at $(\gamma, \lambda, L, s_{\min}, x_{\min}, y_{\min}) = (1, 2, 3, 0, 0, 0)$.

## Source correspondence

- `hanging_chains.tex`, Sections 4.4--4.5
  (, ,
  , , , ,
  , lines 858--957).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09054

/-! ### Solving the integrated continuum equilibrium equations -/

/-- Algebraic stretch-factor identity along the elastic catenary ODE: if
$R = \sqrt{(dx/ds)^2 + (dy/ds)^2} > 1$, $dx (1 - 1 / R) = \mu$, and
$dy (1 - 1 / R) = (\gamma / L)(s - s_{\min})$, then
$R - 1 = \sqrt{\mu^2 + ((\gamma / L)(s - s_{\min}))^2}$ and
$(1 - 1 / R)^{-1} = 1 + (\sqrt{\mu^2 + ((\gamma / L)(s - s_{\min}))^2})^{-1}$. -/
theorem elastic_stretch_sub_one_eq {dx dy μ γ L s s_min : ℝ}
    (hR : 1 < Real.sqrt (dx ^ 2 + dy ^ 2))
    (hdx : dx * (1 - 1 / Real.sqrt (dx ^ 2 + dy ^ 2)) = μ)
    (hdy : dy * (1 - 1 / Real.sqrt (dx ^ 2 + dy ^ 2)) = (γ / L) * (s - s_min)) :
    Real.sqrt (dx ^ 2 + dy ^ 2) - 1 = Real.sqrt (μ ^ 2 + ((γ / L) * (s - s_min)) ^ 2) ∧
      (1 - 1 / Real.sqrt (dx ^ 2 + dy ^ 2))⁻¹ =
        1 + (Real.sqrt (μ ^ 2 + ((γ / L) * (s - s_min)) ^ 2))⁻¹ := by
  set R : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hR_pos : 0 < R := by linarith
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hR1_nonneg : 0 ≤ R - 1 := by linarith
  have hR1_ne : R - 1 ≠ 0 := by linarith
  have hR_sq : R ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : μ ^ 2 + ((γ / L) * (s - s_min)) ^ 2 = (R - 1) ^ 2 := by
    rw [← hdx, ← hdy]
    calc
      (dx * (1 - 1 / R)) ^ 2 + (dy * (1 - 1 / R)) ^ 2
        = (dx ^ 2 + dy ^ 2) * (1 - 1 / R) ^ 2 := by ring
      _ = R ^ 2 * (1 - 1 / R) ^ 2 := by rw [hR_sq]
      _ = (R - 1) ^ 2 := by
        field_simp [hR_ne]
  have hsub : R - 1 = Real.sqrt (μ ^ 2 + ((γ / L) * (s - s_min)) ^ 2) := by
    rw [hsq, Real.sqrt_sq hR1_nonneg]
  refine ⟨hsub, ?_⟩
  rw [← hsub]
  field_simp [hR_ne, hR1_ne]
  ring

/-- Explicit formulas for $dx/ds$ and $dy/ds$ solved from the integrated continuum equilibrium
equations with $\lambda = \mu L / \gamma$. -/
theorem elastic_deriv_eq_of_integrated_ode {dx dy μ γ L s s_min : ℝ}
    (hR : 1 < Real.sqrt (dx ^ 2 + dy ^ 2))
    (hdx : dx * (1 - 1 / Real.sqrt (dx ^ 2 + dy ^ 2)) = μ)
    (hdy : dy * (1 - 1 / Real.sqrt (dx ^ 2 + dy ^ 2)) = (γ / L) * (s - s_min))
    (hμ : 0 < μ) (hγ : 0 < γ) (hL : 0 < L) :
    let lam : ℝ := μ * L / γ
    dx = γ * (lam / L) + 1 / Real.sqrt (1 + ((s - s_min) / lam) ^ 2) ∧
      dy = (γ * (lam / L) + 1 / Real.sqrt (1 + ((s - s_min) / lam) ^ 2)) *
        ((s - s_min) / lam) := by
  intro lam
  set R : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hR_pos : 0 < R := by linarith
  have h1R_ne : 1 - 1 / R ≠ 0 := by
    have hlt : 1 / R < 1 := (div_lt_one hR_pos).mpr hR
    linarith
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    positivity
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hinv := (elastic_stretch_sub_one_eq hR hdx hdy).2
  have hrad_eq : μ ^ 2 + ((γ / L) * (s - s_min)) ^ 2 =
      μ ^ 2 * (1 + ((s - s_min) / lam) ^ 2) := by
    dsimp [lam]
    field_simp [hμ_ne, hγ_ne, hL_ne]
  have hsqrt_eq : Real.sqrt (μ ^ 2 + ((γ / L) * (s - s_min)) ^ 2) =
      μ * Real.sqrt (1 + ((s - s_min) / lam) ^ 2) := by
    rw [hrad_eq, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]
  have hdx_val : dx = γ * (lam / L) + 1 / Real.sqrt (1 + ((s - s_min) / lam) ^ 2) := by
    have h1 : dx = μ * (1 - 1 / R)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact eq_div_of_mul_eq h1R_ne hdx
    rw [h1, hinv, hsqrt_eq]
    have hsqrt_ne : Real.sqrt (1 + ((s - s_min) / lam) ^ 2) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by positivity)
    dsimp [lam]
    field_simp [hμ_ne, hγ_ne, hL_ne, hsqrt_ne]
  have hdy_val : dy = dx * ((s - s_min) / lam) := by
    apply mul_right_cancel₀ h1R_ne
    calc
      dy * (1 - 1 / R) = (γ / L) * (s - s_min) := hdy
      _ = μ * ((s - s_min) / lam) := by
        dsimp [lam]
        field_simp [hμ_ne, hγ_ne, hL_ne]
      _ = (dx * (1 - 1 / R)) * ((s - s_min) / lam) := by rw [hdx]
      _ = (dx * ((s - s_min) / lam)) * (1 - 1 / R) := by ring
  exact ⟨hdx_val, by rw [hdy_val, hdx_val]⟩

/-! ### Global uniqueness from the integrated and second-order ODEs -/

/-- Uniqueness of the elastic catenary parametrization `(elasticX, elasticY)` as the solution of
the integrated continuum equilibrium system with initial condition
$(x(s_{\min}), y(s_{\min})) = (x_{\min}, y_{\min})$. -/
theorem eq_elasticX_elasticY_of_integrated_ode
    {x y : ℝ → ℝ} {μ γ L s_min x_min y_min : ℝ}
    (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hμ : 0 < μ) (hγ : 0 < γ) (hL : 0 < L)
    (hx_min : x s_min = x_min) (hy_min : y s_min = y_min)
    (hR : ∀ s, 1 < Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2))
    (hdx : ∀ s, deriv x s * (1 - 1 / Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2)) = μ)
    (hdy : ∀ s, deriv y s * (1 - 1 / Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2)) =
      (γ / L) * (s - s_min)) :
    let lam : ℝ := μ * L / γ
    ∀ s, x s = elasticX γ lam L s_min x_min s ∧ y s = elasticY γ lam L s_min y_min s := by
  intro lam
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    positivity
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hderiv_eq : ∀ s,
      deriv x s = γ * (lam / L) + 1 / Real.sqrt (1 + ((s - s_min) / lam) ^ 2) ∧
        deriv y s = (γ * (lam / L) + 1 / Real.sqrt (1 + ((s - s_min) / lam) ^ 2)) *
          ((s - s_min) / lam) :=
    fun s ↦ elastic_deriv_eq_of_integrated_ode (hR s) (hdx s) (hdy s) hμ hγ hL
  let gx : ℝ → ℝ := fun s ↦ x s - elasticX γ lam L s_min x_min s
  have hgx_deriv : ∀ s, HasDerivAt gx 0 s := by
    intro s
    have hsub := (hx s).hasDerivAt.fun_sub
      (hasDerivAt_elasticX (γ := γ) (lam := lam) (L := L) (s_min := s_min)
        (x_min := x_min) (s := s) hlam_ne)
    rw [(hderiv_eq s).1, sub_self] at hsub
    exact hsub
  have hgx_diff : Differentiable ℝ gx := fun s ↦ (hgx_deriv s).differentiableAt
  have hgx_zero : ∀ s, deriv gx s = 0 := fun s ↦ (hgx_deriv s).deriv
  let gy : ℝ → ℝ := fun s ↦ y s - elasticY γ lam L s_min y_min s
  have hgy_deriv : ∀ s, HasDerivAt gy 0 s := by
    intro s
    have hsub := (hy s).hasDerivAt.fun_sub
      (hasDerivAt_elasticY (γ := γ) (lam := lam) (L := L) (s_min := s_min)
        (y_min := y_min) (s := s) hlam_ne)
    rw [(hderiv_eq s).2, sub_self] at hsub
    exact hsub
  have hgy_diff : Differentiable ℝ gy := fun s ↦ (hgy_deriv s).differentiableAt
  have hgy_zero : ∀ s, deriv gy s = 0 := fun s ↦ (hgy_deriv s).deriv
  intro s
  have hgx_const : gx s = gx s_min := is_const_of_deriv_eq_zero hgx_diff hgx_zero s s_min
  have hgx_min : gx s_min = 0 := by
    simp [gx, hx_min]
  have hgy_const : gy s = gy s_min := is_const_of_deriv_eq_zero hgy_diff hgy_zero s s_min
  have hgy_min : gy s_min = 0 := by
    simp [gy, hy_min]
  exact ⟨sub_eq_zero.mp (hgx_const.trans hgx_min), sub_eq_zero.mp (hgy_const.trans hgy_min)⟩

/-- Uniqueness of the elastic catenary parametrization `(elasticX, elasticY)` starting from the
second-order continuum equilibrium ODEs, lowest-point slope condition $dy/ds(s_{\min}) = 0$,
and positive horizontal slope $dx/ds(s_{\min}) > 0$. -/
theorem eq_elasticX_elasticY_of_second_order_ode
    {x y : ℝ → ℝ} {γ L s_min x_min y_min : ℝ}
    (hx : Differentiable ℝ x) (hy : Differentiable ℝ y) :
    let Fx : ℝ → ℝ :=
      fun s ↦ deriv x s * (1 - 1 / Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2))
    let Fy : ℝ → ℝ :=
      fun s ↦ deriv y s * (1 - 1 / Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2))
    Differentiable ℝ Fx →
    Differentiable ℝ Fy →
    0 < γ → 0 < L →
    x s_min = x_min → y s_min = y_min →
    deriv y s_min = 0 → 0 < deriv x s_min →
    (∀ s, 1 < Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2)) →
    (∀ s, deriv Fx s = 0) →
    (∀ s, deriv Fy s = γ / L) →
    let lam : ℝ := Fx s_min * L / γ
    0 < lam ∧
      ∀ s, x s = elasticX γ lam L s_min x_min s ∧ y s = elasticY γ lam L s_min y_min s := by
  intro Fx Fy hFx hFy hγ hL hx_min hy_min hdy_min hdx_min hR hderiv_Fx hderiv_Fy lam
  have hR_min : 1 < Real.sqrt ((deriv x s_min) ^ 2 + (deriv y s_min) ^ 2) := hR s_min
  have hR_min_pos : 0 < Real.sqrt ((deriv x s_min) ^ 2 + (deriv y s_min) ^ 2) := by linarith
  have hstretch_pos : 0 < 1 - 1 / Real.sqrt ((deriv x s_min) ^ 2 + (deriv y s_min) ^ 2) := by
    have hlt : 1 / Real.sqrt ((deriv x s_min) ^ 2 + (deriv y s_min) ^ 2) < 1 :=
      (div_lt_one hR_min_pos).mpr hR_min
    linarith
  have hFx_min_pos : 0 < Fx s_min := mul_pos hdx_min hstretch_pos
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    positivity
  have hFx_const : ∀ s, Fx s = Fx s_min :=
    fun s ↦ is_const_of_deriv_eq_zero hFx hderiv_Fx s s_min
  let gy : ℝ → ℝ := fun s ↦ Fy s - (γ / L) * (s - s_min)
  have hgy_deriv : ∀ s, HasDerivAt gy 0 s := by
    intro s
    have hlin : HasDerivAt (fun t ↦ (γ / L) * (t - s_min)) ((γ / L) * 1) s :=
      ((hasDerivAt_id s).sub_const s_min).const_mul (γ / L)
    have hsub := (hFy s).hasDerivAt.fun_sub hlin
    rw [hderiv_Fy s, mul_one, sub_self] at hsub
    exact hsub
  have hgy_diff : Differentiable ℝ gy := fun s ↦ (hgy_deriv s).differentiableAt
  have hgy_zero : ∀ s, deriv gy s = 0 := fun s ↦ (hgy_deriv s).deriv
  have hFy_min : Fy s_min = 0 := by
    dsimp [Fy]
    rw [hdy_min, zero_mul]
  have hFy_eq : ∀ s, Fy s = (γ / L) * (s - s_min) := by
    intro s
    have hconst : gy s = gy s_min := is_const_of_deriv_eq_zero hgy_diff hgy_zero s s_min
    have hmin : gy s_min = 0 := by
      dsimp [gy]
      rw [hFy_min]
      ring
    dsimp [gy] at hconst
    linarith
  exact ⟨hlam_pos, eq_elasticX_elasticY_of_integrated_ode hx hy hFx_min_pos hγ hL
    hx_min hy_min hR hFx_const hFy_eq⟩

/-! ### Non-vacuity witness for the second-order ODE system -/

/-- Verification that `(elasticX, elasticY)` satisfies all hypotheses of
`eq_elasticX_elasticY_of_second_order_ode` for any positive parameters $\gamma, \lambda, L > 0$. -/
theorem elasticX_elasticY_satisfies_second_order_ode
    {γ lam L s_min x_min y_min : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hL : 0 < L) :
    let x : ℝ → ℝ := elasticX γ lam L s_min x_min
    let y : ℝ → ℝ := elasticY γ lam L s_min y_min
    let Fx : ℝ → ℝ :=
      fun s ↦ deriv x s * (1 - 1 / Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2))
    let Fy : ℝ → ℝ :=
      fun s ↦ deriv y s * (1 - 1 / Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2))
    Differentiable ℝ x ∧ Differentiable ℝ y ∧
      Differentiable ℝ Fx ∧ Differentiable ℝ Fy ∧
      0 < γ ∧ 0 < L ∧
      x s_min = x_min ∧ y s_min = y_min ∧
      deriv y s_min = 0 ∧ 0 < deriv x s_min ∧
      (∀ s, 1 < Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2)) ∧
      (∀ s, deriv Fx s = 0) ∧
      (∀ s, deriv Fy s = γ / L) := by
  intro x y Fx Fy
  have hlam_ne : lam ≠ 0 := hlam.ne'
  refine ⟨fun s ↦ (hasDerivAt_elasticX hlam_ne (s := s)).differentiableAt,
    fun s ↦ (hasDerivAt_elasticY hlam_ne (s := s)).differentiableAt,
    fun s ↦ (hasDerivAt_elastic_hori_ode hγ hlam hL (s := s)).differentiableAt,
    fun s ↦ (hasDerivAt_elastic_verti_ode hγ hlam hL (s := s)).differentiableAt,
    hγ, hL, elasticX_at_sMin γ lam L s_min x_min, elasticY_at_sMin γ lam L s_min y_min,
    deriv_elasticY_at_sMin hlam_ne, ?_,
    fun _ ↦ elasticStretch_gt_one hγ hlam hL,
    fun _ ↦ deriv_elastic_hori_ode hγ hlam hL,
    fun _ ↦ deriv_elastic_verti_ode hγ hlam hL⟩
  dsimp [x]
  rw [deriv_elasticX hlam_ne]
  have hsqrt_pos : 0 < Real.sqrt (1 + ((s_min - s_min) / lam) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Concrete non-vacuity witness showing that `x := elasticX 1 2 3 0 0` and
`y := elasticY 1 2 3 0 0` satisfy all hypotheses of `eq_elasticX_elasticY_of_second_order_ode`
with $\gamma = 1$, $L = 3$, $s_{\min} = 0$, $x_{\min} = 0$, and $y_{\min} = 0$. -/
theorem elastic_ode_witness :
    ∃ (x y : ℝ → ℝ) (γ L s_min x_min y_min : ℝ),
      let Fx : ℝ → ℝ :=
        fun s ↦ deriv x s * (1 - 1 / Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2))
      let Fy : ℝ → ℝ :=
        fun s ↦ deriv y s * (1 - 1 / Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2))
      Differentiable ℝ x ∧ Differentiable ℝ y ∧
        Differentiable ℝ Fx ∧ Differentiable ℝ Fy ∧
        0 < γ ∧ 0 < L ∧
        x s_min = x_min ∧ y s_min = y_min ∧
        deriv y s_min = 0 ∧ 0 < deriv x s_min ∧
        (∀ s, 1 < Real.sqrt ((deriv x s) ^ 2 + (deriv y s) ^ 2)) ∧
        (∀ s, deriv Fx s = 0) ∧
        (∀ s, deriv Fy s = γ / L) :=
  ⟨elasticX 1 2 3 0 0, elasticY 1 2 3 0 0, 1, 3, 0, 0, 0,
    elasticX_elasticY_satisfies_second_order_ode (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2302_09054
