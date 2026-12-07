module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2301_01041.JetVessiot

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Electrostatic Potential Bridge and Thomas–Fermi Impasse Geometry

This module formalizes under standard Lean axioms the electrostatic potential change of
variables $V(x) = u(x)/x$ linking the Thomas–Fermi equation to the radial $n = 3/2$ Lane–Emden
equation, together with the semi-linear jet-bundle impasse geometry at $x = 0$ developed in
Sections 1 and 4.1 of Seiler and Seiss (`arXiv:2301.01041v2`).

## Main declarations

- **Electrostatic potential bridge**:
  `Papers.arxiv_2301_01041.deriv_deriv_div_self_add_two_div_mul_deriv`,
  `Papers.arxiv_2301_01041.thomasFermi_eq_iff_laneEmden_three_halves`.
- **Semi-linear Thomas–Fermi formulation and impasse geometry**:
  `Papers.arxiv_2301_01041.thomasFermiG`,
  `Papers.arxiv_2301_01041.thomasFermiF`,
  `Papers.arxiv_2301_01041.thomasFermiFieldY`,
  `Papers.arxiv_2301_01041.thomasFermiRescaledY`,
  `Papers.arxiv_2301_01041.thomasFermiRescaledJacobian`,
  `Papers.arxiv_2301_01041.mem_implicitLocus2_thomasFermi_zero_iff`,
  `Papers.arxiv_2301_01041.not_differentiableWithinAt_deriv_thomasFermi_zero`,
  `Papers.arxiv_2301_01041.not_contDiffWithinAt_two_thomasFermi_zero`,
  `Papers.arxiv_2301_01041.isImproperImpassePoint_thomasFermi`,
  `Papers.arxiv_2301_01041.not_lipschitzOnWith_thomasFermiFieldY_near_zero`,
  `Papers.arxiv_2301_01041.hasFDerivAt_thomasFermiRescaledY_zero`,
  `Papers.arxiv_2301_01041.fderiv_thomasFermiRescaledY_zero_apply`,
  `Papers.arxiv_2301_01041.thomasFermiRescaledJacobian_charpoly`.

## Source correspondence

- `main.tex` (`arXiv:2301.01041v2`), Section 1 (lines 84–96) and
  Section 4.1 (lines 809–845):
  - Potential change of variables $V(x) = u(x)/x$ and Thomas–Fermi equation `(eq:tf)`.
  - Semi-linear formulation, fiber over $x = 0$, non-$C^2$ regularity at $0$, improper impasse
    points $(0, 1, u_1)$, non-Lipschitzness of $Y$, and triple-zero Jacobian of $x \cdot Y$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix Metric Polynomial Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2301_01041

/-- Radial potential identity for $V(x) = u(x)/x$: if $u$ is differentiable on a neighborhood of
$x \neq 0$ and `deriv u` is differentiable at $x$, then $V''(x) + \frac{2}{x} V'(x) =
\frac{u''(x)}{x}$. -/
theorem deriv_deriv_div_self_add_two_div_mul_deriv {u : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hu0 : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ u t) (hu1 : DifferentiableAt ℝ (deriv u) x) :
    let V : ℝ → ℝ := fun t ↦ u t / t
    deriv (deriv V) x + (2 / x) * deriv V x = deriv (deriv u) x / x := by
  dsimp only
  have hu_ne : ∀ᶠ t in 𝓝 x, t ≠ 0 := eventually_ne_nhds hx
  have hdV_at : ∀ t, DifferentiableAt ℝ u t → t ≠ 0 →
      HasDerivAt (fun s ↦ u s / s) ((deriv u t * t - u t) / t ^ 2) t := fun t ht0 htn ↦ by
    have h1 := ht0.hasDerivAt.div (hasDerivAt_id t) htn
    refine h1.congr_deriv ?_
    simp only [id_eq, mul_one]
  have hdV_eq : deriv (fun t ↦ u t / t) =ᶠ[𝓝 x] fun t ↦ (deriv u t * t - u t) / t ^ 2 := by
    filter_upwards [hu0, hu_ne] with t ht0 htn
    exact (hdV_at t ht0 htn).deriv
  have hdV_x : deriv (fun t ↦ u t / t) x = (deriv u x * x - u x) / x ^ 2 :=
    (hdV_at x hu0.self_of_nhds hx).deriv
  have hnum_at : HasDerivAt (fun t ↦ deriv u t * t - u t)
      (deriv (deriv u) x * x) x := by
    have hmul := hu1.hasDerivAt.mul (hasDerivAt_id x)
    have hsub := hmul.sub hu0.self_of_nhds.hasDerivAt
    refine hsub.congr_deriv ?_
    simp [mul_one]
  have hd2_at : HasDerivAt (fun t ↦ (deriv u t * t - u t) / t ^ 2)
      ((deriv (deriv u) x * x * x ^ 2 - (deriv u x * x - u x) * (2 * x)) / (x ^ 2) ^ 2) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact hnum_at.div hsq (pow_ne_zero 2 hx)
  have hd2_x : deriv (deriv (fun t ↦ u t / t)) x =
      (deriv (deriv u) x * x * x ^ 2 - (deriv u x * x - u x) * (2 * x)) / (x ^ 2) ^ 2 := by
    rw [hdV_eq.deriv_eq]
    exact hd2_at.deriv
  rw [hd2_x, hdV_x]
  field_simp [hx]
  ring

/-- Equivalence between the Thomas–Fermi ODE $u''(x) = \sqrt{u(x)^3 / x}$ and the radial
$n = 3/2$ Lane–Emden equation $V''(x) + \frac{2}{x} V'(x) = V(x)^{3/2}$ for $V(x) = u(x)/x$
when $x > 0$ and $u(x) \ge 0$. -/
theorem thomasFermi_eq_iff_laneEmden_three_halves {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hu : 0 ≤ u x) (hu0 : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ u t)
    (hu1 : DifferentiableAt ℝ (deriv u) x) :
    let V : ℝ → ℝ := fun t ↦ u t / t
    deriv (deriv u) x = Real.sqrt (u x ^ 3 / x) ↔
      deriv (deriv V) x + (2 / x) * deriv V x = V x ^ (3 / 2 : ℝ) := by
  dsimp only
  rw [deriv_deriv_div_self_add_two_div_mul_deriv hx.ne' hu0 hu1]
  have hrhs : (u x / x) ^ (3 / 2 : ℝ) = Real.sqrt (u x ^ 3 / x) / x := by
    rw [Real.div_rpow hu hx.le]
    have hnum : u x ^ (3 / 2 : ℝ) = Real.sqrt (u x ^ 3) := by
      rw [show (3 / 2 : ℝ) = (3 : ℝ) * (1 / 2 : ℝ) by norm_num,
        Real.rpow_mul hu, Real.sqrt_eq_rpow]
      norm_cast
    have hden : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hnum, hden, Real.sqrt_div (pow_nonneg hu 3)]
    have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp [hx.ne', hsqx]
  rw [hrhs]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (div_left_inj₀ hx.ne').mp h⟩

/-- Leading coefficient $g(x) = \sqrt{x}$ of the Thomas–Fermi equation
$\sqrt{x}\,u'' = \sqrt{u^3}$ written in semi-linear form. -/
noncomputable def thomasFermiG (x : ℝ) : ℝ :=
  Real.sqrt x

/-- Definitional unfolding of `thomasFermiG`. -/
theorem thomasFermiG_def (x : ℝ) : thomasFermiG x = Real.sqrt x := rfl

/-- Right-hand side $f(x, u, u') = \sqrt{u^3}$ of the Thomas–Fermi equation
$\sqrt{x}\,u'' = \sqrt{u^3}$ written in semi-linear form. -/
noncomputable def thomasFermiF (ρ : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (ρ.2.1 ^ 3)

/-- Definitional unfolding of `thomasFermiF`. -/
theorem thomasFermiF_def (ρ : ℝ × ℝ × ℝ) : thomasFermiF ρ = Real.sqrt (ρ.2.1 ^ 3) := rfl

/-- Evaluation of `thomasFermiF` on coordinates `(x, u, u₁)`. -/
@[simp, grind =]
theorem thomasFermiF_mk (x u u₁ : ℝ) : thomasFermiF (x, u, u₁) = Real.sqrt (u ^ 3) := rfl

/-- Projected Vessiot vector field $Y(x, u, u') = (\sqrt{x}, \sqrt{x}\,u', \sqrt{u^3})$ on
$\mathcal{J}_1$ associated with the semi-linear Thomas–Fermi equation. -/
noncomputable def thomasFermiFieldY (ρ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  projectedFieldY thomasFermiG thomasFermiF ρ

/-- Definitional unfolding of `thomasFermiFieldY`. -/
theorem thomasFermiFieldY_def (ρ : ℝ × ℝ × ℝ) :
    thomasFermiFieldY ρ = projectedFieldY thomasFermiG thomasFermiF ρ := rfl

/-- Evaluation of `thomasFermiFieldY` on coordinates `(x, u, u₁)`. -/
@[simp, grind =]
theorem thomasFermiFieldY_mk (x u u₁ : ℝ) :
    thomasFermiFieldY (x, u, u₁) = (Real.sqrt x, Real.sqrt x * u₁, Real.sqrt (u ^ 3)) := rfl

/-- Fiber of the Thomas–Fermi equation locus $\mathcal{R}_2$ over $x = 0$: for $u \ge 0$,
a jet point $(0, u, u_1, u_2)$ lies in $\mathcal{R}_2$ if and only if $u = 0$. -/
theorem mem_implicitLocus2_thomasFermi_zero_iff {u u₁ u₂ : ℝ} (hu : 0 ≤ u) :
    (0, u, u₁, u₂) ∈ implicitLocus2 (semilinearImplicit2 thomasFermiG thomasFermiF) ↔ u = 0 := by
  rw [mem_implicitLocus2_semilinearImplicit2_iff, jetProj21_mk, thomasFermiG_def, Real.sqrt_zero,
    zero_mul, thomasFermiF_mk, eq_comm, Real.sqrt_eq_zero (pow_nonneg hu 3)]
  exact pow_eq_zero_iff (by decide : 3 ≠ 0)

private lemma not_differentiableWithinAt_of_tendsto_deriv_Ici {ε : ℝ} (hε : 0 < ε)
    {u g : ℝ → ℝ} (hu_cont : ContinuousWithinAt u (Ici 0) 0) (_hu0 : u 0 = 1)
    (hsol : ∀ x ∈ Ioo 0 ε,
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ g x ∧ deriv g x = Real.sqrt (u x ^ 3 / x)) :
    ¬ DifferentiableWithinAt ℝ g (Ici 0) 0 := by
  intro hdiff
  have hu_ge : ∀ᶠ x in 𝓝[≥] (0 : ℝ), (1 / 2 : ℝ) ≤ u x := by
    have hgt : (1 / 2 : ℝ) < u 0 := by linarith
    exact hu_cont.eventually (le_mem_nhds hgt)
  have hdu_bd : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      |(g x - g 0) / x| ≤ |derivWithin g (Ici 0) 0| + 1 := by
    have hsl : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (derivWithin g (Ici 0) 0)) := by
      have ht := hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt
      rwa [Ici_sdiff_left] at ht
    have hlt : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        |slope g 0 x - derivWithin g (Ici 0) 0| < 1 :=
      hsl.eventually (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hlt] with x hx
    have htri : |slope g 0 x| ≤ |derivWithin g (Ici 0) 0| + 1 := by
      have := abs_sub_abs_le_abs_sub (slope g 0 x) (derivWithin g (Ici 0) 0)
      linarith [this, hx]
    simpa [slope_def_field, vsub_eq_sub] using htri
  have hmem_Ioo : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  have hu_ge' : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ u x :=
    hu_ge.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.div_const 2).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦ half_pos hx)
  have hu_ge_half : ∀ᶠ x in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ u (x / 2) :=
    hhalf.eventually hu_ge'
  have hall : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (1 / 2 : ℝ) ≤ u x ∧ (1 / 2 : ℝ) ≤ u (x / 2) ∧
        |(g x - g 0) / x| ≤ |derivWithin g (Ici 0) 0| + 1 ∧ x ∈ Ioo 0 ε :=
    hu_ge'.and (hu_ge_half.and (hdu_bd.and hmem_Ioo))
  obtain ⟨δ, hδ, hδ_prop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  let M : ℝ := |derivWithin g (Ici 0) 0| + 1
  let c : ℝ := Real.sqrt (1 / 8 : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hex_x : ∃ x ∈ Ioo 0 δ, 4 * M + 1 < c / Real.sqrt x := by
    let B : ℝ := max (4 * M + 1) 1
    have hB_pos : 0 < B := lt_max_of_lt_right zero_lt_one
    let x : ℝ := min (δ / 2) (c ^ 2 / (4 * B ^ 2))
    have hx_pos : 0 < x := lt_min (half_pos hδ) (div_pos (sq_pos_of_pos hc_pos)
      (mul_pos (by norm_num) (sq_pos_of_pos hB_pos)))
    have hx_lt_δ : x < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hx_le_c : x ≤ c ^ 2 / (4 * B ^ 2) := min_le_right _ _
    have hsq_le : Real.sqrt x ≤ c / (2 * B) := by
      have hsub : x ≤ (c / (2 * B)) ^ 2 := by
        calc x ≤ c ^ 2 / (4 * B ^ 2) := hx_le_c
          _ = (c / (2 * B)) ^ 2 := by ring
      have h := Real.sqrt_le_sqrt hsub
      rwa [Real.sqrt_sq (div_nonneg hc_pos.le (by positivity))] at h
    have hinv : 2 * B ≤ c / Real.sqrt x := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hx_pos)]
      calc 2 * B * Real.sqrt x ≤ 2 * B * (c / (2 * B)) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = c := by field_simp [hB_pos.ne']
    refine ⟨x, ⟨hx_pos, hx_lt_δ⟩, ?_⟩
    have hBM : 4 * M + 1 ≤ B := le_max_left _ _
    linarith
  obtain ⟨x, hx, hbig⟩ := hex_x
  obtain ⟨_, _, hbd_x, hx_Ioo⟩ := hδ_prop hx
  have hx_half_Ioo : x / 2 ∈ Ioo 0 ε := ⟨half_pos hx.1, (half_lt_self hx.1).trans hx_Ioo.2⟩
  have hhalf_lt : x / 2 < x := half_lt_self hx.1
  have hcont_g_Icc : ContinuousOn g (Icc (x / 2) x) := fun t ht ↦
    (hsol t ⟨lt_of_lt_of_le hx_half_Ioo.1 ht.1, ht.2.trans_lt hx_Ioo.2⟩).2.1.continuousAt
      |>.continuousWithinAt
  have hdiff_g_Ioo : DifferentiableOn ℝ g (Ioo (x / 2) x) := fun t ht ↦
    (hsol t ⟨hx_half_Ioo.1.trans ht.1, ht.2.trans hx_Ioo.2⟩).2.1.differentiableWithinAt
  obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope g hhalf_lt hcont_g_Icc hdiff_g_Ioo
  have hξ_Ioo : ξ ∈ Ioo 0 ε := ⟨hx_half_Ioo.1.trans hξ.1, hξ.2.trans hx_Ioo.2⟩
  have hξ_δ : ξ ∈ Ioo 0 δ := ⟨hx_half_Ioo.1.trans hξ.1, hξ.2.trans hx.2⟩
  have hu_ξ : (1 / 2 : ℝ) ≤ u ξ := (hδ_prop hξ_δ).1
  have hdg_ξ : deriv g ξ = Real.sqrt (u ξ ^ 3 / ξ) := (hsol ξ hξ_Ioo).2.2
  have hlower : c / Real.sqrt x ≤ deriv g ξ := by
    rw [hdg_ξ, show c / Real.sqrt x = Real.sqrt ((1 / 8 : ℝ) / x) by
      rw [Real.sqrt_div (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have hu3 : (1 / 8 : ℝ) ≤ u ξ ^ 3 := by
      calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
        _ ≤ u ξ ^ 3 := pow_le_pow_left₀ (by norm_num) hu_ξ 3
    exact (div_le_div_of_nonneg_left (by norm_num) hξ_Ioo.1 hξ.2.le).trans
      (div_le_div_of_nonneg_right hu3 hξ_Ioo.1.le)
  have hdiff_eq : g x - g (x / 2) = deriv g ξ * (x / 2) := by
    have hne : x - x / 2 ≠ 0 := by linarith [hx.1]
    have h := hmv.symm
    rw [div_eq_iff hne] at h
    linarith
  have hbd_half : |(g (x / 2) - g 0) / (x / 2)| ≤ M :=
    (hδ_prop ⟨half_pos hx.1, (half_lt_self hx.1).trans hx.2⟩).2.2.1
  have hdiff_bound : |g x - g (x / 2)| ≤ 2 * M * x := by
    have hx_pos : 0 < x := hx.1
    have h1 : |g x - g 0| ≤ M * x := by
      have hmul := mul_le_mul_of_nonneg_right hbd_x hx_pos.le
      rw [← abs_of_pos hx_pos, ← abs_mul, abs_of_pos hx_pos,
        div_mul_cancel₀ _ hx_pos.ne'] at hmul
      simpa [abs_of_pos hx_pos] using hmul
    have h2 : |g (x / 2) - g 0| ≤ M * (x / 2) := by
      have hhalf_pos : 0 < x / 2 := half_pos hx_pos
      have hmul := mul_le_mul_of_nonneg_right hbd_half hhalf_pos.le
      rw [← abs_of_pos hhalf_pos, ← abs_mul, abs_of_pos hhalf_pos,
        div_mul_cancel₀ _ hhalf_pos.ne'] at hmul
      simpa [abs_of_pos hhalf_pos] using hmul
    calc |g x - g (x / 2)|
        = |(g x - g 0) - (g (x / 2) - g 0)| := by ring_nf
      _ ≤ |g x - g 0| + |g (x / 2) - g 0| := abs_sub _ _
      _ ≤ M * x + M * (x / 2) := add_le_add h1 h2
      _ ≤ 2 * M * x := by
          have hM0 : 0 ≤ M := by positivity
          linarith [mul_nonneg hM0 hx_pos.le]
  have hupper : deriv g ξ * (x / 2) ≤ 2 * M * x := by
    rw [← hdiff_eq]
    exact (le_abs_self _).trans hdiff_bound
  have hupper_div : deriv g ξ ≤ 4 * M := by nlinarith [hx.1]
  linarith

/-- Non-$C^2$ regularity at $x = 0$: no solution of $u''(x) = \sqrt{u(x)^3 / x}$ on
$(0, \varepsilon)$ satisfying $u(0^+) = 1$ has a right-differentiable derivative at $0$. -/
theorem not_differentiableWithinAt_deriv_thomasFermi_zero {ε : ℝ} (hε : 0 < ε) {u : ℝ → ℝ}
    (hu_cont : ContinuousWithinAt u (Ici 0) 0) (hu0 : u 0 = 1)
    (hsol : ∀ x ∈ Ioo 0 ε,
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
        deriv (deriv u) x = Real.sqrt (u x ^ 3 / x)) :
    ¬ DifferentiableWithinAt ℝ (deriv u) (Ici 0) 0 :=
  not_differentiableWithinAt_of_tendsto_deriv_Ici hε hu_cont hu0 hsol

/-- Corollary: no solution of the Thomas–Fermi equation satisfying $u(0) = 1$ belongs to
$C^2([0, \infty))$ at $x = 0$. -/
theorem not_contDiffWithinAt_two_thomasFermi_zero {ε : ℝ} (hε : 0 < ε) {u : ℝ → ℝ}
    (hu0 : u 0 = 1)
    (hsol : ∀ x ∈ Ioo 0 ε,
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
        deriv (deriv u) x = Real.sqrt (u x ^ 3 / x)) :
    ¬ ContDiffWithinAt ℝ 2 u (Ici 0) 0 := by
  intro hc2
  have hu_cont : ContinuousWithinAt u (Ici 0) 0 := hc2.continuousWithinAt
  have hdu_c1 : ContDiffWithinAt ℝ 1 (derivWithin u (Ici 0)) (Ici 0) 0 :=
    hc2.derivWithin (uniqueDiffOn_Ici 0) (by norm_num) self_mem_Ici
  have hdu_diff : DifferentiableWithinAt ℝ (derivWithin u (Ici 0)) (Ici 0) 0 :=
    hdu_c1.differentiableWithinAt one_ne_zero
  have hsol' : ∀ x ∈ Ioo 0 ε,
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (derivWithin u (Ici 0)) x ∧
        deriv (derivWithin u (Ici 0)) x = Real.sqrt (u x ^ 3 / x) := by
    intro x hx
    have hev : derivWithin u (Ici 0) =ᶠ[𝓝 x] deriv u := by
      have ho : Ioo 0 ε ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
      filter_upwards [ho] with y hy
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy.1)]
    refine ⟨(hsol x hx).1, (hsol x hx).2.1.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.deriv_eq]
    exact (hsol x hx).2.2
  exact not_differentiableWithinAt_of_tendsto_deriv_Ici hε hu_cont hu0 hsol' hdu_diff

/-- Every point $(0, 1, u_1) \in \mathcal{J}_1$ is an improper impasse point of the semi-linear
Thomas–Fermi equation where `thomasFermiFieldY (0, 1, u₁) = (0, 0, 1)`. -/
theorem isImproperImpassePoint_thomasFermi (u₁ : ℝ) :
    IsImproperImpassePoint thomasFermiG thomasFermiF (0, 1, u₁) ∧
      thomasFermiFieldY (0, 1, u₁) = (0, 0, 1) := by
  refine ⟨(isImproperImpassePoint_iff _ _ _).mpr ⟨by simp [thomasFermiG], ?_⟩, ?_⟩
  · simp [thomasFermiF]
  · simp [thomasFermiFieldY, thomasFermiG]

/-- The projected Thomas–Fermi vector field $Y(x, u, u') = (\sqrt{x}, \sqrt{x}\,u', \sqrt{u^3})$
is not locally Lipschitz continuous on $\{x \ge 0\}$ near $(0, 1, u_1)$ (so Picard–Lindelöf
cannot be applied directly). -/
theorem not_lipschitzOnWith_thomasFermiFieldY_near_zero (u₁ : ℝ) :
    ¬ ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧
      LipschitzOnWith K thomasFermiFieldY (Metric.ball (0, 1, u₁) r ∩ {ρ | 0 ≤ ρ.1}) := by
  rintro ⟨K, r, hr, hlip⟩
  let x : ℝ := min (r / 2) (1 / (4 * ((K : ℝ) + 1) ^ 2))
  have hx_pos : 0 < x := lt_min (half_pos hr) (div_pos zero_lt_one (by positivity))
  have hx_lt_r : x < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hp0 : ((0 : ℝ), (1 : ℝ), u₁) ∈ Metric.ball ((0 : ℝ), (1 : ℝ), u₁) r ∩ {ρ | 0 ≤ ρ.1} :=
    ⟨Metric.mem_ball_self hr, Set.mem_ofPred_eq.mpr le_rfl⟩
  have hpx : (x, (1 : ℝ), u₁) ∈ Metric.ball ((0 : ℝ), (1 : ℝ), u₁) r ∩ {ρ | 0 ≤ ρ.1} := by
    refine ⟨?_, hx_pos.le⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Real.dist_eq, abs_of_pos hx_pos] using hx_lt_r
    · simpa using hr
    · simpa using hr
  have hdist := hlip.dist_le_mul (x, (1 : ℝ), u₁) hpx ((0 : ℝ), (1 : ℝ), u₁) hp0
  have hfst : Real.sqrt x ≤ dist (thomasFermiFieldY (x, 1, u₁)) (thomasFermiFieldY (0, 1, u₁)) := by
    have hle : dist (thomasFermiFieldY (x, 1, u₁)).1 (thomasFermiFieldY (0, 1, u₁)).1 ≤
        dist (thomasFermiFieldY (x, 1, u₁)) (thomasFermiFieldY (0, 1, u₁)) :=
      le_max_left _ _
    simpa [Real.dist_eq, thomasFermiFieldY_mk, abs_of_nonneg (Real.sqrt_nonneg x)] using hle
  have hdx : dist (x, (1 : ℝ), u₁) ((0 : ℝ), (1 : ℝ), u₁) = x := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hx_pos, dist_self, dist_self,
      max_self, max_eq_left hx_pos.le]
  rw [hdx] at hdist
  have hleK : Real.sqrt x ≤ (K : ℝ) * x := hfst.trans hdist
  have hle_c : x ≤ 1 / (4 * ((K : ℝ) + 1) ^ 2) := min_le_right _ _
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hdiv : 1 ≤ (K : ℝ) * Real.sqrt x := by
    have hmul : Real.sqrt x ≤ ((K : ℝ) * Real.sqrt x) * Real.sqrt x := by
      simpa [mul_assoc, Real.mul_self_sqrt hx_pos.le] using hleK
    exact (le_mul_iff_one_le_left hsq_pos).mp hmul
  have hsq_le : Real.sqrt x ≤ 1 / (2 * ((K : ℝ) + 1)) := by
    have hsub : x ≤ (1 / (2 * ((K : ℝ) + 1))) ^ 2 := by
      calc x ≤ 1 / (4 * ((K : ℝ) + 1) ^ 2) := hle_c
        _ = (1 / (2 * ((K : ℝ) + 1))) ^ 2 := by
            rw [one_div, one_div, inv_pow]; congr 1; ring
    have h := Real.sqrt_le_sqrt hsub
    rwa [Real.sqrt_sq (by positivity)] at h
  have hK_lt : (K : ℝ) * Real.sqrt x ≤ (K : ℝ) / (2 * ((K : ℝ) + 1)) := by
    calc (K : ℝ) * Real.sqrt x ≤ (K : ℝ) * (1 / (2 * ((K : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsq_le K.coe_nonneg
      _ = (K : ℝ) / (2 * ((K : ℝ) + 1)) := by ring
  have hhalf : (K : ℝ) / (2 * ((K : ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [K.coe_nonneg]
  linarith

/-- Rescaled Thomas–Fermi vector field $\tilde{Y}(x, u, u') = x \cdot Y(x, u, u') =
(x \sqrt{x}, x \sqrt{x}\,u', x \sqrt{u^3})$ on $\mathcal{J}_1$. -/
noncomputable def thomasFermiRescaledY (ρ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ρ.1 • thomasFermiFieldY ρ

/-- Definitional unfolding of `thomasFermiRescaledY`. -/
theorem thomasFermiRescaledY_def (ρ : ℝ × ℝ × ℝ) :
    thomasFermiRescaledY ρ = ρ.1 • thomasFermiFieldY ρ := rfl

/-- Evaluation of `thomasFermiRescaledY` on `(x, u, u₁)`. -/
@[simp, grind =]
theorem thomasFermiRescaledY_mk (x u u₁ : ℝ) :
    thomasFermiRescaledY (x, u, u₁) =
      (x * Real.sqrt x, x * (Real.sqrt x * u₁), x * Real.sqrt (u ^ 3)) := rfl

/-- Every point $(0, 1, u_1)$ is a stationary point of the rescaled vector field $\tilde{Y}$. -/
@[grind =]
theorem thomasFermiRescaledY_zero (u₁ : ℝ) : thomasFermiRescaledY (0, 1, u₁) = (0, 0, 0) := by
  ext <;> simp [thomasFermiRescaledY]

/-- Jacobian matrix $D\tilde{Y}(0, 1, u_1) = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 0 \\
1 & 0 & 0 \end{pmatrix}$ of the rescaled Thomas–Fermi vector field at $(0, 1, u_1)$. -/
def thomasFermiRescaledJacobian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then 1 else 0

/-- Evaluability of `thomasFermiRescaledJacobian` entries. -/
@[simp, grind =]
theorem thomasFermiRescaledJacobian_apply (i j : Fin 3) :
    thomasFermiRescaledJacobian i j = if i = 2 ∧ j = 0 then 1 else 0 := rfl

/-- Fréchet differentiability of the rescaled vector field $\tilde{Y} = x Y$ at $(0, 1, u_1)$ on
all of $\mathbb{R}^3$, with Jacobian matrix `thomasFermiRescaledJacobian`. -/
theorem hasFDerivAt_thomasFermiRescaledY_zero (u₁ : ℝ) :
    HasFDerivAt thomasFermiRescaledY
      ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
        ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) (0, 1, u₁) := by
  have hd1 : HasFDerivAt (fun ρ : ℝ × ℝ × ℝ ↦ ρ.1 * Real.sqrt ρ.1)
      (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (0, 1, u₁) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) (mul_pos hc hc)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh1 : |h.1| < c * c := (norm_fst_le h).trans_lt hh
    have hsq : Real.sqrt h.1 ≤ c := by
      rcases le_or_gt h.1 0 with h0 | h0
      · rw [Real.sqrt_eq_zero_of_nonpos h0]; exact hc.le
      · rw [abs_of_pos h0] at hh1
        have h1 := Real.sqrt_le_sqrt hh1.le
        rwa [← sq, Real.sqrt_sq hc.le] at h1
    simp only [Prod.fst_add, zero_add, Real.sqrt_zero, mul_zero, sub_zero,
      zero_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg h.1)]
    calc |h.1| * Real.sqrt h.1 ≤ ‖h‖ * c :=
          mul_le_mul (norm_fst_le h) hsq (Real.sqrt_nonneg _) (norm_nonneg _)
      _ = c * ‖h‖ := mul_comm _ _
  have hd2 : HasFDerivAt (fun ρ : ℝ × ℝ × ℝ ↦ ρ.1 * (Real.sqrt ρ.1 * ρ.2.2))
      (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (0, 1, u₁) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    let B : ℝ := |u₁| + 1
    have hB : 0 < B := by positivity
    let r : ℝ := min 1 ((c / B) ^ 2)
    have hr : 0 < r := lt_min zero_lt_one (sq_pos_of_pos (div_pos hc hB))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) hr] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have h_le_1 : |h.2.2| < 1 := ((norm_snd_le _).trans (norm_snd_le h)).trans_lt
      (hh.trans_le (min_le_left _ _))
    have h_u1_bd : |u₁ + h.2.2| ≤ B := (abs_add_le u₁ h.2.2).trans (by linarith)
    have hh1 : |h.1| < (c / B) ^ 2 :=
      (norm_fst_le h).trans_lt (hh.trans_le (min_le_right _ _))
    have hsq : Real.sqrt h.1 ≤ c / B := by
      rcases le_or_gt h.1 0 with h0 | h0
      · rw [Real.sqrt_eq_zero_of_nonpos h0]; positivity
      · rw [abs_of_pos h0] at hh1
        have h1 := Real.sqrt_le_sqrt hh1.le
        rwa [Real.sqrt_sq (div_pos hc hB).le] at h1
    simp only [Prod.fst_add, Prod.snd_add, zero_add, Real.sqrt_zero, zero_mul, mul_zero,
      sub_zero, zero_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg h.1)]
    calc |h.1| * (Real.sqrt h.1 * |u₁ + h.2.2|)
        ≤ ‖h‖ * ((c / B) * B) :=
          mul_le_mul (norm_fst_le h)
            (mul_le_mul hsq h_u1_bd (abs_nonneg _) (div_pos hc hB).le)
            (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (norm_nonneg _)
      _ = c * ‖h‖ := by field_simp [hB.ne']
  have hd3 : HasFDerivAt (fun ρ : ℝ × ℝ × ℝ ↦ ρ.1 * Real.sqrt (ρ.2.1 ^ 3))
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (0, 1, u₁) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have hcont : ContinuousAt (fun h : ℝ × ℝ × ℝ ↦ |Real.sqrt ((1 + h.2.1) ^ 3) - 1|) 0 := by
      fun_prop
    have h0 : |Real.sqrt (((1 : ℝ) + (0 : ℝ × ℝ × ℝ).2.1) ^ 3) - 1| < c := by simpa using hc
    have hlt : ∀ᶠ h in 𝓝 (0 : ℝ × ℝ × ℝ), |Real.sqrt ((1 + h.2.1) ^ 3) - 1| ≤ c :=
      hcont.eventually (ge_mem_nhds h0)
    filter_upwards [hlt] with h hh
    simp only [Prod.fst_add, Prod.snd_add, zero_add, zero_mul, sub_zero,
      ContinuousLinearMap.coe_fst', Real.norm_eq_abs]
    rw [show h.1 * Real.sqrt ((1 + h.2.1) ^ 3) - h.1 =
        h.1 * (Real.sqrt ((1 + h.2.1) ^ 3) - 1) by ring, abs_mul]
    calc |h.1| * |Real.sqrt ((1 + h.2.1) ^ 3) - 1| ≤ ‖h‖ * c :=
          mul_le_mul (norm_fst_le h) hh (abs_nonneg _) (norm_nonneg _)
      _ = c * ‖h‖ := mul_comm _ _
  have hprod := hd1.prodMk (hd2.prodMk hd3)
  exact hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ ↦ rfl)

/-- Matrix evaluation of the Fréchet derivative of $\tilde{Y} = x Y$ at $(0, 1, u_1)$ agrees
with `thomasFermiRescaledJacobian`. -/
theorem fderiv_thomasFermiRescaledY_zero_apply (u₁ : ℝ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ thomasFermiRescaledY (0, 1, u₁) v =
      vecToJet1 (thomasFermiRescaledJacobian.mulVec (jet1ToVec v)) := by
  rw [(hasFDerivAt_thomasFermiRescaledY_zero u₁).fderiv, vecToJet1_apply]
  ext <;> simp [thomasFermiRescaledJacobian, Matrix.mulVec, dotProduct]

/-- The Jacobian matrix `thomasFermiRescaledJacobian` at $(0, 1, u_1)$ has $0$ as a triple
eigenvalue: its characteristic polynomial is $X^3$. -/
theorem thomasFermiRescaledJacobian_charpoly :
    thomasFermiRescaledJacobian.charpoly = Polynomial.X ^ 3 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, thomasFermiRescaledJacobian, Matrix.diagonal]
  ring

end Papers.arxiv_2301_01041
