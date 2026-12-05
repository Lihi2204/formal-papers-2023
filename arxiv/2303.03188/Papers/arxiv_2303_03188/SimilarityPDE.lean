module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. S. Fa, C. -L. Ho, Y. B. Matos, M. G. E
   da Luz, "Asymmetric space-dependent systems: Partial stabilization through the addition of
   noise and exact solutions for a class of nonlinear Langevin equations",
   arXiv:2303.03188 (v1), https://arxiv.org/abs/2303.03188. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2303_03188.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stratonovich Fokker-Planck Reduction and Similarity PDE Solutions (`μ ≠ 2`)

Formalization of Section 2.2 (`sec:model-stoc`) and Section 3.1 (`sec:gen-sol`) of K. S. Fa,
C.-L. Ho, Y. B. Matos, and M. G. E. da Luz, *"Asymmetric space-dependent systems through
stochastic noise: Partial stabilization and exact solutions for a class of nonlinear Langevin
equations"*, `arXiv:2303.03188v1`.

## Main declarations

- `stratonovich_drift_identity`: equivalence of the Stratonovich Langevin drift-noise relation
  with the Fokker-Planck drift coefficient (Eqs. `eq1`, `eq2x`).
- `fokkerPlanckRhs_eq_divergence_form`: divergence-form rewrite of the spatial Fokker-Planck
  operator (Eq. `eq2`).
- `changeOfVariables_fokkerPlanck`: transformation under `x̄ = G(x)`, `ρ̄(x̄, t) = D(x) ρ(x, t)`
  to the reduced Fokker-Planck operator (Eqs. `eq2y`, `eq2z`).
- `reducedFokkerPlanck_scaling`: invariance of the reduced Fokker-Planck equation under the
  rescaling `x̄ ↦ ε x̄`, `t ↦ ε^(2 - μ) t`, `ρ̄ ↦ ε^γ ρ̄` (Eq. `eq:renorm`).
- `similarity_reduction_ode`: similarity ansatz reduction of the reduced Fokker-Planck PDE to
  the ordinary differential equation `similarityLhs = 0` (Eq. `eq3`).
- `similarityProfile_solves_ode`: exact solution `Φ(z)` of the similarity ODE for `μ ≠ 2`
  (Eq. `Phi`).
- `similarityPdf_eq_similarityProfile`, `similarityPdf_solves_fokkerPlanck`: exact solution
  `ρ(x, t)` of the original Fokker-Planck equation for `μ ≠ 2` (Eq. `eq1D3`).

## Source correspondence

Corresponds to `Langevin_KHML.tex` (Section 2.2, Eqs. `eq1`–`eq2x`,
and Section 3.1, Eqs. `eq2`–`eq1D3`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2303_03188

open Filter
open scoped Topology

public section

/-! ### Private Calculus and Regularity Helpers -/

private lemma contDiffAt_one_eventually_differentiableAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 1 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero

private lemma contDiffAt_two_deriv_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (deriv f) x :=
  hf.derivWithin (by norm_num)

private lemma contDiffAt_two_deriv_differentiableAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
  (contDiffAt_two_deriv_contDiffAt hf).differentiableAt one_ne_zero

private lemma contDiffAt_two_eventually_differentiableAt_deriv {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv f) y :=
  contDiffAt_one_eventually_differentiableAt (contDiffAt_two_deriv_contDiffAt hf)

private lemma contDiffAt_abs_rpow (p : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ 2 (fun y : ℝ ↦ |y| ^ p) u := by
  have habs : ContDiffAt ℝ 2 (fun y : ℝ ↦ |y|) u := by
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · exact contDiffAt_id.neg.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iio_mem_nhds hneg) fun y hy ↦ abs_of_neg hy)
    · exact absurd rfl hu
    · exact contDiffAt_id.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun y hy ↦ abs_of_pos hy)
  exact habs.rpow_const_of_ne (abs_ne_zero.mpr hu)

private lemma signReal_eventuallyEq {z : ℝ} (hz : z ≠ 0) :
    ∀ᶠ y in 𝓝 z, signReal y = signReal z := by
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · filter_upwards [Iio_mem_nhds hneg] with y hy
    rw [signReal_of_neg hy, signReal_of_neg hneg]
  · exact absurd rfl hz
  · filter_upwards [Ioi_mem_nhds hpos] with y hy
    rw [signReal_of_pos hy, signReal_of_pos hpos]

private lemma contDiffAt_similarityProfile (a b μ C : ℝ) {z : ℝ} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (similarityProfile a b μ C) z := by
  have h1 : ContDiffAt ℝ 2 (fun y : ℝ ↦ |y| ^ (a / b * signReal z - μ)) z :=
    contDiffAt_abs_rpow _ hz
  have h2 : ContDiffAt ℝ 2 (fun y : ℝ ↦ Real.exp (-|y| ^ (2 - μ) / (b * (2 - μ) ^ 2))) z :=
    Real.contDiff_exp.contDiffAt.comp z (((contDiffAt_abs_rpow (2 - μ) hz).neg).div_const _)
  have hprod : ContDiffAt ℝ 2
      (fun y : ℝ ↦ C * (|y| ^ (a / b * signReal z - μ) / b) *
        Real.exp (-|y| ^ (2 - μ) / (b * (2 - μ) ^ 2))) z :=
    (contDiffAt_const.mul (h1.div_const b)).mul h2
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [signReal_eventuallyEq hz] with y hy
  simp [similarityProfile_apply, hy]

private lemma deriv_add_of_diff (f g : ℝ → ℝ) {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y ↦ f y + g y) x = deriv f x + deriv g x :=
  (hf.hasDerivAt.add hg.hasDerivAt).deriv

private lemma deriv_sub_of_diff (f g : ℝ → ℝ) {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y ↦ f y - g y) x = deriv f x - deriv g x :=
  (hf.hasDerivAt.sub hg.hasDerivAt).deriv

private lemma deriv_mul_of_diff (f g : ℝ → ℝ) {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y ↦ f y * g y) x = deriv f x * g x + f x * deriv g x :=
  (hf.hasDerivAt.mul hg.hasDerivAt).deriv

private lemma deriv_comp_const_mul {f : ℝ → ℝ} {c x : ℝ}
    (hf : DifferentiableAt ℝ f (c * x)) :
    deriv (fun y ↦ f (c * y)) x = c * deriv f (c * x) := by
  have hmul : HasDerivAt (fun y : ℝ ↦ c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  simpa [Function.comp_def, mul_comm] using (hf.hasDerivAt.comp x hmul).deriv

/-! ### Section 2.2: Stratonovich Drift Identity -/

/-- **Stratonovich drift identity** (Section 2.2, Eqs. `eq1` & `eq2x`).
For `g(x) = √b |G(x)|^{μ/2} D(x)` with `b > 0`, `G(x) ≠ 0`, `D(x) ≠ 0`, `G'(x) = 1 / D(x)`,
and `D` differentiable at `x`, the Stratonovich drift `f(x) + g(x) g'(x)` equals
`(a |G(x)|^{μ - 1} + b |G(x)|^μ D'(x)) D(x)`. -/
theorem stratonovich_drift_identity (a b μ : ℝ) (D G : ℝ → ℝ) (x : ℝ)
    (hb : 0 < b) (hGx : G x ≠ 0) (hG : HasDerivAt G (1 / D x) x)
    (hDx : D x ≠ 0) (hD : DifferentiableAt ℝ D x) :
    let f := detDrift a b μ D G
    let g := fun y ↦ Real.sqrt b * |G y| ^ (μ / 2) * D y
    f x + g x * deriv g x = stratonovichDrift a b μ D G x := by
  intro f g
  have hpow : HasDerivAt (fun y ↦ |G y| ^ (μ / 2))
      ((μ / 2) * |G x| ^ (μ / 2 - 1) * signReal (G x) * (1 / D x)) x :=
    (hasDerivAt_abs_rpow_of_ne_zero (μ / 2) hGx).comp x hG
  have hg_deriv : HasDerivAt g
      (Real.sqrt b *
        (((μ / 2) * |G x| ^ (μ / 2 - 1) * signReal (G x) * (1 / D x)) * D x +
          |G x| ^ (μ / 2) * deriv D x)) x :=
    ((hpow.const_mul (Real.sqrt b)).mul hD.hasDerivAt).congr_deriv (by ring)
  have habs_pos : 0 < |G x| := abs_pos.mpr hGx
  have hrpow1 : |G x| ^ (μ / 2) * |G x| ^ (μ / 2 - 1) = |G x| ^ (μ - 1) := by
    rw [← Real.rpow_add habs_pos]
    congr 1; ring
  have hrpow2 : |G x| ^ (μ / 2) * |G x| ^ (μ / 2) = |G x| ^ μ := by
    rw [← Real.rpow_add habs_pos]
    congr 1; ring
  rw [hg_deriv.deriv]
  simp only [f, g, detDrift_apply, stratonovichDrift_apply]
  calc
    (a - b * μ * (signReal (G x) / 2)) * |G x| ^ (μ - 1) * D x +
        Real.sqrt b * |G x| ^ (μ / 2) * D x *
          (Real.sqrt b *
            (μ / 2 * |G x| ^ (μ / 2 - 1) * signReal (G x) * (1 / D x) * D x +
              |G x| ^ (μ / 2) * deriv D x))
      = (a - b * μ * (signReal (G x) / 2)) * |G x| ^ (μ - 1) * D x +
          (Real.sqrt b * Real.sqrt b) *
            (μ / 2 * (|G x| ^ (μ / 2) * |G x| ^ (μ / 2 - 1)) * signReal (G x) *
                (1 / D x * D x) * D x +
              (|G x| ^ (μ / 2) * |G x| ^ (μ / 2)) * deriv D x * D x) := by ring
    _ = (a - b * μ * (signReal (G x) / 2)) * |G x| ^ (μ - 1) * D x +
          b * (μ / 2 * |G x| ^ (μ - 1) * signReal (G x) * 1 * D x +
            |G x| ^ μ * deriv D x * D x) := by
        rw [Real.mul_self_sqrt hb.le, hrpow1, hrpow2, one_div_mul_cancel hDx]
    _ = (a * |G x| ^ (μ - 1) + b * |G x| ^ μ * deriv D x) * D x := by ring

/-! ### Section 3.1: Divergence Rewrite and Coordinate Reduction (`μ ≠ 2`) -/

/-- **Divergence-form rewrite of the Fokker-Planck operator** (Section 3.1, Eq. `eq2`).
For `C^2` functions `D`, `G`, and `ρ(·, t)` near `x` with `G(x) ≠ 0`, `fokkerPlanckRhs`
rewrites as `-a ∂_x(|G|^{μ-1} D ρ) + b ∂_x(D ∂_x(|G|^μ D ρ))`. -/
theorem fokkerPlanckRhs_eq_divergence_form (a b μ : ℝ) (D G : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (x t : ℝ)
    (hGx : G x ≠ 0) (hG : ContDiffAt ℝ 2 G x) (hD : ContDiffAt ℝ 2 D x)
    (hρ : ContDiffAt ℝ 2 (fun y ↦ ρ y t) x) :
    fokkerPlanckRhs a b μ D G ρ x t =
      -a * deriv (fun y ↦ |G y| ^ (μ - 1) * D y * ρ y t) x +
        b * deriv (fun y ↦ D y * deriv (fun w ↦ |G w| ^ μ * D w * ρ w t) y) x := by
  let H : ℝ → ℝ := fun y ↦ |G y| ^ μ * D y * ρ y t
  let K : ℝ → ℝ := fun y ↦ |G y| ^ (μ - 1) * D y * ρ y t
  have hGpow1 : ContDiffAt ℝ 2 (fun y ↦ |G y| ^ (μ - 1)) x :=
    (contDiffAt_abs_rpow (μ - 1) hGx).comp x hG
  have hGpow2 : ContDiffAt ℝ 2 (fun y ↦ |G y| ^ μ) x :=
    (contDiffAt_abs_rpow μ hGx).comp x hG
  have hK2 : ContDiffAt ℝ 2 K x := (hGpow1.mul hD).mul hρ
  have hH2 : ContDiffAt ℝ 2 H x := (hGpow2.mul hD).mul hρ
  have hD_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ D y :=
    contDiffAt_one_eventually_differentiableAt (hD.of_le one_le_two)
  have hH_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ H y :=
    contDiffAt_one_eventually_differentiableAt (hH2.of_le one_le_two)
  have hdiff_ev :
      (deriv (fun y ↦ diffusionCoeff b μ D G y * ρ y t)) =ᶠ[𝓝 x]
        (fun y ↦ b * (deriv D y * H y) + b * (D y * deriv H y)) := by
    filter_upwards [hD_ev, hH_ev] with y hDy hHy
    have heq : (fun w ↦ diffusionCoeff b μ D G w * ρ w t) = fun w ↦ (b * D w) * H w := by
      ext w; simp only [diffusionCoeff_apply, H]; ring
    rw [heq, deriv_mul_of_diff (fun w ↦ b * D w) H (hDy.const_mul b) hHy, deriv_const_mul b hDy]
    ring
  have hdrift_eq :
      (fun y ↦ stratonovichDrift a b μ D G y * ρ y t) =
        fun y ↦ a * K y + b * (deriv D y * H y) := by
    ext y; simp only [stratonovichDrift_apply, K, H]; ring
  have hK_diff : DifferentiableAt ℝ K x := hK2.differentiableAt (by decide)
  have hD_diff : DifferentiableAt ℝ D x := hD.differentiableAt (by decide)
  have hH_diff : DifferentiableAt ℝ H x := hH2.differentiableAt (by decide)
  have hDd_diff : DifferentiableAt ℝ (deriv D) x := contDiffAt_two_deriv_differentiableAt hD
  have hHd_diff : DifferentiableAt ℝ (deriv H) x := contDiffAt_two_deriv_differentiableAt hH2
  have hconst : deriv (fun y ↦ b * (D y * deriv H y)) x = b * deriv (fun y ↦ D y * deriv H y) x :=
    ((hD_diff.mul hHd_diff).hasDerivAt.const_mul b).deriv
  simp only [fokkerPlanckRhs_apply]
  rw [hdrift_eq, hdiff_ev.deriv_eq,
    deriv_add_of_diff (fun y ↦ a * K y) (fun y ↦ b * (deriv D y * H y))
      (hK_diff.const_mul a) ((hDd_diff.mul hH_diff).const_mul b),
    deriv_add_of_diff (fun y ↦ b * (deriv D y * H y)) (fun y ↦ b * (D y * deriv H y))
      ((hDd_diff.mul hH_diff).const_mul b) ((hD_diff.mul hHd_diff).const_mul b),
    deriv_const_mul a hK_diff, hconst]
  dsimp only [K, H]
  ring

/-- **Change of variables to the reduced Fokker-Planck equation** (Section 3.1, Eqs. `eq2y` &
`eq2z`). Under `x̄ = G(x)` with `G'(x) = 1 / D(x)` and `ρ(x, t) = ρ̄(G(x), t) / D(x)`,
`fokkerPlanckRhs` transforms to `reducedFokkerPlanckRhs(a, b, μ, ρ̄, G(x), t) / D(x)`. -/
theorem changeOfVariables_fokkerPlanck (a b μ : ℝ) (D G : ℝ → ℝ) (ρ ρBar : ℝ → ℝ → ℝ) (x t : ℝ)
    (hGx : G x ≠ 0) (hDx : D x ≠ 0)
    (hG : ∀ᶠ y in 𝓝 x, HasDerivAt G (1 / D y) y)
    (hρ : ∀ᶠ y in 𝓝 x, ρ y t = ρBar (G y) t / D y)
    (hρBar : ContDiffAt ℝ 2 (fun u ↦ ρBar u t) (G x))
    (hD : ContDiffAt ℝ 2 D x) :
    fokkerPlanckRhs a b μ D G ρ x t = reducedFokkerPlanckRhs a b μ ρBar (G x) t / D x := by
  let F1 : ℝ → ℝ := fun u ↦ |u| ^ (μ - 1) * ρBar u t
  let F2 : ℝ → ℝ := fun u ↦ |u| ^ μ * ρBar u t
  have hF1_2 : ContDiffAt ℝ 2 F1 (G x) := (contDiffAt_abs_rpow (μ - 1) hGx).mul hρBar
  have hF2_2 : ContDiffAt ℝ 2 F2 (G x) := (contDiffAt_abs_rpow μ hGx).mul hρBar
  have hGx_hasDeriv : HasDerivAt G (1 / D x) x := hG.self_of_nhds
  have hG_cont : ContinuousAt G x := hGx_hasDeriv.continuousAt
  have hD_cont : ContinuousAt D x := hD.continuousAt
  have hD_ne_ev : ∀ᶠ y in 𝓝 x, D y ≠ 0 := hD_cont.eventually_ne hDx
  have hD_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ D y :=
    contDiffAt_one_eventually_differentiableAt (hD.of_le one_le_two)
  have hF1_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F1 (G y) :=
    hG_cont.eventually (contDiffAt_one_eventually_differentiableAt (hF1_2.of_le one_le_two))
  have hF2_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F2 (G y) :=
    hG_cont.eventually (contDiffAt_one_eventually_differentiableAt (hF2_2.of_le one_le_two))
  have hF2d_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv F2) (G y) :=
    hG_cont.eventually (contDiffAt_two_eventually_differentiableAt_deriv hF2_2)
  have hdrift_ev :
      (fun y ↦ stratonovichDrift a b μ D G y * ρ y t) =ᶠ[𝓝 x]
        (fun y ↦ a * F1 (G y) + b * (deriv D y * F2 (G y))) := by
    filter_upwards [hD_ne_ev, hρ] with y hDy hρy
    simp only [stratonovichDrift_apply, F1, F2, hρy]
    field_simp [hDy]
  have hdiff_ev :
      (deriv (fun y ↦ diffusionCoeff b μ D G y * ρ y t)) =ᶠ[𝓝 x]
        (fun y ↦ b * (deriv D y * F2 (G y)) + b * deriv F2 (G y)) := by
    filter_upwards [eventually_eventually_nhds.mpr hD_ne_ev,
      eventually_eventually_nhds.mpr hρ, hD_ne_ev, hG, hD_ev, hF2_ev] with
      y hD_ne_y hρ_y hDy hGy hDdy hF2y
    have hloc : (fun w ↦ diffusionCoeff b μ D G w * ρ w t) =ᶠ[𝓝 y]
        (fun w ↦ (b * D w) * F2 (G w)) := by
      filter_upwards [hD_ne_y, hρ_y] with w hDw hρw
      simp only [diffusionCoeff_apply, F2, hρw]
      field_simp [hDw]
    have hcomp : HasDerivAt (fun w ↦ F2 (G w)) (deriv F2 (G y) * (1 / D y)) y :=
      hF2y.hasDerivAt.comp y hGy
    rw [hloc.deriv_eq,
      deriv_mul_of_diff (fun w ↦ b * D w) (fun w ↦ F2 (G w))
        (hDdy.const_mul b) hcomp.differentiableAt,
      deriv_const_mul b hDdy, hcomp.deriv]
    field_simp [hDy]
  have hF1_comp : HasDerivAt (fun y ↦ F1 (G y)) (deriv F1 (G x) * (1 / D x)) x :=
    (hF1_2.differentiableAt (by decide)).hasDerivAt.comp x hGx_hasDeriv
  have hF2d_comp : HasDerivAt (fun y ↦ deriv F2 (G y)) (deriv (deriv F2) (G x) * (1 / D x)) x :=
    (contDiffAt_two_deriv_differentiableAt hF2_2).hasDerivAt.comp x hGx_hasDeriv
  have hF2_comp : DifferentiableAt ℝ (fun y ↦ F2 (G y)) x :=
    ((hF2_2.differentiableAt (by decide)).hasDerivAt.comp x hGx_hasDeriv).differentiableAt
  have hDd_diff : DifferentiableAt ℝ (deriv D) x := contDiffAt_two_deriv_differentiableAt hD
  simp only [fokkerPlanckRhs_apply, reducedFokkerPlanckRhs_apply]
  rw [hdrift_ev.deriv_eq, hdiff_ev.deriv_eq,
    deriv_add_of_diff (fun y ↦ a * F1 (G y)) (fun y ↦ b * (deriv D y * F2 (G y)))
      (hF1_comp.differentiableAt.const_mul a) ((hDd_diff.mul hF2_comp).const_mul b),
    deriv_add_of_diff (fun y ↦ b * (deriv D y * F2 (G y))) (fun y ↦ b * deriv F2 (G y))
      ((hDd_diff.mul hF2_comp).const_mul b) (hF2d_comp.differentiableAt.const_mul b),
    deriv_const_mul a hF1_comp.differentiableAt,
    deriv_const_mul b hF2d_comp.differentiableAt,
    hF1_comp.deriv, hF2d_comp.deriv]
  dsimp only [F1, F2]
  field_simp [hDx]
  ring

/-! ### Section 3.1: Scaling Invariance and Similarity Reduction (`μ ≠ 2`) -/

/-- **Scaling invariance of the reduced Fokker-Planck equation** (Section 3.1, Eq. `eq:renorm`).
Under `x̄ ↦ ε x̄`, `t ↦ ε^(2 - μ) t`, `ρ̄ ↦ ε^γ ρ̄` with `ε > 0`, any solution `ρ̄` of the
reduced Fokker-Planck equation produces a rescaled solution `ρ̃`. -/
theorem reducedFokkerPlanck_scaling (a b μ γ ε xBar t : ℝ) (ρBar ρTilde : ℝ → ℝ → ℝ)
    (hε : 0 < ε) (hx : xBar ≠ 0)
    (hScale : ∀ y s, ρTilde y s = ε ^ γ * ρBar (ε * y) (ε ^ (2 - μ) * s))
    (hTime : DifferentiableAt ℝ (ρBar (ε * xBar)) (ε ^ (2 - μ) * t))
    (hSpace : ContDiffAt ℝ 2 (fun u ↦ ρBar u (ε ^ (2 - μ) * t)) (ε * xBar))
    (hSol : deriv (ρBar (ε * xBar)) (ε ^ (2 - μ) * t) =
      reducedFokkerPlanckRhs a b μ ρBar (ε * xBar) (ε ^ (2 - μ) * t)) :
    deriv (ρTilde xBar) t = reducedFokkerPlanckRhs a b μ ρTilde xBar t := by
  let s' := ε ^ (2 - μ) * t
  let u0 := ε * xBar
  have hu0 : u0 ≠ 0 := mul_ne_zero hε.ne' hx
  let G1 : ℝ → ℝ := fun u ↦ |u| ^ (μ - 1) * ρBar u s'
  let G2 : ℝ → ℝ := fun u ↦ |u| ^ μ * ρBar u s'
  have hG1_2 : ContDiffAt ℝ 2 G1 u0 := (contDiffAt_abs_rpow (μ - 1) hu0).mul hSpace
  have hG2_2 : ContDiffAt ℝ 2 G2 u0 := (contDiffAt_abs_rpow μ hu0).mul hSpace
  have hrpow_scale : ∀ (p y : ℝ), |y| ^ p = ε ^ (-p) * |ε * y| ^ p := by
    intro p y
    rw [abs_mul, abs_of_pos hε, Real.mul_rpow hε.le (abs_nonneg y), ← mul_assoc,
      ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul]
  have htime_eq :
      deriv (ρTilde xBar) t = ε ^ (γ + 2 - μ) * deriv (ρBar u0) s' := by
    have hfun : ρTilde xBar = fun s ↦ ε ^ γ * ρBar u0 (ε ^ (2 - μ) * s) := by
      ext s; exact hScale xBar s
    rw [hfun, deriv_const_mul (ε ^ γ) (by
      have hmul : HasDerivAt (fun s : ℝ ↦ ε ^ (2 - μ) * s) (ε ^ (2 - μ)) t := by
        simpa using (hasDerivAt_id t).const_mul (ε ^ (2 - μ))
      exact (hTime.hasDerivAt.comp t hmul).differentiableAt),
      deriv_comp_const_mul hTime, ← mul_assoc, ← Real.rpow_add hε]
    congr 1; ring
  have hspace1 :
      deriv (fun y ↦ |y| ^ (μ - 1) * ρTilde y t) xBar =
        ε ^ (γ + 2 - μ) * deriv G1 u0 := by
    have hfun : (fun y ↦ |y| ^ (μ - 1) * ρTilde y t) =
        fun y ↦ ε ^ (γ - (μ - 1)) * G1 (ε * y) := by
      ext y
      simp only [G1, s', hScale y t, hrpow_scale (μ - 1) y]
      rw [← mul_assoc, mul_right_comm (ε ^ (-(μ - 1))) (|ε * y| ^ (μ - 1)) (ε ^ γ),
        ← Real.rpow_add hε, mul_assoc]
      congr 2; ring
    have hG1_diff : DifferentiableAt ℝ G1 (ε * xBar) := hG1_2.differentiableAt (by decide)
    have hcomp : DifferentiableAt ℝ (fun y ↦ G1 (ε * y)) xBar := by
      have hmul : HasDerivAt (fun y : ℝ ↦ ε * y) ε xBar := by
        simpa using (hasDerivAt_id xBar).const_mul ε
      exact (hG1_diff.hasDerivAt.comp xBar hmul).differentiableAt
    rw [hfun, deriv_const_mul _ hcomp, deriv_comp_const_mul hG1_diff, ← mul_assoc]
    have hexp : ε ^ (γ - (μ - 1)) * ε = ε ^ (γ + 2 - μ) := by
      conv_lhs => rhs; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε]
      congr 1; ring
    rw [hexp]
  have hG2_ev : ∀ᶠ y in 𝓝 xBar, DifferentiableAt ℝ G2 (ε * y) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ ε * y) xBar :=
      (continuous_const.mul continuous_id).continuousAt
    exact hcont.eventually (contDiffAt_one_eventually_differentiableAt (hG2_2.of_le one_le_two))
  have hspace2 :
      deriv (deriv (fun y ↦ |y| ^ μ * ρTilde y t)) xBar =
        ε ^ (γ + 2 - μ) * deriv (deriv G2) u0 := by
    have hfun : (fun y ↦ |y| ^ μ * ρTilde y t) = fun y ↦ ε ^ (γ - μ) * G2 (ε * y) := by
      ext y
      simp only [G2, s', hScale y t, hrpow_scale μ y]
      rw [← mul_assoc, mul_right_comm (ε ^ (-μ)) (|ε * y| ^ μ) (ε ^ γ), ← Real.rpow_add hε,
        mul_assoc]
      congr 2; ring
    have hev :
        (deriv (fun y ↦ |y| ^ μ * ρTilde y t)) =ᶠ[𝓝 xBar]
          (fun y ↦ ε ^ (γ - μ + 1) * deriv G2 (ε * y)) := by
      filter_upwards [hG2_ev] with y hG2y
      have hcomp : DifferentiableAt ℝ (fun w ↦ G2 (ε * w)) y := by
        have hmul : HasDerivAt (fun w : ℝ ↦ ε * w) ε y := by
          simpa using (hasDerivAt_id y).const_mul ε
        exact (hG2y.hasDerivAt.comp y hmul).differentiableAt
      rw [hfun, deriv_const_mul _ hcomp, deriv_comp_const_mul hG2y, ← mul_assoc]
      have hexp : ε ^ (γ - μ) * ε = ε ^ (γ - μ + 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one ε]
        rw [← Real.rpow_add hε]
      rw [hexp]
    have hG2d_diff : DifferentiableAt ℝ (deriv G2) (ε * xBar) :=
      contDiffAt_two_deriv_differentiableAt hG2_2
    have hcomp2 : DifferentiableAt ℝ (fun y ↦ deriv G2 (ε * y)) xBar := by
      have hmul : HasDerivAt (fun y : ℝ ↦ ε * y) ε xBar := by
        simpa using (hasDerivAt_id xBar).const_mul ε
      exact (hG2d_diff.hasDerivAt.comp xBar hmul).differentiableAt
    rw [hev.deriv_eq, deriv_const_mul _ hcomp2, deriv_comp_const_mul hG2d_diff, ← mul_assoc]
    have hexp : ε ^ (γ - μ + 1) * ε = ε ^ (γ + 2 - μ) := by
      conv_lhs => rhs; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε]
      congr 1; ring
    rw [hexp]
  rw [htime_eq, hSol]
  simp only [reducedFokkerPlanckRhs_apply] at hspace1 hspace2 ⊢
  rw [hspace1, hspace2]
  dsimp only [G1, G2, u0, s']
  ring

/-- **Similarity reduction to an ordinary differential equation** (Section 3.1, Eq. `eq3`).
For `α = 1 / (2 - μ)` with `μ ≠ 2`, `t > 0`, and `x̄ ≠ 0`, substituting
`ρ̄(x̄, t) = t^(-α) Φ(x̄ t^(-α))` turns the PDE residual into `-t^(-α - 1) (d/dz) similarityLhs`. -/
theorem similarity_reduction_ode (a b μ xBar t : ℝ) (Φ : ℝ → ℝ) (ρBar : ℝ → ℝ → ℝ)
    (hμ : μ ≠ 2) (ht : 0 < t) (hx : xBar ≠ 0)
    (hAnsatz : ∀ y s, ρBar y s = s ^ (-(1 / (2 - μ))) * Φ (y * s ^ (-(1 / (2 - μ)))))
    (hΦ : ContDiffAt ℝ 2 Φ (xBar * t ^ (-(1 / (2 - μ))))) :
    deriv (ρBar xBar) t - reducedFokkerPlanckRhs a b μ ρBar xBar t =
      -t ^ (-(1 / (2 - μ)) - 1) * deriv (similarityLhs a b μ Φ) (xBar * t ^ (-(1 / (2 - μ)))) := by
  let α := 1 / (2 - μ)
  let c := t ^ (-α)
  let z := xBar * c
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hα : α * (2 - μ) = 1 := one_div_mul_cancel h2μ
  have hc : 0 < c := Real.rpow_pos_of_pos ht (-α)
  have hz : z ≠ 0 := mul_ne_zero hx hc.ne'
  have hΦ_diff : DifferentiableAt ℝ Φ z := hΦ.differentiableAt (by decide)
  have htime :
      deriv (ρBar xBar) t = -t ^ (-α - 1) * (α * Φ z + α * z * deriv Φ z) := by
    have hfun : ρBar xBar = fun s ↦ s ^ (-α) * Φ (xBar * s ^ (-α)) := by
      ext s; exact hAnsatz xBar s
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (-α)) ((-α) * t ^ (-α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have harg : HasDerivAt (fun s : ℝ ↦ xBar * s ^ (-α)) (xBar * ((-α) * t ^ (-α - 1))) t :=
      hpow.const_mul xBar
    have hcomp : HasDerivAt (fun s ↦ Φ (xBar * s ^ (-α)))
        (deriv Φ z * (xBar * ((-α) * t ^ (-α - 1)))) t :=
      hΦ_diff.hasDerivAt.comp t harg
    rw [hfun]
    have hprod := (hpow.mul hcomp).deriv
    change deriv (fun s ↦ s ^ (-α) * Φ (xBar * s ^ (-α))) t = _ at hprod
    rw [hprod]
    dsimp only [z, c]
    ring
  have hrpow_t : ∀ (p y : ℝ), |y| ^ p = t ^ (α * p) * |y * c| ^ p := by
    intro p y
    have hmul : y = (y * c) * t ^ α := by
      dsimp only [c]
      rw [mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, mul_one]
    conv_lhs => rw [hmul]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht α),
      Real.mul_rpow (abs_nonneg _) (Real.rpow_pos_of_pos ht α).le, mul_comm,
      ← Real.rpow_mul ht.le]
  let W1 : ℝ → ℝ := fun w ↦ |w| ^ (μ - 1) * Φ w
  let W2 : ℝ → ℝ := fun w ↦ |w| ^ μ * Φ w
  have hW1_2 : ContDiffAt ℝ 2 W1 z := (contDiffAt_abs_rpow (μ - 1) hz).mul hΦ
  have hW2_2 : ContDiffAt ℝ 2 W2 z := (contDiffAt_abs_rpow μ hz).mul hΦ
  have hspace1 :
      deriv (fun y ↦ |y| ^ (μ - 1) * ρBar y t) xBar = t ^ (-α - 1) * deriv W1 z := by
    have hfun : (fun y ↦ |y| ^ (μ - 1) * ρBar y t) =
        fun y ↦ t ^ (α * (μ - 1) - α) * W1 (c * y) := by
      ext y
      simp only [W1, hAnsatz y t, hrpow_t (μ - 1) y, c]
      dsimp only [α]
      rw [mul_comm y (t ^ (-α)), ← mul_assoc,
        mul_right_comm (t ^ (α * (μ - 1))) (|t ^ (-α) * y| ^ (μ - 1)) (t ^ (-α)),
        ← Real.rpow_add ht, mul_assoc]
      congr 2
    have hW1_diff : DifferentiableAt ℝ W1 (c * xBar) := by
      simpa [z, mul_comm] using hW1_2.differentiableAt (by decide)
    have hcomp : DifferentiableAt ℝ (fun y ↦ W1 (c * y)) xBar := by
      have hmul : HasDerivAt (fun y : ℝ ↦ c * y) c xBar := by
        simpa using (hasDerivAt_id xBar).const_mul c
      exact (hW1_diff.hasDerivAt.comp xBar hmul).differentiableAt
    rw [hfun, deriv_const_mul _ hcomp, deriv_comp_const_mul hW1_diff, ← mul_assoc]
    have hexp : t ^ (α * (μ - 1) - α) * c = t ^ (-α - 1) := by
      dsimp only [c]
      rw [← Real.rpow_add ht]
      congr 1; linarith
    rw [hexp]
    congr 1
    dsimp only [z]; ring_nf
  have hW2_ev : ∀ᶠ y in 𝓝 xBar, DifferentiableAt ℝ W2 (c * y) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ c * y) xBar :=
      (continuous_const.mul continuous_id).continuousAt
    have hW2_z : ContDiffAt ℝ 1 W2 (c * xBar) := by
      simpa [z, mul_comm] using hW2_2.of_le one_le_two
    exact hcont.eventually (contDiffAt_one_eventually_differentiableAt hW2_z)
  have hspace2 :
      deriv (deriv (fun y ↦ |y| ^ μ * ρBar y t)) xBar =
        t ^ (-α - 1) * deriv (deriv W2) z := by
    have hfun : (fun y ↦ |y| ^ μ * ρBar y t) = fun y ↦ t ^ (α * μ - α) * W2 (c * y) := by
      ext y
      simp only [W2, hAnsatz y t, hrpow_t μ y, c]
      dsimp only [α]
      rw [mul_comm y (t ^ (-α)), ← mul_assoc,
        mul_right_comm (t ^ (α * μ)) (|t ^ (-α) * y| ^ μ) (t ^ (-α)),
        ← Real.rpow_add ht, mul_assoc]
      congr 2
    have hev :
        (deriv (fun y ↦ |y| ^ μ * ρBar y t)) =ᶠ[𝓝 xBar]
          (fun y ↦ t ^ (α * μ - 2 * α) * deriv W2 (c * y)) := by
      filter_upwards [hW2_ev] with y hW2y
      have hcomp : DifferentiableAt ℝ (fun w ↦ W2 (c * w)) y := by
        have hmul : HasDerivAt (fun w : ℝ ↦ c * w) c y := by
          simpa using (hasDerivAt_id y).const_mul c
        exact (hW2y.hasDerivAt.comp y hmul).differentiableAt
      rw [hfun, deriv_const_mul _ hcomp, deriv_comp_const_mul hW2y, ← mul_assoc]
      have hexp : t ^ (α * μ - α) * c = t ^ (α * μ - 2 * α) := by
        dsimp only [c]
        rw [← Real.rpow_add ht]
        congr 1; ring
      rw [hexp]
    have hW2d_diff : DifferentiableAt ℝ (deriv W2) (c * xBar) := by
      simpa [z, mul_comm] using contDiffAt_two_deriv_differentiableAt hW2_2
    have hcomp2 : DifferentiableAt ℝ (fun y ↦ deriv W2 (c * y)) xBar := by
      have hmul : HasDerivAt (fun y : ℝ ↦ c * y) c xBar := by
        simpa using (hasDerivAt_id xBar).const_mul c
      exact (hW2d_diff.hasDerivAt.comp xBar hmul).differentiableAt
    rw [hev.deriv_eq, deriv_const_mul _ hcomp2, deriv_comp_const_mul hW2d_diff, ← mul_assoc]
    have hexp : t ^ (α * μ - 2 * α) * c = t ^ (-α - 1) := by
      dsimp only [c]
      rw [← Real.rpow_add ht]
      congr 1; linarith
    rw [hexp]
    congr 1
    dsimp only [z]; ring_nf
  have hode_deriv :
      deriv (similarityLhs a b μ Φ) z =
        b * deriv (deriv W2) z + (α * Φ z + α * z * deriv Φ z) - a * deriv W1 z := by
    have heq : similarityLhs a b μ Φ =
        fun w ↦ b * deriv W2 w + ((α * w) * Φ w - a * W1 w) := by
      ext w
      simp only [similarityLhs_apply, W1, W2, α]
      ring
    have hW2d_z : DifferentiableAt ℝ (deriv W2) z := contDiffAt_two_deriv_differentiableAt hW2_2
    have hW1_z : DifferentiableAt ℝ W1 z := hW1_2.differentiableAt (by decide)
    have hlin : HasDerivAt (fun w : ℝ ↦ α * w) α z := by
      simpa using (hasDerivAt_id z).const_mul α
    rw [heq,
      deriv_add_of_diff (fun w ↦ b * deriv W2 w) (fun w ↦ (α * w) * Φ w - a * W1 w)
        (hW2d_z.const_mul b) ((hlin.differentiableAt.mul hΦ_diff).sub (hW1_z.const_mul a)),
      deriv_const_mul b hW2d_z,
      deriv_sub_of_diff (fun w ↦ (α * w) * Φ w) (fun w ↦ a * W1 w)
        (hlin.differentiableAt.mul hΦ_diff) (hW1_z.const_mul a),
      deriv_mul_of_diff (fun w ↦ α * w) Φ hlin.differentiableAt hΦ_diff,
      hlin.deriv, deriv_const_mul a hW1_z]
    ring
  rw [htime, hode_deriv]
  simp only [reducedFokkerPlanckRhs_apply]
  rw [hspace1, hspace2]
  dsimp only [α, z, c]
  ring

/-! ### Section 3.1: Exact Similarity Profile and Exact PDF (`μ ≠ 2`) -/

/-- **Exact solution of the similarity ODE** (Section 3.1, Eq. `Phi`).
For `b ≠ 0`, `μ ≠ 2`, and `z ≠ 0`, `similarityProfile a b μ C` solves
`similarityLhs a b μ Φ z = 0`. -/
theorem similarityProfile_solves_ode (a b μ C z : ℝ)
    (hb : b ≠ 0) (hμ : μ ≠ 2) (hz : z ≠ 0) :
    similarityLhs a b μ (similarityProfile a b μ C) z = 0 := by
  have h2μ : 2 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  have habs_pos : 0 < |z| := abs_pos.mpr hz
  let s := signReal z
  let p := a / b * s
  let E : ℝ → ℝ := fun y ↦ Real.exp (-|y| ^ (2 - μ) / (b * (2 - μ) ^ 2))
  have hloc :
      (fun y ↦ |y| ^ μ * similarityProfile a b μ C y) =ᶠ[𝓝 z]
        (fun y ↦ (C / b) * (|y| ^ p * E y)) := by
    have hne : ∀ᶠ y in 𝓝 z, y ≠ 0 := continuousAt_id.eventually_ne hz
    filter_upwards [signReal_eventuallyEq hz, hne] with y hsy hy
    simp only [similarityProfile_apply, hsy, p, E]
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    calc
      |y| ^ μ * (C * (|y| ^ (a / b * s - μ) / b) * Real.exp (-|y| ^ (2 - μ) / (b * (2 - μ) ^ 2)))
        = (C / b) * ((|y| ^ μ * |y| ^ (a / b * s - μ)) *
            Real.exp (-|y| ^ (2 - μ) / (b * (2 - μ) ^ 2))) := by ring
      _ = (C / b) * (|y| ^ (a / b * s) * Real.exp (-|y| ^ (2 - μ) / (b * (2 - μ) ^ 2))) := by
          rw [← Real.rpow_add hy_pos]
          congr 3; ring
  have hp_deriv : HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |z| ^ (p - 1) * s) z :=
    hasDerivAt_abs_rpow_of_ne_zero p hz
  have hE_inner : HasDerivAt (fun y : ℝ ↦ -|y| ^ (2 - μ) / (b * (2 - μ) ^ 2))
      (-((2 - μ) * |z| ^ (2 - μ - 1) * s) / (b * (2 - μ) ^ 2)) z :=
    ((hasDerivAt_abs_rpow_of_ne_zero (2 - μ) hz).neg).div_const _
  have hE_deriv : HasDerivAt E
      (E z * (-((2 - μ) * |z| ^ (2 - μ - 1) * s) / (b * (2 - μ) ^ 2))) z :=
    Real.hasDerivAt_exp _ |>.comp z hE_inner
  have hprod_deriv : HasDerivAt (fun y ↦ (C / b) * (|y| ^ p * E y))
      ((C / b) * ((p * |z| ^ (p - 1) * s) * E z +
        |z| ^ p * (E z * (-((2 - μ) * |z| ^ (2 - μ - 1) * s) / (b * (2 - μ) ^ 2))))) z :=
    (hp_deriv.mul hE_deriv).const_mul (C / b)
  have hs2 : s ^ 2 = 1 := signReal_sq_of_ne_zero hz
  have hzs : |z| * s = z := abs_mul_signReal z
  have hrpow_a : |z| ^ (p - 1) = |z| ^ (μ - 1) * |z| ^ (p - μ) := by
    rw [← Real.rpow_add habs_pos]
    congr 1; ring
  have hrpow_b : |z| ^ p * |z| ^ (2 - μ - 1) * s = z * |z| ^ (p - μ) := by
    have h1 : |z| ^ p * |z| ^ (2 - μ - 1) = |z| * |z| ^ (p - μ) := by
      rw [← Real.rpow_add habs_pos]
      conv_rhs => lhs; rw [← Real.rpow_one |z|]
      rw [← Real.rpow_add habs_pos]
      congr 1; ring
    rw [h1, mul_assoc, mul_comm (|z| ^ (p - μ)) s, ← mul_assoc, hzs]
  simp only [similarityLhs_apply]
  rw [hloc.deriv_eq, hprod_deriv.deriv]
  simp only [similarityProfile_apply]
  dsimp only [p, E]
  rw [hrpow_a]
  have hcancel :
      b * ((C / b) * (a / b * s * (|z| ^ (μ - 1) * |z| ^ (a / b * s - μ)) * s *
            Real.exp (-|z| ^ (2 - μ) / (b * (2 - μ) ^ 2)) +
          |z| ^ (a / b * s) * (Real.exp (-|z| ^ (2 - μ) / (b * (2 - μ) ^ 2)) *
            (-((2 - μ) * |z| ^ (2 - μ - 1) * s) / (b * (2 - μ) ^ 2))))) =
        (a * |z| ^ (μ - 1) * s ^ 2 - z / (2 - μ)) *
          (C * (|z| ^ (a / b * s - μ) / b) * Real.exp (-|z| ^ (2 - μ) / (b * (2 - μ) ^ 2))) := by
    have hrearr :
        |z| ^ (a / b * s) * (Real.exp (-|z| ^ (2 - μ) / (b * (2 - μ) ^ 2)) *
          (-((2 - μ) * |z| ^ (2 - μ - 1) * s) / (b * (2 - μ) ^ 2))) =
        -((2 - μ) * (|z| ^ (a / b * s) * |z| ^ (2 - μ - 1) * s) / (b * (2 - μ) ^ 2)) *
          Real.exp (-|z| ^ (2 - μ) / (b * (2 - μ) ^ 2)) := by ring
    rw [hrearr]
    have hrpow_b' : |z| ^ (a / b * s) * |z| ^ (2 - μ - 1) * s = z * |z| ^ (a / b * s - μ) :=
      hrpow_b
    rw [hrpow_b']
    field_simp [hb, h2μ]
    ring
  rw [hcancel, hs2]
  dsimp only [s]
  ring

/-- Factorization of `similarityPdf` in terms of `similarityProfile` for `s > 0`
(Section 3.1, Eqs. `Phi` & `eq1D3`). -/
theorem similarityPdf_eq_similarityProfile (a b μ C : ℝ) (D G : ℝ → ℝ) (y s : ℝ) (hs : 0 < s) :
    similarityPdf a b μ C D G y s =
      s ^ (-(1 / (2 - μ))) * similarityProfile a b μ C (G y * s ^ (-(1 / (2 - μ)))) / D y := by
  let α := 1 / (2 - μ)
  have hc : 0 < s ^ (-α) := Real.rpow_pos_of_pos hs (-α)
  have hsign : signReal (G y * s ^ (-α)) = signReal (G y) := by
    rcases lt_trichotomy (G y) 0 with hneg | hzero | hpos
    · rw [signReal_of_neg (mul_neg_of_neg_of_pos hneg hc), signReal_of_neg hneg]
    · simp [hzero]
    · rw [signReal_of_pos (mul_pos hpos hc), signReal_of_pos hpos]
  have habs : |G y * s ^ (-α)| = |G y| * s ^ (-α) := by
    rw [abs_mul, abs_of_pos hc]
  have hrpow1 :
      s ^ (-α) * (|G y| * s ^ (-α)) ^ (a / b * signReal (G y) - μ) =
        |G y| ^ (a / b * signReal (G y) - μ) *
          (s ^ ((1 - μ + a / b * signReal (G y)) / (2 - μ)))⁻¹ := by
    rw [Real.mul_rpow (abs_nonneg _) hc.le, mul_left_comm,
      ← Real.rpow_mul hs.le (-α) (a / b * signReal (G y) - μ),
      ← Real.rpow_add hs, ← Real.rpow_neg hs.le]
    congr 2
    dsimp only [α]
    ring
  have hrpow2 :
      -(|G y| * s ^ (-α)) ^ (2 - μ) / (b * (2 - μ) ^ 2) =
        -|G y| ^ (2 - μ) / (b * (2 - μ) ^ 2 * s) := by
    by_cases h2μ : 2 - μ = 0
    · simp [α, h2μ]
    · rw [Real.mul_rpow (abs_nonneg _) hc.le, ← Real.rpow_mul hs.le]
      have hexp : -α * (2 - μ) = -1 := by
        dsimp only [α]
        field_simp [h2μ]
      rw [hexp, Real.rpow_neg_one]
      simp only [div_eq_mul_inv, mul_inv]
      ring
  simp only [similarityPdf_apply, similarityProfile_apply]
  change _ = s ^ (-α) *
    (C * (|G y * s ^ (-α)| ^ (a / b * signReal (G y * s ^ (-α)) - μ) / b) *
      Real.exp (-|G y * s ^ (-α)| ^ (2 - μ) / (b * (2 - μ) ^ 2))) / D y
  rw [hsign, habs, hrpow2]
  calc
    C * (|G y| ^ (a / b * signReal (G y) - μ) /
          (b * D y * s ^ ((1 - μ + a / b * signReal (G y)) / (2 - μ)))) *
        Real.exp (-|G y| ^ (2 - μ) / (b * (2 - μ) ^ 2 * s))
      = C * ((|G y| ^ (a / b * signReal (G y) - μ) *
            (s ^ ((1 - μ + a / b * signReal (G y)) / (2 - μ)))⁻¹) / b) *
          Real.exp (-|G y| ^ (2 - μ) / (b * (2 - μ) ^ 2 * s)) / D y := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ = s ^ (-α) *
          (C * ((|G y| * s ^ (-α)) ^ (a / b * signReal (G y) - μ) / b) *
            Real.exp (-|G y| ^ (2 - μ) / (b * (2 - μ) ^ 2 * s))) / D y := by
        rw [← hrpow1]
        ring

/-- **Exact similarity solution of the Fokker-Planck PDE** (Section 3.1, Eq. `eq1D3`).
For `b ≠ 0`, `μ ≠ 2`, `t > 0`, `G(x) ≠ 0`, `D(x) ≠ 0`, and `G'(y) = 1 / D(y)` near `x` with
`D` smooth (`C^2`), `similarityPdf a b μ C D G` satisfies `∂_t ρ = fokkerPlanckRhs` at `(x, t)`. -/
theorem similarityPdf_solves_fokkerPlanck (a b μ C : ℝ) (D G : ℝ → ℝ) (x t : ℝ)
    (hb : b ≠ 0) (hμ : μ ≠ 2) (ht : 0 < t) (hGx : G x ≠ 0) (hDx : D x ≠ 0)
    (hG : ∀ᶠ y in 𝓝 x, HasDerivAt G (1 / D y) y) (hD : ContDiffAt ℝ 2 D x) :
    deriv (similarityPdf a b μ C D G x) t =
      fokkerPlanckRhs a b μ D G (similarityPdf a b μ C D G) x t := by
  let α := 1 / (2 - μ)
  let Φ := similarityProfile a b μ C
  let ρBar : ℝ → ℝ → ℝ := fun u s ↦ s ^ (-α) * Φ (u * s ^ (-α))
  let z := G x * t ^ (-α)
  have hc : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht (-α)
  have hz : z ≠ 0 := mul_ne_zero hGx hc.ne'
  have hΦ2 : ContDiffAt ℝ 2 Φ z := contDiffAt_similarityProfile a b μ C hz
  have hode_ev : (similarityLhs a b μ Φ) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := by
    have hne : ∀ᶠ w in 𝓝 z, w ≠ 0 := continuousAt_id.eventually_ne hz
    filter_upwards [hne] with w hw
    exact similarityProfile_solves_ode a b μ C w hb hμ hw
  have hode_deriv : deriv (similarityLhs a b μ Φ) z = 0 := by
    rw [hode_ev.deriv_eq, deriv_const]
  have hpde_bar : deriv (ρBar (G x)) t = reducedFokkerPlanckRhs a b μ ρBar (G x) t := by
    have hred := similarity_reduction_ode a b μ (G x) t Φ ρBar hμ ht hGx (fun _ _ ↦ rfl) hΦ2
    rw [hode_deriv, mul_zero] at hred
    exact sub_eq_zero.mp hred
  have htime_rel : deriv (similarityPdf a b μ C D G x) t = deriv (ρBar (G x)) t / D x := by
    have hev : similarityPdf a b μ C D G x =ᶠ[𝓝 t] fun s ↦ ρBar (G x) s / D x := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact similarityPdf_eq_similarityProfile a b μ C D G x s hs
    rw [hev.deriv_eq, deriv_div_const]
  have hρ_ev : ∀ᶠ y in 𝓝 x, similarityPdf a b μ C D G y t = ρBar (G y) t / D y :=
    Eventually.of_forall fun y ↦ similarityPdf_eq_similarityProfile a b μ C D G y t ht
  have hρBar_space : ContDiffAt ℝ 2 (fun u ↦ ρBar u t) (G x) := by
    have hlin : ContDiffAt ℝ 2 (fun u : ℝ ↦ u * t ^ (-α)) (G x) :=
      contDiffAt_id.mul contDiffAt_const
    exact contDiffAt_const.mul (hΦ2.comp (G x) hlin)
  rw [htime_rel, hpde_bar,
    changeOfVariables_fokkerPlanck a b μ D G (similarityPdf a b μ C D G) ρBar x t
      hGx hDx hG hρ_ev hρBar_space hD]

end

end Papers.arxiv_2303_03188
