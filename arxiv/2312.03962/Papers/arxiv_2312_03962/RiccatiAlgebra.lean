module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.ImkellerLedererODE
public import Papers.arxiv_2312_03962.RadialBounds

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Riccati-Tangent Operators and First-Step Adjoint Estimates

Deterministic calculus and algebraic core of the first-step adjoint method in Riccati (`z = tan ψ`)
coordinates for the stochastic Hopf bifurcation normal form (`arXiv:2312.03962`, Sections 6.1–6.2):
1. **Riccati-tangent generator `hopfLr`, `hopfLz`, `hopfLrz` and polar chain rule**.
2. **First adjoint function `hopfAdjointFz`, scaling `hopfScaleA`, and error bounds**.

## Main declarations
- `Papers.«arxiv-2312.03962».hopfLr`, `Papers.«arxiv-2312.03962».hopfLz`,
  `Papers.«arxiv-2312.03962».hopfLrz`, `Papers.«arxiv-2312.03962».hopfLz_eq_polar_tan`,
  `Papers.«arxiv-2312.03962».hopfLrz_eq_polar_tan`.
- `Papers.«arxiv-2312.03962».hopfScaleA`, `Papers.«arxiv-2312.03962».hopfAdjointFzConst`,
  `Papers.«arxiv-2312.03962».hopfAdjointFz` ,
  `Papers.«arxiv-2312.03962».hopfQz_sub_hopfLz_eq_rescaled` ,
  `Papers.«arxiv-2312.03962».abs_hopfQz_sub_hopfLz_hopfAdjointFz_le`,
  `Papers.«arxiv-2312.03962».abs_hopfLr_hopfAdjointFz_le`,
  `Papers.«arxiv-2312.03962».abs_hopfQz_sub_hopfLrz_hopfAdjointFz_le`.

## Source correspondence
- Section `\ref{sec tangent}`, `\eqref{z}`, `\eqref{F}`, Lemmas `\ref{lem QLFz}`,
  `\ref{lem QLF est}`, `\ref{lem LRF}`, Proposition `\ref{prop QLF}`.

## Formalization notes
None.
-/
@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2312_03962

/-! ### 1. Riccati-tangent operators `hopfLr`, `hopfLz`, `hopfLrz` and polar chain rule -/

/-- Radial diffusion generator component
`L_r F(r, z) = (μ r - a r³ + σ² / (2 r)) ∂_r F(r, z) + (σ² / 2) ∂²_r F(r, z)`. -/
def hopfLr (μ a σ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv (fun r' ↦ F r' z) r +
    (σ ^ 2 / 2) * deriv (deriv (fun r' ↦ F r' z)) r

/-- Definitional expansion of `hopfLr`. -/
theorem hopfLr_def (μ a σ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) :
    hopfLr μ a σ F r z = (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv (fun r' ↦ F r' z) r +
      (σ ^ 2 / 2) * deriv (deriv (fun r' ↦ F r' z)) r := rfl

@[simp, grind =]
theorem hopfLr_apply (μ a σ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) :
    hopfLr μ a σ F r z = (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv (fun r' ↦ F r' z) r +
      (σ ^ 2 / 2) * deriv (deriv (fun r' ↦ F r' z)) r := rfl

/-- Riccati-tangent angular diffusion generator component
`L_z F(r, z) = (r² (2 b + 2 a z) + (σ² / r²) (1 + z²) z) ∂_z F + (σ² / (2 r²)) (1 + z²)² ∂²_z F`. -/
def hopfLz (a b σ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  (r ^ 2 * (2 * b + 2 * a * z) + (σ ^ 2 / r ^ 2) * (1 + z ^ 2) * z) * deriv (F r) z +
    (σ ^ 2 / (2 * r ^ 2)) * (1 + z ^ 2) ^ 2 * deriv (deriv (F r)) z

/-- Definitional expansion of `hopfLz`. -/
theorem hopfLz_def (a b σ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) :
    hopfLz a b σ F r z =
      (r ^ 2 * (2 * b + 2 * a * z) + (σ ^ 2 / r ^ 2) * (1 + z ^ 2) * z) * deriv (F r) z +
        (σ ^ 2 / (2 * r ^ 2)) * (1 + z ^ 2) ^ 2 * deriv (deriv (F r)) z := rfl

@[simp, grind =]
theorem hopfLz_apply (a b σ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) :
    hopfLz a b σ F r z =
      (r ^ 2 * (2 * b + 2 * a * z) + (σ ^ 2 / r ^ 2) * (1 + z ^ 2) * z) * deriv (F r) z +
        (σ ^ 2 / (2 * r ^ 2)) * (1 + z ^ 2) ^ 2 * deriv (deriv (F r)) z := rfl

/-- Full `(r, z)` Riccati-tangent diffusion generator `L F(r, z) = L_r F(r, z) + L_z F(r, z)`. -/
def hopfLrz (μ a b σ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  hopfLr μ a σ F r z + hopfLz a b σ F r z

/-- Definitional expansion of `hopfLrz`. -/
theorem hopfLrz_def (μ a b σ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) :
    hopfLrz μ a b σ F r z = hopfLr μ a σ F r z + hopfLz a b σ F r z := rfl

@[simp, grind =]
theorem hopfLrz_apply (μ a b σ : ℝ) (F : ℝ → ℝ → ℝ) (r z : ℝ) :
    hopfLrz μ a b σ F r z = hopfLr μ a σ F r z + hopfLz a b σ F r z := rfl

private lemma hasDerivAt_tan_one_add_sq {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    HasDerivAt Real.tan (1 + Real.tan θ ^ 2) θ := by
  refine (Real.hasDerivAt_tan hθ).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]; field_simp [hθ]; linarith [Real.sin_sq_add_cos_sq θ]

/-- Polar-to-tangent chain rule transforming the `θ`-generator on `θ' ↦ F r (tan θ')` into
`hopfLz a b σ F r (tan θ)` wherever `cos θ ≠ 0` and `F r` is `C²` at `tan θ`. -/
theorem hopfLz_eq_polar_tan (a b σ r : ℝ) {θ : ℝ} (hθ : Real.cos θ ≠ 0)
    {F : ℝ → ℝ → ℝ} (hF : ContDiffAt ℝ 2 (F r) (Real.tan θ)) :
    2 * r ^ 2 * Real.cos θ * (b * Real.cos θ + a * Real.sin θ) *
        deriv (fun θ' ↦ F r (Real.tan θ')) θ +
      (σ ^ 2 / (2 * r ^ 2)) * deriv (deriv (fun θ' ↦ F r (Real.tan θ'))) θ =
      hopfLz a b σ F r (Real.tan θ) := by
  set g : ℝ → ℝ := F r
  set z : ℝ := Real.tan θ
  have hcos_ev : ∀ᶠ θ' in 𝓝 θ, Real.cos θ' ≠ 0 :=
    (isOpen_ne.preimage Real.continuous_cos).mem_nhds hθ
  have hg_ev : ∀ᶠ θ' in 𝓝 θ, ContDiffAt ℝ 2 g (Real.tan θ') :=
    (Real.hasDerivAt_tan hθ).continuousAt.tendsto.eventually (hF.eventually (by simp))
  have hd1_at : ∀ θ' : ℝ, Real.cos θ' ≠ 0 → ContDiffAt ℝ 2 g (Real.tan θ') →
      HasDerivAt (fun s ↦ g (Real.tan s)) (deriv g (Real.tan θ') * (1 + Real.tan θ' ^ 2)) θ' :=
    fun θ' hc hg' ↦ ((hg'.differentiableAt (by simp)).hasDerivAt).comp θ'
      (hasDerivAt_tan_one_add_sq hc)
  have hd1 : deriv (fun θ' ↦ g (Real.tan θ')) θ = deriv g z * (1 + z ^ 2) :=
    (hd1_at θ hθ hF).deriv
  have hd1_ev : deriv (fun θ' ↦ g (Real.tan θ')) =ᶠ[𝓝 θ]
      fun θ' ↦ deriv g (Real.tan θ') * (1 + Real.tan θ' ^ 2) := by
    filter_upwards [hcos_ev, hg_ev] with θ' hc hg' using (hd1_at θ' hc hg').deriv
  have hdg : HasDerivAt (deriv g) (deriv (deriv g) (Real.tan θ)) (Real.tan θ) :=
    ((hF.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have htan : HasDerivAt Real.tan (1 + z ^ 2) θ := hasDerivAt_tan_one_add_sq hθ
  have hd_dg := hdg.comp θ htan
  have htan_sq : HasDerivAt (fun θ' ↦ 1 + Real.tan θ' ^ 2) (2 * z * (1 + z ^ 2)) θ := by
    refine (((hasDerivAt_pow 2 z).comp θ htan).const_add 1).congr_deriv ?_
    dsimp only [z]; ring
  have hprod : HasDerivAt (fun θ' ↦ deriv g (Real.tan θ') * (1 + Real.tan θ' ^ 2))
      (deriv (deriv g) z * (1 + z ^ 2) * (1 + z ^ 2) + deriv g z * (2 * z * (1 + z ^ 2))) θ :=
    hd_dg.mul htan_sq
  have hd2 : deriv (deriv (fun θ' ↦ g (Real.tan θ'))) θ =
      (1 + z ^ 2) ^ 2 * deriv (deriv g) z + 2 * (1 + z ^ 2) * z * deriv g z := by
    rw [hd1_ev.deriv_eq, hprod.deriv]; ring
  have htrig : 2 * r ^ 2 * Real.cos θ * (b * Real.cos θ + a * Real.sin θ) * (1 + z ^ 2) =
      r ^ 2 * (2 * b + 2 * a * z) := by
    have hz : z = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
    have hsec : 1 + z ^ 2 = 1 / Real.cos θ ^ 2 := by
      rw [hz]; field_simp [hθ]; linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsec, hz]; field_simp [hθ]
  rw [hd1, hd2, hopfLz_apply]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hlin : 2 * r ^ 2 * Real.cos θ * (b * Real.cos θ + a * Real.sin θ) *
        (deriv g z * (1 + z ^ 2)) = r ^ 2 * (2 * b + 2 * a * z) * deriv g z := by
      linear_combination deriv g z * htrig
    rw [hlin]; dsimp only [g, z]; field_simp [hr0]; ring

/-- Full polar-to-tangent generator identity transforming the `(r, θ)` generator of
`(r', θ') ↦ F r' (tan θ')` into `hopfLrz μ a b σ F r (tan θ)` wherever `cos θ ≠ 0` and
`Function.uncurry F` is `C²` at `(r, tan θ)`. -/
theorem hopfLrz_eq_polar_tan (μ a b σ r : ℝ) {θ : ℝ} (hθ : Real.cos θ ≠ 0)
    {F : ℝ → ℝ → ℝ} (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, Real.tan θ)) :
    (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv (fun r' ↦ F r' (Real.tan θ)) r +
      (σ ^ 2 / 2) * deriv (deriv (fun r' ↦ F r' (Real.tan θ))) r +
      (2 * r ^ 2 * Real.cos θ * (b * Real.cos θ + a * Real.sin θ) *
          deriv (fun θ' ↦ F r (Real.tan θ')) θ +
        (σ ^ 2 / (2 * r ^ 2)) * deriv (deriv (fun θ' ↦ F r (Real.tan θ'))) θ) =
      hopfLrz μ a b σ F r (Real.tan θ) := by
  have hFz : ContDiffAt ℝ 2 (F r) (Real.tan θ) :=
    hF.comp (Real.tan θ) (contDiffAt_const.prodMk contDiffAt_id)
  rw [hopfLz_eq_polar_tan a b σ r hθ hFz, hopfLrz_apply, hopfLr_apply]

/-! ### 2. First adjoint function `hopfAdjointFz`, scaling factor `hopfScaleA`, and error bounds -/

/-- Radial shear-scaling factor `A(r) = (2 b r⁴ / σ²)^{1/3}`. -/
def hopfScaleA (b σ r : ℝ) : ℝ := (2 * b * r ^ 4 / σ ^ 2) ^ ((1 : ℝ) / 3)

/-- Definitional expansion of `hopfScaleA`. -/
theorem hopfScaleA_def (b σ r : ℝ) :
    hopfScaleA b σ r = (2 * b * r ^ 4 / σ ^ 2) ^ ((1 : ℝ) / 3) := rfl

@[simp, grind =]
theorem hopfScaleA_zero_right (b σ : ℝ) : hopfScaleA b σ 0 = 0 := by
  rw [hopfScaleA_def]; norm_num

/-- Strict positivity of `hopfScaleA b σ r` for `0 < b`, `0 < σ`, `0 < r`. -/
theorem hopfScaleA_pos {b σ r : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) :
    0 < hopfScaleA b σ r := by
  rw [hopfScaleA_def]; positivity

/-- Cube identity `(hopfScaleA b σ r)³ = 2 b r⁴ / σ²` for `0 ≤ b`. -/
theorem hopfScaleA_pow_three {b : ℝ} (hb : 0 ≤ b) (σ r : ℝ) :
    hopfScaleA b σ r ^ 3 = 2 * b * r ^ 4 / σ ^ 2 := by
  rw [hopfScaleA_def, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num

/-- Factored `r^{4/3}` representation of `hopfScaleA` for `0 ≤ b` and `0 ≤ r`. -/
theorem hopfScaleA_eq_mul_rpow {b r : ℝ} (hb : 0 ≤ b) (σ : ℝ) (hr : 0 ≤ r) :
    hopfScaleA b σ r = (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3) * r ^ ((4 : ℝ) / 3) := by
  rw [hopfScaleA_def, show 2 * b * r ^ 4 / σ ^ 2 = (2 * b / σ ^ 2) * r ^ 4 by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r 4, ← Real.rpow_mul hr]
  norm_num

/-- Smoothness (`C^∞`) of `hopfScaleA b σ` on `(0, ∞)`. -/
theorem contDiffOn_hopfScaleA (b σ : ℝ) : ContDiffOn ℝ ∞ (hopfScaleA b σ) (Set.Ioi 0) := by
  by_cases hbs : b = 0 ∨ σ = 0
  · have hzero : hopfScaleA b σ = fun _ ↦ 0 := by
      ext r; rw [hopfScaleA_def]; rcases hbs with rfl | rfl <;> norm_num
    rw [hzero]; exact contDiffOn_const
  · push Not at hbs
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have harg_ne : 2 * b * r ^ 4 / σ ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hbs.1) (pow_ne_zero 4 hr0.ne'))
        (pow_ne_zero 2 hbs.2)
    have hpoly : ContDiffAt ℝ ∞ (fun r' : ℝ ↦ 2 * b * r' ^ 4 / σ ^ 2) r := by fun_prop
    exact ((Real.contDiffAt_rpow_const_of_ne harg_ne).comp r hpoly).contDiffWithinAt

/-- Scaling identity `2 b r² / A(r) = (2 b σ r)^{2/3}` for `0 < b`, `0 < σ`, `0 < r`. -/
theorem two_mul_div_hopfScaleA {b σ r : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) :
    2 * b * r ^ 2 / hopfScaleA b σ r = (2 * b * σ * r) ^ ((2 : ℝ) / 3) := by
  have hA : 0 < hopfScaleA b σ r := hopfScaleA_pos hb hσ hr
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp ?_
  rw [div_pow, hopfScaleA_pow_three hb.le σ r,
    ← Real.rpow_natCast ((2 * b * σ * r) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity),
    show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [hb.ne', hσ.ne', hr.ne']

/-- Scaling identity `σ² A(r)² / r² = (2 b σ r)^{2/3}` for `0 < b`, `0 < σ`, `0 < r`. -/
theorem sq_mul_hopfScaleA_sq_div_sq {b σ r : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) :
    σ ^ 2 * hopfScaleA b σ r ^ 2 / r ^ 2 = (2 * b * σ * r) ^ ((2 : ℝ) / 3) := by
  have hA : 0 < hopfScaleA b σ r := hopfScaleA_pos hb hσ hr
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp ?_
  rw [div_pow, mul_pow, show (hopfScaleA b σ r ^ 2) ^ 3 = (hopfScaleA b σ r ^ 3) ^ 2 by ring,
    hopfScaleA_pow_three hb.le σ r,
    ← Real.rpow_natCast ((2 * b * σ * r) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity),
    show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [hσ.ne', hr.ne']

/-- Scaling identity `r² / A(r) = σ r^{2/3} / (2 b σ)^{1/3}` for `0 < b`, `0 < σ`, `0 < r`. -/
theorem sq_div_hopfScaleA {b σ r : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) :
    r ^ 2 / hopfScaleA b σ r = σ * r ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) := by
  have hA : 0 < hopfScaleA b σ r := hopfScaleA_pos hb hσ hr
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp ?_
  rw [div_pow, div_pow, mul_pow, hopfScaleA_pow_three hb.le σ r,
    ← Real.rpow_natCast (r ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hr.le,
    show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
    ← Real.rpow_natCast ((2 * b * σ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity),
    show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  field_simp [hb.ne', hσ.ne', hr.ne']

/-- Scaling identity `(2 b σ r)^{2/3} / A(r) = σ (2 b σ)^{1/3} / r^{2/3}` for `0 < b`,
`0 < σ`, `0 < r`. -/
theorem rpow_two_thirds_div_hopfScaleA {b σ r : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) :
    (2 * b * σ * r) ^ ((2 : ℝ) / 3) / hopfScaleA b σ r =
      σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / r ^ ((2 : ℝ) / 3) := by
  have hA : 0 < hopfScaleA b σ r := hopfScaleA_pos hb hσ hr
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp ?_
  rw [div_pow, div_pow, mul_pow, hopfScaleA_pow_three hb.le σ r,
    ← Real.rpow_natCast ((2 * b * σ * r) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity),
    show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
    ← Real.rpow_natCast ((2 * b * σ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity),
    show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast (r ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hr.le,
    show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [hb.ne', hσ.ne', hr.ne']

private lemma sq_mul_hopfScaleA_div_sq {b σ r : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) :
    σ ^ 2 * hopfScaleA b σ r / r ^ 2 =
      σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / r ^ ((2 : ℝ) / 3) := by
  have hA : hopfScaleA b σ r ≠ 0 := (hopfScaleA_pos hb hσ hr).ne'
  rw [← rpow_two_thirds_div_hopfScaleA hb hσ hr, ← sq_mul_hopfScaleA_sq_div_sq hb hσ hr]
  field_simp [hA, hr.ne']

/-- Fréchet derivative `(4 / 3) * hopfScaleA b σ r / r` of `hopfScaleA b σ` for `0 ≤ b` and
`0 < r`. -/
theorem hasDerivAt_hopfScaleA {b r : ℝ} (hb : 0 ≤ b) (σ : ℝ) (hr : 0 < r) :
    HasDerivAt (hopfScaleA b σ) ((4 / 3) * hopfScaleA b σ r / r) r := by
  have heq : hopfScaleA b σ =ᶠ[𝓝 r]
      fun r' ↦ (2 * b / σ ^ 2) ^ ((1 : ℝ) / 3) * r' ^ ((4 : ℝ) / 3) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with r' hr'
      using hopfScaleA_eq_mul_rpow hb σ (le_of_lt hr')
  refine (((Real.hasDerivAt_rpow_const (p := (4 : ℝ) / 3) (Or.inl hr.ne')).const_mul
    ((2 * b / σ ^ 2) ^ ((1 : ℝ) / 3))).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hopfScaleA_eq_mul_rpow hb σ hr.le, show (4 : ℝ) / 3 - 1 = 4 / 3 - 1 from rfl,
    Real.rpow_sub hr, Real.rpow_one]
  ring

/-- Constant-`A` logarithmic Riccati adjoint profile
`F_A(z) = (1 / 2) log ((1 + z²) / (A² + 1 + z²))`. -/
def hopfAdjointFzConst (A z : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + z ^ 2) / (A ^ 2 + 1 + z ^ 2))

/-- Definitional expansion of `hopfAdjointFzConst`. -/
theorem hopfAdjointFzConst_def (A z : ℝ) :
    hopfAdjointFzConst A z = (1 / 2) * Real.log ((1 + z ^ 2) / (A ^ 2 + 1 + z ^ 2)) := rfl

@[simp, grind =]
theorem hopfAdjointFzConst_zero_left (z : ℝ) : hopfAdjointFzConst 0 z = 0 := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  simp [hopfAdjointFzConst_def, div_self hpos.ne']

/-- Polar-angle lift identity `hopfAdjointFzConst A (tan θ) = -(1/2) log (1 + A² cos² θ)`
wherever `cos θ ≠ 0`. -/
theorem hopfAdjointFzConst_tan (A : ℝ) {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    hopfAdjointFzConst A (Real.tan θ) = -(1 / 2) * Real.log (1 + A ^ 2 * Real.cos θ ^ 2) := by
  rw [hopfAdjointFzConst_def, Real.tan_eq_sin_div_cos]
  have h1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = 1 / Real.cos θ ^ 2 := by
    field_simp [hθ]; linarith [Real.sin_sq_add_cos_sq θ]
  have h2 : A ^ 2 + 1 + (Real.sin θ / Real.cos θ) ^ 2 =
      (1 + A ^ 2 * Real.cos θ ^ 2) / Real.cos θ ^ 2 := by
    rw [add_assoc, h1]; field_simp [hθ]; ring
  have hquot : (1 + (Real.sin θ / Real.cos θ) ^ 2) / (A ^ 2 + 1 + (Real.sin θ / Real.cos θ) ^ 2) =
      (1 + A ^ 2 * Real.cos θ ^ 2)⁻¹ := by
    rw [h1, h2]
    have hc2 : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ
    have hden : 1 + A ^ 2 * Real.cos θ ^ 2 ≠ 0 := by positivity
    field_simp [hc2, hden]
  rw [hquot, Real.log_inv]; ring

/-- Nonpositivity `hopfAdjointFzConst A z ≤ 0` and lower bound
`-(1 / 2) log (1 + A²) ≤ hopfAdjointFzConst A z`. -/
theorem bounds_hopfAdjointFzConst (A z : ℝ) :
    -(1 / 2) * Real.log (1 + A ^ 2) ≤ hopfAdjointFzConst A z ∧ hopfAdjointFzConst A z ≤ 0 := by
  rw [hopfAdjointFzConst_def]
  have h2 : 0 < A ^ 2 + 1 + z ^ 2 := by positivity
  have h3 : 0 < 1 + A ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hle : (1 + A ^ 2)⁻¹ ≤ (1 + z ^ 2) / (A ^ 2 + 1 + z ^ 2) := by
      rw [inv_eq_one_div, div_le_div_iff₀ h3 h2]; nlinarith [sq_nonneg A, sq_nonneg z]
    have hlog := Real.log_le_log (inv_pos.mpr h3) hle
    rw [Real.log_inv] at hlog; linarith
  · have hle : (1 + z ^ 2) / (A ^ 2 + 1 + z ^ 2) ≤ 1 :=
      (div_le_one h2).mpr (by linarith [sq_nonneg A])
    have hlog := Real.log_nonpos (by positivity) hle
    linarith

/-- Uniform-in-`z` bound `|hopfAdjointFzConst A z| ≤ (1 / 2) log (1 + A²)`. -/
theorem abs_hopfAdjointFzConst_le (A z : ℝ) :
    |hopfAdjointFzConst A z| ≤ (1 / 2) * Real.log (1 + A ^ 2) := by
  obtain ⟨hl, hu⟩ := bounds_hopfAdjointFzConst A z
  rw [abs_of_nonpos hu]; linarith

/-- First Riccati adjoint function `F(r, z) = (1 / 2) log ((1 + z²) / (A(r)² + 1 + z²))`
with `A(r) = hopfScaleA b σ r`. -/
def hopfAdjointFz (b σ r z : ℝ) : ℝ := hopfAdjointFzConst (hopfScaleA b σ r) z

/-- Definitional expansion of `hopfAdjointFz`. -/
theorem hopfAdjointFz_def (b σ r z : ℝ) :
    hopfAdjointFz b σ r z = hopfAdjointFzConst (hopfScaleA b σ r) z := rfl

/-- Logarithmic radial growth bound `|F(r, z)| ≤ (1 / 2) log (1 + (2 b / σ²)^{2/3} r^{8/3})`
for `0 ≤ b` and `0 ≤ r`. -/
theorem abs_hopfAdjointFz_le {b r : ℝ} (hb : 0 ≤ b) (σ : ℝ) (hr : 0 ≤ r) (z : ℝ) :
    |hopfAdjointFz b σ r z| ≤
      (1 / 2) * Real.log (1 + (2 * b / σ ^ 2) ^ ((2 : ℝ) / 3) * r ^ ((8 : ℝ) / 3)) := by
  rw [hopfAdjointFz_def]
  refine (abs_hopfAdjointFzConst_le _ z).trans_eq ?_
  rw [hopfScaleA_eq_mul_rpow hb σ hr, mul_pow,
    ← Real.rpow_natCast ((2 * b / σ ^ 2) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast (r ^ ((4 : ℝ) / 3)) 2, ← Real.rpow_mul hr]
  norm_num

/-- Smoothness (`C^∞`) of `hopfAdjointFz b σ` on `(0, ∞) × ℝ`. -/
theorem contDiffOn_hopfAdjointFz (b σ : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (hopfAdjointFz b σ)) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hA : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ hopfScaleA b σ p.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    (contDiffOn_hopfScaleA b σ).comp contDiffOn_fst (fun _ hp ↦ hp.1)
  have hnum : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 1 + p.2 ^ 2) (Set.Ioi 0 ×ˢ Set.univ) := by fun_prop
  have hden : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ hopfScaleA b σ p.1 ^ 2 + 1 + p.2 ^ 2)
      (Set.Ioi 0 ×ˢ Set.univ) := ((hA.pow 2).add contDiffOn_const).add (contDiffOn_snd.pow 2)
  have hquot : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ (1 + p.2 ^ 2) / (hopfScaleA b σ p.1 ^ 2 + 1 + p.2 ^ 2))
      (Set.Ioi 0 ×ˢ Set.univ) := hnum.div hden fun p _ ↦ by positivity
  exact contDiffOn_const.mul (hquot.log fun p _ ↦ by positivity)

private lemma hasDerivAt_hopfAdjointFzConst (A z : ℝ) :
    HasDerivAt (hopfAdjointFzConst A) (z / (1 + z ^ 2) - z / (A ^ 2 + 1 + z ^ 2)) z := by
  have heq : hopfAdjointFzConst A =
      fun x ↦ (1 / 2) * (Real.log (1 + x ^ 2) - Real.log (A ^ 2 + 1 + x ^ 2)) := by
    ext x; rw [hopfAdjointFzConst_def, Real.log_div (by positivity) (by positivity)]
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ A ^ 2 + 1 + x ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add (A ^ 2 + 1)
  exact (((h1.log (by positivity)).sub (h2.log (by positivity))).const_mul (1 / 2)).congr_deriv
    (by ring)

private lemma deriv2_hopfAdjointFzConst (A z : ℝ) :
    deriv (deriv (hopfAdjointFzConst A)) z =
      (1 - z ^ 2) / (1 + z ^ 2) ^ 2 - (A ^ 2 + 1 - z ^ 2) / (A ^ 2 + 1 + z ^ 2) ^ 2 := by
  rw [show deriv (hopfAdjointFzConst A) = fun x ↦ x / (1 + x ^ 2) - x / (A ^ 2 + 1 + x ^ 2) from
    funext fun x ↦ (hasDerivAt_hopfAdjointFzConst A x).deriv]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ A ^ 2 + 1 + x ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).const_add (A ^ 2 + 1)
  refine ((((hasDerivAt_id' z).div h1 (by positivity)).sub
    ((hasDerivAt_id' z).div h2 (by positivity))).congr_deriv ?_).deriv
  have hd1 : 1 + z ^ 2 ≠ 0 := by positivity
  have hd2 : A ^ 2 + 1 + z ^ 2 ≠ 0 := by positivity
  field_simp [hd1, hd2]; ring

/-- Exact identity for `Q(r, z) - L_z F_A(z)` at any constant parameter `A : ℝ`. -/
theorem hopfQz_sub_hopfLz_hopfAdjointFzConst (μ a b σ A r z : ℝ) :
    hopfQz μ a b r z - hopfLz a b σ (fun _ z' ↦ hopfAdjointFzConst A z') r z =
      2 * b * r ^ 2 * z / (A ^ 2 + 1 + z ^ 2) -
        A ^ 2 * σ ^ 2 * (1 + z ^ 2) * (A ^ 2 + 1 - z ^ 2) /
          (2 * r ^ 2 * (A ^ 2 + 1 + z ^ 2) ^ 2) +
        μ - a * r ^ 2 - 2 * a * r ^ 2 * (A ^ 2 + 1) / (A ^ 2 + 1 + z ^ 2) := by
  rw [hopfQz_def, hopfLz_apply]
  change (μ - a * r ^ 2 + 2 * r ^ 2 * (b * z / (1 + z ^ 2) - a / (1 + z ^ 2))) -
      ((r ^ 2 * (2 * b + 2 * a * z) + (σ ^ 2 / r ^ 2) * (1 + z ^ 2) * z) *
        deriv (hopfAdjointFzConst A) z +
      (σ ^ 2 / (2 * r ^ 2)) * (1 + z ^ 2) ^ 2 * deriv (deriv (hopfAdjointFzConst A)) z) = _
  rw [(hasDerivAt_hopfAdjointFzConst A z).deriv, deriv2_hopfAdjointFzConst A z]
  by_cases hr : r = 0
  · subst hr; simp
  · have h1 : 1 + z ^ 2 ≠ 0 := by positivity
    have h2 : A ^ 2 + 1 + z ^ 2 ≠ 0 := by positivity
    field_simp [hr, h1, h2]; ring

/-- Exact identity for `Q(r, z) - L_z F(r, z)` with `F = hopfAdjointFz b σ` and
`A = hopfScaleA b σ r`. -/
theorem hopfQz_sub_hopfLz_hopfAdjointFz (μ a b σ r z : ℝ) :
    hopfQz μ a b r z - hopfLz a b σ (hopfAdjointFz b σ) r z =
      2 * b * r ^ 2 * z / (hopfScaleA b σ r ^ 2 + 1 + z ^ 2) -
        hopfScaleA b σ r ^ 2 * σ ^ 2 * (1 + z ^ 2) * (hopfScaleA b σ r ^ 2 + 1 - z ^ 2) /
          (2 * r ^ 2 * (hopfScaleA b σ r ^ 2 + 1 + z ^ 2) ^ 2) +
        μ - a * r ^ 2 -
        2 * a * r ^ 2 * (hopfScaleA b σ r ^ 2 + 1) / (hopfScaleA b σ r ^ 2 + 1 + z ^ 2) :=
  hopfQz_sub_hopfLz_hopfAdjointFzConst μ a b σ (hopfScaleA b σ r) r z

/-- Rescaled shear-variable identity for `Q(r, z) - L_z F(r, z)` in terms of
`A = hopfScaleA b σ r` and `w = z / A` (`0 < b`, `0 < σ`, `0 < r`). -/
theorem hopfQz_sub_hopfLz_eq_rescaled (μ a : ℝ) {b σ r : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) (z : ℝ) :
    let A := hopfScaleA b σ r
    let w := z / A
    hopfQz μ a b r z - hopfLz a b σ (hopfAdjointFz b σ) r z =
      (2 * b * σ * r) ^ ((2 : ℝ) / 3) *
        (w / (1 + A⁻¹ ^ 2 + w ^ 2) -
          (A⁻¹ ^ 2 + w ^ 2) * (1 + A⁻¹ ^ 2 - w ^ 2) / (2 * (1 + A⁻¹ ^ 2 + w ^ 2) ^ 2)) +
      μ - a * r ^ 2 - 2 * a * r ^ 2 * (1 + A⁻¹ ^ 2) / (1 + A⁻¹ ^ 2 + w ^ 2) := by
  dsimp only
  set A := hopfScaleA b σ r
  set w := z / A
  have hA : 0 < A := hopfScaleA_pos hb hσ hr
  have hz : z = A * w := by dsimp only [w]; exact (mul_div_cancel₀ z hA.ne').symm
  have hs1 := two_mul_div_hopfScaleA hb hσ hr
  have hs2 := sq_mul_hopfScaleA_sq_div_sq hb hσ hr
  rw [hopfQz_sub_hopfLz_hopfAdjointFz]
  change 2 * b * r ^ 2 * z / (A ^ 2 + 1 + z ^ 2) -
      A ^ 2 * σ ^ 2 * (1 + z ^ 2) * (A ^ 2 + 1 - z ^ 2) / (2 * r ^ 2 * (A ^ 2 + 1 + z ^ 2) ^ 2) +
      μ - a * r ^ 2 - 2 * a * r ^ 2 * (A ^ 2 + 1) / (A ^ 2 + 1 + z ^ 2) = _
  have hden1 : A ^ 2 + 1 + z ^ 2 = A ^ 2 * (1 + A⁻¹ ^ 2 + w ^ 2) := by rw [hz]; field_simp [hA.ne']
  have hd : 1 + A⁻¹ ^ 2 + w ^ 2 ≠ 0 := by positivity
  have ht1 : 2 * b * r ^ 2 * z / (A ^ 2 + 1 + z ^ 2) =
      (2 * b * r ^ 2 / A) * (w / (1 + A⁻¹ ^ 2 + w ^ 2)) := by rw [hden1, hz]; field_simp [hA.ne']
  have ht2 : A ^ 2 * σ ^ 2 * (1 + z ^ 2) * (A ^ 2 + 1 - z ^ 2) /
        (2 * r ^ 2 * (A ^ 2 + 1 + z ^ 2) ^ 2) =
      (σ ^ 2 * A ^ 2 / r ^ 2) *
        ((A⁻¹ ^ 2 + w ^ 2) * (1 + A⁻¹ ^ 2 - w ^ 2) / (2 * (1 + A⁻¹ ^ 2 + w ^ 2) ^ 2)) := by
    rw [hden1, hz]; field_simp [hA.ne', hr.ne', hd]
  have ht3 : 2 * a * r ^ 2 * (A ^ 2 + 1) / (A ^ 2 + 1 + z ^ 2) =
      2 * a * r ^ 2 * (1 + A⁻¹ ^ 2) / (1 + A⁻¹ ^ 2 + w ^ 2) := by
    rw [hden1]; field_simp [hA.ne', hd]
  rw [ht1, ht2, ht3, hs1, hs2]; ring

private lemma delta_div_one_add_le_half_sqrt {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    δ / (1 + δ + w ^ 2) ≤ Real.sqrt δ / 2 := by
  rw [div_le_div_iff₀ (by positivity) two_pos]
  have hsq : 2 * Real.sqrt δ ≤ 1 + δ + w ^ 2 := by
    nlinarith [Real.sq_sqrt hδ.le, sq_nonneg (1 - Real.sqrt δ), sq_nonneg w]
  nlinarith [Real.sqrt_pos.mpr hδ, Real.mul_self_sqrt hδ.le]

private lemma abs_rescaled_phi_part1_le {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    |w / (1 + δ + w ^ 2) - w / (1 + w ^ 2)| ≤ Real.sqrt δ / 4 := by
  have h1 : 0 < 1 + w ^ 2 := by positivity
  have h2 : 0 < 1 + δ + w ^ 2 := by positivity
  rw [show w / (1 + δ + w ^ 2) - w / (1 + w ^ 2) = -(δ * w) / ((1 + δ + w ^ 2) * (1 + w ^ 2)) by
    field_simp [h1.ne', h2.ne']; ring, abs_div, abs_neg, abs_mul, abs_of_pos hδ,
    abs_of_pos (mul_pos h2 h1)]
  have hw : 2 * |w| ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg (|w| - 1), sq_abs w]
  calc δ * |w| / ((1 + δ + w ^ 2) * (1 + w ^ 2))
      ≤ δ * ((1 + w ^ 2) / 2) / ((1 + δ + w ^ 2) * (1 + w ^ 2)) := by gcongr; linarith
    _ = (1 / 2) * (δ / (1 + δ + w ^ 2)) := by field_simp [h1.ne', h2.ne']
    _ ≤ (1 / 2) * (Real.sqrt δ / 2) :=
        mul_le_mul_of_nonneg_left (delta_div_one_add_le_half_sqrt hδ w) (by norm_num)
    _ = Real.sqrt δ / 4 := by ring

private lemma abs_rescaled_phi_part2_le {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    |(δ + w ^ 2) * (1 + δ - w ^ 2) / (2 * (1 + δ + w ^ 2) ^ 2) -
        w ^ 2 * (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2)| ≤ Real.sqrt δ / 2 := by
  have h1 : 0 < 1 + w ^ 2 := by positivity
  have h2 : 0 < 1 + δ + w ^ 2 := by positivity
  have hden : 0 < 2 * (1 + δ + w ^ 2) ^ 2 * (1 + w ^ 2) ^ 2 := by positivity
  have heq : (δ + w ^ 2) * (1 + δ - w ^ 2) / (2 * (1 + δ + w ^ 2) ^ 2) -
      w ^ 2 * (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2) =
      (δ * (1 + w ^ 4 + 2 * w ^ 6) + δ ^ 2 * (1 + w ^ 2 + 2 * w ^ 4)) /
        (2 * (1 + δ + w ^ 2) ^ 2 * (1 + w ^ 2) ^ 2) := by field_simp [h1.ne', h2.ne']; ring
  have hnum_le : δ * (1 + w ^ 4 + 2 * w ^ 6) + δ ^ 2 * (1 + w ^ 2 + 2 * w ^ 4) ≤
      2 * δ * (1 + δ + w ^ 2) * (1 + w ^ 2) ^ 2 := by
    have hdiff : 2 * δ * (1 + δ + w ^ 2) * (1 + w ^ 2) ^ 2 -
        (δ * (1 + w ^ 4 + 2 * w ^ 6) + δ ^ 2 * (1 + w ^ 2 + 2 * w ^ 4)) =
        δ * (1 + 6 * w ^ 2 + 5 * w ^ 4) + δ ^ 2 * (1 + 3 * w ^ 2) := by ring
    linarith [show 0 ≤ δ * (1 + 6 * w ^ 2 + 5 * w ^ 4) + δ ^ 2 * (1 + 3 * w ^ 2) by positivity]
  rw [heq, abs_of_nonneg (div_nonneg (by positivity) hden.le)]
  calc (δ * (1 + w ^ 4 + 2 * w ^ 6) + δ ^ 2 * (1 + w ^ 2 + 2 * w ^ 4)) /
        (2 * (1 + δ + w ^ 2) ^ 2 * (1 + w ^ 2) ^ 2)
      ≤ (2 * δ * (1 + δ + w ^ 2) * (1 + w ^ 2) ^ 2) /
          (2 * (1 + δ + w ^ 2) ^ 2 * (1 + w ^ 2) ^ 2) :=
        div_le_div_of_nonneg_right hnum_le hden.le
    _ = δ / (1 + δ + w ^ 2) := by field_simp [h1.ne', h2.ne']
    _ ≤ Real.sqrt δ / 2 := delta_div_one_add_le_half_sqrt hδ w

private lemma abs_rescaled_phi_part3_le {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    |(1 + δ) / (1 + δ + w ^ 2) - 1 / (1 + w ^ 2)| ≤ Real.sqrt δ / 2 := by
  have h1 : 0 < 1 + w ^ 2 := by positivity
  have h2 : 0 < 1 + δ + w ^ 2 := by positivity
  rw [show (1 + δ) / (1 + δ + w ^ 2) - 1 / (1 + w ^ 2) =
      δ * w ^ 2 / ((1 + δ + w ^ 2) * (1 + w ^ 2)) by field_simp [h1.ne', h2.ne']; ring,
    abs_of_nonneg (by positivity)]
  calc δ * w ^ 2 / ((1 + δ + w ^ 2) * (1 + w ^ 2))
      ≤ δ * (1 + w ^ 2) / ((1 + δ + w ^ 2) * (1 + w ^ 2)) := by gcongr; linarith
    _ = δ / (1 + δ + w ^ 2) := by field_simp [h1.ne', h2.ne']
    _ ≤ Real.sqrt δ / 2 := delta_div_one_add_le_half_sqrt hδ w

/-- Unrestricted-`a` error bound on
`Q(r, z) - L_z F(r, z) - (2 b σ r)^{2/3} Φ(w) + 2 a r² / (1 + w²)` for all `μ a : ℝ` and
`0 < b`, `0 < σ`, `0 < r`. -/
theorem abs_hopfQz_sub_hopfLz_hopfAdjointFz_le_abs (μ a : ℝ) {b σ r : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) (z : ℝ) :
    let A := hopfScaleA b σ r
    let w := z / A
    |hopfQz μ a b r z - hopfLz a b σ (hopfAdjointFz b σ) r z -
        (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearPhi w + 2 * a * r ^ 2 / (1 + w ^ 2)| ≤
      3 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (4 * r ^ ((2 : ℝ) / 3)) +
        |a| * σ * r ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) + |μ - a * r ^ 2| := by
  dsimp only
  set A := hopfScaleA b σ r
  set w := z / A
  have hA : 0 < A := hopfScaleA_pos hb hσ hr
  set δ := A⁻¹ ^ 2
  have hδ : 0 < δ := by positivity
  have hsqrt : Real.sqrt δ = A⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hA.le)
  have h1 := hsqrt ▸ abs_rescaled_phi_part1_le hδ w
  have h2 := hsqrt ▸ abs_rescaled_phi_part2_le hδ w
  have h3 := hsqrt ▸ abs_rescaled_phi_part3_le hδ w
  have hres := hopfQz_sub_hopfLz_eq_rescaled μ a hb hσ hr z
  dsimp only at hres
  rw [hres, shearPhi_apply]
  set E₁ := w / (1 + δ + w ^ 2) - w / (1 + w ^ 2)
  set E₂ := (δ + w ^ 2) * (1 + δ - w ^ 2) / (2 * (1 + δ + w ^ 2) ^ 2) -
    w ^ 2 * (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2)
  set E₃ := (1 + δ) / (1 + δ + w ^ 2) - 1 / (1 + w ^ 2)
  rw [show (2 * b * σ * r) ^ ((2 : ℝ) / 3) *
        (w / (1 + δ + w ^ 2) - (δ + w ^ 2) * (1 + δ - w ^ 2) / (2 * (1 + δ + w ^ 2) ^ 2)) +
      μ - a * r ^ 2 - 2 * a * r ^ 2 * (1 + δ) / (1 + δ + w ^ 2) -
      (2 * b * σ * r) ^ ((2 : ℝ) / 3) *
        (w / (1 + w ^ 2) - w ^ 2 * (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2)) +
      2 * a * r ^ 2 / (1 + w ^ 2) =
      (2 * b * σ * r) ^ ((2 : ℝ) / 3) * (E₁ - E₂) - 2 * a * r ^ 2 * E₃ + (μ - a * r ^ 2) by
    dsimp [E₁, E₂, E₃]; ring]
  have hp1 : 0 ≤ (2 * b * σ * r) ^ ((2 : ℝ) / 3) := by positivity
  have htri1 : |(2 * b * σ * r) ^ ((2 : ℝ) / 3) * (E₁ - E₂) - 2 * a * r ^ 2 * E₃ +
        (μ - a * r ^ 2)| ≤
      (2 * b * σ * r) ^ ((2 : ℝ) / 3) * (|E₁| + |E₂|) + 2 * |a| * r ^ 2 * |E₃| +
        |μ - a * r ^ 2| := by
    have ht_a := abs_add_le
      ((2 * b * σ * r) ^ ((2 : ℝ) / 3) * (E₁ - E₂) - 2 * a * r ^ 2 * E₃) (μ - a * r ^ 2)
    have ht_b := abs_sub ((2 * b * σ * r) ^ ((2 : ℝ) / 3) * (E₁ - E₂)) (2 * a * r ^ 2 * E₃)
    have ht_m1 : |(2 * b * σ * r) ^ ((2 : ℝ) / 3) * (E₁ - E₂)| ≤
        (2 * b * σ * r) ^ ((2 : ℝ) / 3) * (|E₁| + |E₂|) := by
      rw [abs_mul, abs_of_nonneg hp1]; exact mul_le_mul_of_nonneg_left (abs_sub E₁ E₂) hp1
    have ht_m2 : |2 * a * r ^ 2 * E₃| = 2 * |a| * r ^ 2 * |E₃| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos hr)]
    linarith
  have hm1 : (2 * b * σ * r) ^ ((2 : ℝ) / 3) * (|E₁| + |E₂|) ≤
      3 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (4 * r ^ ((2 : ℝ) / 3)) := by
    calc (2 * b * σ * r) ^ ((2 : ℝ) / 3) * (|E₁| + |E₂|)
        ≤ (2 * b * σ * r) ^ ((2 : ℝ) / 3) * (A⁻¹ / 4 + A⁻¹ / 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp1
      _ = (3 / 4) * ((2 * b * σ * r) ^ ((2 : ℝ) / 3) / A) := by ring
      _ = 3 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (4 * r ^ ((2 : ℝ) / 3)) := by
          dsimp [A]; rw [rpow_two_thirds_div_hopfScaleA hb hσ hr]; ring
  have hm2 : 2 * |a| * r ^ 2 * |E₃| ≤
      |a| * σ * r ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) := by
    calc 2 * |a| * r ^ 2 * |E₃|
        ≤ 2 * |a| * r ^ 2 * (A⁻¹ / 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = |a| * (r ^ 2 / A) := by ring
      _ = |a| * σ * r ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) := by
          dsimp [A]; rw [sq_div_hopfScaleA hb hσ hr]; ring
  linarith

/-- Quantitative error bound on
`Q(r, z) - L_z F(r, z) - (2 b σ r)^{2/3} Φ(w) + 2 a r² / (1 + w²)`
for `0 ≤ a`, `0 < b`, `0 < σ`, `0 < r`. -/
theorem abs_hopfQz_sub_hopfLz_hopfAdjointFz_le (μ : ℝ) {a b σ r : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) (z : ℝ) :
    let A := hopfScaleA b σ r
    let w := z / A
    |hopfQz μ a b r z - hopfLz a b σ (hopfAdjointFz b σ) r z -
        (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearPhi w + 2 * a * r ^ 2 / (1 + w ^ 2)| ≤
      3 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (4 * r ^ ((2 : ℝ) / 3)) +
        a * σ * r ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) + |μ - a * r ^ 2| := by
  simpa only [abs_of_nonneg ha] using abs_hopfQz_sub_hopfLz_hopfAdjointFz_le_abs μ a hb hσ hr z

private lemma hasDerivAt_hopfAdjointFz_left {b σ r : ℝ} (hb : 0 < b) (hr : 0 < r) (z : ℝ) :
    HasDerivAt (fun r' ↦ hopfAdjointFz b σ r' z)
      (-(4 / 3) * hopfScaleA b σ r ^ 2 / (r * (hopfScaleA b σ r ^ 2 + 1 + z ^ 2))) r := by
  have heq : (fun r' ↦ hopfAdjointFz b σ r' z) =
      fun r' ↦ (1 / 2) * (Real.log (1 + z ^ 2) - Real.log (hopfScaleA b σ r' ^ 2 + 1 + z ^ 2)) := by
    ext r'
    rw [hopfAdjointFz_def, hopfAdjointFzConst_def, Real.log_div (by positivity) (by positivity)]
  rw [heq]
  have hA := hasDerivAt_hopfScaleA hb.le σ hr
  have hden : HasDerivAt (fun r' ↦ hopfScaleA b σ r' ^ 2 + 1 + z ^ 2)
      (2 * hopfScaleA b σ r * ((4 / 3) * hopfScaleA b σ r / r)) r := by
    simpa using ((hA.pow 2).add_const 1).add_const (z ^ 2)
  refine (((hden.log (by positivity)).const_sub (Real.log (1 + z ^ 2))).const_mul
    (1 / 2)).congr_deriv ?_
  have hd : hopfScaleA b σ r ^ 2 + 1 + z ^ 2 ≠ 0 := by positivity
  field_simp [hr.ne', hd]

private lemma deriv2_hopfAdjointFz_left {b σ r : ℝ} (hb : 0 < b) (hr : 0 < r) (z : ℝ) :
    deriv (deriv (fun r' ↦ hopfAdjointFz b σ r' z)) r =
      (12 * hopfScaleA b σ r ^ 4 - 20 * hopfScaleA b σ r ^ 2 * (1 + z ^ 2)) /
        (9 * r ^ 2 * (hopfScaleA b σ r ^ 2 + 1 + z ^ 2) ^ 2) := by
  have heq : deriv (fun r' ↦ hopfAdjointFz b σ r' z) =ᶠ[𝓝 r]
      fun r' ↦ -(4 / 3) * hopfScaleA b σ r' ^ 2 / (r' * (hopfScaleA b σ r' ^ 2 + 1 + z ^ 2)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with r' hr'
      using (hasDerivAt_hopfAdjointFz_left hb hr' z).deriv
  rw [heq.deriv_eq]
  have hA := hasDerivAt_hopfScaleA hb.le σ hr
  have hnum : HasDerivAt (fun r' ↦ -(4 / 3) * hopfScaleA b σ r' ^ 2)
      (-(4 / 3) * (2 * hopfScaleA b σ r * ((4 / 3) * hopfScaleA b σ r / r))) r := by
    simpa using (hA.pow 2).const_mul (-(4 / 3))
  have hden_inner : HasDerivAt (fun r' ↦ hopfScaleA b σ r' ^ 2 + 1 + z ^ 2)
      (2 * hopfScaleA b σ r * ((4 / 3) * hopfScaleA b σ r / r)) r := by
    simpa using ((hA.pow 2).add_const 1).add_const (z ^ 2)
  have hden : HasDerivAt (fun r' ↦ r' * (hopfScaleA b σ r' ^ 2 + 1 + z ^ 2))
      (1 * (hopfScaleA b σ r ^ 2 + 1 + z ^ 2) +
        r * (2 * hopfScaleA b σ r * ((4 / 3) * hopfScaleA b σ r / r))) r :=
    (hasDerivAt_id' r).mul hden_inner
  have hd : hopfScaleA b σ r ^ 2 + 1 + z ^ 2 ≠ 0 := by positivity
  refine ((hnum.div hden (mul_ne_zero hr.ne' hd)).congr_deriv ?_).deriv
  field_simp [hr.ne', hd]; ring

/-- Bound on the radial generator contribution `|L_r F(r, z)|` of `hopfAdjointFz b σ` for all
`μ a : ℝ` and `0 < b`, `0 < σ`, `0 < r`. -/
theorem abs_hopfLr_hopfAdjointFz_le (μ a : ℝ) {b σ r : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) (z : ℝ) :
    |hopfLr μ a σ (hopfAdjointFz b σ) r z| ≤
      (4 / 3) * |μ - a * r ^ 2| +
        8 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (9 * r ^ ((2 : ℝ) / 3)) := by
  rw [hopfLr_apply, (hasDerivAt_hopfAdjointFz_left hb hr z).deriv,
    deriv2_hopfAdjointFz_left hb hr z]
  set A := hopfScaleA b σ r
  have hA : 0 < A := hopfScaleA_pos hb hσ hr
  set S := 1 + z ^ 2
  have hS : 1 ≤ S := by dsimp [S]; linarith [sq_nonneg z]
  have hS_pos : 0 < S := by linarith
  have hd : A ^ 2 + S ≠ 0 := by positivity
  rw [show (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) *
        (-(4 / 3) * A ^ 2 / (r * (A ^ 2 + 1 + z ^ 2))) +
      (σ ^ 2 / 2) * ((12 * A ^ 4 - 20 * A ^ 2 * S) / (9 * r ^ 2 * (A ^ 2 + 1 + z ^ 2) ^ 2)) =
      -(μ - a * r ^ 2) * (4 * A ^ 2 / (3 * (A ^ 2 + S))) -
        (σ ^ 2 * A / r ^ 2) * (16 * A * S / (9 * (A ^ 2 + S) ^ 2)) by
    rw [show A ^ 2 + 1 + z ^ 2 = A ^ 2 + S by dsimp [S]; ring]; field_simp [hr.ne', hd]; ring]
  have hf1_nn : 0 ≤ 4 * A ^ 2 / (3 * (A ^ 2 + S)) := by positivity
  have hf2_nn : 0 ≤ (σ ^ 2 * A / r ^ 2) * (16 * A * S / (9 * (A ^ 2 + S) ^ 2)) := by positivity
  have hb1 : 4 * A ^ 2 / (3 * (A ^ 2 + S)) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb2 : 16 * A * S / (9 * (A ^ 2 + S) ^ 2) ≤ 8 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hprod : 2 * A * S ≤ (A ^ 2 + S) ^ 2 := by
      rw [sq]; exact mul_le_mul (by nlinarith [sq_nonneg (A - 1)]) (by linarith [sq_nonneg A])
        hS_pos.le (by positivity)
    linarith
  have htri : |-(μ - a * r ^ 2) * (4 * A ^ 2 / (3 * (A ^ 2 + S))) -
        (σ ^ 2 * A / r ^ 2) * (16 * A * S / (9 * (A ^ 2 + S) ^ 2))| ≤
      |μ - a * r ^ 2| * (4 * A ^ 2 / (3 * (A ^ 2 + S))) +
        (σ ^ 2 * A / r ^ 2) * (16 * A * S / (9 * (A ^ 2 + S) ^ 2)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg hf1_nn, abs_of_nonneg hf2_nn]
  have hm1 := mul_le_mul_of_nonneg_left hb1 (abs_nonneg (μ - a * r ^ 2))
  have hm2 := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ σ ^ 2 * A / r ^ 2)
  have hscale : (σ ^ 2 * A / r ^ 2) * (8 / 9) =
      8 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (9 * r ^ ((2 : ℝ) / 3)) := by
    dsimp [A]; rw [sq_mul_hopfScaleA_div_sq hb hσ hr]; ring
  linarith

/-- Unrestricted-`a` full Riccati adjoint error bound on
`Q(r, z) - L F(r, z) - (2 b σ r)^{2/3} Φ(z / A(r)) + 2 a r² / (1 + (z / A(r))²)`
for all `μ a : ℝ` and `0 < b`, `0 < σ`, `0 < r`. -/
theorem abs_hopfQz_sub_hopfLrz_hopfAdjointFz_le_abs (μ a : ℝ) {b σ r : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) (z : ℝ) :
    let A := hopfScaleA b σ r
    |hopfQz μ a b r z - hopfLrz μ a b σ (hopfAdjointFz b σ) r z -
        (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearPhi (z / A) +
        2 * a * r ^ 2 / (1 + (z / A) ^ 2)| ≤
      59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (36 * r ^ ((2 : ℝ) / 3)) +
        |a| * σ * r ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) + (7 / 3) * |μ - a * r ^ 2| := by
  dsimp only
  have hLz := abs_hopfQz_sub_hopfLz_hopfAdjointFz_le_abs μ a hb hσ hr z
  dsimp only at hLz
  have hLr := abs_hopfLr_hopfAdjointFz_le μ a hb hσ hr z
  rw [hopfLrz_apply, show hopfQz μ a b r z -
      (hopfLr μ a σ (hopfAdjointFz b σ) r z + hopfLz a b σ (hopfAdjointFz b σ) r z) -
      (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearPhi (z / hopfScaleA b σ r) +
      2 * a * r ^ 2 / (1 + (z / hopfScaleA b σ r) ^ 2) =
      (hopfQz μ a b r z - hopfLz a b σ (hopfAdjointFz b σ) r z -
        (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearPhi (z / hopfScaleA b σ r) +
        2 * a * r ^ 2 / (1 + (z / hopfScaleA b σ r) ^ 2)) -
      hopfLr μ a σ (hopfAdjointFz b σ) r z by ring]
  have htri := abs_sub
    (hopfQz μ a b r z - hopfLz a b σ (hopfAdjointFz b σ) r z -
      (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearPhi (z / hopfScaleA b σ r) +
      2 * a * r ^ 2 / (1 + (z / hopfScaleA b σ r) ^ 2))
    (hopfLr μ a σ (hopfAdjointFz b σ) r z)
  have hcomb : 3 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (4 * r ^ ((2 : ℝ) / 3)) +
        8 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (9 * r ^ ((2 : ℝ) / 3)) =
      59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (36 * r ^ ((2 : ℝ) / 3)) := by
    have hrp : r ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hrp]; ring
  linarith

/-- Full first-step Riccati adjoint error bound on
`Q(r, z) - L F(r, z) - (2 b σ r)^{2/3} Φ(z / A(r)) + 2 a r² / (1 + (z / A(r))²)`
for `0 ≤ a`, `0 < b`, `0 < σ`, `0 < r`. -/
theorem abs_hopfQz_sub_hopfLrz_hopfAdjointFz_le (μ : ℝ) {a b σ r : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) (z : ℝ) :
    let A := hopfScaleA b σ r
    |hopfQz μ a b r z - hopfLrz μ a b σ (hopfAdjointFz b σ) r z -
        (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearPhi (z / A) +
        2 * a * r ^ 2 / (1 + (z / A) ^ 2)| ≤
      59 * σ * (2 * b * σ) ^ ((1 : ℝ) / 3) / (36 * r ^ ((2 : ℝ) / 3)) +
        a * σ * r ^ ((2 : ℝ) / 3) / (2 * b * σ) ^ ((1 : ℝ) / 3) + (7 / 3) * |μ - a * r ^ 2| := by
  simpa only [abs_of_nonneg ha] using
    abs_hopfQz_sub_hopfLrz_hopfAdjointFz_le_abs μ a hb hσ hr z

end Papers.arxiv_2312_03962

end
