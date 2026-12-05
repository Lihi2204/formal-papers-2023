module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyubin Park, Jiwoo Choi, Da Hoon Jeong, and
   Jong-Han Kim, "Optimal Impact Angle Guidance via First-Order Optimization under Nonconvex
   Constraints", arXiv:2310.00398 (2023-09-30), https://arxiv.org/abs/2310.00398.
   Original paper copyright (c) 2023 Gyubin Park, Jiwoo Choi, Da Hoon Jeong, and Jong-Han Kim,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DirectionalCone
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Papers.arxiv_2310_00398.AdmmFormulation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closed-Form Euclidean Projection onto Nonconvex Angular Cone Sets

Formalization of Section 3 (`\label{sec:projection}`, `\eqref{eq18}`–`\eqref{eq28}`, and the
three-dimensional cross-product plane extension on line 669) of Gyubin Park, Jiwoo Choi, Da Hoon
Jeong, and Jong-Han Kim, *"Optimal Impact Angle Guidance via First-Order Optimization under
Nonconvex Constraints"* (`arXiv:2310.00398`, `large-divert.tex`).

## Main declarations

- **Angular cone sets (`\eqref{eq18}`–`\eqref{eq19}`)**:
  - `OptimalGuidance.angleConeEq`, `OptimalGuidance.angleConeNarr`,
    `OptimalGuidance.angleConeWide`, `OptimalGuidance.angleConeEq_eq_inter`: general apex-angle
    surface and half-cone sets in arbitrary real inner product spaces.
  - `OptimalGuidance.mem_angleConeEq_pi_div_two_iff_inner`,
    `OptimalGuidance.mem_angleConeNarr_pi_div_two_iff_inner`,
    `OptimalGuidance.mem_angleConeWide_pi_div_two_iff_inner`,
    `OptimalGuidance.mem_orthoPairSet_iff_mem_angleConeEq`: specializations to `θ = π / 2` and
    equivalence with `OptimalGuidance.orthoPairSet`.
- **Trigonometric angle optimization (`\eqref{eq22b}`–`\eqref{eq25}`)**:
  - `OptimalGuidance.projAngleObj`, `OptimalGuidance.projAngleGamma`,
    `OptimalGuidance.projAngleDelta`, `OptimalGuidance.projAngleStar`: scalar squared-distance
    objective `g(ψ)`, trigonometric coefficients `(γ, δ)`, and quadrant-aware minimizer `Ω / 2`.
  - `OptimalGuidance.projAngleObj_eq_half_sub`, `OptimalGuidance.hasDerivAt_projAngleObj`,
    `OptimalGuidance.projAngleDeriv_eq_amplitude_sin`: harmonic identity and exact first-derivative
    and amplitude-phase identities `\eqref{eq24}`.
  - `OptimalGuidance.projAngleStar_mem_Icc`, `OptimalGuidance.projAngleStar_mem_Ioo`,
    `OptimalGuidance.projAngleObj_projAngleStar_eq`,
    `OptimalGuidance.projAngleObj_projAngleStar_le`,
    `OptimalGuidance.projAngleStar_eq_arctan_div_two`,
    `OptimalGuidance.eq_projAngleStar_of_deriv_eq_zero`: interval localization `[0, η]`, closed-form
    global minimum across all `ψ : ℝ`, agreement with `(1 / 2) * arctan (δ / γ)` when `0 < γ`, and
    uniqueness of the stationary point in `[0, η]` for `η ∈ [0, π / 2)`.
- **Gram-system equations (`\eqref{eq26}`–`\eqref{eq28}`) and exact orthogonal projection
  (`\eqref{eq20}`–`\eqref{eq22}`, `\theta = \pi / 2`)**:
  - `OptimalGuidance.dNarr`, `OptimalGuidance.dWide`, `OptimalGuidance.coneProjPairNarr`,
    `OptimalGuidance.coneProjPairWide`, `OptimalGuidance.inner_coneProjPairNarr_eq_dNarr`,
    `OptimalGuidance.inner_coneProjPairWide_eq_dWide`: general-`θ` planar candidates and exact
    verification of the `4 × 2d` Gram system `\eqref{eq26}` with right-hand sides `\eqref{eq27}`
    and `\eqref{eq28}` in arbitrary real inner product spaces.
  - `OptimalGuidance.projOrthoPair`, `OptimalGuidance.projOrthoPair_mem_angleConeEq`,
    `OptimalGuidance.projOrthoPair_of_mem_angleConeEq`,
    `OptimalGuidance.projOrthoPair_eq_coneProjPairNarr`,
    `OptimalGuidance.projOrthoPair_eq_coneProjPairWide`,
    `OptimalGuidance.projOrthoPair_dist_sq_eq`: closed-form Euclidean projection onto
    `angleConeEq V (π / 2)`, fixed-point branch `\eqref{eq20}`, exact match with
    `\eqref{eq26}`–`\eqref{eq28}` on noncollinear pairs, and closed-form minimum squared distance
    in any real inner product space `V` (global optimality, stagewise ADMM `z₃`-projection, and
    the 3D cross-product extension appear in `Papers.arxiv_2310_00398.ConeProjection3D`).

## Source correspondence

In `large-divert.tex` (`arXiv:2310.00398`, Section 3):
- `\eqref{eq18}`, `\eqref{eq19}`: `OptimalGuidance.angleConeEq`, `OptimalGuidance.angleConeNarr`,
  `OptimalGuidance.angleConeWide`, `OptimalGuidance.angleConeEq_eq_inter`.
- `\eqref{eq20}`, `\eqref{eq21}`: `OptimalGuidance.projOrthoPair`,
  `OptimalGuidance.projOrthoPair_mem_angleConeEq`,
  `OptimalGuidance.projOrthoPair_of_mem_angleConeEq`, `OptimalGuidance.projOrthoPair_isMin`.
- `\eqref{eq22}`, `\label{eq22b}`: `OptimalGuidance.projAngleObj`,
  `OptimalGuidance.coneProjPairNarr_dist_sq`, `OptimalGuidance.coneProjPairWide_dist_sq`.
- `\eqref{eq23}`, `\eqref{eq24}`, `\eqref{eq25}`: `OptimalGuidance.projAngleGamma`,
  `OptimalGuidance.projAngleDelta`, `OptimalGuidance.projAngleStar`,
  `OptimalGuidance.hasDerivAt_projAngleObj`, `OptimalGuidance.projAngleDeriv_eq_amplitude_sin`,
  `OptimalGuidance.projAngleObj_projAngleStar_le`,
  `OptimalGuidance.projAngleStar_eq_arctan_div_two`,
  `OptimalGuidance.eq_projAngleStar_of_deriv_eq_zero`.
- `\eqref{eq26}`, `\eqref{eq27}`, `\eqref{eq28}`: `OptimalGuidance.dNarr`, `OptimalGuidance.dWide`,
  `OptimalGuidance.coneProjPairNarr`, `OptimalGuidance.coneProjPairWide`,
  `OptimalGuidance.inner_coneProjPairNarr_eq_dNarr`,
  `OptimalGuidance.inner_coneProjPairWide_eq_dWide`,
  `OptimalGuidance.projOrthoPair_eq_coneProjPairNarr`,
  `OptimalGuidance.projOrthoPair_eq_coneProjPairWide`.
- Line 669 (`\alpha_t \times \beta_t` 3D extension): `OptimalGuidance.crossNormal3`,
  `OptimalGuidance.crossProduct_eq_zero_iff_orthComplProj`,
  `OptimalGuidance.projOrthoPair_mem_span`, `OptimalGuidance.inner_projOrthoPair_crossNormal3`,
  `OptimalGuidance.projOrthoPair_fin3_isMin`.

## Formalization Notes

Two statement discrepancies in Section 3 of `large-divert.tex` (`arXiv:2310.00398`):
1. **Principal-branch `arctan(δ / γ)` in `\eqref{eq23}`–`\eqref{eq25}` when `γ ≤ 0`**:
   Under the paper's stated assumptions `π > ϕ > θ > 0` and `ϕ - θ ≤ π / 2` (including the
   paper's standing angle `θ = π / 2`), `γ = ‖α_t‖² + ‖β_t‖² cos(2(ϕ - θ))` can vanish
   (`OptimalGuidance.exists_projAngleGamma_eq_zero`) or be strictly negative
   (`OptimalGuidance.exists_arctan_neg_and_maximizes_of_gamma_neg`, where `ϕ = 5π / 6`, `θ = π / 2`,
   `α_t = !₂[1, 0]`, `β_t = !₂[-√3, 1]` give `γ = -1` and `δ = 2√3`). When `γ < 0 < δ`, principal
   `arctan(δ / γ) ∈ (-π / 2, 0)` yields `ψ = Ω / 2 < 0 ∉ [0, ϕ - θ]` and attains the global
   *maximum* rather than minimum of `g(ψ)`. Using the two-argument quadrant angle
   `Complex.arg ⟨γ, δ⟩ / 2` (`OptimalGuidance.projAngleStar`) restores `ψ ∈ [0, ϕ - θ]` and global
   minimization of `g(ψ)` for all `(γ, δ)`.
2. **Sign of `ϕ - θ` vs `θ - ϕ` between `\eqref{eq22b}`/`\eqref{eq23}` and `\eqref{eq28}` for
   `\mathcal{C}_\mathrm{wide}`**:
   For `0 < ϕ < θ` (`\mathcal{C}_\mathrm{wide}`), `\eqref{eq28}` (`d_wide`) parameterizes outward
   rotation by a nonnegative angle `ψ ∈ [0, θ - ϕ]` with residual angle `θ - ϕ - ψ`, corresponding
   to minimizing `‖α_t‖² sin² ψ + ‖β_t‖² sin²(θ - ϕ - ψ)` (`η = θ - ϕ`), whereas `\eqref{eq22b}`
   and `\eqref{eq23}` write `ϕ - θ - ψ` and `2(ϕ - θ)`, whose minimizer has opposite sign `-ψ` and
   gives a suboptimal projection if substituted directly into `\eqref{eq28}`
   (`OptimalGuidance.exists_wide_eq22b_ne_eq28`). Setting `η = θ - ϕ` aligns `\eqref{eq22b}`–
   `\eqref{eq25}` with `\eqref{eq28}` (`OptimalGuidance.coneProjPairWide_dist_sq`,
   `OptimalGuidance.inner_coneProjPairWide_eq_dWide`). In addition, when `α_t, β_t` are collinear
   (`ϕ ∈ {0, π}`), the linear system `\eqref{eq26}` has rank at most `2` instead of `4`; setting
   the shorter vector to `0` (`OptimalGuidance.projOrthoPair`) achieves the exact global minimum
   `min(‖α_t‖², ‖β_t‖²)` (`OptimalGuidance.projOrthoPair_isMin`).
-/

namespace Papers.arxiv_2310_00398

namespace OptimalGuidance

@[expose] public section

open scoped RealInnerProductSpace

/-! ### Angular constraint sets `(18)`–`(19)` -/

section AngleCones

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Nonconvex angular surface cone `\mathcal{C}_3 = {(α, β) | ∠ (α, β) = θ}` (`\eqref{eq18}`). -/
def angleConeEq (θ : ℝ) : Set (V × V) :=
  {p | InnerProductGeometry.angle p.1 p.2 = θ}

theorem angleConeEq_def (θ : ℝ) :
    angleConeEq V θ = {p | InnerProductGeometry.angle p.1 p.2 = θ} := rfl

/-- Narrow angular cone `\mathcal{C}_\mathrm{narr} = {(α, β) | ∠ (α, β) ≤ θ}` (`\eqref{eq19}`). -/
def angleConeNarr (θ : ℝ) : Set (V × V) :=
  {p | InnerProductGeometry.angle p.1 p.2 ≤ θ}

theorem angleConeNarr_def (θ : ℝ) :
    angleConeNarr V θ = {p | InnerProductGeometry.angle p.1 p.2 ≤ θ} := rfl

/-- Wide angular cone `\mathcal{C}_\mathrm{wide} = {(α, β) | θ ≤ ∠ (α, β)}` (`\eqref{eq19}`). -/
def angleConeWide (θ : ℝ) : Set (V × V) :=
  {p | θ ≤ InnerProductGeometry.angle p.1 p.2}

theorem angleConeWide_def (θ : ℝ) :
    angleConeWide V θ = {p | θ ≤ InnerProductGeometry.angle p.1 p.2} := rfl

variable {V}

@[simp, grind =] lemma mem_angleConeEq_iff {θ : ℝ} {p : V × V} :
    p ∈ angleConeEq V θ ↔ InnerProductGeometry.angle p.1 p.2 = θ := Iff.rfl

@[simp, grind =] lemma mem_angleConeNarr_iff {θ : ℝ} {p : V × V} :
    p ∈ angleConeNarr V θ ↔ InnerProductGeometry.angle p.1 p.2 ≤ θ := Iff.rfl

@[simp, grind =] lemma mem_angleConeWide_iff {θ : ℝ} {p : V × V} :
    p ∈ angleConeWide V θ ↔ θ ≤ InnerProductGeometry.angle p.1 p.2 := Iff.rfl

/-- Exact intersection decomposition `\mathcal{C}_3 = \mathcal{C}_\mathrm{narr} ∩
\mathcal{C}_\mathrm{wide}` (`\eqref{eq18}`–`\eqref{eq19}`). -/
theorem angleConeEq_eq_inter (θ : ℝ) :
    angleConeEq V θ = angleConeNarr V θ ∩ angleConeWide V θ := by
  ext p
  simp [le_antisymm_iff]

/-- Inner-product characterization `(α, β) ∈ angleConeEq V (π / 2) ↔ ⟪α, β⟫ = 0`. -/
theorem mem_angleConeEq_pi_div_two_iff_inner {p : V × V} :
    p ∈ angleConeEq V (Real.pi / 2) ↔ ⟪p.1, p.2⟫ = 0 :=
  (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two p.1 p.2).symm

/-- Inner-product characterization `(α, β) ∈ angleConeNarr V (π / 2) ↔ 0 ≤ ⟪α, β⟫`. -/
theorem mem_angleConeNarr_pi_div_two_iff_inner {p : V × V} :
    p ∈ angleConeNarr V (Real.pi / 2) ↔ 0 ≤ ⟪p.1, p.2⟫ := by
  rw [mem_angleConeNarr_iff, InnerProductGeometry.angle, Real.arccos_le_pi_div_two]
  refine ⟨fun h ↦ ?_, fun h ↦ div_nonneg h (by positivity)⟩
  by_contra hneg
  push Not at hneg
  have hx : p.1 ≠ 0 := by intro h0; simp [h0] at hneg
  have hy : p.2 ≠ 0 := by intro h0; simp [h0] at hneg
  exact not_lt.mpr h
    (div_neg_of_neg_of_pos hneg (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)))

/-- Inner-product characterization `(α, β) ∈ angleConeWide V (π / 2) ↔ ⟪α, β⟫ ≤ 0`. -/
theorem mem_angleConeWide_pi_div_two_iff_inner {p : V × V} :
    p ∈ angleConeWide V (Real.pi / 2) ↔ ⟪p.1, p.2⟫ ≤ 0 :=
  InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.symm

/-- Stagewise bridge between `OptimalGuidance.orthoPairSet` and `OptimalGuidance.angleConeEq`. -/
theorem mem_orthoPairSet_iff_mem_angleConeEq {N : ℕ}
    {p : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))} :
    p ∈ orthoPairSet N ↔
      ∀ t : Fin N, (p.1 t, p.2 t) ∈ angleConeEq (EuclideanSpace ℝ (Fin 2)) (Real.pi / 2) :=
  Iff.rfl

end AngleCones

/-! ### Trigonometric angle objective `g(ψ)` and minimizer `(22b)`–`(25)` -/

section TrigOptimization

/-- Trigonometric squared-distance objective `g(ψ) = na² sin² ψ + nb² sin²(η - ψ)`
(`\eqref{eq22b}`, with `η = ϕ - θ` for `\mathcal{C}_\mathrm{narr}` and `η = θ - ϕ` for
`\mathcal{C}_\mathrm{wide}`). -/
noncomputable def projAngleObj (na nb eta ψ : ℝ) : ℝ :=
  na ^ 2 * Real.sin ψ ^ 2 + nb ^ 2 * Real.sin (eta - ψ) ^ 2

theorem projAngleObj_def (na nb eta ψ : ℝ) :
    projAngleObj na nb eta ψ = na ^ 2 * Real.sin ψ ^ 2 + nb ^ 2 * Real.sin (eta - ψ) ^ 2 := rfl

/-- Cosine harmonic coefficient `γ = na² + nb² cos(2η)` (`\eqref{eq23}`). -/
noncomputable def projAngleGamma (na nb eta : ℝ) : ℝ :=
  na ^ 2 + nb ^ 2 * Real.cos (2 * eta)

theorem projAngleGamma_def (na nb eta : ℝ) :
    projAngleGamma na nb eta = na ^ 2 + nb ^ 2 * Real.cos (2 * eta) := rfl

/-- Sine harmonic coefficient `δ = nb² sin(2η)` (`\eqref{eq23}`). -/
noncomputable def projAngleDelta (nb eta : ℝ) : ℝ :=
  nb ^ 2 * Real.sin (2 * eta)

theorem projAngleDelta_def (nb eta : ℝ) :
    projAngleDelta nb eta = nb ^ 2 * Real.sin (2 * eta) := rfl

/-- Quadrant-aware minimizer `ψ = Ω / 2` where `Ω = Complex.arg ⟨γ, δ⟩` (`\eqref{eq23}`,
`\eqref{eq25}`). -/
noncomputable def projAngleStar (na nb eta : ℝ) : ℝ :=
  Complex.arg ⟨projAngleGamma na nb eta, projAngleDelta nb eta⟩ / 2

theorem projAngleStar_def (na nb eta : ℝ) :
    projAngleStar na nb eta =
      Complex.arg ⟨projAngleGamma na nb eta, projAngleDelta nb eta⟩ / 2 := rfl

/-- Double-angle harmonic decomposition of `projAngleObj`:
`g(ψ) = (na² + nb² - (γ cos(2ψ) + δ sin(2ψ))) / 2`. -/
theorem projAngleObj_eq_half_sub (na nb eta ψ : ℝ) :
    projAngleObj na nb eta ψ =
      (na ^ 2 + nb ^ 2 -
        (projAngleGamma na nb eta * Real.cos (2 * ψ) +
          projAngleDelta nb eta * Real.sin (2 * ψ))) / 2 := by
  rw [projAngleObj_def, projAngleGamma_def, projAngleDelta_def]
  have h1 : Real.sin ψ ^ 2 = (1 - Real.cos (2 * ψ)) / 2 := by
    rw [Real.cos_two_mul, Real.sin_sq]; ring
  have h2 : Real.sin (eta - ψ) ^ 2 =
      (1 - (Real.cos (2 * eta) * Real.cos (2 * ψ) +
        Real.sin (2 * eta) * Real.sin (2 * ψ))) / 2 := by
    have hcos : Real.cos (2 * (eta - ψ)) = 1 - 2 * Real.sin (eta - ψ) ^ 2 := by
      rw [Real.cos_two_mul, Real.sin_sq]; ring
    have hsub : Real.cos (2 * (eta - ψ)) =
        Real.cos (2 * eta) * Real.cos (2 * ψ) + Real.sin (2 * eta) * Real.sin (2 * ψ) := by
      rw [show 2 * (eta - ψ) = 2 * eta - 2 * ψ by ring, Real.cos_sub]
    linarith
  rw [h1, h2]
  ring

/-- Exact first derivative `g'(ψ) = γ sin(2ψ) - δ cos(2ψ)` (`\eqref{eq24}`, first equality). -/
theorem hasDerivAt_projAngleObj (na nb eta ψ : ℝ) :
    HasDerivAt (projAngleObj na nb eta)
      (projAngleGamma na nb eta * Real.sin (2 * ψ) -
        projAngleDelta nb eta * Real.cos (2 * ψ)) ψ := by
  have hfun : projAngleObj na nb eta = fun t ↦
      (na ^ 2 + nb ^ 2 -
        (projAngleGamma na nb eta * Real.cos (2 * t) +
          projAngleDelta nb eta * Real.sin (2 * t))) / 2 :=
    funext (projAngleObj_eq_half_sub na nb eta)
  rw [hfun]
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 ψ := by
    simpa using (hasDerivAt_id ψ).const_mul (2 : ℝ)
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * ψ) * 2) ψ :=
    (Real.hasDerivAt_cos (2 * ψ)).comp ψ h2t
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * ψ) * 2) ψ :=
    (Real.hasDerivAt_sin (2 * ψ)).comp ψ h2t
  have hcomb := (hcos.const_mul (projAngleGamma na nb eta)).add
    (hsin.const_mul (projAngleDelta nb eta))
  have hsub := ((hasDerivAt_const ψ (na ^ 2 + nb ^ 2)).sub hcomb).div_const 2
  convert hsub using 1
  ring

private lemma complex_norm_mk_eq_sqrt (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

private lemma cos_arg_mul_norm (z : ℂ) :
    ‖z‖ * Real.cos z.arg = z.re := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

private lemma sin_arg_mul_norm (z : ℂ) :
    ‖z‖ * Real.sin z.arg = z.im := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- Amplitude-phase factorization `γ sin(2ψ) - δ cos(2ψ) = √(γ² + δ²) sin(2ψ - Ω)` (`\eqref{eq24}`,
second equality), valid for all `na, nb, eta, ψ : ℝ` with `Ω = Complex.arg ⟨γ, δ⟩`. -/
theorem projAngleDeriv_eq_amplitude_sin (na nb eta ψ : ℝ) :
    let γ := projAngleGamma na nb eta
    let δ := projAngleDelta nb eta
    γ * Real.sin (2 * ψ) - δ * Real.cos (2 * ψ) =
      √(γ ^ 2 + δ ^ 2) * Real.sin (2 * ψ - Complex.arg ⟨γ, δ⟩) := by
  intro γ δ
  let z : ℂ := ⟨γ, δ⟩
  have hre : ‖z‖ * Real.cos z.arg = γ := cos_arg_mul_norm z
  have him : ‖z‖ * Real.sin z.arg = δ := sin_arg_mul_norm z
  rw [← complex_norm_mk_eq_sqrt γ δ, Real.sin_sub]
  change γ * Real.sin (2 * ψ) - δ * Real.cos (2 * ψ) =
    ‖z‖ * (Real.sin (2 * ψ) * Real.cos z.arg - Real.cos (2 * ψ) * Real.sin z.arg)
  linear_combination Real.sin (2 * ψ) * hre.symm - Real.cos (2 * ψ) * him.symm

/-- Exact closed-form evaluation at `projAngleStar`:
`g(ψ⋆) = (na² + nb² - √(γ² + δ²)) / 2`. -/
theorem projAngleObj_projAngleStar_eq (na nb eta : ℝ) :
    projAngleObj na nb eta (projAngleStar na nb eta) =
      (na ^ 2 + nb ^ 2 -
        √(projAngleGamma na nb eta ^ 2 + projAngleDelta nb eta ^ 2)) / 2 := by
  set γ := projAngleGamma na nb eta
  set δ := projAngleDelta nb eta
  let z : ℂ := ⟨γ, δ⟩
  have h2 : 2 * projAngleStar na nb eta = z.arg := by rw [projAngleStar_def]; ring
  rw [projAngleObj_eq_half_sub, h2, ← complex_norm_mk_eq_sqrt γ δ]
  have hre : ‖z‖ * Real.cos z.arg = γ := cos_arg_mul_norm z
  have him : ‖z‖ * Real.sin z.arg = δ := sin_arg_mul_norm z
  have hcs : Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2 = 1 := Real.cos_sq_add_sin_sq z.arg
  have hdot : γ * Real.cos z.arg + δ * Real.sin z.arg = ‖z‖ := by
    calc
      γ * Real.cos z.arg + δ * Real.sin z.arg
          = ‖z‖ * (Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2) := by rw [← hre, ← him]; ring
      _ = ‖z‖ := by rw [hcs, mul_one]
  change (na ^ 2 + nb ^ 2 - (γ * Real.cos z.arg + δ * Real.sin z.arg)) / 2 =
    (na ^ 2 + nb ^ 2 - ‖z‖) / 2
  rw [hdot]

/-- **Unconditional global optimality of `projAngleStar`** (`\eqref{eq22b}`, `\eqref{eq25}`):
for all `na, nb, eta, ψ : ℝ`, `projAngleObj na nb eta (projAngleStar na nb eta) ≤
projAngleObj na nb eta ψ`. -/
theorem projAngleObj_projAngleStar_le (na nb eta ψ : ℝ) :
    projAngleObj na nb eta (projAngleStar na nb eta) ≤ projAngleObj na nb eta ψ := by
  set γ := projAngleGamma na nb eta
  set δ := projAngleDelta nb eta
  rw [projAngleObj_projAngleStar_eq, projAngleObj_eq_half_sub]
  have hcs_sq : (γ * Real.cos (2 * ψ) + δ * Real.sin (2 * ψ)) ^ 2 ≤ γ ^ 2 + δ ^ 2 := by
    have hlag : (γ ^ 2 + δ ^ 2) * (Real.cos (2 * ψ) ^ 2 + Real.sin (2 * ψ) ^ 2) -
        (γ * Real.cos (2 * ψ) + δ * Real.sin (2 * ψ)) ^ 2 =
        (γ * Real.sin (2 * ψ) - δ * Real.cos (2 * ψ)) ^ 2 := by ring
    rw [Real.cos_sq_add_sin_sq, mul_one] at hlag
    nlinarith [sq_nonneg (γ * Real.sin (2 * ψ) - δ * Real.cos (2 * ψ))]
  have hle : γ * Real.cos (2 * ψ) + δ * Real.sin (2 * ψ) ≤ √(γ ^ 2 + δ ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hcs_sq)
  linarith

/-- Whenever `eta ∈ [0, π / 2]`, the minimizer `projAngleStar na nb eta` belongs to `[0, eta]`. -/
theorem projAngleStar_mem_Icc (na nb : ℝ) {eta : ℝ} (heta : eta ∈ Set.Icc 0 (Real.pi / 2)) :
    projAngleStar na nb eta ∈ Set.Icc 0 eta := by
  set γ := projAngleGamma na nb eta
  set δ := projAngleDelta nb eta
  let z : ℂ := ⟨γ, δ⟩
  have h2eta_nn : 0 ≤ 2 * eta := by linarith [heta.1]
  have h2eta_pi : 2 * eta ≤ Real.pi := by linarith [heta.2]
  have hsin_nn : 0 ≤ Real.sin (2 * eta) := Real.sin_nonneg_of_nonneg_of_le_pi h2eta_nn h2eta_pi
  have hδ_nn : 0 ≤ δ := mul_nonneg (sq_nonneg nb) hsin_nn
  have harg_nn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hδ_nn
  refine ⟨by rw [projAngleStar_def]; linarith, ?_⟩
  by_cases hz : z = 0
  · have h0 : z.arg = 0 := by simp [hz]
    rw [projAngleStar_def, h0]
    linarith [heta.1]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have harg_le_pi : z.arg ≤ Real.pi := Complex.arg_le_pi z
    have hre : ‖z‖ * Real.cos z.arg = γ := cos_arg_mul_norm z
    have him : ‖z‖ * Real.sin z.arg = δ := sin_arg_mul_norm z
    have hsin_diff : ‖z‖ * Real.sin (2 * eta - z.arg) = na ^ 2 * Real.sin (2 * eta) := by
      rw [Real.sin_sub]
      calc
        ‖z‖ * (Real.sin (2 * eta) * Real.cos z.arg - Real.cos (2 * eta) * Real.sin z.arg)
            = Real.sin (2 * eta) * (‖z‖ * Real.cos z.arg) -
                Real.cos (2 * eta) * (‖z‖ * Real.sin z.arg) := by ring
        _ = Real.sin (2 * eta) * γ - Real.cos (2 * eta) * δ := by rw [hre, him]
        _ = Real.sin (2 * eta) * (na ^ 2 + nb ^ 2 * Real.cos (2 * eta)) -
              Real.cos (2 * eta) * (nb ^ 2 * Real.sin (2 * eta)) := by
            dsimp only [γ, δ]; rw [projAngleGamma_def, projAngleDelta_def]
        _ = na ^ 2 * Real.sin (2 * eta) := by ring
    have hsin_sub_nn : 0 ≤ Real.sin (2 * eta - z.arg) :=
      nonneg_of_mul_nonneg_right (hsin_diff.symm ▸ mul_nonneg (sq_nonneg na) hsin_nn) hnorm_pos
    by_contra hgt
    rw [projAngleStar_def] at hgt
    have hlt_arg : 2 * eta < z.arg := by linarith
    have hneg_sin : Real.sin (2 * eta - z.arg) < 0 := by
      rw [show 2 * eta - z.arg = -(z.arg - 2 * eta) by ring, Real.sin_neg, neg_lt_zero]
      apply Real.sin_pos_of_pos_of_lt_pi (by linarith)
      by_cases h2eta0 : 2 * eta = 0
      · have heta0 : eta = 0 := by linarith
        have hγ_pos : 0 < γ := by
          have hz_ne : ¬(γ = 0 ∧ δ = 0) := fun ⟨h1, h2⟩ ↦ hz (Complex.ext h1 h2)
          have hδ0 : δ = 0 := by simp [δ, projAngleDelta_def, heta0]
          have hγ_nn : 0 ≤ γ := by
            simp only [γ, projAngleGamma_def, heta0, mul_zero, Real.cos_zero, mul_one]
            positivity
          exact lt_of_le_of_ne hγ_nn fun h0 ↦ hz_ne ⟨h0.symm, hδ0⟩
        have harg0 : z.arg = 0 := Complex.arg_eq_zero_iff.mpr
          ⟨hγ_pos.le, by simp [z, δ, projAngleDelta_def, heta0]⟩
        linarith
      · have h2eta_pos : 0 < 2 * eta := lt_of_le_of_ne h2eta_nn (Ne.symm h2eta0)
        linarith [harg_le_pi]
    linarith

/-- Strict interior localization: if `na ≠ 0`, `nb ≠ 0`, and `eta ∈ (0, π / 2)`, then
`projAngleStar na nb eta ∈ (0, eta)`. -/
theorem projAngleStar_mem_Ioo {na nb eta : ℝ} (hna : na ≠ 0) (hnb : nb ≠ 0)
    (heta : eta ∈ Set.Ioo 0 (Real.pi / 2)) :
    projAngleStar na nb eta ∈ Set.Ioo 0 eta := by
  have hmem := projAngleStar_mem_Icc na nb ⟨heta.1.le, heta.2.le⟩
  have hsin_pos : 0 < Real.sin (2 * eta) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [heta.1]) (by linarith [heta.2])
  have hδ_pos : 0 < projAngleDelta nb eta := mul_pos (sq_pos_of_ne_zero hnb) hsin_pos
  let z : ℂ := ⟨projAngleGamma na nb eta, projAngleDelta nb eta⟩
  have harg_ne_zero : z.arg ≠ 0 := fun h0 ↦ hδ_pos.ne' (Complex.arg_eq_zero_iff.mp h0).2
  refine ⟨lt_of_le_of_ne hmem.1 fun h0 ↦ harg_ne_zero (by rw [projAngleStar_def] at h0; linarith),
    lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
  have harg_eq : z.arg = 2 * eta := by rw [projAngleStar_def] at heq; linarith
  have hre : ‖z‖ * Real.cos z.arg = projAngleGamma na nb eta := cos_arg_mul_norm z
  have him : ‖z‖ * Real.sin z.arg = projAngleDelta nb eta := sin_arg_mul_norm z
  rw [harg_eq] at hre him
  have hna_sq : na ^ 2 * Real.sin (2 * eta) = 0 := by
    calc
      na ^ 2 * Real.sin (2 * eta)
          = (na ^ 2 + nb ^ 2 * Real.cos (2 * eta)) * Real.sin (2 * eta) -
              (nb ^ 2 * Real.sin (2 * eta)) * Real.cos (2 * eta) := by ring
      _ = ‖z‖ * Real.cos (2 * eta) * Real.sin (2 * eta) -
            ‖z‖ * Real.sin (2 * eta) * Real.cos (2 * eta) := by
          rw [← projAngleGamma_def, ← projAngleDelta_def, ← hre, ← him]
      _ = 0 := by ring
  exact (mul_ne_zero (sq_pos_of_ne_zero hna).ne' hsin_pos.ne') hna_sq

/-- Agreement with principal `arctan(δ / γ) / 2` (`\eqref{eq23}`, `\eqref{eq25}`) whenever
`0 < γ`. -/
theorem projAngleStar_eq_arctan_div_two {na nb eta : ℝ}
    (hγ : 0 < projAngleGamma na nb eta) :
    projAngleStar na nb eta =
      Real.arctan (projAngleDelta nb eta / projAngleGamma na nb eta) / 2 := by
  let z : ℂ := ⟨projAngleGamma na nb eta, projAngleDelta nb eta⟩
  have hz : z ≠ 0 := fun h ↦ hγ.ne' (congrArg Complex.re h)
  have hcos_pos : 0 < Real.cos z.arg := by
    rw [Complex.cos_arg hz]
    exact div_pos hγ (norm_pos_iff.mpr hz)
  have hlt1 : -(Real.pi / 2) < z.arg := by
    by_contra hle
    push Not at hle
    have hgt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    have hc : Real.cos z.arg ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    linarith
  have hlt2 : z.arg < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hle : z.arg ≤ Real.pi := Complex.arg_le_pi z
    have hc : Real.cos z.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    linarith
  have htan : Real.tan z.arg = projAngleDelta nb eta / projAngleGamma na nb eta := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hz)]
  rw [projAngleStar_def, ← htan, Real.arctan_tan hlt1 hlt2]

/-- Uniqueness of the stationary point of `projAngleObj` on `[0, eta]`
(`\eqref{eq24}`–`\eqref{eq25}`) when `eta ∈ [0, π / 2)` and
`(projAngleGamma na nb eta, projAngleDelta nb eta) ≠ (0, 0)`. -/
theorem eq_projAngleStar_of_deriv_eq_zero {na nb eta ψ : ℝ}
    (heta : eta ∈ Set.Ico 0 (Real.pi / 2))
    (hndeg : projAngleGamma na nb eta ≠ 0 ∨ projAngleDelta nb eta ≠ 0)
    (hψ : ψ ∈ Set.Icc 0 eta)
    (hcrit : projAngleGamma na nb eta * Real.sin (2 * ψ) -
      projAngleDelta nb eta * Real.cos (2 * ψ) = 0) :
    ψ = projAngleStar na nb eta := by
  set γ := projAngleGamma na nb eta
  set δ := projAngleDelta nb eta
  let z : ℂ := ⟨γ, δ⟩
  have hstar_mem := projAngleStar_mem_Icc na nb ⟨heta.1, heta.2.le⟩
  have hz_ne : z ≠ 0 := by
    rcases hndeg with hγ | hδ
    · exact fun h ↦ hγ (congrArg Complex.re h)
    · exact fun h ↦ hδ (congrArg Complex.im h)
  have hnorm_pos : 0 < √(γ ^ 2 + δ ^ 2) := by
    rw [← complex_norm_mk_eq_sqrt]; exact norm_pos_iff.mpr hz_ne
  rw [projAngleDeriv_eq_amplitude_sin] at hcrit
  have hsin0 : Real.sin (2 * ψ - z.arg) = 0 :=
    (mul_eq_zero.mp hcrit).resolve_left hnorm_pos.ne'
  have harg_nn : 0 ≤ z.arg := by
    have := hstar_mem.1; rw [projAngleStar_def] at this; linarith
  have harg_le : z.arg ≤ 2 * eta := by
    have := hstar_mem.2; rw [projAngleStar_def] at this; linarith
  have hdiff_gt : -Real.pi < 2 * ψ - z.arg := by linarith [hψ.1, heta.2]
  have hdiff_lt : 2 * ψ - z.arg < Real.pi := by linarith [hψ.2, heta.2]
  have hdiff0 : 2 * ψ - z.arg = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hs : Real.sin (-(2 * ψ - z.arg)) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hs
      linarith
    · have hs : Real.sin (2 * ψ - z.arg) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi hpos hdiff_lt
      linarith
  rw [projAngleStar_def]
  linarith

end TrigOptimization

/-! ### Gram equations `(26)`–`(28)` and general-`θ` planar cone candidates -/

section GramEquations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Right-hand side vector `d_narr` in `\eqref{eq27}` for projection onto
`\mathcal{C}_\mathrm{narr}`. -/
noncomputable def dNarr (na nb phi theta ψ : ℝ) : Fin 4 → ℝ :=
  ![na * na * Real.cos ψ ^ 2,
    na * nb * Real.cos ψ * Real.cos (phi - ψ),
    na * nb * Real.cos (phi - theta - ψ) * Real.cos (theta + ψ),
    nb * nb * Real.cos (phi - theta - ψ) ^ 2]

theorem dNarr_def (na nb phi theta ψ : ℝ) :
    dNarr na nb phi theta ψ =
      ![na * na * Real.cos ψ ^ 2,
        na * nb * Real.cos ψ * Real.cos (phi - ψ),
        na * nb * Real.cos (phi - theta - ψ) * Real.cos (theta + ψ),
        nb * nb * Real.cos (phi - theta - ψ) ^ 2] := rfl

/-- Right-hand side vector `d_wide` in `\eqref{eq28}` for projection onto
`\mathcal{C}_\mathrm{wide}`. -/
noncomputable def dWide (na nb phi theta ψ : ℝ) : Fin 4 → ℝ :=
  ![na * na * Real.cos ψ ^ 2,
    na * nb * Real.cos ψ * Real.cos (phi + ψ),
    na * nb * Real.cos (theta - phi - ψ) * Real.cos (theta - ψ),
    nb * nb * Real.cos (theta - phi - ψ) ^ 2]

theorem dWide_def (na nb phi theta ψ : ℝ) :
    dWide na nb phi theta ψ =
      ![na * na * Real.cos ψ ^ 2,
        na * nb * Real.cos ψ * Real.cos (phi + ψ),
        na * nb * Real.cos (theta - phi - ψ) * Real.cos (theta - ψ),
        nb * nb * Real.cos (theta - phi - ψ) ^ 2] := rfl

/-- Planar candidate pair `(z_α, z_β)` for `\mathcal{C}_\mathrm{narr}` (`\eqref{eq22}`,
`\eqref{eq27}`) constructed in `span ℝ {α, β}` using the Gram–Schmidt frame `(e₁, e₂)`. -/
noncomputable def coneProjPairNarr (α β : V) (theta ψ : ℝ) : V × V :=
  let e₁ := ‖α‖⁻¹ • α
  let bp := EuclideanGeometry.orthComplProj α β
  let e₂ := ‖bp‖⁻¹ • bp
  let phi := InnerProductGeometry.angle α β
  let u := Real.cos ψ • e₁ + Real.sin ψ • e₂
  let v := Real.cos (theta + ψ) • e₁ + Real.sin (theta + ψ) • e₂
  ((‖α‖ * Real.cos ψ) • u, (‖β‖ * Real.cos (phi - theta - ψ)) • v)

theorem coneProjPairNarr_def (α β : V) (theta ψ : ℝ) :
    coneProjPairNarr α β theta ψ =
      let e₁ := ‖α‖⁻¹ • α
      let bp := EuclideanGeometry.orthComplProj α β
      let e₂ := ‖bp‖⁻¹ • bp
      let phi := InnerProductGeometry.angle α β
      let u := Real.cos ψ • e₁ + Real.sin ψ • e₂
      let v := Real.cos (theta + ψ) • e₁ + Real.sin (theta + ψ) • e₂
      ((‖α‖ * Real.cos ψ) • u, (‖β‖ * Real.cos (phi - theta - ψ)) • v) := rfl

/-- Planar candidate pair `(z_α, z_β)` for `\mathcal{C}_\mathrm{wide}` (`\eqref{eq22}`,
`\eqref{eq28}`) constructed in `span ℝ {α, β}`. -/
noncomputable def coneProjPairWide (α β : V) (theta ψ : ℝ) : V × V :=
  let e₁ := ‖α‖⁻¹ • α
  let bp := EuclideanGeometry.orthComplProj α β
  let e₂ := ‖bp‖⁻¹ • bp
  let phi := InnerProductGeometry.angle α β
  let u := Real.cos ψ • e₁ - Real.sin ψ • e₂
  let v := Real.cos (theta - ψ) • e₁ + Real.sin (theta - ψ) • e₂
  ((‖α‖ * Real.cos ψ) • u, (‖β‖ * Real.cos (theta - phi - ψ)) • v)

theorem coneProjPairWide_def (α β : V) (theta ψ : ℝ) :
    coneProjPairWide α β theta ψ =
      let e₁ := ‖α‖⁻¹ • α
      let bp := EuclideanGeometry.orthComplProj α β
      let e₂ := ‖bp‖⁻¹ • bp
      let phi := InnerProductGeometry.angle α β
      let u := Real.cos ψ • e₁ - Real.sin ψ • e₂
      let v := Real.cos (theta - ψ) • e₁ + Real.sin (theta - ψ) • e₂
      ((‖α‖ * Real.cos ψ) • u, (‖β‖ * Real.cos (theta - phi - ψ)) • v) := rfl

private lemma gs_frame_props {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) :
    let e₁ := ‖α‖⁻¹ • α
    let bp := EuclideanGeometry.orthComplProj α β
    let e₂ := ‖bp‖⁻¹ • bp
    let phi := InnerProductGeometry.angle α β
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      α = ‖α‖ • e₁ ∧
      β = (‖β‖ * Real.cos phi) • e₁ + (‖β‖ * Real.sin phi) • e₂ := by
  intro e₁ bp e₂ phi
  have hnα : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hnbp : 0 < ‖bp‖ := norm_pos_iff.mpr hbp
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnα.le), inv_mul_cancel₀ hnα.ne']
  have he₂ : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnbp.le), inv_mul_cancel₀ hnbp.ne']
  have horth : ⟪e₁, e₂⟫ = 0 := by
    dsimp only [e₁, e₂, bp]
    rw [real_inner_smul_left, real_inner_smul_right, EuclideanGeometry.inner_orthComplProj_right,
      mul_zero, mul_zero]
  have hα_eq : α = ‖α‖ • e₁ := by
    dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hnα.ne', one_smul]
  have hcos : ⟪e₁, β⟫ = ‖β‖ * Real.cos phi := by
    dsimp only [e₁, phi]
    rw [real_inner_smul_left, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    field_simp [hnα.ne']
  have hbp_decomp : β = ⟪e₁, β⟫ • e₁ + ‖bp‖ • e₂ := by
    have hproj := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he₁ β
    have hbp_eq : EuclideanGeometry.orthComplProj e₁ β = bp :=
      EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero hnα.ne') α ▸ rfl
    have he₂_smul : ‖bp‖ • e₂ = bp := by
      dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hnbp.ne', one_smul]
    rw [hbp_eq] at hproj
    rw [he₂_smul, hproj]
  have hnb_sq : ‖β‖ ^ 2 = ⟪e₁, β⟫ ^ 2 + ‖bp‖ ^ 2 := by
    have hp := EuclideanGeometry.norm_sq_eq_inner_sq_add_norm_orthComplProj_sq he₁ β
    rwa [EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero hnα.ne') α] at hp
  have hsin_sq : (‖β‖ * Real.sin phi) ^ 2 = ‖bp‖ ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq phi
    calc
      (‖β‖ * Real.sin phi) ^ 2 = ‖β‖ ^ 2 * (1 - Real.cos phi ^ 2) := by
        rw [show 1 - Real.cos phi ^ 2 = Real.sin phi ^ 2 by linarith [hcs]]; ring
      _ = ‖β‖ ^ 2 - (‖β‖ * Real.cos phi) ^ 2 := by ring
      _ = ‖bp‖ ^ 2 := by rw [← hcos, hnb_sq]; ring
  have hsin : ‖β‖ * Real.sin phi = ‖bp‖ :=
    (sq_eq_sq₀ (mul_nonneg (norm_nonneg β) (InnerProductGeometry.sin_angle_nonneg α β))
      hnbp.le).mp hsin_sq
  refine ⟨he₁, he₂, horth, hα_eq, ?_⟩
  rw [hcos, ← hsin] at hbp_decomp
  exact hbp_decomp

private lemma inner_combo {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (a₁ a₂ b₁ b₂ : ℝ) :
    ⟪a₁ • e₁ + a₂ • e₂, b₁ • e₁ + b₂ • e₂⟫ = a₁ * b₁ + a₂ * b₂ := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, h11, h12, h21, h22]
  ring

private lemma norm_sq_combo {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (a₁ a₂ : ℝ) : ‖a₁ • e₁ + a₂ • e₂‖ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_combo he₁ he₂ h12]; ring

private lemma coneProjPairNarr_coords (α β : V) (theta ψ : ℝ) :
    let e₁ := ‖α‖⁻¹ • α
    let bp := EuclideanGeometry.orthComplProj α β
    let e₂ := ‖bp‖⁻¹ • bp
    let phi := InnerProductGeometry.angle α β
    (coneProjPairNarr α β theta ψ).1 =
        (‖α‖ * Real.cos ψ * Real.cos ψ) • e₁ + (‖α‖ * Real.cos ψ * Real.sin ψ) • e₂ ∧
      (coneProjPairNarr α β theta ψ).2 =
        (‖β‖ * Real.cos (phi - theta - ψ) * Real.cos (theta + ψ)) • e₁ +
          (‖β‖ * Real.cos (phi - theta - ψ) * Real.sin (theta + ψ)) • e₂ := by
  dsimp only [coneProjPairNarr]
  refine ⟨?_, ?_⟩
  · rw [smul_add, smul_smul (‖α‖ * Real.cos ψ), smul_smul (‖α‖ * Real.cos ψ)]
  · rw [smul_add, smul_smul (‖β‖ * Real.cos _), smul_smul (‖β‖ * Real.cos _)]

private lemma coneProjPairWide_coords (α β : V) (theta ψ : ℝ) :
    let e₁ := ‖α‖⁻¹ • α
    let bp := EuclideanGeometry.orthComplProj α β
    let e₂ := ‖bp‖⁻¹ • bp
    let phi := InnerProductGeometry.angle α β
    (coneProjPairWide α β theta ψ).1 =
        (‖α‖ * Real.cos ψ * Real.cos ψ) • e₁ + (-‖α‖ * Real.cos ψ * Real.sin ψ) • e₂ ∧
      (coneProjPairWide α β theta ψ).2 =
        (‖β‖ * Real.cos (theta - phi - ψ) * Real.cos (theta - ψ)) • e₁ +
          (‖β‖ * Real.cos (theta - phi - ψ) * Real.sin (theta - ψ)) • e₂ := by
  dsimp only [coneProjPairWide]
  refine ⟨?_, ?_⟩
  · rw [smul_sub, smul_smul (‖α‖ * Real.cos ψ), smul_smul (‖α‖ * Real.cos ψ),
      neg_mul, neg_mul, neg_smul, ← sub_eq_add_neg]
  · rw [smul_add, smul_smul (‖β‖ * Real.cos _), smul_smul (‖β‖ * Real.cos _)]

/-- **Exact squared-distance reduction `(22a) ⇔ (22b)` for `\mathcal{C}_\mathrm{narr}`**: on
linearly independent `(α, β)`, `‖α - z_α‖² + ‖β - z_β‖² = projAngleObj ‖α‖ ‖β‖ (ϕ - θ) ψ`. -/
theorem coneProjPairNarr_dist_sq {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) (theta ψ : ℝ) :
    let p := coneProjPairNarr α β theta ψ
    ‖α - p.1‖ ^ 2 + ‖β - p.2‖ ^ 2 =
      projAngleObj ‖α‖ ‖β‖ (InnerProductGeometry.angle α β - theta) ψ := by
  intro p
  obtain ⟨he₁, he₂, h12, hα_eq, hβ_eq⟩ := gs_frame_props hα hbp
  obtain ⟨hp1, hp2⟩ := coneProjPairNarr_coords α β theta ψ
  set e₁ := ‖α‖⁻¹ • α
  set bp := EuclideanGeometry.orthComplProj α β
  set e₂ := ‖bp‖⁻¹ • bp
  set phi := InnerProductGeometry.angle α β
  have hd1 : α - p.1 =
      (‖α‖ * (1 - Real.cos ψ ^ 2)) • e₁ + (-‖α‖ * Real.cos ψ * Real.sin ψ) • e₂ := by
    rw [congrArg (· - p.1) hα_eq, hp1]
    calc
      ‖α‖ • e₁ - ((‖α‖ * Real.cos ψ * Real.cos ψ) • e₁ + (‖α‖ * Real.cos ψ * Real.sin ψ) • e₂)
          = (‖α‖ - ‖α‖ * Real.cos ψ * Real.cos ψ) • e₁ +
              (-(‖α‖ * Real.cos ψ * Real.sin ψ)) • e₂ := by
            rw [sub_add_eq_sub_sub, sub_smul, sub_eq_add_neg, neg_smul]
      _ = (‖α‖ * (1 - Real.cos ψ ^ 2)) • e₁ + (-‖α‖ * Real.cos ψ * Real.sin ψ) • e₂ := by
          congr 2 <;> ring
  have hd2 : β - p.2 =
      (‖β‖ * Real.cos phi - ‖β‖ * Real.cos (phi - theta - ψ) * Real.cos (theta + ψ)) • e₁ +
        (‖β‖ * Real.sin phi - ‖β‖ * Real.cos (phi - theta - ψ) * Real.sin (theta + ψ)) • e₂ := by
    rw [congrArg (· - p.2) hβ_eq, hp2, sub_smul, sub_smul]
    abel
  rw [hd1, hd2, norm_sq_combo he₁ he₂ h12, norm_sq_combo he₁ he₂ h12, projAngleObj_def]
  have hcs1 := Real.cos_sq_add_sin_sq ψ
  have hcs2 := Real.cos_sq_add_sin_sq (theta + ψ)
  have hcos_p : Real.cos phi =
      Real.cos (phi - theta - ψ) * Real.cos (theta + ψ) -
        Real.sin (phi - theta - ψ) * Real.sin (theta + ψ) := by
    calc Real.cos phi
      _ = Real.cos ((phi - theta - ψ) + (theta + ψ)) := by congr 1; ring
      _ = Real.cos (phi - theta - ψ) * Real.cos (theta + ψ) -
            Real.sin (phi - theta - ψ) * Real.sin (theta + ψ) := Real.cos_add _ _
  have hsin_p : Real.sin phi =
      Real.sin (phi - theta - ψ) * Real.cos (theta + ψ) +
        Real.cos (phi - theta - ψ) * Real.sin (theta + ψ) := by
    calc Real.sin phi
      _ = Real.sin ((phi - theta - ψ) + (theta + ψ)) := by congr 1; ring
      _ = Real.sin (phi - theta - ψ) * Real.cos (theta + ψ) +
            Real.cos (phi - theta - ψ) * Real.sin (theta + ψ) := Real.sin_add _ _
  rw [hcos_p, hsin_p]
  have h1 : (1 - Real.cos ψ ^ 2) = Real.sin ψ ^ 2 := by linarith [hcs1]
  rw [h1]
  calc
    (‖α‖ * Real.sin ψ ^ 2) ^ 2 + (-‖α‖ * Real.cos ψ * Real.sin ψ) ^ 2 +
        ((‖β‖ * (Real.cos (phi - theta - ψ) * Real.cos (theta + ψ) -
              Real.sin (phi - theta - ψ) * Real.sin (theta + ψ)) -
            ‖β‖ * Real.cos (phi - theta - ψ) * Real.cos (theta + ψ)) ^ 2 +
          (‖β‖ * (Real.sin (phi - theta - ψ) * Real.cos (theta + ψ) +
              Real.cos (phi - theta - ψ) * Real.sin (theta + ψ)) -
            ‖β‖ * Real.cos (phi - theta - ψ) * Real.sin (theta + ψ)) ^ 2)
        = ‖α‖ ^ 2 * Real.sin ψ ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) +
            ‖β‖ ^ 2 * Real.sin (phi - theta - ψ) ^ 2 *
              (Real.cos (theta + ψ) ^ 2 + Real.sin (theta + ψ) ^ 2) := by ring
    _ = ‖α‖ ^ 2 * Real.sin ψ ^ 2 + ‖β‖ ^ 2 * Real.sin (phi - theta - ψ) ^ 2 := by
        rw [hcs1, hcs2, mul_one, mul_one]

/-- **Exact squared-distance reduction for `\mathcal{C}_\mathrm{wide}`**: on linearly independent
`(α, β)`, `‖α - z_α‖² + ‖β - z_β‖² = projAngleObj ‖α‖ ‖β‖ (θ - ϕ) ψ`. -/
theorem coneProjPairWide_dist_sq {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) (theta ψ : ℝ) :
    let p := coneProjPairWide α β theta ψ
    ‖α - p.1‖ ^ 2 + ‖β - p.2‖ ^ 2 =
      projAngleObj ‖α‖ ‖β‖ (theta - InnerProductGeometry.angle α β) ψ := by
  intro p
  obtain ⟨he₁, he₂, h12, hα_eq, hβ_eq⟩ := gs_frame_props hα hbp
  obtain ⟨hp1, hp2⟩ := coneProjPairWide_coords α β theta ψ
  set e₁ := ‖α‖⁻¹ • α
  set bp := EuclideanGeometry.orthComplProj α β
  set e₂ := ‖bp‖⁻¹ • bp
  set phi := InnerProductGeometry.angle α β
  have hd1 : α - p.1 =
      (‖α‖ * (1 - Real.cos ψ ^ 2)) • e₁ + (‖α‖ * Real.cos ψ * Real.sin ψ) • e₂ := by
    rw [congrArg (· - p.1) hα_eq, hp1]
    calc
      ‖α‖ • e₁ - ((‖α‖ * Real.cos ψ * Real.cos ψ) • e₁ + (-‖α‖ * Real.cos ψ * Real.sin ψ) • e₂)
          = (‖α‖ - ‖α‖ * Real.cos ψ * Real.cos ψ) • e₁ +
              (‖α‖ * Real.cos ψ * Real.sin ψ) • e₂ := by
            rw [sub_smul, neg_mul, neg_mul, neg_smul]; abel
      _ = (‖α‖ * (1 - Real.cos ψ ^ 2)) • e₁ + (‖α‖ * Real.cos ψ * Real.sin ψ) • e₂ := by
          congr 2; ring
  have hd2 : β - p.2 =
      (‖β‖ * Real.cos phi - ‖β‖ * Real.cos (theta - phi - ψ) * Real.cos (theta - ψ)) • e₁ +
        (‖β‖ * Real.sin phi - ‖β‖ * Real.cos (theta - phi - ψ) * Real.sin (theta - ψ)) • e₂ := by
    rw [congrArg (· - p.2) hβ_eq, hp2, sub_smul, sub_smul]
    abel
  rw [hd1, hd2, norm_sq_combo he₁ he₂ h12, norm_sq_combo he₁ he₂ h12, projAngleObj_def]
  have hcs1 := Real.cos_sq_add_sin_sq ψ
  have hcs2 := Real.cos_sq_add_sin_sq (theta - ψ)
  have hcos_p : Real.cos phi =
      Real.cos (theta - ψ) * Real.cos (theta - phi - ψ) +
        Real.sin (theta - ψ) * Real.sin (theta - phi - ψ) := by
    calc Real.cos phi
      _ = Real.cos ((theta - ψ) - (theta - phi - ψ)) := by congr 1; ring
      _ = Real.cos (theta - ψ) * Real.cos (theta - phi - ψ) +
            Real.sin (theta - ψ) * Real.sin (theta - phi - ψ) := Real.cos_sub _ _
  have hsin_p : Real.sin phi =
      Real.sin (theta - ψ) * Real.cos (theta - phi - ψ) -
        Real.cos (theta - ψ) * Real.sin (theta - phi - ψ) := by
    calc Real.sin phi
      _ = Real.sin ((theta - ψ) - (theta - phi - ψ)) := by congr 1; ring
      _ = Real.sin (theta - ψ) * Real.cos (theta - phi - ψ) -
            Real.cos (theta - ψ) * Real.sin (theta - phi - ψ) := Real.sin_sub _ _
  rw [hcos_p, hsin_p]
  have h1 : (1 - Real.cos ψ ^ 2) = Real.sin ψ ^ 2 := by linarith [hcs1]
  rw [h1]
  calc
    (‖α‖ * Real.sin ψ ^ 2) ^ 2 + (‖α‖ * Real.cos ψ * Real.sin ψ) ^ 2 +
        ((‖β‖ * (Real.cos (theta - ψ) * Real.cos (theta - phi - ψ) +
              Real.sin (theta - ψ) * Real.sin (theta - phi - ψ)) -
            ‖β‖ * Real.cos (theta - phi - ψ) * Real.cos (theta - ψ)) ^ 2 +
          (‖β‖ * (Real.sin (theta - ψ) * Real.cos (theta - phi - ψ) -
              Real.cos (theta - ψ) * Real.sin (theta - phi - ψ)) -
            ‖β‖ * Real.cos (theta - phi - ψ) * Real.sin (theta - ψ)) ^ 2)
        = ‖α‖ ^ 2 * Real.sin ψ ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) +
            ‖β‖ ^ 2 * Real.sin (theta - phi - ψ) ^ 2 *
              (Real.cos (theta - ψ) ^ 2 + Real.sin (theta - ψ) ^ 2) := by ring
    _ = ‖α‖ ^ 2 * Real.sin ψ ^ 2 + ‖β‖ ^ 2 * Real.sin (theta - phi - ψ) ^ 2 := by
        rw [hcs1, hcs2, mul_one, mul_one]

/-- **Exact Gram linear system `(26)` with right-hand side `d_narr` `(27)`**: on linearly
independent `(α, β)`, `![⟪α, z_α⟫, ⟪β, z_α⟫, ⟪α, z_β⟫, ⟪β, z_β⟫] = dNarr ‖α‖ ‖β‖ ϕ θ ψ`. -/
theorem inner_coneProjPairNarr_eq_dNarr {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) (theta ψ : ℝ) :
    let p := coneProjPairNarr α β theta ψ
    ![⟪α, p.1⟫, ⟪β, p.1⟫, ⟪α, p.2⟫, ⟪β, p.2⟫] =
      dNarr ‖α‖ ‖β‖ (InnerProductGeometry.angle α β) theta ψ := by
  intro p
  obtain ⟨he₁, he₂, h12, hα_eq, hβ_eq⟩ := gs_frame_props hα hbp
  obtain ⟨hp1, hp2⟩ := coneProjPairNarr_coords α β theta ψ
  set e₁ := ‖α‖⁻¹ • α
  set bp := EuclideanGeometry.orthComplProj α β
  set e₂ := ‖bp‖⁻¹ • bp
  set phi := InnerProductGeometry.angle α β
  have hα0 : α = ‖α‖ • e₁ + (0 : ℝ) • e₂ := by rw [zero_smul, add_zero]; exact hα_eq
  have h0 : ⟪α, p.1⟫ = ‖α‖ * ‖α‖ * Real.cos ψ ^ 2 := by
    rw [congrArg (fun x ↦ ⟪x, p.1⟫) hα0, hp1, inner_combo he₁ he₂ h12]; ring
  have h1 : ⟪β, p.1⟫ = ‖α‖ * ‖β‖ * Real.cos ψ * Real.cos (phi - ψ) := by
    rw [congrArg (fun x ↦ ⟪x, p.1⟫) hβ_eq, hp1, inner_combo he₁ he₂ h12, Real.cos_sub]; ring
  have h2 : ⟪α, p.2⟫ = ‖α‖ * ‖β‖ * Real.cos (phi - theta - ψ) * Real.cos (theta + ψ) := by
    rw [congrArg (fun x ↦ ⟪x, p.2⟫) hα0, hp2, inner_combo he₁ he₂ h12]; ring
  have h3 : ⟪β, p.2⟫ = ‖β‖ * ‖β‖ * Real.cos (phi - theta - ψ) ^ 2 := by
    rw [congrArg (fun x ↦ ⟪x, p.2⟫) hβ_eq, hp2, inner_combo he₁ he₂ h12]
    have hcos : Real.cos (phi - (theta + ψ)) =
        Real.cos phi * Real.cos (theta + ψ) + Real.sin phi * Real.sin (theta + ψ) :=
      Real.cos_sub phi (theta + ψ)
    rw [show phi - theta - ψ = phi - (theta + ψ) by ring]
    calc
      ‖β‖ * Real.cos phi * (‖β‖ * Real.cos (phi - (theta + ψ)) * Real.cos (theta + ψ)) +
          ‖β‖ * Real.sin phi * (‖β‖ * Real.cos (phi - (theta + ψ)) * Real.sin (theta + ψ))
          = ‖β‖ * ‖β‖ * Real.cos (phi - (theta + ψ)) *
              (Real.cos phi * Real.cos (theta + ψ) + Real.sin phi * Real.sin (theta + ψ)) := by ring
      _ = ‖β‖ * ‖β‖ * Real.cos (phi - (theta + ψ)) ^ 2 := by rw [← hcos]; ring
  dsimp only [dNarr, phi]
  rw [h0, h1, h2, h3]

/-- **Exact Gram linear system `(26)` with right-hand side `d_wide` `(28)`**: on linearly
independent `(α, β)`, `![⟪α, z_α⟫, ⟪β, z_α⟫, ⟪α, z_β⟫, ⟪β, z_β⟫] = dWide ‖α‖ ‖β‖ ϕ θ ψ`. -/
theorem inner_coneProjPairWide_eq_dWide {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) (theta ψ : ℝ) :
    let p := coneProjPairWide α β theta ψ
    ![⟪α, p.1⟫, ⟪β, p.1⟫, ⟪α, p.2⟫, ⟪β, p.2⟫] =
      dWide ‖α‖ ‖β‖ (InnerProductGeometry.angle α β) theta ψ := by
  intro p
  obtain ⟨he₁, he₂, h12, hα_eq, hβ_eq⟩ := gs_frame_props hα hbp
  obtain ⟨hp1, hp2⟩ := coneProjPairWide_coords α β theta ψ
  set e₁ := ‖α‖⁻¹ • α
  set bp := EuclideanGeometry.orthComplProj α β
  set e₂ := ‖bp‖⁻¹ • bp
  set phi := InnerProductGeometry.angle α β
  have hα0 : α = ‖α‖ • e₁ + (0 : ℝ) • e₂ := by rw [zero_smul, add_zero]; exact hα_eq
  have h0 : ⟪α, p.1⟫ = ‖α‖ * ‖α‖ * Real.cos ψ ^ 2 := by
    rw [congrArg (fun x ↦ ⟪x, p.1⟫) hα0, hp1, inner_combo he₁ he₂ h12]; ring
  have h1 : ⟪β, p.1⟫ = ‖α‖ * ‖β‖ * Real.cos ψ * Real.cos (phi + ψ) := by
    rw [congrArg (fun x ↦ ⟪x, p.1⟫) hβ_eq, hp1, inner_combo he₁ he₂ h12, Real.cos_add]; ring
  have h2 : ⟪α, p.2⟫ = ‖α‖ * ‖β‖ * Real.cos (theta - phi - ψ) * Real.cos (theta - ψ) := by
    rw [congrArg (fun x ↦ ⟪x, p.2⟫) hα0, hp2, inner_combo he₁ he₂ h12]; ring
  have h3 : ⟪β, p.2⟫ = ‖β‖ * ‖β‖ * Real.cos (theta - phi - ψ) ^ 2 := by
    rw [congrArg (fun x ↦ ⟪x, p.2⟫) hβ_eq, hp2, inner_combo he₁ he₂ h12]
    have hcos : Real.cos ((theta - ψ) - phi) =
        Real.cos (theta - ψ) * Real.cos phi + Real.sin (theta - ψ) * Real.sin phi :=
      Real.cos_sub (theta - ψ) phi
    rw [show theta - phi - ψ = (theta - ψ) - phi by ring]
    calc
      ‖β‖ * Real.cos phi * (‖β‖ * Real.cos (theta - ψ - phi) * Real.cos (theta - ψ)) +
          ‖β‖ * Real.sin phi * (‖β‖ * Real.cos (theta - ψ - phi) * Real.sin (theta - ψ))
          = ‖β‖ * ‖β‖ * Real.cos (theta - ψ - phi) *
              (Real.cos (theta - ψ) * Real.cos phi + Real.sin (theta - ψ) * Real.sin phi) := by ring
      _ = ‖β‖ * ‖β‖ * Real.cos (theta - ψ - phi) ^ 2 := by rw [← hcos]; ring
  dsimp only [dWide, phi]
  rw [h0, h1, h2, h3]

/-- Exact apex angle `∠ (z_α, z_β) = θ` of `coneProjPairNarr` whenever both projected components
have strictly positive cosines and `θ ∈ [0, π]`. -/
theorem angle_coneProjPairNarr {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) {theta ψ : ℝ}
    (htheta : theta ∈ Set.Icc 0 Real.pi)
    (hc1 : 0 < Real.cos ψ)
    (hc2 : 0 < Real.cos (InnerProductGeometry.angle α β - theta - ψ)) :
    let p := coneProjPairNarr α β theta ψ
    InnerProductGeometry.angle p.1 p.2 = theta := by
  intro p
  obtain ⟨he₁, he₂, h12, -, -⟩ := gs_frame_props hα hbp
  have hnα : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hnb : 0 < ‖β‖ := norm_pos_iff.mpr fun h0 ↦ hbp (by simp [h0])
  dsimp only [p, coneProjPairNarr]
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (mul_pos hnα hc1),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (mul_pos hnb hc2)]
  set e₁ := ‖α‖⁻¹ • α
  set bp := EuclideanGeometry.orthComplProj α β
  set e₂ := ‖bp‖⁻¹ • bp
  let u := Real.cos ψ • e₁ + Real.sin ψ • e₂
  let v := Real.cos (theta + ψ) • e₁ + Real.sin (theta + ψ) • e₂
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp only [u]; rw [norm_sq_combo he₁ he₂ h12, Real.cos_sq_add_sin_sq]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      dsimp only [v]; rw [norm_sq_combo he₁ he₂ h12, Real.cos_sq_add_sin_sq]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])
  have huv : ⟪u, v⟫ = Real.cos theta := by
    dsimp only [u, v]
    rw [inner_combo he₁ he₂ h12, show Real.cos theta = Real.cos ((theta + ψ) - ψ) by
      congr 1; ring, Real.cos_sub]
    ring
  rw [InnerProductGeometry.angle, huv, hu, hv, mul_one, div_one,
    Real.arccos_cos htheta.1 htheta.2]

/-- Exact apex angle `∠ (z_α, z_β) = θ` of `coneProjPairWide` whenever both projected components
have strictly positive cosines and `θ ∈ [0, π]`. -/
theorem angle_coneProjPairWide {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) {theta ψ : ℝ}
    (htheta : theta ∈ Set.Icc 0 Real.pi)
    (hc1 : 0 < Real.cos ψ)
    (hc2 : 0 < Real.cos (theta - InnerProductGeometry.angle α β - ψ)) :
    let p := coneProjPairWide α β theta ψ
    InnerProductGeometry.angle p.1 p.2 = theta := by
  intro p
  obtain ⟨he₁, he₂, h12, -, -⟩ := gs_frame_props hα hbp
  have hnα : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hnb : 0 < ‖β‖ := norm_pos_iff.mpr fun h0 ↦ hbp (by simp [h0])
  dsimp only [p, coneProjPairWide]
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (mul_pos hnα hc1),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (mul_pos hnb hc2)]
  set e₁ := ‖α‖⁻¹ • α
  set bp := EuclideanGeometry.orthComplProj α β
  set e₂ := ‖bp‖⁻¹ • bp
  let u := Real.cos ψ • e₁ + (-Real.sin ψ) • e₂
  let v := Real.cos (theta - ψ) • e₁ + Real.sin (theta - ψ) • e₂
  have hu_eq : Real.cos ψ • e₁ - Real.sin ψ • e₂ = u := by
    dsimp only [u]; rw [neg_smul, ← sub_eq_add_neg]
  rw [hu_eq]
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp only [u]; rw [norm_sq_combo he₁ he₂ h12, neg_sq, Real.cos_sq_add_sin_sq]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      dsimp only [v]; rw [norm_sq_combo he₁ he₂ h12, Real.cos_sq_add_sin_sq]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])
  have huv : ⟪u, v⟫ = Real.cos theta := by
    dsimp only [u, v]
    rw [inner_combo he₁ he₂ h12, show Real.cos theta = Real.cos ((theta - ψ) + ψ) by
      congr 1; ring, Real.cos_add]
    ring
  rw [InnerProductGeometry.angle, huv, hu, hv, mul_one, div_one,
    Real.arccos_cos htheta.1 htheta.2]

end GramEquations

/-! ### Exact Euclidean projection onto `angleConeEq V (π / 2)` (`(20)`–`(28)`) -/

section OrthoProjection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Closed-form Euclidean projection `\Pi_{\mathcal{C}_3}(α, β)` onto `angleConeEq V (π / 2)`
(`\eqref{eq20}`–`\eqref{eq28}`) in an arbitrary real inner product space `V`. -/
noncomputable def projOrthoPair (α β : V) : V × V := by
  classical
  exact
    if hα : α = 0 then (0, β)
    else if hbp : EuclideanGeometry.orthComplProj α β = 0 then
      if ‖α‖ ≤ ‖β‖ then (0, β) else (α, 0)
    else
      let e₁ := ‖α‖⁻¹ • α
      let bp := EuclideanGeometry.orthComplProj α β
      let e₂ := ‖bp‖⁻¹ • bp
      let b₁ := ⟪e₁, β⟫
      let b₂ := ‖bp‖
      let ψ := Complex.arg ⟨‖α‖ ^ 2 - b₁ ^ 2 + b₂ ^ 2, -2 * b₁ * b₂⟩ / 2
      let u := Real.cos ψ • e₁ + Real.sin ψ • e₂
      let v := (-Real.sin ψ) • e₁ + Real.cos ψ • e₂
      (⟪u, α⟫ • u, ⟪v, β⟫ • v)

theorem projOrthoPair_of_left_zero (β : V) : projOrthoPair (0 : V) β = (0, β) := by
  classical simp [projOrthoPair]

theorem projOrthoPair_of_collinear {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β = 0) :
    projOrthoPair α β = if ‖α‖ ≤ ‖β‖ then (0, β) else (α, 0) := by
  classical simp [projOrthoPair, hα, hbp]

theorem projOrthoPair_of_noncollinear {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) :
    projOrthoPair α β =
      let e₁ := ‖α‖⁻¹ • α
      let bp := EuclideanGeometry.orthComplProj α β
      let e₂ := ‖bp‖⁻¹ • bp
      let b₁ := ⟪e₁, β⟫
      let b₂ := ‖bp‖
      let ψ := Complex.arg ⟨‖α‖ ^ 2 - b₁ ^ 2 + b₂ ^ 2, -2 * b₁ * b₂⟩ / 2
      let u := Real.cos ψ • e₁ + Real.sin ψ • e₂
      let v := (-Real.sin ψ) • e₁ + Real.cos ψ • e₂
      (⟪u, α⟫ • u, ⟪v, β⟫ • v) := by
  classical simp [projOrthoPair, hα, hbp]

/-- Every image `projOrthoPair α β` satisfies `∠ (z_α, z_β) = π / 2` (`z ∈ \mathcal{C}_3`). -/
theorem projOrthoPair_mem_angleConeEq (α β : V) :
    projOrthoPair α β ∈ angleConeEq V (Real.pi / 2) := by
  rw [mem_angleConeEq_pi_div_two_iff_inner]
  by_cases hα : α = 0
  · subst hα; rw [projOrthoPair_of_left_zero]; simp
  · by_cases hbp : EuclideanGeometry.orthComplProj α β = 0
    · rw [projOrthoPair_of_collinear hα hbp]; split_ifs <;> simp
    · rw [projOrthoPair_of_noncollinear hα hbp]
      obtain ⟨he₁, he₂, h12, -, -⟩ := gs_frame_props hα hbp
      dsimp only
      rw [real_inner_smul_left, real_inner_smul_right, inner_combo he₁ he₂ h12]
      ring

/-- Fixed-point property (`\eqref{eq20}` first branch): if `(α, β) ∈ angleConeEq V (π / 2)`, then
`projOrthoPair α β = (α, β)`. -/
theorem projOrthoPair_of_mem_angleConeEq {α β : V}
    (hmem : (α, β) ∈ angleConeEq V (Real.pi / 2)) :
    projOrthoPair α β = (α, β) := by
  have horth : ⟪α, β⟫ = 0 := mem_angleConeEq_pi_div_two_iff_inner.mp hmem
  by_cases hα : α = 0
  · subst hα; exact projOrthoPair_of_left_zero β
  · have hbp_eq : EuclideanGeometry.orthComplProj α β = β :=
      (EuclideanGeometry.orthComplProj_eq_self_iff α β).mpr horth
    by_cases hβ : β = 0
    · subst hβ
      have hbp0 : EuclideanGeometry.orthComplProj α (0 : V) = 0 := by simp
      have hnotle : ¬‖α‖ ≤ ‖(0 : V)‖ := not_le.mpr (by simpa using norm_pos_iff.mpr hα)
      rw [projOrthoPair_of_collinear hα hbp0, ite_eq_right hnotle]
    · have hbp : EuclideanGeometry.orthComplProj α β ≠ 0 := hbp_eq.symm ▸ hβ
      rw [projOrthoPair_of_noncollinear hα hbp]
      have hnα : 0 < ‖α‖ := norm_pos_iff.mpr hα
      have hnb : 0 < ‖β‖ := norm_pos_iff.mpr hβ
      have hb₁ : ⟪‖α‖⁻¹ • α, β⟫ = 0 := by rw [real_inner_smul_left, horth, mul_zero]
      have hγ_pos : 0 < ‖α‖ ^ 2 + ‖EuclideanGeometry.orthComplProj α β‖ ^ 2 := by positivity
      have harg0 :
          (⟨‖α‖ ^ 2 + ‖EuclideanGeometry.orthComplProj α β‖ ^ 2, 0⟩ : ℂ).arg = 0 :=
        Complex.arg_eq_zero_iff.mpr ⟨hγ_pos.le, rfl⟩
      have hproj_self : ∀ {x : V}, x ≠ 0 → ⟪‖x‖⁻¹ • x, x⟫ • (‖x‖⁻¹ • x) = x := by
        intro x hx
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, smul_smul]
        have hnx : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
        have hcoeff : ‖x‖⁻¹ * ‖x‖ ^ 2 * ‖x‖⁻¹ = 1 := by field_simp [hnx]
        rw [hcoeff, one_smul]
      dsimp only
      simp only [hb₁, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        mul_zero, zero_mul]
      rw [harg0, zero_div, Real.cos_zero, Real.sin_zero, hbp_eq]
      simp only [one_smul, zero_smul, add_zero, neg_zero, zero_add]
      exact Prod.ext (hproj_self hα) (hproj_self hβ)

private lemma noncollinear_coeff_identities {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) :
    let e₁ := ‖α‖⁻¹ • α
    let bp := EuclideanGeometry.orthComplProj α β
    let phi := InnerProductGeometry.angle α β
    ⟪e₁, β⟫ = ‖β‖ * Real.cos phi ∧
      ‖bp‖ = ‖β‖ * Real.sin phi ∧
      projAngleGamma ‖α‖ ‖β‖ (phi - Real.pi / 2) = ‖α‖ ^ 2 - ⟪e₁, β⟫ ^ 2 + ‖bp‖ ^ 2 ∧
      projAngleDelta ‖β‖ (phi - Real.pi / 2) = -2 * ⟪e₁, β⟫ * ‖bp‖ ∧
      projAngleGamma ‖α‖ ‖β‖ (Real.pi / 2 - phi) = ‖α‖ ^ 2 - ⟪e₁, β⟫ ^ 2 + ‖bp‖ ^ 2 ∧
      projAngleDelta ‖β‖ (Real.pi / 2 - phi) = 2 * ⟪e₁, β⟫ * ‖bp‖ := by
  intro e₁ bp phi
  obtain ⟨he₁, he₂, h12, -, hβ_eq⟩ := gs_frame_props hα hbp
  set e₂ := ‖bp‖⁻¹ • bp
  have hb₁ : ⟪e₁, β⟫ = ‖β‖ * Real.cos phi := by
    conv_lhs => rw [hβ_eq]
    have h10 : e₁ = (1 : ℝ) • e₁ + (0 : ℝ) • e₂ := by simp
    conv_lhs => rw [h10]
    rw [inner_combo he₁ he₂ h12]; ring
  have hb₂ : ‖bp‖ = ‖β‖ * Real.sin phi := by
    have hproj : ⟪e₂, β⟫ = ‖β‖ * Real.sin phi := by
      have h01 : e₂ = (0 : ℝ) • e₁ + (1 : ℝ) • e₂ := by simp
      rw [h01]
      conv_lhs => rw [hβ_eq]
      rw [inner_combo he₁ he₂ h12]; ring
    have he₂_bp : ⟪e₂, β⟫ = ‖bp‖ := by
      have hidem : ⟪EuclideanGeometry.orthComplProj α β, β⟫ = ‖bp‖ ^ 2 := by
        calc ⟪EuclideanGeometry.orthComplProj α β, β⟫
          _ = ⟪EuclideanGeometry.orthComplProj α (EuclideanGeometry.orthComplProj α β), β⟫ := by
              rw [EuclideanGeometry.orthComplProj_orthComplProj]
          _ = ⟪EuclideanGeometry.orthComplProj α β, EuclideanGeometry.orthComplProj α β⟫ :=
              EuclideanGeometry.inner_orthComplProj_eq α _ β
          _ = ‖bp‖ ^ 2 := real_inner_self_eq_norm_sq bp
      dsimp only [e₂, bp] at hidem ⊢
      rw [real_inner_smul_left, hidem, sq,
        inv_mul_cancel_left₀ (norm_pos_iff.mpr hbp).ne']
    linarith
  have hcos_narr : Real.cos (2 * (phi - Real.pi / 2)) = Real.sin phi ^ 2 - Real.cos phi ^ 2 := by
    rw [show 2 * (phi - Real.pi / 2) = 2 * phi - Real.pi by ring, Real.cos_sub, Real.cos_pi,
      Real.sin_pi, Real.cos_two_mul, Real.sin_sq]
    ring
  have hsin_narr : Real.sin (2 * (phi - Real.pi / 2)) = -2 * Real.cos phi * Real.sin phi := by
    rw [show 2 * (phi - Real.pi / 2) = 2 * phi - Real.pi by ring, Real.sin_sub, Real.cos_pi,
      Real.sin_pi, Real.sin_two_mul]
    ring
  have hcos_wide : Real.cos (2 * (Real.pi / 2 - phi)) = Real.sin phi ^ 2 - Real.cos phi ^ 2 := by
    rw [show 2 * (Real.pi / 2 - phi) = Real.pi - 2 * phi by ring, Real.cos_pi_sub,
      Real.cos_two_mul, Real.sin_sq]
    ring
  have hsin_wide : Real.sin (2 * (Real.pi / 2 - phi)) = 2 * Real.cos phi * Real.sin phi := by
    rw [show 2 * (Real.pi / 2 - phi) = Real.pi - 2 * phi by ring, Real.sin_pi_sub,
      Real.sin_two_mul]
    ring
  refine ⟨hb₁, hb₂, ?_, ?_, ?_, ?_⟩
  · rw [projAngleGamma_def, hcos_narr, hb₁, hb₂]; ring
  · rw [projAngleDelta_def, hsin_narr, hb₁, hb₂]; ring
  · rw [projAngleGamma_def, hcos_wide, hb₁, hb₂]; ring
  · rw [projAngleDelta_def, hsin_wide, hb₁, hb₂]; ring

private lemma complex_arg_conj_of_im_nonneg {x y : ℝ} (hy : 0 ≤ y) (hxy : 0 < x ∨ 0 < y) :
    Complex.arg ⟨x, -y⟩ = -Complex.arg ⟨x, y⟩ := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hx : 0 < x := hxy.resolve_right (lt_irrefl 0)
    have harg0 : (⟨x, 0⟩ : ℂ).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hx.le, rfl⟩
    simp [harg0]
  · let z : ℂ := ⟨x, y⟩
    have hstar : (⟨x, -y⟩ : ℂ) = starRingEnd ℂ z := by
      apply Complex.ext <;> simp [z]
    have hne_pi : z.arg ≠ Real.pi := by
      intro hpi
      have him := (Complex.arg_eq_pi_iff.mp hpi).2
      dsimp only [z] at him
      linarith
    rw [hstar, Complex.arg_conj, ite_eq_right hne_pi]

/-- Agreement of `projOrthoPair` with `coneProjPairNarr` (`\eqref{eq23}`–`\eqref{eq27}`) for all
linearly independent `(α, β)` (in particular when `⟪α, β⟫ ≤ 0`, i.e., `ϕ ∈ [π / 2, π)`). -/
theorem projOrthoPair_eq_coneProjPairNarr {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) :
    let phi := InnerProductGeometry.angle α β
    let ψ := projAngleStar ‖α‖ ‖β‖ (phi - Real.pi / 2)
    projOrthoPair α β = coneProjPairNarr α β (Real.pi / 2) ψ := by
  intro phi ψ
  obtain ⟨he₁, he₂, h12, hα_eq, hβ_eq⟩ := gs_frame_props hα hbp
  obtain ⟨hb₁, hb₂, hγ, hδ, -, -⟩ := noncollinear_coeff_identities hα hbp
  set e₁ := ‖α‖⁻¹ • α
  set bp := EuclideanGeometry.orthComplProj α β
  set e₂ := ‖bp‖⁻¹ • bp
  have hψ_eq : Complex.arg ⟨‖α‖ ^ 2 - ⟪e₁, β⟫ ^ 2 + ‖bp‖ ^ 2, -2 * ⟪e₁, β⟫ * ‖bp‖⟩ / 2 = ψ := by
    dsimp only [ψ, projAngleStar]
    rw [hγ, hδ]
  rw [projOrthoPair_of_noncollinear hα hbp]
  dsimp only [coneProjPairNarr]
  rw [hψ_eq]
  set u := Real.cos ψ • e₁ + Real.sin ψ • e₂
  set v := (-Real.sin ψ) • e₁ + Real.cos ψ • e₂
  have hv_eq : Real.cos (Real.pi / 2 + ψ) • e₁ + Real.sin (Real.pi / 2 + ψ) • e₂ = v := by
    rw [add_comm (Real.pi / 2) ψ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have huα : ⟪u, α⟫ = ‖α‖ * Real.cos ψ := by
    have hα0 : α = ‖α‖ • e₁ + (0 : ℝ) • e₂ := by rw [zero_smul, add_zero]; exact hα_eq
    dsimp only [u]; conv_lhs => rw [hα0]
    rw [inner_combo he₁ he₂ h12]; ring
  have hvβ : ⟪v, β⟫ = ‖β‖ * Real.cos (phi - Real.pi / 2 - ψ) := by
    dsimp only [v]; conv_lhs => rw [hβ_eq]
    rw [inner_combo he₁ he₂ h12,
      show phi - Real.pi / 2 - ψ = (phi - ψ) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_sub]
    ring
  have hfst : ⟪u, α⟫ • u = (‖α‖ * Real.cos ψ) • u := by rw [huα]
  have hsnd : ⟪v, β⟫ • v =
      (‖β‖ * Real.cos (InnerProductGeometry.angle α β - Real.pi / 2 - ψ)) •
        (Real.cos (Real.pi / 2 + ψ) • e₁ + Real.sin (Real.pi / 2 + ψ) • e₂) := by
    rw [hv_eq, hvβ]
  exact Prod.ext hfst hsnd

/-- Agreement of `projOrthoPair` with `coneProjPairWide` (`\eqref{eq23}`–`\eqref{eq28}`) whenever
`0 ≤ ⟪α, β⟫` and `(α, β)` are linearly independent (`ϕ ∈ (0, π / 2]`). -/
theorem projOrthoPair_eq_coneProjPairWide {α β : V} (hα : α ≠ 0)
    (hbp : EuclideanGeometry.orthComplProj α β ≠ 0) (hab : 0 ≤ ⟪α, β⟫) :
    let phi := InnerProductGeometry.angle α β
    let ψ := projAngleStar ‖α‖ ‖β‖ (Real.pi / 2 - phi)
    projOrthoPair α β = coneProjPairWide α β (Real.pi / 2) ψ := by
  intro phi ψ
  obtain ⟨he₁, he₂, h12, hα_eq, hβ_eq⟩ := gs_frame_props hα hbp
  obtain ⟨hb₁, hb₂, -, -, hγ, hδ⟩ := noncollinear_coeff_identities hα hbp
  set e₁ := ‖α‖⁻¹ • α
  set bp := EuclideanGeometry.orthComplProj α β
  set e₂ := ‖bp‖⁻¹ • bp
  have hb₁_nn : 0 ≤ ⟪e₁, β⟫ := by
    dsimp only [e₁]; rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg α)) hab
  have hb₂_pos : 0 < ‖bp‖ := norm_pos_iff.mpr hbp
  have hδ_nn : 0 ≤ 2 * ⟪e₁, β⟫ * ‖bp‖ := by positivity
  have hpos_or : 0 < ‖α‖ ^ 2 - ⟪e₁, β⟫ ^ 2 + ‖bp‖ ^ 2 ∨ 0 < 2 * ⟪e₁, β⟫ * ‖bp‖ := by
    rcases eq_or_lt_of_le hb₁_nn with hb10 | hb1pos
    · left
      rw [← hb10]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      have hnα : 0 < ‖α‖ := norm_pos_iff.mpr hα
      positivity
    · right; positivity
  have hψ_rel :
      Complex.arg ⟨‖α‖ ^ 2 - ⟪e₁, β⟫ ^ 2 + ‖bp‖ ^ 2, -2 * ⟪e₁, β⟫ * ‖bp‖⟩ / 2 = -ψ := by
    dsimp only [ψ, projAngleStar]
    rw [hγ, hδ, show -2 * ⟪e₁, β⟫ * ‖bp‖ = -(2 * ⟪e₁, β⟫ * ‖bp‖) by ring,
      complex_arg_conj_of_im_nonneg hδ_nn hpos_or]
    ring
  rw [projOrthoPair_of_noncollinear hα hbp]
  dsimp only [coneProjPairWide]
  rw [hψ_rel, Real.cos_neg, Real.sin_neg]
  set u := Real.cos ψ • e₁ - Real.sin ψ • e₂
  set v := Real.sin ψ • e₁ + Real.cos ψ • e₂
  have hu_eq : Real.cos ψ • e₁ + (-Real.sin ψ) • e₂ = u := by
    dsimp only [u]; rw [neg_smul, ← sub_eq_add_neg]
  have hv_eq : Real.cos (Real.pi / 2 - ψ) • e₁ + Real.sin (Real.pi / 2 - ψ) • e₂ = v := by
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have huα : ⟪u, α⟫ = ‖α‖ * Real.cos ψ := by
    have hα0 : α = ‖α‖ • e₁ + (0 : ℝ) • e₂ := by rw [zero_smul, add_zero]; exact hα_eq
    dsimp only [u]; rw [sub_eq_add_neg, ← neg_smul]; conv_lhs => rw [hα0]
    rw [inner_combo he₁ he₂ h12]; ring
  have hvβ : ⟪v, β⟫ = ‖β‖ * Real.cos (Real.pi / 2 - phi - ψ) := by
    dsimp only [v]; conv_lhs => rw [hβ_eq]
    rw [inner_combo he₁ he₂ h12,
      show Real.pi / 2 - phi - ψ = Real.pi / 2 - (phi + ψ) by ring,
      Real.cos_pi_div_two_sub, Real.sin_add]
    ring
  have hfst : ⟪Real.cos ψ • e₁ + (-Real.sin ψ) • e₂, α⟫ •
      (Real.cos ψ • e₁ + (-Real.sin ψ) • e₂) = (‖α‖ * Real.cos ψ) • u := by
    rw [hu_eq, huα]
  have hsnd : ⟪- -Real.sin ψ • e₁ + Real.cos ψ • e₂, β⟫ •
      (- -Real.sin ψ • e₁ + Real.cos ψ • e₂) =
      (‖β‖ * Real.cos (Real.pi / 2 - InnerProductGeometry.angle α β - ψ)) •
        (Real.cos (Real.pi / 2 - ψ) • e₁ + Real.sin (Real.pi / 2 - ψ) • e₂) := by
    rw [neg_neg, hv_eq, hvβ]
  exact Prod.ext hfst hsnd

/-- Exact closed-form squared Euclidean projection distance onto `angleConeEq V (π / 2)` for
every `(α, β) : V × V`. -/
theorem projOrthoPair_dist_sq_eq (α β : V) :
    let p := projOrthoPair α β
    let b₁ := ⟪‖α‖⁻¹ • α, β⟫
    let b₂ := ‖EuclideanGeometry.orthComplProj α β‖
    ‖α - p.1‖ ^ 2 + ‖β - p.2‖ ^ 2 =
      (‖α‖ ^ 2 + ‖β‖ ^ 2 -
        √((‖α‖ ^ 2 - b₁ ^ 2 + b₂ ^ 2) ^ 2 + (-2 * b₁ * b₂) ^ 2)) / 2 := by
  intro p b₁ b₂
  by_cases hα : α = 0
  · subst hα
    have hp : p = (0, β) := projOrthoPair_of_left_zero β
    have hb₁ : b₁ = 0 := by simp [b₁]
    have hb₂ : b₂ = ‖β‖ := by simp [b₂]
    rw [hp, hb₁, hb₂]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, add_zero, mul_zero, zero_mul]
    rw [Real.sqrt_sq (sq_nonneg ‖β‖)]
    ring
  · by_cases hbp : EuclideanGeometry.orthComplProj α β = 0
    · have hb₂ : b₂ = 0 := by simp [b₂, hbp]
      have hb₁_sq : b₁ ^ 2 = ‖β‖ ^ 2 := by
        have hnα : 0 < ‖α‖ := norm_pos_iff.mpr hα
        have he₁ : ‖‖α‖⁻¹ • α‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnα.le), inv_mul_cancel₀ hnα.ne']
        have hnsq := EuclideanGeometry.norm_sq_eq_inner_sq_add_norm_orthComplProj_sq he₁ β
        rw [EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero hnα.ne') α, hbp, norm_zero]
          at hnsq
        dsimp only [b₁]
        linarith
      rw [hb₂, hb₁_sq]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
        Real.sqrt_sq_eq_abs]
      rw [show p = if ‖α‖ ≤ ‖β‖ then (0, β) else (α, 0) from
        projOrthoPair_of_collinear hα hbp]
      split_ifs with hle
      · have hsq : ‖α‖ ^ 2 ≤ ‖β‖ ^ 2 := sq_le_sq₀ (norm_nonneg α) (norm_nonneg β) |>.mpr hle
        rw [abs_of_nonpos (by linarith)]
        simp only [sub_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        ring
      · push Not at hle
        have hsq : ‖β‖ ^ 2 ≤ ‖α‖ ^ 2 := sq_le_sq₀ (norm_nonneg β) (norm_nonneg α) |>.mpr hle.le
        rw [abs_of_nonneg (by linarith)]
        simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero, zero_add]
        ring
    · obtain ⟨-, -, hγ, hδ, -, -⟩ := noncollinear_coeff_identities hα hbp
      have heq : p = coneProjPairNarr α β (Real.pi / 2)
          (projAngleStar ‖α‖ ‖β‖ (InnerProductGeometry.angle α β - Real.pi / 2)) :=
        projOrthoPair_eq_coneProjPairNarr hα hbp
      rw [heq, coneProjPairNarr_dist_sq hα hbp, projAngleObj_projAngleStar_eq, hγ, hδ]

end OrthoProjection

end

end OptimalGuidance

end Papers.arxiv_2310_00398
