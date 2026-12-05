module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swadesh Pal, Malay Banerjee, Roderick
   Melnik, "The Role of Soil Surface in a Sustainable Semiarid Ecosystem", arXiv:2311.01648
   (v1), https://arxiv.org/abs/2311.01648v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01648.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Dimensionalization and Parameter Calibration of the Ecosystem PDE

Formalization of the non-dimensionalization procedure (`Methods`, `\ref{NSTMV}` to
`\ref{NDSTMV}`), the specialization to the two-species water-plant model (`\ref{STMV}`), and
the empirical parameter calibration for the semiarid water-plant-herbivore PDE system in
Swadesh Pal, Malay Banerjee, and Roderick Melnik, *The Role of Soil Surface in a Sustainable
Semiarid Ecosystem* (`arXiv:2311.01648v1`), proved under standard Lean axioms.

## Main declarations
* Parameter positivity and identities: `nondimAlpha_pos`, `nondimAlpha_eq_mul_sqrt_div`,
  `nondimAx_pos`, `nondimAx_mul_sqrt_div`, `nondimAy_pos`, `nondimAy_mul_sqrt_div`,
  `nondimBeta_pos`, `nondimGamma_pos`, `nondimDu_pos`, `nondimDw_pos`, `nondimH_pos`,
  `nondimMu_pos`, `nondimEta_pos`.
* Derivative chain-rule identities: `deriv_rescaleU_t`, `deriv_rescaleU_x`, `deriv_rescaleU_y`,
  `deriv2_rescaleU_x`, `deriv2_rescaleU_y` (and counterparts for `rescaleV` and `rescaleW`).
* Non-dimensionalization theorem: `isNondimEcosystemSol_rescale`.
* Two-species specialization: `isDimensionalEcosystemSol_of_waterPlant`.
* Parameter calibration verification: `calibration_nondimAlpha_lower`,
  `calibration_nondimAlpha_upper`, `calibration_nondimBeta`, `calibration_nondimH`,
  `calibration_nondimEta_lower`, `calibration_nondimEta_upper`, `calibration_nondimAx`,
  `calibration_nondimDu`, `calibration_ostrich_grazing_bounds`.
-/

public section

namespace Papers.arxiv_2311_01648

/-! ### 1. Non-Dimensional Parameter Positivity and Algebraic Identities -/

/-- Positivity of the non-dimensional rainfall parameter `α = k₁ k₄ √(k₃ / k₂³)`. -/
theorem nondimAlpha_pos {k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄) :
    0 < nondimAlpha k₁ k₂ k₃ k₄ :=
  mul_pos (mul_pos hk₁ hk₄) (Real.sqrt_pos.mpr (div_pos hk₃ (pow_pos hk₂ 3)))

/-- Decomposition `α = k₁ k₄ √(k₃ / k₂) / k₂` separating the time scale `k₂`. -/
theorem nondimAlpha_eq_mul_sqrt_div {k₂ k₃ : ℝ} (k₁ k₄ : ℝ)
    (hk₂ : 0 < k₂) (hk₃ : 0 ≤ k₃) :
    nondimAlpha k₁ k₂ k₃ k₄ = k₁ * k₄ * Real.sqrt (k₃ / k₂) / k₂ := by
  rw [nondimAlpha_def]
  have hsqrt : Real.sqrt (k₃ / k₂ ^ 3) = Real.sqrt (k₃ / k₂) / k₂ := by
    have hsq : (Real.sqrt (k₃ / k₂) / k₂) ^ 2 = k₃ / k₂ ^ 3 := by
      rw [div_pow, Real.sq_sqrt (div_nonneg hk₃ hk₂.le)]; field_simp [hk₂.ne']
    rw [← Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hk₂.le), hsq]
  rw [hsqrt]; ring

/-- Positivity of the non-dimensional `x`-direction flow speed `a_x = a₁ / √(k₂ d₂)`. -/
theorem nondimAx_pos {a₁ k₂ d₂ : ℝ} (ha₁ : 0 < a₁) (hk₂ : 0 < k₂) (hd₂ : 0 < d₂) :
    0 < nondimAx a₁ k₂ d₂ :=
  div_pos ha₁ (Real.sqrt_pos.mpr (mul_pos hk₂ hd₂))

/-- Nonnegativity of `a_x` for nonnegative downhill speed `a₁`. -/
theorem nondimAx_nonneg {a₁ : ℝ} (k₂ d₂ : ℝ) (ha₁ : 0 ≤ a₁) : 0 ≤ nondimAx a₁ k₂ d₂ :=
  div_nonneg ha₁ (Real.sqrt_nonneg _)

/-- Vanishing of `a_x` when `a₁ = 0`. -/
theorem nondimAx_zero (k₂ d₂ : ℝ) : nondimAx 0 k₂ d₂ = 0 := by
  rw [nondimAx_def, zero_div]

/-- Spatial rescaling identity `a_x √(d₂ / k₂) = a₁ / k₂`. -/
theorem nondimAx_mul_sqrt_div (a₁ : ℝ) {k₂ d₂ : ℝ} (hk₂ : 0 < k₂) (hd₂ : 0 < d₂) :
    nondimAx a₁ k₂ d₂ * Real.sqrt (d₂ / k₂) = a₁ / k₂ := by
  rw [nondimAx_def]
  have hne : Real.sqrt (k₂ * d₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hk₂ hd₂)).ne'
  have hprod : Real.sqrt (k₂ * d₂) * Real.sqrt (d₂ / k₂) = d₂ := by
    rw [← Real.sqrt_mul (mul_nonneg hk₂.le hd₂.le)]
    have hmul : k₂ * d₂ * (d₂ / k₂) = d₂ ^ 2 := by field_simp [hk₂.ne']
    rw [hmul, Real.sqrt_sq hd₂.le]
  calc
    a₁ / Real.sqrt (k₂ * d₂) * Real.sqrt (d₂ / k₂)
      = a₁ * (Real.sqrt (k₂ * d₂) * Real.sqrt (d₂ / k₂)) /
          (Real.sqrt (k₂ * d₂) ^ 2) := by field_simp [hne]
    _ = a₁ / k₂ := by
          rw [hprod, Real.sq_sqrt (mul_nonneg hk₂.le hd₂.le)]
          field_simp [hk₂.ne', hd₂.ne']

/-- Positivity of the non-dimensional `y`-direction flow speed `a_y = a₂ / √(k₂ d₂)`. -/
theorem nondimAy_pos {a₂ k₂ d₂ : ℝ} (ha₂ : 0 < a₂) (hk₂ : 0 < k₂) (hd₂ : 0 < d₂) :
    0 < nondimAy a₂ k₂ d₂ :=
  div_pos ha₂ (Real.sqrt_pos.mpr (mul_pos hk₂ hd₂))

/-- Nonnegativity of `a_y` for nonnegative downhill speed `a₂`. -/
theorem nondimAy_nonneg {a₂ : ℝ} (k₂ d₂ : ℝ) (ha₂ : 0 ≤ a₂) : 0 ≤ nondimAy a₂ k₂ d₂ :=
  div_nonneg ha₂ (Real.sqrt_nonneg _)

/-- Vanishing of `a_y` when `a₂ = 0`. -/
theorem nondimAy_zero (k₂ d₂ : ℝ) : nondimAy 0 k₂ d₂ = 0 := by
  rw [nondimAy_def, zero_div]

/-- Spatial rescaling identity `a_y √(d₂ / k₂) = a₂ / k₂`. -/
theorem nondimAy_mul_sqrt_div (a₂ : ℝ) {k₂ d₂ : ℝ} (hk₂ : 0 < k₂) (hd₂ : 0 < d₂) :
    nondimAy a₂ k₂ d₂ * Real.sqrt (d₂ / k₂) = a₂ / k₂ := by
  rw [nondimAy_def, ← nondimAx_def]
  exact nondimAx_mul_sqrt_div a₂ hk₂ hd₂

/-- Positivity of the non-dimensional plant mortality rate `β = k₅ / k₂`. -/
theorem nondimBeta_pos {k₅ k₂ : ℝ} (hk₅ : 0 < k₅) (hk₂ : 0 < k₂) : 0 < nondimBeta k₅ k₂ :=
  div_pos hk₅ hk₂

/-- Scaling relation `β k₂ = k₅`. -/
theorem nondimBeta_mul (k₅ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≠ 0) : nondimBeta k₅ k₂ * k₂ = k₅ := by
  rw [nondimBeta_def, div_mul_cancel₀ _ hk₂]

/-- Positivity of the non-dimensional herbivore grazing rate `γ = k₆ / k₂`. -/
theorem nondimGamma_pos {k₆ k₂ : ℝ} (hk₆ : 0 < k₆) (hk₂ : 0 < k₂) : 0 < nondimGamma k₆ k₂ :=
  div_pos hk₆ hk₂

/-- Scaling relation `γ k₂ = k₆`. -/
theorem nondimGamma_mul (k₆ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≠ 0) : nondimGamma k₆ k₂ * k₂ = k₆ := by
  rw [nondimGamma_def, div_mul_cancel₀ _ hk₂]

/-- Positivity of the non-dimensional groundwater diffusivity `d_u = d₁ / d₂`. -/
theorem nondimDu_pos {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) : 0 < nondimDu d₁ d₂ :=
  div_pos hd₁ hd₂

/-- Nonnegativity of `d_u` for nonnegative diffusivities. -/
theorem nondimDu_nonneg {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) : 0 ≤ nondimDu d₁ d₂ :=
  div_nonneg hd₁ hd₂

/-- Vanishing of `d_u` when `d₁ = 0`. -/
theorem nondimDu_zero (d₂ : ℝ) : nondimDu 0 d₂ = 0 := by
  rw [nondimDu_def, zero_div]

/-- Scaling relation `d_u d₂ = d₁`. -/
theorem nondimDu_mul (d₁ : ℝ) {d₂ : ℝ} (hd₂ : d₂ ≠ 0) : nondimDu d₁ d₂ * d₂ = d₁ := by
  rw [nondimDu_def, div_mul_cancel₀ _ hd₂]

/-- Positivity of the non-dimensional herbivore diffusivity `d_w = d₃ / d₂`. -/
theorem nondimDw_pos {d₃ d₂ : ℝ} (hd₃ : 0 < d₃) (hd₂ : 0 < d₂) : 0 < nondimDw d₃ d₂ :=
  div_pos hd₃ hd₂

/-- Scaling relation `d_w d₂ = d₃`. -/
theorem nondimDw_mul (d₃ : ℝ) {d₂ : ℝ} (hd₂ : d₂ ≠ 0) : nondimDw d₃ d₂ * d₂ = d₃ := by
  rw [nondimDw_def, div_mul_cancel₀ _ hd₂]

/-- Positivity of the non-dimensional half-saturation constant `h = k₇ √(k₃ / k₂)`. -/
theorem nondimH_pos {k₇ k₂ k₃ : ℝ} (hk₇ : 0 < k₇) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    0 < nondimH k₇ k₂ k₃ :=
  mul_pos hk₇ (Real.sqrt_pos.mpr (div_pos hk₃ hk₂))

/-- Positivity of the non-dimensional conversion efficiency `μ = k₈`. -/
theorem nondimMu_pos {k₈ : ℝ} (hk₈ : 0 < k₈) : 0 < nondimMu k₈ := hk₈

/-- Positivity of the non-dimensional herbivore mortality rate `η = k₉ / k₂`. -/
theorem nondimEta_pos {k₉ k₂ : ℝ} (hk₉ : 0 < k₉) (hk₂ : 0 < k₂) : 0 < nondimEta k₉ k₂ :=
  div_pos hk₉ hk₂

/-- Scaling relation `η k₂ = k₉`. -/
theorem nondimEta_mul (k₉ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≠ 0) : nondimEta k₉ k₂ * k₂ = k₉ := by
  rw [nondimEta_def, div_mul_cancel₀ _ hk₂]

/-! ### 2. Derivative Chain-Rule Identities for Rescaled Fields -/

private theorem deriv_rescale_t (f : ℝ → ℝ → ℝ → ℝ) (sx k₂ c x y t : ℝ)
    (hf : DifferentiableAt ℝ (fun s ↦ f (x * sx) (y * sx) s) (t / k₂)) :
    deriv (fun s ↦ f (x * sx) (y * sx) (s / k₂) * c) t =
      deriv (fun s ↦ f (x * sx) (y * sx) s) (t / k₂) * (c / k₂) := by
  have ht : HasDerivAt (fun s : ℝ ↦ s / k₂) (1 / k₂) t := (hasDerivAt_id' t).div_const k₂
  have hcomp : HasDerivAt (fun s ↦ f (x * sx) (y * sx) (s / k₂) * c)
      (deriv (fun s ↦ f (x * sx) (y * sx) s) (t / k₂) * (1 / k₂) * c) t := by
    simpa [Function.comp_def] using (hf.hasDerivAt.comp t ht).mul_const c
  rw [hcomp.deriv]; ring

private theorem deriv_rescale_x (f : ℝ → ℝ → ℝ → ℝ) (sx k₂ c x y t : ℝ)
    (hf : DifferentiableAt ℝ (fun ξ ↦ f ξ (y * sx) (t / k₂)) (x * sx)) :
    deriv (fun ξ ↦ f (ξ * sx) (y * sx) (t / k₂) * c) x =
      deriv (fun ξ ↦ f ξ (y * sx) (t / k₂)) (x * sx) * (sx * c) := by
  have hx : HasDerivAt (fun ξ : ℝ ↦ ξ * sx) sx x := by simpa using (hasDerivAt_id' x).mul_const sx
  have hcomp : HasDerivAt (fun ξ ↦ f (ξ * sx) (y * sx) (t / k₂) * c)
      (deriv (fun ξ ↦ f ξ (y * sx) (t / k₂)) (x * sx) * sx * c) x := by
    simpa [Function.comp_def] using (hf.hasDerivAt.comp x hx).mul_const c
  rw [hcomp.deriv]; ring

private theorem deriv_rescale_y (f : ℝ → ℝ → ℝ → ℝ) (sx k₂ c x y t : ℝ)
    (hf : DifferentiableAt ℝ (fun η ↦ f (x * sx) η (t / k₂)) (y * sx)) :
    deriv (fun η ↦ f (x * sx) (η * sx) (t / k₂) * c) y =
      deriv (fun η ↦ f (x * sx) η (t / k₂)) (y * sx) * (sx * c) := by
  have hy : HasDerivAt (fun η : ℝ ↦ η * sx) sx y := by simpa using (hasDerivAt_id' y).mul_const sx
  have hcomp : HasDerivAt (fun η ↦ f (x * sx) (η * sx) (t / k₂) * c)
      (deriv (fun η ↦ f (x * sx) η (t / k₂)) (y * sx) * sx * c) y := by
    simpa [Function.comp_def] using (hf.hasDerivAt.comp y hy).mul_const c
  rw [hcomp.deriv]; ring

private theorem deriv2_rescale_x (f : ℝ → ℝ → ℝ → ℝ) (sx k₂ c x y t : ℝ)
    (hf1 : ∀ ξ, DifferentiableAt ℝ (fun ζ ↦ f ζ (y * sx) (t / k₂)) (ξ * sx))
    (hf2 : DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ f ζ (y * sx) (t / k₂)) ξ) (x * sx)) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ f (ζ * sx) (y * sx) (t / k₂) * c) ξ) x =
      deriv (fun ξ ↦ deriv (fun ζ ↦ f ζ (y * sx) (t / k₂)) ξ) (x * sx) * (sx ^ 2 * c) := by
  have hfun : (fun ξ ↦ deriv (fun ζ ↦ f (ζ * sx) (y * sx) (t / k₂) * c) ξ) =
      fun ξ ↦ deriv (fun ζ ↦ f ζ (y * sx) (t / k₂)) (ξ * sx) * (sx * c) := by
    ext ξ; exact deriv_rescale_x f sx k₂ c ξ y t (hf1 ξ)
  rw [hfun]
  have hx : HasDerivAt (fun ξ : ℝ ↦ ξ * sx) sx x := by simpa using (hasDerivAt_id' x).mul_const sx
  have hcomp : HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ f ζ (y * sx) (t / k₂)) (ξ * sx) * (sx * c))
      (deriv (fun ξ ↦ deriv (fun ζ ↦ f ζ (y * sx) (t / k₂)) ξ) (x * sx) * sx * (sx * c)) x := by
    simpa [Function.comp_def] using (hf2.hasDerivAt.comp x hx).mul_const (sx * c)
  rw [hcomp.deriv]; ring

private theorem deriv2_rescale_y (f : ℝ → ℝ → ℝ → ℝ) (sx k₂ c x y t : ℝ)
    (hf1 : ∀ η, DifferentiableAt ℝ (fun ζ ↦ f (x * sx) ζ (t / k₂)) (η * sx))
    (hf2 : DifferentiableAt ℝ (fun η ↦ deriv (fun ζ ↦ f (x * sx) ζ (t / k₂)) η) (y * sx)) :
    deriv (fun η ↦ deriv (fun ζ ↦ f (x * sx) (ζ * sx) (t / k₂) * c) η) y =
      deriv (fun η ↦ deriv (fun ζ ↦ f (x * sx) ζ (t / k₂)) η) (y * sx) * (sx ^ 2 * c) := by
  have hfun : (fun η ↦ deriv (fun ζ ↦ f (x * sx) (ζ * sx) (t / k₂) * c) η) =
      fun η ↦ deriv (fun ζ ↦ f (x * sx) ζ (t / k₂)) (η * sx) * (sx * c) := by
    ext η; exact deriv_rescale_y f sx k₂ c x η t (hf1 η)
  rw [hfun]
  have hy : HasDerivAt (fun η : ℝ ↦ η * sx) sx y := by simpa using (hasDerivAt_id' y).mul_const sx
  have hcomp : HasDerivAt (fun η ↦ deriv (fun ζ ↦ f (x * sx) ζ (t / k₂)) (η * sx) * (sx * c))
      (deriv (fun η ↦ deriv (fun ζ ↦ f (x * sx) ζ (t / k₂)) η) (y * sx) * sx * (sx * c)) y := by
    simpa [Function.comp_def] using (hf2.hasDerivAt.comp y hy).mul_const (sx * c)
  rw [hcomp.deriv]; ring

/-- Time-derivative chain rule for `rescaleU`. -/
theorem deriv_rescaleU_t (d₂ k₂ k₃ k₄ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hu : DifferentiableAt ℝ
      (fun s ↦ u (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) s) (t / k₂)) :
    deriv (fun s ↦ rescaleU d₂ k₂ k₃ k₄ u x y s) t =
      deriv (fun s ↦ u (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) s) (t / k₂) *
        (k₄ * Real.sqrt (k₃ / k₂) / k₂) := by
  simp only [rescaleU_apply, mul_assoc]; exact deriv_rescale_t u _ k₂ _ x y t hu

/-- First `x`-derivative chain rule for `rescaleU`. -/
theorem deriv_rescaleU_x (d₂ k₂ k₃ k₄ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hu : DifferentiableAt ℝ
      (fun ξ ↦ u ξ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) (x * Real.sqrt (d₂ / k₂))) :
    deriv (fun ξ ↦ rescaleU d₂ k₂ k₃ k₄ u ξ y t) x =
      deriv (fun ξ ↦ u ξ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) (x * Real.sqrt (d₂ / k₂)) *
        (Real.sqrt (d₂ / k₂) * (k₄ * Real.sqrt (k₃ / k₂))) := by
  simp only [rescaleU_apply, mul_assoc]; exact deriv_rescale_x u _ k₂ _ x y t hu

/-- First `y`-derivative chain rule for `rescaleU`. -/
theorem deriv_rescaleU_y (d₂ k₂ k₃ k₄ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hu : DifferentiableAt ℝ
      (fun η ↦ u (x * Real.sqrt (d₂ / k₂)) η (t / k₂)) (y * Real.sqrt (d₂ / k₂))) :
    deriv (fun η ↦ rescaleU d₂ k₂ k₃ k₄ u x η t) y =
      deriv (fun η ↦ u (x * Real.sqrt (d₂ / k₂)) η (t / k₂)) (y * Real.sqrt (d₂ / k₂)) *
        (Real.sqrt (d₂ / k₂) * (k₄ * Real.sqrt (k₃ / k₂))) := by
  simp only [rescaleU_apply, mul_assoc]; exact deriv_rescale_y u _ k₂ _ x y t hu

/-- Second `x`-derivative chain rule for `rescaleU`. -/
theorem deriv2_rescaleU_x {d₂ k₂ : ℝ} (k₃ k₄ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hd₂ : 0 ≤ d₂) (hk₂ : 0 ≤ k₂)
    (hu1 : ∀ ξ, DifferentiableAt ℝ
      (fun ζ ↦ u ζ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) (ξ * Real.sqrt (d₂ / k₂)))
    (hu2 : DifferentiableAt ℝ
      (fun ξ ↦ deriv (fun ζ ↦ u ζ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) ξ)
      (x * Real.sqrt (d₂ / k₂))) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ rescaleU d₂ k₂ k₃ k₄ u ζ y t) ξ) x =
      deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) ξ)
        (x * Real.sqrt (d₂ / k₂)) * (d₂ / k₂ * (k₄ * Real.sqrt (k₃ / k₂))) := by
  simp only [rescaleU_apply, mul_assoc]
  rw [deriv2_rescale_x u _ k₂ _ x y t hu1 hu2, Real.sq_sqrt (div_nonneg hd₂ hk₂)]

/-- Second `y`-derivative chain rule for `rescaleU`. -/
theorem deriv2_rescaleU_y {d₂ k₂ : ℝ} (k₃ k₄ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hd₂ : 0 ≤ d₂) (hk₂ : 0 ≤ k₂)
    (hu1 : ∀ η, DifferentiableAt ℝ
      (fun ζ ↦ u (x * Real.sqrt (d₂ / k₂)) ζ (t / k₂)) (η * Real.sqrt (d₂ / k₂)))
    (hu2 : DifferentiableAt ℝ
      (fun η ↦ deriv (fun ζ ↦ u (x * Real.sqrt (d₂ / k₂)) ζ (t / k₂)) η)
      (y * Real.sqrt (d₂ / k₂))) :
    deriv (fun η ↦ deriv (fun ζ ↦ rescaleU d₂ k₂ k₃ k₄ u x ζ t) η) y =
      deriv (fun η ↦ deriv (fun ζ ↦ u (x * Real.sqrt (d₂ / k₂)) ζ (t / k₂)) η)
        (y * Real.sqrt (d₂ / k₂)) * (d₂ / k₂ * (k₄ * Real.sqrt (k₃ / k₂))) := by
  simp only [rescaleU_apply, mul_assoc]
  rw [deriv2_rescale_y u _ k₂ _ x y t hu1 hu2, Real.sq_sqrt (div_nonneg hd₂ hk₂)]

/-- Time-derivative chain rule for `rescaleV`. -/
theorem deriv_rescaleV_t (d₂ k₂ k₃ : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hv : DifferentiableAt ℝ
      (fun s ↦ v (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) s) (t / k₂)) :
    deriv (fun s ↦ rescaleV d₂ k₂ k₃ v x y s) t =
      deriv (fun s ↦ v (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) s) (t / k₂) *
        (Real.sqrt (k₃ / k₂) / k₂) := by
  simp only [rescaleV_apply]; exact deriv_rescale_t v _ k₂ _ x y t hv

/-- First `x`-derivative chain rule for `rescaleV`. -/
theorem deriv_rescaleV_x (d₂ k₂ k₃ : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hv : DifferentiableAt ℝ
      (fun ξ ↦ v ξ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) (x * Real.sqrt (d₂ / k₂))) :
    deriv (fun ξ ↦ rescaleV d₂ k₂ k₃ v ξ y t) x =
      deriv (fun ξ ↦ v ξ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) (x * Real.sqrt (d₂ / k₂)) *
        (Real.sqrt (d₂ / k₂) * Real.sqrt (k₃ / k₂)) := by
  simp only [rescaleV_apply]; exact deriv_rescale_x v _ k₂ _ x y t hv

/-- First `y`-derivative chain rule for `rescaleV`. -/
theorem deriv_rescaleV_y (d₂ k₂ k₃ : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hv : DifferentiableAt ℝ
      (fun η ↦ v (x * Real.sqrt (d₂ / k₂)) η (t / k₂)) (y * Real.sqrt (d₂ / k₂))) :
    deriv (fun η ↦ rescaleV d₂ k₂ k₃ v x η t) y =
      deriv (fun η ↦ v (x * Real.sqrt (d₂ / k₂)) η (t / k₂)) (y * Real.sqrt (d₂ / k₂)) *
        (Real.sqrt (d₂ / k₂) * Real.sqrt (k₃ / k₂)) := by
  simp only [rescaleV_apply]; exact deriv_rescale_y v _ k₂ _ x y t hv

/-- Second `x`-derivative chain rule for `rescaleV`. -/
theorem deriv2_rescaleV_x {d₂ k₂ : ℝ} (k₃ : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hd₂ : 0 ≤ d₂) (hk₂ : 0 ≤ k₂)
    (hv1 : ∀ ξ, DifferentiableAt ℝ
      (fun ζ ↦ v ζ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) (ξ * Real.sqrt (d₂ / k₂)))
    (hv2 : DifferentiableAt ℝ
      (fun ξ ↦ deriv (fun ζ ↦ v ζ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) ξ)
      (x * Real.sqrt (d₂ / k₂))) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ rescaleV d₂ k₂ k₃ v ζ y t) ξ) x =
      deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) ξ)
        (x * Real.sqrt (d₂ / k₂)) * (d₂ / k₂ * Real.sqrt (k₃ / k₂)) := by
  simp only [rescaleV_apply]
  rw [deriv2_rescale_x v _ k₂ _ x y t hv1 hv2, Real.sq_sqrt (div_nonneg hd₂ hk₂)]

/-- Second `y`-derivative chain rule for `rescaleV`. -/
theorem deriv2_rescaleV_y {d₂ k₂ : ℝ} (k₃ : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hd₂ : 0 ≤ d₂) (hk₂ : 0 ≤ k₂)
    (hv1 : ∀ η, DifferentiableAt ℝ
      (fun ζ ↦ v (x * Real.sqrt (d₂ / k₂)) ζ (t / k₂)) (η * Real.sqrt (d₂ / k₂)))
    (hv2 : DifferentiableAt ℝ
      (fun η ↦ deriv (fun ζ ↦ v (x * Real.sqrt (d₂ / k₂)) ζ (t / k₂)) η)
      (y * Real.sqrt (d₂ / k₂))) :
    deriv (fun η ↦ deriv (fun ζ ↦ rescaleV d₂ k₂ k₃ v x ζ t) η) y =
      deriv (fun η ↦ deriv (fun ζ ↦ v (x * Real.sqrt (d₂ / k₂)) ζ (t / k₂)) η)
        (y * Real.sqrt (d₂ / k₂)) * (d₂ / k₂ * Real.sqrt (k₃ / k₂)) := by
  simp only [rescaleV_apply]
  rw [deriv2_rescale_y v _ k₂ _ x y t hv1 hv2, Real.sq_sqrt (div_nonneg hd₂ hk₂)]

/-- Time-derivative chain rule for `rescaleW`. -/
theorem deriv_rescaleW_t (d₂ k₂ k₃ : ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hw : DifferentiableAt ℝ
      (fun s ↦ w (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) s) (t / k₂)) :
    deriv (fun s ↦ rescaleW d₂ k₂ k₃ w x y s) t =
      deriv (fun s ↦ w (x * Real.sqrt (d₂ / k₂)) (y * Real.sqrt (d₂ / k₂)) s) (t / k₂) *
        (Real.sqrt (k₃ / k₂) / k₂) := by
  simp only [rescaleW_apply]; exact deriv_rescale_t w _ k₂ _ x y t hw

/-- First `x`-derivative chain rule for `rescaleW`. -/
theorem deriv_rescaleW_x (d₂ k₂ k₃ : ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hw : DifferentiableAt ℝ
      (fun ξ ↦ w ξ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) (x * Real.sqrt (d₂ / k₂))) :
    deriv (fun ξ ↦ rescaleW d₂ k₂ k₃ w ξ y t) x =
      deriv (fun ξ ↦ w ξ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) (x * Real.sqrt (d₂ / k₂)) *
        (Real.sqrt (d₂ / k₂) * Real.sqrt (k₃ / k₂)) := by
  simp only [rescaleW_apply]; exact deriv_rescale_x w _ k₂ _ x y t hw

/-- First `y`-derivative chain rule for `rescaleW`. -/
theorem deriv_rescaleW_y (d₂ k₂ k₃ : ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hw : DifferentiableAt ℝ
      (fun η ↦ w (x * Real.sqrt (d₂ / k₂)) η (t / k₂)) (y * Real.sqrt (d₂ / k₂))) :
    deriv (fun η ↦ rescaleW d₂ k₂ k₃ w x η t) y =
      deriv (fun η ↦ w (x * Real.sqrt (d₂ / k₂)) η (t / k₂)) (y * Real.sqrt (d₂ / k₂)) *
        (Real.sqrt (d₂ / k₂) * Real.sqrt (k₃ / k₂)) := by
  simp only [rescaleW_apply]; exact deriv_rescale_y w _ k₂ _ x y t hw

/-- Second `x`-derivative chain rule for `rescaleW`. -/
theorem deriv2_rescaleW_x {d₂ k₂ : ℝ} (k₃ : ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hd₂ : 0 ≤ d₂) (hk₂ : 0 ≤ k₂)
    (hw1 : ∀ ξ, DifferentiableAt ℝ
      (fun ζ ↦ w ζ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) (ξ * Real.sqrt (d₂ / k₂)))
    (hw2 : DifferentiableAt ℝ
      (fun ξ ↦ deriv (fun ζ ↦ w ζ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) ξ)
      (x * Real.sqrt (d₂ / k₂))) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ rescaleW d₂ k₂ k₃ w ζ y t) ξ) x =
      deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ (y * Real.sqrt (d₂ / k₂)) (t / k₂)) ξ)
        (x * Real.sqrt (d₂ / k₂)) * (d₂ / k₂ * Real.sqrt (k₃ / k₂)) := by
  simp only [rescaleW_apply]
  rw [deriv2_rescale_x w _ k₂ _ x y t hw1 hw2, Real.sq_sqrt (div_nonneg hd₂ hk₂)]

/-- Second `y`-derivative chain rule for `rescaleW`. -/
theorem deriv2_rescaleW_y {d₂ k₂ : ℝ} (k₃ : ℝ) (w : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ)
    (hd₂ : 0 ≤ d₂) (hk₂ : 0 ≤ k₂)
    (hw1 : ∀ η, DifferentiableAt ℝ
      (fun ζ ↦ w (x * Real.sqrt (d₂ / k₂)) ζ (t / k₂)) (η * Real.sqrt (d₂ / k₂)))
    (hw2 : DifferentiableAt ℝ
      (fun η ↦ deriv (fun ζ ↦ w (x * Real.sqrt (d₂ / k₂)) ζ (t / k₂)) η)
      (y * Real.sqrt (d₂ / k₂))) :
    deriv (fun η ↦ deriv (fun ζ ↦ rescaleW d₂ k₂ k₃ w x ζ t) η) y =
      deriv (fun η ↦ deriv (fun ζ ↦ w (x * Real.sqrt (d₂ / k₂)) ζ (t / k₂)) η)
        (y * Real.sqrt (d₂ / k₂)) * (d₂ / k₂ * Real.sqrt (k₃ / k₂)) := by
  simp only [rescaleW_apply]
  rw [deriv2_rescale_y w _ k₂ _ x y t hw1 hw2, Real.sq_sqrt (div_nonneg hd₂ hk₂)]

/-! ### 3. Non-Dimensionalization Theorem -/

/-- Non-dimensionalization of the dimensional three-species reaction-advection-diffusion system
(`\ref{NSTMV}`) into `\ref{NDSTMV}` under the rescalings `rescaleU`, `rescaleV`, and
`rescaleW`. -/
theorem isNondimEcosystemSol_rescale
    {d₁ d₂ d₃ a₁ a₂ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ : ℝ}
    {u v w : ℝ → ℝ → ℝ → ℝ}
    (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hd₂ : 0 < d₂)
    (hux : ∀ y t, Differentiable ℝ (fun x ↦ u x y t))
    (huxx : ∀ y t, Differentiable ℝ (fun x ↦ deriv (fun ξ ↦ u ξ y t) x))
    (huy : ∀ x t, Differentiable ℝ (fun y ↦ u x y t))
    (huyy : ∀ x t, Differentiable ℝ (fun y ↦ deriv (fun η ↦ u x η t) y))
    (hut : ∀ x y, Differentiable ℝ (fun t ↦ u x y t))
    (hvx : ∀ y t, Differentiable ℝ (fun x ↦ v x y t))
    (hvxx : ∀ y t, Differentiable ℝ (fun x ↦ deriv (fun ξ ↦ v ξ y t) x))
    (hvy : ∀ x t, Differentiable ℝ (fun y ↦ v x y t))
    (hvyy : ∀ x t, Differentiable ℝ (fun y ↦ deriv (fun η ↦ v x η t) y))
    (hvt : ∀ x y, Differentiable ℝ (fun t ↦ v x y t))
    (hwx : ∀ y t, Differentiable ℝ (fun x ↦ w x y t))
    (hwxx : ∀ y t, Differentiable ℝ (fun x ↦ deriv (fun ξ ↦ w ξ y t) x))
    (hwy : ∀ x t, Differentiable ℝ (fun y ↦ w x y t))
    (hwyy : ∀ x t, Differentiable ℝ (fun y ↦ deriv (fun η ↦ w x η t) y))
    (hwt : ∀ x y, Differentiable ℝ (fun t ↦ w x y t))
    (hsol : IsDimensionalEcosystemSol d₁ d₂ d₃ a₁ a₂ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ u v w) :
    IsNondimEcosystemSol
      (nondimDu d₁ d₂) (nondimDw d₃ d₂) (nondimAx a₁ k₂ d₂) (nondimAy a₂ k₂ d₂)
      (nondimAlpha k₁ k₂ k₃ k₄) (nondimBeta k₅ k₂) (nondimGamma k₆ k₂)
      (nondimH k₇ k₂ k₃) (nondimMu k₈) (nondimEta k₉ k₂)
      (rescaleU d₂ k₂ k₃ k₄ u) (rescaleV d₂ k₂ k₃ v) (rescaleW d₂ k₂ k₃ w) := by
  intro x y t
  set sx := Real.sqrt (d₂ / k₂)
  set r := Real.sqrt (k₃ / k₂)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hk₃ hk₂)
  have hr_sq : r ^ 2 = k₃ / k₂ := Real.sq_sqrt (div_nonneg hk₃.le hk₂.le)
  obtain ⟨hne, hu_pde, hv_pde, hw_pde⟩ := hsol (x * sx) (y * sx) (t / k₂)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rescaleV_apply, nondimH_def]
    have hfactor : v (x * sx) (y * sx) (t / k₂) * r + k₇ * r =
        (v (x * sx) (y * sx) (t / k₂) + k₇) * r := by ring
    rw [hfactor]; exact mul_ne_zero hne hr_pos.ne'
  · rw [deriv_rescaleU_t d₂ k₂ k₃ k₄ u x y t (hut _ _ _),
      deriv2_rescaleU_x k₃ k₄ u x y t hd₂.le hk₂.le (fun _ ↦ hux _ _ _) (huxx _ _ _),
      deriv2_rescaleU_y k₃ k₄ u x y t hd₂.le hk₂.le (fun _ ↦ huy _ _ _) (huyy _ _ _),
      deriv_rescaleU_x d₂ k₂ k₃ k₄ u x y t (hux _ _ _),
      deriv_rescaleU_y d₂ k₂ k₃ k₄ u x y t (huy _ _ _), hu_pde, nondimDu_def]
    simp only [rescaleU_apply, rescaleV_apply, nondimAlpha_eq_mul_sqrt_div k₁ k₄ hk₂ hk₃.le]
    have hax (D : ℝ) : nondimAx a₁ k₂ d₂ * (D * (sx * (k₄ * r))) = a₁ * D * (k₄ * r / k₂) := by
      calc nondimAx a₁ k₂ d₂ * (D * (sx * (k₄ * r)))
        _ = (nondimAx a₁ k₂ d₂ * sx) * (D * (k₄ * r)) := by ring
        _ = a₁ * D * (k₄ * r / k₂) := by rw [nondimAx_mul_sqrt_div a₁ hk₂ hd₂]; ring
    have hay (D : ℝ) : nondimAy a₂ k₂ d₂ * (D * (sx * (k₄ * r))) = a₂ * D * (k₄ * r / k₂) := by
      calc nondimAy a₂ k₂ d₂ * (D * (sx * (k₄ * r)))
        _ = (nondimAy a₂ k₂ d₂ * sx) * (D * (k₄ * r)) := by ring
        _ = a₂ * D * (k₄ * r / k₂) := by rw [nondimAy_mul_sqrt_div a₂ hk₂ hd₂]; ring
    rw [hax, hay]
    set uxx := deriv (fun ξ ↦ deriv (fun ζ ↦ u ζ (y * sx) (t / k₂)) ξ) (x * sx)
    set uyy := deriv (fun η ↦ deriv (fun ζ ↦ u (x * sx) ζ (t / k₂)) η) (y * sx)
    set ux := deriv (fun ξ ↦ u ξ (y * sx) (t / k₂)) (x * sx)
    set uy := deriv (fun η ↦ u (x * sx) η (t / k₂)) (y * sx)
    set u0 := u (x * sx) (y * sx) (t / k₂)
    set v0 := v (x * sx) (y * sx) (t / k₂)
    have hnonlin : u0 * k₄ * r * (v0 * r) ^ 2 = k₃ * u0 * v0 ^ 2 * (k₄ * r / k₂) := by
      calc u0 * k₄ * r * (v0 * r) ^ 2 = u0 * v0 ^ 2 * r ^ 2 * (k₄ * r) := by ring
        _ = k₃ * u0 * v0 ^ 2 * (k₄ * r / k₂) := by rw [hr_sq]; ring
    rw [hnonlin]; field_simp [hk₂.ne', hd₂.ne']; ring
  · rw [deriv_rescaleV_t d₂ k₂ k₃ v x y t (hvt _ _ _),
      deriv2_rescaleV_x k₃ v x y t hd₂.le hk₂.le (fun _ ↦ hvx _ _ _) (hvxx _ _ _),
      deriv2_rescaleV_y k₃ v x y t hd₂.le hk₂.le (fun _ ↦ hvy _ _ _) (hvyy _ _ _),
      hv_pde, nondimBeta_def, nondimGamma_def, nondimH_def]
    simp only [rescaleU_apply, rescaleV_apply, rescaleW_apply]
    set vxx := deriv (fun ξ ↦ deriv (fun ζ ↦ v ζ (y * sx) (t / k₂)) ξ) (x * sx)
    set vyy := deriv (fun η ↦ deriv (fun ζ ↦ v (x * sx) ζ (t / k₂)) η) (y * sx)
    set u0 := u (x * sx) (y * sx) (t / k₂)
    set v0 := v (x * sx) (y * sx) (t / k₂)
    set w0 := w (x * sx) (y * sx) (t / k₂)
    have hnonlin : u0 * k₄ * r * (v0 * r) ^ 2 = k₃ * k₄ * u0 * v0 ^ 2 * (r / k₂) := by
      calc u0 * k₄ * r * (v0 * r) ^ 2 = k₄ * u0 * v0 ^ 2 * r ^ 2 * r := by ring
        _ = k₃ * k₄ * u0 * v0 ^ 2 * (r / k₂) := by rw [hr_sq]; ring
    have hholling : k₆ / k₂ * (v0 * r) * (w0 * r) / (v0 * r + k₇ * r) =
        k₆ * v0 * w0 / (v0 + k₇) * (r / k₂) := by
      have hden : v0 * r + k₇ * r = (v0 + k₇) * r := by ring
      rw [hden]; field_simp [hk₂.ne', hne, hr_pos.ne']
    rw [hnonlin, hholling]; field_simp [hk₂.ne', hne]; ring
  · rw [deriv_rescaleW_t d₂ k₂ k₃ w x y t (hwt _ _ _),
      deriv2_rescaleW_x k₃ w x y t hd₂.le hk₂.le (fun _ ↦ hwx _ _ _) (hwxx _ _ _),
      deriv2_rescaleW_y k₃ w x y t hd₂.le hk₂.le (fun _ ↦ hwy _ _ _) (hwyy _ _ _),
      hw_pde, nondimDw_def, nondimMu_def, nondimGamma_def, nondimH_def, nondimEta_def]
    simp only [rescaleV_apply, rescaleW_apply]
    set wxx := deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ (y * sx) (t / k₂)) ξ) (x * sx)
    set wyy := deriv (fun η ↦ deriv (fun ζ ↦ w (x * sx) ζ (t / k₂)) η) (y * sx)
    set v0 := v (x * sx) (y * sx) (t / k₂)
    set w0 := w (x * sx) (y * sx) (t / k₂)
    have hholling : k₈ * (k₆ / k₂) * (v0 * r) * (w0 * r) / (v0 * r + k₇ * r) =
        k₈ * k₆ * v0 * w0 / (v0 + k₇) * (r / k₂) := by
      have hden : v0 * r + k₇ * r = (v0 + k₇) * r := by ring
      rw [hden]; field_simp [hk₂.ne', hne, hr_pos.ne']
    rw [hholling]; field_simp [hk₂.ne', hd₂.ne', hne]; ring

/-! ### 4. Reduction to the Two-Species Water-Plant Model -/

/-- When groundwater diffusion `d₁ = 0`, transverse flow `a₂ = 0`, and herbivores vanish
(`w = 0`), every solution of the two-species water-plant PDE (`\ref{STMV}`) with `v + k₇ ≠ 0`
solves the three-species ecosystem PDE (`\ref{NSTMV}`). -/
theorem isDimensionalEcosystemSol_of_waterPlant
    {d₂ d₃ a₁ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ : ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    (hv : ∀ x y t, v x y t + k₇ ≠ 0)
    (hsol : IsDimensionalWaterPlantSol a₁ d₂ k₁ k₂ k₃ k₄ k₅ u v) :
    IsDimensionalEcosystemSol 0 d₂ d₃ a₁ 0 k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ u v (fun _ _ _ ↦ 0) := by
  intro x y t
  obtain ⟨hu_pde, hv_pde⟩ := hsol x y t
  refine ⟨hv x y t, ?_, ?_, ?_⟩
  · rw [hu_pde]; ring
  · rw [hv_pde]; ring
  · simp [deriv_const]

/-- Variant of `isDimensionalEcosystemSol_of_waterPlant` for nonnegative plant density `v ≥ 0`
and positive half-saturation constant `k₇ > 0`. -/
theorem isDimensionalEcosystemSol_of_waterPlant_nonneg
    {d₂ d₃ a₁ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ : ℝ} {u v : ℝ → ℝ → ℝ → ℝ}
    (hk₇ : 0 < k₇) (hv : ∀ x y t, 0 ≤ v x y t)
    (hsol : IsDimensionalWaterPlantSol a₁ d₂ k₁ k₂ k₃ k₄ k₅ u v) :
    IsDimensionalEcosystemSol 0 d₂ d₃ a₁ 0 k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ u v (fun _ _ _ ↦ 0) :=
  isDimensionalEcosystemSol_of_waterPlant
    (fun x y t ↦ ne_of_gt (add_pos_of_nonneg_of_pos (hv x y t) hk₇)) hsol

/-! ### 5. Empirical Parameter Calibration Verification -/

/-- Lower rainfall calibration `α = 0.9375` at `k₁ = 250, k₂ = 4, k₃ = 100, k₄ = 0.003`. -/
theorem calibration_nondimAlpha_lower : nondimAlpha 250 4 100 0.003 = 0.9375 := by
  rw [nondimAlpha_def]
  have hsqrt : Real.sqrt (100 / (4 : ℝ) ^ 3) = 1.25 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.25)]; norm_num
  rw [hsqrt]; norm_num

/-- Upper rainfall calibration `α = 2.8125` at `k₁ = 750, k₂ = 4, k₃ = 100, k₄ = 0.003`. -/
theorem calibration_nondimAlpha_upper : nondimAlpha 750 4 100 0.003 = 2.8125 := by
  rw [nondimAlpha_def]
  have hsqrt : Real.sqrt (100 / (4 : ℝ) ^ 3) = 1.25 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.25)]; norm_num
  rw [hsqrt]; norm_num

/-- Non-dimensional plant mortality calibration `β = 0.45` at `k₅ = 1.8, k₂ = 4`. -/
theorem calibration_nondimBeta : nondimBeta 1.8 4 = 0.45 := by
  rw [nondimBeta_def]; norm_num

/-- Non-dimensional half-saturation calibration `h = 1` at `k₇ = 0.2, k₂ = 4, k₃ = 100`. -/
theorem calibration_nondimH : nondimH 0.2 4 100 = 1 := by
  rw [nondimH_def]
  have hsqrt : Real.sqrt (100 / (4 : ℝ)) = 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  rw [hsqrt]; norm_num

/-- Lower herbivore mortality calibration `η = 0.0375` at `k₉ = 0.15, k₂ = 4`. -/
theorem calibration_nondimEta_lower : nondimEta 0.15 4 = 0.0375 := by
  rw [nondimEta_def]; norm_num

/-- Upper herbivore mortality calibration `η = 0.125` at `k₉ = 0.5, k₂ = 4`. -/
theorem calibration_nondimEta_upper : nondimEta 0.5 4 = 0.125 := by
  rw [nondimEta_def]; norm_num

/-- Upper downhill flow calibration `a_x = 182.5` at `a₁ = 365, k₂ = 4, d₂ = 1`. -/
theorem calibration_nondimAx : nondimAx 365 4 1 = 182.5 := by
  rw [nondimAx_def]
  have hsqrt : Real.sqrt ((4 : ℝ) * 1) = 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hsqrt]; norm_num

/-- Non-dimensional groundwater diffusivity calibration `d_u = 500` at `d₁ = 500, d₂ = 1`. -/
theorem calibration_nondimDu : nondimDu 500 1 = 500 := by
  rw [nondimDu_def]; norm_num

/-- Non-dimensional herbivore grazing range `γ ∈ [0.088, 0.12175]` from `k₆ ∈ [0.352, 0.487]`. -/
theorem calibration_nondimGamma_bounds :
    nondimGamma 0.352 4 = 0.088 ∧ nondimGamma 0.487 4 = 0.12175 := by
  rw [nondimGamma_def, nondimGamma_def]; constructor <;> norm_num

/-- Ostrich daily intake conversion `(1.3 to 1.8) × 365 / 1349` bracketing the 3-decimal
calibrated values `0.352` and `0.487`. -/
theorem calibration_ostrich_grazing_bounds :
    ((0.3517 : ℝ) < 1.3 * 365 / 1349 ∧ (1.3 * 365 / 1349 : ℝ) < 0.352) ∧
    ((0.487 : ℝ) < 1.8 * 365 / 1349 ∧ (1.8 * 365 / 1349 : ℝ) < 0.4871) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

end Papers.arxiv_2311_01648
