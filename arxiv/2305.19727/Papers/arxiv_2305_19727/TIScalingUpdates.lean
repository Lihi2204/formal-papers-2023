module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.TranslationDuality
public import Papers.arxiv_2305_19727.Dykstra

/-!
# Translation-Invariant Dykstra Updates (Algorithms 2 & 3)

This module formalizes the scaling-space translation multiplier subroutine (Algorithm 2) and the
coordinate scaling updates of the translation-invariant Dykstra algorithm (Algorithm 3), including
exponential correspondence, translation equivalence with standard Dykstra updates, and `Π_r⁺`
feasibility from Section 3.2 of *Unbalanced Low-rank Optimal Transport Solvers*
(`arXiv:2305.19727v1`).

## Source correspondence

- `sections/contrib.tex`:
  - Algorithm 2 `\label{alg-compute-lamb}` (lines 147–156): `tiScaleU`, `tiScaleU_exp`,
    `tiScaleC1`, `tiScaleC2`, `computeLambda1`, `computeLambda2`, `tiScaleC1_exp`,
    `tiScaleC2_exp`, `computeLambda1_exp`, `computeLambda2_exp`.
  - Algorithm 3 `\label{alg-dykstra-ti-ulot}` (lines 159–173): `tiDykstraUpdateU1`,
    `tiDykstraUpdateU2`, `tiDykstraUpdateG`, `tiDykstraUpdateV1`, `tiDykstraUpdateV2`,
    `tiDykstraUpdateU1_eq_translate_dykstra`, `tiDykstraUpdateU2_eq_translate_dykstra`,
    `tiDykstraUpdateG_eq_translate_dykstra`, `tiDykstraUpdateV1_eq_translate_dykstra`,
    `tiDykstraUpdateV2_eq_translate_dykstra`, `tiDykstraOutput`,
    `tiDykstraOutput_mem_posLowRankFactorSet`.

## Formalization Notes

None (note: Algorithm 2 prints `u₁^{-1/γ/τ₁}`, meaning `u₁^{-1/(γ τ₁)}`, formalized in
`tiScaleU`).
-/

public section

noncomputable section

open Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### 1. Algorithm 2: Scaling-Space Multiplier Computation -/

section Algorithm2

variable {ι κ ρ : Type*}

/-- Auxiliary power scaling `ũ_i = u_i^{-1 / (γ τ)}` for scaling-space log-ratio multipliers. -/
def tiScaleU (γ τ : ℝ) (u : ι → ℝ) (i : ι) : ℝ := (u i) ^ (-1 / (γ * τ))

theorem tiScaleU_def (γ τ : ℝ) (u : ι → ℝ) (i : ι) :
    tiScaleU γ τ u i = (u i) ^ (-1 / (γ * τ)) := (rfl)

@[simp, grind =]
theorem tiScaleU_apply (γ τ : ℝ) (u : ι → ℝ) (i : ι) :
    tiScaleU γ τ u i = (u i) ^ (-1 / (γ * τ)) := (rfl)

/-- On exponential scalings `u_i = exp(γ f_i)` with `γ ≠ 0`, `tiScaleU γ τ u i = exp(-f_i / τ)`. -/
theorem tiScaleU_exp {γ : ℝ} (hγ : γ ≠ 0) (τ : ℝ) (f : ι → ℝ) (i : ι) :
    tiScaleU γ τ (fun i' ↦ Real.exp (γ * f i')) i = Real.exp (-f i / τ) := by
  rw [tiScaleU_apply, ← Real.exp_mul]
  congr 1
  calc
    γ * f i * (-1 / (γ * τ)) = (γ / γ) * (-f i / τ) := by ring
    _ = -f i / τ := by rw [div_self hγ, one_mul]

/-- First log-ratio `c₁ = log(⟨ũ₁, a⟩) - log(⟨ξ⁽³⁾, v₁⁻¹ ⊙ v₂⁻¹⟩)` in scaling variables. -/
def tiScaleC1 [Fintype ι] [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (ξ₃ : ρ → ℝ)
    (u₁ : ι → ℝ) (v₁ v₂ : ρ → ℝ) : ℝ :=
  Real.log (tiScaleU γ τ₁ u₁ ⬝ᵥ a) - Real.log (ξ₃ ⬝ᵥ fun l ↦ (v₁ l)⁻¹ * (v₂ l)⁻¹)

theorem tiScaleC1_def [Fintype ι] [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (ξ₃ : ρ → ℝ)
    (u₁ : ι → ℝ) (v₁ v₂ : ρ → ℝ) :
    tiScaleC1 γ τ₁ a ξ₃ u₁ v₁ v₂ =
      Real.log (tiScaleU γ τ₁ u₁ ⬝ᵥ a) - Real.log (ξ₃ ⬝ᵥ fun l ↦ (v₁ l)⁻¹ * (v₂ l)⁻¹) := (rfl)

/-- Second log-ratio `c₂ = log(⟨ũ₂, b⟩) - log(⟨ξ⁽³⁾, v₁⁻¹ ⊙ v₂⁻¹⟩)` in scaling variables. -/
def tiScaleC2 [Fintype κ] [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (u₂ : κ → ℝ) (v₁ v₂ : ρ → ℝ) : ℝ :=
  Real.log (tiScaleU γ τ₂ u₂ ⬝ᵥ b) - Real.log (ξ₃ ⬝ᵥ fun l ↦ (v₁ l)⁻¹ * (v₂ l)⁻¹)

theorem tiScaleC2_def [Fintype κ] [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (u₂ : κ → ℝ) (v₁ v₂ : ρ → ℝ) :
    tiScaleC2 γ τ₂ b ξ₃ u₂ v₁ v₂ =
      Real.log (tiScaleU γ τ₂ u₂ ⬝ᵥ b) - Real.log (ξ₃ ⬝ᵥ fun l ↦ (v₁ l)⁻¹ * (v₂ l)⁻¹) := (rfl)

/-- Scaling-space computation of the first optimal translation multiplier `λ₁⋆` from
`(u₁, v₁, u₂, v₂)`. -/
def computeLambda1 [Fintype ι] [Fintype κ] [Fintype ρ]
    (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (u₁ : ι → ℝ) (v₁ : ρ → ℝ) (u₂ : κ → ℝ) (v₂ : ρ → ℝ) : ℝ :=
  tiLambda1 γ τ₁ τ₂ (tiScaleC1 γ τ₁ a ξ₃ u₁ v₁ v₂) (tiScaleC2 γ τ₂ b ξ₃ u₂ v₁ v₂)

theorem computeLambda1_def [Fintype ι] [Fintype κ] [Fintype ρ]
    (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (u₁ : ι → ℝ) (v₁ : ρ → ℝ) (u₂ : κ → ℝ) (v₂ : ρ → ℝ) :
    computeLambda1 γ τ₁ τ₂ a b ξ₃ u₁ v₁ u₂ v₂ =
      tiLambda1 γ τ₁ τ₂ (tiScaleC1 γ τ₁ a ξ₃ u₁ v₁ v₂) (tiScaleC2 γ τ₂ b ξ₃ u₂ v₁ v₂) := (rfl)

/-- Scaling-space computation of the second optimal translation multiplier `λ₂⋆` from
`(u₁, v₁, u₂, v₂)`. -/
def computeLambda2 [Fintype ι] [Fintype κ] [Fintype ρ]
    (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (u₁ : ι → ℝ) (v₁ : ρ → ℝ) (u₂ : κ → ℝ) (v₂ : ρ → ℝ) : ℝ :=
  tiLambda2 γ τ₁ τ₂ (tiScaleC1 γ τ₁ a ξ₃ u₁ v₁ v₂) (tiScaleC2 γ τ₂ b ξ₃ u₂ v₁ v₂)

theorem computeLambda2_def [Fintype ι] [Fintype κ] [Fintype ρ]
    (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (ξ₃ : ρ → ℝ)
    (u₁ : ι → ℝ) (v₁ : ρ → ℝ) (u₂ : κ → ℝ) (v₂ : ρ → ℝ) :
    computeLambda2 γ τ₁ τ₂ a b ξ₃ u₁ v₁ u₂ v₂ =
      tiLambda2 γ τ₁ τ₂ (tiScaleC1 γ τ₁ a ξ₃ u₁ v₁ v₂) (tiScaleC2 γ τ₂ b ξ₃ u₂ v₁ v₂) := (rfl)

/-- Agreement of `tiScaleC1` on exponential scalings `(exp(γ f₁), exp(γ h₁), exp(γ h₂))` with
`tiC1`. -/
theorem tiScaleC1_exp [Fintype ι] [Fintype ρ] [Nonempty ι] [Nonempty ρ]
    {γ : ℝ} (hγ : γ ≠ 0) (τ₁ : ℝ) {a : ι → ℝ} {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hξ₃ : IsPosVec ξ₃)
    (f₁ : ι → ℝ) (h₁ h₂ : ρ → ℝ) :
    tiScaleC1 γ τ₁ a ξ₃ (fun i ↦ Real.exp (γ * f₁ i))
        (fun l ↦ Real.exp (γ * h₁ l)) (fun l ↦ Real.exp (γ * h₂ l)) =
      tiC1 γ τ₁ a ξ₃ f₁ h₁ h₂ := by
  rw [tiScaleC1_def, tiC1_def]
  have hu : tiScaleU γ τ₁ (fun i ↦ Real.exp (γ * f₁ i)) = fun i ↦ Real.exp (-f₁ i / τ₁) :=
    funext (tiScaleU_exp hγ τ₁ f₁)
  have hv : (fun l ↦ (Real.exp (γ * h₁ l))⁻¹ * (Real.exp (γ * h₂ l))⁻¹) =
      fun l ↦ Real.exp (-γ * (h₁ l + h₂ l)) := by
    funext l; rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hu, hv, dotProduct_comm ξ₃]
  exact (Real.log_div (dotProduct_exp_pos (fun i ↦ -f₁ i / τ₁) ha).ne'
    (dotProduct_exp_pos (fun l ↦ -γ * (h₁ l + h₂ l)) hξ₃).ne').symm

/-- Agreement of `tiScaleC2` on exponential scalings `(exp(γ f₂), exp(γ h₁), exp(γ h₂))` with
`tiC2`. -/
theorem tiScaleC2_exp [Fintype κ] [Fintype ρ] [Nonempty κ] [Nonempty ρ]
    {γ : ℝ} (hγ : γ ≠ 0) (τ₂ : ℝ) {b : κ → ℝ} {ξ₃ : ρ → ℝ} (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (f₂ : κ → ℝ) (h₁ h₂ : ρ → ℝ) :
    tiScaleC2 γ τ₂ b ξ₃ (fun j ↦ Real.exp (γ * f₂ j))
        (fun l ↦ Real.exp (γ * h₁ l)) (fun l ↦ Real.exp (γ * h₂ l)) =
      tiC2 γ τ₂ b ξ₃ f₂ h₁ h₂ := by
  rw [tiScaleC2_def, tiC2_def, ← tiScaleC1_def, ← tiC1_def]
  exact tiScaleC1_exp hγ τ₂ hb hξ₃ f₂ h₁ h₂

/-- Agreement of `computeLambda1` on exponential scalings with `tiLambda1Opt`. -/
theorem computeLambda1_exp [Fintype ι] [Fintype κ] [Fintype ρ]
    [Nonempty ι] [Nonempty κ] [Nonempty ρ] {γ : ℝ} (hγ : γ ≠ 0) (τ₁ τ₂ : ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    computeLambda1 γ τ₁ τ₂ a b ξ₃
        (fun i ↦ Real.exp (γ * f₁ i)) (fun l ↦ Real.exp (γ * h₁ l))
        (fun j ↦ Real.exp (γ * f₂ j)) (fun l ↦ Real.exp (γ * h₂ l)) =
      tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ := by
  rw [computeLambda1_def, tiLambda1Opt_def,
    tiScaleC1_exp hγ τ₁ ha hξ₃ f₁ h₁ h₂, tiScaleC2_exp hγ τ₂ hb hξ₃ f₂ h₁ h₂]

/-- Agreement of `computeLambda2` on exponential scalings with `tiLambda2Opt`. -/
theorem computeLambda2_exp [Fintype ι] [Fintype κ] [Fintype ρ]
    [Nonempty ι] [Nonempty κ] [Nonempty ρ] {γ : ℝ} (hγ : γ ≠ 0) (τ₁ τ₂ : ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {ξ₃ : ρ → ℝ} (ha : IsPosVec a) (hb : IsPosVec b) (hξ₃ : IsPosVec ξ₃)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    computeLambda2 γ τ₁ τ₂ a b ξ₃
        (fun i ↦ Real.exp (γ * f₁ i)) (fun l ↦ Real.exp (γ * h₁ l))
        (fun j ↦ Real.exp (γ * f₂ j)) (fun l ↦ Real.exp (γ * h₂ l)) =
      tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ := by
  rw [computeLambda2_def, tiLambda2Opt_def,
    tiScaleC1_exp hγ τ₁ ha hξ₃ f₁ h₁ h₂, tiScaleC2_exp hγ τ₂ hb hξ₃ f₂ h₁ h₂]

end Algorithm2

/-! ### 2. Algorithm 3 Updates, Scaling/Translation Equivalence, and `Π_r⁺` Feasibility -/

section Algorithm3Updates

variable {ι κ ρ : Type*}

/-- First translation-invariant scaling vector update
`u₁_i = (a_i / (Ξ₁ v₁)_i)^{τ₁ / (τ₁ + 1 / γ)} exp(-s₁ / τ₁)^{τ₁ / (1 / γ + τ₁)}`. -/
def tiDykstraUpdateU1 [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ) (v₁ : ρ → ℝ)
    (s₁ : ℝ) (i : ι) : ℝ :=
  (a i / (Ξ₁ *ᵥ v₁) i) ^ (τ₁ / (τ₁ + 1 / γ)) * Real.exp (-s₁ / τ₁) ^ (τ₁ / (1 / γ + τ₁))

theorem tiDykstraUpdateU1_def [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (v₁ : ρ → ℝ) (s₁ : ℝ) (i : ι) :
    tiDykstraUpdateU1 γ τ₁ a Ξ₁ v₁ s₁ i =
      (a i / (Ξ₁ *ᵥ v₁) i) ^ (τ₁ / (τ₁ + 1 / γ)) *
        Real.exp (-s₁ / τ₁) ^ (τ₁ / (1 / γ + τ₁)) := (rfl)

@[simp, grind =]
theorem tiDykstraUpdateU1_apply [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (v₁ : ρ → ℝ) (s₁ : ℝ) (i : ι) :
    tiDykstraUpdateU1 γ τ₁ a Ξ₁ v₁ s₁ i =
      (a i / (Ξ₁ *ᵥ v₁) i) ^ (τ₁ / (τ₁ + 1 / γ)) *
        Real.exp (-s₁ / τ₁) ^ (τ₁ / (1 / γ + τ₁)) := (rfl)

/-- Second translation-invariant scaling vector update
`u₂_j = (b_j / (Ξ₂ v₂)_j)^{τ₂ / (τ₂ + 1 / γ)} exp(-s₂ / τ₂)^{τ₂ / (1 / γ + τ₂)}`. -/
def tiDykstraUpdateU2 [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ) (v₂ : ρ → ℝ)
    (s₂ : ℝ) (j : κ) : ℝ :=
  (b j / (Ξ₂ *ᵥ v₂) j) ^ (τ₂ / (τ₂ + 1 / γ)) * Real.exp (-s₂ / τ₂) ^ (τ₂ / (1 / γ + τ₂))

theorem tiDykstraUpdateU2_def [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (v₂ : ρ → ℝ) (s₂ : ℝ) (j : κ) :
    tiDykstraUpdateU2 γ τ₂ b Ξ₂ v₂ s₂ j =
      (b j / (Ξ₂ *ᵥ v₂) j) ^ (τ₂ / (τ₂ + 1 / γ)) *
        Real.exp (-s₂ / τ₂) ^ (τ₂ / (1 / γ + τ₂)) := (rfl)

@[simp, grind =]
theorem tiDykstraUpdateU2_apply [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (v₂ : ρ → ℝ) (s₂ : ℝ) (j : κ) :
    tiDykstraUpdateU2 γ τ₂ b Ξ₂ v₂ s₂ j =
      (b j / (Ξ₂ *ᵥ v₂) j) ^ (τ₂ / (τ₂ + 1 / γ)) *
        Real.exp (-s₂ / τ₂) ^ (τ₂ / (1 / γ + τ₂)) := (rfl)

section
variable [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ)
  (ξ₃ : ρ → ℝ) (u₁ : ι → ℝ) (u₂ : κ → ℝ) (s₁ s₂ : ℝ) (l : ρ)

/-- Translation-invariant latent marginal update
`g_l = exp(γ(s₁ + s₂))^{1/3} (ξ⁽³⁾_l (Ξ₁ᵀ u₁)_l (Ξ₂ᵀ u₂)_l)^{1/3}`. -/
def tiDykstraUpdateG : ℝ :=
  Real.exp (γ * (s₁ + s₂)) ^ ((1 : ℝ) / 3) *
    (ξ₃ l * (Ξ₁ᵀ *ᵥ u₁) l * (Ξ₂ᵀ *ᵥ u₂) l) ^ ((1 : ℝ) / 3)

theorem tiDykstraUpdateG_def :
    tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l = Real.exp (γ * (s₁ + s₂)) ^ ((1 : ℝ) / 3) *
      (ξ₃ l * (Ξ₁ᵀ *ᵥ u₁) l * (Ξ₂ᵀ *ᵥ u₂) l) ^ ((1 : ℝ) / 3) := (rfl)

@[simp, grind =]
theorem tiDykstraUpdateG_apply :
    tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l = Real.exp (γ * (s₁ + s₂)) ^ ((1 : ℝ) / 3) *
      (ξ₃ l * (Ξ₁ᵀ *ᵥ u₁) l * (Ξ₂ᵀ *ᵥ u₂) l) ^ ((1 : ℝ) / 3) := (rfl)

/-- Translation-invariant first column-scaling vector update `v₁ = g / (Ξ₁ᵀ u₁)`. -/
def tiDykstraUpdateV1 : ℝ :=
  tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l / (Ξ₁ᵀ *ᵥ u₁) l

theorem tiDykstraUpdateV1_def :
    tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l =
      tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l / (Ξ₁ᵀ *ᵥ u₁) l := (rfl)

@[simp, grind =]
theorem tiDykstraUpdateV1_apply :
    tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l =
      tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l / (Ξ₁ᵀ *ᵥ u₁) l := (rfl)

/-- Translation-invariant second column-scaling vector update `v₂ = g / (Ξ₂ᵀ u₂)`. -/
def tiDykstraUpdateV2 : ℝ :=
  tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l / (Ξ₂ᵀ *ᵥ u₂) l

theorem tiDykstraUpdateV2_def :
    tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l =
      tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l / (Ξ₂ᵀ *ᵥ u₂) l := (rfl)

@[simp, grind =]
theorem tiDykstraUpdateV2_apply :
    tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l =
      tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l / (Ξ₂ᵀ *ᵥ u₂) l := (rfl)
end

@[simp]
theorem tiDykstraUpdateU1_zero [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (v₁ : ρ → ℝ) : tiDykstraUpdateU1 γ τ₁ a Ξ₁ v₁ 0 = dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁ := by
  funext i; simp [tiDykstraUpdateU1_apply, dykstraScaleNextU1_apply]

@[simp]
theorem tiDykstraUpdateU2_zero [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (v₂ : ρ → ℝ) : tiDykstraUpdateU2 γ τ₂ b Ξ₂ v₂ 0 = dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂ := by
  funext j; simp [tiDykstraUpdateU2_apply, dykstraScaleNextU2_apply]

@[simp]
theorem tiDykstraUpdateG_zero [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (u₁ : ι → ℝ) (u₂ : κ → ℝ) :
    tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ 0 0 = dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ := by
  funext l; simp [tiDykstraUpdateG_apply, dykstraScaleNextG_apply]

@[simp]
theorem tiDykstraUpdateV1_zero [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (u₁ : ι → ℝ) (u₂ : κ → ℝ) :
    tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ 0 0 = dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃ u₁ u₂ := by
  funext l; simp [tiDykstraUpdateV1_apply, dykstraScaleNextV1_apply]

@[simp]
theorem tiDykstraUpdateV2_zero [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (u₁ : ι → ℝ) (u₂ : κ → ℝ) :
    tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ 0 0 = dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃ u₁ u₂ := by
  funext l; simp [tiDykstraUpdateV2_apply, dykstraScaleNextV2_apply]

/-- Factorization of `tiDykstraUpdateU1` into `dykstraScaleNextU1` times
`exp(-s₁ / τ₁)^{τ₁ / (1 / γ + τ₁)}`. -/
theorem tiDykstraUpdateU1_eq_mul_exp [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (v₁ : ρ → ℝ) (s₁ : ℝ) (i : ι) :
    tiDykstraUpdateU1 γ τ₁ a Ξ₁ v₁ s₁ i =
      dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁ i * Real.exp (-s₁ / τ₁) ^ (τ₁ / (1 / γ + τ₁)) := by
  rw [tiDykstraUpdateU1_apply, dykstraScaleNextU1_apply]

/-- Factorization of `tiDykstraUpdateU2` into `dykstraScaleNextU2` times
`exp(-s₂ / τ₂)^{τ₂ / (1 / γ + τ₂)}`. -/
theorem tiDykstraUpdateU2_eq_mul_exp [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (v₂ : ρ → ℝ) (s₂ : ℝ) (j : κ) :
    tiDykstraUpdateU2 γ τ₂ b Ξ₂ v₂ s₂ j =
      dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂ j * Real.exp (-s₂ / τ₂) ^ (τ₂ / (1 / γ + τ₂)) := by
  rw [tiDykstraUpdateU2_apply, dykstraScaleNextU2_apply]

/-- Factorization of `tiDykstraUpdateG` into `exp(γ(s₁ + s₂))^{1/3}` times
`dykstraScaleNextG`. -/
theorem tiDykstraUpdateG_eq_mul_exp [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (u₁ : ι → ℝ) (u₂ : κ → ℝ) (s₁ s₂ : ℝ) (l : ρ) :
    tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l =
      Real.exp (γ * (s₁ + s₂)) ^ ((1 : ℝ) / 3) * dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ l := by
  rw [tiDykstraUpdateG_apply, dykstraScaleNextG_apply]

/-- Equivalence of `tiDykstraUpdateU1` with translating `v₁` by `exp(-γ s₁)`, applying
`dykstraScaleNextU1`, and translating back by `exp(-γ s₁)`. -/
theorem tiDykstraUpdateU1_eq_translate_dykstra [Fintype ρ] [Nonempty ρ]
    {γ τ₁ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) {a : ι → ℝ} {Ξ₁ : Matrix ι ρ ℝ} {v₁ : ρ → ℝ}
    (ha : IsPosVec a) (hΞ₁ : IsPosMat Ξ₁) (hv₁ : IsPosVec v₁) (s₁ : ℝ) (i : ι) :
    tiDykstraUpdateU1 γ τ₁ a Ξ₁ v₁ s₁ i = Real.exp (-γ * s₁) *
      dykstraScaleNextU1 γ τ₁ a Ξ₁ (fun l ↦ Real.exp (-γ * s₁) * v₁ l) i := by
  have hS : 0 < (Ξ₁ *ᵥ v₁) i := mulVec_pos_of_isPosMat hΞ₁ hv₁ i
  have hvec : (Ξ₁ *ᵥ (fun l ↦ Real.exp (-γ * s₁) * v₁ l)) i =
      Real.exp (-γ * s₁) * (Ξ₁ *ᵥ v₁) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiv : a i / (Real.exp (-γ * s₁) * (Ξ₁ *ᵥ v₁) i) =
      (a i / (Ξ₁ *ᵥ v₁) i) * Real.exp (γ * s₁) := by
    rw [neg_mul, Real.exp_neg, inv_mul_eq_div, div_div_eq_mul_div, mul_div_right_comm]
  simp only [tiDykstraUpdateU1_apply, dykstraScaleNextU1_apply, hvec, hdiv]
  rw [Real.mul_rpow (div_pos (isPosVec_iff.mp ha i) hS).le (Real.exp_pos _).le, ← mul_assoc,
    mul_comm (Real.exp (-γ * s₁)), mul_assoc]
  congr 1
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  have := hγ.ne'; have := hτ₁.ne'
  have : τ₁ + 1 / γ ≠ 0 := (add_pos hτ₁ (one_div_pos.mpr hγ)).ne'
  have : 1 / γ + τ₁ ≠ 0 := (add_pos (one_div_pos.mpr hγ) hτ₁).ne'
  field_simp; ring

/-- Equivalence of `tiDykstraUpdateU2` with translating `v₂` by `exp(-γ s₂)`, applying
`dykstraScaleNextU2`, and translating back by `exp(-γ s₂)`. -/
theorem tiDykstraUpdateU2_eq_translate_dykstra [Fintype ρ] [Nonempty ρ]
    {γ τ₂ : ℝ} (hγ : 0 < γ) (hτ₂ : 0 < τ₂) {b : κ → ℝ} {Ξ₂ : Matrix κ ρ ℝ} {v₂ : ρ → ℝ}
    (hb : IsPosVec b) (hΞ₂ : IsPosMat Ξ₂) (hv₂ : IsPosVec v₂) (s₂ : ℝ) (j : κ) :
    tiDykstraUpdateU2 γ τ₂ b Ξ₂ v₂ s₂ j = Real.exp (-γ * s₂) *
      dykstraScaleNextU2 γ τ₂ b Ξ₂ (fun l ↦ Real.exp (-γ * s₂) * v₂ l) j := by
  rw [tiDykstraUpdateU2_apply, dykstraScaleNextU2_apply, ← tiDykstraUpdateU1_apply,
    ← dykstraScaleNextU1_apply]
  exact tiDykstraUpdateU1_eq_translate_dykstra hγ hτ₂ hb hΞ₂ hv₂ s₂ j

/-- Equivalence of `tiDykstraUpdateG` with applying `dykstraScaleNextG` to
`(exp(γ s₁) u₁, exp(γ s₂) u₂)`. -/
theorem tiDykstraUpdateG_eq_translate_dykstra [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (γ : ℝ) {Ξ₁ : Matrix ι ρ ℝ} {Ξ₂ : Matrix κ ρ ℝ} {ξ₃ : ρ → ℝ} {u₁ : ι → ℝ} {u₂ : κ → ℝ}
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃)
    (hu₁ : IsPosVec u₁) (hu₂ : IsPosVec u₂) (s₁ s₂ : ℝ) (l : ρ) :
    tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l =
      dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ (fun i ↦ Real.exp (γ * s₁) * u₁ i)
        (fun j ↦ Real.exp (γ * s₂) * u₂ j) l := by
  have h1 : (Ξ₁ᵀ *ᵥ (fun i ↦ Real.exp (γ * s₁) * u₁ i)) l =
      Real.exp (γ * s₁) * (Ξ₁ᵀ *ᵥ u₁) l := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (Ξ₂ᵀ *ᵥ (fun j ↦ Real.exp (γ * s₂) * u₂ j)) l =
      Real.exp (γ * s₂) * (Ξ₂ᵀ *ᵥ u₂) l := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod_pos : 0 < ξ₃ l * (Ξ₁ᵀ *ᵥ u₁) l * (Ξ₂ᵀ *ᵥ u₂) l :=
    mul_pos (mul_pos (isPosVec_iff.mp hξ₃ l) (transpose_mulVec_pos_of_isPosMat hΞ₁ hu₁ l))
      (transpose_mulVec_pos_of_isPosMat hΞ₂ hu₂ l)
  simp only [tiDykstraUpdateG_apply, dykstraScaleNextG_apply, h1, h2]
  have hrew : ξ₃ l * (Real.exp (γ * s₁) * (Ξ₁ᵀ *ᵥ u₁) l) *
      (Real.exp (γ * s₂) * (Ξ₂ᵀ *ᵥ u₂) l) =
      Real.exp (γ * (s₁ + s₂)) * (ξ₃ l * (Ξ₁ᵀ *ᵥ u₁) l * (Ξ₂ᵀ *ᵥ u₂) l) := by
    rw [show γ * (s₁ + s₂) = γ * s₁ + γ * s₂ by ring, Real.exp_add]; ring
  rw [hrew, Real.mul_rpow (Real.exp_pos _).le hprod_pos.le]

/-- Equivalence of `tiDykstraUpdateV1` with applying `dykstraScaleNextV1` to
`(exp(γ s₁) u₁, exp(γ s₂) u₂)` and translating back by `exp(γ s₁)`. -/
theorem tiDykstraUpdateV1_eq_translate_dykstra [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (γ : ℝ) {Ξ₁ : Matrix ι ρ ℝ} {Ξ₂ : Matrix κ ρ ℝ} {ξ₃ : ρ → ℝ} {u₁ : ι → ℝ} {u₂ : κ → ℝ}
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃)
    (hu₁ : IsPosVec u₁) (hu₂ : IsPosVec u₂) (s₁ s₂ : ℝ) (l : ρ) :
    tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l = Real.exp (γ * s₁) *
      dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃ (fun i ↦ Real.exp (γ * s₁) * u₁ i)
        (fun j ↦ Real.exp (γ * s₂) * u₂ j) l := by
  have h1 : (Ξ₁ᵀ *ᵥ (fun i ↦ Real.exp (γ * s₁) * u₁ i)) l =
      Real.exp (γ * s₁) * (Ξ₁ᵀ *ᵥ u₁) l := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [tiDykstraUpdateV1_apply, dykstraScaleNextV1_apply,
    ← tiDykstraUpdateG_eq_translate_dykstra γ hΞ₁ hΞ₂ hξ₃ hu₁ hu₂ s₁ s₂ l, h1,
    ← mul_div_assoc, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Equivalence of `tiDykstraUpdateV2` with applying `dykstraScaleNextV2` to
`(exp(γ s₁) u₁, exp(γ s₂) u₂)` and translating back by `exp(γ s₂)`. -/
theorem tiDykstraUpdateV2_eq_translate_dykstra [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (γ : ℝ) {Ξ₁ : Matrix ι ρ ℝ} {Ξ₂ : Matrix κ ρ ℝ} {ξ₃ : ρ → ℝ} {u₁ : ι → ℝ} {u₂ : κ → ℝ}
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃)
    (hu₁ : IsPosVec u₁) (hu₂ : IsPosVec u₂) (s₁ s₂ : ℝ) (l : ρ) :
    tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ l = Real.exp (γ * s₂) *
      dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃ (fun i ↦ Real.exp (γ * s₁) * u₁ i)
        (fun j ↦ Real.exp (γ * s₂) * u₂ j) l := by
  have h2 : (Ξ₂ᵀ *ᵥ (fun j ↦ Real.exp (γ * s₂) * u₂ j)) l =
      Real.exp (γ * s₂) * (Ξ₂ᵀ *ᵥ u₂) l := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [tiDykstraUpdateV2_apply, dykstraScaleNextV2_apply,
    ← tiDykstraUpdateG_eq_translate_dykstra γ hΞ₁ hΞ₂ hξ₃ hu₁ hu₂ s₁ s₂ l, h2,
    ← mul_div_assoc, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Strict positivity of `tiDykstraUpdateU1` when `a, Ξ₁, v₁ > 0`. -/
theorem isPosVec_tiDykstraUpdateU1 [Fintype ρ] [Nonempty ρ] (γ τ₁ : ℝ)
    {a : ι → ℝ} {Ξ₁ : Matrix ι ρ ℝ} {v₁ : ρ → ℝ}
    (ha : IsPosVec a) (hΞ₁ : IsPosMat Ξ₁) (hv₁ : IsPosVec v₁) (s₁ : ℝ) :
    IsPosVec (tiDykstraUpdateU1 γ τ₁ a Ξ₁ v₁ s₁) := isPosVec_iff.mpr fun i ↦ by
  rw [tiDykstraUpdateU1_apply]
  exact mul_pos (Real.rpow_pos_of_pos
    (div_pos (isPosVec_iff.mp ha i) (mulVec_pos_of_isPosMat hΞ₁ hv₁ i)) _)
    (Real.rpow_pos_of_pos (Real.exp_pos _) _)

/-- Strict positivity of `tiDykstraUpdateU2` when `b, Ξ₂, v₂ > 0`. -/
theorem isPosVec_tiDykstraUpdateU2 [Fintype ρ] [Nonempty ρ] (γ τ₂ : ℝ)
    {b : κ → ℝ} {Ξ₂ : Matrix κ ρ ℝ} {v₂ : ρ → ℝ}
    (hb : IsPosVec b) (hΞ₂ : IsPosMat Ξ₂) (hv₂ : IsPosVec v₂) (s₂ : ℝ) :
    IsPosVec (tiDykstraUpdateU2 γ τ₂ b Ξ₂ v₂ s₂) := isPosVec_tiDykstraUpdateU1 γ τ₂ hb hΞ₂ hv₂ s₂

/-- Strict positivity of `tiDykstraUpdateG` when `Ξ₁, Ξ₂, ξ₃, u₁, u₂ > 0`. -/
theorem isPosVec_tiDykstraUpdateG [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (γ : ℝ)
    {Ξ₁ : Matrix ι ρ ℝ} {Ξ₂ : Matrix κ ρ ℝ} {ξ₃ : ρ → ℝ} {u₁ : ι → ℝ} {u₂ : κ → ℝ}
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃)
    (hu₁ : IsPosVec u₁) (hu₂ : IsPosVec u₂) (s₁ s₂ : ℝ) :
    IsPosVec (tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂) := isPosVec_iff.mpr fun l ↦ by
  rw [tiDykstraUpdateG_apply]
  exact mul_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)
    (Real.rpow_pos_of_pos (mul_pos (mul_pos (isPosVec_iff.mp hξ₃ l)
      (transpose_mulVec_pos_of_isPosMat hΞ₁ hu₁ l))
      (transpose_mulVec_pos_of_isPosMat hΞ₂ hu₂ l)) _)

/-- Strict positivity of `tiDykstraUpdateV1` when `Ξ₁, Ξ₂, ξ₃, u₁, u₂ > 0`. -/
theorem isPosVec_tiDykstraUpdateV1 [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (γ : ℝ)
    {Ξ₁ : Matrix ι ρ ℝ} {Ξ₂ : Matrix κ ρ ℝ} {ξ₃ : ρ → ℝ} {u₁ : ι → ℝ} {u₂ : κ → ℝ}
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃)
    (hu₁ : IsPosVec u₁) (hu₂ : IsPosVec u₂) (s₁ s₂ : ℝ) :
    IsPosVec (tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂) := isPosVec_iff.mpr fun l ↦
  div_pos (isPosVec_iff.mp (isPosVec_tiDykstraUpdateG γ hΞ₁ hΞ₂ hξ₃ hu₁ hu₂ s₁ s₂) l)
    (transpose_mulVec_pos_of_isPosMat hΞ₁ hu₁ l)

/-- Strict positivity of `tiDykstraUpdateV2` when `Ξ₁, Ξ₂, ξ₃, u₁, u₂ > 0`. -/
theorem isPosVec_tiDykstraUpdateV2 [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (γ : ℝ)
    {Ξ₁ : Matrix ι ρ ℝ} {Ξ₂ : Matrix κ ρ ℝ} {ξ₃ : ρ → ℝ} {u₁ : ι → ℝ} {u₂ : κ → ℝ}
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃)
    (hu₁ : IsPosVec u₁) (hu₂ : IsPosVec u₂) (s₁ s₂ : ℝ) :
    IsPosVec (tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂) := isPosVec_iff.mpr fun l ↦
  div_pos (isPosVec_iff.mp (isPosVec_tiDykstraUpdateG γ hΞ₁ hΞ₂ hξ₃ hu₁ hu₂ s₁ s₂) l)
    (transpose_mulVec_pos_of_isPosMat hΞ₂ hu₂ l)

/-- Column sum of `diag(u₁) Ξ₁ diag(v₁)` at `v₁ = tiDykstraUpdateV1` equals `g`. -/
theorem colSum_diagScaleMat_tiDykstraUpdateV1 [Fintype ι] [Fintype κ] [Nonempty ι] (γ : ℝ)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    {u₁ : ι → ℝ} (hu₁ : IsPosVec u₁) (u₂ : κ → ℝ) (s₁ s₂ : ℝ) :
    (diagScaleMat u₁ Ξ₁ (tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂)).colSum =
      tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ := by
  funext l
  rw [colSum_diagScaleMat, tiDykstraUpdateV1_apply,
    mul_div_cancel₀ _ (transpose_mulVec_pos_of_isPosMat hΞ₁ hu₁ l).ne']

/-- Column sum of `diag(u₂) Ξ₂ diag(v₂)` at `v₂ = tiDykstraUpdateV2` equals `g`. -/
theorem colSum_diagScaleMat_tiDykstraUpdateV2 [Fintype ι] [Fintype κ] [Nonempty κ] (γ : ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) (ξ₃ : ρ → ℝ)
    (u₁ : ι → ℝ) {u₂ : κ → ℝ} (hu₂ : IsPosVec u₂) (s₁ s₂ : ℝ) :
    (diagScaleMat u₂ Ξ₂ (tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂)).colSum =
      tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ := by
  funext l
  rw [colSum_diagScaleMat, tiDykstraUpdateV2_apply,
    mul_div_cancel₀ _ (transpose_mulVec_pos_of_isPosMat hΞ₂ hu₂ l).ne']

/-- Output factor tuple `(diag(u₁) Ξ₁ diag(v₁), diag(u₂) Ξ₂ diag(v₂), g)` of the TI-Dykstra
update. -/
def tiDykstraOutput [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (ξ₃ : ρ → ℝ) (u₁ : ι → ℝ) (u₂ : κ → ℝ) (s₁ s₂ : ℝ) :
    Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ) :=
  let v₁ := tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂
  let v₂ := tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂
  (diagScaleMat u₁ Ξ₁ v₁, diagScaleMat u₂ Ξ₂ v₂, tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂)

theorem tiDykstraOutput_def [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (u₁ : ι → ℝ) (u₂ : κ → ℝ) (s₁ s₂ : ℝ) :
    tiDykstraOutput γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ =
      (diagScaleMat u₁ Ξ₁ (tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂),
        diagScaleMat u₂ Ξ₂ (tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂),
        tiDykstraUpdateG γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂) := (rfl)

/-- The translation-invariant Dykstra output tuple `tiDykstraOutput` lies in the strictly
positive low-rank factor set `Π_r⁺`. -/
theorem tiDykstraOutput_mem_posLowRankFactorSet [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (γ : ℝ) {Ξ₁ : Matrix ι ρ ℝ} {Ξ₂ : Matrix κ ρ ℝ} {ξ₃ : ρ → ℝ} {u₁ : ι → ℝ} {u₂ : κ → ℝ}
    (hΞ₁ : IsPosMat Ξ₁) (hΞ₂ : IsPosMat Ξ₂) (hξ₃ : IsPosVec ξ₃)
    (hu₁ : IsPosVec u₁) (hu₂ : IsPosVec u₂) (s₁ s₂ : ℝ) :
    tiDykstraOutput γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂ ∈ posLowRankFactorSet ι κ ρ := by
  have hv₁ := isPosVec_tiDykstraUpdateV1 γ hΞ₁ hΞ₂ hξ₃ hu₁ hu₂ s₁ s₂
  have hv₂ := isPosVec_tiDykstraUpdateV2 γ hΞ₁ hΞ₂ hξ₃ hu₁ hu₂ s₁ s₂
  have hg := isPosVec_tiDykstraUpdateG γ hΞ₁ hΞ₂ hξ₃ hu₁ hu₂ s₁ s₂
  have hQ : IsPosMat (diagScaleMat u₁ Ξ₁ (tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂)) :=
    isPosMat_diagScaleMat hu₁ hΞ₁ hv₁
  have hR : IsPosMat (diagScaleMat u₂ Ξ₂ (tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁ u₂ s₁ s₂)) :=
    isPosMat_diagScaleMat hu₂ hΞ₂ hv₂
  exact mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr
    ⟨hQ.isNonnegMat, hR.isNonnegMat, hg.isNonnegVec,
      colSum_diagScaleMat_tiDykstraUpdateV1 γ hΞ₁ Ξ₂ ξ₃ hu₁ u₂ s₁ s₂,
      colSum_diagScaleMat_tiDykstraUpdateV2 γ Ξ₁ hΞ₂ ξ₃ u₁ hu₂ s₁ s₂⟩, hQ, hR, hg⟩

end Algorithm3Updates

end Papers.arxiv_2305_19727
