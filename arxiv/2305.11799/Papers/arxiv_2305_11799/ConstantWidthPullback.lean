module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Jonathan Rohleder,
   "Estimates for the lowest Neumann eigenvalues of parallelograms and domains of constant
   width", arXiv:2305.11799 (v4), https://arxiv.org/abs/2305.11799. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.NeumannSpectrum.DiffeomorphismPullback
public import Papers.arxiv_2305_11799.Defs
public import Papers.arxiv_2305_11799.Domains
public import Papers.arxiv_2305_11799.ParallelogramTrial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Straightening Pullback and Eigenvalue Bound Quantities for Constant-Width Domains

Defines the cosinoidal eigenvalue bound quantities `cwLambdaPlus` and `cwLambdaMinus` for domains
of constant width `D` (`ConstantWidthDomain`), constructs the `C¹` straightening diffeomorphism
`cwPhi : D → Q = (0, 1)²` and its inverse `cwPsi : Q → D`, and evaluates the weighted pullback
Dirichlet and `L²` forms on cosinoidal trial functions for Section 4 of `arXiv:2305.11799v4` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11799.cwLambdaPlus`, `cwLambdaMinus`: eigenvalue bound quantities in
  Theorem 4.2 (`thm:constantWidth`).
* `Papers.arxiv_2305_11799.cwPhi`, `cwPsi`: straightening `C¹` diffeomorphism `D ↔ Q`.
* `Papers.arxiv_2305_11799.cwPullbackWeight_eq`, `cwPullbackMatrix_eq`: pullback weight and
  metric matrix formulas on `Q`.

## Source correspondence

Corresponds to Section 4 (`main.tex:763-850`) of `main.tex`
(`arXiv:2305.11799v4`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11799

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE NeumannSpectrum
open scoped ENNReal InnerProductSpace Matrix NNReal Real Topology

/-! ### Section 1: Eigenvalue Bound Quantities `λ±` for Domains of Constant Width -/

section BoundDefinitions

/-- Upper cosinoidal eigenvalue bound quantity `λ₊(D)` for a domain of constant width `D`
(Theorem `thm:constantWidth` of `arXiv:2305.11799`). -/
def cwLambdaPlus (D : ConstantWidthDomain) : ℝ :=
  (Real.pi ^ 2 / (2 * D.ℓ * D.d)) *
    (D.d / D.ℓ + (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) +
      Real.sqrt ((D.d / D.ℓ - (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2))) ^ 2 +
        (64 / (Real.pi ^ 2 * D.ℓ ^ 2)) *
          (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) ^ 2))

/-- Definitional unfolding of `cwLambdaPlus`. -/
theorem cwLambdaPlus_def (D : ConstantWidthDomain) :
    cwLambdaPlus D =
      (Real.pi ^ 2 / (2 * D.ℓ * D.d)) *
        (D.d / D.ℓ + (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) +
          Real.sqrt ((D.d / D.ℓ - (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2))) ^ 2 +
            (64 / (Real.pi ^ 2 * D.ℓ ^ 2)) *
              (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) ^ 2)) := by
  exact rfl

@[simp] theorem cwLambdaPlus_apply (D : ConstantWidthDomain) :
    cwLambdaPlus D =
      (Real.pi ^ 2 / (2 * D.ℓ * D.d)) *
        (D.d / D.ℓ + (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) +
          Real.sqrt ((D.d / D.ℓ - (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2))) ^ 2 +
            (64 / (Real.pi ^ 2 * D.ℓ ^ 2)) *
              (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) ^ 2)) := by
  exact rfl

/-- Lower cosinoidal eigenvalue bound quantity `λ₋(D)` for a domain of constant width `D`
(Theorem `thm:constantWidth` of `arXiv:2305.11799`). -/
def cwLambdaMinus (D : ConstantWidthDomain) : ℝ :=
  (Real.pi ^ 2 / (2 * D.ℓ * D.d)) *
    (D.d / D.ℓ + (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) -
      Real.sqrt ((D.d / D.ℓ - (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2))) ^ 2 +
        (64 / (Real.pi ^ 2 * D.ℓ ^ 2)) *
          (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) ^ 2))

/-- Definitional unfolding of `cwLambdaMinus`. -/
theorem cwLambdaMinus_def (D : ConstantWidthDomain) :
    cwLambdaMinus D =
      (Real.pi ^ 2 / (2 * D.ℓ * D.d)) *
        (D.d / D.ℓ + (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) -
          Real.sqrt ((D.d / D.ℓ - (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2))) ^ 2 +
            (64 / (Real.pi ^ 2 * D.ℓ ^ 2)) *
              (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) ^ 2)) := by
  exact rfl

@[simp] theorem cwLambdaMinus_apply (D : ConstantWidthDomain) :
    cwLambdaMinus D =
      (Real.pi ^ 2 / (2 * D.ℓ * D.d)) *
        (D.d / D.ℓ + (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) -
          Real.sqrt ((D.d / D.ℓ - (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2))) ^ 2 +
            (64 / (Real.pi ^ 2 * D.ℓ ^ 2)) *
              (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) ^ 2)) := by
  exact rfl

/-- Ordering `cwLambdaMinus D ≤ cwLambdaPlus D`. -/
theorem cwLambdaMinus_le_cwLambdaPlus (D : ConstantWidthDomain) :
    cwLambdaMinus D ≤ cwLambdaPlus D := by
  rw [cwLambdaMinus_apply, cwLambdaPlus_apply]
  have hcoef : 0 ≤ Real.pi ^ 2 / (2 * D.ℓ * D.d) := by
    have := D.ℓ_pos; have := D.d_pos; positivity
  nlinarith [Real.sqrt_nonneg ((D.d / D.ℓ -
    (1 / D.d) * (∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2))) ^ 2 +
    (64 / (Real.pi ^ 2 * D.ℓ ^ 2)) *
      (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) ^ 2)]

/-- Arithmetic mean identity for `(cwLambdaMinus D + cwLambdaPlus D) / 2`. -/
theorem cwLambda_mean (D : ConstantWidthDomain) :
    (cwLambdaMinus D + cwLambdaPlus D) / 2 =
      (Real.pi ^ 2 / 2) *
        (1 / D.ℓ ^ 2 + (1 / (D.ℓ * D.d ^ 2)) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) := by
  have hℓ : D.ℓ ≠ 0 := D.ℓ_pos.ne'
  have hd : D.d ≠ 0 := D.d_pos.ne'
  rw [cwLambdaMinus_apply, cwLambdaPlus_apply]
  field_simp [hℓ, hd]; ring

private theorem cwQuad_eval {a b c d : ℝ} (hd : d ^ 2 = (a - b) ^ 2 + 4 * c ^ 2) :
    (2 * c) ^ 2 + (b - a + d) ^ 2 = 2 * d * (d + (b - a)) ∧
      a * (2 * c) ^ 2 + 2 * c * (2 * c) * (b - a + d) + b * (b - a + d) ^ 2 =
        (a + b + d) * d * (d + (b - a)) := by
  have h4c2 : 4 * c ^ 2 = d ^ 2 - (a - b) ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · calc (2 * c) ^ 2 + (b - a + d) ^ 2 = (d ^ 2 - (a - b) ^ 2) + (b - a + d) ^ 2 := by
            linear_combination h4c2
      _ = 2 * d * (d + (b - a)) := by ring
  · calc a * (2 * c) ^ 2 + 2 * c * (2 * c) * (b - a + d) + b * (b - a + d) ^ 2
        = (b + d) * (4 * c ^ 2) + b * (b - a + d) ^ 2 := by ring
      _ = (b + d) * (d ^ 2 - (a - b) ^ 2) + b * (b - a + d) ^ 2 := by rw [h4c2]
      _ = (a + b + d) * d * (d + (b - a)) := by ring

/-- Orthogonal eigenvectors of the reduced `2 × 2` cosinoidal Rayleigh matrix for `D`. -/
theorem exists_cwEigenvectors (D : ConstantWidthDomain) :
    let a : ℝ := D.d / D.ℓ
    let b : ℝ := (1 / D.d) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)
    let c : ℝ := -(4 / (Real.pi * D.ℓ)) *
      ∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)
    ∃ α₁ β₁ α₂ β₂ : ℝ,
      (α₁ ^ 2 + β₁ ^ 2 ≠ 0) ∧ (α₂ ^ 2 + β₂ ^ 2 ≠ 0) ∧
      (α₁ * α₂ + β₁ * β₂ = 0) ∧
      (a * α₁ * α₂ + c * (α₁ * β₂ + α₂ * β₁) + b * β₁ * β₂ = 0) ∧
      ((Real.pi ^ 2 / 2) * (a * α₁ ^ 2 + 2 * c * α₁ * β₁ + b * β₁ ^ 2) /
          ((D.ℓ * D.d / 2) * (α₁ ^ 2 + β₁ ^ 2)) = cwLambdaMinus D) ∧
      ((Real.pi ^ 2 / 2) * (a * α₂ ^ 2 + 2 * c * α₂ * β₂ + b * β₂ ^ 2) /
          ((D.ℓ * D.d / 2) * (α₂ ^ 2 + β₂ ^ 2)) = cwLambdaPlus D) := by
  intro a b c
  have hℓ : D.ℓ ≠ 0 := D.ℓ_pos.ne'
  have hd : D.d ≠ 0 := D.d_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h4c2 : 4 * c ^ 2 = (64 / (Real.pi ^ 2 * D.ℓ ^ 2)) *
      (∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) ^ 2 := by
    dsimp only [c]; field_simp [hpi, hℓ]; ring
  by_cases hc : c = 0
  · have hrad : Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2) = |a - b| := by
      rw [hc]; simp [Real.sqrt_sq_eq_abs]
    rcases le_total a b with hab | hba
    · refine ⟨1, 0, 0, 1, by norm_num, by norm_num, by norm_num, by simp [hc], ?_, ?_⟩
      · rw [cwLambdaMinus_apply, ← h4c2, hrad, abs_of_nonpos (sub_nonpos.mpr hab)]
        dsimp only [a, b]; field_simp [hℓ, hd]; ring
      · rw [cwLambdaPlus_apply, ← h4c2, hrad, abs_of_nonpos (sub_nonpos.mpr hab)]
        dsimp only [a, b]; field_simp [hℓ, hd]; ring
    · refine ⟨0, 1, 1, 0, by norm_num, by norm_num, by norm_num, by simp [hc], ?_, ?_⟩
      · rw [cwLambdaMinus_apply, ← h4c2, hrad, abs_of_nonneg (sub_nonneg.mpr hba)]
        dsimp only [a, b]; field_simp [hℓ, hd]; ring
      · rw [cwLambdaPlus_apply, ← h4c2, hrad, abs_of_nonneg (sub_nonneg.mpr hba)]
        dsimp only [a, b]; field_simp [hℓ, hd]; ring
  · let Δ : ℝ := Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)
    have hΔ_sq : Δ ^ 2 = (a - b) ^ 2 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨hnorm1, hquad1⟩ := cwQuad_eval (a := a) (b := b) (c := c) (d := -Δ) (by linarith)
    obtain ⟨hnorm2, hquad2⟩ := cwQuad_eval (a := a) (b := b) (c := c) (d := Δ) hΔ_sq
    have hne1 : (2 * c) ^ 2 + (b - a - Δ) ^ 2 ≠ 0 := fun h0 ↦
      hc (by nlinarith [sq_nonneg (2 * c), sq_nonneg (b - a - Δ)])
    have hne2 : (2 * c) ^ 2 + (b - a + Δ) ^ 2 ≠ 0 := fun h0 ↦
      hc (by nlinarith [sq_nonneg (2 * c), sq_nonneg (b - a + Δ)])
    have hba1 : -Δ + (b - a) ≠ 0 := fun h0 ↦ hne1 (by linear_combination hnorm1 + 2 * (-Δ) * h0)
    have hba2 : Δ + (b - a) ≠ 0 := fun h0 ↦ hne2 (by linear_combination hnorm2 + 2 * Δ * h0)
    refine ⟨2 * c, b - a - Δ, 2 * c, b - a + Δ, hne1, hne2, ?_, ?_, ?_, ?_⟩
    · calc (2 * c) * (2 * c) + (b - a - Δ) * (b - a + Δ)
          = (a - b) ^ 2 + 4 * c ^ 2 - Δ ^ 2 := by ring
        _ = 0 := by linarith [hΔ_sq]
    · calc a * (2 * c) * (2 * c) + c * (2 * c * (b - a + Δ) + 2 * c * (b - a - Δ)) +
            b * (b - a - Δ) * (b - a + Δ)
          = b * ((a - b) ^ 2 + 4 * c ^ 2 - Δ ^ 2) := by ring
        _ = 0 := by rw [show (a - b) ^ 2 + 4 * c ^ 2 - Δ ^ 2 = 0 by linarith [hΔ_sq], mul_zero]
    · rw [cwLambdaMinus_apply, ← h4c2]
      change (Real.pi ^ 2 / 2) *
          (a * (2 * c) ^ 2 + 2 * c * (2 * c) * (b - a + -Δ) + b * (b - a + -Δ) ^ 2) /
          ((D.ℓ * D.d / 2) * ((2 * c) ^ 2 + (b - a + -Δ) ^ 2)) =
        (Real.pi ^ 2 / (2 * D.ℓ * D.d)) * (a + b - Δ)
      rw [hquad1, hnorm1]; field_simp [hℓ, hd, hΔ_pos.ne', hba1]; ring
    · rw [cwLambdaPlus_apply, ← h4c2]
      change (Real.pi ^ 2 / 2) *
          (a * (2 * c) ^ 2 + 2 * c * (2 * c) * (b - a + Δ) + b * (b - a + Δ) ^ 2) /
          ((D.ℓ * D.d / 2) * ((2 * c) ^ 2 + (b - a + Δ) ^ 2)) =
        (Real.pi ^ 2 / (2 * D.ℓ * D.d)) * (a + b + Δ)
      rw [hquad2, hnorm2]; field_simp [hℓ, hd, hΔ_pos.ne', hba2]

end BoundDefinitions

/-! ### Section 2: Straightening Diffeomorphism, Pullback Identities, and Product Integrals -/

section StraighteningPullback

/-- Clamp `x ∈ ℝ` into `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Clamping maps every real number into `[0, 1]`. -/
theorem clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Clamping acts as the identity on `[0, 1]`. -/
theorem clamp01_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp [clamp01, min_eq_right hx.2, max_eq_right hx.1]

/-- Clamping onto `[0, 1]` is continuous. -/
theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Integrability on `Q = (0, 1)²` for a product of `[0, 1]`-continuous functions. -/
theorem integrableOn_unitSquareOpen_prod {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun y : E2 ↦ f (y 0) * g (y 1)) (unitSquareOpen : Set E2) := by
  have hcomp : IsCompact (closure (unitSquareOpen : Set E2)) := by
    have hsub : closure (unitSquareOpen : Set E2) ⊆ Metric.closedBall (0 : E2) 2 :=
      isClosed_closedBall.closure_subset_iff.mpr fun y hy ↦ by
        rw [mem_closedBall, dist_zero_right]
        have hsq : ‖y‖ ^ 2 ≤ 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, squareOpen_def] at *
          simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    exact (ProperSpace.isCompact_closedBall (0 : E2) 2).of_isClosed_subset isClosed_closure hsub
  have hcont : Continuous fun y : E2 ↦ f (clamp01 (y 0)) * g (clamp01 (y 1)) :=
    (hf.comp_continuous continuous_clamp01 clamp01_mem_Icc).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous |>.mul
    ((hg.comp_continuous continuous_clamp01 clamp01_mem_Icc).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  refine ((hcont.continuousOn.integrableOn_compact hcomp).mono_set subset_closure).congr_fun
    (fun y hy ↦ ?_) unitSquareOpen.isOpen.measurableSet
  rw [squareOpen_def] at hy; dsimp only
  rw [clamp01_eq_self ⟨hy.1.le, hy.2.1.le⟩, clamp01_eq_self ⟨hy.2.2.1.le, hy.2.2.2.le⟩]

/-- Fubini factorization on `Q = (0, 1)²` for a product of `[0, 1]`-continuous functions. -/
theorem integral_unitSquareOpen_prod {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    (∫ y in (unitSquareOpen : Set E2), f (y 0) * g (y 1)) =
      (∫ s in (0 : ℝ)..1, f s) * (∫ t in (0 : ℝ)..1, g t) := by
  have heq : (fun y : E2 ↦ f (y 0) * g (y 1)) =ᵐ[volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ f (clamp01 (y 0)) * g (clamp01 (y 1)) := by
    filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet] with y hy
    rw [squareOpen_def] at hy
    rw [clamp01_eq_self ⟨hy.1.le, hy.2.1.le⟩, clamp01_eq_self ⟨hy.2.2.1.le, hy.2.2.2.le⟩]
  have hcont : Continuous fun p : ℝ × ℝ ↦ f (clamp01 p.1) * g (clamp01 p.2) :=
    ((hf.comp_continuous continuous_clamp01 clamp01_mem_Icc).comp continuous_fst).mul
      ((hg.comp_continuous continuous_clamp01 clamp01_mem_Icc).comp continuous_snd)
  rw [integral_congr_ae heq,
    integral_unitSquareOpen (g := fun s t ↦ f (clamp01 s) * g (clamp01 t)) hcont]
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, f (clamp01 s) = f s := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs; exact congrArg f (clamp01_eq_self hs)
  have h2 : ∀ t ∈ uIcc (0 : ℝ) 1, g (clamp01 t) = g t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht; exact congrArg g (clamp01_eq_self ht)
  simp_rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2]

/-- Integral over `Q` of a 2-term linear combination of separable `[0, 1]`-continuous products. -/
theorem integral_unitSquareOpen_comb2 {c₁ c₂ : ℝ} {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 1)) (hg₁ : ContinuousOn g₁ (Icc 0 1))
    (hf₂ : ContinuousOn f₂ (Icc 0 1)) (hg₂ : ContinuousOn g₂ (Icc 0 1)) :
    (∫ y in (unitSquareOpen : Set E2),
        c₁ * (f₁ (y 0) * g₁ (y 1)) + c₂ * (f₂ (y 0) * g₂ (y 1))) =
      c₁ * ((∫ s in (0 : ℝ)..1, f₁ s) * (∫ t in (0 : ℝ)..1, g₁ t)) +
        c₂ * ((∫ s in (0 : ℝ)..1, f₂ s) * (∫ t in (0 : ℝ)..1, g₂ t)) := by
  have hi1 : IntegrableOn (fun y : E2 ↦ c₁ * (f₁ (y 0) * g₁ (y 1))) (unitSquareOpen : Set E2) :=
    (integrableOn_unitSquareOpen_prod hf₁ hg₁).const_mul c₁
  have hi2 : IntegrableOn (fun y : E2 ↦ c₂ * (f₂ (y 0) * g₂ (y 1))) (unitSquareOpen : Set E2) :=
    (integrableOn_unitSquareOpen_prod hf₂ hg₂).const_mul c₂
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_unitSquareOpen_prod hf₁ hg₁, integral_unitSquareOpen_prod hf₂ hg₂]

/-- Integral over `Q` of a 3-term linear combination of separable `[0, 1]`-continuous products. -/
theorem integral_unitSquareOpen_comb3 {c₁ c₂ c₃ : ℝ} {f₁ g₁ f₂ g₂ f₃ g₃ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 1)) (hg₁ : ContinuousOn g₁ (Icc 0 1))
    (hf₂ : ContinuousOn f₂ (Icc 0 1)) (hg₂ : ContinuousOn g₂ (Icc 0 1))
    (hf₃ : ContinuousOn f₃ (Icc 0 1)) (hg₃ : ContinuousOn g₃ (Icc 0 1)) :
    (∫ y in (unitSquareOpen : Set E2),
        (c₁ * (f₁ (y 0) * g₁ (y 1)) + c₂ * (f₂ (y 0) * g₂ (y 1))) +
          c₃ * (f₃ (y 0) * g₃ (y 1))) =
      c₁ * ((∫ s in (0 : ℝ)..1, f₁ s) * (∫ t in (0 : ℝ)..1, g₁ t)) +
        c₂ * ((∫ s in (0 : ℝ)..1, f₂ s) * (∫ t in (0 : ℝ)..1, g₂ t)) +
        c₃ * ((∫ s in (0 : ℝ)..1, f₃ s) * (∫ t in (0 : ℝ)..1, g₃ t)) := by
  have hi12 : IntegrableOn (fun y : E2 ↦
      c₁ * (f₁ (y 0) * g₁ (y 1)) + c₂ * (f₂ (y 0) * g₂ (y 1))) (unitSquareOpen : Set E2) :=
    ((integrableOn_unitSquareOpen_prod hf₁ hg₁).const_mul c₁).add
      ((integrableOn_unitSquareOpen_prod hf₂ hg₂).const_mul c₂)
  have hi3 : IntegrableOn (fun y : E2 ↦ c₃ * (f₃ (y 0) * g₃ (y 1))) (unitSquareOpen : Set E2) :=
    (integrableOn_unitSquareOpen_prod hf₃ hg₃).const_mul c₃
  rw [integral_add hi12 hi3, integral_unitSquareOpen_comb2 hf₁ hg₁ hf₂ hg₂,
    integral_const_mul, integral_unitSquareOpen_prod hf₃ hg₃]

private def lowerTri2 (a b c : ℝ) : E2 →L[ℝ] E2 :=
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  ((a • innerSL ℝ e₀).smulRight e₀) + ((b • innerSL ℝ e₀ + c • innerSL ℝ e₁).smulRight e₁)

private theorem lowerTri2_apply (a b c : ℝ) (v : E2) :
    lowerTri2 a b c v = !₂[a * v 0, b * v 0 + c * v 1] := by
  ext i; fin_cases i <;>
    simp [lowerTri2, innerSL_apply_apply (𝕜 := ℝ), EuclideanSpace.inner_single_left]

private theorem norm_lowerTri2_le (a b c : ℝ) : ‖lowerTri2 a b c‖ ≤ |a| + |b| + |c| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
  have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)
  have h1 : |b * v 0 + c * v 1| ≤ |b| * |v 0| + |c| * |v 1| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have h2 : (b * v 0 + c * v 1) ^ 2 ≤ (|b| * |v 0| + |c| * |v 1|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq : ‖lowerTri2 a b c v‖ ^ 2 ≤ ((|a| + |b| + |c|) * ‖v‖) ^ 2 := by
    rw [lowerTri2_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have ha_sq : (a * v 0) ^ 2 = (|a| * |v 0|) ^ 2 := by
      rw [← sq_abs (a * v 0), abs_mul, mul_pow]
    have hb_sq : (b * v 0 + c * v 1) ^ 2 ≤ (|b| * |v 0| + |c| * |v 1|) ^ 2 := h2
    have hm0 : |a| * |v 0| ≤ |a| * ‖v‖ := mul_le_mul_of_nonneg_left hv0 (abs_nonneg a)
    have hm1 : |b| * |v 0| + |c| * |v 1| ≤ (|b| + |c|) * ‖v‖ := by
      nlinarith [abs_nonneg b, abs_nonneg c]
    have hm_sq1 : (|a| * |v 0|) ^ 2 ≤ (|a| * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm0 2
    have hm_sq2 : (|b| * |v 0| + |c| * |v 1|) ^ 2 ≤ ((|b| + |c|) * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm1 2
    have hcross : (|a| * ‖v‖) ^ 2 + ((|b| + |c|) * ‖v‖) ^ 2 ≤ ((|a| + |b| + |c|) * ‖v‖) ^ 2 := by
      have hnn : 0 ≤ 2 * |a| * (|b| + |c|) * ‖v‖ ^ 2 := by positivity
      linarith
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem det_lowerTri2 (a b c : ℝ) : (lowerTri2 a b c).det = a * c := by
  change LinearMap.det (lowerTri2 a b c : E2 →ₗ[ℝ] E2) = a * c
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b₂, Matrix.det_fin_two, LinearMap.toMatrix_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp [b₂, lowerTri2_apply, EuclideanSpace.basisFun_apply]

/-- Straightening map `Φ : D → Q = (0, 1)²` sending `(x, y) ↦ (x / ℓ, (y - g(x)) / d)`. -/
def cwPhi (D : ConstantWidthDomain) (x : E2) : E2 :=
  !₂[x 0 / D.ℓ, (x 1 - D.g (x 0)) / D.d]

/-- Inverse straightening map `Ψ : Q → D` sending `(s, t) ↦ (ℓ s, g(ℓ s) + d t)`. -/
def cwPsi (D : ConstantWidthDomain) (y : E2) : E2 :=
  !₂[D.ℓ * y 0, D.g (D.ℓ * y 0) + D.d * y 1]

private theorem cwPhi_fderiv (D : ConstantWidthDomain) {x : E2} (hx : x ∈ (D.toOpens : Set E2)) :
    HasFDerivAt (cwPhi D) (lowerTri2 D.ℓ⁻¹ (-deriv D.g (x 0) / D.d) D.d⁻¹) x := by
  rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hx
  have hg := ((D.g_contDiff.differentiableOn one_ne_zero).differentiableAt
    (Icc_mem_nhds hx.1 hx.2.1)).hasDerivAt
  have h0 : HasFDerivAt (fun z : E2 ↦ z 0 / D.ℓ)
      (D.ℓ⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_coord0 x).const_mul D.ℓ⁻¹
  have hg' : HasFDerivAt (fun z : E2 ↦ D.g (z 0))
      (deriv D.g (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    simpa [Function.comp_def] using hg.comp_hasFDerivAt x (hasFDerivAt_coord0 x)
  have h1 : HasFDerivAt (fun z : E2 ↦ (z 1 - D.g (z 0)) / D.d)
      ((-deriv D.g (x 0) / D.d) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        D.d⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h1_eq : (fun z : E2 ↦ (z 1 - D.g (z 0)) / D.d) =
        fun z ↦ D.d⁻¹ * (z 1 - D.g (z 0)) := funext fun z ↦ div_eq_inv_mul _ _
    rw [h1_eq]
    refine (((hasFDerivAt_coord1 x).sub hg').const_mul D.d⁻¹).congr_fderiv ?_
    ext v; simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      smul_eq_mul]; ring
  have hvec : cwPhi D = (fun z : E2 ↦ (z 0 / D.ℓ) • EuclideanSpace.single 0 1) +
      fun z : E2 ↦ ((z 1 - D.g (z 0)) / D.d) • EuclideanSpace.single 1 1 := by
    ext z i; fin_cases i <;> simp [cwPhi]
  rw [hvec]
  refine ((h0.smul_const (EuclideanSpace.single 0 1)).add
    (h1.smul_const (EuclideanSpace.single 1 1))).congr_fderiv ?_
  ext v; simp only [lowerTri2, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply (𝕜 := ℝ), EuclideanSpace.inner_single_left,
    EuclideanSpace.proj, PiLp.proj_apply, starRingEnd_apply, star_one, one_mul, smul_eq_mul]

private theorem cwPsi_fderiv (D : ConstantWidthDomain) {y : E2}
    (hy : y ∈ (unitSquareOpen : Set E2)) :
    HasFDerivAt (cwPsi D) (lowerTri2 D.ℓ (deriv D.g (D.ℓ * y 0) * D.ℓ) D.d) y := by
  rw [squareOpen_def] at hy
  have hg := ((D.g_contDiff.differentiableOn one_ne_zero).differentiableAt
    (Icc_mem_nhds (mul_pos D.ℓ_pos hy.1) (by nlinarith [D.ℓ_pos, hy.2.1]))).hasDerivAt
  have h0 : HasFDerivAt (fun z : E2 ↦ D.ℓ * z 0)
      (D.ℓ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    (hasFDerivAt_coord0 y).const_mul D.ℓ
  have hg' : HasFDerivAt (fun z : E2 ↦ D.g (D.ℓ * z 0))
      ((deriv D.g (D.ℓ * y 0) * D.ℓ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y := by
    simpa [Function.comp_def, smul_smul] using hg.comp_hasFDerivAt y h0
  have h1 : HasFDerivAt (fun z : E2 ↦ D.g (D.ℓ * z 0) + D.d * z 1)
      ((deriv D.g (D.ℓ * y 0) * D.ℓ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        D.d • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
    hg'.add ((hasFDerivAt_coord1 y).const_mul D.d)
  have hvec : cwPsi D = (fun z : E2 ↦ (D.ℓ * z 0) • EuclideanSpace.single 0 1) +
      fun z : E2 ↦ (D.g (D.ℓ * z 0) + D.d * z 1) • EuclideanSpace.single 1 1 := by
    ext z i; fin_cases i <;> simp [cwPsi]
  rw [hvec]
  refine ((h0.smul_const (EuclideanSpace.single 0 1)).add
    (h1.smul_const (EuclideanSpace.single 1 1))).congr_fderiv ?_
  ext v; simp only [lowerTri2, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply (𝕜 := ℝ), EuclideanSpace.inner_single_left,
    EuclideanSpace.proj, PiLp.proj_apply, starRingEnd_apply, star_one, one_mul, smul_eq_mul]

/-- `C¹` regularity of `cwPhi D` on `D.toOpens`. -/
theorem cwPhi_contDiffOn (D : ConstantWidthDomain) :
    ContDiffOn ℝ 1 (cwPhi D) (D.toOpens : Set E2) := by
  have hp0 : ContDiffOn ℝ 1 (fun x : E2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x)
      (D.toOpens : Set E2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ 1 (fun x : E2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x)
      (D.toOpens : Set E2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hg0 : ContDiffOn ℝ 1 (fun x : E2 ↦ D.g (x 0)) (D.toOpens : Set E2) :=
    D.g_contDiff.comp hp0 fun x hx ↦ by
      rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hx
      exact ⟨hx.1.le, hx.2.1.le⟩
  have hvec : cwPhi D = fun z : E2 ↦
      (z 0 / D.ℓ) • EuclideanSpace.single 0 1 +
        ((z 1 - D.g (z 0)) / D.d) • EuclideanSpace.single 1 1 := by
    ext z i; fin_cases i <;> simp [cwPhi]
  rw [hvec]
  exact ((hp0.div_const D.ℓ).smul contDiffOn_const).add
    (((hp1.sub hg0).div_const D.d).smul contDiffOn_const)

/-- `C¹` regularity of `cwPsi D` on `unitSquareOpen`. -/
theorem cwPsi_contDiffOn (D : ConstantWidthDomain) :
    ContDiffOn ℝ 1 (cwPsi D) (unitSquareOpen : Set E2) := by
  have hp0 : ContDiffOn ℝ 1 (fun y : E2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y)
      (unitSquareOpen : Set E2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ 1 (fun y : E2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y)
      (unitSquareOpen : Set E2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hg0 : ContDiffOn ℝ 1 (fun y : E2 ↦ D.g (D.ℓ * y 0)) (unitSquareOpen : Set E2) :=
    D.g_contDiff.comp (contDiffOn_const.mul hp0) fun y hy ↦ by
      rw [squareOpen_def] at hy
      exact ⟨mul_nonneg D.ℓ_pos.le hy.1.le, by nlinarith [D.ℓ_pos, hy.2.1]⟩
  have hvec : cwPsi D = fun z : E2 ↦
      (D.ℓ * z 0) • EuclideanSpace.single 0 1 +
        (D.g (D.ℓ * z 0) + D.d * z 1) • EuclideanSpace.single 1 1 := by
    ext z i; fin_cases i <;> simp [cwPsi]
  rw [hvec]
  exact ((contDiffOn_const.mul hp0).smul contDiffOn_const).add
    ((hg0.add (contDiffOn_const.mul hp1)).smul contDiffOn_const)

/-- `cwPhi D` maps `D.toOpens` into `unitSquareOpen`. -/
theorem cwPhi_mapsTo (D : ConstantWidthDomain) :
    MapsTo (cwPhi D) (D.toOpens : Set E2) (unitSquareOpen : Set E2) := by
  intro x hx; rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hx
  rw [squareOpen_def]; have hh := D.h_eq (x 0) ⟨hx.1.le, hx.2.1.le⟩
  simp only [cwPhi, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨div_pos hx.1 D.ℓ_pos, (div_lt_one D.ℓ_pos).mpr hx.2.1,
    div_pos (sub_pos.mpr hx.2.2.1) D.d_pos, (div_lt_one D.d_pos).mpr (by linarith [hx.2.2.2])⟩

/-- `cwPsi D` maps `unitSquareOpen` into `D.toOpens`. -/
theorem cwPsi_mapsTo (D : ConstantWidthDomain) :
    MapsTo (cwPsi D) (unitSquareOpen : Set E2) (D.toOpens : Set E2) := by
  intro y hy; rw [squareOpen_def] at hy
  rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff]
  have hs0 : 0 < D.ℓ * y 0 := mul_pos D.ℓ_pos hy.1
  have hs1 : D.ℓ * y 0 < D.ℓ := by nlinarith [D.ℓ_pos, hy.2.1]
  have hh := D.h_eq (D.ℓ * y 0) ⟨hs0.le, hs1.le⟩
  simp only [cwPsi, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨hs0, hs1, by nlinarith [D.d_pos, hy.2.2.1], by rw [hh]; nlinarith [D.d_pos, hy.2.2.2]⟩

/-- Left inverse `cwPsi D (cwPhi D x) = x` on `D.toOpens`. -/
theorem cwPhi_leftInvOn (D : ConstantWidthDomain) :
    LeftInvOn (cwPsi D) (cwPhi D) (D.toOpens : Set E2) := fun _ _ ↦ by
  ext i; fin_cases i <;>
    simp [cwPhi, cwPsi, mul_div_cancel₀ _ D.ℓ_pos.ne', mul_div_cancel₀ _ D.d_pos.ne']

/-- Right inverse `cwPhi D (cwPsi D y) = y` on `unitSquareOpen`. -/
theorem cwPhi_rightInvOn (D : ConstantWidthDomain) :
    RightInvOn (cwPsi D) (cwPhi D) (unitSquareOpen : Set E2) := fun _ _ ↦ by
  ext i; fin_cases i <;>
    simp [cwPhi, cwPsi, mul_div_cancel_left₀ _ D.ℓ_pos.ne', mul_div_cancel_left₀ _ D.d_pos.ne']

/-- Uniform first-derivative and Jacobian determinant bounds for `cwPhi D` and `cwPsi D`. -/
theorem cwPhi_bounds (D : ConstantWidthDomain) :
    ∃ L₁ L₂ c₀ : ℝ, 0 < c₀ ∧
      (∀ x ∈ (D.toOpens : Set E2), ‖fderiv ℝ (cwPhi D) x‖ ≤ L₁) ∧
      (∀ y ∈ (unitSquareOpen : Set E2), ‖fderiv ℝ (cwPsi D) y‖ ≤ L₂) ∧
      (∀ x ∈ (D.toOpens : Set E2), c₀ ≤ |(fderiv ℝ (cwPhi D) x).det|) := by
  obtain ⟨Mg', hMg'⟩ := isCompact_Icc.bddAbove_image
    ((D.g_contDiff.continuousOn_derivWithin (uniqueDiffOn_Icc D.ℓ_pos) le_rfl).norm)
  have hder_le : ∀ s ∈ Ioo 0 D.ℓ, |deriv D.g s| ≤ |Mg'| := fun s hs ↦ by
    have h1 := hMg' ⟨s, Ioo_subset_Icc_self hs, rfl⟩; dsimp only at h1
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), Real.norm_eq_abs] at h1
    exact h1.trans (le_abs_self _)
  refine ⟨D.ℓ⁻¹ + |Mg'| / D.d + D.d⁻¹, D.ℓ + |Mg'| * D.ℓ + D.d, (D.ℓ * D.d)⁻¹,
    inv_pos.mpr (mul_pos D.ℓ_pos D.d_pos), fun x hx ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [(cwPhi_fderiv D hx).fderiv]
    rw [GraphSlabDomain.coe_toOpens, GraphSlabDomain.mem_set_iff] at hx
    refine (norm_lowerTri2_le _ _ _).trans ?_
    rw [abs_of_pos (inv_pos.mpr D.ℓ_pos), abs_of_pos (inv_pos.mpr D.d_pos), abs_div,
      abs_of_pos D.d_pos, abs_neg]
    linarith [div_le_div_of_nonneg_right (hder_le (x 0) ⟨hx.1, hx.2.1⟩) D.d_pos.le]
  · rw [(cwPsi_fderiv D hy).fderiv]; rw [squareOpen_def] at hy
    refine (norm_lowerTri2_le _ _ _).trans ?_
    rw [abs_of_pos D.ℓ_pos, abs_of_pos D.d_pos, abs_mul, abs_of_pos D.ℓ_pos]
    linarith [mul_le_mul_of_nonneg_right
      (hder_le (D.ℓ * y 0) ⟨mul_pos D.ℓ_pos hy.1, by nlinarith [D.ℓ_pos, hy.2.1]⟩)
      D.ℓ_pos.le]
  · rw [(cwPhi_fderiv D hx).fderiv, det_lowerTri2, ← mul_inv,
      abs_of_pos (inv_pos.mpr (mul_pos D.ℓ_pos D.d_pos))]

/-- Constant pullback Jacobian weight `pullbackWeight (cwPhi D) (cwPsi D) y = (ℓ d)⁻¹` on `Q`. -/
theorem cwPullbackWeight_eq (D : ConstantWidthDomain) {y : E2}
    (hy : y ∈ (unitSquareOpen : Set E2)) :
    pullbackWeight (cwPhi D) (cwPsi D) y = (D.ℓ * D.d)⁻¹ := by
  rw [pullbackWeight_apply, (cwPhi_fderiv D (cwPsi_mapsTo D hy)).fderiv, det_lowerTri2, ← mul_inv,
    abs_of_pos (inv_pos.mpr (mul_pos D.ℓ_pos D.d_pos))]

/-- Pullback diffusion matrix formula for `cwPhi D` on `Q`. -/
theorem cwPullbackMatrix_eq (D : ConstantWidthDomain) {y : E2}
    (hy : y ∈ (unitSquareOpen : Set E2)) :
    pullbackMatrix (cwPhi D) (cwPsi D) y =
      !![D.d / D.ℓ, -deriv D.g (D.ℓ * y 0);
         -deriv D.g (D.ℓ * y 0), (D.ℓ / D.d) * (1 + deriv D.g (D.ℓ * y 0) ^ 2)] := by
  rw [pullbackMatrix_apply, (cwPhi_fderiv D (cwPsi_mapsTo D hy)).fderiv, det_lowerTri2, ← mul_inv,
    abs_of_pos (inv_pos.mpr (mul_pos D.ℓ_pos D.d_pos)), inv_inv]
  have hM : ∀ (b : ℝ) (i j : Fin 2),
      LinearMap.toMatrix'
          ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj (lowerTri2 D.ℓ⁻¹ b D.d⁻¹).toLinearMap) i j =
        ((lowerTri2 D.ℓ⁻¹ b D.d⁻¹) (EuclideanSpace.single j 1)).ofLp i := fun b i j ↦ by
    have h := congrFun (Matrix.toLin'_apply
      (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
        (lowerTri2 D.ℓ⁻¹ b D.d⁻¹).toLinearMap))
      (Pi.single j (1 : ℝ))) i
    rw [Matrix.toLin'_toMatrix'] at h
    have hmv : (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
        (lowerTri2 D.ℓ⁻¹ b D.d⁻¹).toLinearMap) *ᵥ
        Pi.single j (1 : ℝ)) i =
      LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).conj
        (lowerTri2 D.ℓ⁻¹ b D.d⁻¹).toLinearMap) i j := by
      fin_cases j <;> simp [Matrix.mulVec, dotProduct]
    exact hmv.symm.trans h.symm
  have hℓ : D.ℓ ≠ 0 := D.ℓ_pos.ne'
  have hd : D.d ≠ 0 := D.d_pos.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_apply,
      cwPsi, smul_eq_mul] <;>
    simp_rw [hM] <;>
    simp only [lowerTri2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.single_apply, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    field_simp [hℓ, hd] <;> ring

/-- Interior equality `derivWithin D.g (Icc 0 D.ℓ) (D.ℓ * s) = deriv D.g (D.ℓ * s)` on `(0, 1)`. -/
theorem derivWithin_g_eq_deriv_of_mem_Ioo (D : ConstantWidthDomain) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    derivWithin D.g (Icc 0 D.ℓ) (D.ℓ * s) = deriv D.g (D.ℓ * s) :=
  derivWithin_of_mem_nhds (Icc_mem_nhds (mul_pos D.ℓ_pos hs.1) (by nlinarith [D.ℓ_pos, hs.2]))

/-- Continuity of the scaled `derivWithin` of `D.g` on `[0, 1]`. -/
theorem continuousOn_derivWithin_g_scaled (D : ConstantWidthDomain) :
    ContinuousOn (fun s : ℝ ↦ derivWithin D.g (Icc 0 D.ℓ) (D.ℓ * s)) (Icc 0 1) :=
  (D.g_contDiff.continuousOn_derivWithin (uniqueDiffOn_Icc D.ℓ_pos) le_rfl).comp
    (continuous_const.mul continuous_id).continuousOn fun s hs ↦
      ⟨mul_nonneg D.ℓ_pos.le hs.1, by nlinarith [D.ℓ_pos, hs.2]⟩

private theorem integral_const_01 (c : ℝ) : (∫ _ in (0 : ℝ)..1, c) = c := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]

/-- Orthogonality of `cosTrial α β` against constants in the constant-width weighted `L²` space. -/
theorem cwCosTrial_ortho_const (D : ConstantWidthDomain) (α β : ℝ) :
    ∫ y in (unitSquareOpen : Set E2),
      (pullbackWeight (cwPhi D) (cwPsi D) y)⁻¹ * W1p.value (cosTrial α β) y = 0 := by
  have hval :
      (fun y : E2 ↦ (pullbackWeight (cwPhi D) (cwPsi D) y)⁻¹ * W1p.value (cosTrial α β) y) =ᵐ[
        volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ (D.ℓ * D.d * α) * (Real.cos (Real.pi * y 0) * (1 : ℝ)) +
        (D.ℓ * D.d * β) * ((1 : ℝ) * Real.cos (Real.pi * y 1)) := by
    filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet,
      value_cosTrial_ae α β] with y hy hvaly
    rw [cwPullbackWeight_eq D hy, inv_inv, hvaly]; ring
  have hcomb := integral_unitSquareOpen_comb2 (c₁ := D.ℓ * D.d * α) (c₂ := D.ℓ * D.d * β)
    (f₁ := fun s ↦ Real.cos (Real.pi * s)) (g₁ := fun _ ↦ (1 : ℝ))
    (f₂ := fun _ ↦ (1 : ℝ)) (g₂ := fun t ↦ Real.cos (Real.pi * t))
    (by fun_prop) continuousOn_const continuousOn_const (by fun_prop)
  rw [integral_congr_ae hval, hcomb, integral_cos_pi, integral_const_01]
  ring

/-- Weighted `L²` inner product of `cosTrial α₁ β₁` and `cosTrial α₂ β₂` for `cwPhi D`. -/
theorem cwCosTrial_weightedL2 (D : ConstantWidthDomain)
    (hf : IsUniformlyBoundedPosWeight unitSquareOpen (pullbackWeight (cwPhi D) (cwPsi D)))
    (α₁ β₁ α₂ β₂ : ℝ) :
    weightedL2Bilin unitSquareOpen (pullbackWeight (cwPhi D) (cwPsi D)) hf
      (cosTrial α₁ β₁) (cosTrial α₂ β₂) =
      (D.ℓ * D.d / 2) * (α₁ * α₂ + β₁ * β₂) := by
  rw [weightedL2Bilin_apply]
  have hval : (fun y : E2 ↦ (pullbackWeight (cwPhi D) (cwPsi D) y)⁻¹ *
      (W1p.value (cosTrial α₁ β₁) y * W1p.value (cosTrial α₂ β₂) y)) =ᵐ[
      volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ ((D.ℓ * D.d * α₁ * α₂) * (Real.cos (Real.pi * y 0) ^ 2 * (1 : ℝ)) +
        (D.ℓ * D.d * (α₁ * β₂ + α₂ * β₁)) *
          (Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1))) +
        (D.ℓ * D.d * β₁ * β₂) * ((1 : ℝ) * Real.cos (Real.pi * y 1) ^ 2) := by
    filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet,
      value_cosTrial_ae α₁ β₁, value_cosTrial_ae α₂ β₂] with y hy h1 h2
    rw [cwPullbackWeight_eq D hy, inv_inv, h1, h2]; ring
  have hcomb := integral_unitSquareOpen_comb3
    (c₁ := D.ℓ * D.d * α₁ * α₂) (c₂ := D.ℓ * D.d * (α₁ * β₂ + α₂ * β₁))
    (c₃ := D.ℓ * D.d * β₁ * β₂)
    (f₁ := fun s ↦ Real.cos (Real.pi * s) ^ 2) (g₁ := fun _ ↦ (1 : ℝ))
    (f₂ := fun s ↦ Real.cos (Real.pi * s)) (g₂ := fun t ↦ Real.cos (Real.pi * t))
    (f₃ := fun _ ↦ (1 : ℝ)) (g₃ := fun t ↦ Real.cos (Real.pi * t) ^ 2)
    (by fun_prop) continuousOn_const (by fun_prop) (by fun_prop) continuousOn_const (by fun_prop)
  rw [integral_congr_ae hval, hcomb, integral_cos_pi_sq, integral_cos_pi, integral_const_01]
  ring

/-- Non-vanishing of `cosTrial α β` whenever `α² + β² ≠ 0`. -/
theorem cwCosTrial_ne_zero {α β : ℝ} (hne : α ^ 2 + β ^ 2 ≠ 0) : cosTrial α β ≠ 0 := by
  intro h0
  have hval : W1p.value (cosTrial α β) =ᵐ[volume.restrict (unitSquareOpen : Set E2)] 0 := by
    rw [h0, ← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _
  have hint : (∫ y in (unitSquareOpen : Set E2),
      W1p.value (cosTrial α β) y * W1p.value (cosTrial α β) y) = 0 :=
    integral_eq_zero_of_ae (hval.mono fun y hy ↦ by simp [hy])
  have hval2 : (fun y : E2 ↦ W1p.value (cosTrial α β) y * W1p.value (cosTrial α β) y) =ᵐ[
      volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ (α ^ 2 * (Real.cos (Real.pi * y 0) ^ 2 * (1 : ℝ)) +
        (2 * α * β) * (Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1))) +
        β ^ 2 * ((1 : ℝ) * Real.cos (Real.pi * y 1) ^ 2) := by
    filter_upwards [value_cosTrial_ae α β] with y hy
    rw [hy]; ring
  have hcomb := integral_unitSquareOpen_comb3
    (c₁ := α ^ 2) (c₂ := 2 * α * β) (c₃ := β ^ 2)
    (f₁ := fun s ↦ Real.cos (Real.pi * s) ^ 2) (g₁ := fun _ ↦ (1 : ℝ))
    (f₂ := fun s ↦ Real.cos (Real.pi * s)) (g₂ := fun t ↦ Real.cos (Real.pi * t))
    (f₃ := fun _ ↦ (1 : ℝ)) (g₃ := fun t ↦ Real.cos (Real.pi * t) ^ 2)
    (by fun_prop) continuousOn_const (by fun_prop) (by fun_prop) continuousOn_const (by fun_prop)
  rw [integral_congr_ae hval2, hcomb, integral_cos_pi_sq, integral_cos_pi,
    integral_const_01] at hint
  exact hne (by linarith)

/-- Weighted Dirichlet form evaluation on `cosTrial α₁ β₁` and `cosTrial α₂ β₂` for `cwPhi D`. -/
theorem cwCosTrial_weightedDirichlet (D : ConstantWidthDomain)
    (hA : IsUniformlyEllipticMatrix unitSquareOpen (pullbackMatrix (cwPhi D) (cwPsi D)))
    (α₁ β₁ α₂ β₂ : ℝ) :
    weightedDirichletBilin unitSquareOpen (pullbackMatrix (cwPhi D) (cwPsi D)) hA
      (cosTrial α₁ β₁) (cosTrial α₂ β₂) =
      (Real.pi ^ 2 / 2) *
        ((D.d / D.ℓ) * α₁ * α₂ +
          (-(4 / (Real.pi * D.ℓ)) *
            ∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ)) *
            (α₁ * β₂ + α₂ * β₁) +
          ((1 / D.d) * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2)) * β₁ * β₂) := by
  rw [weightedDirichletBilin_apply]
  have hℓ : D.ℓ ≠ 0 := D.ℓ_pos.ne'
  have hd : D.d ≠ 0 := D.d_pos.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let dg : ℝ → ℝ := fun s ↦ derivWithin D.g (Icc 0 D.ℓ) (D.ℓ * s)
  have hdg_cont : ContinuousOn dg (Icc 0 1) := continuousOn_derivWithin_g_scaled D
  have hae : (fun y : E2 ↦ ⟪WithLp.toLp 2 (pullbackMatrix (cwPhi D) (cwPsi D) y *ᵥ
        (W1p.gradient (cosTrial α₁ β₁) y).ofLp), W1p.gradient (cosTrial α₂ β₂) y⟫_ℝ) =ᵐ[
      volume.restrict (unitSquareOpen : Set E2)]
      fun y ↦ ((Real.pi ^ 2 * (D.d / D.ℓ) * α₁ * α₂) * (Real.sin (Real.pi * y 0) ^ 2 * (1 : ℝ)) +
        (-Real.pi ^ 2 * (α₁ * β₂ + α₂ * β₁)) *
          ((dg (y 0) * Real.sin (Real.pi * y 0)) * Real.sin (Real.pi * y 1))) +
        (Real.pi ^ 2 * (D.ℓ / D.d) * β₁ * β₂) *
          ((1 + dg (y 0) ^ 2) * Real.sin (Real.pi * y 1) ^ 2) := by
    filter_upwards [ae_restrict_mem unitSquareOpen.isOpen.measurableSet,
      gradient_cosTrial_ae α₁ β₁, gradient_cosTrial_ae α₂ β₂] with y hy hg1 hg2
    have hy0 : y 0 ∈ Ioo (0 : ℝ) 1 := by rw [squareOpen_def] at hy; exact ⟨hy.1, hy.2.1⟩
    change ⟪WithLp.toLp 2 (pullbackMatrix (cwPhi D) (cwPsi D) y *ᵥ
        (W1p.gradient (cosTrial α₁ β₁) y).ofLp), W1p.gradient (cosTrial α₂ β₂) y⟫_ℝ = _
    rw [cwPullbackMatrix_eq D hy, hg1, hg2]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, dg,
      derivWithin_g_eq_deriv_of_mem_Ioo D hy0]
    ring
  have hcomb := integral_unitSquareOpen_comb3
    (c₁ := Real.pi ^ 2 * (D.d / D.ℓ) * α₁ * α₂)
    (c₂ := -Real.pi ^ 2 * (α₁ * β₂ + α₂ * β₁))
    (c₃ := Real.pi ^ 2 * (D.ℓ / D.d) * β₁ * β₂)
    (f₁ := fun s ↦ Real.sin (Real.pi * s) ^ 2) (g₁ := fun _ ↦ (1 : ℝ))
    (f₂ := fun s ↦ dg s * Real.sin (Real.pi * s)) (g₂ := fun t ↦ Real.sin (Real.pi * t))
    (f₃ := fun s ↦ 1 + dg s ^ 2) (g₃ := fun t ↦ Real.sin (Real.pi * t) ^ 2)
    (by fun_prop) continuousOn_const (hdg_cont.mul (by fun_prop)) (by fun_prop)
    (continuousOn_const.add (hdg_cont.pow 2)) (by fun_prop)
  rw [integral_congr_ae hae, hcomb, integral_sin_pi_sq, integral_sin_pi, integral_const_01]
  have heq1 : (∫ s in (0 : ℝ)..1, dg s * Real.sin (Real.pi * s)) =
      D.ℓ⁻¹ * ∫ x in (0 : ℝ)..D.ℓ, deriv D.g x * Real.sin (Real.pi * x / D.ℓ) := by
    have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 →
        dg s * Real.sin (Real.pi * s) =
          deriv D.g (D.ℓ * s) * Real.sin (Real.pi * (D.ℓ * s) / D.ℓ) := by
      rw [uIoc_of_le zero_le_one]; filter_upwards [volume.ae_ne 1] with s hs1 hs
      dsimp only [dg]
      rw [derivWithin_g_eq_deriv_of_mem_Ioo D ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩,
        mul_comm D.ℓ s, ← mul_assoc Real.pi s D.ℓ, mul_div_cancel_right₀ (Real.pi * s) hℓ]
    rw [intervalIntegral.integral_congr_ae hae1,
      intervalIntegral.integral_comp_mul_left (fun x ↦ deriv D.g x * Real.sin (Real.pi * x / D.ℓ))
        hℓ, mul_zero, mul_one, smul_eq_mul]
  have heq2 : (∫ s in (0 : ℝ)..1, (1 + dg s ^ 2)) =
      D.ℓ⁻¹ * ∫ x in (0 : ℝ)..D.ℓ, (1 + deriv D.g x ^ 2) := by
    have hae2 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 →
        1 + dg s ^ 2 = 1 + deriv D.g (D.ℓ * s) ^ 2 := by
      rw [uIoc_of_le zero_le_one]; filter_upwards [volume.ae_ne 1] with s hs1 hs
      dsimp only [dg]; rw [derivWithin_g_eq_deriv_of_mem_Ioo D ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩]
    rw [intervalIntegral.integral_congr_ae hae2,
      intervalIntegral.integral_comp_mul_left (fun x ↦ 1 + deriv D.g x ^ 2) hℓ,
      mul_zero, mul_one, smul_eq_mul]
  rw [heq1, heq2]; field_simp [hℓ, hd, hpi]; ring

end StraighteningPullback

end Papers.arxiv_2305_11799
