module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05792.Setup
public import Papers.arxiv_2310_05792.AuxiliaryLemmas
public import Papers.arxiv_2310_05792.InnerEpoch
public import Papers.arxiv_2310_05792.Algorithm

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2310_05792.ProbTVBounds
import Papers.arxiv_2310_05792.RateBounds

/-!
# Polynomial Schedules, Constants, and Bounds for `I₁` and `I₂`

This module formalizes the polynomial step-size and perturbation-radius schedules, explicit rate
constants, the drift bound `termI1_le` (Lemma C.1), and the general and Lipschitz-loss / `λ = 0`
bias bounds `termI2_le_of_lipschitzLoss` and `termI2_le_of_lam_zero` (Lemma C.2) from Haitong
Liu, Qiang Li, and Hoi-To Wai, *Two-timescale Derivative Free Optimization for Performative
Prediction with Markovian Data* (`arXiv:2310.05792v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Performative Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Step-Size Schedules, Rate Constants, and Summation Helpers -/

section SchedulesAndConstants

/-- Polynomial decaying step-size or query-radius schedule `s₀ * (1 + k) ^ (-exp)`. -/
def powerStepSize (s₀ exp : ℝ) (k : ℕ) : ℝ :=
  s₀ * (1 + (k : ℝ)) ^ (-exp)

/-- Definitional unfolding of `powerStepSize`. -/
theorem powerStepSize_def :
    powerStepSize = fun s₀ exp (k : ℕ) ↦ s₀ * (1 + (k : ℝ)) ^ (-exp) := by rfl

/-- Evaluation of `powerStepSize` at `(s₀, exp, k)`. -/
theorem powerStepSize_apply (s₀ exp : ℝ) (k : ℕ) :
    powerStepSize s₀ exp k = s₀ * (1 + (k : ℝ)) ^ (-exp) := by rfl

/-- Positivity of `powerStepSize s₀ exp k` when `0 < s₀`. -/
theorem powerStepSize_pos {s₀ : ℝ} (hs₀ : 0 < s₀) (exp : ℝ) (k : ℕ) :
    0 < powerStepSize s₀ exp k := by
  rw [powerStepSize_apply]
  exact mul_pos hs₀ (Real.rpow_pos_of_pos (by positivity) (-exp))

/-- Nonnegativity of `powerStepSize s₀ exp k` when `0 ≤ s₀`. -/
theorem powerStepSize_nonneg {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (exp : ℝ) (k : ℕ) :
    0 ≤ powerStepSize s₀ exp k := by
  rw [powerStepSize_apply]
  exact mul_nonneg hs₀ (Real.rpow_nonneg (by positivity) (-exp))

/-- Monotone decay (`Antitone`) of `powerStepSize s₀ exp` when `0 ≤ s₀` and `0 ≤ exp`. -/
theorem powerStepSize_antitone {s₀ exp : ℝ} (hs₀ : 0 ≤ s₀) (hexp : 0 ≤ exp) :
    Antitone (powerStepSize s₀ exp) := by
  intro k₁ k₂ hk
  rw [powerStepSize_apply, powerStepSize_apply]
  refine mul_le_mul_of_nonneg_left ?_ hs₀
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.mpr hexp)
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  linarith

/-- Rate constant `c₁ = 2 * G / η₀` in the telescoping objective bound for `I₁(t)`. -/
def constC1 (G η₀ : ℝ) : ℝ :=
  2 * G / η₀

/-- Definitional unfolding of `constC1`. -/
theorem constC1_def : constC1 = fun G η₀ ↦ 2 * G / η₀ := by rfl

/-- Evaluation of `constC1` at `(G, η₀)`. -/
theorem constC1_apply (G η₀ : ℝ) : constC1 G η₀ = 2 * G / η₀ := by rfl

/-- Decoupled performative risk Lipschitz prefactor `c₈ = 2 * (√(L * G) + G * L₁)` under
total-variation distribution sensitivity. -/
def constC8 (L G L₁ : ℝ) : ℝ :=
  2 * (Real.sqrt (L * G) + G * L₁)

/-- Definitional unfolding of `constC8`. -/
theorem constC8_def : constC8 = fun L G L₁ ↦ 2 * (Real.sqrt (L * G) + G * L₁) := by rfl

/-- Evaluation of `constC8` at `(L, G, L₁)`. -/
theorem constC8_apply (L G L₁ : ℝ) :
    constC8 L G L₁ = 2 * (Real.sqrt (L * G) + G * L₁) := by rfl

/-- Decoupled performative risk Lipschitz prefactor `L₀ * L₁ + 2 * √(L * G)` under
`1`-Wasserstein distribution sensitivity. -/
def constC8Wass (L G L₀ L₁ : ℝ) : ℝ :=
  L₀ * L₁ + 2 * Real.sqrt (L * G)

/-- Definitional unfolding of `constC8Wass`. -/
theorem constC8Wass_def :
    constC8Wass = fun L G L₀ L₁ ↦ L₀ * L₁ + 2 * Real.sqrt (L * G) := by rfl

/-- Evaluation of `constC8Wass` at `(L, G, L₀, L₁)`. -/
theorem constC8Wass_apply (L G L₀ L₁ : ℝ) :
    constC8Wass L G L₀ L₁ = L₀ * L₁ + 2 * Real.sqrt (L * G) := by rfl

/-- Rate constant `c₂` in the conditional bias bound for `I₂(t)` under total-variation
distribution sensitivity. -/
def constC2 (L G L₁ L₂ η₀ δ₀ α β : ℝ) : ℝ :=
  (η₀ / δ₀ ^ 2) *
    (6 * (L₁ * G ^ 2 + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ)) /
      Real.sqrt (1 - 2 * α + 4 * β))

/-- Definitional unfolding of `constC2`. -/
theorem constC2_def :
    constC2 = fun L G L₁ L₂ η₀ δ₀ α β ↦
      (η₀ / δ₀ ^ 2) *
        (6 * (L₁ * G ^ 2 + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ)) /
          Real.sqrt (1 - 2 * α + 4 * β)) := by rfl

/-- Evaluation of `constC2` at `(L, G, L₁, L₂, η₀, δ₀, α, β)`. -/
theorem constC2_apply (L G L₁ L₂ η₀ δ₀ α β : ℝ) :
    constC2 L G L₁ L₂ η₀ δ₀ α β =
      (η₀ / δ₀ ^ 2) *
        (6 * (L₁ * G ^ 2 + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ)) /
          Real.sqrt (1 - 2 * α + 4 * β)) := by rfl

/-- Rate constant `c_{2,Lip}` in the conditional bias bound for `I₂(t)` under parameterwise
`L₀`-Lipschitz loss. -/
def constC2Lip (L₀ G L₂ η₀ δ₀ α β : ℝ) : ℝ :=
  (η₀ / δ₀ ^ 2) *
    (6 * (L₀ * G + L₂ * G ^ 2) / Real.sqrt (1 - 2 * α + 4 * β))

/-- Definitional unfolding of `constC2Lip`. -/
theorem constC2Lip_def :
    constC2Lip = fun L₀ G L₂ η₀ δ₀ α β ↦
      (η₀ / δ₀ ^ 2) *
        (6 * (L₀ * G + L₂ * G ^ 2) / Real.sqrt (1 - 2 * α + 4 * β)) := by rfl

/-- Evaluation of `constC2Lip` at `(L₀, G, L₂, η₀, δ₀, α, β)`. -/
theorem constC2Lip_apply (L₀ G L₂ η₀ δ₀ α β : ℝ) :
    constC2Lip L₀ G L₂ η₀ δ₀ α β =
      (η₀ / δ₀ ^ 2) *
        (6 * (L₀ * G + L₂ * G ^ 2) / Real.sqrt (1 - 2 * α + 4 * β)) := by rfl

/-- Rate constant `c_{2,Wass}` in the conditional bias bound for `I₂(t)` under `1`-Wasserstein
distribution sensitivity. -/
def constC2Wass (L G L₀ L₁ L₂ η₀ δ₀ α β : ℝ) : ℝ :=
  (η₀ / δ₀ ^ 2) *
    (6 * (L₀ * L₁ * G + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ)) /
      Real.sqrt (1 - 2 * α + 4 * β))

/-- Definitional unfolding of `constC2Wass`. -/
theorem constC2Wass_def :
    constC2Wass = fun L G L₀ L₁ L₂ η₀ δ₀ α β ↦
      (η₀ / δ₀ ^ 2) *
        (6 * (L₀ * L₁ * G + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ)) /
          Real.sqrt (1 - 2 * α + 4 * β)) := by rfl

/-- Evaluation of `constC2Wass` at `(L, G, L₀, L₁, L₂, η₀, δ₀, α, β)`. -/
theorem constC2Wass_apply (L G L₀ L₁ L₂ η₀ δ₀ α β : ℝ) :
    constC2Wass L G L₀ L₁ L₂ η₀ δ₀ α β =
      (η₀ / δ₀ ^ 2) *
        (6 * (L₀ * L₁ * G + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ)) /
          Real.sqrt (1 - 2 * α + 4 * β)) := by rfl

/-- Rate constant `c₃ = (2 / √(1 - 2 * β)) * max (L * δ₀) (G * √(1 - β))` in the smoothing-and-
truncation bias bound for `I₃(t)`. -/
def constC3 (L G δ₀ β : ℝ) : ℝ :=
  (2 / Real.sqrt (1 - 2 * β)) * max (L * δ₀) (G * Real.sqrt (1 - β))

/-- Definitional unfolding of `constC3`. -/
theorem constC3_def :
    constC3 = fun L G δ₀ β ↦
      (2 / Real.sqrt (1 - 2 * β)) * max (L * δ₀) (G * Real.sqrt (1 - β)) := by rfl

/-- Evaluation of `constC3` at `(L, G, δ₀, β)`. -/
theorem constC3_apply (L G δ₀ β : ℝ) :
    constC3 L G δ₀ β =
      (2 / Real.sqrt (1 - 2 * β)) * max (L * δ₀) (G * Real.sqrt (1 - β)) := by rfl

/-- Rate constant `c₄ = (η₀ / δ₀ ^ 2) * (L * G ^ 2 / (2 * β - α + 1))` in the quadratic penalty
bound for `I₄(t)`. -/
def constC4 (L G η₀ δ₀ α β : ℝ) : ℝ :=
  (η₀ / δ₀ ^ 2) * (L * G ^ 2 / (2 * β - α + 1))

/-- Definitional unfolding of `constC4`. -/
theorem constC4_def :
    constC4 = fun L G η₀ δ₀ α β ↦ (η₀ / δ₀ ^ 2) * (L * G ^ 2 / (2 * β - α + 1)) := by rfl

/-- Evaluation of `constC4` at `(L, G, η₀, δ₀, α, β)`. -/
theorem constC4_apply (L G η₀ δ₀ α β : ℝ) :
    constC4 L G η₀ δ₀ α β = (η₀ / δ₀ ^ 2) * (L * G ^ 2 / (2 * β - α + 1)) := by rfl

/-- Positivity of `constC1 G η₀` when `0 < G` and `0 < η₀`. -/
theorem constC1_pos {G η₀ : ℝ} (hG : 0 < G) (hη₀ : 0 < η₀) : 0 < constC1 G η₀ := by
  rw [constC1_apply]; positivity

/-- Positivity of `constC2` under positive smoothness and loss bounds. -/
theorem constC2_pos {L G L₁ L₂ η₀ δ₀ α β : ℝ} (hL : 0 < L) (hG : 0 < G)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hαβ : 2 * α - 4 * β < 1) : 0 < constC2 L G L₁ L₂ η₀ δ₀ α β := by
  have hden : 0 < 1 - 2 * α + 4 * β := by linarith
  have hnum : 0 < L₁ * G ^ 2 + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ) :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hL₁ (sq_nonneg G))
      (mul_nonneg hL₂ (sq_nonneg G))) (mul_pos (Real.sqrt_pos.mpr hL)
      (Real.rpow_pos_of_pos hG _))
  rw [constC2_apply]
  positivity

/-- Positivity of `constC2Lip` under positive Lipschitz and loss bounds. -/
theorem constC2Lip_pos {L₀ G L₂ η₀ δ₀ α β : ℝ} (hL₀ : 0 < L₀) (hG : 0 < G)
    (hL₂ : 0 ≤ L₂) (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀) (hαβ : 2 * α - 4 * β < 1) :
    0 < constC2Lip L₀ G L₂ η₀ δ₀ α β := by
  have hden : 0 < 1 - 2 * α + 4 * β := by linarith
  have hnum : 0 < L₀ * G + L₂ * G ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos hL₀ hG) (mul_nonneg hL₂ (sq_nonneg G))
  rw [constC2Lip_apply]
  positivity

/-- Positivity of `constC2Wass` under positive smoothness and loss bounds. -/
theorem constC2Wass_pos {L G L₀ L₁ L₂ η₀ δ₀ α β : ℝ} (hL : 0 < L) (hG : 0 < G)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hαβ : 2 * α - 4 * β < 1) : 0 < constC2Wass L G L₀ L₁ L₂ η₀ δ₀ α β := by
  have hden : 0 < 1 - 2 * α + 4 * β := by linarith
  have hnum : 0 < L₀ * L₁ * G + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ) :=
    add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (mul_nonneg hL₀ hL₁) hG.le) (mul_nonneg hL₂ (sq_nonneg G)))
      (mul_pos (Real.sqrt_pos.mpr hL) (Real.rpow_pos_of_pos hG _))
  rw [constC2Wass_apply]
  positivity

/-- Positivity of `constC3` when `0 < L`, `0 < δ₀`, and `β < 1 / 2`. -/
theorem constC3_pos {L G δ₀ β : ℝ} (hL : 0 < L) (hδ₀ : 0 < δ₀) (hβ : β < 1 / 2) :
    0 < constC3 L G δ₀ β := by
  have hden : 0 < 1 - 2 * β := by linarith
  have hmax : 0 < max (L * δ₀) (G * Real.sqrt (1 - β)) :=
    lt_of_lt_of_le (mul_pos hL hδ₀) (le_max_left _ _)
  rw [constC3_apply]
  positivity

/-- Positivity of `constC4` when `0 < L`, `0 < G`, `0 < η₀`, `0 < δ₀`, and `-1 < 2 * β - α`. -/
theorem constC4_pos {L G η₀ δ₀ α β : ℝ} (hL : 0 < L) (hG : 0 < G) (hη₀ : 0 < η₀)
    (hδ₀ : 0 < δ₀) (hαβ : -1 < 2 * β - α) : 0 < constC4 L G η₀ δ₀ α β := by
  have hden : 0 < 2 * β - α + 1 := by linarith
  rw [constC4_apply]
  positivity

end SchedulesAndConstants

section CommonHelpers

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Nonnegativity of `gradNormSqSum` for any measure `P`. -/
theorem gradNormSqSum_nonneg (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    0 ≤ gradNormSqSum P ℓ D δ η lam τ t := by
  rw [gradNormSqSum_def]
  exact Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `avgGradNormSq` for any measure `P`. -/
theorem avgGradNormSq_nonneg (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    0 ≤ avgGradNormSq P ℓ D δ η lam τ t := by
  rw [avgGradNormSq_def]
  exact mul_nonneg (by positivity) (gradNormSqSum_nonneg P ℓ D δ η lam τ t)

/-- Expressing `√(gradNormSqSum)` as `(1 + t) ^ (1 / 2) * √(avgGradNormSq)`. -/
theorem sqrt_gradNormSqSum_eq (P : Measure (Π n, OuterX d Z n))
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    (δ η : ℕ → ℝ) (lam : ℝ) (τ : ℕ → ℕ) (t : ℕ) :
    Real.sqrt (gradNormSqSum P ℓ D δ η lam τ t) =
      (1 + (t : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) := by
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have havg_eq : gradNormSqSum P ℓ D δ η lam τ t =
      (1 + (t : ℝ)) * avgGradNormSq P ℓ D δ η lam τ t := by
    rw [avgGradNormSq_def]
    field_simp [ht_pos.ne']
  rw [havg_eq, Real.sqrt_mul ht_pos.le, Real.sqrt_eq_rpow]

private lemma integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f P) (hf2_int : Integrable (fun ω ↦ (f ω) ^ 2) P) :
    ∫ ω, f ω ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  set c := ∫ ω, f ω ∂P
  have hc_nonneg : 0 ≤ c := integral_nonneg hf_nonneg
  have h_lin_int : Integrable (fun ω ↦ 2 * c * f ω - c ^ 2) P :=
    (hf_int.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  have hpw : ∀ ω, 2 * c * f ω - c ^ 2 ≤ (f ω) ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (f ω - c)]
  have hmono := integral_mono h_lin_int hf2_int hpw
  rw [integral_sub (hf_int.const_mul (2 * c)) (integrable_const (c ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  have hsq : c ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by dsimp [c] at hmono ⊢; nlinarith
  exact (Real.sqrt_sq hc_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma sum_range_mul_sq_le (f g : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k * g k) ^ 2 ≤
      (∑ k ∈ Finset.range n, (f k) ^ 2) * (∑ k ∈ Finset.range n, (g k) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    set A := ∑ k ∈ Finset.range n, (f k) ^ 2
    set B := ∑ k ∈ Finset.range n, (g k) ^ 2
    set C := ∑ k ∈ Finset.range n, f k * g k
    have hA : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hB : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    rcases hA.eq_or_lt with hA0 | hA_pos
    · have hC0 : C = 0 := by nlinarith [sq_nonneg C]
      rw [← hA0, hC0]
      nlinarith [mul_nonneg hB (sq_nonneg (f n))]
    · have hcross : 0 ≤ A * (A * (g n) ^ 2 - 2 * C * f n * g n + B * (f n) ^ 2) := by
        have hid : A * (A * (g n) ^ 2 - 2 * C * f n * g n + B * (f n) ^ 2) =
            (A * g n - C * f n) ^ 2 + (A * B - C ^ 2) * (f n) ^ 2 := by ring
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr ih) (sq_nonneg _))
      have hnonneg : 0 ≤ A * (g n) ^ 2 - 2 * C * f n * g n + B * (f n) ^ 2 :=
        nonneg_of_mul_nonneg_right hcross hA_pos
      nlinarith

private lemma sum_range_mul_le_sqrt_mul_sqrt (f g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k * g k ≤
      Real.sqrt (∑ k ∈ Finset.range n, (f k) ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range n, (g k) ^ 2) := by
  have hA : 0 ≤ ∑ k ∈ Finset.range n, (f k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  calc
    ∑ k ∈ Finset.range n, f k * g k
        ≤ |∑ k ∈ Finset.range n, f k * g k| := le_abs_self _
    _ = Real.sqrt ((∑ k ∈ Finset.range n, f k * g k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ k ∈ Finset.range n, (f k) ^ 2) * (∑ k ∈ Finset.range n, (g k) ^ 2)) :=
          Real.sqrt_le_sqrt (sum_range_mul_sq_le f g n)
    _ = Real.sqrt (∑ k ∈ Finset.range n, (f k) ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range n, (g k) ^ 2) := Real.sqrt_mul hA _

private lemma sum_nat_add_one_rpow_tail_sharp_le {β : ℝ} (hβ : β < 1 / 2) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * (β - 1)) ≤
      (2 - 2 * β - (1 + (t : ℝ)) ^ (2 * β - 1)) / (1 - 2 * β) := by
  set p : ℝ := 2 * (β - 1)
  have hp_neg : p ≤ 0 := by dsimp [p]; linarith
  have hp_ne : p ≠ -1 := by dsimp [p]; linarith
  have hsum_int : ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p ≤
      1 + ∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hcont1 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ p) (Set.Icc (0 : ℝ) (t : ℝ)) :=
        ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun x hx ↦
          Or.inl (by linarith [hx.1])
      have hcont2 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ p)
          (Set.Icc (t : ℝ) ((t : ℝ) + 1)) :=
        ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun x hx ↦
          Or.inl (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) t])
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ p) MeasureTheory.volume
          (0 : ℝ) (t : ℝ) := hcont1.intervalIntegrable_of_Icc (Nat.cast_nonneg t)
      have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ p) MeasureTheory.volume
          (t : ℝ) ((t : ℝ) + 1) :=
        hcont2.intervalIntegrable_of_Icc (le_add_of_nonneg_right zero_le_one)
      have hterm : (1 + ((t + 1 : ℕ) : ℝ)) ^ p ≤ ∫ x in (t : ℝ)..((t : ℝ) + 1), (1 + x) ^ p := by
        rw [show (1 + ((t + 1 : ℕ) : ℝ)) ^ p =
          ∫ _x in (t : ℝ)..((t : ℝ) + 1), (1 + ((t + 1 : ℕ) : ℝ)) ^ p by
            simp [intervalIntegral.integral_const]]
        refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right zero_le_one)
          intervalIntegrable_const hint2 fun x hx ↦ ?_
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) t])
          (by push_cast; linarith [hx.2]) hp_neg
      have hsplit : (∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p) +
          (∫ x in (t : ℝ)..((t : ℝ) + 1), (1 + x) ^ p) =
          ∫ x in (0 : ℝ)..((t + 1 : ℕ) : ℝ), (1 + x) ^ p := by
        push_cast; exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      linarith
  have hcomp : ∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p =
      ∫ x in (1 : ℝ)..(1 + (t : ℝ)), x ^ p := by
    simpa [add_comm] using intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x ^ p) (1 : ℝ)
      (a := (0 : ℝ)) (b := (t : ℝ))
  have h0_notin : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + (t : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) t])]
    intro hmem; linarith [hmem.1]
  rw [hcomp, integral_rpow (Or.inr ⟨hp_ne, h0_notin⟩), Real.one_rpow] at hsum_int
  refine hsum_int.trans_eq ?_
  have hden : 1 - 2 * β ≠ 0 := by linarith
  have hp2 : p + 1 = 2 * β - 1 := by dsimp [p]; ring
  rw [hp2, show (2 * β - 1 : ℝ) = -(1 - 2 * β) by ring]
  field_simp [hden]
  ring

private lemma sum_nat_add_one_rpow_ge_of_nonpos {p : ℝ} (hp1 : -1 < p) (hp0 : p ≤ 0) (t : ℕ) :
    ((1 + (t + 1 : ℝ)) ^ (p + 1) - 1) / (p + 1) ≤
      ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p := by
  have hp_ne : p ≠ -1 := hp1.ne'
  have hint_le : ∫ x in (0 : ℝ)..((t + 1 : ℕ) : ℝ), (1 + x) ^ p ≤
      ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p := by
    induction t with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, Finset.range_one, Finset.sum_singleton,
        Nat.cast_zero, add_zero, Real.one_rpow]
      have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ p) (Set.Icc (0 : ℝ) (1 : ℝ)) :=
        ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun x hx ↦
          Or.inl (by linarith [hx.1])
      have hint0 : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ p) MeasureTheory.volume
          (0 : ℝ) (1 : ℝ) := hcont.intervalIntegrable_of_Icc zero_le_one
      refine (intervalIntegral.integral_mono_on zero_le_one hint0
        intervalIntegrable_const (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ ?_).trans_eq
        (by simp [intervalIntegral.integral_const])
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hx.1]) hp0
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hcont1 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ p)
          (Set.Icc (0 : ℝ) ((t + 1 : ℕ) : ℝ)) :=
        ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun x hx ↦
          Or.inl (by linarith [hx.1])
      have hcont2 : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ p)
          (Set.Icc ((t + 1 : ℕ) : ℝ) (((t + 1 : ℕ) : ℝ) + 1)) :=
        ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun x hx ↦
          Or.inl (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) (t + 1)])
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ p) MeasureTheory.volume
          (0 : ℝ) ((t + 1 : ℕ) : ℝ) := hcont1.intervalIntegrable_of_Icc (Nat.cast_nonneg (t + 1))
      have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ p) MeasureTheory.volume
          ((t + 1 : ℕ) : ℝ) (((t + 1 : ℕ) : ℝ) + 1) :=
        hcont2.intervalIntegrable_of_Icc (le_add_of_nonneg_right zero_le_one)
      have hterm : ∫ x in ((t + 1 : ℕ) : ℝ)..(((t + 1 : ℕ) : ℝ) + 1), (1 + x) ^ p ≤
          (1 + ((t + 1 : ℕ) : ℝ)) ^ p :=
        (intervalIntegral.integral_mono_on (le_add_of_nonneg_right zero_le_one)
          hint2 intervalIntegrable_const (g := fun _ ↦ (1 + ((t + 1 : ℕ) : ℝ)) ^ p) fun x hx ↦
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hx.1]) hp0).trans_eq
          (by simp [intervalIntegral.integral_const])
      have hsplit : (∫ x in (0 : ℝ)..((t + 1 : ℕ) : ℝ), (1 + x) ^ p) +
          (∫ x in ((t + 1 : ℕ) : ℝ)..(((t + 1 : ℕ) : ℝ) + 1), (1 + x) ^ p) =
          ∫ x in (0 : ℝ)..((t + 2 : ℕ) : ℝ), (1 + x) ^ p := by
        rw [show ((t + 2 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      linarith
  have hcomp : ∫ x in (0 : ℝ)..((t + 1 : ℕ) : ℝ), (1 + x) ^ p =
      ∫ x in (1 : ℝ)..(1 + ((t + 1 : ℕ) : ℝ)), x ^ p := by
    simpa [add_comm] using intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x ^ p) (1 : ℝ)
      (a := (0 : ℝ)) (b := ((t + 1 : ℕ) : ℝ))
  have h0_notin : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + ((t + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) (t + 1)])]
    intro hmem; linarith [hmem.1]
  rw [hcomp, integral_rpow (Or.inr ⟨hp_ne, h0_notin⟩), Real.one_rpow] at hint_le
  push_cast at hint_le ⊢
  exact hint_le

private lemma measurable_perfRisk_of_mixing
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hG : HasBoundedLoss ℓ G) (hMix : HasGeometricMixing T D ρ M) (z₀ : Z) :
    Measurable (perfRisk ℓ D) := by
  let step : Kernel (EuclideanSpace ℝ (Fin d)) Z → Kernel (EuclideanSpace ℝ (Fin d)) Z :=
    fun κ ↦ (κ ⊗ₖ hT.controlledKernel).snd
  let κ : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) Z :=
    fun n ↦ Nat.rec (Kernel.const (EuclideanSpace ℝ (Fin d)) (Measure.dirac z₀))
      (fun _ prev ↦ step prev) n
  have hmarkov : ∀ n, IsMarkovKernel (κ n) := by
    intro n
    induction n with
    | zero => dsimp [κ]; infer_instance
    | succ n ih => dsimp [κ, step]; infer_instance
  have hstep_eq (κ₀ : Kernel (EuclideanSpace ℝ (Fin d)) Z) [IsMarkovKernel κ₀]
      (n : ℕ) (z₀ : Z) (hprev : ∀ θ, κ₀ θ = ((T θ) ^ n) z₀) (θ : EuclideanSpace ℝ (Fin d)) :
      (step κ₀) θ = ((T θ) ^ (n + 1)) z₀ := by
    change ((κ₀ ⊗ₖ hT.controlledKernel).snd) θ = ((T θ) ^ (n + 1)) z₀
    rw [Kernel.snd_apply, ← Measure.snd, Kernel.compProd_apply_eq_compProd_sectR,
      Measure.snd_compProd, hprev θ, pow_succ']
    change (hT.controlledKernel.sectR θ) ∘ₘ ((T θ ^ n) z₀) = ((T θ) ∘ₖ (T θ ^ n)) z₀
    rw [Kernel.comp_apply]
    have hsect : ⇑(hT.controlledKernel.sectR θ) = ⇑(T θ) := by
      funext z; exact hT.controlledKernel_apply θ z
    rw [hsect]
  have hκ_eq : ∀ n (θ : EuclideanSpace ℝ (Fin d)), κ n θ = ((T θ) ^ n) z₀ := by
    intro n
    induction n with
    | zero =>
      intro θ
      rw [pow_zero]
      exact (Kernel.id_apply z₀).symm
    | succ n ih =>
      intro θ
      exact @hstep_eq (κ n) (hmarkov n) n z₀ ih θ
  have hfn_meas_aux (η : Kernel (EuclideanSpace ℝ (Fin d)) Z) [IsMarkovKernel η] :
      Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ∫ z, ℓ θ z ∂(η θ)) :=
    hG.measurable_uncurry.stronglyMeasurable.integral_kernel_prod_right.measurable
  have hfn_meas (n : ℕ) :
      Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ∫ z, ℓ θ z ∂(κ n θ)) :=
    @hfn_meas_aux (κ n) (hmarkov n)
  refine measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr fun θ ↦ ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdecay : Tendsto (fun n : ℕ ↦ 2 * G * (M * ρ ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hMix.rho_nonneg hMix.rho_lt_one
      |>.const_mul M).const_mul (2 * G)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdecay) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, hκ_eq n θ, perfRisk_def]
  have htv : |∫ z, ℓ θ z ∂((T θ ^ n) z₀) - ∫ z, ℓ θ z ∂(D θ)| ≤ 2 * G * (M * ρ ^ n) := by
    have : IsProbabilityMeasure ((T θ ^ n) z₀) := by
      rw [← hκ_eq n θ]; exact @IsMarkovKernel.isProbabilityMeasure _ _ _ _ (κ n) (hmarkov n) θ
    exact (hG.abs_integral_sub_integral_le θ ((T θ ^ n) z₀) (D θ)).trans
      (mul_le_mul_of_nonneg_left (hMix.probTvDist_pow_le θ n z₀)
        (mul_nonneg zero_le_two hG.nonneg))
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hG.nonneg)
    (mul_nonneg hMix.const_nonneg (pow_nonneg hMix.rho_nonneg n)))] at hlt
  exact htv.trans_lt hlt

end CommonHelpers

/-! ### 2. Bounding `I₁(t)` via Summation by Parts -/

section BoundTermI1

private lemma sum_inv_mul_sub_eq (E η : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 / η k) * (E k - E (k + 1)) =
      (1 / η 0) * E 0 +
        (∑ k ∈ Finset.range t, (1 / η (k + 1) - 1 / η k) * E (k + 1)) -
        (1 / η t) * E (t + 1) := by
  induction t with
  | zero => simp [mul_sub]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Summation-by-parts bound on `I₁(t)` for any positive non-increasing step-size sequence `η`:
`termI1 P ℓ D δ η lam τ t ≤ 2 * (1 - lam) * G / η t`. -/
theorem termI1_le_of_antitone (P : Measure (Π n, OuterX d Z n)) [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z} {G : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)] {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {t : ℕ}
    (hG : HasBoundedLoss ℓ G) (hlam : lam ≤ 1)
    (hη_pos : ∀ k ≤ t, 0 < η k) (hη_anti : ∀ k < t, η (k + 1) ≤ η k) :
    termI1 P ℓ D δ η lam τ t ≤ 2 * (1 - lam) * G / η t := by
  let E : ℕ → ℝ := fun k ↦ ∫ ω, perfRisk ℓ D (dfoTheta ℓ δ η lam τ k ω) ∂P
  have hE_abs : ∀ k, |E k| ≤ G := fun k ↦ by
    dsimp [E]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const G)
      (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
    simpa [Real.norm_eq_abs] using hG.abs_perfRisk_le D (dfoTheta ℓ δ η lam τ k ω)
  have h1m : 0 ≤ 1 - lam := sub_nonneg.mpr hlam
  have hfac : termI1 P ℓ D δ η lam τ t =
      (1 - lam) * ∑ k ∈ Finset.range (t + 1), (1 / η k) * (E k - E (k + 1)) := by
    rw [termI1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [E]; ring
  rw [hfac, sum_inv_mul_sub_eq]
  have hη0 : 0 < η 0 := hη_pos 0 (Nat.zero_le t)
  have hηt : 0 < η t := hη_pos t le_rfl
  have h0_le : (1 / η 0) * E 0 ≤ (1 / η 0) * G :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hE_abs 0)) (one_div_nonneg.mpr hη0.le)
  have hmid_le : ∑ k ∈ Finset.range t, (1 / η (k + 1) - 1 / η k) * E (k + 1) ≤
      (1 / η t - 1 / η 0) * G := by
    calc
      ∑ k ∈ Finset.range t, (1 / η (k + 1) - 1 / η k) * E (k + 1)
          ≤ ∑ k ∈ Finset.range t, (1 / η (k + 1) - 1 / η k) * G := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkt : k < t := Finset.mem_range.mp hk
            have hdiff_nonneg : 0 ≤ 1 / η (k + 1) - 1 / η k :=
              sub_nonneg.mpr (one_div_le_one_div_of_le (hη_pos (k + 1) (by omega)) (hη_anti k hkt))
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hE_abs (k + 1))) hdiff_nonneg
      _ = (∑ k ∈ Finset.range t, (1 / η (k + 1) - 1 / η k)) * G := (Finset.sum_mul _ _ _).symm
      _ = (1 / η t - 1 / η 0) * G := by rw [Finset.sum_range_sub (fun k ↦ 1 / η k) t]
  have ht_le : -((1 / η t) * E (t + 1)) ≤ (1 / η t) * G := by
    have hlb : -G ≤ E (t + 1) := (abs_le.mp (hE_abs (t + 1))).1
    have := mul_le_mul_of_nonneg_left (neg_le.mpr hlb) (one_div_nonneg.mpr hηt.le)
    linarith
  have hsum_le : (1 / η 0) * E 0 +
      (∑ k ∈ Finset.range t, (1 / η (k + 1) - 1 / η k) * E (k + 1)) -
      (1 / η t) * E (t + 1) ≤ 2 * G / η t := by
    have hcomb : (1 / η 0) * G + (1 / η t - 1 / η 0) * G + (1 / η t) * G = 2 * G / η t := by ring
    linarith
  calc
    (1 - lam) * ((1 / η 0) * E 0 +
        (∑ k ∈ Finset.range t, (1 / η (k + 1) - 1 / η k) * E (k + 1)) -
        (1 / η t) * E (t + 1))
        ≤ (1 - lam) * (2 * G / η t) := mul_le_mul_of_nonneg_left hsum_le h1m
    _ = 2 * (1 - lam) * G / η t := by ring

/-- Polynomial-schedule bound on `I₁(t)`: for `η = powerStepSize η₀ α` with `0 < η₀`, `0 ≤ α`,
and `lam ≤ 1`, `termI1 P ℓ D δ η lam τ t ≤ constC1 G η₀ * (1 - lam) * (1 + t) ^ α`. -/
theorem termI1_le (P : Measure (Π n, OuterX d Z n)) [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {G η₀ α lam : ℝ} [∀ θ, IsProbabilityMeasure (D θ)] {δ : ℕ → ℝ} {τ : ℕ → ℕ}
    (hG : HasBoundedLoss ℓ G) (hη₀ : 0 < η₀) (hα : 0 ≤ α) (hlam : lam ≤ 1) (t : ℕ) :
    termI1 P ℓ D δ (powerStepSize η₀ α) lam τ t ≤
      constC1 G η₀ * (1 - lam) * (1 + (t : ℝ)) ^ α := by
  have hanti := powerStepSize_antitone hη₀.le hα
  refine (termI1_le_of_antitone P hG hlam
    (fun k _ ↦ powerStepSize_pos hη₀ α k)
    (fun k _ ↦ hanti (Nat.le_succ k))).trans_eq ?_
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  rw [powerStepSize_apply, constC1_apply, Real.rpow_neg ht_pos.le]
  have hr_ne : (1 + (t : ℝ)) ^ α ≠ 0 := (Real.rpow_pos_of_pos ht_pos α).ne'
  field_simp [hη₀.ne', hr_ne]

end BoundTermI1

/-! ### 3. Conditional Epoch Bias `epochBiasDelta` and Bounding `I₂(t)` -/

section BoundTermI2

private lemma nontrivial_euclideanSpace_of_neZero' (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp 0) h; simp at this⟩⟩

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma norm_epochBiasDelta_le_of_forall_sphere [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G : ℝ}
    (hG : HasBoundedLoss ℓ G) {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    [∀ θ, IsProbabilityMeasure (D θ)] (hmeas_risk : Measurable (perfRisk ℓ D))
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k m : ℕ} (hδ : 0 < δ k)
    (θ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) {B : ℝ}
    (hB : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖∫ zSeq, (onePointGradEst ℓ (δ k)
          (epochIterate ℓ (δ k) (η k) lam (τ k) θ (u : EuclideanSpace ℝ (Fin d)) zSeq (m - 1))
          (u : EuclideanSpace ℝ (Fin d)) (zSeq m) -
        ∫ z, onePointGradEst ℓ (δ k) θ (u : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ k • (u : EuclideanSpace ℝ (Fin d)))))
        ∂innerTrajKernel hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) (θ, u, z₀)‖ ≤ B) :
    ‖epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m (θ, z₀)‖ ≤ B := by
  have := nontrivial_euclideanSpace_of_neZero' d
  let f : OuterX d Z (k + 1) → EuclideanSpace ℝ (Fin d) := fun p ↦
    onePointGradEst ℓ (δ k)
        (epochIterate ℓ (δ k) (η k) lam (τ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
        (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) -
      ∫ z, onePointGradEst ℓ (δ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) z
        ∂(D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))
  have hf_meas : Measurable f := by
    have hu : Measurable fun p : OuterX d Z (k + 1) ↦ (p.1 : EuclideanSpace ℝ (Fin d)) :=
      measurable_subtype_coe.comp measurable_fst
    have hit : Measurable fun p : OuterX d Z (k + 1) ↦
        epochIterate ℓ (δ k) (η k) lam (τ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1) :=
      (measurable_epochIterate hG.measurable_uncurry (δ k) (η k) lam (τ k) (m - 1)).comp
        (measurable_const.prodMk (hu.prodMk measurable_snd))
    have h1 : Measurable fun p : OuterX d Z (k + 1) ↦
        onePointGradEst ℓ (δ k)
          (epochIterate ℓ (δ k) (η k) lam (τ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
          (p.1 : EuclideanSpace ℝ (Fin d)) (p.2 m) :=
      (measurable_onePointGradEst hG.measurable_uncurry (δ k)).comp
        (hit.prodMk (hu.prodMk ((measurable_pi_apply m).comp measurable_snd)))
    have h2 : Measurable fun p : OuterX d Z (k + 1) ↦
        ∫ z, onePointGradEst ℓ (δ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) z
          ∂(D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d)))) := by
      have heq : (fun p : OuterX d Z (k + 1) ↦
            ∫ z, onePointGradEst ℓ (δ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) z
              ∂(D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))) =
          fun p ↦ ((d : ℝ) / δ k) •
            (perfRisk ℓ D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d))) •
              (p.1 : EuclideanSpace ℝ (Fin d))) :=
        funext fun p ↦ integral_onePointGradEst_eq (δ k) θ (p.1 : EuclideanSpace ℝ (Fin d))
          (hG.integrable _ _)
      rw [heq]
      have hpr : Measurable fun p : OuterX d Z (k + 1) ↦
          perfRisk ℓ D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d))) :=
        hmeas_risk.comp (measurable_const.add (hu.const_smul (δ k)))
      fun_prop
    exact h1.sub h2
  have hf_int : Integrable f (outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k (θ, z₀)) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable (2 * ((d : ℝ) * G / δ k))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have h1 := norm_onePointGradEst_sphere_le (ℓ := ℓ)
      (θ := epochIterate ℓ (δ k) (η k) lam (τ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) p.2 (m - 1))
      (u := p.1) (z := p.2 m) hδ (hG.abs_le _ _)
    have h2 : ‖∫ z, onePointGradEst ℓ (δ k) θ (p.1 : EuclideanSpace ℝ (Fin d)) z
        ∂(D (θ + δ k • (p.1 : EuclideanSpace ℝ (Fin d))))‖ ≤ (d : ℝ) * G / δ k :=
      (norm_integral_le_of_norm_le (integrable_const ((d : ℝ) * G / δ k))
        (Filter.Eventually.of_forall fun _ ↦
          norm_onePointGradEst_sphere_le hδ (hG.abs_le _ _))).trans_eq (by simp)
    exact (norm_sub_le _ _).trans (by linarith)
  rw [epochBiasDelta_mk]
  change ‖∫ p, f p ∂outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k (θ, z₀)‖ ≤ B
  rw [integral_outerEpochKernel hT ℓ hG.measurable_uncurry δ η lam τ k θ z₀ hf_int]
  exact (norm_integral_le_of_norm_le (integrable_const B)
    (Filter.Eventually.of_forall hB)).trans_eq (by simp)

private lemma termI2_le_of_three_part_bound [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G η₀ δ₀ α β lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hδ₀ : 0 < δ₀) (hlam1 : lam < 1)
    (hαβ_pos : 0 < 2 * α - 4 * β) (hαβ_lt : 2 * α - 4 * β < 1)
    {τ : ℕ → ℕ} {K C_quad r_quad C_mix C_τ r_mix : ℝ}
    (hK : 0 < K) (hC_quad : 0 ≤ C_quad) (hr_quad : r_quad < 2 * β - α)
    (hC_mix : 0 ≤ C_mix) (hC_τ : 0 ≤ C_τ) (hr_mix : r_mix < -1 / 2)
    (hbdd : ∀ k st,
      (1 - lam) * ‖∑ m ∈ Finset.Icc 1 (τ k),
        lam ^ (τ k - m) • epochBiasDelta hT ℓ hG.measurable_uncurry D
          (powerStepSize δ₀ β) (powerStepSize η₀ α) lam τ k m st‖ ≤
        (K / 3) * (1 + (k : ℝ)) ^ (2 * β - α) +
          C_quad * (1 + (k : ℝ)) ^ r_quad +
          C_mix * (C_τ * Real.log (1 + (k : ℝ)) + 1) * (1 + (k : ℝ)) ^ r_mix) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      termI2 P ℓ D δ η lam τ t ≤
        (K / Real.sqrt (1 - 2 * α + 4 * β)) *
          Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
  intro δ η P
  let b₁ : ℕ → ℝ := fun k ↦ (K / 3) * (1 + (k : ℝ)) ^ (2 * β - α)
  let b₂ : ℕ → ℝ := fun k ↦ C_quad * (1 + (k : ℝ)) ^ r_quad
  let b₃ : ℕ → ℝ := fun k ↦ C_mix * (C_τ * Real.log (1 + (k : ℝ)) + 1) * (1 + (k : ℝ)) ^ r_mix
  have hden_pos : 0 < 1 - 2 * α + 4 * β := by linarith
  have htarget_pos : 0 < K / 3 / Real.sqrt (1 - 2 * α + 4 * β) := by positivity
  set p₁ : ℝ := 4 * β - 2 * α
  have hp₁_gt : -1 < p₁ := by dsimp [p₁]; linarith
  have hp₁_lt : p₁ < 0 := by dsimp [p₁]; linarith
  set q : ℝ := max (2 * r_quad) ((p₁ - 1) / 2)
  have hq_gt : -1 < q := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hq_lt_p₁ : q < p₁ := max_lt (by dsimp [p₁]; linarith) (by linarith)
  have hq1_pos : 0 < q + 1 := by linarith
  obtain ⟨t₁, ht₁⟩ := exists_threshold_rpow_le_rpow
    (p₁ := -(1 / 2 - (α - 2 * β))) (p₂ := -((q + 1) / 2)) (by dsimp [p₁] at hq_lt_p₁; linarith)
    ((C_quad / Real.sqrt (q + 1)) / (K / 3 / Real.sqrt (1 - 2 * α + 4 * β)))
  have h2rmix : 2 * r_mix < -1 := by linarith
  obtain ⟨C_log, hC_log_pos, hC_log⟩ := exists_const_sum_log_sq_mul_rpow_le h2rmix
  let M_mix : ℝ := C_mix ^ 2 * (2 * C_τ ^ 2 * C_log + 2 * (1 + 1 / (-(2 * r_mix + 1))))
  have hM_mix_nonneg : 0 ≤ M_mix := by
    have hpos_r : 0 < -(2 * r_mix + 1) := by linarith
    dsimp [M_mix]; positivity
  obtain ⟨t₂, ht₂⟩ := exists_threshold_rpow_le_rpow
    (p₁ := -(1 / 2 - (α - 2 * β))) (p₂ := 0) (by linarith)
    (Real.sqrt M_mix / (K / 3 / Real.sqrt (1 - 2 * α + 4 * β)))
  refine ⟨max t₁ t₂, fun t ht ↦ ?_⟩
  have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hraw := termI2_le_sum_norm_epochBiasDelta μ₀ hT hLip hG (δ := δ) (η := η)
    (lam := lam) (τ := τ) (t := t) (fun k _ ↦ powerStepSize_pos hδ₀ β k) hlam1.le
  dsimp only at hraw
  let gk : ℕ → ℝ := fun k ↦
    Real.sqrt (∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P)
  have hstep1 : termI2 P ℓ D δ η lam τ t ≤
      ∑ k ∈ Finset.range (t + 1), gk k * (b₁ k + b₂ k + b₃ k) := by
    refine hraw.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hδk : 0 < δ k := powerStepSize_pos hδ₀ β k
    let gFun := fun ω : Π n, OuterX d Z n ↦ gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)
    let BFun := fun ω : Π n, OuterX d Z n ↦ ∑ m ∈ Finset.Icc 1 (τ k),
      lam ^ (τ k - m) • epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m
        (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω)
    have hg_meas : Measurable gFun :=
      hLip.lipschitzWith_gradient.continuous.measurable.comp
        (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
    have hB_meas : Measurable BFun := by
      refine Finset.measurable_fun_sum _ fun m _ ↦ ?_
      have hm : Measurable fun ω : Π n, OuterX d Z n ↦
          epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m
            (dfoTheta ℓ δ η lam τ k ω, dfoState ℓ δ η lam τ k ω) :=
        (measurable_epochBiasDelta hT ℓ hG.measurable_uncurry D hLip.continuous
          (fun θ' ↦ hG.integrable θ' (D θ')) δ η lam τ k m).comp
          ((dfoTheta_measurable hG.measurable_uncurry δ η lam τ k).prodMk
            (dfoState_measurable hG.measurable_uncurry δ η lam τ k))
      fun_prop
    let CB : ℝ := ∑ m ∈ Finset.Icc 1 (τ k), |lam| ^ (τ k - m) * (2 * ((d : ℝ) * G / δ k))
    have hB_bdd (ω : Π n, OuterX d Z n) : ‖BFun ω‖ ≤ CB := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_mul_of_nonneg_left (norm_epochBiasDelta_le hT hG D hδk m _)
        (pow_nonneg (abs_nonneg lam) _)
    have hg_norm_int : Integrable (fun ω ↦ ‖gFun ω‖) P :=
      Integrable.of_bound hg_meas.norm.aestronglyMeasurable (2 * Real.sqrt (L * G))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact norm_gradient_perfRisk_le hLip hG _)
    have hg_sq_int : Integrable (fun ω ↦ ‖gFun ω‖ ^ 2) P :=
      Integrable.of_bound (hg_meas.norm.pow_const 2).aestronglyMeasurable
        ((2 * Real.sqrt (L * G)) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_perfRisk_le hLip hG _) 2)
    have hprod_int : Integrable (fun ω ↦ ‖gFun ω‖ * ‖BFun ω‖) P :=
      Integrable.of_bound (hg_meas.norm.mul hB_meas.norm).aestronglyMeasurable
        ((2 * Real.sqrt (L * G)) * CB) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul (norm_gradient_perfRisk_le hLip hG _) (hB_bdd ω)
            (norm_nonneg _) (by positivity))
    have hlog_k : 0 ≤ Real.log (1 + (k : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hb_nn : 0 ≤ b₁ k + b₂ k + b₃ k := by dsimp [b₁, b₂, b₃]; positivity
    rw [← integral_const_mul]
    calc
      ∫ ω, (1 - lam) * (‖gFun ω‖ * ‖BFun ω‖) ∂P
          ≤ ∫ ω, ‖gFun ω‖ * (b₁ k + b₂ k + b₃ k) ∂P :=
            integral_mono (hprod_int.const_mul (1 - lam))
              (hg_norm_int.mul_const _) fun ω ↦ by
                rw [show (1 - lam) * (‖gFun ω‖ * ‖BFun ω‖) =
                  ‖gFun ω‖ * ((1 - lam) * ‖BFun ω‖) by ring]
                exact mul_le_mul_of_nonneg_left (hbdd k _) (norm_nonneg _)
      _ = (∫ ω, ‖gFun ω‖ ∂P) * (b₁ k + b₂ k + b₃ k) := integral_mul_const _ _
      _ ≤ gk k * (b₁ k + b₂ k + b₃ k) :=
            mul_le_mul_of_nonneg_right
              (integral_le_sqrt_integral_sq P (fun _ ↦ norm_nonneg _) hg_norm_int hg_sq_int) hb_nn
  have hgk_sq_sum : ∑ k ∈ Finset.range (t + 1), (gk k) ^ 2 = gradNormSqSum P ℓ D δ η lam τ t := by
    rw [gradNormSqSum_def]
    exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hcs : ∑ k ∈ Finset.range (t + 1), gk k * (b₁ k + b₂ k + b₃ k) ≤
      Real.sqrt (gradNormSqSum P ℓ D δ η lam τ t) *
        (Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₁ k) ^ 2) +
          Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₂ k) ^ 2) +
          Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₃ k) ^ 2)) := by
    have hsplit_sum : ∑ k ∈ Finset.range (t + 1), gk k * (b₁ k + b₂ k + b₃ k) =
        (∑ k ∈ Finset.range (t + 1), gk k * b₁ k) +
          (∑ k ∈ Finset.range (t + 1), gk k * b₂ k) +
          (∑ k ∈ Finset.range (t + 1), gk k * b₃ k) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit_sum]
    have hcs1 := sum_range_mul_le_sqrt_mul_sqrt gk b₁ (t + 1)
    have hcs2 := sum_range_mul_le_sqrt_mul_sqrt gk b₂ (t + 1)
    have hcs3 := sum_range_mul_le_sqrt_mul_sqrt gk b₃ (t + 1)
    rw [hgk_sq_sum] at hcs1 hcs2 hcs3; linarith
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have hsqrt1 : Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₁ k) ^ 2) ≤
      (K / 3 / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β)) := by
    have hsum1 : ∑ k ∈ Finset.range (t + 1), (b₁ k) ^ 2 ≤
        ((K / 3 / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β))) ^ 2 := by
      have heq : ∑ k ∈ Finset.range (t + 1), (b₁ k) ^ 2 =
          (K / 3) ^ 2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p₁ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
        dsimp [b₁, p₁]
        rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ)) ^ _), ← Real.rpow_mul hk_pos.le]
        push_cast; ring_nf
      rw [heq]
      refine (mul_le_mul_of_nonneg_left
        (by simpa [p₁, show 4 * β - 2 * α + 1 = 1 - 2 * α + 4 * β by ring] using
          sum_nat_add_one_rpow_le_of_neg hp₁_gt hp₁_lt.le t) (sq_nonneg _)).trans_eq ?_
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hden_pos.le,
        ← Real.rpow_natCast ((1 + (t : ℝ)) ^ _), ← Real.rpow_mul ht_pos.le]
      push_cast; rw [show (1 / 2 - (α - 2 * β)) * 2 = 1 - 2 * α + 4 * β by ring]; ring
    exact (Real.sqrt_le_sqrt hsum1).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt2 : Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₂ k) ^ 2) ≤
      (K / 3 / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β)) := by
    have hsum2 : ∑ k ∈ Finset.range (t + 1), (b₂ k) ^ 2 ≤
        ((C_quad / Real.sqrt (q + 1)) * (1 + (t : ℝ)) ^ ((q + 1) / 2)) ^ 2 := by
      calc
        ∑ k ∈ Finset.range (t + 1), (b₂ k) ^ 2
            ≤ C_quad ^ 2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ q := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
              have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
              have hk_ge : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
              dsimp [b₂]
              rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ)) ^ _), ← Real.rpow_mul hk_pos.le]
              push_cast; rw [show r_quad * 2 = 2 * r_quad by ring]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hk_ge (le_max_left _ _)) (sq_nonneg _)
        _ ≤ C_quad ^ 2 * ((1 + (t : ℝ)) ^ (q + 1) / (q + 1)) :=
              mul_le_mul_of_nonneg_left
                (sum_nat_add_one_rpow_le_of_neg hq_gt (hq_lt_p₁.trans hp₁_lt).le t) (sq_nonneg _)
        _ = ((C_quad / Real.sqrt (q + 1)) * (1 + (t : ℝ)) ^ ((q + 1) / 2)) ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt hq1_pos.le,
                ← Real.rpow_natCast ((1 + (t : ℝ)) ^ _), ← Real.rpow_mul ht_pos.le]
              push_cast; rw [show (q + 1) / 2 * 2 = q + 1 by ring]; ring
    have hbd_q := (Real.sqrt_le_sqrt hsum2).trans_eq (Real.sqrt_sq (by positivity))
    have ht1_le := ht₁ t (le_trans (le_max_left t₁ t₂) ht)
    simp only [neg_neg] at ht1_le
    have hmul := mul_le_mul_of_nonneg_left ht1_le htarget_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ htarget_pos.ne'] at hmul
    exact hbd_q.trans hmul
  have hsqrt3 : Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₃ k) ^ 2) ≤
      (K / 3 / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β)) := by
    have hsum3 : ∑ k ∈ Finset.range (t + 1), (b₃ k) ^ 2 ≤ M_mix := by
      calc
        ∑ k ∈ Finset.range (t + 1), (b₃ k) ^ 2
            ≤ ∑ k ∈ Finset.range (t + 1), C_mix ^ 2 *
                ((2 * C_τ ^ 2 * (Real.log (1 + (k : ℝ))) ^ 2 + 2) *
                  (1 + (k : ℝ)) ^ (2 * r_mix)) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
              dsimp [b₃]
              rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ)) ^ _),
                ← Real.rpow_mul hk_pos.le, mul_assoc]
              push_cast; rw [show r_mix * 2 = 2 * r_mix by ring]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (by nlinarith [sq_nonneg (C_τ * Real.log (1 + (k : ℝ)) - 1)]) (by positivity))
                (sq_nonneg _)
        _ = C_mix ^ 2 * (2 * C_τ ^ 2 *
              (∑ k ∈ Finset.range (t + 1),
                (Real.log (1 + (k : ℝ))) ^ 2 * (1 + (k : ℝ)) ^ (2 * r_mix)) +
              2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * r_mix)) := by
              rw [← Finset.mul_sum]; congr 1
              simp_rw [add_mul]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ M_mix :=
              mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left (hC_log t) (by positivity))
                (mul_le_mul_of_nonneg_left
                  (sum_nat_add_one_rpow_le_of_lt_neg_one h2rmix t) zero_le_two)) (sq_nonneg _)
    have ht2_le := ht₂ t (le_trans (le_max_right t₁ t₂) ht)
    simp only [neg_zero, Real.rpow_zero, mul_one, neg_neg] at ht2_le
    have hmul := mul_le_mul_of_nonneg_left ht2_le htarget_pos.le
    rw [mul_div_cancel₀ _ htarget_pos.ne'] at hmul
    exact (Real.sqrt_le_sqrt hsum3).trans hmul
  refine hstep1.trans (hcs.trans ?_)
  have hsum_sqrt : Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₁ k) ^ 2) +
      Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₂ k) ^ 2) +
      Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₃ k) ^ 2) ≤
      (K / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β)) := by
    calc
      _ ≤ (K / 3 / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β)) +
            (K / 3 / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β)) +
            (K / 3 / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β)) :=
          add_le_add (add_le_add hsqrt1 hsqrt2) hsqrt3
      _ = (K / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β)) := by ring
  calc
    Real.sqrt (gradNormSqSum P ℓ D δ η lam τ t) *
        (Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₁ k) ^ 2) +
          Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₂ k) ^ 2) +
          Real.sqrt (∑ k ∈ Finset.range (t + 1), (b₃ k) ^ 2))
        ≤ Real.sqrt (gradNormSqSum P ℓ D δ η lam τ t) *
            ((K / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β))) :=
          mul_le_mul_of_nonneg_left hsum_sqrt (Real.sqrt_nonneg _)
    _ = (K / Real.sqrt (1 - 2 * α + 4 * β)) * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
          rw [sqrt_gradNormSqSum_eq,
            show (1 + (t : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
                ((K / Real.sqrt (1 - 2 * α + 4 * β)) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β))) =
              (K / Real.sqrt (1 - 2 * α + 4 * β)) * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
                ((1 + (t : ℝ)) ^ (1 / 2 : ℝ) * (1 + (t : ℝ)) ^ (1 / 2 - (α - 2 * β))) by ring,
            ← Real.rpow_add ht_pos]
          ring_nf

private lemma powerStepSize_div_sq (η₀ δ₀ α β : ℝ) (k : ℕ) :
    powerStepSize η₀ α k / (powerStepSize δ₀ β k) ^ 2 =
      (η₀ / δ₀ ^ 2) * (1 + (k : ℝ)) ^ (2 * β - α) := by
  have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  rw [powerStepSize_apply, powerStepSize_apply, mul_pow,
    ← Real.rpow_natCast ((1 + (k : ℝ)) ^ (-β)), ← Real.rpow_mul hk_pos.le]
  push_cast
  rw [show -β * 2 = -(2 * β) by ring, ← div_mul_div_comm,
    ← Real.rpow_sub hk_pos, show -α - -(2 * β) = 2 * β - α by ring]

private lemma powerStepSize_sq_div_cube (η₀ δ₀ α β : ℝ) (k : ℕ) :
    (powerStepSize η₀ α k) ^ 2 / (powerStepSize δ₀ β k) ^ 3 =
      (η₀ ^ 2 / δ₀ ^ 3) * (1 + (k : ℝ)) ^ (3 * β - 2 * α) := by
  have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  rw [powerStepSize_apply, powerStepSize_apply, mul_pow, mul_pow,
    ← Real.rpow_natCast ((1 + (k : ℝ)) ^ (-α)), ← Real.rpow_mul hk_pos.le,
    ← Real.rpow_natCast ((1 + (k : ℝ)) ^ (-β)), ← Real.rpow_mul hk_pos.le]
  push_cast
  rw [show -α * 2 = -(2 * α) by ring, show -β * 3 = -(3 * β) by ring,
    Real.rpow_neg hk_pos.le (3 * β), div_mul_eq_div_div, div_inv_eq_mul,
    show η₀ ^ 2 * (1 + (k : ℝ)) ^ (-(2 * α)) / δ₀ ^ 3 * (1 + (k : ℝ)) ^ (3 * β) =
      (η₀ ^ 2 / δ₀ ^ 3) * ((1 + (k : ℝ)) ^ (-(2 * α)) * (1 + (k : ℝ)) ^ (3 * β)) by ring,
    ← Real.rpow_add hk_pos, show -(2 * α) + 3 * β = 3 * β - 2 * α by ring]

private lemma stationary_drift_norm_le
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hG : HasBoundedLoss ℓ G) (hMix : HasGeometricMixing T D ρ M)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k m : ℕ}
    (hδ : 0 < δ k) (hη : 0 ≤ η k) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hmτ : m ≤ τ k)
    (θ : EuclideanSpace ℝ (Fin d)) (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (z₀ : Z) :
    ‖(∫ zSeq, onePointGradEst ℓ (δ k) θ (u : EuclideanSpace ℝ (Fin d)) (zSeq m)
        ∂innerTrajKernel hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) (θ, u, z₀)) -
      ∫ z, onePointGradEst ℓ (δ k) θ (u : EuclideanSpace ℝ (Fin d)) z
        ∂(D (θ + δ k • (u : EuclideanSpace ℝ (Fin d))))‖ ≤
      ((d : ℝ) ^ 2 / (1 - lam) ^ 2) * (2 * L₂ * G ^ 2) * (η k / δ k ^ 2) *
          lam ^ (τ k - m + 1) +
        2 * (d : ℝ) * G * M * ρ ^ m / δ k := by
  set uVec := (u : EuclideanSpace ℝ (Fin d))
  set θc := θ + δ k • uVec
  set Pu := innerTrajKernel hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) (θ, u, z₀)
  set μm := Pu.map (fun zSeq ↦ zSeq m)
  set νm := (T θc ^ m) z₀
  have : IsProbabilityMeasure μm :=
    ⟨by rw [Measure.map_apply (measurable_pi_apply m) .univ]; simp⟩
  have hnu_eq : (markovChainLaw (Measure.dirac z₀) (T θc)).map (fun z ↦ z m) = νm := by
    rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
  have : IsProbabilityMeasure νm :=
    hnu_eq ▸ ⟨by rw [Measure.map_apply (measurable_pi_apply m) .univ]; simp⟩
  let Lu : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (((d : ℝ) / δ k) • uVec)
  have h1_eq : ∫ zSeq, onePointGradEst ℓ (δ k) θ uVec (zSeq m) ∂Pu =
      Lu (∫ z, ℓ θc z ∂μm) := by
    have hfun : (fun zSeq : ℕ → Z ↦ onePointGradEst ℓ (δ k) θ uVec (zSeq m)) =
        fun zSeq ↦ Lu (ℓ θc (zSeq m)) := by
      ext zSeq; simp [Lu, onePointGradEst_def, θc, smul_comm ((d : ℝ) / δ k)]
    have hint_z : Integrable (fun zSeq : ℕ → Z ↦ ℓ θc (zSeq m)) Pu :=
      Integrable.of_bound
        ((hG.measurable_right θc).comp (measurable_pi_apply m)).aestronglyMeasurable G
        (Filter.Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hG.abs_le _ _)
    rw [hfun, Lu.integral_comp_comm hint_z]
    congr 1
    exact integral_innerTrajKernel_eval hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) m
      θ u z₀ (hG.integrable θc μm).aestronglyMeasurable
  have h2_eq : ∫ z, onePointGradEst ℓ (δ k) θ uVec z ∂(D θc) = Lu (∫ z, ℓ θc z ∂(D θc)) := by
    have hfun : (fun z : Z ↦ onePointGradEst ℓ (δ k) θ uVec z) = fun z ↦ Lu (ℓ θc z) := by
      ext z; simp [Lu, onePointGradEst_def, θc, smul_comm ((d : ℝ) / δ k)]
    rw [hfun, Lu.integral_comp_comm (hG.integrable θc (D θc))]
  rw [h1_eq, h2_eq, ← map_sub]
  have hLu_norm : ‖Lu ((∫ z, ℓ θc z ∂μm) - ∫ z, ℓ θc z ∂(D θc))‖ =
      ((d : ℝ) / δ k) * |(∫ z, ℓ θc z ∂μm) - ∫ z, ℓ θc z ∂(D θc)| := by
    change ‖((∫ z, ℓ θc z ∂μm) - ∫ z, ℓ θc z ∂(D θc)) • (((d : ℝ) / δ k) • uVec)‖ = _
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg d) hδ.le),
      norm_eq_of_mem_sphere u, mul_one, mul_comm]
  rw [hLu_norm]
  have htv1 := (hG.abs_integral_sub_integral_le θc μm νm).trans
    (mul_le_mul_of_nonneg_left
      (probTvDist_innerMarginal_le hT hG hδ hη hlam0 hlam1 hmτ θ u z₀)
      (mul_nonneg zero_le_two hG.nonneg))
  have htv2 := (hG.abs_integral_sub_integral_le θc νm (D θc)).trans
    (mul_le_mul_of_nonneg_left (hMix.probTvDist_pow_le θc m z₀)
      (mul_nonneg zero_le_two hG.nonneg))
  have habs_le : |(∫ z, ℓ θc z ∂μm) - ∫ z, ℓ θc z ∂(D θc)| ≤
      2 * G * (L₂ * η k * ((d : ℝ) * G / δ k) * (lam ^ (τ k - m + 1) / (1 - lam) ^ 2)) +
        2 * G * (M * ρ ^ m) := by
    rw [show (∫ z, ℓ θc z ∂μm) - ∫ z, ℓ θc z ∂(D θc) =
      ((∫ z, ℓ θc z ∂μm) - ∫ z, ℓ θc z ∂νm) + ((∫ z, ℓ θc z ∂νm) - ∫ z, ℓ θc z ∂(D θc)) by ring]
    exact (abs_add_le _ _).trans (add_le_add htv1 htv2)
  refine (mul_le_mul_of_nonneg_left habs_le (div_nonneg (Nat.cast_nonneg d) hδ.le)).trans_eq ?_
  have h1m_ne : (1 - lam) ≠ 0 := (sub_pos.mpr hlam1).ne'
  field_simp [hδ.ne', h1m_ne]

/-- Conditional step-`m` bias bound under parameterwise `L₀`-Lipschitz loss:
`‖epochBiasDelta ... k m (θ, z₀)‖ ≤ (d ^ 2 / (1 - lam) ^ 2) * (L₀ * G + 2 * L₂ * G ^ 2) *
(η k / δ k ^ 2) * lam ^ (τ k - m + 1) + 2 * d * G * M * ρ ^ m / δ k`. -/
theorem norm_epochBiasDelta_of_lipschitzLoss_le [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hG : HasBoundedLoss ℓ G) (hMix : HasGeometricMixing T D ρ M)
    (hLipLoss : HasLipschitzLoss ℓ L₀)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k m : ℕ}
    (hδ : 0 < δ k) (hη : 0 ≤ η k) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hm1 : 1 ≤ m) (hmτ : m ≤ τ k)
    (θ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    ‖epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m (θ, z₀)‖ ≤
      ((d : ℝ) ^ 2 / (1 - lam) ^ 2) * (L₀ * G + 2 * L₂ * G ^ 2) * (η k / δ k ^ 2) *
          lam ^ (τ k - m + 1) +
        2 * (d : ℝ) * G * M * ρ ^ m / δ k := by
  refine norm_epochBiasDelta_le_of_forall_sphere hT hG
    (measurable_perfRisk_of_mixing hT hG hMix z₀) hδ θ z₀ fun u ↦ ?_
  set uVec := (u : EuclideanSpace ℝ (Fin d))
  set Pu := innerTrajKernel hT ℓ hG.measurable_uncurry (δ k) (η k) lam (τ k) (θ, u, z₀)
  let A₁ : (ℕ → Z) → EuclideanSpace ℝ (Fin d) := fun zSeq ↦
    onePointGradEst ℓ (δ k)
      (epochIterate ℓ (δ k) (η k) lam (τ k) θ uVec zSeq (m - 1)) uVec (zSeq m) -
      onePointGradEst ℓ (δ k) θ uVec (zSeq m)
  let A₂ : (ℕ → Z) → EuclideanSpace ℝ (Fin d) := fun zSeq ↦
    onePointGradEst ℓ (δ k) θ uVec (zSeq m) -
      ∫ z, onePointGradEst ℓ (δ k) θ uVec z ∂(D (θ + δ k • uVec))
  have hA₁_meas : Measurable A₁ := by
    have hconst_θ : Measurable fun _ : ℕ → Z ↦ θ := measurable_const
    have hconst_u : Measurable fun _ : ℕ → Z ↦ uVec := measurable_const
    have hit := (measurable_epochIterate hG.measurable_uncurry (δ k) (η k) lam (τ k) (m - 1)).comp
      (hconst_θ.prodMk (hconst_u.prodMk measurable_id))
    exact ((measurable_onePointGradEst hG.measurable_uncurry (δ k)).comp
        (hit.prodMk (hconst_u.prodMk (measurable_pi_apply m)))).sub
      ((measurable_onePointGradEst hG.measurable_uncurry (δ k)).comp
        (hconst_θ.prodMk (hconst_u.prodMk (measurable_pi_apply m))))
  have hA₁_int : Integrable A₁ Pu :=
    Integrable.of_bound hA₁_meas.aestronglyMeasurable (2 * ((d : ℝ) * G / δ k))
      (Filter.Eventually.of_forall fun zSeq ↦ by
        have h1 : ‖onePointGradEst ℓ (δ k)
            (epochIterate ℓ (δ k) (η k) lam (τ k) θ uVec zSeq (m - 1)) uVec (zSeq m)‖ ≤
            (d : ℝ) * G / δ k :=
          norm_onePointGradEst_le hδ (norm_eq_of_mem_sphere u) (hG.abs_le _ _)
        have h2 : ‖onePointGradEst ℓ (δ k) θ uVec (zSeq m)‖ ≤ (d : ℝ) * G / δ k :=
          norm_onePointGradEst_le hδ (norm_eq_of_mem_sphere u) (hG.abs_le _ _)
        exact (norm_sub_le _ _).trans (by linarith))
  have h_est_int : Integrable (fun zSeq : ℕ → Z ↦ onePointGradEst ℓ (δ k) θ uVec (zSeq m)) Pu := by
    have hconst_θ : Measurable fun _ : ℕ → Z ↦ θ := measurable_const
    have hconst_u : Measurable fun _ : ℕ → Z ↦ uVec := measurable_const
    exact Integrable.of_bound (((measurable_onePointGradEst hG.measurable_uncurry (δ k)).comp
      (hconst_θ.prodMk (hconst_u.prodMk (measurable_pi_apply m)))).aestronglyMeasurable)
      ((d : ℝ) * G / δ k)
      (Filter.Eventually.of_forall fun _ ↦
        norm_onePointGradEst_le hδ (norm_eq_of_mem_sphere u) (hG.abs_le _ _))
  have hA₂_int : Integrable A₂ Pu := h_est_int.sub (integrable_const _)
  have hsum_eq : (fun zSeq : ℕ → Z ↦
      onePointGradEst ℓ (δ k)
          (epochIterate ℓ (δ k) (η k) lam (τ k) θ uVec zSeq (m - 1)) uVec (zSeq m) -
        ∫ z, onePointGradEst ℓ (δ k) θ uVec z ∂(D (θ + δ k • uVec))) =
      fun zSeq ↦ A₁ zSeq + A₂ zSeq := funext fun _ ↦ by dsimp [A₁, A₂]; abel
  rw [hsum_eq, integral_add hA₁_int hA₂_int]
  have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hA₁_bound : ‖∫ zSeq, A₁ zSeq ∂Pu‖ ≤
      ((d : ℝ) ^ 2 / (1 - lam) ^ 2) * (L₀ * G) * (η k / δ k ^ 2) * lam ^ (τ k - m + 1) := by
    refine (norm_integral_le_of_norm_le
      (integrable_const (((d : ℝ) ^ 2 / (1 - lam) ^ 2) * (L₀ * G) * (η k / δ k ^ 2) *
        lam ^ (τ k - m + 1)))
      (Filter.Eventually.of_forall fun zSeq ↦ ?_)).trans_eq (by simp)
    have hdiff : A₁ zSeq = ((d : ℝ) / δ k) •
        ((ℓ (epochIterate ℓ (δ k) (η k) lam (τ k) θ uVec zSeq (m - 1) + δ k • uVec) (zSeq m) -
          ℓ (θ + δ k • uVec) (zSeq m)) • uVec) := by
      dsimp [A₁]; rw [onePointGradEst_def, onePointGradEst_def, ← smul_sub, ← sub_smul]
    rw [hdiff, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg d) hδ.le),
      Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one]
    have hlip := hLipLoss.abs_sub_le
      (epochIterate ℓ (δ k) (η k) lam (τ k) θ uVec zSeq (m - 1) + δ k • uVec)
      (θ + δ k • uVec) (zSeq m)
    rw [show (epochIterate ℓ (δ k) (η k) lam (τ k) θ uVec zSeq (m - 1) + δ k • uVec) -
        (θ + δ k • uVec) =
        epochIterate ℓ (δ k) (η k) lam (τ k) θ uVec zSeq (m - 1) - θ by abel] at hlip
    have hit_le := norm_epochIterate_sub_le hG hδ hη hlam0 hlam1
      (norm_eq_of_mem_sphere u) (m := m - 1) ((Nat.sub_le m 1).trans hmτ) (θ := θ) (z := zSeq)
    rw [show τ k - (m - 1) = τ k - m + 1 by omega] at hit_le
    have hinv_le : 1 / (1 - lam) ≤ 1 / (1 - lam) ^ 2 := by
      rw [one_div_le_one_div h1m_pos (pow_pos h1m_pos 2), sq]
      exact mul_le_of_le_one_right h1m_pos.le (sub_le_self 1 hlam0)
    have hit_le_sq : ‖epochIterate ℓ (δ k) (η k) lam (τ k) θ uVec zSeq (m - 1) - θ‖ ≤
        η k * ((d : ℝ) * G / δ k) * (lam ^ (τ k - m + 1) / (1 - lam) ^ 2) := by
      refine hit_le.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg hη (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hG.nonneg) hδ.le)))
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam0 _)
      rw [← one_div, ← one_div]
      exact hinv_le
    refine (mul_le_mul_of_nonneg_left
      (hlip.trans (mul_le_mul_of_nonneg_left hit_le_sq hLipLoss.nonneg))
      (div_nonneg (Nat.cast_nonneg d) hδ.le)).trans_eq ?_
    field_simp [hδ.ne', h1m_pos.ne']
  have hA₂_bound : ‖∫ zSeq, A₂ zSeq ∂Pu‖ ≤
      ((d : ℝ) ^ 2 / (1 - lam) ^ 2) * (2 * L₂ * G ^ 2) * (η k / δ k ^ 2) *
        lam ^ (τ k - m + 1) + 2 * (d : ℝ) * G * M * ρ ^ m / δ k := by
    dsimp [A₂]
    rw [integral_sub h_est_int (integrable_const _), integral_const, probReal_univ, one_smul]
    exact stationary_drift_norm_le hT hG hMix hδ hη hlam0 hlam1 hmτ θ u z₀
  exact ((norm_add_le _ _).trans (add_le_add hA₁_bound hA₂_bound)).trans_eq (by ring)

/-- Discounted epoch-sum bias bound under `HasLipschitzLoss`. -/
theorem norm_sum_epochBiasDelta_of_lipschitzLoss_le [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L₀ G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hG : HasBoundedLoss ℓ G) (hMix : HasGeometricMixing T D ρ M)
    (hLipLoss : HasLipschitzLoss ℓ L₀)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k : ℕ}
    (hδ : 0 < δ k) (hη : 0 ≤ η k) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (θ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    ‖∑ m ∈ Finset.Icc 1 (τ k),
        lam ^ (τ k - m) • epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m (θ, z₀)‖ ≤
      ((d : ℝ) ^ 2 * lam / (1 - lam) ^ 3) * (L₀ * G + 2 * L₂ * G ^ 2) * (η k / δ k ^ 2) +
        (2 * (d : ℝ) * G * M / δ k) * ((τ k : ℝ) * (max ρ lam) ^ (τ k)) := by
  have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  set C₁ := ((d : ℝ) ^ 2 / (1 - lam) ^ 2) * (L₀ * G + 2 * L₂ * G ^ 2) * (η k / δ k ^ 2)
  set C₂ := 2 * (d : ℝ) * G * M / δ k
  have hC₁_nn : 0 ≤ C₁ := by
    dsimp [C₁]; have := hLipLoss.nonneg; have := hT.nonneg; have := hG.nonneg; positivity
  have hC₂_nn : 0 ≤ C₂ := by
    dsimp [C₂]; have := hG.nonneg; have := hMix.const_nonneg; positivity
  calc
    ‖∑ m ∈ Finset.Icc 1 (τ k),
        lam ^ (τ k - m) • epochBiasDelta hT ℓ hG.measurable_uncurry D δ η lam τ k m (θ, z₀)‖
        ≤ ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) *
            (C₁ * lam ^ (τ k - m + 1) + C₂ * ρ ^ m) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          rw [Finset.mem_Icc] at hm; rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0 _)]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam0 _)
          exact (norm_epochBiasDelta_of_lipschitzLoss_le hT hG hMix hLipLoss hδ hη hlam0 hlam1
            hm.1 hm.2 θ z₀).trans_eq (by dsimp [C₁, C₂]; ring)
    _ = C₁ * lam * (∑ m ∈ Finset.Icc 1 (τ k), lam ^ (2 * (τ k - m))) +
          C₂ * ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) * ρ ^ m := by
          simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [show lam ^ (τ k - m) * (C₁ * lam ^ (τ k - m + 1)) =
              C₁ * (lam ^ (τ k - m) * lam ^ (τ k - m + 1)) by ring,
              ← pow_add, show (τ k - m) + (τ k - m + 1) = 2 * (τ k - m) + 1 by omega, pow_succ']
            ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C₁ * lam * (1 / (1 - lam)) + C₂ * ((τ k : ℝ) * (max ρ lam) ^ (τ k)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (sum_Icc_lam_pow_two_mul_le hlam0 hlam1 (τ k))
              (mul_nonneg hC₁_nn hlam0))
            (mul_le_mul_of_nonneg_left (sum_Icc_lam_mul_rho_le hMix.rho_nonneg hlam0 (τ k)) hC₂_nn)
    _ = ((d : ℝ) ^ 2 * lam / (1 - lam) ^ 3) * (L₀ * G + 2 * L₂ * G ^ 2) * (η k / δ k ^ 2) +
          (2 * (d : ℝ) * G * M / δ k) * ((τ k : ℝ) * (max ρ lam) ^ (τ k)) := by
          dsimp [C₁, C₂]; field_simp [h1m_pos.ne', hδ.ne']

/-- Asymptotic upper bound on `I₂(t)` under parameterwise `L₀`-Lipschitz loss. -/
theorem termI2_le_of_lipschitzLoss [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L L₀ G ρ M η₀ δ₀ α β lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) (hLipLoss : HasLipschitzLoss ℓ L₀)
    (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hβ1 : β < 1 / 2) (hαβ_pos : 0 < 2 * α - 4 * β) (hαβ_lt : 2 * α - 4 * β < 1)
    {τ : ℕ → ℕ}
    (hτ_lb : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ k : ℝ))) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      termI2 P ℓ D δ η lam τ t ≤
        constC2Lip L₀ G L₂ η₀ δ₀ α β * ((d : ℝ) ^ 2 / (1 - lam) ^ 2) *
          Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
  intro δ η P
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam1
  let K : ℝ := (η₀ / δ₀ ^ 2) * (6 * (L₀ * G + L₂ * G ^ 2)) * ((d : ℝ) ^ 2 / (1 - lam) ^ 2)
  have hK_pos : 0 < K := by
    have hnum : 0 < L₀ * G + L₂ * G ^ 2 :=
      add_pos_of_pos_of_nonneg (mul_pos hLipLoss.pos hG.pos) (mul_nonneg hT.nonneg (sq_nonneg G))
    dsimp [K]; positivity
  let C_τ_auto : ℝ := if 0 < max ρ lam then 1 / Real.log (1 / max ρ lam) else 0
  let C₀_auto : ℝ := if 0 < max ρ lam then 4 / (Real.log (1 / max ρ lam) * Real.exp 1) else 0
  have hC_τ_auto : 0 ≤ C_τ_auto := by
    dsimp [C_τ_auto]; split_ifs with hpos
    · have hlog := Real.log_pos (one_lt_one_div hpos (max_lt hMix.rho_lt_one hlam1))
      positivity
    · exact le_rfl
  have hC₀_auto : 0 ≤ C₀_auto := by
    dsimp [C₀_auto]; split_ifs with hpos
    · have hlog := Real.log_pos (one_lt_one_div hpos (max_lt hMix.rho_lt_one hlam1))
      positivity
    · exact le_rfl
  let M₀ : ℝ := max 1 C₀_auto
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge1
  let C_τ : ℝ := C_τ_auto / M₀
  have hC_τ_nn : 0 ≤ C_τ := div_nonneg hC_τ_auto hM₀_pos.le
  let C_mix : ℝ := (2 * (d : ℝ) * G * M / δ₀) * M₀
  have hC_mix_nn : 0 ≤ C_mix := by
    dsimp [C_mix]; have := hG.nonneg; have := hMix.const_nonneg; positivity
  obtain ⟨t₀, ht₀⟩ := termI2_le_of_three_part_bound μ₀ hT hLip hG (η₀ := η₀) hδ₀ hlam1
    hαβ_pos hαβ_lt (τ := τ) (K := K) (C_quad := 0) (r_quad := 2 * β - α - 1)
    (C_mix := C_mix) (C_τ := C_τ) (r_mix := β - 1)
    hK_pos le_rfl (by linarith) hC_mix_nn hC_τ_nn (by linarith) fun k ⟨θ, z₀⟩ ↦ by
      have hsum := norm_sum_epochBiasDelta_of_lipschitzLoss_le hT hG hMix hLipLoss
        (τ := τ) (powerStepSize_pos hδ₀ β k) (powerStepSize_nonneg hη₀.le α k) hlam0 hlam1 θ z₀
      have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      have hpart1 : (1 - lam) *
          (((d : ℝ) ^ 2 * lam / (1 - lam) ^ 3) * (L₀ * G + 2 * L₂ * G ^ 2) *
            (powerStepSize η₀ α k / (powerStepSize δ₀ β k) ^ 2)) ≤
          (K / 3) * (1 + (k : ℝ)) ^ (2 * β - α) := by
        rw [powerStepSize_div_sq]
        have hLG : L₀ * G + 2 * L₂ * G ^ 2 ≤ 2 * (L₀ * G + L₂ * G ^ 2) := by
          linarith [mul_pos hLipLoss.pos hG.pos]
        have hnn1 : 0 ≤ L₀ * G + 2 * L₂ * G ^ 2 := by
          linarith [mul_pos hLipLoss.pos hG.pos, mul_nonneg hT.nonneg (sq_nonneg G)]
        have hcoef : (1 - lam) * (((d : ℝ) ^ 2 * lam / (1 - lam) ^ 3) *
            (L₀ * G + 2 * L₂ * G ^ 2) * (η₀ / δ₀ ^ 2)) ≤ K / 3 := by
          have h1 : (1 - lam) * ((d : ℝ) ^ 2 * lam / (1 - lam) ^ 3) =
              ((d : ℝ) ^ 2 / (1 - lam) ^ 2) * lam := by field_simp [h1m_pos.ne']
          calc
            (1 - lam) * (((d : ℝ) ^ 2 * lam / (1 - lam) ^ 3) *
                (L₀ * G + 2 * L₂ * G ^ 2) * (η₀ / δ₀ ^ 2))
                = (((d : ℝ) ^ 2 / (1 - lam) ^ 2) * lam) *
                    (L₀ * G + 2 * L₂ * G ^ 2) * (η₀ / δ₀ ^ 2) := by
                  rw [← mul_assoc, ← mul_assoc, h1]
            _ ≤ (((d : ℝ) ^ 2 / (1 - lam) ^ 2) * 1) *
                  (2 * (L₀ * G + L₂ * G ^ 2)) * (η₀ / δ₀ ^ 2) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (mul_le_mul_of_nonneg_left hlam1.le (by positivity))
                      hLG hnn1 (by positivity)) (by positivity)
            _ = K / 3 := by dsimp [K]; ring
        rw [show (1 - lam) * (((d : ℝ) ^ 2 * lam / (1 - lam) ^ 3) *
            (L₀ * G + 2 * L₂ * G ^ 2) * ((η₀ / δ₀ ^ 2) * (1 + (k : ℝ)) ^ (2 * β - α))) =
          ((1 - lam) * (((d : ℝ) ^ 2 * lam / (1 - lam) ^ 3) *
            (L₀ * G + 2 * L₂ * G ^ 2) * (η₀ / δ₀ ^ 2))) * (1 + (k : ℝ)) ^ (2 * β - α) by ring]
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      have hpart2 : (1 - lam) *
          ((2 * (d : ℝ) * G * M / powerStepSize δ₀ β k) *
            ((τ k : ℝ) * (max ρ lam) ^ (τ k))) ≤
          C_mix * (C_τ * Real.log (1 + (k : ℝ)) + 1) * (1 + (k : ℝ)) ^ (β - 1) := by
        have htau_auto := tau_mul_max_pow_tau_le_of_imp hMix.rho_nonneg hMix.rho_lt_one hlam1
          (hτ_lb k).1 (hτ_lb k).2
        have hlin : C_τ_auto * Real.log (1 + (k : ℝ)) + C₀_auto ≤
            M₀ * (C_τ * Real.log (1 + (k : ℝ)) + 1) := by
          have hM₀_eq : M₀ * (C_τ * Real.log (1 + (k : ℝ)) + 1) =
              C_τ_auto * Real.log (1 + (k : ℝ)) + M₀ := by
            dsimp [C_τ]; field_simp [hM₀_pos.ne']
          rw [hM₀_eq]
          exact add_le_add_right (le_max_right _ _) _
        have htau_prod : (τ k : ℝ) * (max ρ lam) ^ (τ k) ≤
            (M₀ * (C_τ * Real.log (1 + (k : ℝ)) + 1)) * (1 / (1 + (k : ℝ))) :=
          htau_auto.trans (mul_le_mul_of_nonneg_right hlin (by positivity))
        have hG_nn := hG.nonneg
        have hM_nn := hMix.const_nonneg
        rw [powerStepSize_apply, Real.rpow_neg hk_pos.le, div_mul_eq_div_div, div_inv_eq_mul]
        calc
          (1 - lam) * ((2 * (d : ℝ) * G * M / δ₀) * (1 + (k : ℝ)) ^ β *
              ((τ k : ℝ) * (max ρ lam) ^ (τ k)))
              ≤ 1 * ((2 * (d : ℝ) * G * M / δ₀) * (1 + (k : ℝ)) ^ β *
                  ((M₀ * (C_τ * Real.log (1 + (k : ℝ)) + 1)) * (1 / (1 + (k : ℝ))))) :=
                mul_le_mul (sub_le_self 1 hlam0)
                  (mul_le_mul_of_nonneg_left htau_prod (by positivity))
                  (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
                    (pow_nonneg (le_trans hMix.rho_nonneg (le_max_left ρ lam)) _))) zero_le_one
          _ = C_mix * (C_τ * Real.log (1 + (k : ℝ)) + 1) * (1 + (k : ℝ)) ^ (β - 1) := by
                rw [one_div, ← Real.rpow_neg_one, show (1 : ℝ) * ((2 * (d : ℝ) * G * M / δ₀) *
                  (1 + (k : ℝ)) ^ β * ((M₀ * (C_τ * Real.log (1 + (k : ℝ)) + 1)) *
                    (1 + (k : ℝ)) ^ (-1 : ℝ))) =
                  C_mix * (C_τ * Real.log (1 + (k : ℝ)) + 1) *
                    ((1 + (k : ℝ)) ^ β * (1 + (k : ℝ)) ^ (-1 : ℝ)) by dsimp [C_mix]; ring,
                  ← Real.rpow_add hk_pos, show β + (-1 : ℝ) = β - 1 by ring]
      refine (mul_le_mul_of_nonneg_left hsum h1m_pos.le).trans ?_
      rw [mul_add, zero_mul, add_zero]
      exact add_le_add hpart1 hpart2
  exact ⟨t₀, fun t ht ↦ (ht₀ t ht).trans_eq (by rw [constC2Lip_apply]; dsimp [K]; ring)⟩

omit [MeasurableSpace Z] in
/-- At `lam = 0` (`DFO(0)`), every pre-terminal inner iterate `epochIterate ... (m - 1)` for
`m ≤ τ` equals the epoch starting point `θ`. -/
theorem epochIterate_lam_zero_pred (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (δ η : ℝ)
    {τ m : ℕ} (hm : m ≤ τ) (θ u : EuclideanSpace ℝ (Fin d)) (z : ℕ → Z) :
    epochIterate ℓ δ η 0 τ θ u z (m - 1) = θ := by
  have haux : ∀ n < τ, epochIterate ℓ δ η 0 τ θ u z n = θ := by
    intro n hn; induction n with
    | zero => exact epochIterate_zero ℓ δ η 0 τ θ u z
    | succ n ih =>
      rw [epochIterate_succ, ih (by omega), zero_pow (by omega), mul_zero, zero_smul, sub_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact epochIterate_zero ℓ δ η 0 τ θ u z
  · exact haux (m - 1) (by omega)

/-- Conditional step-`m` bias bound at `lam = 0` (`DFO(0)`), without `HasLipschitzLoss`. -/
theorem norm_epochBiasDelta_lam_zero_le [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hG : HasBoundedLoss ℓ G) (hMix : HasGeometricMixing T D ρ M)
    {δ η : ℕ → ℝ} {τ : ℕ → ℕ} {k m : ℕ}
    (hδ : 0 < δ k) (hη : 0 ≤ η k) (_hm1 : 1 ≤ m) (hmτ : m ≤ τ k)
    (θ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    ‖epochBiasDelta hT ℓ hG.measurable_uncurry D δ η 0 τ k m (θ, z₀)‖ ≤
      2 * (d : ℝ) * G * M * ρ ^ m / δ k := by
  refine norm_epochBiasDelta_le_of_forall_sphere hT hG
    (measurable_perfRisk_of_mixing hT hG hMix z₀) hδ θ z₀ fun u ↦ ?_
  set uVec := (u : EuclideanSpace ℝ (Fin d))
  set Pu := innerTrajKernel hT ℓ hG.measurable_uncurry (δ k) (η k) 0 (τ k) (θ, u, z₀)
  have hcongr : (fun zSeq : ℕ → Z ↦
      onePointGradEst ℓ (δ k)
          (epochIterate ℓ (δ k) (η k) 0 (τ k) θ uVec zSeq (m - 1)) uVec (zSeq m) -
        ∫ z, onePointGradEst ℓ (δ k) θ uVec z ∂(D (θ + δ k • uVec))) =
      fun zSeq ↦ onePointGradEst ℓ (δ k) θ uVec (zSeq m) -
        ∫ z, onePointGradEst ℓ (δ k) θ uVec z ∂(D (θ + δ k • uVec)) :=
    funext fun zSeq ↦ by rw [epochIterate_lam_zero_pred ℓ (δ k) (η k) hmτ θ uVec zSeq]
  have h_est_int : Integrable (fun zSeq : ℕ → Z ↦ onePointGradEst ℓ (δ k) θ uVec (zSeq m)) Pu :=
    Integrable.of_bound (((measurable_onePointGradEst hG.measurable_uncurry (δ k)).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_pi_apply m)))
      ).aestronglyMeasurable) ((d : ℝ) * G / δ k)
      (Filter.Eventually.of_forall fun _ ↦ norm_onePointGradEst_sphere_le hδ (hG.abs_le _ _))
  rw [hcongr, integral_sub h_est_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hst := stationary_drift_norm_le hT hG hMix (lam := 0) hδ hη le_rfl zero_lt_one hmτ θ u z₀
  have hpow0 : (0 : ℝ) ^ (τ k - m + 1) = 0 := zero_pow (by omega)
  rwa [hpow0, mul_zero, zero_add] at hst

/-- Epoch-sum bias bound at `lam = 0` (`DFO(0)`). -/
theorem norm_sum_epochBiasDelta_lam_zero_le [NeZero d]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {G ρ M : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hG : HasBoundedLoss ℓ G) (hMix : HasGeometricMixing T D ρ M)
    {δ η : ℕ → ℝ} {τ : ℕ → ℕ} {k : ℕ}
    (hδ : 0 < δ k) (hη : 0 ≤ η k) (hτ1 : 1 ≤ τ k)
    (θ : EuclideanSpace ℝ (Fin d)) (z₀ : Z) :
    ‖∑ m ∈ Finset.Icc 1 (τ k),
        (0 : ℝ) ^ (τ k - m) •
          epochBiasDelta hT ℓ hG.measurable_uncurry D δ η 0 τ k m (θ, z₀)‖ ≤
      2 * (d : ℝ) * G * M * ρ ^ (τ k) / δ k := by
  have hsingle : ∑ m ∈ Finset.Icc 1 (τ k),
      (0 : ℝ) ^ (τ k - m) •
        epochBiasDelta hT ℓ hG.measurable_uncurry D δ η 0 τ k m (θ, z₀) =
      epochBiasDelta hT ℓ hG.measurable_uncurry D δ η 0 τ k (τ k) (θ, z₀) := by
    rw [Finset.sum_eq_single (τ k)]
    · rw [Nat.sub_self, pow_zero, one_smul]
    · intro m hm hne; rw [Finset.mem_Icc] at hm; rw [zero_pow (by omega), zero_smul]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hτ1, le_rfl⟩) hnot
  rw [hsingle]
  exact norm_epochBiasDelta_lam_zero_le hT hG hMix hδ hη hτ1 le_rfl θ z₀

/-- Asymptotic upper bound on `I₂(t)` at `lam = 0` (`DFO(0)`), without `HasLipschitzLoss` or any
upper bound on `τ k`. -/
theorem termI2_le_of_lam_zero [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G L₁ ρ M η₀ δ₀ α β : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G) (hL₁ : 0 ≤ L₁)
    (hMix : HasGeometricMixing T D ρ M)
    (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hβ1 : β < 1 / 2) (hαβ_pos : 0 < 2 * α - 4 * β) (hαβ_lt : 2 * α - 4 * β < 1)
    {τ : ℕ → ℕ}
    (hτ_lb : ∀ k, 1 ≤ τ k ∧
      (0 < ρ → Real.log (1 + (k : ℝ)) / Real.log (1 / ρ) ≤ (τ k : ℝ))) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      termI2 P ℓ D δ η 0 τ t ≤
        constC2 L G L₁ L₂ η₀ δ₀ α β * (d : ℝ) ^ 2 *
          Real.sqrt (avgGradNormSq P ℓ D δ η 0 τ t) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
  intro δ η P
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let K : ℝ := (η₀ / δ₀ ^ 2) *
    (6 * (L₁ * G ^ 2 + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ))) * (d : ℝ) ^ 2
  have hK_pos : 0 < K := by
    have hnum : 0 < L₁ * G ^ 2 + L₂ * G ^ 2 + Real.sqrt L * G ^ (3 / 2 : ℝ) :=
      add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hL₁ (sq_nonneg G))
        (mul_nonneg hT.nonneg (sq_nonneg G)))
        (mul_pos (Real.sqrt_pos.mpr hLip.pos) (Real.rpow_pos_of_pos hG.pos _))
    dsimp [K]; positivity
  let C_mix : ℝ := 2 * (d : ℝ) * G * M / δ₀
  have hC_mix_nn : 0 ≤ C_mix := by
    dsimp [C_mix]; have := hG.nonneg; have := hMix.const_nonneg; positivity
  obtain ⟨t₀, ht₀⟩ := termI2_le_of_three_part_bound μ₀ hT hLip hG (η₀ := η₀) hδ₀ zero_lt_one
    hαβ_pos hαβ_lt (τ := τ) (K := K) (C_quad := 0) (r_quad := 2 * β - α - 1)
    (C_mix := C_mix) (C_τ := 0) (r_mix := β - 1)
    hK_pos le_rfl (by linarith) hC_mix_nn le_rfl (by linarith) fun k ⟨θ, z₀⟩ ↦ by
      have hsum := norm_sum_epochBiasDelta_lam_zero_le hT hG hMix
        (powerStepSize_pos hδ₀ β k) (powerStepSize_nonneg hη₀.le α k) (hτ_lb k).1 θ z₀
      have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
      have hpow_rho : ρ ^ (τ k) ≤ 1 / (1 + (k : ℝ)) := by
        rcases eq_or_lt_of_le hMix.rho_nonneg with h0 | hpos
        · rw [← h0, zero_pow (by have := (hτ_lb k).1; omega)]; positivity
        · rw [one_div]
          exact pow_le_inv_of_log_div_le hMix.rho_nonneg hMix.rho_lt_one hk_pos
            (hτ_lb k).1 ((hτ_lb k).2 hpos)
      have hpart_mix : 2 * (d : ℝ) * G * M * ρ ^ (τ k) / powerStepSize δ₀ β k ≤
          C_mix * (1 + (k : ℝ)) ^ (β - 1) := by
        rw [powerStepSize_apply, Real.rpow_neg hk_pos.le, div_mul_eq_div_div, div_inv_eq_mul]
        calc
          (2 * (d : ℝ) * G * M * ρ ^ (τ k) / δ₀) * (1 + (k : ℝ)) ^ β
              = C_mix * (1 + (k : ℝ)) ^ β * ρ ^ (τ k) := by dsimp [C_mix]; ring
          _ ≤ C_mix * (1 + (k : ℝ)) ^ β * (1 / (1 + (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hpow_rho (by positivity)
          _ = C_mix * (1 + (k : ℝ)) ^ (β - 1) := by
                rw [one_div, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hk_pos,
                  show β + (-1 : ℝ) = β - 1 by ring]
      have h0_main : 0 ≤ (K / 3) * (1 + (k : ℝ)) ^ (2 * β - α) := by positivity
      simpa using (hsum.trans hpart_mix).trans (le_add_of_nonneg_left h0_main)
  exact ⟨t₀, fun t ht ↦ (ht₀ t ht).trans_eq (by rw [constC2_apply]; dsimp [K]; ring)⟩

end BoundTermI2

end Papers.arxiv_2310_05792
