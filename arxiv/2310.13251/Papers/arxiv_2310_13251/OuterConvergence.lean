module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13251.InnerConvergence

import Papers.arxiv_2310_13251.SwitchingVariant

/-!
# Outer-Loop Linear Convergence (`Theorem 2` and `Corollary 2`)

Outer-epoch linear contraction rates and convergence-ball radii for `Acc-Prox-CG-SARAH`
(Algorithm 1) and `Acc-Prox-CG-SARAH-RS` (Algorithm 2), both for general composite objectives
and under `τ₀`-gradient dominance, formalizing Section 4.4 of Wang and Peng,
*Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth Optimization* (`arXiv:2310.13251`,
`SCG.tex`).

## Main declarations

* `Papers.arxiv_2310_13251.scgXiPrime`: linear contraction factor `ξ' = τ₀ / ((m + 1) * η₁² * γ)`
  for `τ₀`-gradient dominant objectives (`Corollary 2`).
* `Papers.arxiv_2310_13251.alg2Radius_le_alg1Radius`,
  `Papers.arxiv_2310_13251.alg2Radius_lt_alg1Radius`,
  `Papers.arxiv_2310_13251.alg2Radius_pos`: strict and weak comparison `0 < Δ̄ ≤ Δ` between the
  deterministic-restart convergence radius `Δ̄` and the non-restarted radius `Δ` (`SCG.tex` line
  646).
* `Papers.arxiv_2310_13251.gradMapping_wTilde_eq_of_uniform_iterate`: under Appendix C's uniform
  inner-iterate draw `wTildeNext ω = w (K ω) ω` (`SCG.tex` line 1427, `w̃_s ∼ U({w_k^{(s)}})`),
  the outer-epoch output condition `hwTilde_succ` holds with equality.
* `Papers.arxiv_2310_13251.theorem2_alg1_of_grad_le_gradMapping`,
  `Papers.arxiv_2310_13251.theorem2_alg1_s1`,
  `Papers.arxiv_2310_13251.theorem2_alg1_smooth`,
  `Papers.arxiv_2310_13251.theorem2_alg2_of_grad_le_gradMapping`,
  `Papers.arxiv_2310_13251.theorem2_alg2_s1`,
  `Papers.arxiv_2310_13251.theorem2_alg2_uniform`,
  `Papers.arxiv_2310_13251.theorem2_alg2_smooth`: outer-loop linear contraction of expected
  squared gradient mapping norms to `Δ` (Algorithm 1) and `Δ̄` (Algorithm 2), for general
  composite objectives (under `𝔼[‖∇f(w̃_k)‖²] ≤ 𝔼[‖G_{η₂}(w̃_k)‖²]` on `1 ≤ k < s`, unconditionally
  at `s = 1`, and with `hwTilde_succ` discharged from uniform inner-iterate sampling) and for
  smooth non-composite objectives (`φ = 0`).
* `Papers.arxiv_2310_13251.corollary2_alg1`,
  `Papers.arxiv_2310_13251.corollary2_alg2`: unconditional outer-loop linear contraction of
  expected suboptimality `𝔼[P(w̃_s) - P(wStar)]` at rate `ξ'` under composite `τ₀`-gradient
  dominance (`IsGradientDominant`).

## Source correspondence

Read against `SCG.tex` (Section 4.4 and Appendix C):
* Appendix C, line 1427 (`\widetilde{w}_s \sim U(\{w_k^{(s)}\})`):
  `Papers.arxiv_2310_13251.gradMapping_wTilde_eq_of_uniform_iterate`,
  `Papers.arxiv_2310_13251.theorem2_alg2_uniform`.
* Section 4.4, Theorem 2 (`\label{theorem2}`,
  lines 594–640): `Papers.arxiv_2310_13251.theorem2_alg1_of_grad_le_gradMapping`,
  `Papers.arxiv_2310_13251.theorem2_alg1_s1`,
  `Papers.arxiv_2310_13251.theorem2_alg1_smooth`,
  `Papers.arxiv_2310_13251.theorem2_alg2_of_grad_le_gradMapping`,
  `Papers.arxiv_2310_13251.theorem2_alg2_s1`,
  `Papers.arxiv_2310_13251.theorem2_alg2_uniform`,
  `Papers.arxiv_2310_13251.theorem2_alg2_smooth`.
* Section 4.4, radius ordering remark (line 646):
  `Papers.arxiv_2310_13251.alg2Radius_le_alg1Radius`,
  `Papers.arxiv_2310_13251.alg2Radius_lt_alg1Radius`, `Papers.arxiv_2310_13251.alg2Radius_pos`.
* Section 4.4, Corollary 2 (`\label{corollary2}`, lines 664–705):
  `Papers.arxiv_2310_13251.scgXiPrime`, `Papers.arxiv_2310_13251.corollary2_alg1`,
  `Papers.arxiv_2310_13251.corollary2_alg2`.

## Source notes

1. In `SCG.tex` Section 4.4 (line 606), the deterministic-restart initial direction is written
   `d_0^{(s)} = v_0^{(s)}` instead of `d_0^{(s)} = -v_0^{(s)}` as defined in Algorithm 2 (line 362)
   and Appendix A (line 1238); `theorem2_alg2_smooth` and `corollary2_alg2` use the intended
   descent restart `d 0 = -∇f(w 0)`.
2. In `SCG.tex` Section 4.4 (line 630), telescoping across outer epochs in the proof of Theorem 2
   replaces `𝔼[‖∇f(w̃_{s-1})‖²]` by `𝔼[‖G_η(w̃_{s-1})‖²]`. In the smooth non-composite case `φ = 0`,
   `G_η = ∇f` identically (`theorem2_alg1_smooth`, `theorem2_alg2_smooth`); for general composite
   objectives `φ ≠ 0`, `theorem2_alg1_of_grad_le_gradMapping` and
   `theorem2_alg2_of_grad_le_gradMapping` state the required intermediate-epoch bound
   `𝔼[‖∇f(w̃_k)‖²] ≤ 𝔼[‖G_{η₂}(w̃_k)‖²]` for `1 ≤ k < s`, which holds vacuously at `s = 1`
   (`theorem2_alg1_s1`, `theorem2_alg2_s1`).
3. In `SCG.tex` Section 4.4 (lines 668 and 675), Corollary 2 writes `ε > 0` and `ϵ > 0` for the
   convergence radii `δ' / (1 - ξ')` and `δ'' / (1 - ξ')`; when `σ = 0` and `∇f(w̃_k) = 0` for all
   `k < s`, these radii equal `0`, so `corollary2_alg1` and `corollary2_alg2` require only `ξ' < 1`
   (which implies `0 ≤ ε`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### Gradient-dominant rate constant and convergence-radius comparisons -/

section RadiusAndRate

/-- Linear contraction rate `ξ' = τ₀ / ((m + 1) * η₁ ^ 2 * γ)` in Corollary 2 under
`τ₀`-gradient dominance. -/
@[expose] def scgXiPrime (m : ℕ) (τ₀ η₁ γ : ℝ) : ℝ := τ₀ / (((m : ℝ) + 1) * η₁ ^ 2 * γ)

/-- Defining formula for `Papers.arxiv_2310_13251.scgXiPrime`. -/
theorem scgXiPrime_def (m : ℕ) (τ₀ η₁ γ : ℝ) :
    scgXiPrime m τ₀ η₁ γ = τ₀ / (((m : ℝ) + 1) * η₁ ^ 2 * γ) := rfl

/-- Nonnegativity of `scgXiPrime` when `0 ≤ τ₀` and `0 ≤ γ`. -/
theorem scgXiPrime_nonneg (m : ℕ) {τ₀ γ : ℝ} (hτ : 0 ≤ τ₀) (hγ : 0 ≤ γ) (η₁ : ℝ) :
    0 ≤ scgXiPrime m τ₀ η₁ γ := by
  rw [scgXiPrime_def]; positivity

/-- Positivity of `scgXiPrime` when `0 < τ₀`, `η₁ ≠ 0`, and `0 < γ`. -/
theorem scgXiPrime_pos (m : ℕ) {τ₀ η₁ γ : ℝ} (hτ : 0 < τ₀) (hη₁ : η₁ ≠ 0) (hγ : 0 < γ) :
    0 < scgXiPrime m τ₀ η₁ γ := by
  rw [scgXiPrime_def]; positivity

/-- Algebraic identity `(τ₀ / 2) * (2 / ((m + 1) * γ * η₁ ^ 2)) = scgXiPrime m τ₀ η₁ γ`. -/
theorem half_mul_gap_coeff_eq_scgXiPrime (m : ℕ) (τ₀ η₁ γ : ℝ) :
    (τ₀ / 2) * (2 / (((m : ℝ) + 1) * γ * η₁ ^ 2)) = scgXiPrime m τ₀ η₁ γ := by
  rw [scgXiPrime_def]; ring

/-- Comparison `Δ̄ ≤ Δ` between the deterministic-restart radius `ξ * δ / (1 - ξ)` and the
non-restarted radius `ξ * (δ + C) / (1 - ξ)` (`SCG.tex` line 646). -/
theorem alg2Radius_le_alg1Radius {m : ℕ} {α βHat η₁ η₂ τ σ δ : ℝ} (hα : 0 ≤ α)
    (hβ0 : 0 ≤ βHat) (hβ1 : βHat ≤ 1) (hτ : 0 ≤ τ) (hxi1 : scgXi m α βHat η₁ η₂ < 1) :
    (scgXi m α βHat η₁ η₂ * δ) / (1 - scgXi m α βHat η₁ η₂) ≤
      (scgXi m α βHat η₁ η₂ * (δ + scgC α βHat τ σ)) / (1 - scgXi m α βHat η₁ η₂) := by
  have hxi0 : 0 ≤ scgXi m α βHat η₁ η₂ := scgXi_nonneg m hα (by linarith) η₁ η₂
  have hC : 0 ≤ scgC α βHat τ σ := scgC_nonneg hα hβ0 hβ1 hτ σ
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) hxi0) (sub_pos.2 hxi1).le

/-- Strict comparison `Δ̄ < Δ` when `0 < α`, `0 < βHat < 1`, `η₁ ≠ 0`, `0 ≤ τ`, `σ ≠ 0`, and
`ξ < 1` (`SCG.tex` line 646). -/
theorem alg2Radius_lt_alg1Radius {m : ℕ} {α βHat η₁ η₂ τ σ δ : ℝ} (hα : 0 < α)
    (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hη₁ : η₁ ≠ 0) (hτ : 0 ≤ τ) (hσ : σ ≠ 0)
    (hxi1 : scgXi m α βHat η₁ η₂ < 1) :
    (scgXi m α βHat η₁ η₂ * δ) / (1 - scgXi m α βHat η₁ η₂) <
      (scgXi m α βHat η₁ η₂ * (δ + scgC α βHat τ σ)) / (1 - scgXi m α βHat η₁ η₂) := by
  have hxi0 : 0 < scgXi m α βHat η₁ η₂ := scgXi_pos m hα hβ0 hβ1 hη₁ η₂
  have hC : 0 < scgC α βHat τ σ := scgC_pos hα hβ0 hβ1 hτ hσ
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hxi0) (sub_pos.2 hxi1)

/-- Positivity `0 < Δ̄` when `0 < δ`, `0 < α`, `0 < βHat < 1`, `η₁ ≠ 0`, and `ξ < 1`
(`SCG.tex` line 646). -/
theorem alg2Radius_pos {m : ℕ} {α βHat η₁ η₂ δ : ℝ} (hα : 0 < α) (hβ0 : 0 < βHat)
    (hβ1 : βHat < 1) (hη₁ : η₁ ≠ 0) (hδ : 0 < δ) (hxi1 : scgXi m α βHat η₁ η₂ < 1) :
    0 < (scgXi m α βHat η₁ η₂ * δ) / (1 - scgXi m α βHat η₁ η₂) := by
  have hxi0 : 0 < scgXi m α βHat η₁ η₂ := scgXi_pos m hα hβ0 hβ1 hη₁ η₂
  exact div_pos (mul_pos hxi0 hδ) (sub_pos.2 hxi1)

/-- Under Appendix C's uniform inner-iterate sampling `wTildeNext ω = w (K ω) ω`
(`SCG.tex` line 1427, `w̃_s ∼ U({w_k^{(s)}})`), where `K : Ω → Fin (m + 1)` is measurable,
uniformly distributed, and independent of the epoch squared gradient-mapping trajectory, the
outer-epoch output bound `hwTilde_succ` holds with equality. -/
theorem gradMapping_wTilde_eq_of_uniform_iterate {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℕ} {g : H → H} {φ : H → EReal} {η₂ : ℝ≥0} {w : ℕ → Ω → H} {wTildeNext : Ω → H}
    {K : Ω → Fin (m + 1)}
    (hwTilde : ∀ ω, wTildeNext ω = w (K ω) ω) (hK_meas : Measurable K)
    (hG_meas : ∀ k : Fin (m + 1),
      Measurable (fun ω ↦ ‖TauCeti.gradMapping g φ η₂ (w k ω)‖ ^ 2))
    (hindep : ProbabilityTheory.IndepFun K
      (fun ω (k : Fin (m + 1)) ↦ ‖TauCeti.gradMapping g φ η₂ (w k ω)‖ ^ 2) μ)
    (hunif : ∀ k : Fin (m + 1), μ.real {ω | K ω = k} = ((m : ℝ) + 1)⁻¹)
    (hInt : ∀ k ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ‖TauCeti.gradMapping g φ η₂ (w k ω)‖ ^ 2) μ) :
    ∫ ω, ‖TauCeti.gradMapping g φ η₂ (wTildeNext ω)‖ ^ 2 ∂μ =
      ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping g φ η₂ (w k ω)‖ ^ 2 ∂μ := by
  simp_rw [hwTilde]
  exact integral_uniform_iterate_eq (G := fun x ↦ ‖TauCeti.gradMapping g φ η₂ x‖ ^ 2)
    hK_meas hG_meas hindep hunif fun k ↦ hInt k (Finset.mem_range.2 k.isLt)

private lemma restart_init_and_dev {Ω H : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n s : ℕ} {c₂ : ℝ} {g : Fin n → H → H}
    {w d v : ℕ → ℕ → Ω → H} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hv0 : ∀ e < s, ∀ ω, v e 0 ω = TauCeti.finiteSumGrad g (w e 0 ω))
    (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -TauCeti.finiteSumGrad g (w e 0 ω)) :
    (∀ e < s, ∀ ω, -⟪v e 0 ω, d e 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v e 0 ω‖ ^ 2) ∧
      (∀ e < s, ∫ ω, |‖d e 0 ω‖ ^ 2 - ‖v e 0 ω‖ ^ 2| ∂μ ≤ (0 : ℝ) * (0 : ℝ) ^ 2) := by
  refine ⟨fun e he ω ↦ ?_, fun e he ↦ ?_⟩
  · rw [hd0 e he ω, ← hv0 e he ω, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    simpa using mul_le_mul_of_nonneg_right
      ((one_le_div (sub_pos.2 hc₂1)).2 (by linarith : 1 - c₂ ≤ 1)) (sq_nonneg _)
  · have hzero : (fun ω ↦ |‖d e 0 ω‖ ^ 2 - ‖v e 0 ω‖ ^ 2|) = 0 := by
      ext ω; simp [hd0 e he ω, hv0 e he ω]
    rw [hzero]; simp

end RadiusAndRate

/-! ### Outer-loop linear convergence (`Theorem 2` and `Corollary 2`) -/

section OuterLoop

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n b m s : ℕ} {L γ η₁ c₂ α βHat : ℝ} {η₂ : ℝ≥0} {f : Fin n → H → ℝ} {g : Fin n → H → H}
  {wStar : H} {wTilde : ℕ → Ω → H} {w y d v : ℕ → ℕ → Ω → H} {η : ℕ → ℕ → Ω → ℝ≥0}
  {β : ℕ → ℕ → Ω → ℝ} {B : ℕ → ℕ → Ω → Finset (Fin n)} {ℱ : ℕ → Filtration ℕ m₀}
  (hs : 0 < s) (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (hSmooth : HasAvgSmoothGrad L f g)
  (hγ : γ ∈ Set.Ioc 0 1) (hη₁ : 0 < η₁) (hParam : Thm1ParamCond n b m L γ (η₂ : ℝ))
  (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 < βHat) (hβ1 : βHat < 1)
  (hwTilde0 : ∀ e < s, ∀ ω, w e 0 ω = wTilde e ω)
  (hη_lo : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω, η₁ ≤ (η e k ω : ℝ))
  (hη_hi : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω, η e k ω ≤ η₂)
  (hw : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
    w e (k + 1) ω = scgMomentumStep γ (w e k ω) (y e k ω))
  (hd : ∀ e < s, ∀ k ∈ Finset.Icc 1 m, ∀ ω, d e k ω = -v e k ω + β e k ω • d e (k - 1) ω)
  (hv0 : ∀ e < s, ∀ ω, v e 0 ω = TauCeti.finiteSumGrad g (w e 0 ω))
  (hv_step : ∀ e < s, ∀ j < m, ∀ ω,
    v e (j + 1) ω = sarahGradUpdate g (B e (j + 1) ω) (w e j ω) (w e (j + 1) ω) (v e j ω))
  (hB : ∀ e < s, ∀ j < m, IsUniformMiniBatchGiven μ (ℱ e (j + 1)) b (B e (j + 1)))
  (hβ : ∀ e < s, ∀ k ∈ Finset.Icc 1 m, ∀ ω, |β e k ω| ≤ betaFR (v e (k - 1) ω) (v e k ω))
  (hv : ∀ e < s, ∀ k ∈ Finset.Icc 1 m, ∀ ω, ‖v e k ω‖ ^ 2 ≤ βHat * ‖v e (k - 1) ω‖ ^ 2)
  (hwolfe : ∀ e < s, ∀ k < m, ∀ ω, |⟪v e (k + 1) ω, d e k ω⟫_ℝ| ≤ -c₂ * ⟪v e k ω, d e k ω⟫_ℝ)
  (hw_meas : ∀ e < s, ∀ j ≤ m, StronglyMeasurable[ℱ e j] (w e j))
  (hv_meas : ∀ e < s, ∀ j < m, StronglyMeasurable[ℱ e (j + 1)] (v e j))
  (hw0_L2 : ∀ e < s, MemLp (w e 0) 2 μ) (hy_L2 : ∀ e < s, ∀ j ≤ m, MemLp (y e j) 2 μ)
  (hIntD : ∀ e < s, ∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖d e (k - 1) ω‖ ^ 2) μ)

include hs hb1 hbn hn2 hSmooth hγ hη₁ hParam hc₂0 hc₂1 hα hβ0 hβ1 hwTilde0 hη_lo hη_hi hw hd
  hv0 hv_step hB hβ hv hwolfe hw_meas hv_meas hw0_L2 hy_L2 hIntD

/-! #### Theorem 2: General composite & smooth outer-loop contraction -/

section Theorem2Alg1

variable {τ σ : ℝ} {h : ℕ → Ω → H} {φ : H → EReal}
  (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
  (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
  (hwStar : φ wStar ≠ ⊤ ∧
    IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)
  (hxi : scgXi m α βHat η₁ (η₂ : ℝ) < 1)
  (hwTilde_succ : ∀ e < s,
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
      ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2 ∂μ)
  (hw0 : ∀ e < s, ∀ ω, φ (w e 0 ω) ≠ ⊤)
  (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
    y e k ω = scgProxStep φ (η e k ω) (w e k ω) (d e k ω))
  (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -h e ω)
  (hinit : ∀ e < s, ∀ ω, -⟪v e 0 ω, d e 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v e 0 ω‖ ^ 2)
  (hdev : ∀ e < s, ∫ ω, |‖d e 0 ω‖ ^ 2 - ‖v e 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
  (hσ : ∀ e < s, ∫ ω, ‖TauCeti.finiteSumGrad g (w e 0 ω) - h e ω‖ ^ 2 ∂μ ≤ σ ^ 2)
  (hIntP0 : ∀ e < s, Integrable (fun ω ↦
    TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e 0 ω)) μ)
  (hIntPm : ∀ e < s, Integrable (fun ω ↦
    TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e (m + 1) ω)) μ)
  (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2) μ)
  (hIntH : ∀ e < s, Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w e 0 ω) - h e ω‖ ^ 2) μ)

include hφ hlsc hconv hwStar hxi hwTilde_succ hw0 hy hd0 hinit hdev hσ hIntP0 hIntPm hIntG hIntH

/-- Outer-loop linear convergence of `Acc-Prox-CG-SARAH` (`Algorithm 1`)
for general composite objectives `P = f + φ` under the intermediate-epoch gradient-mapping
comparison `𝔼[‖∇f(w̃_k)‖²] ≤ 𝔼[‖G_{η₂}(w̃_k)‖²]` for `1 ≤ k < s`. -/
theorem theorem2_alg1_of_grad_le_gradMapping
    (hgrad_le : ∀ k, 1 ≤ k → k < s →
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde k ω)‖ ^ 2 ∂μ ≤
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde k ω)‖ ^ 2 ∂μ) :
    let δMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne') fun k ↦
      ((1 - βHat) ^ 2 * (1 + βHat)) / (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ;
    let Δ := scgXi m α βHat η₁ (η₂ : ℝ) * (δMax + scgC α βHat τ σ) /
      (1 - scgXi m α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde s ω)‖ ^ 2 ∂μ - Δ ≤
      (scgXi m α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - Δ) := by
  dsimp only
  let ξ : ℝ := scgXi m α βHat η₁ (η₂ : ℝ)
  let δ : ℕ → ℝ := fun k ↦
    ((1 - βHat) ^ 2 * (1 + βHat)) / (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ
  let δMax : ℝ := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne') δ
  let a : ℕ → ℝ := fun k ↦ if k = 0 then ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ
    else ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde k ω)‖ ^ 2 ∂μ
  have hα0 : 0 ≤ α := ((phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα).le
  have hξ0 : 0 ≤ ξ := scgXi_nonneg m hα0 (by linarith) η₁ (η₂ : ℝ)
  have hrec : ∀ e < s, a (e + 1) ≤ ξ * (a e + (δMax + scgC α βHat τ σ)) := fun e he ↦ by
    have h1 := theorem1_alg1_gradMapping_upper (ℱ := ℱ e) hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1
      hη₁ (hw0 e he) (hη_lo e he) (hy e he) (hw e he) (hd e he) (hv0 e he) (hv_step e he)
      (hB e he) (hβ e he) (hv e he) (hw_meas e he) (hv_meas e he) (hw0_L2 e he) (hy_L2 e he)
      (hIntP0 e he) (hIntPm e he) (hIntD e he) hc₂0 hc₂1 hα hβ0 hγ hParam (hη_hi e he)
      (hd0 e he) (hwolfe e he) (hinit e he) (hdev e he) (hσ e he) (hIntG e he) (hIntH e he)
      hwStar
    simp_rw [hwTilde0 e he] at h1
    have hgap : (ξ * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde e ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ = ξ * δ e := by
      dsimp only [δ]; ring
    have hδ_le := mul_le_mul_of_nonneg_left (Finset.le_sup' δ (Finset.mem_range.2 he)) hξ0
    have hae : ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde e ω)‖ ^ 2 ∂μ ≤ a e := by
      rcases Nat.eq_zero_or_pos e with rfl | he_pos
      · simp [a]
      · simp only [a, he_pos.ne', ↓reduceIte]; exact hgrad_le e he_pos he
    have hae_mul := mul_le_mul_of_nonneg_left hae hξ0
    have hcomb := (hwTilde_succ e he).trans h1; rw [hgap] at hcomb
    rw [show a (e + 1) =
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ by
        simp [a]]
    linarith [show ξ * (a e + (δMax + scgC α βHat τ σ)) =
      ξ * a e + ξ * δMax + scgC α βHat τ σ * ξ by ring]
  have hmain := linear_recurrence_contraction hξ0 hxi hrec
  simpa [a, hs.ne'] using hmain

omit hs in
/-- Single-epoch (`s = 1`) outer-loop linear convergence of `Acc-Prox-CG-SARAH` (`Algorithm 1`)
for general composite objectives `P = f + φ`: when `s = 1`, the
epoch-start gradient-mapping comparison `hgrad_le` (which only applies to `1 ≤ k < s`) holds
vacuously and is not needed. -/
theorem theorem2_alg1_s1 (hs1 : s = 1) :
    let δMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 (by omega))
      (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ);
    let Δ := scgXi m α βHat η₁ (η₂ : ℝ) * (δMax + scgC α βHat τ σ) /
      (1 - scgXi m α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde s ω)‖ ^ 2 ∂μ - Δ ≤
      (scgXi m α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - Δ) := by
  subst hs1
  exact theorem2_alg1_of_grad_le_gradMapping zero_lt_one hb1 hbn hn2 hSmooth hγ hη₁ hParam hc₂0
    hc₂1 hα hβ0 hβ1 hwTilde0 hη_lo hη_hi hw hd hv0 hv_step hB hβ hv hwolfe hw_meas hv_meas hw0_L2
    hy_L2 hIntD hφ hlsc hconv hwStar hxi hwTilde_succ hw0 hy hd0 hinit hdev hσ hIntP0 hIntPm hIntG
    hIntH (fun k hk1 hks ↦ by omega)

end Theorem2Alg1

/-- Smooth non-composite (`φ = 0`) outer-loop linear convergence of `Acc-Prox-CG-SARAH`
(`Algorithm 1`), where `gradMapping` coincides with `finiteSumGrad`. -/
theorem theorem2_alg1_smooth {τ σ : ℝ} {h : ℕ → Ω → H} (hη₂ : 0 < η₂)
    (hwStar : ∀ x, TauCeti.finiteSumObj f wStar ≤ TauCeti.finiteSumObj f x)
    (hxi : scgXi m α βHat η₁ (η₂ : ℝ) < 1)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2 ∂μ)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
      y e k ω = w e k ω + (η e k ω : ℝ) • d e k ω)
    (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -h e ω)
    (hinit : ∀ e < s, ∀ ω, -⟪v e 0 ω, d e 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v e 0 ω‖ ^ 2)
    (hdev : ∀ e < s, ∫ ω, |‖d e 0 ω‖ ^ 2 - ‖v e 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hσ : ∀ e < s, ∫ ω, ‖TauCeti.finiteSumGrad g (w e 0 ω) - h e ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2) μ)
    (hIntH : ∀ e < s, Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w e 0 ω) - h e ω‖ ^ 2) μ) :
    let δMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne')
      (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.finiteSumObj f (wTilde k ω) - TauCeti.finiteSumObj f wStar) ∂μ);
    let Δ := scgXi m α βHat η₁ (η₂ : ℝ) * (δMax + scgC α βHat τ σ) /
      (1 - scgXi m α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde s ω)‖ ^ 2 ∂μ - Δ ≤
      (scgXi m α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - Δ) := by
  dsimp only
  have hconv : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} :=
    fun p hp q hq a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
      exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hgrad_eq : ∀ x,
      TauCeti.gradMapping (TauCeti.finiteSumGrad g) 0 η₂ x = TauCeti.finiteSumGrad g x :=
    fun x ↦ TauCeti.gradMapping_zero_regularizer (TauCeti.finiteSumGrad g) hη₂ x
  have hobj_eq : ∀ x,
      TauCeti.compositeObj (TauCeti.finiteSumObj f) 0 x = TauCeti.finiteSumObj f x :=
    fun x ↦ TauCeti.compositeObj_zero_right (TauCeti.finiteSumObj f) x
  simpa [hgrad_eq, hobj_eq] using theorem2_alg1_of_grad_le_gradMapping (φ := (0 : H → EReal))
    hs hb1 hbn hn2 hSmooth hγ hη₁ hParam hc₂0 hc₂1 hα hβ0 hβ1 hwTilde0 hη_lo hη_hi hw hd hv0
    hv_step hB hβ hv hwolfe hw_meas hv_meas hw0_L2 hy_L2 hIntD (TauCeti.isProper_coe (0 : H → ℝ))
    continuous_const.lowerSemicontinuous hconv
    ⟨by simp, fun x _ ↦ by simpa [hobj_eq] using hwStar x⟩
    hxi (fun e he ↦ by simpa [hgrad_eq] using hwTilde_succ e he) (fun _ _ _ ↦ by simp)
    (fun e he k hk ω ↦ by rw [scgProxStep_zero_regularizer]; exact hy e he k hk ω)
    hd0 hinit hdev hσ (fun e he ↦ by simpa [hobj_eq] using hIntP0 e he)
    (fun e he ↦ by simpa [hobj_eq] using hIntPm e he)
    (fun e he k hk ↦ by simpa [hgrad_eq] using hIntG e he k hk) hIntH
    (fun k _ _ ↦ by simp [hgrad_eq])

/-- Outer-loop linear convergence of `Acc-Prox-CG-SARAH-RS` (`Algorithm 2`)
with deterministic restart `d 0 = -∇f(w 0)` and zero noise radius (`Δ̄ = ξ * δ / (1 - ξ)`) for
general composite objectives under `𝔼[‖∇f(w̃_k)‖²] ≤ 𝔼[‖G_{η₂}(w̃_k)‖²]` for `1 ≤ k < s`. -/
theorem theorem2_alg2_of_grad_le_gradMapping {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hwStar : φ wStar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)
    (hxi : scgXi m α βHat η₁ (η₂ : ℝ) < 1)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2 ∂μ)
    (hw0 : ∀ e < s, ∀ ω, φ (w e 0 ω) ≠ ⊤)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
      y e k ω = scgProxStep φ (η e k ω) (w e k ω) (d e k ω))
    (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -TauCeti.finiteSumGrad g (w e 0 ω))
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2) μ)
    (hgrad_le : ∀ k, 1 ≤ k → k < s →
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde k ω)‖ ^ 2 ∂μ ≤
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde k ω)‖ ^ 2 ∂μ) :
    let δMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne') fun k ↦
      ((1 - βHat) ^ 2 * (1 + βHat)) / (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ;
    let ΔBar := scgXi m α βHat η₁ (η₂ : ℝ) * δMax / (1 - scgXi m α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde s ω)‖ ^ 2 ∂μ - ΔBar ≤
      (scgXi m α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔBar) := by
  obtain ⟨hinit, hdev⟩ := restart_init_and_dev (μ := μ) hc₂0 hc₂1 hv0 hd0
  have h1 := theorem2_alg1_of_grad_le_gradMapping (τ := 0) (σ := 0)
    (h := fun e ω ↦ TauCeti.finiteSumGrad g (w e 0 ω)) hs hb1 hbn hn2 hSmooth hγ hη₁ hParam
    hc₂0 hc₂1 hα hβ0 hβ1 hwTilde0 hη_lo hη_hi hw hd hv0 hv_step hB hβ hv hwolfe hw_meas hv_meas
    hw0_L2 hy_L2 hIntD hφ hlsc hconv hwStar hxi hwTilde_succ hw0 hy hd0 hinit hdev
    (fun _ _ ↦ by simp) hIntP0 hIntPm hIntG (fun _ _ ↦ by simp) hgrad_le
  simpa [scgC_def] using h1

omit hs in
/-- Single-epoch (`s = 1`) outer-loop linear convergence of `Acc-Prox-CG-SARAH-RS` (`Algorithm
2`) for general composite objectives `P = f + φ`, requiring no `hgrad_le`
hypothesis. -/
theorem theorem2_alg2_s1 (hs1 : s = 1) {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hwStar : φ wStar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)
    (hxi : scgXi m α βHat η₁ (η₂ : ℝ) < 1)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2 ∂μ)
    (hw0 : ∀ e < s, ∀ ω, φ (w e 0 ω) ≠ ⊤)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
      y e k ω = scgProxStep φ (η e k ω) (w e k ω) (d e k ω))
    (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -TauCeti.finiteSumGrad g (w e 0 ω))
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2) μ) :
    let δMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 (by omega))
      (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ);
    let ΔBar := scgXi m α βHat η₁ (η₂ : ℝ) * δMax / (1 - scgXi m α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde s ω)‖ ^ 2 ∂μ - ΔBar ≤
      (scgXi m α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔBar) := by
  subst hs1
  exact theorem2_alg2_of_grad_le_gradMapping zero_lt_one hb1 hbn hn2 hSmooth hγ hη₁ hParam hc₂0
    hc₂1 hα hβ0 hβ1 hwTilde0 hη_lo hη_hi hw hd hv0 hv_step hB hβ hv hwolfe hw_meas hv_meas hw0_L2
    hy_L2 hIntD hφ hlsc hconv hwStar hxi hwTilde_succ hw0 hy hd0 hIntP0 hIntPm hIntG
    (fun k hk1 hks ↦ by omega)

/-- Uniformly sampled outer-loop linear convergence of `Acc-Prox-CG-SARAH-RS` (`Algorithm 2`),
automatically discharging `hwTilde_succ` from uniform independent
inner-iterate sampling `wTilde (e + 1) ω = w e (K e ω) ω` (`SCG.tex` line 1427) via
`gradMapping_wTilde_eq_of_uniform_iterate`. -/
theorem theorem2_alg2_uniform {φ : H → EReal} {K : ℕ → Ω → Fin (m + 1)}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hwStar : φ wStar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)
    (hxi : scgXi m α βHat η₁ (η₂ : ℝ) < 1)
    (hwTilde_unif : ∀ e < s, ∀ ω, wTilde (e + 1) ω = w e (K e ω) ω)
    (hK_meas : ∀ e < s, Measurable[m₀] (K e))
    (hG_meas : ∀ e < s, ∀ k : Fin (m + 1), Measurable[m₀]
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2))
    (hindep : ∀ e < s, ProbabilityTheory.IndepFun (K e)
      (fun ω (k : Fin (m + 1)) ↦
        ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2) μ)
    (hunif : ∀ e < s, ∀ k : Fin (m + 1), μ.real {ω | K e ω = k} = ((m : ℝ) + 1)⁻¹)
    (hw0 : ∀ e < s, ∀ ω, φ (w e 0 ω) ≠ ⊤)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
      y e k ω = scgProxStep φ (η e k ω) (w e k ω) (d e k ω))
    (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -TauCeti.finiteSumGrad g (w e 0 ω))
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2) μ)
    (hgrad_le : ∀ k, 1 ≤ k → k < s →
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde k ω)‖ ^ 2 ∂μ ≤
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde k ω)‖ ^ 2 ∂μ) :
    let δMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne') fun k ↦
      ((1 - βHat) ^ 2 * (1 + βHat)) / (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ;
    let ΔBar := scgXi m α βHat η₁ (η₂ : ℝ) * δMax / (1 - scgXi m α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde s ω)‖ ^ 2 ∂μ - ΔBar ≤
      (scgXi m α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔBar) := by
  have hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2 ∂μ :=
    fun e he ↦ (@gradMapping_wTilde_eq_of_uniform_iterate Ω H m₀ μ _ _ m
      (TauCeti.finiteSumGrad g) φ η₂ (w e) (wTilde (e + 1)) (K e)
      (hwTilde_unif e he) (hK_meas e he) (hG_meas e he) (hindep e he) (hunif e he)
      (hIntG e he)).le
  exact theorem2_alg2_of_grad_le_gradMapping hs hb1 hbn hn2 hSmooth hγ hη₁ hParam hc₂0 hc₂1 hα
    hβ0 hβ1 hwTilde0 hη_lo hη_hi hw hd hv0 hv_step hB hβ hv hwolfe hw_meas hv_meas hw0_L2 hy_L2
    hIntD hφ hlsc hconv hwStar hxi hwTilde_succ hw0 hy hd0 hIntP0 hIntPm hIntG hgrad_le

/-- Smooth non-composite (`φ = 0`) outer-loop linear convergence of `Acc-Prox-CG-SARAH-RS`
(`Algorithm 2`). -/
theorem theorem2_alg2_smooth (hη₂ : 0 < η₂)
    (hwStar : ∀ x, TauCeti.finiteSumObj f wStar ≤ TauCeti.finiteSumObj f x)
    (hxi : scgXi m α βHat η₁ (η₂ : ℝ) < 1)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2 ∂μ)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
      y e k ω = w e k ω + (η e k ω : ℝ) • d e k ω)
    (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -TauCeti.finiteSumGrad g (w e 0 ω))
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2) μ) :
    let δMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne')
      (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) *
        ∫ ω, (TauCeti.finiteSumObj f (wTilde k ω) - TauCeti.finiteSumObj f wStar) ∂μ);
    let ΔBar := scgXi m α βHat η₁ (η₂ : ℝ) * δMax / (1 - scgXi m α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde s ω)‖ ^ 2 ∂μ - ΔBar ≤
      (scgXi m α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔBar) := by
  obtain ⟨hinit, hdev⟩ := restart_init_and_dev (μ := μ) hc₂0 hc₂1 hv0 hd0
  have h1 := theorem2_alg1_smooth (τ := 0) (σ := 0)
    (h := fun e ω ↦ TauCeti.finiteSumGrad g (w e 0 ω)) hs hb1 hbn hn2 hSmooth hγ hη₁ hParam
    hc₂0 hc₂1 hα hβ0 hβ1 hwTilde0 hη_lo hη_hi hw hd hv0 hv_step hB hβ hv hwolfe hw_meas hv_meas
    hw0_L2 hy_L2 hIntD hη₂ hwStar hxi hwTilde_succ hy hd0 hinit hdev (fun _ _ ↦ by simp) hIntP0
    hIntPm hIntG (fun _ _ ↦ by simp)
  simpa [scgC_def] using h1

/-! #### Corollary 2: Linear convergence under `τ₀`-gradient dominance -/

section Corollary2

variable {τ₀ : ℝ} {φ : H → EReal}
  (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
  (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
  (hwStar : IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar)
  (hDom : IsGradientDominant (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) φ τ₀ wStar)
  (hxi' : scgXiPrime m τ₀ η₁ γ < 1)
  (hwTilde_dom : ∀ k ≤ s, ∀ ω, φ (wTilde k ω) ≠ ⊤)
  (hwTilde_succ : ∀ e < s,
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
      ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2 ∂μ)
  (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
    y e k ω = scgProxStep φ (η e k ω) (w e k ω) (d e k ω))
  (hIntP0 : ∀ e < s, Integrable (fun ω ↦
    TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e 0 ω)) μ)
  (hIntPm : ∀ e < s, Integrable (fun ω ↦
    TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e (m + 1) ω)) μ)
  (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2) μ)
  (hIntGap : ∀ k ≤ s, Integrable (fun ω ↦
    TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) μ)
  (hIntGradMap : ∀ e < s, Integrable
    (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2) μ)

include hφ hlsc hconv hwStar hDom hxi' hwTilde_dom hwTilde_succ hy hIntP0 hIntPm hIntG hIntGap
  hIntGradMap

/-- Unconditional outer-loop linear convergence of `Acc-Prox-CG-SARAH` (`Algorithm 1`) in
expected suboptimality `𝔼[P(w̃_s) - P(wStar)]` at rate
`ξ' = τ₀ / ((m + 1) * η₁² * γ)` for `τ₀`-gradient dominant composite objectives. -/
theorem corollary2_alg1 {τ σ : ℝ} {h : ℕ → Ω → H} (hη₂ : 0 < η₂)
    (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -h e ω)
    (hinit : ∀ e < s, ∀ ω, -⟪v e 0 ω, d e 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v e 0 ω‖ ^ 2)
    (hdev : ∀ e < s, ∫ ω, |‖d e 0 ω‖ ^ 2 - ‖v e 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hσ : ∀ e < s, ∫ ω, ‖TauCeti.finiteSumGrad g (w e 0 ω) - h e ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hIntH : ∀ e < s, Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w e 0 ω) - h e ω‖ ^ 2) μ) :
    let ξ : ℝ := scgXi m α βHat η₁ (η₂ : ℝ);
    let δ'Max := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne')
      (fun k ↦ (τ₀ * ξ / 2) *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde k ω)‖ ^ 2 ∂μ + scgC α βHat τ σ));
    let ε := δ'Max / (1 - scgXiPrime m τ₀ η₁ γ);
    ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde s ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ ≤
      (scgXiPrime m τ₀ η₁ γ) ^ s *
        (∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ - ε) + ε := by
  dsimp only
  let ξ : ℝ := scgXi m α βHat η₁ (η₂ : ℝ)
  let ξ' : ℝ := scgXiPrime m τ₀ η₁ γ
  let δ' : ℕ → ℝ := fun k ↦
    (τ₀ * ξ / 2) * (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde k ω)‖ ^ 2 ∂μ + scgC α βHat τ σ)
  let δ'Max : ℝ := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne') δ'
  let ε : ℝ := δ'Max / (1 - ξ')
  let a : ℕ → ℝ := fun k ↦
    ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ
  have hξ'0 : 0 ≤ ξ' := scgXiPrime_nonneg m hDom.pos.le hγ.1.le η₁
  have h1ξ' : 1 - ξ' ≠ 0 := (sub_pos.2 hxi').ne'
  have hrec : ∀ e < s, a (e + 1) ≤ ξ' * a e + δ'Max := fun e he ↦ by
    have hw0e : ∀ ω, φ (w e 0 ω) ≠ ⊤ := fun ω ↦ by
      rw [hwTilde0 e he ω]; exact hwTilde_dom e he.le ω
    have h1 := theorem1_alg1_gradMapping_upper (ℱ := ℱ e) hb1 hbn hn2 hSmooth hφ hlsc hconv hβ1
      hη₁ hw0e (hη_lo e he) (hy e he) (hw e he) (hd e he) (hv0 e he) (hv_step e he) (hB e he)
      (hβ e he) (hv e he) (hw_meas e he) (hv_meas e he) (hw0_L2 e he) (hy_L2 e he) (hIntP0 e he)
      (hIntPm e he) (hIntD e he) hc₂0 hc₂1 hα hβ0 hγ hParam (hη_hi e he) (hd0 e he)
      (hwolfe e he) (hinit e he) (hdev e he) (hσ e he) (hIntG e he) (hIntH e he)
      ⟨hDom.wStar_ne_top, hwStar⟩
    simp_rw [hwTilde0 e he] at h1
    have hdom_int : a (e + 1) ≤ (τ₀ / 2) *
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono (hIntGap (e + 1) (Nat.succ_le_of_lt he))
        ((hIntGradMap e he).const_mul (τ₀ / 2))
        (fun ω ↦ hDom.le (hwTilde_dom (e + 1) (Nat.succ_le_of_lt he) ω) hη₂)
    have hstep : a (e + 1) ≤ ξ' * a e + δ' e := by
      have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
      have hg := scgXi_mul_gap_coeff m (η₂ := (η₂ : ℝ)) hα0.ne' hβ0.ne' hβ1.ne (by linarith)
        hη₁.ne' hγ.1.ne'
      have hgap : (scgXi m α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) = 2 / (((m : ℝ) + 1) * γ * η₁ ^ 2) := by
        rw [← hg]; ring
      have hmul := mul_le_mul_of_nonneg_left ((hwTilde_succ e he).trans h1)
        (div_nonneg hDom.pos.le zero_le_two)
      have hrhs : (τ₀ / 2) *
          ((scgXi m α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2 * (1 + βHat)) /
              (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2) * a e +
            ξ * ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde e ω)‖ ^ 2 ∂μ +
            scgC α βHat τ σ * ξ) = ξ' * a e + δ' e := by
        dsimp only [ξ', δ', a]
        rw [hgap, ← half_mul_gap_coeff_eq_scgXiPrime m τ₀ η₁ γ]
        ring
      exact hdom_int.trans (hmul.trans_eq hrhs)
    exact hstep.trans (add_le_add_right (Finset.le_sup' δ' (Finset.mem_range.2 he)) _)
  have hξ'_ne : ξ' ≠ 0 := (scgXiPrime_pos m hDom.pos hη₁.ne' hγ.1).ne'
  have ha_rec : ∀ e < s, a (e + 1) ≤ ξ' * (a e + δ'Max / ξ') := fun e he ↦ by
    have hmul : ξ' * (a e + δ'Max / ξ') = ξ' * a e + δ'Max := by
      rw [mul_add, mul_div_cancel₀ _ hξ'_ne]
    exact (hrec e he).trans_eq hmul.symm
  have hpow := linear_recurrence_contraction hξ'0 hxi' ha_rec
  have hε_eq : ξ' * (δ'Max / ξ') / (1 - ξ') = ε := by
    rw [mul_div_cancel₀ _ hξ'_ne]
  rw [hε_eq] at hpow
  linarith

/-- Unconditional outer-loop linear convergence of `Acc-Prox-CG-SARAH-RS` (`Algorithm 2`) in
expected suboptimality `𝔼[P(w̃_s) - P(wStar)]` at rate
`ξ' = τ₀ / ((m + 1) * η₁² * γ)` for `τ₀`-gradient dominant composite objectives, with smaller
convergence radius `ϵ = δ''Max / (1 - ξ') ≤ ε`. -/
theorem corollary2_alg2 (hη₂ : 0 < η₂)
    (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -TauCeti.finiteSumGrad g (w e 0 ω)) :
    let ξ : ℝ := scgXi m α βHat η₁ (η₂ : ℝ);
    let δ''Max := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne')
      (fun k ↦ (τ₀ * ξ / 2) * ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde k ω)‖ ^ 2 ∂μ);
    let ϵ := δ''Max / (1 - scgXiPrime m τ₀ η₁ γ);
    ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde s ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ ≤
      (scgXiPrime m τ₀ η₁ γ) ^ s *
        (∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ - ϵ) + ϵ := by
  obtain ⟨hinit, hdev⟩ := restart_init_and_dev (μ := μ) hc₂0 hc₂1 hv0 hd0
  have h1 := corollary2_alg1 (τ := 0) (σ := 0)
    (h := fun e ω ↦ TauCeti.finiteSumGrad g (w e 0 ω)) hs hb1 hbn hn2 hSmooth hγ hη₁ hParam
    hc₂0 hc₂1 hα hβ0 hβ1 hwTilde0 hη_lo hη_hi hw hd hv0 hv_step hB hβ hv hwolfe hw_meas hv_meas
    hw0_L2 hy_L2 hIntD hφ hlsc hconv hwStar hDom hxi' hwTilde_dom hwTilde_succ hy hIntP0 hIntPm
    hIntG hIntGap hIntGradMap hη₂ hd0 hinit hdev (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  simpa [scgC_def] using h1

end Corollary2

end OuterLoop

end Papers.arxiv_2310_13251

end

end
