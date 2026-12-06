module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15757.HybridFactorization
public import Papers.arxiv_2312_15757.StreamwiseWMMSE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bisection Stream Selection and Alternating WMMSE-TS Algorithm

This module formalizes the closed-form stream activation rule (Eq. `(31)`), one-dimensional
Bisection search (`Algorithm 1`), and alternating `WMMSE-TS` algorithm (`Algorithm 2`) from
Sections 3.B.3–3.C (`L359`–`410`) of Zhang–Liu–Wang–Chen–Quek,
*"Dynamic MIMO Architecture Design for Near-Field Communications"* (`arXiv:2312.15757v1`). All
results are proved under standard Lean axioms.

## Main declarations

- **Optimal stream selection & joint optimality (Eq. `(31)`)**:
  `optimalStreamSelection`, `optimalStreamSelection_minimizes`,
  `jointStreamwiseLagrangian_optimal`.
- **Algorithm 1 (`Bisection`)**:
  `bisectionPowerSum`, `bisectionPowerSum_antitone`, `BisectionState`, `bisectionStep`,
  `runBisection`, `bisectionStep_bracket`, `runBisection_width`.
- **Algorithm 2 (`WMMSE-TS`)**:
  `WmmseTsState`, `wmmseTsZStep`, `wmmseTsGammaStep`, `wmmseTsBeamformerStep`,
  `wmmseTsBeamformerStep_sel_eq_evd`,
  `totalTransmitPower_wmmseTsBeamformerStep_eq_bisectionPowerSum`,
  `wmmseTsBisectionBeamformerStep`, `wmmseTsOuterStep`, `wmmseTsOuterStepBisection`,
  `extractContinuousHybrid`, `wmmseTs_z_gamma_monotone`,
  `wmmseTsOuterStepBisection_gamma_posDef`, `wmmseTs_objective_bounded`,
  `bisectionBracket_witness`.

## Source correspondence

- `NF_MIIMO.tex` (`arXiv:2312.15757v1`, Sections 3.B.3–3.C):
  - Closed-form stream selection rule `T_k^{[j,j]}` (Eq. `(31)`, `L361`–`366`):
    `optimalStreamSelection`, `optimalStreamSelection_minimizes`,
    `jointStreamwiseLagrangian_optimal`.
  - Algorithm 1 (`Bisection`, `L370`–`388`) and Algorithm 2 (`WMMSE-TS`, `L397`–`410`):
    `bisectionPowerSum`, `bisectionPowerSum_antitone`, `BisectionState`, `bisectionStep`,
    `runBisection`, `bisectionStep_bracket`, `runBisection_width`, `WmmseTsState`,
    `wmmseTsOuterStep`, `wmmseTsOuterStepBisection`, `extractContinuousHybrid`,
    `wmmseTs_z_gamma_monotone`, `wmmseTs_objective_bounded`.

## Source notes and errata

- As documented in `README.md#formalization-notes`, Eq. `(31)` minimizes the `(P2.5)` objective
  at fixed `w̄^*(ξ)` rather than the power-penalized Lagrangian, so a single `(Wbar, T)` update
  can increase `beamformerSubproblemObj` (see `ErrataWitnesses.lean`), while `(Z, Γ)` updates
  are unconditionally non-decreasing (`wmmseTs_z_gamma_monotone`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_15757

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Closed-Form Data-Selection Rule `T_k^{[j,j]}` (Eq. `(31)`) and Joint Optimality -/

section OptimalSelection

/-- Closed-form binary data-stream selection rule `T_k^{[j,j]}` in Eq. `(31)`:
activates stream `(j, k)` (`1`) iff `β μ C_{j,k}(ξ) + (1 - β)(P_{RF} + 2 M_t P_A) < 0`. -/
@[nolint defsWithUnderscore]
def optimalStreamSelection (mt : ℕ) (β μ pRF pA C : ℝ) : Fin 2 :=
  if β * μ * C + (1 - β) * (pRF + 2 * (mt : ℝ) * pA) < 0 then 1 else 0

theorem optimalStreamSelection_def (mt : ℕ) (β μ pRF pA C : ℝ) :
    optimalStreamSelection mt β μ pRF pA C =
      if β * μ * C + (1 - β) * (pRF + 2 * (mt : ℝ) * pA) < 0 then 1 else 0 := by rfl

/-- **Stream-selection optimality (Eq. `(31)`)**: `optimalStreamSelection` minimizes
`t ↦ t * (β μ C + (1 - β)(P_{RF} + 2 M_t P_A))` over `t ∈ {0, 1}`. -/
theorem optimalStreamSelection_minimizes (mt : ℕ) (β μ pRF pA C : ℝ) (t : Fin 2) :
    ((optimalStreamSelection mt β μ pRF pA C : ℕ) : ℝ) *
        (β * μ * C + (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) ≤
      ((t : ℕ) : ℝ) * (β * μ * C + (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by
  rw [optimalStreamSelection_def]
  split_ifs with hlt <;> fin_cases t <;> simp <;> linarith

/-- **Joint optimality of `(w̄^*(ξ), T^*(ξ))` for `(P2.5)` (Eqs. `(28)`–`(31)`)**: for `0 < ξ`,
`0 ≤ β`, `0 ≤ μ`, and `Γ_k ⪰ 0`,
1. `sel^*` minimizes `beamformerSubproblemObj` at `W^*` over all `sel`, and
2. `W^*` minimizes the `(P2.5)` Lagrangian at `sel^*` over all `Wbar`. -/
theorem jointStreamwiseLagrangian_optimal {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (Γ Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ)
    (hΓ : ∀ k : Fin K, (Γ k).PosSemidef)
    {σSq μ β pRF pA ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ β) (hμ : 0 ≤ μ)
    (Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ) (sel : Fin K → Fin mr → Fin 2) :
    let A := channelWeightGram H Z Γ
    let hA := channelWeightGram_posSemidef H Z Γ hΓ
    let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
    let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
    let Wstar : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun k ↦
      Matrix.of fun m j ↦ optimalStreamBeamformer A (streamMatchedVec H Z Γ k j) ξ m
    let selStar : Fin K → Fin mr → Fin 2 := fun k j ↦
      optimalStreamSelection mt β μ pRF pA
        (streamContribution J (evdProjEnergy G (streamMatchedVec H Z Γ k j)) ξ)
    beamformerSubproblemObj H Wstar Γ Z selStar σSq μ β pRF pA ≤
        beamformerSubproblemObj H Wstar Γ Z sel σSq μ β pRF pA ∧
      beamformerSubproblemObj H Wstar Γ Z selStar σSq μ β pRF pA +
          β * μ * ξ * totalTransmitPower (fun k ↦ Wstar k * binaryDiagMatrix (selStar k)) ≤
        beamformerSubproblemObj H Wbar Γ Z selStar σSq μ β pRF pA +
          β * μ * ξ * totalTransmitPower (fun k ↦ Wbar k * binaryDiagMatrix (selStar k)) := by
  dsimp only
  let A := channelWeightGram H Z Γ
  let hA := channelWeightGram_posSemidef H Z Γ hΓ
  let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
  let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
  let Wstar : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun k ↦
    Matrix.of fun m j ↦ optimalStreamBeamformer A (streamMatchedVec H Z Γ k j) ξ m
  let selStar : Fin K → Fin mr → Fin 2 := fun k j ↦
    optimalStreamSelection mt β μ pRF pA
      (streamContribution J (evdProjEnergy G (streamMatchedVec H Z Γ k j)) ξ)
  have hΓ_herm : ∀ k : Fin K, (Γ k).IsHermitian := fun k ↦ (hΓ k).isHermitian
  have hWstar_eval : ∀ k j,
      (star (fun m ↦ Wstar k m j) ⬝ᵥ (A *ᵥ (fun m ↦ Wstar k m j))).re -
        2 * (star (fun m ↦ Wstar k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re =
        streamContribution J (evdProjEnergy G (streamMatchedVec H Z Γ k j)) ξ := by
    intro k j
    rw [streamContribution_def]
    exact quadratic_sub_two_re_optimalStreamBeamformer_eq_evd hA (streamMatchedVec H Z Γ k j) hξ
  constructor
  · rw [beamformerSubproblemObj_eq_streamwise H Wstar Γ Z hΓ_herm selStar,
      beamformerSubproblemObj_eq_streamwise H Wstar Γ Z hΓ_herm sel]
    refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) _
    have hk := hWstar_eval k j
    dsimp only [Wstar] at hk ⊢
    rw [hk]
    exact optimalStreamSelection_minimizes mt β μ pRF pA _ (sel k j)
  · rw [beamformerSubproblemObj_eq_streamwise H Wstar Γ Z hΓ_herm selStar,
      beamformerSubproblemObj_eq_streamwise H Wbar Γ Z hΓ_herm selStar,
      totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise Wstar selStar,
      totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise Wbar selStar]
    have hrearr : ∀ W : Fin K → Matrix (Fin mt) (Fin mr) ℂ,
        (β * μ * (∑ k : Fin K, (Γ k * (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k))).trace.re) +
          ∑ k : Fin K, ∑ j : Fin mr, ((selStar k j : ℕ) : ℝ) *
            (β * μ *
              ((star (fun m ↦ W k m j) ⬝ᵥ (A *ᵥ (fun m ↦ W k m j))).re -
                2 * (star (fun m ↦ W k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re) +
              (1 - β) * (pRF + 2 * (mt : ℝ) * pA))) +
        β * μ * ξ *
          (∑ k : Fin K, ∑ j : Fin mr, ((selStar k j : ℕ) : ℝ) * (∑ m : Fin mt, ‖W k m j‖ ^ 2)) =
        β * μ * (∑ k : Fin K, (Γ k * (1 + (σSq : ℂ) • ((Z k)ᴴ * Z k))).trace.re) +
          ∑ k : Fin K, ∑ j : Fin mr, ((selStar k j : ℕ) : ℝ) *
            (β * μ *
              ((star (fun m ↦ W k m j) ⬝ᵥ (A *ᵥ (fun m ↦ W k m j))).re -
                2 * (star (fun m ↦ W k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re +
                ξ * (∑ m : Fin mt, ‖W k m j‖ ^ 2)) +
              (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by
      intro W
      have hmul_pow : β * μ * ξ *
          (∑ k : Fin K, ∑ j : Fin mr,
            ((selStar k j : ℕ) : ℝ) * (∑ m : Fin mt, ‖W k m j‖ ^ 2)) =
          ∑ k : Fin K, ∑ j : Fin mr,
            β * μ * ξ * (((selStar k j : ℕ) : ℝ) * (∑ m : Fin mt, ‖W k m j‖ ^ 2)) := by
        simp only [Finset.mul_sum]
      rw [hmul_pow]
      have hinner : (∑ k : Fin K, ∑ j : Fin mr, ((selStar k j : ℕ) : ℝ) *
            (β * μ *
              ((star (fun m ↦ W k m j) ⬝ᵥ (A *ᵥ (fun m ↦ W k m j))).re -
                2 * (star (fun m ↦ W k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re) +
              (1 - β) * (pRF + 2 * (mt : ℝ) * pA))) +
          (∑ k : Fin K, ∑ j : Fin mr,
            β * μ * ξ * (((selStar k j : ℕ) : ℝ) * (∑ m : Fin mt, ‖W k m j‖ ^ 2))) =
          ∑ k : Fin K, ∑ j : Fin mr, ((selStar k j : ℕ) : ℝ) *
            (β * μ *
              ((star (fun m ↦ W k m j) ⬝ᵥ (A *ᵥ (fun m ↦ W k m j))).re -
                2 * (star (fun m ↦ W k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re +
                ξ * (∑ m : Fin mt, ‖W k m j‖ ^ 2)) +
              (1 - β) * (pRF + 2 * (mt : ℝ) * pA)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rw [hrearr Wstar, hrearr Wbar]
    refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) _
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hlag :
        (star (fun m ↦ Wstar k m j) ⬝ᵥ (A *ᵥ (fun m ↦ Wstar k m j))).re -
          2 * (star (fun m ↦ Wstar k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re +
          ξ * (∑ m : Fin mt, ‖Wstar k m j‖ ^ 2) ≤
        (star (fun m ↦ Wbar k m j) ⬝ᵥ (A *ᵥ (fun m ↦ Wbar k m j))).re -
          2 * (star (fun m ↦ Wbar k m j) ⬝ᵥ streamMatchedVec H Z Γ k j).re +
          ξ * (∑ m : Fin mt, ‖Wbar k m j‖ ^ 2) :=
      streamLagrangian_optimalStreamBeamformer_le hA (streamMatchedVec H Z Γ k j) hξ
        (fun m ↦ Wbar k m j)
    have hβμ : 0 ≤ β * μ := mul_nonneg hβ hμ
    linarith [mul_le_mul_of_nonneg_left hlag hβμ]

end OptimalSelection

/-! ### 2. Algorithm 1 (`Bisection`) and Algorithm 2 (`WMMSE-TS`) -/

section BisectionAndWmmseTs

/-- Total transmit power `P(ξ)` at `(w̄^*(ξ), T^*(ξ))` evaluated via the EVD formula in
Eqs. `(29)` and `(31)` (`L379`–`380`). -/
@[nolint defsWithUnderscore]
def bisectionPowerSum {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA ξ : ℝ) : ℝ :=
  ∑ k : Fin K, ∑ j : Fin mr,
    ((optimalStreamSelection mt β μ pRF pA (streamContribution J (x k j) ξ) : ℕ) : ℝ) *
      (∑ i : Fin mt, x k j i / (J i + ξ) ^ 2)

theorem bisectionPowerSum_def {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA ξ : ℝ) :
    bisectionPowerSum J x β μ pRF pA ξ =
      ∑ k : Fin K, ∑ j : Fin mr,
        ((optimalStreamSelection mt β μ pRF pA (streamContribution J (x k j) ξ) : ℕ) : ℝ) *
          (∑ i : Fin mt, x k j i / (J i + ξ) ^ 2) := by rfl

private lemma streamContribution_monotone {mt : ℕ} {J x : Fin mt → ℝ}
    (hJ : ∀ i : Fin mt, 0 ≤ J i) (hx : ∀ i : Fin mt, 0 ≤ x i)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (hle : ξ₁ ≤ ξ₂) :
    streamContribution J x ξ₁ ≤ streamContribution J x ξ₂ := by
  rw [streamContribution_def, streamContribution_def, neg_le_neg_iff]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hJi := hJ i
  have hxi := hx i
  have hξ₂ : 0 < ξ₂ := lt_of_lt_of_le hξ₁ hle
  have hd₁ : 0 < J i + ξ₁ := by linarith
  have hd₂ : 0 < J i + ξ₂ := by linarith
  have hfrac : (J i + 2 * ξ₂) / (J i + ξ₂) ^ 2 ≤ (J i + 2 * ξ₁) / (J i + ξ₁) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd₂) (sq_pos_of_pos hd₁)]
    have hdiff : (J i + 2 * ξ₁) * (J i + ξ₂) ^ 2 - (J i + 2 * ξ₂) * (J i + ξ₁) ^ 2 =
        (ξ₂ - ξ₁) * (J i * (ξ₂ + ξ₁) + 2 * ξ₁ * ξ₂) := by ring
    have hnonneg : 0 ≤ (ξ₂ - ξ₁) * (J i * (ξ₂ + ξ₁) + 2 * ξ₁ * ξ₂) := by
      have h1 : 0 ≤ ξ₂ - ξ₁ := sub_nonneg.mpr hle
      positivity
    linarith
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hfrac hxi

private lemma optimalStreamSelection_antitone (mt : ℕ) {β μ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (pRF pA : ℝ) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    ((optimalStreamSelection mt β μ pRF pA C₂ : ℕ) : ℝ) ≤
      ((optimalStreamSelection mt β μ pRF pA C₁ : ℕ) : ℝ) := by
  have hmul : β * μ * C₁ ≤ β * μ * C₂ :=
    mul_le_mul_of_nonneg_left hC (mul_nonneg hβ hμ)
  rw [optimalStreamSelection_def, optimalStreamSelection_def]
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exfalso; apply h1; linarith
  · norm_num
  · exact le_rfl

/-- **Monotonicity of Bisection transmit power**: for `0 < ξ₁ ≤ ξ₂`, `0 ≤ β`, `0 ≤ μ`, `0 ≤ J i`,
and `0 ≤ x k j i`, `P(ξ₂) ≤ P(ξ₁)`, justifying the one-dimensional Bisection search in
Algorithm 1 (`L379`–`384`). -/
theorem bisectionPowerSum_antitone {K mr mt : ℕ} {J : Fin mt → ℝ}
    {x : Fin K → Fin mr → Fin mt → ℝ} {β μ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hJ : ∀ i : Fin mt, 0 ≤ J i)
    (hx : ∀ k : Fin K, ∀ j : Fin mr, ∀ i : Fin mt, 0 ≤ x k j i)
    (pRF pA : ℝ) {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (hle : ξ₁ ≤ ξ₂) :
    bisectionPowerSum J x β μ pRF pA ξ₂ ≤ bisectionPowerSum J x β μ pRF pA ξ₁ := by
  rw [bisectionPowerSum_def, bisectionPowerSum_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hC : streamContribution J (x k j) ξ₁ ≤ streamContribution J (x k j) ξ₂ :=
    streamContribution_monotone hJ (hx k j) hξ₁ hle
  have ht_le :
      ((optimalStreamSelection mt β μ pRF pA (streamContribution J (x k j) ξ₂) : ℕ) : ℝ) ≤
        ((optimalStreamSelection mt β μ pRF pA (streamContribution J (x k j) ξ₁) : ℕ) : ℝ) :=
    optimalStreamSelection_antitone mt hβ hμ pRF pA hC
  have hs_le : (∑ i : Fin mt, x k j i / (J i + ξ₂) ^ 2) ≤
      (∑ i : Fin mt, x k j i / (J i + ξ₁) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hJi := hJ i
    have hxijk := hx k j i
    have hξ₂ : 0 < ξ₂ := lt_of_lt_of_le hξ₁ hle
    have hd₁ : 0 < J i + ξ₁ := by linarith
    have hd₂ : 0 < J i + ξ₂ := by linarith
    have hsq : (J i + ξ₁) ^ 2 ≤ (J i + ξ₂) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hxijk (sq_pos_of_pos hd₁) hsq
  have hs_nonneg : 0 ≤ ∑ i : Fin mt, x k j i / (J i + ξ₂) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hJi := hJ i
    have hxijk := hx k j i
    have hξ₂ : 0 < ξ₂ := lt_of_lt_of_le hξ₁ hle
    positivity
  exact mul_le_mul ht_le hs_le hs_nonneg (Nat.cast_nonneg _)

/-- Search interval state `[ξ_lower, ξ_upper]` for Algorithm 1 (`Bisection`, `L374`–`384`). -/
@[ext, nolint defsWithUnderscore]
structure BisectionState where
  /-- Lower search bound `ξ_lower`. -/
  xiLower : ℝ
  /-- Upper search bound `ξ_upper`. -/
  xiUpper : ℝ

attribute [nolint defsWithUnderscore] BisectionState.xiLower BisectionState.xiUpper

/-- Midpoint `ξ = (ξ_lower + ξ_upper) / 2` in step 3 of Algorithm 1 (`L376`). -/
@[nolint defsWithUnderscore]
def BisectionState.midpoint (st : BisectionState) : ℝ :=
  (st.xiLower + st.xiUpper) / 2

theorem BisectionState.midpoint_def (st : BisectionState) :
    st.midpoint = (st.xiLower + st.xiUpper) / 2 := by rfl

/-- Interval width `ξ_upper - ξ_lower` of a `BisectionState`. -/
@[nolint defsWithUnderscore]
def BisectionState.width (st : BisectionState) : ℝ :=
  st.xiUpper - st.xiLower

theorem BisectionState.width_def (st : BisectionState) :
    st.width = st.xiUpper - st.xiLower := by rfl

/-- One iteration of Algorithm 1 (`Bisection`, `L376`–`384`): evaluates `P(ξ)` at the midpoint
`ξ = (ξ_lower + ξ_upper) / 2` and updates `ξ_lower := ξ` if `P(ξ) ≥ P_max`, else `ξ_upper := ξ`.
-/
@[nolint defsWithUnderscore]
def bisectionStep {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA pMax : ℝ)
    (st : BisectionState) : BisectionState :=
  let ξ := st.midpoint
  if pMax ≤ bisectionPowerSum J x β μ pRF pA ξ then
    ⟨ξ, st.xiUpper⟩
  else
    ⟨st.xiLower, ξ⟩

theorem bisectionStep_def {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA pMax : ℝ)
    (st : BisectionState) :
    bisectionStep J x β μ pRF pA pMax st =
      let ξ := st.midpoint
      if pMax ≤ bisectionPowerSum J x β μ pRF pA ξ then
        ⟨ξ, st.xiUpper⟩
      else
        ⟨st.xiLower, ξ⟩ := by rfl

/-- `n` iterations of Algorithm 1 (`Bisection`). -/
@[nolint defsWithUnderscore]
def runBisection {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA pMax : ℝ) :
    ℕ → BisectionState → BisectionState
  | 0, st => st
  | n + 1, st => runBisection J x β μ pRF pA pMax n (bisectionStep J x β μ pRF pA pMax st)

theorem runBisection_zero {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA pMax : ℝ)
    (st : BisectionState) :
    runBisection J x β μ pRF pA pMax 0 st = st := by rfl

theorem runBisection_succ {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA pMax : ℝ)
    (n : ℕ) (st : BisectionState) :
    runBisection J x β μ pRF pA pMax (n + 1) st =
      runBisection J x β μ pRF pA pMax n (bisectionStep J x β μ pRF pA pMax st) := by rfl

/-- **Bracket invariant of `bisectionStep`**: if `ξ_lower ≤ ξ_upper` and
`P(ξ_upper) ≤ P_max ≤ P(ξ_lower)`, the updated interval preserves both inequalities. -/
theorem bisectionStep_bracket {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA pMax : ℝ)
    (st : BisectionState) (hle : st.xiLower ≤ st.xiUpper)
    (hlow : pMax ≤ bisectionPowerSum J x β μ pRF pA st.xiLower)
    (hhigh : bisectionPowerSum J x β μ pRF pA st.xiUpper ≤ pMax) :
    let st' := bisectionStep J x β μ pRF pA pMax st
    st'.xiLower ≤ st'.xiUpper ∧
      pMax ≤ bisectionPowerSum J x β μ pRF pA st'.xiLower ∧
      bisectionPowerSum J x β μ pRF pA st'.xiUpper ≤ pMax := by
  dsimp only [bisectionStep]
  split_ifs with hmid
  · dsimp only [BisectionState.midpoint] at hmid ⊢
    refine ⟨by linarith, hmid, hhigh⟩
  · push Not at hmid
    dsimp only [BisectionState.midpoint] at hmid ⊢
    refine ⟨by linarith, hlow, hmid.le⟩

/-- **Width halving in `bisectionStep`**: each Bisection iteration halves the interval width. -/
theorem bisectionStep_width {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA pMax : ℝ)
    (st : BisectionState) :
    (bisectionStep J x β μ pRF pA pMax st).width = st.width / 2 := by
  rcases st with ⟨xiLower, xiUpper⟩
  dsimp only [bisectionStep, BisectionState.width]
  split_ifs <;> · dsimp only [BisectionState.midpoint]; linarith

/-- **Geometric convergence of `runBisection`**: after `n` steps, the bracket width equals
`(ξ_upper - ξ_lower) / 2 ^ n` (matching the `log_2((ξ_upper - ξ_lower) / ε_1)` iteration bound
in `L394`–`395`). -/
theorem runBisection_width {K mr mt : ℕ} (J : Fin mt → ℝ)
    (x : Fin K → Fin mr → Fin mt → ℝ) (β μ pRF pA pMax : ℝ)
    (n : ℕ) (st : BisectionState) :
    (runBisection J x β μ pRF pA pMax n st).width = (st.xiUpper - st.xiLower) / 2 ^ n := by
  induction n generalizing st with
  | zero =>
      rw [runBisection_zero, BisectionState.width_def, pow_zero, div_one]
  | succ n ih =>
      rw [runBisection_succ, ih (bisectionStep J x β μ pRF pA pMax st),
        ← BisectionState.width_def, bisectionStep_width, BisectionState.width_def, pow_succ]
      ring

/-- Iterates of Algorithm 2 (`WMMSE-TS`, `L401`–`409`): fully-digital beamformers `Wbar`, weight
matrices `Γ`, receive combiners `Z`, and binary stream selections `sel`. -/
@[ext, nolint defsWithUnderscore]
structure WmmseTsState (K mr mt : ℕ) where
  /-- Fully-digital beamformer matrices `Wbar_k ∈ ℂ^{M_t × M_r}`. -/
  Wbar : Fin K → Matrix (Fin mt) (Fin mr) ℂ
  /-- Auxiliary weight matrices `Γ_k ∈ ℂ^{M_r × M_r}`. -/
  Γ : Fin K → Matrix (Fin mr) (Fin mr) ℂ
  /-- Linear receive combiner matrices `Z_k ∈ ℂ^{M_r × M_r}`. -/
  Z : Fin K → Matrix (Fin mr) (Fin mr) ℂ
  /-- Binary stream-selection profiles `T_k = diag(sel k)`. -/
  sel : Fin K → Fin mr → Fin 2

attribute [nolint defsWithUnderscore] WmmseTsState.Wbar WmmseTsState.Γ WmmseTsState.Z
  WmmseTsState.sel

/-- Step 3 of Algorithm 2 (`L403`): closed-form linear MMSE combiner update `Z_k` via
Eq. `(23)`. -/
@[expose, nolint defsWithUnderscore]
def wmmseTsZStep {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (σSq : ℝ) (st : WmmseTsState K mr mt) : WmmseTsState K mr mt :=
  { st with Z := fun k ↦ optimalCombiner H st.Wbar st.sel σSq k }

/-- Step 4 of Algorithm 2 (`L404`): closed-form weight matrix update `Γ_k` via Eq. `(25)`. -/
@[expose, nolint defsWithUnderscore]
def wmmseTsGammaStep {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (σSq μ : ℝ) (st : WmmseTsState K mr mt) : WmmseTsState K mr mt :=
  { st with Γ := fun k ↦ optimalWeightMatrix μ (mseMatrix H st.Wbar st.sel σSq k (st.Z k)) }

/-- Steps 5–6 of Algorithm 2 (`L405`–`406`): beamformer and stream-selection update `(Wbar, sel)`
at Lagrange multiplier `ξ` via Eqs. `(28)`–`(31)`. -/
@[nolint defsWithUnderscore]
def wmmseTsBeamformerStep {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (μ β pRF pA ξ : ℝ) (st : WmmseTsState K mr mt) : WmmseTsState K mr mt :=
  let A := channelWeightGram H st.Z st.Γ
  let Wnext : Fin K → Matrix (Fin mt) (Fin mr) ℂ := fun k ↦
    Matrix.of fun m j ↦ optimalStreamBeamformer A (streamMatchedVec H st.Z st.Γ k j) ξ m
  let selNext : Fin K → Fin mr → Fin 2 := fun k j ↦
    let w := optimalStreamBeamformer A (streamMatchedVec H st.Z st.Γ k j) ξ
    optimalStreamSelection mt β μ pRF pA
      ((star w ⬝ᵥ (A *ᵥ w)).re - 2 * (star w ⬝ᵥ streamMatchedVec H st.Z st.Γ k j).re)
  { st with Wbar := Wnext, sel := selNext }

@[simp]
theorem wmmseTsBeamformerStep_Wbar {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (μ β pRF pA ξ : ℝ) (st : WmmseTsState K mr mt) (k : Fin K) :
    (wmmseTsBeamformerStep H μ β pRF pA ξ st).Wbar k =
      Matrix.of fun m j ↦
        optimalStreamBeamformer (channelWeightGram H st.Z st.Γ)
          (streamMatchedVec H st.Z st.Γ k j) ξ m := by rfl

@[simp]
theorem wmmseTsBeamformerStep_sel {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (μ β pRF pA ξ : ℝ) (st : WmmseTsState K mr mt) (k : Fin K) (j : Fin mr) :
    (wmmseTsBeamformerStep H μ β pRF pA ξ st).sel k j =
      optimalStreamSelection mt β μ pRF pA
        ((star (optimalStreamBeamformer (channelWeightGram H st.Z st.Γ)
              (streamMatchedVec H st.Z st.Γ k j) ξ) ⬝ᵥ
            (channelWeightGram H st.Z st.Γ *ᵥ
              optimalStreamBeamformer (channelWeightGram H st.Z st.Γ)
                (streamMatchedVec H st.Z st.Γ k j) ξ)).re -
          2 * (star (optimalStreamBeamformer (channelWeightGram H st.Z st.Γ)
                (streamMatchedVec H st.Z st.Γ k j) ξ) ⬝ᵥ
              streamMatchedVec H st.Z st.Γ k j).re) := by rfl

@[simp]
theorem wmmseTsBeamformerStep_Γ {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (μ β pRF pA ξ : ℝ) (st : WmmseTsState K mr mt) :
    (wmmseTsBeamformerStep H μ β pRF pA ξ st).Γ = st.Γ := by rfl

@[simp]
theorem wmmseTsBeamformerStep_Z {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (μ β pRF pA ξ : ℝ) (st : WmmseTsState K mr mt) :
    (wmmseTsBeamformerStep H μ β pRF pA ξ st).Z = st.Z := by rfl

/-- When `0 < ξ` and every `Γ_k` is positive semidefinite, `wmmseTsBeamformerStep` computes the
exact EVD-based stream selection of Eq. `(31)`. -/
theorem wmmseTsBeamformerStep_sel_eq_evd {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (st : WmmseTsState K mr mt) (hΓ : ∀ k : Fin K, (st.Γ k).PosSemidef)
    {ξ : ℝ} (hξ : 0 < ξ) (μ β pRF pA : ℝ) (k : Fin K) (j : Fin mr) :
    let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
    let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
    let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
    (wmmseTsBeamformerStep H μ β pRF pA ξ st).sel k j =
      optimalStreamSelection mt β μ pRF pA
        (streamContribution J (evdProjEnergy G (streamMatchedVec H st.Z st.Γ k j)) ξ) := by
  dsimp only [wmmseTsBeamformerStep]
  congr 1
  rw [streamContribution_def]
  exact quadratic_sub_two_re_optimalStreamBeamformer_eq_evd
    (channelWeightGram_posSemidef H st.Z st.Γ hΓ) (streamMatchedVec H st.Z st.Γ k j) hξ

/-- **Exact transmit-power bridge between Algorithm 1 (`bisectionPowerSum`) and Algorithm 2
(`wmmseTsBeamformerStep`)**: for `0 < ξ` and `Γ_k ⪰ 0`, the total transmit power of the updated
beamformers equals `bisectionPowerSum` evaluated on the EVD spectrum `(J, x)`. -/
theorem totalTransmitPower_wmmseTsBeamformerStep_eq_bisectionPowerSum {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (st : WmmseTsState K mr mt)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosSemidef) {ξ : ℝ} (hξ : 0 < ξ) (μ β pRF pA : ℝ) :
    let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
    let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
    let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
    let x : Fin K → Fin mr → Fin mt → ℝ :=
      fun k j ↦ evdProjEnergy G (streamMatchedVec H st.Z st.Γ k j)
    let st' := wmmseTsBeamformerStep H μ β pRF pA ξ st
    totalTransmitPower (fun k ↦ st'.Wbar k * binaryDiagMatrix (st'.sel k)) =
      bisectionPowerSum J x β μ pRF pA ξ := by
  dsimp only
  let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
  let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
  let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
  let x : Fin K → Fin mr → Fin mt → ℝ :=
    fun k j ↦ evdProjEnergy G (streamMatchedVec H st.Z st.Γ k j)
  let st' := wmmseTsBeamformerStep H μ β pRF pA ξ st
  rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise, bisectionPowerSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wmmseTsBeamformerStep_sel_eq_evd H st hΓ hξ μ β pRF pA k j]
  have hnorm := norm_sq_optimalStreamBeamformer_eq_evd hA (streamMatchedVec H st.Z st.Γ k j) hξ
  dsimp only [st', wmmseTsBeamformerStep, Matrix.of_apply] at hnorm ⊢
  rw [hnorm]

/-- Steps 5–6 of Algorithm 2 (`L405`–`406`) driven directly by `nBis` iterations of Algorithm 1
(`runBisection`) from initial search bracket `stBis`. -/
@[nolint defsWithUnderscore]
def wmmseTsBisectionBeamformerStep {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (μ β pRF pA pMax : ℝ)
    (nBis : ℕ) (stBis : BisectionState) (st : WmmseTsState K mr mt)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosSemidef) : WmmseTsState K mr mt :=
  let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
  let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
  let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
  let x : Fin K → Fin mr → Fin mt → ℝ :=
    fun k j ↦ evdProjEnergy G (streamMatchedVec H st.Z st.Γ k j)
  let ξ := (runBisection J x β μ pRF pA pMax nBis stBis).midpoint
  wmmseTsBeamformerStep H μ β pRF pA ξ st

theorem wmmseTsBisectionBeamformerStep_def {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ) (μ β pRF pA pMax : ℝ)
    (nBis : ℕ) (stBis : BisectionState) (st : WmmseTsState K mr mt)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosSemidef) :
    let hA := channelWeightGram_posSemidef H st.Z st.Γ hΓ
    let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
    let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
    let x : Fin K → Fin mr → Fin mt → ℝ :=
      fun k j ↦ evdProjEnergy G (streamMatchedVec H st.Z st.Γ k j)
    let ξ := (runBisection J x β μ pRF pA pMax nBis stBis).midpoint
    wmmseTsBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st hΓ =
      wmmseTsBeamformerStep H μ β pRF pA ξ st := by rfl

/-- One outer iteration of Algorithm 2 (`WMMSE-TS`, `L403`–`406`): updates `Z` via Eq. `(23)`,
then `Γ` via Eq. `(25)`, then `(Wbar, sel)` at multiplier `ξ`. -/
@[nolint defsWithUnderscore]
def wmmseTsOuterStep {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (σSq μ β pRF pA ξ : ℝ) (st : WmmseTsState K mr mt) : WmmseTsState K mr mt :=
  wmmseTsBeamformerStep H μ β pRF pA ξ (wmmseTsGammaStep H σSq μ (wmmseTsZStep H σSq st))

/-- Full Algorithm 2 (`WMMSE-TS`, `L403`–`406`) outer iteration invoking Algorithm 1 (`Bisection`)
for `nBis` steps to select `ξ`. -/
@[nolint defsWithUnderscore]
def wmmseTsOuterStepBisection {K mr mt : ℕ} (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    {σSq μ : ℝ} (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : WmmseTsState K mr mt) : WmmseTsState K mr mt :=
  let st₂ := wmmseTsGammaStep H σSq μ (wmmseTsZStep H σSq st)
  have hΓ₂ : ∀ k : Fin K, (st₂.Γ k).PosSemidef := fun k ↦
    (optimalWeightMatrix_posDef hμ
      (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
  wmmseTsBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st₂ hΓ₂

theorem wmmseTsOuterStepBisection_def {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    {σSq μ : ℝ} (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : WmmseTsState K mr mt) :
    let st₂ := wmmseTsGammaStep H σSq μ (wmmseTsZStep H σSq st)
    let hΓ₂ : ∀ k : Fin K, (st₂.Γ k).PosSemidef := fun k ↦
      (optimalWeightMatrix_posDef hμ
        (mseMatrix_posDef H st.Wbar st.sel hσ k
          (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
    wmmseTsOuterStepBisection H hσ hμ β pRF pA pMax nBis stBis st =
      wmmseTsBisectionBeamformerStep H μ β pRF pA pMax nBis stBis st₂ hΓ₂ := by rfl

theorem wmmseTsOuterStepBisection_eq_beamformerStep {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    {σSq μ : ℝ} (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : WmmseTsState K mr mt) :
    let st₂ := wmmseTsGammaStep H σSq μ (wmmseTsZStep H σSq st)
    let hΓ₂ : ∀ k : Fin K, (st₂.Γ k).PosSemidef := fun k ↦
      (optimalWeightMatrix_posDef hμ
        (mseMatrix_posDef H st.Wbar st.sel hσ k
          (optimalCombiner H st.Wbar st.sel σSq k))).posSemidef
    let hA := channelWeightGram_posSemidef H st₂.Z st₂.Γ hΓ₂
    let G : Matrix (Fin mt) (Fin mt) ℂ := hA.isHermitian.eigenvectorUnitary
    let J : Fin mt → ℝ := hA.isHermitian.eigenvalues
    let x : Fin K → Fin mr → Fin mt → ℝ :=
      fun k j ↦ evdProjEnergy G (streamMatchedVec H st₂.Z st₂.Γ k j)
    let ξ := (runBisection J x β μ pRF pA pMax nBis stBis).midpoint
    wmmseTsOuterStepBisection H hσ hμ β pRF pA pMax nBis stBis st =
      wmmseTsBeamformerStep H μ β pRF pA ξ st₂ := by rfl

/-- Every outer step of `wmmseTsOuterStepBisection` produces strictly positive-definite weight
matrices `Γ_k ≻ 0`, maintaining the invariant required by `wmmseTs_z_gamma_monotone` and
`wmmseTs_objective_bounded`. -/
theorem wmmseTsOuterStepBisection_gamma_posDef {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    {σSq μ : ℝ} (hσ : 0 < σSq) (hμ : 0 < μ) (β pRF pA pMax : ℝ) (nBis : ℕ)
    (stBis : BisectionState) (st : WmmseTsState K mr mt) (k : Fin K) :
    ((wmmseTsOuterStepBisection H hσ hμ β pRF pA pMax nBis stBis st).Γ k).PosDef := by
  rcases stBis with ⟨_, _⟩
  dsimp only [wmmseTsOuterStepBisection, wmmseTsBisectionBeamformerStep, wmmseTsBeamformerStep,
    wmmseTsGammaStep, wmmseTsZStep]
  exact optimalWeightMatrix_posDef hμ
    (mseMatrix_posDef H st.Wbar st.sel hσ k (optimalCombiner H st.Wbar st.sel σSq k))

/-- **Stage 2 hybrid beamformer extraction (`L408`)**: from any `(P2)`-feasible `WmmseTsState`
with `activeStreamCount st.sel ≤ M_t`, Proposition 1 (`proposition1_hybrid_factorization` /
`digitalFeasible_to_hybrid`) extracts unit-modulus continuous double-phase matrices
`P_1, P_2 ∈ Φ_1` and baseband matrices `W_k` achieving the exact same `(P1)` objective. -/
theorem extractContinuousHybrid {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    {mtRF : ℕ} (D : ℕ) {pMax σSq β pRF pA : ℝ}
    (st : WmmseTsState K mr mt)
    (hfeas : DigitalBeamformerFeasible mtRF pMax st.sel st.Wbar)
    (hTs_mt : activeStreamCount st.sel ≤ mt) :
    ∃ (P₁ P₂ : Matrix (Fin mt) (Fin (activeStreamCount st.sel)) ℂ)
      (W : Fin K → Matrix (Fin (activeStreamCount st.sel)) (Fin mr) ℂ),
      (∀ m i, P₁ m i ∈ continuousPhaseSet) ∧
      (∀ m i, P₂ m i ∈ continuousPhaseSet) ∧
      HybridFeasible mtRF pMax false D st.sel (P₁ + P₂) W ∧
      (∀ k, (P₁ + P₂) * W k * binaryDiagMatrix (st.sel k) =
        st.Wbar k * binaryDiagMatrix (st.sel k)) ∧
      hybridObjective H (fun k ↦ (P₁ + P₂) * W k * binaryDiagMatrix (st.sel k)) σSq β pRF pA
          (activeStreamCount st.sel) =
        hybridObjective H (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) σSq β pRF pA
          (activeStreamCount st.sel) := by
  obtain ⟨P₁, P₂, W, hP1, hP2, hhyb, heff, _, hobj⟩ :=
    digitalFeasible_to_hybrid H D hfeas hTs_mt
  exact ⟨P₁, P₂, W, hP1, hP2, hhyb, heff, hobj⟩

/-- **Monotonicity across the `(Z, Γ)` block updates of Algorithm 2 (`L391`–`392`)**: when
`0 < σ^2`, `0 < μ`, `0 ≤ β`, and `∀ k, (st.Γ k).PosDef`, applying the `Z` update (Eq. `(23)`)
followed by the `Γ` update (Eq. `(25)`) never decreases `wmmseObjective`. -/
theorem wmmseTs_z_gamma_monotone {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (st : WmmseTsState K mr mt) {σSq μ β : ℝ}
    (hσ : 0 < σSq) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosDef) (pRF pA : ℝ) :
    let st₁ := wmmseTsZStep H σSq st
    let st₂ := wmmseTsGammaStep H σSq μ st₁
    wmmseObjective H st.Wbar st.Γ st.Z st.sel σSq μ β pRF pA ≤
      wmmseObjective H st₂.Wbar st₂.Γ st₂.Z st₂.sel σSq μ β pRF pA := by
  dsimp only
  let st₁ := wmmseTsZStep H σSq st
  let st₂ := wmmseTsGammaStep H σSq μ st₁
  have hstep1 : wmmseObjective H st.Wbar st.Γ st.Z st.sel σSq μ β pRF pA ≤
      wmmseObjective H st₁.Wbar st₁.Γ st₁.Z st₁.sel σSq μ β pRF pA := by
    dsimp only [st₁, wmmseTsZStep]
    rw [wmmseObjective_def, wmmseObjective_def]
    have hsum :
        (∑ k : Fin K, wmmseUserTerm μ (st.Γ k) (mseMatrix H st.Wbar st.sel σSq k (st.Z k))) ≤
        ∑ k : Fin K,
          wmmseUserTerm μ (st.Γ k)
            (mseMatrix H st.Wbar st.sel σSq k (optimalCombiner H st.Wbar st.sel σSq k)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact wmmseUserTerm_le_optimalCombiner H st.Wbar st.sel hσ hμ.le k (hΓ k).posSemidef (st.Z k)
    linarith [mul_le_mul_of_nonneg_left hsum hβ]
  have hstep2 : wmmseObjective H st₁.Wbar st₁.Γ st₁.Z st₁.sel σSq μ β pRF pA ≤
      wmmseObjective H st₂.Wbar st₂.Γ st₂.Z st₂.sel σSq μ β pRF pA := by
    dsimp only [st₂, wmmseTsGammaStep]
    rw [wmmseObjective_def, wmmseObjective_def]
    have hsum : (∑ k : Fin K,
          wmmseUserTerm μ (st₁.Γ k) (mseMatrix H st₁.Wbar st₁.sel σSq k (st₁.Z k))) ≤
        ∑ k : Fin K,
          wmmseUserTerm μ
            (optimalWeightMatrix μ (mseMatrix H st₁.Wbar st₁.sel σSq k (st₁.Z k)))
            (mseMatrix H st₁.Wbar st₁.sel σSq k (st₁.Z k)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact wmmseUserTerm_le_optimalWeightMatrix hμ
        (mseMatrix_posDef H st₁.Wbar st₁.sel hσ k (st₁.Z k)) (hΓ k)
    linarith [mul_le_mul_of_nonneg_left hsum hβ]
  exact hstep1.trans hstep2

/-- **Uniform upper bound on the WMMSE-TS objective (`L392`–`393`)**: under positive-definite
weights `Γ_k ≻ 0`, `0 < σ^2`, `0 < μ`, `0 ≤ β ≤ 1`, `0 ≤ pRF`, `0 ≤ pA`, and the transmit power
budget `∑_k ‖Wbar_k T_k‖_F^2 ≤ P_max`, `wmmseObjective` is bounded above by a finite constant
depending only on `(H, K, M_r, P_max, σ^2, μ, β)`. -/
theorem wmmseTs_objective_bounded {K mr mt : ℕ}
    (H : Fin K → Matrix (Fin mr) (Fin mt) ℂ)
    (st : WmmseTsState K mr mt) {σSq μ β pRF pA pMax : ℝ}
    (hσ : 0 < σSq) (hμ : 0 < μ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hpRF : 0 ≤ pRF) (hpA : 0 ≤ pA)
    (hΓ : ∀ k : Fin K, (st.Γ k).PosDef)
    (hpow : totalTransmitPower (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k)) ≤ pMax) :
    wmmseObjective H st.Wbar st.Γ st.Z st.sel σSq μ β pRF pA ≤
      β * (∑ k : Fin K, (mr : ℝ) * Real.logb 2 (1 + ‖H k‖ ^ 2 * pMax / σSq)) +
        β * (K : ℝ) *
          (μ * (mr : ℝ) - (mr : ℝ) / Real.log 2 - (mr : ℝ) * Real.logb 2 (μ * Real.log 2)) := by
  have h1 := wmmseObjective_le_hybridObjective_add_offset H st.Wbar st.Γ st.Z st.sel
    hσ hμ hβ0 hΓ pRF pA
  have h2 := hybridObjective_le_of_power H (fun k ↦ st.Wbar k * binaryDiagMatrix (st.sel k))
    hσ hβ0 hβ1 hpRF hpA hpow (activeStreamCount st.sel)
  linarith

/-- Intended-domain non-vacuity witness for the Algorithm 1 Bisection bracket hypotheses:
for `J = ![1]`, `x = fun _ _ _ ↦ 1`, `β = 1/2`, `μ = 2`, `pRF = 1/10`, `pA = 0`, `pMax = 1/5`,
the bracket `[ξ_lower, ξ_upper] = [1/2, 3]` satisfies `bisectionPowerSum ... ξ_upper ≤ pMax ≤
bisectionPowerSum ... ξ_lower`. -/
theorem bisectionBracket_witness :
    let J : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let st : BisectionState := ⟨1 / 2, 3⟩
    st.xiLower ≤ st.xiUpper ∧
      (1 / 5 : ℝ) ≤ bisectionPowerSum J x (1 / 2) 2 (1 / 10) 0 st.xiLower ∧
      bisectionPowerSum J x (1 / 2) 2 (1 / 10) 0 st.xiUpper ≤ (1 / 5 : ℝ) := by
  let J : Fin 1 → ℝ := fun _ ↦ 1
  let x : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  have hlow : (1 / 5 : ℝ) ≤ bisectionPowerSum J x (1 / 2) 2 (1 / 10) 0 (1 / 2) := by
    rw [bisectionPowerSum_def]
    simp only [J, x, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      streamContribution_def, optimalStreamSelection_def, Nat.cast_one]
    split_ifs with h
    · norm_num
    · norm_num at h
  have hhigh : bisectionPowerSum J x (1 / 2) 2 (1 / 10) 0 3 ≤ (1 / 5 : ℝ) := by
    rw [bisectionPowerSum_def]
    simp only [J, x, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      streamContribution_def, optimalStreamSelection_def, Nat.cast_one]
    split_ifs <;> norm_num
  exact ⟨by norm_num, hlow, hhigh⟩

/-- Multi-user, multi-antenna non-vacuity witness for Algorithm 1 (`K = 2, M_r = 2, M_t = 2`):
with `J = ![2, 1]`, `x k j = ![1, 1]`, `β = 1/2`, `μ = 2`, `pRF = 1/10`, `pA = 1/20`,
`pMax = 1/2`, the bracket `[ξ_lower, ξ_upper] = [1, 4]` satisfies the Algorithm 1 bracket
invariant `P(ξ_upper) ≤ P_max ≤ P(ξ_lower)`. -/
theorem bisectionBracket_multi_witness :
    let J : Fin 2 → ℝ := ![2, 1]
    let x : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let st : BisectionState := ⟨1, 4⟩
    st.xiLower ≤ st.xiUpper ∧
      (1 / 2 : ℝ) ≤ bisectionPowerSum J x (1 / 2) 2 (1 / 10) (1 / 20) st.xiLower ∧
      bisectionPowerSum J x (1 / 2) 2 (1 / 10) (1 / 20) st.xiUpper ≤ (1 / 2 : ℝ) := by
  let J : Fin 2 → ℝ := ![2, 1]
  let x : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
  have hlow : (1 / 2 : ℝ) ≤ bisectionPowerSum J x (1 / 2) 2 (1 / 10) (1 / 20) 1 := by
    rw [bisectionPowerSum_def]
    simp only [J, x, Fin.sum_univ_two, streamContribution_def, optimalStreamSelection_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat]
    split_ifs with h₁
    · norm_num
    · norm_num at h₁
  have hhigh : bisectionPowerSum J x (1 / 2) 2 (1 / 10) (1 / 20) 4 ≤ (1 / 2 : ℝ) := by
    rw [bisectionPowerSum_def]
    simp only [J, x, Fin.sum_univ_two, streamContribution_def, optimalStreamSelection_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat]
    split_ifs <;> norm_num
  exact ⟨by norm_num, hlow, hhigh⟩

end BisectionAndWmmseTs

end Papers.arxiv_2312_15757
