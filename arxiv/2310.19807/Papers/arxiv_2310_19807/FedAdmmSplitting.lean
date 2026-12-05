module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.MdpNpg

import Mathlib.Algebra.Order.Star.Real

/-!
# Consensus ADMM Formulation, `FedNPG-ADMM` Iterates, and Primal-Dual Contraction

Quadratic reformulation of the global federated natural policy gradient direction, distributed
consensus ADMM splitting, augmented Lagrangian, closed-form local agent, server, and dual
updates, dual-sum conservation invariants, trust-region and constant-stepsize outer iterations of
`FedNPG-ADMM`, and unconditional primal-dual linear contraction of one-step consensus ADMM.

## Main declarations

- **Global quadratic problem & ADMM splitting**: `globalQuadObj`, `globalQuadObj_min_iff`,
  `consensusPrimalObj`, `consensusPrimalObj_eq_globalQuadObj`, `admmLagrangian`,
  `admmLagrangian_eq_consensusPrimalObj`.
- **Closed-form ADMM subproblem solutions**: `posDef_add_smul_one`, `agentSubproblemObj`,
  `agentUpdate`, `agentUpdate_min_iff`, `serverSubproblemObj`, `serverUpdate`,
  `serverUpdate_min_iff_of_sum_dual_zero`, `dualUpdate`, `sum_dualUpdate_eq_zero`.
- **Outer iterations of `FedNPG-ADMM`**: `FedNpgAdmmIterate`, `fedNpgAdmmStep`, `fedNpgAdmmRun`,
  `fedNpgAdmmRun_sum_dual_eq_zero`, `fedNpgAdmmConstStep`, `fedNpgAdmmConstRun`,
  `fedNpgAdmmConstRun_sum_dual_eq_zero`.
- **Consensus ADMM primal-dual contraction**: `admmOptimalDual`, `sum_admmOptimalDual_eq_zero`,
  `admmPrimalDualError`, `admmPrimalDualError_nonneg`, `norm_sub_sq_le_admmPrimalDualError`,
  `consensus_admm_primal_dual_contraction`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.19807v1`, Section 3
`\label{Fed-TRPO-ADMM}` and Appendix A):

- `\label{fed_quad}`, `\label{admm_lagrangian}`: `globalQuadObj`,
  `globalQuadObj_min_iff`, `consensusPrimalObj_eq_globalQuadObj`,
  `admmLagrangian_eq_consensusPrimalObj`.
- `\label{admm_agent}`, `\label{admm_dual}`: `posDef_add_smul_one`,
  `agentUpdate_min_iff`, `serverUpdate_min_iff_of_sum_dual_zero`, `sum_dualUpdate_eq_zero`.
- `\label{algo_FedTRPO-ADMM}`, `\label{admm_optim_dif}`: `FedNpgAdmmIterate`, `fedNpgAdmmStep`,
  `fedNpgAdmmRun`, `fedNpgAdmmRun_sum_dual_eq_zero`, `fedNpgAdmmConstStep`, `fedNpgAdmmConstRun`,
  `fedNpgAdmmConstRun_sum_dual_eq_zero`.
- Appendix A Eq. (27) (`main.tex:767`): `admmOptimalDual`, `sum_admmOptimalDual_eq_zero`,
  `admmPrimalDualError`, `consensus_admm_primal_dual_contraction`.

## Formalization Notes

In Appendix A Eq. (27) (`main.tex:767`), one-step quadratic consensus ADMM contracts linearly on
the coupled primal-dual Lyapunov potential `admmPrimalDualError`
(`consensus_admm_primal_dual_contraction`, factor `1 - μ_F / (4 * G^2)`) rather than on the primal
norm `‖y^k - ŵ_⋆^k‖^2` alone; see `Papers/arxiv_2310_19807/README.md` (`## Formalization Notes`).
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Global quadratic problem and consensus ADMM splitting -/

section ConsensusAdmm

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Global quadratic objective `(1 / 2) * ⟪y, Hsum y⟫ - ⟪y, gsum⟫` whose minimizer is
`Hsum⁻¹ gsum`. -/
noncomputable def globalQuadObj (Hsum : Matrix (Fin d) (Fin d) ℝ)
    (gsum y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, matVec Hsum y⟫ - ⟪y, gsum⟫

/-- Definitional unfolding of `globalQuadObj`. -/
theorem globalQuadObj_def (Hsum : Matrix (Fin d) (Fin d) ℝ)
    (gsum y : EuclideanSpace ℝ (Fin d)) :
    globalQuadObj Hsum gsum y = (1 / 2 : ℝ) * ⟪y, matVec Hsum y⟫ - ⟪y, gsum⟫ := by rfl

/-- Exact quadratic completion around `yStar = Hsum⁻¹ gsum` when `Hsum` is positive definite. -/
theorem globalQuadObj_sub_eq {Hsum : Matrix (Fin d) (Fin d) ℝ} (hH : Hsum.PosDef)
    (gsum y : EuclideanSpace ℝ (Fin d)) :
    globalQuadObj Hsum gsum y - globalQuadObj Hsum gsum (matVec Hsum⁻¹ gsum) =
      (1 / 2 : ℝ) * ⟪y - matVec Hsum⁻¹ gsum, matVec Hsum (y - matVec Hsum⁻¹ gsum)⟫ := by
  set yStar := matVec Hsum⁻¹ gsum
  have hyStar : matVec Hsum yStar = gsum := matVec_mulVec_inv hH gsum
  simp only [globalQuadObj_def, matVec_sub, inner_sub_left, inner_sub_right]
  have hsymm : ⟪yStar, matVec Hsum y⟫ = ⟪y, matVec Hsum yStar⟫ := by
    rw [← inner_matVec_comm hH.isHermitian yStar y, real_inner_comm (matVec Hsum yStar) y]
  rw [hsymm, hyStar]; ring

/-- Global optimality characterization for `globalQuadObj`: when `Hsum.PosDef`,
`yStar = Hsum⁻¹ gsum` is the unique global minimizer. -/
theorem globalQuadObj_min_iff {Hsum : Matrix (Fin d) (Fin d) ℝ} (hH : Hsum.PosDef)
    (gsum y : EuclideanSpace ℝ (Fin d)) :
    (∀ z : EuclideanSpace ℝ (Fin d), globalQuadObj Hsum gsum y ≤ globalQuadObj Hsum gsum z) ↔
      y = matVec Hsum⁻¹ gsum := by
  refine ⟨fun hmin ↦ ?_, fun hy z ↦ ?_⟩
  · by_contra hne
    linarith [inner_matVec_pos hH (sub_ne_zero.mpr hne), globalQuadObj_sub_eq hH gsum y,
      hmin (matVec Hsum⁻¹ gsum)]
  · rw [hy]
    linarith [globalQuadObj_sub_eq hH gsum z,
      inner_matVec_nonneg hH.posSemidef (z - matVec Hsum⁻¹ gsum)]

/-- Distributed consensus ADMM primal objective
`∑ i, ((1 / 2) * ⟪y_i, H_i y_i⟫ - ⟪y_i, g_i⟫ + (ρ / 2) * ‖y_i - y‖^2)`. -/
noncomputable def consensusPrimalObj (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (yi : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ι, ((1 / 2 : ℝ) * ⟪yi i, matVec (H i) (yi i)⟫ - ⟪yi i, g i⟫ +
    (ρ / 2 : ℝ) * ‖yi i - y‖ ^ 2)

/-- Definitional unfolding of `consensusPrimalObj`. -/
theorem consensusPrimalObj_def (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (yi : ι → EuclideanSpace ℝ (Fin d)) :
    consensusPrimalObj H g ρ y yi = ∑ i : ι, ((1 / 2 : ℝ) * ⟪yi i, matVec (H i) (yi i)⟫ -
      ⟪yi i, g i⟫ + (ρ / 2 : ℝ) * ‖yi i - y‖ ^ 2) := by rfl

/-- On the consensus constraint manifold `∀ i, yi i = y`, `consensusPrimalObj` equals
`globalQuadObj (∑ i, H i) (∑ i, g i) y`. -/
theorem consensusPrimalObj_eq_globalQuadObj (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d))
    {yi : ι → EuclideanSpace ℝ (Fin d)} (hcons : ∀ i : ι, yi i = y) :
    consensusPrimalObj H g ρ y yi = globalQuadObj (∑ i : ι, H i) (∑ i : ι, g i) y := by
  simp only [consensusPrimalObj_def, hcons, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, globalQuadObj_def]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, ← inner_sum, ← sum_matVec]

/-- Augmented Lagrangian of the consensus ADMM formulation:
`∑ i, ((1 / 2) * ⟪y_i, H_i y_i⟫ - ⟪y_i, g_i⟫ + (ρ / 2) * ‖y_i - y‖^2 + ⟪λ_i, y_i - y⟫)`. -/
noncomputable def admmLagrangian (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (yi lam : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ι, ((1 / 2 : ℝ) * ⟪yi i, matVec (H i) (yi i)⟫ - ⟪yi i, g i⟫ +
    (ρ / 2 : ℝ) * ‖yi i - y‖ ^ 2 + ⟪lam i, yi i - y⟫)

/-- Definitional unfolding of `admmLagrangian`. -/
theorem admmLagrangian_def (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (yi lam : ι → EuclideanSpace ℝ (Fin d)) :
    admmLagrangian H g ρ y yi lam = ∑ i : ι, ((1 / 2 : ℝ) * ⟪yi i, matVec (H i) (yi i)⟫ -
      ⟪yi i, g i⟫ + (ρ / 2 : ℝ) * ‖yi i - y‖ ^ 2 + ⟪lam i, yi i - y⟫) := by rfl

/-- On the consensus constraint manifold `∀ i, yi i = y`, `admmLagrangian` reduces to
`consensusPrimalObj` (and hence `globalQuadObj`). -/
theorem admmLagrangian_eq_consensusPrimalObj (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d))
    {yi : ι → EuclideanSpace ℝ (Fin d)} (hcons : ∀ i : ι, yi i = y)
    (lam : ι → EuclideanSpace ℝ (Fin d)) :
    admmLagrangian H g ρ y yi lam = consensusPrimalObj H g ρ y yi := by
  simp [admmLagrangian_def, consensusPrimalObj_def, hcons]

end ConsensusAdmm

/-! ### Closed-form local agent, server, and dual updates in `FedNPG-ADMM` -/

section AdmmUpdates

variable {d : ℕ}

/-- Adding `ρ • 1` (`ρ > 0`) to a positive semidefinite matrix yields a positive definite
matrix. -/
theorem posDef_add_smul_one {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (H + ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hH (Matrix.PosDef.one.smul hρ)

/-- Local augmented Lagrangian subproblem objective minimized by agent `i`:
`(1 / 2) * ⟪y_i, H_i y_i⟫ - ⟪y_i, g_i⟫ + (ρ / 2) * ‖y_i - y + ρ⁻¹ • λ_i‖^2`. -/
noncomputable def agentSubproblemObj (H : Matrix (Fin d) (Fin d) ℝ)
    (g y lam yi : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪yi, matVec H yi⟫ - ⟪yi, g⟫ + (ρ / 2 : ℝ) * ‖yi - y + ρ⁻¹ • lam‖ ^ 2

/-- Definitional unfolding of `agentSubproblemObj`. -/
theorem agentSubproblemObj_def (H : Matrix (Fin d) (Fin d) ℝ)
    (g y lam yi : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    agentSubproblemObj H g y lam yi ρ =
      (1 / 2 : ℝ) * ⟪yi, matVec H yi⟫ - ⟪yi, g⟫ + (ρ / 2 : ℝ) * ‖yi - y + ρ⁻¹ • lam‖ ^ 2 := by rfl

/-- Closed-form local agent direction update `(H_i + ρ I)⁻¹ (g_i - λ_i + ρ y)`. -/
noncomputable def agentUpdate (H : Matrix (Fin d) (Fin d) ℝ)
    (g y lam : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  matVec (H + ρ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ (g - lam + ρ • y)

/-- Definitional unfolding of `agentUpdate`. -/
theorem agentUpdate_def (H : Matrix (Fin d) (Fin d) ℝ)
    (g y lam : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    agentUpdate H g y lam ρ =
      matVec (H + ρ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ (g - lam + ρ • y) := by rfl

/-- Exact quadratic completion of `agentSubproblemObj` around `agentUpdate`. -/
theorem agentSubproblemObj_sub_eq {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (g y lam yi : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    agentSubproblemObj (H := H) (g := g) (y := y) (lam := lam) (yi := yi) (ρ := ρ) -
        agentSubproblemObj (H := H) (g := g) (y := y) (lam := lam)
          (yi := agentUpdate H g y lam ρ) (ρ := ρ) =
      (1 / 2 : ℝ) * ⟪yi - agentUpdate H g y lam ρ,
        matVec (H + ρ • 1) (yi - agentUpdate H g y lam ρ)⟫ := by
  have hpos : (H + ρ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := posDef_add_smul_one hH hρ
  set A := H + ρ • (1 : Matrix (Fin d) (Fin d) ℝ)
  set rhs := g - lam + ρ • y
  have hsq : ∀ v : EuclideanSpace ℝ (Fin d), (ρ / 2 : ℝ) * ‖v - y + ρ⁻¹ • lam‖ ^ 2 =
      (1 / 2 : ℝ) * ⟪v, matVec (ρ • 1) v⟫ + ⟪v, lam - ρ • y⟫ +
        (ρ / 2 : ℝ) * ‖ρ⁻¹ • lam - y‖ ^ 2 := fun v ↦ by
    rw [show v - y + ρ⁻¹ • lam = v + (ρ⁻¹ • lam - y) by abel, norm_add_sq_real, smul_matVec,
      one_matVec, inner_smul_right, real_inner_self_eq_norm_sq, inner_sub_right, inner_smul_right,
      inner_sub_right, inner_smul_right]
    field_simp [hρ.ne']
  have hobj : ∀ v : EuclideanSpace ℝ (Fin d),
      agentSubproblemObj (H := H) (g := g) (y := y) (lam := lam) (yi := v) (ρ := ρ) =
      globalQuadObj A rhs v + (ρ / 2 : ℝ) * ‖ρ⁻¹ • lam - y‖ ^ 2 := fun v ↦ by
    simp only [agentSubproblemObj_def, globalQuadObj_def, A, rhs, add_matVec, inner_add_right]
    rw [hsq v, inner_sub_right, inner_sub_right, inner_smul_right]; ring
  have hsub := globalQuadObj_sub_eq hpos rhs yi
  rw [agentUpdate_def, hobj yi, hobj (matVec A⁻¹ rhs)]
  dsimp only [A, rhs] at hsub ⊢; linarith

/-- Unique global optimality of `agentUpdate` for the local ADMM agent subproblem when `H` is
positive semidefinite and `ρ > 0`. -/
theorem agentUpdate_min_iff {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (g y lam yi : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ z : EuclideanSpace ℝ (Fin d),
        agentSubproblemObj (H := H) (g := g) (y := y) (lam := lam) (yi := yi) (ρ := ρ) ≤
          agentSubproblemObj (H := H) (g := g) (y := y) (lam := lam) (yi := z) (ρ := ρ)) ↔
      yi = agentUpdate H g y lam ρ := by
  have hpos := posDef_add_smul_one hH hρ
  refine ⟨fun hmin ↦ ?_, fun hy z ↦ ?_⟩
  · by_contra hne
    linarith [inner_matVec_pos hpos (sub_ne_zero.mpr hne),
      agentSubproblemObj_sub_eq hH g y lam yi hρ, hmin (agentUpdate H g y lam ρ)]
  · rw [hy]
    linarith [agentSubproblemObj_sub_eq hH g y lam z hρ,
      inner_matVec_nonneg hpos.posSemidef (z - agentUpdate H g y lam ρ)]

/-- Server consensus subproblem objective `∑ i, ((ρ / 2) * ‖y_i - y‖^2 + ⟪λ_i, y_i - y⟫)`. -/
noncomputable def serverSubproblemObj {ι : Type*} [Fintype ι]
    (yi lam : ι → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : ℝ :=
  ∑ i : ι, ((ρ / 2 : ℝ) * ‖yi i - y‖ ^ 2 + ⟪lam i, yi i - y⟫)

/-- Definitional unfolding of `serverSubproblemObj`. -/
theorem serverSubproblemObj_def {ι : Type*} [Fintype ι]
    (yi lam : ι → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    serverSubproblemObj yi lam y ρ =
      ∑ i : ι, ((ρ / 2 : ℝ) * ‖yi i - y‖ ^ 2 + ⟪lam i, yi i - y⟫) := by rfl

/-- Closed-form server consensus average `(1 / N) • ∑ i, y_i`. -/
noncomputable def serverUpdate {ι : Type*} [Fintype ι]
    (yi : ι → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((Fintype.card ι : ℝ))⁻¹ • ∑ i : ι, yi i

/-- Definitional unfolding of `serverUpdate`. -/
theorem serverUpdate_def {ι : Type*} [Fintype ι] (yi : ι → EuclideanSpace ℝ (Fin d)) :
    serverUpdate yi = ((Fintype.card ι : ℝ))⁻¹ • ∑ i : ι, yi i := by rfl

/-- Exact quadratic completion of `serverSubproblemObj` around
`yAvg = (1 / N) • ∑ i, (y_i + ρ⁻¹ • λ_i)`. -/
theorem serverSubproblemObj_sub_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (yi lam : ι → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    let N : ℝ := Fintype.card ι
    let yStar := N⁻¹ • ∑ i : ι, (yi i + ρ⁻¹ • lam i)
    serverSubproblemObj yi lam y ρ - serverSubproblemObj yi lam yStar ρ =
      (N * ρ / 2 : ℝ) * ‖y - yStar‖ ^ 2 := by
  intro N yStar
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_yStar : ∑ i : ι, (yi i + ρ⁻¹ • lam i - yStar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hN, one_smul, sub_self]
  have hterm : ∀ i : ι, ((ρ / 2 : ℝ) * ‖yi i - y‖ ^ 2 + ⟪lam i, yi i - y⟫) -
      ((ρ / 2 : ℝ) * ‖yi i - yStar‖ ^ 2 + ⟪lam i, yi i - yStar⟫) =
      (ρ / 2 : ℝ) * ‖y - yStar‖ ^ 2 - ρ * ⟪yi i + ρ⁻¹ • lam i - yStar, y - yStar⟫ := fun i ↦ by
    have h1 : yi i - y = (yi i - yStar) - (y - yStar) := by abel
    have h3 : ⟪yi i + ρ⁻¹ • lam i - yStar, y - yStar⟫ =
        ⟪yi i - yStar, y - yStar⟫ + ρ⁻¹ * ⟪lam i, y - yStar⟫ := by
      rw [show yi i + ρ⁻¹ • lam i - yStar = (yi i - yStar) + ρ⁻¹ • lam i by abel,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have h4 : ρ * (ρ⁻¹ * ⟪lam i, y - yStar⟫) = ⟪lam i, y - yStar⟫ := by field_simp [hρ.ne']
    rw [h1, norm_sub_sq_real, h3, inner_sub_right (lam i) (yi i - yStar) (y - yStar)]
    linarith [h4]
  rw [serverSubproblemObj_def, serverSubproblemObj_def, ← Finset.sum_sub_distrib]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← sum_inner, hsum_yStar, inner_zero_left, mul_zero, sub_zero]
  ring

/-- When `∑ i, λ_i = 0`, `serverUpdate yi = (1 / N) • ∑ i, y_i` is the unique global minimizer of
`serverSubproblemObj` for `N ≥ 1` and `ρ > 0`. -/
theorem serverUpdate_min_iff_of_sum_dual_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (yi lam : ι → EuclideanSpace ℝ (Fin d)) (hlam : ∑ i : ι, lam i = 0)
    (y : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ z : EuclideanSpace ℝ (Fin d),
        serverSubproblemObj yi lam y ρ ≤ serverSubproblemObj yi lam z ρ) ↔
      y = serverUpdate yi := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hyStar_eq : ((Fintype.card ι : ℝ))⁻¹ • ∑ i : ι, (yi i + ρ⁻¹ • lam i) = serverUpdate yi := by
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hlam, smul_zero, add_zero, serverUpdate_def]
  refine ⟨fun hmin ↦ ?_, fun hy z ↦ ?_⟩
  · by_contra hne
    have hnorm : 0 < ‖y - serverUpdate yi‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have hdiff := serverSubproblemObj_sub_eq yi lam y hρ
    dsimp only at hdiff; rw [hyStar_eq] at hdiff
    have hpos : 0 < ((Fintype.card ι : ℝ) * ρ / 2) * ‖y - serverUpdate yi‖ ^ 2 := by positivity
    linarith [hmin (serverUpdate yi)]
  · rw [hy]
    have hdiff := serverSubproblemObj_sub_eq yi lam z hρ
    dsimp only at hdiff; rw [hyStar_eq] at hdiff
    have hnonneg : 0 ≤ ((Fintype.card ι : ℝ) * ρ / 2) * ‖z - serverUpdate yi‖ ^ 2 := by positivity
    linarith

/-- Dual multiplier update `λ_i ← λ_i + ρ • (y_i - y)` in `FedNPG-ADMM`. -/
noncomputable def dualUpdate (lam yi y : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  lam + ρ • (yi - y)

/-- Definitional unfolding of `dualUpdate`. -/
theorem dualUpdate_def (lam yi y : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    dualUpdate lam yi y ρ = lam + ρ • (yi - y) := by rfl

/-- Dual-sum conservation invariant: if `∑ i, λ_i = 0` and `y = serverUpdate yi` with `N ≥ 1`,
then `∑ i, dualUpdate (λ_i) (y_i) y ρ = 0`. -/
theorem sum_dualUpdate_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (yi lam : ι → EuclideanSpace ℝ (Fin d)) (hlam : ∑ i : ι, lam i = 0) (ρ : ℝ) :
    ∑ i : ι, dualUpdate (lam i) (yi i) (serverUpdate yi) ρ = 0 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dualUpdate_def, Finset.sum_add_distrib, hlam, zero_add, ← Finset.smul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    serverUpdate_def, smul_smul, inv_mul_cancel₀ hN, one_smul, sub_self, smul_zero]

end AdmmUpdates

/-! ### Trust-region and constant-stepsize outer iterations of `FedNPG-ADMM` -/

section OuterIterates

/-- Iterate of `FedNPG-ADMM` at outer round `k`: policy parameter `θ`, global ADMM direction `y`,
local agent directions `yi`, and local dual multipliers `lam`. -/
@[ext]
structure FedNpgAdmmIterate (ι : Type*) (d : ℕ) where
  /-- Current global policy parameter `θ^k ∈ ℝ^d`. -/
  theta : EuclideanSpace ℝ (Fin d)
  /-- Current global ADMM direction `y^k ∈ ℝ^d`. -/
  y : EuclideanSpace ℝ (Fin d)
  /-- Local agent ADMM directions `{y_i^k}_{i ∈ ι}`. -/
  yi : ι → EuclideanSpace ℝ (Fin d)
  /-- Local agent dual multipliers `{λ_i^k}_{i ∈ ι}`. -/
  lam : ι → EuclideanSpace ℝ (Fin d)

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- One trust-region normalized outer step of `FedNPG-ADMM` given local second-order matrices
`H_i`, local policy gradients `g_i`, ADMM penalty `ρ`, step size `η`, and trust-region radius
`δ`. -/
noncomputable def fedNpgAdmmStep (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η δ : ℝ)
    (st : FedNpgAdmmIterate ι d) : FedNpgAdmmIterate ι d :=
  let lamNext : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ dualUpdate (st.lam i) (st.yi i) st.y ρ
  let yiNext : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ agentUpdate (H i) (g i) st.y (lamNext i) ρ
  let yNext : EuclideanSpace ℝ (Fin d) := serverUpdate yiNext
  { theta := st.theta +
      (η * Real.sqrt (2 * (Fintype.card ι : ℝ) * δ / ⟪∑ i : ι, g i, yNext⟫)) • yNext
    y := yNext, yi := yiNext, lam := lamNext }

/-- Definitional unfolding of `fedNpgAdmmStep`. -/
theorem fedNpgAdmmStep_def (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η δ : ℝ) (st : FedNpgAdmmIterate ι d) :
    fedNpgAdmmStep H g ρ η δ st =
      let lamNext := fun i ↦ dualUpdate (st.lam i) (st.yi i) st.y ρ
      let yiNext := fun i ↦ agentUpdate (H i) (g i) st.y (lamNext i) ρ
      let yNext := serverUpdate yiNext
      { theta := st.theta +
          (η * Real.sqrt (2 * (Fintype.card ι : ℝ) * δ / ⟪∑ i : ι, g i, yNext⟫)) • yNext
        y := yNext, yi := yiNext, lam := lamNext } := by rfl

/-- Multi-step execution of trust-region normalized `FedNPG-ADMM` given per-round local curvature
and gradient oracles `(Hseq, gseq)`. -/
noncomputable def fedNpgAdmmRun (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ)
    (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d)) (ρ η δ : ℝ)
    (st0 : FedNpgAdmmIterate ι d) : ℕ → FedNpgAdmmIterate ι d
  | 0 => st0
  | k + 1 => fedNpgAdmmStep (Hseq k) (gseq k) ρ η δ (fedNpgAdmmRun Hseq gseq ρ η δ st0 k)

/-- Initial iterate of `fedNpgAdmmRun`. -/
@[simp] theorem fedNpgAdmmRun_zero (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ)
    (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d)) (ρ η δ : ℝ) (st0 : FedNpgAdmmIterate ι d) :
    fedNpgAdmmRun Hseq gseq ρ η δ st0 0 = st0 := by rfl

/-- Successor step of `fedNpgAdmmRun`. -/
@[simp] theorem fedNpgAdmmRun_succ (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ)
    (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d)) (ρ η δ : ℝ)
    (st0 : FedNpgAdmmIterate ι d) (k : ℕ) :
    fedNpgAdmmRun Hseq gseq ρ η δ st0 (k + 1) =
      fedNpgAdmmStep (Hseq k) (gseq k) ρ η δ (fedNpgAdmmRun Hseq gseq ρ η δ st0 k) := by rfl

/-- Across all outer iterations `k ≥ 0`, `fedNpgAdmmRun` preserves both `y^k = serverUpdate yi^k`
and the zero dual-sum invariant `∑ i, λ_i^k = 0`. -/
theorem fedNpgAdmmRun_sum_dual_eq_zero [Nonempty ι]
    (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ) (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (ρ η δ : ℝ) (st0 : FedNpgAdmmIterate ι d)
    (hy0 : st0.y = serverUpdate st0.yi) (hlam0 : ∑ i : ι, st0.lam i = 0) (k : ℕ) :
    (fedNpgAdmmRun Hseq gseq ρ η δ st0 k).y =
        serverUpdate (fedNpgAdmmRun Hseq gseq ρ η δ st0 k).yi ∧
      ∑ i : ι, (fedNpgAdmmRun Hseq gseq ρ η δ st0 k).lam i = 0 := by
  induction k with
  | zero => exact ⟨hy0, hlam0⟩
  | succ k ih =>
    rcases ih with ⟨ihy, ihlam⟩
    simp only [fedNpgAdmmRun_succ, fedNpgAdmmStep_def, true_and]
    rw [ihy]; exact sum_dualUpdate_eq_zero _ _ ihlam ρ

/-- One constant-stepsize outer step of `FedNPG-ADMM` updating `θ^{k+1} = θ^k + η • y^k` after
one distributed ADMM dual, local agent, and server averaging round. -/
noncomputable def fedNpgAdmmConstStep (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ)
    (st : FedNpgAdmmIterate ι d) : FedNpgAdmmIterate ι d :=
  let lamNext : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ dualUpdate (st.lam i) (st.yi i) st.y ρ
  let yiNext : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ agentUpdate (H i) (g i) st.y (lamNext i) ρ
  let yNext : EuclideanSpace ℝ (Fin d) := serverUpdate yiNext
  { theta := st.theta + η • yNext, y := yNext, yi := yiNext, lam := lamNext }

/-- Definitional unfolding of `fedNpgAdmmConstStep`. -/
theorem fedNpgAdmmConstStep_def (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (st : FedNpgAdmmIterate ι d) :
    fedNpgAdmmConstStep H g ρ η st =
      let lamNext := fun i ↦ dualUpdate (st.lam i) (st.yi i) st.y ρ
      let yiNext := fun i ↦ agentUpdate (H i) (g i) st.y (lamNext i) ρ
      let yNext := serverUpdate yiNext
      { theta := st.theta + η • yNext, y := yNext, yi := yiNext, lam := lamNext } := by rfl

/-- Updated policy parameter `(fedNpgAdmmConstStep H g ρ η st).theta`. -/
@[simp] theorem fedNpgAdmmConstStep_theta (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (st : FedNpgAdmmIterate ι d) :
    (fedNpgAdmmConstStep H g ρ η st).theta = st.theta + η • serverUpdate
      (fun i ↦ agentUpdate (H i) (g i) st.y (dualUpdate (st.lam i) (st.yi i) st.y ρ) ρ) := by rfl

/-- Updated global direction `(fedNpgAdmmConstStep H g ρ η st).y`. -/
@[simp] theorem fedNpgAdmmConstStep_y (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (st : FedNpgAdmmIterate ι d) :
    (fedNpgAdmmConstStep H g ρ η st).y = serverUpdate
      (fun i ↦ agentUpdate (H i) (g i) st.y (dualUpdate (st.lam i) (st.yi i) st.y ρ) ρ) := by rfl

/-- Updated local agent directions `(fedNpgAdmmConstStep H g ρ η st).yi`. -/
@[simp] theorem fedNpgAdmmConstStep_yi (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (st : FedNpgAdmmIterate ι d) :
    (fedNpgAdmmConstStep H g ρ η st).yi =
      fun i ↦ agentUpdate (H i) (g i) st.y (dualUpdate (st.lam i) (st.yi i) st.y ρ) ρ := by rfl

/-- Updated local dual multipliers `(fedNpgAdmmConstStep H g ρ η st).lam`. -/
@[simp] theorem fedNpgAdmmConstStep_lam (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (st : FedNpgAdmmIterate ι d) :
    (fedNpgAdmmConstStep H g ρ η st).lam = fun i ↦ dualUpdate (st.lam i) (st.yi i) st.y ρ := by rfl

/-- Multi-step execution of constant-stepsize `FedNPG-ADMM` given per-round local curvature and
gradient oracles `(Hseq, gseq)`. -/
noncomputable def fedNpgAdmmConstRun (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ)
    (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ)
    (st0 : FedNpgAdmmIterate ι d) : ℕ → FedNpgAdmmIterate ι d
  | 0 => st0
  | k + 1 => fedNpgAdmmConstStep (Hseq k) (gseq k) ρ η (fedNpgAdmmConstRun Hseq gseq ρ η st0 k)

/-- Initial iterate of `fedNpgAdmmConstRun`. -/
@[simp] theorem fedNpgAdmmConstRun_zero (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ)
    (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (st0 : FedNpgAdmmIterate ι d) :
    fedNpgAdmmConstRun Hseq gseq ρ η st0 0 = st0 := by rfl

/-- Successor step of `fedNpgAdmmConstRun`. -/
@[simp] theorem fedNpgAdmmConstRun_succ (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ)
    (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ)
    (st0 : FedNpgAdmmIterate ι d) (k : ℕ) :
    fedNpgAdmmConstRun Hseq gseq ρ η st0 (k + 1) =
      fedNpgAdmmConstStep (Hseq k) (gseq k) ρ η (fedNpgAdmmConstRun Hseq gseq ρ η st0 k) := by rfl

/-- Across all outer iterations `k ≥ 0`, `fedNpgAdmmConstRun` preserves both
`y^k = serverUpdate yi^k` and the zero dual-sum invariant `∑ i, λ_i^k = 0`. -/
theorem fedNpgAdmmConstRun_sum_dual_eq_zero [Nonempty ι]
    (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ) (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (ρ η : ℝ) (st0 : FedNpgAdmmIterate ι d)
    (hy0 : st0.y = serverUpdate st0.yi) (hlam0 : ∑ i : ι, st0.lam i = 0) (k : ℕ) :
    (fedNpgAdmmConstRun Hseq gseq ρ η st0 k).y =
        serverUpdate (fedNpgAdmmConstRun Hseq gseq ρ η st0 k).yi ∧
      ∑ i : ι, (fedNpgAdmmConstRun Hseq gseq ρ η st0 k).lam i = 0 := by
  induction k with
  | zero => exact ⟨hy0, hlam0⟩
  | succ k ih =>
    rcases ih with ⟨ihy, ihlam⟩
    simp only [fedNpgAdmmConstRun_succ, fedNpgAdmmConstStep_y, fedNpgAdmmConstStep_yi,
      fedNpgAdmmConstStep_lam, true_and]
    rw [ihy]; exact sum_dualUpdate_eq_zero _ _ ihlam ρ

end OuterIterates

/-! ### Unconditional consensus ADMM primal-dual linear contraction -/

section PrimalDualContraction

variable {d : ℕ}

/-- Optimal KKT dual multiplier `λ̂_i = g_i - H_i ŵ` for agent `i` at global direction `ŵ`. -/
noncomputable def admmOptimalDual {ι : Type*} (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (wHat : EuclideanSpace ℝ (Fin d)) (i : ι) :
    EuclideanSpace ℝ (Fin d) :=
  g i - matVec (H i) wHat

/-- Definitional unfolding of `admmOptimalDual`. -/
theorem admmOptimalDual_def {ι : Type*} (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (wHat : EuclideanSpace ℝ (Fin d)) (i : ι) :
    admmOptimalDual H g wHat i = g i - matVec (H i) wHat := by rfl

variable {ι : Type*} [Fintype ι]

/-- At the exact federated quadratic solution `ŵ = (∑_i H_i)⁻¹ (∑_i g_i)`, the optimal KKT dual
multipliers sum to zero (`∑_i λ̂_i = 0`). -/
theorem sum_admmOptimalDual_eq_zero {H : ι → Matrix (Fin d) (Fin d) ℝ}
    (hHsum : (∑ i : ι, H i).PosDef) (g : ι → EuclideanSpace ℝ (Fin d)) :
    ∑ i : ι, admmOptimalDual H g (matVec (∑ i : ι, H i)⁻¹ (∑ i : ι, g i)) i = 0 := by
  simp_rw [admmOptimalDual_def]
  rw [Finset.sum_sub_distrib, ← sum_matVec, matVec_mulVec_inv hHsum, sub_self]

/-- Dimensionally homogeneous primal-dual Lyapunov error `(N * G^4)⁻¹ * ∑_i ‖λ_i - λ̂_i‖^2 +
‖y - ŵ‖^2` for consensus ADMM with penalty `ρ = G^2`. -/
noncomputable def admmPrimalDualError (G : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (lam : ι → EuclideanSpace ℝ (Fin d)) (wHat : EuclideanSpace ℝ (Fin d))
    (lamHat : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Fintype.card ι : ℝ) * G ^ 4)⁻¹ * ∑ i : ι, ‖lam i - lamHat i‖ ^ 2 + ‖y - wHat‖ ^ 2

/-- Definitional unfolding of `admmPrimalDualError`. -/
theorem admmPrimalDualError_def (G : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (lam : ι → EuclideanSpace ℝ (Fin d)) (wHat : EuclideanSpace ℝ (Fin d))
    (lamHat : ι → EuclideanSpace ℝ (Fin d)) :
    admmPrimalDualError G y lam wHat lamHat =
      ((Fintype.card ι : ℝ) * G ^ 4)⁻¹ * ∑ i : ι, ‖lam i - lamHat i‖ ^ 2 + ‖y - wHat‖ ^ 2 := by rfl

/-- Nonnegativity of `admmPrimalDualError`. -/
theorem admmPrimalDualError_nonneg (G : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (lam : ι → EuclideanSpace ℝ (Fin d)) (wHat : EuclideanSpace ℝ (Fin d))
    (lamHat : ι → EuclideanSpace ℝ (Fin d)) :
    0 ≤ admmPrimalDualError G y lam wHat lamHat := by
  rw [admmPrimalDualError_def]
  exact add_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

/-- The squared primal consensus error `‖y - ŵ‖^2` is bounded above by `admmPrimalDualError`. -/
theorem norm_sub_sq_le_admmPrimalDualError (G : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (lam : ι → EuclideanSpace ℝ (Fin d)) (wHat : EuclideanSpace ℝ (Fin d))
    (lamHat : ι → EuclideanSpace ℝ (Fin d)) :
    ‖y - wHat‖ ^ 2 ≤ admmPrimalDualError G y lam wHat lamHat := by
  rw [admmPrimalDualError_def]
  linarith [mul_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ (Fintype.card ι : ℝ) * G ^ 4))
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖lam i - lamHat i‖)]

omit [Fintype ι] in
private theorem two_inner_sub_right (a b : EuclideanSpace ℝ (Fin d)) :
    2 * ⟪a, a - b⟫ = ‖a‖ ^ 2 - ‖b‖ ^ 2 + ‖a - b‖ ^ 2 := by
  have h : ‖b‖ ^ 2 = ‖a - (a - b)‖ ^ 2 := by congr 1; abel
  rw [norm_sub_sq_real] at h; linarith

private theorem sq_sum_le_card_mul_sum_sq [Nonempty ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 := by
  let N : ℝ := Fintype.card ι; let S : ℝ := ∑ j : ι, f j
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hnonneg : 0 ≤ ∑ i : ι, (N * f i - S) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i : ι, (N * f i - S) ^ 2 = N * (N * (∑ i : ι, f i ^ 2) - S ^ 2) := by
    simp_rw [show ∀ i : ι, (N * f i - S) ^ 2 = N ^ 2 * f i ^ 2 - 2 * N * S * f i + S ^ 2
      from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [N, S]; ring
  rw [hexp] at hnonneg; linarith [(mul_nonneg_iff_of_pos_left hN).mp hnonneg]

private theorem sum_posDef_of_posSemidef_and_lower [Nonempty ι] {μF : ℝ} (hμF : 0 < μF)
    {H : ι → Matrix (Fin d) (Fin d) ℝ} (hH_psd : ∀ i, (H i).PosSemidef)
    (hLow : ∀ i v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (H i) v⟫) : (∑ i : ι, H i).PosDef := by
  have hHerm : (∑ i : ι, H i).IsHermitian := by
    ext r c; simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hH_psd i).isHermitian r) c
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h0 ↦ hx (by ext j; exact congrFun (congrArg WithLp.ofLp h0) j)
  have hpos : 0 < μF * ‖v‖ ^ 2 := mul_pos hμF (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
  have hsum : ⟪v, matVec (H i₀) v⟫ ≤ ⟪v, matVec (∑ i : ι, H i) v⟫ := by
    rw [sum_matVec, inner_sum]
    exact Finset.single_le_sum (fun i _ ↦ inner_matVec_nonneg (hH_psd i) v) (Finset.mem_univ i₀)
  have htot : 0 < ⟪v, matVec (∑ i : ι, H i) v⟫ := (hpos.trans_le (hLow i₀ v)).trans_le hsum
  rw [inner_matVec_right] at htot; simpa [v] using htot

/-- Unconditional one-step primal-dual linear contraction of quadratic consensus ADMM with penalty
`ρ = G^2`: under `μ_F I ≼ H_i ≼ G^2 I` (`0 < μ_F ≤ G^2`) and zero-sum dual initialization
`∑_i λ_i = 0`, `admmPrimalDualError` contracts by at least `1 - μ_F / (4 * G^2)`. -/
theorem consensus_admm_primal_dual_contraction [Nonempty ι] {μF G : ℝ} (hμF : 0 < μF)
    (hG : 0 < G) (hμG : μF ≤ G ^ 2) {H : ι → Matrix (Fin d) (Fin d) ℝ}
    (g : ι → EuclideanSpace ℝ (Fin d)) (hH_psd : ∀ i, (H i).PosSemidef)
    (hLow : ∀ i v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (H i) v⟫)
    (hHigh : ∀ i v, ⟪v, matVec (H i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2)
    (yPrev : EuclideanSpace ℝ (Fin d)) {lamCurr : ι → EuclideanSpace ℝ (Fin d)}
    (hlam : ∑ i : ι, lamCurr i = 0) :
    let wHat := matVec (∑ i : ι, H i)⁻¹ (∑ i : ι, g i)
    let lamHat := admmOptimalDual H g wHat
    let yiCurr := fun i ↦ agentUpdate (H i) (g i) yPrev (lamCurr i) (G ^ 2)
    let yCurr := serverUpdate yiCurr
    let lamNext := fun i ↦ dualUpdate (lamCurr i) (yiCurr i) yCurr (G ^ 2)
    admmPrimalDualError G yCurr lamNext wHat lamHat ≤
      (1 - μF / (4 * G ^ 2)) * admmPrimalDualError G yPrev lamCurr wHat lamHat := by
  intro wHat lamHat yiCurr yCurr lamNext
  let N : ℝ := Fintype.card ι; let ρ : ℝ := G ^ 2
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hρ : 0 < ρ := sq_pos_of_pos hG
  have hHsum : (∑ i : ι, H i).PosDef := sum_posDef_of_posSemidef_and_lower hμF hH_psd hLow
  let dy : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ yiCurr i - wHat
  let dyBar : EuclideanSpace ℝ (Fin d) := yCurr - wHat
  let dyPrev : EuclideanSpace ℝ (Fin d) := yPrev - wHat
  let dlamCurr : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ lamCurr i - lamHat i
  let dlamNext : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ lamNext i - lamHat i
  have hsum_dlamNext : ∑ i : ι, dlamNext i = 0 := by
    dsimp only [dlamNext]
    rw [Finset.sum_sub_distrib, sum_dualUpdate_eq_zero yiCurr lamCurr hlam ρ,
      sum_admmOptimalDual_eq_zero hHsum g, sub_self]
  have hsum_dy : ∑ i : ι, dy i = N • dyBar := by
    have hsum_yi : ∑ i : ι, yiCurr i = N • yCurr := by
      dsimp only [yCurr]; rw [serverUpdate_def, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
    dsimp only [dy, dyBar]
    rw [Finset.sum_sub_distrib, hsum_yi, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sub]
  have hdlam_diff : ∀ i : ι, dlamNext i - dlamCurr i = ρ • (dy i - dyBar) := fun i ↦ by
    dsimp only [dlamNext, dlamCurr, lamNext, dy, dyBar, ρ]; rw [dualUpdate_def]; abel
  have hkkt : ∀ i : ι, matVec (H i) (dy i) + dlamNext i + ρ • (yCurr - yPrev) = 0 := fun i ↦ by
    have hyi : matVec (H i + ρ • 1) (yiCurr i) = g i - lamCurr i + ρ • yPrev := by
      dsimp only [yiCurr, ρ]; rw [agentUpdate_def]
      exact matVec_mulVec_inv (posDef_add_smul_one (hH_psd i) hρ) _
    rw [add_matVec, smul_matVec, one_matVec] at hyi
    dsimp only [dy, dlamNext, lamNext, lamHat, ρ]
    rw [matVec_sub, dualUpdate_def, admmOptimalDual_def, smul_sub, smul_sub]
    exact (by abel : matVec (H i) (yiCurr i) - matVec (H i) wHat +
      (lamCurr i + (G ^ 2 • yiCurr i - G ^ 2 • yCurr) - (g i - matVec (H i) wHat)) +
      (G ^ 2 • yCurr - G ^ 2 • yPrev) =
      (matVec (H i) (yiCurr i) + G ^ 2 • yiCurr i) - (g i - lamCurr i + G ^ 2 • yPrev)).trans
      (sub_eq_zero.mpr hyi)
  have hA_B_C : 2 * ρ * (∑ i : ι, ⟪dy i, matVec (H i) (dy i)⟫) +
      ((∑ i : ι, ‖dlamNext i‖ ^ 2) - (∑ i : ι, ‖dlamCurr i‖ ^ 2) +
        ∑ i : ι, ‖dlamNext i - dlamCurr i‖ ^ 2) +
      N * ρ ^ 2 * (‖dyBar‖ ^ 2 - ‖dyPrev‖ ^ 2 + ‖yCurr - yPrev‖ ^ 2) = 0 := by
    have hsum0 : ∑ i : ι, ⟪dy i, matVec (H i) (dy i) + dlamNext i + ρ • (yCurr - yPrev)⟫ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hkkt i, inner_zero_right]
    simp only [inner_add_right, Finset.sum_add_distrib] at hsum0
    have h2ρ := congrArg (2 * ρ * ·) hsum0; simp only [mul_add, mul_zero] at h2ρ
    have hB : 2 * ρ * (∑ i : ι, ⟪dy i, dlamNext i⟫) = (∑ i : ι, ‖dlamNext i‖ ^ 2) -
        (∑ i : ι, ‖dlamCurr i‖ ^ 2) + ∑ i : ι, ‖dlamNext i - dlamCurr i‖ ^ 2 := by
      have hshift : ∑ i : ι, ⟪dy i, dlamNext i⟫ = ∑ i : ι, ⟪dy i - dyBar, dlamNext i⟫ := by
        have hzero : ∑ i : ι, ⟪dyBar, dlamNext i⟫ = 0 := by
          rw [← inner_sum, hsum_dlamNext, inner_zero_right]
        simp_rw [show ∀ i : ι, ⟪dy i, dlamNext i⟫ = ⟪dy i - dyBar, dlamNext i⟫ +
          ⟪dyBar, dlamNext i⟫ from fun i ↦ by rw [inner_sub_left (dy i) dyBar (dlamNext i)]; ring]
        rw [Finset.sum_add_distrib, hzero, add_zero]
      rw [hshift, Finset.mul_sum]
      have hterm : ∀ i : ι, 2 * ρ * ⟪dy i - dyBar, dlamNext i⟫ =
          ‖dlamNext i‖ ^ 2 - ‖dlamCurr i‖ ^ 2 + ‖dlamNext i - dlamCurr i‖ ^ 2 := fun i ↦ by
        calc 2 * ρ * ⟪dy i - dyBar, dlamNext i⟫
            = 2 * ⟪ρ • (dy i - dyBar), dlamNext i⟫ := by
              rw [inner_smul_left, RCLike.conj_to_real]; ring
          _ = 2 * ⟪dlamNext i, dlamNext i - dlamCurr i⟫ := by rw [← hdlam_diff i, real_inner_comm]
          _ = ‖dlamNext i‖ ^ 2 - ‖dlamCurr i‖ ^ 2 + ‖dlamNext i - dlamCurr i‖ ^ 2 :=
              two_inner_sub_right _ _
      simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hC : 2 * ρ * (∑ i : ι, ⟪dy i, ρ • (yCurr - yPrev)⟫) =
        N * ρ ^ 2 * (‖dyBar‖ ^ 2 - ‖dyPrev‖ ^ 2 + ‖yCurr - yPrev‖ ^ 2) := by
      have hsub_bar : dyBar - dyPrev = yCurr - yPrev := by dsimp only [dyBar, dyPrev]; abel
      rw [← sum_inner, hsum_dy, ← hsub_bar, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      calc 2 * ρ * (N * (ρ * ⟪dyBar, dyBar - dyPrev⟫))
          = N * ρ ^ 2 * (2 * ⟪dyBar, dyBar - dyPrev⟫) := by ring
        _ = N * ρ ^ 2 * (‖dyBar‖ ^ 2 - ‖dyPrev‖ ^ 2 + ‖dyBar - dyPrev‖ ^ 2) := by
            rw [two_inner_sub_right dyBar dyPrev]
    linarith
  let D : ℝ := ∑ i : ι, ‖dy i‖ ^ 2
  let S : ℝ := N * ‖yCurr - yPrev‖ ^ 2
  let Wnext : ℝ := (∑ i : ι, ‖dlamNext i‖ ^ 2) + N * ρ ^ 2 * ‖dyBar‖ ^ 2
  let Wcurr : ℝ := (∑ i : ι, ‖dlamCurr i‖ ^ 2) + N * ρ ^ 2 * ‖dyPrev‖ ^ 2
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS0 : 0 ≤ S := by positivity
  have hWnext0 : 0 ≤ Wnext := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hdissip : Wnext + 2 * ρ * μF * D + ρ ^ 2 * S ≤ Wcurr := by
    have hcurv : μF * D ≤ ∑ i : ι, ⟪dy i, matVec (H i) (dy i)⟫ := by
      dsimp only [D]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hLow i (dy i)
    have hcurv2 := mul_le_mul_of_nonneg_left hcurv (by positivity : 0 ≤ 2 * ρ)
    have hdiff0 : 0 ≤ ∑ i : ι, ‖dlamNext i - dlamCurr i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [Wnext, Wcurr, S]; linarith
  have hdlam_bound : ∑ i : ι, ‖dlamNext i‖ ^ 2 ≤ 2 * ρ ^ 2 * D + 2 * ρ ^ 2 * S := by
    have hterm : ∀ i : ι, ‖dlamNext i‖ ^ 2 ≤
        2 * ρ ^ 2 * ‖dy i‖ ^ 2 + 2 * ρ ^ 2 * ‖yCurr - yPrev‖ ^ 2 := fun i ↦ by
      have heq : dlamNext i = -(matVec (H i) (dy i) + ρ • (yCurr - yPrev)) :=
        (by abel : dlamNext i = (matVec (H i) (dy i) + dlamNext i + ρ • (yCurr - yPrev)) -
          (matVec (H i) (dy i) + ρ • (yCurr - yPrev))).trans (by rw [hkkt i, zero_sub])
      have hnorm : ‖dlamNext i‖ ≤ ρ * ‖dy i‖ + ρ * ‖yCurr - yPrev‖ := by
        rw [heq, norm_neg]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]; gcongr
        exact norm_matVec_le_of_posSemidef_quadratic_upper_bound (hH_psd i) hρ.le (hHigh i) (dy i)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
        sq_nonneg (ρ * ‖dy i‖ - ρ * ‖yCurr - yPrev‖)]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [D, S, N]; ring
  have hbar_bound : N * ρ ^ 2 * ‖dyBar‖ ^ 2 ≤ ρ ^ 2 * D := by
    have hnorm_bar : N * ‖dyBar‖ ≤ ∑ i : ι, ‖dy i‖ := by
      have h1 : ‖N • dyBar‖ ≤ ∑ i : ι, ‖dy i‖ := hsum_dy ▸ norm_sum_le Finset.univ dy
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hN] at h1
    have hsq_bar : N ^ 2 * ‖dyBar‖ ^ 2 ≤ N * D :=
      (by ring : N ^ 2 * ‖dyBar‖ ^ 2 = (N * ‖dyBar‖) ^ 2).trans_le
        ((pow_le_pow_left₀ (by positivity) hnorm_bar 2).trans
          (sq_sum_le_card_mul_sum_sq fun i ↦ ‖dy i‖))
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : N * ‖dyBar‖ ^ 2 ≤ D) (sq_nonneg ρ)]
  have hWnext_le : Wnext ≤ 3 * ρ ^ 2 * D + 2 * ρ ^ 2 * S := by dsimp only [Wnext]; linarith
  let x : ℝ := μF / (2 * ρ)
  have hx_pos : 0 < x := div_pos hμF (by positivity)
  have hx_half : x ≤ 1 / 2 := by
    dsimp only [x, ρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hstep1 : (1 + x) * Wnext ≤ Wcurr := by
    have h1 := mul_le_mul_of_nonneg_left hWnext_le hx_pos.le
    have h2 : x * (3 * ρ ^ 2 * D + 2 * ρ ^ 2 * S) = (3 / 2) * ρ * μF * D + ρ * μF * S := by
      dsimp only [x]; field_simp [hρ.ne']
    have h3 : 0 ≤ ρ * μF * D := by positivity
    have h4 : ρ * μF * S ≤ ρ ^ 2 * S := by
      have hρS : 0 ≤ ρ * S := by positivity
      dsimp only [ρ] at hρS ⊢; nlinarith
    linarith
  have hstep2 : Wnext ≤ (1 - x / 2) * Wcurr := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by linarith : 0 ≤ 1 - x / 2)
    nlinarith [show 1 ≤ (1 - x / 2) * (1 + x) by nlinarith]
  have hNG4 : N * G ^ 4 ≠ 0 := by positivity
  have hNext_eq : (N * G ^ 4)⁻¹ * Wnext = admmPrimalDualError G yCurr lamNext wHat lamHat := by
    rw [admmPrimalDualError_def]; dsimp only [Wnext, N, ρ, dlamNext, dyBar]; field_simp [hNG4]
  have hCurr_eq : (N * G ^ 4)⁻¹ * Wcurr = admmPrimalDualError G yPrev lamCurr wHat lamHat := by
    rw [admmPrimalDualError_def]; dsimp only [Wcurr, N, ρ, dlamCurr, dyPrev]; field_simp [hNG4]
  calc admmPrimalDualError G yCurr lamNext wHat lamHat
      = (N * G ^ 4)⁻¹ * Wnext := hNext_eq.symm
    _ ≤ (N * G ^ 4)⁻¹ * ((1 - x / 2) * Wcurr) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (1 - x / 2) * ((N * G ^ 4)⁻¹ * Wcurr) := by ring
    _ = (1 - μF / (4 * G ^ 2)) * admmPrimalDualError G yPrev lamCurr wHat lamHat := by
        rw [show 1 - x / 2 = 1 - μF / (4 * G ^ 2) by dsimp only [x, ρ]; ring, hCurr_eq]

/-- If every `H i` is positive semidefinite and the average `(1/N) ∑_i H_i` satisfies a quadratic
lower bound `μBar * ‖v‖^2 ≤ ⟪v, matVec ((N : ℝ)⁻¹ • ∑ i, H i) v⟫` with `0 < μBar`, then
`∑_i H_i` is positive definite. -/
theorem sum_posDef_of_posSemidef_and_avg_lower [Nonempty ι] {μBar : ℝ} (hμBar : 0 < μBar)
    {H : ι → Matrix (Fin d) (Fin d) ℝ} (hH_psd : ∀ i, (H i).PosSemidef)
    (hAvg : ∀ v : EuclideanSpace ℝ (Fin d),
      μBar * ‖v‖ ^ 2 ≤ ⟪v, matVec ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, H i) v⟫) :
    (∑ i : ι, H i).PosDef := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hherm : (∑ i : ι, H i).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hH_psd i).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hv_ne : WithLp.toLp 2 x ≠ 0 := by
    intro h0; apply hx; ext i
    exact congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ WithLp.ofLp u i) h0
  have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hlow := hAvg (WithLp.toLp 2 x)
  rw [smul_matVec, inner_smul_right, inner_matVec_right] at hlow
  have hmul := mul_le_mul_of_nonneg_left hlow hN.le
  rw [mul_inv_cancel_left₀ hN.ne'] at hmul
  have hpos : 0 < (Fintype.card ι : ℝ) * (μBar * ‖WithLp.toLp 2 x‖ ^ 2) := by positivity
  simpa [Matrix.star_eq_conjTranspose, star_trivial] using hpos.trans_le hmul

/-- Unconditional one-step primal-dual linear contraction of quadratic consensus ADMM with penalty
`ρ = G^2` under **averaged** curvature: each `H_i` is only positive semidefinite with
`0 ≼ H_i ≼ G^2 I`, while the average `(1/N) ∑_i H_i` satisfies `(1/N) ∑_i H_i ≽ μBar I`
(`0 < μBar ≤ G^2`). Then `admmPrimalDualError` contracts by at least `1 - μBar / (18 * G^2)`. -/
theorem consensus_admm_primal_dual_contraction_of_avg_lower [Nonempty ι] {μBar G : ℝ}
    (hμBar : 0 < μBar) (hG : 0 < G) (hμG : μBar ≤ G ^ 2) {H : ι → Matrix (Fin d) (Fin d) ℝ}
    (g : ι → EuclideanSpace ℝ (Fin d)) (hH_psd : ∀ i, (H i).PosSemidef)
    (hAvg : ∀ v : EuclideanSpace ℝ (Fin d),
      μBar * ‖v‖ ^ 2 ≤ ⟪v, matVec ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, H i) v⟫)
    (hHigh : ∀ i v, ⟪v, matVec (H i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2)
    (yPrev : EuclideanSpace ℝ (Fin d)) {lamCurr : ι → EuclideanSpace ℝ (Fin d)}
    (hlam : ∑ i : ι, lamCurr i = 0) :
    let wHat := matVec (∑ i : ι, H i)⁻¹ (∑ i : ι, g i)
    let lamHat := admmOptimalDual H g wHat
    let yiCurr := fun i ↦ agentUpdate (H i) (g i) yPrev (lamCurr i) (G ^ 2)
    let yCurr := serverUpdate yiCurr
    let lamNext := fun i ↦ dualUpdate (lamCurr i) (yiCurr i) yCurr (G ^ 2)
    admmPrimalDualError G yCurr lamNext wHat lamHat ≤
      (1 - μBar / (18 * G ^ 2)) * admmPrimalDualError G yPrev lamCurr wHat lamHat := by
  intro wHat lamHat yiCurr yCurr lamNext
  let N : ℝ := Fintype.card ι; let ρ : ℝ := G ^ 2
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hρ : 0 < ρ := sq_pos_of_pos hG
  have hHsum : (∑ i : ι, H i).PosDef := sum_posDef_of_posSemidef_and_avg_lower hμBar hH_psd hAvg
  let dy : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ yiCurr i - wHat
  let dyBar : EuclideanSpace ℝ (Fin d) := yCurr - wHat
  let dyPrev : EuclideanSpace ℝ (Fin d) := yPrev - wHat
  let dlamCurr : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ lamCurr i - lamHat i
  let dlamNext : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ lamNext i - lamHat i
  have hsum_dlamNext : ∑ i : ι, dlamNext i = 0 := by
    dsimp only [dlamNext]
    rw [Finset.sum_sub_distrib, sum_dualUpdate_eq_zero yiCurr lamCurr hlam ρ,
      sum_admmOptimalDual_eq_zero hHsum g, sub_self]
  have hsum_dy : ∑ i : ι, dy i = N • dyBar := by
    have hsum_yi : ∑ i : ι, yiCurr i = N • yCurr := by
      dsimp only [yCurr]; rw [serverUpdate_def, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
    dsimp only [dy, dyBar]
    rw [Finset.sum_sub_distrib, hsum_yi, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sub]
  have hdlam_diff : ∀ i : ι, dlamNext i - dlamCurr i = ρ • (dy i - dyBar) := fun i ↦ by
    dsimp only [dlamNext, dlamCurr, lamNext, dy, dyBar, ρ]; rw [dualUpdate_def]; abel
  have hkkt : ∀ i : ι, matVec (H i) (dy i) + dlamNext i + ρ • (yCurr - yPrev) = 0 := fun i ↦ by
    have hyi : matVec (H i + ρ • 1) (yiCurr i) = g i - lamCurr i + ρ • yPrev := by
      dsimp only [yiCurr, ρ]; rw [agentUpdate_def]
      exact matVec_mulVec_inv (posDef_add_smul_one (hH_psd i) hρ) _
    rw [add_matVec, smul_matVec, one_matVec] at hyi
    dsimp only [dy, dlamNext, lamNext, lamHat, ρ]
    rw [matVec_sub, dualUpdate_def, admmOptimalDual_def, smul_sub, smul_sub]
    exact (by abel : matVec (H i) (yiCurr i) - matVec (H i) wHat +
      (lamCurr i + (G ^ 2 • yiCurr i - G ^ 2 • yCurr) - (g i - matVec (H i) wHat)) +
      (G ^ 2 • yCurr - G ^ 2 • yPrev) =
      (matVec (H i) (yiCurr i) + G ^ 2 • yiCurr i) - (g i - lamCurr i + G ^ 2 • yPrev)).trans
      (sub_eq_zero.mpr hyi)
  have hA_B_C : 2 * ρ * (∑ i : ι, ⟪dy i, matVec (H i) (dy i)⟫) +
      ((∑ i : ι, ‖dlamNext i‖ ^ 2) - (∑ i : ι, ‖dlamCurr i‖ ^ 2) +
        ∑ i : ι, ‖dlamNext i - dlamCurr i‖ ^ 2) +
      N * ρ ^ 2 * (‖dyBar‖ ^ 2 - ‖dyPrev‖ ^ 2 + ‖yCurr - yPrev‖ ^ 2) = 0 := by
    have hsum0 : ∑ i : ι, ⟪dy i, matVec (H i) (dy i) + dlamNext i + ρ • (yCurr - yPrev)⟫ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hkkt i, inner_zero_right]
    simp only [inner_add_right, Finset.sum_add_distrib] at hsum0
    have h2ρ := congrArg (2 * ρ * ·) hsum0; simp only [mul_add, mul_zero] at h2ρ
    have hB : 2 * ρ * (∑ i : ι, ⟪dy i, dlamNext i⟫) = (∑ i : ι, ‖dlamNext i‖ ^ 2) -
        (∑ i : ι, ‖dlamCurr i‖ ^ 2) + ∑ i : ι, ‖dlamNext i - dlamCurr i‖ ^ 2 := by
      have hshift : ∑ i : ι, ⟪dy i, dlamNext i⟫ = ∑ i : ι, ⟪dy i - dyBar, dlamNext i⟫ := by
        have hzero : ∑ i : ι, ⟪dyBar, dlamNext i⟫ = 0 := by
          rw [← inner_sum, hsum_dlamNext, inner_zero_right]
        simp_rw [show ∀ i : ι, ⟪dy i, dlamNext i⟫ = ⟪dy i - dyBar, dlamNext i⟫ +
          ⟪dyBar, dlamNext i⟫ from fun i ↦ by rw [inner_sub_left (dy i) dyBar (dlamNext i)]; ring]
        rw [Finset.sum_add_distrib, hzero, add_zero]
      rw [hshift, Finset.mul_sum]
      have hterm : ∀ i : ι, 2 * ρ * ⟪dy i - dyBar, dlamNext i⟫ =
          ‖dlamNext i‖ ^ 2 - ‖dlamCurr i‖ ^ 2 + ‖dlamNext i - dlamCurr i‖ ^ 2 := fun i ↦ by
        calc 2 * ρ * ⟪dy i - dyBar, dlamNext i⟫
            = 2 * ⟪ρ • (dy i - dyBar), dlamNext i⟫ := by
              rw [inner_smul_left, RCLike.conj_to_real]; ring
          _ = 2 * ⟪dlamNext i, dlamNext i - dlamCurr i⟫ := by rw [← hdlam_diff i, real_inner_comm]
          _ = ‖dlamNext i‖ ^ 2 - ‖dlamCurr i‖ ^ 2 + ‖dlamNext i - dlamCurr i‖ ^ 2 :=
              two_inner_sub_right _ _
      simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hC : 2 * ρ * (∑ i : ι, ⟪dy i, ρ • (yCurr - yPrev)⟫) =
        N * ρ ^ 2 * (‖dyBar‖ ^ 2 - ‖dyPrev‖ ^ 2 + ‖yCurr - yPrev‖ ^ 2) := by
      have hsub_bar : dyBar - dyPrev = yCurr - yPrev := by dsimp only [dyBar, dyPrev]; abel
      rw [← sum_inner, hsum_dy, ← hsub_bar, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      calc 2 * ρ * (N * (ρ * ⟪dyBar, dyBar - dyPrev⟫))
          = N * ρ ^ 2 * (2 * ⟪dyBar, dyBar - dyPrev⟫) := by ring
        _ = N * ρ ^ 2 * (‖dyBar‖ ^ 2 - ‖dyPrev‖ ^ 2 + ‖dyBar - dyPrev‖ ^ 2) := by
            rw [two_inner_sub_right dyBar dyPrev]
    linarith
  let D : ℝ := ∑ i : ι, ‖dy i‖ ^ 2
  let Δcons : ℝ := ∑ i : ι, ‖dy i - dyBar‖ ^ 2
  let S : ℝ := N * ‖yCurr - yPrev‖ ^ 2
  let Wnext : ℝ := (∑ i : ι, ‖dlamNext i‖ ^ 2) + N * ρ ^ 2 * ‖dyBar‖ ^ 2
  let Wcurr : ℝ := (∑ i : ι, ‖dlamCurr i‖ ^ 2) + N * ρ ^ 2 * ‖dyPrev‖ ^ 2
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hΔ0 : 0 ≤ Δcons := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS0 : 0 ≤ S := by positivity
  have hdiff_eq : ∑ i : ι, ‖dlamNext i - dlamCurr i‖ ^ 2 = ρ ^ 2 * Δcons := by
    dsimp only [Δcons]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdlam_diff i, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow]
  have hD_pyth : D = N * ‖dyBar‖ ^ 2 + Δcons := by
    have hsum_dev : ∑ i : ι, (dy i - dyBar) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_dy, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, sub_self]
    have hcross : ∑ i : ι, ⟪dyBar, dy i - dyBar⟫ = 0 := by
      rw [← inner_sum, hsum_dev, inner_zero_right]
    have hpt : ∀ i : ι, ‖dy i‖ ^ 2 = ‖dyBar‖ ^ 2 + 2 * ⟪dyBar, dy i - dyBar⟫ + ‖dy i - dyBar‖ ^ 2 :=
      fun i ↦ by
        have hsplit : dy i = dyBar + (dy i - dyBar) := by abel
        conv_lhs => rw [hsplit]
        rw [norm_add_sq_real]
    dsimp only [D, Δcons]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  have hcurv_pt : ∀ i : ι,
      (1 / 4 : ℝ) * ⟪dyBar, matVec (H i) dyBar⟫ - (1 / 3 : ℝ) * ρ * ‖dy i - dyBar‖ ^ 2 ≤
        ⟪dy i, matVec (H i) (dy i)⟫ := fun i ↦ by
    set a := dyBar; set b := dy i - dyBar
    have hab : dy i = a + b := by dsimp only [a, b]; abel
    have hpsd_comb : 0 ≤ ⟪(3 : ℝ) • a + (4 : ℝ) • b, matVec (H i) ((3 : ℝ) • a + (4 : ℝ) • b)⟫ := by
      rw [inner_matVec_right]
      simpa [star_trivial] using (hH_psd i).dotProduct_mulVec_nonneg
        (WithLp.ofLp ((3 : ℝ) • a + (4 : ℝ) • b))
    have hsym : ⟪b, matVec (H i) a⟫ = ⟪a, matVec (H i) b⟫ := by
      rw [inner_matVec_right, inner_matVec_right, Matrix.dotProduct_mulVec, dotProduct_comm,
        ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        (hH_psd i).isHermitian.eq]
    have hexp1 : ⟪(3 : ℝ) • a + (4 : ℝ) • b, matVec (H i) ((3 : ℝ) • a + (4 : ℝ) • b)⟫ =
        9 * ⟪a, matVec (H i) a⟫ + 24 * ⟪a, matVec (H i) b⟫ + 16 * ⟪b, matVec (H i) b⟫ := by
      rw [matVec_add, matVec_smul, matVec_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        RCLike.conj_to_real, RCLike.conj_to_real, hsym]
      ring
    have hexp2 : ⟪a + b, matVec (H i) (a + b)⟫ =
        ⟪a, matVec (H i) a⟫ + 2 * ⟪a, matVec (H i) b⟫ + ⟪b, matVec (H i) b⟫ := by
      rw [matVec_add, inner_add_left, inner_add_right, inner_add_right, hsym]; ring
    have hhigh_b : ⟪b, matVec (H i) b⟫ ≤ ρ * ‖b‖ ^ 2 := hHigh i b
    rw [hab, hexp2]; rw [hexp1] at hpsd_comb; linarith
  have hcurv_sum : (1 / 4 : ℝ) * (N * μBar * ‖dyBar‖ ^ 2) - (1 / 3 : ℝ) * ρ * Δcons ≤
      ∑ i : ι, ⟪dy i, matVec (H i) (dy i)⟫ := by
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcurv_pt i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have hsum_H : N * μBar * ‖dyBar‖ ^ 2 ≤ ∑ i : ι, ⟪dyBar, matVec (H i) dyBar⟫ := by
      have hlow := hAvg dyBar
      rw [smul_matVec, sum_matVec, inner_smul_right, inner_sum] at hlow
      have hmul := mul_le_mul_of_nonneg_left hlow hN.le
      rw [mul_inv_cancel_left₀ hN.ne'] at hmul
      linarith
    dsimp only [Δcons]; linarith
  have hdissip : Wnext + (1 / 3 : ℝ) * ρ * μBar * D + ρ ^ 2 * S ≤ Wcurr := by
    have h2ρ := mul_le_mul_of_nonneg_left hcurv_sum (by positivity : 0 ≤ 2 * ρ)
    have hbar_ge : (1 / 3 : ℝ) * ρ * μBar * (N * ‖dyBar‖ ^ 2) ≤
        (1 / 2 : ℝ) * ρ * (N * μBar * ‖dyBar‖ ^ 2) := by
      have : 0 ≤ ρ * μBar * (N * ‖dyBar‖ ^ 2) := by positivity
      linarith
    have hcons_ge : (1 / 3 : ℝ) * ρ * μBar * Δcons ≤ (1 / 3 : ℝ) * ρ ^ 2 * Δcons := by
      have hmul := mul_le_mul_of_nonneg_left hμG (by positivity : 0 ≤ (1 / 3 : ℝ) * ρ * Δcons)
      dsimp only [ρ] at hmul ⊢; linarith
    have hcomb : (1 / 3 : ℝ) * ρ * μBar * D ≤
        2 * ρ * (∑ i : ι, ⟪dy i, matVec (H i) (dy i)⟫) + ρ ^ 2 * Δcons := by
      rw [hD_pyth]; linarith
    dsimp only [Wnext, Wcurr, S]; rw [hdiff_eq] at hA_B_C; linarith
  have hdlam_bound : ∑ i : ι, ‖dlamNext i‖ ^ 2 ≤ 2 * ρ ^ 2 * D + 2 * ρ ^ 2 * S := by
    have hterm : ∀ i : ι, ‖dlamNext i‖ ^ 2 ≤
        2 * ρ ^ 2 * ‖dy i‖ ^ 2 + 2 * ρ ^ 2 * ‖yCurr - yPrev‖ ^ 2 := fun i ↦ by
      have heq : dlamNext i = -(matVec (H i) (dy i) + ρ • (yCurr - yPrev)) :=
        (by abel : dlamNext i = (matVec (H i) (dy i) + dlamNext i + ρ • (yCurr - yPrev)) -
          (matVec (H i) (dy i) + ρ • (yCurr - yPrev))).trans (by rw [hkkt i, zero_sub])
      have hnorm : ‖dlamNext i‖ ≤ ρ * ‖dy i‖ + ρ * ‖yCurr - yPrev‖ := by
        rw [heq, norm_neg]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]; gcongr
        exact norm_matVec_le_of_posSemidef_quadratic_upper_bound (hH_psd i) hρ.le (hHigh i) (dy i)
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
        sq_nonneg (ρ * ‖dy i‖ - ρ * ‖yCurr - yPrev‖)]
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [D, S, N]; ring
  have hbar_bound : N * ρ ^ 2 * ‖dyBar‖ ^ 2 ≤ ρ ^ 2 * D := by
    rw [hD_pyth]; nlinarith only [sq_nonneg ρ, hΔ0]
  have hWnext_le : Wnext ≤ 3 * ρ ^ 2 * D + 2 * ρ ^ 2 * S := by dsimp only [Wnext]; linarith
  have hWnext0 : 0 ≤ Wnext := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  let x : ℝ := μBar / (9 * ρ)
  have hx_pos : 0 < x := div_pos hμBar (by positivity)
  have hx_half : x ≤ 1 / 2 := by
    dsimp only [x, ρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hstep1 : (1 + x) * Wnext ≤ Wcurr := by
    have h1 := mul_le_mul_of_nonneg_left hWnext_le hx_pos.le
    have h2 : x * (3 * ρ ^ 2 * D + 2 * ρ ^ 2 * S) =
        (1 / 3 : ℝ) * ρ * μBar * D + (2 / 9 : ℝ) * ρ * μBar * S := by
      dsimp only [x]; field_simp [hρ.ne']; ring
    have h4 : (2 / 9 : ℝ) * ρ * μBar * S ≤ ρ ^ 2 * S := by
      have hmul := mul_le_mul_of_nonneg_left hμG (by positivity : 0 ≤ ρ * S)
      have hρS : 0 ≤ ρ ^ 2 * S := by positivity
      dsimp only [ρ] at hmul hρS ⊢; linarith
    linarith
  have hstep2 : Wnext ≤ (1 - x / 2) * Wcurr := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by linarith only [hx_half] : 0 ≤ 1 - x / 2)
    have hprod : 1 ≤ (1 - x / 2) * (1 + x) := by nlinarith only [hx_pos, hx_half]
    nlinarith only [hmul, hprod, hWnext0]
  have hNG4 : N * G ^ 4 ≠ 0 := by positivity
  have hNext_eq : (N * G ^ 4)⁻¹ * Wnext = admmPrimalDualError G yCurr lamNext wHat lamHat := by
    rw [admmPrimalDualError_def]; dsimp only [Wnext, N, ρ, dlamNext, dyBar]; field_simp [hNG4]
  have hCurr_eq : (N * G ^ 4)⁻¹ * Wcurr = admmPrimalDualError G yPrev lamCurr wHat lamHat := by
    rw [admmPrimalDualError_def]; dsimp only [Wcurr, N, ρ, dlamCurr, dyPrev]; field_simp [hNG4]
  calc admmPrimalDualError G yCurr lamNext wHat lamHat
      = (N * G ^ 4)⁻¹ * Wnext := hNext_eq.symm
    _ ≤ (N * G ^ 4)⁻¹ * ((1 - x / 2) * Wcurr) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (1 - x / 2) * ((N * G ^ 4)⁻¹ * Wcurr) := by ring
    _ = (1 - μBar / (18 * G ^ 2)) * admmPrimalDualError G yPrev lamCurr wHat lamHat := by
        rw [show 1 - x / 2 = 1 - μBar / (18 * G ^ 2) by dsimp only [x, ρ]; ring, hCurr_eq]

/-- One inner consensus ADMM step updating `(y, lam)` on fixed local problems `(H, g)` with
penalty `ρ`. -/
noncomputable def admmInnerStep (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × (ι → EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) × (ι → EuclideanSpace ℝ (Fin d)) :=
  let yi := fun i ↦ agentUpdate (H i) (g i) state.1 (state.2 i) ρ
  let y := serverUpdate yi
  let lam := fun i ↦ dualUpdate (state.2 i) (yi i) y ρ
  (y, lam)

/-- Definitional unfolding of `admmInnerStep`. -/
theorem admmInnerStep_def (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × (ι → EuclideanSpace ℝ (Fin d))) :
    admmInnerStep H g ρ state =
      let yi := fun i ↦ agentUpdate (H i) (g i) state.1 (state.2 i) ρ
      let y := serverUpdate yi
      (y, fun i ↦ dualUpdate (state.2 i) (yi i) y ρ) := by rfl

/-- `T` inner consensus ADMM steps starting from zero initialization `(0, 0)` on `(H, g)`. -/
noncomputable def admmInnerRun (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (T : ℕ) :
    EuclideanSpace ℝ (Fin d) × (ι → EuclideanSpace ℝ (Fin d)) :=
  (admmInnerStep H g ρ)^[T] (0, fun _ ↦ 0)

/-- At `T = 0`, `admmInnerRun` returns `(0, 0)`. -/
@[simp] theorem admmInnerRun_zero (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    admmInnerRun H g ρ 0 = (0, fun _ ↦ 0) := by rfl

/-- One-step recursion for `admmInnerRun`. -/
@[simp] theorem admmInnerRun_succ (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (T : ℕ) :
    admmInnerRun H g ρ (T + 1) = admmInnerStep H g ρ (admmInnerRun H g ρ T) :=
  Function.iterate_succ_apply' (admmInnerStep H g ρ) T (0, fun _ ↦ 0)

/-- Zero-sum dual invariant across all inner ADMM rounds `T`. -/
theorem admmInnerRun_sum_dual_eq_zero [Nonempty ι] (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (T : ℕ) :
    ∑ i : ι, (admmInnerRun H g ρ T).2 i = 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [admmInnerRun_succ, admmInnerStep_def]
    exact sum_dualUpdate_eq_zero _ _ ih ρ

/-- `T`-step geometric contraction of `admmInnerRun` under averaged curvature. -/
theorem admmInnerRun_contraction_of_avg_lower [Nonempty ι] {μBar G : ℝ}
    (hμBar : 0 < μBar) (hG : 0 < G) (hμG : μBar ≤ G ^ 2) {H : ι → Matrix (Fin d) (Fin d) ℝ}
    (g : ι → EuclideanSpace ℝ (Fin d)) (hH_psd : ∀ i, (H i).PosSemidef)
    (hAvg : ∀ v : EuclideanSpace ℝ (Fin d),
      μBar * ‖v‖ ^ 2 ≤ ⟪v, matVec ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, H i) v⟫)
    (hHigh : ∀ i v, ⟪v, matVec (H i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2) (T : ℕ) :
    let wHat := matVec (∑ i : ι, H i)⁻¹ (∑ i : ι, g i)
    let lamHat := admmOptimalDual H g wHat
    admmPrimalDualError G (admmInnerRun H g (G ^ 2) T).1 (admmInnerRun H g (G ^ 2) T).2
        wHat lamHat ≤
      (1 - μBar / (18 * G ^ 2)) ^ T *
        admmPrimalDualError G 0 (fun _ ↦ 0) wHat lamHat := by
  intro wHat lamHat
  have hfac_nonneg : 0 ≤ 1 - μBar / (18 * G ^ 2) := by
    have hdiv : μBar / (18 * G ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_pos_of_pos hG]
    linarith
  induction T with
  | zero => simp
  | succ T ih =>
    rw [admmInnerRun_succ, admmInnerStep_def]
    have hstep := consensus_admm_primal_dual_contraction_of_avg_lower hμBar hG hμG g hH_psd
      hAvg hHigh (admmInnerRun H g (G ^ 2) T).1
      (admmInnerRun_sum_dual_eq_zero H g (G ^ 2) T)
    calc admmPrimalDualError G _ _ wHat lamHat
        ≤ (1 - μBar / (18 * G ^ 2)) *
            admmPrimalDualError G (admmInnerRun H g (G ^ 2) T).1
              (admmInnerRun H g (G ^ 2) T).2 wHat lamHat := hstep
      _ ≤ (1 - μBar / (18 * G ^ 2)) *
            ((1 - μBar / (18 * G ^ 2)) ^ T *
              admmPrimalDualError G 0 (fun _ ↦ 0) wHat lamHat) :=
          mul_le_mul_of_nonneg_left ih hfac_nonneg
      _ = (1 - μBar / (18 * G ^ 2)) ^ (T + 1) *
            admmPrimalDualError G 0 (fun _ ↦ 0) wHat lamHat := by rw [pow_succ']; ring

/-- Upper bound on the zero-initialized primal-dual ADMM error in terms of local gradient norms
and the consensus solution norm `‖wHat‖`. -/
theorem admmPrimalDualError_zero_le [Nonempty ι] {G : ℝ} (hG : 0 < G)
    {H : ι → Matrix (Fin d) (Fin d) ℝ} (g : ι → EuclideanSpace ℝ (Fin d))
    (hH_psd : ∀ i, (H i).PosSemidef)
    (hHigh : ∀ i v, ⟪v, matVec (H i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2)
    (wHat : EuclideanSpace ℝ (Fin d)) :
    admmPrimalDualError G 0 (fun _ ↦ 0) wHat (admmOptimalDual H g wHat) ≤
      (2 / ((Fintype.card ι : ℝ) * G ^ 4)) * (∑ i : ι, ‖g i‖ ^ 2) + 3 * ‖wHat‖ ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hG4 : 0 < G ^ 4 := by positivity
  rw [admmPrimalDualError_def]
  have hpt : ∀ i : ι, ‖(0 : EuclideanSpace ℝ (Fin d)) - admmOptimalDual H g wHat i‖ ^ 2 ≤
      2 * ‖g i‖ ^ 2 + 2 * G ^ 4 * ‖wHat‖ ^ 2 := fun i ↦ by
    rw [zero_sub, norm_neg, admmOptimalDual_def]
    have hnorm : ‖g i - matVec (H i) wHat‖ ≤ ‖g i‖ + G ^ 2 * ‖wHat‖ := by
      refine (norm_sub_le _ _).trans ?_
      gcongr
      exact norm_matVec_le_of_posSemidef_quadratic_upper_bound (hH_psd i) (sq_nonneg G) (hHigh i) _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖g i‖ - G ^ 2 * ‖wHat‖)]
  have hsum : ∑ i : ι, ‖(0 : EuclideanSpace ℝ (Fin d)) - admmOptimalDual H g wHat i‖ ^ 2 ≤
      2 * (∑ i : ι, ‖g i‖ ^ 2) + 2 * (Fintype.card ι : ℝ) * G ^ 4 * ‖wHat‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [zero_sub, norm_neg]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity :
    0 ≤ (Fintype.card ι : ℝ) * G ^ 4))
  have hrhs : ((Fintype.card ι : ℝ) * G ^ 4)⁻¹ *
      (2 * (∑ i : ι, ‖g i‖ ^ 2) + 2 * (Fintype.card ι : ℝ) * G ^ 4 * ‖wHat‖ ^ 2) + ‖wHat‖ ^ 2 =
      (2 / ((Fintype.card ι : ℝ) * G ^ 4)) * (∑ i : ι, ‖g i‖ ^ 2) + 3 * ‖wHat‖ ^ 2 := by
    field_simp [hN.ne', hG4.ne']; ring
  linarith

/-- One outer parameter step of multi-step `FedNPG-ADMM`: executes `T` inner consensus ADMM rounds
on `(H, g)` with penalty `ρ` and takes a step of size `η` along the consensus output. -/
noncomputable def fedNpgAdmmMultiStep (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (T : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  θ + η • (admmInnerRun H g ρ T).1

/-- Definitional unfolding of `fedNpgAdmmMultiStep`. -/
theorem fedNpgAdmmMultiStep_def (H : ι → Matrix (Fin d) (Fin d) ℝ)
    (g : ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (T : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    fedNpgAdmmMultiStep H g ρ η T θ = θ + η • (admmInnerRun H g ρ T).1 := by rfl

/-- Outer trajectory of multi-step `FedNPG-ADMM` executing `T` inner ADMM rounds at each outer
iteration `k`. -/
noncomputable def fedNpgAdmmMultiStepRun (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ)
    (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (T : ℕ)
    (θ0 : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ0
  | k + 1 => fedNpgAdmmMultiStep (Hseq k) (gseq k) ρ η T
      (fedNpgAdmmMultiStepRun Hseq gseq ρ η T θ0 k)

/-- At `k = 0`, `fedNpgAdmmMultiStepRun` equals `θ0`. -/
@[simp] theorem fedNpgAdmmMultiStepRun_zero (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ)
    (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (T : ℕ)
    (θ0 : EuclideanSpace ℝ (Fin d)) :
    fedNpgAdmmMultiStepRun Hseq gseq ρ η T θ0 0 = θ0 := by rfl

/-- One-step recursion for `fedNpgAdmmMultiStepRun`. -/
@[simp] theorem fedNpgAdmmMultiStepRun_succ (Hseq : ℕ → ι → Matrix (Fin d) (Fin d) ℝ)
    (gseq : ℕ → ι → EuclideanSpace ℝ (Fin d)) (ρ η : ℝ) (T : ℕ)
    (θ0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    fedNpgAdmmMultiStepRun Hseq gseq ρ η T θ0 (k + 1) =
      fedNpgAdmmMultiStep (Hseq k) (gseq k) ρ η T
        (fedNpgAdmmMultiStepRun Hseq gseq ρ η T θ0 k) := by rfl

end PrimalDualContraction

end Papers.arxiv_2310_19807
