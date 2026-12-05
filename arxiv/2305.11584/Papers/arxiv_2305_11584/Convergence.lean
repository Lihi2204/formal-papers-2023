module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Shixiang Chen, Liang
   Ding, Dacheng Tao, "Dynamic Regularized Sharpness Aware Minimization in Federated Learning:
   Approaching Global Consistency and Smooth Landscape", arXiv:2305.11584 (v2),
   https://arxiv.org/abs/2305.11584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2305_11584.ConvergenceLemmas
public import Papers.arxiv_2305_11584.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Federated Dynamic Regularized SAM: Smoothness Descent, Theorem 4.1, and Consistency

This module formalizes the one-round smoothness descent inequality, Theorem 4.1 (non-convex
`O(1 / T)` convergence with `n ×` linear speedup), Remark 4.3 (asymptotic local-global model
consistency), and a concrete two-client trajectory non-vacuity witness of `arXiv:2305.11584v2`
under standard Lean axioms:

1. **Smoothness descent (`\label{smoothness}`, `text/appendix.tex:407-424`)**:
   - `smoothness_descent_step` (finite-sum uniform average over `n`-element active subsets) and
     `smoothness_descent_step_integral` (`ProbabilityTheory.IsUniformFintype` Bochner form).
2. **Theorem 4.1 (`\label{theorem1}`, `text/theoretical_analysis.tex:17-27`,
   `text/appendix.tex:425-472`)**:
   - `FedSMOORoundTrajectory`: multi-round trajectory structure capturing `T ≥ 1` communication
     rounds of `FedSMOO` under standing smoothness, lower-boundedness, and step-size assumptions.
   - `lyapunov_telescope`, `theorem1_repaired`, `theorem1_repaired_rate`, and
     `theorem1_full_participation` (with exact full-participation Lyapunov weights
     `p = L * (1 + 2 * β * L) / (2 * (1 - 156 * β ^ 2 * L ^ 2))` and
     `q = 36 * β ^ 2 * L ^ 2 * p`).
   - Erratum 3 counterexamples `not_theorem1_literal_negative_kappa_r` and
     `not_theorem1_remainder_linear_in_kappa_r` showing why Theorem 4.1's literal statement in
     `text/theoretical_analysis.tex:23` fails for unguarded `κ_r < 0` and large `κ_r > 0`.
3. **Remark 4.3 (`text/theoretical_analysis.tex:31-33`)**:
   - `remark_local_global_consistency_identity` and `remark_asymptotic_consistency`.
4. **Non-vacuity witness**:
   - `exists_fedSMOO_trajectory_witness`: concrete 2-client quadratic instantiation on `ℝ`.

## Main declarations

* `Papers.«arxiv-2305.11584».smoothness_descent_step`,
  `Papers.«arxiv-2305.11584».smoothness_descent_step_integral`
* `Papers.«arxiv-2305.11584».FedSMOORoundTrajectory`,
  `Papers.«arxiv-2305.11584».theorem1_repaired`,
  `Papers.«arxiv-2305.11584».theorem1_repaired_rate`,
  `Papers.«arxiv-2305.11584».theorem1_full_participation`
* `Papers.«arxiv-2305.11584».not_theorem1_literal_negative_kappa_r`,
  `Papers.«arxiv-2305.11584».not_theorem1_remainder_linear_in_kappa_r`
* `Papers.«arxiv-2305.11584».remark_local_global_consistency_identity`,
  `Papers.«arxiv-2305.11584».remark_asymptotic_consistency`
* `Papers.«arxiv-2305.11584».exists_fedSMOO_trajectory_witness`

## Source correspondence

* `text/appendix.tex`:
  - Smoothness descent `\label{smoothness}` (lines 407–424):
    `smoothness_descent_step`, `smoothness_descent_step_integral`.
  - Lyapunov combination and telescoping proof of Theorem 4.1 (lines 425–472):
    `lyapunov_telescope`, `theorem1_repaired`, `theorem1_repaired_rate`,
    `theorem1_full_participation`.
* `text/theoretical_analysis.tex`:
  - Theorem 4.1 `\label{theorem1}` (lines 17–27): `theorem1_repaired`, `theorem1_repaired_rate`,
    `not_theorem1_literal_negative_kappa_r`, `not_theorem1_remainder_linear_in_kappa_r`.
  - Remark 4.3 (lines 31–33): `remark_local_global_consistency_identity`,
    `remark_asymptotic_consistency`.

## Formalization notes

3. **Theorem 4.1 (`text/theoretical_analysis.tex:19-26`, `text/appendix.tex:449, 459-460, 465,
469`)**:
   - In `text/theoretical_analysis.tex:19`, `κ_r ∈ ℝ` is not required to be nonnegative, so taking
     `r = 4 * κ_r` with `κ_r = -1` makes the literal bound in Eq. (1) strictly negative while
     `‖∇f(w̄^0)‖ ^ 2 ≥ 0` (`not_theorem1_literal_negative_kappa_r`).
   - In `text/appendix.tex:449, 465, 469`, the single-round error `(1 + 30 * p * β) * β * L ^ 2 *
     r ^ 2` from Eq. (`\label{smoothness}`) is miscopied with `β ^ 2`, written without division by
     `ζ` in line 469, and then substituted in `text/theoretical_analysis.tex:23` as linear in
     `κ_r` (`(1 / n) * 3 * β * L * κ_r`) rather than quadratic in `r ^ 2 ≤ 16 * κ_r ^ 2 / (n * T)`
     (`not_theorem1_remainder_linear_in_kappa_r`). In v2 `text/appendix.tex:460`, `q = 36 * n *
     β ^ 2 * L ^ 2 * p / (3 * n - 2 * m)` includes `p`, but is positive only when `3 * n > 2 * m`.
   - `FedSMOORoundTrajectory` formalizes deterministic exact-argmin virtual iterates (`hopt`,
     without stochastic gradient variance `σ_l` from Assumption 2) and tightens the step-size
     condition to `β ≤ n / (30 * m * L)` so `theorem1_repaired` holds for all `0 < n ≤ m`.
-/

public section

namespace Papers.arxiv_2305_11584

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

private theorem nonempty_subsetCard {m n : ℕ} (hnm : n ≤ m) :
    Nonempty {S : Finset (Fin m) // S.card = n} := by
  refine ⟨⟨Finset.univ.filter (fun i : Fin m ↦ i.1 < n), ?_⟩⟩
  have hbij : Finset.univ.filter (fun i : Fin m ↦ i.1 < n) =
      (Finset.range n).attachFin (fun k hk ↦ lt_of_lt_of_le (Finset.mem_range.mp hk) hnm) := by
    ext i; simp
  rw [hbij, Finset.card_attachFin, Finset.card_range]

/-! ### 1. One-Round Smoothness Descent (`\label{smoothness}`) -/

section SmoothnessDescent

/-- **Smoothness descent (`\label{smoothness}`, finite-sum uniform average form)**: under
`AllClientsLSmooth L f grad_f`, bounded perturbations `‖ŝ_i^t‖ ≤ r`, virtual optimality
`β • (∇ℱ_i(w̃_i^t) - λ_i^t) + (w̃_i^t - w^t) = 0`, and `w̄^t = w^t + β • λ^t`,
`𝔼_S[f(w̄^{t+1})] ≤ f(w̄^t) + β * L ^ 2 * r ^ 2 + (L * (1 + 2 * β * L) / 2) * υ^t -
(β / 2) * ‖∇f(w̄^t)‖ ^ 2`. -/
theorem smoothness_descent_step {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L β r : ℝ} (hβ : 0 < β)
    {f : Fin m → E → ℝ} {grad_f : Fin m → E → E} (hL : AllClientsLSmooth L f grad_f)
    (wGlobal lamGlobal wBar : E) (wPrev wTilde sHatCurr lam gradF : Fin m → E)
    (hsCurr : ∀ i : Fin m, ‖sHatCurr i‖ ≤ r)
    (hgradF_i : ∀ i : Fin m, gradF i = grad_f i (wTilde i + sHatCurr i))
    (hopt : ∀ i : Fin m, β • (gradF i - lam i) + (wTilde i - wGlobal) = 0)
    (hlamGlobal : lamGlobal = (m : ℝ)⁻¹ • ∑ i : Fin m, lam i)
    (hwBar : wBar = wGlobal + β • lamGlobal) :
    let α := {S : Finset (Fin m) // S.card = n}
    let wNext : Finset (Fin m) → Fin m → E := fun S i ↦ if i ∈ S then wTilde i else wPrev i
    let υ := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2
    (Fintype.card α : ℝ)⁻¹ *
        ∑ S : α, fedObjective f (fedSMOOServerAvg S.1 (wNext S.1)) ≤
      fedObjective f wBar + β * L ^ 2 * r ^ 2 +
        (L * (1 + 2 * β * L) / 2) * υ - (β / 2) * ‖fedGrad grad_f wBar‖ ^ 2 := by
  intro α wNext υ
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL' := allClientsLSmooth_iff.mp hL
  have hL_fed := hL.hasLipschitzGrad_fedObjective hm
  let i₀ : Fin m := ⟨0, hm⟩
  have hL_nn : 0 ≤ L := (hL' i₀).nonneg
  have hr_nn : 0 ≤ r := (norm_nonneg (sHatCurr i₀)).trans (hsCurr i₀)
  have hne_alpha : Nonempty α := nonempty_subsetCard hnm
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hS_desc : ∀ S : α,
      fedObjective f (fedSMOOServerAvg S.1 (wNext S.1)) ≤
        fedObjective f wBar +
          ⟪fedGrad grad_f wBar, fedSMOOServerAvg S.1 (wNext S.1) - wBar⟫ +
          (L / 2) * ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2 := fun S ↦
    hL_fed.apply_le_add_inner_add_div_norm_sq wBar (fedSMOOServerAvg S.1 (wNext S.1))
  have hl1 := lemma_l1_finite_sum hn hnm wGlobal lamGlobal wBar wPrev wTilde lam gradF
    hopt hlamGlobal hwBar
  have hstep_sq := bound_of_overline_w_finite_sum hn hnm wBar wPrev wTilde
  have hgrad_err : ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gradF i - fedGrad grad_f wBar‖ ^ 2 ≤
      2 * L ^ 2 * r ^ 2 + 2 * L ^ 2 * υ := by
    have hvec : (m : ℝ)⁻¹ • ∑ i : Fin m, gradF i - fedGrad grad_f wBar =
        (m : ℝ)⁻¹ • ∑ i : Fin m, (gradF i - grad_f i wBar) := by
      rw [fedGrad_apply, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (fun i : Fin m ↦ gradF i - grad_f i wBar)
    have hpt : ∀ i : Fin m,
        ‖gradF i - grad_f i wBar‖ ^ 2 ≤ 2 * L ^ 2 * r ^ 2 + 2 * L ^ 2 * ‖wTilde i - wBar‖ ^ 2 := by
      intro i
      have hdecomp : gradF i - grad_f i wBar =
          (grad_f i (wTilde i + sHatCurr i) - grad_f i (wTilde i)) +
            (grad_f i (wTilde i) - grad_f i wBar) := by rw [hgradF_i i]; abel
      have hy := norm_add_sq_le_young
        (grad_f i (wTilde i + sHatCurr i) - grad_f i (wTilde i))
        (grad_f i (wTilde i) - grad_f i wBar) zero_lt_one
      rw [← hdecomp] at hy
      have hl1_i :
          ‖grad_f i (wTilde i + sHatCurr i) - grad_f i (wTilde i)‖ ^ 2 ≤ L ^ 2 * r ^ 2 := by
        have hl := (hL' i).lipschitz (wTilde i + sHatCurr i) (wTilde i)
        have hsub : wTilde i + sHatCurr i - wTilde i = sHatCurr i := by abel
        rw [hsub] at hl
        have hlr : L * ‖sHatCurr i‖ ≤ L * r := mul_le_mul_of_nonneg_left (hsCurr i) hL_nn
        calc ‖grad_f i (wTilde i + sHatCurr i) - grad_f i (wTilde i)‖ ^ 2
            ≤ (L * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hl.trans hlr) 2
          _ = L ^ 2 * r ^ 2 := by ring
      have hl2_i : ‖grad_f i (wTilde i) - grad_f i wBar‖ ^ 2 ≤ L ^ 2 * ‖wTilde i - wBar‖ ^ 2 := by
        have hl := (hL' i).lipschitz (wTilde i) wBar
        calc ‖grad_f i (wTilde i) - grad_f i wBar‖ ^ 2
            ≤ (L * ‖wTilde i - wBar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
          _ = L ^ 2 * ‖wTilde i - wBar‖ ^ 2 := by ring
      nlinarith
    have hsum_i : ∑ i : Fin m, ‖gradF i - grad_f i wBar‖ ^ 2 ≤
        (m : ℝ) * (2 * L ^ 2 * r ^ 2) + 2 * L ^ 2 * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2 := by
      calc ∑ i : Fin m, ‖gradF i - grad_f i wBar‖ ^ 2
          ≤ ∑ i : Fin m, (2 * L ^ 2 * r ^ 2 + 2 * L ^ 2 * ‖wTilde i - wBar‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (m : ℝ) * (2 * L ^ 2 * r ^ 2) + 2 * L ^ 2 * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
    calc ((m : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin m, (gradF i - grad_f i wBar)‖ ^ 2
        ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * ∑ i : Fin m, ‖gradF i - grad_f i wBar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) *
            ((m : ℝ) * (2 * L ^ 2 * r ^ 2) + 2 * L ^ 2 * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_i hm_pos.le) (sq_nonneg _)
      _ = 2 * L ^ 2 * r ^ 2 + 2 * L ^ 2 * υ := by dsimp only [υ]; field_simp [hm_pos.ne']
  have hinner_avg : (Fintype.card α : ℝ)⁻¹ *
      ∑ S : α, ⟪fedGrad grad_f wBar, fedSMOOServerAvg S.1 (wNext S.1) - wBar⟫ ≤
      β * L ^ 2 * r ^ 2 + β * L ^ 2 * υ - (β / 2) * ‖fedGrad grad_f wBar‖ ^ 2 := by
    have hlin : (Fintype.card α : ℝ)⁻¹ *
        ∑ S : α, ⟪fedGrad grad_f wBar, fedSMOOServerAvg S.1 (wNext S.1) - wBar⟫ =
        ⟪fedGrad grad_f wBar,
          (Fintype.card α : ℝ)⁻¹ • ∑ S : α, (fedSMOOServerAvg S.1 (wNext S.1) - wBar)⟫ := by
      rw [← inner_sum, ← real_inner_smul_right]
    rw [hlin]
    have hl1_eq : (Fintype.card α : ℝ)⁻¹ •
        ∑ S : α, (fedSMOOServerAvg S.1 (wNext S.1) - wBar) =
        -(β • ((m : ℝ)⁻¹ • ∑ i : Fin m, gradF i)) := by
      simpa [α, wNext, div_eq_inv_mul, mul_comm, smul_smul] using hl1
    rw [hl1_eq, inner_neg_right, inner_smul_right]
    have hpol := neg_inner_eq_half_norm_sq_sub (fedGrad grad_f wBar)
      ((m : ℝ)⁻¹ • ∑ i : Fin m, gradF i)
    rw [norm_sub_rev (fedGrad grad_f wBar) ((m : ℝ)⁻¹ • ∑ i : Fin m, gradF i)] at hpol
    have hsq_nn : 0 ≤ ‖(m : ℝ)⁻¹ • ∑ i : Fin m, gradF i‖ ^ 2 := sq_nonneg _
    have hneg_le : -⟪fedGrad grad_f wBar, (m : ℝ)⁻¹ • ∑ i : Fin m, gradF i⟫ ≤
        (1 / 2) * (2 * L ^ 2 * r ^ 2 + 2 * L ^ 2 * υ) -
          (1 / 2) * ‖fedGrad grad_f wBar‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg_le hβ.le
    have hmul' : -(β * ⟪fedGrad grad_f wBar, (m : ℝ)⁻¹ • ∑ i : Fin m, gradF i⟫) =
        β * (-⟪fedGrad grad_f wBar, (m : ℝ)⁻¹ • ∑ i : Fin m, gradF i⟫) := by ring
    rw [hmul']
    exact hmul.trans_eq (by ring)
  calc (Fintype.card α : ℝ)⁻¹ *
        ∑ S : α, fedObjective f (fedSMOOServerAvg S.1 (wNext S.1))
      ≤ (Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, (fedObjective f wBar +
            ⟪fedGrad grad_f wBar, fedSMOOServerAvg S.1 (wNext S.1) - wBar⟫ +
            (L / 2) * ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun S _ ↦ hS_desc S) (inv_nonneg.mpr hcard_pos.le)
    _ = fedObjective f wBar +
        ((Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ⟪fedGrad grad_f wBar, fedSMOOServerAvg S.1 (wNext S.1) - wBar⟫) +
        (L / 2) * ((Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ‖fedSMOOServerAvg S.1 (wNext S.1) - wBar‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hcard_pos.ne']
    _ ≤ fedObjective f wBar +
        (β * L ^ 2 * r ^ 2 + β * L ^ 2 * υ - (β / 2) * ‖fedGrad grad_f wBar‖ ^ 2) +
        (L / 2) * υ := by
        have hstep_mul := mul_le_mul_of_nonneg_left hstep_sq (div_nonneg hL_nn zero_le_two)
        linarith
    _ = fedObjective f wBar + β * L ^ 2 * r ^ 2 +
          (L * (1 + 2 * β * L) / 2) * υ - (β / 2) * ‖fedGrad grad_f wBar‖ ^ 2 := by ring

/-- **Smoothness descent (`\label{smoothness}`, Bochner expectation form)**: under uniform
`n`-subset sampling `IsUniformFintype S μ`, `𝔼_S[f(w̄^{t+1})] ≤ f(w̄^t) + β * L ^ 2 * r ^ 2 +
(L * (1 + 2 * β * L) / 2) * υ^t - (β / 2) * ‖∇f(w̄^t)‖ ^ 2`. -/
theorem smoothness_descent_step_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {S : Ω → {S : Finset (Fin m) // S.card = n}}
    (hS : ProbabilityTheory.IsUniformFintype S μ)
    {L β r : ℝ} (hβ : 0 < β)
    {f : Fin m → E → ℝ} {grad_f : Fin m → E → E} (hL : AllClientsLSmooth L f grad_f)
    (wGlobal lamGlobal wBar : E) (wPrev wTilde sHatCurr lam gradF : Fin m → E)
    (hsCurr : ∀ i : Fin m, ‖sHatCurr i‖ ≤ r)
    (hgradF_i : ∀ i : Fin m, gradF i = grad_f i (wTilde i + sHatCurr i))
    (hopt : ∀ i : Fin m, β • (gradF i - lam i) + (wTilde i - wGlobal) = 0)
    (hlamGlobal : lamGlobal = (m : ℝ)⁻¹ • ∑ i : Fin m, lam i)
    (hwBar : wBar = wGlobal + β • lamGlobal) :
    let wNext : Finset (Fin m) → Fin m → E := fun T i ↦ if i ∈ T then wTilde i else wPrev i
    let υ := (m : ℝ)⁻¹ * ∑ i : Fin m, ‖wTilde i - wBar‖ ^ 2
    ∫ ω, fedObjective f (fedSMOOServerAvg (S ω).1 (wNext (S ω).1)) ∂μ ≤
      fedObjective f wBar + β * L ^ 2 * r ^ 2 +
        (L * (1 + 2 * β * L) / 2) * υ - (β / 2) * ‖fedGrad grad_f wBar‖ ^ 2 := by
  dsimp only
  rw [hS.integral_comp (fun T : {S : Finset (Fin m) // S.card = n} ↦
    fedObjective f (fedSMOOServerAvg T.1 (fun i ↦ if i ∈ T.1 then wTilde i else wPrev i)))]
  simpa [smul_eq_mul] using smoothness_descent_step hn hnm hβ hL wGlobal lamGlobal wBar
    wPrev wTilde sHatCurr lam gradF hsCurr hgradF_i hopt hlamGlobal hwBar

end SmoothnessDescent

/-! ### 2. Multi-Round Trajectory and Theorem 4.1 (`\label{theorem1}`) -/

section TheoremOne

/-- Multi-round `FedSMOO` trajectory over `T ≥ 1` communication rounds and `m` clients with
uniform `n`-subset active participation (`0 < n ≤ m`), parameterized by the sequence of active
subsets `ω : Fin T → {S : Finset (Fin m) // S.card = n}`. -/
structure FedSMOORoundTrajectory (T m n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  hT : 0 < T
  hn : 0 < n
  hnm : n ≤ m
  /-- Uniform client smoothness constant `L > 0`. -/
  L : ℝ
  /-- ADMM dual penalty parameter `β > 0`. -/
  β : ℝ
  /-- Perturbation ball radius `r ≥ 0`. -/
  r : ℝ
  /-- Global lower bound `f^*` on the federated objective `f`. -/
  fStar : ℝ
  hL_pos : 0 < L
  hβ_pos : 0 < β
  hr_nonneg : 0 ≤ r
  /-- Local client objective functions `f_i`. -/
  f : Fin m → E → ℝ
  /-- Gradients `∇f_i` of the local client objectives. -/
  grad_f : Fin m → E → E
  hSmooth : AllClientsLSmooth L f grad_f
  hfStar : ∀ w : E, fStar ≤ fedObjective f w
  /-- Global primal iterate `w^t(ω)` at round `t`. -/
  wGlobal : ℕ → (Fin T → {S : Finset (Fin m) // S.card = n}) → E
  /-- Global dual iterate `λ^t(ω)` at round `t`. -/
  lamGlobal : ℕ → (Fin T → {S : Finset (Fin m) // S.card = n}) → E
  /-- Client primal state `w_i^t(ω)` before local update at round `t`. -/
  wPrev : ℕ → (Fin T → {S : Finset (Fin m) // S.card = n}) → Fin m → E
  /-- Client virtual primal iterate `w̃_i^t(ω)` at round `t`. -/
  wTilde : ℕ → (Fin T → {S : Finset (Fin m) // S.card = n}) → Fin m → E
  /-- Previous perturbation dual `ŝ_i^{t-1}(ω)` at round `t`. -/
  sHatPrev : ℕ → (Fin T → {S : Finset (Fin m) // S.card = n}) → Fin m → E
  /-- Current perturbation dual `ŝ_i^t(ω)` at round `t`. -/
  sHatCurr : ℕ → (Fin T → {S : Finset (Fin m) // S.card = n}) → Fin m → E
  /-- Local client dual variable `λ_i^t(ω)` at round `t`. -/
  lam : ℕ → (Fin T → {S : Finset (Fin m) // S.card = n}) → Fin m → E
  /-- Local SAM perturbed gradient `g_{F,i}^t(ω)` at round `t`. -/
  gradF : ℕ → (Fin T → {S : Finset (Fin m) // S.card = n}) → Fin m → E
  /-- Virtual averaged iterate `w̄^t(ω) = w^t(ω) + β λ^t(ω)` at round `t`. -/
  wBar : ℕ → (Fin T → {S : Finset (Fin m) // S.card = n}) → E
  hsPrev : ∀ t ω i, ‖sHatPrev t ω i‖ ≤ r
  hsCurr : ∀ t ω i, ‖sHatCurr t ω i‖ ≤ r
  hlam_i : ∀ t ω i, lam t ω i = grad_f i (wPrev t ω i + sHatPrev t ω i)
  hgradF_i : ∀ t ω i, gradF t ω i = grad_f i (wTilde t ω i + sHatCurr t ω i)
  hopt : ∀ t ω i, β • (gradF t ω i - lam t ω i) + (wTilde t ω i - wGlobal t ω) = 0
  hlamGlobal : ∀ t ω, lamGlobal t ω = (m : ℝ)⁻¹ • ∑ i : Fin m, lam t ω i
  hwBar : ∀ t ω, wBar t ω = wGlobal t ω + β • lamGlobal t ω
  hstate_indep : ∀ (t : Fin T) (ω₁ ω₂ : Fin T → {S : Finset (Fin m) // S.card = n}),
    (∀ k : Fin T, k < t → ω₁ k = ω₂ k) →
      wPrev t.1 ω₁ = wPrev t.1 ω₂ ∧ wTilde t.1 ω₁ = wTilde t.1 ω₂
  hwPrev_succ : ∀ (t : Fin T) (ω : Fin T → {S : Finset (Fin m) // S.card = n}) (i : Fin m),
    wPrev (t.1 + 1) ω i = if i ∈ (ω t).1 then wTilde t.1 ω i else wPrev t.1 ω i
  hwBar_succ : ∀ (t : Fin T) (ω : Fin T → {S : Finset (Fin m) // S.card = n}),
    wBar (t.1 + 1) ω = fedSMOOServerAvg (ω t).1 (wPrev (t.1 + 1) ω)

/-- Trajectory-averaged global objective `𝔼_ω[f(w̄^t(ω))]` at round `t`. -/
noncomputable def FedSMOORoundTrajectory.meanLoss {T m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (traj : FedSMOORoundTrajectory T m n E) (t : ℕ) : ℝ :=
  let α := {S : Finset (Fin m) // S.card = n}
  let Ω := Fin T → α
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, fedObjective traj.f (traj.wBar t ω)

/-- Trajectory-averaged squared global gradient norm `𝔼_ω[‖∇f(w̄^t(ω))‖^2]` at round `t`. -/
noncomputable def FedSMOORoundTrajectory.meanGradNormSq {T m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (traj : FedSMOORoundTrajectory T m n E) (t : ℕ) : ℝ :=
  let α := {S : Finset (Fin m) // S.card = n}
  let Ω := Fin T → α
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, ‖fedGrad traj.grad_f (traj.wBar t ω)‖ ^ 2

/-- Trajectory-averaged client drift `𝔼_ω[(1 / m) ∑_i ‖w_i^{t-1}(ω) - w̄^t(ω)‖^2]` at round `t`. -/
noncomputable def FedSMOORoundTrajectory.meanClientDrift {T m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (traj : FedSMOORoundTrajectory T m n E) (t : ℕ) : ℝ :=
  let α := {S : Finset (Fin m) // S.card = n}
  let Ω := Fin T → α
  (Fintype.card Ω : ℝ)⁻¹ *
    ∑ ω : Ω, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wPrev t ω i - traj.wBar t ω‖ ^ 2)

/-- Combined partial-participation denominator coefficient `c_{m,n} = 84 + 72 m (2m - n) / n^2`. -/
noncomputable def FedSMOORoundTrajectory.lyapunovC {T m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (_traj : FedSMOORoundTrajectory T m n E) : ℝ :=
  84 + 72 * (m : ℝ) * (2 * (m : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2)

/-- Lyapunov weight `p = L (1 + 2 β L) / (2 (1 - c_{m,n} β^2 L^2))`. -/
noncomputable def FedSMOORoundTrajectory.lyapunovP {T m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (traj : FedSMOORoundTrajectory T m n E) : ℝ :=
  traj.L * (1 + 2 * traj.β * traj.L) / (2 * (1 - traj.lyapunovC * traj.β ^ 2 * traj.L ^ 2))

/-- Lyapunov drift weight `q = 36 (2m - n) β^2 L^2 p / n`. -/
noncomputable def FedSMOORoundTrajectory.lyapunovQ {T m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (traj : FedSMOORoundTrajectory T m n E) : ℝ :=
  36 * (2 * (m : ℝ) - (n : ℝ)) * traj.β ^ 2 * traj.L ^ 2 * traj.lyapunovP / (n : ℝ)

/-- Effective gradient descent coefficient `ζ = 1 / 2 - 12 p β`. -/
noncomputable def FedSMOORoundTrajectory.lyapunovZeta {T m n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (traj : FedSMOORoundTrajectory T m n E) : ℝ :=
  1 / 2 - 12 * traj.lyapunovP * traj.β

/-- General Lyapunov telescoping lemma for sequences `(E_f, G, υ, Δ : ℕ → ℝ)` satisfying the
one-round smoothness descent, Lemma C.5, and repaired Lemma C.6 inequalities with positive
Lyapunov weights `p, q > 0` and gradient coefficient `ζ = 1 / 2 - 12 * p * β > 0`. -/
theorem lyapunov_telescope {T m n : ℕ} (hT : 0 < T) (hn : 0 < n) (hnm : n ≤ m)
    {L β r fStar : ℝ} (hβ : 0 < β)
    {E_f G υ Δ : ℕ → ℝ}
    (hfStar : fStar ≤ E_f T)
    (hΔ_nonneg : 0 ≤ Δ T)
    (hdesc : ∀ t : ℕ, t < T →
      E_f (t + 1) ≤ E_f t + β * L ^ 2 * r ^ 2 +
        (L * (1 + 2 * β * L) / 2) * υ t - (β / 2) * G t)
    (hl2 : ∀ t : ℕ, t < T →
      (1 - 12 * β ^ 2 * L ^ 2) * υ t ≤
        30 * β ^ 2 * L ^ 2 * r ^ 2 + 36 * β ^ 2 * L ^ 2 * Δ t + 12 * β ^ 2 * G t)
    (hl3 : ∀ t : ℕ, t < T →
      Δ (t + 1) ≤ ((2 * m - 2 * n : ℝ) / (2 * m - n)) * Δ t +
        ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) * υ t)
    {p q ζ : ℝ} (hp : 0 < p) (hq : 0 < q) (hζ : 0 < ζ)
    (hc1 : p * (1 - 12 * β ^ 2 * L ^ 2) =
      L * (1 + 2 * β * L) / 2 + q * ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n))
    (hc2 : q = 36 * p * β ^ 2 * L ^ 2 + q * ((2 * m - 2 * n : ℝ) / (2 * m - n)))
    (hcζ : ζ = 1 / 2 - 12 * p * β) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G t ≤
      (ζ * β * (T : ℝ))⁻¹ * ((E_f 0 - fStar) + q * Δ 0) +
        ((1 + 30 * p * β) * L ^ 2 / ζ) * r ^ 2 := by
  have _ := lt_of_lt_of_le hn hnm
  let Φ : ℕ → ℝ := fun t ↦ E_f t + q * Δ t
  have hstep : ∀ t ∈ Finset.range T,
      ζ * β * G t ≤ Φ t - Φ (t + 1) + (1 + 30 * p * β) * β * L ^ 2 * r ^ 2 := by
    intro t ht
    have ht' : t < T := Finset.mem_range.mp ht
    have hd := hdesc t ht'
    have h2 := mul_le_mul_of_nonneg_left (hl2 t ht') hp.le
    have h3 := mul_le_mul_of_nonneg_left (hl3 t ht') hq.le
    have hυ_cancel : p * ((1 - 12 * β ^ 2 * L ^ 2) * υ t) =
        (L * (1 + 2 * β * L) / 2) * υ t +
          q * (((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) * υ t) := by
      calc p * ((1 - 12 * β ^ 2 * L ^ 2) * υ t)
          = (p * (1 - 12 * β ^ 2 * L ^ 2)) * υ t := by ring
        _ = (L * (1 + 2 * β * L) / 2 +
              q * ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n)) * υ t := by rw [hc1]
        _ = (L * (1 + 2 * β * L) / 2) * υ t +
              q * (((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) * υ t) := by ring
    have hΔ_cancel : p * (36 * β ^ 2 * L ^ 2 * Δ t) +
        q * (((2 * m - 2 * n : ℝ) / (2 * m - n)) * Δ t) = q * Δ t := by
      calc p * (36 * β ^ 2 * L ^ 2 * Δ t) +
            q * (((2 * m - 2 * n : ℝ) / (2 * m - n)) * Δ t)
          = (36 * p * β ^ 2 * L ^ 2 + q * ((2 * m - 2 * n : ℝ) / (2 * m - n))) * Δ t := by ring
        _ = q * Δ t := by rw [← hc2]
    have hG_cancel : (β / 2) * G t - p * (12 * β ^ 2 * G t) = ζ * β * G t := by
      rw [hcζ]
      ring
    dsimp only [Φ]
    linarith
  have hsum_le : ∑ t ∈ Finset.range T, (ζ * β * G t) ≤
      ∑ t ∈ Finset.range T, (Φ t - Φ (t + 1) + (1 + 30 * p * β) * β * L ^ 2 * r ^ 2) :=
    Finset.sum_le_sum hstep
  have hsum_rhs : ∑ t ∈ Finset.range T,
      (Φ t - Φ (t + 1) + (1 + 30 * p * β) * β * L ^ 2 * r ^ 2) =
      (Φ 0 - Φ T) + (T : ℝ) * ((1 + 30 * p * β) * β * L ^ 2 * r ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' Φ T, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← Finset.mul_sum, hsum_rhs] at hsum_le
  have hΦT : fStar ≤ Φ T := by dsimp only [Φ]; nlinarith
  have hΦ0 : Φ 0 - Φ T ≤ (E_f 0 - fStar) + q * Δ 0 := by dsimp only [Φ]; linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hζβT_pos : 0 < ζ * β * (T : ℝ) := by positivity
  have hdiv : (ζ * β * ∑ t ∈ Finset.range T, G t) / (ζ * β * (T : ℝ)) ≤
      ((E_f 0 - fStar) + q * Δ 0 +
        (T : ℝ) * ((1 + 30 * p * β) * β * L ^ 2 * r ^ 2)) / (ζ * β * (T : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) hζβT_pos.le
  have hleft : (ζ * β * ∑ t ∈ Finset.range T, G t) / (ζ * β * (T : ℝ)) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G t := by field_simp [hζ.ne', hβ.ne', hT_pos.ne']
  have hright : ((E_f 0 - fStar) + q * Δ 0 +
      (T : ℝ) * ((1 + 30 * p * β) * β * L ^ 2 * r ^ 2)) / (ζ * β * (T : ℝ)) =
      (ζ * β * (T : ℝ))⁻¹ * ((E_f 0 - fStar) + q * Δ 0) +
        ((1 + 30 * p * β) * L ^ 2 / ζ) * r ^ 2 := by
    field_simp [hζ.ne', hβ.ne', hT_pos.ne']
  linarith

private theorem history_tower_avg {T : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (t : Fin T) (F : (Fin T → α) → α → ℝ)
    (hindep : ∀ (ω : Fin T → α) (S : α), F (Function.update ω t S) S = F ω S) :
    (Fintype.card (Fin T → α) : ℝ)⁻¹ * ∑ ω : Fin T → α, F ω (ω t) =
      (Fintype.card (Fin T → α) : ℝ)⁻¹ *
        ∑ ω : Fin T → α, ((Fintype.card α : ℝ)⁻¹ * ∑ S : α, F ω S) := by
  classical
  let Ω := Fin T → α
  have hcard_α : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  let swapT : Ω × α ≃ Ω × α :=
    { toFun := fun p ↦ (Function.update p.1 t p.2, p.1 t)
      invFun := fun p ↦ (Function.update p.1 t p.2, p.1 t)
      left_inv := fun p ↦ by ext k <;> [by_cases hk : k = t <;> simp [hk]; simp]
      right_inv := fun p ↦ by ext k <;> [by_cases hk : k = t <;> simp [hk]; simp] }
  have hdouble : ∑ ω : Ω, ∑ S : α, F ω S = (Fintype.card α : ℝ) * ∑ ω : Ω, F ω (ω t) := by
    calc ∑ ω : Ω, ∑ S : α, F ω S
        = ∑ p : Ω × α, F p.1 p.2 := (Fintype.sum_prod_type fun p : Ω × α ↦ F p.1 p.2).symm
      _ = ∑ p : Ω × α, F (swapT p).1 (swapT p).2 :=
          (Equiv.sum_comp swapT (fun p : Ω × α ↦ F p.1 p.2)).symm
      _ = ∑ p : Ω × α, F p.1 (p.1 t) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [swapT, Equiv.coe_fn_mk]
          have hid : Function.update (Function.update p.1 t p.2) t (p.1 t) = p.1 := by
            rw [Function.update_idem, Function.update_eq_self]
          calc F (Function.update p.1 t p.2) (p.1 t)
              = F (Function.update (Function.update p.1 t p.2) t (p.1 t)) (p.1 t) :=
                (hindep (Function.update p.1 t p.2) (p.1 t)).symm
            _ = F p.1 (p.1 t) := by rw [hid]
      _ = ∑ _S : α, ∑ ω : Ω, F ω (ω t) := Fintype.sum_prod_type_right _
      _ = (Fintype.card α : ℝ) * ∑ ω : Ω, F ω (ω t) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, hdouble]
  exact congrArg ((Fintype.card Ω : ℝ)⁻¹ * ·) (inv_mul_cancel_left₀ hcard_α.ne' _).symm

/-- **Repaired Theorem 4.1 (`\label{theorem1}`)**: for any `T`-round `FedSMOO` trajectory with
step size `0 < β ≤ n / (30 * m * L)`, the time-averaged expected squared global gradient norm
satisfies
`(1 / T) * ∑_{t=0}^{T-1} 𝔼‖∇f(w̄^t)‖ ^ 2 ≤ (ζ * β * T)⁻¹ * ((𝔼[f(w̄^0)] - f⋆) + q * δ^0) +
((1 + 30 * p * β) * L ^ 2 / ζ) * r ^ 2`
with explicit positive Lyapunov constants `p, q, ζ > 0`. -/
theorem theorem1_repaired {T m n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (traj : FedSMOORoundTrajectory T m n E)
    (hβ_small : traj.β ≤ (n : ℝ) / (30 * (m : ℝ) * traj.L)) :
    0 < traj.lyapunovP ∧ 0 < traj.lyapunovQ ∧ 0 < traj.lyapunovZeta ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, traj.meanGradNormSq t ≤
        (traj.lyapunovZeta * traj.β * (T : ℝ))⁻¹ *
            ((traj.meanLoss 0 - traj.fStar) + traj.lyapunovQ * traj.meanClientDrift 0) +
          ((1 + 30 * traj.lyapunovP * traj.β) * traj.L ^ 2 / traj.lyapunovZeta) * traj.r ^ 2 := by
  let α := {S : Finset (Fin m) // S.card = n}
  let Ω := Fin T → α
  let c_mn := traj.lyapunovC
  let p := traj.lyapunovP
  let q := traj.lyapunovQ
  let ζ := traj.lyapunovZeta
  let E_f := traj.meanLoss
  let G := traj.meanGradNormSq
  have hm : 0 < m := lt_of_lt_of_le traj.hn traj.hnm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr traj.hn
  have hnm_real : (n : ℝ) ≤ m := Nat.cast_le.mpr traj.hnm
  have hL_pos : 0 < traj.L := traj.hL_pos
  have hβ_pos : 0 < traj.β := traj.hβ_pos
  have hne_alpha : Nonempty α := nonempty_subsetCard traj.hnm
  have hcard_Ω_nn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hc_mn_bound : c_mn ≤ 228 * ((m : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
    have h1 : 84 ≤ 84 * ((m : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
      have hmn1 : 1 ≤ (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hn_pos)]; nlinarith
      linarith
    have h2 : 72 * (m : ℝ) * (2 * (m : ℝ) - (n : ℝ)) / ((n : ℝ) ^ 2) ≤
        144 * ((m : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
      have hnum : 72 * (m : ℝ) * (2 * (m : ℝ) - (n : ℝ)) ≤ 144 * (m : ℝ) ^ 2 := by nlinarith
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq (by ring)
    dsimp only [c_mn, FedSMOORoundTrajectory.lyapunovC]; linarith
  have hβL_bound : traj.β * traj.L ≤ (n : ℝ) / (30 * (m : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hβ_small hL_pos.le).trans_eq ?_
    field_simp [hm_pos.ne', hL_pos.ne']
  have hβL_le_one30 : traj.β * traj.L ≤ 1 / 30 :=
    hβL_bound.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  have hcmn_sq : c_mn * traj.β ^ 2 * traj.L ^ 2 ≤ 19 / 75 := by
    have hsq : (traj.β * traj.L) ^ 2 ≤ ((n : ℝ) / (30 * (m : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hβ_pos.le hL_pos.le) hβL_bound 2
    have hcmn_nn : 0 ≤ c_mn := by
      dsimp only [c_mn, FedSMOORoundTrajectory.lyapunovC]
      have h2mn : 0 ≤ 2 * (m : ℝ) - (n : ℝ) := by linarith
      positivity
    calc c_mn * traj.β ^ 2 * traj.L ^ 2
        = c_mn * (traj.β * traj.L) ^ 2 := by ring
      _ ≤ (228 * ((m : ℝ) ^ 2 / (n : ℝ) ^ 2)) * (((n : ℝ) / (30 * (m : ℝ))) ^ 2) :=
          mul_le_mul hc_mn_bound hsq (sq_nonneg _) (by positivity)
      _ = 19 / 75 := by field_simp [hm_pos.ne', hn_pos.ne']; norm_num
  have hD_pos : 56 / 75 ≤ 1 - c_mn * traj.β ^ 2 * traj.L ^ 2 := by linarith
  have hp_pos : 0 < p := by
    dsimp only [p, FedSMOORoundTrajectory.lyapunovP]
    exact div_pos (by positivity) (by linarith)
  have hq_pos : 0 < q := by
    dsimp only [q, FedSMOORoundTrajectory.lyapunovQ]
    have h2mn : 0 < 2 * (m : ℝ) - (n : ℝ) := by linarith
    positivity
  have hpβ_bound : 12 * p * traj.β ≤ 2 / 7 := by
    have h1 : 1 + 2 * traj.β * traj.L ≤ 16 / 15 := by linarith
    have h2 : traj.β * traj.L * (1 + 2 * traj.β * traj.L) ≤ (1 / 30) * (16 / 15) :=
      mul_le_mul hβL_le_one30 h1 (by positivity) (by norm_num)
    have hnum : 12 * (traj.L * (1 + 2 * traj.β * traj.L)) * traj.β ≤ 32 / 75 := by
      calc 12 * (traj.L * (1 + 2 * traj.β * traj.L)) * traj.β
          = 12 * (traj.β * traj.L * (1 + 2 * traj.β * traj.L)) := by ring
        _ ≤ 12 * ((1 / 30) * (16 / 15)) := by linarith
        _ = 32 / 75 := by norm_num
    have hden : 112 / 75 ≤ 2 * (1 - c_mn * traj.β ^ 2 * traj.L ^ 2) := by linarith
    have hrew : 12 * p * traj.β =
        (12 * (traj.L * (1 + 2 * traj.β * traj.L)) * traj.β) /
          (2 * (1 - c_mn * traj.β ^ 2 * traj.L ^ 2)) := by
      dsimp only [p, FedSMOORoundTrajectory.lyapunovP]; ring
    rw [hrew]
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by norm_num)
  have hζ_pos : 0 < ζ := by dsimp only [ζ, FedSMOORoundTrajectory.lyapunovZeta]; linarith
  let υ : ℕ → ℝ := fun t ↦
    (Fintype.card Ω : ℝ)⁻¹ *
      ∑ ω : Ω, ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wTilde t ω i - traj.wBar t ω‖ ^ 2)
  let Δ : ℕ → ℝ := traj.meanClientDrift
  have hfStar_T : traj.fStar ≤ E_f T := by
    dsimp only [E_f, FedSMOORoundTrajectory.meanLoss]
    have hcard_Ω : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    calc traj.fStar
        = (Fintype.card Ω : ℝ)⁻¹ * ∑ _ω : Ω, traj.fStar := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard_Ω.ne']
      _ ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, fedObjective traj.f (traj.wBar T ω) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ traj.hfStar _) hcard_Ω_nn
  have hΔ_T : 0 ≤ Δ T := mul_nonneg hcard_Ω_nn (Finset.sum_nonneg fun ω _ ↦
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  have hdesc_all : ∀ t : ℕ, t < T →
      E_f (t + 1) ≤ E_f t + traj.β * traj.L ^ 2 * traj.r ^ 2 +
        (traj.L * (1 + 2 * traj.β * traj.L) / 2) * υ t - (traj.β / 2) * G t := by
    intro t ht
    let tf : Fin T := ⟨t, ht⟩
    have htower := history_tower_avg tf
      (fun ω (S : α) ↦ fedObjective traj.f
        (fedSMOOServerAvg S.1 (fun i ↦ if i ∈ S.1 then traj.wTilde t ω i else traj.wPrev t ω i)))
      (fun ω S ↦ by
        have hind := traj.hstate_indep tf (Function.update ω tf S) ω
          (fun k hk ↦ Function.update_of_ne (ne_of_lt hk) S ω)
        rw [hind.1, hind.2])
    have hEf_succ : E_f (t + 1) = (Fintype.card Ω : ℝ)⁻¹ *
        ∑ ω : Ω, ((Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, fedObjective traj.f
            (fedSMOOServerAvg S.1
              (fun i ↦ if i ∈ S.1 then traj.wTilde t ω i else traj.wPrev t ω i))) := by
      have heq_ω : ∀ ω : Ω,
          fedObjective traj.f (traj.wBar (t + 1) ω) =
            fedObjective traj.f (fedSMOOServerAvg (ω tf).1
              (fun i ↦ if i ∈ (ω tf).1 then traj.wTilde t ω i else traj.wPrev t ω i)) := by
        intro ω; rw [traj.hwBar_succ tf ω]; congr 2; ext i; exact traj.hwPrev_succ tf ω i
      dsimp only [E_f, FedSMOORoundTrajectory.meanLoss]; simp_rw [heq_ω]; exact htower
    rw [hEf_succ]
    have hω_step : ∀ ω : Ω,
        (Fintype.card α : ℝ)⁻¹ * ∑ S : α, fedObjective traj.f (fedSMOOServerAvg S.1
          (fun i ↦ if i ∈ S.1 then traj.wTilde t ω i else traj.wPrev t ω i)) ≤
        fedObjective traj.f (traj.wBar t ω) + traj.β * traj.L ^ 2 * traj.r ^ 2 +
          (traj.L * (1 + 2 * traj.β * traj.L) / 2) *
            ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wTilde t ω i - traj.wBar t ω‖ ^ 2) -
          (traj.β / 2) * ‖fedGrad traj.grad_f (traj.wBar t ω)‖ ^ 2 := fun ω ↦
      smoothness_descent_step traj.hn traj.hnm hβ_pos traj.hSmooth
        (traj.wGlobal t ω) (traj.lamGlobal t ω) (traj.wBar t ω)
        (traj.wPrev t ω) (traj.wTilde t ω) (traj.sHatCurr t ω) (traj.lam t ω) (traj.gradF t ω)
        (traj.hsCurr t ω) (traj.hgradF_i t ω) (traj.hopt t ω)
        (traj.hlamGlobal t ω) (traj.hwBar t ω)
    calc (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, ((Fintype.card α : ℝ)⁻¹ *
            ∑ S : α, fedObjective traj.f (fedSMOOServerAvg S.1
              (fun i ↦ if i ∈ S.1 then traj.wTilde t ω i else traj.wPrev t ω i)))
        ≤ (Fintype.card Ω : ℝ)⁻¹ *
            ∑ ω : Ω, (fedObjective traj.f (traj.wBar t ω) + traj.β * traj.L ^ 2 * traj.r ^ 2 +
              (traj.L * (1 + 2 * traj.β * traj.L) / 2) *
                ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wTilde t ω i - traj.wBar t ω‖ ^ 2) -
              (traj.β / 2) * ‖fedGrad traj.grad_f (traj.wBar t ω)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hω_step ω) hcard_Ω_nn
      _ = E_f t + traj.β * traj.L ^ 2 * traj.r ^ 2 +
            (traj.L * (1 + 2 * traj.β * traj.L) / 2) * υ t - (traj.β / 2) * G t := by
          have hcard_Ω : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
          dsimp only [E_f, υ, G, FedSMOORoundTrajectory.meanLoss,
            FedSMOORoundTrajectory.meanGradNormSq, Ω, α]
          simp_rw [sub_eq_add_neg]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_neg_distrib]
          simp_rw [← Finset.mul_sum]
          field_simp [hcard_Ω.ne']
  have hl2_all : ∀ t : ℕ, t < T →
      (1 - 12 * traj.β ^ 2 * traj.L ^ 2) * υ t ≤
        30 * traj.β ^ 2 * traj.L ^ 2 * traj.r ^ 2 + 36 * traj.β ^ 2 * traj.L ^ 2 * Δ t +
          12 * traj.β ^ 2 * G t := by
    intro t _
    have hω_l2 : ∀ ω : Ω,
        (1 - 12 * traj.β ^ 2 * traj.L ^ 2) *
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wTilde t ω i - traj.wBar t ω‖ ^ 2) ≤
        30 * traj.β ^ 2 * traj.L ^ 2 * traj.r ^ 2 + 36 * traj.β ^ 2 * traj.L ^ 2 *
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wPrev t ω i - traj.wBar t ω‖ ^ 2) +
          12 * traj.β ^ 2 * ‖fedGrad traj.grad_f (traj.wBar t ω)‖ ^ 2 := fun ω ↦
      lemma_l2 hm traj.hSmooth (traj.wGlobal t ω) (traj.wBar t ω) (traj.lamGlobal t ω)
        (traj.wPrev t ω) (traj.wTilde t ω) (traj.sHatPrev t ω) (traj.sHatCurr t ω)
        (traj.lam t ω) (traj.gradF t ω)
        (traj.hsPrev t ω) (traj.hsCurr t ω) (traj.hlam_i t ω) (traj.hgradF_i t ω)
        (fun i ↦ by
          have h0 := traj.hopt t ω i
          calc traj.wTilde t ω i - traj.wGlobal t ω
              = -(traj.β • (traj.gradF t ω i - traj.lam t ω i)) := eq_neg_of_add_eq_zero_right h0
            _ = traj.β • (traj.lam t ω i - traj.gradF t ω i) := by rw [← smul_neg, neg_sub])
        (traj.hlamGlobal t ω) (traj.hwBar t ω)
    have hcard_Ω : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    calc (1 - 12 * traj.β ^ 2 * traj.L ^ 2) * υ t
        = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, ((1 - 12 * traj.β ^ 2 * traj.L ^ 2) *
            ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wTilde t ω i - traj.wBar t ω‖ ^ 2)) := by
          dsimp only [υ]; simp_rw [← Finset.mul_sum]; ring
      _ ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, (30 * traj.β ^ 2 * traj.L ^ 2 * traj.r ^ 2 +
            36 * traj.β ^ 2 * traj.L ^ 2 *
              ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wPrev t ω i - traj.wBar t ω‖ ^ 2) +
            12 * traj.β ^ 2 * ‖fedGrad traj.grad_f (traj.wBar t ω)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hω_l2 ω) hcard_Ω_nn
      _ = 30 * traj.β ^ 2 * traj.L ^ 2 * traj.r ^ 2 + 36 * traj.β ^ 2 * traj.L ^ 2 * Δ t +
            12 * traj.β ^ 2 * G t := by
          dsimp only [Δ, G, FedSMOORoundTrajectory.meanClientDrift,
            FedSMOORoundTrajectory.meanGradNormSq, Ω, α]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          simp_rw [← Finset.mul_sum]
          field_simp [hcard_Ω.ne']
  have hl3_all : ∀ t : ℕ, t < T →
      Δ (t + 1) ≤ ((2 * m - 2 * n : ℝ) / (2 * m - n)) * Δ t +
        ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) * υ t := by
    intro t ht
    let tf : Fin T := ⟨t, ht⟩
    let wNextFn : Ω → Finset (Fin m) → Fin m → E := fun ω S i ↦
      if i ∈ S then traj.wTilde t ω i else traj.wPrev t ω i
    have htower := history_tower_avg tf
      (fun ω (S : α) ↦ (m : ℝ)⁻¹ *
        ∑ i : Fin m, ‖wNextFn ω S.1 i - fedSMOOServerAvg S.1 (wNextFn ω S.1)‖ ^ 2)
      (fun ω S ↦ by
        have hind := traj.hstate_indep tf (Function.update ω tf S) ω
          (fun k hk ↦ Function.update_of_ne (ne_of_lt hk) S ω)
        dsimp only [wNextFn]; rw [hind.1, hind.2])
    have hΔ_succ : Δ (t + 1) = (Fintype.card Ω : ℝ)⁻¹ *
        ∑ ω : Ω, ((Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ((m : ℝ)⁻¹ *
            ∑ i : Fin m, ‖wNextFn ω S.1 i - fedSMOOServerAvg S.1 (wNextFn ω S.1)‖ ^ 2)) := by
      have heq_ω : ∀ ω : Ω,
          (m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wPrev (t + 1) ω i - traj.wBar (t + 1) ω‖ ^ 2 =
            (m : ℝ)⁻¹ * ∑ i : Fin m,
              ‖wNextFn ω (ω tf).1 i - fedSMOOServerAvg (ω tf).1 (wNextFn ω (ω tf).1)‖ ^ 2 := by
        intro ω; rw [traj.hwBar_succ tf ω]
        have hw : traj.wPrev (t + 1) ω = wNextFn ω (ω tf).1 := by
          ext i; exact traj.hwPrev_succ tf ω i
        rw [hw]
      dsimp only [Δ, FedSMOORoundTrajectory.meanClientDrift]; simp_rw [heq_ω]; exact htower
    rw [hΔ_succ]
    have hω_l3 : ∀ ω : Ω,
        (Fintype.card α : ℝ)⁻¹ *
          ∑ S : α, ((m : ℝ)⁻¹ *
            ∑ i : Fin m, ‖wNextFn ω S.1 i - fedSMOOServerAvg S.1 (wNextFn ω S.1)‖ ^ 2) ≤
        ((2 * m - 2 * n : ℝ) / (2 * m - n)) *
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wPrev t ω i - traj.wBar t ω‖ ^ 2) +
        ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) *
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wTilde t ω i - traj.wBar t ω‖ ^ 2) := fun ω ↦
      lemma_l3_repaired traj.hn traj.hnm (traj.wBar t ω) (traj.wPrev t ω) (traj.wTilde t ω)
    calc (Fintype.card Ω : ℝ)⁻¹ *
          ∑ ω : Ω, ((Fintype.card α : ℝ)⁻¹ *
            ∑ S : α, ((m : ℝ)⁻¹ *
              ∑ i : Fin m, ‖wNextFn ω S.1 i - fedSMOOServerAvg S.1 (wNextFn ω S.1)‖ ^ 2))
        ≤ (Fintype.card Ω : ℝ)⁻¹ *
            ∑ ω : Ω, (((2 * m - 2 * n : ℝ) / (2 * m - n)) *
              ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wPrev t ω i - traj.wBar t ω‖ ^ 2) +
            ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) *
              ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖traj.wTilde t ω i - traj.wBar t ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hω_l3 ω) hcard_Ω_nn
      _ = ((2 * m - 2 * n : ℝ) / (2 * m - n)) * Δ t +
            ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) * υ t := by
          dsimp only [Δ, υ, FedSMOORoundTrajectory.meanClientDrift]
          rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
          congr 1
          · ring
          · rw [← Finset.mul_sum]; ring
  have hc1 : p * (1 - 12 * traj.β ^ 2 * traj.L ^ 2) =
      traj.L * (1 + 2 * traj.β * traj.L) / 2 +
        q * ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) := by
    have h2mn_pos : (0 : ℝ) < 2 * (m : ℝ) - (n : ℝ) := by linarith
    have hD_ne : 1 - c_mn * traj.β ^ 2 * traj.L ^ 2 ≠ 0 := by linarith
    have hq_fac : q * ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) =
        p * (36 * (2 * (m : ℝ) - (n : ℝ)) * traj.β ^ 2 * traj.L ^ 2 / (n : ℝ) *
          ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n)) := by
      dsimp only [q, FedSMOORoundTrajectory.lyapunovQ]; ring
    have hsub : 1 - 12 * traj.β ^ 2 * traj.L ^ 2 -
        36 * (2 * (m : ℝ) - (n : ℝ)) * traj.β ^ 2 * traj.L ^ 2 / (n : ℝ) *
          ((2 * n : ℝ) / (2 * m - n) + (2 * m : ℝ) / n) =
        1 - c_mn * traj.β ^ 2 * traj.L ^ 2 := by
      dsimp only [c_mn, FedSMOORoundTrajectory.lyapunovC]
      field_simp [hn_pos.ne', h2mn_pos.ne']
      ring
    rw [hq_fac, ← sub_eq_iff_eq_add, ← mul_sub, hsub]
    dsimp only [p, FedSMOORoundTrajectory.lyapunovP]
    field_simp [hD_ne]
    exact div_self (by linarith)
  have hc2 : q = 36 * p * traj.β ^ 2 * traj.L ^ 2 +
      q * ((2 * m - 2 * n : ℝ) / (2 * m - n)) := by
    have h2mn_pos : (0 : ℝ) < 2 * (m : ℝ) - (n : ℝ) := by linarith
    dsimp only [q, FedSMOORoundTrajectory.lyapunovQ]
    field_simp [hn_pos.ne', h2mn_pos.ne']
    ring
  exact ⟨hp_pos, hq_pos, hζ_pos, lyapunov_telescope traj.hT traj.hn traj.hnm hβ_pos hfStar_T hΔ_T
    hdesc_all hl2_all hl3_all hp_pos hq_pos hζ_pos hc1 hc2 rfl⟩

/-- **Theorem 4.1 (`O(1 / T)` rate with `n ×` linear speedup)**: substituting
`r ≤ 4 * κ_r / Real.sqrt (n * T)` into `theorem1_repaired` yields the explicit
`O(1 / T)` rate `(ζ * β * T)⁻¹ * ((𝔼[f(w̄^0)] - f⋆) + q * δ^0 + 16 * (1 + 30 * p * β) * β *
L ^ 2 * κ_r ^ 2 / n)`. -/
theorem theorem1_repaired_rate {T m n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (traj : FedSMOORoundTrajectory T m n E)
    (hβ_small : traj.β ≤ (n : ℝ) / (30 * (m : ℝ) * traj.L))
    {κ_r : ℝ}
    (hr_bound : traj.r ≤ 4 * κ_r / Real.sqrt ((n : ℝ) * (T : ℝ))) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, traj.meanGradNormSq t ≤
      (traj.lyapunovZeta * traj.β * (T : ℝ))⁻¹ *
        ((traj.meanLoss 0 - traj.fStar) + traj.lyapunovQ * traj.meanClientDrift 0 +
          16 * (1 + 30 * traj.lyapunovP * traj.β) * traj.β * traj.L ^ 2 * κ_r ^ 2 / (n : ℝ)) := by
  obtain ⟨hp, _, hζ, hmain⟩ := theorem1_repaired traj hβ_small
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr traj.hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr traj.hT
  have hr_sq : traj.r ^ 2 ≤ 16 * κ_r ^ 2 / ((n : ℝ) * (T : ℝ)) := by
    have hpow := pow_le_pow_left₀ traj.hr_nonneg hr_bound 2
    rw [div_pow, Real.sq_sqrt (by positivity)] at hpow
    exact hpow.trans_eq (by ring)
  have hcoef_nn : 0 ≤ (1 + 30 * traj.lyapunovP * traj.β) * traj.L ^ 2 / traj.lyapunovZeta := by
    have := traj.hβ_pos; have := traj.hL_pos; positivity
  have hmul := mul_le_mul_of_nonneg_left hr_sq hcoef_nn
  have hrew :
      (traj.lyapunovZeta * traj.β * (T : ℝ))⁻¹ *
          ((traj.meanLoss 0 - traj.fStar) + traj.lyapunovQ * traj.meanClientDrift 0) +
        ((1 + 30 * traj.lyapunovP * traj.β) * traj.L ^ 2 / traj.lyapunovZeta) *
          (16 * κ_r ^ 2 / ((n : ℝ) * (T : ℝ))) =
      (traj.lyapunovZeta * traj.β * (T : ℝ))⁻¹ *
        ((traj.meanLoss 0 - traj.fStar) + traj.lyapunovQ * traj.meanClientDrift 0 +
          16 * (1 + 30 * traj.lyapunovP * traj.β) * traj.β * traj.L ^ 2 * κ_r ^ 2 / (n : ℝ)) := by
    have hβ_pos : 0 < traj.β := traj.hβ_pos
    field_simp [hζ.ne', hβ_pos.ne', hT_pos.ne', hn_pos.ne']
  linarith

/-- **Full-participation Theorem 4.1 (`n = m`)**: when `n = m` and `0 < β ≤ 1 / (30 * L)`, the
exact full-participation Lyapunov weights
`p = L * (1 + 2 * β * L) / (2 * (1 - 156 * β ^ 2 * L ^ 2))` and `q = 36 * β ^ 2 * L ^ 2 * p` yield
`(1 / T) * ∑_{t=0}^{T-1} 𝔼‖∇f(w̄^t)‖ ^ 2 ≤ (ζ * β * T)⁻¹ * ((𝔼[f(w̄^0)] - f⋆) + q * δ^0) +
((1 + 30 * p * β) * L ^ 2 / ζ) * r ^ 2`. -/
theorem theorem1_full_participation {T m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (traj : FedSMOORoundTrajectory T m m E)
    (hβ_small : traj.β ≤ 1 / (30 * traj.L)) :
    let p : ℝ := traj.L * (1 + 2 * traj.β * traj.L) / (2 * (1 - 156 * traj.β ^ 2 * traj.L ^ 2))
    let q : ℝ := 36 * traj.β ^ 2 * traj.L ^ 2 * p
    let ζ : ℝ := 1 / 2 - 12 * p * traj.β
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, traj.meanGradNormSq t ≤
      (ζ * traj.β * (T : ℝ))⁻¹ * ((traj.meanLoss 0 - traj.fStar) + q * traj.meanClientDrift 0) +
        ((1 + 30 * p * traj.β) * traj.L ^ 2 / ζ) * traj.r ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr traj.hn
  have hβ_mn : traj.β ≤ (m : ℝ) / (30 * (m : ℝ) * traj.L) := by
    refine hβ_small.trans_eq ?_; field_simp [hm_pos.ne']
  have hrep := (theorem1_repaired traj hβ_mn).2.2.2
  have hcmn_eq : traj.lyapunovC = 156 := by
    dsimp only [FedSMOORoundTrajectory.lyapunovC]
    field_simp [hm_pos.ne']; ring
  have hp_eq : traj.lyapunovP =
      traj.L * (1 + 2 * traj.β * traj.L) / (2 * (1 - 156 * traj.β ^ 2 * traj.L ^ 2)) := by
    dsimp only [FedSMOORoundTrajectory.lyapunovP]; rw [hcmn_eq]
  have hq_eq : traj.lyapunovQ =
      36 * traj.β ^ 2 * traj.L ^ 2 *
        (traj.L * (1 + 2 * traj.β * traj.L) / (2 * (1 - 156 * traj.β ^ 2 * traj.L ^ 2))) := by
    dsimp only [FedSMOORoundTrajectory.lyapunovQ]; rw [hp_eq]
    have h2mm : 2 * (m : ℝ) - (m : ℝ) = m := by ring
    rw [h2mm]; field_simp [hm_pos.ne']
  have hζ_eq : traj.lyapunovZeta =
      1 / 2 - 12 *
        (traj.L * (1 + 2 * traj.β * traj.L) / (2 * (1 - 156 * traj.β ^ 2 * traj.L ^ 2))) *
        traj.β := by
    dsimp only [FedSMOORoundTrajectory.lyapunovZeta]; rw [hp_eq]
  dsimp only
  rwa [hp_eq, hq_eq, hζ_eq] at hrep

/-- **Erratum 3a counterexample (unguarded `κ_r ∈ ℝ` in Theorem 4.1,
`text/theoretical_analysis.tex:19, 23`)**: for `T = 1, m = 1, n = 1, L = 1, β = 1 / 30, ζ = 1 / 4`,
and `f₀(w) = (1 / 2) * w ^ 2` (`f⋆ = 0`) initialized at `w̄^0 = 0`, taking `κ_r = -1` makes the
literal right-hand side of Theorem 4.1 equal to `-12 < 0 = ‖∇f(w̄^0)‖ ^ 2`. -/
theorem not_theorem1_literal_negative_kappa_r :
    let T := 1; let m := 1; let n := 1
    let L : ℝ := 1; let β : ℝ := 1 / 30; let ζ : ℝ := 1 / 4; let κ_r : ℝ := -1
    let f : Fin m → ℝ → ℝ := fun _ w ↦ (1 / 2) * w ^ 2
    let grad_f : Fin m → ℝ → ℝ := fun _ w ↦ w
    let wBar0 : ℝ := 0; let fStar : ℝ := 0; let δ0 : ℝ := 0
    let κ_f : ℝ := fedObjective f wBar0 - fStar
    ¬ (‖fedGrad grad_f wBar0‖ ^ 2 ≤
      (ζ * β * (T : ℝ))⁻¹ * (κ_f + (n : ℝ)⁻¹ * 3 * β * L * κ_r +
        ((m : ℝ) / (n : ℝ)) * 72 * β ^ 2 * L ^ 2 * δ0)) := by
  intro T m n L β ζ κ_r f grad_f wBar0 fStar δ0 κ_f
  have hgrad : ‖fedGrad grad_f wBar0‖ ^ 2 = 0 := by simp [fedGrad_apply, grad_f, wBar0]
  have hκf : κ_f = 0 := by simp [κ_f, fedObjective_apply, f, wBar0, fStar]
  rw [hgrad, hκf]
  dsimp only [T, m, n, L, β, ζ, κ_r, δ0]
  norm_num

/-- **Erratum 3b counterexample (quadratic vs. linear `κ_r` scaling in Theorem 4.1,
`text/theoretical_analysis.tex:23`)**: when `r = 4 * κ_r / √(n * T)`, the true `r ^ 2` remainder
`((1 + 30 * p * β) * L ^ 2 / ζ) * r ^ 2` scales quadratically as `κ_r ^ 2` and strictly
exceeds Theorem 4.1's literal linear-in-`κ_r` remainder `(ζ * β * T)⁻¹ * ((1 / n) * 3 * β * L *
κ_r)` at `T = 1, m = 1, n = 1, L = 1, β = 1 / 30, κ_r = 1`. -/
theorem not_theorem1_remainder_linear_in_kappa_r :
    let T := 1; let n := 1
    let L : ℝ := 1; let β : ℝ := 1 / 30; let κ_r : ℝ := 1
    let p : ℝ := L * (1 + 2 * β * L) / (2 * (1 - 156 * β ^ 2 * L ^ 2))
    let ζ : ℝ := 1 / 2 - 12 * p * β
    let r : ℝ := 4 * κ_r / Real.sqrt ((n : ℝ) * (T : ℝ))
    ¬ (((1 + 30 * p * β) * L ^ 2 / ζ) * r ^ 2 ≤
      (ζ * β * (T : ℝ))⁻¹ * ((n : ℝ)⁻¹ * 3 * β * L * κ_r)) := by
  intro T n L β κ_r p ζ r
  have hr : r = 4 := by
    dsimp only [r, κ_r, n, T]
    rw [mul_one, mul_one, Real.sqrt_one]
    norm_num
  rw [hr]
  dsimp only [T, n, L, β, κ_r, p, ζ]
  norm_num

end TheoremOne

/-! ### 3. Remark 4.3: Local-Global Dual and Asymptotic Parameter Consistency -/

section RemarkConsistency

/-- **Remark 4.3 (first-order dual and gradient consistency identities,
`text/theoretical_analysis.tex:31-32`)**: from `∇ℱ_i(w_i^t) - λ_i^{t-1} + β⁻¹ • (w_i^t - w^t) = 0`
and `λ_i^t = λ_i^{t-1} - β⁻¹ • (w_i^t - w^t)`, it follows that `λ_i^t = ∇ℱ_i(w_i^t)` and, when
`λ_i^{t-1} = ∇ℱ_i(w_i^{t-1})`, `∇ℱ_i(w_i^t) - ∇ℱ_i(w_i^{t-1}) + β⁻¹ • (w_i^t - w^t) = 0`. -/
theorem remark_local_global_consistency_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (gradF_i : E → E) (wPrev wCurr wGlobal lamPrev lamCurr : E)
    (hopt : gradF_i wCurr - lamPrev + β⁻¹ • (wCurr - wGlobal) = 0)
    (hlam : lamCurr = lamPrev - β⁻¹ • (wCurr - wGlobal)) :
    lamCurr = gradF_i wCurr ∧
      (lamPrev = gradF_i wPrev →
        gradF_i wCurr - gradF_i wPrev + β⁻¹ • (wCurr - wGlobal) = 0) := by
  have hlam_eq : lamCurr = gradF_i wCurr := by
    have h0 : gradF_i wCurr - (lamPrev - β⁻¹ • (wCurr - wGlobal)) = 0 := by
      calc gradF_i wCurr - (lamPrev - β⁻¹ • (wCurr - wGlobal))
          = gradF_i wCurr - lamPrev + β⁻¹ • (wCurr - wGlobal) := by abel
        _ = 0 := hopt
    rw [hlam, sub_eq_zero.mp h0]
  exact ⟨hlam_eq, fun hprev ↦ by rwa [← hprev]⟩

private theorem tendsto_fin_sum_zero {m : ℕ} {a : Fin m → ℕ → ℝ}
    (ha : ∀ i : Fin m, Tendsto (a i) atTop (nhds 0)) :
    Tendsto (fun t ↦ ∑ i : Fin m, a i t) atTop (nhds 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : (fun t ↦ ∑ i : Fin (m + 1), a i t) =
        fun t ↦ (∑ i : Fin m, a i.castSucc t) + a (Fin.last m) t := by
      ext t; simp [Fin.sum_univ_castSucc]
    rw [heq]
    simpa using (ih fun i ↦ ha i.castSucc).add (ha (Fin.last m))

/-- **Remark 4.3 (asymptotic local-global consensus, `text/theoretical_analysis.tex:32-33`)**:
if `β ≠ 0`, `∇ℱ_i(w_i^{t+1}) - ∇ℱ_i(w_i^t) + β⁻¹ • (w_i^{t+1} - w^{t+1}) = 0`, `w_i^t → w^∞`, and
`∇ℱ_i` is continuous at `w^∞`, then `w^t → w^∞`. Moreover, if every client `w_i^t → w^∞` and
`S t` has constant nonzero size `n`, then `fedSMOOServerAvg (S t) (w^t) → w^∞`. -/
theorem remark_asymptotic_consistency {m n : ℕ} (hn : 0 < n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ : β ≠ 0) (gradF_0 : E → E)
    (wLocal : ℕ → Fin m → E) (wGlobal : ℕ → E) (wInf : E)
    (hi0 : Fin m)
    (hstep : ∀ t : ℕ,
      gradF_0 (wLocal (t + 1) hi0) - gradF_0 (wLocal t hi0) +
        β⁻¹ • (wLocal (t + 1) hi0 - wGlobal (t + 1)) = 0)
    (hconv_all : ∀ i : Fin m, Tendsto (fun t ↦ wLocal t i) atTop (nhds wInf))
    (hcont : ContinuousAt gradF_0 wInf)
    (S : ℕ → Finset (Fin m)) (hScard : ∀ t : ℕ, (S t).card = n) :
    Tendsto wGlobal atTop (nhds wInf) ∧
      Tendsto (fun t ↦ fedSMOOServerAvg (S t) (wLocal t)) atTop (nhds wInf) := by
  have hconv0 : Tendsto (fun t ↦ wLocal t hi0) atTop (nhds wInf) := hconv_all hi0
  have hconv0_succ : Tendsto (fun t ↦ wLocal (t + 1) hi0) atTop (nhds wInf) :=
    hconv0.comp (tendsto_add_atTop_nat 1)
  have hg_diff :
      Tendsto (fun t ↦ gradF_0 (wLocal (t + 1) hi0) - gradF_0 (wLocal t hi0)) atTop (nhds 0) := by
    simpa using (hcont.tendsto.comp hconv0_succ).sub (hcont.tendsto.comp hconv0)
  have hw_glob_eq : ∀ t : ℕ,
      wGlobal (t + 1) =
        wLocal (t + 1) hi0 + β • (gradF_0 (wLocal (t + 1) hi0) - gradF_0 (wLocal t hi0)) := by
    intro t
    have hsmul : β⁻¹ • (wLocal (t + 1) hi0 - wGlobal (t + 1)) =
        -(gradF_0 (wLocal (t + 1) hi0) - gradF_0 (wLocal t hi0)) :=
      eq_neg_of_add_eq_zero_right (hstep t)
    have hsub : wLocal (t + 1) hi0 - wGlobal (t + 1) =
        -(β • (gradF_0 (wLocal (t + 1) hi0) - gradF_0 (wLocal t hi0))) := by
      calc wLocal (t + 1) hi0 - wGlobal (t + 1)
          = (β * β⁻¹) • (wLocal (t + 1) hi0 - wGlobal (t + 1)) := by
            rw [mul_inv_cancel₀ hβ, one_smul]
        _ = β • (β⁻¹ • (wLocal (t + 1) hi0 - wGlobal (t + 1))) := mul_smul _ _ _
        _ = -(β • (gradF_0 (wLocal (t + 1) hi0) - gradF_0 (wLocal t hi0))) := by
            rw [hsmul, smul_neg]
    calc wGlobal (t + 1)
        = wLocal (t + 1) hi0 - (wLocal (t + 1) hi0 - wGlobal (t + 1)) := (sub_sub_self _ _).symm
      _ = wLocal (t + 1) hi0 + β • (gradF_0 (wLocal (t + 1) hi0) - gradF_0 (wLocal t hi0)) := by
          rw [hsub, sub_neg_eq_add]
  have hw_glob : Tendsto wGlobal atTop (nhds wInf) := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    simp_rw [hw_glob_eq]
    simpa using hconv0_succ.add (hg_diff.const_smul β)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg_norm_tendsto :
      Tendsto (fun t ↦ ‖fedSMOOServerAvg (S t) (wLocal t) - wInf‖) atTop (nhds 0) := by
    have hbound : ∀ t : ℕ,
        ‖fedSMOOServerAvg (S t) (wLocal t) - wInf‖ ≤
          (n : ℝ)⁻¹ * ∑ i : Fin m, ‖wLocal t i - wInf‖ := by
      intro t
      have hwInf_avg : (n : ℝ)⁻¹ • ∑ _i ∈ S t, wInf = wInf := by
        rw [Finset.sum_const, hScard t, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hn_pos.ne', one_smul]
      have hdiff : fedSMOOServerAvg (S t) (wLocal t) - wInf =
          (n : ℝ)⁻¹ • ∑ i ∈ S t, (wLocal t i - wInf) := by
        rw [fedSMOOServerAvg_apply, hScard t]
        calc (n : ℝ)⁻¹ • ∑ i ∈ S t, wLocal t i - wInf
            = (n : ℝ)⁻¹ • ∑ i ∈ S t, wLocal t i - (n : ℝ)⁻¹ • ∑ _i ∈ S t, wInf := by rw [hwInf_avg]
          _ = (n : ℝ)⁻¹ • ∑ i ∈ S t, (wLocal t i - wInf) := by
              rw [← smul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ norm_nonneg _)
    have hsum_tendsto :
        Tendsto (fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin m, ‖wLocal t i - wInf‖) atTop (nhds 0) := by
      have h0 := tendsto_fin_sum_zero fun i : Fin m ↦
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr (hconv_all i))
      simpa using tendsto_const_nhds.mul h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
      (fun _ ↦ norm_nonneg _) hbound
  exact ⟨hw_glob,
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr havg_norm_tendsto)⟩

end RemarkConsistency

/-! ### 4. Non-Vacuity Witness (`FedSMOORoundTrajectory` Instantiation) -/

section NonVacuityWitness

private theorem hasFDerivAt_sub_const_sq (c x : ℝ) :
    HasFDerivAt (fun w : ℝ ↦ (w - c) ^ 2) (innerSL ℝ (2 * (x - c))) x := by
  have hd1 : HasFDerivAt (fun w : ℝ ↦ w - c) (ContinuousLinearMap.id ℝ ℝ) x :=
    (hasFDerivAt_id x).sub_const c
  have hmul := hd1.mul hd1
  have hfn : ((fun w : ℝ ↦ w - c) * fun w : ℝ ↦ w - c) = fun w : ℝ ↦ (w - c) ^ 2 := by
    ext w; simp [sq]
  rw [hfn] at hmul
  have hlin :
      (x - c) • ContinuousLinearMap.id ℝ ℝ + (x - c) • ContinuousLinearMap.id ℝ ℝ =
        innerSL ℝ (2 * (x - c)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [innerSL_apply_apply]
    ring
  exact hlin ▸ hmul

/-- **Non-vacuity witness**: instantiates `FedSMOORoundTrajectory` on the non-degenerate
2-client quadratic objective `f₀(w) = (w - 1) ^ 2, f₁(w) = (w + 1) ^ 2` on `ℝ` (`T = 2, m = 2,
n = 2`, `L = 2`, `β = 1 / 60`, `r = 0`, `f⋆ = 1`), verifying all standing smoothness,
optimality, dual-average, and transition invariants hold jointly and satisfy `theorem1_repaired`. -/
theorem exists_fedSMOO_trajectory_witness :
    ∃ traj : FedSMOORoundTrajectory 2 2 2 ℝ,
      traj.β ≤ (2 : ℝ) / (30 * (2 : ℝ) * traj.L) ∧
        (0 : ℝ) < (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖traj.wPrev 0 (fun _ ↦ ⟨Finset.univ, by decide⟩) i -
          traj.wBar 0 (fun _ ↦ ⟨Finset.univ, by decide⟩)‖ ^ 2 := by
  let f : Fin 2 → ℝ → ℝ := ![fun w ↦ (w - 1) ^ 2, fun w ↦ (w + 1) ^ 2]
  let grad_f : Fin 2 → ℝ → ℝ := ![fun w ↦ 2 * (w - 1), fun w ↦ 2 * (w + 1)]
  let β : ℝ := 1 / 60
  have hSmooth : AllClientsLSmooth 2 f grad_f := by
    rw [allClientsLSmooth_iff]
    intro i
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · fin_cases i
      · simpa [f, grad_f] using hasFDerivAt_sub_const_sq 1 x
      · change HasFDerivAt (f 1) (innerSL ℝ (grad_f 1 x)) x
        have hfn : f 1 = fun w : ℝ ↦ (w - (-1)) ^ 2 := by ext w; simp [f]
        have hgr : grad_f 1 x = 2 * (x - (-1)) := by simp [grad_f]
        rw [hfn, hgr]
        exact hasFDerivAt_sub_const_sq (-1) x
    · fin_cases i
      · change |2 * (x - 1) - 2 * (y - 1)| ≤ 2 * |x - y|
        have heq : 2 * (x - 1) - 2 * (y - 1) = 2 * (x - y) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      · change |2 * (x + 1) - 2 * (y + 1)| ≤ 2 * |x - y|
        have heq : 2 * (x + 1) - 2 * (y + 1) = 2 * (x - y) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfStar : ∀ w : ℝ, (1 : ℝ) ≤ fedObjective f w := by
    intro w
    simp only [fedObjective_apply, Fin.sum_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg w]
  let q : ℝ := 2 * β / (1 + 2 * β)
  let wPrevSeq : ℕ → Fin 2 → ℝ := fun t ↦ ![q ^ t, -(q ^ t)]
  let wTildeSeq : ℕ → Fin 2 → ℝ := fun t i ↦ q * wPrevSeq t i
  let lamSeq : ℕ → Fin 2 → ℝ := fun t i ↦ grad_f i (wPrevSeq t i)
  have hwPrev_symm : ∀ t : ℕ, wPrevSeq t 0 + wPrevSeq t 1 = 0 := fun t ↦ by
    simp [wPrevSeq]
  have hq_id : 2 * β * (q - 1) + q = 0 := by dsimp only [q, β]; norm_num
  have hS_univ : ∀ S : {S : Finset (Fin 2) // S.card = 2}, S.1 = Finset.univ := fun S ↦
    Finset.eq_univ_of_card S.1 (by simpa using S.2)
  refine ⟨
    { hT := by decide
      hn := by decide
      hnm := le_refl 2
      L := 2
      β := β
      r := 0
      fStar := 1
      hL_pos := by norm_num
      hβ_pos := by norm_num [β]
      hr_nonneg := le_refl 0
      f := f
      grad_f := grad_f
      hSmooth := hSmooth
      hfStar := hfStar
      wGlobal := fun _ _ ↦ 0
      lamGlobal := fun _ _ ↦ 0
      wPrev := fun t _ ↦ wPrevSeq t
      wTilde := fun t _ ↦ wTildeSeq t
      sHatPrev := fun _ _ _ ↦ 0
      sHatCurr := fun _ _ _ ↦ 0
      lam := fun t _ ↦ lamSeq t
      gradF := fun t _ i ↦ grad_f i (wTildeSeq t i)
      wBar := fun _ _ ↦ 0
      hsPrev := fun _ _ _ ↦ by simp
      hsCurr := fun _ _ _ ↦ by simp
      hlam_i := fun _ _ _ ↦ by simp [lamSeq]
      hgradF_i := fun _ _ _ ↦ by simp
      hopt := fun t _ i ↦ by
        fin_cases i
        · simp only [wTildeSeq, lamSeq, grad_f, smul_eq_mul, sub_zero]
          calc β * (2 * (q * wPrevSeq t 0 - 1) - 2 * (wPrevSeq t 0 - 1)) + q * wPrevSeq t 0
              = (2 * β * (q - 1) + q) * wPrevSeq t 0 := by ring
            _ = 0 := by rw [hq_id, zero_mul]
        · simp only [wTildeSeq, lamSeq, grad_f, smul_eq_mul, sub_zero]
          calc β * (2 * (q * wPrevSeq t 1 + 1) - 2 * (wPrevSeq t 1 + 1)) + q * wPrevSeq t 1
              = (2 * β * (q - 1) + q) * wPrevSeq t 1 := by ring
            _ = 0 := by rw [hq_id, zero_mul]
      hlamGlobal := fun t _ ↦ by
        simp only [lamSeq, grad_f, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsum : 2 * (wPrevSeq t 0 - 1) + 2 * (wPrevSeq t 1 + 1) = 0 := by
          linarith [hwPrev_symm t]
        rw [hsum, smul_zero]
      hwBar := fun _ _ ↦ by simp
      hstate_indep := fun _ _ _ _ ↦ ⟨rfl, rfl⟩
      hwPrev_succ := fun t ω i ↦ by
        rw [hS_univ (ω t)]
        fin_cases i <;> simp [wPrevSeq, wTildeSeq, pow_succ']
      hwBar_succ := fun t ω ↦ by
        rw [hS_univ (ω t), fedSMOOServerAvg_apply, Finset.card_univ, Fintype.card_fin,
          Fin.sum_univ_two, hwPrev_symm (t.1 + 1), smul_zero] },
    by norm_num [β], ?_⟩
  simp [wPrevSeq, Fin.sum_univ_two]

end NonVacuityWitness

end Papers.arxiv_2305_11584
