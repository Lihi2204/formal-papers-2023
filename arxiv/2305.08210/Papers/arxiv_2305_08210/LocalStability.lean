module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abdallah Alsammani, "Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
Transmission Models", arXiv:2305.08210 (v1), https://arxiv.org/abs/2305.08210,
DOI: 10.1007/978-3-031-37108-0_21. Original paper copyright (c) 2023 Abdallah Alsammani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2305_08210.Equilibria
public import Papers.arxiv_2305_08210.GlobalWellPosedness

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Local Stability and Instability of the Autonomous HBV Equilibria (`arXiv:2305.08210`)

Factored characteristic polynomial, Routh–Hurwitz stability criteria, local exponential stability
via Poincaré–Lyapunov linearization, linearized and nonlinear Lyapunov instability at the
disease-free equilibrium, unconditional local exponential stability of the true endemic
equilibrium, and erratum counterexamples for Abdallah Alsammani, *Mathematical Analysis of
Autonomous and Nonautonomous Hepatitis B Virus Transmission Models* (`arXiv:2305.08210v1`,
`Main.tex`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_08210.HBV.charpoly_jacobianMatrix_dfe`,
  `isHurwitzStable_jacobianMatrix_dfe_iff`, `localExpStability_dfe_of_isAutoSolOnIci`,
  `localExpStability_dfe_of_reprod_lt_one`: exact factored characteristic polynomial, sharp
  Routh–Hurwitz threshold `R₀ < 1`, and local exponential stability of `HBV.dfe`.
- `Papers.arxiv_2305_08210.HBV.jacobianMatrix_dfe_has_pos_eigenvalue_of_reprod_gt_one`,
  `not_lyapunov_stable_linearized_dfe_of_reprod_gt_one`, `unstable_dfe_of_reprod_gt_one`:
  positive real eigenvalue, linearized instability, and nonlinear Lyapunov instability of
  `HBV.dfe` when `1 < R₀`.
- `Papers.arxiv_2305_08210.HBV.counterexample_paperDFEJacobian_false_stability`,
  `counterexample_paperReprodNumOne_false_stability`,
  `counterexample_paperReprodNumTwo_false_stability`: counterexamples disproving the paper's
  printed DFE Jacobian and two printed reproduction-number expressions.
- `Papers.arxiv_2305_08210.HBV.isHurwitzStable_jacobianMatrix_endemicEq_iff`,
  `localExpStability_endemicEq_of_isAutoSolOnIci`, `localExpStability_endemicEq_of_reprod_gt_one`:
  unconditional Routh–Hurwitz criterion and local exponential stability of `HBV.endemicEq` for
  all parameters with `1 < R₀`.

## Source correspondence

- Section 3.2.1: `HBV.charpoly_jacobianMatrix_dfe`,
  `HBV.isHurwitzStable_jacobianMatrix_dfe_iff`, `HBV.localExpStability_dfe_of_reprod_lt_one`,
  `HBV.unstable_dfe_of_reprod_gt_one`.
- Section 3.3 and Section 3.4:
  `HBV.isHurwitzStable_jacobianMatrix_endemicEq_iff`,
  `HBV.localExpStability_endemicEq_of_reprod_gt_one`.

## Formalization Notes

- Section 3.2.1 prints a DFE Jacobian (`HBV.paperDFEJacobian`) that remains Hurwitz stable even
  when `1 < R₀` (`HBV.counterexample_paperDFEJacobian_false_stability`).
- Sections 3.2.1 and 3.3 print two distinct reproduction numbers (`HBV.paperReprodNumOne`,
  `HBV.paperReprodNumTwo`) that both disagree with the true DFE stability threshold `R₀ < 1`
  (`HBV.counterexample_paperReprodNumOne_false_stability`,
  `HBV.counterexample_paperReprodNumTwo_false_stability`).
- Section 3.4 imposes extra conditions for endemic local stability due to the misprinted
  equilibrium; at `HBV.endemicEq`, Hurwitz stability holds unconditionally for `1 < R₀`.
-/

public section

namespace Papers.arxiv_2305_08210

open Filter Function Matrix Metric Polynomial Real Set
open scoped Topology

namespace HBV

/-! ## 1. Exact Local Stability and Instability of the Disease-Free Equilibrium -/

/-- Exact factored characteristic polynomial of `HBV.jacobianMatrix P (HBV.dfe P)`:
`(X + C μ₁) * (X ^ 2 + C (μ₂ + q + μ₃) * X + C ((μ₂ + q) * μ₃ * (1 - R₀)))`. -/
theorem charpoly_jacobianMatrix_dfe (P : AutoParams) :
    (jacobianMatrix P (dfe P)).charpoly =
      (X + C P.μ₁) *
        (X ^ 2 + C (P.μ₂ + P.q + P.μ₃) * X +
          C ((P.μ₂ + P.q) * P.μ₃ * (1 - basicReprodNum P))) := by
  have hR := effBeta_mul_dfe_mul_effProd P
  have htr : (jacobianMatrix P (dfe P)).trace = -(P.μ₁ + P.μ₂ + P.q + P.μ₃) := by
    rw [Matrix.trace_fin_three]
    simp only [jacobianMatrix_zero_zero, jacobianMatrix_one_one, jacobianMatrix_two_two, dfe_two]
    ring
  have hm2 : (jacobianMatrix P (dfe P)).principalMinorSum 2 =
      P.μ₁ * (P.μ₂ + P.q + P.μ₃) + (P.μ₂ + P.q) * P.μ₃ * (1 - basicReprodNum P) := by
    rw [Matrix.principalMinorSum_two_fin_three]
    simp only [jacobianMatrix_zero_zero, jacobianMatrix_zero_one, jacobianMatrix_zero_two,
      jacobianMatrix_one_zero, jacobianMatrix_one_one, jacobianMatrix_one_two,
      jacobianMatrix_two_zero, jacobianMatrix_two_one, jacobianMatrix_two_two,
      dfe_zero, dfe_two]
    linear_combination -hR
  have hdet : (jacobianMatrix P (dfe P)).det =
      -(P.μ₁ * (P.μ₂ + P.q) * P.μ₃ * (1 - basicReprodNum P)) := by
    rw [Matrix.det_fin_three]
    simp only [jacobianMatrix_zero_zero, jacobianMatrix_zero_one, jacobianMatrix_zero_two,
      jacobianMatrix_one_zero, jacobianMatrix_one_one, jacobianMatrix_one_two,
      jacobianMatrix_two_zero, jacobianMatrix_two_one, jacobianMatrix_two_two,
      dfe_zero, dfe_two]
    linear_combination P.μ₁ * hR
  rw [Matrix.charpoly_fin_three, htr, hm2, hdet]
  simp only [map_neg, map_add, map_mul, map_sub, map_one]
  ring

/-- **DFE Routh–Hurwitz criterion**: `HBV.jacobianMatrix P (HBV.dfe P)` is Hurwitz stable if and
only if `HBV.basicReprodNum P < 1`. -/
theorem isHurwitzStable_jacobianMatrix_dfe_iff (P : AutoParams) :
    (jacobianMatrix P (dfe P)).IsHurwitzStable ↔ basicReprodNum P < 1 := by
  have hchar :
      (jacobianMatrix P (dfe P)).charpoly =
        X ^ 3 + C (P.μ₁ + P.μ₂ + P.q + P.μ₃) * X ^ 2 +
          C (P.μ₁ * (P.μ₂ + P.q + P.μ₃) + (P.μ₂ + P.q) * P.μ₃ * (1 - basicReprodNum P)) * X +
          C (P.μ₁ * (P.μ₂ + P.q) * P.μ₃ * (1 - basicReprodNum P)) := by
    rw [charpoly_jacobianMatrix_dfe]
    simp only [map_add, map_mul, map_sub, map_one]
    ring
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly hchar]
  have hμ₁ := P.hμ₁
  have hμ₂ := P.hμ₂
  have hμ₃ := P.hμ₃
  have hq := P.hq
  have hpos_coef : 0 < P.μ₁ * (P.μ₂ + P.q) * P.μ₃ := by positivity
  constructor
  · rintro ⟨_, _, h3, _⟩
    have h1m : 0 < 1 - basicReprodNum P := by nlinarith
    linarith
  · intro hR
    have h1m : 0 < 1 - basicReprodNum P := sub_pos.mpr hR
    refine ⟨by positivity, by positivity, by positivity, ?_⟩
    have hprod :
        P.μ₁ * (P.μ₂ + P.q) * P.μ₃ * (1 - basicReprodNum P) <
          (P.μ₁ + P.μ₂ + P.q + P.μ₃) *
            (P.μ₁ * (P.μ₂ + P.q + P.μ₃) + (P.μ₂ + P.q) * P.μ₃ * (1 - basicReprodNum P)) := by
      have hextra :
          0 < (P.μ₁ + P.μ₂ + P.q + P.μ₃) * (P.μ₁ * (P.μ₂ + P.q + P.μ₃)) +
            (P.μ₂ + P.q + P.μ₃) * ((P.μ₂ + P.q) * P.μ₃ * (1 - basicReprodNum P)) := by
        positivity
      linarith
    exact hprod

/-- **Counterexample to the paper's printed DFE Jacobian**: there exists `P : AutoParams` with
`1 < basicReprodNum P` where `HBV.paperDFEJacobian P` is Hurwitz stable while the true DFE
Jacobian `HBV.jacobianMatrix P (HBV.dfe P)` is not. -/
theorem counterexample_paperDFEJacobian_false_stability :
    ∃ P : AutoParams, 1 < basicReprodNum P ∧
      (paperDFEJacobian P).IsHurwitzStable ∧ ¬ (jacobianMatrix P (dfe P)).IsHurwitzStable := by
  let P : AutoParams := {
    μ₁ := 1, μ₂ := 1, μ₃ := 1, β := 1, η := 1 / 2, ε := 1 / 2, p := 10, q := 1, Λ := 2
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  have hR : 1 < basicReprodNum P := by
    rw [basicReprodNum_def, Params.effBeta_def, Params.effProd_def]
    norm_num [P]
  exact ⟨P, hR, paperDFEJacobian_always_isHurwitzStable P,
    fun h ↦ absurd ((isHurwitzStable_jacobianMatrix_dfe_iff P).mp h) (not_lt.mpr hR.le)⟩

/-- **Local exponential stability of the DFE for general solutions**: when `basicReprodNum P < 1`,
every prescribed ball `Metric.ball (dfe P) r` (`r > 0`) contains an open ball around `dfe P`
from which all solutions `IsAutoSolOnIci P 0 u₀ u` remain in `Metric.ball (dfe P) r` and decay
exponentially to `dfe P`. -/
theorem localExpStability_dfe_of_isAutoSolOnIci (P : AutoParams) (hR : basicReprodNum P < 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ (u₀ : State) (u : ℝ → State), IsAutoSolOnIci P 0 u₀ u → ‖u₀ - dfe P‖ < δ →
        ∀ t ≥ (0 : ℝ), u t ∈ Metric.ball (dfe P) r ∧
          ‖u t - dfe P‖ ≤ K * Real.exp (-α * t) * ‖u₀ - dfe P‖ := by
  have hJ :
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap (jacobianMatrix P (dfe P)).mulVecLin).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)).IsHurwitzStable :=
    (isHurwitzStable_jacobianCLM_iff (jacobianMatrix P (dfe P))).mpr
      ((isHurwitzStable_jacobianMatrix_dfe_iff P).mpr hR)
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr (autoField_dfe P)
      (hasFDerivAt_autoField P (dfe P)) hJ
  refine ⟨δ, hδ, K, hK, α, hα, fun u₀ u hu hu0 t ht ↦ ?_⟩
  have h0 : ‖u 0 - dfe P‖ < δ := by simpa only [hu.init] using hu0
  obtain ⟨hball, hexp⟩ := hdec u hu.continuousOn (fun s hs ↦ hu.hasDerivWithinAt hs) h0 t ht
  exact ⟨Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hball),
    by simpa only [hu.init] using hexp⟩

/-- **Local exponential stability of the DFE (`R₀ < 1`)**: when `basicReprodNum P < 1`, for every
radius `r > 0`, there exist `δ ∈ (0, r)`, `K ≥ 1`, and `α > 0` such that every autonomous HBV
trajectory `autoSol P 0 u₀` starting in `ODE.nonnegOrthant (Fin 3)` within `δ` of `dfe P`
remains in `Metric.ball (dfe P) r` and satisfies
`‖autoSol P 0 u₀ t - dfe P‖ ≤ K * exp (-α t) * ‖u₀ - dfe P‖` for all `t ≥ 0`. -/
theorem localExpStability_dfe_of_reprod_lt_one (P : AutoParams) (hR : basicReprodNum P < 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ u₀ ∈ ODE.nonnegOrthant (Fin 3), ‖u₀ - dfe P‖ < δ →
        ∀ t ≥ (0 : ℝ), autoSol P 0 u₀ t ∈ Metric.ball (dfe P) r ∧
          ‖autoSol P 0 u₀ t - dfe P‖ ≤ K * Real.exp (-α * t) * ‖u₀ - dfe P‖ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ := localExpStability_dfe_of_isAutoSolOnIci P hR hr
  exact ⟨δ, hδ, K, hK, α, hα, fun u₀ hu₀ hnorm t ht ↦
    hdec u₀ (autoSol P 0 u₀) (autoSol_spec P 0 hu₀) hnorm t ht⟩

private lemma exists_pos_root_dfe_quad {P : AutoParams} (hR : 1 < basicReprodNum P) :
    ∃ lam : ℝ, 0 < lam ∧
      (P.μ₂ + P.q + lam) * (P.μ₃ + lam) = P.effBeta * (P.Λ / P.μ₁) * P.effProd := by
  let p : ℝ := P.μ₂ + P.q + P.μ₃
  let q₀ : ℝ := (P.μ₂ + P.q) * P.μ₃ * (1 - basicReprodNum P)
  have hp_pos : 0 < p := add_pos (add_pos P.hμ₂ P.hq) P.hμ₃
  have hq₀_neg : q₀ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (add_pos P.hμ₂ P.hq) P.hμ₃) (sub_neg.mpr hR)
  have hdisc_nn : 0 ≤ p ^ 2 - 4 * q₀ := by nlinarith [sq_nonneg p]
  let s : ℝ := Real.sqrt (p ^ 2 - 4 * q₀)
  have hs_sq : s ^ 2 = p ^ 2 - 4 * q₀ := Real.sq_sqrt hdisc_nn
  have hs_gt : p < s := by
    rw [← Real.sqrt_sq hp_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
  let lam : ℝ := (-p + s) / 2
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hquad : lam ^ 2 + p * lam + q₀ = 0 := by
    dsimp [lam]
    linear_combination (1 / 4 : ℝ) * hs_sq
  have hR_eq := effBeta_mul_dfe_mul_effProd P
  refine ⟨lam, hlam_pos, ?_⟩
  rw [hR_eq]
  dsimp [p, q₀] at hquad
  linear_combination hquad

/-- **Positive real eigenvalue of the DFE Jacobian (`R₀ > 1`)**: when `1 < basicReprodNum P`,
`HBV.jacobianMatrix P (HBV.dfe P)` possesses a strictly positive real eigenvalue `lam > 0` with
an explicit nonzero eigenvector `v : Fin 3 → ℝ`. -/
theorem jacobianMatrix_dfe_has_pos_eigenvalue_of_reprod_gt_one (P : AutoParams)
    (hR : 1 < basicReprodNum P) :
    ∃ (lam : ℝ) (v : Fin 3 → ℝ), 0 < lam ∧ v ≠ 0 ∧
      (jacobianMatrix P (dfe P)) *ᵥ v = lam • v := by
  obtain ⟨lam, hlam, hroot⟩ := exists_pos_root_dfe_quad hR
  let v1 : ℝ := P.μ₃ + lam
  let v2 : ℝ := P.effProd
  let v0 : ℝ := (P.q * v1 - P.effBeta * (P.Λ / P.μ₁) * v2) / (P.μ₁ + lam)
  let v : Fin 3 → ℝ := ![v0, v1, v2]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hv2_zero : v 2 = 0 := congrFun h0 2
    have hpos : 0 < P.effProd := P.effProd_pos
    change v2 = 0 at hv2_zero
    linarith
  refine ⟨lam, v, hlam, hv_ne, ?_⟩
  have hden : P.μ₁ + lam ≠ 0 := (add_pos P.hμ₁ hlam).ne'
  ext i
  fin_cases i
  · change ((jacobianMatrix P (dfe P)) *ᵥ v) 0 = (lam • v) 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [jacobianMatrix_zero_zero, jacobianMatrix_zero_one, jacobianMatrix_zero_two,
      dfe_zero, dfe_two, Pi.smul_apply, smul_eq_mul]
    change (-P.μ₁ - P.effBeta * 0) * v0 + P.q * v1 + -P.effBeta * (P.Λ / P.μ₁) * v2 = lam * v0
    dsimp only [v0]
    field_simp
    ring
  · change ((jacobianMatrix P (dfe P)) *ᵥ v) 1 = (lam • v) 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [jacobianMatrix_one_zero, jacobianMatrix_one_one, jacobianMatrix_one_two,
      dfe_zero, dfe_two, Pi.smul_apply, smul_eq_mul]
    change P.effBeta * 0 * v0 + -(P.μ₂ + P.q) * v1 + P.effBeta * (P.Λ / P.μ₁) * v2 = lam * v1
    dsimp only [v1, v2]
    linear_combination -hroot
  · change ((jacobianMatrix P (dfe P)) *ᵥ v) 2 = (lam • v) 2
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [jacobianMatrix_two_zero, jacobianMatrix_two_one, jacobianMatrix_two_two,
      Pi.smul_apply, smul_eq_mul]
    change 0 * v0 + P.effProd * v1 + -P.μ₃ * v2 = lam * v2
    dsimp only [v1, v2]
    ring

/-- **Linearized Lyapunov instability of the DFE (`R₀ > 1`)**: when `1 < basicReprodNum P`, the
linearization of `HBV.autoField P` at `HBV.dfe P` admits perturbations of arbitrarily small
initial norm that grow to distance `≥ 1` in finite forward time. -/
theorem not_lyapunov_stable_linearized_dfe_of_reprod_gt_one (P : AutoParams)
    (hR : 1 < basicReprodNum P) {δ : ℝ} (hδ : 0 < δ) :
    let A : State →L[ℝ] State :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap (jacobianMatrix P (dfe P)).mulVecLin).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)
    ∃ y : ℝ → State, ODE.IsLinearSol A 0 y ∧ ‖y 0‖ < δ ∧ ∃ t ≥ (0 : ℝ), 1 ≤ ‖y t‖ := by
  dsimp only
  obtain ⟨lam, v, hlam, hv, hmv⟩ := jacobianMatrix_dfe_has_pos_eigenvalue_of_reprod_gt_one P hR
  let w : State := (EuclideanSpace.equiv (Fin 3) ℝ).symm v
  have hw : w ≠ 0 := fun h0 ↦ hv ((EuclideanSpace.equiv (Fin 3) ℝ).symm.injective
    (h0.trans (map_zero _).symm))
  have hAw :
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap (jacobianMatrix P (dfe P)).mulVecLin).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)) w = lam • w := by
    change (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ((jacobianMatrix P (dfe P)) *ᵥ
        ((EuclideanSpace.equiv (Fin 3) ℝ) ((EuclideanSpace.equiv (Fin 3) ℝ).symm v))) =
      lam • (EuclideanSpace.equiv (Fin 3) ℝ).symm v
    rw [ContinuousLinearEquiv.apply_symm_apply, hmv, map_smul]
  simpa only [sub_zero, Pi.zero_apply] using
    ODE.not_lyapunov_stable_at_of_exists_pos_eigenvalue
      (ODE.isLinearSol_zero_zero _) ⟨lam, w, hlam, hw, hAw⟩ 0 hδ

/-- **Nonlinear Lyapunov instability of the DFE (`R₀ > 1`)**: when `1 < basicReprodNum P`,
there exists `ε > 0` such that for every `δ > 0`, some nonnegative initial state `u₀` within `δ`
of `HBV.dfe P` produces a trajectory `HBV.autoSol P 0 u₀` that exits the `ε`-ball around
`HBV.dfe P` at some finite forward time `t ≥ 0`. -/
theorem unstable_dfe_of_reprod_gt_one (P : AutoParams) (hR : 1 < basicReprodNum P) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ u₀ ∈ ODE.nonnegOrthant (Fin 3), ‖u₀ - dfe P‖ < δ ∧
        ∃ t ≥ (0 : ℝ), ε ≤ ‖autoSol P 0 u₀ t - dfe P‖ := by
  obtain ⟨lam, hlam, hroot⟩ := exists_pos_root_dfe_quad hR
  let w₁ : ℝ := P.effProd
  let w₂ : ℝ := P.μ₂ + P.q + lam
  have hw₁ : 0 < w₁ := P.effProd_pos
  have hw₂ : 0 < w₂ := add_pos (add_pos P.hμ₂ P.hq) hlam
  let ε : ℝ := (P.Λ / P.μ₁) * (lam / (2 * (P.μ₃ + lam)))
  have hε : 0 < ε :=
    mul_pos (div_pos P.hΛ P.hμ₁) (div_pos hlam (mul_pos two_pos (add_pos P.hμ₃ hlam)))
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  let u₀ : State := mkState (P.Λ / P.μ₁) (δ / 2) 0
  have hu₀_nn : u₀ ∈ ODE.nonnegOrthant (Fin 3) := by
    rw [mem_nonnegOrthant_iff_coords]
    simp only [u₀, mkState_zero, mkState_one, mkState_two]
    exact ⟨div_nonneg P.hΛ.le P.hμ₁.le, (half_pos hδ).le, le_rfl⟩
  have hu₀_ball : ‖u₀ - dfe P‖ < δ := by
    have hnorm : ‖u₀ - dfe P‖ = δ / 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (half_pos hδ).le).mp ?_
      rw [norm_sq_state]
      simp only [PiLp.sub_apply, u₀, dfe_zero, dfe_one, dfe_two, mkState_zero, mkState_one,
        mkState_two, sub_self, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, add_zero]
    linarith
  refine ⟨u₀, hu₀_nn, hu₀_ball, ?_⟩
  by_contra hstay
  push Not at hstay
  let u : ℝ → State := autoSol P 0 u₀
  have hsol := autoSol_spec P 0 hu₀_nn
  let V : ℝ → ℝ := fun t ↦ w₁ * u t 1 + w₂ * u t 2
  let V' : ℝ → ℝ := fun t ↦ w₁ * autoField P (u t) 1 + w₂ * autoField P (u t) 2
  have hV_cont : ContinuousOn V (Ici 0) :=
    (continuousOn_const.mul ((EuclideanSpace.proj 1).continuous.comp_continuousOn
      hsol.continuousOn)).add
      (continuousOn_const.mul ((EuclideanSpace.proj 2).continuous.comp_continuousOn
        hsol.continuousOn))
  have hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t := fun t ht ↦
    ((hsol.hasDerivWithinAt_coord_one ht).const_mul w₁).add
      ((hsol.hasDerivWithinAt_coord_two ht).const_mul w₂)
  have hV_grow : ∀ t ∈ Ici (0 : ℝ), (lam / 2) * V t ≤ V' t := fun t ht ↦ by
    have htnn := mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant P hu₀_nn ht).1
    have hdiff0 : |u t 0 - dfe P 0| ≤ ‖u t - dfe P‖ := by
      simpa only [PiLp.sub_apply] using abs_coord_le_norm (u t - dfe P) 0
    have hxt0 : P.Λ / P.μ₁ - ε ≤ u t 0 := by
      rw [dfe_zero] at hdiff0
      linarith [(abs_le.mp (hdiff0.trans (hstay t ht).le)).1]
    have hcoef_y : -w₁ * (P.μ₂ + P.q) + w₂ * P.effProd = lam * w₁ := by
      dsimp only [w₁, w₂]; ring
    have hcoef_z : w₁ * P.effBeta * (P.Λ / P.μ₁ - ε) - w₂ * P.μ₃ = w₂ * (lam / 2) := by
      have hmul : w₁ * P.effBeta * (P.Λ / P.μ₁) = w₂ * (P.μ₃ + lam) := by
        dsimp only [w₁, w₂]
        linear_combination hroot.symm
      have hsub : w₁ * P.effBeta * ε = w₂ * (lam / 2) := by
        have hden : P.μ₃ + lam ≠ 0 := (add_pos P.hμ₃ hlam).ne'
        calc w₁ * P.effBeta * ε
            = (w₁ * P.effBeta * (P.Λ / P.μ₁)) * (lam / (2 * (P.μ₃ + lam))) := by
                dsimp only [ε]; ring
          _ = (w₂ * (P.μ₃ + lam)) * (lam / (2 * (P.μ₃ + lam))) := by rw [hmul]
          _ = w₂ * (lam / 2) := by field_simp
      linarith
    have hV'eq : V' t =
        (-w₁ * (P.μ₂ + P.q) + w₂ * P.effProd) * u t 1 +
          (w₁ * P.effBeta * u t 0 - w₂ * P.μ₃) * u t 2 := by
      dsimp only [V']
      rw [autoField_apply_one, autoField_apply_two]
      ring
    have hz_ge : (w₂ * (lam / 2)) * u t 2 ≤ (w₁ * P.effBeta * u t 0 - w₂ * P.μ₃) * u t 2 := by
      have h1 : w₁ * P.effBeta * (P.Λ / P.μ₁ - ε) ≤ w₁ * P.effBeta * u t 0 :=
        mul_le_mul_of_nonneg_left hxt0 (mul_nonneg hw₁.le P.effBeta_pos.le)
      exact mul_le_mul_of_nonneg_right (by linarith) htnn.2.2
    have hy_ge : (lam / 2) * (w₁ * u t 1) ≤ lam * w₁ * u t 1 := by
      have h1 : 0 ≤ w₁ * u t 1 := mul_nonneg hw₁.le htnn.2.1
      nlinarith
    rw [hV'eq, hcoef_y]
    dsimp only [V]
    linarith
  have hV0 : V 0 = w₁ * (δ / 2) := by
    dsimp only [V, u]
    rw [autoSol_init]
    simp only [u₀, mkState_one, mkState_two, mul_zero, add_zero]
  have hV0_pos : 0 < V 0 := hV0.symm ▸ mul_pos hw₁ (half_pos hδ)
  have hV_upper : ∀ t ≥ (0 : ℝ), V t ≤ (w₁ + w₂) * ε := fun t ht ↦ by
    have h1 : u t 1 ≤ ε := by
      have ha : |u t 1 - dfe P 1| ≤ ‖u t - dfe P‖ := by
        simpa only [PiLp.sub_apply] using abs_coord_le_norm (u t - dfe P) 1
      rw [dfe_one, sub_zero] at ha
      exact (le_abs_self _).trans (ha.trans (hstay t ht).le)
    have h2 : u t 2 ≤ ε := by
      have ha : |u t 2 - dfe P 2| ≤ ‖u t - dfe P‖ := by
        simpa only [PiLp.sub_apply] using abs_coord_le_norm (u t - dfe P) 2
      rw [dfe_two, sub_zero] at ha
      exact (le_abs_self _).trans (ha.trans (hstay t ht).le)
    dsimp only [V]
    nlinarith
  have htend : Tendsto (fun t : ℝ ↦ V 0 * Real.exp ((lam / 2) * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (half_pos hlam))).const_mul_atTop hV0_pos
  obtain ⟨t, ht_gt, ht0⟩ :=
    ((htend.eventually_gt_atTop ((w₁ + w₂) * ε)).and (eventually_ge_atTop (0 : ℝ))).exists
  have hVt_low : V 0 * Real.exp ((lam / 2) * t) ≤ V t := by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun s ↦ -V s) (V' := fun s ↦ -V' s) (a := 0) (lam := -(lam / 2))
      hV_cont.neg (fun s hs ↦ (hV_deriv s hs).neg) (fun s hs ↦ by linarith [hV_grow s hs]) ht0
    simp only [neg_neg, sub_zero] at h
    linarith
  linarith [hV_upper t ht0, ht_gt]

/-- **Counterexamples for `HBV.paperReprodNumOne`**:
1. A parameter tuple `P` with `paperReprodNumOne P < 1` yet `1 < basicReprodNum P`, so the true
   DFE Jacobian is not Hurwitz stable (and the DFE is nonlinearly unstable).
2. A parameter tuple `P'` with `1 < paperReprodNumOne P'` yet `basicReprodNum P' < 1`, so the
   true DFE Jacobian is Hurwitz stable (and the DFE is locally exponentially stable). -/
theorem counterexample_paperReprodNumOne_false_stability :
    (∃ P : AutoParams, paperReprodNumOne P < 1 ∧ 1 < basicReprodNum P ∧
      ¬ (jacobianMatrix P (dfe P)).IsHurwitzStable) ∧
    (∃ P' : AutoParams, 1 < paperReprodNumOne P' ∧ basicReprodNum P' < 1 ∧
      (jacobianMatrix P' (dfe P')).IsHurwitzStable) := by
  let P : AutoParams := {
    μ₁ := 1, μ₂ := 1, μ₃ := 1, β := 1, η := 1 / 2, ε := 1 / 2, p := 10, q := 1, Λ := 2
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  let P' : AutoParams := {
    μ₁ := 1, μ₂ := 1, μ₃ := 10, β := 4, η := 1 / 2, ε := 1 / 2, p := 1, q := 1, Λ := 2
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  have hP1 : paperReprodNumOne P < 1 := by
    rw [paperReprodNumOne_def, Params.effBeta_def]; norm_num [P]
  have hP2 : 1 < basicReprodNum P := by
    rw [basicReprodNum_def, Params.effBeta_def, Params.effProd_def]; norm_num [P]
  have hP'1 : 1 < paperReprodNumOne P' := by
    rw [paperReprodNumOne_def, Params.effBeta_def]; norm_num [P']
  have hP'2 : basicReprodNum P' < 1 := by
    rw [basicReprodNum_def, Params.effBeta_def, Params.effProd_def]; norm_num [P']
  refine ⟨⟨P, hP1, hP2, fun h ↦ absurd ((isHurwitzStable_jacobianMatrix_dfe_iff P).mp h)
    (not_lt.mpr hP2.le)⟩,
    ⟨P', hP'1, hP'2, (isHurwitzStable_jacobianMatrix_dfe_iff P').mpr hP'2⟩⟩

/-- **Counterexamples for `HBV.paperReprodNumTwo`**:
1. A parameter tuple `P` with `paperReprodNumTwo P < 1` yet `1 < basicReprodNum P`, so the true
   DFE Jacobian is not Hurwitz stable.
2. A parameter tuple `P'` with `1 < paperReprodNumTwo P'` yet `basicReprodNum P' < 1`, so the
   true DFE Jacobian is Hurwitz stable. -/
theorem counterexample_paperReprodNumTwo_false_stability :
    (∃ P : AutoParams, paperReprodNumTwo P < 1 ∧ 1 < basicReprodNum P ∧
      ¬ (jacobianMatrix P (dfe P)).IsHurwitzStable) ∧
    (∃ P' : AutoParams, 1 < paperReprodNumTwo P' ∧ basicReprodNum P' < 1 ∧
      (jacobianMatrix P' (dfe P')).IsHurwitzStable) := by
  let P : AutoParams := {
    μ₁ := 1, μ₂ := 1, μ₃ := 1 / 10, β := 1, η := 1 / 2, ε := 1 / 2, p := 10, q := 1, Λ := 1
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  let P' : AutoParams := {
    μ₁ := 1, μ₂ := 1, μ₃ := 100, β := 1, η := 1 / 2, ε := 1 / 2, p := 2, q := 1, Λ := 10
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  have hP1 : paperReprodNumTwo P < 1 := by
    rw [paperReprodNumTwo_def, Params.effProd_def]; norm_num [P]
  have hP2 : 1 < basicReprodNum P := by
    rw [basicReprodNum_def, Params.effBeta_def, Params.effProd_def]; norm_num [P]
  have hP'1 : 1 < paperReprodNumTwo P' := by
    rw [paperReprodNumTwo_def, Params.effProd_def]; norm_num [P']
  have hP'2 : basicReprodNum P' < 1 := by
    rw [basicReprodNum_def, Params.effBeta_def, Params.effProd_def]; norm_num [P']
  refine ⟨⟨P, hP1, hP2, fun h ↦ absurd ((isHurwitzStable_jacobianMatrix_dfe_iff P).mp h)
    (not_lt.mpr hP2.le)⟩,
    ⟨P', hP'1, hP'2, (isHurwitzStable_jacobianMatrix_dfe_iff P').mpr hP'2⟩⟩

/-! ## 2. Unconditional Local Exponential Stability of the Endemic Equilibrium -/

/-- **Unconditional Routh–Hurwitz criterion for the true endemic equilibrium**:
`HBV.jacobianMatrix P (HBV.endemicEq P)` is Hurwitz stable if and only if
`1 < HBV.basicReprodNum P`. -/
theorem isHurwitzStable_jacobianMatrix_endemicEq_iff (P : AutoParams) :
    (jacobianMatrix P (endemicEq P)).IsHurwitzStable ↔ 1 < basicReprodNum P := by
  let c : ℝ := P.effBeta * endemicEq P 2
  have hc_eq : c = (P.μ₁ * (P.μ₂ + P.q) / P.μ₂) * (basicReprodNum P - 1) :=
    effBeta_mul_endemicEq_two P
  have hx_prod : P.effBeta * endemicEq P 0 * P.effProd = (P.μ₂ + P.q) * P.μ₃ := by
    rw [endemicEq_zero]
    have heb := P.effBeta_pos.ne'
    have hep := P.effProd_pos.ne'
    field_simp
  have htr : (jacobianMatrix P (endemicEq P)).trace =
      -(P.μ₁ + c + P.μ₂ + P.q + P.μ₃) := by
    rw [Matrix.trace_fin_three]
    simp only [jacobianMatrix_zero_zero, jacobianMatrix_one_one, jacobianMatrix_two_two]
    dsimp only [c]
    ring
  have hm2 : (jacobianMatrix P (endemicEq P)).principalMinorSum 2 =
      P.μ₁ * (P.μ₂ + P.q) + c * P.μ₂ + (P.μ₁ + c) * P.μ₃ := by
    rw [Matrix.principalMinorSum_two_fin_three]
    simp only [jacobianMatrix_zero_zero, jacobianMatrix_zero_one, jacobianMatrix_zero_two,
      jacobianMatrix_one_zero, jacobianMatrix_one_one, jacobianMatrix_one_two,
      jacobianMatrix_two_zero, jacobianMatrix_two_one, jacobianMatrix_two_two]
    dsimp only [c]
    linear_combination -hx_prod
  have hdet : (jacobianMatrix P (endemicEq P)).det = -(c * P.μ₂ * P.μ₃) := by
    rw [Matrix.det_fin_three]
    simp only [jacobianMatrix_zero_zero, jacobianMatrix_zero_one, jacobianMatrix_zero_two,
      jacobianMatrix_one_zero, jacobianMatrix_one_one, jacobianMatrix_one_two,
      jacobianMatrix_two_zero, jacobianMatrix_two_one, jacobianMatrix_two_two]
    dsimp only [c]
    linear_combination P.μ₁ * hx_prod
  rw [Matrix.isHurwitzStable_fin_three_iff, htr, hm2, hdet]
  have hμ₁ := P.hμ₁
  have hμ₂ := P.hμ₂
  have hμ₃ := P.hμ₃
  have hq := P.hq
  have hcoef : 0 < P.μ₁ * (P.μ₂ + P.q) / P.μ₂ := by positivity
  have hc_pos_iff : 0 < c ↔ 1 < basicReprodNum P := by
    rw [hc_eq, mul_pos_iff_of_pos_left hcoef, sub_pos]
  constructor
  · rintro ⟨_, _, hdet_neg, _⟩
    have hc_pos : 0 < c := by
      have hcm : 0 < c * P.μ₂ * P.μ₃ := by linarith
      exact pos_of_mul_pos_left (pos_of_mul_pos_left hcm hμ₃.le) hμ₂.le
    exact hc_pos_iff.mp hc_pos
  · intro hR
    have hc : 0 < c := hc_pos_iff.mpr hR
    refine ⟨by linarith, by positivity, by linarith [mul_pos (mul_pos hc hμ₂) hμ₃], ?_⟩
    have hrouth :
        0 < (P.μ₁ + c + P.μ₂ + P.q + P.μ₃) *
            (P.μ₁ * (P.μ₂ + P.q) + c * P.μ₂ + (P.μ₁ + c) * P.μ₃) -
            c * P.μ₂ * P.μ₃ := by
      have hid :
          (P.μ₁ + c + P.μ₂ + P.q + P.μ₃) *
              (P.μ₁ * (P.μ₂ + P.q) + c * P.μ₂ + (P.μ₁ + c) * P.μ₃) -
              c * P.μ₂ * P.μ₃ =
            (P.μ₁ + c + P.μ₂ + P.q) *
              (P.μ₁ * (P.μ₂ + P.q) + c * P.μ₂ + (P.μ₁ + c) * P.μ₃) +
              P.μ₃ * (P.μ₁ * (P.μ₂ + P.q) + (P.μ₁ + c) * P.μ₃) := by ring
      rw [hid]
      positivity
    linarith

/-- **Unconditional local exponential stability of the true endemic equilibrium for general
solutions**: whenever `1 < basicReprodNum P`, for every radius `r > 0`, there exist
`δ ∈ (0, r)`, `K ≥ 1`, and `α > 0` such that every global autonomous solution
`IsAutoSolOnIci P 0 u₀ u` starting within `δ` of `HBV.endemicEq P` remains in
`Metric.ball (HBV.endemicEq P) r` and decays exponentially to `HBV.endemicEq P`. -/
theorem localExpStability_endemicEq_of_isAutoSolOnIci (P : AutoParams) (hR : 1 < basicReprodNum P)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ (u₀ : State) (u : ℝ → State), IsAutoSolOnIci P 0 u₀ u → ‖u₀ - endemicEq P‖ < δ →
        ∀ t ≥ (0 : ℝ), u t ∈ Metric.ball (endemicEq P) r ∧
          ‖u t - endemicEq P‖ ≤ K * Real.exp (-α * t) * ‖u₀ - endemicEq P‖ := by
  have hJ :
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap (jacobianMatrix P (endemicEq P)).mulVecLin).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)).IsHurwitzStable :=
    (isHurwitzStable_jacobianCLM_iff (jacobianMatrix P (endemicEq P))).mpr
      ((isHurwitzStable_jacobianMatrix_endemicEq_iff P).mpr hR)
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr (autoField_endemicEq P)
      (hasFDerivAt_autoField P (endemicEq P)) hJ
  refine ⟨δ, hδ, K, hK, α, hα, fun u₀ u hu hu0 t ht ↦ ?_⟩
  have h0 : ‖u 0 - endemicEq P‖ < δ := by simpa only [hu.init] using hu0
  obtain ⟨hball, hexp⟩ := hdec u hu.continuousOn (fun s hs ↦ hu.hasDerivWithinAt hs) h0 t ht
  exact ⟨Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hball),
    by simpa only [hu.init] using hexp⟩

/-- **Unconditional local exponential stability of the true endemic equilibrium (`R₀ > 1`)**:
whenever `1 < basicReprodNum P`, for every radius `r > 0`, there exist `δ ∈ (0, r)`, `K ≥ 1`,
and `α > 0` such that every autonomous HBV trajectory `HBV.autoSol P 0 u₀` starting in
`ODE.nonnegOrthant (Fin 3)` within `δ` of `HBV.endemicEq P` remains in
`Metric.ball (HBV.endemicEq P) r` and satisfies
`‖HBV.autoSol P 0 u₀ t - HBV.endemicEq P‖ ≤ K * exp (-α t) * ‖u₀ - HBV.endemicEq P‖` for all
`t ≥ 0`. -/
theorem localExpStability_endemicEq_of_reprod_gt_one (P : AutoParams) (hR : 1 < basicReprodNum P)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ u₀ ∈ ODE.nonnegOrthant (Fin 3), ‖u₀ - endemicEq P‖ < δ →
        ∀ t ≥ (0 : ℝ), autoSol P 0 u₀ t ∈ Metric.ball (endemicEq P) r ∧
          ‖autoSol P 0 u₀ t - endemicEq P‖ ≤ K * Real.exp (-α * t) * ‖u₀ - endemicEq P‖ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ := localExpStability_endemicEq_of_isAutoSolOnIci P hR hr
  exact ⟨δ, hδ, K, hK, α, hα, fun u₀ hu₀ hnorm t ht ↦
    hdec u₀ (autoSol P 0 u₀) (autoSol_spec P 0 hu₀) hnorm t ht⟩

end HBV

end Papers.arxiv_2305_08210

end
