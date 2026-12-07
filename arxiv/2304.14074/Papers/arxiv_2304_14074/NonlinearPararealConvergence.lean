module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Garai, Bankim C. Mandal, "Linear
   and Nonlinear Parareal Methods for the Cahn-Hilliard Equation", arXiv:2304.14074,
   https://arxiv.org/abs/2304.14074v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.PararealContraction
public import Papers.arxiv_2304_14074.NonlinearPararealDefs
public import Papers.arxiv_2304_14074.NonlinearPararealLTE

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_14074.DiscreteCahnHilliard

/-!
# Nonlinear Parareal Methods (`NPA-I` and `NPA-II`): Stability, Convergence, and Pure LTE

Formalization of the unlinearized `O(ΔT²)` local truncation error difference (`npaIIPureCoarseOp`),
repaired/conditional stability and convergence theorems (`thm_stab_npa1`, `thm_npa1`, Stability of
`NPA-II`, `thm_npa2`), exact finite-step termination, and Remark item 4 binomial/iteration-count
properties from Section 3 (lines 449–567) of Gobinda Garai and Bankim C. Mandal, "Linear and
Nonlinear Parareal Methods for the Cahn-Hilliard Equation" (`arXiv:2304.14074v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_14074.npaII_pure_lte_quadratic`: uniform `O(ΔT²)` LTE difference bound
  when both propagators use the unlinearized Eyre scheme (`npaIIPureCoarseOp`).
* `Papers.arxiv_2304_14074.npaI_stability_repaired`,
  `Papers.arxiv_2304_14074.npaI_stability_order_one_of_bounded`,
  `Papers.arxiv_2304_14074.npaI_stability_of_lte_bound`,
  `Papers.arxiv_2304_14074.npaII_stability_repaired`,
  `Papers.arxiv_2304_14074.npaII_lit_stability_repaired`,
  `Papers.arxiv_2304_14074.npaII_stability_order_one_of_bounded`,
  `Papers.arxiv_2304_14074.npaII_stability_of_lte_bound`: stability bounds for `NPA-I` and
  `NPA-II`.
* `Papers.arxiv_2304_14074.npaI_finite_step_convergence`,
  `Papers.arxiv_2304_14074.npaII_finite_step_convergence`,
  `Papers.arxiv_2304_14074.npaI_convergence_repaired`,
  `Papers.arxiv_2304_14074.npaI_convergence_of_lte_bound`,
  `Papers.arxiv_2304_14074.npaII_convergence_repaired`,
  `Papers.arxiv_2304_14074.npaII_convergence_of_lte_bound`: finite-step termination and
  Gander–Vandewalle convergence estimates for `NPA-I` and `NPA-II`.
* `Papers.arxiv_2304_14074.choose_pred_eq_prod`,
  `Papers.arxiv_2304_14074.choose_pred_eq_zero_of_le`: corrected binomial product identity and
  finite-step vanishing of the binomial coefficient for Remark item 4.

## Source correspondence

* `Parareal_for_CH.tex` (`arXiv:2304.14074v1`, Section 3, `Parareal_for_CH.tex:449–567`):
  * Theorem 3.15 (`Parareal_for_CH.tex:449–466`): `npaI_stability_repaired`,
    `npaI_stability_order_one_of_bounded`, `npaI_stability_of_lte_bound`
  * Theorem 3.16 (`Parareal_for_CH.tex:467–504`): `npaI_convergence_repaired`,
    `npaI_convergence_of_lte_bound`, `npaI_finite_step_convergence`
  * Lemma 3.19 (`Parareal_for_CH.tex:533–540`): `npaII_pure_lte_quadratic`
  * Theorem 3.20 (`Parareal_for_CH.tex:542–548`): `npaII_stability_repaired`,
    `npaII_lit_stability_repaired`, `npaII_stability_order_one_of_bounded`,
    `npaII_stability_of_lte_bound`
  * Theorem 3.21 (`Parareal_for_CH.tex:549–556`): `npaII_convergence_repaired`,
    `npaII_convergence_of_lte_bound`, `npaII_finite_step_convergence`
  * Remark item 4 (`Parareal_for_CH.tex:564–566`): `choose_pred_eq_prod`,
    `choose_pred_eq_zero_of_le`

## Formalization Notes

* Theorems 3.15, 3.16, 3.20, and 3.21 (`Parareal_for_CH.tex:449–556`) rely on `O(ΔT²)` defect
  bounds that hold conditionally (`*_of_lte_bound`) or for the unlinearized coarse operator
  (`npaII_pure_lte_quadratic`), while the linearized operators `P_1` and `P_3^m` obey repaired
  `O(ΔT)` / Lipschitz bounds (`*_repaired`, `*_order_one_of_bounded`).
* Remark item 4 (`Parareal_for_CH.tex:564–566`) writes
  `\binom{N-1}{k+1} = \frac{1}{(k+1)!}\prod_{j=0}^{k-1}(N-j)` and states convergence in at most
  `N + 1` iterations; the corrected identity has `k + 1` factors `(N - 1 - j)`
  (`choose_pred_eq_prod`), and both the binomial factor and Parareal error already vanish by sweep
  `k + 1 = N` (`choose_pred_eq_zero_of_le`, `*_finite_step_convergence`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2304_14074

/-! ### 1. Quadratic `O(ΔT²)` LTE Difference for Unlinearized `NPA-II` -/

section PureQuadraticLTE

private lemma norm_entryCube_sub_le {m : ℕ} (v w : EuclideanSpace ℝ (Fin m)) :
    ‖entryCube v - entryCube w‖ ≤ (3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖w‖ ^ 2) * ‖v - w‖ := by
  have hsq : ‖entryCube v - entryCube w‖ ^ 2 ≤
      ((3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖w‖ ^ 2) * ‖v - w‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hpt : ∀ j : Fin m,
        ‖(entryCube v - entryCube w) j‖ ^ 2 ≤
          ((3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖w‖ ^ 2)) ^ 2 * ‖(v - w) j‖ ^ 2 := fun j ↦ by
      rw [PiLp.sub_apply, entryCube_apply, entryCube_apply, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hv_le : (v j) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j)
      have hw_le : (w j) ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ j)
      have habs : |(v j) ^ 2 + v j * w j + (w j) ^ 2| ≤ (3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
        have hcross : |v j * w j| ≤ (1 / 2 : ℝ) * ((v j) ^ 2 + (w j) ^ 2) := by
          rw [abs_mul]; nlinarith [sq_nonneg (|v j| - |w j|), sq_abs (v j), sq_abs (w j)]
        have htri : |(v j) ^ 2 + v j * w j + (w j) ^ 2| ≤ (v j) ^ 2 + |v j * w j| + (w j) ^ 2 := by
          calc |(v j) ^ 2 + v j * w j + (w j) ^ 2|
              ≤ |(v j) ^ 2 + v j * w j| + |(w j) ^ 2| := abs_add_le _ _
            _ ≤ (|(v j) ^ 2| + |v j * w j|) + |(w j) ^ 2| := by gcongr; exact abs_add_le _ _
            _ = (v j) ^ 2 + |v j * w j| + (w j) ^ 2 := by
                rw [abs_of_nonneg (sq_nonneg (v j)), abs_of_nonneg (sq_nonneg (w j))]
        linarith
      have hsq_fac := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
      rw [show ((v j) ^ 3 - (w j) ^ 3) ^ 2 =
        ((v j) ^ 2 + v j * w j + (w j) ^ 2) ^ 2 * (v j - w j) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hsq_fac (sq_nonneg _)
    have hdiff_sq : ∑ j : Fin m, ‖(v - w) j‖ ^ 2 = ‖v - w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin m, ‖(entryCube v - entryCube w) j‖ ^ 2
        ≤ ∑ j : Fin m, ((3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖w‖ ^ 2)) ^ 2 * ‖(v - w) j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = ((3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖w‖ ^ 2)) ^ 2 * ∑ j : Fin m, ‖(v - w) j‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = ((3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖w‖ ^ 2) * ‖v - w‖) ^ 2 := by rw [mul_pow, hdiff_sq]; ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

private lemma npaII_pure_euler_bound (Nx : ℕ) {h ε K C_inc A_lip B_lip C_rem : ℝ}
    (hh : h ≠ 0) (hε : 0 < ε) (hK_one : 1 ≤ K)
    (Dh : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ) (hDh : Dh = discreteLaplacian Nx h)
    (hK_inc1 : ‖Dh‖ * K ^ 3 ≤ C_inc) (hK_inc2 : (‖Dh‖ + ε ^ 2 * ‖Dh ^ 2‖) * K ≤ C_inc)
    (hAlip : A_lip = 3 * ‖Dh‖ * K ^ 2) (hBlip : B_lip = ‖Dh‖ + ε ^ 2 * ‖Dh ^ 2‖)
    (hCrem : C_rem = 2 * (A_lip + B_lip) * C_inc)
    (hK : ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ h ^ 2 / 8 → ∀ {J : ℕ}, 1 ≤ J → ∀ r ≤ J,
      ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
        ‖(nonlinApprox1Step Nx h (ΔT / (J : ℝ)) ε)^[r] u‖ ≤ K * ‖u‖)
    {ΔT : ℝ} (hΔT : 0 < ΔT) (hΔT_le : ΔT ≤ h ^ 2 / 8) {J : ℕ} (hJ : 1 ≤ J)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    let Φ₀ : EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2)) := fun w ↦
      Dh.toEuclideanLin (entryCube w - w) - ε ^ 2 • (Dh ^ 2).toEuclideanLin w
    ‖nonlinApprox1FineOp Nx h ΔT ε J u - (u + ΔT • Φ₀ u)‖ ≤
      2 * C_rem * ΔT ^ 2 * (‖u‖ ^ 5 + ‖u‖) := by
  intro Φ₀
  have hAlip_nn : 0 ≤ A_lip := by rw [hAlip]; positivity
  have hBlip_nn : 0 ≤ B_lip := by rw [hBlip]; positivity
  have hCinc_nn : 0 ≤ C_inc := le_trans (by positivity) hK_inc1
  have hCrem_nn : 0 ≤ C_rem := by rw [hCrem]; positivity
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  let dt : ℝ := ΔT / (J : ℝ)
  have hdt_pos : 0 < dt := div_pos hΔT hJ_pos
  have hdt_le_ΔT : dt ≤ ΔT := by
    have h1J : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    exact (div_le_div_of_nonneg_left hΔT.le one_pos h1J).trans_eq (div_one ΔT)
  let f := nonlinApprox1Step Nx h dt ε
  have hcube_bound : ∀ v w : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖v‖ ≤ K * ‖u‖ → ‖w‖ ≤ K * ‖u‖ →
      ‖Dh.toEuclideanLin (entryCube v - entryCube w)‖ ≤ A_lip * ‖u‖ ^ 2 * ‖v - w‖ := by
    intro v w hv hw
    have hv2 : ‖v‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2
    have hw2 : ‖w‖ ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg w) hw 2
    calc ‖Dh.toEuclideanLin (entryCube v - entryCube w)‖
        ≤ ‖Dh‖ * ‖entryCube v - entryCube w‖ :=
          Matrix.l2_opNorm_mulVec Dh (entryCube v - entryCube w)
      _ ≤ ‖Dh‖ * ((3 / 2 : ℝ) * (‖v‖ ^ 2 + ‖w‖ ^ 2) * ‖v - w‖) :=
          mul_le_mul_of_nonneg_left (norm_entryCube_sub_le v w) (norm_nonneg Dh)
      _ ≤ ‖Dh‖ * ((3 / 2 : ℝ) * (2 * K ^ 2 * ‖u‖ ^ 2) * ‖v - w‖) := by gcongr; linarith
      _ = A_lip * ‖u‖ ^ 2 * ‖v - w‖ := by rw [hAlip]; ring
  have hdiff_bound : ∀ v w : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖v‖ ≤ K * ‖u‖ → ‖w‖ ≤ K * ‖u‖ →
      ‖Dh.toEuclideanLin (entryCube v - entryCube w) -
          ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w)‖ ≤ (A_lip * ‖u‖ ^ 2 + B_lip) * ‖v - w‖ := by
    intro v w hv hw
    have h1 := hcube_bound v w hv hw
    have h2 : ‖ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w)‖ ≤ ε ^ 2 * ‖Dh ^ 2‖ * ‖v - w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
      exact (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec (Dh ^ 2) (v - w))
        (sq_nonneg ε)).trans_eq (by ring)
    have htri := norm_sub_le (Dh.toEuclideanLin (entryCube v - entryCube w))
      (ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w))
    have hnn := mul_nonneg (norm_nonneg Dh) (norm_nonneg (v - w))
    linarith [show (A_lip * ‖u‖ ^ 2 + B_lip) * ‖v - w‖ =
      A_lip * ‖u‖ ^ 2 * ‖v - w‖ + ‖Dh‖ * ‖v - w‖ + ε ^ 2 * ‖Dh ^ 2‖ * ‖v - w‖ by
      rw [hBlip]; ring]
  have hΦ_lip : ∀ v w : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖v‖ ≤ K * ‖u‖ → ‖w‖ ≤ K * ‖u‖ →
      ‖Φ₀ v - Φ₀ w‖ ≤ (A_lip * ‖u‖ ^ 2 + B_lip) * ‖v - w‖ := by
    intro v w hv hw
    have hdiff : Φ₀ v - Φ₀ w = (Dh.toEuclideanLin (entryCube v - entryCube w) -
        ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w)) - Dh.toEuclideanLin (v - w) := by
      dsimp [Φ₀]; simp only [map_sub, smul_sub]; abel
    have h1 := hcube_bound v w hv hw
    have h2 : ‖Dh.toEuclideanLin (v - w)‖ ≤ ‖Dh‖ * ‖v - w‖ := Matrix.l2_opNorm_mulVec Dh (v - w)
    have h3 : ‖ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w)‖ ≤ ε ^ 2 * ‖Dh ^ 2‖ * ‖v - w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
      exact (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec (Dh ^ 2) (v - w))
        (sq_nonneg ε)).trans_eq (by ring)
    rw [hdiff]
    have htri : ‖(Dh.toEuclideanLin (entryCube v - entryCube w) -
          ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w)) - Dh.toEuclideanLin (v - w)‖ ≤
        ‖Dh.toEuclideanLin (entryCube v - entryCube w)‖ +
          ‖ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w)‖ + ‖Dh.toEuclideanLin (v - w)‖ := by
      calc _ ≤ ‖Dh.toEuclideanLin (entryCube v - entryCube w) -
              ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w)‖ + ‖Dh.toEuclideanLin (v - w)‖ :=
            norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    linarith [show (A_lip * ‖u‖ ^ 2 + B_lip) * ‖v - w‖ =
      A_lip * ‖u‖ ^ 2 * ‖v - w‖ + ‖Dh‖ * ‖v - w‖ + ε ^ 2 * ‖Dh ^ 2‖ * ‖v - w‖ by
      rw [hBlip]; ring]
  have hstep_inc : ∀ r < J, ‖f^[r + 1] u - f^[r] u‖ ≤ dt * C_inc * (‖u‖ ^ 3 + ‖u‖) := by
    intro r hr
    have hv : ‖f (f^[r] u)‖ ≤ K * ‖u‖ := by
      have h1 := hK hΔT hΔT_le hJ (r + 1) hr u
      rwa [Function.iterate_succ_apply'] at h1
    rw [Function.iterate_succ_apply']
    have hstep := nonlinApprox1Step_sub_self_le Nx hh hdt_pos hε
      (hK hΔT hΔT_le hJ r hr.le u) hv Dh hDh
    calc ‖f (f^[r] u) - f^[r] u‖
        ≤ dt * ((‖Dh‖ * K ^ 3) * ‖u‖ ^ 3 + ((‖Dh‖ + ε ^ 2 * ‖Dh ^ 2‖) * K) * ‖u‖) := hstep
      _ ≤ dt * (C_inc * ‖u‖ ^ 3 + C_inc * ‖u‖) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hK_inc1 (pow_nonneg (norm_nonneg u) 3))
            (mul_le_mul_of_nonneg_right hK_inc2 (norm_nonneg u))) hdt_pos.le
      _ = dt * C_inc * (‖u‖ ^ 3 + ‖u‖) := by ring
  have hpoly : (A_lip * ‖u‖ ^ 2 + B_lip) * (C_inc * (‖u‖ ^ 3 + ‖u‖)) ≤
      C_rem * (‖u‖ ^ 5 + ‖u‖) := by
    have ha3 : ‖u‖ ^ 3 ≤ ‖u‖ ^ 5 + ‖u‖ := by
      nlinarith [pow_nonneg (norm_nonneg u) 3, mul_nonneg (norm_nonneg u) (sq_nonneg (‖u‖ ^ 2 - 1))]
    have ha5 : ‖u‖ ^ 5 ≤ ‖u‖ ^ 5 + ‖u‖ := by linarith [norm_nonneg u]
    have ha1 : ‖u‖ ≤ ‖u‖ ^ 5 + ‖u‖ := by linarith [pow_nonneg (norm_nonneg u) 5]
    calc (A_lip * ‖u‖ ^ 2 + B_lip) * (C_inc * (‖u‖ ^ 3 + ‖u‖))
        = (A_lip * ‖u‖ ^ 5 + (A_lip + B_lip) * ‖u‖ ^ 3 + B_lip * ‖u‖) * C_inc := by ring
      _ ≤ (A_lip * (‖u‖ ^ 5 + ‖u‖) + (A_lip + B_lip) * (‖u‖ ^ 5 + ‖u‖) +
            B_lip * (‖u‖ ^ 5 + ‖u‖)) * C_inc := by gcongr
      _ = C_rem * (‖u‖ ^ 5 + ‖u‖) := by rw [hCrem]; ring
  have hdrift : ∀ r ≤ J, ‖f^[r] u - u‖ ≤ ΔT * C_inc * (‖u‖ ^ 3 + ‖u‖) := fun r hr ↦ by
    have htel : ∀ s : ℕ, f^[s] u - u = ∑ i ∈ Finset.range s, (f^[i + 1] u - f^[i] u) := fun s ↦ by
      induction s with
      | zero => simp
      | succ s ih => rw [Finset.sum_range_succ, ← ih, Function.iterate_succ_apply']; abel
    rw [htel r]
    have hr_le : (r : ℝ) * dt ≤ ΔT := by
      have hrJ : (r : ℝ) ≤ (J : ℝ) := by exact_mod_cast hr
      exact (mul_le_mul_of_nonneg_right hrJ hdt_pos.le).trans_eq (mul_div_cancel₀ _ hJ_pos.ne')
    calc ‖∑ s ∈ Finset.range r, (f^[s + 1] u - f^[s] u)‖
        ≤ ∑ s ∈ Finset.range r, ‖f^[s + 1] u - f^[s] u‖ := norm_sum_le _ _
      _ ≤ ∑ _s ∈ Finset.range r, dt * C_inc * (‖u‖ ^ 3 + ‖u‖) :=
          Finset.sum_le_sum fun s hs ↦ hstep_inc s (lt_of_lt_of_le (Finset.mem_range.mp hs) hr)
      _ = ((r : ℝ) * dt) * C_inc * (‖u‖ ^ 3 + ‖u‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ΔT * C_inc * (‖u‖ ^ 3 + ‖u‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le hCinc_nn) (by positivity)
  have hstep_rem : ∀ r < J,
      ‖f^[r + 1] u - f^[r] u - dt • Φ₀ u‖ ≤ 2 * dt * ΔT * C_rem * (‖u‖ ^ 5 + ‖u‖) := by
    intro r hr
    let w := f^[r] u; let v := f w
    have hw_le := hK hΔT hΔT_le hJ r hr.le u
    have hv_le : ‖v‖ ≤ K * ‖u‖ := by
      have h1 := hK hΔT hΔT_le hJ (r + 1) hr u
      rwa [Function.iterate_succ_apply'] at h1
    have hu_le : ‖u‖ ≤ K * ‖u‖ := by simpa using mul_le_mul_of_nonneg_right hK_one (norm_nonneg u)
    have hspec := nonlinApprox1Step_spec Nx hh hdt_pos hε w
    rw [← hDh] at hspec
    change v - w = dt • Dh.toEuclideanLin (entryCube v) - dt • Dh.toEuclideanLin w -
      (ε ^ 2 * dt) • (Dh ^ 2).toEuclideanLin v at hspec
    have h_id_w : v - w - dt • Φ₀ w =
        dt • (Dh.toEuclideanLin (entryCube v - entryCube w) -
          ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w)) := by
      conv_lhs => rw [hspec]
      dsimp [Φ₀]; simp only [map_sub, smul_sub]; module
    have h_inner_rem : ‖v - w - dt • Φ₀ w‖ ≤ dt ^ 2 * C_rem * (‖u‖ ^ 5 + ‖u‖) := by
      rw [h_id_w, norm_smul, Real.norm_of_nonneg hdt_pos.le]
      have hstep_w := hstep_inc r hr; rw [Function.iterate_succ_apply'] at hstep_w
      calc dt * ‖Dh.toEuclideanLin (entryCube v - entryCube w) -
              ε ^ 2 • (Dh ^ 2).toEuclideanLin (v - w)‖
          ≤ dt * ((A_lip * ‖u‖ ^ 2 + B_lip) * ‖v - w‖) :=
            mul_le_mul_of_nonneg_left (hdiff_bound v w hv_le hw_le) hdt_pos.le
        _ ≤ dt * ((A_lip * ‖u‖ ^ 2 + B_lip) * (dt * C_inc * (‖u‖ ^ 3 + ‖u‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep_w
              (add_nonneg (mul_nonneg hAlip_nn (sq_nonneg _)) hBlip_nn)) hdt_pos.le
        _ = dt ^ 2 * ((A_lip * ‖u‖ ^ 2 + B_lip) * (C_inc * (‖u‖ ^ 3 + ‖u‖))) := by ring
        _ ≤ dt ^ 2 * (C_rem * (‖u‖ ^ 5 + ‖u‖)) := by gcongr
        _ = dt ^ 2 * C_rem * (‖u‖ ^ 5 + ‖u‖) := by ring
    have h_drift_rem : ‖dt • (Φ₀ w - Φ₀ u)‖ ≤ dt * ΔT * C_rem * (‖u‖ ^ 5 + ‖u‖) := by
      rw [norm_smul, Real.norm_of_nonneg hdt_pos.le]
      calc dt * ‖Φ₀ w - Φ₀ u‖
          ≤ dt * ((A_lip * ‖u‖ ^ 2 + B_lip) * ‖w - u‖) :=
            mul_le_mul_of_nonneg_left (hΦ_lip w u hw_le hu_le) hdt_pos.le
        _ ≤ dt * ((A_lip * ‖u‖ ^ 2 + B_lip) * (ΔT * C_inc * (‖u‖ ^ 3 + ‖u‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdrift r hr.le)
              (add_nonneg (mul_nonneg hAlip_nn (sq_nonneg _)) hBlip_nn)) hdt_pos.le
        _ = dt * ΔT * ((A_lip * ‖u‖ ^ 2 + B_lip) * (C_inc * (‖u‖ ^ 3 + ‖u‖))) := by ring
        _ ≤ dt * ΔT * (C_rem * (‖u‖ ^ 5 + ‖u‖)) := by gcongr
        _ = dt * ΔT * C_rem * (‖u‖ ^ 5 + ‖u‖) := by ring
    have hsplit : f^[r + 1] u - f^[r] u - dt • Φ₀ u =
        (v - w - dt • Φ₀ w) + dt • (Φ₀ w - Φ₀ u) := by
      rw [Function.iterate_succ_apply']; dsimp only [v, w, Φ₀]
      simp only [map_sub, smul_sub]; module
    have hdt2 : dt ^ 2 ≤ dt * ΔT := by nlinarith [hdt_pos.le, hdt_le_ΔT]
    calc ‖f^[r + 1] u - f^[r] u - dt • Φ₀ u‖
        ≤ ‖v - w - dt • Φ₀ w‖ + ‖dt • (Φ₀ w - Φ₀ u)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ dt ^ 2 * C_rem * (‖u‖ ^ 5 + ‖u‖) + dt * ΔT * C_rem * (‖u‖ ^ 5 + ‖u‖) :=
          add_le_add h_inner_rem h_drift_rem
      _ ≤ dt * ΔT * C_rem * (‖u‖ ^ 5 + ‖u‖) + dt * ΔT * C_rem * (‖u‖ ^ 5 + ‖u‖) := by gcongr
      _ = 2 * dt * ΔT * C_rem * (‖u‖ ^ 5 + ‖u‖) := by ring
  have htel_err : f^[J] u - (u + ΔT • Φ₀ u) =
      ∑ r ∈ Finset.range J, (f^[r + 1] u - f^[r] u - dt • Φ₀ u) := by
    have hsum_id : ∀ s : ℕ, ∑ r ∈ Finset.range s, (f^[r + 1] u - f^[r] u - dt • Φ₀ u) =
        (f^[s] u - u) - ((s : ℝ) * dt) • Φ₀ u := fun s ↦ by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']
        push_cast; rw [add_mul, one_mul, add_smul]; abel
    rw [hsum_id J, show (J : ℝ) * dt = ΔT by dsimp [dt]; exact mul_div_cancel₀ _ hJ_pos.ne']
    abel
  rw [nonlinApprox1FineOp_def]
  change ‖f^[J] u - (u + ΔT • Φ₀ u)‖ ≤ _; rw [htel_err]
  calc ‖∑ r ∈ Finset.range J, (f^[r + 1] u - f^[r] u - dt • Φ₀ u)‖
      ≤ ∑ r ∈ Finset.range J, ‖f^[r + 1] u - f^[r] u - dt • Φ₀ u‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range J, 2 * dt * ΔT * C_rem * (‖u‖ ^ 5 + ‖u‖) :=
        Finset.sum_le_sum fun r hr ↦ hstep_rem r (Finset.mem_range.mp hr)
    _ = ((J : ℝ) * dt) * (2 * ΔT * C_rem * (‖u‖ ^ 5 + ‖u‖)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = 2 * C_rem * ΔT ^ 2 * (‖u‖ ^ 5 + ‖u‖) := by
        dsimp [dt]; rw [mul_div_cancel₀ _ hJ_pos.ne']; ring

/-- Quadratic `O(ΔT²)` local truncation error difference when both fine and coarse propagators
use the literal unlinearized Eyre scheme (`npaIIPureCoarseOp`). -/
theorem npaII_pure_lte_quadratic (Nx : ℕ) {h ε : ℝ} (hh : h ≠ 0) (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ h ^ 2 / 8 → ∀ {J : ℕ}, 1 ≤ J →
      ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
        ‖npaIIFineOp Nx h ΔT ε J u - npaIIPureCoarseOp Nx h ΔT ε u‖ ≤
          C * ΔT ^ 2 * (‖u‖ ^ 5 + ‖u‖) := by
  obtain ⟨K, hK_one, hK⟩ := nonlinApprox1FineOp_energy_bound Nx hh hε
  let Dh := discreteLaplacian Nx h
  let C_inc : ℝ := max (‖Dh‖ * K ^ 3) ((‖Dh‖ + ε ^ 2 * ‖Dh ^ 2‖) * K)
  let A_lip : ℝ := 3 * ‖Dh‖ * K ^ 2
  let B_lip : ℝ := ‖Dh‖ + ε ^ 2 * ‖Dh ^ 2‖
  let C_rem : ℝ := 2 * (A_lip + B_lip) * C_inc
  have hCrem_nn : 0 ≤ C_rem := by
    dsimp [C_rem, A_lip, B_lip, C_inc]
    have : 0 ≤ max (‖Dh‖ * K ^ 3) ((‖Dh‖ + ε ^ 2 * ‖Dh ^ 2‖) * K) :=
      le_trans (by positivity) (le_max_left _ _)
    positivity
  refine ⟨4 * C_rem, by positivity, fun {ΔT} hΔT hΔT_le {J} hJ u ↦ ?_⟩
  let Φ₀ : EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2)) := fun w ↦
    Dh.toEuclideanLin (entryCube w - w) - ε ^ 2 • (Dh ^ 2).toEuclideanLin w
  have h1' := npaII_pure_euler_bound Nx hh hε hK_one Dh rfl (le_max_left _ _) (le_max_right _ _)
    rfl rfl rfl hK hΔT hΔT_le hJ u
  have hpure : npaIIPureCoarseOp Nx h ΔT ε u = nonlinApprox1FineOp Nx h ΔT ε 1 u := by
    simp [npaIIPureCoarseOp_def, nonlinApprox1FineOp_def]
  have h2' : ‖npaIIPureCoarseOp Nx h ΔT ε u - (u + ΔT • Φ₀ u)‖ ≤
      2 * C_rem * ΔT ^ 2 * (‖u‖ ^ 5 + ‖u‖) := by
    rw [hpure]
    exact npaII_pure_euler_bound Nx hh hε hK_one Dh rfl (le_max_left _ _) (le_max_right _ _)
      rfl rfl rfl hK hΔT hΔT_le (J := 1) le_rfl u
  rw [npaIIFineOp_def]
  calc ‖nonlinApprox1FineOp Nx h ΔT ε J u - npaIIPureCoarseOp Nx h ΔT ε u‖
      = ‖(nonlinApprox1FineOp Nx h ΔT ε J u - (u + ΔT • Φ₀ u)) -
          (npaIIPureCoarseOp Nx h ΔT ε u - (u + ΔT • Φ₀ u))‖ := by congr 1; abel
    _ ≤ ‖nonlinApprox1FineOp Nx h ΔT ε J u - (u + ΔT • Φ₀ u)‖ +
          ‖npaIIPureCoarseOp Nx h ΔT ε u - (u + ΔT • Φ₀ u)‖ := norm_sub_le _ _
    _ ≤ 2 * C_rem * ΔT ^ 2 * (‖u‖ ^ 5 + ‖u‖) + 2 * C_rem * ΔT ^ 2 * (‖u‖ ^ 5 + ‖u‖) :=
        add_le_add h1' h2'
    _ = 4 * C_rem * ΔT ^ 2 * (‖u‖ ^ 5 + ‖u‖) := by ring

end PureQuadraticLTE

/-! ### 2. Repaired and Conditional Stability, Convergence, and Finite-Step Termination -/

section StabilityAndConvergence

private lemma stability_order_one_of_bounded_aux {E : Type*} [NormedAddCommGroup E]
    {G F : E → E} {ΔT C₀ R : ℝ} (hΔT : 0 ≤ ΔT) (hC0 : 0 ≤ C₀)
    (hG : ∀ u, ‖G u‖ ≤ ‖u‖)
    (hlte : ∀ u, ‖F u - G u‖ ≤ C₀ * ΔT * (‖u‖ ^ 3 + ‖u‖))
    (u₀ : E) (k n : ℕ)
    (hbd : ∀ j ≤ n,
      ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) k j‖ ≤ R) :
    ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) (k + 1) (n + 1)‖ ≤
      ‖u₀‖ + C₀ * (R ^ 2 + 1) * ((n : ℝ) + 1) * ΔT *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀
            (seqTraj (fun _ ↦ G) u₀) k j‖) := by
  have hsum := NumericalAnalysis.Parareal.norm_pararealIter_le_sum
    (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) (fun _ u ↦ hG u) k n
  have hterm : ∑ j ∈ Finset.range (n + 1),
      ‖F (pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) k j) -
        G (pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) k j)‖ ≤
      C₀ * (R ^ 2 + 1) * ((n : ℝ) + 1) * ΔT *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀
            (seqTraj (fun _ ↦ G) u₀) k j‖) := by
    calc ∑ j ∈ Finset.range (n + 1),
          ‖F (pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) k j) -
            G (pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) k j)‖
        ≤ ∑ j ∈ Finset.range (n + 1), C₀ * ΔT *
            (‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) k j‖ ^ 3 +
              ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) k j‖) :=
          Finset.sum_le_sum fun j _ ↦ hlte _
      _ ≤ ∑ _j ∈ Finset.range (n + 1), C₀ * (R ^ 2 + 1) * ΔT *
            Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
              (fun r ↦ ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀
                (seqTraj (fun _ ↦ G) u₀) k r‖) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hRj := hbd j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          have hsq : ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀
                (seqTraj (fun _ ↦ G) u₀) k j‖ ^ 2 + 1 ≤ R ^ 2 + 1 := by
            linarith [pow_le_pow_left₀ (norm_nonneg _) hRj 2]
          have hsup := Finset.le_sup' (fun r ↦
            ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀ (seqTraj (fun _ ↦ G) u₀) k r‖) hj
          rw [show ∀ x : ℝ, C₀ * ΔT * (x ^ 3 + x) = C₀ * ΔT * ((x ^ 2 + 1) * x) from
            fun x ↦ by ring]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul hsq hsup (norm_nonneg _) (by positivity))
            (mul_nonneg hC0 hΔT)).trans_eq (by ring)
      _ = C₀ * (R ^ 2 + 1) * ((n : ℝ) + 1) * ΔT *
            Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
              (fun j ↦ ‖pararealIter (fun _ ↦ G) (fun _ ↦ F) u₀
                (seqTraj (fun _ ↦ G) u₀) k j‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  linarith [hsum, hterm]

private lemma convergence_repaired_aux {E : Type*} [NormedAddCommGroup E]
    {G F : E → E} {KF β : ℝ} (hKF_nn : 0 ≤ KF) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hG : ∀ u v, ‖G u - G v‖ ≤ β * ‖u - v‖) (hF : ∀ u v, ‖F u - F v‖ ≤ KF * ‖u - v‖)
    {N : ℕ} (hN : 1 ≤ N) (u₀ : E) (k : ℕ) :
    Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
        (fun j ↦ ‖NumericalAnalysis.Parareal.pararealError
          (fun _ ↦ G) (fun _ ↦ F) u₀ (k + 1) j‖) ≤
      (KF + β) ^ (k + 1) *
        min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
        Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖NumericalAnalysis.Parareal.pararealError
            (fun _ ↦ G) (fun _ ↦ F) u₀ 0 j‖) := by
  refine NumericalAnalysis.Parareal.pararealError_sup_le (fun _ ↦ G) (fun _ ↦ F) u₀ hN
    (by positivity) hβ0 hβ1 (fun _ _ u v ↦ hG u v) (fun _ _ u v ↦ ?_) k
  rw [show (F u - G u) - (F v - G v) = (F u - F v) - (G u - G v) by abel]
  exact (norm_sub_le _ _).trans (by
    linarith [hF u v, hG u v, show (KF + β) * ‖u - v‖ = KF * ‖u - v‖ + β * ‖u - v‖ by ring])

/-- Unconditional fixed-`ΔT` stability bound for `NPA-I` (`1 ≤ J`). -/
theorem npaI_stability_repaired (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {J : ℕ} (hJ : 1 ≤ J) :
    ∃ γ ≥ 0, ∀ (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ),
      ‖npaIIter Nx h ΔT ε J u₀ (k + 1) (n + 1)‖ ≤
        ‖u₀‖ + γ * ((n : ℝ) + 1) *
          Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
            (fun j ↦ ‖npaIIter Nx h ΔT ε J u₀ k j‖) := by
  obtain ⟨γ, hγ_nn, hγ⟩ := npaIFineOp_sub_npaICoarseOp_norm_le Nx hh hΔT hε hJ
  refine ⟨γ, hγ_nn, fun u₀ k n ↦ ?_⟩
  simp only [npaIIter_def]
  exact NumericalAnalysis.Parareal.norm_pararealIter_le_of_growth
    (fun _ ↦ npaICoarseOp Nx h ΔT ε) (fun _ ↦ npaIFineOp Nx h ΔT ε J) u₀
    (seqTraj (fun _ ↦ npaICoarseOp Nx h ΔT ε) u₀)
    (fun _ u ↦ npaIGrowth Nx hh hΔT hε u) hγ_nn (fun _ u ↦ hγ u) k n

/-- Uniform-in-`(ΔT, J)` first-order stability of `NPA-I` on bounded trajectories
(`‖U_j^k‖ ≤ R`). -/
theorem npaI_stability_order_one_of_bounded (Nx : ℕ) {h ε : ℝ} (hh : h ≠ 0) (hε : 0 < ε)
    (R : ℝ) :
    ∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ h ^ 2 / 8 → ∀ {J : ℕ}, 1 ≤ J →
      ∀ (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ),
        (∀ j ≤ n, ‖npaIIter Nx h ΔT ε J u₀ k j‖ ≤ R) →
        ‖npaIIter Nx h ΔT ε J u₀ (k + 1) (n + 1)‖ ≤
          ‖u₀‖ + C * ((n : ℝ) + 1) * ΔT *
            Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
              (fun j ↦ ‖npaIIter Nx h ΔT ε J u₀ k j‖) := by
  obtain ⟨C₀, hC0_nn, hC0⟩ := npaI_lte_order_one Nx hh hε
  refine ⟨C₀ * (R ^ 2 + 1), by positivity, fun {ΔT} hΔT hΔT_le {J} hJ u₀ k n hbd ↦ ?_⟩
  simp only [npaIIter_def] at hbd ⊢
  exact stability_order_one_of_bounded_aux hΔT.le hC0_nn
    (fun u ↦ npaIGrowth Nx hh hΔT hε u) (fun u ↦ hC0 hΔT hΔT_le hJ u) u₀ k n hbd

/-- Conditional quadratic stability for `NPA-I` when an `O(ΔT²)` defect bound holds (`J : ℕ+`). -/
theorem npaI_stability_of_lte_bound (Nx : ℕ) {h ΔT ε C : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) (J : ℕ+) (hC : 0 ≤ C)
    (hlte : ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖npaIFineOp Nx h ΔT ε (J : ℕ) u - npaICoarseOp Nx h ΔT ε u‖ ≤ C * ΔT ^ 2 * ‖u‖)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    ‖npaIIter Nx h ΔT ε (J : ℕ) u₀ (k + 1) (n + 1)‖ ≤
      ‖u₀‖ + C * ((n : ℝ) + 1) * ΔT ^ 2 *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖npaIIter Nx h ΔT ε (J : ℕ) u₀ k j‖) := by
  have hbound := NumericalAnalysis.Parareal.norm_pararealIter_le_of_growth
    (fun _ ↦ npaICoarseOp Nx h ΔT ε) (fun _ ↦ npaIFineOp Nx h ΔT ε (J : ℕ)) u₀
    (seqTraj (fun _ ↦ npaICoarseOp Nx h ΔT ε) u₀)
    (fun _ u ↦ npaIGrowth Nx hh hΔT hε u) (mul_nonneg hC (sq_nonneg ΔT)) (fun _ u ↦ hlte u) k n
  simp only [npaIIter_def]
  calc ‖pararealIter (fun _ ↦ npaICoarseOp Nx h ΔT ε) (fun _ ↦ npaIFineOp Nx h ΔT ε (J : ℕ))
        u₀ (seqTraj (fun _ ↦ npaICoarseOp Nx h ΔT ε) u₀) (k + 1) (n + 1)‖
      ≤ ‖u₀‖ + C * ΔT ^ 2 * ((n : ℝ) + 1) *
          Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
            (fun j ↦ ‖pararealIter (fun _ ↦ npaICoarseOp Nx h ΔT ε)
              (fun _ ↦ npaIFineOp Nx h ΔT ε (J : ℕ)) u₀
              (seqTraj (fun _ ↦ npaICoarseOp Nx h ΔT ε) u₀) k j‖) :=
        hbound
    _ = _ := by ring

/-- Unconditional fixed-`ΔT` stability bound for `NPA-II` with `npaIICoarseOp` (`1 ≤ J`). -/
theorem npaII_stability_repaired (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    ∃ γ ≥ 0, ∀ (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ),
      ‖npaIIIter Nx h ΔT ε J m u₀ (k + 1) (n + 1)‖ ≤
        ‖u₀‖ + γ * ((n : ℝ) + 1) *
          Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
            (fun j ↦ ‖npaIIIter Nx h ΔT ε J m u₀ k j‖) := by
  obtain ⟨γ, hγ_nn, hγ⟩ := npaIIFineOp_sub_npaIICoarseOp_norm_le Nx hh hΔT hε hJ m
  refine ⟨γ, hγ_nn, fun u₀ k n ↦ ?_⟩
  simp only [npaIIIter_def]
  exact NumericalAnalysis.Parareal.norm_pararealIter_le_of_growth
    (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) (fun _ ↦ npaIIFineOp Nx h ΔT ε J) u₀
    (seqTraj (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) u₀)
    (fun _ u ↦ npaIIGrowth Nx hh hΔT hε m u) hγ_nn (fun _ u ↦ hγ u) k n

/-- Unconditional fixed-`ΔT` stability bound for `NPA-II` with the literal coarse operator
(`1 ≤ J`). -/
theorem npaII_lit_stability_repaired (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    ∃ γ ≥ 0, ∀ (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ),
      ‖pararealIter (fun _ ↦ npaIICoarseOpLit Nx h ΔT m) (fun _ ↦ npaIIFineOp Nx h ΔT ε J)
          u₀ (seqTraj (fun _ ↦ npaIICoarseOpLit Nx h ΔT m) u₀) (k + 1) (n + 1)‖ ≤
        ‖u₀‖ + γ * ((n : ℝ) + 1) *
          Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
            (fun j ↦ ‖pararealIter (fun _ ↦ npaIICoarseOpLit Nx h ΔT m)
              (fun _ ↦ npaIIFineOp Nx h ΔT ε J) u₀
              (seqTraj (fun _ ↦ npaIICoarseOpLit Nx h ΔT m) u₀) k j‖) := by
  obtain ⟨γ, hγ_nn, hγ⟩ := npaIIFineOp_sub_npaIICoarseOpLit_norm_le Nx hh hΔT hε hJ m
  exact ⟨γ, hγ_nn, fun u₀ k n ↦ NumericalAnalysis.Parareal.norm_pararealIter_le_of_growth
    (fun _ ↦ npaIICoarseOpLit Nx h ΔT m) (fun _ ↦ npaIIFineOp Nx h ΔT ε J) u₀
    (seqTraj (fun _ ↦ npaIICoarseOpLit Nx h ΔT m) u₀)
    (fun _ u ↦ npaIIGrowthLit Nx hh hΔT m u) hγ_nn (fun _ u ↦ hγ u) k n⟩

/-- Uniform-in-`(ΔT, J)` first-order stability of `NPA-II` on bounded trajectories
(`‖U_j^k‖ ≤ R`). -/
theorem npaII_stability_order_one_of_bounded (Nx : ℕ) {h ε : ℝ} (hh : h ≠ 0) (hε : 0 < ε)
    (m : ℕ) (R : ℝ) :
    ∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ h ^ 2 / 8 → ∀ {J : ℕ}, 1 ≤ J →
      ∀ (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ),
        (∀ j ≤ n, ‖npaIIIter Nx h ΔT ε J m u₀ k j‖ ≤ R) →
        ‖npaIIIter Nx h ΔT ε J m u₀ (k + 1) (n + 1)‖ ≤
          ‖u₀‖ + C * ((n : ℝ) + 1) * ΔT *
            Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
              (fun j ↦ ‖npaIIIter Nx h ΔT ε J m u₀ k j‖) := by
  obtain ⟨C₀, hC0_nn, hC0⟩ := npaII_lte_order_one Nx hh hε m
  refine ⟨C₀ * (R ^ 2 + 1), by positivity, fun {ΔT} hΔT hΔT_le {J} hJ u₀ k n hbd ↦ ?_⟩
  simp only [npaIIIter_def] at hbd ⊢
  exact stability_order_one_of_bounded_aux hΔT.le hC0_nn
    (fun u ↦ npaIIGrowth Nx hh hΔT hε m u) (fun u ↦ hC0 hΔT hΔT_le hJ u) u₀ k n hbd

/-- Conditional quadratic stability for `NPA-II` when an `O(ΔT²)` defect bound holds
(`J : ℕ+`). -/
theorem npaII_stability_of_lte_bound (Nx : ℕ) {h ΔT ε C : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) (J : ℕ+) (m : ℕ) (hC : 0 ≤ C)
    (hlte : ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖npaIIFineOp Nx h ΔT ε (J : ℕ) u - npaIICoarseOp Nx h ΔT ε m u‖ ≤ C * ΔT ^ 2 * ‖u‖)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    ‖npaIIIter Nx h ΔT ε (J : ℕ) m u₀ (k + 1) (n + 1)‖ ≤
      ‖u₀‖ + C * ((n : ℝ) + 1) * ΔT ^ 2 *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖npaIIIter Nx h ΔT ε (J : ℕ) m u₀ k j‖) := by
  have hbound := NumericalAnalysis.Parareal.norm_pararealIter_le_of_growth
    (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) (fun _ ↦ npaIIFineOp Nx h ΔT ε (J : ℕ)) u₀
    (seqTraj (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) u₀)
    (fun _ u ↦ npaIIGrowth Nx hh hΔT hε m u) (mul_nonneg hC (sq_nonneg ΔT)) (fun _ u ↦ hlte u)
    k n
  simp only [npaIIIter_def]
  calc ‖pararealIter (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) (fun _ ↦ npaIIFineOp Nx h ΔT ε (J : ℕ))
        u₀ (seqTraj (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) u₀) (k + 1) (n + 1)‖
      ≤ ‖u₀‖ + C * ΔT ^ 2 * ((n : ℝ) + 1) *
          Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
            (fun j ↦ ‖pararealIter (fun _ ↦ npaIICoarseOp Nx h ΔT ε m)
              (fun _ ↦ npaIIFineOp Nx h ΔT ε (J : ℕ)) u₀
              (seqTraj (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) u₀) k j‖) :=
        hbound
    _ = _ := by ring

/-- Exact finite-step termination for `NPA-I`: `npaIError ... k n = 0` whenever `n ≤ k`. -/
theorem npaI_finite_step_convergence (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) {k n : ℕ} (hn : n ≤ k) :
    npaIError Nx h ΔT ε J u₀ k n = 0 := by
  rw [npaIError_def]
  exact NumericalAnalysis.Parareal.pararealError_eq_zero_of_le
    (fun _ ↦ npaICoarseOp Nx h ΔT ε) (fun _ ↦ npaIFineOp Nx h ΔT ε J) u₀ hn

/-- Exact finite-step termination for `NPA-II`: `npaIIError ... k n = 0` whenever `n ≤ k`. -/
theorem npaII_finite_step_convergence (Nx : ℕ) (h ΔT ε : ℝ) (J m : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) {k n : ℕ} (hn : n ≤ k) :
    npaIIError Nx h ΔT ε J m u₀ k n = 0 := by
  rw [npaIIError_def]
  exact NumericalAnalysis.Parareal.pararealError_eq_zero_of_le
    (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) (fun _ ↦ npaIIFineOp Nx h ΔT ε J) u₀ hn

/-- Unconditional Gander–Vandewalle convergence bound for `NPA-I` with `1 ≤ J`,
`β = ‖P_1‖ < 1`. -/
theorem npaI_convergence_repaired (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) {N : ℕ} (hN : 1 ≤ N) :
    ∃ α ≥ 0, ∀ (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k : ℕ),
      let β := ‖coarseAmplification Nx h ΔT ε 1‖
      Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖npaIError Nx h ΔT ε J u₀ (k + 1) j‖) ≤
        α ^ (k + 1) *
          min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
          Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
            (fun j ↦ ‖npaIError Nx h ΔT ε J u₀ 0 j‖) := by
  obtain ⟨K_F, hKF_nn, hKF⟩ := nonlinApprox1FineOp_lipschitz Nx hh hΔT hε hJ
  refine ⟨K_F + ‖coarseAmplification Nx h ΔT ε 1‖, add_nonneg hKF_nn (norm_nonneg _), fun u₀ k ↦ ?_⟩
  simp only [npaIError_def]
  exact convergence_repaired_aux hKF_nn (norm_nonneg _)
    (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1)
    (fun u v ↦ npaILipschitz Nx h ΔT ε u v)
    (fun u v ↦ by simp only [npaIFineOp_def]; exact hKF u v) hN u₀ k

/-- Conditional `O(ΔT²)` Gander–Vandewalle contraction for `NPA-I` under a quadratic defect
Lipschitz assumption (`J : ℕ+`). -/
theorem npaI_convergence_of_lte_bound (Nx : ℕ) {h ΔT ε C₁ : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) (J : ℕ+) {N : ℕ} (hN : 1 ≤ N) (hC1 : 0 ≤ C₁)
    (hlte : ∀ u v : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖(npaIFineOp Nx h ΔT ε (J : ℕ) u - npaICoarseOp Nx h ΔT ε u) -
        (npaIFineOp Nx h ΔT ε (J : ℕ) v - npaICoarseOp Nx h ΔT ε v)‖ ≤ C₁ * ΔT ^ 2 * ‖u - v‖)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k : ℕ) :
    let β := ‖coarseAmplification Nx h ΔT ε 1‖
    Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
        (fun j ↦ ‖npaIError Nx h ΔT ε (J : ℕ) u₀ (k + 1) j‖) ≤
      (C₁ * ΔT ^ 2) ^ (k + 1) *
        min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
        Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖npaIError Nx h ΔT ε (J : ℕ) u₀ 0 j‖) := by
  simp only [npaIError_def]
  exact NumericalAnalysis.Parareal.pararealError_sup_le
    (fun _ ↦ npaICoarseOp Nx h ΔT ε) (fun _ ↦ npaIFineOp Nx h ΔT ε (J : ℕ)) u₀ hN
    (mul_nonneg hC1 (sq_nonneg ΔT)) (norm_nonneg _)
    (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1)
    (fun _ _ u v ↦ npaILipschitz Nx h ΔT ε u v) (fun _ _ u v ↦ hlte u v) k

/-- Unconditional Gander–Vandewalle contraction bound for `NPA-II` (`1 ≤ J`, `1 ≤ m`,
`β = ‖P_3‖ < 1`). -/
theorem npaII_convergence_repaired (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    ∃ α ≥ 0, ∀ (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k : ℕ),
      let β := ‖coarseAmplification Nx h ΔT ε 3‖
      Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖npaIIError Nx h ΔT ε J m u₀ (k + 1) j‖) ≤
        α ^ (k + 1) *
          min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
          Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
            (fun j ↦ ‖npaIIError Nx h ΔT ε J m u₀ 0 j‖) := by
  obtain ⟨K_F, hKF_nn, hKF⟩ := nonlinApprox1FineOp_lipschitz Nx hh hΔT hε hJ
  refine ⟨K_F + ‖coarseAmplification Nx h ΔT ε 3‖, add_nonneg hKF_nn (norm_nonneg _), fun u₀ k ↦ ?_⟩
  simp only [npaIIError_def]
  exact convergence_repaired_aux hKF_nn (norm_nonneg _)
    (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 3)
    (fun u v ↦ npaIILipschitz Nx hh hΔT hε hm u v)
    (fun u v ↦ by simp only [npaIIFineOp_def]; exact hKF u v) hN u₀ k

/-- Conditional `O(ΔT²)` Gander–Vandewalle contraction for `NPA-II` under a quadratic defect
Lipschitz assumption (`J : ℕ+`, `1 ≤ m`, `β = ‖P_3‖`). -/
theorem npaII_convergence_of_lte_bound (Nx : ℕ) {h ΔT ε C₂ : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) (J : ℕ+) {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) (hC2 : 0 ≤ C₂)
    (hlte : ∀ u v : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖(npaIIFineOp Nx h ΔT ε (J : ℕ) u - npaIICoarseOp Nx h ΔT ε m u) -
        (npaIIFineOp Nx h ΔT ε (J : ℕ) v - npaIICoarseOp Nx h ΔT ε m v)‖ ≤ C₂ * ΔT ^ 2 * ‖u - v‖)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k : ℕ) :
    let β := ‖coarseAmplification Nx h ΔT ε 3‖
    Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
        (fun j ↦ ‖npaIIError Nx h ΔT ε (J : ℕ) m u₀ (k + 1) j‖) ≤
      (C₂ * ΔT ^ 2) ^ (k + 1) *
        min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
        Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖npaIIError Nx h ΔT ε (J : ℕ) m u₀ 0 j‖) := by
  simp only [npaIIError_def]
  exact NumericalAnalysis.Parareal.pararealError_sup_le
    (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) (fun _ ↦ npaIIFineOp Nx h ΔT ε (J : ℕ)) u₀ hN
    (mul_nonneg hC2 (sq_nonneg ΔT)) (norm_nonneg _)
    (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 3)
    (fun _ _ u v ↦ npaIILipschitz Nx hh hΔT hε hm u v) (fun _ _ u v ↦ hlte u v) k

end StabilityAndConvergence

/-! ### 3. Remark Item 4: Binomial Product Formula and Finite-Step Vanishing -/

section RemarkFour

private lemma cast_descFactorial_eq_prod (m r : ℕ) :
    ((Nat.descFactorial m r : ℕ) : ℝ) = ∏ j ∈ Finset.range r, ((m : ℝ) - (j : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hmr : r ≤ m
    · rw [Nat.cast_sub hmr, mul_comm]
    · have hlt : m < r := Nat.lt_of_not_ge hmr
      have hz : Nat.descFactorial m r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      rw [hz] at ih
      simp [← ih]

/-- Corrected binomial falling-factorial product formula for `\binom{N - 1}{k + 1}` when
`1 ≤ N`: `((N - 1).choose (k + 1) : ℝ) = ((k + 1)! : ℝ)⁻¹ * ∏ j < k + 1, (N - 1 - j)`. -/
theorem choose_pred_eq_prod {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ((Nat.choose (N - 1) (k + 1) : ℕ) : ℝ) =
      ((Nat.factorial (k + 1) : ℕ) : ℝ)⁻¹ *
        ∏ j ∈ Finset.range (k + 1), ((N : ℝ) - 1 - (j : ℝ)) := by
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (N - 1) (k + 1)
  have hdesc_real : ((Nat.descFactorial (N - 1) (k + 1) : ℕ) : ℝ) =
      ((Nat.factorial (k + 1) : ℕ) : ℝ) * ((Nat.choose (N - 1) (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hdesc
  have hfac_pos : (0 : ℝ) < ((Nat.factorial (k + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  have hprod := cast_descFactorial_eq_prod (N - 1) (k + 1)
  rw [hcast] at hprod
  rw [← hprod, hdesc_real, inv_mul_cancel_left₀ hfac_pos.ne']

/-- Finite-step vanishing of `\binom{N - 1}{k + 1}` whenever `1 ≤ N` and `N ≤ k + 1` (so the
Gander–Vandewalle error estimate already vanishes at sweep `k + 1 = N`, i.e., `N` iterations). -/
theorem choose_pred_eq_zero_of_le {N k : ℕ} (hN : 1 ≤ N) (hk : N ≤ k + 1) :
    Nat.choose (N - 1) (k + 1) = 0 :=
  Nat.choose_eq_zero_of_lt ((Nat.sub_lt hN Nat.one_pos).trans_le hk)

end RemarkFour

end Papers.arxiv_2304_14074
