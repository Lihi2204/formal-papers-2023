module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, "An Accelerated Lyapunov
   Function for Polyak's Heavy-Ball on Convex Quadratics", arXiv:2301.05799 (v1),
   https://arxiv.org/abs/2301.05799. Original paper copyright (c) 2023 Antonio Orvieto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2301_05799.QuadraticsAndAlgorithms

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Discrete-Time Lyapunov Invariants, Störmer–Verlet Modified Energy, and `HB2` Acceleration

Formalization of Section 2.2 (*Discrete-time invariants*) of Antonio Orvieto, *An Accelerated
Lyapunov Function for Polyak's Heavy-Ball on Convex Quadratics* (`arXiv:2301.05799v1`) inside
`Papers.arxiv_2301_05799`, using canonical `Dynamics.IsDiscreteLyapunovStable` and
`Matrix.IsHermitian.maxEigenvalue` carriers under standard Lean axioms.

## Main declarations

* **Discrete-time Lyapunov stability and Stein equations**:
  `transpose_mul_mul_sub_eq_neg_iff_steinLinearMap`,
  `dotProduct_mulVec_sub_of_transpose_mul_mul_sub_eq_neg`,
  `discreteLyapunovStep` (`_def`, `_apply`, `_iterate`),
  `isDiscreteLyapunovStable_iff_exists_pow_mulVec_norm_le`,
  `isDiscreteLyapunovStable_of_posDef_posSemidef_lyapunovEq`,
  `isDiscreteLyapunovStable_of_isSchurStable`,
  `isSchurStable_iff_forall_posDef_existsUnique_lyapunovEq`,
  `isSchurStable_iff_exists_posDef_lyapunovEq`,
  `not_isDiscreteLyapunovStable_two_smul_one_fin_two`,
  `not_isSchurStable_two_smul_one_fin_two`,
  `exists_isSymm_lyapunovEq_two_smul_one_fin_two`,
  `isDiscreteLyapunovStable_one_fin_two`, `not_exists_lyapunovEq_one_fin_two`.
* **Störmer–Verlet discretization and modified Hamiltonian**:
  `stormerVerletBlockMatrix` (`_def`, `_apply₁₁`, `_apply₁₂`, `_apply₂₁`, `_apply₂₂`),
  `stormerVerletEnergyMatrix` (`_def`, `_apply₁₁`, `_apply₁₂`, `_apply₂₁`, `_apply₂₂`),
  `isSymm_stormerVerletEnergyMatrix`, `stormerVerletBlockMatrix_lyapunov_eq_zero`,
  `posSemidef_stormerVerletEnergyMatrix_iff`, `hb2_stormerVerlet_recurrence`,
  `not_hb2_plus_prev_recurrence_fin_two`,
  `stormerVerlet_phase_step_iff`, `stormerVerletModifiedEnergyVec` (`_def`, `_apply`),
  `stormerVerletModifiedEnergyVec_eq_dotProduct_energyMatrix`,
  `stormerVerletModifiedEnergyVec_step_eq`, `stormerVerletModifiedEnergyVec_conserved`,
  `stormerVerletModifiedEnergyVec_tendsto_zero`,
  `stormerVerlet_continuousEnergy_not_conserved_fin_one`.
* **`HB2` Lyapunov function and `O(1/k^2)` quadratic acceleration**:
  `hb2Lyapunov` (`_def`, `_apply`, `hb2Lyapunov_eq_of_ne_zero`),
  `hb2Lyapunov_quadObj_eq_mul_stormerVerletModifiedEnergyVec`,
  `hb2Lyapunov_quadObj_eq_complete_square`, `hb2Lyapunov_quadObj_nonneg`,
  `hb2Lyapunov_quadObj_nonneg_of_mul_maxEigenvalue_le`,
  `hb2Lyapunov_quadObj_step_sub_eq_zero`, `hb2Lyapunov_quadObj_conserved`,
  `quadObj_sub_fStar_le_of_isHB2Traj`, `quadObj_sub_fStar_le_of_isHB2Traj_half_step`,
  `exists_printed_hb2Lyapunov_neg_and_not_conserved_fin_two`,
  `exists_hb2_half_step_rate_witness_fin_two`.

## Source correspondence and formalization notes

From `main.tex`, Section 2.2
(`\label{sec:quadratic_invariants_disc}`, `lines 221–320`):

* `\label{eq:stormer-verlet}` & `\label{fig:verlet}` (`lines 224–246`):
  `hb2_stormerVerlet_recurrence`, `not_hb2_plus_prev_recurrence_fin_two` (witnessing that the
  intermediate display at `line 231` has a sign slip `+(k - 1) q_{k-1}` whereas
  `\label{eq:stormer-verlet}` at `line 234` has the true `-(k - 1) q_{k-1}` recurrence),
  `stormerVerlet_continuousEnergy_not_conserved_fin_one`.
* `\label{eq:lyapunov_eq_discrete}` (`lines 249–256`): Stein equivalence for Schur stability and
  positive-definite sufficiency for marginal stability; counterexamples on `Fin 2` (`F = 2 • 1` and
  `F = 1`) showing `P.PosDef` cannot be omitted and solvability does not characterize marginal
  Lyapunov stability.
* `\label{eq:invariant_stormer}` & `\label{eq:B_matrix}` (`lines 257–285`):
  `stormerVerletBlockMatrix`, `stormerVerletEnergyMatrix`,
  `stormerVerletBlockMatrix_lyapunov_eq_zero`, `posSemidef_stormerVerletEnergyMatrix_iff`,
  `stormerVerlet_phase_step_iff`, `stormerVerletModifiedEnergyVec`,
  `stormerVerletModifiedEnergyVec_conserved`, `stormerVerletModifiedEnergyVec_tendsto_zero`.
* `\label{eq:lyapunov_HB_first}` & `\label{prop:proof_quadratic_bach}` (`lines 286–319`):
  `hb2Lyapunov`, `hb2Lyapunov_quadObj_nonneg`, `hb2Lyapunov_quadObj_nonneg_of_mul_maxEigenvalue_le`,
  `hb2Lyapunov_quadObj_step_sub_eq_zero`, `hb2Lyapunov_quadObj_conserved`,
  `quadObj_sub_fStar_le_of_isHB2Traj`, `quadObj_sub_fStar_le_of_isHB2Traj_half_step`,
  `exists_hb2_half_step_rate_witness_fin_two`. Line 302 omits the factor `h` on the cross-term and
  leaves `q_k` unshifted inside `t_{k-1} p_k + q_k`; both discrepancies are witnessed on `Fin 2`
  with `p_0 = 0` in `exists_printed_hb2Lyapunov_neg_and_not_conserved_fin_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_05799

open Filter Matrix
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Discrete-time Lyapunov stability and Stein equations -/

section DiscreteLyapunovStability

variable {n : Type*} [Fintype n]

/-- Equivalence between `Fᵀ * P * F - P = -Q` and `steinLinearMap F P = Q`. -/
theorem transpose_mul_mul_sub_eq_neg_iff_steinLinearMap (F P Q : Matrix n n ℝ) :
    Fᵀ * P * F - P = -Q ↔ steinLinearMap F P = Q := by
  rw [steinLinearMap_apply]
  exact ⟨fun h ↦ by rw [show P - Fᵀ * P * F = -(Fᵀ * P * F - P) by abel, h, neg_neg],
    fun h ↦ by rw [show Fᵀ * P * F - P = -(P - Fᵀ * P * F) by abel, h]⟩

/-- One-step quadratic difference identity along `y (k + 1) = F *ᵥ y k`. -/
theorem dotProduct_mulVec_sub_of_transpose_mul_mul_sub_eq_neg {F P Q : Matrix n n ℝ}
    (hPQ : Fᵀ * P * F - P = -Q) {y : ℕ → n → ℝ} (hy : ∀ k : ℕ, y (k + 1) = F *ᵥ y k) (k : ℕ) :
    y (k + 1) ⬝ᵥ (P *ᵥ y (k + 1)) - y k ⬝ᵥ (P *ᵥ y k) = -(y k ⬝ᵥ (Q *ᵥ y k)) := by
  have hstein := (transpose_mul_mul_sub_eq_neg_iff_steinLinearMap F P Q).mp hPQ
  have hdiff := dotProduct_steinLinearMap_mulVec F P (y k)
  rw [hstein] at hdiff; rw [hy k]; linarith

/-- Linear discrete-time state-transition map `y ↦ F *ᵥ y` on `n → ℝ`. -/
def discreteLyapunovStep (F : Matrix n n ℝ) : (n → ℝ) → (n → ℝ) := fun y ↦ F *ᵥ y

/-- Definitional formula for `discreteLyapunovStep`. -/
theorem discreteLyapunovStep_def (F : Matrix n n ℝ) :
    discreteLyapunovStep F = fun y ↦ F *ᵥ y := by unfold discreteLyapunovStep; rfl

/-- Evaluation formula for `discreteLyapunovStep`. -/
@[simp, grind =] theorem discreteLyapunovStep_apply (F : Matrix n n ℝ) (y : n → ℝ) :
    discreteLyapunovStep F y = F *ᵥ y := by unfold discreteLyapunovStep; rfl

/-- `k`-fold iteration of `discreteLyapunovStep F` equals multiplication by `F ^ k`. -/
theorem discreteLyapunovStep_iterate [DecidableEq n] (F : Matrix n n ℝ) (k : ℕ) (y : n → ℝ) :
    (discreteLyapunovStep F)^[k] y = (F ^ k) *ᵥ y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, discreteLyapunovStep_apply, ih, pow_succ, mulVec_mulVec]

private lemma pi_norm_le_lpTwo (x : n → ℝ) : ‖x‖ ≤ ‖WithLp.toLp 2 x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ PiLp.norm_apply_le (WithLp.toLp 2 x) i

private lemma lpTwo_norm_le_sqrt_card (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt (Fintype.card n + 1) * ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ ((Fintype.card n : ℝ) + 1) * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : n, ‖x i‖ ^ 2 ≤ ∑ _i : n, ‖x‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum; linarith [sq_nonneg ‖x‖]
  exact le_of_sq_le_sq (hsq.trans_eq (by rw [mul_pow,
    Real.sq_sqrt (by positivity)])) (by positivity)

/-- Discrete-time Lyapunov stability at `0` is equivalent to uniform matrix-power operator norm
boundedness `‖(F ^ k) *ᵥ x‖ ≤ C * ‖x‖`. -/
theorem isDiscreteLyapunovStable_iff_exists_pow_mulVec_norm_le [DecidableEq n]
    {F : Matrix n n ℝ} :
    Dynamics.IsDiscreteLyapunovStable (discreteLyapunovStep F) 0 ↔
      ∃ C > 0, ∀ (k : ℕ) (x : n → ℝ), ‖(F ^ k) *ᵥ x‖ ≤ C * ‖x‖ := by
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm]
  refine ⟨fun hF ↦ ?_, fun ⟨C, hC, hbound⟩ ↦ ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := hF 1 zero_lt_one
    refine ⟨2 / δ, by positivity, fun k x ↦ ?_⟩
    by_cases hx : ‖x‖ = 0
    · simp [norm_eq_zero.mp hx]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      let c : ℝ := δ / (2 * ‖x‖)
      have hc_pos : 0 < c := by positivity
      have hcx_norm : ‖c • x - 0‖ < δ := by
        rw [sub_zero, norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hcalc : c * ‖x‖ = δ / 2 := by dsimp only [c]; field_simp [hx_pos.ne']
        linarith
      have hstep := hstab (c • x) hcx_norm k
      rw [sub_zero, discreteLyapunovStep_iterate, mulVec_smul, norm_smul,
        Real.norm_of_nonneg hc_pos.le] at hstep
      have hone_div : 1 / c = 2 / δ * ‖x‖ := by dsimp only [c]; field_simp [hδ.ne', hx_pos.ne']
      exact (((lt_div_iff₀' hc_pos).mpr hstep).trans_eq hone_div).le
  · refine fun ε hε ↦ ⟨ε / C, div_pos hε hC, fun y₀ hy₀ k ↦ ?_⟩
    rw [sub_zero] at hy₀ ⊢; rw [discreteLyapunovStep_iterate]
    simpa [mul_div_cancel₀ ε hC.ne'] using (hbound k y₀).trans_lt (mul_lt_mul_of_pos_left hy₀ hC)

/-- **Sufficiency for discrete-time marginal Lyapunov stability**: if `P.PosDef`, `Q.PosSemidef`,
and `Fᵀ * P * F - P = -Q`, then `discreteLyapunovStep F` is discrete-time Lyapunov stable at `0`. -/
theorem isDiscreteLyapunovStable_of_posDef_posSemidef_lyapunovEq {F P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef) (hPQ : Fᵀ * P * F - P = -Q) :
    Dynamics.IsDiscreteLyapunovStable (discreteLyapunovStep F) 0 := by
  classical
  obtain ⟨α, β, hα_pos, hβ_pos, hP_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
  have hα : ∀ x : n → ℝ, α * ‖WithLp.toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := fun x ↦ by
    simpa [Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 x)).1
  have hβ : ∀ x : n → ℝ, x ⬝ᵥ (P *ᵥ x) ≤ β * ‖WithLp.toLp 2 x‖ ^ 2 := fun x ↦ by
    simpa [Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 x)).2
  have hstein := (transpose_mul_mul_sub_eq_neg_iff_steinLinearMap F P Q).mp hPQ
  have hdecr : ∀ (k : ℕ) (x : n → ℝ), ((F ^ k) *ᵥ x) ⬝ᵥ (P *ᵥ ((F ^ k) *ᵥ x)) ≤ x ⬝ᵥ (P *ᵥ x) := by
    intro k x
    have htele := sum_dotProduct_steinLinearMap_pow_mulVec F P x k
    rw [hstein] at htele
    have hsum : 0 ≤ ∑ j ∈ Finset.range k, ((F ^ j) *ᵥ x) ⬝ᵥ (Q *ᵥ ((F ^ j) *ᵥ x)) :=
      Finset.sum_nonneg fun j _ ↦ by simpa using hQ.dotProduct_mulVec_nonneg ((F ^ j) *ᵥ x)
    linarith
  let C : ℝ := Real.sqrt (β * (Fintype.card n + 1) / α)
  refine isDiscreteLyapunovStable_iff_exists_pow_mulVec_norm_le.mpr
    ⟨C, Real.sqrt_pos.mpr (by positivity), fun k x ↦ ?_⟩
  have hchain := (hα ((F ^ k) *ᵥ x)).trans ((hdecr k x).trans (hβ x))
  have hlp_bds : ‖WithLp.toLp 2 x‖ ^ 2 ≤ ((Fintype.card n : ℝ) + 1) * ‖x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (lpTwo_norm_le_sqrt_card x) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by positivity)])
  have hdiv : ‖(F ^ k) *ᵥ x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    calc ‖(F ^ k) *ᵥ x‖ ^ 2 ≤ ‖WithLp.toLp 2 ((F ^ k) *ᵥ x)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (pi_norm_le_lpTwo _) 2
      _ ≤ (β * ‖WithLp.toLp 2 x‖ ^ 2) / α := (le_div_iff₀' hα_pos).mpr hchain
      _ ≤ (β * (((Fintype.card n : ℝ) + 1) * ‖x‖ ^ 2)) / α :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlp_bds hβ_pos.le) hα_pos.le
      _ = (C * ‖x‖) ^ 2 := by dsimp only [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact le_of_sq_le_sq hdiv (by positivity)

/-- Every Schur-stable matrix induces a discrete-time Lyapunov stable step map at `0`. -/
theorem isDiscreteLyapunovStable_of_isSchurStable [DecidableEq n] {F : Matrix n n ℝ}
    (hF : F.IsSchurStable) :
    Dynamics.IsDiscreteLyapunovStable (discreteLyapunovStep F) 0 := by
  obtain ⟨M, hM, γ, hγ, hbound⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hF
  refine isDiscreteLyapunovStable_iff_exists_pow_mulVec_norm_le.mpr
    ⟨M * Real.sqrt (Fintype.card n + 1), by positivity, fun k x ↦ ?_⟩
  have hpow_le : γ ^ k ≤ 1 := pow_le_one₀ hγ.1.le hγ.2.le
  calc ‖(F ^ k) *ᵥ x‖ ≤ ‖WithLp.toLp 2 ((F ^ k) *ᵥ x)‖ := pi_norm_le_lpTwo _
    _ ≤ M * γ ^ k * ‖WithLp.toLp 2 x‖ := hbound k x
    _ ≤ M * 1 * (Real.sqrt (Fintype.card n + 1) * ‖x‖) := by gcongr; exact lpTwo_norm_le_sqrt_card x
    _ = M * Real.sqrt (Fintype.card n + 1) * ‖x‖ := by ring

/-- **Stein's discrete Lyapunov theorem (universal positive-definite form)**: `F` is Schur
stable iff for every positive definite `Q`, there exists a unique positive definite `P` solving
`Fᵀ * P * F - P = -Q`. -/
theorem isSchurStable_iff_forall_posDef_existsUnique_lyapunovEq [DecidableEq n]
    {F : Matrix n n ℝ} :
    F.IsSchurStable ↔
      ∀ Q : Matrix n n ℝ, Q.PosDef → ∃! P : Matrix n n ℝ, P.PosDef ∧ Fᵀ * P * F - P = -Q := by
  rw [isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap]
  refine forall_congr' fun Q ↦ imp_congr_right fun _ ↦ existsUnique_congr fun P ↦ ?_
  rw [transpose_mul_mul_sub_eq_neg_iff_steinLinearMap, and_comm]

/-- **Stein's discrete Lyapunov theorem (existential positive-definite form)**: `F` is Schur
stable iff there exist positive definite `P, Q` solving `Fᵀ * P * F - P = -Q`. -/
theorem isSchurStable_iff_exists_posDef_lyapunovEq [DecidableEq n] {F : Matrix n n ℝ} :
    F.IsSchurStable ↔ ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ Fᵀ * P * F - P = -Q := by
  rw [isSchurStable_iff_exists_posDef_steinLinearMap]
  refine exists_congr fun P ↦ exists_congr fun Q ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [transpose_mul_mul_sub_eq_neg_iff_steinLinearMap]

/-- On `Fin 2`, `F = (2 : ℝ) • 1` is not discrete-time Lyapunov stable at `0`. -/
theorem not_isDiscreteLyapunovStable_two_smul_one_fin_two :
    ¬ Dynamics.IsDiscreteLyapunovStable
        (discreteLyapunovStep ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 := by
  have hstep : discreteLyapunovStep ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x := by funext x; simp [discreteLyapunovStep_apply, smul_mulVec]
  rw [hstep]; exact Dynamics.not_isDiscreteLyapunovStable_two_smul_finTwo

/-- On `Fin 2`, `F = (2 : ℝ) • 1` is not Schur stable. -/
theorem not_isSchurStable_two_smul_one_fin_two :
    ¬ ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSchurStable :=
  fun h ↦ not_isDiscreteLyapunovStable_two_smul_one_fin_two
    (isDiscreteLyapunovStable_of_isSchurStable h)

/-- Counterexample to omitting `P.PosDef` in `Fᵀ * P * F - P = -Q` on `Fin 2` with `F = 2 • 1`. -/
theorem exists_isSymm_lyapunovEq_two_smul_one_fin_two (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q.PosSemidef) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.IsSymm ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * P *
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - P = -Q := by
  refine ⟨-(1 / 3 : ℝ) • Q, ?_, ?_⟩
  · simpa [neg_smul] using ((isHermitian_iff_isSymm.mp hQ.isHermitian).smul (1 / 3 : ℝ)).neg
  · ext i j
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- On `Fin 2`, the identity matrix `1` is marginally discrete-time Lyapunov stable at `0`. -/
theorem isDiscreteLyapunovStable_one_fin_two :
    Dynamics.IsDiscreteLyapunovStable
      (discreteLyapunovStep (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 :=
  isDiscreteLyapunovStable_iff_exists_pow_mulVec_norm_le.mpr ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- With `F = 1` on `Fin 2`, no matrix `P` satisfies `1ᵀ * P * 1 - P = -1`. -/
theorem not_exists_lyapunovEq_one_fin_two :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * P * (1 : Matrix (Fin 2) (Fin 2) ℝ) - P =
          -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rintro ⟨P, hP⟩
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at hP
  simpa using congrFun (congrFun hP 0) 0

end DiscreteLyapunovStability

/-! ### 2. Störmer–Verlet block propagation and modified energy -/

section StormerVerletDefs

variable {ι : Type*} [DecidableEq ι]

/-- Phase-space Störmer–Verlet propagation block matrix `[1 - h ^ 2 • A, h • 1; -h • A, 1]`. -/
def stormerVerletBlockMatrix (A : Matrix ι ι ℝ) (h : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (1 - h ^ 2 • A) (h • 1) (-h • A) 1

theorem stormerVerletBlockMatrix_def (A : Matrix ι ι ℝ) (h : ℝ) :
    stormerVerletBlockMatrix A h = Matrix.fromBlocks (1 - h ^ 2 • A) (h • 1) (-h • A) 1 := by
  unfold stormerVerletBlockMatrix; rfl

@[simp, grind =] theorem stormerVerletBlockMatrix_apply₁₁ (A : Matrix ι ι ℝ) (h : ℝ) (i j : ι) :
    stormerVerletBlockMatrix A h (Sum.inl i) (Sum.inl j) = (1 - h ^ 2 • A) i j := by
  unfold stormerVerletBlockMatrix; rfl

@[simp, grind =] theorem stormerVerletBlockMatrix_apply₁₂ (A : Matrix ι ι ℝ) (h : ℝ) (i j : ι) :
    stormerVerletBlockMatrix A h (Sum.inl i) (Sum.inr j) = (h • (1 : Matrix ι ι ℝ)) i j := by
  unfold stormerVerletBlockMatrix; rfl

@[simp, grind =] theorem stormerVerletBlockMatrix_apply₂₁ (A : Matrix ι ι ℝ) (h : ℝ) (i j : ι) :
    stormerVerletBlockMatrix A h (Sum.inr i) (Sum.inl j) = (-h • A) i j := by
  unfold stormerVerletBlockMatrix; rfl

@[simp, grind =] theorem stormerVerletBlockMatrix_apply₂₂ (A : Matrix ι ι ℝ) (h : ℝ) (i j : ι) :
    stormerVerletBlockMatrix A h (Sum.inr i) (Sum.inr j) = (1 : Matrix ι ι ℝ) i j := by
  unfold stormerVerletBlockMatrix; rfl

/-- Modified energy block matrix `[A, -(h / 2) • A; -(h / 2) • A, 1]`. -/
def stormerVerletEnergyMatrix (A : Matrix ι ι ℝ) (h : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A (-(h / 2) • A) (-(h / 2) • A) 1

theorem stormerVerletEnergyMatrix_def (A : Matrix ι ι ℝ) (h : ℝ) :
    stormerVerletEnergyMatrix A h = Matrix.fromBlocks A (-(h / 2) • A) (-(h / 2) • A) 1 := by
  unfold stormerVerletEnergyMatrix; rfl

@[simp, grind =] theorem stormerVerletEnergyMatrix_apply₁₁ (A : Matrix ι ι ℝ) (h : ℝ) (i j : ι) :
    stormerVerletEnergyMatrix A h (Sum.inl i) (Sum.inl j) = A i j := by
  unfold stormerVerletEnergyMatrix; rfl

@[simp, grind =] theorem stormerVerletEnergyMatrix_apply₁₂ (A : Matrix ι ι ℝ) (h : ℝ) (i j : ι) :
    stormerVerletEnergyMatrix A h (Sum.inl i) (Sum.inr j) = (-(h / 2) • A) i j := by
  unfold stormerVerletEnergyMatrix; rfl

@[simp, grind =] theorem stormerVerletEnergyMatrix_apply₂₁ (A : Matrix ι ι ℝ) (h : ℝ) (i j : ι) :
    stormerVerletEnergyMatrix A h (Sum.inr i) (Sum.inl j) = (-(h / 2) • A) i j := by
  unfold stormerVerletEnergyMatrix; rfl

@[simp, grind =] theorem stormerVerletEnergyMatrix_apply₂₂ (A : Matrix ι ι ℝ) (h : ℝ) (i j : ι) :
    stormerVerletEnergyMatrix A h (Sum.inr i) (Sum.inr j) = (1 : Matrix ι ι ℝ) i j := by
  unfold stormerVerletEnergyMatrix; rfl

/-- Symmetry of `stormerVerletEnergyMatrix A h` when `A` is symmetric. -/
theorem isSymm_stormerVerletEnergyMatrix {A : Matrix ι ι ℝ} (hA : A.IsSymm) (h : ℝ) :
    (stormerVerletEnergyMatrix A h).IsSymm := by
  rw [IsSymm, stormerVerletEnergyMatrix_def, fromBlocks_transpose, transpose_smul,
    transpose_one, hA.eq]

end StormerVerletDefs

section StormerVerletDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact homogeneous discrete-time Lyapunov identity (`Q = 0`) for the Störmer–Verlet system. -/
theorem stormerVerletBlockMatrix_lyapunov_eq_zero {A : Matrix ι ι ℝ} (hA : A.IsSymm) (h : ℝ) :
    (stormerVerletBlockMatrix A h)ᵀ * stormerVerletEnergyMatrix A h *
        stormerVerletBlockMatrix A h - stormerVerletEnergyMatrix A h = 0 := by
  rw [stormerVerletBlockMatrix_def, stormerVerletEnergyMatrix_def, fromBlocks_transpose]
  have htr1 : ((1 : Matrix ι ι ℝ) - h ^ 2 • A)ᵀ = 1 - h ^ 2 • A := by
    rw [transpose_sub, transpose_one, transpose_smul, hA.eq]
  have htr2 : (-h • A)ᵀ = -h • A := by rw [transpose_smul, hA.eq]
  have htr3 : (h • (1 : Matrix ι ι ℝ))ᵀ = h • 1 := by rw [transpose_smul, transpose_one]
  rw [htr1, htr2, htr3, transpose_one, fromBlocks_multiply, fromBlocks_multiply, sub_eq_zero,
    fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [sub_mul, mul_sub, add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]; module

/-- Positive semidefiniteness of `stormerVerletEnergyMatrix A h` via Schur complement. -/
theorem posSemidef_stormerVerletEnergyMatrix_iff {A : Matrix ι ι ℝ} (hA : A.IsSymm) (h : ℝ) :
    (stormerVerletEnergyMatrix A h).PosSemidef ↔ (A - (h ^ 2 / 4) • A ^ 2).PosSemidef := by
  rw [stormerVerletEnergyMatrix_def]; exact posSemidef_fromBlocks_neg_half_smul_iff hA h

/-- **Störmer–Verlet reformulation of `HB2` on convex quadratics** for `u k = k • (q k - qStar)`. -/
theorem hb2_stormerVerlet_recurrence {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar h : ℝ) {q : ℤ → EuclideanSpace ℝ ι}
    (hq : IsHB2Traj (quadObj A qStar fStar) h q) (k : ℕ) :
    let u : ℤ → EuclideanSpace ℝ ι := fun n ↦ (n : ℝ) • (q n - qStar)
    u ((k : ℤ) + 1) - (2 : ℝ) • u (k : ℤ) + u ((k : ℤ) - 1) =
      -(h ^ 2) • A.toEuclideanLin (u (k : ℤ)) := by
  intro u
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hstep := (isHB2Traj_iff.mp hq) k
  rw [gradient_quadObj hA qStar fStar (q (k : ℤ))] at hstep
  set d₀ : EuclideanSpace ℝ ι := q (k : ℤ) - qStar
  set d₁ : EuclideanSpace ℝ ι := q ((k : ℤ) - 1) - qStar
  have hdiff_step : q ((k : ℤ) + 1) - qStar =
      d₀ + (((k : ℝ) - 1) / ((k : ℝ) + 1)) • (d₀ - d₁) -
        (h ^ 2 * ((k : ℝ) / ((k : ℝ) + 1))) • A.toEuclideanLin d₀ := by
    rw [hstep, show q (k : ℤ) - q ((k : ℤ) - 1) = d₀ - d₁ by dsimp only [d₀, d₁]; abel]
    dsimp only [d₀]; abel
  have hsmul_step : ((k : ℝ) + 1) • (q ((k : ℤ) + 1) - qStar) =
      ((k : ℝ) + 1) • d₀ + ((k : ℝ) - 1) • (d₀ - d₁) -
        (h ^ 2 * (k : ℝ)) • A.toEuclideanLin d₀ := by
    rw [hdiff_step, smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hk_ne,
      show ((k : ℝ) + 1) * (h ^ 2 * ((k : ℝ) / ((k : ℝ) + 1))) = h ^ 2 * (k : ℝ) by
        field_simp [hk_ne]]
  have hu_s : u ((k : ℤ) + 1) = ((k : ℝ) + 1) • (q ((k : ℤ) + 1) - qStar) := by
    dsimp only [u]; push_cast; rfl
  have hu_c : u (k : ℤ) = (k : ℝ) • d₀ := by dsimp only [u, d₀]; push_cast; rfl
  have hu_p : u ((k : ℤ) - 1) = ((k : ℝ) - 1) • d₁ := by dsimp only [u, d₁]; push_cast; rfl
  rw [hu_s, hu_c, hu_p, hsmul_step, map_smul]; module

/-- **Equivalence between the Störmer–Verlet three-term recurrence and the first-order phase-space
block step** (`h ≠ 0`, `v = velocitySeq h u`). -/
theorem stormerVerlet_phase_step_iff (A : Matrix ι ι ℝ) {h : ℝ} (hh : h ≠ 0)
    (u : ℤ → EuclideanSpace ℝ ι) (k : ℤ) :
    let v : ℤ → EuclideanSpace ℝ ι := velocitySeq h u
    (u (k + 1) - (2 : ℝ) • u k + u (k - 1) = -(h ^ 2) • A.toEuclideanLin (u k)) ↔
      Sum.elim (u (k + 1)).ofLp (v (k + 1)).ofLp =
        stormerVerletBlockMatrix A h *ᵥ Sum.elim (u k).ofLp (v k).ofLp := by
  intro v
  have hv_curr : h • v k = u k - u (k - 1) := smul_velocitySeq_eq hh u k
  have hv_next_def : v (k + 1) = (1 / h) • (u (k + 1) - u k) := by
    dsimp only [v]; rw [velocitySeq_apply, add_sub_cancel_right]
  have hblock_rhs : stormerVerletBlockMatrix A h *ᵥ Sum.elim (u k).ofLp (v k).ofLp =
      Sum.elim ((u k - h ^ 2 • A.toEuclideanLin (u k) + h • v k).ofLp)
        ((-h • A.toEuclideanLin (u k) + v k).ofLp) := by
    rw [stormerVerletBlockMatrix_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]; rfl
  have hsum_eq_iff : ∀ a₁ a₂ b₁ b₂ : ι → ℝ,
      Sum.elim a₁ b₁ = Sum.elim a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := fun a₁ a₂ b₁ b₂ ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩,
      fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have hofLp_eq : ∀ x y : EuclideanSpace ℝ ι, x.ofLp = y.ofLp ↔ x = y := fun x y ↦
    ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ congrArg WithLp.ofLp h⟩
  have hu_rhs_eq : u k - h ^ 2 • A.toEuclideanLin (u k) + h • v k =
      (2 : ℝ) • u k - u (k - 1) - h ^ 2 • A.toEuclideanLin (u k) := by rw [hv_curr]; module
  rw [hblock_rhs, hsum_eq_iff, hofLp_eq, hofLp_eq, hu_rhs_eq]
  refine ⟨fun hrec ↦ ?_, fun ⟨hu1, _⟩ ↦ by rw [hu1]; module⟩
  have hu1 : u (k + 1) = (2 : ℝ) • u k - u (k - 1) - h ^ 2 • A.toEuclideanLin (u k) := by
    rw [← sub_eq_zero] at hrec ⊢; linear_combination (norm := module) hrec
  refine ⟨hu1, ?_⟩
  have hdiff_u : u (k + 1) - u k = h • v k - h ^ 2 • A.toEuclideanLin (u k) := by
    rw [hu1, hv_curr]; module
  rw [hv_next_def, hdiff_u, smul_sub, smul_smul, smul_smul, one_div_mul_cancel hh,
    show 1 / h * h ^ 2 = h by field_simp [hh]]; module

/-- Modified Störmer–Verlet Hamiltonian `V(u, v) = ⟪u, A u⟫ + ‖v‖ ^ 2 - h * ⟪v, A u⟫`. -/
def stormerVerletModifiedEnergyVec (A : Matrix ι ι ℝ) (h : ℝ) (u v : EuclideanSpace ℝ ι) : ℝ :=
  ⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2 - h * ⟪v, A.toEuclideanLin u⟫_ℝ

theorem stormerVerletModifiedEnergyVec_def (A : Matrix ι ι ℝ) (h : ℝ)
    (u v : EuclideanSpace ℝ ι) :
    stormerVerletModifiedEnergyVec A h u v =
      ⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2 - h * ⟪v, A.toEuclideanLin u⟫_ℝ := by
  unfold stormerVerletModifiedEnergyVec; rfl

@[simp, grind =] theorem stormerVerletModifiedEnergyVec_apply (A : Matrix ι ι ℝ) (h : ℝ)
    (u v : EuclideanSpace ℝ ι) :
    stormerVerletModifiedEnergyVec A h u v =
      ⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2 - h * ⟪v, A.toEuclideanLin u⟫_ℝ := by
  unfold stormerVerletModifiedEnergyVec; rfl

/-- Quadratic-form identity relating `stormerVerletModifiedEnergyVec` and
`stormerVerletEnergyMatrix`. -/
theorem stormerVerletModifiedEnergyVec_eq_dotProduct_energyMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (h : ℝ) (u v : EuclideanSpace ℝ ι) :
    stormerVerletModifiedEnergyVec A h u v =
      Sum.elim u.ofLp v.ofLp ⬝ᵥ
        (stormerVerletEnergyMatrix A h *ᵥ Sum.elim u.ofLp v.ofLp) := by
  rw [stormerVerletModifiedEnergyVec_def, stormerVerletEnergyMatrix_def,
    Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have huAu : ⟪u, A.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  have hvAu : ⟪v, A.toEuclideanLin u⟫_ℝ = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  have huAv : u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  have hv_sq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq v
  rw [huAu, hvAu, huAv, hv_sq]; ring

/-- One-step exact conservation of `stormerVerletModifiedEnergyVec` along a Störmer–Verlet step. -/
theorem stormerVerletModifiedEnergyVec_step_eq {A : Matrix ι ι ℝ} (hA : A.IsSymm) (h : ℝ)
    {u₀ v₀ u₁ v₁ : EuclideanSpace ℝ ι}
    (hstep : Sum.elim u₁.ofLp v₁.ofLp =
      stormerVerletBlockMatrix A h *ᵥ Sum.elim u₀.ofLp v₀.ofLp) :
    stormerVerletModifiedEnergyVec A h u₁ v₁ = stormerVerletModifiedEnergyVec A h u₀ v₀ := by
  rw [stormerVerletModifiedEnergyVec_eq_dotProduct_energyMatrix hA h u₁ v₁,
    stormerVerletModifiedEnergyVec_eq_dotProduct_energyMatrix hA h u₀ v₀, hstep]
  have hstein : steinLinearMap (stormerVerletBlockMatrix A h)
      (stormerVerletEnergyMatrix A h) = 0 := by
    rw [← transpose_mul_mul_sub_eq_neg_iff_steinLinearMap, neg_zero]
    exact stormerVerletBlockMatrix_lyapunov_eq_zero hA h
  have hdiff := dotProduct_steinLinearMap_mulVec
    (stormerVerletBlockMatrix A h) (stormerVerletEnergyMatrix A h) (Sum.elim u₀.ofLp v₀.ofLp)
  rw [hstein, Matrix.zero_mulVec, dotProduct_zero] at hdiff; linarith

/-- Multi-step conservation of `stormerVerletModifiedEnergyVec` along `stormerVerletBlockMatrix`. -/
theorem stormerVerletModifiedEnergyVec_conserved {A : Matrix ι ι ℝ} (hA : A.IsSymm) (h : ℝ)
    {u v : ℕ → EuclideanSpace ℝ ι}
    (hstep : ∀ k : ℕ, Sum.elim (u (k + 1)).ofLp (v (k + 1)).ofLp =
      stormerVerletBlockMatrix A h *ᵥ Sum.elim (u k).ofLp (v k).ofLp) (k : ℕ) :
    stormerVerletModifiedEnergyVec A h (u k) (v k) =
      stormerVerletModifiedEnergyVec A h (u 0) (v 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stormerVerletModifiedEnergyVec_step_eq hA h (hstep k), ih]

/-- Continuous-time limit `h → 0` of `stormerVerletModifiedEnergyVec`. -/
theorem stormerVerletModifiedEnergyVec_tendsto_zero (A : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) :
    Tendsto (fun h ↦ stormerVerletModifiedEnergyVec A h u v) (𝓝 0)
      (𝓝 (⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2)) := by
  have h1 : Tendsto (fun _ : ℝ ↦ ⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2) (𝓝 0)
      (𝓝 (⟪u, A.toEuclideanLin u⟫_ℝ + ‖v‖ ^ 2)) := tendsto_const_nhds
  have h2 : Tendsto (fun h : ℝ ↦ h * ⟪v, A.toEuclideanLin u⟫_ℝ) (𝓝 0)
      (𝓝 (0 * ⟪v, A.toEuclideanLin u⟫_ℝ)) := tendsto_id.mul_const ⟪v, A.toEuclideanLin u⟫_ℝ
  simpa only [stormerVerletModifiedEnergyVec_apply, zero_mul, sub_zero] using h1.sub h2

/-- One-dimensional harmonic oscillator witness (`Fin 1`, `A = 1`, `h = 1 / 2`): unmodified
energy `⟪u, A u⟫ + ‖v‖ ^ 2` is not conserved (`13 / 16 ≠ 1`), while modified energy is. -/
theorem stormerVerlet_continuousEnergy_not_conserved_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let h : ℝ := 1 / 2
    let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let v₀ : EuclideanSpace ℝ (Fin 1) := 0
    let u₁ : EuclideanSpace ℝ (Fin 1) := u₀ - h ^ 2 • A.toEuclideanLin u₀ + h • v₀
    let v₁ : EuclideanSpace ℝ (Fin 1) := -h • A.toEuclideanLin u₀ + v₀
    Sum.elim u₁.ofLp v₁.ofLp = stormerVerletBlockMatrix A h *ᵥ Sum.elim u₀.ofLp v₀.ofLp ∧
      ⟪u₁, A.toEuclideanLin u₁⟫_ℝ + ‖v₁‖ ^ 2 ≠ ⟪u₀, A.toEuclideanLin u₀⟫_ℝ + ‖v₀‖ ^ 2 ∧
      stormerVerletModifiedEnergyVec A h u₁ v₁ = stormerVerletModifiedEnergyVec A h u₀ v₀ := by
  intro A h u₀ v₀ u₁ v₁
  have hstep : Sum.elim u₁.ofLp v₁.ofLp =
      stormerVerletBlockMatrix A h *ᵥ Sum.elim u₀.ofLp v₀.ofLp := by
    rw [stormerVerletBlockMatrix_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]; rfl
  refine ⟨hstep, ?_, stormerVerletModifiedEnergyVec_step_eq Matrix.isSymm_one h hstep⟩
  have hAu₀ : A.toEuclideanLin u₀ = u₀ := by ext i; fin_cases i; simp [A, u₀]
  have hu₁ : u₁ = (3 / 4 : ℝ) • u₀ := by
    dsimp only [u₁, h, v₀]; rw [hAu₀, smul_zero, add_zero]
    nth_rw 1 [← one_smul ℝ u₀]; rw [← sub_smul]; congr 1; norm_num
  have hv₁ : v₁ = (-1 / 2 : ℝ) • u₀ := by
    dsimp only [v₁, h, v₀]; rw [hAu₀, add_zero]; congr 1; norm_num
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀]
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
  have hAu₁ : A.toEuclideanLin u₁ = u₁ := by rw [hu₁, map_smul, hAu₀]
  rw [hAu₀, hAu₁, hu₁, hv₁, real_inner_smul_left, real_inner_smul_right, hu₀_inner,
    norm_smul, hu₀_norm, show v₀ = 0 from rfl, norm_zero]; norm_num

end StormerVerletDynamics

/-! ### 3. `HB2` Lyapunov invariant, `O(1/k^2)` quadratic rate, and Section 2.2 witnesses -/

section HB2LyapunovGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Discrete-time Lyapunov function for `HB2` (`r = 2`) with `t_k = h * k` and
`p_k = velocitySeq h q k`. -/
def hb2Lyapunov (f : E → ℝ) (qStar : E) (fStar h : ℝ) (q : ℤ → E) (k : ℤ) : ℝ :=
  let tk := h * (k : ℝ)
  let tkm1 := h * ((k : ℝ) - 1)
  let pk := velocitySeq h q k
  2 * tk ^ 2 * (f (q k) - fStar) + ‖tkm1 • pk + (q k - qStar)‖ ^ 2 -
    h * tk * ⟪gradient f (q k), tkm1 • pk + (q k - qStar)⟫_ℝ

theorem hb2Lyapunov_def (f : E → ℝ) (qStar : E) (fStar h : ℝ) (q : ℤ → E) (k : ℤ) :
    hb2Lyapunov f qStar fStar h q k =
      2 * (h * (k : ℝ)) ^ 2 * (f (q k) - fStar) +
        ‖(h * ((k : ℝ) - 1)) • velocitySeq h q k + (q k - qStar)‖ ^ 2 -
        h * (h * (k : ℝ)) *
          ⟪gradient f (q k), (h * ((k : ℝ) - 1)) • velocitySeq h q k + (q k - qStar)⟫_ℝ := by
  unfold hb2Lyapunov; rfl

@[simp, grind =] theorem hb2Lyapunov_apply (f : E → ℝ) (qStar : E) (fStar h : ℝ)
    (q : ℤ → E) (k : ℤ) :
    hb2Lyapunov f qStar fStar h q k =
      2 * (h * (k : ℝ)) ^ 2 * (f (q k) - fStar) +
        ‖(h * ((k : ℝ) - 1)) • velocitySeq h q k + (q k - qStar)‖ ^ 2 -
        h * (h * (k : ℝ)) *
          ⟪gradient f (q k), (h * ((k : ℝ) - 1)) • velocitySeq h q k + (q k - qStar)⟫_ℝ := by
  unfold hb2Lyapunov; rfl

/-- Velocity-free expression for `hb2Lyapunov` when `h ≠ 0`. -/
theorem hb2Lyapunov_eq_of_ne_zero (f : E → ℝ) (qStar : E) (fStar : ℝ) {h : ℝ} (hh : h ≠ 0)
    (q : ℤ → E) (k : ℤ) :
    hb2Lyapunov f qStar fStar h q k =
      2 * (h * (k : ℝ)) ^ 2 * (f (q k) - fStar) +
        ‖((k : ℝ) - 1) • (q k - q (k - 1)) + (q k - qStar)‖ ^ 2 -
        h ^ 2 * (k : ℝ) *
          ⟪gradient f (q k), ((k : ℝ) - 1) • (q k - q (k - 1)) + (q k - qStar)⟫_ℝ := by
  have hv : (h * ((k : ℝ) - 1)) • velocitySeq h q k = ((k : ℝ) - 1) • (q k - q (k - 1)) := by
    rw [mul_comm h ((k : ℝ) - 1), ← smul_smul, smul_velocitySeq_eq hh q k]
  rw [hb2Lyapunov_def, hv]; ring

end HB2LyapunovGeneral

section HB2QuadraticAcceleration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪x, B.toEuclideanLin x⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simpa using hB.dotProduct_mulVec_nonneg x.ofLp

private lemma toEuclideanLin_smul (c : ℝ) (M : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    (c • M).toEuclideanLin u = c • M.toEuclideanLin u := by
  rw [← Matrix.toEuclideanCLM_apply, map_smul, smul_apply, Matrix.toEuclideanCLM_apply]

private lemma toEuclideanLin_sub_smul (M₁ M₂ : Matrix ι ι ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ ι) :
    (M₁ - c • M₂).toEuclideanLin u = M₁.toEuclideanLin u - c • M₂.toEuclideanLin u := by
  rw [← Matrix.toEuclideanCLM_apply, map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)) M₁ (c • M₂),
    sub_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, toEuclideanLin_smul]

/-- Bridge `hb2Lyapunov = h ^ 2 * stormerVerletModifiedEnergyVec` (`h ≠ 0`). -/
theorem hb2Lyapunov_quadObj_eq_mul_stormerVerletModifiedEnergyVec {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {h : ℝ} (hh : h ≠ 0)
    (q : ℤ → EuclideanSpace ℝ ι) (k : ℤ) :
    let u : ℤ → EuclideanSpace ℝ ι := fun n ↦ (n : ℝ) • (q n - qStar)
    hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q k =
      h ^ 2 * stormerVerletModifiedEnergyVec A h (u k) (velocitySeq h u k) := by
  intro u
  rw [hb2Lyapunov_eq_of_ne_zero _ _ _ hh, quadObj_apply, gradient_quadObj hA qStar fStar (q k),
    stormerVerletModifiedEnergyVec_def]
  have hvk : velocitySeq h u k =
      (1 / h) • (((k : ℝ) - 1) • (q k - q (k - 1)) + (q k - qStar)) := by
    rw [velocitySeq_apply]; congr 1; dsimp only [u]; rw [Int.cast_sub, Int.cast_one]
    set d₀ := q k - qStar; set d₁ := q (k - 1) - qStar
    have hdiff : q k - q (k - 1) = d₀ - d₁ := by dsimp only [d₀, d₁]; abel
    change (k : ℝ) • d₀ - ((k : ℝ) - 1) • d₁ = ((k : ℝ) - 1) • (q k - q (k - 1)) + d₀
    rw [hdiff, smul_sub ((k : ℝ) - 1) d₀ d₁, sub_smul (k : ℝ) 1 d₀,
      sub_smul (k : ℝ) 1 d₁, one_smul, one_smul]; abel
  set w := ((k : ℝ) - 1) • (q k - q (k - 1)) + (q k - qStar)
  have huAu : ⟪u k, A.toEuclideanLin (u k)⟫_ℝ =
      (k : ℝ) ^ 2 * ⟪q k - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ := by
    dsimp only [u]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  have hnorm_v : h ^ 2 * ‖velocitySeq h u k‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [hvk, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hh]
  have hcross : h ^ 2 * (h * ⟪velocitySeq h u k, A.toEuclideanLin (u k)⟫_ℝ) =
      h ^ 2 * (k : ℝ) * ⟪A.toEuclideanLin (q k - qStar), w⟫_ℝ := by
    dsimp only [u]; rw [hvk, map_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm w]; field_simp [hh]
  calc 2 * (h * (k : ℝ)) ^ 2 *
          (fStar + 1 / 2 * ⟪q k - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ - fStar) +
        ‖w‖ ^ 2 - h ^ 2 * (k : ℝ) * ⟪A.toEuclideanLin (q k - qStar), w⟫_ℝ
      = h ^ 2 * ((k : ℝ) ^ 2 * ⟪q k - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ) +
          ‖w‖ ^ 2 - h ^ 2 * (k : ℝ) * ⟪A.toEuclideanLin (q k - qStar), w⟫_ℝ := by ring
    _ = h ^ 2 * (⟪u k, A.toEuclideanLin (u k)⟫_ℝ + ‖velocitySeq h u k‖ ^ 2 -
          h * ⟪velocitySeq h u k, A.toEuclideanLin (u k)⟫_ℝ) := by
          rw [← huAu, ← hnorm_v, ← hcross]; ring

/-- Completing-the-square decomposition of `hb2Lyapunov` on convex quadratics (`h ≠ 0`). -/
theorem hb2Lyapunov_quadObj_eq_complete_square {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {h : ℝ} (hh : h ≠ 0)
    (q : ℤ → EuclideanSpace ℝ ι) (k : ℤ) :
    let u : EuclideanSpace ℝ ι := (k : ℝ) • (q k - qStar)
    let w : EuclideanSpace ℝ ι := ((k : ℝ) - 1) • (q k - q (k - 1)) + (q k - qStar)
    hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q k =
      h ^ 2 * ⟪u, (A - (h ^ 2 / 4) • A ^ 2).toEuclideanLin u⟫_ℝ +
        ‖w - (h ^ 2 / 2) • A.toEuclideanLin u‖ ^ 2 := by
  intro u w
  rw [hb2Lyapunov_eq_of_ne_zero _ _ _ hh, quadObj_apply, gradient_quadObj hA qStar fStar (q k)]
  have huAu : ⟪u, A.toEuclideanLin u⟫_ℝ =
      (k : ℝ) ^ 2 * ⟪q k - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ := by
    dsimp only [u]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  have huA_w : (k : ℝ) * ⟪A.toEuclideanLin (q k - qStar), w⟫_ℝ = ⟪A.toEuclideanLin u, w⟫_ℝ := by
    dsimp only [u]; rw [map_smul, real_inner_smul_left]
  have hA2u : ⟪u, (A ^ 2).toEuclideanLin u⟫_ℝ = ‖A.toEuclideanLin u‖ ^ 2 := by
    have hmul : A ^ 2 = Aᴴ * (1 : Matrix ι ι ℝ) * A := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq, Matrix.mul_one, sq]
    have h1Au : (1 : Matrix ι ι ℝ).toEuclideanLin (A.toEuclideanLin u) = A.toEuclideanLin u := by
      rw [← Matrix.toEuclideanCLM_apply, map_one, one_apply_eq_self]
    rw [hmul, ← Matrix.inner_toEuclideanLin_toEuclideanLin A 1 u, h1Au, real_inner_self_eq_norm_sq]
  have hB_inner : ⟪u, (A - (h ^ 2 / 4) • A ^ 2).toEuclideanLin u⟫_ℝ =
      ⟪u, A.toEuclideanLin u⟫_ℝ - (h ^ 2 / 4) * ‖A.toEuclideanLin u‖ ^ 2 := by
    rw [toEuclideanLin_sub_smul, inner_sub_right, real_inner_smul_right, hA2u]
  have hsq_sub : ‖w - (h ^ 2 / 2) • A.toEuclideanLin u‖ ^ 2 =
      ‖w‖ ^ 2 - h ^ 2 * ⟪A.toEuclideanLin u, w⟫_ℝ + (h ^ 4 / 4) * ‖A.toEuclideanLin u‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, real_inner_comm w]; ring
  rw [hB_inner, hsq_sub, add_sub_cancel_left]
  calc 2 * (h * (k : ℝ)) ^ 2 * (1 / 2 * ⟪q k - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ) +
        ‖w‖ ^ 2 - h ^ 2 * (k : ℝ) * ⟪A.toEuclideanLin (q k - qStar), w⟫_ℝ
      = h ^ 2 * ((k : ℝ) ^ 2 * ⟪q k - qStar, A.toEuclideanLin (q k - qStar)⟫_ℝ) +
          ‖w‖ ^ 2 - h ^ 2 * ((k : ℝ) * ⟪A.toEuclideanLin (q k - qStar), w⟫_ℝ) := by ring
    _ = h ^ 2 * (⟪u, A.toEuclideanLin u⟫_ℝ - h ^ 2 / 4 * ‖A.toEuclideanLin u‖ ^ 2) +
          (‖w‖ ^ 2 - h ^ 2 * ⟪A.toEuclideanLin u, w⟫_ℝ +
            h ^ 4 / 4 * ‖A.toEuclideanLin u‖ ^ 2) := by rw [← huAu, huA_w]; ring

/-- Nonnegativity of `hb2Lyapunov` when `A` and `A - (h ^ 2 / 4) • A ^ 2` are PSD (`h ≠ 0`). -/
theorem hb2Lyapunov_quadObj_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {h : ℝ} (hh : h ≠ 0)
    (hB : (A - (h ^ 2 / 4) • A ^ 2).PosSemidef) (q : ℤ → EuclideanSpace ℝ ι) (k : ℤ) :
    0 ≤ hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q k := by
  rw [hb2Lyapunov_quadObj_eq_complete_square hA.1.isSymm qStar fStar hh q k]
  exact add_nonneg (mul_nonneg (sq_nonneg h) (inner_toEuclideanLin_nonneg_of_posSemidef hB _))
    (sq_nonneg _)

/-- Nonnegativity of `hb2Lyapunov` under `h ^ 2 * hA.1.maxEigenvalue ≤ 4` (`[Nonempty ι]`). -/
theorem hb2Lyapunov_quadObj_nonneg_of_mul_maxEigenvalue_le [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {h : ℝ} (hh : h ≠ 0)
    (hstep : h ^ 2 * hA.1.maxEigenvalue ≤ 4) (q : ℤ → EuclideanSpace ℝ ι) (k : ℤ) :
    0 ≤ hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q k :=
  hb2Lyapunov_quadObj_nonneg hA qStar fStar hh
    (posSemidef_sub_sq_of_mul_maxEigenvalue_le hA hstep) q k

/-- Exact one-step conservation (`V_{k+1} - V_k = 0`) of `hb2Lyapunov` along `HB2`. -/
theorem hb2Lyapunov_quadObj_step_sub_eq_zero {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {h : ℝ} (hh : h ≠ 0)
    {q : ℤ → EuclideanSpace ℝ ι} (hq : IsHB2Traj (quadObj A qStar fStar) h q) (k : ℕ) :
    hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q ((k : ℤ) + 1) -
      hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q (k : ℤ) = 0 := by
  let u : ℤ → EuclideanSpace ℝ ι := fun n ↦ (n : ℝ) • (q n - qStar)
  have hphase := (stormerVerlet_phase_step_iff A hh u (k : ℤ)).mp
    (hb2_stormerVerlet_recurrence hA qStar fStar h hq k)
  have hcons := stormerVerletModifiedEnergyVec_step_eq hA h hphase
  rw [hb2Lyapunov_quadObj_eq_mul_stormerVerletModifiedEnergyVec hA qStar fStar hh q ((k : ℤ) + 1),
    hb2Lyapunov_quadObj_eq_mul_stormerVerletModifiedEnergyVec hA qStar fStar hh q (k : ℤ)]
  change h ^ 2 * stormerVerletModifiedEnergyVec A h (u ((k : ℤ) + 1))
        (velocitySeq h u ((k : ℤ) + 1)) -
      h ^ 2 * stormerVerletModifiedEnergyVec A h (u (k : ℤ)) (velocitySeq h u (k : ℤ)) = 0
  rw [hcons, sub_self]

/-- Multi-step conservation (`V_k = V_0`) of `hb2Lyapunov` along `HB2` on convex quadratics. -/
theorem hb2Lyapunov_quadObj_conserved {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {h : ℝ} (hh : h ≠ 0)
    {q : ℤ → EuclideanSpace ℝ ι} (hq : IsHB2Traj (quadObj A qStar fStar) h q) (k : ℕ) :
    hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q (k : ℤ) =
      hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := hb2Lyapunov_quadObj_step_sub_eq_zero hA qStar fStar hh hq k
    rw [Nat.cast_succ]; linarith

/-- **Accelerated `O(1 / k^2)` suboptimality rate for `HB2` on convex quadratics** under
`h ≠ 0` and `h ^ 2 * hA.1.maxEigenvalue < 4` for all `k ≥ 1`. -/
theorem quadObj_sub_fStar_le_of_isHB2Traj [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {h : ℝ} (hh : h ≠ 0)
    (hstep : h ^ 2 * hA.1.maxEigenvalue < 4)
    {q : ℤ → EuclideanSpace ℝ ι} (hq : IsHB2Traj (quadObj A qStar fStar) h q)
    {k : ℕ} (hk : 1 ≤ k) :
    quadObj A qStar fStar (q (k : ℤ)) - fStar ≤
      hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q 0 /
        (2 * (1 - h ^ 2 * hA.1.maxEigenvalue / 4) * h ^ 2 * (k : ℝ) ^ 2) := by
  let L : ℝ := hA.1.maxEigenvalue
  let c : ℝ := 1 - h ^ 2 * L / 4
  have hc_pos : 0 < c := by dsimp only [c, L]; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hden_pos : 0 < 2 * c * h ^ 2 * (k : ℝ) ^ 2 := by positivity
  have hscaled_psd :
      (h ^ 2 • A * ((1 - c) • (1 : Matrix ι ι ℝ) - (h ^ 2 / 4) • A)).PosSemidef :=
    posSemidef_scaled_sub_sq_of_mul_maxEigenvalue_le hA (by dsimp only [c]; linarith)
  let u : EuclideanSpace ℝ ι := (k : ℝ) • (q (k : ℤ) - qStar)
  have hnonneg_diff := inner_toEuclideanLin_nonneg_of_posSemidef hscaled_psd u
  have hmat_eq : h ^ 2 • A * ((1 - c) • (1 : Matrix ι ι ℝ) - (h ^ 2 / 4) • A) =
      h ^ 2 • (A - (h ^ 2 / 4) • A ^ 2) - (c * h ^ 2) • A := by
    rw [smul_mul_assoc, mul_sub, mul_smul_comm, Matrix.mul_one, mul_smul_comm, ← sq, smul_sub,
      smul_sub (h ^ 2) A, sub_smul 1 c A, one_smul, smul_sub (h ^ 2) A, smul_smul (h ^ 2) c A,
      mul_comm (h ^ 2) c]; abel
  have hlin_eq :
      (h ^ 2 • A * ((1 - c) • (1 : Matrix ι ι ℝ) - (h ^ 2 / 4) • A)).toEuclideanLin u =
        h ^ 2 • (A - (h ^ 2 / 4) • A ^ 2).toEuclideanLin u -
          (c * h ^ 2) • A.toEuclideanLin u := by
    rw [hmat_eq, ← Matrix.toEuclideanCLM_apply,
      map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)) (h ^ 2 • (A - (h ^ 2 / 4) • A ^ 2))
        ((c * h ^ 2) • A),
      sub_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
      toEuclideanLin_smul, toEuclideanLin_smul]
  rw [hlin_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at hnonneg_diff
  have hcomp' : hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q (k : ℤ) =
      h ^ 2 * ⟪u, (A - (h ^ 2 / 4) • A ^ 2).toEuclideanLin u⟫_ℝ +
        ‖(((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) + (q (k : ℤ) - qStar)) -
          (h ^ 2 / 2) • A.toEuclideanLin u‖ ^ 2 := by
    simpa only [Int.cast_natCast] using
      hb2Lyapunov_quadObj_eq_complete_square hA.1.isSymm qStar fStar hh q (k : ℤ)
  have hcons := hb2Lyapunov_quadObj_conserved hA.1.isSymm qStar fStar hh hq k
  have huAu : ⟪u, A.toEuclideanLin u⟫_ℝ =
      2 * (k : ℝ) ^ 2 * (quadObj A qStar fStar (q (k : ℤ)) - fStar) := by
    dsimp only [u]; rw [quadObj_apply, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  refine (le_div_iff₀' hden_pos).mpr ?_
  calc (2 * c * h ^ 2 * (k : ℝ) ^ 2) * (quadObj A qStar fStar (q (k : ℤ)) - fStar)
      = c * h ^ 2 * ⟪u, A.toEuclideanLin u⟫_ℝ := by rw [huAu]; ring
    _ ≤ h ^ 2 * ⟪u, (A - (h ^ 2 / 4) • A ^ 2).toEuclideanLin u⟫_ℝ := by linarith
    _ ≤ h ^ 2 * ⟪u, (A - (h ^ 2 / 4) • A ^ 2).toEuclideanLin u⟫_ℝ +
          ‖(((k : ℝ) - 1) • (q (k : ℤ) - q ((k : ℤ) - 1)) + (q (k : ℤ) - qStar)) -
            (h ^ 2 / 2) • A.toEuclideanLin u‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q 0 := hcomp'.symm.trans hcons

/-- Specialization of `quadObj_sub_fStar_le_of_isHB2Traj` to `h ^ 2 = 2 / hA.1.maxEigenvalue`. -/
theorem quadObj_sub_fStar_le_of_isHB2Traj_half_step [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hL : 0 < hA.1.maxEigenvalue)
    (qStar : EuclideanSpace ℝ ι) (fStar : ℝ) {h : ℝ}
    (hh_sq : h ^ 2 = 2 / hA.1.maxEigenvalue)
    {q : ℤ → EuclideanSpace ℝ ι} (hq : IsHB2Traj (quadObj A qStar fStar) h q)
    {k : ℕ} (hk : 1 ≤ k) :
    quadObj A qStar fStar (q (k : ℤ)) - fStar ≤
      hA.1.maxEigenvalue * hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q 0 /
        (2 * (k : ℝ) ^ 2) := by
  have hh_ne : h ≠ 0 := fun hh0 ↦ by
    rw [hh0, zero_pow two_ne_zero] at hh_sq; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hL]
  have hstep : h ^ 2 * hA.1.maxEigenvalue < 4 := by
    rw [hh_sq, div_mul_cancel₀ _ hL.ne']; norm_num
  refine (quadObj_sub_fStar_le_of_isHB2Traj hA qStar fStar hh_ne hstep hq hk).trans_eq ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  rw [hh_sq]; field_simp [hL.ne', hk_pos.ne']; ring

end HB2QuadraticAcceleration

section HB2WitnessesAndCounterexamples

private lemma diagonal_fin_two_maxEigenvalue {a b : ℝ} (hab : b ≤ a)
    (hA : (Matrix.diagonal ![a, b]).PosSemidef) :
    hA.1.maxEigenvalue = a := by
  refine le_antisymm ?_ ?_
  · have hmem : hA.1.maxEigenvalue ∈ spectrum ℝ (Matrix.diagonal ![a, b]) :=
      (isGreatest_spectrum_maxEigenvalue hA.1).1
    rw [spectrum_diagonal] at hmem
    obtain ⟨i, hi⟩ := hmem
    fin_cases i <;> simp at hi <;> linarith
  · refine (isGreatest_spectrum_maxEigenvalue hA.1).2 ?_
    rw [spectrum_diagonal]
    exact ⟨0, by simp⟩

/-- **Two-dimensional counterexample to the intermediate display sign in Section 2.2 (`line 231`)**:
the printed recurrence `(k + 1) q_{k+1} = 2 k q_k + (k - 1) q_{k-1} - h^2 A (k q_k)` fails at
`k = 2` on `Fin 2` (`A = 1`, `h = 1`, `q (-1) = q 0 = single 0 1`, `velocitySeq h q 0 = 0`),
whereas the true `-(k - 1) q_{k-1}` recurrence (`hb2_stormerVerlet_recurrence`) holds. -/
theorem not_hb2_plus_prev_recurrence_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (h : ℝ)
        (q : ℤ → EuclideanSpace ℝ (Fin 2)),
      0 < h ∧ h ^ 2 < 4 / hA.posSemidef.1.maxEigenvalue ∧
        velocitySeq h q 0 = 0 ∧ IsHB2Traj (quadObj A 0 0) h q ∧
        ((2 + 1 : ℝ) • q 3 ≠
          (2 * (2 : ℝ)) • q 2 + ((2 : ℝ) - 1) • q 1 -
            h ^ 2 • A.toEuclideanLin ((2 : ℝ) • q 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA : A.PosDef := Matrix.PosDef.one
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let h : ℝ := 1
  let f := quadObj A 0 0
  let q : ℤ → EuclideanSpace ℝ (Fin 2) := hbIterates f 2 h e₀ e₀
  have hq : IsHB2Traj f h q :=
    (isHB2Traj_iff_isHBrTraj f h q).mpr (isHBrTraj_hbIterates _ _ _ _ _)
  have hqm1 : q (-1) = e₀ := hbIterates_neg_one f 2 h e₀ e₀
  have hq0 : q 0 = e₀ := hbIterates_zero f 2 h e₀ e₀
  have hp0 : velocitySeq h q 0 = 0 := by simp [velocitySeq_apply, hq0, hqm1]
  have hA_diag : A = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hL_eq : hA.posSemidef.1.maxEigenvalue = 1 := by
    have hA_psd' : (Matrix.diagonal ![(1 : ℝ), 1]).PosSemidef := hA_diag ▸ hA.posSemidef
    convert diagonal_fin_two_maxEigenvalue (le_refl (1 : ℝ)) hA_psd' using 2
  refine ⟨A, hA, h, q, zero_lt_one, by rw [hL_eq]; dsimp only [h]; norm_num, hp0, hq, ?_⟩
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) : gradient f x = x := by
    dsimp only [f]
    rw [gradient_quadObj Matrix.isSymm_one 0 0 x, sub_zero]
    ext j; fin_cases j <;> simp
  have hq1 : q 1 = e₀ := by
    have hs := (isHB2Traj_iff.mp hq) 0
    simpa [hq0, hqm1, hgrad, h] using hs
  have hq2 : q 2 = (1 / 2 : ℝ) • e₀ := by
    have hs := (isHB2Traj_iff.mp hq) 1
    simp only [Nat.cast_one, one_add_one_eq_two, sub_self, zero_div, zero_smul, add_zero,
      hq1, hgrad] at hs
    rw [hs]; ext j; fin_cases j <;> simp [e₀, h]; norm_num
  have hq3 : q 3 = 0 := by
    have hs := (isHB2Traj_iff.mp hq) 2
    have h20 : ((2 : ℕ) : ℤ) = 2 := rfl
    have h21 : ((2 : ℕ) : ℤ) + 1 = 3 := rfl
    have h2m1 : ((2 : ℕ) : ℤ) - 1 = 1 := rfl
    rw [h21, h2m1, h20, hq2, hq1, hgrad] at hs
    rw [hs]; ext j; fin_cases j <;> simp [e₀, h]; norm_num
  intro heq
  have hAe0 : A.toEuclideanLin ((2 : ℝ) • ((1 / 2 : ℝ) • e₀)) = e₀ := by
    ext j; fin_cases j <;> simp [A, e₀]
  rw [hq3, hq2, hq1, hAe0, smul_zero] at heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp [e₀, h] at h0
  norm_num at h0

/-- **Two-dimensional counterexample to omitting the cross-term factor `h` or the optimizer shift
`qStar` in the `HB2` Lyapunov candidate** (both parts initialized at rest `velocitySeq h q 0 =
  0`). -/
theorem exists_printed_hb2Lyapunov_neg_and_not_conserved_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (h : ℝ)
        (q : ℤ → EuclideanSpace ℝ (Fin 2)),
      0 < h ∧ h ^ 2 < 4 / hA.posSemidef.1.maxEigenvalue ∧
        velocitySeq h q 0 = 0 ∧ IsHB2Traj (quadObj A 0 0) h q ∧
        (let f := quadObj A 0 0
         let Vprinted : ℤ → ℝ := fun k ↦
           2 * (h * k) ^ 2 * (f (q k) - 0) + ‖(h * (k - 1)) • velocitySeq h q k + q k‖ ^ 2 -
             (h * k) * ⟪gradient f (q k), (h * (k - 1)) • velocitySeq h q k + q k⟫_ℝ
         Vprinted 1 < 0 ∧ Vprinted 1 - Vprinted 0 ≠ 0 ∧
           0 ≤ hb2Lyapunov f 0 0 h q 1 ∧
           hb2Lyapunov f 0 0 h q 1 - hb2Lyapunov f 0 0 h q 0 = 0)) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (qStar : EuclideanSpace ℝ (Fin 2))
        (h : ℝ) (q : ℤ → EuclideanSpace ℝ (Fin 2)),
      0 < h ∧ h ^ 2 < 4 / hA.posSemidef.1.maxEigenvalue ∧
        velocitySeq h q 0 = 0 ∧ IsHB2Traj (quadObj A qStar 0) h q ∧
        (let f := quadObj A qStar 0
         let Vunshifted : ℤ → ℝ := fun k ↦
           2 * (h * k) ^ 2 * (f (q k) - 0) + ‖(h * (k - 1)) • velocitySeq h q k + q k‖ ^ 2 -
             h * (h * k) * ⟪gradient f (q k), (h * (k - 1)) • velocitySeq h q k + q k⟫_ℝ
         Vunshifted 1 - Vunshifted 0 ≠ 0 ∧
           hb2Lyapunov f qStar 0 h q 1 - hb2Lyapunov f qStar 0 h q 0 = 0)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he0_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![30, 10]
    have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    let h : ℝ := 1 / 10
    let f := quadObj A 0 0
    let q : ℤ → EuclideanSpace ℝ (Fin 2) := hbIterates f 2 h e₀ e₀
    have hq : IsHB2Traj f h q :=
      (isHB2Traj_iff_isHBrTraj f h q).mpr (isHBrTraj_hbIterates _ _ _ _ _)
    have hL_eq : hA.posSemidef.1.maxEigenvalue = 30 :=
      diagonal_fin_two_maxEigenvalue (by norm_num) hA.posSemidef
    have hq0 : q 0 = e₀ := hbIterates_zero f 2 h e₀ e₀
    have hqm1 : q (-1) = e₀ := hbIterates_neg_one f 2 h e₀ e₀
    have hp0 : velocitySeq h q 0 = 0 := by simp [velocitySeq_apply, hq0, hqm1]
    refine ⟨A, hA, h, q, by norm_num, by rw [hL_eq]; dsimp only [h]; norm_num, hp0, hq, ?_⟩
    have hq1 : q 1 = e₀ := by simpa [hq0, hqm1] using (isHB2Traj_iff.mp hq) 0
    have hp1 : velocitySeq h q 1 = 0 := by simp [velocitySeq_apply, hq1, hq0]
    have hAe0 : A.toEuclideanLin e₀ = (30 : ℝ) • e₀ := by ext j; fin_cases j <;> simp [A, e₀]
    have hfe0 : f e₀ = 15 := by
      dsimp only [f]; rw [quadObj_apply, sub_zero, hAe0, real_inner_smul_right, he0_inner]; norm_num
    have hgrade0 : gradient f e₀ = (30 : ℝ) • e₀ := by
      dsimp only [f]; rw [gradient_quadObj hA.isHermitian.isSymm 0 0 e₀, sub_zero, hAe0]
    let Vprinted : ℤ → ℝ := fun k ↦
      2 * (h * k) ^ 2 * (f (q k) - 0) + ‖(h * (k - 1)) • velocitySeq h q k + q k‖ ^ 2 -
        (h * k) * ⟪gradient f (q k), (h * (k - 1)) • velocitySeq h q k + q k⟫_ℝ
    have hVp1 : Vprinted 1 = -17 / 10 := by
      dsimp only [Vprinted]
      rw [hq1, hp1, smul_zero, zero_add, hfe0, hgrade0, real_inner_smul_left, he0_inner, he0_norm]
      dsimp only [h]; norm_num
    have hVp0 : Vprinted 0 = 1 := by
      dsimp only [Vprinted]
      rw [hq0, hp0, smul_zero, zero_add, hfe0, hgrade0, real_inner_smul_left, he0_inner, he0_norm]
      dsimp only [h]; norm_num
    refine ⟨by change Vprinted 1 < 0; linarith, by change Vprinted 1 - Vprinted 0 ≠ 0; linarith,
      hb2Lyapunov_quadObj_nonneg_of_mul_maxEigenvalue_le hA.posSemidef 0 0 (by norm_num)
        (by rw [hL_eq]; dsimp only [h]; norm_num) q 1, ?_⟩
    simpa only [Nat.cast_zero, zero_add] using
      hb2Lyapunov_quadObj_step_sub_eq_zero hA.isHermitian.isSymm 0 0 (by norm_num) hq 0
  · let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    have hA : A.PosDef := Matrix.PosDef.one
    let h : ℝ := 1
    let f := quadObj A e₀ 0
    let q₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀
    let q : ℤ → EuclideanSpace ℝ (Fin 2) := hbIterates f 2 h q₀ q₀
    have hq : IsHB2Traj f h q :=
      (isHB2Traj_iff_isHBrTraj f h q).mpr (isHBrTraj_hbIterates _ _ _ _ _)
    have hA_diag : A = Matrix.diagonal ![1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hL_eq : hA.posSemidef.1.maxEigenvalue = 1 := by
      have hA_psd' : (Matrix.diagonal ![(1 : ℝ), 1]).PosSemidef := hA_diag ▸ hA.posSemidef
      convert diagonal_fin_two_maxEigenvalue (le_refl (1 : ℝ)) hA_psd' using 2
    have hq0 : q 0 = q₀ := hbIterates_zero f 2 h q₀ q₀
    have hqm1 : q (-1) = q₀ := hbIterates_neg_one f 2 h q₀ q₀
    have hp0 : velocitySeq h q 0 = 0 := by simp [velocitySeq_apply, hq0, hqm1]
    refine ⟨A, hA, e₀, h, q, zero_lt_one, by rw [hL_eq]; dsimp only [h]; norm_num, hp0, hq, ?_⟩
    have hq1 : q 1 = q₀ := by simpa [hq0, hqm1] using (isHB2Traj_iff.mp hq) 0
    have hp1 : velocitySeq h q 1 = 0 := by simp [velocitySeq_apply, hq1, hq0]
    have hdiff_q0 : q₀ - e₀ = e₀ := by
      dsimp only [q₀]; nth_rw 2 [← one_smul ℝ e₀]; rw [← sub_smul]; norm_num
    have hAe0 : A.toEuclideanLin e₀ = e₀ := by ext j; fin_cases j <;> simp [A, e₀]
    have hfq0 : f q₀ = 1 / 2 := by
      dsimp only [f]; rw [quadObj_apply, hdiff_q0, hAe0, he0_inner]; norm_num
    have hgradq0 : gradient f q₀ = e₀ := by
      dsimp only [f]; rw [gradient_quadObj Matrix.isSymm_one e₀ 0 q₀, hdiff_q0, hAe0]
    have hq0_norm : ‖q₀‖ = 2 := by
      dsimp only [q₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm]; norm_num
    have he0_q0 : ⟪e₀, q₀⟫_ℝ = 2 := by
      dsimp only [q₀]; rw [real_inner_smul_right, he0_inner]; norm_num
    let Vunshifted : ℤ → ℝ := fun k ↦
      2 * (h * k) ^ 2 * (f (q k) - 0) + ‖(h * (k - 1)) • velocitySeq h q k + q k‖ ^ 2 -
        h * (h * k) * ⟪gradient f (q k), (h * (k - 1)) • velocitySeq h q k + q k⟫_ℝ
    have hVu1 : Vunshifted 1 = 3 := by
      dsimp only [Vunshifted, h]
      rw [hq1, hp1, smul_zero, zero_add, hfq0, hgradq0, hq0_norm, he0_q0]; norm_num
    have hVu0 : Vunshifted 0 = 4 := by
      dsimp only [Vunshifted, h]
      rw [hq0, hp0, smul_zero, zero_add, hfq0, hgradq0, hq0_norm, he0_q0]; norm_num
    refine ⟨by change Vunshifted 1 - Vunshifted 0 ≠ 0; linarith, ?_⟩
    simpa only [Nat.cast_zero, zero_add] using
      hb2Lyapunov_quadObj_step_sub_eq_zero Matrix.isSymm_one e₀ 0 one_ne_zero hq 0

/-- **Non-degenerate `Fin 2` witness for the `HB2` half-step `O(1 / k^2)` rate**: with
`A = diagonal ![2, 1]`, `qStar = 0`, `fStar = 0`, `h = 1` (`h ^ 2 = 2 / L = 1`), and
`q (-1) = q 0 = e₀ + e₁`, `HB2` conserves `hb2Lyapunov` and satisfies the `O(1 / k^2)` bound
for every `k ≥ 1` with positive initial suboptimality `3 / 2 > 0`. -/
theorem exists_hb2_half_step_rate_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (qStar : EuclideanSpace ℝ (Fin 2))
      (fStar h : ℝ) (q : ℤ → EuclideanSpace ℝ (Fin 2)),
      0 < hA.posSemidef.1.maxEigenvalue ∧
      0 < h ∧ h ^ 2 = 2 / hA.posSemidef.1.maxEigenvalue ∧
      velocitySeq h q 0 = 0 ∧
      0 < quadObj A qStar fStar (q 0) - fStar ∧
      IsHB2Traj (quadObj A qStar fStar) h q ∧
      (∀ k : ℕ,
        hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q (k : ℤ) =
          hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q 0) ∧
      (∀ {k : ℕ}, 1 ≤ k →
        quadObj A qStar fStar (q (k : ℤ)) - fStar ≤
          hA.posSemidef.1.maxEigenvalue *
            hb2Lyapunov (quadObj A qStar fStar) qStar fStar h q 0 / (2 * (k : ℝ) ^ 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  let q₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let h : ℝ := 1
  let f := quadObj A 0 0
  let q : ℤ → EuclideanSpace ℝ (Fin 2) := hbIterates f 2 h q₀ q₀
  have hq : IsHB2Traj f h q :=
    (isHB2Traj_iff_isHBrTraj f h q).mpr (isHBrTraj_hbIterates _ _ _ _ _)
  have hL_eq : hA.posSemidef.1.maxEigenvalue = 2 :=
    diagonal_fin_two_maxEigenvalue (by norm_num) hA.posSemidef
  have hq0 : q 0 = q₀ := hbIterates_zero f 2 h q₀ q₀
  have hqm1 : q (-1) = q₀ := hbIterates_neg_one f 2 h q₀ q₀
  have hp0 : velocitySeq h q 0 = 0 := by simp [velocitySeq_apply, hq0, hqm1]
  have hsub0 : 0 < f (q 0) - 0 := by
    rw [hq0]; dsimp only [f, q₀]; rw [quadObj_apply]; simp only [sub_zero]
    have hAq0 : A.toEuclideanLin (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) =
        (2 : ℝ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp [A]
    rw [hAq0]
    have he01 : ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.single 1 1⟫_ℝ = 0 := by simp [EuclideanSpace.inner_single_left]
    have he10 : ⟪(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.single 0 1⟫_ℝ = 0 := by simp [EuclideanSpace.inner_single_left]
    have he00 : ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.single 0 1⟫_ℝ = 1 := by simp
    have he11 : ⟪(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace.single 1 1⟫_ℝ = 1 := by simp
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, he00, he01, he10, he11]; norm_num
  refine ⟨A, hA, 0, 0, h, q, by rw [hL_eq]; norm_num, zero_lt_one,
    by rw [hL_eq]; dsimp only [h]; norm_num, hp0, hsub0, hq,
    hb2Lyapunov_quadObj_conserved hA.isHermitian.isSymm 0 0 one_ne_zero hq,
    fun hk ↦ quadObj_sub_fStar_le_of_isHB2Traj_half_step hA.posSemidef
      (by rw [hL_eq]; norm_num) 0 0 (by rw [hL_eq]; dsimp only [h]; norm_num) hq hk⟩

end HB2WitnessesAndCounterexamples

end Papers.arxiv_2301_05799

end
