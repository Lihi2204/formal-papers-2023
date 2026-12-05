module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleni Zavrakli, Andrew Parnell, Andrew Dickson, and Subhrakanti Dey, "Data-driven Linear Quadratic
Tracking based Temperature Control of a Big Area Additive Manufacturing System", arXiv:2307.07039,
https://arxiv.org/abs/2307.07039v1. Original paper copyright (c) 2023 the authors, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_07039/README.md. -/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Algebra.Order.Star.Real

/-!
# Concrete BAAM Extruder Temperature Plant, Controllability, and Probing Stability

Six-state, seven-input discrete-time linear temperature model of the Big Area Additive Manufacturing
(BAAM) extruder system, simulation parameters, one-step reachability, controllability,
stabilizability, observability, open-loop Schur instability, and closed-loop Schur stability and
trajectory boundedness under multi-sinusoidal probing excitation from Section 6 of Zavrakli,
Parnell, Dickson, and Dey (`arXiv:2307.07039`):

1. **Concrete BAAM plant matrices and simulation parameters**: exact $6 \times 6$ state matrix
   `Papers.arxiv_2307_07039.baamStateMat` and $6 \times 7$ heater-and-motor input matrix
   `Papers.arxiv_2307_07039.baamInputMat`, strictly increasing reference vector
   `Papers.arxiv_2307_07039.baamRefVec`, generator `Papers.arxiv_2307_07039.baamRefGenMat`,
   initial state `Papers.arxiv_2307_07039.baamInitState`, positive-definite weights
   `Papers.arxiv_2307_07039.baamStateWeight` and `Papers.arxiv_2307_07039.baamInputWeight`,
   discount `Papers.arxiv_2307_07039.baamDiscount`, and horizon
   `Papers.arxiv_2307_07039.baamHorizon`.
2. **Right inverse, controllability, stabilizability, and open-loop instability**: explicit right
   inverse `Papers.arxiv_2307_07039.baamInputRightInv` (`baamInputMat * baamInputRightInv = 1`),
   surjectivity of `baamInputMat.mulVec`, one-step reachability
   `reachableSubmoduleUpTo baamStateMat baamInputMat 1 = ⊤`, Kalman controllability
   `Papers.arxiv_2307_07039.isControllable_baam`, stabilizability
   `Papers.arxiv_2307_07039.isStabilizable_baam`, identity-output observability and detectability,
   and open-loop Schur instability `Papers.arxiv_2307_07039.not_isSchurStable_baamStateMat`.
3. **Stabilizing probing gain, Schur contraction, and bounded trajectories**: row-$\ell^1$ Schur
   stability criterion `Papers.arxiv_2307_07039.isSchurStable_of_forall_sum_abs_lt_one`,
   stabilizing gain `Papers.arxiv_2307_07039.baamProbingGain`, closed-loop row-sum bound
   `≤ 1 / 2` and Schur stability `Papers.arxiv_2307_07039.isSchurStable_baamClosedLoop`,
   multi-sinusoidal `Papers.arxiv_2307_07039.baamProbingNoise` with amplitude and norm bounds,
   probing rollout `Papers.arxiv_2307_07039.probingStateTrajectory` (plus step-$0$ initialized
   `Papers.arxiv_2307_07039.initProbingStateTrajectory`), and uniform norm boundedness
   `Papers.arxiv_2307_07039.bdd_baamProbingStateTrajectory` and
   `Papers.arxiv_2307_07039.bdd_baamInitProbingStateTrajectory`.

## Main declarations

- `Papers.arxiv_2307_07039.baamStateMat`, `Papers.arxiv_2307_07039.baamInputMat`,
  `Papers.arxiv_2307_07039.baamRefVec`, `Papers.arxiv_2307_07039.strictMono_baamRefVec`,
  `Papers.arxiv_2307_07039.baamRefGenMat`, `Papers.arxiv_2307_07039.baamInitState`,
  `Papers.arxiv_2307_07039.baamStateWeight`, `Papers.arxiv_2307_07039.posDef_baamStateWeight`,
  `Papers.arxiv_2307_07039.baamInputWeight`, `Papers.arxiv_2307_07039.posDef_baamInputWeight`,
  `Papers.arxiv_2307_07039.baamDiscount`, `Papers.arxiv_2307_07039.baamDiscount_pos`,
  `Papers.arxiv_2307_07039.baamDiscount_lt_one`, `Papers.arxiv_2307_07039.baamHorizon`.
- `Papers.arxiv_2307_07039.baamInputRightInv`,
  `Papers.arxiv_2307_07039.baamInputMat_mul_baamInputRightInv`,
  `Papers.arxiv_2307_07039.mulVec_baamInputMat_surjective`,
  `Papers.arxiv_2307_07039.reachableSubmoduleUpTo_baam_one`,
  `Papers.arxiv_2307_07039.isControllable_baam`,
  `Papers.arxiv_2307_07039.isStabilizable_baam`,
  `Papers.arxiv_2307_07039.isObservable_baam_one`,
  `Papers.arxiv_2307_07039.isDetectable_baam_one`,
  `Papers.arxiv_2307_07039.not_isSchurStable_baamStateMat`.
- `Papers.arxiv_2307_07039.isSchurStable_of_forall_sum_abs_lt_one`,
  `Papers.arxiv_2307_07039.baamProbingGain`,
  `Papers.arxiv_2307_07039.sum_abs_baamClosedLoop_le_half`,
  `Papers.arxiv_2307_07039.isSchurStable_baamClosedLoop`,
  `Papers.arxiv_2307_07039.baamProbingNoise`,
  `Papers.arxiv_2307_07039.abs_baamProbingNoise_le`,
  `Papers.arxiv_2307_07039.norm_baamProbingNoise_le`,
  `Papers.arxiv_2307_07039.probingFeedbackInput`,
  `Papers.arxiv_2307_07039.probingStateTrajectory`,
  `Papers.arxiv_2307_07039.probingStateTrajectory_succ_eq`,
  `Papers.arxiv_2307_07039.norm_baamProbingStateTrajectory_le`,
  `Papers.arxiv_2307_07039.bdd_baamProbingStateTrajectory`,
  `Papers.arxiv_2307_07039.initProbingStateTrajectory`,
  `Papers.arxiv_2307_07039.bdd_baamInitProbingStateTrajectory`.

## Source correspondence

`main.tex` (`arXiv:2307.07039`):
- Section `\ref{section_model}` (`\eqref{sys1}`, lines 88–101) and Section `\ref{section results}`
  (lines 344–416, Tables `\ref{table_model_based}` and `\ref{table_data_driven}`):
  `Papers.arxiv_2307_07039.baamStateMat`, `Papers.arxiv_2307_07039.baamInputMat`,
  `Papers.arxiv_2307_07039.baamRefVec` (increasing zone ordering `![155, 160, 165, 170, 180, 190]`
  from line 368 and steady states on lines 370, 372, 475),
  `Papers.arxiv_2307_07039.baamRefGenMat`, `Papers.arxiv_2307_07039.baamInitState`,
  `Papers.arxiv_2307_07039.baamStateWeight`, `Papers.arxiv_2307_07039.baamInputWeight`,
  `Papers.arxiv_2307_07039.baamDiscount`, `Papers.arxiv_2307_07039.baamHorizon`,
  `Papers.arxiv_2307_07039.isControllable_baam`,
  `Papers.arxiv_2307_07039.isStabilizable_baam`,
  `Papers.arxiv_2307_07039.not_isSchurStable_baamStateMat`.
- Section `\ref{section results}` (`\eqref{noise_vector}`, lines 419–451):
  `Papers.arxiv_2307_07039.baamProbingNoise`, `Papers.arxiv_2307_07039.baamProbingGain`,
  `Papers.arxiv_2307_07039.isSchurStable_baamClosedLoop`,
  `Papers.arxiv_2307_07039.probingFeedbackInput`,
  `Papers.arxiv_2307_07039.probingStateTrajectory`,
  `Papers.arxiv_2307_07039.initProbingStateTrajectory`,
  `Papers.arxiv_2307_07039.bdd_baamProbingStateTrajectory`,
  `Papers.arxiv_2307_07039.bdd_baamInitProbingStateTrajectory`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07039

open Matrix
open Filter
open scoped Topology Matrix

/-! ### Section 1: Concrete BAAM extruder plant matrices and simulation parameters -/

/-- Exact $6 \times 6$ discrete-time state transition matrix $A$ of the BAAM extruder model. -/
def baamStateMat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 0.992 | 0, 1 => 0.0018
    | 1, 0 => 0.0023 | 1, 1 => 0.9919 | 1, 2 => 0.0043
    | 2, 1 => -0.0042 | 2, 2 => 1.0009 | 2, 3 => 0.0024
    | 3, 2 => 0.0013 | 3, 3 => 0.9979
    | 4, 4 => 0.9972
    | 5, 5 => 0.9953
    | _, _ => 0

/-- Entrywise `Matrix.of` characterization of `Papers.arxiv_2307_07039.baamStateMat`. -/
theorem baamStateMat_def :
    baamStateMat =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 0.992 | 0, 1 => 0.0018
        | 1, 0 => 0.0023 | 1, 1 => 0.9919 | 1, 2 => 0.0043
        | 2, 1 => -0.0042 | 2, 2 => 1.0009 | 2, 3 => 0.0024
        | 3, 2 => 0.0013 | 3, 3 => 0.9979
        | 4, 4 => 0.9972
        | 5, 5 => 0.9953
        | _, _ => 0 := rfl

/-- Exact $6 \times 7$ discrete-time input matrix $B$ of the BAAM extruder temperature model,
mapping the six heater inputs (columns $0$–$5$) and screw-motor input (column $6$) to the six
thermal cells. -/
def baamInputMat : Matrix (Fin 6) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1.0033 | 0, 6 => -0.2175
    | 1, 1 => 1.0460 | 1, 6 => -0.0788
    | 2, 2 => 1.0326 | 2, 6 => -0.0020
    | 3, 3 => 0.4798 | 3, 6 => -0.0669
    | 4, 4 => 0.8882 | 4, 6 => 0.1273
    | 5, 5 => 1.1699 | 5, 6 => -0.1792
    | _, _ => 0

/-- Entrywise `Matrix.of` characterization of `Papers.arxiv_2307_07039.baamInputMat`. -/
theorem baamInputMat_def :
    baamInputMat =
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1.0033 | 0, 6 => -0.2175
        | 1, 1 => 1.0460 | 1, 6 => -0.0788
        | 2, 2 => 1.0326 | 2, 6 => -0.0020
        | 3, 3 => 0.4798 | 3, 6 => -0.0669
        | 4, 4 => 0.8882 | 4, 6 => 0.1273
        | 5, 5 => 1.1699 | 5, 6 => -0.1792
        | _, _ => 0 := rfl

/-- Constant reference temperature vector `![155, 160, 165, 170, 180, 190]` across the six staggered
thermal zones of the BAAM extruder. -/
def baamRefVec : Fin 6 → ℝ := ![155, 160, 165, 170, 180, 190]

/-- Explicit vector literal characterization of `Papers.arxiv_2307_07039.baamRefVec`. -/
theorem baamRefVec_def : baamRefVec = ![155, 160, 165, 170, 180, 190] := rfl

/-- The six-zone target temperature profile `Papers.arxiv_2307_07039.baamRefVec` is strictly
increasing. -/
theorem strictMono_baamRefVec : StrictMono baamRefVec := by
  intro i j hij
  revert hij
  fin_cases i <;> fin_cases j <;> norm_num [baamRefVec]

/-- Reference-signal generator matrix $F = I_6$ preserving constant temperature setpoints. -/
def baamRefGenMat : Matrix (Fin 6) (Fin 6) ℝ := 1

/-- Identity characterization of `Papers.arxiv_2307_07039.baamRefGenMat`. -/
theorem baamRefGenMat_def : baamRefGenMat = 1 := rfl

@[simp, grind =]
lemma baamRefGenMat_mulVec (r : Fin 6 → ℝ) : baamRefGenMat *ᵥ r = r := one_mulVec r

/-- Uniform initial extruder temperature state $x(t_0) = (50, 50, 50, 50, 50, 50)$. -/
def baamInitState : Fin 6 → ℝ := fun _ ↦ 50

/-- Function characterization of `Papers.arxiv_2307_07039.baamInitState`. -/
theorem baamInitState_def : baamInitState = fun _ ↦ 50 := rfl

@[simp, grind =]
lemma baamInitState_apply (i : Fin 6) : baamInitState i = 50 := rfl

/-- Tracking-error state weight matrix $Q = I_6$ for the BAAM LQT performance index. -/
def baamStateWeight : Matrix (Fin 6) (Fin 6) ℝ := 1

/-- Identity characterization of `Papers.arxiv_2307_07039.baamStateWeight`. -/
theorem baamStateWeight_def : baamStateWeight = 1 := rfl

/-- Positive definiteness of `Papers.arxiv_2307_07039.baamStateWeight`. -/
theorem posDef_baamStateWeight : baamStateWeight.PosDef := PosDef.one

/-- Positive semidefiniteness of `Papers.arxiv_2307_07039.baamStateWeight`. -/
theorem posSemidef_baamStateWeight : baamStateWeight.PosSemidef := PosDef.one.posSemidef

/-- Control-effort input weight matrix $R = I_7$ for the BAAM LQT performance index. -/
def baamInputWeight : Matrix (Fin 7) (Fin 7) ℝ := 1

/-- Identity characterization of `Papers.arxiv_2307_07039.baamInputWeight`. -/
theorem baamInputWeight_def : baamInputWeight = 1 := rfl

/-- Positive definiteness of `Papers.arxiv_2307_07039.baamInputWeight`. -/
theorem posDef_baamInputWeight : baamInputWeight.PosDef := PosDef.one

/-- Positive semidefiniteness of `Papers.arxiv_2307_07039.baamInputWeight`. -/
theorem posSemidef_baamInputWeight : baamInputWeight.PosSemidef := PosDef.one.posSemidef

/-- Infinite-horizon discount factor $\gamma = 0.99$ used in the BAAM LQT simulations. -/
def baamDiscount : ℝ := 0.99

/-- Value characterization of `Papers.arxiv_2307_07039.baamDiscount`. -/
theorem baamDiscount_def : baamDiscount = 0.99 := rfl

/-- Strict positivity $0 < \gamma$ of `Papers.arxiv_2307_07039.baamDiscount`. -/
theorem baamDiscount_pos : 0 < baamDiscount := by norm_num [baamDiscount]

/-- Strict sub-unity bound $\gamma < 1$ of `Papers.arxiv_2307_07039.baamDiscount`. -/
theorem baamDiscount_lt_one : baamDiscount < 1 := by norm_num [baamDiscount]

/-- Membership of `Papers.arxiv_2307_07039.baamDiscount` in $(0, 1)$. -/
theorem baamDiscount_mem_Ioo : baamDiscount ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨baamDiscount_pos, baamDiscount_lt_one⟩

/-- Finite simulation horizon $T = 100$ for the BAAM finite-horizon LQT benchmark. -/
def baamHorizon : ℕ := 100

/-- Value characterization of `Papers.arxiv_2307_07039.baamHorizon`. -/
theorem baamHorizon_def : baamHorizon = 100 := rfl

attribute [irreducible] baamHorizon

/-- Strict positivity of `Papers.arxiv_2307_07039.baamHorizon`. -/
theorem baamHorizon_pos : 0 < baamHorizon := by rw [baamHorizon_def]; decide

/-! ### Section 2: Right inverse, controllability, stabilizability, and open-loop instability -/

/-- Explicit $7 \times 6$ right inverse of `Papers.arxiv_2307_07039.baamInputMat`, inverting the
six positive heater-diagonal entries on rows `Fin.castSucc i` ($0 \le i < 6$) and setting row $6$
to zero. -/
noncomputable def baamInputRightInv : Matrix (Fin 7) (Fin 6) ℝ :=
  Matrix.of fun k j ↦ if k = Fin.castSucc j then (baamInputMat j (Fin.castSucc j))⁻¹ else 0

/-- Entrywise `Matrix.of` characterization of `Papers.arxiv_2307_07039.baamInputRightInv`. -/
theorem baamInputRightInv_def :
    baamInputRightInv =
      Matrix.of fun k j ↦
        if k = Fin.castSucc j then (baamInputMat j (Fin.castSucc j))⁻¹ else 0 := rfl

@[simp, grind =]
lemma baamInputRightInv_castSucc_self (i : Fin 6) :
    baamInputRightInv (Fin.castSucc i) i = (baamInputMat i (Fin.castSucc i))⁻¹ := by
  simp [baamInputRightInv]

@[simp, grind =]
lemma baamInputRightInv_six (j : Fin 6) : baamInputRightInv 6 j = 0 := by
  have hne : (6 : Fin 7) ≠ Fin.castSucc j := fun h ↦ by
    have hval := congrArg Fin.val h; simp only [Fin.val_castSucc] at hval; omega
  simp [baamInputRightInv, hne]

private lemma baamInputMat_castSucc_ne_zero (i : Fin 6) :
    baamInputMat i (Fin.castSucc i) ≠ 0 := by
  fin_cases i <;> norm_num [baamInputMat]

private lemma baamInputMat_castSucc_eq_zero_of_ne {i j : Fin 6} (hij : i ≠ j) :
    baamInputMat i (Fin.castSucc j) = 0 := by
  revert hij
  fin_cases i <;> fin_cases j <;> norm_num [baamInputMat, Fin.castSucc, Fin.castAdd, Fin.castLE]

/-- `Papers.arxiv_2307_07039.baamInputRightInv` is an exact right inverse of
`Papers.arxiv_2307_07039.baamInputMat`: $B B^+ = I_6$. -/
@[simp]
theorem baamInputMat_mul_baamInputRightInv : baamInputMat * baamInputRightInv = 1 := by
  ext i j
  simp only [Matrix.mul_apply, baamInputRightInv, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; rw [one_apply_eq]; exact mul_inv_cancel₀ (baamInputMat_castSucc_ne_zero i)
  · rw [one_apply_ne hij, baamInputMat_castSucc_eq_zero_of_ne hij, zero_mul]

/-- The heater-and-motor input map `baamInputMat.mulVec : (Fin 7 → ℝ) → (Fin 6 → ℝ)` is
surjective. -/
theorem mulVec_baamInputMat_surjective : Function.Surjective baamInputMat.mulVec := fun y ↦
  ⟨baamInputRightInv *ᵥ y, by rw [mulVec_mulVec, baamInputMat_mul_baamInputRightInv, one_mulVec]⟩

/-- Every state in $\mathbb{R}^6$ is reachable from $0$ in one step for
`(baamStateMat, baamInputMat)`. -/
theorem reachableSubmoduleUpTo_baam_one :
    reachableSubmoduleUpTo baamStateMat baamInputMat 1 = ⊤ := by
  rw [reachableSubmoduleUpTo_succ, reachableSubmoduleUpTo_zero, pow_zero, Matrix.one_mul,
    bot_sup_eq, LinearMap.range_eq_top]
  exact mulVec_baamInputMat_surjective

/-- The BAAM extruder pair `(baamStateMat, baamInputMat)` is Kalman controllable over `ℝ`. -/
theorem isControllable_baam : IsControllable baamStateMat baamInputMat := by
  rw [isControllable_iff, eq_top_iff, ← reachableSubmoduleUpTo_baam_one]
  exact reachableSubmoduleUpTo_le_reachableSubmodule baamStateMat baamInputMat 1

/-- The BAAM extruder pair `(baamStateMat, baamInputMat)` is stabilizable via state feedback. -/
theorem isStabilizable_baam : IsStabilizable baamStateMat baamInputMat :=
  isControllable_baam.isStabilizable

/-- With full-state measurement $C = I_6$, `(baamStateMat, 1)` is observable over `ℝ`. -/
theorem isObservable_baam_one : IsObservable baamStateMat (1 : Matrix (Fin 6) (Fin 6) ℝ) :=
  isObservable_iff_forall_eq_zero.mpr fun _ hx ↦ by simpa using hx 0

/-- With full-state measurement $C = I_6$, `(baamStateMat, 1)` is detectable over `ℝ`. -/
theorem isDetectable_baam_one : IsDetectable baamStateMat (1 : Matrix (Fin 6) (Fin 6) ℝ) :=
  isObservable_baam_one.isDetectable

/-- The open-loop BAAM state matrix `baamStateMat` is **not** Schur stable: its coupled four-zone
barrel subblock admits a real eigenvalue $\mu \in [1, 2]$ (since $\det(I_4 - A_4) < 0 <
\det(2 I_4 - A_4)$), so unstabilized open-loop trajectories fail to decay to zero. -/
theorem not_isSchurStable_baamStateMat : ¬ baamStateMat.IsSchurStable := by
  let A₄ : Matrix (Fin 4) (Fin 4) ℝ := baamStateMat.submatrix (Fin.castAdd 2) (Fin.castAdd 2)
  let charDet : ℝ → ℝ := fun μ ↦ (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - A₄).det
  have hcont : Continuous charDet := by
    refine Continuous.matrix_det (continuous_matrix fun r s ↦ ?_)
    have hentry : (fun μ : ℝ ↦ (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - A₄) r s) =
        fun μ ↦ μ * (1 : Matrix (Fin 4) (Fin 4) ℝ) r s - A₄ r s := by ext μ; simp
    exact hentry ▸ (continuous_id.mul continuous_const).sub continuous_const
  have hdet1 : charDet 1 < 0 := by
    dsimp only [charDet, A₄]; rw [det_succ_row_zero]
    simp only [Fin.sum_univ_four, det_fin_three, submatrix_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply]
    norm_num [Fin.succAbove, Fin.lt_def, Fin.castAdd, Fin.castLE, baamStateMat]
  have hdet2 : 0 < charDet 2 := by
    dsimp only [charDet, A₄]; rw [det_succ_row_zero]
    simp only [Fin.sum_univ_four, det_fin_three, submatrix_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply]
    norm_num [Fin.succAbove, Fin.lt_def, Fin.castAdd, Fin.castLE, baamStateMat]
  obtain ⟨μ, hμIcc, hμdet⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn ⟨hdet1.le, hdet2.le⟩
  obtain ⟨v₄, hv₄_ne, hv₄_ker⟩ := exists_mulVec_eq_zero_iff.mpr hμdet
  have hA₄v : A₄ *ᵥ v₄ = μ • v₄ := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv₄_ker; exact hv₄_ker.symm
  let v : Fin 6 → ℝ := fun i ↦
    match i.1 with | 0 => v₄ 0 | 1 => v₄ 1 | 2 => v₄ 2 | 3 => v₄ 3 | _ => 0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₄_ne
  simp only [Pi.zero_apply] at hi₀
  let j₀ : Fin 6 := Fin.castAdd 2 i₀
  have hvj₀ : v j₀ ≠ 0 := by fin_cases i₀ <;> simpa [v, j₀, Fin.castAdd, Fin.castLE] using hi₀
  have hrow : ∀ r : Fin 4, (baamStateMat *ᵥ v) (Fin.castAdd 2 r) = (μ • v) (Fin.castAdd 2 r) := by
    intro r
    have hr := congrFun hA₄v r
    simp only [A₄, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_six, submatrix_apply,
      Pi.smul_apply, smul_eq_mul, v] at hr ⊢
    fin_cases r <;> (norm_num [Fin.castAdd, Fin.castLE, baamStateMat] at hr ⊢; linarith)
  have hAv : baamStateMat *ᵥ v = μ • v := by
    ext i; fin_cases i
    · exact hrow 0
    · exact hrow 1
    · exact hrow 2
    · exact hrow 3
    · simp only [mulVec, dotProduct, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul, v]
      norm_num [baamStateMat]
    · simp only [mulVec, dotProduct, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul, v]
      norm_num [baamStateMat]
  have hpow : ∀ k : ℕ, (baamStateMat ^ k) *ᵥ v = (μ ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, pow_succ]
  intro hschur
  have hcont_eval : Continuous fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ (M *ᵥ v) j₀ := by fun_prop
  have hlim_vec : Tendsto (fun k : ℕ ↦ ((baamStateMat ^ k) *ᵥ v) j₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mulVec, Pi.zero_apply] using
      (hcont_eval.tendsto 0).comp (isSchurStable_iff.mp hschur)
  have hlim_pow : Tendsto (fun k : ℕ ↦ μ ^ k) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ μ ^ k * v j₀) atTop (𝓝 0) :=
      hlim_vec.congr fun k ↦ by simp [hpow k]
    simpa [hvj₀] using hmul.mul_const (v j₀)⁻¹
  linarith [ge_of_tendsto' hlim_pow fun k ↦ one_le_pow₀ hμIcc.1]

/-! ### Section 3: Stabilizing probing gain, Schur contraction, and trajectory boundedness -/

section RowSumContraction

private lemma norm_mulVec_le_of_forall_sum_abs_le {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix n m ℝ} {q : ℝ} (hq : 0 ≤ q) (hB : ∀ i : n, ∑ j : m, |B i j| ≤ q) (v : m → ℝ) :
    ‖B *ᵥ v‖ ≤ q * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hq (norm_nonneg v))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc |∑ j : m, B i j * v j|
      ≤ ∑ j : m, |B i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : m, |B i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : m, |B i j| * ‖v‖ := by
        gcongr with j; simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
    _ = (∑ j : m, |B i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ q * ‖v‖ := mul_le_mul_of_nonneg_right (hB i) (norm_nonneg v)

private lemma norm_pow_mulVec_le_of_forall_sum_abs_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {q : ℝ} (hq : 0 ≤ q) (hM : ∀ i : n, ∑ j : n, |M i j| ≤ q)
    (k : ℕ) (v : n → ℝ) :
    ‖(M ^ k) *ᵥ v‖ ≤ q ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
    exact (norm_mulVec_le_of_forall_sum_abs_le hq hM _).trans (mul_le_mul_of_nonneg_left ih hq)

/-- **Row-$\ell^1$ contraction criterion for discrete-time Schur stability**: if every row of a
real square matrix `M` has absolute entry sum strictly less than `1`, then `M` is Schur stable. -/
theorem isSchurStable_of_forall_sum_abs_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : ∀ i : n, ∑ j : n, |M i j| < 1) :
    M.IsSchurStable := by
  by_cases hne : Nonempty n
  · have := hne
    obtain ⟨i₀⟩ := hne
    let q : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : n ↦ ∑ j : n, |M i j|
    have hle_q : ∀ i : n, ∑ j : n, |M i j| ≤ q := fun i ↦
      Finset.le_sup' (fun r : n ↦ ∑ j : n, |M r j|) (Finset.mem_univ i)
    have hq_nonneg : 0 ≤ q := (Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i₀ j)).trans (hle_q i₀)
    have hq_lt_one : q < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hM i
    rw [isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hej_norm : ‖(Pi.single j 1 : n → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ ?_
      by_cases hrj : r = j <;> simp [hrj]
    have hentry : ∀ k : ℕ, ‖(M ^ k) i j‖ ≤ q ^ k := fun k ↦ by
      have hcol : ((M ^ k) *ᵥ Pi.single j 1) i = (M ^ k) i j := by simp
      calc ‖(M ^ k) i j‖
          = ‖((M ^ k) *ᵥ Pi.single j 1) i‖ := by rw [hcol]
        _ ≤ ‖(M ^ k) *ᵥ Pi.single j 1‖ := norm_le_pi_norm _ i
        _ ≤ q ^ k * ‖(Pi.single j 1 : n → ℝ)‖ :=
            norm_pow_mulVec_le_of_forall_sum_abs_le hq_nonneg hle_q k _
        _ ≤ q ^ k * 1 := mul_le_mul_of_nonneg_left hej_norm (pow_nonneg hq_nonneg k)
        _ = q ^ k := mul_one _
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hentry
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one))
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact isSchurStable_of_isEmpty M

end RowSumContraction

/-- Exact $7 \times 6$ stabilizing feedback gain matrix $K$ used during BAAM probing-noise data
generation. -/
def baamProbingGain : Matrix (Fin 7) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => match j.1 with
      | 0 => 0.7395 | 1 => -0.0076 | 2 => -0.0003 | 3 => -0.0264 | 4 => 0.0194 | _ => -0.0170
    | 1 => match j.1 with
      | 0 => -0.0076 | 1 => 0.7430 | 2 => 0.0031 | 3 => -0.0093 | 4 => 0.0068 | _ => -0.0060
    | 2 => match j.1 with
      | 0 => -0.0003 | 1 => -0.0033 | 2 => 0.7599 | 3 => 0.0021 | 4 => 0.0002 | _ => -0.0002
    | 3 => match j.1 with
      | 0 => -0.0126 | 1 => -0.0042 | 2 => 0.0016 | 3 => 1.0971 | 4 => 0.0092 | _ => -0.0079
    | 4 => match j.1 with
      | 0 => 0.0171 | 1 => 0.0058 | 2 => 0.0002 | 3 => 0.0170 | 4 => 0.8179 | _ => 0.0108
    | 5 => match j.1 with
      | 0 => -0.0198 | 1 => -0.0067 | 2 => -0.0002 | 3 => -0.0193 | 4 => 0.0143 | _ => 0.6823
    | _ => match j.1 with
      | 0 => -0.1525 | 1 => -0.0519 | 2 => -0.0018 | 3 => -0.1412 | 4 => 0.1091 | _ => -0.0977

/-- Entrywise `Matrix.of` characterization of `Papers.arxiv_2307_07039.baamProbingGain`. -/
theorem baamProbingGain_def :
    baamProbingGain =
      Matrix.of fun i j ↦
        match i.1 with
        | 0 => match j.1 with
          | 0 => 0.7395 | 1 => -0.0076 | 2 => -0.0003 | 3 => -0.0264 | 4 => 0.0194 | _ => -0.0170
        | 1 => match j.1 with
          | 0 => -0.0076 | 1 => 0.7430 | 2 => 0.0031 | 3 => -0.0093 | 4 => 0.0068 | _ => -0.0060
        | 2 => match j.1 with
          | 0 => -0.0003 | 1 => -0.0033 | 2 => 0.7599 | 3 => 0.0021 | 4 => 0.0002 | _ => -0.0002
        | 3 => match j.1 with
          | 0 => -0.0126 | 1 => -0.0042 | 2 => 0.0016 | 3 => 1.0971 | 4 => 0.0092 | _ => -0.0079
        | 4 => match j.1 with
          | 0 => 0.0171 | 1 => 0.0058 | 2 => 0.0002 | 3 => 0.0170 | 4 => 0.8179 | _ => 0.0108
        | 5 => match j.1 with
          | 0 => -0.0198 | 1 => -0.0067 | 2 => -0.0002 | 3 => -0.0193 | 4 => 0.0143 | _ => 0.6823
        | _ => match j.1 with
          | 0 => -0.1525 | 1 => -0.0519 | 2 => -0.0018
          | 3 => -0.1412 | 4 => 0.1091 | _ => -0.0977 := rfl

private lemma baamInputMat_mul_apply {n : Type*} (M : Matrix (Fin 7) n ℝ) (i : Fin 6) (j : n) :
    (baamInputMat * M) i j =
      baamInputMat i (Fin.castSucc i) * M (Fin.castSucc i) j + baamInputMat i 6 * M 6 j := by
  fin_cases i <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_seven]
      norm_num [Fin.castSucc, Fin.castAdd, Fin.castLE, baamInputMat]

/-- Every row of the closed-loop BAAM matrix `baamStateMat - baamInputMat * baamProbingGain` has
$\ell^1$ norm at most $1 / 2$ (specifically bounded by $0.4737211 \le 0.5$). -/
theorem sum_abs_baamClosedLoop_le_half (i : Fin 6) :
    ∑ j : Fin 6, |(baamStateMat - baamInputMat * baamProbingGain) i j| ≤ 1 / 2 := by
  fin_cases i <;>
    · simp only [Fin.sum_univ_six, Matrix.sub_apply, baamInputMat_mul_apply]
      norm_num [Fin.castSucc, Fin.castAdd, Fin.castLE, baamStateMat, baamInputMat, baamProbingGain]

/-- The closed-loop BAAM matrix `baamStateMat - baamInputMat * baamProbingGain` is Schur stable. -/
theorem isSchurStable_baamClosedLoop :
    (baamStateMat - baamInputMat * baamProbingGain).IsSchurStable :=
  isSchurStable_of_forall_sum_abs_lt_one fun i ↦
    (sum_abs_baamClosedLoop_le_half i).trans_lt (by norm_num)

/-- Multi-sinusoidal seven-channel probing excitation vector $\omega_{\mathrm{pr}}(t) \in
\mathbb{R}^7$ parameterized by offset vector $\omega_1$ and frequency vectors
$\omega_2, \dots, \omega_8 \in \mathbb{R}^7$. -/
noncomputable def baamProbingNoise (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ : Fin 7 → ℝ) (t : ℕ) : Fin 7 → ℝ :=
  fun j ↦
    ω₁ j + 10 * Real.sin (ω₂ j * Real.pi * t / 5) + 8 * Real.sin (2 * ω₃ j * Real.pi * t / 5) +
      7 * Real.sin (3 * ω₄ j * Real.pi * t / 5) + 6 * Real.sin (4 * ω₅ j * Real.pi * t / 5) +
      4 * Real.sin (5 * ω₆ j * Real.pi * t / 5) + 3 * Real.sin (6 * ω₇ j * Real.pi * t / 5) +
      0.5 * Real.sin (7 * ω₈ j * Real.pi * t / 5)

/-- Function characterization of `Papers.arxiv_2307_07039.baamProbingNoise`. -/
theorem baamProbingNoise_def (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ : Fin 7 → ℝ) (t : ℕ) :
    baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ t =
      fun j ↦
        ω₁ j + 10 * Real.sin (ω₂ j * Real.pi * t / 5) + 8 * Real.sin (2 * ω₃ j * Real.pi * t / 5) +
          7 * Real.sin (3 * ω₄ j * Real.pi * t / 5) + 6 * Real.sin (4 * ω₅ j * Real.pi * t / 5) +
          4 * Real.sin (5 * ω₆ j * Real.pi * t / 5) + 3 * Real.sin (6 * ω₇ j * Real.pi * t / 5) +
          0.5 * Real.sin (7 * ω₈ j * Real.pi * t / 5) := rfl

@[simp, grind =]
lemma baamProbingNoise_apply (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ : Fin 7 → ℝ) (t : ℕ) (j : Fin 7) :
    baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ t j =
      ω₁ j + 10 * Real.sin (ω₂ j * Real.pi * t / 5) + 8 * Real.sin (2 * ω₃ j * Real.pi * t / 5) +
        7 * Real.sin (3 * ω₄ j * Real.pi * t / 5) + 6 * Real.sin (4 * ω₅ j * Real.pi * t / 5) +
        4 * Real.sin (5 * ω₆ j * Real.pi * t / 5) + 3 * Real.sin (6 * ω₇ j * Real.pi * t / 5) +
        0.5 * Real.sin (7 * ω₈ j * Real.pi * t / 5) := rfl

private lemma abs_add_mul_sin_add_le {a c θ d B : ℝ} (hc : 0 ≤ c) (ha : |a| + (c + d) ≤ B) :
    |a + c * Real.sin θ| + d ≤ B := by
  have h1 : |a + c * Real.sin θ| ≤ |a| + |c * Real.sin θ| := abs_add_le _ _
  have h2 : |c * Real.sin θ| ≤ c := by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_of_le_one_right hc (Real.abs_sin_le_one θ)
  linarith

/-- Pointwise amplitude bound on `Papers.arxiv_2307_07039.baamProbingNoise`: since
$10 + 8 + 7 + 6 + 4 + 3 + 0.5 = 38.5$, every channel $j$ satisfies
$|\omega_{\mathrm{pr}}(t)_j| \le |\omega_{1,j}| + 38.5$. -/
theorem abs_baamProbingNoise_le (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ : Fin 7 → ℝ) (t : ℕ) (j : Fin 7) :
    |baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ t j| ≤ |ω₁ j| + 38.5 := by
  rw [baamProbingNoise_apply, ← add_zero |ω₁ j + _ + _ + _ + _ + _ + _ + _|]
  iterate 7 refine abs_add_mul_sin_add_le (by norm_num) ?_
  linarith

/-- Uniform $\ell^\infty$ norm bound on `Papers.arxiv_2307_07039.baamProbingNoise`:
$\|\omega_{\mathrm{pr}}(t)\| \le \|\omega_1\| + 38.5$ for all $t \in \mathbb{N}$. -/
theorem norm_baamProbingNoise_le (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ : Fin 7 → ℝ) (t : ℕ) :
    ‖baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ t‖ ≤ ‖ω₁‖ + 38.5 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs]
  have hj : |ω₁ j| ≤ ‖ω₁‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₁ j
  linarith [abs_baamProbingNoise_le ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ t j]

section ProbingRollout

variable {n m : Type*} [Fintype n]

/-- Stabilizing linear state-feedback control law with additive probing excitation:
$u(t) = -K x + w(t)$. -/
def probingFeedbackInput (K : Matrix m n ℝ) (w : ℕ → m → ℝ) (x : n → ℝ) (t : ℕ) : m → ℝ :=
  -(K *ᵥ x) + w t

/-- Function characterization of `Papers.arxiv_2307_07039.probingFeedbackInput`. -/
theorem probingFeedbackInput_def (K : Matrix m n ℝ) (w : ℕ → m → ℝ) (x : n → ℝ) (t : ℕ) :
    probingFeedbackInput K w x t = -(K *ᵥ x) + w t := rfl

@[simp, grind =]
lemma probingFeedbackInput_apply (K : Matrix m n ℝ) (w : ℕ → m → ℝ) (x : n → ℝ) (t : ℕ)
    (j : m) :
    probingFeedbackInput K w x t j = -(K *ᵥ x) j + w t j := rfl

variable [Fintype m]

/-- Closed-loop state trajectory under stabilizing feedback plus probing excitation
$u(t) = -K x(t) + w(t)$, defined recursively by $x(0) = x_0$ and
$x(t + 1) = A x(t) + B (-K x(t) + w(t))$. -/
def probingStateTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (w : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 =>
      A *ᵥ probingStateTrajectory A B K x₀ w t +
        B *ᵥ (-(K *ᵥ probingStateTrajectory A B K x₀ w t) + w t)

/-- Structural `Nat.rec` characterization of
`Papers.arxiv_2307_07039.probingStateTrajectory`. -/
theorem probingStateTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (w : ℕ → m → ℝ) :
    probingStateTrajectory A B K x₀ w =
      Nat.rec x₀ (fun t xt ↦ A *ᵥ xt + B *ᵥ (-(K *ᵥ xt) + w t)) := by
  funext t; induction t with | zero => rfl | succ t ih => simp only [probingStateTrajectory, ih]

@[simp, grind =]
lemma probingStateTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (w : ℕ → m → ℝ) :
    probingStateTrajectory A B K x₀ w 0 = x₀ := rfl

@[simp, grind =]
lemma probingStateTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (w : ℕ → m → ℝ) (t : ℕ) :
    probingStateTrajectory A B K x₀ w (t + 1) =
      A *ᵥ probingStateTrajectory A B K x₀ w t +
        B *ᵥ (-(K *ᵥ probingStateTrajectory A B K x₀ w t) + w t) := rfl

/-- `Papers.arxiv_2307_07039.probingStateTrajectory` coincides with `Matrix.controlTrajectory`
driven by the online feedback sequence
`t ↦ probingFeedbackInput K w (probingStateTrajectory A B K x₀ w t) t`. -/
theorem controlTrajectory_probingFeedbackInput (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) (w : ℕ → m → ℝ) (t : ℕ) :
    controlTrajectory A B x₀
      (fun k ↦ probingFeedbackInput K w (probingStateTrajectory A B K x₀ w k) k) t =
      probingStateTrajectory A B K x₀ w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [controlTrajectory_succ, probingStateTrajectory_succ, ih, probingFeedbackInput_def]

/-- Affine closed-loop transition identity for
`Papers.arxiv_2307_07039.probingStateTrajectory`: $x(t + 1) = (A - B K) x(t) + B w(t)$. -/
theorem probingStateTrajectory_succ_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) (w : ℕ → m → ℝ) (t : ℕ) :
    probingStateTrajectory A B K x₀ w (t + 1) =
      (A - B * K) *ᵥ probingStateTrajectory A B K x₀ w t + B *ᵥ w t := by
  rw [probingStateTrajectory_succ, mulVec_add, mulVec_neg, sub_mulVec, mulVec_mulVec,
    sub_eq_add_neg, add_assoc]

/-- Variant probing trajectory applying an explicit initial input $u_0$ at $t = 0$ (such as
$u(0) = \omega_1$) and stabilizing probing feedback $u(t) = -K x(t) + w(t)$ for all $t \ge 1$. -/
def initProbingStateTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (u₀ : m → ℝ) (w : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => probingStateTrajectory A B K (A *ᵥ x₀ + B *ᵥ u₀) (fun k ↦ w (k + 1)) t

/-- Structural `Nat.casesOn` characterization of
`Papers.arxiv_2307_07039.initProbingStateTrajectory`. -/
theorem initProbingStateTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (u₀ : m → ℝ) (w : ℕ → m → ℝ) (t : ℕ) :
    initProbingStateTrajectory A B K x₀ u₀ w t =
      match t with
      | 0 => x₀
      | k + 1 => probingStateTrajectory A B K (A *ᵥ x₀ + B *ᵥ u₀) (fun j ↦ w (j + 1)) k := by
  cases t <;> rfl

@[simp, grind =]
lemma initProbingStateTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (u₀ : m → ℝ) (w : ℕ → m → ℝ) :
    initProbingStateTrajectory A B K x₀ u₀ w 0 = x₀ := rfl

@[simp, grind =]
lemma initProbingStateTrajectory_one (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x₀ : n → ℝ) (u₀ : m → ℝ) (w : ℕ → m → ℝ) :
    initProbingStateTrajectory A B K x₀ u₀ w 1 = A *ᵥ x₀ + B *ᵥ u₀ := rfl

/-- For every step $t + 1 \ge 1$, `Papers.arxiv_2307_07039.initProbingStateTrajectory` evolves
under the probing feedback law $u(t + 1) = -K x(t + 1) + w(t + 1)$. -/
theorem initProbingStateTrajectory_succ_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x₀ : n → ℝ) (u₀ : m → ℝ) (w : ℕ → m → ℝ) (t : ℕ) :
    initProbingStateTrajectory A B K x₀ u₀ w (t + 2) =
      A *ᵥ initProbingStateTrajectory A B K x₀ u₀ w (t + 1) +
        B *ᵥ probingFeedbackInput K w
          (initProbingStateTrajectory A B K x₀ u₀ w (t + 1)) (t + 1) := rfl

private lemma norm_probingStateTrajectory_le_of_rowSum {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {K : Matrix m n ℝ} {q D : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hD : 0 ≤ D)
    (hCL : ∀ i : n, ∑ j : n, |(A - B * K) i j| ≤ q)
    (x₀ : n → ℝ) {w : ℕ → m → ℝ} (hw : ∀ t : ℕ, ‖B *ᵥ w t‖ ≤ D) (t : ℕ) :
    ‖probingStateTrajectory A B K x₀ w t‖ ≤ ‖x₀‖ + D / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction t with
  | zero =>
    simp only [probingStateTrajectory_zero]; linarith [div_nonneg hD h1q.le]
  | succ t ih =>
    rw [probingStateTrajectory_succ_eq]
    calc ‖(A - B * K) *ᵥ probingStateTrajectory A B K x₀ w t + B *ᵥ w t‖
        ≤ ‖(A - B * K) *ᵥ probingStateTrajectory A B K x₀ w t‖ + ‖B *ᵥ w t‖ := norm_add_le _ _
      _ ≤ q * ‖probingStateTrajectory A B K x₀ w t‖ + D :=
          add_le_add (norm_mulVec_le_of_forall_sum_abs_le hq0 hCL _) (hw t)
      _ ≤ q * (‖x₀‖ + D / (1 - q)) + D :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih hq0) D
      _ = q * ‖x₀‖ + D / (1 - q) := by
          have hident : q * (D / (1 - q)) + D = D / (1 - q) := by field_simp [h1q.ne']; ring
          linarith
      _ ≤ ‖x₀‖ + D / (1 - q) := by linarith [mul_le_mul_of_nonneg_right hq1.le (norm_nonneg x₀)]

end ProbingRollout

private lemma sum_abs_baamInputMat_le (i : Fin 6) :
    ∑ k : Fin 7, |baamInputMat i k| ≤ 3 / 2 := by
  fin_cases i <;> (simp only [Fin.sum_univ_seven]; norm_num [baamInputMat])

/-- Explicit uniform $\ell^\infty$ state bound along the BAAM probing trajectory: for every initial
state `x₀` and all offset/frequency vectors `ω₁, …, ω₈`,
`‖probingStateTrajectory baamStateMat baamInputMat baamProbingGain x₀
  (baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈) t‖ ≤ ‖x₀‖ + 3 * ‖ω₁‖ + 115.5`
for all $t \in \mathbb{N}$. -/
theorem norm_baamProbingStateTrajectory_le (x₀ : Fin 6 → ℝ)
    (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ : Fin 7 → ℝ) (t : ℕ) :
    ‖probingStateTrajectory baamStateMat baamInputMat baamProbingGain x₀
      (baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈) t‖ ≤ ‖x₀‖ + 3 * ‖ω₁‖ + 115.5 := by
  let w := baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈
  let D : ℝ := (3 / 2) * (‖ω₁‖ + 38.5)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hw : ∀ k : ℕ, ‖baamInputMat *ᵥ w k‖ ≤ D := fun k ↦
    (norm_mulVec_le_of_forall_sum_abs_le (by norm_num) sum_abs_baamInputMat_le (w k)).trans
      (mul_le_mul_of_nonneg_left (norm_baamProbingNoise_le ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ k) (by norm_num))
  have hbd := norm_probingStateTrajectory_le_of_rowSum (q := 1 / 2) (D := D)
    (by norm_num) (by norm_num) hD sum_abs_baamClosedLoop_le_half x₀ hw t
  calc ‖probingStateTrajectory baamStateMat baamInputMat baamProbingGain x₀ w t‖
      ≤ ‖x₀‖ + D / (1 - 1 / 2) := hbd
    _ = ‖x₀‖ + 3 * ‖ω₁‖ + 115.5 := by dsimp [D]; ring

/-- **Uniform boundedness of the BAAM probing trajectory**: for every initial state
`x₀ : Fin 6 → ℝ` and all realization vectors `ω₁, …, ω₈ : Fin 7 → ℝ`, there exists `M ≥ 0`
bounding the state norm at every time step `t : ℕ`. -/
theorem bdd_baamProbingStateTrajectory (x₀ : Fin 6 → ℝ)
    (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ : Fin 7 → ℝ) :
    ∃ M ≥ 0, ∀ t : ℕ,
      ‖probingStateTrajectory baamStateMat baamInputMat baamProbingGain x₀
        (baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈) t‖ ≤ M :=
  ⟨‖x₀‖ + 3 * ‖ω₁‖ + 115.5, by positivity,
    norm_baamProbingStateTrajectory_le x₀ ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈⟩

/-- **Uniform boundedness of the BAAM probing trajectory with open-loop initial step
$u(0) = \omega_1$**: for every initial state `x₀ : Fin 6 → ℝ` and all realization vectors
`ω₁, …, ω₈ : Fin 7 → ℝ`, the trajectory initialized with $u(0) = \omega_1$ and driven by
$u(t) = -K x(t) + \omega_{\mathrm{pr}}(t)$ for $t \ge 1$ is uniformly bounded for all $t \in
\mathbb{N}$. -/
theorem bdd_baamInitProbingStateTrajectory (x₀ : Fin 6 → ℝ)
    (ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ : Fin 7 → ℝ) :
    ∃ M ≥ 0, ∀ t : ℕ,
      ‖initProbingStateTrajectory baamStateMat baamInputMat baamProbingGain x₀ ω₁
        (baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈) t‖ ≤ M := by
  let w := baamProbingNoise ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈
  let x₁ : Fin 6 → ℝ := baamStateMat *ᵥ x₀ + baamInputMat *ᵥ ω₁
  let D : ℝ := (3 / 2) * (‖ω₁‖ + 38.5)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hw_shift : ∀ k : ℕ, ‖baamInputMat *ᵥ w (k + 1)‖ ≤ D := fun k ↦
    (norm_mulVec_le_of_forall_sum_abs_le (by norm_num) sum_abs_baamInputMat_le (w (k + 1))).trans
      (mul_le_mul_of_nonneg_left (norm_baamProbingNoise_le ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ (k + 1))
        (by norm_num))
  let M₁ : ℝ := ‖x₁‖ + D / (1 - 1 / 2)
  refine ⟨max ‖x₀‖ M₁, le_max_of_le_left (norm_nonneg x₀), fun t ↦ ?_⟩
  cases t with
  | zero => exact le_max_left _ _
  | succ k =>
    exact (norm_probingStateTrajectory_le_of_rowSum (q := 1 / 2) (D := D)
      (by norm_num) (by norm_num) hD sum_abs_baamClosedLoop_le_half x₁ hw_shift k).trans
      (le_max_right _ _)

end Papers.arxiv_2307_07039
