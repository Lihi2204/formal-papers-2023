module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_12168.TriangleSupport
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Fixed-Ellipsoid Triangle Algorithm and Complexity Bounds

Formalization of Section 4.2 of Chun Lau and Bahman Kalantari, *"On the Performance of a Novel
Class of Linear System Solvers and Comparison with State-of-The-Art Algorithms"*
(`arXiv:2304.12168v1`), under standard Lean axioms: contraction geometry for strict and ordinary
ellipsoid pivots, `IsTAFixedStopped`, `taFixedStep`, `taFixedSeq`, `O(ρ^2 ‖A‖^2 / ε^2)` and
`O(ρ^2 ‖A‖^2 / δ_ρ^2)` termination, ordinary-pivot `taOrdFixedSeq`, interior-ball linear
convergence `O((ρ ‖A‖ / ρ_b)^2 ln(‖b‖ / ε))`, and `Fin 2` counterexample witnesses.

## Main declarations

- `IsStrictEllipsoidPivot.norm_sub_taNextIterate_sq_le`,
  `IsStrictEllipsoidPivot.inv_norm_sub_sq_add_le`, `IsEllipsoidPivot.half_norm_sub_sq_le_inner`,
  `closedBall_subset_ellipsoid_of_ball_subset_interior`.
- `IsTAFixedStopped`, `taFixedStep`, `taFixedSeq`, `exists_taFixedSeq_stopped`,
  `exists_taFixedSeq_stopped_le_infDist`, `taOrdFixedSeq`,
  `exists_taOrdFixedSeq_approxSol_or_ellipsoidWitness`,
  `exists_taFixedSeq_stopped_of_closedBall_subset`,
  `exists_taFixedSeq_stopped_of_ball_subset_interior`,
  `exists_taFixedSeq_strictPivotWitness_gt_two_infDist`, `exists_taFixedSeq_approxNormalSol_only`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section 4.2 (`\label{2.1}`,
  Algorithm 2, Proposition 3 `\label{propxTA}`, Remark 3, Theorem 7 `\label{thm2pTA}`, Remark 4).

## Formalization notes

- **Section 4.2**: Witness bound is `≤` when solvable
  (`TriangleSupport.lean`); strict-pivot Algorithm 2 can output `‖b - b'‖ > 2 δ_ρ`
  (`exists_taFixedSeq_strictPivotWitness_gt_two_infDist`) or stop via `IsApproxNormalSol` when
  `0 < ε'` (`exists_taFixedSeq_approxNormalSol_only`), whereas ordinary-pivot `taOrdFixedSeq`
  achieves `δ_ρ ≤ ‖b - b'‖ < 2 δ_ρ` (`exists_taOrdFixedSeq_approxSol_or_ellipsoidWitness`).
-/

public section
namespace Papers.arxiv_2304_12168
open Matrix
open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

private lemma inv_add_inv_le_inv_of_le_mul_one_sub {R R' D : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (hD : 0 < D) (hle : R' ≤ R * (1 - R / D)) : R⁻¹ + D⁻¹ ≤ R'⁻¹ := by
  have hprod : (R⁻¹ + D⁻¹) * R' ≤ 1 := by
    calc (R⁻¹ + D⁻¹) * R' ≤ (R⁻¹ + D⁻¹) * (R * (1 - R / D)) :=
          mul_le_mul_of_nonneg_left hle (add_nonneg (inv_nonneg.mpr hR.le) (inv_nonneg.mpr hD.le))
      _ = 1 - (R / D) ^ 2 := by have hR0 := hR.ne'; have hD0 := hD.ne'; field_simp; ring
      _ ≤ 1 := by nlinarith [sq_nonneg (R / D)]
  calc R⁻¹ + D⁻¹ = (R⁻¹ + D⁻¹) * R' * R'⁻¹ := by rw [mul_inv_cancel_right₀ hR'.ne']
    _ ≤ 1 * R'⁻¹ := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hR'.le)
    _ = R'⁻¹ := one_mul _
private lemma lt_div_sq_of_inv_sq_step {E : Type*} [NormedAddCommGroup E] {y : ℕ → E} {b : E}
    {D τ : ℝ} {N : ℕ} (hD : 0 < D) (hτ : 0 < τ) (hb : b ≠ y 0)
    (hstep : ∀ j < N, (‖b - y j‖ ^ 2)⁻¹ + D⁻¹ ≤ (‖b - y (j + 1)‖ ^ 2)⁻¹)
    (hN : τ ≤ ‖b - y N‖) : (N : ℝ) < D / τ ^ 2 := by
  have hacc : ∀ k ≤ N, (‖b - y 0‖ ^ 2)⁻¹ + (k : ℝ) / D ≤ (‖b - y k‖ ^ 2)⁻¹ := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' := ih (Nat.le_of_succ_le hk); have hs := hstep k (Nat.lt_of_succ_le hk)
      rw [Nat.cast_add, Nat.cast_one, add_div, one_div]; linarith
  have hinv_le := inv_anti₀ (sq_pos_of_pos hτ) ((sq_le_sq₀ hτ.le (norm_nonneg _)).mpr hN)
  have hdiv_lt : (N : ℝ) / D < (τ ^ 2)⁻¹ := by
    linarith [hacc N le_rfl, inv_pos.mpr (sq_pos_of_pos (norm_sub_pos_iff.mpr hb))]
  have hmul := (div_lt_iff₀ hD).mp hdiv_lt; rwa [inv_mul_eq_div] at hmul
private lemma not_lt_div_of_floor_succ {N : ℕ} {X : ℝ} (hN : N = ⌊X⌋₊ + 1) (h : (N : ℝ) < X) :
    False := by
  rw [hN, Nat.cast_add, Nat.cast_one] at h; linarith [Nat.lt_floor_add_one X]

section ContractionGeometry
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
private lemma four_mul_sq_mul_l2_opNorm_sq_pos {A : Matrix m n ℝ} {ρ : ℝ}
    {y z : EuclideanSpace ℝ m} (hy : y ∈ ellipsoid A ρ) (hz : z ∈ ellipsoid A ρ) (hne : y ≠ z) :
    0 < 4 * ρ ^ 2 * ‖A‖ ^ 2 := by
  have hd := norm_sub_le_two_mul_l2_opNorm_mul_of_mem_ellipsoid hy hz
  linarith [sq_pos_of_pos ((norm_sub_pos_iff.mpr hne).trans_le hd),
    show (2 * ‖A‖ * ρ) ^ 2 = 4 * ρ ^ 2 * ‖A‖ ^ 2 by ring]
private lemma norm_sub_sq_le_four_mul_sq {A : Matrix m n ℝ} {ρ : ℝ} {y z : EuclideanSpace ℝ m}
    (hy : y ∈ ellipsoid A ρ) (hz : z ∈ ellipsoid A ρ) : ‖y - z‖ ^ 2 ≤ 4 * ρ ^ 2 * ‖A‖ ^ 2 := by
  have hd := norm_sub_le_two_mul_l2_opNorm_mul_of_mem_ellipsoid hy hz
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hd)).mpr hd).trans_eq (by ring)
/-- Squared-residual contraction at a strict ellipsoid pivot `v`. -/
theorem IsStrictEllipsoidPivot.norm_sub_taNextIterate_sq_le {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (hpiv : IsStrictEllipsoidPivot A ρ b b' v)
    (hb' : b' ∈ ellipsoid A ρ) (hne : b' ≠ b) : ‖b - taNextIterate b b' v‖ ^ 2 ≤
      ‖b - b'‖ ^ 2 * (1 - ‖b - b'‖ ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2)) := by
  have hL_pos : 0 < ‖v - b'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr (hpiv.ne_iterate hne))
  have hdiv : (‖b - b'‖ ^ 2) ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2) ≤ ⟪b - b', v - b'⟫_ℝ ^ 2 / ‖v - b'‖ ^ 2 :=
    (div_le_div_of_nonneg_left (sq_nonneg _) hL_pos
      (norm_sub_sq_le_four_mul_sq hpiv.mem_ellipsoid hb')).trans
      (div_le_div_of_nonneg_right ((sq_le_sq₀ (sq_nonneg _)
        ((sq_nonneg _).trans hpiv.norm_sub_sq_le_inner)).mpr hpiv.norm_sub_sq_le_inner) hL_pos.le)
  rw [hpiv.norm_sub_taNextIterate_sq hne]
  linarith [show ‖b - b'‖ ^ 2 * (1 - ‖b - b'‖ ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2)) =
    ‖b - b'‖ ^ 2 - (‖b - b'‖ ^ 2) ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2) by ring]
/-- Reciprocal squared-residual progress at a strict ellipsoid pivot `v`. -/
theorem IsStrictEllipsoidPivot.inv_norm_sub_sq_add_le {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (hpiv : IsStrictEllipsoidPivot A ρ b b' v)
    (hb' : b' ∈ ellipsoid A ρ) (hne : b' ≠ b) (hne' : taNextIterate b b' v ≠ b) :
    (‖b - b'‖ ^ 2)⁻¹ + (4 * ρ ^ 2 * ‖A‖ ^ 2)⁻¹ ≤ (‖b - taNextIterate b b' v‖ ^ 2)⁻¹ :=
  inv_add_inv_le_inv_of_le_mul_one_sub (sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm))
    (sq_pos_of_pos (norm_sub_pos_iff.mpr hne'.symm))
    (four_mul_sq_mul_l2_opNorm_sq_pos hpiv.mem_ellipsoid hb' (hpiv.ne_iterate hne))
    (hpiv.norm_sub_taNextIterate_sq_le hb' hne)
/-- Lower bound `(1 / 2) * ‖b - b'‖ ^ 2 ≤ ⟪b - b', v - b'⟫_ℝ` for any ellipsoid pivot `v`. -/
theorem IsEllipsoidPivot.half_norm_sub_sq_le_inner {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (hpiv : IsEllipsoidPivot A ρ b b' v) :
    (1 / 2 : ℝ) * ‖b - b'‖ ^ 2 ≤ ⟪b - b', v - b'⟫_ℝ := by
  have hinner := (isEllipsoidPivot_iff_inner.mp hpiv).2
  have hid : (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) - ⟪b - b', b'⟫_ℝ = (1 / 2 : ℝ) * ‖b - b'‖ ^ 2 := by
    nth_rw 1 [show b = (b - b') + b' by abel]; rw [norm_add_sq_real]; ring
  rw [inner_sub_right]; linarith
private lemma inv_norm_sub_clamped_sq_add_le {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (hpiv : IsEllipsoidPivot A ρ b b' v)
    (hb' : b' ∈ ellipsoid A ρ) (hne : b' ≠ b) :
    let β := min 1 (taStepAlpha b b' v); let w := (1 - β) • b' + β • v
    β ∈ Set.Ioc 0 1 ∧
      (w ≠ b → (‖b - b'‖ ^ 2)⁻¹ + (16 * ρ ^ 2 * ‖A‖ ^ 2)⁻¹ ≤ (‖b - w‖ ^ 2)⁻¹) := by
  intro β w; have hR_pos : 0 < ‖b - b'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)
  have hI_ge := hpiv.half_norm_sub_sq_le_inner
  have hI_pos : 0 < ⟪b - b', v - b'⟫_ℝ := lt_of_lt_of_le (by linarith) hI_ge
  have hv_ne : v ≠ b' := fun h ↦ by subst h; simp at hI_pos
  have hL_pos : 0 < ‖v - b'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hv_ne)
  have hM_pos := four_mul_sq_mul_l2_opNorm_sq_pos hpiv.mem_ellipsoid hb' hv_ne
  have hL_le := norm_sub_sq_le_four_mul_sq hpiv.mem_ellipsoid hb'
  refine ⟨⟨lt_min zero_lt_one (div_pos hI_pos hL_pos), min_le_left 1 _⟩, fun hw_ne ↦ ?_⟩
  rcases le_or_gt (taStepAlpha b b' v) 1 with hα_le | hα_gt
  · rw [show w = taNextIterate b b' v by dsimp [w, β]; rw [min_eq_right hα_le, taNextIterate_def]]
      at hw_ne ⊢
    have hdiv : (‖b - b'‖ ^ 2) ^ 2 / (16 * ρ ^ 2 * ‖A‖ ^ 2) ≤
        ⟪b - b', v - b'⟫_ℝ ^ 2 / ‖v - b'‖ ^ 2 := by
      rw [show (‖b - b'‖ ^ 2) ^ 2 / (16 * ρ ^ 2 * ‖A‖ ^ 2) =
        ((1 / 2 : ℝ) * ‖b - b'‖ ^ 2) ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2) by ring]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) hL_pos hL_le).trans
        (div_le_div_of_nonneg_right ((sq_le_sq₀ (by positivity) hI_pos.le).mpr hI_ge) hL_pos.le)
    have hstep : ‖b - taNextIterate b b' v‖ ^ 2 ≤
        ‖b - b'‖ ^ 2 * (1 - ‖b - b'‖ ^ 2 / (16 * ρ ^ 2 * ‖A‖ ^ 2)) := by
      rw [norm_sub_taNextIterate_sq_of_ne hv_ne]
      linarith [show ‖b - b'‖ ^ 2 * (1 - ‖b - b'‖ ^ 2 / (16 * ρ ^ 2 * ‖A‖ ^ 2)) =
        ‖b - b'‖ ^ 2 - (‖b - b'‖ ^ 2) ^ 2 / (16 * ρ ^ 2 * ‖A‖ ^ 2) by ring]
    exact inv_add_inv_le_inv_of_le_mul_one_sub hR_pos
      (sq_pos_of_pos (norm_sub_pos_iff.mpr hw_ne.symm)) (by linarith) hstep
  · rw [show w = v by dsimp [w, β]; rw [min_eq_left hα_gt.le]; simp] at hw_ne ⊢
    have hR'_pos : 0 < ‖b - v‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hw_ne.symm)
    have hL_lt_I : ‖v - b'‖ ^ 2 < ⟪b - b', v - b'⟫_ℝ := by
      rwa [taStepAlpha_def, one_lt_div hL_pos] at hα_gt
    have hR'_le_L : ‖b - v‖ ^ 2 ≤ ‖v - b'‖ ^ 2 := by
      rw [norm_sub_rev v b']; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hpiv.norm_sub_le
    have h2R'_le_R : 2 * ‖b - v‖ ^ 2 ≤ ‖b - b'‖ ^ 2 := by
      linarith [show ‖b - v‖ ^ 2 = ‖b - b'‖ ^ 2 - 2 * ⟪b - b', v - b'⟫_ℝ + ‖v - b'‖ ^ 2 by
        rw [show b - v = (b - b') - (v - b') by abel, norm_sub_sq_real]]
    have hsum : (2 * ‖b - v‖ ^ 2)⁻¹ + (2 * ‖b - v‖ ^ 2)⁻¹ = (‖b - v‖ ^ 2)⁻¹ := by
      have hne0 := hR'_pos.ne'; field_simp; ring
    linarith [inv_anti₀ (mul_pos two_pos hR'_pos) h2R'_le_R,
      inv_anti₀ (mul_pos two_pos hR'_pos) (by linarith : 2 * ‖b - v‖ ^ 2 ≤ 16 * ρ ^ 2 * ‖A‖ ^ 2)]
/-- Any open ball of positive radius in `interior (ellipsoid A ρ)` has its closed ball in `E_ρ`. -/
theorem closedBall_subset_ellipsoid_of_ball_subset_interior {A : Matrix m n ℝ} {ρ ρ_b : ℝ}
    {b : EuclideanSpace ℝ m} (hρ_b : 0 < ρ_b)
    (hball : Metric.ball b ρ_b ⊆ interior (ellipsoid A ρ)) :
    Metric.closedBall b ρ_b ⊆ ellipsoid A ρ := by
  rw [← closure_ball b hρ_b.ne']
  exact (isClosed_ellipsoid A ρ).closure_subset_iff.mpr (hball.trans interior_subset)
end ContractionGeometry

section FixedEllipsoidTA
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
/-- Stopping condition of the fixed-ellipsoid Triangle Algorithm. -/
def IsTAFixedStopped (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε ε' : ℝ)
    (x : EuclideanSpace ℝ n) : Prop :=
  IsApproxLinearSol A b ε x ∨ IsApproxNormalSol A b ε' x ∨
    ρ * ‖taSupportDir A b (A.toEuclideanLin x)‖ < ⟪b - A.toEuclideanLin x, b⟫_ℝ
/-- Definitional expansion of `IsTAFixedStopped`. -/
theorem isTAFixedStopped_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε ε' : ℝ)
    (x : EuclideanSpace ℝ n) :
    IsTAFixedStopped A b ρ ε ε' x ↔ IsApproxLinearSol A b ε x ∨ IsApproxNormalSol A b ε' x ∨
      ρ * ‖taSupportDir A b (A.toEuclideanLin x)‖ < ⟪b - A.toEuclideanLin x, b⟫_ℝ := Iff.rfl
/-- Characterization of `IsTAFixedStopped` with implicit parameters. -/
theorem isTAFixedStopped_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    {x : EuclideanSpace ℝ n} :
    IsTAFixedStopped A b ρ ε ε' x ↔ IsApproxLinearSol A b ε x ∨ IsApproxNormalSol A b ε' x ∨
      ρ * ‖taSupportDir A b (A.toEuclideanLin x)‖ < ⟪b - A.toEuclideanLin x, b⟫_ℝ := Iff.rfl
/-- Characterization of an active fixed-ellipsoid iterate `¬ IsTAFixedStopped A b ρ ε ε' x`. -/
theorem not_isTAFixedStopped_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    {x : EuclideanSpace ℝ n} : ¬ IsTAFixedStopped A b ρ ε ε' x ↔
      ε < ‖A.toEuclideanLin x - b‖ ∧ ε' < ‖taSupportDir A b (A.toEuclideanLin x)‖ ∧
        ⟪b - A.toEuclideanLin x, b⟫_ℝ ≤ ρ * ‖taSupportDir A b (A.toEuclideanLin x)‖ := by
  rw [isTAFixedStopped_def, isApproxLinearSol_iff,
    isApproxNormalSol_iff_norm_leastSquaresResidual_le, ← taSupportDir_toEuclideanLin]
  push Not; rfl
/-- Single primal step of the fixed-ellipsoid Triangle Algorithm on `Metric.closedBall 0 ρ`. -/
noncomputable def taFixedStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε ε' : ℝ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := by
  classical exact if IsTAFixedStopped A b ρ ε ε' x then x else
    let b' := A.toEuclideanLin x; let α := taStepAlpha b b' (taExtremePoint A ρ b b')
    (1 - α) • x + α • taExtremePreimage A ρ b b'
/-- `taFixedStep` fixes any iterate satisfying `IsTAFixedStopped`. -/
theorem taFixedStep_of_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    {x : EuclideanSpace ℝ n} (h : IsTAFixedStopped A b ρ ε ε' x) :
    taFixedStep A b ρ ε ε' x = x := by classical simp [taFixedStep, h]
/-- Active-step formula for `taFixedStep` when `¬ IsTAFixedStopped A b ρ ε ε' x`. -/
theorem taFixedStep_of_not_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    {x : EuclideanSpace ℝ n} (h : ¬ IsTAFixedStopped A b ρ ε ε' x) : taFixedStep A b ρ ε ε' x =
      let b' := A.toEuclideanLin x; let α := taStepAlpha b b' (taExtremePoint A ρ b b')
      (1 - α) • x + α • taExtremePreimage A ρ b b' := by classical simp [taFixedStep, h]
/-- Image of an active `taFixedStep` iterate under `A.toEuclideanLin` equals `taNextIterate`. -/
theorem toEuclideanLin_taFixedStep_of_not_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ρ ε ε' : ℝ} {x : EuclideanSpace ℝ n} (h : ¬ IsTAFixedStopped A b ρ ε ε' x) :
    A.toEuclideanLin (taFixedStep A b ρ ε ε' x) =
      taNextIterate b (A.toEuclideanLin x) (taExtremePoint A ρ b (A.toEuclideanLin x)) := by
  rw [taFixedStep_of_not_stopped h]
  exact toEuclideanLin_taStepAlpha_combo A b (A.toEuclideanLin x) _ x _ rfl
    (toEuclideanLin_taExtremePreimage A ρ b _)
private lemma taSupportDir_ne_zero_of_inner_le {A : Matrix m n ℝ} {ρ : ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} (hne : A.toEuclideanLin x ≠ b)
    (hle : ⟪b - A.toEuclideanLin x, b⟫_ℝ ≤ ρ * ‖taSupportDir A b (A.toEuclideanLin x)‖) :
    taSupportDir A b (A.toEuclideanLin x) ≠ 0 := by
  intro hc
  have horth : ⟪b - A.toEuclideanLin x, A.toEuclideanLin x⟫_ℝ = 0 := by
    rw [← inner_taSupportDir_right, hc, inner_zero_left]
  have hval : ⟪b - A.toEuclideanLin x, b⟫_ℝ = ‖b - A.toEuclideanLin x‖ ^ 2 := by
    nth_rw 2 [show b = (b - A.toEuclideanLin x) + A.toEuclideanLin x by abel]
    rw [inner_add_right, real_inner_self_eq_norm_sq, horth, add_zero]
  rw [hc, norm_zero, mul_zero, hval] at hle
  exact (sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)).not_ge hle
/-- Primal norm preservation `‖taFixedStep A b ρ ε ε' x‖ ≤ ρ` for `0 ≤ ρ` and `‖x‖ ≤ ρ`. -/
theorem norm_taFixedStep_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    {x : EuclideanSpace ℝ n} (hρ : 0 ≤ ρ) (hx : ‖x‖ ≤ ρ) : ‖taFixedStep A b ρ ε ε' x‖ ≤ ρ := by
  by_cases hstop : IsTAFixedStopped A b ρ ε ε' x
  · rwa [taFixedStep_of_stopped hstop]
  · rw [taFixedStep_of_not_stopped hstop]
    rcases eq_or_ne (A.toEuclideanLin x) b with hb' | hne
    · simp [hb', taStepAlpha_def, hx]
    · obtain ⟨_, _, hle⟩ := not_isTAFixedStopped_iff.mp hstop
      have hc := taSupportDir_ne_zero_of_inner_le hne hle
      exact ((isStrictEllipsoidPivot_taExtremePoint_iff hρ hc).mpr hle).norm_taStepAlpha_combo_le
        hne hx (norm_taExtremePreimage_eq hρ hc).le
/-- Residual monotonicity `‖b - A (taFixedStep A b ρ ε ε' x)‖ ≤ ‖b - A x‖` for `0 ≤ ρ`. -/
theorem norm_sub_taFixedStep_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    {x : EuclideanSpace ℝ n} (hρ : 0 ≤ ρ) :
    ‖b - A.toEuclideanLin (taFixedStep A b ρ ε ε' x)‖ ≤ ‖b - A.toEuclideanLin x‖ := by
  by_cases hstop : IsTAFixedStopped A b ρ ε ε' x
  · rw [taFixedStep_of_stopped hstop]
  · rw [toEuclideanLin_taFixedStep_of_not_stopped hstop]
    rcases eq_or_ne (A.toEuclideanLin x) b with hb' | hne
    · simp [hb', taNextIterate_def, taStepAlpha_def]
    · obtain ⟨_, _, hle⟩ := not_isTAFixedStopped_iff.mp hstop
      exact (((isStrictEllipsoidPivot_taExtremePoint_iff hρ
        (taSupportDir_ne_zero_of_inner_le hne hle)).mpr hle).norm_sub_taNextIterate_lt hne).le
/-- Iterated primal norm preservation `‖(taFixedStep A b ρ ε ε')^[k] x₀‖ ≤ ρ` from `‖x₀‖ ≤ ρ`. -/
theorem norm_iterate_taFixedStep_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    {x₀ : EuclideanSpace ℝ n} (hρ : 0 ≤ ρ) (hx₀ : ‖x₀‖ ≤ ρ) (k : ℕ) :
    ‖(taFixedStep A b ρ ε ε')^[k] x₀‖ ≤ ρ := by
  induction k with
  | zero => exact hx₀
  | succ k ih => rw [Function.iterate_succ_apply']; exact norm_taFixedStep_le hρ ih
private lemma iterate_taFixedStep_eq_of_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ρ ε ε' : ℝ} {x₀ : EuclideanSpace ℝ n} {j k : ℕ} (hjk : j ≤ k)
    (hstop : IsTAFixedStopped A b ρ ε ε' ((taFixedStep A b ρ ε ε')^[j] x₀)) :
    (taFixedStep A b ρ ε ε')^[k] x₀ = (taFixedStep A b ρ ε ε')^[j] x₀ := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [Function.iterate_succ_apply', ih, taFixedStep_of_stopped hstop]
private lemma four_mul_sq_pos_of_not_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ρ ε ε' : ℝ} {x : EuclideanSpace ℝ n} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hx : ‖x‖ ≤ ρ)
    (hnot : ¬ IsTAFixedStopped A b ρ ε ε' x) : 0 < 4 * ρ ^ 2 * ‖A‖ ^ 2 := by
  obtain ⟨hε_lt, _, hle⟩ := not_isTAFixedStopped_iff.mp hnot
  have hne : A.toEuclideanLin x ≠ b := fun h ↦ by rw [h, sub_self, norm_zero] at hε_lt; linarith
  have hpiv := (isStrictEllipsoidPivot_taExtremePoint_iff hρ
    (taSupportDir_ne_zero_of_inner_le hne hle)).mpr hle
  exact four_mul_sq_mul_l2_opNorm_sq_pos hpiv.mem_ellipsoid
    (toEuclideanLin_mem_ellipsoid_of_norm_le hx) (hpiv.ne_iterate hne)
private lemma inv_step_iterate_taFixedStep {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ρ ε ε' : ℝ} {x₀ : EuclideanSpace ℝ n} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hx₀ : ‖x₀‖ ≤ ρ) {j : ℕ}
    (hnot : ¬ IsTAFixedStopped A b ρ ε ε' ((taFixedStep A b ρ ε ε')^[j] x₀))
    (hne' : A.toEuclideanLin ((taFixedStep A b ρ ε ε')^[j + 1] x₀) ≠ b) :
    (‖b - A.toEuclideanLin ((taFixedStep A b ρ ε ε')^[j] x₀)‖ ^ 2)⁻¹ + (4 * ρ ^ 2 * ‖A‖ ^ 2)⁻¹ ≤
      (‖b - A.toEuclideanLin ((taFixedStep A b ρ ε ε')^[j + 1] x₀)‖ ^ 2)⁻¹ := by
  obtain ⟨hε_lt, _, hle⟩ := not_isTAFixedStopped_iff.mp hnot
  have hne : A.toEuclideanLin ((taFixedStep A b ρ ε ε')^[j] x₀) ≠ b := fun h ↦ by
    rw [h, sub_self, norm_zero] at hε_lt; linarith
  have hpiv := (isStrictEllipsoidPivot_taExtremePoint_iff hρ
    (taSupportDir_ne_zero_of_inner_le hne hle)).mpr hle
  rw [Function.iterate_succ_apply', toEuclideanLin_taFixedStep_of_not_stopped hnot] at hne' ⊢
  exact hpiv.inv_norm_sub_sq_add_le
    (toEuclideanLin_mem_ellipsoid_of_norm_le (norm_iterate_taFixedStep_le hρ hx₀ j)) hne hne'
/-- Termination of iterated `taFixedStep` from `‖x₀‖ ≤ ρ` in `⌊4 ρ^2 ‖A‖^2 / ε^2⌋₊ + 1` steps. -/
theorem exists_iterate_taFixedStep_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ρ ε ε' : ℝ} {x₀ : EuclideanSpace ℝ n} (hρ : 0 ≤ ρ) (hε : 0 < ε) (hx₀ : ‖x₀‖ ≤ ρ) :
    IsTAFixedStopped A b ρ ε ε'
      ((taFixedStep A b ρ ε ε')^[⌊4 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2⌋₊ + 1] x₀) := by
  set N := ⌊4 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2⌋₊ + 1; by_contra hnotN
  have hall : ∀ j ≤ N, ¬ IsTAFixedStopped A b ρ ε ε' ((taFixedStep A b ρ ε ε')^[j] x₀) :=
    fun j hj hs ↦ hnotN (iterate_taFixedStep_eq_of_stopped hj hs ▸ hs)
  have hD := four_mul_sq_pos_of_not_stopped hρ hε.le hx₀ (hall 0 (Nat.zero_le N))
  have hne : ∀ j ≤ N, A.toEuclideanLin ((taFixedStep A b ρ ε ε')^[j] x₀) ≠ b := fun j hj h ↦ by
    have hlt := (not_isTAFixedStopped_iff.mp (hall j hj)).1
    rw [h, sub_self, norm_zero] at hlt; linarith
  have hN_ge : ε ≤ ‖b - A.toEuclideanLin ((taFixedStep A b ρ ε ε')^[N] x₀)‖ := by
    rw [norm_sub_rev]; exact (not_isTAFixedStopped_iff.mp (hall N le_rfl)).1.le
  exact not_lt_div_of_floor_succ rfl <| lt_div_sq_of_inv_sq_step
    (y := fun j ↦ A.toEuclideanLin ((taFixedStep A b ρ ε ε')^[j] x₀)) hD hε
    (hne 0 (Nat.zero_le N)).symm
    (fun j hj ↦ inv_step_iterate_taFixedStep hρ hε.le hx₀ (hall j hj.le) (hne (j + 1) hj)) hN_ge
/-- Iterated primal sequence `x_k` of the fixed-ellipsoid Triangle Algorithm starting from `0`. -/
noncomputable def taFixedSeq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε ε' : ℝ) :
    ℕ → EuclideanSpace ℝ n
  | 0 => 0
  | k + 1 => taFixedStep A b ρ ε ε' (taFixedSeq A b ρ ε ε' k)
/-- Initial iterate `taFixedSeq A b ρ ε ε' 0 = 0`. -/
@[simp, grind =] theorem taFixedSeq_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε ε' : ℝ) :
    taFixedSeq A b ρ ε ε' 0 = 0 := by simp [taFixedSeq]
/-- One-step recurrence for `taFixedSeq`. -/
@[simp, grind =] theorem taFixedSeq_succ (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε ε' : ℝ)
    (k : ℕ) : taFixedSeq A b ρ ε ε' (k + 1) = taFixedStep A b ρ ε ε' (taFixedSeq A b ρ ε ε' k) := by
  simp [taFixedSeq]
private lemma taFixedSeq_eq_iterate (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε ε' : ℝ)
    (k : ℕ) : taFixedSeq A b ρ ε ε' k = (taFixedStep A b ρ ε ε')^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [taFixedSeq_succ, ih, Function.iterate_succ_apply']
private lemma taFixedSeq_eq_of_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    {j k : ℕ} (hjk : j ≤ k) (hs : IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' j)) :
    taFixedSeq A b ρ ε ε' k = taFixedSeq A b ρ ε ε' j := by
  rw [taFixedSeq_eq_iterate] at hs; rw [taFixedSeq_eq_iterate, taFixedSeq_eq_iterate]
  exact iterate_taFixedStep_eq_of_stopped hjk hs
private lemma inv_step_taFixedSeq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) {j : ℕ}
    (hnot : ¬ IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' j))
    (hne' : A.toEuclideanLin (taFixedSeq A b ρ ε ε' (j + 1)) ≠ b) :
    (‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' j)‖ ^ 2)⁻¹ + (4 * ρ ^ 2 * ‖A‖ ^ 2)⁻¹ ≤
      (‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' (j + 1))‖ ^ 2)⁻¹ := by
  simpa only [← taFixedSeq_eq_iterate] using inv_step_iterate_taFixedStep (A := A) hρ hε
    (x₀ := 0) (by rwa [norm_zero]) (by rwa [← taFixedSeq_eq_iterate])
    (by rwa [← taFixedSeq_eq_iterate])
/-- Primal ball invariant `‖taFixedSeq A b ρ ε ε' k‖ ≤ ρ` for every `k` when `0 ≤ ρ`. -/
theorem norm_taFixedSeq_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ} (hρ : 0 ≤ ρ)
    (k : ℕ) : ‖taFixedSeq A b ρ ε ε' k‖ ≤ ρ := by
  rw [taFixedSeq_eq_iterate]; exact norm_iterate_taFixedStep_le hρ (by rwa [norm_zero]) k
/-- Ellipsoid image invariant `A (taFixedSeq A b ρ ε ε' k) ∈ ellipsoid A ρ` for `0 ≤ ρ`. -/
theorem toEuclideanLin_taFixedSeq_mem_ellipsoid {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ρ ε ε' : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    A.toEuclideanLin (taFixedSeq A b ρ ε ε' k) ∈ ellipsoid A ρ :=
  toEuclideanLin_mem_ellipsoid_of_norm_le (norm_taFixedSeq_le hρ k)
/-- Residual norm monotonicity along `taFixedSeq` for `0 ≤ ρ`. -/
theorem norm_sub_taFixedSeq_anti {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    (hρ : 0 ≤ ρ) : Antitone (fun k ↦ ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' k)‖) :=
  antitone_nat_of_succ_le fun k ↦ by rw [taFixedSeq_succ]; exact norm_sub_taFixedStep_le hρ
/-- Residual bound `‖b - A (taFixedSeq A b ρ ε ε' k)‖ ≤ ‖b‖` along `taFixedSeq` (`0 ≤ ρ`). -/
theorem norm_sub_taFixedSeq_le_norm {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    (hρ : 0 ≤ ρ) (k : ℕ) : ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' k)‖ ≤ ‖b‖ := by
  simpa using norm_sub_taFixedSeq_anti (A := A) (b := b) (ε := ε) (ε' := ε') hρ (Nat.zero_le k)
/-- Iterated inverse-square residual bound for `taFixedSeq` (`0 ≤ ρ`, `0 ≤ ε`). -/
theorem inv_norm_sub_taFixedSeq_sq_ge {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) {k : ℕ}
    (hact : ∀ j < k, ¬ IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' j))
    (hne : A.toEuclideanLin (taFixedSeq A b ρ ε ε' k) ≠ b) :
    (‖b‖ ^ 2)⁻¹ + (k : ℝ) / (4 * ρ ^ 2 * ‖A‖ ^ 2) ≤
      (‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' k)‖ ^ 2)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnot_k := hact k (Nat.lt_succ_self k)
    have hne_prev : A.toEuclideanLin (taFixedSeq A b ρ ε ε' k) ≠ b := fun h ↦ by
      have hlt := (not_isTAFixedStopped_iff.mp hnot_k).1; rw [h, sub_self, norm_zero] at hlt
      linarith
    rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
    linarith [inv_step_taFixedSeq hρ hε hnot_k hne,
      ih (fun j hj ↦ hact j (Nat.lt_succ_of_lt hj)) hne_prev]
/-- Active-step bound `(k : ℝ) < 4 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2` when unstopped on `0, ..., k`. -/
theorem lt_four_mul_sq_div_sq_of_forall_not_isTAFixedStopped {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) {k : ℕ}
    (hall : ∀ j ≤ k, ¬ IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' j)) :
    (k : ℝ) < 4 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2 := by
  have hD := four_mul_sq_pos_of_not_stopped (A := A) hρ hε.le (x := 0) (by rwa [norm_zero])
    (by simpa using hall 0 (Nat.zero_le k))
  have hne : ∀ j ≤ k, A.toEuclideanLin (taFixedSeq A b ρ ε ε' j) ≠ b := fun j hj h ↦ by
    have hlt := (not_isTAFixedStopped_iff.mp (hall j hj)).1; rw [h, sub_self, norm_zero] at hlt
    linarith
  exact lt_div_sq_of_inv_sq_step (y := fun j ↦ A.toEuclideanLin (taFixedSeq A b ρ ε ε' j)) hD hε
    (hne 0 (Nat.zero_le k)).symm
    (fun j hj ↦ inv_step_taFixedSeq hρ hε.le (hall j hj.le) (hne (j + 1) hj))
    (by rw [norm_sub_rev]; exact (not_isTAFixedStopped_iff.mp (hall k le_rfl)).1.le)
/-- Termination and output trichotomy of `taFixedSeq` within `⌊4 ρ^2 ‖A‖^2 / ε^2⌋₊ + 1` steps. -/
theorem exists_taFixedSeq_stopped {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε ε' : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∃ k ≤ ⌊4 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2⌋₊ + 1,
      let x' := taFixedSeq A b ρ ε ε' k; let b' := A.toEuclideanLin x'
      ‖x'‖ ≤ ρ ∧ b' ∈ ellipsoid A ρ ∧ IsTAFixedStopped A b ρ ε ε' x' ∧
        (IsApproxLinearSol A b ε x' ∨ IsApproxNormalSol A b ε' x' ∨
          (IsStrictPivotWitness A ρ b b' ∧ b ∉ ellipsoid A ρ ∧
            ((∃ x, A.toEuclideanLin x = b) → taSupportDir A b b' ≠ 0 ∧
              ρ < ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ ∧
              ⟪b - b', b⟫_ℝ / ‖taSupportDir A b b'‖ ≤ ‖A.pinv.toEuclideanLin b‖))) := by
  let N := ⌊4 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2⌋₊ + 1
  have hstop : IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' N) := by
    rw [taFixedSeq_eq_iterate]; exact exists_iterate_taFixedStep_stopped hρ hε (by rwa [norm_zero])
  refine ⟨N, le_rfl, norm_taFixedSeq_le hρ N, toEuclideanLin_taFixedSeq_mem_ellipsoid hρ N,
    hstop, ?_⟩
  by_cases hlin : IsApproxLinearSol A b ε (taFixedSeq A b ρ ε ε' N)
  · exact Or.inl hlin
  · by_cases hnorm : IsApproxNormalSol A b ε' (taFixedSeq A b ρ ε ε' N)
    · exact Or.inr (Or.inl hnorm)
    · have hw : IsStrictPivotWitness A ρ b (A.toEuclideanLin (taFixedSeq A b ρ ε ε' N)) :=
        isStrictPivotWitness_iff_taSupportDir.mpr ⟨toEuclideanLin_taFixedSeq_mem_ellipsoid hρ N,
          fun h ↦ hlin (isApproxLinearSol_of_toEuclideanLin_eq h hε.le),
          (hstop.resolve_left hlin).resolve_left hnorm⟩
      exact Or.inr (Or.inr ⟨hw, hw.not_mem_ellipsoid, hw.lt_div_norm_le_norm_pinv_of_exists_eq⟩)
/-- Exterior iteration bound for `taFixedSeq` when `b ∉ ellipsoid A ρ`. -/
theorem exists_taFixedSeq_stopped_le_infDist {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {ρ ε ε' : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hb : b ∉ ellipsoid A ρ) :
    ∃ k ≤ ⌊4 * ρ ^ 2 * ‖A‖ ^ 2 / Metric.infDist b (ellipsoid A ρ) ^ 2⌋₊,
      IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' k) := by
  let δ := Metric.infDist b (ellipsoid A ρ)
  have hδ_pos : 0 < δ := (infDist_ellipsoid_pos_iff A hρ b).mpr hb
  let M := ⌊4 * ρ ^ 2 * ‖A‖ ^ 2 / δ ^ 2⌋₊
  refine ⟨M, le_rfl, ?_⟩; by_contra hnotM
  have hall : ∀ j < M + 1, ¬ IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' j) :=
    fun j hj hs ↦ hnotM (taFixedSeq_eq_of_stopped (Nat.lt_succ_iff.mp hj) hs ▸ hs)
  have hD := four_mul_sq_pos_of_not_stopped (A := A) hρ hε (x := 0) (by rwa [norm_zero])
    (by simpa using hall 0 (Nat.succ_pos M))
  have hne : ∀ j, A.toEuclideanLin (taFixedSeq A b ρ ε ε' j) ≠ b := fun j h ↦
    hb (h ▸ toEuclideanLin_taFixedSeq_mem_ellipsoid hρ j)
  have hd : δ ≤ ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' (M + 1))‖ :=
    (Metric.infDist_le_dist_of_mem (toEuclideanLin_taFixedSeq_mem_ellipsoid hρ (M + 1))).trans_eq
      (dist_eq_norm b _)
  exact not_lt_div_of_floor_succ rfl <| lt_div_sq_of_inv_sq_step
    (y := fun j ↦ A.toEuclideanLin (taFixedSeq A b ρ ε ε' j)) hD hδ_pos (hne 0).symm
    (fun j hj ↦ inv_step_taFixedSeq hρ hε (hall j hj) (hne (j + 1))) hd
/-- Ordinary-pivot stopping condition on `ellipsoid A ρ`. -/
def IsTAOrdFixedStopped (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε : ℝ)
    (x : EuclideanSpace ℝ n) : Prop :=
  IsApproxLinearSol A b ε x ∨
    ρ * ‖taSupportDir A b (A.toEuclideanLin x)‖ < (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖A.toEuclideanLin x‖ ^ 2)
/-- Definitional expansion of `IsTAOrdFixedStopped`. -/
theorem isTAOrdFixedStopped_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε : ℝ)
    (x : EuclideanSpace ℝ n) : IsTAOrdFixedStopped A b ρ ε x ↔ IsApproxLinearSol A b ε x ∨
      ρ * ‖taSupportDir A b (A.toEuclideanLin x)‖ <
        (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖A.toEuclideanLin x‖ ^ 2) := Iff.rfl
/-- Clamped segment step of the ordinary-pivot fixed-ellipsoid Triangle Algorithm. -/
noncomputable def taOrdFixedStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε : ℝ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := by
  classical exact if IsTAOrdFixedStopped A b ρ ε x then x else
    let b' := A.toEuclideanLin x; let β := min 1 (taStepAlpha b b' (taExtremePoint A ρ b b'))
    (1 - β) • x + β • taExtremePreimage A ρ b b'
/-- Iterated primal sequence of the ordinary-pivot fixed-ellipsoid Triangle Algorithm from `0`. -/
noncomputable def taOrdFixedSeq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε : ℝ) :
    ℕ → EuclideanSpace ℝ n
  | 0 => 0
  | k + 1 => taOrdFixedStep A b ρ ε (taOrdFixedSeq A b ρ ε k)
/-- Initial iterate `taOrdFixedSeq A b ρ ε 0 = 0`. -/
@[simp, grind =] theorem taOrdFixedSeq_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε : ℝ) :
    taOrdFixedSeq A b ρ ε 0 = 0 := by simp [taOrdFixedSeq]
/-- One-step recurrence for `taOrdFixedSeq`. -/
@[simp, grind =] theorem taOrdFixedSeq_succ (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ρ ε : ℝ)
    (k : ℕ) : taOrdFixedSeq A b ρ ε (k + 1) = taOrdFixedStep A b ρ ε (taOrdFixedSeq A b ρ ε k) := by
  simp [taOrdFixedSeq]
private lemma taOrdFixed_active {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε : ℝ}
    {x : EuclideanSpace ℝ n} (hρ : 0 ≤ ρ) (hx : ‖x‖ ≤ ρ)
    (hnot : ¬ IsTAOrdFixedStopped A b ρ ε x) (hne : A.toEuclideanLin x ≠ b) :
    taSupportDir A b (A.toEuclideanLin x) ≠ 0 ∧
      IsEllipsoidPivot A ρ b (A.toEuclideanLin x) (taExtremePoint A ρ b (A.toEuclideanLin x)) := by
  have hle : (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖A.toEuclideanLin x‖ ^ 2) ≤
      ρ * ‖taSupportDir A b (A.toEuclideanLin x)‖ := by
    dsimp [IsTAOrdFixedStopped] at hnot; push Not at hnot; exact hnot.2
  have hc : taSupportDir A b (A.toEuclideanLin x) ≠ 0 := fun hc0 ↦
    ((isEllipsoidWitness_iff_taSupportDir.mp
      (isEllipsoidWitness_of_taSupportDir_eq_zero hx rfl hne hc0)).2.2).not_ge hle
  exact ⟨hc, (isEllipsoidPivot_taExtremePoint_iff hρ hc).mpr hle⟩
private lemma norm_taOrdFixedSeq_le {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (k : ℕ) : ‖taOrdFixedSeq A b ρ ε k‖ ≤ ρ := by
  induction k with
  | zero => simpa using hρ
  | succ k ih =>
    rw [taOrdFixedSeq_succ]; dsimp [taOrdFixedStep]
    by_cases hstop : IsTAOrdFixedStopped A b ρ ε (taOrdFixedSeq A b ρ ε k)
    · simp [hstop, ih]
    · simp only [hstop, ↓reduceIte]
      rcases eq_or_ne (A.toEuclideanLin (taOrdFixedSeq A b ρ ε k)) b with hb' | hne
      · simp [hb', taStepAlpha_def, ih]
      · obtain ⟨hc, hpiv⟩ := taOrdFixed_active hρ ih hstop hne
        obtain ⟨⟨hβ0, hβ1⟩, _⟩ := inv_norm_sub_clamped_sq_add_le hpiv
          (toEuclideanLin_mem_ellipsoid_of_norm_le ih) hne
        simpa using (convex_closedBall (0 : EuclideanSpace ℝ n) ρ)
          (by simpa using ih) (by simpa using (norm_taExtremePreimage_eq hρ hc).le)
          (by linarith) hβ0.le (sub_add_cancel _ _)
private lemma ordFixed_lt_div {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {ρ ε τ : ℝ} {N : ℕ}
    (hρ : 0 ≤ ρ) (hτ : 0 < τ)
    (hact : ∀ j < N, ¬ IsTAOrdFixedStopped A b ρ ε (taOrdFixedSeq A b ρ ε j))
    (hne : ∀ j ≤ N, A.toEuclideanLin (taOrdFixedSeq A b ρ ε j) ≠ b)
    (hN : τ ≤ ‖b - A.toEuclideanLin (taOrdFixedSeq A b ρ ε N)‖) (hN_pos : 0 < N) :
    (N : ℝ) < 16 * ρ ^ 2 * ‖A‖ ^ 2 / τ ^ 2 := by
  obtain ⟨_, hpiv0⟩ := taOrdFixed_active hρ (by simpa using hρ) (hact 0 hN_pos)
    (hne 0 (Nat.zero_le _))
  rw [taOrdFixedSeq_zero, map_zero] at hpiv0
  have hv_ne0 : taExtremePoint A ρ b 0 ≠ 0 := fun h ↦ by
    have hI0 := hpiv0.half_norm_sub_sq_le_inner; rw [h, sub_self, inner_zero_right] at hI0
    have hne0 := hne 0 (Nat.zero_le N); rw [taOrdFixedSeq_zero, map_zero] at hne0
    linarith [sq_pos_of_pos (norm_sub_pos_iff.mpr hne0.symm)]
  have hD : 0 < 16 * ρ ^ 2 * ‖A‖ ^ 2 := by
    linarith [four_mul_sq_mul_l2_opNorm_sq_pos hpiv0.mem_ellipsoid (zero_mem_ellipsoid A hρ) hv_ne0]
  refine lt_div_sq_of_inv_sq_step (y := fun j ↦ A.toEuclideanLin (taOrdFixedSeq A b ρ ε j))
    hD hτ (hne 0 (Nat.zero_le _)).symm (fun j hj ↦ ?_) hN
  have hxk := norm_taOrdFixedSeq_le (A := A) (b := b) (ε := ε) hρ j
  obtain ⟨_, hpiv⟩ := taOrdFixed_active hρ hxk (hact j hj) (hne j hj.le)
  have himg : A.toEuclideanLin (taOrdFixedSeq A b ρ ε (j + 1)) =
      let b' := A.toEuclideanLin (taOrdFixedSeq A b ρ ε j)
      let β := min 1 (taStepAlpha b b' (taExtremePoint A ρ b b'))
      (1 - β) • b' + β • taExtremePoint A ρ b b' := by
    rw [taOrdFixedSeq_succ]; dsimp [taOrdFixedStep]; simp [hact j hj, map_add, map_smul]
  rw [himg]
  exact (inv_norm_sub_clamped_sq_add_le hpiv (toEuclideanLin_mem_ellipsoid_of_norm_le hxk)
    (hne j hj.le)).2 (himg ▸ hne (j + 1) hj)
/-- Termination and witness-distance guarantee `δ_ρ ≤ ‖b - b'‖ < 2 * δ_ρ` for `taOrdFixedSeq`. -/
theorem exists_taOrdFixedSeq_approxSol_or_ellipsoidWitness {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    (∃ k ≤ ⌊16 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2⌋₊ + 1,
      let x' := taOrdFixedSeq A b ρ ε k; let b' := A.toEuclideanLin x'
      ‖x'‖ ≤ ρ ∧ (IsApproxLinearSol A b ε x' ∨
        (IsEllipsoidWitness A ρ b b' ∧ Metric.infDist b (ellipsoid A ρ) ≤ ‖b - b'‖ ∧
          ‖b - b'‖ < 2 * Metric.infDist b (ellipsoid A ρ)))) ∧
    (b ∉ ellipsoid A ρ →
      ∃ k ≤ ⌊16 * ρ ^ 2 * ‖A‖ ^ 2 / Metric.infDist b (ellipsoid A ρ) ^ 2⌋₊,
        IsTAOrdFixedStopped A b ρ ε (taOrdFixedSeq A b ρ ε k)) := by
  have habsorb : ∀ {j k}, j ≤ k → IsTAOrdFixedStopped A b ρ ε (taOrdFixedSeq A b ρ ε j) →
      taOrdFixedSeq A b ρ ε k = taOrdFixedSeq A b ρ ε j := fun {j k} hjk hs ↦ by
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k _ ih => rw [taOrdFixedSeq_succ, ih]; dsimp [taOrdFixedStep]; simp [hs]
  refine ⟨?_, fun hb ↦ ?_⟩
  · let N := ⌊16 * ρ ^ 2 * ‖A‖ ^ 2 / ε ^ 2⌋₊ + 1
    have hstopN : IsTAOrdFixedStopped A b ρ ε (taOrdFixedSeq A b ρ ε N) := by
      by_contra hnotN
      have hall : ∀ j ≤ N, ¬ IsTAOrdFixedStopped A b ρ ε (taOrdFixedSeq A b ρ ε j) :=
        fun j hj hs ↦ hnotN (habsorb hj hs ▸ hs)
      have hε_lt : ∀ j ≤ N, ε < ‖b - A.toEuclideanLin (taOrdFixedSeq A b ρ ε j)‖ := fun j hj ↦ by
        have h := hall j hj; rw [IsTAOrdFixedStopped, isApproxLinearSol_iff] at h; push Not at h
        rw [norm_sub_rev]; exact h.1
      have hne : ∀ j ≤ N, A.toEuclideanLin (taOrdFixedSeq A b ρ ε j) ≠ b := fun j hj h ↦ by
        have hlt := hε_lt j hj; rw [h, sub_self, norm_zero] at hlt; linarith
      exact not_lt_div_of_floor_succ rfl <| ordFixed_lt_div hρ hε (fun j hj ↦ hall j hj.le)
        hne (hε_lt N le_rfl).le (Nat.succ_pos _)
    refine ⟨N, le_rfl, norm_taOrdFixedSeq_le hρ N, ?_⟩
    by_cases hlin : IsApproxLinearSol A b ε (taOrdFixedSeq A b ρ ε N)
    · exact Or.inl hlin
    · have hw : IsEllipsoidWitness A ρ b (A.toEuclideanLin (taOrdFixedSeq A b ρ ε N)) :=
        isEllipsoidWitness_iff_taSupportDir.mpr
          ⟨toEuclideanLin_mem_ellipsoid_of_norm_le (norm_taOrdFixedSeq_le hρ N),
            fun h ↦ hlin (isApproxLinearSol_of_toEuclideanLin_eq h hε.le), hstopN.resolve_left hlin⟩
      exact Or.inr ⟨hw, hw.infDist_le_norm_sub, hw.norm_sub_lt_two_mul_infDist⟩
  · let δ := Metric.infDist b (ellipsoid A ρ)
    have hδ_pos : 0 < δ := (infDist_ellipsoid_pos_iff A hρ b).mpr hb
    let M := ⌊16 * ρ ^ 2 * ‖A‖ ^ 2 / δ ^ 2⌋₊
    refine ⟨M, le_rfl, ?_⟩; by_contra hnotM
    have hall : ∀ j < M + 1, ¬ IsTAOrdFixedStopped A b ρ ε (taOrdFixedSeq A b ρ ε j) :=
      fun j hj hs ↦ hnotM (habsorb (Nat.lt_succ_iff.mp hj) hs ▸ hs)
    have hne : ∀ j ≤ M + 1, A.toEuclideanLin (taOrdFixedSeq A b ρ ε j) ≠ b := fun j _ h ↦
      hb (h ▸ toEuclideanLin_mem_ellipsoid_of_norm_le (norm_taOrdFixedSeq_le hρ j))
    have hd : δ ≤ ‖b - A.toEuclideanLin (taOrdFixedSeq A b ρ ε (M + 1))‖ :=
      (Metric.infDist_le_dist_of_mem (toEuclideanLin_mem_ellipsoid_of_norm_le
        (norm_taOrdFixedSeq_le hρ (M + 1)))).trans_eq (dist_eq_norm b _)
    exact not_lt_div_of_floor_succ rfl <| ordFixed_lt_div hρ hδ_pos hall hne hd (Nat.succ_pos _)
/-- Linear squared-residual contraction of `taFixedSeq` under `Metric.closedBall b ρ_b ⊆ E_ρ`. -/
theorem norm_sub_taFixedSeq_sq_le_pow_of_closedBall_subset {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ρ ρ_b ε ε' : ℝ} (hρ : 0 ≤ ρ) (hρ_b : 0 < ρ_b) (hε : 0 ≤ ε)
    (hsub : Metric.closedBall b ρ_b ⊆ ellipsoid A ρ) {k : ℕ}
    (hact : ∀ j < k, ¬ IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' j)) :
    ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' k)‖ ^ 2 ≤
      (1 - ρ_b ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2)) ^ k * ‖b‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnot_k := hact k (Nat.lt_succ_self k)
    obtain ⟨hε_lt, _, hle⟩ := not_isTAFixedStopped_iff.mp hnot_k
    set b_k := A.toEuclideanLin (taFixedSeq A b ρ ε ε' k)
    have hne : b_k ≠ b := fun h ↦ by rw [h, sub_self, norm_zero] at hε_lt; linarith
    have hu_pos : 0 < ‖b - b_k‖ := norm_sub_pos_iff.mpr hne.symm
    let w : EuclideanSpace ℝ m := b + (ρ_b / ‖b - b_k‖) • (b - b_k)
    have hw_mem : w ∈ ellipsoid A ρ := hsub <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hρ_b hu_pos), div_mul_cancel₀ _ hu_pos.ne']
    have hc := taSupportDir_ne_zero_of_inner_le hne hle
    have hpiv := (isStrictEllipsoidPivot_taExtremePoint_iff hρ hc).mpr hle
    have hI_ge : ρ_b * ‖b - b_k‖ ≤ ⟪b - b_k, taExtremePoint A ρ b b_k - b_k⟫_ℝ := by
      have hopt := le_inner_taExtremePoint_of_mem_ellipsoid hc hw_mem
      have hw_inner : ⟪b - b_k, w - b_k⟫_ℝ = ‖b - b_k‖ ^ 2 + ρ_b * ‖b - b_k‖ := by
        rw [show w - b_k = (b - b_k) + (ρ_b / ‖b - b_k‖) • (b - b_k) by dsimp [w]; abel,
          inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          div_mul_cancel₀ _ hu_pos.ne']
      rw [inner_sub_right] at hw_inner ⊢; linarith [sq_nonneg ‖b - b_k‖]
    have hL_pos : 0 < ‖taExtremePoint A ρ b b_k - b_k‖ ^ 2 :=
      sq_pos_of_pos (norm_sub_pos_iff.mpr (hpiv.ne_iterate hne))
    have hdiv : (ρ_b * ‖b - b_k‖) ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2) ≤
        ⟪b - b_k, taExtremePoint A ρ b b_k - b_k⟫_ℝ ^ 2 / ‖taExtremePoint A ρ b b_k - b_k‖ ^ 2 :=
      (div_le_div_of_nonneg_left (sq_nonneg _) hL_pos
        (norm_sub_sq_le_four_mul_sq hpiv.mem_ellipsoid
          (toEuclideanLin_taFixedSeq_mem_ellipsoid hρ k))).trans
        (div_le_div_of_nonneg_right
          ((sq_le_sq₀ (by positivity) ((mul_pos hρ_b hu_pos).le.trans hI_ge)).mpr hI_ge) hL_pos.le)
    set q := ρ_b ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2)
    have hstep : ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' (k + 1))‖ ^ 2 ≤
        (1 - q) * ‖b - b_k‖ ^ 2 := by
      rw [taFixedSeq_succ, toEuclideanLin_taFixedStep_of_not_stopped hnot_k,
        hpiv.norm_sub_taNextIterate_sq hne]
      linarith [show (1 - q) * ‖b - b_k‖ ^ 2 =
        ‖b - b_k‖ ^ 2 - (ρ_b * ‖b - b_k‖) ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2) by dsimp [q]; ring]
    have h1q : 0 ≤ 1 - q := by
      nlinarith [sq_nonneg ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' (k + 1))‖,
        sq_pos_of_pos hu_pos]
    calc ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' (k + 1))‖ ^ 2 ≤ (1 - q) * ‖b - b_k‖ ^ 2 :=
          hstep
      _ ≤ (1 - q) * ((1 - q) ^ k * ‖b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (ih (fun j hj ↦ hact j (Nat.lt_succ_of_lt hj))) h1q
      _ = (1 - q) ^ (k + 1) * ‖b‖ ^ 2 := by rw [pow_succ']; ring
/-- Logarithmic iteration bound under `Metric.closedBall b ρ_b ⊆ ellipsoid A ρ`. -/
theorem exists_taFixedSeq_stopped_of_closedBall_subset {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ρ ρ_b ε ε' : ℝ} (hρ : 0 ≤ ρ) (hρ_b : 0 < ρ_b) (hε : 0 < ε)
    (hsub : Metric.closedBall b ρ_b ⊆ ellipsoid A ρ) :
    ∃ k ≤ ⌈(8 * ρ ^ 2 * ‖A‖ ^ 2 / ρ_b ^ 2) * Real.log (‖b‖ / ε)⌉₊,
      let x' := taFixedSeq A b ρ ε ε' k
      ‖x'‖ ≤ ρ ∧ IsTAFixedStopped A b ρ ε ε' x' ∧
        (IsApproxLinearSol A b ε x' ∨ IsApproxNormalSol A b ε' x') := by
  let K := ⌈(8 * ρ ^ 2 * ‖A‖ ^ 2 / ρ_b ^ 2) * Real.log (‖b‖ / ε)⌉₊
  have hb_mem : b ∈ ellipsoid A ρ := hsub (Metric.mem_closedBall_self hρ_b.le)
  have hstopK : IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' K) := by
    by_cases h0 : IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' 0)
    · exact taFixedSeq_eq_of_stopped (Nat.zero_le K) h0 ▸ h0
    · by_contra hnotK
      have hall : ∀ j ≤ K, ¬ IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' j) :=
        fun j hj hs ↦ hnotK (taFixedSeq_eq_of_stopped hj hs ▸ hs)
      have hb_pos : 0 < ‖b‖ := hε.trans (by simpa using (not_isTAFixedStopped_iff.mp h0).1)
      let q := ρ_b ^ 2 / (4 * ρ ^ 2 * ‖A‖ ^ 2)
      have hq_pos : 0 < q := div_pos (sq_pos_of_pos hρ_b)
        (four_mul_sq_pos_of_not_stopped (A := A) hρ hε.le (x := 0) (by rwa [norm_zero])
          (by simpa using h0))
      have h1_step := norm_sub_taFixedSeq_sq_le_pow_of_closedBall_subset hρ hρ_b hε.le hsub
        (k := 1) (fun j hj ↦ by interval_cases j; exact h0)
      rw [pow_one] at h1_step
      have h1q : 0 ≤ 1 - q := by
        nlinarith [sq_nonneg ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' 1)‖, sq_pos_of_pos hb_pos]
      have hRK_gt : ε ^ 2 < ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' K)‖ ^ 2 := by
        rw [norm_sub_rev]
        exact (sq_lt_sq₀ hε.le (norm_nonneg _)).mpr (not_isTAFixedStopped_iff.mp (hall K le_rfl)).1
      have hRK_le := norm_sub_taFixedSeq_sq_le_pow_of_closedBall_subset hρ hρ_b hε.le hsub
        (k := K) (fun j hj ↦ hall j hj.le)
      have hexp_le : (1 - q) ^ K ≤ Real.exp (-(K : ℝ) * q) := by
        calc (1 - q) ^ K ≤ (Real.exp (-q)) ^ K :=
              pow_le_pow_left₀ h1q (by linarith [Real.add_one_le_exp (-q)]) K
          _ = Real.exp (-(K : ℝ) * q) := by rw [← Real.exp_nat_mul]; ring_nf
      have hexp_lt : Real.exp ((K : ℝ) * q) < (‖b‖ / ε) ^ 2 := by
        rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hε)]
        have hlt := mul_lt_mul_of_pos_left
          (hRK_gt.trans_le (hRK_le.trans (mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _))))
          (Real.exp_pos ((K : ℝ) * q))
        rwa [← mul_assoc, show -(K : ℝ) * q = -((K : ℝ) * q) by ring, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul] at hlt
      have hlog_lt : (K : ℝ) * q < 2 * Real.log (‖b‖ / ε) := by
        have h := Real.log_lt_log (Real.exp_pos _) hexp_lt
        rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h
      have hK_lt : (K : ℝ) < (8 * ρ ^ 2 * ‖A‖ ^ 2 / ρ_b ^ 2) * Real.log (‖b‖ / ε) :=
        ((lt_div_iff₀ hq_pos).mpr hlog_lt).trans_eq (by dsimp [q]; field_simp; ring)
      exact (Nat.le_ceil _).not_gt hK_lt
  refine ⟨K, le_rfl, norm_taFixedSeq_le hρ K, hstopK, ?_⟩
  exact hstopK.elim Or.inl fun h ↦ h.elim Or.inr fun hw ↦
    absurd hw (inner_sub_le_of_mem_ellipsoid hb_mem).not_gt
/-- Logarithmic iteration bound when `Metric.ball b ρ_b ⊆ interior (ellipsoid A ρ)`. -/
theorem exists_taFixedSeq_stopped_of_ball_subset_interior {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {ρ ρ_b ε ε' : ℝ} (hρ : 0 ≤ ρ) (hρ_b : 0 < ρ_b) (hε : 0 < ε)
    (hball : Metric.ball b ρ_b ⊆ interior (ellipsoid A ρ)) :
    ∃ k ≤ ⌈(8 * ρ ^ 2 * ‖A‖ ^ 2 / ρ_b ^ 2) * Real.log (‖b‖ / ε)⌉₊,
      let x' := taFixedSeq A b ρ ε ε' k
      ‖x'‖ ≤ ρ ∧ IsTAFixedStopped A b ρ ε ε' x' ∧
        (IsApproxLinearSol A b ε x' ∨ IsApproxNormalSol A b ε' x') :=
  exists_taFixedSeq_stopped_of_closedBall_subset hρ hρ_b hε
    (closedBall_subset_ellipsoid_of_ball_subset_interior hρ_b hball)
end FixedEllipsoidTA

section FinTwoCounterexamples
private lemma norm_toLp_fin_two_eq {u v r : ℝ} (hr : 0 ≤ r) (h : u ^ 2 + v ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  have hsq : ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, h]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))]
private lemma diagonal_toEuclideanLin_fin_two (d₀ d₁ u v : ℝ) :
    (diagonal ![d₀, d₁]).toEuclideanLin (WithLp.toLp 2 ![u, v]) =
      WithLp.toLp 2 ![d₀ * u, d₁ * v] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [toLpLin_apply, mulVec_diagonal])
/-- Strict-pivot witness exceeding `2 * Metric.infDist b (ellipsoid A ρ)` on `Fin 2`. -/
theorem exists_taFixedSeq_strictPivotWitness_gt_two_infDist :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (ρ ε ε' : ℝ),
      A.PosDef ∧ b ≠ 0 ∧ 0 < ρ ∧ ε ∈ Set.Ioo 0 1 ∧ ε' ∈ Set.Ioo 0 1 ∧
        IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' 0) ∧
        (∀ k, taFixedSeq A b ρ ε ε' k = 0) ∧
        ¬ IsApproxLinearSol A b ε (taFixedSeq A b ρ ε ε' 0) ∧
        ¬ IsApproxNormalSol A b ε' (taFixedSeq A b ρ ε ε' 0) ∧
        IsStrictPivotWitness A ρ b (A.toEuclideanLin (taFixedSeq A b ρ ε ε' 0)) ∧
        ¬ IsEllipsoidWitness A ρ b (A.toEuclideanLin (taFixedSeq A b ρ ε ε' 0)) ∧
        Metric.infDist b (ellipsoid A ρ) = 1 / 2 ∧
        2 * Metric.infDist b (ellipsoid A ρ) <
          ‖b - A.toEuclideanLin (taFixedSeq A b ρ ε ε' 0)‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
  have h1 : ∀ w : EuclideanSpace ℝ (Fin 2), A.toEuclideanLin w = w := fun w ↦ by
    simp [A, toEuclideanLin]
  have hb_norm : ‖b‖ = 3 / 2 := norm_toLp_fin_two_eq (r := 3 / 2) (by norm_num) (by norm_num)
  have hb_ne : b ≠ 0 := fun h ↦ by rw [h, norm_zero] at hb_norm; norm_num at hb_norm
  have hc_norm : ‖taSupportDir A b 0‖ = 3 / 2 := by
    rw [show taSupportDir A b 0 = b by simp [A, toEuclideanLin], hb_norm]
  have hlt : 1 * ‖taSupportDir A b (A.toEuclideanLin 0)‖ < ⟪b - A.toEuclideanLin 0, b⟫_ℝ := by
    rw [map_zero, hc_norm, sub_zero, real_inner_self_eq_norm_sq, hb_norm]; norm_num
  have hstop0 : IsTAFixedStopped A b 1 (1 / 10) (1 / 10) (taFixedSeq A b 1 (1 / 10) (1 / 10) 0) :=
    Or.inr (Or.inr (by simpa using hlt))
  have hall0 : ∀ k, taFixedSeq A b 1 (1 / 10) (1 / 10) k = 0 := fun k ↦
    (taFixedSeq_eq_of_stopped (Nat.zero_le k) hstop0).trans (taFixedSeq_zero _ _ _ _ _)
  have hinfDist : Metric.infDist b (ellipsoid A 1) = 1 / 2 := by
    let vStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hv_mem : vStar ∈ ellipsoid A 1 :=
      ⟨vStar, (norm_toLp_fin_two_eq (r := 1) (by norm_num) (by norm_num)).le, h1 vStar⟩
    have hsub_v : b - vStar = WithLp.toLp 2 ![1 / 2, 0] :=
      WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num [b, vStar])
    refine le_antisymm ?_ ((Metric.le_infDist ⟨0, zero_mem_ellipsoid A zero_le_one⟩).mpr
      fun w hw ↦ ?_)
    · exact (Metric.infDist_le_dist_of_mem hv_mem).trans_eq <| (dist_eq_norm b vStar).trans <| by
        rw [hsub_v]; exact norm_toLp_fin_two_eq (r := 1 / 2) (by norm_num) (by norm_num)
    · obtain ⟨x, hx, rfl⟩ := mem_ellipsoid_iff.mp hw; rw [h1, dist_eq_norm]
      linarith [norm_sub_norm_le b x, hb_norm]
  refine ⟨A, b, 1, 1 / 10, 1 / 10, Matrix.PosDef.one, hb_ne, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hstop0, hall0, ?_, ?_, ?_, ?_,
    hinfDist, ?_⟩
  · rw [taFixedSeq_zero, isApproxLinearSol_iff, map_zero, zero_sub, norm_neg, hb_norm]
    norm_num
  · rw [taFixedSeq_zero, isApproxNormalSol_iff, map_zero, zero_sub, norm_neg,
      show Aᵀ.toEuclideanLin b = b by simp [A, toEuclideanLin], hb_norm]
    norm_num
  · simpa using isStrictPivotWitness_iff_taSupportDir.mpr
      ⟨zero_mem_ellipsoid A zero_le_one, hb_ne.symm, by simpa using hlt⟩
  · rw [taFixedSeq_zero, map_zero, isEllipsoidWitness_iff_taSupportDir]
    rintro ⟨_, _, hlt_ord⟩; rw [hc_norm, hb_norm, norm_zero] at hlt_ord; norm_num at hlt_ord
  · rw [taFixedSeq_zero, map_zero, sub_zero, hb_norm, hinfDist]; norm_num
/-- Early `IsApproxNormalSol` termination on `Fin 2` when `b ∈ ellipsoid A ρ` and `0 < ε'`. -/
theorem exists_taFixedSeq_approxNormalSol_only :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (ρ ε ε' : ℝ),
      A.PosDef ∧ b ∈ ellipsoid A ρ ∧ 0 < ρ ∧ ε ∈ Set.Ioo 0 1 ∧ ε' ∈ Set.Ioo 0 1 ∧
        IsTAFixedStopped A b ρ ε ε' (taFixedSeq A b ρ ε ε' 0) ∧
        IsApproxNormalSol A b ε' (taFixedSeq A b ρ ε ε' 0) ∧
        ¬ IsApproxLinearSol A b ε (taFixedSeq A b ρ ε ε' 0) ∧
        ¬ IsStrictPivotWitness A ρ b (A.toEuclideanLin (taFixedSeq A b ρ ε ε' 0)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1 / 10]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  have hPD : A.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hb_mem : b ∈ ellipsoid A 10 := ⟨WithLp.toLp 2 ![0, 5],
    by rw [norm_toLp_fin_two_eq (r := 5) (by norm_num) (by norm_num)]; norm_num,
    by simpa only [mul_zero, show (1 / 10 : ℝ) * 5 = 1 / 2 by norm_num] using
      diagonal_toEuclideanLin_fin_two 1 (1 / 10) 0 5⟩
  have hATb : Aᵀ.toEuclideanLin b = WithLp.toLp 2 ![0, 1 / 20] := by
    rw [diagonal_transpose]
    simpa only [mul_zero, show (1 / 10 : ℝ) * (1 / 2) = 1 / 20 by norm_num] using
      diagonal_toEuclideanLin_fin_two 1 (1 / 10) 0 (1 / 2)
  have hnorm_sol : IsApproxNormalSol A b (1 / 10) 0 := by
    rw [isApproxNormalSol_iff, map_zero, zero_sub, norm_neg, hATb,
      norm_toLp_fin_two_eq (r := 1 / 20) (by norm_num) (by norm_num)]; norm_num
  have hnot_lin : ¬ IsApproxLinearSol A b (1 / 4) 0 := by
    rw [isApproxLinearSol_iff, map_zero, zero_sub, norm_neg,
      norm_toLp_fin_two_eq (r := 1 / 2) (by norm_num) (by norm_num)]; norm_num
  exact ⟨A, b, 10, 1 / 4, 1 / 10, hPD, hb_mem, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, Or.inr (Or.inl hnorm_sol), hnorm_sol, hnot_lin,
    fun hw ↦ hw.not_mem_ellipsoid hb_mem⟩
end FinTwoCounterexamples
end Papers.arxiv_2304_12168
