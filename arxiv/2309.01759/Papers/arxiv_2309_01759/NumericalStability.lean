module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Rastogi, "Extremal Growth of Multiple
   Toeplitz Operators and Applications to Numerical Stability of Approximation Schemes",
   arXiv:2309.01759, https://arxiv.org/abs/2309.01759v3. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01759.BackwardShiftFamily
public import Papers.arxiv_2309_01759.CosineSymbolSpectrum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Numerical Stability of Linear Time-Stepping Schemes

This module formalizes Section 7 of Yash Rastogi, *Extremal Growth of Multiple Toeplitz
Operators and Applications to Numerical Stability of Approximation Schemes* (`arXiv:2309.01759v3`).
All results are proved under standard Lean axioms.

## Main declarations

* `linearStepSeq`, `propagatedError`: the recursive time-stepping scheme `u_{n+1} = B u_n + b_{n+1}`
  and the propagated initial-data error `v_n = u'_n - u_n`.
* `propagatedError_succ`, `propagatedError_eq_pow`, `propagatedError_clm_eq_pow`: exact linear
  evolution `v_{n+1} = B v_n` and `v_n = B^n (u'_0 - u_0)`.
* `norm_propagatedError_le`, `norm_propagatedError_le_toReal_powerBound`,
  `exists_unit_perturbation_near_opNorm`, `sSup_norm_propagatedError_eq`: the operator-norm
  bound `‖v_n‖ ≤ ‖B^n‖ ‖v_0‖`, its sharpness on nontrivial normed spaces, and the uniform
  power-bound estimate `‖v_n‖ ≤ M(B) ‖v_0‖`.
* `isPowerBounded_iff_uniform_propagatedError`,
  `isPowerBounded_iff_pointwise_propagatedError_bddAbove`: equivalence between power-boundedness
  `M(B) < ∞`, uniform Lipschitz stability of the time-stepping scheme, and pointwise boundedness
  of propagated errors on Banach spaces via the Banach-Steinhaus theorem.
* `isPowerBounded_conjShiftOp`, `propagatedError_conjShiftOp_le`,
  `propagatedError_conjShiftOp_le_ratio`, `isPowerBounded_conjCosineOp_of_spec`,
  `propagatedError_conjCosineOp_le`: explicit quantitative numerical stability bounds for the
  conjugated backward shift and conjugated real-part Toeplitz families on `HardySpace` for
  `‖β‖ < 1`.

## Source correspondence

* Section 7, Equation (3): `linearStepSeq`, `propagatedError`, `propagatedError_succ`,
  `propagatedError_eq_pow`, `propagatedError_clm_eq_pow`.
* Section 7, propagated-error norm bound and power-boundedness stability criterion:
  `norm_propagatedError_le`, `norm_propagatedError_le_toReal_powerBound`,
  `exists_unit_perturbation_near_opNorm`, `sSup_norm_propagatedError_eq`,
  `isPowerBounded_iff_uniform_propagatedError`,
  `isPowerBounded_iff_pointwise_propagatedError_bddAbove`.
* Section 7, application to multiple-Toeplitz operators: `isPowerBounded_conjShiftOp`,
  `propagatedError_conjShiftOp_le`, `propagatedError_conjShiftOp_le_ratio`,
  `isPowerBounded_conjCosineOp_of_spec`, `propagatedError_conjCosineOp_le`.

## Formalization Notes

No source discrepancies arise in Section 7.
-/

public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2309_01759

/-! ### Linear Time-Stepping Recurrence and Propagated Error -/

section LinearRecurrence

/-- The recursive linear time-stepping sequence defined by `u₀` at step `0` and
`u (n + 1) = B (u n) + b (n + 1)`. -/
@[expose] def linearStepSeq {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (B : V →ₗ[ℂ] V) (u₀ : V) (b : ℕ → V) : ℕ → V
  | 0 => u₀
  | n + 1 => B (linearStepSeq B u₀ b n) + b (n + 1)

theorem linearStepSeq_def {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (B : V →ₗ[ℂ] V) (u₀ : V) (b : ℕ → V) :
    linearStepSeq B u₀ b = Nat.rec u₀ (fun n un ↦ B un + b (n + 1)) := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih => simp [linearStepSeq, ih]

@[simp]
theorem linearStepSeq_zero {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (B : V →ₗ[ℂ] V) (u₀ : V) (b : ℕ → V) :
    linearStepSeq B u₀ b 0 = u₀ := rfl

@[simp]
theorem linearStepSeq_succ {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (B : V →ₗ[ℂ] V) (u₀ : V) (b : ℕ → V) (n : ℕ) :
    linearStepSeq B u₀ b (n + 1) = B (linearStepSeq B u₀ b n) + b (n + 1) := rfl

/-- The propagated error `u'_n - u_n` at step `n` resulting from perturbing the initial vector
`u₀` to `u₀'` in the linear recurrence `u_{n+1} = B u_n + b_{n+1}`. -/
@[expose] def propagatedError {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V) (u₀ u₀' : V) (b : ℕ → V) (n : ℕ) : V :=
  linearStepSeq B u₀' b n - linearStepSeq B u₀ b n

theorem propagatedError_def {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V) (u₀ u₀' : V) (b : ℕ → V) (n : ℕ) :
    propagatedError B u₀ u₀' b n = linearStepSeq B u₀' b n - linearStepSeq B u₀ b n := rfl

@[simp]
theorem propagatedError_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V) (u₀ u₀' : V) (b : ℕ → V) :
    propagatedError B u₀ u₀' b 0 = u₀' - u₀ := rfl

@[simp]
theorem propagatedError_succ {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V) (u₀ u₀' : V) (b : ℕ → V) (n : ℕ) :
    propagatedError B u₀ u₀' b (n + 1) = B (propagatedError B u₀ u₀' b n) := by
  rw [propagatedError_def, linearStepSeq_succ, linearStepSeq_succ, add_sub_add_right_eq_sub,
    ← map_sub, ← propagatedError_def]

/-- Closed-form expression `v_n = B^n (u₀' - u₀)` for the propagated error at step `n`. -/
theorem propagatedError_eq_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ[ℂ] V) (u₀ u₀' : V) (b : ℕ → V) (n : ℕ) :
    propagatedError B u₀ u₀' b n = (B ^ n) (u₀' - u₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [propagatedError_succ, ih, pow_succ', mul_apply_eq_comp]

/-- Closed-form expression `v_n = B^n (u₀' - u₀)` for a continuous linear step operator `B`. -/
theorem propagatedError_clm_eq_pow {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L[ℂ] V) (u₀ u₀' : V) (b : ℕ → V) (n : ℕ) :
    propagatedError B.toLinearMap u₀ u₀' b n = (B ^ n) (u₀' - u₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [propagatedError_succ, ih, pow_succ']
    change B ((B ^ n) (u₀' - u₀)) = (B * B ^ n) (u₀' - u₀)
    rw [mul_apply_eq_comp]

end LinearRecurrence

/-! ### Operator-Norm Bound, Sharpness, and Power-Boundedness Stability Equivalence -/

section StabilityBounds

/-- Upper bound `‖v_n‖ ≤ ‖B^n‖ ‖u₀' - u₀‖` on the propagated error at step `n`. -/
theorem norm_propagatedError_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L[ℂ] V) (u₀ u₀' : V) (b : ℕ → V) (n : ℕ) :
    ‖propagatedError B.toLinearMap u₀ u₀' b n‖ ≤ ‖B ^ n‖ * ‖u₀' - u₀‖ := by
  rw [propagatedError_clm_eq_pow]
  exact ContinuousLinearMap.le_opNorm (B ^ n) (u₀' - u₀)

/-- Uniform upper bound `‖v_n‖ ≤ M(B) ‖u₀' - u₀‖` across all steps `n` for a power-bounded
operator `B`. -/
theorem norm_propagatedError_le_toReal_powerBound {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] {B : V →L[ℂ] V} (hB : IsPowerBounded B)
    (u₀ u₀' : V) (b : ℕ → V) (n : ℕ) :
    ‖propagatedError B.toLinearMap u₀ u₀' b n‖ ≤ (powerBound B).toReal * ‖u₀' - u₀‖ :=
  (norm_propagatedError_le B u₀ u₀' b n).trans
    (mul_le_mul_of_nonneg_right (norm_pow_le_toReal_powerBound hB n) (norm_nonneg _))

/-- Sharpness of the step-`n` operator-norm bound: on any nontrivial normed space, unit-norm
initial perturbations achieve propagated error arbitrarily close to `‖B^n‖`. -/
theorem exists_unit_perturbation_near_opNorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [Nontrivial V] (B : V →L[ℂ] V) (b : ℕ → V) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ u₀' : V, ‖u₀' - u₀‖ = 1 ∧
      ‖B ^ n‖ - ε < ‖propagatedError B.toLinearMap u₀ u₀' b n‖ := by
  by_cases hBn : ‖B ^ n‖ = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : V := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    refine ⟨0, u, by simpa using hu_norm, ?_⟩
    rw [hBn]
    have hnonneg : 0 ≤ ‖propagatedError B.toLinearMap 0 u b n‖ := norm_nonneg _
    linarith
  · have hBn_pos : 0 < ‖B ^ n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hBn)
    set c : ℝ := max 0 (‖B ^ n‖ - ε)
    have hc_lt : c < ‖B ^ n‖ := max_lt hBn_pos (sub_lt_self _ hε)
    have hex : ∃ x : V, ¬ (‖(B ^ n) x‖ ≤ c * ‖x‖) := by
      by_contra hforall
      push Not at hforall
      exact not_le_of_gt hc_lt
        (ContinuousLinearMap.opNorm_le_bound (B ^ n) (le_max_left _ _) hforall)
    obtain ⟨x, hx⟩ := hex
    rw [not_le] at hx
    have hx_ne : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let u : V := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    refine ⟨0, u, by simpa using hu_norm, ?_⟩
    rw [propagatedError_clm_eq_pow, sub_zero]
    have hmul_lt : c < ‖(B ^ n) u‖ := by
      have hact : ‖(B ^ n) u‖ = ‖x‖⁻¹ * ‖(B ^ n) x‖ := by
        dsimp [u]
        rw [← algebraMap_smul ℂ ‖x‖⁻¹ x, map_smul, norm_smul, norm_algebraMap',
          Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      rw [hact]
      calc c = ‖x‖⁻¹ * (c * ‖x‖) := by
            rw [← mul_assoc, mul_comm ‖x‖⁻¹ c, mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
        _ < ‖x‖⁻¹ * ‖(B ^ n) x‖ := mul_lt_mul_of_pos_left hx (inv_pos.mpr hx_pos)
    exact (le_max_right 0 (‖B ^ n‖ - ε)).trans_lt hmul_lt

/-- The supremum of `‖propagatedError B.toLinearMap u₀ u₀' b n‖` over all perturbations with
`‖u₀' - u₀‖ ≤ 1` equals `‖B^n‖`. -/
theorem sSup_norm_propagatedError_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Nontrivial V] (B : V →L[ℂ] V) (b : ℕ → V) (n : ℕ) :
    sSup {r : ℝ | ∃ u₀ u₀' : V, ‖u₀' - u₀‖ ≤ 1 ∧
      r = ‖propagatedError B.toLinearMap u₀ u₀' b n‖} = ‖B ^ n‖ := by
  let S : Set ℝ := {r : ℝ | ∃ u₀ u₀' : V, ‖u₀' - u₀‖ ≤ 1 ∧
    r = ‖propagatedError B.toLinearMap u₀ u₀' b n‖}
  have hS_ne : S.Nonempty := by
    refine ⟨0, 0, 0, ?_, ?_⟩
    · simp
    · rw [propagatedError_clm_eq_pow, sub_self, map_zero, norm_zero]
  have hS_upper : ∀ r ∈ S, r ≤ ‖B ^ n‖ := by
    rintro r ⟨u₀, u₀', hu, rfl⟩
    calc ‖propagatedError B.toLinearMap u₀ u₀' b n‖
        ≤ ‖B ^ n‖ * ‖u₀' - u₀‖ := norm_propagatedError_le B u₀ u₀' b n
      _ ≤ ‖B ^ n‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ = ‖B ^ n‖ := mul_one _
  have hS_bdd : BddAbove S := ⟨‖B ^ n‖, hS_upper⟩
  refine le_antisymm (csSup_le hS_ne hS_upper) ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨u₀, u₀', hu_eq, hu_gt⟩ :=
    exists_unit_perturbation_near_opNorm B b n (sub_pos.mpr hlt)
  have hmem : ‖propagatedError B.toLinearMap u₀ u₀' b n‖ ∈ S := ⟨u₀, u₀', hu_eq.le, rfl⟩
  have hle_sup := le_csSup hS_bdd hmem
  linarith [sub_sub_cancel ‖B ^ n‖ (sSup S)]

/-- An operator `B` is power-bounded if and only if the propagated error satisfies a uniform
step-independent Lipschitz bound `‖v_n‖ ≤ C ‖u₀' - u₀‖`. -/
theorem isPowerBounded_iff_uniform_propagatedError {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℂ V] (B : V →L[ℂ] V) :
    IsPowerBounded B ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u₀ u₀' : V) (b : ℕ → V),
        ‖propagatedError B.toLinearMap u₀ u₀' b n‖ ≤ C * ‖u₀' - u₀‖ := by
  constructor
  · intro hB
    exact ⟨(powerBound B).toReal, ENNReal.toReal_nonneg,
      fun n u₀ u₀' b ↦ norm_propagatedError_le_toReal_powerBound hB u₀ u₀' b n⟩
  · rintro ⟨C, hC, hbound⟩
    refine ((powerBound_le_ofReal_iff hC).mpr fun n ↦ ?_).trans_lt ENNReal.ofReal_lt_top
    refine ContinuousLinearMap.opNorm_le_bound (B ^ n) hC fun v ↦ ?_
    have hv := hbound n 0 v (fun _ ↦ 0)
    rwa [propagatedError_clm_eq_pow, sub_zero] at hv

/-- On a complex Banach space, an operator `B` is power-bounded if and only if the propagated
error sequence `(‖v_n‖)_{n ≥ 0}` is bounded for every choice of initial vectors and forcing
terms. -/
theorem isPowerBounded_iff_pointwise_propagatedError_bddAbove {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (B : V →L[ℂ] V) :
    IsPowerBounded B ↔
      ∀ (u₀ u₀' : V) (b : ℕ → V),
        BddAbove (Set.range fun n : ℕ ↦ ‖propagatedError B.toLinearMap u₀ u₀' b n‖) := by
  constructor
  · intro hB u₀ u₀' b
    refine ⟨(powerBound B).toReal * ‖u₀' - u₀‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact norm_propagatedError_le_toReal_powerBound hB u₀ u₀' b n
  · intro hpt
    have hpointwise : ∀ v : V, ∃ C : ℝ, ∀ n : ℕ, ‖(B ^ n) v‖ ≤ C := by
      intro v
      obtain ⟨C, hC⟩ := hpt 0 v (fun _ ↦ 0)
      refine ⟨C, fun n ↦ ?_⟩
      have hmem : ‖propagatedError B.toLinearMap 0 v (fun _ ↦ 0) n‖ ∈
          Set.range fun k : ℕ ↦ ‖propagatedError B.toLinearMap 0 v (fun _ ↦ 0) k‖ := ⟨n, rfl⟩
      have hle := hC hmem
      rwa [propagatedError_clm_eq_pow, sub_zero] at hle
    obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun n : ℕ ↦ B ^ n) hpointwise
    rw [isPowerBounded_iff_bddAbove]
    refine ⟨C', ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC' n

end StabilityBounds

/-! ### Numerical Stability for Conjugated Toeplitz Time-Stepping Operators -/

section MultipleToeplitzStability

/-- For `‖β‖ < 1`, the conjugated backward shift `conjShiftOp β` is power-bounded. -/
theorem isPowerBounded_conjShiftOp {β : ℂ} (hβ : ‖β‖ < 1) :
    IsPowerBounded (conjShiftOp β) :=
  (powerBound_conjShiftOp_le hβ).trans_lt ENNReal.ofReal_lt_top

/-- Quantitative numerical stability bound for the conjugated backward shift `conjShiftOp β`
(`‖β‖ < 1`): `‖v_n‖ ≤ (1 + ‖β‖ / √(1 - ‖β‖²)) ‖u₀' - u₀‖`. -/
theorem propagatedError_conjShiftOp_le {β : ℂ} (hβ : ‖β‖ < 1)
    (u₀ u₀' : TauCeti.HardySpace) (b : ℕ → TauCeti.HardySpace) (n : ℕ) :
    ‖propagatedError (conjShiftOp β).toLinearMap u₀ u₀' b n‖ ≤
      (1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) * ‖u₀' - u₀‖ := by
  have hnonneg : 0 ≤ 1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by positivity
  have htoReal :
      (powerBound (conjShiftOp β)).toReal ≤ 1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by
    calc (powerBound (conjShiftOp β)).toReal
        ≤ (ENNReal.ofReal (1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (powerBound_conjShiftOp_le hβ)
      _ = 1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := ENNReal.toReal_ofReal hnonneg
  exact (norm_propagatedError_le_toReal_powerBound (isPowerBounded_conjShiftOp hβ) u₀ u₀' b n).trans
    (mul_le_mul_of_nonneg_right htoReal (norm_nonneg _))

/-- Similarity-ratio propagated error bound `‖v_n‖ ≤ ((1 + ‖β‖) / (1 - ‖β‖)) ‖u₀' - u₀‖`
for `conjShiftOp β` when `‖β‖ < 1`. -/
theorem propagatedError_conjShiftOp_le_ratio {β : ℂ} (hβ : ‖β‖ < 1)
    (u₀ u₀' : TauCeti.HardySpace) (b : ℕ → TauCeti.HardySpace) (n : ℕ) :
    ‖propagatedError (conjShiftOp β).toLinearMap u₀ u₀' b n‖ ≤
      ((1 + ‖β‖) / (1 - ‖β‖)) * ‖u₀' - u₀‖ := by
  have hsub : 0 < 1 - ‖β‖ := sub_pos.mpr hβ
  have hnonneg : 0 ≤ (1 + ‖β‖) / (1 - ‖β‖) := div_nonneg (by positivity) hsub.le
  have htoReal : (powerBound (conjShiftOp β)).toReal ≤ (1 + ‖β‖) / (1 - ‖β‖) := by
    calc (powerBound (conjShiftOp β)).toReal
        ≤ (ENNReal.ofReal ((1 + ‖β‖) / (1 - ‖β‖))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (powerBound_conjShiftOp_le_ratio hβ)
      _ = (1 + ‖β‖) / (1 - ‖β‖) := ENNReal.toReal_ofReal hnonneg
  exact (norm_propagatedError_le_toReal_powerBound (isPowerBounded_conjShiftOp hβ) u₀ u₀' b n).trans
    (mul_le_mul_of_nonneg_right htoReal (norm_nonneg _))

private theorem powerBound_conjCosineOp_le_aux {β : ℂ} (hβ : ‖β‖ < 1) :
    powerBound (conjCosineOp β) ≤ ENNReal.ofReal ((1 + ‖β‖) / (1 - ‖β‖)) := by
  have hB : ‖TauCeti.toeplitz realPartCoordSymbol‖ ≤ 1 := by
    rw [norm_toeplitz_realPartCoordSymbol]
  have hle := powerBound_conj_le_of_norm_le_one (linearSymbolUnit hβ) hB
  have hunit_eq :
      (↑(linearSymbolUnit hβ)⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
        TauCeti.toeplitz realPartCoordSymbol *
        (linearSymbolUnit hβ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) =
      conjCosineOp β :=
    (conjCosineOp_eq_of_norm_lt_one hβ).symm
  rw [hunit_eq] at hle
  have hprod :
      ‖(↑(linearSymbolUnit hβ)⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ *
        ‖(linearSymbolUnit hβ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ =
      (1 + ‖β‖) / (1 - ‖β‖) := by
    change ‖TauCeti.toeplitz (invLinearSymbol β)‖ * ‖TauCeti.toeplitz (linearSymbol β)‖ = _
    rw [norm_toeplitz_invLinearSymbol hβ, norm_toeplitz_linearSymbol β, div_eq_inv_mul, mul_comm]
  rwa [hprod] at hle

/-- For `‖β‖ < 1`, the conjugated real-part Toeplitz operator `conjCosineOp β` is
power-bounded. -/
theorem isPowerBounded_conjCosineOp_of_spec {β : ℂ} (hβ : ‖β‖ < 1) :
    IsPowerBounded (conjCosineOp β) :=
  (powerBound_conjCosineOp_le_aux hβ).trans_lt ENNReal.ofReal_lt_top

/-- Quantitative numerical stability bound for the conjugated real-part Toeplitz operator
`conjCosineOp β` (`‖β‖ < 1`): `‖v_n‖ ≤ ((1 + ‖β‖) / (1 - ‖β‖)) ‖u₀' - u₀‖`. -/
theorem propagatedError_conjCosineOp_le {β : ℂ} (hβ : ‖β‖ < 1)
    (u₀ u₀' : TauCeti.HardySpace) (b : ℕ → TauCeti.HardySpace) (n : ℕ) :
    ‖propagatedError (conjCosineOp β).toLinearMap u₀ u₀' b n‖ ≤
      ((1 + ‖β‖) / (1 - ‖β‖)) * ‖u₀' - u₀‖ := by
  have hsub : 0 < 1 - ‖β‖ := sub_pos.mpr hβ
  have hnonneg : 0 ≤ (1 + ‖β‖) / (1 - ‖β‖) := div_nonneg (by positivity) hsub.le
  have htoReal : (powerBound (conjCosineOp β)).toReal ≤ (1 + ‖β‖) / (1 - ‖β‖) := by
    calc (powerBound (conjCosineOp β)).toReal
        ≤ (ENNReal.ofReal ((1 + ‖β‖) / (1 - ‖β‖))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (powerBound_conjCosineOp_le_aux hβ)
      _ = (1 + ‖β‖) / (1 - ‖β‖) := ENNReal.toReal_ofReal hnonneg
  exact
    (norm_propagatedError_le_toReal_powerBound
      (isPowerBounded_conjCosineOp_of_spec hβ) u₀ u₀' b n).trans
      (mul_le_mul_of_nonneg_right htoReal (norm_nonneg _))

end MultipleToeplitzStability

end Papers.arxiv_2309_01759
