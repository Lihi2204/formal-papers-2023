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
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Conjugated Real-Part Toeplitz Family: Power Bounds, Main Theorem 3.3, and Corollary 3.2

This module formalizes Section 6.1 (Propositions 6.1–6.4 and Lemma 6.1), non-normality of the
conjugated real-part Toeplitz family `conjCosineOp β = T_{1+βz}^{-1} T_{(z+\bar{z})/2} T_{1+βz}`,
Theorem 3.3, and Corollary 3.2 of Yash Rastogi, *Extremal Growth of Multiple Toeplitz Operators and
Applications to Numerical Stability of Approximation Schemes* (`arXiv:2309.01759v3`). All results
are proved under standard Lean axioms.

## Main declarations

* `powerBound_conjCosineOp_le`, `isPowerBounded_conjCosineOp`: similarity upper bound
  `M(conjCosineOp β) ≤ (1 + ‖β‖) / (1 - ‖β‖)` and power-boundedness for `‖β‖ < 1`
  (Proposition 6.1).
* `lie_cosineSum_pow_coord`, `norm_lie_cosineSum_pow_coord_le`,
  `conjCosineOp_pow_eq_add_commutator`, `powerBound_conjCosineOp_le_via_commutator`: commutator
  expansion `[(T_z + T_{z̄})^n, T_z]`, norm bound `2 · 2^n`, and alternative power-bound proof
  (Lemma 6.1 and Proposition 6.2).
* `not_cosineSum_sq_three_monomials`: linear independence of the four monomials `T_z^2`,
  `T_z T_{z̄}`, `1`, and `T_{z̄}^2` in `(T_z + T_{z̄})^2`, witnessing the counting misstep in
  Lemma 6.1's proof where `n + 1` (`3` at `n = 2`) terms are claimed instead of `4`.
* `conjCosineOp_eq_add_rankOne`, `le_powerBound_conjCosineOp_first`: rank-one decomposition and
  first lower bound on `M(conjCosineOp β)` (Proposition 6.3).
* `le_powerBound_conjCosineOp_second`: third-power lower bound on `M(conjCosineOp β)` using the
  repaired numerator `2 + \bar{β}^2` matching Theorem 3.3 (Proposition 6.4).
* `not_isStarNormal_conjCosineOp`: proof that `conjCosineOp β` is not normal for `0 < ‖β‖ < 1`.
* `theorem_3_3_powerBound`, `theorem_3_3_kreissResolventBound`, `corollary_3_2_asymptotic_growth`:
  Theorem 3.3 and quantitative asymptotic growth estimates for `M(conjCosineOp β)` and
  `P(conjCosineOp β)` as `‖β‖ → 1⁻` (Corollary 3.2).

## Source correspondence

* Section 6.1, Proposition 6.1: `powerBound_conjCosineOp_le`, `isPowerBounded_conjCosineOp`.
* Section 6.1, Lemma 6.1 & Proposition 6.2: `lie_cosineSum_pow_coord`,
  `norm_lie_cosineSum_pow_coord_le`, `not_cosineSum_sq_three_monomials`,
  `conjCosineOp_pow_eq_add_commutator`, `powerBound_conjCosineOp_le_via_commutator`.
* Section 6.1, Proposition 6.3: `conjCosineOp_eq_add_rankOne`, `le_powerBound_conjCosineOp_first`.
* Section 6.1, Proposition 6.4: `le_powerBound_conjCosineOp_second`.
* Section 2.4 & Section 6: `not_isStarNormal_conjCosineOp`.
* Section 3, Theorem 3.3 & Corollary 3.2: `theorem_3_3_powerBound`,
  `theorem_3_3_kreissResolventBound`, `corollary_3_2_asymptotic_growth`.

## Formalization Notes

* **Lemma 6.1**: The proof claims that `(T_z + T_z^*)^n` has `n + 1` terms (`3` at `n = 2`),
  whereas `not_cosineSum_sq_three_monomials` shows that `T_z^2`, `T_z T_{z̄}`, `1`, and `T_{z̄}^2`
  are four linearly independent terms in `(T_z + T_{z̄})^2`; `lie_cosineSum_pow_coord` and
  `norm_lie_cosineSum_pow_coord_le` supply the exact commutator expansion and `2 · 2^n` norm
  estimate needed for Proposition 6.2.
* **Proposition 6.4**: The statement prints `2 - \bar{β}^3` in the numerator of the first term
  inside the modulus, whereas the proof immediately below derives `2 + \bar{β}^2` matching
  Theorem 3.3; `le_powerBound_conjCosineOp_second` formalizes the bound with `2 + \bar{β}^2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2309_01759

attribute [local instance] nontrivial_hardySpace

/-! ### Operator-norm and algebraic helpers on `B(H²)` -/

section OperatorHelpers

private theorem opNorm_smul_eq (c : ℂ) (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ‖c • T‖ = ‖c‖ * ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T x) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      simp
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [mul_comm, ← le_div_iff₀ hc_pos]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos, mul_comm, ← norm_smul, ← smul_apply]
      exact ContinuousLinearMap.le_opNorm (c • T) x

private theorem opNorm_add_le (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ‖S + T‖ ≤ ‖S‖ + ‖T‖ :=
  ContinuousLinearMap.opNorm_add_le S T

private theorem opNorm_sub_le (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ‖S - T‖ ≤ ‖S‖ + ‖T‖ := by
  rw [sub_eq_add_neg]
  exact (opNorm_add_le S (-T)).trans_eq (by rw [ContinuousLinearMap.opNorm_neg])

private theorem opNorm_comp_le (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    ‖S * T‖ ≤ ‖S‖ * ‖T‖ :=
  ContinuousLinearMap.opNorm_comp_le S T

private theorem opNorm_pow_le (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (n : ℕ) :
    ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (opNorm_comp_le (T ^ n) T).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg T))

private theorem mul_smul_op (c : ℂ) (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    S * (c • T) = c • (S * T) := by
  ext h : 1
  simp only [mul_apply_eq_comp, smul_apply, map_smul]

private theorem smul_mul_op (c : ℂ) (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    (c • S) * T = c • (S * T) := by
  ext h : 1
  simp only [mul_apply_eq_comp, smul_apply]

private theorem smul_op_pow (c : ℂ) (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (n : ℕ) :
    (c • T) ^ n = c ^ n • T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, smul_mul_op, mul_smul_op, smul_smul]

end OperatorHelpers

/-! ### Section 6.1: Proposition 6.1, Lemma 6.1, and Proposition 6.2 -/

section CosinePowerUpperBounds

/-- **Proposition 6.1.** For `‖β‖ < 1`, the conjugated real-part Toeplitz operator satisfies
`M(conjCosineOp β) ≤ (1 + ‖β‖) / (1 - ‖β‖)`. -/
theorem powerBound_conjCosineOp_le {β : ℂ} (hβ : ‖β‖ < 1) :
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
theorem isPowerBounded_conjCosineOp {β : ℂ} (hβ : ‖β‖ < 1) :
    IsPowerBounded (conjCosineOp β) :=
  (powerBound_conjCosineOp_le hβ).trans_lt ENNReal.ofReal_lt_top

private theorem lie_cosineSum_coord :
    ⁅TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol,
        TauCeti.toeplitz coordSymbol⁆ =
      rankOneOp (TauCeti.hardyBasis 0) (TauCeti.hardyBasis 0) := by
  have h1 := lie_adjoint_shift_pow_shift (by decide : 1 ≤ 1)
  rw [pow_one, Nat.sub_self] at h1
  rw [Ring.lie_def, add_mul, mul_add]
  have hsub :
      TauCeti.toeplitz coordSymbol * TauCeti.toeplitz coordSymbol +
          TauCeti.toeplitz conjCoordSymbol * TauCeti.toeplitz coordSymbol -
        (TauCeti.toeplitz coordSymbol * TauCeti.toeplitz coordSymbol +
          TauCeti.toeplitz coordSymbol * TauCeti.toeplitz conjCoordSymbol) =
        ⁅TauCeti.toeplitz conjCoordSymbol, TauCeti.toeplitz coordSymbol⁆ := by
    rw [Ring.lie_def]
    abel
  rw [hsub, h1]

private theorem lie_pow_succ {R : Type*} [Ring R] (S T : R) (n : ℕ) :
    ⁅S ^ (n + 1), T⁆ = S ^ n * ⁅S, T⁆ + ⁅S ^ n, T⁆ * S := by
  rw [pow_succ, Ring.lie_def, Ring.lie_def, Ring.lie_def, mul_sub, sub_mul]
  simp only [mul_assoc]
  abel

/-- **Lemma 6.1 (commutator identity).** For every `n : ℕ`,
`[(T_z + T_{z̄})^n, T_z] = ∑_{k=0}^{n-1} (T_z + T_{z̄})^k (e₀ e₀^*) (T_z + T_{z̄})^{n-1-k}`. -/
theorem lie_cosineSum_pow_coord (n : ℕ) :
    ⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n,
        TauCeti.toeplitz coordSymbol⁆ =
      ∑ k : Fin n,
        (TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ (k : ℕ) *
          rankOneOp (TauCeti.hardyBasis 0) (TauCeti.hardyBasis 0) *
          (TauCeti.toeplitz coordSymbol +
            TauCeti.toeplitz conjCoordSymbol) ^ (n - 1 - (k : ℕ)) := by
  set S := TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol
  set Tz := TauCeti.toeplitz coordSymbol
  induction n with
  | zero =>
    rw [pow_zero, Ring.lie_def, one_mul, mul_one, sub_self, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ n ih =>
    rw [lie_pow_succ S Tz n, lie_cosineSum_coord, ih, Finset.sum_mul, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      mul_one]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : n - 1 - (k : ℕ) + 1 = n - (k : ℕ) := by omega
    rw [mul_assoc, mul_assoc, ← pow_succ, hk, ← mul_assoc]

private theorem cosineSum_eq_two_smul_realPart :
    TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol =
      (2 : ℂ) • TauCeti.toeplitz realPartCoordSymbol := by
  rw [realPartCoordSymbol_def, map_smul, map_add, smul_smul]
  norm_num

private theorem norm_cosineSum :
    ‖TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol‖ = 2 := by
  rw [cosineSum_eq_two_smul_realPart, opNorm_smul_eq, norm_toeplitz_realPartCoordSymbol, mul_one]
  norm_num

/-- **Lemma 6.1 (norm estimate).** For every `n : ℕ`,
`‖[(T_z + T_{z̄})^n, T_z]‖ ≤ 2 · 2^n`. -/
theorem norm_lie_cosineSum_pow_coord_le (n : ℕ) :
    ‖⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n,
        TauCeti.toeplitz coordSymbol⁆‖ ≤ 2 * (2 : ℝ) ^ n := by
  set S := TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol
  set Tz := TauCeti.toeplitz coordSymbol
  have hS : ‖S‖ = 2 := norm_cosineSum
  have hTz : ‖Tz‖ = 1 := by rw [TauCeti.norm_toeplitz, norm_coordSymbol]
  have hSn : ‖S ^ n‖ ≤ (2 : ℝ) ^ n := by
    calc ‖S ^ n‖ ≤ ‖S‖ ^ n := opNorm_pow_le S n
      _ = (2 : ℝ) ^ n := by rw [hS]
  rw [Ring.lie_def]
  calc ‖S ^ n * Tz - Tz * S ^ n‖
      ≤ ‖S ^ n * Tz‖ + ‖Tz * S ^ n‖ := opNorm_sub_le _ _
    _ ≤ ‖S ^ n‖ * ‖Tz‖ + ‖Tz‖ * ‖S ^ n‖ :=
        add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ ≤ (2 : ℝ) ^ n * 1 + 1 * (2 : ℝ) ^ n := by rw [hTz]; gcongr
    _ = 2 * (2 : ℝ) ^ n := by ring

private theorem toeplitz_conjCoordSymbol_hardyBasis_zero :
    TauCeti.toeplitz conjCoordSymbol (TauCeti.hardyBasis 0) = 0 := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, conjCoordSymbol_def, TauCeti.toeplitz_fourierLp_neg 1,
    ContinuousLinearMap.adjoint_inner_right, TauCeti.toeplitz_fourierLp_one_hardyBasis,
    TauCeti.hardyBasis.orthonormal.inner_eq_zero (Nat.add_one_ne_zero i)]
  simp

private theorem toeplitz_conjCoordSymbol_hardyBasis_succ (j : ℕ) :
    TauCeti.toeplitz conjCoordSymbol (TauCeti.hardyBasis (j + 1)) = TauCeti.hardyBasis j := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, conjCoordSymbol_def, TauCeti.toeplitz_fourierLp_neg 1,
    ContinuousLinearMap.adjoint_inner_right, TauCeti.toeplitz_fourierLp_one_hardyBasis,
    HilbertBasis.repr_apply_apply]
  simp_rw [orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal]
  simp

private theorem toeplitz_coordSymbol_hardyBasis (j : ℕ) :
    TauCeti.toeplitz coordSymbol (TauCeti.hardyBasis j) = TauCeti.hardyBasis (j + 1) := by
  rw [coordSymbol_def, TauCeti.toeplitz_fourierLp_one_hardyBasis]

private theorem inner_hardyBasis_eq_zero {i j : ℕ} (hij : i ≠ j) :
    ⟪TauCeti.hardyBasis i, TauCeti.hardyBasis j⟫_ℂ = 0 :=
  TauCeti.hardyBasis.orthonormal.inner_eq_zero hij

private theorem inner_hardyBasis_self (i : ℕ) :
    ⟪TauCeti.hardyBasis i, TauCeti.hardyBasis i⟫_ℂ = 1 := by
  simp

/-- **Erratum counterexample to Lemma 6.1's proof.** The four monomials `T_z^2`, `T_z T_{z̄}`,
`1`, and `T_{z̄}^2` appearing in `(T_z + T_{z̄})^2` are linearly independent over `ℂ` (refuting
the claim in Lemma 6.1's proof that `(T_z + T_{z̄})^n` expands to `n + 1`, i.e. `3`, terms at
`n = 2`). -/
theorem not_cosineSum_sq_three_monomials :
    LinearIndependent ℂ
      (![TauCeti.toeplitz coordSymbol ^ 2,
        TauCeti.toeplitz coordSymbol * TauCeti.toeplitz conjCoordSymbol,
        (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace),
        TauCeti.toeplitz conjCoordSymbol ^ 2] :
        Fin 4 → TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) := by
  rw [Fintype.linearIndependent_iff (R := ℂ)]
  intro c hc
  have hc0 :
      (c 0 • TauCeti.toeplitz coordSymbol ^ 2 +
        (c 1 • (TauCeti.toeplitz coordSymbol * TauCeti.toeplitz conjCoordSymbol) +
          (c 2 • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
            c 3 • TauCeti.toeplitz conjCoordSymbol ^ 2))) (TauCeti.hardyBasis 0) = 0 := by
    have h0 := congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦
      T (TauCeti.hardyBasis 0)) hc
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      zero_apply, add_assoc] at h0
    exact h0
  have hc2 :
      (c 0 • TauCeti.toeplitz coordSymbol ^ 2 +
        (c 1 • (TauCeti.toeplitz coordSymbol * TauCeti.toeplitz conjCoordSymbol) +
          (c 2 • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
            c 3 • TauCeti.toeplitz conjCoordSymbol ^ 2))) (TauCeti.hardyBasis 2) = 0 := by
    have h2 := congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦
      T (TauCeti.hardyBasis 2)) hc
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      zero_apply, add_assoc] at h2
    exact h2
  simp only [add_apply, smul_apply, one_apply_eq_self, sq, mul_apply_eq_comp,
    toeplitz_coordSymbol_hardyBasis, toeplitz_conjCoordSymbol_hardyBasis_zero,
    toeplitz_conjCoordSymbol_hardyBasis_succ, map_zero, smul_zero, add_zero, zero_add] at hc0 hc2
  have h_c0 : c 0 = 0 := by
    have hi := congrArg (fun x ↦ ⟪TauCeti.hardyBasis 2, x⟫_ℂ) hc0
    simp only [inner_add_right, inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_zero_right, inner_hardyBasis_self,
      inner_hardyBasis_eq_zero (by decide : 2 ≠ 0), mul_one, mul_zero, add_zero] at hi
    exact hi
  have h_c2 : c 2 = 0 := by
    have hi := congrArg (fun x ↦ ⟪TauCeti.hardyBasis 0, x⟫_ℂ) hc0
    simp only [inner_add_right, inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_zero_right, inner_hardyBasis_self,
      inner_hardyBasis_eq_zero (by decide : 0 ≠ 2), mul_one, mul_zero, zero_add] at hi
    exact hi
  rw [h_c0, h_c2, zero_smul, zero_smul, zero_add, zero_add] at hc2
  have h_c1 : c 1 = 0 := by
    have hi := congrArg (fun x ↦ ⟪TauCeti.hardyBasis 2, x⟫_ℂ) hc2
    simp only [inner_add_right, inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_zero_right, inner_hardyBasis_self,
      inner_hardyBasis_eq_zero (by decide : 2 ≠ 0), mul_one, mul_zero, add_zero] at hi
    exact hi
  have h_c3 : c 3 = 0 := by
    have hi := congrArg (fun x ↦ ⟪TauCeti.hardyBasis 0, x⟫_ℂ) hc2
    simp only [inner_add_right, inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_zero_right, inner_hardyBasis_self,
      inner_hardyBasis_eq_zero (by decide : 0 ≠ 2), mul_one, mul_zero, zero_add] at hi
    exact hi
  intro i
  fin_cases i <;> assumption

private theorem conj_eq_add_sub_mul {R : Type*} [Ring R] (u v x : R) (huv : u * v = 1) :
    u * x * v = x + u * (x * v - v * x) := by
  calc u * x * v
      = x + (u * x * v - (u * v) * x) := by rw [huv, one_mul, add_sub_cancel]
    _ = x + u * (x * v - v * x) := by rw [mul_sub, mul_assoc, mul_assoc]

private theorem sub_smul_comm_aux {R : Type*} [Ring R] [Module ℂ R] (X Z : R) (β : ℂ) :
    (X + β • (X * Z)) - (X + β • (Z * X)) = β • (X * Z - Z * X) := by
  rw [add_sub_add_left_eq_sub, ← smul_sub]

private theorem op_smul_add_smul_comm
    (a β : ℂ) (X Z : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    (a • X) * (1 + β • Z) - (1 + β • Z) * (a • X) = (β * a) • (X * Z - Z * X) := by
  rw [smul_mul_op, mul_smul_op, mul_add, add_mul, mul_one, one_mul,
    mul_smul_op, smul_mul_op, ← smul_sub, sub_smul_comm_aux X Z β, smul_smul, mul_comm a β]

private theorem op_smul_toeplitz_linear_comm
    (a β : ℂ) (X : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    (a • X) * TauCeti.toeplitz (linearSymbol β) -
        TauCeti.toeplitz (linearSymbol β) * (a • X) =
      (β * a) • (X * TauCeti.toeplitz coordSymbol - TauCeti.toeplitz coordSymbol * X) := by
  have h1 : TauCeti.toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 1 := by
    simpa only [map_one, one_smul, ContinuousLinearMap.one_def] using
      TauCeti.toeplitz_algebraMap (1 : ℂ)
  have hlin : TauCeti.toeplitz (linearSymbol β) = 1 + β • TauCeti.toeplitz coordSymbol := by
    rw [linearSymbol_def, map_add, map_smul, h1]
  rw [hlin]
  exact op_smul_add_smul_comm a β X (TauCeti.toeplitz coordSymbol)

/-- Commutator identity for powers of `conjCosineOp β`:
`(conjCosineOp β)^n = T_{(z+z̄)/2}^n + (β / 2^n) T_{1+βz}^{-1} [(T_z + T_{z̄})^n, T_z]`. -/
theorem conjCosineOp_pow_eq_add_commutator {β : ℂ} (hβ : ‖β‖ < 1) (n : ℕ) :
    (conjCosineOp β) ^ n =
      TauCeti.toeplitz realPartCoordSymbol ^ n +
        (β / (2 : ℂ) ^ n) •
          (TauCeti.toeplitz (invLinearSymbol β) *
            ⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n,
              TauCeti.toeplitz coordSymbol⁆) := by
  have hTf_pow :
      TauCeti.toeplitz realPartCoordSymbol ^ n =
        ((2 : ℂ) ^ n)⁻¹ •
          (TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n := by
    have h1 :
        TauCeti.toeplitz realPartCoordSymbol =
          (2 : ℂ)⁻¹ • (TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) := by
      rw [realPartCoordSymbol_def, map_smul, map_add]
    rw [h1, smul_op_pow, inv_pow]
  have hcomm_raw :
      TauCeti.toeplitz realPartCoordSymbol ^ n * TauCeti.toeplitz (linearSymbol β) -
        TauCeti.toeplitz (linearSymbol β) * TauCeti.toeplitz realPartCoordSymbol ^ n =
        (β / (2 : ℂ) ^ n) •
          ((TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n *
              TauCeti.toeplitz coordSymbol -
            TauCeti.toeplitz coordSymbol *
              (TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n) := by
    rw [hTf_pow, op_smul_toeplitz_linear_comm, div_eq_inv_mul, mul_comm β ((2 : ℂ) ^ n)⁻¹]
  calc (conjCosineOp β) ^ n
      = TauCeti.toeplitz (invLinearSymbol β) * TauCeti.toeplitz realPartCoordSymbol ^ n *
          TauCeti.toeplitz (linearSymbol β) := conjCosineOp_pow hβ n
    _ = TauCeti.toeplitz realPartCoordSymbol ^ n +
          TauCeti.toeplitz (invLinearSymbol β) *
            (TauCeti.toeplitz realPartCoordSymbol ^ n * TauCeti.toeplitz (linearSymbol β) -
              TauCeti.toeplitz (linearSymbol β) * TauCeti.toeplitz realPartCoordSymbol ^ n) :=
          conj_eq_add_sub_mul _ _ _ (toeplitz_invLinearSymbol_comp_linearSymbol hβ)
    _ = TauCeti.toeplitz realPartCoordSymbol ^ n +
          TauCeti.toeplitz (invLinearSymbol β) *
            ((β / (2 : ℂ) ^ n) •
              ((TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n *
                  TauCeti.toeplitz coordSymbol -
                TauCeti.toeplitz coordSymbol *
                  (TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n)) := by
          rw [hcomm_raw]
    _ = TauCeti.toeplitz realPartCoordSymbol ^ n +
          (β / (2 : ℂ) ^ n) •
            (TauCeti.toeplitz (invLinearSymbol β) *
              ⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n,
                TauCeti.toeplitz coordSymbol⁆) := by
          congr 1
          rw [mul_smul_op]
          congr 2

/-- **Proposition 6.2.** Commutator derivation of the upper bound
`M(conjCosineOp β) ≤ 1 + 2‖β‖ / (1 - ‖β‖) = (1 + ‖β‖) / (1 - ‖β‖)` for `‖β‖ < 1`. -/
theorem powerBound_conjCosineOp_le_via_commutator {β : ℂ} (hβ : ‖β‖ < 1) :
    powerBound (conjCosineOp β) ≤ ENNReal.ofReal (1 + 2 * ‖β‖ / (1 - ‖β‖)) := by
  have h1β : 0 < 1 - ‖β‖ := sub_pos.mpr hβ
  have hnonneg : 0 ≤ 1 + 2 * ‖β‖ / (1 - ‖β‖) := by positivity
  refine (powerBound_le_ofReal_iff hnonneg).mpr fun n ↦ ?_
  rw [conjCosineOp_pow_eq_add_commutator hβ n]
  have hTf : ‖TauCeti.toeplitz realPartCoordSymbol ^ n‖ ≤ 1 := by
    calc ‖TauCeti.toeplitz realPartCoordSymbol ^ n‖
        ≤ ‖TauCeti.toeplitz realPartCoordSymbol‖ ^ n := opNorm_pow_le _ n
      _ = 1 := by rw [norm_toeplitz_realPartCoordSymbol, one_pow]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := h2n_pos.ne'
  have hprod_le :
      ‖TauCeti.toeplitz (invLinearSymbol β) *
          ⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n,
            TauCeti.toeplitz coordSymbol⁆‖ ≤
        (1 - ‖β‖)⁻¹ * (2 * (2 : ℝ) ^ n) := by
    calc ‖TauCeti.toeplitz (invLinearSymbol β) *
            ⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n,
              TauCeti.toeplitz coordSymbol⁆‖
        ≤ ‖TauCeti.toeplitz (invLinearSymbol β)‖ *
            ‖⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n,
              TauCeti.toeplitz coordSymbol⁆‖ := opNorm_comp_le _ _
      _ ≤ (1 - ‖β‖)⁻¹ * (2 * (2 : ℝ) ^ n) := by
          rw [norm_toeplitz_invLinearSymbol hβ]
          exact mul_le_mul_of_nonneg_left (norm_lie_cosineSum_pow_coord_le n) (by positivity)
  calc ‖TauCeti.toeplitz realPartCoordSymbol ^ n +
          (β / (2 : ℂ) ^ n) •
            (TauCeti.toeplitz (invLinearSymbol β) *
              ⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n,
                TauCeti.toeplitz coordSymbol⁆)‖
      ≤ ‖TauCeti.toeplitz realPartCoordSymbol ^ n‖ +
          ‖(β / (2 : ℂ) ^ n) •
            (TauCeti.toeplitz (invLinearSymbol β) *
              ⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ n,
                TauCeti.toeplitz coordSymbol⁆)‖ := opNorm_add_le _ _
    _ ≤ 1 + (‖β‖ / (2 : ℝ) ^ n) * ((1 - ‖β‖)⁻¹ * (2 * (2 : ℝ) ^ n)) := by
        rw [opNorm_smul_eq, norm_div, norm_pow (2 : ℂ) n]
        norm_num only [Complex.norm_ofNat]
        exact add_le_add hTf (mul_le_mul_of_nonneg_left hprod_le (by positivity))
    _ = 1 + 2 * ‖β‖ / (1 - ‖β‖) := by
        field_simp

end CosinePowerUpperBounds

/-! ### Section 6.1: Propositions 6.3 and 6.4 (Lower Bounds for `M(conjCosineOp β)`) -/

section CosinePowerLowerBounds

/-- Rank-one decomposition `conjCosineOp β = T_{(z+z̄)/2} + (β / 2) k_{-β̄} e₀^*` for `‖β‖ < 1`. -/
theorem conjCosineOp_eq_add_rankOne {β : ℂ} (hβ : ‖β‖ < 1) :
    conjCosineOp β =
      TauCeti.toeplitz realPartCoordSymbol +
        (β / 2) •
          rankOneOp
            (TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩)
            (TauCeti.hardyBasis 0) := by
  have hshift := conjShiftOp_pow_eq_add_rankOne hβ (by decide : 1 ≤ 1)
  rw [pow_one, Nat.sub_self] at hshift
  rw [conjCosineOp_eq_half_add hβ, hshift, realPartCoordSymbol_def, map_smul, map_add,
    smul_add (2 : ℂ)⁻¹, smul_add (2 : ℂ)⁻¹, smul_smul, div_eq_inv_mul,
    mul_comm (2 : ℂ)⁻¹ β, ← add_assoc, pow_one, ← smul_add (2 : ℂ)⁻¹]

private theorem conjCosineOp_hardyBasis_zero {β : ℂ} (hβ : ‖β‖ < 1) :
    conjCosineOp β (TauCeti.hardyBasis 0) =
      (2 : ℂ)⁻¹ • TauCeti.hardyBasis 1 +
        (β / 2) •
          TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩ := by
  rw [conjCosineOp_eq_add_rankOne hβ, add_apply, smul_apply, rankOneOp_apply,
    inner_hardyBasis_self 0, one_smul, realPartCoordSymbol_def, map_smul, map_add,
    smul_apply, add_apply, toeplitz_coordSymbol_hardyBasis,
    toeplitz_conjCoordSymbol_hardyBasis_zero, add_zero]

private theorem inner_conjCosineOp_hardyBasis_zero_reproducingKernel {β : ℂ} (hβ : ‖β‖ < 1) :
    ⟪conjCosineOp β (TauCeti.hardyBasis 0),
        TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩⟫_ℂ =
      (starRingEnd ℂ β - β * (((1 - ‖β‖ ^ 2 : ℝ) : ℂ))) /
        (2 * (((1 - ‖β‖ ^ 2 : ℝ) : ℂ))) := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
  have h1β : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have h1β_ne : (((1 - ‖β‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr h1β.ne'
  have he1 : ⟪TauCeti.hardyBasis 1, TauCeti.HardySpace.reproducingKernel w⟫_ℂ = -β := by
    rw [← HilbertBasis.repr_apply_apply, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
    simp [w]
  have hkk :
      ⟪TauCeti.HardySpace.reproducingKernel w, TauCeti.HardySpace.reproducingKernel w⟫_ℂ =
        (((1 - ‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    rw [inner_self_eq_norm_sq_to_K, TauCeti.HardySpace.norm_reproducingKernel]
    have hw_norm : ‖(w : ℂ)‖ = ‖β‖ := by simp [w]
    rw [hw_norm]
    norm_cast
    rw [inv_pow, Real.sq_sqrt h1β.le]
    push_cast
    rfl
  change ⟪conjCosineOp β (TauCeti.hardyBasis 0), TauCeti.HardySpace.reproducingKernel w⟫_ℂ = _
  rw [conjCosineOp_hardyBasis_zero hβ, inner_add_left,
    inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
    inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace), he1, hkk]
  simp only [map_inv₀, map_ofNat, map_div₀]
  field_simp
  ring

/-- **Proposition 6.3.** For `‖β‖ < 1`,
`‖β - \bar{β}(1 - ‖β‖²)‖ / (2√(1 - ‖β‖²)) ≤ M(conjCosineOp β)`. -/
theorem le_powerBound_conjCosineOp_first {β : ℂ} (hβ : ‖β‖ < 1) :
    ENNReal.ofReal
        (‖β - starRingEnd ℂ β * (1 - ‖β‖ ^ 2)‖ / (2 * Real.sqrt (1 - ‖β‖ ^ 2))) ≤
      powerBound (conjCosineOp β) := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
  let kw := TauCeti.HardySpace.reproducingKernel w
  have h1β : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖β‖ ^ 2) := Real.sqrt_pos.mpr h1β
  have hkw_norm : ‖kw‖ = (Real.sqrt (1 - ‖β‖ ^ 2))⁻¹ := by
    rw [TauCeti.HardySpace.norm_reproducingKernel]
    simp [w]
  have hkw_pos : 0 < ‖kw‖ := by rw [hkw_norm]; positivity
  have hinner_norm :
      ‖⟪conjCosineOp β (TauCeti.hardyBasis 0), kw⟫_ℂ‖ =
        ‖β - starRingEnd ℂ β * (1 - ‖β‖ ^ 2)‖ / (2 * (1 - ‖β‖ ^ 2)) := by
    change ‖⟪conjCosineOp β (TauCeti.hardyBasis 0),
      TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩⟫_ℂ‖ = _
    rw [inner_conjCosineOp_hardyBasis_zero_reproducingKernel hβ, norm_div, norm_mul]
    have hconj :
        ‖starRingEnd ℂ β - β * (((1 - ‖β‖ ^ 2 : ℝ) : ℂ))‖ =
          ‖β - starRingEnd ℂ β * (1 - ‖β‖ ^ 2)‖ := by
      have heq :
          starRingEnd ℂ (β - starRingEnd ℂ β * (((1 - ‖β‖ ^ 2 : ℝ) : ℂ))) =
            starRingEnd ℂ β - β * (((1 - ‖β‖ ^ 2 : ℝ) : ℂ)) := by
        simp [mul_comm]
      rw [← heq, Complex.norm_conj]
      push_cast
      rfl
    rw [hconj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1β]
    norm_num
  have hle :
      ‖β - starRingEnd ℂ β * (1 - ‖β‖ ^ 2)‖ / (2 * Real.sqrt (1 - ‖β‖ ^ 2)) ≤
        ‖conjCosineOp β ^ 1‖ := by
    have hcs :
        ‖⟪conjCosineOp β (TauCeti.hardyBasis 0), kw⟫_ℂ‖ ≤
          ‖conjCosineOp β‖ * ‖kw‖ := by
      calc ‖⟪conjCosineOp β (TauCeti.hardyBasis 0), kw⟫_ℂ‖
          ≤ ‖conjCosineOp β (TauCeti.hardyBasis 0)‖ * ‖kw‖ := norm_inner_le_norm _ _
        _ ≤ (‖conjCosineOp β‖ * ‖TauCeti.hardyBasis 0‖) * ‖kw‖ := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖conjCosineOp β‖ * ‖kw‖ := by
            rw [TauCeti.hardyBasis.orthonormal.norm_eq_one 0, mul_one]
    rw [← div_le_iff₀ hkw_pos] at hcs
    have hratio :
        ‖⟪conjCosineOp β (TauCeti.hardyBasis 0), kw⟫_ℂ‖ / ‖kw‖ =
          ‖β - starRingEnd ℂ β * (1 - ‖β‖ ^ 2)‖ / (2 * Real.sqrt (1 - ‖β‖ ^ 2)) := by
      have hsq : 1 - ‖β‖ ^ 2 = Real.sqrt (1 - ‖β‖ ^ 2) ^ 2 := (Real.sq_sqrt h1β.le).symm
      have hnz : Real.sqrt (1 - ‖β‖ ^ 2) ≠ 0 := hsqrt_pos.ne'
      rw [hinner_norm, hkw_norm, div_inv_eq_mul]
      conv_lhs => rw [hsq]
      field_simp
      rw [← hsq]
    rw [pow_one, ← hratio]
    exact hcs
  calc ENNReal.ofReal
          (‖β - starRingEnd ℂ β * (1 - ‖β‖ ^ 2)‖ / (2 * Real.sqrt (1 - ‖β‖ ^ 2)))
      ≤ ENNReal.ofReal ‖conjCosineOp β ^ 1‖ := ENNReal.ofReal_le_ofReal hle
    _ = ‖conjCosineOp β ^ 1‖ₑ := ofReal_norm (conjCosineOp β ^ 1)
    _ ≤ powerBound (conjCosineOp β) := enorm_pow_le_powerBound (conjCosineOp β) 1

private theorem cosineSum_hardyBasis_zero :
    (TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) (TauCeti.hardyBasis 0) =
      TauCeti.hardyBasis 1 := by
  rw [add_apply, toeplitz_coordSymbol_hardyBasis,
    toeplitz_conjCoordSymbol_hardyBasis_zero, add_zero]

private theorem cosineSum_hardyBasis_succ (j : ℕ) :
    (TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol)
        (TauCeti.hardyBasis (j + 1)) =
      TauCeti.hardyBasis (j + 2) + TauCeti.hardyBasis j := by
  rw [add_apply, toeplitz_coordSymbol_hardyBasis,
    toeplitz_conjCoordSymbol_hardyBasis_succ]

private theorem cosineSum_sq_hardyBasis_zero :
    ((TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ 2)
        (TauCeti.hardyBasis 0) =
      TauCeti.hardyBasis 2 + TauCeti.hardyBasis 0 := by
  rw [sq, mul_apply_eq_comp, cosineSum_hardyBasis_zero, cosineSum_hardyBasis_succ]

private theorem cosineSum_cube_hardyBasis_zero :
    ((TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ 3)
        (TauCeti.hardyBasis 0) =
      TauCeti.hardyBasis 3 + (2 : ℂ) • TauCeti.hardyBasis 1 := by
  rw [pow_succ', mul_apply_eq_comp, cosineSum_sq_hardyBasis_zero, map_add,
    cosineSum_hardyBasis_succ, cosineSum_hardyBasis_zero, two_smul]
  abel

private theorem lie_cosineSum_cube_coord_hardyBasis_zero :
    ⁅(TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) ^ 3,
        TauCeti.toeplitz coordSymbol⁆ (TauCeti.hardyBasis 0) =
      TauCeti.hardyBasis 2 + (2 : ℂ) • TauCeti.hardyBasis 0 := by
  rw [lie_cosineSum_pow_coord 3, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceSub, pow_zero,
    pow_one, one_mul, mul_one, add_apply, mul_apply_eq_comp, rankOneOp_apply,
    cosineSum_sq_hardyBasis_zero, toeplitz_coordSymbol_hardyBasis,
    toeplitz_conjCoordSymbol_hardyBasis_zero, inner_add_right, inner_hardyBasis_self 0,
    inner_hardyBasis_eq_zero (by decide : 0 ≠ 1),
    inner_hardyBasis_eq_zero (by decide : 0 ≠ 2),
    one_smul, zero_smul, map_zero, zero_add, add_zero, two_smul]
  abel_nf

private theorem conjCosineOp_cube_hardyBasis_zero {β : ℂ} (hβ : ‖β‖ < 1) :
    (conjCosineOp β ^ 3) (TauCeti.hardyBasis 0) =
      ((2 : ℂ) ^ 3)⁻¹ •
        ((TauCeti.hardyBasis 3 + (2 : ℂ) • TauCeti.hardyBasis 1) +
          β • TauCeti.toeplitz (invLinearSymbol β)
            (TauCeti.hardyBasis 2 + (2 : ℂ) • TauCeti.hardyBasis 0)) := by
  rw [conjCosineOp_pow_eq_add_commutator hβ 3, add_apply,
    smul_apply, mul_apply_eq_comp, lie_cosineSum_cube_coord_hardyBasis_zero]
  have hTf3 :
      (TauCeti.toeplitz realPartCoordSymbol ^ 3) (TauCeti.hardyBasis 0) =
        ((2 : ℂ) ^ 3)⁻¹ • (TauCeti.hardyBasis 3 + (2 : ℂ) • TauCeti.hardyBasis 1) := by
    have h1 :
        TauCeti.toeplitz realPartCoordSymbol =
          (2 : ℂ)⁻¹ • (TauCeti.toeplitz coordSymbol + TauCeti.toeplitz conjCoordSymbol) := by
      rw [realPartCoordSymbol_def, map_smul, map_add]
    rw [h1, smul_op_pow, inv_pow, smul_apply, cosineSum_cube_hardyBasis_zero]
  rw [hTf3, div_eq_inv_mul, ← smul_smul, ← smul_add]

private theorem inner_conjCosineOp_cube_hardyBasis_zero_reproducingKernel {β : ℂ}
    (hβ : ‖β‖ < 1) :
    ⟪(conjCosineOp β ^ 3) (TauCeti.hardyBasis 0),
        TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩⟫_ℂ =
      ((2 : ℂ) ^ 3)⁻¹ *
        (starRingEnd ℂ β * (2 + β ^ 2) / (((1 - ‖β‖ ^ 2 : ℝ) : ℂ)) - 2 * β - β ^ 3) := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have hdisk_e (k : ℕ) : (TauCeti.hardyBasis k).diskFunction w = (-starRingEnd ℂ β) ^ k := by
    rw [TauCeti.HardySpace.diskFunction_hardyBasis]
  have hdisk_inv0 :
      (TauCeti.toeplitz (invLinearSymbol β) (TauCeti.hardyBasis 0)).diskFunction w =
        (((1 - ‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    rw [diskFunction_toeplitz_invLinearSymbol_hardyBasis_zero hβ hw]
    have hden : (1 : ℂ) + β * (w : ℂ) = (((1 - ‖β‖ ^ 2 : ℝ) : ℂ)) := by
      have hw_val : (w : ℂ) = -starRingEnd ℂ β := rfl
      rw [hw_val, mul_neg, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← sub_eq_add_neg, ← Complex.ofReal_sub]
    rw [hden]
  have hdisk_inv20 :
      (TauCeti.toeplitz (invLinearSymbol β)
          (TauCeti.hardyBasis 2 + (2 : ℂ) • TauCeti.hardyBasis 0)).diskFunction w =
        (((1 - ‖β‖ ^ 2 : ℝ) : ℂ))⁻¹ * (2 + starRingEnd ℂ β ^ 2) := by
    rw [diskFunction_toeplitz_of_mem_hardyMultiplierAlgebra
      (invLinearSymbol_mem_hardyMultiplierAlgebra hβ), hdisk_inv0,
      (TauCeti.hardyBasis 2).diskFunction_add _ hw, TauCeti.HardySpace.diskFunction_smul,
      hdisk_e 2, hdisk_e 0]
    congr 1
    ring
  have hdisk_all :
      ((TauCeti.hardyBasis 3 + (2 : ℂ) • TauCeti.hardyBasis 1) +
        β • TauCeti.toeplitz (invLinearSymbol β)
          (TauCeti.hardyBasis 2 + (2 : ℂ) • TauCeti.hardyBasis 0)).diskFunction w =
        β * (2 + starRingEnd ℂ β ^ 2) / (((1 - ‖β‖ ^ 2 : ℝ) : ℂ)) -
          2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3 := by
    rw [(TauCeti.hardyBasis 3 + (2 : ℂ) • TauCeti.hardyBasis 1).diskFunction_add _ hw,
      (TauCeti.hardyBasis 3).diskFunction_add _ hw,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_smul,
      hdisk_e 3, hdisk_e 1, hdisk_inv20]
    ring
  change ⟪(conjCosineOp β ^ 3) (TauCeti.hardyBasis 0), TauCeti.HardySpace.reproducingKernel w⟫_ℂ = _
  rw [conjCosineOp_cube_hardyBasis_zero hβ,
    inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
    ← inner_conj_symm _ (TauCeti.HardySpace.reproducingKernel w),
    TauCeti.HardySpace.inner_reproducingKernel, hdisk_all]
  simp only [map_inv₀, map_pow, map_ofNat, map_sub, map_div₀, map_mul, map_add,
    starRingEnd_self_apply, Complex.conj_ofReal]

private theorem le_norm_conjCosineOp_hardyBasis_zero {β : ℂ} (hβ : ‖β‖ < 1) :
    Real.sqrt ((2 * (1 - ‖β‖ ^ 2) ^ 2 - 2 * (1 - ‖β‖ ^ 2) + 1) / (4 * (1 - ‖β‖ ^ 2))) ≤
      ‖conjCosineOp β (TauCeti.hardyBasis 0)‖ := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
  let kw := TauCeti.HardySpace.reproducingKernel w
  have h1β : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have he1 : ⟪TauCeti.hardyBasis 1, kw⟫_ℂ = -β := by
    rw [← HilbertBasis.repr_apply_apply, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
    simp [w]
  have hkw_sq :
      ‖TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩‖ ^ 2 =
        (1 - ‖β‖ ^ 2)⁻¹ := by
    change ‖kw‖ ^ 2 = _
    rw [TauCeti.HardySpace.norm_reproducingKernel]
    have hw_norm : ‖(w : ℂ)‖ = ‖β‖ := by simp [w]
    rw [hw_norm, inv_pow, Real.sq_sqrt h1β.le]
  have hnorm_sq :
      ‖conjCosineOp β (TauCeti.hardyBasis 0)‖ ^ 2 =
        1 / 4 + ‖β‖ ^ 2 / (4 * (1 - ‖β‖ ^ 2)) - (β ^ 2).re / 2 := by
    rw [conjCosineOp_hardyBasis_zero hβ, norm_add_sq (𝕜 := ℂ),
      norm_smul, norm_smul, norm_inv,
      norm_div, TauCeti.hardyBasis.orthonormal.norm_eq_one 1, mul_one,
      inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace), he1]
    simp only [Complex.norm_ofNat, map_inv₀, map_ofNat, mul_pow, inv_pow, hkw_sq,
      RCLike.re_to_complex]
    have hre : ((2 : ℂ)⁻¹ * ((β / 2) * -β)).re = -(β ^ 2).re / 4 := by
      have heq : (2 : ℂ)⁻¹ * ((β / 2) * -β) = -(β ^ 2) / 4 := by ring
      rw [heq, Complex.div_ofNat_re, Complex.neg_re]
    rw [hre]
    field_simp
    ring
  have hre_le : (β ^ 2).re ≤ ‖β‖ ^ 2 := by
    calc (β ^ 2).re ≤ ‖β ^ 2‖ := Complex.re_le_norm _
      _ = ‖β‖ ^ 2 := norm_pow β 2
  have hsq_ge :
      (2 * (1 - ‖β‖ ^ 2) ^ 2 - 2 * (1 - ‖β‖ ^ 2) + 1) / (4 * (1 - ‖β‖ ^ 2)) ≤
        ‖conjCosineOp β (TauCeti.hardyBasis 0)‖ ^ 2 := by
    rw [hnorm_sq, div_le_iff₀ (by positivity)]
    have hmul :
        (1 / 4 + ‖β‖ ^ 2 / (4 * (1 - ‖β‖ ^ 2)) - (β ^ 2).re / 2) * (4 * (1 - ‖β‖ ^ 2)) =
          (1 - ‖β‖ ^ 2) + ‖β‖ ^ 2 - 2 * (β ^ 2).re * (1 - ‖β‖ ^ 2) := by
      field_simp
      ring
    rw [hmul]
    nlinarith [norm_nonneg β]
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq_ge⟩

/-- **Proposition 6.4.** For `‖β‖ < 1`,
`(√(1 - ‖β‖²) / 8) ‖(2 + \bar{β}²) / (1 - ‖β‖²) - 2\bar{β} - \bar{β}³‖ ≤ M(conjCosineOp β)`. -/
theorem le_powerBound_conjCosineOp_second {β : ℂ} (hβ : ‖β‖ < 1) :
    ENNReal.ofReal
        ((Real.sqrt (1 - ‖β‖ ^ 2) / 8) *
          ‖(2 + starRingEnd ℂ β ^ 2) / (1 - ‖β‖ ^ 2) -
            2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖) ≤
      powerBound (conjCosineOp β) := by
  set t : ℝ := 1 - ‖β‖ ^ 2
  have ht_pos : 0 < t := by dsimp [t]; nlinarith [norm_nonneg β]
  have ht_le_one : t ≤ 1 := by dsimp [t]; nlinarith [norm_nonneg β]
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hβ_le : ‖β‖ ≤ 1 - t / 2 := by
    have hsq_le : ‖β‖ ^ 2 ≤ (1 - t / 2) ^ 2 := by dsimp [t]; nlinarith [sq_nonneg t]
    exact le_of_sq_le_sq hsq_le (by linarith)
  have hnum_le :
      ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
        2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ ≤
        (3 - t) / t + (1 - t / 2) * (3 - t) := by
    have h2b : ‖(2 : ℂ) + starRingEnd ℂ β ^ 2‖ ≤ 3 - t := by
      calc ‖(2 : ℂ) + starRingEnd ℂ β ^ 2‖
          ≤ ‖(2 : ℂ)‖ + ‖starRingEnd ℂ β ^ 2‖ := norm_add_le _ _
        _ = 2 + ‖β‖ ^ 2 := by rw [norm_pow, Complex.norm_conj]; norm_num
        _ = 3 - t := by dsimp [t]; ring
    have h1 : ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ)‖ ≤ (3 - t) / t := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact div_le_div_of_nonneg_right h2b ht_pos.le
    have h2 : ‖2 * starRingEnd ℂ β + starRingEnd ℂ β ^ 3‖ ≤ (1 - t / 2) * (3 - t) := by
      have hfac :
          2 * starRingEnd ℂ β + starRingEnd ℂ β ^ 3 =
            starRingEnd ℂ β * (2 + starRingEnd ℂ β ^ 2) := by ring
      rw [hfac, norm_mul, Complex.norm_conj]
      exact mul_le_mul hβ_le h2b (norm_nonneg _) (by linarith)
    have hrew :
        (2 + starRingEnd ℂ β ^ 2) / (t : ℂ) - 2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3 =
          (2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
            (2 * starRingEnd ℂ β + starRingEnd ℂ β ^ 3) := by
      ring
    rw [hrew]
    calc ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
            (2 * starRingEnd ℂ β + starRingEnd ℂ β ^ 3)‖
        ≤ ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ)‖ +
            ‖2 * starRingEnd ℂ β + starRingEnd ℂ β ^ 3‖ := norm_sub_le _ _
      _ ≤ (3 - t) / t + (1 - t / 2) * (3 - t) := add_le_add h1 h2
  have hupper :
      (Real.sqrt t / 8) *
          ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
            2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ ≤
        (3 - t) * (2 + 2 * t - t ^ 2) / (16 * Real.sqrt t) := by
    calc (Real.sqrt t / 8) *
            ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
              2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖
        ≤ (Real.sqrt t / 8) * ((3 - t) / t + (1 - t / 2) * (3 - t)) :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ = (3 - t) * (2 + 2 * t - t ^ 2) / (16 * Real.sqrt t) := by
          have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
          have hnz : Real.sqrt t ≠ 0 := hsqrt_pos.ne'
          calc (Real.sqrt t / 8) * ((3 - t) / t + (1 - t / 2) * (3 - t))
              = (Real.sqrt t / 8) * ((3 - t) / Real.sqrt t ^ 2 + (1 - t / 2) * (3 - t)) := by
                  rw [hsq]
            _ = (3 - t) * (2 + 2 * t - t ^ 2) / (16 * Real.sqrt t) := by
                  field_simp
                  rw [hsq]
                  ring
  have hpoly_bound : (3 - t) * (2 + 2 * t - t ^ 2) ≤ 6 + 4 * t - 4 * t ^ 2 := by
    nlinarith [sq_nonneg t]
  have hpoly_nonneg : 0 ≤ (3 - t) * (2 + 2 * t - t ^ 2) := by
    nlinarith [sq_nonneg t]
  have hgoal_rew :
      (Real.sqrt (1 - ‖β‖ ^ 2) / 8) *
          ‖(2 + starRingEnd ℂ β ^ 2) / (1 - ‖β‖ ^ 2) -
            2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ =
        (Real.sqrt t / 8) *
          ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
            2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ := by
    dsimp [t]
    push_cast
    rfl
  rw [hgoal_rew]
  by_cases ht_small : t ≤ 19 / 100
  · have hquad : (6 + 4 * t - 4 * t ^ 2) ^ 2 ≤ 64 * (2 * t ^ 2 - 2 * t + 1) := by
      nlinarith [sq_nonneg t, sq_nonneg (19 / 100 - t)]
    have hpoly :
        ((3 - t) * (2 + 2 * t - t ^ 2)) ^ 2 ≤ 64 * (2 * t ^ 2 - 2 * t + 1) := by
      nlinarith
    have hrat_sq :
        ((3 - t) * (2 + 2 * t - t ^ 2) / (16 * Real.sqrt t)) ^ 2 ≤
          (2 * t ^ 2 - 2 * t + 1) / (4 * t) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt ht_pos.le,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hrat_le :
        (3 - t) * (2 + 2 * t - t ^ 2) / (16 * Real.sqrt t) ≤
          Real.sqrt ((2 * t ^ 2 - 2 * t + 1) / (4 * t)) :=
      Real.le_sqrt_of_sq_le hrat_sq
    have hA1 : ‖conjCosineOp β (TauCeti.hardyBasis 0)‖ ≤ ‖conjCosineOp β ^ 1‖ := by
      rw [pow_one]
      calc ‖conjCosineOp β (TauCeti.hardyBasis 0)‖
          ≤ ‖conjCosineOp β‖ * ‖TauCeti.hardyBasis 0‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖conjCosineOp β‖ := by
            rw [TauCeti.hardyBasis.orthonormal.norm_eq_one 0, mul_one]
    have hle_norm :
        (Real.sqrt t / 8) *
            ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
              2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ ≤
          ‖conjCosineOp β ^ 1‖ :=
      hupper.trans (hrat_le.trans ((le_norm_conjCosineOp_hardyBasis_zero hβ).trans hA1))
    calc ENNReal.ofReal
            ((Real.sqrt t / 8) *
              ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
                2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖)
        ≤ ENNReal.ofReal ‖conjCosineOp β ^ 1‖ := ENNReal.ofReal_le_ofReal hle_norm
      _ = ‖conjCosineOp β ^ 1‖ₑ := ofReal_norm (conjCosineOp β ^ 1)
      _ ≤ powerBound (conjCosineOp β) := enorm_pow_le_powerBound (conjCosineOp β) 1
  · push Not at ht_small
    have hquad : (6 + 4 * t - 4 * t ^ 2) ^ 2 ≤ 256 * t := by
      nlinarith [sq_nonneg (t - 19 / 100), sq_nonneg (t - 1 / 2), sq_nonneg (1 - t)]
    have hpoly : ((3 - t) * (2 + 2 * t - t ^ 2)) ^ 2 ≤ 256 * t := by
      nlinarith
    have hrat_sq :
        ((3 - t) * (2 + 2 * t - t ^ 2) / (16 * Real.sqrt t)) ^ 2 ≤ 1 ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt ht_pos.le, one_pow, div_le_one (by positivity)]
      nlinarith
    have hrat_le : (3 - t) * (2 + 2 * t - t ^ 2) / (16 * Real.sqrt t) ≤ 1 :=
      le_of_sq_le_sq hrat_sq zero_le_one
    calc ENNReal.ofReal
            ((Real.sqrt t / 8) *
              ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
                2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖)
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hupper.trans hrat_le)
      _ = 1 := ENNReal.ofReal_one
      _ ≤ powerBound (conjCosineOp β) := one_le_powerBound (conjCosineOp β)

end CosinePowerLowerBounds

/-! ### Non-normality of `conjCosineOp β` -/

section CosineNonNormality

private theorem conjCosineOp_hardyBasis_succ {β : ℂ} (hβ : ‖β‖ < 1) (j : ℕ) :
    conjCosineOp β (TauCeti.hardyBasis (j + 1)) =
      (2 : ℂ)⁻¹ • (TauCeti.hardyBasis (j + 2) + TauCeti.hardyBasis j) := by
  rw [conjCosineOp_eq_half_add hβ, smul_apply, add_apply,
    toeplitz_coordSymbol_hardyBasis, conjShiftOp_hardyBasis_succ hβ j]

private theorem norm_sq_ge_three_orthonormal {x u v w : TauCeti.HardySpace}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : ⟪u, v⟫_ℂ = 0) (huw : ⟪u, w⟫_ℂ = 0) (hvw : ⟪v, w⟫_ℂ = 0) :
    ‖⟪u, x⟫_ℂ‖ ^ 2 + ‖⟪v, x⟫_ℂ‖ ^ 2 + ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p := ⟪u, x⟫_ℂ • u + ⟪v, x⟫_ℂ • v + ⟪w, x⟫_ℂ • w
  let r := x - p
  have hvu : ⟪v, u⟫_ℂ = 0 := inner_eq_zero_symm.mpr huv
  have hwu : ⟪w, u⟫_ℂ = 0 := inner_eq_zero_symm.mpr huw
  have hwv : ⟪w, v⟫_ℂ = 0 := inner_eq_zero_symm.mpr hvw
  have hpu : ⟪u, r⟫_ℂ = 0 := by
    simp only [r, p, inner_sub_right, inner_add_right,
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_self_eq_norm_sq_to_K, hu, huv, huw, mul_zero, add_zero, mul_one,
      Complex.coe_algebraMap, Complex.ofReal_one, one_pow]
    ring
  have hpv : ⟪v, r⟫_ℂ = 0 := by
    simp only [r, p, inner_sub_right, inner_add_right,
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_self_eq_norm_sq_to_K, hv, hvu, hvw, mul_zero, zero_add, add_zero, mul_one,
      Complex.coe_algebraMap, Complex.ofReal_one, one_pow]
    ring
  have hpw : ⟪w, r⟫_ℂ = 0 := by
    simp only [r, p, inner_sub_right, inner_add_right,
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_self_eq_norm_sq_to_K, hw, hwu, hwv, mul_zero, zero_add, mul_one,
      Complex.coe_algebraMap, Complex.ofReal_one, one_pow]
    ring
  have hpr : ⟪p, r⟫_ℂ = 0 := by
    simp only [p, inner_add_left, inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
      hpu, hpv, hpw, mul_zero, add_zero]
  have hx_eq : x = p + r := (add_sub_cancel p x).symm
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p r hpr
  rw [← hx_eq] at hpyth
  have hp_orth1 : ⟪⟪u, x⟫_ℂ • u, ⟪v, x⟫_ℂ • v⟫_ℂ = 0 := by
    simp [inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace), huv]
  have hp_orth2 : ⟪⟪u, x⟫_ℂ • u + ⟪v, x⟫_ℂ • v, ⟪w, x⟫_ℂ • w⟫_ℂ = 0 := by
    simp [inner_add_left, inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace), huw, hvw]
  have hp_norm1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hp_orth1
  have hp_norm2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hp_orth2
  simp only [norm_smul, hu, hv, hw, mul_one, ← sq] at hp_norm1 hp_norm2
  nlinarith [sq_nonneg ‖r‖]

/-- For `0 < ‖β‖ < 1`, the conjugated real-part Toeplitz operator `conjCosineOp β` is not
normal (`¬ IsStarNormal (conjCosineOp β)`). -/
theorem not_isStarNormal_conjCosineOp {β : ℂ} (hβ₀ : β ≠ 0) (hβ : ‖β‖ < 1) :
    ¬ IsStarNormal (conjCosineOp β) := by
  intro hnorm
  have heq1 := (ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hnorm)
    (TauCeti.hardyBasis 1)
  have heq0 := (ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hnorm)
    (TauCeti.hardyBasis 0)
  have hAe1_sq : ‖conjCosineOp β (TauCeti.hardyBasis 1)‖ ^ 2 = 1 / 2 := by
    rw [conjCosineOp_hardyBasis_succ hβ 0, norm_smul, norm_inv, mul_pow,
      norm_add_sq (𝕜 := ℂ), inner_hardyBasis_eq_zero (by decide : 2 ≠ 0)]
    simp only [Complex.norm_ofNat, inv_pow, TauCeti.hardyBasis.orthonormal.norm_eq_one,
      one_pow, RCLike.re_to_complex, Complex.zero_re, mul_zero, add_zero]
    norm_num
  have hadj1_norm_sq :
      ‖(conjCosineOp β).adjoint (TauCeti.hardyBasis 1)‖ ^ 2 =
        ‖1 - β ^ 2‖ ^ 2 / 4 + 1 / 4 := by
    have hadj1_eq :
        (conjCosineOp β).adjoint (TauCeti.hardyBasis 1) =
          ((1 - starRingEnd ℂ β ^ 2) / 2) • TauCeti.hardyBasis 0 +
            (2 : ℂ)⁻¹ • TauCeti.hardyBasis 2 := by
      refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun j ↦ ?_))
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
        ContinuousLinearMap.adjoint_inner_right, inner_add_right,
        inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
        inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace)]
      rcases j with _ | _ | _ | j
      · let w : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
        have hkw1 : ⟪TauCeti.HardySpace.reproducingKernel w, TauCeti.hardyBasis 1⟫_ℂ =
            -starRingEnd ℂ β := by
          rw [TauCeti.HardySpace.inner_reproducingKernel,
            TauCeti.HardySpace.diskFunction_hardyBasis]
          simp [w]
        change ⟪conjCosineOp β (TauCeti.hardyBasis 0), TauCeti.hardyBasis 1⟫_ℂ = _
        rw [conjCosineOp_hardyBasis_zero hβ, inner_add_left,
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
          inner_hardyBasis_self 1, hkw1, inner_hardyBasis_self 0,
          inner_hardyBasis_eq_zero (by decide : 0 ≠ 2)]
        simp only [map_inv₀, map_ofNat, map_div₀, mul_one, mul_zero, add_zero]
        ring
      · rw [conjCosineOp_hardyBasis_succ hβ 0,
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace), inner_add_left,
          inner_hardyBasis_eq_zero (by decide : 2 ≠ 1),
          inner_hardyBasis_eq_zero (by decide : 0 ≠ 1),
          inner_hardyBasis_eq_zero (by decide : 1 ≠ 0),
          inner_hardyBasis_eq_zero (by decide : 1 ≠ 2)]
        simp
      · rw [conjCosineOp_hardyBasis_succ hβ 1,
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace), inner_add_left,
          inner_hardyBasis_eq_zero (by decide : 3 ≠ 1), inner_hardyBasis_self 1,
          inner_hardyBasis_eq_zero (by decide : 2 ≠ 0), inner_hardyBasis_self 2]
        simp [map_ofNat]
      · rw [conjCosineOp_hardyBasis_succ hβ (j + 2),
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace), inner_add_left,
          inner_hardyBasis_eq_zero (by omega), inner_hardyBasis_eq_zero (by omega),
          inner_hardyBasis_eq_zero (by omega), inner_hardyBasis_eq_zero (by omega)]
        simp
    have hconj1 : ‖1 - starRingEnd ℂ β ^ 2‖ = ‖1 - β ^ 2‖ := by
      have heq : starRingEnd ℂ (1 - β ^ 2) = 1 - starRingEnd ℂ β ^ 2 := by simp
      rw [← heq, Complex.norm_conj]
    rw [hadj1_eq, norm_add_sq (𝕜 := ℂ)]
    simp only [norm_smul, norm_div, norm_inv,
      TauCeti.hardyBasis.orthonormal.norm_eq_one,
      inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_hardyBasis_eq_zero (by decide : 0 ≠ 2), hconj1,
      Complex.norm_ofNat, mul_one, mul_zero, RCLike.re_to_complex, Complex.zero_re, add_zero]
    ring
  have h1m_eq : ‖1 - β ^ 2‖ ^ 2 = 1 := by
    have hsq : ‖conjCosineOp β (TauCeti.hardyBasis 1)‖ ^ 2 =
        ‖(conjCosineOp β).adjoint (TauCeti.hardyBasis 1)‖ ^ 2 :=
      congrArg (fun r : ℝ ↦ r ^ 2) heq1
    linarith
  have hadj0_norm_sq :
      ‖(conjCosineOp β).adjoint (TauCeti.hardyBasis 0)‖ ^ 2 = ‖β‖ ^ 2 / 4 + 1 / 4 := by
    have hadj0_eq :
        (conjCosineOp β).adjoint (TauCeti.hardyBasis 0) =
          (starRingEnd ℂ β / 2) • TauCeti.hardyBasis 0 +
            (2 : ℂ)⁻¹ • TauCeti.hardyBasis 1 := by
      refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun j ↦ ?_))
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
        ContinuousLinearMap.adjoint_inner_right, inner_add_right,
        inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
        inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace)]
      rcases j with _ | _ | j
      · let w : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
        have hkw0 : ⟪TauCeti.HardySpace.reproducingKernel w, TauCeti.hardyBasis 0⟫_ℂ = 1 := by
          rw [TauCeti.HardySpace.inner_reproducingKernel,
            TauCeti.HardySpace.diskFunction_hardyBasis]
          simp
        change ⟪conjCosineOp β (TauCeti.hardyBasis 0), TauCeti.hardyBasis 0⟫_ℂ = _
        rw [conjCosineOp_hardyBasis_zero hβ, inner_add_left,
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
          inner_hardyBasis_eq_zero (by decide : 1 ≠ 0), hkw0,
          inner_hardyBasis_self 0, inner_hardyBasis_eq_zero (by decide : 0 ≠ 1)]
        simp [map_div₀, map_ofNat]
      · rw [conjCosineOp_hardyBasis_succ hβ 0,
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace), inner_add_left,
          inner_hardyBasis_eq_zero (by decide : 2 ≠ 0), inner_hardyBasis_self 0,
          inner_hardyBasis_eq_zero (by decide : 1 ≠ 0), inner_hardyBasis_self 1]
        simp [map_ofNat]
      · rw [conjCosineOp_hardyBasis_succ hβ (j + 1),
          inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace), inner_add_left,
          inner_hardyBasis_eq_zero (by omega), inner_hardyBasis_eq_zero (by omega),
          inner_hardyBasis_eq_zero (by omega), inner_hardyBasis_eq_zero (by omega)]
        simp
    rw [hadj0_eq, norm_add_sq (𝕜 := ℂ)]
    simp only [norm_smul, norm_div, norm_inv,
      TauCeti.hardyBasis.orthonormal.norm_eq_one,
      inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_hardyBasis_eq_zero (by decide : 0 ≠ 1),
      Complex.norm_conj, Complex.norm_ofNat, mul_one, mul_zero,
      RCLike.re_to_complex, Complex.zero_re, add_zero]
    ring
  let w : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
  have hkw_coord (k : ℕ) :
      ⟪TauCeti.hardyBasis k, TauCeti.HardySpace.reproducingKernel w⟫_ℂ = (-β) ^ k := by
    rw [← HilbertBasis.repr_apply_apply, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
    simp [w]
  have hAe0_e0 : ⟪TauCeti.hardyBasis 0, conjCosineOp β (TauCeti.hardyBasis 0)⟫_ℂ = β / 2 := by
    rw [conjCosineOp_hardyBasis_zero hβ, inner_add_right,
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_hardyBasis_eq_zero (by decide : 0 ≠ 1), hkw_coord 0]
    simp
  have hAe0_e1 :
      ⟪TauCeti.hardyBasis 1, conjCosineOp β (TauCeti.hardyBasis 0)⟫_ℂ = (1 - β ^ 2) / 2 := by
    rw [conjCosineOp_hardyBasis_zero hβ, inner_add_right,
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_hardyBasis_self 1, hkw_coord 1]
    ring
  have hAe0_e2 :
      ⟪TauCeti.hardyBasis 2, conjCosineOp β (TauCeti.hardyBasis 0)⟫_ℂ = (β / 2) * (-β) ^ 2 := by
    rw [conjCosineOp_hardyBasis_zero hβ, inner_add_right,
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_hardyBasis_eq_zero (by decide : 2 ≠ 1), hkw_coord 2]
    simp
  have hAe0_ge :
      ‖β‖ ^ 2 / 4 + ‖1 - β ^ 2‖ ^ 2 / 4 + ‖β‖ ^ 6 / 4 ≤
        ‖conjCosineOp β (TauCeti.hardyBasis 0)‖ ^ 2 := by
    have h3 := norm_sq_ge_three_orthonormal
      (x := conjCosineOp β (TauCeti.hardyBasis 0))
      (TauCeti.hardyBasis.orthonormal.norm_eq_one 0)
      (TauCeti.hardyBasis.orthonormal.norm_eq_one 1)
      (TauCeti.hardyBasis.orthonormal.norm_eq_one 2)
      (inner_hardyBasis_eq_zero (by decide))
      (inner_hardyBasis_eq_zero (by decide))
      (inner_hardyBasis_eq_zero (by decide))
    simp only [hAe0_e0, hAe0_e1, hAe0_e2, norm_div, norm_mul, norm_pow, norm_neg,
      Complex.norm_ofNat] at h3
    linarith [show (‖β‖ / 2) ^ 2 + (‖1 - β ^ 2‖ / 2) ^ 2 + (‖β‖ / 2 * ‖β‖ ^ 2) ^ 2 =
      ‖β‖ ^ 2 / 4 + ‖1 - β ^ 2‖ ^ 2 / 4 + ‖β‖ ^ 6 / 4 by ring]
  have hsq0 : ‖conjCosineOp β (TauCeti.hardyBasis 0)‖ ^ 2 =
      ‖(conjCosineOp β).adjoint (TauCeti.hardyBasis 0)‖ ^ 2 :=
    congrArg (fun r : ℝ ↦ r ^ 2) heq0
  have hβ_pos : 0 < ‖β‖ ^ 6 := by positivity
  linarith

end CosineNonNormality

/-! ### Section 3: Theorem 3.3 and Corollary 3.2 -/

section MainTheorem33

/-- **Theorem 3.3 (Power bound).** For `‖β‖ < 1`,
`max { |β - \bar{β}(1 - ‖β‖²)| / (2√(1 - ‖β‖²)),
       (√(1 - ‖β‖²) / 8) |(2 + \bar{β}²) / (1 - ‖β‖²) - 2\bar{β} - \bar{β}³| } ≤
 M(conjCosineOp β) ≤ (1 + ‖β‖) / (1 - ‖β‖)`. -/
theorem theorem_3_3_powerBound {β : ℂ} (hβ : ‖β‖ < 1) :
    ENNReal.ofReal
        (max (‖β - starRingEnd ℂ β * (1 - ‖β‖ ^ 2)‖ / (2 * Real.sqrt (1 - ‖β‖ ^ 2)))
          ((Real.sqrt (1 - ‖β‖ ^ 2) / 8) *
            ‖(2 + starRingEnd ℂ β ^ 2) / (1 - ‖β‖ ^ 2) -
              2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖)) ≤
      powerBound (conjCosineOp β) ∧
    powerBound (conjCosineOp β) ≤ ENNReal.ofReal ((1 + ‖β‖) / (1 - ‖β‖)) := by
  refine ⟨?_, powerBound_conjCosineOp_le hβ⟩
  rw [ENNReal.ofReal_max]
  exact max_le (le_powerBound_conjCosineOp_first hβ) (le_powerBound_conjCosineOp_second hβ)

/-- **Theorem 3.3 (Kreiss-Ritt resolvent bound).** For `‖β‖ < 1`,
`max { 1, √(M(conjCosineOp β) / (2e)) } ≤ P(conjCosineOp β) ≤ (1 + ‖β‖) / (1 - ‖β‖)`. -/
theorem theorem_3_3_kreissResolventBound {β : ℂ} (hβ : ‖β‖ < 1) :
    max 1
        (ENNReal.ofReal
          (Real.sqrt ((powerBound (conjCosineOp β)).toReal / (2 * Real.exp 1)))) ≤
      kreissResolventBound (conjCosineOp β) ∧
    kreissResolventBound (conjCosineOp β) ≤ ENNReal.ofReal ((1 + ‖β‖) / (1 - ‖β‖)) := by
  have hP_lt := kreissResolventBound_conjCosineOp_lt_top hβ
  refine ⟨max_le (one_le_kreissResolventBound_conjCosineOp hβ) ?_,
    kreissResolventBound_conjCosineOp_le hβ⟩
  calc ENNReal.ofReal
          (Real.sqrt ((powerBound (conjCosineOp β)).toReal / (2 * Real.exp 1)))
      ≤ ENNReal.ofReal (kreissResolventBound (conjCosineOp β)).toReal :=
        ENNReal.ofReal_le_ofReal
          (sqrt_toReal_powerBound_div_le_toReal_kreissResolventBound_conjCosineOp hβ hP_lt)
    _ = kreissResolventBound (conjCosineOp β) := ENNReal.ofReal_toReal hP_lt.ne

/-- **Corollary 3.2.** As `‖β‖ → 1⁻` (quantified uniformly on `1/2 ≤ ‖β‖ < 1`),
`M(conjCosineOp β)` grows between `c₁ (1 - ‖β‖)^(-1/2)` and `2 (1 - ‖β‖)^(-1)`, and
`P(conjCosineOp β)` grows between `c₂ (1 - ‖β‖)^(-1/4)` and `2 (1 - ‖β‖)^(-1)`. -/
theorem corollary_3_2_asymptotic_growth {β : ℂ} (hβ₀ : (1 : ℝ) / 2 ≤ ‖β‖) (hβ : ‖β‖ < 1) :
    ENNReal.ofReal ((1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)) ≤
        powerBound (conjCosineOp β) ∧
      powerBound (conjCosineOp β) ≤
        ENNReal.ofReal (2 * (1 - ‖β‖) ^ (-(1 : ℝ))) ∧
      ENNReal.ofReal ((1 / (8 * Real.sqrt (2 * Real.exp 1))) * (1 - ‖β‖) ^ (-(1 : ℝ) / 4)) ≤
        kreissResolventBound (conjCosineOp β) ∧
      kreissResolventBound (conjCosineOp β) ≤
        ENNReal.ofReal (2 * (1 - ‖β‖) ^ (-(1 : ℝ))) := by
  have h1m : 0 < 1 - ‖β‖ := sub_pos.mpr hβ
  have h1m_le_one : 1 - ‖β‖ ≤ 1 := by nlinarith [norm_nonneg β]
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖β‖) := Real.sqrt_pos.mpr h1m
  have hrpow_half : (1 - ‖β‖) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - ‖β‖))⁻¹ := by
    have hneg : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
    rw [hneg, Real.rpow_neg h1m.le, ← Real.sqrt_eq_rpow]
  have hrpow_one : (1 - ‖β‖) ^ (-(1 : ℝ)) = (1 - ‖β‖)⁻¹ := Real.rpow_neg_one (1 - ‖β‖)
  have hupper_ratio : (1 + ‖β‖) / (1 - ‖β‖) ≤ 2 * (1 - ‖β‖) ^ (-(1 : ℝ)) := by
    rw [hrpow_one, div_eq_mul_inv]
    gcongr
    linarith
  have hM_lower :
      ENNReal.ofReal ((1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)) ≤ powerBound (conjCosineOp β) := by
    set t : ℝ := 1 - ‖β‖ ^ 2
    have ht_pos : 0 < t := by dsimp [t]; nlinarith [norm_nonneg β]
    have ht_le : t ≤ 2 * (1 - ‖β‖) := by dsimp [t]; nlinarith [norm_nonneg β]
    have ht_ge : 1 - ‖β‖ ≤ t := by dsimp [t]; nlinarith [norm_nonneg β]
    by_cases ht_quarter : 1 / 4 ≤ t
    · have h1m_ge : 1 / 8 ≤ 1 - ‖β‖ := by linarith
      have hsqrt_ge : 1 / 4 ≤ Real.sqrt (1 - ‖β‖) := by
        calc (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by
              rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (1 - ‖β‖) := Real.sqrt_le_sqrt (by linarith)
      have hinv_le : (Real.sqrt (1 - ‖β‖))⁻¹ ≤ 4 := by
        calc (Real.sqrt (1 - ‖β‖))⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt_ge
          _ = 4 := by norm_num
      have hle1 : (1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2) ≤ 1 := by
        rw [hrpow_half]
        linarith
      calc ENNReal.ofReal ((1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2))
          ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hle1
        _ = 1 := ENNReal.ofReal_one
        _ ≤ powerBound (conjCosineOp β) := one_le_powerBound (conjCosineOp β)
    · push Not at ht_quarter
      have hnum_ge :
          1 / (4 * t) ≤
            ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
              2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ := by
        have hmain : 1 / t ≤ ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ)‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
          gcongr
          have htri := norm_sub_norm_le (2 : ℂ) (-(starRingEnd ℂ β ^ 2))
          rw [sub_neg_eq_add, norm_neg, norm_pow, Complex.norm_conj] at htri
          norm_num only [Complex.norm_ofNat] at htri
          nlinarith [norm_nonneg β]
        have htail : ‖2 * starRingEnd ℂ β + starRingEnd ℂ β ^ 3‖ ≤ 3 := by
          calc ‖2 * starRingEnd ℂ β + starRingEnd ℂ β ^ 3‖
              ≤ ‖2 * starRingEnd ℂ β‖ + ‖starRingEnd ℂ β ^ 3‖ := norm_add_le _ _
            _ = 2 * ‖β‖ + ‖β‖ ^ 3 := by
                rw [norm_mul, norm_pow, Complex.norm_conj]
                norm_num
            _ ≤ 3 := by nlinarith [norm_nonneg β, sq_nonneg ‖β‖]
        have hsub :
            ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ)‖ -
                ‖2 * starRingEnd ℂ β + starRingEnd ℂ β ^ 3‖ ≤
              ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
                2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ := by
          have hrew :
              (2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
                2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3 =
                (2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
                  (2 * starRingEnd ℂ β + starRingEnd ℂ β ^ 3) := by
            ring
          rw [hrew]
          exact norm_sub_norm_le _ _
        have h3_le : (3 : ℝ) ≤ 3 / (4 * t) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have h1_eq : 1 / t - 3 / (4 * t) = 1 / (4 * t) := by field_simp; ring
        linarith
      have hterm_ge :
          (1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2) ≤
            (Real.sqrt t / 8) *
              ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
                2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ := by
        have hsqrt_t : Real.sqrt (1 - ‖β‖) ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_ge
        calc (1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)
            = (Real.sqrt (1 - ‖β‖) / 8) * (1 / (8 * (1 - ‖β‖))) := by
                rw [hrpow_half]
                have hsq : Real.sqrt (1 - ‖β‖) ^ 2 = 1 - ‖β‖ := Real.sq_sqrt h1m.le
                have hnz : Real.sqrt (1 - ‖β‖) ≠ 0 := hsqrt_pos.ne'
                calc (1 / 64) * (Real.sqrt (1 - ‖β‖))⁻¹
                    = (Real.sqrt (1 - ‖β‖) / 8) * (1 / (8 * Real.sqrt (1 - ‖β‖) ^ 2)) := by
                        field_simp
                        norm_num
                  _ = (Real.sqrt (1 - ‖β‖) / 8) * (1 / (8 * (1 - ‖β‖))) := by rw [hsq]
          _ ≤ (Real.sqrt t / 8) * (1 / (4 * t)) := by
                exact mul_le_mul (by gcongr)
                  (one_div_le_one_div_of_le (by positivity) (by linarith))
                  (by positivity) (by positivity)
          _ ≤ (Real.sqrt t / 8) *
                ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
                  2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ := by
                gcongr
      have hgoal_rew2 :
          (Real.sqrt (1 - ‖β‖ ^ 2) / 8) *
              ‖(2 + starRingEnd ℂ β ^ 2) / (1 - ‖β‖ ^ 2) -
                2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ =
            (Real.sqrt t / 8) *
              ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
                2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖ := by
        dsimp [t]
        push_cast
        rfl
      calc ENNReal.ofReal ((1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2))
          ≤ ENNReal.ofReal
              ((Real.sqrt t / 8) *
                ‖(2 + starRingEnd ℂ β ^ 2) / (t : ℂ) -
                  2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖) :=
            ENNReal.ofReal_le_ofReal hterm_ge
        _ = ENNReal.ofReal
              ((Real.sqrt (1 - ‖β‖ ^ 2) / 8) *
                ‖(2 + starRingEnd ℂ β ^ 2) / (1 - ‖β‖ ^ 2) -
                  2 * starRingEnd ℂ β - starRingEnd ℂ β ^ 3‖) := by rw [← hgoal_rew2]
        _ ≤ powerBound (conjCosineOp β) := le_powerBound_conjCosineOp_second hβ
  have hP_lower :
      ENNReal.ofReal
          ((1 / (8 * Real.sqrt (2 * Real.exp 1))) * (1 - ‖β‖) ^ (-(1 : ℝ) / 4)) ≤
        kreissResolventBound (conjCosineOp β) := by
    have hM_lt : powerBound (conjCosineOp β) < ⊤ :=
      (powerBound_conjCosineOp_le hβ).trans_lt ENNReal.ofReal_lt_top
    have hP_lt := kreissResolventBound_conjCosineOp_lt_top hβ
    have hM_real :
        (1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2) ≤ (powerBound (conjCosineOp β)).toReal := by
      have h1 := ENNReal.toReal_mono hM_lt.ne hM_lower
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have hsqrt_P :=
      sqrt_toReal_powerBound_div_le_toReal_kreissResolventBound_conjCosineOp hβ hP_lt
    have hexp_pos : 0 < 2 * Real.exp 1 := by positivity
    have hquarter_sq :
        ((1 / (8 * Real.sqrt (2 * Real.exp 1))) * (1 - ‖β‖) ^ (-(1 : ℝ) / 4)) ^ 2 =
          ((1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)) / (2 * Real.exp 1) := by
      rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hexp_pos.le,
        ← Real.rpow_natCast ((1 - ‖β‖) ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul h1m.le]
      have hexp_eq : -(1 : ℝ) / 4 * (2 : ℕ) = -(1 : ℝ) / 2 := by norm_num
      rw [hexp_eq]
      ring
    have hreal_le :
        (1 / (8 * Real.sqrt (2 * Real.exp 1))) * (1 - ‖β‖) ^ (-(1 : ℝ) / 4) ≤
          (kreissResolventBound (conjCosineOp β)).toReal := by
      calc (1 / (8 * Real.sqrt (2 * Real.exp 1))) * (1 - ‖β‖) ^ (-(1 : ℝ) / 4)
          = Real.sqrt (((1 / 64) * (1 - ‖β‖) ^ (-(1 : ℝ) / 2)) / (2 * Real.exp 1)) := by
              rw [← hquarter_sq, Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt ((powerBound (conjCosineOp β)).toReal / (2 * Real.exp 1)) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hM_real hexp_pos.le)
        _ ≤ (kreissResolventBound (conjCosineOp β)).toReal := hsqrt_P
    calc ENNReal.ofReal
            ((1 / (8 * Real.sqrt (2 * Real.exp 1))) * (1 - ‖β‖) ^ (-(1 : ℝ) / 4))
        ≤ ENNReal.ofReal (kreissResolventBound (conjCosineOp β)).toReal :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = kreissResolventBound (conjCosineOp β) := ENNReal.ofReal_toReal hP_lt.ne
  refine ⟨hM_lower, ?_, hP_lower, ?_⟩
  · exact (powerBound_conjCosineOp_le hβ).trans (ENNReal.ofReal_le_ofReal hupper_ratio)
  · exact (kreissResolventBound_conjCosineOp_le hβ).trans (ENNReal.ofReal_le_ofReal hupper_ratio)

end MainTheorem33

end Papers.arxiv_2309_01759
