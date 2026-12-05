module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Rastogi, "Extremal Growth of Multiple
   Toeplitz Operators and Applications to Numerical Stability of Approximation Schemes",
   arXiv:2309.01759, https://arxiv.org/abs/2309.01759v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01759.Defs

/-!
# Conjugated Backward Shift Family: Power Bounds, Spectrum, and Resolvent Conjugation

This module formalizes Section 4.1, Section 4.2, and the spectral and resolvent-conjugation
results of Section 4.3 (Propositions 4.1–4.5, Corollary 4.1, and Lemma 4.1) of Yash Rastogi,
*Extremal Growth of Multiple Toeplitz Operators and Applications to Numerical Stability of
Approximation Schemes* (`arXiv:2309.01759v1`). All results are proved under standard Lean axioms.

## Main declarations

* `powerBound_conj_le_of_norm_le_one`, `powerBound_conjShiftOp_le_ratio`: similarity power-bound
  estimate for contractions (`M(S⁻¹ B S) ≤ ‖S⁻¹‖ ‖S‖`) and specialization to
  `conjShiftOp β = T_{1+βz}⁻¹ T_{z̄} T_{1+βz}`.
* `lie_adjoint_shift_pow_shift_zero`, `lie_adjoint_shift_pow_shift`,
  `conjShiftOp_pow_eq_add_rankOne`: commutator identity `[(T_z^*)^n, T_z] = e₀ e_{n-1}^*` (`n ≥ 1`)
  and rank-one perturbation formula for `(conjShiftOp β)^n`.
* `powerBound_conjShiftOp_le`, `le_powerBound_conjShiftOp`, `one_le_powerBound_conjShiftOp`: sharp
  upper and lower bounds for `M(conjShiftOp β)`.
* `spectrum_toeplitz_conjCoordSymbol`, `spectrum_conjShiftOp`,
  `kreissResolventBound_conjShiftOp_le_powerBound`: identification
  `σ(conjShiftOp β) = closedBall 0 1` and the inequality `P(conjShiftOp β) ≤ M(conjShiftOp β)`.
* `resolvent_conj_eq_add_commutator`, `not_resolvent_conj_eq_printed_lemma4_1`: repaired resolvent
  conjugation identity `(z I - S⁻¹ B S)⁻¹ = (z I - B)⁻¹ + S⁻¹ [(z I - B)⁻¹, S]` and a concrete
  `2 × 2` counterexample to the printed typo substituting `S` for `B` in the commutator.

## Source correspondence

* Section 4.1, Proposition 4.1 & Corollary 4.1: `powerBound_conj_le_of_norm_le_one`,
  `powerBound_conjShiftOp_le_ratio`.
* Section 4.1, Proposition 4.2: `lie_adjoint_shift_pow_shift`, `conjShiftOp_pow_eq_add_rankOne`,
  `powerBound_conjShiftOp_le`.
* Section 4.2, Propositions 4.3 & 4.4: `le_powerBound_conjShiftOp`, `one_le_powerBound_conjShiftOp`.
* Section 4.3, Proposition 4.5 & Lemma 4.1: `spectrum_toeplitz_conjCoordSymbol`,
  `spectrum_conjShiftOp`, `kreissResolventBound_conjShiftOp_le_powerBound`,
  `resolvent_conj_eq_add_commutator`, `not_resolvent_conj_eq_printed_lemma4_1`.

## Formalization Notes

* **Lemma 4.1**: The printed display writes
  `(λ I - S⁻¹ B S)⁻¹ = (λ I - B)⁻¹ + S⁻¹ [(λ I - S)⁻¹, S]`, substituting `S` for `B` in the
  commutator term; the proof immediately following derives the intended formula
  `(λ I - S⁻¹ B S)⁻¹ = (λ I - B)⁻¹ + S⁻¹ [(λ I - B)⁻¹, S]` (`resolvent_conj_eq_add_commutator`),
  while `not_resolvent_conj_eq_printed_lemma4_1` exhibits a concrete `2 × 2` counterexample to
  the printed display.
* **Proposition 4.4**: Its proof states that `A` is a contraction, whereas `1 < ‖A‖` for
  `0 < ‖β‖ < 1` (`one_lt_norm_conjShiftOp`); the bound `1 ≤ M(A)` holds unconditionally from
  `‖A⁰‖ = 1` (`one_le_powerBound`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2309_01759

attribute [local instance] nontrivial_hardySpace

/-! ### Section 4.1: Upper Bounds for the Power Bound -/

section PowerUpperBounds

/-- **Proposition 4.1.** Conjugating a contraction `B` (`‖B‖ ≤ 1`) by an invertible operator `u`
yields a power-bounded operator with `M(u⁻¹ B u) ≤ ‖u⁻¹‖ · ‖u‖`. -/
theorem powerBound_conj_le_of_norm_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : (X →L[ℂ] X)ˣ) {B : X →L[ℂ] X} (hB : ‖B‖ ≤ 1) :
    powerBound ((↑u⁻¹ : X →L[ℂ] X) * B * (u : X →L[ℂ] X)) ≤
      ENNReal.ofReal (‖(↑u⁻¹ : X →L[ℂ] X)‖ * ‖(u : X →L[ℂ] X)‖) :=
  (powerBound_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (isPowerBounded_conj_of_norm_le_one u hB)

/-- The unit in `B(H²)` corresponding to the invertible analytic Toeplitz operator `T_{1 + β z}`
for `‖β‖ < 1`. -/
def linearSymbolUnit {β : ℂ} (hβ : ‖β‖ < 1) :
    (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)ˣ where
  val := TauCeti.toeplitz (linearSymbol β)
  inv := TauCeti.toeplitz (invLinearSymbol β)
  val_inv := toeplitz_linearSymbol_comp_invLinearSymbol hβ
  inv_val := toeplitz_invLinearSymbol_comp_linearSymbol hβ

/-- **Corollary 4.1.** For `‖β‖ < 1`, the conjugated backward shift satisfies
`M(T_{1+βz}⁻¹ T_{z̄} T_{1+βz}) ≤ (1 + ‖β‖) / (1 - ‖β‖)`. -/
theorem powerBound_conjShiftOp_le_ratio {β : ℂ} (hβ : ‖β‖ < 1) :
    powerBound (conjShiftOp β) ≤ ENNReal.ofReal ((1 + ‖β‖) / (1 - ‖β‖)) := by
  have hB : ‖TauCeti.toeplitz conjCoordSymbol‖ ≤ 1 := by
    rw [TauCeti.norm_toeplitz, norm_conjCoordSymbol]
  have hle := powerBound_conj_le_of_norm_le_one (linearSymbolUnit hβ) hB
  have hunit_eq :
      (↑(linearSymbolUnit hβ)⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
        TauCeti.toeplitz conjCoordSymbol *
        (linearSymbolUnit hβ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) =
      conjShiftOp β :=
    (conjShiftOp_eq_of_norm_lt_one hβ).symm
  rw [hunit_eq] at hle
  have hprod :
      ‖(↑(linearSymbolUnit hβ)⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ *
        ‖(linearSymbolUnit hβ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ =
      (1 + ‖β‖) / (1 - ‖β‖) := by
    change ‖TauCeti.toeplitz (invLinearSymbol β)‖ * ‖TauCeti.toeplitz (linearSymbol β)‖ = _
    rw [norm_toeplitz_invLinearSymbol hβ, norm_toeplitz_linearSymbol β, div_eq_inv_mul, mul_comm]
  rwa [hprod] at hle

/-- The zeroth power of `T_{z̄}` commutes with `T_z`. -/
theorem lie_adjoint_shift_pow_shift_zero :
    ⁅TauCeti.toeplitz conjCoordSymbol ^ 0, TauCeti.toeplitz coordSymbol⁆ = 0 := by
  rw [pow_zero, Ring.lie_def, one_mul, mul_one, sub_self]

private theorem toeplitz_conjCoordSymbol_pow_hardyBasis_of_lt {n j : ℕ} (hjn : j < n) :
    (TauCeti.toeplitz conjCoordSymbol ^ n) (TauCeti.hardyBasis j) = 0 := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, toeplitz_conjCoordSymbol_pow, TauCeti.toeplitz_fourierLp_neg,
    ContinuousLinearMap.adjoint_inner_right, TauCeti.toeplitz_fourierLp_natCast_hardyBasis,
    TauCeti.hardyBasis.orthonormal.inner_eq_zero (by omega)]
  simp

private theorem toeplitz_conjCoordSymbol_pow_hardyBasis_of_le {n j : ℕ} (hnj : n ≤ j) :
    (TauCeti.toeplitz conjCoordSymbol ^ n) (TauCeti.hardyBasis j) =
      TauCeti.hardyBasis (j - n) := by
  refine TauCeti.hardyBasis.repr.injective (lp.ext (funext fun i ↦ ?_))
  rw [HilbertBasis.repr_apply_apply, toeplitz_conjCoordSymbol_pow, TauCeti.toeplitz_fourierLp_neg,
    ContinuousLinearMap.adjoint_inner_right, TauCeti.toeplitz_fourierLp_natCast_hardyBasis,
    HilbertBasis.repr_apply_apply]
  simp_rw [orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal]
  by_cases hi : i = j - n
  · subst hi
    have hidx : n + (j - n) = j := by omega
    rw [ite_eq_left hidx, ite_eq_left rfl]
  · have hidx : n + i ≠ j := by omega
    rw [ite_eq_right hidx]
    exact (ite_eq_right hi).symm

/-- For `n ≥ 1`, the commutator `[(T_z^*)^n, T_z]` equals the rank-one operator `e₀ e_{n-1}^*`. -/
theorem lie_adjoint_shift_pow_shift {n : ℕ} (hn : 1 ≤ n) :
    ⁅TauCeti.toeplitz conjCoordSymbol ^ n, TauCeti.toeplitz coordSymbol⁆ =
      rankOneOp (TauCeti.hardyBasis 0) (TauCeti.hardyBasis (n - 1)) := by
  refine ContinuousLinearMap.ext_on (s := Set.range TauCeti.hardyBasis) (by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, TauCeti.hardyBasis.dense_span]
    rfl) ?_
  rintro _ ⟨j, rfl⟩
  rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, coordSymbol_def,
    TauCeti.toeplitz_fourierLp_one_hardyBasis, rankOneOp_apply]
  rcases lt_trichotomy j (n - 1) with hlt | heq | hgt
  · rw [toeplitz_conjCoordSymbol_pow_hardyBasis_of_lt (by omega),
      toeplitz_conjCoordSymbol_pow_hardyBasis_of_lt (by omega),
      ContinuousLinearMap.map_zero, sub_zero,
      TauCeti.hardyBasis.orthonormal.inner_eq_zero (by omega), zero_smul]
  · rw [heq]
    have hsub : n - 1 + 1 - n = 0 := by omega
    have h1 : (TauCeti.toeplitz conjCoordSymbol ^ n) (TauCeti.hardyBasis (n - 1 + 1)) =
        TauCeti.hardyBasis 0 := by
      rw [toeplitz_conjCoordSymbol_pow_hardyBasis_of_le (by omega), hsub]
    have h2 : (TauCeti.toeplitz conjCoordSymbol ^ n) (TauCeti.hardyBasis (n - 1)) = 0 :=
      toeplitz_conjCoordSymbol_pow_hardyBasis_of_lt (by omega)
    have hinner : ⟪TauCeti.hardyBasis (n - 1), TauCeti.hardyBasis (n - 1)⟫_ℂ = 1 := by
      simp
    rw [h1, h2, ContinuousLinearMap.map_zero, sub_zero, hinner, one_smul]
  · have hidx : j + 1 - n = j - n + 1 := by omega
    rw [toeplitz_conjCoordSymbol_pow_hardyBasis_of_le (by omega),
      toeplitz_conjCoordSymbol_pow_hardyBasis_of_le (by omega),
      TauCeti.toeplitz_fourierLp_one_hardyBasis, hidx, sub_self,
      TauCeti.hardyBasis.orthonormal.inner_eq_zero (by omega), zero_smul]

private theorem mul_smul_op (c : ℂ) (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    S * (c • T) = c • (S * T) := by
  ext h : 1
  simp only [mul_apply_eq_comp, smul_apply, map_smul]

private theorem smul_mul_op (c : ℂ) (S T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    (c • S) * T = c • (S * T) := by
  ext h : 1
  simp only [mul_apply_eq_comp, smul_apply]

private theorem mul_add_op (A B C : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    A * (B + C) = A * B + A * C := by
  ext h : 1
  simp only [mul_apply_eq_comp, add_apply, map_add]

/-- For `‖β‖ < 1` and `n ≥ 1`, `(conjShiftOp β)^n` decomposes as
`(T_z^*)^n + β k_{-β̄} e_{n-1}^*`. -/
theorem conjShiftOp_pow_eq_add_rankOne {β : ℂ} (hβ : ‖β‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (conjShiftOp β) ^ n =
      TauCeti.toeplitz conjCoordSymbol ^ n +
        β • rankOneOp
          (TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩)
          (TauCeti.hardyBasis (n - 1)) := by
  have htop1 :
      TauCeti.toeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 1 := by
    simpa only [map_one, one_smul, ContinuousLinearMap.one_def] using
      TauCeti.toeplitz_algebraMap (1 : ℂ)
  have hcomm :
      TauCeti.toeplitz conjCoordSymbol ^ n * TauCeti.toeplitz (linearSymbol β) -
          TauCeti.toeplitz (linearSymbol β) * TauCeti.toeplitz conjCoordSymbol ^ n =
        β • rankOneOp (TauCeti.hardyBasis 0) (TauCeti.hardyBasis (n - 1)) := by
    rw [linearSymbol_def, map_add, map_smul, htop1, mul_add_op, add_mul, mul_one,
      one_mul, mul_smul_op, smul_mul_op]
    have hsub :
        TauCeti.toeplitz conjCoordSymbol ^ n +
            β • (TauCeti.toeplitz conjCoordSymbol ^ n * TauCeti.toeplitz coordSymbol) -
          (TauCeti.toeplitz conjCoordSymbol ^ n +
            β • (TauCeti.toeplitz coordSymbol * TauCeti.toeplitz conjCoordSymbol ^ n)) =
          β • (TauCeti.toeplitz conjCoordSymbol ^ n * TauCeti.toeplitz coordSymbol -
            TauCeti.toeplitz coordSymbol * TauCeti.toeplitz conjCoordSymbol ^ n) := by
      rw [smul_sub]
      abel
    rw [hsub, ← Ring.lie_def, lie_adjoint_shift_pow_shift hn]
  have hinv :
      TauCeti.toeplitz (invLinearSymbol β) * TauCeti.toeplitz (linearSymbol β) = 1 :=
    toeplitz_invLinearSymbol_comp_linearSymbol hβ
  have h12 :
      (conjShiftOp β) ^ n =
        TauCeti.toeplitz conjCoordSymbol ^ n +
          β • rankOneOp (TauCeti.toeplitz (invLinearSymbol β) (TauCeti.hardyBasis 0))
            (TauCeti.hardyBasis (n - 1)) := by
    ext h : 1
    have hcomm_h := congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ T h) hcomm
    have hinv_h (x : TauCeti.HardySpace) :
        TauCeti.toeplitz (invLinearSymbol β) (TauCeti.toeplitz (linearSymbol β) x) = x :=
      congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ T x) hinv
    simp only [mul_apply_eq_comp, sub_apply] at hcomm_h
    rw [conjShiftOp_pow hβ n]
    simp only [mul_apply_eq_comp, add_apply, smul_apply]
    rw [sub_eq_iff_eq_add.mp hcomm_h, map_add, hinv_h _, add_comm]
    congr 1
    simp only [smul_apply, rankOneOp_apply, map_smul]
  have hker :
      TauCeti.toeplitz (invLinearSymbol β) (TauCeti.hardyBasis 0) =
        TauCeti.HardySpace.reproducingKernel ⟨-starRingEnd ℂ β, by simpa using hβ⟩ := by
    refine (toeplitz_invLinearSymbol_hardyBasis_zero hβ).trans ?_
    congr 1
  exact h12.trans
    (congrArg (fun u : TauCeti.HardySpace ↦
      TauCeti.toeplitz conjCoordSymbol ^ n + β • rankOneOp u (TauCeti.hardyBasis (n - 1))) hker)

/-- **Proposition 4.2.** For `‖β‖ < 1`, `M(conjShiftOp β) ≤ 1 + ‖β‖ / √(1 - ‖β‖²)`. -/
theorem powerBound_conjShiftOp_le {β : ℂ} (hβ : ‖β‖ < 1) :
    powerBound (conjShiftOp β) ≤ ENNReal.ofReal (1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) := by
  have hnonneg : 0 ≤ 1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by positivity
  refine (powerBound_le_ofReal_iff hnonneg).mpr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    have h0 : 0 ≤ ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by positivity
    calc ‖(1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ ≤ 1 :=
          ContinuousLinearMap.norm_id_le
      _ ≤ 1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by linarith
  · let w : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
    rw [conjShiftOp_pow_eq_add_rankOne hβ hn]
    have hpow : ‖TauCeti.toeplitz conjCoordSymbol ^ n‖ ≤ 1 := by
      refine (norm_pow_le' (TauCeti.toeplitz conjCoordSymbol) hn).trans ?_
      rw [TauCeti.norm_toeplitz, norm_conjCoordSymbol, one_pow]
    have hkw : ‖TauCeti.HardySpace.reproducingKernel w‖ = (Real.sqrt (1 - ‖β‖ ^ 2))⁻¹ := by
      rw [TauCeti.HardySpace.norm_reproducingKernel]
      simp [w]
    calc ‖TauCeti.toeplitz conjCoordSymbol ^ n +
            β • rankOneOp (TauCeti.HardySpace.reproducingKernel w) (TauCeti.hardyBasis (n - 1))‖
        ≤ ‖TauCeti.toeplitz conjCoordSymbol ^ n‖ +
            ‖β • rankOneOp (TauCeti.HardySpace.reproducingKernel w) (TauCeti.hardyBasis (n - 1))‖ :=
          norm_add_le (TauCeti.toeplitz conjCoordSymbol ^ n) _
      _ ≤ 1 + ‖β‖ * ((Real.sqrt (1 - ‖β‖ ^ 2))⁻¹ * 1) := by
          rw [norm_smul, norm_rankOneOp, hkw, TauCeti.hardyBasis.orthonormal.norm_eq_one]
          gcongr
      _ = 1 + ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by rw [mul_one, div_eq_mul_inv]

end PowerUpperBounds

/-! ### Section 4.2: Lower Bounds for the Power Bound -/

section PowerLowerBounds

private theorem inner_reproducingKernel_normalize (w : Metric.ball (0 : ℂ) 1) :
    ⟪TauCeti.HardySpace.reproducingKernel w,
      NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel w)⟫_ℂ =
      ((Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2))⁻¹ : ℂ) := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have h1w : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
  have hpos : 0 < Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) := Real.sqrt_pos.mpr h1w
  rw [TauCeti.HardySpace.normalize_reproducingKernel,
    inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace),
    TauCeti.HardySpace.inner_reproducingKernel,
    TauCeti.HardySpace.diskFunction_reproducingKernel w hw]
  have hconj : 1 - starRingEnd ℂ (w : ℂ) * (w : ℂ) = ((1 - ‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  rw [hconj, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
  congr 1
  have hsq : Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) ^ 2 = 1 - ‖(w : ℂ)‖ ^ 2 := Real.sq_sqrt h1w.le
  have hnz : Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) ≠ 0 := hpos.ne'
  calc Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) * (1 - ‖(w : ℂ)‖ ^ 2)⁻¹
      = Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) * (Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) ^ 2)⁻¹ := by rw [hsq]
    _ = (Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2))⁻¹ := by field_simp

/-- **Proposition 4.3.** For `‖β‖ < 1`, `‖β‖ / √(1 - ‖β‖²) ≤ M(conjShiftOp β)`. -/
theorem le_powerBound_conjShiftOp {β : ℂ} (hβ : ‖β‖ < 1) :
    ENNReal.ofReal (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)) ≤ powerBound (conjShiftOp β) := by
  let w : Metric.ball (0 : ℂ) 1 := ⟨-starRingEnd ℂ β, by simpa using hβ⟩
  let u : TauCeti.HardySpace := NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel w)
  have hact :
      (conjShiftOp β ^ 1) (TauCeti.hardyBasis 0) =
        β • TauCeti.HardySpace.reproducingKernel w := by
    rw [pow_one, conjShiftOp_hardyBasis_zero hβ, toeplitz_invLinearSymbol_hardyBasis_zero hβ]
  have hinner :
      ⟪(conjShiftOp β ^ 1) (TauCeti.hardyBasis 0), u⟫_ℂ =
        starRingEnd ℂ β * ((Real.sqrt (1 - ‖β‖ ^ 2))⁻¹ : ℂ) := by
    rw [hact, inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace),
      inner_reproducingKernel_normalize w]
    simp [w]
  have hnorm_inner :
      ‖⟪(conjShiftOp β ^ 1) (TauCeti.hardyBasis 0), u⟫_ℂ‖ =
        ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) := by
    rw [hinner, norm_mul, Complex.norm_conj, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  have hle : ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2) ≤ ‖conjShiftOp β ^ 1‖ := by
    calc ‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2)
        = ‖⟪(conjShiftOp β ^ 1) (TauCeti.hardyBasis 0), u⟫_ℂ‖ := hnorm_inner.symm
      _ ≤ ‖(conjShiftOp β ^ 1) (TauCeti.hardyBasis 0)‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ (‖conjShiftOp β ^ 1‖ * ‖TauCeti.hardyBasis 0‖) * ‖u‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖conjShiftOp β ^ 1‖ := by
          rw [TauCeti.hardyBasis.orthonormal.norm_eq_one 0,
            TauCeti.HardySpace.norm_normalize_reproducingKernel, mul_one, mul_one]
  calc ENNReal.ofReal (‖β‖ / Real.sqrt (1 - ‖β‖ ^ 2))
      ≤ ENNReal.ofReal ‖conjShiftOp β ^ 1‖ := ENNReal.ofReal_le_ofReal hle
    _ = ‖conjShiftOp β ^ 1‖ₑ := ofReal_norm (conjShiftOp β ^ 1)
    _ ≤ powerBound (conjShiftOp β) := enorm_pow_le_powerBound (conjShiftOp β) 1

/-- **Proposition 4.4.** `1 ≤ M(conjShiftOp β)` for every `β : ℂ`. -/
theorem one_le_powerBound_conjShiftOp (β : ℂ) : 1 ≤ powerBound (conjShiftOp β) :=
  one_le_powerBound (conjShiftOp β)

end PowerLowerBounds

/-! ### Section 4.3: Spectrum and Lemma 4.1 -/

section SpectrumAndLemma41

/-- The spectrum of the backward shift `T_{z̄}` on `HardySpace` is the closed unit disk. -/
theorem spectrum_toeplitz_conjCoordSymbol :
    spectrum ℂ (TauCeti.toeplitz conjCoordSymbol) = Metric.closedBall 0 1 := by
  refine le_antisymm ?_ ?_
  · have hsub := spectrum.subset_closedBall_norm (𝕜 := ℂ) (TauCeti.toeplitz conjCoordSymbol)
    rwa [TauCeti.norm_toeplitz, norm_conjCoordSymbol] at hsub
  · have hball : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ (TauCeti.toeplitz conjCoordSymbol) := by
      intro w hw
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      let wb : Metric.ball (0 : ℂ) 1 := ⟨starRingEnd ℂ w, by simpa using hw1⟩
      have heig :
          TauCeti.toeplitz conjCoordSymbol (TauCeti.HardySpace.reproducingKernel wb) =
            w • TauCeti.HardySpace.reproducingKernel wb := by
        rw [← star_coordSymbol, ← TauCeti.adjoint_toeplitz,
          adjoint_toeplitz_reproducingKernel coordSymbol_mem_hardyMultiplierAlgebra wb,
          coordSymbol_def, TauCeti.toeplitz_fourierLp_one_hardyBasis,
          TauCeti.HardySpace.diskFunction_hardyBasis]
        simp [wb]
      rw [spectrum.mem_iff]
      intro hu
      have hker :
          (algebraMap ℂ (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) w -
            TauCeti.toeplitz conjCoordSymbol) (TauCeti.HardySpace.reproducingKernel wb) = 0 := by
        rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, heig,
          sub_self]
      have hzero : TauCeti.HardySpace.reproducingKernel wb = 0 := by
        calc TauCeti.HardySpace.reproducingKernel wb
            = ((↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) * ↑hu.unit)
                (TauCeti.HardySpace.reproducingKernel wb) := by simp
          _ = (↑hu.unit⁻¹ : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
                ((algebraMap ℂ _ w - TauCeti.toeplitz conjCoordSymbol)
                  (TauCeti.HardySpace.reproducingKernel wb)) := by
                rw [hu.unit_spec, mul_apply_eq_comp]
          _ = 0 := by rw [hker, map_zero]
      exact TauCeti.HardySpace.reproducingKernel_ne_zero wb hzero
    calc Metric.closedBall (0 : ℂ) 1
        = closure (Metric.ball (0 : ℂ) 1) := (closure_ball (0 : ℂ) one_ne_zero).symm
      _ ⊆ closure (spectrum ℂ (TauCeti.toeplitz conjCoordSymbol)) := closure_mono hball
      _ = spectrum ℂ (TauCeti.toeplitz conjCoordSymbol) :=
          (spectrum.isClosed (TauCeti.toeplitz conjCoordSymbol)).closure_eq

/-- Similarity preserves the spectrum in any complex Banach algebra. -/
private theorem spectrum_conj {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (B : R) :
    spectrum ℂ (↑u⁻¹ * B * ↑u) = spectrum ℂ B := by
  ext z
  simp only [spectrum.mem_iff, not_iff_not]
  have hconj : algebraMap ℂ R z - ↑u⁻¹ * B * ↑u = ↑u⁻¹ * (algebraMap ℂ R z - B) * ↑u := by
    calc algebraMap ℂ R z - ↑u⁻¹ * B * ↑u
        = (↑u⁻¹ * ↑u) * algebraMap ℂ R z - ↑u⁻¹ * B * ↑u := by simp
      _ = ↑u⁻¹ * (algebraMap ℂ R z * ↑u) - ↑u⁻¹ * B * ↑u := by
          rw [mul_assoc, Algebra.commutes z (u : R)]
      _ = ↑u⁻¹ * (algebraMap ℂ R z - B) * ↑u := by rw [← mul_assoc, ← sub_mul, ← mul_sub]
  rw [hconj]
  constructor
  · intro hu
    let v := hu.unit
    refine ⟨⟨(↑u : R) * (↑v : R) * (↑u⁻¹ : R), (↑u : R) * (↑v⁻¹ : R) * (↑u⁻¹ : R), ?_, ?_⟩, ?_⟩
    · calc (↑u : R) * ↑v * ↑u⁻¹ * ((↑u : R) * ↑v⁻¹ * ↑u⁻¹)
          = (↑u : R) * ↑v * ((↑u⁻¹ : R) * ↑u) * ↑v⁻¹ * ↑u⁻¹ := by simp only [mul_assoc]
        _ = (↑u : R) * ((↑v : R) * ↑v⁻¹) * ↑u⁻¹ := by simp [mul_assoc]
        _ = 1 := by simp
    · calc (↑u : R) * ↑v⁻¹ * ↑u⁻¹ * ((↑u : R) * ↑v * ↑u⁻¹)
          = (↑u : R) * ↑v⁻¹ * ((↑u⁻¹ : R) * ↑u) * ↑v * ↑u⁻¹ := by simp only [mul_assoc]
        _ = (↑u : R) * ((↑v⁻¹ : R) * ↑v) * ↑u⁻¹ := by simp [mul_assoc]
        _ = 1 := by simp
    · calc (↑u : R) * ↑v * ↑u⁻¹
          = (↑u : R) * ((↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u) * ↑u⁻¹ := by rw [hu.unit_spec]
        _ = ((↑u : R) * ↑u⁻¹) * (algebraMap ℂ R z - B) * ((↑u : R) * ↑u⁻¹) := by
            simp only [mul_assoc]
        _ = algebraMap ℂ R z - B := by simp
  · intro hB
    let v := hB.unit
    refine ⟨⟨(↑u⁻¹ : R) * ↑v * ↑u, (↑u⁻¹ : R) * ↑v⁻¹ * ↑u, ?_, ?_⟩, ?_⟩
    · calc (↑u⁻¹ : R) * ↑v * ↑u * ((↑u⁻¹ : R) * ↑v⁻¹ * ↑u)
          = (↑u⁻¹ : R) * ↑v * ((↑u : R) * ↑u⁻¹) * ↑v⁻¹ * ↑u := by simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * ((↑v : R) * ↑v⁻¹) * ↑u := by simp [mul_assoc]
        _ = 1 := by simp
    · calc (↑u⁻¹ : R) * ↑v⁻¹ * ↑u * ((↑u⁻¹ : R) * ↑v * ↑u)
          = (↑u⁻¹ : R) * ↑v⁻¹ * ((↑u : R) * ↑u⁻¹) * ↑v * ↑u := by simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * ((↑v⁻¹ : R) * ↑v) * ↑u := by simp [mul_assoc]
        _ = 1 := by simp
    · calc (↑u⁻¹ : R) * ↑v * ↑u = (↑u⁻¹ : R) * (algebraMap ℂ R z - B) * ↑u := by rw [hB.unit_spec]

/-- For `‖β‖ < 1`, the spectrum of `conjShiftOp β` is the closed unit disk. -/
theorem spectrum_conjShiftOp {β : ℂ} (hβ : ‖β‖ < 1) :
    spectrum ℂ (conjShiftOp β) = Metric.closedBall 0 1 := by
  rw [conjShiftOp_eq_of_norm_lt_one hβ]
  change spectrum ℂ
    (↑(linearSymbolUnit hβ)⁻¹ * TauCeti.toeplitz conjCoordSymbol * ↑(linearSymbolUnit hβ)) = _
  rw [spectrum_conj, spectrum_toeplitz_conjCoordSymbol]

/-- **Proposition 4.5.** For `‖β‖ < 1`, `P(conjShiftOp β) ≤ M(conjShiftOp β)`. -/
theorem kreissResolventBound_conjShiftOp_le_powerBound {β : ℂ} (hβ : ‖β‖ < 1) :
    kreissResolventBound (conjShiftOp β) ≤ powerBound (conjShiftOp β) :=
  kreissResolventBound_le_powerBound_of_spectrum_eq_closedBall (spectrum_conjShiftOp hβ)

private theorem ring_inverse_conj {R : Type*} [Ring R] (u : Rˣ) (x : R) :
    Ring.inverse (↑u⁻¹ * x * ↑u) = ↑u⁻¹ * Ring.inverse x * ↑u := by
  by_cases hx : IsUnit x
  · let v := hx.unit
    have h1 : (↑u⁻¹ : R) * x * ↑u * ((↑u⁻¹ : R) * ↑v⁻¹ * ↑u) = 1 := by
      calc (↑u⁻¹ : R) * x * ↑u * ((↑u⁻¹ : R) * ↑v⁻¹ * ↑u)
          = (↑u⁻¹ : R) * ↑v * ((↑u : R) * ↑u⁻¹) * ↑v⁻¹ * ↑u := by
              rw [hx.unit_spec]; simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * ((↑v : R) * ↑v⁻¹) * ↑u := by simp [mul_assoc]
        _ = 1 := by simp
    have h2 : (↑u⁻¹ : R) * ↑v⁻¹ * ↑u * ((↑u⁻¹ : R) * x * ↑u) = 1 := by
      calc (↑u⁻¹ : R) * ↑v⁻¹ * ↑u * ((↑u⁻¹ : R) * x * ↑u)
          = (↑u⁻¹ : R) * ↑v⁻¹ * ((↑u : R) * ↑u⁻¹) * ↑v * ↑u := by
              rw [hx.unit_spec]; simp only [mul_assoc]
        _ = (↑u⁻¹ : R) * ((↑v⁻¹ : R) * ↑v) * ↑u := by simp [mul_assoc]
        _ = 1 := by simp
    let w : Rˣ := ⟨(↑u⁻¹ : R) * x * ↑u, (↑u⁻¹ : R) * ↑v⁻¹ * ↑u, h1, h2⟩
    have hw : Ring.inverse ((↑u⁻¹ : R) * x * ↑u) = (↑w⁻¹ : R) := Ring.inverse_unit w
    have hv : Ring.inverse x = (↑v⁻¹ : R) := by rw [← hx.unit_spec, Ring.inverse_unit]
    rw [hw, hv]
    rfl
  · have hnx : ¬ IsUnit ((↑u⁻¹ : R) * x * ↑u) := by
      intro hux
      apply hx
      let w := hux.unit
      have h1 : (↑u : R) * ↑w * ↑u⁻¹ * ((↑u : R) * ↑w⁻¹ * ↑u⁻¹) = 1 := by
        calc (↑u : R) * ↑w * ↑u⁻¹ * ((↑u : R) * ↑w⁻¹ * ↑u⁻¹)
            = (↑u : R) * ↑w * ((↑u⁻¹ : R) * ↑u) * ↑w⁻¹ * ↑u⁻¹ := by simp only [mul_assoc]
          _ = (↑u : R) * ((↑w : R) * ↑w⁻¹) * ↑u⁻¹ := by simp [mul_assoc]
          _ = 1 := by simp
      have h2 : (↑u : R) * ↑w⁻¹ * ↑u⁻¹ * ((↑u : R) * ↑w * ↑u⁻¹) = 1 := by
        calc (↑u : R) * ↑w⁻¹ * ↑u⁻¹ * ((↑u : R) * ↑w * ↑u⁻¹)
            = (↑u : R) * ↑w⁻¹ * ((↑u⁻¹ : R) * ↑u) * ↑w * ↑u⁻¹ := by simp only [mul_assoc]
          _ = (↑u : R) * ((↑w⁻¹ : R) * ↑w) * ↑u⁻¹ := by simp [mul_assoc]
          _ = 1 := by simp
      refine ⟨⟨(↑u : R) * ↑w * ↑u⁻¹, (↑u : R) * ↑w⁻¹ * ↑u⁻¹, h1, h2⟩, ?_⟩
      calc (↑u : R) * ↑w * ↑u⁻¹
          = (↑u : R) * ((↑u⁻¹ : R) * x * ↑u) * ↑u⁻¹ := by rw [hux.unit_spec]
        _ = ((↑u : R) * ↑u⁻¹) * x * ((↑u : R) * ↑u⁻¹) := by simp only [mul_assoc]
        _ = x := by simp
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hnx, mul_zero, zero_mul]

/-- **Lemma 4.1 (repaired).** For an invertible element `u` and any `B` in a normed `ℂ`-algebra,
`(z I - u⁻¹ B u)⁻¹ = (z I - B)⁻¹ + u⁻¹ [(z I - B)⁻¹, u]`. -/
theorem resolvent_conj_eq_add_commutator {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (u : Rˣ) (B : R) (z : ℂ) :
    resolvent (↑u⁻¹ * B * ↑u) z = resolvent B z + ↑u⁻¹ * ⁅resolvent B z, (u : R)⁆ := by
  have hconj : algebraMap ℂ R z - ↑u⁻¹ * B * ↑u = ↑u⁻¹ * (algebraMap ℂ R z - B) * ↑u := by
    calc algebraMap ℂ R z - ↑u⁻¹ * B * ↑u
        = (↑u⁻¹ * ↑u) * algebraMap ℂ R z - ↑u⁻¹ * B * ↑u := by simp
      _ = ↑u⁻¹ * (algebraMap ℂ R z * ↑u) - ↑u⁻¹ * B * ↑u := by
          rw [mul_assoc, Algebra.commutes z (u : R)]
      _ = ↑u⁻¹ * (algebraMap ℂ R z - B) * ↑u := by rw [← mul_assoc, ← sub_mul, ← mul_sub]
  change Ring.inverse (algebraMap ℂ R z - ↑u⁻¹ * B * ↑u) =
    Ring.inverse (algebraMap ℂ R z - B) + ↑u⁻¹ * ⁅Ring.inverse (algebraMap ℂ R z - B), (u : R)⁆
  rw [hconj, ring_inverse_conj, Ring.lie_def, mul_sub]
  have hcancel : (↑u⁻¹ : R) * ((u : R) * Ring.inverse (algebraMap ℂ R z - B)) =
      Ring.inverse (algebraMap ℂ R z - B) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [hcancel, add_sub_cancel, mul_assoc]

private def proj0Op2 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagEuclideanOp (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0)

private def shearOp2 (c : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ if i = 0 then x 0 + c * x 1 else x 1
      map_add' := fun x y ↦ by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun a x ↦ by
        ext i
        fin_cases i
        · simp; ring
        · simp }

@[simp]
private theorem shearOp2_apply (c : ℂ) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    shearOp2 c x i = if i = 0 then x 0 + c * x 1 else x 1 := rfl

private def shearResOp2 :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        WithLp.toLp 2 fun i ↦ if i = 0 then x 0 + (2 : ℂ)⁻¹ * x 1 else (2 : ℂ)⁻¹ * x 1
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> (simp; ring)
      map_smul' := fun a x ↦ by
        ext i
        fin_cases i <;> (simp; ring) }

@[simp]
private theorem shearResOp2_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    shearResOp2 x i = if i = 0 then x 0 + (2 : ℂ)⁻¹ * x 1 else (2 : ℂ)⁻¹ * x 1 := rfl

/-- **Counterexample to printed Lemma 4.1.** Taking `B = diag(1, 0)` and `S = [[1, 1], [0, 1]]` at
`z = 2` refutes the printed formula `(z I - S⁻¹ B S)⁻¹ = (z I - B)⁻¹ + S⁻¹ [(z I - S)⁻¹, S]`. -/
theorem not_resolvent_conj_eq_printed_lemma4_1 :
    ∃ (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (S : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ),
      resolvent ((↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * B *
          (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (2 : ℂ) ≠
        resolvent B (2 : ℂ) +
          (↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
            ⁅resolvent (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (2 : ℂ),
              (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))⁆ := by
  have hS1 : shearOp2 1 * shearOp2 (-1) = 1 := by
    ext x i
    fin_cases i <;> simp [mul_apply_eq_comp]
  have hS2 : shearOp2 (-1) * shearOp2 1 = 1 := by
    ext x i
    fin_cases i <;> simp [mul_apply_eq_comp]
  let S : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
    ⟨shearOp2 1, shearOp2 (-1), hS1, hS2⟩
  refine ⟨proj0Op2, S, fun heq ↦ ?_⟩
  have hresS_eq :
      algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (2 : ℂ) -
        (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = shearOp2 (-1) := by
    ext x i
    fin_cases i <;> (simp [S, Algebra.algebraMap_eq_smul_one]; ring)
  have hresS :
      resolvent (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (2 : ℂ) =
        (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    change Ring.inverse
      (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (2 : ℂ) -
        (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) = _
    rw [hresS_eq]
    exact Ring.inverse_unit S⁻¹
  have hresConj1 :
      (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (2 : ℂ) -
        (↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * proj0Op2 *
          (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) * shearResOp2 = 1 := by
    ext x i
    fin_cases i
    · simp [S, proj0Op2, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp]
      ring
    · simp [S, proj0Op2, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp]
  have hresConj2 :
      shearResOp2 *
        (algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (2 : ℂ) -
          (↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * proj0Op2 *
            (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) = 1 := by
    ext x i
    fin_cases i
    · simp [S, proj0Op2, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp]
      ring
    · simp [S, proj0Op2, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp]
  let uConj : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
    ⟨algebraMap ℂ _ (2 : ℂ) -
        (↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * proj0Op2 *
          (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      shearResOp2, hresConj1, hresConj2⟩
  have hresConj :
      resolvent ((↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * proj0Op2 *
        (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (2 : ℂ) = shearResOp2 := by
    change Ring.inverse (uConj : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      shearResOp2
    rw [Ring.inverse_unit]
    rfl
  have hresB :
      resolvent proj0Op2 (2 : ℂ) =
        diagEuclideanOp (fun j : Fin 2 ↦ ((2 : ℂ) - if j = 0 then (1 : ℂ) else 0)⁻¹) := by
    rw [proj0Op2]
    refine resolvent_diagEuclideanOp (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else 0)
      (z := (2 : ℂ)) ?_
    rintro ⟨j, hj⟩
    fin_cases j <;> norm_num at hj
  let e1 := EuclideanSpace.basisFun (Fin 2) ℂ 1
  have hlhs :
      resolvent ((↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * proj0Op2 *
        (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (2 : ℂ) e1 0 =
      (2 : ℂ)⁻¹ := by
    rw [hresConj]
    simp [e1, EuclideanSpace.basisFun_apply]
  have hrhs :
      (resolvent proj0Op2 (2 : ℂ) +
        (↑S⁻¹ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
          ⁅resolvent (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (2 : ℂ),
            (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))⁆) e1 0 = 0 := by
    rw [hresS, Ring.lie_def, sub_self, mul_zero, add_zero, hresB]
    simp [e1, EuclideanSpace.basisFun_apply]
  have h01 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T e1 0) heq
  rw [hlhs, hrhs] at h01
  norm_num at h01

end SpectrumAndLemma41

end Papers.arxiv_2309_01759
