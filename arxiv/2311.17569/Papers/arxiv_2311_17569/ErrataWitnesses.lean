module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcheng Li, "Characterizing the ambiguity
   in topological entanglement entropy", arXiv:2311.17569 (v1),
   https://arxiv.org/abs/2311.17569. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17569.ClosedEB
public import Papers.arxiv_2311_17569.ElectricMagneticDuality
public import Papers.arxiv_2311_17569.OpenEB
public import Papers.arxiv_2311_17569.OperatorConstraint

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Verified Counterexamples for Source Discrepancies in `arXiv:2311.17569v1`

This module provides machine-checked counterexamples on genuine canonical carriers for the
compiled discrepancies documented in `README.md#formalization-notes` for
`draft006.tex` (`arXiv:2311.17569v1`), paired with the repaired
theorems proved in `Defs.lean`, `ClosedEB.lean`, `OpenEB.lean`, `OperatorConstraint.lean`, and
`ElectricMagneticDuality.lean`.

## Main declarations

- `erratum_sec2_line285_missing_W_factor`: counterexample on `toricCodeBulk` and `tcSmoothGBC` to
  the omitted `W_{γ, c}` factor in Section 2 (`draft006.tex` line 285).
- `erratum_sec32_line435_superposition_sign`: counterexample on `tcSmoothGBC` to the `+` sign on
  the classical superposition entropy term in Section 3.2 (`draft006.tex` line 435).
- `erratum_sec531_line671_swapped_eigenvector`: counterexample to the swapped `√(1 - p)` and `√p`
  eigenvector weights in Section 5.3.1 (`draft006.tex` line 671).
- `erratum_sec532_line691_c_norm_not_posSemidef` and
  `erratum_sec532_line691_f_phase_not_posSemidef`: counterexamples to the unhalved magnitude
  `c = e^{iφ}` and conjugated phase `f = (λ / √2) e^{i(φ - φ')}` in Section 5.3.2
  (`draft006.tex` line 691).
- `erratum_appC_line804_n1_nonpointed`: counterexample on the Fibonacci boundary fusion ring
  (`d_1 = 1, d_τ = (1 + √5) / 2`) at `n = 1, a = τ` showing that `draft006.tex` line 804 requires
  `2 ≤ n` when `d_a ≠ 1`.
- `erratum_appD_line826_same_sign_phase_offdiag`: counterexample showing that placing `+ e^{iφ/2}`
  on both subsystems `A` and `B` in Appendix D (`draft006.tex` line 826) produces a nonzero real
  off-diagonal entry `-2` at `λ = 0, φ = 0` rather than the `λ e^{iφ}` block of line 832.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2311_17569

/-! ### 1. Section 2 (`draft006.tex` line 285): Omitted `W_{γ, c}` in Bulk-Boundary Fusion -/

/-- Counterexample to `draft006.tex` line 285
`∑_γ N^γ_{α, β} = ∑_{a, b} N^c_{a, b} W_{α, a} W_{β, b}` on the `D(ℤ₂)` toric code bulk
`toricCodeBulk` and smooth gapped boundary `tcSmoothGBC`: for `α = β = tcOne` and the nontrivial
boundary defect `c = 1 : ZMod 2`, the printed left-hand side equals `1` (independent of `c`),
whereas the right-hand side equals `0`. The repaired identity
`∑_γ N^γ_{α, β} W_{γ, c} = ∑_{a, b} N^c_{a, b} W_{α, a} W_{β, b}` holds via
`tcSmoothGBC.W_fusion`. -/
theorem erratum_sec2_line285_missing_W_factor :
    (∑ γ : ZMod 2 × ZMod 2, toricCodeBulk.fusion tcOne tcOne γ) ≠
      ∑ a : ZMod 2, ∑ b : ZMod 2,
        tcBoundaryRing.fusion a b 1 * tcSmoothGBC.W tcOne a * tcSmoothGBC.W tcOne b := by
  have hlhs : (∑ γ : ZMod 2 × ZMod 2, toricCodeBulk.fusion tcOne tcOne γ) = 1 := by
    rw [Finset.sum_eq_single tcOne]
    · simp [toricCodeBulk_fusion, Prod.ext_iff]
    · intro γ _ hγ
      have hne : tcOne + tcOne ≠ γ := by
        intro h
        apply hγ
        ext <;> [exact (congrArg Prod.fst h).symm.trans (by simp);
          exact (congrArg Prod.snd h).symm.trans (by simp)]
      simp [toricCodeBulk_fusion, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrhs :
      (∑ a : ZMod 2, ∑ b : ZMod 2,
        tcBoundaryRing.fusion a b 1 * tcSmoothGBC.W tcOne a * tcSmoothGBC.W tcOne b) = 0 := by
    simp only [tcBoundaryRing_fusion, tcSmoothGBC_W, tcOne_fst]
    decide
  omega

/-! ### 2. Section 3.2 (`draft006.tex` line 435): Classical Superposition Sign -/

/-- Uniform superposition amplitude `ψ_α = 1 / 2` across all four bulk anyons of `D(ℤ₂)`. -/
def tcUniformTorusAmp : ZMod 2 × ZMod 2 → ℂ := fun _ ↦ (1 / 2 : ℂ)

lemma sum_norm_sq_tcUniformTorusAmp :
    ∑ α : ZMod 2 × ZMod 2, ‖tcUniformTorusAmp α‖ ^ 2 = 1 := by
  have hnorm : ∀ α : ZMod 2 × ZMod 2, ‖tcUniformTorusAmp α‖ ^ 2 = (1 / 4 : ℝ) := fun _ ↦ by
    simp [tcUniformTorusAmp]
    norm_num
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  norm_num

/-- Counterexample to the `+ ∑_α |ψ_α|^2 ln |ψ_α|^2` sign in `draft006.tex` line 435: on the
`D(ℤ₂)` toric code (`tcSmoothGBC`) with `n₁ = n₂ = 2` and uniform sector amplitudes
`ψ_α = 1 / 2`, subtracting the area-law term `4 ln 2` from the exact von Neumann entropy yields
`0` (`-2 ln 2 + 2 ln 2`), whereas `-2 ∑_α |ψ_α|^2 ln(D / d_α) + ∑_α |ψ_α|^2 ln(|ψ_α|^2)` equals
`-4 ln 2`. The repaired formula is `torusSuperpositionDensityMatrix_vonNeumannEntropy`. -/
theorem erratum_sec32_line435_superposition_sign :
    (torusSuperpositionDensityMatrix tcSmoothGBC 2 2 tcUniformTorusAmp).vonNeumannEntropy -
        4 * Real.log 2 ≠
      -2 * (∑ α : ZMod 2 × ZMod 2,
          ‖tcUniformTorusAmp α‖ ^ 2 *
            Real.log (tcBoundaryRing.totalWeight / toricCodeBulk.qdim α)) +
        ∑ α : ZMod 2 × ZMod 2,
          ‖tcUniformTorusAmp α‖ ^ 2 * Real.log (‖tcUniformTorusAmp α‖ ^ 2) := by
  have hnorm : ∀ α : ZMod 2 × ZMod 2, ‖tcUniformTorusAmp α‖ ^ 2 = (1 / 4 : ℝ) := fun _ ↦ by
    simp [tcUniformTorusAmp]
    norm_num
  have hent :=
    torusSuperpositionDensityMatrix_vonNeumannEntropy tcSmoothGBC (by omega : 2 ≤ 2)
      (by omega : 2 ≤ 2) sum_norm_sq_tcUniformTorusAmp
  have harea :
      (∑ x : ZMod 2,
          (tcBoundaryRing.qdim x ^ 2 / tcBoundaryRing.totalWeight) *
            Real.log (tcBoundaryRing.qdim x / tcBoundaryRing.totalWeight)) =
        -Real.log 2 := by
    simp only [tcBoundaryRing_qdim_eq, tcBoundaryRing_totalWeight, one_pow, one_div, Real.log_inv,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [hent, harea]
  simp only [hnorm, tcBoundaryRing_totalWeight, toricCodeBulk_qdim, div_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    have h4 : (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ := by norm_num
    rw [h4, Real.log_inv, Real.log_pow]
    ring
  rw [hlog4]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro heq
  linarith

/-! ### 3. Section 5.3.1 (`draft006.tex` line 671): Swapped Eigenvector Weights -/

/-- Counterexample to `draft006.tex` line 671: for `p = 1`, `φ = 0`, `n = 1` (`Ψ = 1`), the
printed plus-vector `![√(1 - p), √p] = ![0, 1]` is annihilated by `closedEMBlock 1 1 0` rather
than having eigenvalue `1`. The repaired orthonormal eigenbasis is given by `closedEMUnitary`
and `closedEMBlock_eq_conj_diagonal`. -/
theorem erratum_sec531_line671_swapped_eigenvector :
    (closedEMBlock 1 1 0).mulVec ![(Real.sqrt (1 - 1) : ℂ), (Real.sqrt 1 : ℂ)] ≠
      ![(Real.sqrt (1 - 1) : ℂ), (Real.sqrt 1 : ℂ)] := by
  intro h
  have h1 := congrFun h 1
  rw [closedEMBlock_def] at h1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-! ### 4. Section 5.3.2 (`draft006.tex` line 691): `3 × 3` Open-EB Block Entries `c` and `f` -/

/-- Unscaled `3 × 3` open-EB matrix written literally with `p = 1/2`, `c = e^{iφ}`,
`d = (λ / √2) e^{iφ'}`, and `f = (λ / √2) e^{i(φ - φ')}` as printed in `draft006.tex` line 691. -/
def literalOpenEMCore (lam φ φ' : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 / 2 : ℂ)
    | 0, 1 => Complex.exp (Complex.I * (φ : ℂ))
    | 0, 2 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ' : ℂ))
    | 1, 0 => Complex.exp (-Complex.I * (φ : ℂ))
    | 1, 1 => (1 / 2 : ℂ)
    | 1, 2 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ : ℂ) - (φ' : ℂ)))
    | 2, 0 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ' : ℂ))
    | 2, 1 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((φ : ℂ) - (φ' : ℂ)))
    | 2, 2 => 1

/-- Counterexample to `c = e^{iφ}` (missing the factor `1/2` relative to `p = 1/2`) in
`draft006.tex` line 691: at `λ = 0, φ = 0, φ' = 0`, `literalOpenEMCore 0 0 0` fails to be
positive semidefinite (`vᴴ M v = -1 < 0` on `v = ![1, -1, 0]`). With `c = (1/2) e^{iφ}`,
`openEMDensityMatrix_isDensityMatrix` holds for all `λ ∈ [-1, 1]`. -/
theorem erratum_sec532_line691_c_norm_not_posSemidef :
    ¬ (literalOpenEMCore 0 0 0).PosSemidef := by
  intro hpsd
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
  let v : Fin 3 → ℂ := ![1, -1, 0]
  have hv := (RCLike.nonneg_iff.mp (hpsd.2 v)).1
  rw [RCLike.re_eq_complex_re] at hv
  have hval : star v ⬝ᵥ (literalOpenEMCore 0 0 0).mulVec v = -1 := by
    simp [v, literalOpenEMCore, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    norm_num
  rw [hval] at hv
  norm_num at hv

/-- Unscaled `3 × 3` open-EB matrix with repaired `c = (1/2) e^{iφ}` (`p = 1/2`), but retaining
the printed phase `f = (λ / √2) e^{+i(φ - φ')}` instead of `(λ / √2) e^{-i(φ - φ')}` in entry
`(1, 2)` (`draft006.tex` line 691). -/
def wrongPhaseOpenEMCore (lam φ φ' : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 / 2 : ℂ)
    | 0, 1 => (1 / 2 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    | 0, 2 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ' : ℂ))
    | 1, 0 => (1 / 2 : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))
    | 1, 1 => (1 / 2 : ℂ)
    | 1, 2 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ : ℂ) - (φ' : ℂ)))
    | 2, 0 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ' : ℂ))
    | 2, 1 => ((lam / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((φ : ℂ) - (φ' : ℂ)))
    | 2, 2 => 1

/-- Counterexample to the printed phase `f = (λ / √2) e^{+i(φ - φ')}` in `draft006.tex` line 691:
at `λ = 1, φ = π / 2, φ' = 0`, `wrongPhaseOpenEMCore 1 (π / 2) 0` is neither singular (it has
determinant `-1 ≠ 0`, lacking the zero eigenvalue stated in line 693) nor positive semidefinite
(`vᴴ M v = -2 < 0` on `v = ![1, I, -√2]`). Replacing `e^{i(φ - φ')}` with `e^{-i(φ - φ')}`
yields `openEMBlock` with exact eigenvalues `(1 ± λ)/2^{n+1}` and `0`. -/
theorem erratum_sec532_line691_f_phase_not_posSemidef :
    (wrongPhaseOpenEMCore 1 (Real.pi / 2) 0).det = -1 ∧
      ¬ (wrongPhaseOpenEMCore 1 (Real.pi / 2) 0).PosSemidef := by
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    have h : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  have hexp_neg : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have h : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast; ring
    have hinv : (Complex.I)⁻¹ = -Complex.I :=
      inv_eq_of_mul_eq_one_right (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, hinv]
  have hr2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
        = (((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) : ℝ) : ℂ) := by push_cast; rfl
      _ = (1 / 2 : ℂ) := by rw [hr]; push_cast; rfl
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · rw [Matrix.det_fin_three]
    simp only [wrongPhaseOpenEMCore, Matrix.of_apply, Complex.ofReal_zero, sub_zero, mul_zero,
      Complex.exp_zero, mul_one, hexp_pos, hexp_neg]
    linear_combination (-2 : ℂ) * hr2 +
      ((1 / 4 : ℂ) + (3 / 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2) * hII
  · intro hpsd
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    let v : Fin 3 → ℂ := ![1, Complex.I, -(Real.sqrt 2 : ℂ)]
    have hv := (RCLike.nonneg_iff.mp (hpsd.2 v)).1
    rw [RCLike.re_eq_complex_re] at hv
    have hs_inv : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
      have hs : (1 / Real.sqrt 2 : ℝ) * Real.sqrt 2 = 1 :=
        one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num)).ne'
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ)
          = (((1 / Real.sqrt 2 : ℝ) * Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = 1 := by rw [hs]; push_cast; rfl
    have hs_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    have hq :
        star v ⬝ᵥ (wrongPhaseOpenEMCore 1 (Real.pi / 2) 0).mulVec v = -2 := by
      simp only [v, wrongPhaseOpenEMCore, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
        Complex.star_def, map_one, Complex.conj_I,
        Complex.ofReal_zero, sub_zero, mul_zero, Complex.exp_zero, mul_one,
        hexp_pos, hexp_neg]
      have hv2 : (![(1 : ℂ), Complex.I, -(Real.sqrt 2 : ℂ)] : Fin 3 → ℂ) 2 =
          -(Real.sqrt 2 : ℂ) := rfl
      rw [hv2, map_neg, Complex.conj_ofReal]
      linear_combination ((1 / 2 : ℂ) + 2 * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ)) * hII
        + hs_sq - 4 * hs_inv
    rw [hq] at hv
    norm_num at hv

/-! ### 5. Appendix C (`draft006.tex` line 804): `n = 1` Non-Abelian Boundary Case -/

/-- Golden ratio `φ = (1 + √5) / 2` satisfying `φ^2 = 1 + φ`, used as the quantum dimension of
the Fibonacci boundary anyon `τ`. -/
def fibGoldenRatio : ℝ := (1 + Real.sqrt 5) / 2

private lemma fibGoldenRatio_sq : fibGoldenRatio ^ 2 = 1 + fibGoldenRatio := by
  dsimp [fibGoldenRatio]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma fibGoldenRatio_gt_one : 1 < fibGoldenRatio := by
  dsimp [fibGoldenRatio]
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h : (2 : ℝ) < Real.sqrt 5 := by
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The non-Abelian Fibonacci boundary fusion ring on `Fin 2` (`0 = 1`, `1 = τ`, `τ × τ = 1 + τ`,
`d_1 = 1`, `d_τ = (1 + √5) / 2`). -/
def fibonacciBoundaryRing : BoundaryFusionRing (Fin 2) where
  unit := 0
  dual a := a
  fusion a b c :=
    if a = 0 then (if b = c then 1 else 0)
    else if b = 0 then (if a = c then 1 else 0)
    else 1
  qdim a := if a = 0 then 1 else fibGoldenRatio
  dual_unit := rfl
  dual_dual _ := rfl
  fusion_unit_left a b := by fin_cases a <;> fin_cases b <;> decide
  fusion_unit_right a b := by fin_cases a <;> fin_cases b <;> decide
  fusion_assoc a b c d := by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  fusion_frobenius a b c := by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  qdim_pos a := by
    fin_cases a
    · simp
    · simp [fibGoldenRatio_gt_one.trans' zero_lt_one]
  qdim_unit := rfl
  qdim_dual _ := rfl
  qdim_mul a b := by
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
    linarith [fibGoldenRatio_sq]

/-- Counterexample to `draft006.tex` line 804 at `n = 1` for a non-Abelian boundary anyon
`a = τ` (`d_τ > 1`) in `fibonacciBoundaryRing`: the left-hand side `∑_{x_1 = τ} p ln p` is `0`
(unique channel of probability `1`), whereas the right-hand side
`1 * ∑_x (d_x^2 / D) ln(d_x / D) + ln(D / d_τ)` simplifies to `-(1 / D) ln d_τ < 0`.
For `2 ≤ n`, `BoundaryFusionRing.sum_negMulLog_channelProb` holds for all `a`. -/
theorem erratum_appC_line804_n1_nonpointed :
    (∑ ch : fibonacciBoundaryRing.FusionChannel 1 1,
        fibonacciBoundaryRing.channelProb 1 1 ch *
          Real.log (fibonacciBoundaryRing.channelProb 1 1 ch)) ≠
      1 * (∑ x : Fin 2,
          (fibonacciBoundaryRing.qdim x ^ 2 / fibonacciBoundaryRing.totalWeight) *
            Real.log (fibonacciBoundaryRing.qdim x / fibonacciBoundaryRing.totalWeight)) +
        Real.log (fibonacciBoundaryRing.totalWeight / fibonacciBoundaryRing.qdim 1) := by
  have hlhs :
      (∑ ch : fibonacciBoundaryRing.FusionChannel 1 1,
        fibonacciBoundaryRing.channelProb 1 1 ch *
          Real.log (fibonacciBoundaryRing.channelProb 1 1 ch)) = 0 := by
    refine Finset.sum_eq_zero fun ch _ ↦ ?_
    have hmul : 0 < fibonacciBoundaryRing.multiFusion ch.1 1 := Nat.zero_lt_of_lt ch.2.2
    rw [BoundaryFusionRing.multiFusion_one] at hmul
    have hx : ch.1 0 = 1 := by by_contra hne; simp [hne] at hmul
    have hp : fibonacciBoundaryRing.channelProb 1 1 ch = 1 := by
      simp [BoundaryFusionRing.channelProb_def, hx, fibonacciBoundaryRing.qdim_ne_zero 1]
    simp [hp]
  rw [hlhs]
  set D := fibonacciBoundaryRing.totalWeight
  have hD_pos : 0 < D := fibonacciBoundaryRing.totalWeight_pos
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hq0 : fibonacciBoundaryRing.qdim 0 = 1 := rfl
  have hq1 : fibonacciBoundaryRing.qdim 1 = fibGoldenRatio := rfl
  have hD_def : D = 1 + fibGoldenRatio ^ 2 := by
    simp [D, BoundaryFusionRing.totalWeight_def, Fin.sum_univ_two, hq0, hq1]
  have hφ_pos : 0 < fibGoldenRatio := by linarith [fibGoldenRatio_gt_one]
  have hrhs :
      1 * (∑ x : Fin 2,
          (fibonacciBoundaryRing.qdim x ^ 2 / D) *
            Real.log (fibonacciBoundaryRing.qdim x / D)) +
        Real.log (D / fibonacciBoundaryRing.qdim 1) =
      -(1 / D) * Real.log fibGoldenRatio := by
    simp only [Fin.sum_univ_two, hq0, hq1, one_pow, one_mul]
    rw [Real.log_div one_ne_zero hD_ne, Real.log_one, zero_sub,
      Real.log_div hφ_pos.ne' hD_ne, Real.log_div hD_ne hφ_pos.ne']
    have hsum1 : (1 : ℝ) / D + fibGoldenRatio ^ 2 / D = 1 := by
      rw [← add_div, ← hD_def, div_self hD_ne]
    linear_combination -Real.log D * hsum1 + Real.log fibGoldenRatio * hsum1
  rw [hrhs]
  have hlog_pos : 0 < Real.log fibGoldenRatio := Real.log_pos fibGoldenRatio_gt_one
  have hneg : -(1 / D) * Real.log fibGoldenRatio < 0 := by
    have : 0 < (1 / D) * Real.log fibGoldenRatio := mul_pos (div_pos zero_lt_one hD_pos) hlog_pos
    linarith
  exact hneg.ne'

/-! ### 6. Appendix D (`draft006.tex` line 826): Same-Sign Phase in Two-Site Bipartite Ket -/

/-- Unnormalized `2 × 2` reduced density matrix `M * Mᴴ` obtained by partially tracing subsystem `B`
from the bipartite two-site ket printed in `draft006.tex` line 826:
`√λ (|0⟩ + e^{iφ/2}|1⟩)_A (|1⟩ + e^{iφ/2}|0⟩)_B +
 √(1 - λ) (|0⟩ - e^{iφ/2}|1⟩)_A (|1⟩ - e^{iφ/2}|0⟩)_B`. -/
def literalAppDBipartiteCoeff (lam φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let e : ℂ := Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ))
  let s1 : ℂ := (Real.sqrt lam : ℂ)
  let s2 : ℂ := (Real.sqrt (1 - lam) : ℂ)
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => s1 * e - s2 * e
    | 0, 1 => s1 + s2
    | 1, 0 => s1 * e * e + s2 * e * e
    | 1, 1 => s1 * e - s2 * e

/-- Counterexample to `draft006.tex` line 826: at `λ = 0` and `φ = 0`, the partial trace
`M * Mᴴ` of the printed bipartite state has off-diagonal `(0, 1)` entry `-2 ≠ 0`, whereas the
intended reduced density matrix block in line 832 (`[[1, λ e^{iφ}], [λ e^{-iφ}, 1]]`) is diagonal
(`0` off-diagonal) when `λ = 0`. Using opposite phase signs `e^{-iφ/2}` on subsystem `B` yields the
exact Hermitian block `inhomogeneousBlock`. -/
theorem erratum_appD_line826_same_sign_phase_offdiag :
    (literalAppDBipartiteCoeff 0 0 * (literalAppDBipartiteCoeff 0 0)ᴴ) 0 1 = -2 := by
  simp [literalAppDBipartiteCoeff, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

end Papers.arxiv_2311_17569

end

end
