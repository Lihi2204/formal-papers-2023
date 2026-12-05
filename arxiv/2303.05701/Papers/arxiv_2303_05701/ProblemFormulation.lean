module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay
   Mishra, Mojtaba Soltanalian, "Quantized Phase-Shift Design of Active IRS for Integrated
   Sensing and Communications", arXiv:2303.05701 (v1), https://arxiv.org/abs/2303.05701, DOI:
   https://doi.org/10.1109/ICASSPW59220.2023.10193039. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2303_05701.Proposition1

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Section 3: Joint Active-IRS and DFBS Precoder Problem Formulation

This module formalizes Section 3 ("Problem formulation") of Esmaeilbeig, Eamaz, Mishra, and
Soltanalian, *Quantized Phase-Shift Design of Active IRS for Integrated Sensing and
Communications* (`arXiv:2303.05701v1`).

## Main declarations

- `snrTotalOfParams`, `IsP1Feasible`: weighted ISAC objective `SNR_T = β SNR_r + (1 - β) SNR_c`
  and joint feasible set `\mathcal{P}_1` (`\eqref{eq:opt1}`).
- `checkOmega`, `checkOmega1`, `checkOmega2`, `snrTotal_eq_quadForm`, `snrTotal_eq_separated_b`,
  `snrTotal_eq_separated_u`: IRS quadratic subproblems `\mathcal{P}_2`, `\mathcal{P}_2^{(1)}`,
  and `\mathcal{P}_2^{(2)}` (`\eqref{eq:bar_v}`–`\eqref{St12}`).
- `precoderWeightMatrix`, `checkZ`, `IsP3Feasible`, `snrTotal_eq_trace_precoderWeightMatrix`,
  `snrTotal_eq_checkZ_quadForm`: DFBS precoder subproblem `\mathcal{P}_3` (`\eqref{St3}`).
- `diagonalLoad_isHermitian`, `diagonalLoad_posSemidef_of_maxEigenvalue_le`,
  `diagonalLoad_posDef_of_maxEigenvalue_lt`: general Hermitian diagonal-loading lemmas.
- `breveZ`, `breveZ_posSemidef_of_maxEigenvalue_le`, `breveZ_quadForm_eq`,
  `p3_argmin_breveZ_iff_argmax_snrTotal`: diagonal loading for `\check{Z}` (`\eqref{St4}`).
- `frobenius_penalty_eq`, `breveOmega`, `hatOmega`, `p3_regObjective_eq_breveOmega_quadForm`,
  `hatOmega_posSemidef_of_maxEigenvalue_le`, `hatOmega_posDef_of_maxEigenvalue_lt`,
  `hatOmega_quadForm_eq`: regularized quartic precoder reformulations `\mathcal{P}_3^{(1)}` and
  `\mathcal{P}_3^{(2)}` (`\eqref{St6}`–`\eqref{St7}`).

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2303.05701v1`):
  - Section 3 (`ICASSP_2023.tex:244-334`), Eqs. (12)–(20).
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2303_05701

/-! ### 1. Joint Design Problem `\mathcal{P}_1` and IRS Subproblems `\mathcal{P}_2` -/

section IRSSubproblems

open scoped Matrix.Norms.Frobenius

/-- Weighted ISAC SNR objective evaluated on system parameters `(b, u, P)` via `v = b ⊙ u`. -/
def snrTotalOfParams {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (b u : ι → ℂ)
    (P : Matrix ν μ ℂ) : ℝ :=
  let v := irsResponseVector b u
  snrTotal β (snrRadar σrSq (radarTargetMatrix αT a G v) P)
    (snrComm σcSq (commChannelMatrix F H G v) P)

theorem snrTotalOfParams_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (b u : ι → ℂ)
    (P : Matrix ν μ ℂ) :
    snrTotalOfParams β σrSq σcSq αT a F H G b u P =
      snrTotal β (snrRadar σrSq (radarTargetMatrix αT a G (irsResponseVector b u)) P)
        (snrComm σcSq (commChannelMatrix F H G (irsResponseVector b u)) P) := by
  rfl

/-- Feasibility predicate for `\mathcal{P}_1` (`\eqref{eq:opt1}`):
`P * Pᴴ = R_D`, `‖P‖_F^2 = P_T`, `‖b‖_2^2 = P_IRS`, and `u ∈ Ω_M^ι`. -/
def IsP1Feasible {ι ν μ : Type*} [Fintype ι] [Fintype ν] [Fintype μ]
    (M : ℕ) (RD : Matrix ν ν ℂ) (PT PIRS : ℝ)
    (b u : ι → ℂ) (P : Matrix ν μ ℂ) : Prop :=
  txCovariance P = RD ∧ ‖P‖ ^ 2 = PT ∧ ‖WithLp.toLp 2 b‖ ^ 2 = PIRS ∧ u ∈ polyphaseSet ι M

@[simp]
theorem isP1Feasible_iff {ι ν μ : Type*} [Fintype ι] [Fintype ν] [Fintype μ]
    (M : ℕ) (RD : Matrix ν ν ℂ) (PT PIRS : ℝ)
    (b u : ι → ℂ) (P : Matrix ν μ ℂ) :
    IsP1Feasible M RD PT PIRS b u P ↔
      P * Pᴴ = RD ∧ ‖P‖ ^ 2 = PT ∧ ‖WithLp.toLp 2 b‖ ^ 2 = PIRS ∧ u ∈ polyphaseSet ι M := by
  rw [IsP1Feasible, txCovariance_def]

end IRSSubproblems

/-- Combined IRS quadratic kernel `\check{Ω}(v) = β [[Q(v), 0], [0, 0]] + (1 - β) Ω̃`
(`\eqref{eq:bar_v}`). -/
def checkOmega {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (v : ι → ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  (β : ℂ) • Matrix.fromBlocks (QRadar αT σrSq a G P v) 0 0 0 +
    ((1 - β : ℝ) : ℂ) • tildeOmega σcSq F H G P

theorem checkOmega_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (v : ι → ℂ) :
    checkOmega β σrSq σcSq αT a F H G P v =
      (β : ℂ) • Matrix.fromBlocks (QRadar αT σrSq a G P v) 0 0 0 +
        ((1 - β : ℝ) : ℂ) • tildeOmega σcSq F H G P := by
  rfl

/-- Gain-subproblem kernel `\check{Ω}^{(1)} = (ū* ūᵀ) ⊙ \check{Ω}` (`\eqref{eq:opt}`). -/
def checkOmega1 {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  Matrix.vecMulVec (star (barVec u)) (barVec u) ⊙
    checkOmega β σrSq σcSq αT a F H G P (irsResponseVector b u)

theorem checkOmega1_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) :
    checkOmega1 β σrSq σcSq αT a F H G P b u =
      Matrix.vecMulVec (star (barVec u)) (barVec u) ⊙
        checkOmega β σrSq σcSq αT a F H G P (irsResponseVector b u) := by
  rfl

/-- Phase-subproblem kernel `\check{Ω}^{(2)} = (b̄* b̄ᵀ) ⊙ \check{Ω}` (`\eqref{St12}`). -/
def checkOmega2 {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  Matrix.vecMulVec (star (barVec b)) (barVec b) ⊙
    checkOmega β σrSq σcSq αT a F H G P (irsResponseVector b u)

theorem checkOmega2_def {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) :
    checkOmega2 β σrSq σcSq αT a F H G P b u =
      Matrix.vecMulVec (star (barVec b)) (barVec b) ⊙
        checkOmega β σrSq σcSq αT a F H G P (irsResponseVector b u) := by
  rfl

private lemma fromBlocks_zero_posSemidef {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix ι κ ℂ) 0 0).PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂ <;> simp [hA.isHermitian.apply]
  · have hquad : star x ⬝ᵥ (Matrix.fromBlocks A (0 : Matrix ι κ ℂ) 0 0 *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, mul_zero, Function.comp_apply]
    rw [hquad]
    exact hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

private lemma fromBlocks_zero_isHermitian {ι κ : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    (Matrix.fromBlocks A (0 : Matrix ι κ ℂ) 0 0).IsHermitian := by
  ext i j
  rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂ <;> simp [hA.apply]

/-- `checkOmega` is Hermitian for all real weights and noise variances. -/
theorem checkOmega_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (v : ι → ℂ) :
    (checkOmega β σrSq σcSq αT a F H G P v).IsHermitian := by
  rw [checkOmega_def]
  have h1 : ((β : ℂ) • Matrix.fromBlocks (QRadar αT σrSq a G P v)
      (0 : Matrix ι Unit ℂ) 0 0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (fromBlocks_zero_isHermitian (QRadar_isHermitian αT σrSq a G P v)).eq,
      Complex.star_def, Complex.conj_ofReal]
  have h2 : (((1 - β : ℝ) : ℂ) • tildeOmega σcSq F H G P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (tildeOmega_isHermitian σcSq F H G P).eq, Complex.star_def, Complex.conj_ofReal]
  exact h1.add h2

/-- `checkOmega` is positive semidefinite for `0 ≤ β ≤ 1` and `0 ≤ σ_r^2, σ_c^2`. -/
theorem checkOmega_posSemidef {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] {β σrSq σcSq : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hσr : 0 ≤ σrSq) (hσc : 0 ≤ σcSq) (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (v : ι → ℂ) :
    (checkOmega β σrSq σcSq αT a F H G P v).PosSemidef := by
  rw [checkOmega_def]
  have hβC : (0 : ℂ) ≤ (β : ℂ) := by exact_mod_cast hβ0
  have h1βC : (0 : ℂ) ≤ ((1 - β : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hβ1
  have h1 : ((β : ℂ) • Matrix.fromBlocks (QRadar αT σrSq a G P v)
      (0 : Matrix ι Unit ℂ) 0 0).PosSemidef :=
    (fromBlocks_zero_posSemidef (QRadar_posSemidef αT hσr a G P v)).smul hβC
  have h2 : (((1 - β : ℝ) : ℂ) • tildeOmega σcSq F H G P).PosSemidef :=
    (tildeOmega_posSemidef hσc F H G P).smul h1βC
  exact h1.add h2

/-- `checkOmega1` is positive semidefinite for `0 ≤ β ≤ 1` and `0 ≤ σ_r^2, σ_c^2`. -/
theorem checkOmega1_posSemidef {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] {β σrSq σcSq : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hσr : 0 ≤ σrSq) (hσc : 0 ≤ σcSq) (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b u : ι → ℂ) :
    (checkOmega1 β σrSq σcSq αT a F H G P b u).PosSemidef := by
  rw [checkOmega1_def]
  exact (Matrix.posSemidef_vecMulVec_star_self (barVec u)).hadamard
    (checkOmega_posSemidef hβ0 hβ1 hσr hσc αT a F H G P (irsResponseVector b u))

/-- `checkOmega2` is positive semidefinite for `0 ≤ β ≤ 1` and `0 ≤ σ_r^2, σ_c^2`. -/
theorem checkOmega2_posSemidef {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] {β σrSq σcSq : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hσr : 0 ≤ σrSq) (hσc : 0 ≤ σcSq) (αT : ℂ) (a : ι → ℂ) (F : Matrix κ ν ℂ)
    (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ) (b u : ι → ℂ) :
    (checkOmega2 β σrSq σcSq αT a F H G P b u).PosSemidef := by
  rw [checkOmega2_def]
  exact (Matrix.posSemidef_vecMulVec_star_self (barVec b)).hadamard
    (checkOmega_posSemidef hβ0 hβ1 hσr hσc αT a F H G P (irsResponseVector b u))

/-- `checkOmega1` is Hermitian for all real weights and noise variances. -/
theorem checkOmega1_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) :
    (checkOmega1 β σrSq σcSq αT a F H G P b u).IsHermitian := by
  rw [checkOmega1_def]
  ext i j
  have h := (checkOmega_isHermitian β σrSq σcSq αT a F H G P (irsResponseVector b u)).apply i j
  simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
    star_mul', star_star, Pi.star_apply, h]
  ring

/-- `checkOmega2` is Hermitian for all real weights and noise variances. -/
theorem checkOmega2_isHermitian {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) :
    (checkOmega2 β σrSq σcSq αT a F H G P b u).IsHermitian := by
  rw [checkOmega2_def]
  ext i j
  have h := (checkOmega_isHermitian β σrSq σcSq αT a F H G P (irsResponseVector b u)).apply i j
  simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
    star_mul', star_star, Pi.star_apply, h]
  ring

/-- **IRS quadratic reformulation (`\mathcal{P}_2`, `\eqref{eq:bar_v}`)**:
`SNR_T = Re(barVec vᴴ *ᵥ (checkOmega(v) *ᵥ barVec v))`. -/
theorem snrTotal_eq_quadForm {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (v : ι → ℂ) :
    snrTotal β (snrRadar σrSq (radarTargetMatrix αT a G v) P)
        (snrComm σcSq (commChannelMatrix F H G v) P) =
      (star (barVec v) ⬝ᵥ (checkOmega β σrSq σcSq αT a F H G P v *ᵥ barVec v)).re := by
  have hblk : star (barVec v) ⬝ᵥ
      (Matrix.fromBlocks (QRadar αT σrSq a G P v) (0 : Matrix ι Unit ℂ) 0 0 *ᵥ barVec v) =
      star v ⬝ᵥ (QRadar αT σrSq a G P v *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, mul_zero, barVec_inl]
  have hc : (star (barVec v) ⬝ᵥ (checkOmega β σrSq σcSq αT a F H G P v *ᵥ barVec v)) =
      (snrTotal β (snrRadar σrSq (radarTargetMatrix αT a G v) P)
        (snrComm σcSq (commChannelMatrix F H G v) P) : ℂ) := by
    rw [checkOmega_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hblk, ← snrRadar_eq_quarticForm_complex, ← snrComm_eq_quadForm_complex, snrTotal_def]
    push_cast
    rfl
  rw [hc, Complex.ofReal_re]

/-- **Gain-subproblem reformulation (`\mathcal{P}_2^{(1)}`, `\eqref{eq:opt}`)**:
`SNR_T = Re(barVec bᴴ *ᵥ (checkOmega1(b, u) *ᵥ barVec b))`. -/
theorem snrTotal_eq_separated_b {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) :
    snrTotalOfParams β σrSq σcSq αT a F H G b u P =
      (star (barVec b) ⬝ᵥ (checkOmega1 β σrSq σcSq αT a F H G P b u *ᵥ barVec b)).re := by
  have hv : irsResponseVector b u = u * b := by ext l; simp [irsResponseVector_apply, mul_comm]
  rw [snrTotalOfParams_def, checkOmega1_def, snrTotal_eq_quadForm, hv, barVec_mul,
    quadForm_hadamard_vecMulVec]

/-- **Phase-subproblem reformulation (`\mathcal{P}_2^{(2)}`, `\eqref{St12}`)**:
`SNR_T = Re(barVec uᴴ *ᵥ (checkOmega2(b, u) *ᵥ barVec u))`. -/
theorem snrTotal_eq_separated_u {ι κ ν μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [Fintype μ] (β σrSq σcSq : ℝ) (αT : ℂ) (a : ι → ℂ)
    (F : Matrix κ ν ℂ) (H : Matrix κ ι ℂ) (G : Matrix ι ν ℂ) (P : Matrix ν μ ℂ)
    (b u : ι → ℂ) :
    snrTotalOfParams β σrSq σcSq αT a F H G b u P =
      (star (barVec u) ⬝ᵥ (checkOmega2 β σrSq σcSq αT a F H G P b u *ᵥ barVec u)).re := by
  have hv : irsResponseVector b u = b * u := by ext l; simp [irsResponseVector_apply]
  rw [snrTotalOfParams_def, checkOmega2_def, snrTotal_eq_quadForm, hv, barVec_mul,
    quadForm_hadamard_vecMulVec]

/-! ### 2. DFBS Precoder Weight Matrix and `\mathcal{P}_3` (`\eqref{St3}`) -/

section PrecoderModel

open scoped Matrix.Norms.Frobenius

/-- Precoder quadratic weight matrix `Z = (β / σ_r^2) Rᴴ R + ((1 - β) / σ_c^2) Cᴴ C`. -/
def precoderWeightMatrix {κ ν : Type*} [Fintype κ] [Fintype ν]
    (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) : Matrix ν ν ℂ :=
  ((β / σrSq : ℝ) : ℂ) • (Rᴴ * R) + (((1 - β) / σcSq : ℝ) : ℂ) • (Cᴴ * C)

theorem precoderWeightMatrix_def {κ ν : Type*} [Fintype κ] [Fintype ν]
    (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    precoderWeightMatrix β σrSq σcSq R C =
      ((β / σrSq : ℝ) : ℂ) • (Rᴴ * R) + (((1 - β) / σcSq : ℝ) : ℂ) • (Cᴴ * C) := by
  rfl

/-- `precoderWeightMatrix` is Hermitian for all real weights and noise variances. -/
theorem precoderWeightMatrix_isHermitian {κ ν : Type*} [Fintype κ] [Fintype ν]
    (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    (precoderWeightMatrix β σrSq σcSq R C).IsHermitian := by
  rw [precoderWeightMatrix_def]
  have h1 : (((β / σrSq : ℝ) : ℂ) • (Rᴴ * R)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (Matrix.isHermitian_conjTranspose_mul_self R).eq, Complex.star_def, Complex.conj_ofReal]
  have h2 : ((((1 - β) / σcSq : ℝ) : ℂ) • (Cᴴ * C)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
      (Matrix.isHermitian_conjTranspose_mul_self C).eq, Complex.star_def, Complex.conj_ofReal]
  exact h1.add h2

/-- `precoderWeightMatrix` is positive semidefinite for `0 ≤ β ≤ 1` and `0 ≤ σ_r^2, σ_c^2`. -/
theorem precoderWeightMatrix_posSemidef {κ ν : Type*} [Fintype κ] [Fintype ν]
    {β σrSq σcSq : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hσr : 0 ≤ σrSq) (hσc : 0 ≤ σcSq)
    (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    (precoderWeightMatrix β σrSq σcSq R C).PosSemidef := by
  rw [precoderWeightMatrix_def]
  have h1c : (0 : ℂ) ≤ ((β / σrSq : ℝ) : ℂ) := by exact_mod_cast div_nonneg hβ0 hσr
  have h2c : (0 : ℂ) ≤ (((1 - β) / σcSq : ℝ) : ℂ) := by
    exact_mod_cast div_nonneg (sub_nonneg.mpr hβ1) hσc
  exact ((Matrix.posSemidef_conjTranspose_mul_self R).smul h1c).add
    ((Matrix.posSemidef_conjTranspose_mul_self C).smul h2c)

/-- Complex trace identity `Tr(P Pᴴ Z) = (SNR_T : ℂ)` (`\eqref{St3}`). -/
theorem snrTotal_eq_trace_precoderWeightMatrix_complex {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (P : Matrix ν μ ℂ) :
    (P * Pᴴ * precoderWeightMatrix β σrSq σcSq R C).trace =
      (snrTotal β (snrRadar σrSq R P) (snrComm σcSq C P) : ℂ) := by
  rw [precoderWeightMatrix_def, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hR : (P * Pᴴ * (Rᴴ * R)).trace = (R * P * Pᴴ * Rᴴ).trace := by
    rw [Matrix.trace_mul_comm (P * Pᴴ) (Rᴴ * R), Matrix.mul_assoc Rᴴ, Matrix.trace_mul_comm Rᴴ]
    simp only [Matrix.mul_assoc]
  have hC : (P * Pᴴ * (Cᴴ * C)).trace = (C * P * Pᴴ * Cᴴ).trace := by
    rw [Matrix.trace_mul_comm (P * Pᴴ) (Cᴴ * C), Matrix.mul_assoc Cᴴ, Matrix.trace_mul_comm Cᴴ]
    simp only [Matrix.mul_assoc]
  rw [hR, hC, snrTotal_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
    ofReal_snrRadar, ofReal_snrComm]
  push_cast
  simp only [div_eq_mul_inv]
  ring

/-- Real trace identity `Re(Tr(P Pᴴ Z)) = SNR_T` (`\eqref{St3}`). -/
theorem snrTotal_eq_trace_precoderWeightMatrix {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (P : Matrix ν μ ℂ) :
    ((P * Pᴴ * precoderWeightMatrix β σrSq σcSq R C).trace).re =
      snrTotal β (snrRadar σrSq R P) (snrComm σcSq C P) := by
  rw [snrTotal_eq_trace_precoderWeightMatrix_complex, Complex.ofReal_re]

/-- Kronecker-lifted precoder kernel `\check{Z} = I_K ⊗ Z` (`ICASSP_2023.tex:297`). -/
def checkZ (μ : Type*) [DecidableEq μ] {κ ν : Type*} [Fintype κ] [Fintype ν]
    (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    Matrix (μ × ν) (μ × ν) ℂ :=
  (1 : Matrix μ μ ℂ) ⊗ₖ precoderWeightMatrix β σrSq σcSq R C

theorem checkZ_def (μ : Type*) [DecidableEq μ] {κ ν : Type*} [Fintype κ] [Fintype ν]
    (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    checkZ μ β σrSq σcSq R C =
      (1 : Matrix μ μ ℂ) ⊗ₖ precoderWeightMatrix β σrSq σcSq R C := by
  rfl

/-- `checkZ` is Hermitian for all real weights and noise variances. -/
theorem checkZ_isHermitian (μ : Type*) [DecidableEq μ] {κ ν : Type*} [Fintype κ] [Fintype ν]
    (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    (checkZ μ β σrSq σcSq R C).IsHermitian := by
  rw [checkZ_def, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
    (Matrix.isHermitian_one : (1 : Matrix μ μ ℂ).IsHermitian).eq,
    (precoderWeightMatrix_isHermitian β σrSq σcSq R C).eq]

/-- `checkZ` is positive semidefinite for `0 ≤ β ≤ 1` and `0 ≤ σ_r^2, σ_c^2`. -/
theorem checkZ_posSemidef (μ : Type*) [Finite μ] [DecidableEq μ] {κ ν : Type*} [Fintype κ]
    [Fintype ν] {β σrSq σcSq : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hσr : 0 ≤ σrSq)
    (hσc : 0 ≤ σcSq) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    (checkZ μ β σrSq σcSq R C).PosSemidef := by
  rw [checkZ_def]
  exact Matrix.PosSemidef.one.kronecker (precoderWeightMatrix_posSemidef hβ0 hβ1 hσr hσc R C)

/-- Identity `Tr(P Pᴴ A) = vec(P)ᴴ * ((I_K ⊗ A) *ᵥ vec(P))` for any `A : Matrix ν ν ℂ`. -/
private lemma trace_mul_conjTranspose_mul_eq_kronecker_quad {ν μ : Type*} [Fintype ν]
    [Fintype μ] [DecidableEq μ] (P : Matrix ν μ ℂ) (A : Matrix ν ν ℂ) :
    (P * Pᴴ * A).trace = star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ A) *ᵥ P.vec) := by
  have hvec : ((1 : Matrix μ μ ℂ) ⊗ₖ A) *ᵥ P.vec = (A * P).vec := by
    have h := Matrix.kronecker_mulVec_vec A P (1 : Matrix μ μ ℂ)
    simpa [Matrix.transpose_one, Matrix.mul_one] using h
  rw [hvec, Matrix.star_vec_dotProduct_vec, Matrix.trace_mul_comm Pᴴ (A * P),
    Matrix.mul_assoc A, Matrix.trace_mul_comm A (P * Pᴴ)]

/-- Vectorized precoder quadratic form `p̃ᴴ \check{Z} p̃ = (SNR_T : ℂ)` (`ICASSP_2023.tex:298`). -/
theorem snrTotal_eq_checkZ_quadForm_complex {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (P : Matrix ν μ ℂ) :
    (snrTotal β (snrRadar σrSq R P) (snrComm σcSq C P) : ℂ) =
      star P.vec ⬝ᵥ (checkZ μ β σrSq σcSq R C *ᵥ P.vec) := by
  rw [← snrTotal_eq_trace_precoderWeightMatrix_complex, checkZ_def,
    trace_mul_conjTranspose_mul_eq_kronecker_quad]

/-- Real vectorized precoder quadratic form `Re(p̃ᴴ \check{Z} p̃) = SNR_T`. -/
theorem snrTotal_eq_checkZ_quadForm {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] (β σrSq σcSq : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (P : Matrix ν μ ℂ) :
    snrTotal β (snrRadar σrSq R P) (snrComm σcSq C P) =
      (star P.vec ⬝ᵥ (checkZ μ β σrSq σcSq R C *ᵥ P.vec)).re := by
  rw [← snrTotal_eq_checkZ_quadForm_complex, Complex.ofReal_re]

/-- Complex Frobenius norm squared equals `star P.vec ⬝ᵥ P.vec`. -/
theorem frobenius_norm_sq_eq_dotProduct_vec {ν μ : Type*} [Fintype ν] [Fintype μ]
    (P : Matrix ν μ ℂ) :
    ((‖P‖ ^ 2 : ℝ) : ℂ) = star P.vec ⬝ᵥ P.vec := by
  rw [Matrix.star_vec_dotProduct_vec, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    inner_self_eq_norm_sq_to_K]
  simp

/-- Frobenius norm squared of `P` equals the Euclidean `ℓ^2` norm squared of `P.vec`. -/
theorem frobenius_norm_sq_eq_euclidNormSq_vec {ν μ : Type*} [Fintype ν] [Fintype μ]
    (P : Matrix ν μ ℂ) :
    ‖P‖ ^ 2 = ‖WithLp.toLp 2 P.vec‖ ^ 2 := by
  have h1 := congrArg Complex.re (frobenius_norm_sq_eq_dotProduct_vec P)
  rw [Complex.ofReal_re] at h1
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re] at h1
  simpa using h1

/-- Feasibility predicate for `\mathcal{P}_3` (`\eqref{St3}`):
`‖P * Pᴴ - R_D‖_F^2 ≤ η` and `‖P‖_F^2 = P_T`. -/
def IsP3Feasible {ν μ : Type*} [Fintype ν] [Fintype μ] (RD : Matrix ν ν ℂ)
    (η PT : ℝ) (P : Matrix ν μ ℂ) : Prop :=
  ‖P * Pᴴ - RD‖ ^ 2 ≤ η ∧ ‖P‖ ^ 2 = PT

@[simp]
theorem isP3Feasible_iff {ν μ : Type*} [Fintype ν] [Fintype μ] (RD : Matrix ν ν ℂ)
    (η PT : ℝ) (P : Matrix ν μ ℂ) :
    IsP3Feasible RD η PT P ↔ ‖P * Pᴴ - RD‖ ^ 2 ≤ η ∧ ‖P‖ ^ 2 = PT := by
  rfl

end PrecoderModel

/-! ### 3. General Diagonal Loading and `\breve{Z}` (`\eqref{St4}`) -/

section DiagonalLoading

/-- Diagonal loading `lam • 1 - A` preserves Hermiticity for real `lam` and Hermitian `A`. -/
theorem diagonalLoad_isHermitian {n : Type*} [DecidableEq n] (lam : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((lam : ℂ) • (1 : Matrix n n ℂ) - A).IsHermitian := by
  have hI : ((lam : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  exact hI.sub hA

private lemma diagonalLoad_eq_conjStarAlgAut {n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℝ) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (lam : ℂ) • (1 : Matrix n n ℂ) - A =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ ((lam - hA.eigenvalues i : ℝ) : ℂ)) := by
  have hdiag : Matrix.diagonal (fun i : n ↦ ((lam - hA.eigenvalues i : ℝ) : ℂ)) =
      (lam : ℂ) • (1 : Matrix n n ℂ) - Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [sub_eq_add_neg]
    · simp [hij]
  rw [hdiag, map_sub, map_smul, map_one, ← hA.spectral_theorem]

/-- Diagonal loading `lam • 1 - A` is positive semidefinite whenever every eigenvalue satisfies
`hA.eigenvalues i ≤ lam`. -/
theorem diagonalLoad_posSemidef_of_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {lam : ℝ} {A : Matrix n n ℂ} (hA : A.IsHermitian) (hlam : ∀ i, hA.eigenvalues i ≤ lam) :
    ((lam : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef := by
  rw [diagonalLoad_eq_conjStarAlgAut lam hA, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix n n ℂ) := Unitary.isUnit_coe
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU, Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast sub_nonneg.mpr (hlam i)

/-- Diagonal loading `lam • 1 - A` is positive definite whenever every eigenvalue satisfies
`hA.eigenvalues i < lam`. -/
theorem diagonalLoad_posDef_of_eigenvalues_lt {n : Type*} [Fintype n] [DecidableEq n]
    {lam : ℝ} {A : Matrix n n ℂ} (hA : A.IsHermitian) (hlam : ∀ i, hA.eigenvalues i < lam) :
    ((lam : ℂ) • (1 : Matrix n n ℂ) - A).PosDef := by
  rw [diagonalLoad_eq_conjStarAlgAut lam hA, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix n n ℂ) := Unitary.isUnit_coe
  rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hU, Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast sub_pos.mpr (hlam i)

/-- Diagonal loading `lam • 1 - A` is positive semidefinite whenever `hA.maxEigenvalue ≤ lam`. -/
theorem diagonalLoad_posSemidef_of_maxEigenvalue_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {lam : ℝ} {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hlam : hA.maxEigenvalue ≤ lam) :
    ((lam : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef :=
  diagonalLoad_posSemidef_of_eigenvalues_le hA
    fun i ↦ (hA.eigenvalues_le_maxEigenvalue i).trans hlam

/-- Diagonal loading `lam • 1 - A` is positive definite whenever `hA.maxEigenvalue < lam`. -/
theorem diagonalLoad_posDef_of_maxEigenvalue_lt {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {lam : ℝ} {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hlam : hA.maxEigenvalue < lam) :
    ((lam : ℂ) • (1 : Matrix n n ℂ) - A).PosDef :=
  diagonalLoad_posDef_of_eigenvalues_lt hA
    fun i ↦ (hA.eigenvalues_le_maxEigenvalue i).trans_lt hlam

/-- Complex quadratic-form identity under diagonal loading:
`xᴴ ((lam • 1 - A) *ᵥ x) = lam * (xᴴ x) - xᴴ (A *ᵥ x)`. -/
theorem diagonalLoad_quadForm_complex {n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℝ) (A : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ (((lam : ℂ) • (1 : Matrix n n ℂ) - A) *ᵥ x) =
      (lam : ℂ) * (star x ⬝ᵥ x) - star x ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Real quadratic-form identity under diagonal loading:
`Re(xᴴ ((lam • 1 - A) *ᵥ x)) = lam * ‖x‖_2^2 - Re(xᴴ (A *ᵥ x))`. -/
theorem diagonalLoad_quadForm {n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℝ) (A : Matrix n n ℂ) (x : n → ℂ) :
    (star x ⬝ᵥ (((lam : ℂ) • (1 : Matrix n n ℂ) - A) *ᵥ x)).re =
      lam * ‖WithLp.toLp 2 x‖ ^ 2 - (star x ⬝ᵥ (A *ᵥ x)).re := by
  have hnorm : (star x ⬝ᵥ x).re = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
  have h := congrArg Complex.re (diagonalLoad_quadForm_complex lam A x)
  simpa [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hnorm] using h

end DiagonalLoading

section BreveZSection

open scoped Matrix.Norms.Frobenius

/-- Diagonally loaded precoder matrix `\breve{Z} = λ_m I - \check{Z}` (`ICASSP_2023.tex:302`). -/
def breveZ (μ : Type*) [DecidableEq μ] {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (β σrSq σcSq lam : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    Matrix (μ × ν) (μ × ν) ℂ :=
  (lam : ℂ) • (1 : Matrix (μ × ν) (μ × ν) ℂ) - checkZ μ β σrSq σcSq R C

theorem breveZ_def (μ : Type*) [DecidableEq μ] {κ ν : Type*} [Fintype κ] [Fintype ν]
    [DecidableEq ν] (β σrSq σcSq lam : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    breveZ μ β σrSq σcSq lam R C =
      (lam : ℂ) • (1 : Matrix (μ × ν) (μ × ν) ℂ) - checkZ μ β σrSq σcSq R C := by
  rfl

/-- `breveZ` is Hermitian for all real parameters. -/
theorem breveZ_isHermitian (μ : Type*) [DecidableEq μ] {κ ν : Type*} [Fintype κ] [Fintype ν]
    [DecidableEq ν] (β σrSq σcSq lam : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) :
    (breveZ μ β σrSq σcSq lam R C).IsHermitian := by
  rw [breveZ_def]
  exact diagonalLoad_isHermitian lam (checkZ_isHermitian μ β σrSq σcSq R C)

/-- `breveZ` is positive semidefinite whenever `λ_m ≥ λ_max(\check{Z})`. -/
theorem breveZ_posSemidef_of_maxEigenvalue_le (μ : Type*) [Fintype μ] [DecidableEq μ]
    [Nonempty μ] {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν] [Nonempty ν]
    {β σrSq σcSq lam : ℝ} (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (hlam : (checkZ_isHermitian μ β σrSq σcSq R C).maxEigenvalue ≤ lam) :
    (breveZ μ β σrSq σcSq lam R C).PosSemidef := by
  rw [breveZ_def]
  exact diagonalLoad_posSemidef_of_maxEigenvalue_le
    (checkZ_isHermitian μ β σrSq σcSq R C) hlam

/-- Complex identity `p̃ᴴ \breve{Z} p̃ = λ_m ‖P‖_F^2 - SNR_T`. -/
theorem breveZ_quadForm_complex {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lam : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (P : Matrix ν μ ℂ) :
    star P.vec ⬝ᵥ (breveZ μ β σrSq σcSq lam R C *ᵥ P.vec) =
      ((lam * ‖P‖ ^ 2 - snrTotal β (snrRadar σrSq R P) (snrComm σcSq C P) : ℝ) : ℂ) := by
  rw [breveZ_def, diagonalLoad_quadForm_complex, ← frobenius_norm_sq_eq_dotProduct_vec,
    ← snrTotal_eq_checkZ_quadForm_complex]
  push_cast
  rfl

/-- Real identity `Re(p̃ᴴ \breve{Z} p̃) = λ_m ‖P‖_F^2 - SNR_T`. -/
theorem breveZ_quadForm_eq {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lam : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (P : Matrix ν μ ℂ) :
    (star P.vec ⬝ᵥ (breveZ μ β σrSq σcSq lam R C *ᵥ P.vec)).re =
      lam * ‖P‖ ^ 2 - snrTotal β (snrRadar σrSq R P) (snrComm σcSq C P) := by
  rw [breveZ_quadForm_complex, Complex.ofReal_re]

/-- Equivalence of minimizing `\tilde{p}ᴴ \breve{Z} \tilde{p} + γ ‖P Pᴴ - R_D‖_F^2` and
maximizing `SNR_T - γ ‖P Pᴴ - R_D‖_F^2` on fixed transmit-power spheres `‖P‖_F^2 = P_T`
(`ICASSP_2023.tex:302-310`). -/
theorem p3_argmin_breveZ_iff_argmax_snrTotal {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lam γ PT : ℝ)
    (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) {P₁ P₂ : Matrix ν μ ℂ}
    (hP₁ : ‖P₁‖ ^ 2 = PT) (hP₂ : ‖P₂‖ ^ 2 = PT) :
    (star P₁.vec ⬝ᵥ (breveZ μ β σrSq σcSq lam R C *ᵥ P₁.vec)).re + γ * ‖P₁ * P₁ᴴ - RD‖ ^ 2 ≤
      (star P₂.vec ⬝ᵥ (breveZ μ β σrSq σcSq lam R C *ᵥ P₂.vec)).re + γ * ‖P₂ * P₂ᴴ - RD‖ ^ 2 ↔
    snrTotal β (snrRadar σrSq R P₂) (snrComm σcSq C P₂) - γ * ‖P₂ * P₂ᴴ - RD‖ ^ 2 ≤
      snrTotal β (snrRadar σrSq R P₁) (snrComm σcSq C P₁) - γ * ‖P₁ * P₁ᴴ - RD‖ ^ 2 := by
  rw [breveZ_quadForm_eq, breveZ_quadForm_eq, hP₁, hP₂]
  constructor <;> intro h <;> linarith

end BreveZSection

/-! ### 4. Penalty Quartic Reformulation `\mathcal{P}_3^{(1)}` and `\mathcal{P}_3^{(2)}` -/

section QuarticPrecoder

open scoped Matrix.Norms.Frobenius

/-- Exact expansion of the Frobenius covariance-matching penalty (`ICASSP_2023.tex:312-313`,
repaired with matrix Kronecker product `I_K ⊗ (P Pᴴ)` and trace scalar `‖R_D‖_F^2`):
`‖P Pᴴ - R_D‖_F^2 = Re(p̃ᴴ (I_K ⊗ P Pᴴ) p̃) - 2 Re(p̃ᴴ (I_K ⊗ R_D) p̃) + ‖R_D‖_F^2`. -/
theorem frobenius_penalty_eq {ν μ : Type*} [Fintype ν] [Fintype μ] [DecidableEq μ]
    (P : Matrix ν μ ℂ) (RD : Matrix ν ν ℂ) :
    ‖P * Pᴴ - RD‖ ^ 2 =
      (star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ (P * Pᴴ)) *ᵥ P.vec)).re -
        2 * (star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ RD) *ᵥ P.vec)).re + ‖RD‖ ^ 2 := by
  have htr : (((P * Pᴴ - RD) * (P * Pᴴ - RD)ᴴ).trace : ℂ) =
      star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ (P * Pᴴ)) *ᵥ P.vec) -
        star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ RDᴴ) *ᵥ P.vec) -
        star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ RD) *ᵥ P.vec) +
        ((RD * RDᴴ).trace : ℂ) := by
    have hexp : (P * Pᴴ - RD) * (P * Pᴴ - RD)ᴴ =
        (P * Pᴴ) * (P * Pᴴ) - (P * Pᴴ) * RDᴴ - RD * (P * Pᴴ) + RD * RDᴴ := by
      have hPP : (P * Pᴴ)ᴴ = P * Pᴴ := (Matrix.isHermitian_mul_conjTranspose_self P).eq
      rw [Matrix.conjTranspose_sub, hPP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      ← trace_mul_conjTranspose_mul_eq_kronecker_quad P (P * Pᴴ),
      ← trace_mul_conjTranspose_mul_eq_kronecker_quad P RDᴴ,
      ← trace_mul_conjTranspose_mul_eq_kronecker_quad P RD,
      Matrix.trace_mul_comm RD (P * Pᴴ)]
  have hLHS : ((‖P * Pᴴ - RD‖ ^ 2 : ℝ) : ℂ) =
      ((P * Pᴴ - RD) * (P * Pᴴ - RD)ᴴ).trace := by
    rw [Matrix.trace_mul_comm (P * Pᴴ - RD) (P * Pᴴ - RD)ᴴ,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    simp
  have hRD : ((‖RD‖ ^ 2 : ℝ) : ℂ) = (RD * RDᴴ).trace := by
    rw [Matrix.trace_mul_comm RD RDᴴ, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      inner_self_eq_norm_sq_to_K]
    simp
  have hconj : (star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ RDᴴ) *ᵥ P.vec)).re =
      (star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ RD) *ᵥ P.vec)).re := by
    rw [← trace_mul_conjTranspose_mul_eq_kronecker_quad,
      ← trace_mul_conjTranspose_mul_eq_kronecker_quad]
    have hstar : star (P * Pᴴ * RD).trace = (P * Pᴴ * RDᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm RDᴴ (P * Pᴴ)]
    rw [← hstar, Complex.star_def, Complex.conj_re]
  have hre := congrArg Complex.re (hLHS.trans htr)
  rw [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.sub_re,
    ← hRD, Complex.ofReal_re, hconj] at hre
  linarith

private lemma isHermitian_im_dotProduct_mulVec_self {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have hst : star (star x ⬝ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ x := by
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
  have hsym : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    rw [hst, Matrix.star_mulVec, hA.eq, ← Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp hsym

/-- When `R_D` is Hermitian, the middle cross-term `p̃ᴴ (I_K ⊗ R_D) p̃` has zero imaginary part
and `‖P Pᴴ - R_D‖_F^2` matches the paper's un-real-parted expression (with `I_K ⊗ (P Pᴴ)` and
`‖R_D‖_F^2`). -/
theorem frobenius_penalty_eq_of_isHermitian {ν μ : Type*} [Fintype ν] [Fintype μ]
    [DecidableEq μ] (P : Matrix ν μ ℂ) {RD : Matrix ν ν ℂ} (hRD : RD.IsHermitian) :
    ((‖P * Pᴴ - RD‖ ^ 2 : ℝ) : ℂ) =
      star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ (P * Pᴴ)) *ᵥ P.vec) -
        2 * (star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ RD) *ᵥ P.vec)) +
        ((‖RD‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ (P * Pᴴ)) *ᵥ P.vec)).im = 0 := by
    have hH : ((1 : Matrix μ μ ℂ) ⊗ₖ (P * Pᴴ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
        (Matrix.isHermitian_one : (1 : Matrix μ μ ℂ).IsHermitian).eq,
        (Matrix.isHermitian_mul_conjTranspose_self P).eq]
    exact isHermitian_im_dotProduct_mulVec_self hH P.vec
  have h2 : (star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ RD) *ᵥ P.vec)).im = 0 := by
    have hH : ((1 : Matrix μ μ ℂ) ⊗ₖ RD).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
        (Matrix.isHermitian_one : (1 : Matrix μ μ ℂ).IsHermitian).eq, hRD.eq]
    exact isHermitian_im_dotProduct_mulVec_self hH P.vec
  apply Complex.ext
  · simp [h2, frobenius_penalty_eq]
  · simp only [Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, h1, h2, mul_zero, zero_mul, sub_zero, add_zero]

/-- Repaired quartic precoder kernel `\breve{Ω}(\tilde{p})` (`\eqref{St6}`):
`\breve{Z} + γ (I_K ⊗ (P Pᴴ)) - 2 γ (I_K ⊗ R_D)` (removing the spurious `\vec` of
`ICASSP_2023.tex:312,322`). -/
def breveOmega {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lam γ : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (RD : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) : Matrix (μ × ν) (μ × ν) ℂ :=
  breveZ μ β σrSq σcSq lam R C +
    (γ : ℂ) • ((1 : Matrix μ μ ℂ) ⊗ₖ (P * Pᴴ)) -
    ((2 * γ : ℝ) : ℂ) • ((1 : Matrix μ μ ℂ) ⊗ₖ RD)

theorem breveOmega_def {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lam γ : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (RD : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) :
    breveOmega β σrSq σcSq lam γ R C RD P =
      breveZ μ β σrSq σcSq lam R C +
        (γ : ℂ) • ((1 : Matrix μ μ ℂ) ⊗ₖ (P * Pᴴ)) -
        ((2 * γ : ℝ) : ℂ) • ((1 : Matrix μ μ ℂ) ⊗ₖ RD) := by
  rfl

/-- `breveOmega` is Hermitian whenever `R_D` is Hermitian. -/
theorem breveOmega_isHermitian {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lam γ : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) {RD : Matrix ν ν ℂ} (hRD : RD.IsHermitian) (P : Matrix ν μ ℂ) :
    (breveOmega β σrSq σcSq lam γ R C RD P).IsHermitian := by
  rw [breveOmega_def]
  have hPP : ((γ : ℂ) • ((1 : Matrix μ μ ℂ) ⊗ₖ (P * Pᴴ))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
      (Matrix.isHermitian_one : (1 : Matrix μ μ ℂ).IsHermitian).eq,
      (Matrix.isHermitian_mul_conjTranspose_self P).eq, Complex.star_def, Complex.conj_ofReal]
  have hRD' : (((2 * γ : ℝ) : ℂ) • ((1 : Matrix μ μ ℂ) ⊗ₖ RD)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
      (Matrix.isHermitian_one : (1 : Matrix μ μ ℂ).IsHermitian).eq, hRD.eq,
      Complex.star_def, Complex.conj_ofReal]
  exact ((breveZ_isHermitian μ β σrSq σcSq lam R C).add hPP).sub hRD'

/-- **Precoder quartic reformulation (`\mathcal{P}_3^{(1)}`, `\eqref{St6}`)**:
`Re(p̃ᴴ \breve{Z} p̃) + γ ‖P Pᴴ - R_D‖_F^2 = Re(p̃ᴴ \breve{Ω}(\tilde{p}) p̃) + γ ‖R_D‖_F^2`. -/
theorem p3_regObjective_eq_breveOmega_quadForm {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lam γ : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) :
    (star P.vec ⬝ᵥ (breveZ μ β σrSq σcSq lam R C *ᵥ P.vec)).re + γ * ‖P * Pᴴ - RD‖ ^ 2 =
      (star P.vec ⬝ᵥ (breveOmega β σrSq σcSq lam γ R C RD P *ᵥ P.vec)).re + γ * ‖RD‖ ^ 2 := by
  have hq : star P.vec ⬝ᵥ (breveOmega β σrSq σcSq lam γ R C RD P *ᵥ P.vec) =
      star P.vec ⬝ᵥ (breveZ μ β σrSq σcSq lam R C *ᵥ P.vec) +
        (γ : ℂ) * (star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ (P * Pᴴ)) *ᵥ P.vec)) -
        ((2 * γ : ℝ) : ℂ) * (star P.vec ⬝ᵥ (((1 : Matrix μ μ ℂ) ⊗ₖ RD) *ᵥ P.vec)) := by
    rw [breveOmega_def, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  have hre := congrArg Complex.re hq
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [frobenius_penalty_eq P RD, hre]
  ring

/-- Diagonally loaded quartic precoder kernel `\hat{Ω}(\tilde{p}) = λ_M I - \breve{Ω}(\tilde{p})`
(`\eqref{St7}`). -/
def hatOmega {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lamM lam γ : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (RD : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) : Matrix (μ × ν) (μ × ν) ℂ :=
  (lamM : ℂ) • (1 : Matrix (μ × ν) (μ × ν) ℂ) - breveOmega β σrSq σcSq lam γ R C RD P

theorem hatOmega_def {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ] [DecidableEq μ]
    [DecidableEq ν] (β σrSq σcSq lamM lam γ : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ)
    (RD : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) :
    hatOmega β σrSq σcSq lamM lam γ R C RD P =
      (lamM : ℂ) • (1 : Matrix (μ × ν) (μ × ν) ℂ) -
        breveOmega β σrSq σcSq lam γ R C RD P := by
  rfl

/-- `hatOmega` is Hermitian whenever `R_D` is Hermitian. -/
theorem hatOmega_isHermitian {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lamM lam γ : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) {RD : Matrix ν ν ℂ} (hRD : RD.IsHermitian) (P : Matrix ν μ ℂ) :
    (hatOmega β σrSq σcSq lamM lam γ R C RD P).IsHermitian := by
  rw [hatOmega_def]
  exact diagonalLoad_isHermitian lamM (breveOmega_isHermitian β σrSq σcSq lam γ R C hRD P)

/-- At `λ_M ≥ λ_max(\breve{Ω})`, `hatOmega` is positive semidefinite (correcting the strict
positive-definiteness claim at equality in `ICASSP_2023.tex:323`). -/
theorem hatOmega_posSemidef_of_maxEigenvalue_le {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] [DecidableEq ν] [Nonempty μ] [Nonempty ν]
    (β σrSq σcSq lamM lam γ : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) {RD : Matrix ν ν ℂ}
    (hRD : RD.IsHermitian) (P : Matrix ν μ ℂ)
    (hlamM : (breveOmega_isHermitian β σrSq σcSq lam γ R C hRD P).maxEigenvalue ≤ lamM) :
    (hatOmega β σrSq σcSq lamM lam γ R C RD P).PosSemidef := by
  rw [hatOmega_def]
  exact diagonalLoad_posSemidef_of_maxEigenvalue_le
    (breveOmega_isHermitian β σrSq σcSq lam γ R C hRD P) hlamM

/-- When `λ_M > λ_max(\breve{Ω})`, `hatOmega` is strictly positive definite. -/
theorem hatOmega_posDef_of_maxEigenvalue_lt {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] [DecidableEq ν] [Nonempty μ] [Nonempty ν]
    (β σrSq σcSq lamM lam γ : ℝ) (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) {RD : Matrix ν ν ℂ}
    (hRD : RD.IsHermitian) (P : Matrix ν μ ℂ)
    (hlamM : (breveOmega_isHermitian β σrSq σcSq lam γ R C hRD P).maxEigenvalue < lamM) :
    (hatOmega β σrSq σcSq lamM lam γ R C RD P).PosDef := by
  rw [hatOmega_def]
  exact diagonalLoad_posDef_of_maxEigenvalue_lt
    (breveOmega_isHermitian β σrSq σcSq lam γ R C hRD P) hlamM

/-- Identity `Re(p̃ᴴ \hat{Ω}(\tilde{p}) p̃) = λ_M ‖P‖_F^2 - Re(p̃ᴴ \breve{Ω}(\tilde{p}) p̃)`
(`ICASSP_2023.tex:332`, with `P_T = ‖P‖_F^2` in place of `P_0`). -/
theorem hatOmega_quadForm_eq {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
    [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lamM lam γ : ℝ) (R : Matrix ν ν ℂ)
    (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) (P : Matrix ν μ ℂ) :
    (star P.vec ⬝ᵥ (hatOmega β σrSq σcSq lamM lam γ R C RD P *ᵥ P.vec)).re =
      lamM * ‖P‖ ^ 2 -
        (star P.vec ⬝ᵥ (breveOmega β σrSq σcSq lam γ R C RD P *ᵥ P.vec)).re := by
  rw [hatOmega_def, diagonalLoad_quadForm, ← frobenius_norm_sq_eq_euclidNormSq_vec]

/-- Equivalence between maximizing `\tilde{p}ᴴ \hat{Ω}(\tilde{p}) \tilde{p}` (`\mathcal{P}_3^{(2)}`)
and minimizing `\tilde{p}ᴴ \breve{Ω}(\tilde{p}) \tilde{p}` (`\mathcal{P}_3^{(1)}`) for a fixed
loading level `λ_M` on the transmit-power sphere `‖P‖_F^2 = P_T`. -/
theorem p3_hatOmega_argmax_iff_argmin_breveOmega {κ ν μ : Type*} [Fintype κ] [Fintype ν]
    [Fintype μ] [DecidableEq μ] [DecidableEq ν] (β σrSq σcSq lamM lam γ PT : ℝ)
    (R : Matrix ν ν ℂ) (C : Matrix κ ν ℂ) (RD : Matrix ν ν ℂ) {P₁ P₂ : Matrix ν μ ℂ}
    (hP₁ : ‖P₁‖ ^ 2 = PT) (hP₂ : ‖P₂‖ ^ 2 = PT) :
    (star P₂.vec ⬝ᵥ (hatOmega β σrSq σcSq lamM lam γ R C RD P₂ *ᵥ P₂.vec)).re ≤
      (star P₁.vec ⬝ᵥ (hatOmega β σrSq σcSq lamM lam γ R C RD P₁ *ᵥ P₁.vec)).re ↔
    (star P₁.vec ⬝ᵥ (breveOmega β σrSq σcSq lam γ R C RD P₁ *ᵥ P₁.vec)).re ≤
      (star P₂.vec ⬝ᵥ (breveOmega β σrSq σcSq lam γ R C RD P₂ *ᵥ P₂.vec)).re := by
  rw [hatOmega_quadForm_eq, hatOmega_quadForm_eq, hP₁, hP₂]
  constructor <;> intro h <;> linarith

end QuarticPrecoder

end Papers.arxiv_2303_05701
