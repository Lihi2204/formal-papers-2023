module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Xie, Hengtao He, Shenghui Song, Yonina
   C. Eldar, "Model-Driven Sensing-Node Selection and Power Allocation for Tracking Maneuvering
   Targets in Perceptive Mobile Networks", arXiv:2307.04977 (v2),
   https://arxiv.org/abs/2307.04977. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.Optimization.BoxProjection.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.LogDet
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order

/-!
# System Model, PCRLB, and Problem Formulation (`arXiv:2307.04977v2`, Section II)

Formalizes the near-constant-velocity (NCV) target motion model, radar/ISAC sensing signal and
measurement model, Posterior Cramér–Rao Lower Bound (PCRLB) Fisher information matrices, and the
joint sensing-node selection and power-allocation problem from Section II of
Lei Xie, Hengtao He, Shenghui Song, and Yonina C. Eldar, *Model-Driven Sensing-Node Selection
and Power Allocation for Tracking Maneuvering Targets in Perceptive Mobile Networks*,
`arXiv:2307.04977v2`.

All results are proved under standard Lean axioms.

## Main declarations

- `ncvTransitionBlock`, `ncvTransitionMatrix`, `ncvProcessCovBlock`, `ncvProcessCov`: the
  Kronecker-structured NCV state transition matrix `G` and process noise covariance `Q`, together
  with unit-determinant/inverse identities and positive-definiteness for `q_s > 0`, `ΔT > 0`.
- `aoaMeas`, `delayMeas`, `dopplerMeas`, `basebandEcho`, `measCov`, `measCovNormalized`,
  `unitMeasInfo`: sensing measurements, SNR-scaled covariance, and local Fisher information.
- `priorFIM`, `dataFIM`, `totalFIM`, `pcrlbMatrix`: recursive prior/data/total FIM and PCRLB
  matrix `C_q = J_q⁻¹`, with positive-definiteness and
  multivariate Cramér–Rao Loewner comparison `pcrlb_cramerRao_loewner`.
- `snBinarySet`, `snSimplexSet`, `snSimplexSet_eq_preimage_boxSimplexSet`, `powerSimplexSet`,
  `problem0Obj`: feasible sets (bridging `BoxProjection.{boxSimplexSet, uniformBoxSimplexSet}`) and
  log-det objective for `\label{Problem0}`, partial convexities in `u` and `p`, and joint
  non-convexity counterexample `not_convexOn_joint_pu_neg_log_det_totalFIM`.

## Source correspondence

Compiled `main.tex` (`arXiv:2307.04977v2`):
- Section II-A (`main.tex:267-299`): NCV motion transition `G`, state update, covariance `Q`.
- Section II-B (`main.tex:314-380`): AOA/delay/Doppler measurements, baseband echo `\label{yqnt}`,
  and measurement covariance `\label{meacov}`.
- Section II-C (`main.tex:445-515`): FIM `\label{FIMdef}`, prior/data/PCRLB matrices, Loewner
  bound.
- Section II-D (`main.tex:523-599`): joint optimization `\label{Problem0}`, partial convexities,
  and joint non-convexity note.

## Formalization Notes

- `main.tex:599` asserts informally that the logarithmic transformation renders `\label{Problem0}`
  convex; beyond the discrete constraint `U ∈ {0, 1}^{N × Q}`, the objective `log det C_q(p, u)`
  is convex in `u` for fixed `p ≥ 0` (`convexOn_u_log_det_pcrlbMatrix`) and convex in `p` for
  fixed `u ≥ 0` (`convexOn_p_log_det_pcrlbMatrix`), but not jointly convex in `(p, u)`
  (`not_convexOn_joint_pu_neg_log_det_totalFIM`).
-/

public section

namespace Papers.arxiv_2307_04977

open scoped BigOperators InnerProductSpace Kronecker Matrix

/-! ### Target Motion Model (`main.tex:267-299`) -/

section TargetMotionModel

/-- Single-axis 2×2 near-constant-velocity (NCV) state transition block
`[[1, ΔT], [0, 1]]`. -/
def ncvTransitionBlock (ΔT : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else ΔT) else (if j = 0 then 0 else 1)

lemma ncvTransitionBlock_def (ΔT : ℝ) :
    ncvTransitionBlock ΔT = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else ΔT) else (if j = 0 then 0 else 1) := by
  rw [ncvTransitionBlock]

@[simp]
lemma ncvTransitionBlock_apply (ΔT : ℝ) (i j : Fin 2) :
    ncvTransitionBlock ΔT i j =
      if i = 0 then (if j = 0 then 1 else ΔT) else (if j = 0 then 0 else 1) := by
  rw [ncvTransitionBlock_def, Matrix.of_apply]

/-- Full 4×4 NCV state transition matrix `G = I₂ ⊗ [[1, ΔT], [0, 1]]` (`main.tex:272`). -/
def ncvTransitionMatrix (ΔT : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ncvTransitionBlock ΔT

lemma ncvTransitionMatrix_def (ΔT : ℝ) :
    ncvTransitionMatrix ΔT = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ncvTransitionBlock ΔT := by
  rw [ncvTransitionMatrix]

@[simp]
lemma ncvTransitionMatrix_apply (ΔT : ℝ) (i j : Fin 2 × Fin 2) :
    ncvTransitionMatrix ΔT i j =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i.1 j.1 * ncvTransitionBlock ΔT i.2 j.2 := by
  rw [ncvTransitionMatrix_def, Matrix.kronecker_apply]

/-- NCV target motion state update `x^{(k)} = G x^{(k-1)} + z^{(k-1)}` (`main.tex:280`). -/
def ncvStateUpdate (ΔT : ℝ) (x z : Fin 2 × Fin 2 → ℝ) : Fin 2 × Fin 2 → ℝ :=
  ncvTransitionMatrix ΔT *ᵥ x + z

lemma ncvStateUpdate_def (ΔT : ℝ) (x z : Fin 2 × Fin 2 → ℝ) :
    ncvStateUpdate ΔT x z = ncvTransitionMatrix ΔT *ᵥ x + z := by
  rw [ncvStateUpdate]

/-- Product formula for NCV transition blocks: `B(ΔT₁) * B(ΔT₂) = B(ΔT₁ + ΔT₂)`. -/
theorem ncvTransitionBlock_mul (ΔT₁ ΔT₂ : ℝ) :
    ncvTransitionBlock ΔT₁ * ncvTransitionBlock ΔT₂ = ncvTransitionBlock (ΔT₁ + ΔT₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ncvTransitionBlock_apply]
  ring

/-- Inverse of the NCV transition block is `ncvTransitionBlock (-ΔT)`. -/
theorem ncvTransitionBlock_mul_neg (ΔT : ℝ) :
    ncvTransitionBlock ΔT * ncvTransitionBlock (-ΔT) = 1 := by
  rw [ncvTransitionBlock_mul, add_neg_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ncvTransitionBlock_apply]

/-- Left-inverse of the NCV transition block is `ncvTransitionBlock (-ΔT)`. -/
theorem ncvTransitionBlock_neg_mul (ΔT : ℝ) :
    ncvTransitionBlock (-ΔT) * ncvTransitionBlock ΔT = 1 := by
  simpa only [neg_neg] using ncvTransitionBlock_mul_neg (-ΔT)

/-- The 2×2 NCV transition block has determinant `1`. -/
theorem ncvTransitionBlock_det (ΔT : ℝ) : (ncvTransitionBlock ΔT).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [ncvTransitionBlock_apply]

/-- Product formula for the 4×4 Kronecker NCV transition matrix. -/
theorem ncvTransitionMatrix_mul_neg (ΔT : ℝ) :
    ncvTransitionMatrix ΔT * ncvTransitionMatrix (-ΔT) = 1 := by
  rw [ncvTransitionMatrix_def, ncvTransitionMatrix_def, ← Matrix.mul_kronecker_mul,
    one_mul, ncvTransitionBlock_mul_neg, Matrix.one_kronecker_one]

/-- The 4×4 NCV transition matrix `G` is invertible for every `ΔT : ℝ`. -/
theorem ncvTransitionMatrix_isUnit (ΔT : ℝ) : IsUnit (ncvTransitionMatrix ΔT) := by
  have hR : ncvTransitionMatrix ΔT * ncvTransitionMatrix (-ΔT) = 1 :=
    ncvTransitionMatrix_mul_neg ΔT
  have hL : ncvTransitionMatrix (-ΔT) * ncvTransitionMatrix ΔT = 1 := by
    simpa only [neg_neg] using ncvTransitionMatrix_mul_neg (-ΔT)
  exact ⟨⟨ncvTransitionMatrix ΔT, ncvTransitionMatrix (-ΔT), hR, hL⟩, rfl⟩

/-- The 4×4 NCV transition matrix `G` has determinant `1`. -/
theorem ncvTransitionMatrix_det (ΔT : ℝ) : (ncvTransitionMatrix ΔT).det = 1 := by
  rw [ncvTransitionMatrix_def, Matrix.det_kronecker, Matrix.det_one, ncvTransitionBlock_det]
  norm_num

/-- Single-axis 2×2 process noise covariance block
`[[ΔT³ / 3, ΔT² / 2], [ΔT² / 2, ΔT]]`. -/
noncomputable def ncvProcessCovBlock (ΔT : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then ΔT ^ 3 / 3 else ΔT ^ 2 / 2)
    else (if j = 0 then ΔT ^ 2 / 2 else ΔT)

lemma ncvProcessCovBlock_def (ΔT : ℝ) :
    ncvProcessCovBlock ΔT = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then ΔT ^ 3 / 3 else ΔT ^ 2 / 2)
      else (if j = 0 then ΔT ^ 2 / 2 else ΔT) := by
  rw [ncvProcessCovBlock]

@[simp]
lemma ncvProcessCovBlock_apply (ΔT : ℝ) (i j : Fin 2) :
    ncvProcessCovBlock ΔT i j =
      if i = 0 then (if j = 0 then ΔT ^ 3 / 3 else ΔT ^ 2 / 2)
      else (if j = 0 then ΔT ^ 2 / 2 else ΔT) := by
  rw [ncvProcessCovBlock_def, Matrix.of_apply]

/-- Full 4×4 NCV process noise covariance `Q = (q_s I₂) ⊗ [[ΔT³/3, ΔT²/2], [ΔT²/2, ΔT]]`
(`main.tex:293`). -/
noncomputable def ncvProcessCov (qs ΔT : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (qs • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ ncvProcessCovBlock ΔT

lemma ncvProcessCov_def (qs ΔT : ℝ) :
    ncvProcessCov qs ΔT = (qs • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⊗ₖ ncvProcessCovBlock ΔT := by
  rw [ncvProcessCov]

@[simp]
lemma ncvProcessCov_apply (qs ΔT : ℝ) (i j : Fin 2 × Fin 2) :
    ncvProcessCov qs ΔT i j =
      (qs • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i.1 j.1 * ncvProcessCovBlock ΔT i.2 j.2 := by
  rw [ncvProcessCov_def, Matrix.kronecker_apply]

/-- Symmetry of the 2×2 NCV process noise covariance block. -/
theorem ncvProcessCovBlock_isSymm (ΔT : ℝ) : (ncvProcessCovBlock ΔT).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ncvProcessCovBlock_apply]

/-- Hermitian property of the 2×2 NCV process noise covariance block. -/
theorem ncvProcessCovBlock_isHermitian (ΔT : ℝ) : (ncvProcessCovBlock ΔT).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (ncvProcessCovBlock_isSymm ΔT)

/-- Symmetry and Hermitian property of the 4×4 NCV process noise covariance `Q`. -/
theorem ncvProcessCov_isHermitian (qs ΔT : ℝ) : (ncvProcessCov qs ΔT).IsHermitian := by
  rw [ncvProcessCov_def]
  have h1 : (qs • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  exact h1.kronecker (ncvProcessCovBlock_isHermitian ΔT)

/-- Trace and determinant of the 2×2 NCV process noise covariance block. -/
theorem ncvProcessCovBlock_trace_det (ΔT : ℝ) :
    (ncvProcessCovBlock ΔT).trace = ΔT ^ 3 / 3 + ΔT ∧
      (ncvProcessCovBlock ΔT).det = ΔT ^ 4 / 12 := by
  constructor
  · simp [Matrix.trace, Fin.sum_univ_two, ncvProcessCovBlock_apply]
  · rw [Matrix.det_fin_two]
    simp [ncvProcessCovBlock_apply]
    ring

/-- The 2×2 NCV process noise block is positive definite iff `0 < ΔT`. -/
theorem ncvProcessCovBlock_posDef_iff (ΔT : ℝ) :
    (ncvProcessCovBlock ΔT).PosDef ↔ 0 < ΔT := by
  have hH := ncvProcessCovBlock_isHermitian ΔT
  rw [hH.posDef_fin_two_iff_trace_pos_and_det_pos]
  rcases ncvProcessCovBlock_trace_det ΔT with ⟨htr, hdet⟩
  rw [htr, hdet]
  constructor
  · rintro ⟨h1, _⟩
    by_contra hle
    push Not at hle
    have hpow : ΔT ^ 3 ≤ 0 := by nlinarith [sq_nonneg ΔT]
    linarith
  · intro hpos
    refine ⟨by positivity, by positivity⟩

/-- Positive definiteness of the 4×4 NCV process noise covariance `Q` for `0 < q_s` and
`0 < ΔT`. -/
theorem ncvProcessCov_posDef {qs ΔT : ℝ} (hqs : 0 < qs) (hΔT : 0 < ΔT) :
    (ncvProcessCov qs ΔT).PosDef := by
  rw [ncvProcessCov_def]
  have h1 : (qs • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hqs
  exact h1.kronecker ((ncvProcessCovBlock_posDef_iff ΔT).mpr hΔT)

/-- Positive semidefiniteness of `Q` for `0 ≤ q_s` and `0 ≤ ΔT`. -/
theorem ncvProcessCov_posSemidef {qs ΔT : ℝ} (hqs : 0 ≤ qs) (hΔT : 0 ≤ ΔT) :
    (ncvProcessCov qs ΔT).PosSemidef := by
  rw [ncvProcessCov_def]
  have h1 : (qs • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hqs
  have hB : (ncvProcessCovBlock ΔT).PosSemidef := by
    rcases eq_or_lt_of_le hΔT with rfl | hpos
    · have hz : ncvProcessCovBlock 0 = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ncvProcessCovBlock_apply]
      rw [hz]; exact Matrix.PosSemidef.zero
    · exact ((ncvProcessCovBlock_posDef_iff ΔT).mpr hpos).posSemidef
  exact h1.kronecker hB

end TargetMotionModel

/-! ### Signal and Measurement Model (`main.tex:314-380, 481-500`) -/

section SignalAndMeasurementModel

/-- Angle of arrival (AOA) measurement `θ_{q,n}^{(k)}` (`main.tex:318`). -/
noncomputable def aoaMeas (e r rSN : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arccos (inner ℝ e (r - rSN) / ‖r - rSN‖)

lemma aoaMeas_def (e r rSN : EuclideanSpace ℝ (Fin 2)) :
    aoaMeas e r rSN = Real.arccos (inner ℝ e (r - rSN) / ‖r - rSN‖) := by
  rw [aoaMeas]

/-- Propagation time delay measurement `τ_{q,n}^{(k)}` (`main.tex:319`). -/
noncomputable def delayMeas (c : ℝ) (r rSN rBS : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖rSN - r‖ + ‖rBS - r‖) / c

lemma delayMeas_def (c : ℝ) (r rSN rBS : EuclideanSpace ℝ (Fin 2)) :
    delayMeas c r rSN rBS = (‖rSN - r‖ + ‖rBS - r‖) / c := by
  rw [delayMeas]

/-- Doppler frequency shift measurement `μ_{q,n}^{(k)}` (`main.tex:320`). -/
noncomputable def dopplerMeas (lam : ℝ) (v r rSN rBS : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ v (r - rSN) / (lam * ‖r - rSN‖) + inner ℝ v (r - rBS) / (lam * ‖r - rBS‖)

lemma dopplerMeas_def (lam : ℝ) (v r rSN rBS : EuclideanSpace ℝ (Fin 2)) :
    dopplerMeas lam v r rSN rBS =
      inner ℝ v (r - rSN) / (lam * ‖r - rSN‖) + inner ℝ v (r - rBS) / (lam * ‖r - rBS‖) := by
  rw [dopplerMeas]

/-- Complex baseband echo model `y_{q,n}^{(k)}(t)` (`main.tex:344-349`). -/
noncomputable def basebandEcho {m k : Type*} [Fintype k] (p : ℝ) (β : ℂ) (μ τ : ℝ)
    (b : m → ℂ) (a : k → ℂ) (s : ℝ → k → ℂ) (noise : ℝ → m → ℂ) (t : ℝ) (i : m) : ℂ :=
  ((Real.sqrt p : ℝ) : ℂ) * β * Complex.exp (Complex.I * (2 * Real.pi * μ * t : ℝ)) *
    b i * (∑ j : k, star (a j) * s (t - τ) j) + noise t i

lemma basebandEcho_def {m k : Type*} [Fintype k] (p : ℝ) (β : ℂ) (μ τ : ℝ)
    (b : m → ℂ) (a : k → ℂ) (s : ℝ → k → ℂ) (noise : ℝ → m → ℂ) (t : ℝ) (i : m) :
    basebandEcho p β μ τ b a s noise t i =
      ((Real.sqrt p : ℝ) : ℂ) * β * Complex.exp (Complex.I * (2 * Real.pi * μ * t : ℝ)) *
        b i * (∑ j : k, star (a j) * s (t - τ) j) + noise t i := by
  rw [basebandEcho]

/-- Diagonal measurement error covariance matrix `Σ_{q,n}^{(k)} = diag(σ_θ², σ_τ², σ_μ²)`
(`main.tex:377`). -/
def measCov (σθSq στSq σμSq : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then σθSq else if i = 1 then στSq else σμSq

lemma measCov_def (σθSq στSq σμSq : ℝ) :
    measCov σθSq στSq σμSq =
      Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then σθSq else if i = 1 then στSq else σμSq := by
  rw [measCov]

/-- Positive definiteness of `measCov` when all three CRLB variances are strictly positive. -/
theorem measCov_posDef {σθSq στSq σμSq : ℝ} (hθ : 0 < σθSq) (hτ : 0 < στSq) (hμ : 0 < σμSq) :
    (measCov σθSq στSq σμSq).PosDef := by
  rw [measCov_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> assumption

/-- Power-scaled measurement covariance `Σ = p⁻¹ Σ̄` (`main.tex:485`). -/
noncomputable def measCovNormalized (p : ℝ) (sigmaBar : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  p⁻¹ • sigmaBar

lemma measCovNormalized_def (p : ℝ) (sigmaBar : Matrix (Fin 3) (Fin 3) ℝ) :
    measCovNormalized p sigmaBar = p⁻¹ • sigmaBar := by
  rw [measCovNormalized]

/-- Inverse covariance relation `(p⁻¹ Σ̄)⁻¹ = p Σ̄⁻¹` for `p ≠ 0` and invertible `Σ̄`. -/
theorem measCovNormalized_inv {p : ℝ} (hp : p ≠ 0) {sigmaBar : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : sigmaBar.det ≠ 0) :
    (measCovNormalized p sigmaBar)⁻¹ = p • sigmaBar⁻¹ := by
  rw [measCovNormalized_def]
  have hunit : IsUnit sigmaBar.det := isUnit_iff_ne_zero.mpr hdet
  refine Matrix.inv_eq_right_inv ?_
  calc (p⁻¹ • sigmaBar) * (p • sigmaBar⁻¹)
      = (p⁻¹ * p) • (sigmaBar * sigmaBar⁻¹) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          rw [inv_mul_cancel₀ hp, Matrix.mul_nonsing_inv sigmaBar hunit]
    _ = 1 := one_smul _ _

/-- Unit-power measurement Fisher information matrix `M̄_{q,n} = Hᵀ Σ̄⁻¹ H`
(`main.tex:499`). -/
noncomputable def unitMeasInfo {d : Type*}
    (H : Matrix (Fin 3) d ℝ) (sigmaBar : Matrix (Fin 3) (Fin 3) ℝ) : Matrix d d ℝ :=
  Hᵀ * sigmaBar⁻¹ * H

lemma unitMeasInfo_def {d : Type*}
    (H : Matrix (Fin 3) d ℝ) (sigmaBar : Matrix (Fin 3) (Fin 3) ℝ) :
    unitMeasInfo H sigmaBar = Hᵀ * sigmaBar⁻¹ * H := by
  rw [unitMeasInfo]

/-- Every unit-power measurement information matrix `Hᵀ Σ̄⁻¹ H` is positive semidefinite when
`Σ̄` is positive definite. -/
theorem unitMeasInfo_posSemidef {d : Type*} [Finite d]
    (H : Matrix (Fin 3) d ℝ) {sigmaBar : Matrix (Fin 3) (Fin 3) ℝ} (hS : sigmaBar.PosDef) :
    (unitMeasInfo H sigmaBar).PosSemidef := by
  let _ := Fintype.ofFinite d
  rw [unitMeasInfo_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.inv.posSemidef.conjTranspose_mul_mul_same H

end SignalAndMeasurementModel

/-! ### Posterior FIM, PCRLB Matrix, and Cramér–Rao Loewner Bound (`main.tex:445-599`) -/

section PosteriorFIMAndPCRLB

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Recursive prior Fisher information matrix `J_P = (Q + G J_{prev}⁻¹ Gᵀ)⁻¹`
(`main.tex:454`). -/
noncomputable def priorFIM (Q G Jprev : Matrix d d ℝ) : Matrix d d ℝ :=
  (Q + G * Jprev⁻¹ * Gᵀ)⁻¹

lemma priorFIM_def (Q G Jprev : Matrix d d ℝ) :
    priorFIM Q G Jprev = (Q + G * Jprev⁻¹ * Gᵀ)⁻¹ := by
  rw [priorFIM]

/-- `priorFIM` is positive definite whenever `Q` and `Jprev` are positive definite. -/
theorem priorFIM_posDef {Q G Jprev : Matrix d d ℝ} (hQ : Q.PosDef) (hJ : Jprev.PosDef) :
    (priorFIM Q G Jprev).PosDef := by
  rw [priorFIM_def]
  have hG : (G * Jprev⁻¹ * Gᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hJ.inv.posSemidef.mul_mul_conjTranspose_same G
  exact (hQ.add_posSemidef hG).inv

/-- `priorFIM` is also positive definite when `Q` is positive semidefinite, `Jprev` is positive
definite, and `G` is invertible (as holds for `ncvTransitionMatrix ΔT`). -/
theorem priorFIM_posDef_of_isUnit {Q G Jprev : Matrix d d ℝ}
    (hQ : Q.PosSemidef) (hG : IsUnit G) (hJ : Jprev.PosDef) :
    (priorFIM Q G Jprev).PosDef := by
  rw [priorFIM_def]
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hGpd : (G * Jprev⁻¹ * Gᵀ).PosDef := by
    have hvecMul : Function.Injective (fun v : d → ℝ ↦ v ᵥ* G) := by
      intro v₁ v₂ h
      have h' := congrArg (fun w ↦ w ᵥ* G⁻¹) h
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv G hdet, Matrix.vecMul_one] using h'
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hJ.inv.mul_mul_conjTranspose_same hvecMul
  rw [add_comm]
  exact (hGpd.add_posSemidef hQ).inv

omit [Fintype d] [DecidableEq d] in
/-- Data Fisher information matrix `J_Z(p, u) = p ∑_n u_n M̄_n` (`main.tex:459, 488-490`). -/
def dataFIM {N : ℕ} (p : ℝ) (u : Fin N → ℝ) (Mbar : Fin N → Matrix d d ℝ) : Matrix d d ℝ :=
  p • ∑ n : Fin N, u n • Mbar n

omit [Fintype d] [DecidableEq d] in
lemma dataFIM_def {N : ℕ} (p : ℝ) (u : Fin N → ℝ) (Mbar : Fin N → Matrix d d ℝ) :
    dataFIM p u Mbar = p • ∑ n : Fin N, u n • Mbar n := by
  rw [dataFIM]

omit [Fintype d] [DecidableEq d] in
/-- Data FIM is positive semidefinite whenever `p ≥ 0`, `u ≥ 0`, and each `M̄_n ⪰ 0`. -/
theorem dataFIM_posSemidef {N : ℕ} {p : ℝ} (hp : 0 ≤ p) {u : Fin N → ℝ}
    (hu : ∀ n, 0 ≤ u n) {Mbar : Fin N → Matrix d d ℝ} (hM : ∀ n, (Mbar n).PosSemidef) :
    (dataFIM p u Mbar).PosSemidef := by
  rw [dataFIM_def]
  refine Matrix.PosSemidef.smul ?_ hp
  refine Finset.sum_induction (fun x ↦ u x • Mbar x) (fun A : Matrix d d ℝ ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ Matrix.PosSemidef.add hA hB) Matrix.PosSemidef.zero
    (fun n _ ↦ (hM n).smul (hu n))

omit [Fintype d] [DecidableEq d] in
/-- Total Fisher information matrix `J_q(p, u) = J_P + J_Z(p, u)` (`main.tex:450`). -/
def totalFIM {N : ℕ} (JP : Matrix d d ℝ) (p : ℝ) (u : Fin N → ℝ)
    (Mbar : Fin N → Matrix d d ℝ) : Matrix d d ℝ :=
  JP + dataFIM p u Mbar

omit [Fintype d] [DecidableEq d] in
lemma totalFIM_def {N : ℕ} (JP : Matrix d d ℝ) (p : ℝ) (u : Fin N → ℝ)
    (Mbar : Fin N → Matrix d d ℝ) :
    totalFIM JP p u Mbar = JP + dataFIM p u Mbar := by
  rw [totalFIM]

omit [Fintype d] [DecidableEq d] in
/-- Total FIM is positive definite when `JP ≻ 0`, `p ≥ 0`, `u ≥ 0`, and `M̄_n ⪰ 0`. -/
theorem totalFIM_posDef {N : ℕ} {JP : Matrix d d ℝ} (hJP : JP.PosDef) {p : ℝ} (hp : 0 ≤ p)
    {u : Fin N → ℝ} (hu : ∀ n, 0 ≤ u n) {Mbar : Fin N → Matrix d d ℝ}
    (hM : ∀ n, (Mbar n).PosSemidef) :
    (totalFIM JP p u Mbar).PosDef :=
  hJP.add_posSemidef (dataFIM_posSemidef hp hu hM)

/-- PCRLB matrix `C_q(p, u) = (J_q(p, u))⁻¹` (`main.tex:504`). -/
noncomputable def pcrlbMatrix {N : ℕ} (JP : Matrix d d ℝ) (p : ℝ) (u : Fin N → ℝ)
    (Mbar : Fin N → Matrix d d ℝ) : Matrix d d ℝ :=
  (totalFIM JP p u Mbar)⁻¹

lemma pcrlbMatrix_def {N : ℕ} (JP : Matrix d d ℝ) (p : ℝ) (u : Fin N → ℝ)
    (Mbar : Fin N → Matrix d d ℝ) :
    pcrlbMatrix JP p u Mbar = (totalFIM JP p u Mbar)⁻¹ := by
  rw [pcrlbMatrix]

/-- Positive definiteness of the PCRLB matrix under standard hypotheses. -/
theorem pcrlbMatrix_posDef {N : ℕ} {JP : Matrix d d ℝ} (hJP : JP.PosDef) {p : ℝ} (hp : 0 ≤ p)
    {u : Fin N → ℝ} (hu : ∀ n, 0 ≤ u n) {Mbar : Fin N → Matrix d d ℝ}
    (hM : ∀ n, (Mbar n).PosSemidef) :
    (pcrlbMatrix JP p u Mbar).PosDef :=
  (totalFIM_posDef hJP hp hu hM).inv

/-- Identity `log det C_q(p, u) = -log det J_q(p, u)`. -/
theorem log_det_pcrlbMatrix_eq {N : ℕ} (JP : Matrix d d ℝ) (p : ℝ) (u : Fin N → ℝ)
    (Mbar : Fin N → Matrix d d ℝ) :
    Real.log (pcrlbMatrix JP p u Mbar).det = -Real.log (totalFIM JP p u Mbar).det := by
  rw [pcrlbMatrix_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]

/-- Matrix Cramér–Rao Loewner bound (`main.tex:508`): whenever the score operator `S` on
`(d → ℝ) →L[ℝ] Lp ℝ 2 μ` realizes the total FIM `J_q = totalFIM JP p u Mbar` and an unbiased
estimator `xHat` satisfies the score covariance identity, the error covariance dominates the
PCRLB matrix `C_q = (totalFIM JP p u Mbar)⁻¹` in the Loewner quadratic-form order. -/
theorem pcrlb_cramerRao_loewner {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] {N : ℕ} {JP : Matrix d d ℝ} (hJP : JP.PosDef) {p : ℝ}
    (hp : 0 ≤ p) {u : Fin N → ℝ} (hu : ∀ n, 0 ≤ u n) {Mbar : Fin N → Matrix d d ℝ}
    (hM : ∀ n, (Mbar n).PosSemidef)
    {S : (d → ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 μ}
    (hFIM : InformationTheory.fisherMatrix S = totalFIM JP p u Mbar)
    {xHat : Ω → d → ℝ} (hx : ∀ a : d, MeasureTheory.MemLp (fun ω ↦ xHat ω a) 2 μ)
    (hunbiased : ∀ v w : d → ℝ,
      w ⬝ᵥ v = ∫ ω, (w ⬝ᵥ (xHat ω - fun a ↦ ∫ y, xHat y a ∂μ)) * (S v) ω ∂μ)
    (w : d → ℝ) :
    w ⬝ᵥ (pcrlbMatrix JP p u Mbar *ᵥ w) ≤
      ∫ ω, (w ⬝ᵥ (xHat ω - fun a ↦ ∫ y, xHat y a ∂μ)) ^ 2 ∂μ := by
  have hpd : (InformationTheory.fisherMatrix S).PosDef := by
    rw [hFIM]; exact totalFIM_posDef hJP hp hu hM
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hpd hx
    (J := (1 : Matrix d d ℝ)) (fun v w ↦ by simpa using hunbiased v w) w
  simpa [pcrlbMatrix_def, hFIM] using hcr

end PosteriorFIMAndPCRLB

/-! ### Problem Formulation, Convexity, and Joint Non-Convexity (`main.tex:590-599`) -/

section ProblemFormulation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Binary SN-selection feasible set for `\label{Problem0}` (`main.tex:595-596`):
`1ᵀ u ≤ N_max` and `u_n ∈ {0, 1}`. -/
def snBinarySet (N : ℕ) (Nmax : ℝ) : Set (Fin N → ℝ) :=
  {u | (∑ n : Fin N, u n ≤ Nmax) ∧ ∀ n : Fin N, u n = 0 ∨ u n = 1}

@[simp]
lemma mem_snBinarySet_iff {N : ℕ} {Nmax : ℝ} {u : Fin N → ℝ} :
    u ∈ snBinarySet N Nmax ↔ (∑ n : Fin N, u n ≤ Nmax) ∧ ∀ n : Fin N, u n = 0 ∨ u n = 1 := by
  rw [snBinarySet]; rfl

/-- Box-simplex relaxed SN-selection feasible set `S_u` (`main.tex:738`), defined as the
`WithLp.toLp 2` preimage of `BoxProjection.uniformBoxSimplexSet 0 1 Nmax`. -/
def snSimplexSet (N : ℕ) (Nmax : ℝ) : Set (Fin N → ℝ) :=
  (WithLp.toLp 2) ⁻¹' BoxProjection.uniformBoxSimplexSet (ι := Fin N) 0 1 Nmax

@[simp]
lemma mem_snSimplexSet_iff {N : ℕ} {Nmax : ℝ} {u : Fin N → ℝ} :
    u ∈ snSimplexSet N Nmax ↔ (∑ n : Fin N, u n = Nmax) ∧ ∀ n : Fin N, 0 ≤ u n ∧ u n ≤ 1 := by
  rw [snSimplexSet, Set.mem_preimage, BoxProjection.mem_uniformBoxSimplexSet_iff,
    BoxProjection.isUniformBoxSimplexFeasible_iff]
  exact and_comm

/-- Direct bridge between `snSimplexSet` and `BoxProjection.boxSimplexSet`. -/
theorem snSimplexSet_eq_preimage_boxSimplexSet (N : ℕ) (Nmax : ℝ) :
    snSimplexSet N Nmax =
      (WithLp.toLp 2) ⁻¹'
        BoxProjection.boxSimplexSet (ι := Fin N) (fun _ ↦ 0) (fun _ ↦ 1) Nmax := by
  rw [snSimplexSet, BoxProjection.uniformBoxSimplexSet_eq_boxSimplexSet]

/-- Convexity of the relaxed SN-selection feasible set `S_u`, derived directly from
`BoxProjection.convex_boxSimplexSet`. -/
theorem convex_snSimplexSet (N : ℕ) (Nmax : ℝ) : Convex ℝ (snSimplexSet N Nmax) := by
  intro u hu v hv a b ha hb hab
  simpa [snSimplexSet, BoxProjection.uniformBoxSimplexSet_eq_boxSimplexSet,
    WithLp.toLp_add, WithLp.toLp_smul] using
    BoxProjection.convex_boxSimplexSet (ι := Fin N) (fun _ ↦ 0) (fun _ ↦ 1) Nmax hu hv ha hb hab

/-- Power allocation feasible set `S_p` (`main.tex:593-594, 1271`):
`∑_q p_q ≤ P_T` and `P_min ≤ p_q`. -/
def powerSimplexSet (Q : ℕ) (Pmin PT : ℝ) : Set (Fin Q → ℝ) :=
  {p | (∑ q : Fin Q, p q ≤ PT) ∧ ∀ q : Fin Q, Pmin ≤ p q}

@[simp]
lemma mem_powerSimplexSet_iff {Q : ℕ} {Pmin PT : ℝ} {p : Fin Q → ℝ} :
    p ∈ powerSimplexSet Q Pmin PT ↔ (∑ q : Fin Q, p q ≤ PT) ∧ ∀ q : Fin Q, Pmin ≤ p q := by
  rw [powerSimplexSet]; rfl

/-- Convexity of the power-allocation feasible set `S_p`. -/
theorem convex_powerSimplexSet (Q : ℕ) (Pmin PT : ℝ) : Convex ℝ (powerSimplexSet Q Pmin PT) := by
  intro p hp q hq a b ha hb hab
  rw [mem_powerSimplexSet_iff] at hp hq ⊢
  rcases hp with ⟨hp_sum, hp_min⟩
  rcases hq with ⟨hq_sum, hq_min⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hp_sum ha
    have h2 := mul_le_mul_of_nonneg_left hq_sum hb
    have hPT : a * PT + b * PT = PT := by rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hp_min i) ha
    have h2 := mul_le_mul_of_nonneg_left (hq_min i) hb
    have hPm : a * Pmin + b * Pmin = Pmin := by rw [← add_mul, hab, one_mul]
    linarith

/-- Total multi-target log-det PCRLB objective `∑_q log det C_q(p_q, u_q)` (`main.tex:592`). -/
noncomputable def problem0Obj {Q N : ℕ} (JP : Fin Q → Matrix d d ℝ)
    (Mbar : Fin Q → Fin N → Matrix d d ℝ) (p : Fin Q → ℝ) (u : Fin Q → Fin N → ℝ) : ℝ :=
  ∑ q : Fin Q, Real.log (pcrlbMatrix (JP q) (p q) (u q) (Mbar q)).det

lemma problem0Obj_def {Q N : ℕ} (JP : Fin Q → Matrix d d ℝ)
    (Mbar : Fin Q → Fin N → Matrix d d ℝ) (p : Fin Q → ℝ) (u : Fin Q → Fin N → ℝ) :
    problem0Obj JP Mbar p u =
      ∑ q : Fin Q, Real.log (pcrlbMatrix (JP q) (p q) (u q) (Mbar q)).det := by
  rw [problem0Obj]

/-- For fixed `p ≥ 0`, `u ↦ log det C_q(p, u)` is convex on `{u | ∀ n, 0 ≤ u_n}`. -/
theorem convexOn_u_log_det_pcrlbMatrix {N : ℕ} {JP : Matrix d d ℝ} (hJP : JP.PosDef)
    {p : ℝ} (hp : 0 ≤ p) {Mbar : Fin N → Matrix d d ℝ} (hM : ∀ n, (Mbar n).PosSemidef) :
    ConvexOn ℝ {u : Fin N → ℝ | ∀ n, 0 ≤ u n}
      (fun u ↦ Real.log (pcrlbMatrix JP p u Mbar).det) := by
  refine ⟨fun u hu v hv a b ha hb hab n ↦
    add_nonneg (mul_nonneg ha (hu n)) (mul_nonneg hb (hv n)), ?_⟩
  intro u hu v hv a b ha hb hab
  have hJu : (totalFIM JP p u Mbar).PosDef := totalFIM_posDef hJP hp hu hM
  have hJv : (totalFIM JP p v Mbar).PosDef := totalFIM_posDef hJP hp hv hM
  have hJuv : (totalFIM JP p (a • u + b • v) Mbar).PosDef :=
    totalFIM_posDef hJP hp
      (fun n ↦ add_nonneg (mul_nonneg ha (hu n)) (mul_nonneg hb (hv n))) hM
  have hcomb : totalFIM JP p (a • u + b • v) Mbar =
      a • totalFIM JP p u Mbar + b • totalFIM JP p v Mbar := by
    ext i j
    simp only [totalFIM_def, dataFIM_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcoeff : a * JP i j + b * JP i j = JP i j := by rw [← add_mul, hab, one_mul]
    have hsum : p * ∑ x : Fin N, (a * u x + b * v x) * Mbar x i j =
        a * (p * ∑ x : Fin N, u x * Mbar x i j) +
          b * (p * ∑ x : Fin N, v x * Mbar x i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  dsimp only
  rw [log_det_pcrlbMatrix_eq, log_det_pcrlbMatrix_eq, log_det_pcrlbMatrix_eq, hcomb]
  exact Matrix.neg_log_det_convex_combination_le hJu hJv ha hb hab

/-- For fixed `u ≥ 0`, `p ↦ log det C_q(p, u)` is convex on `{p | 0 ≤ p}`. -/
theorem convexOn_p_log_det_pcrlbMatrix {N : ℕ} {JP : Matrix d d ℝ} (hJP : JP.PosDef)
    {u : Fin N → ℝ} (hu : ∀ n, 0 ≤ u n) {Mbar : Fin N → Matrix d d ℝ}
    (hM : ∀ n, (Mbar n).PosSemidef) :
    ConvexOn ℝ {p : ℝ | 0 ≤ p} (fun p ↦ Real.log (pcrlbMatrix JP p u Mbar).det) := by
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂), ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hJ₁ : (totalFIM JP p₁ u Mbar).PosDef := totalFIM_posDef hJP hp₁ hu hM
  have hJ₂ : (totalFIM JP p₂ u Mbar).PosDef := totalFIM_posDef hJP hp₂ hu hM
  have hp_comb : 0 ≤ a * p₁ + b * p₂ := add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂)
  have hJ₁₂ : (totalFIM JP (a * p₁ + b * p₂) u Mbar).PosDef := totalFIM_posDef hJP hp_comb hu hM
  have hcomb : totalFIM JP (a * p₁ + b * p₂) u Mbar =
      a • totalFIM JP p₁ u Mbar + b • totalFIM JP p₂ u Mbar := by
    ext i j
    simp only [totalFIM_def, dataFIM_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    have hcoeff : a * JP i j + b * JP i j = JP i j := by rw [← add_mul, hab, one_mul]
    nlinarith
  change Real.log (pcrlbMatrix JP (a * p₁ + b * p₂) u Mbar).det ≤
    a * Real.log (pcrlbMatrix JP p₁ u Mbar).det + b * Real.log (pcrlbMatrix JP p₂ u Mbar).det
  rw [log_det_pcrlbMatrix_eq, log_det_pcrlbMatrix_eq, log_det_pcrlbMatrix_eq, hcomb]
  exact Matrix.neg_log_det_convex_combination_le hJ₁ hJ₂ ha hb hab

/-- Counterexample showing `(p, u) ↦ problem0Obj JP Mbar p u` is NOT jointly convex in `(p, u)`
on `{(p, u) | p ≥ 0 ∧ u ∈ [0, 1]^N}` (refuting the informal joint-convexity claim at
`main.tex:599`): on a 4×4 NCV model (`Q = 1, N = 1, JP = I₄, Mbar = I₄`), evaluating at
`(p₁, u₁) = (0, 0)` and `(p₂, u₂) = (1, 1)` versus midpoint `(1/2, 1/2)` gives
`log det C((1/2, 1/2)) = -4 log(5/4) > -2 log 2 = (1/2) (log det C(0, 0) + log det C(1, 1))`,
since `(5/4)⁴ = 625 / 256 < 4 = 2²`. -/
theorem not_convexOn_joint_pu_neg_log_det_totalFIM :
    let JP : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun _ ↦ 1
    let Mbar : Fin 1 → Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun _ _ ↦ 1
    let p₁ : Fin 1 → ℝ := fun _ ↦ 0
    let u₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let p₂ : Fin 1 → ℝ := fun _ ↦ 1
    let u₂ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let pm : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let um : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    (∀ q, (JP q).PosDef) ∧ (∀ q n, (Mbar q n).PosSemidef) ∧
      (1 / 2 : ℝ) * problem0Obj JP Mbar p₁ u₁ + (1 / 2 : ℝ) * problem0Obj JP Mbar p₂ u₂ <
        problem0Obj JP Mbar pm um := by
  refine ⟨fun _ ↦ Matrix.PosDef.one, fun _ _ ↦ Matrix.PosSemidef.one, ?_⟩
  have h00 : totalFIM (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 0 (fun _ : Fin 1 ↦ 0)
      (fun _ ↦ 1) = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    ext i j; simp [totalFIM_def, dataFIM_def]
  have h11 : totalFIM (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 1 (fun _ : Fin 1 ↦ 1)
      (fun _ ↦ 1) = (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    ext i j
    simp only [totalFIM_def, dataFIM_def, Matrix.add_apply, Matrix.smul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul, smul_eq_mul]
    ring
  have hmm : totalFIM (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (1 / 2)
      (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ ↦ 1) =
      (5 / 4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    ext i j
    simp only [totalFIM_def, dataFIM_def, Matrix.add_apply, Matrix.smul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul]
    norm_num; ring
  simp only [problem0Obj_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    log_det_pcrlbMatrix_eq]
  rw [h00, h11, hmm, Matrix.det_one, Matrix.det_smul, Matrix.det_smul, Matrix.det_one]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.reduceMul, mul_one, Real.log_one, neg_zero,
    mul_zero, zero_add]
  have h2pow : (2 : ℝ) ^ 4 = (4 : ℝ) ^ 2 := by norm_num
  have hlt : Real.log ((5 / 4 : ℝ) ^ 4) < Real.log (4 : ℝ) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have hmid : (1 / 2 : ℝ) * -Real.log ((2 : ℝ) ^ 4) = -Real.log 4 := by
    rw [h2pow, Real.log_pow]; norm_num; ring
  linarith

end ProblemFormulation

end Papers.arxiv_2307_04977
