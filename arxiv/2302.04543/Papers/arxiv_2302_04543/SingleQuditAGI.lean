module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Janković, Jean-Gabriel Hartmann,
   Mario Ruben, Paul-Antoine Hervieux, "Noisy Qudit vs Multiple Qubits : Conditions on Gate
   Efficiency for Enhancing Fidelity", arXiv:2302.04543 (v4), https://arxiv.org/abs/2302.04543,
   DOI: https://doi.org/10.1038/s41534-024-00829-6. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04543.Defs

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Single-Qudit Average Gate Infidelity, Kraus Expansion, and Spin-j Noise Channels

Formalization of Section 2.2, Appendix A.2, and Section 3.3 of `arXiv:2302.04543v4`
(Janković, Hartmann, Ruben, Hervieux, *Noisy Qudit vs Multiple Qubits : Conditions on Gate
Efficiency for Enhancing Fidelity*).

## Main declarations

* `singleTiltedKrausOps`, `krausChannel_singleTiltedKrausOps_eq`,
  `sum_conjTranspose_mul_singleKrausOps`: gate-tilted first-order Kraus operators, exact
  first-order Lindblad operator-sum identity, and quadratic trace-preservation defect.
* `averageGateInfidelity_krausChannel_singleTiltedKrausOps`,
  `hasDerivWithinAt_infidelity_singleTiltedKrausOps`,
  `hasDerivAt_averageGateInfidelity_unitaryEvol`,
  `hasDerivAt_averageGateInfidelity_zero_ham`: exact first-order average gate infidelity for
  both the discrete Kraus model (without assuming trace-preservation) and the exact
  trace-preserving Lindblad semigroup `expLindbladPropagator`.
* `dissipatorTerm_sub_smul_one`, `dissipatorTerm_sub_trace_smul_one`,
  `lindbladGenerator_sub_trace_smul_one`, `quditAGISlope_le_of_re_trace_le`: traceless gauge
  reduction of Lindblad generators and dimension-robustness bound.
* `trace_spinJz`, `trace_spinJz_sq`, `quditAGISlope_spinJz`,
  `normSq_trace_singleKrausOps_zero_spinJz`: spin-`j` dephasing traces and `d(d - 1) / 12`
  average gate infidelity slope.
* `trace_spinJPlus`, `trace_spinJx`, `trace_spinJy`, `spinJx_orth_spinJy`,
  `spinJx_orth_spinJz`, `spinJy_orth_spinJz`, `re_trace_spinJx_sq`, `re_trace_spinJy_sq`,
  `quditAGISlope_sum_of_orthogonal_traceless`, `quditAGISlope_spinJx`,
  `quditAGISlope_spinJy`, `quditAGISlope_spinJPlus`,
  `quditAGISlope_spinJx_add_spinJy_add_spinJz`: pairwise orthogonality, orthogonal traceless
  additivity of first-order AGI slopes, and exact spin-`j` channel comparisons.

## Source correspondence

Corresponds to `aipsamp.tex` (`arXiv:2302.04543v4`):
* Section 2.2 (L261--L325): `\label{eq:krausfid}`, and dimension-robustness remark (L324).
* Appendix A.2 (L832--L854): `\label{apdx:puredephkraus}`, `\label{eq:Error112}`.
* Section 3.3 (L489--L501) & `\label{fig:diffLs}`: unitary basis invariance, orthogonal
  traceless additivity, and spin channels `J_x`, `J_y`, `J_+`, and `J_x + J_y + J_z`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04543

open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-! ### 1. First-order tilted Kraus operators and Lindblad operator-sum -/

section TiltedKraus

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Gate-tilted first-order Kraus operators `\tilde{E}_k = E_k U` implementing a target unitary
`U` under a single Lindblad collapse operator `L` at dimensionless noise strength `γ * t`. -/
def singleTiltedKrausOps (γ t : ℝ) (L : Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) : Fin 2 → Matrix d d ℂ :=
  fun k ↦ singleKrausOps γ t L k * (U : Matrix d d ℂ)

/-- Definitional expansion of `singleTiltedKrausOps`. -/
theorem singleTiltedKrausOps_def (γ t : ℝ) (L : Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) :
    singleTiltedKrausOps γ t L U = fun k ↦ singleKrausOps γ t L k * (U : Matrix d d ℂ) := by
  rfl

/-- Evaluation of `singleTiltedKrausOps`. -/
@[simp]
theorem singleTiltedKrausOps_apply (γ t : ℝ) (L : Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) (k : Fin 2) :
    singleTiltedKrausOps γ t L U k = singleKrausOps γ t L k * (U : Matrix d d ℂ) := by
  rfl

/-- Zero-index component `\tilde{E}_0 = (1 - \frac{\gamma t}{2} L^\dagger L) U`. -/
theorem singleTiltedKrausOps_zero (γ t : ℝ) (L : Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) :
    singleTiltedKrausOps γ t L U 0 =
      ((1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L)) * (U : Matrix d d ℂ) := by
  rw [singleTiltedKrausOps_apply, singleKrausOps_zero]

/-- One-index component `\tilde{E}_1 = \sqrt{\gamma t}\, L U`. -/
theorem singleTiltedKrausOps_one (γ t : ℝ) (L : Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) :
    singleTiltedKrausOps γ t L U 1 = ((Real.sqrt (γ * t) : ℂ) • L) * (U : Matrix d d ℂ) := by
  rw [singleTiltedKrausOps_apply, singleKrausOps_one]

/-- The tilted Kraus channel on `ρ₀` equals the untilted Kraus channel on
`\rho^* = U \rho_0 U^\dagger`. -/
theorem krausChannel_singleTiltedKrausOps_eq_singleKrausOps (γ t : ℝ) (L : Matrix d d ℂ)
    (U : Matrix.unitaryGroup d ℂ) (ρ₀ : Matrix d d ℂ) :
    Matrix.krausChannel (singleTiltedKrausOps γ t L U) ρ₀ =
      Matrix.krausChannel (singleKrausOps γ t L)
        ((U : Matrix d d ℂ) * ρ₀ * (U : Matrix d d ℂ)ᴴ) := by
  simp only [Matrix.krausChannel_apply, singleTiltedKrausOps_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- Exact operator-sum expansion of the untilted first-order Kraus map on `ρStar`:
`\sum_k E_k \rho^* E_k^\dagger = \rho^* + \gamma t \mathcal{D}_L[\rho^*] +`
`(\gamma t / 2)^2 (L^\dagger L) \rho^* (L^\dagger L)` for `0 ≤ γ * t`. -/
theorem krausChannel_singleKrausOps_eq {γ t : ℝ} (hγt : 0 ≤ γ * t) (L ρStar : Matrix d d ℂ) :
    Matrix.krausChannel (singleKrausOps γ t L) ρStar =
      ρStar + ((γ * t : ℝ) : ℂ) • dissipatorTerm L ρStar +
        (((γ * t / 2) ^ 2 : ℝ) : ℂ) • (Lᴴ * L * ρStar * (Lᴴ * L)) := by
  rw [Matrix.krausChannel_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, singleKrausOps_zero, singleKrausOps_one]
  have hK_herm : (Lᴴ * L).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hE0_ct : ((1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L))ᴴ =
      (1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hK_herm.eq]
  have hterm0 :
      ((1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L)) * ρStar *
          ((1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L))ᴴ =
        ρStar - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L * ρStar + ρStar * (Lᴴ * L)) +
          (((γ * t / 2) ^ 2 : ℝ) : ℂ) • (Lᴴ * L * ρStar * (Lᴴ * L)) := by
    rw [hE0_ct]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub]
    rw [smul_smul, smul_add, Matrix.mul_assoc]
    have hsq : ((γ * t / 2 : ℝ) : ℂ) * ((γ * t / 2 : ℝ) : ℂ) =
        (((γ * t / 2) ^ 2 : ℝ) : ℂ) := by
      rw [← sq, Complex.ofReal_pow]
    rw [hsq]
    module
  have hterm1 :
      ((Real.sqrt (γ * t) : ℂ) • L) * ρStar * ((Real.sqrt (γ * t) : ℂ) • L)ᴴ =
        ((γ * t : ℝ) : ℂ) • (L * ρStar * Lᴴ) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγt]
  rw [hterm0, hterm1, dissipatorTerm_def, smul_sub, smul_smul]
  have hhalf : ((γ * t : ℝ) : ℂ) * (1 / 2 : ℂ) = ((γ * t / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hhalf]
  module

/-- Exact first-order Kraus Lindblad operator-sum identity (`eq:krauslindblad`) for `0 ≤ γ * t`:
`\sum_k \tilde{E}_k \rho_0 \tilde{E}_k^\dagger = U \rho_0 U^\dagger +`
`\gamma t \mathcal{D}_L[U \rho_0 U^\dagger] +`
`(\gamma t / 2)^2 (L^\dagger L) (U \rho_0 U^\dagger) (L^\dagger L)`. -/
theorem krausChannel_singleTiltedKrausOps_eq {γ t : ℝ} (hγt : 0 ≤ γ * t)
    (L : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) (ρ₀ : Matrix d d ℂ) :
    Matrix.krausChannel (singleTiltedKrausOps γ t L U) ρ₀ =
      (U : Matrix d d ℂ) * ρ₀ * (U : Matrix d d ℂ)ᴴ +
        ((γ * t : ℝ) : ℂ) • dissipatorTerm L ((U : Matrix d d ℂ) * ρ₀ * (U : Matrix d d ℂ)ᴴ) +
        (((γ * t / 2) ^ 2 : ℝ) : ℂ) •
          (Lᴴ * L * ((U : Matrix d d ℂ) * ρ₀ * (U : Matrix d d ℂ)ᴴ) * (Lᴴ * L)) := by
  rw [krausChannel_singleTiltedKrausOps_eq_singleKrausOps, krausChannel_singleKrausOps_eq hγt]

/-- Exact completeness / trace-preservation defect of the first-order Kraus operators
`singleKrausOps`: `\sum_k E_k^\dagger E_k = 1 + (\gamma t / 2)^2 (L^\dagger L)^2` for
`0 ≤ γ * t`. -/
theorem sum_conjTranspose_mul_singleKrausOps {γ t : ℝ} (hγt : 0 ≤ γ * t) (L : Matrix d d ℂ) :
    ∑ k : Fin 2, (singleKrausOps γ t L k)ᴴ * singleKrausOps γ t L k =
      1 + (((γ * t / 2) ^ 2 : ℝ) : ℂ) • (Lᴴ * L) ^ 2 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, singleKrausOps_zero, singleKrausOps_one]
  have hK_herm : (Lᴴ * L).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hE0_ct : ((1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L))ᴴ =
      (1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hK_herm.eq]
  have hterm0 :
      ((1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L))ᴴ *
          ((1 : Matrix d d ℂ) - ((γ * t / 2 : ℝ) : ℂ) • (Lᴴ * L)) =
        1 - ((γ * t : ℝ) : ℂ) • (Lᴴ * L) + (((γ * t / 2) ^ 2 : ℝ) : ℂ) • (Lᴴ * L) ^ 2 := by
    rw [hE0_ct]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub]
    rw [smul_smul, ← pow_two (Lᴴ * L)]
    have h2 : ((γ * t / 2 : ℝ) : ℂ) + ((γ * t / 2 : ℝ) : ℂ) = ((γ * t : ℝ) : ℂ) := by
      push_cast; ring
    have hsq : ((γ * t / 2 : ℝ) : ℂ) * ((γ * t / 2 : ℝ) : ℂ) =
        (((γ * t / 2) ^ 2 : ℝ) : ℂ) := by
      rw [← sq, Complex.ofReal_pow]
    rw [hsq, ← h2]
    module
  have hterm1 :
      ((Real.sqrt (γ * t) : ℂ) • L)ᴴ * ((Real.sqrt (γ * t) : ℂ) • L) =
        ((γ * t : ℝ) : ℂ) • (Lᴴ * L) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hγt]
  rw [hterm0, hterm1]
  module

/-- Completeness / trace-preservation defect of `singleTiltedKrausOps` for `0 ≤ γ * t`. -/
theorem sum_conjTranspose_mul_singleTiltedKrausOps {γ t : ℝ} (hγt : 0 ≤ γ * t)
    (L : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    ∑ k : Fin 2, (singleTiltedKrausOps γ t L U k)ᴴ * singleTiltedKrausOps γ t L U k =
      1 + (((γ * t / 2) ^ 2 : ℝ) : ℂ) •
        ((U : Matrix d d ℂ)ᴴ * (Lᴴ * L) ^ 2 * (U : Matrix d d ℂ)) := by
  have hUU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
  have hsum :
      (∑ k : Fin 2, (singleTiltedKrausOps γ t L U k)ᴴ * singleTiltedKrausOps γ t L U k) =
        (U : Matrix d d ℂ)ᴴ *
          (∑ k : Fin 2, (singleKrausOps γ t L k)ᴴ * singleKrausOps γ t L k) *
          (U : Matrix d d ℂ) := by
    simp only [singleTiltedKrausOps_apply, Matrix.conjTranspose_mul, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_assoc]
  rw [hsum, sum_conjTranspose_mul_singleKrausOps hγt L, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, hUU, Matrix.mul_smul, Matrix.smul_mul]

/-- Trace of the first-order tilted Kraus channel, exhibiting the exact `O((γ t)^2)` trace
defect for `0 ≤ γ * t`. -/
theorem trace_krausChannel_singleTiltedKrausOps {γ t : ℝ} (hγt : 0 ≤ γ * t)
    (L : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) (ρ₀ : Matrix d d ℂ) :
    (Matrix.krausChannel (singleTiltedKrausOps γ t L U) ρ₀).trace =
      ρ₀.trace +
        (((γ * t / 2) ^ 2 : ℝ) : ℂ) *
          ((Lᴴ * L) ^ 2 * ((U : Matrix d d ℂ) * ρ₀ * (U : Matrix d d ℂ)ᴴ)).trace := by
  have hUU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
  rw [krausChannel_singleTiltedKrausOps_eq hγt, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, trace_dissipatorTerm, smul_zero, add_zero,
    Matrix.trace_conj_of_conjTranspose_mul_self hUU, smul_eq_mul]
  congr 2
  rw [pow_two, Matrix.trace_mul_comm (Lᴴ * L * ((U : Matrix d d ℂ) * ρ₀ * (U : Matrix d d ℂ)ᴴ))
    (Lᴴ * L)]
  simp only [Matrix.mul_assoc]

end TiltedKraus

/-! ### 2. General single-qudit first-order AGI, semigroup derivative, and traceless gauge -/

section GeneralSingleQuditAGI

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma trace_conj_mul_unitary (U : Matrix.unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    ((U : Matrix d d ℂ)ᴴ * M * (U : Matrix d d ℂ)).trace = M.trace := by
  have hUU : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
  rw [Matrix.trace_mul_comm ((U : Matrix d d ℂ)ᴴ * M) (U : Matrix d d ℂ), ← Matrix.mul_assoc,
    hUU, Matrix.one_mul]

/-- Exact norm-square of `\mathrm{Tr}(E_0)` for `singleKrausOps γ t L 0`. -/
theorem normSq_trace_singleKrausOps_zero (γ t : ℝ) (L : Matrix d d ℂ) :
    ‖(singleKrausOps γ t L 0).trace‖ ^ 2 =
      ((Fintype.card d : ℝ) - (γ * t / 2) * RCLike.re (Lᴴ * L).trace) ^ 2 := by
  rw [singleKrausOps_zero, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => rw [trace_conjTranspose_mul_self_eq_ofReal]
  have hcast :
      ((Fintype.card d : ℂ) - ((γ * t / 2 : ℝ) : ℂ) * (RCLike.re (Lᴴ * L).trace : ℂ)) =
        (((Fintype.card d : ℝ) - (γ * t / 2) * RCLike.re (Lᴴ * L).trace : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact norm-square of `\mathrm{Tr}(E_1)` for `singleKrausOps γ t L 1` when `0 ≤ γ * t`. -/
theorem normSq_trace_singleKrausOps_one {γ t : ℝ} (hγt : 0 ≤ γ * t) (L : Matrix d d ℂ) :
    ‖(singleKrausOps γ t L 1).trace‖ ^ 2 = (γ * t) * ‖L.trace‖ ^ 2 := by
  rw [singleKrausOps_one, Matrix.trace_smul, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hγt]

/-- Gate-independence of both process and average gate fidelity for `singleTiltedKrausOps`. -/
theorem averageGateFidelity_krausChannel_singleTiltedKrausOps_gate_indep [Nonempty d]
    (γ t : ℝ) (L : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    Matrix.averageGateFidelity (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U =
      Matrix.averageGateFidelity (Matrix.krausChannel (singleKrausOps γ t L)) 1 := by
  have hUU : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
  have h1 :
      (Matrix.krausChannel (singleTiltedKrausOps γ t L U) 1).trace =
        (Matrix.krausChannel (singleKrausOps γ t L) 1).trace := by
    rw [krausChannel_singleTiltedKrausOps_eq_singleKrausOps, Matrix.mul_one, hUU]
  have hp :
      Matrix.processFidelity (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U =
        Matrix.processFidelity (Matrix.krausChannel (singleKrausOps γ t L)) 1 := by
    rw [Matrix.processFidelity_krausChannel, Matrix.processFidelity_krausChannel]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [singleTiltedKrausOps_apply, OneMemClass.coe_one, Matrix.conjTranspose_one,
      Matrix.one_mul, ← Matrix.mul_assoc, trace_conj_mul_unitary]
  rw [Matrix.averageGateFidelity_eq_processFidelity, Matrix.averageGateFidelity_eq_processFidelity,
    h1, hp]

/-- Exact closed-form process infidelity of the non-trace-preserving first-order tilted Kraus
channel for `0 ≤ γ * t`. -/
theorem processInfidelity_krausChannel_singleTiltedKrausOps [Nonempty d] {γ t : ℝ}
    (hγt : 0 ≤ γ * t) (L : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    1 - Matrix.processFidelity (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U =
      γ * t * quditProcessSlope L -
        (γ * t / 2) ^ 2 * ((RCLike.re (Lᴴ * L).trace) ^ 2 / (Fintype.card d : ℝ) ^ 2) := by
  rw [Matrix.processFidelity_krausChannel, Fin.sum_univ_two]
  simp only [Fin.isValue, singleTiltedKrausOps_apply, ← Matrix.mul_assoc, trace_conj_mul_unitary,
    normSq_trace_singleKrausOps_zero, normSq_trace_singleKrausOps_one hγt]
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [quditProcessSlope_def]
  field_simp [hd]
  ring

/-- Exact closed-form average gate infidelity of the first-order tilted Kraus channel for
`0 ≤ γ * t`, obtained directly from `Matrix.averageGateFidelity_eq_processFidelity` and
`Matrix.processFidelity_krausChannel` without assuming trace preservation. -/
theorem averageGateInfidelity_krausChannel_singleTiltedKrausOps [Nonempty d] {γ t : ℝ}
    (hγt : 0 ≤ γ * t) (L : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    1 - Matrix.averageGateFidelity (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U =
      γ * t * quditAGISlope L -
        (γ * t / 2) ^ 2 *
          ((RCLike.re ((Lᴴ * L) ^ 2).trace + (RCLike.re (Lᴴ * L).trace) ^ 2) /
            ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1))) := by
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdp1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
  have hphi1 :
      RCLike.re (Matrix.krausChannel (singleTiltedKrausOps γ t L U) 1).trace =
        (Fintype.card d : ℝ) + (γ * t / 2) ^ 2 * RCLike.re ((Lᴴ * L) ^ 2).trace := by
    rw [trace_krausChannel_singleTiltedKrausOps hγt, Matrix.trace_one]
    have hUU : (U : Matrix d d ℂ) * (1 : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
      rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
    rw [hUU, Matrix.mul_one, map_add, RCLike.re_to_complex, Complex.natCast_re,
      RCLike.re_to_complex, Complex.re_ofReal_mul]
    rfl
  have hpf :
      (Fintype.card d : ℝ) ^ 2 *
          Matrix.processFidelity (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U =
        (Fintype.card d : ℝ) ^ 2 -
          γ * t * ((Fintype.card d : ℝ) * RCLike.re (Lᴴ * L).trace - ‖L.trace‖ ^ 2) +
          (γ * t / 2) ^ 2 * (RCLike.re (Lᴴ * L).trace) ^ 2 := by
    have h1 := processInfidelity_krausChannel_singleTiltedKrausOps hγt L U
    rw [quditProcessSlope_def] at h1
    have hpf' :
        Matrix.processFidelity (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U =
          1 - (γ * t * ((Fintype.card d : ℝ)⁻¹ *
            (RCLike.re (Lᴴ * L).trace - (Fintype.card d : ℝ)⁻¹ * ‖L.trace‖ ^ 2)) -
            (γ * t / 2) ^ 2 * ((RCLike.re (Lᴴ * L).trace) ^ 2 / (Fintype.card d : ℝ) ^ 2)) := by
      linarith
    rw [hpf']
    field_simp [hd]
    ring
  rw [Matrix.averageGateFidelity_eq_processFidelity, hphi1, hpf, quditAGISlope_def]
  field_simp [hd, hdp1]
  ring

/-- Unitary basis invariance of the average gate fidelity of `singleTiltedKrausOps`. -/
theorem averageGateFidelity_krausChannel_singleTiltedKrausOps_conj_unitary [Nonempty d]
    (γ t : ℝ) (L : Matrix d d ℂ) (U V R : Matrix.unitaryGroup d ℂ) :
    Matrix.averageGateFidelity
        (Matrix.krausChannel
          (singleTiltedKrausOps γ t ((R : Matrix d d ℂ)ᴴ * L * (R : Matrix d d ℂ)) V)) V =
      Matrix.averageGateFidelity (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U := by
  rw [averageGateFidelity_krausChannel_singleTiltedKrausOps_gate_indep,
    averageGateFidelity_krausChannel_singleTiltedKrausOps_gate_indep]
  have hRR : (R : Matrix d d ℂ) * (R : Matrix d d ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem R.2]
  have hRR' : (R : Matrix d d ℂ)ᴴ * (R : Matrix d d ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem R.2]
  have hLL :
      ((R : Matrix d d ℂ)ᴴ * L * (R : Matrix d d ℂ))ᴴ *
          ((R : Matrix d d ℂ)ᴴ * L * (R : Matrix d d ℂ)) =
        (R : Matrix d d ℂ)ᴴ * (Lᴴ * L) * (R : Matrix d d ℂ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R : Matrix d d ℂ) (R : Matrix d d ℂ)ᴴ, hRR, Matrix.one_mul]
  have hE (k : Fin 2) :
      singleKrausOps γ t ((R : Matrix d d ℂ)ᴴ * L * (R : Matrix d d ℂ)) k =
        (R : Matrix d d ℂ)ᴴ * singleKrausOps γ t L k * (R : Matrix d d ℂ) := by
    fin_cases k
    · change singleKrausOps γ t ((R : Matrix d d ℂ)ᴴ * L * (R : Matrix d d ℂ)) 0 =
        (R : Matrix d d ℂ)ᴴ * singleKrausOps γ t L 0 * (R : Matrix d d ℂ)
      rw [singleKrausOps_zero, singleKrausOps_zero, hLL, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, hRR', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    · change singleKrausOps γ t ((R : Matrix d d ℂ)ᴴ * L * (R : Matrix d d ℂ)) 1 =
        (R : Matrix d d ℂ)ᴴ * singleKrausOps γ t L 1 * (R : Matrix d d ℂ)
      rw [singleKrausOps_one, singleKrausOps_one, Matrix.mul_smul, Matrix.smul_mul]
  have h1 :
      (Matrix.krausChannel (singleKrausOps γ t ((R : Matrix d d ℂ)ᴴ * L * (R : Matrix d d ℂ)))
          1).trace =
        (Matrix.krausChannel (singleKrausOps γ t L) 1).trace := by
    have hch :
        Matrix.krausChannel (singleKrausOps γ t ((R : Matrix d d ℂ)ᴴ * L * (R : Matrix d d ℂ))) 1 =
          (R : Matrix d d ℂ)ᴴ * Matrix.krausChannel (singleKrausOps γ t L) 1 *
            (R : Matrix d d ℂ) := by
      simp only [Matrix.krausChannel_apply, hE, Matrix.mul_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (R : Matrix d d ℂ) (R : Matrix d d ℂ)ᴴ, hRR, Matrix.one_mul]
    rw [hch, trace_conj_mul_unitary]
  have hp :
      Matrix.processFidelity (Matrix.krausChannel
          (singleKrausOps γ t ((R : Matrix d d ℂ)ᴴ * L * (R : Matrix d d ℂ)))) 1 =
        Matrix.processFidelity (Matrix.krausChannel (singleKrausOps γ t L)) 1 := by
    rw [Matrix.processFidelity_krausChannel, Matrix.processFidelity_krausChannel]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, hE,
      trace_conj_mul_unitary]
  rw [Matrix.averageGateFidelity_eq_processFidelity, Matrix.averageGateFidelity_eq_processFidelity,
    h1, hp]

/-- Right-sided derivative at `γ = 0` (`γ ≥ 0`, `t ≥ 0`) of the average gate infidelity of
`singleTiltedKrausOps`, yielding `t * quditAGISlope L` independently of the target gate `U`. -/
theorem hasDerivWithinAt_infidelity_singleTiltedKrausOps {t : ℝ} (ht : 0 ≤ t)
    (L : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    HasDerivWithinAt
      (fun γ ↦ 1 - Matrix.averageGateFidelity
        (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U)
      (t * quditAGISlope L) (Set.Ici 0) 0 := by
  rcases isEmpty_or_nonempty d with hempty | hne
  · have hslope : quditAGISlope L = 0 := by simp [quditAGISlope_def]
    have hfun :
        (fun γ ↦ 1 - Matrix.averageGateFidelity
          (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U) = fun _ ↦ (1 : ℝ) := by
      funext γ
      simp [Matrix.averageGateFidelity_def, not_nonempty_iff.mpr hempty]
    rw [hfun, hslope, mul_zero]
    exact hasDerivWithinAt_const 0 (Set.Ici 0) (1 : ℝ)
  · let C : ℝ := (t / 2) ^ 2 *
      ((RCLike.re ((Lᴴ * L) ^ 2).trace + (RCLike.re (Lᴴ * L).trace) ^ 2) /
        ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)))
    let g : ℝ → ℝ := fun γ ↦ γ * (t * quditAGISlope L) - γ ^ 2 * C
    have hg : HasDerivAt g (t * quditAGISlope L) 0 := by
      have h1 : HasDerivAt (fun γ : ℝ ↦ γ * (t * quditAGISlope L)) (1 * (t * quditAGISlope L)) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (t * quditAGISlope L)
      have h2 : HasDerivAt (fun γ : ℝ ↦ γ ^ 2 * C) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * C) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).mul_const C
      exact ((h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
    have hEq :
        ∀ γ ∈ Set.Ici (0 : ℝ),
          1 - Matrix.averageGateFidelity
              (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U = g γ := by
      intro γ hγ
      rw [averageGateInfidelity_krausChannel_singleTiltedKrausOps (mul_nonneg hγ ht)]
      simp only [g, C]
      ring
    exact hg.hasDerivWithinAt.congr hEq (hEq 0 (Set.mem_Ici.mpr le_rfl))

/-- Dual right-sided derivative at `t = 0` (`t ≥ 0`, `γ ≥ 0`) of the average gate infidelity of
`singleTiltedKrausOps`, yielding `γ * quditAGISlope L`. -/
theorem hasDerivWithinAt_infidelity_singleTiltedKrausOps_time {γ : ℝ} (hγ : 0 ≤ γ)
    (L : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ) :
    HasDerivWithinAt
      (fun t ↦ 1 - Matrix.averageGateFidelity
        (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U)
      (γ * quditAGISlope L) (Set.Ici 0) 0 := by
  rcases isEmpty_or_nonempty d with hempty | hne
  · have hslope : quditAGISlope L = 0 := by simp [quditAGISlope_def]
    have hfun :
        (fun t ↦ 1 - Matrix.averageGateFidelity
          (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U) = fun _ ↦ (1 : ℝ) := by
      funext t
      simp [Matrix.averageGateFidelity_def, not_nonempty_iff.mpr hempty]
    rw [hfun, hslope, mul_zero]
    exact hasDerivWithinAt_const 0 (Set.Ici 0) (1 : ℝ)
  · let C : ℝ := (γ / 2) ^ 2 *
      ((RCLike.re ((Lᴴ * L) ^ 2).trace + (RCLike.re (Lᴴ * L).trace) ^ 2) /
        ((Fintype.card d : ℝ) * ((Fintype.card d : ℝ) + 1)))
    let g : ℝ → ℝ := fun t ↦ t * (γ * quditAGISlope L) - t ^ 2 * C
    have hg : HasDerivAt g (γ * quditAGISlope L) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (γ * quditAGISlope L)) (1 * (γ * quditAGISlope L)) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (γ * quditAGISlope L)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * C) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * C) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).mul_const C
      exact ((h1.sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
    have hEq :
        ∀ t ∈ Set.Ici (0 : ℝ),
          1 - Matrix.averageGateFidelity
              (Matrix.krausChannel (singleTiltedKrausOps γ t L U)) U = g t := by
      intro t ht
      rw [averageGateInfidelity_krausChannel_singleTiltedKrausOps (mul_nonneg hγ ht)]
      simp only [g, C]
      ring
    exact hg.hasDerivWithinAt.congr hEq (hEq 0 (Set.mem_Ici.mpr le_rfl))

private lemma mul_single_apply (A : Matrix d d ℂ) (i j : d) :
    (A * Matrix.single i j (1 : ℂ)) i j = A i i := by
  simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk.symm]
  · simp

private lemma single_mul_apply (A : Matrix d d ℂ) (i j : d) :
    (Matrix.single i j (1 : ℂ) * A) i j = A j j := by
  simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk.symm]
  · simp

private lemma mul_single_mul_apply (A B : Matrix d d ℂ) (i j : d) :
    (A * Matrix.single i j (1 : ℂ) * B) i j = A i i * B j j := by
  have hL (y : d) : (A * Matrix.single i j (1 : ℂ)) i y = if j = y then A i i else 0 := by
    simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · by_cases hjy : j = y <;> simp [hjy]
    · intro k _ hk; simp [hk.symm]
    · simp
  simp only [Matrix.mul_apply, hL, ite_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

/-- Exact Choi/maximally-entangled contraction of the Lindblad dissipator:
`\sum_{i,j} (\mathcal{D}_L[E_{ij}])_{ij} = |\mathrm{Tr}(L)|^2 - |d| \mathrm{Tr}(L^\dagger L)`. -/
theorem trace_dissipatorTerm_single_sum (L : Matrix d d ℂ) :
    ∑ i : d, ∑ j : d, (dissipatorTerm L (Matrix.single i j (1 : ℂ))) i j =
      (‖L.trace‖ ^ 2 : ℂ) - (Fintype.card d : ℂ) * (Lᴴ * L).trace := by
  have hterm (i j : d) :
      (dissipatorTerm L (Matrix.single i j (1 : ℂ))) i j =
        L i i * star (L j j) - (1 / 2 : ℂ) * ((Lᴴ * L) i i + (Lᴴ * L) j j) := by
    simp only [dissipatorTerm_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, mul_single_mul_apply, mul_single_apply, single_mul_apply,
      Matrix.conjTranspose_apply]
  have h1 : (∑ i : d, ∑ j : d, L i i * star (L j j)) = (‖L.trace‖ ^ 2 : ℂ) := by
    calc
      ∑ i : d, ∑ j : d, L i i * star (L j j)
        = (∑ i : d, L i i) * ∑ j : d, star (L j j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ = L.trace * star L.trace := by simp [Matrix.trace, Matrix.diag_apply, star_sum]
      _ = (‖L.trace‖ ^ 2 : ℂ) := by rw [Complex.star_def, Complex.mul_conj']
  have h2 : (∑ _i : d, ∑ j : d, (Lᴴ * L) j j) = (Fintype.card d : ℂ) * (Lᴴ * L).trace := by
    simp [Matrix.trace, Matrix.diag_apply]
  have h3 : (∑ i : d, ∑ _j : d, (Lᴴ * L) i i) = (Fintype.card d : ℂ) * (Lᴴ * L).trace := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rfl
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [h1]
  have h4 :
      (∑ i : d, ∑ j : d, (1 / 2 : ℂ) * ((Lᴴ * L) i i + (Lᴴ * L) j j)) =
        (1 / 2 : ℂ) * ((Fintype.card d : ℂ) * (Lᴴ * L).trace +
          (Fintype.card d : ℂ) * (Lᴴ * L).trace) := by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, h3, h2]
  rw [h4]
  ring

private lemma conj_unitary_dissipatorTerm (U : Matrix.unitaryGroup d ℂ) (L ρ : Matrix d d ℂ) :
    (U : Matrix d d ℂ)ᴴ * dissipatorTerm L ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ) *
        (U : Matrix d d ℂ) =
      dissipatorTerm ((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ)) ρ := by
  have hUU : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2]
  have hUU' : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
  have hLL :
      ((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ))ᴴ *
          ((U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ)) =
        (U : Matrix d d ℂ)ᴴ * (Lᴴ * L) * (U : Matrix d d ℂ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix d d ℂ) (U : Matrix d d ℂ)ᴴ, hUU, Matrix.one_mul]
  rw [dissipatorTerm_def, dissipatorTerm_def, hLL]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hA :
      (U : Matrix d d ℂ)ᴴ * (L * ((U : Matrix d d ℂ) * (ρ * ((U : Matrix d d ℂ)ᴴ *
        (Lᴴ * (U : Matrix d d ℂ)))))) =
        (U : Matrix d d ℂ)ᴴ * L * (U : Matrix d d ℂ) * ρ *
          ((U : Matrix d d ℂ)ᴴ * Lᴴ * (U : Matrix d d ℂ)) := by
    simp only [Matrix.mul_assoc]
  have hB :
      (U : Matrix d d ℂ)ᴴ * (Lᴴ * (L * ((U : Matrix d d ℂ) * (ρ * ((U : Matrix d d ℂ)ᴴ *
        (U : Matrix d d ℂ)))))) =
        (U : Matrix d d ℂ)ᴴ * (Lᴴ * L) * (U : Matrix d d ℂ) * ρ := by
    rw [hUU', Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hC :
      (U : Matrix d d ℂ)ᴴ * ((U : Matrix d d ℂ) * (ρ * ((U : Matrix d d ℂ)ᴴ *
        (Lᴴ * (L * (U : Matrix d d ℂ)))))) =
        ρ * ((U : Matrix d d ℂ)ᴴ * (Lᴴ * L) * (U : Matrix d d ℂ)) := by
    rw [← Matrix.mul_assoc (U : Matrix d d ℂ)ᴴ (U : Matrix d d ℂ), hUU', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [hA, hB, hC]
  simp only [Matrix.mul_assoc]

/-- Exact derivative at `γ = 0` of `Matrix.processFidelity` for the trace-preserving Lindblad
semigroup `expLindbladPropagator H γ L t` relative to `unitaryEvolUnitary hH t`. -/
theorem hasDerivAt_processFidelity_expLindbladPropagator {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt
      (fun γ ↦ Matrix.processFidelity (expLindbladPropagator H γ L t)
        (unitaryEvolUnitary hH t))
      (-(t * quditProcessSlope L)) 0 := by
  rcases isEmpty_or_nonempty d with hempty | hne
  · have hslope : quditProcessSlope L = 0 := by simp [quditProcessSlope_def]
    have hfun :
        (fun γ ↦ Matrix.processFidelity (expLindbladPropagator H γ L t)
          (unitaryEvolUnitary hH t)) = fun _ ↦ (0 : ℝ) := by
      funext γ
      simp [Matrix.processFidelity_def]
    rw [hfun, hslope, mul_zero, neg_zero]
    exact hasDerivAt_const 0 (0 : ℝ)
  · let +nondep : NormedAlgebra ℚ (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) := .restrictScalars ℚ ℂ _
    let U := unitaryEvolUnitary hH t
    let Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := t • hamiltonianMap H
    let Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := t • dissipatorOp L
    have hexp_eq (γ : ℝ) :
        expLindbladPropagator H γ L t = expLinearMap (Φ + γ • Ψ) := by
      rw [expLindbladPropagator_def]
      congr 1
      ext1 ρ
      ext i j
      simp only [Φ, Ψ, LinearMap.add_apply, LinearMap.smul_apply, lindbladGenerator_apply,
        dissipatorOp_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [Complex.real_smul]
      ring
    have hcont_mat (i j : d) :
        Continuous (fun s : ℝ ↦
          expLinearMap ((1 - s) • Φ)
            (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ))))) := by
      have h1 :
          Continuous (fun s : ℝ ↦ NormedSpace.exp ((1 - s) • Φ.toContinuousLinearMap)) :=
        NormedSpace.exp_continuous.comp
          (((continuous_const (y := (1 : ℝ))).sub continuous_id).smul
            (continuous_const (y := Φ.toContinuousLinearMap)))
      have h2 :
          Continuous (fun s : ℝ ↦
            Ψ.toContinuousLinearMap
              ((NormedSpace.exp (s • Φ.toContinuousLinearMap)) (Matrix.single i j (1 : ℂ)))) :=
        Ψ.toContinuousLinearMap.continuous.comp
          ((NormedSpace.exp_continuous.comp
            (continuous_id.smul (continuous_const (y := Φ.toContinuousLinearMap)))).clm_apply
            continuous_const)
      have heq :
          (fun s : ℝ ↦
              expLinearMap ((1 - s) • Φ)
                (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ))))) =
            fun s : ℝ ↦
              (NormedSpace.exp ((1 - s) • Φ.toContinuousLinearMap))
                (Ψ.toContinuousLinearMap
                  ((NormedSpace.exp (s • Φ.toContinuousLinearMap))
                    (Matrix.single i j (1 : ℂ)))) := by
        funext s
        have ha : ((1 - s) • Φ).toContinuousLinearMap = (1 - s) • Φ.toContinuousLinearMap := by
          ext1 x; simp
        have hb : (s • Φ).toContinuousLinearMap = s • Φ.toContinuousLinearMap := by
          ext1 x; simp
        simp only [expLinearMap_def, ha, hb]
        rfl
      rw [heq]
      exact h1.clm_apply h2
    have hint_ij (i j : d) :
        IntervalIntegrable
          (fun s : ℝ ↦
            expLinearMap ((1 - s) • Φ)
              (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))))
          volume 0 1 :=
      (hcont_mat i j).intervalIntegrable 0 1
    let evalIJ (i j : d) : Matrix d d ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X ↦ ((U : Matrix d d ℂ)ᴴ * X * (U : Matrix d d ℂ)) i j
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp }
    have h_entry (i j : d) :
        HasDerivAt
          (fun γ ↦
            ((U : Matrix d d ℂ)ᴴ * expLindbladPropagator H γ L t (Matrix.single i j (1 : ℂ)) *
              (U : Matrix d d ℂ)) i j)
          (∫ s in (0 : ℝ)..1,
            ((U : Matrix d d ℂ)ᴴ *
              expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix d d ℂ)) i j)
          0 := by
      have hd0 := hasDerivAt_expLinearMap_perturbation Φ Ψ (Matrix.single i j (1 : ℂ))
      have hd1 :
          HasDerivAt
            (fun γ ↦ expLindbladPropagator H γ L t (Matrix.single i j (1 : ℂ)))
            (∫ s in (0 : ℝ)..1,
              expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))))
            0 :=
        hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun γ ↦ by
          simp only [hexp_eq])
      have hd2 :=
        ((evalIJ i j).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd1
      have hcomm := (evalIJ i j).toContinuousLinearMap.intervalIntegral_comp_comm (hint_ij i j)
      change HasDerivAt
        (fun γ ↦ ((evalIJ i j).toContinuousLinearMap.restrictScalars ℝ)
          (expLindbladPropagator H γ L t (Matrix.single i j (1 : ℂ))))
        _ 0 at hd2
      refine hd2.congr_deriv ?_
      change (evalIJ i j).toContinuousLinearMap
        (∫ s in (0 : ℝ)..1,
          expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ))))) = _
      rw [← hcomm]
      rfl
    have h_integrand_eq (i j : d) (s : ℝ) :
        ((U : Matrix d d ℂ)ᴴ *
          expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))) *
          (U : Matrix d d ℂ)) i j =
          ((t : ℂ) • dissipatorTerm
            ((unitaryEvolUnitary hH (s * t) : Matrix d d ℂ)ᴴ * L *
              (unitaryEvolUnitary hH (s * t) : Matrix d d ℂ))
            (Matrix.single i j (1 : ℂ))) i j := by
      have hs1 : s • Φ = (s * t) • hamiltonianMap H := by
        ext1 x
        simp only [Φ, LinearMap.smul_apply]
        rw [smul_smul]
      have hs2 : (1 - s) • Φ = ((1 - s) * t) • hamiltonianMap H := by
        ext1 x
        simp only [Φ, LinearMap.smul_apply]
        rw [smul_smul]
      rw [hs1, hs2, expLinearMap_hamiltonianMap_eq_unitaryChannel hH,
        expLinearMap_hamiltonianMap_eq_unitaryChannel hH]
      simp only [Ψ, LinearMap.smul_apply, dissipatorOp_apply, Matrix.unitaryChannel_apply,
        Matrix.smul_mul, Matrix.mul_smul]
      have hL :
          (U : Matrix d d ℂ)ᴴ * unitaryEvol H ((1 - s) * t) =
            (unitaryEvolUnitary hH (s * t) : Matrix d d ℂ)ᴴ := by
        simp only [U, coe_unitaryEvolUnitary, unitaryEvol_conjTranspose_of_isHermitian hH,
          ← unitaryEvol_add]
        ring_nf
      have hR :
          (unitaryEvol H ((1 - s) * t))ᴴ * (U : Matrix d d ℂ) =
            (unitaryEvolUnitary hH (s * t) : Matrix d d ℂ) := by
        simp only [U, coe_unitaryEvolUnitary, unitaryEvol_conjTranspose_of_isHermitian hH,
          ← unitaryEvol_add]
        ring_nf
      have h1 :
          (U : Matrix d d ℂ)ᴴ *
              (unitaryEvol H ((1 - s) * t) *
                dissipatorTerm L
                  (unitaryEvol H (s * t) * Matrix.single i j (1 : ℂ) * (unitaryEvol H (s * t))ᴴ) *
                (unitaryEvol H ((1 - s) * t))ᴴ) *
              (U : Matrix d d ℂ) =
            ((U : Matrix d d ℂ)ᴴ * unitaryEvol H ((1 - s) * t)) *
              dissipatorTerm L
                (unitaryEvol H (s * t) * Matrix.single i j (1 : ℂ) * (unitaryEvol H (s * t))ᴴ) *
              ((unitaryEvol H ((1 - s) * t))ᴴ * (U : Matrix d d ℂ)) := by
        simp only [Matrix.mul_assoc]
      change (t • ((U : Matrix d d ℂ)ᴴ *
          (unitaryEvol H ((1 - s) * t) *
            dissipatorTerm L
              (unitaryEvol H (s * t) * Matrix.single i j (1 : ℂ) * (unitaryEvol H (s * t))ᴴ) *
            (unitaryEvol H ((1 - s) * t))ᴴ) *
          (U : Matrix d d ℂ))) i j = _
      rw [h1, hL, hR]
      have hconj := conj_unitary_dissipatorTerm (unitaryEvolUnitary hH (s * t)) L
        (Matrix.single i j (1 : ℂ))
      simp only [coe_unitaryEvolUnitary] at hconj ⊢
      rw [hconj, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul]
      rfl
    have hint_f (i j : d) :
        IntervalIntegrable
          (fun s : ℝ ↦
            ((U : Matrix d d ℂ)ᴴ *
              expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix d d ℂ)) i j)
          volume 0 1 :=
      ((evalIJ i j).toContinuousLinearMap.continuous.comp (hcont_mat i j)).intervalIntegrable 0 1
    have h_sum :
        HasDerivAt
          (fun γ ↦ ∑ i : d, ∑ j : d,
            ((U : Matrix d d ℂ)ᴴ * expLindbladPropagator H γ L t (Matrix.single i j (1 : ℂ)) *
              (U : Matrix d d ℂ)) i j)
          ((t : ℂ) * ((‖L.trace‖ ^ 2 : ℂ) - (Fintype.card d : ℂ) * (Lᴴ * L).trace))
          0 := by
      have hs := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ h_entry i j
      refine hs.congr_deriv ?_
      have hint_inner (i : d) :
          (∑ j : d, ∫ s in (0 : ℝ)..1,
            ((U : Matrix d d ℂ)ᴴ *
              expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix d d ℂ)) i j) =
            ∫ s in (0 : ℝ)..1, ∑ j : d,
              ((U : Matrix d d ℂ)ᴴ *
                expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))) *
                (U : Matrix d d ℂ)) i j :=
        (intervalIntegral.integral_finsetSum fun j _ ↦ hint_f i j).symm
      have hint_row (i : d) :
          IntervalIntegrable
            (fun s : ℝ ↦ ∑ j : d,
              ((U : Matrix d d ℂ)ᴴ *
                expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))) *
                (U : Matrix d d ℂ)) i j)
            volume 0 1 :=
        (continuous_finsetSum Finset.univ fun j _ ↦
          (evalIJ i j).toContinuousLinearMap.continuous.comp (hcont_mat i j)).intervalIntegrable
          0 1
      have hint_outer :
          (∑ i : d, ∫ s in (0 : ℝ)..1, ∑ j : d,
            ((U : Matrix d d ℂ)ᴴ *
              expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix d d ℂ)) i j) =
            ∫ s in (0 : ℝ)..1, ∑ i : d, ∑ j : d,
              ((U : Matrix d d ℂ)ᴴ *
                expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))) *
                (U : Matrix d d ℂ)) i j :=
        (intervalIntegral.integral_finsetSum fun i _ ↦ hint_row i).symm
      simp_rw [hint_inner]
      rw [hint_outer]
      have h_integrand_sum (s : ℝ) :
          (∑ i : d, ∑ j : d,
            ((U : Matrix d d ℂ)ᴴ *
              expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) (Matrix.single i j (1 : ℂ)))) *
              (U : Matrix d d ℂ)) i j) =
            (t : ℂ) * ((‖L.trace‖ ^ 2 : ℂ) - (Fintype.card d : ℂ) * (Lᴴ * L).trace) := by
        simp_rw [h_integrand_eq _ _ s, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          trace_dissipatorTerm_single_sum]
        let V := unitaryEvolUnitary hH (s * t)
        have hVV : (V : Matrix d d ℂ) * (V : Matrix d d ℂ)ᴴ = 1 := by
          rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem V.2]
        have htrL : ((V : Matrix d d ℂ)ᴴ * L * (V : Matrix d d ℂ)).trace = L.trace :=
          trace_conj_mul_unitary V L
        have htrLL :
            (((V : Matrix d d ℂ)ᴴ * L * (V : Matrix d d ℂ))ᴴ *
              ((V : Matrix d d ℂ)ᴴ * L * (V : Matrix d d ℂ))).trace = (Lᴴ * L).trace := by
          have heq :
              ((V : Matrix d d ℂ)ᴴ * L * (V : Matrix d d ℂ))ᴴ *
                  ((V : Matrix d d ℂ)ᴴ * L * (V : Matrix d d ℂ)) =
                (V : Matrix d d ℂ)ᴴ * (Lᴴ * L) * (V : Matrix d d ℂ) := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (V : Matrix d d ℂ) (V : Matrix d d ℂ)ᴴ, hVV, Matrix.one_mul]
          rw [heq, trace_conj_mul_unitary V (Lᴴ * L)]
        rw [htrL, htrLL]
      simp_rw [h_integrand_sum]
      simp [intervalIntegral.integral_const]
    have h_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h_sum
    have h_pf := h_re.const_mul (((Fintype.card d : ℝ) ^ 2)⁻¹)
    refine h_pf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun γ ↦ ?_) |>.congr_deriv ?_
    · rw [Matrix.processFidelity_def]
      rfl
    · have htr_re :
          Complex.re ((t : ℂ) * ((‖L.trace‖ ^ 2 : ℂ) - (Fintype.card d : ℂ) * (Lᴴ * L).trace)) =
            t * (‖L.trace‖ ^ 2 - (Fintype.card d : ℝ) * RCLike.re (Lᴴ * L).trace) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, RCLike.re_to_complex]
      have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      change ((Fintype.card d : ℝ) ^ 2)⁻¹ *
          Complex.re ((t : ℂ) * ((‖L.trace‖ ^ 2 : ℂ) - (Fintype.card d : ℂ) * (Lᴴ * L).trace)) =
          -(t * quditProcessSlope L)
      rw [htr_re, quditProcessSlope_def]
      field_simp [hd]
      ring

/-- Exact derivative at `γ = 0` of the average gate infidelity of the trace-preserving Lindblad
semigroup `expLindbladPropagator H γ L t` relative to `unitaryEvolUnitary hH t`. -/
theorem hasDerivAt_averageGateInfidelity_unitaryEvol {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt
      (fun γ ↦ 1 - Matrix.averageGateFidelity (expLindbladPropagator H γ L t)
        (unitaryEvolUnitary hH t))
      (t * quditAGISlope L) 0 := by
  rcases isEmpty_or_nonempty d with hempty | hne
  · have hslope : quditAGISlope L = 0 := by simp [quditAGISlope_def]
    have hfun :
        (fun γ ↦ 1 - Matrix.averageGateFidelity (expLindbladPropagator H γ L t)
          (unitaryEvolUnitary hH t)) = fun _ ↦ (1 : ℝ) := by
      funext γ
      simp [Matrix.averageGateFidelity_def, not_nonempty_iff.mpr hempty]
    rw [hfun, hslope, mul_zero]
    exact hasDerivAt_const 0 (1 : ℝ)
  · have hdp1 : (Fintype.card d : ℝ) + 1 ≠ 0 := by positivity
    have hpf := (hasDerivAt_processFidelity_expLindbladPropagator hH L t).const_sub (1 : ℝ)
    have hmul := hpf.const_mul ((Fintype.card d : ℝ) / ((Fintype.card d : ℝ) + 1))
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun γ ↦ ?_) |>.congr_deriv ?_
    · have hhor :=
        (isTracePreservingMap_expLindbladPropagator H γ L t).horodecki_averageGateFidelity
          (unitaryEvolUnitary hH t)
      field_simp [hdp1] at hhor ⊢
      linarith
    · rw [neg_neg]
      have hhor_slope :
          (Fintype.card d : ℝ) / ((Fintype.card d : ℝ) + 1) * quditProcessSlope L =
            quditAGISlope L := by
        rw [div_mul_eq_mul_div, horodecki_slope_relation L]
        field_simp [hdp1]
      calc
        (Fintype.card d : ℝ) / ((Fintype.card d : ℝ) + 1) * (t * quditProcessSlope L)
          = t * ((Fintype.card d : ℝ) / ((Fintype.card d : ℝ) + 1) * quditProcessSlope L) := by
              ring
        _ = t * quditAGISlope L := by rw [hhor_slope]

/-- Exact derivative at `γ = 0` of the average gate infidelity of the zero-Hamiltonian
trace-preserving Lindblad semigroup `expLindbladPropagator 0 γ L t` relative to the identity gate
`1`. -/
theorem hasDerivAt_averageGateInfidelity_zero_ham (L : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (fun γ ↦ 1 - Matrix.averageGateFidelity (expLindbladPropagator 0 γ L t) 1)
      (t * quditAGISlope L) 0 := by
  have hzero : unitaryEvolUnitary (Matrix.isHermitian_zero (n := d) (α := ℂ)) t = 1 := by
    ext i j
    simp [coe_unitaryEvolUnitary, unitaryEvol_def]
  simpa only [hzero] using
    hasDerivAt_averageGateInfidelity_unitaryEvol
      (Matrix.isHermitian_zero (n := d) (α := ℂ)) L t

/-- Shifting a collapse operator `L ↦ L - μ • 1` modifies `dissipatorTerm` solely by a
Hamiltonian commutator `hamiltonianMap H_shift` with explicit Hermitian `H_shift`. -/
theorem dissipatorTerm_sub_smul_one (μ : ℂ) (L ρ : Matrix d d ℂ) :
    dissipatorTerm (L - μ • (1 : Matrix d d ℂ)) ρ =
      dissipatorTerm L ρ +
        hamiltonianMap ((Complex.I * μ / 2) • Lᴴ - (Complex.I * star μ / 2) • L) ρ := by
  have hct : (L - μ • (1 : Matrix d d ℂ))ᴴ = Lᴴ - star μ • (1 : Matrix d d ℂ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  rw [dissipatorTerm_def, dissipatorTerm_def, hct, hamiltonianMap_apply]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_sub, smul_smul]
  have h1 : -Complex.I * (Complex.I * μ / 2) = μ / 2 := by
    rw [mul_div_assoc', ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have h2 : -Complex.I * (Complex.I * star μ / 2) = star μ / 2 := by
    rw [mul_div_assoc', ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [h1, h2]
  have hhalf1 : (1 / 2 : ℂ) * μ = μ / 2 := by ring
  have hhalf2 : (1 / 2 : ℂ) * star μ = star μ / 2 := by ring
  have hcomm : star μ * μ = μ * star μ := mul_comm _ _
  rw [hhalf1, hhalf2, hcomm]
  module

/-- Manzano (2020) traceless shift identity: shifting `L` to its traceless part
`L - (Tr(L) / |d|) • 1` alters `dissipatorTerm` only by a Hermitian Hamiltonian commutator. -/
theorem dissipatorTerm_sub_trace_smul_one (L : Matrix d d ℂ) :
    ∃ H_shift : Matrix d d ℂ, H_shift.IsHermitian ∧ ∀ ρ : Matrix d d ℂ,
      dissipatorTerm (L - (L.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ)) ρ =
        dissipatorTerm L ρ + hamiltonianMap H_shift ρ := by
  let μ : ℂ := L.trace / (Fintype.card d : ℂ)
  let H_shift : Matrix d d ℂ := (Complex.I * μ / 2) • Lᴴ - (Complex.I * star μ / 2) • L
  refine ⟨H_shift, ?_, fun ρ ↦ dissipatorTerm_sub_smul_one μ L ρ⟩
  rw [Matrix.IsHermitian]
  simp only [H_shift, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose]
  have hs1 : star (Complex.I * μ / 2) = -(Complex.I * star μ / 2) := by
    rw [Complex.star_def, map_div₀, map_mul, Complex.conj_I, map_ofNat, neg_mul, neg_div]
  have hs2 : star (Complex.I * star μ / 2) = -(Complex.I * μ / 2) := by
    rw [Complex.star_def, map_div₀, map_mul, Complex.conj_I, map_ofNat, ← Complex.star_def,
      star_star, neg_mul, neg_div]
  rw [hs1, hs2, neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub]

/-- Full Lindblad generator gauge equivalence under the traceless shift
`L ↦ L - (Tr(L) / |d|) • 1`. -/
theorem lindbladGenerator_sub_trace_smul_one (H : Matrix d d ℂ) (γ : ℝ) (L : Matrix d d ℂ) :
    ∃ H_shift : Matrix d d ℂ, H_shift.IsHermitian ∧ ∀ ρ : Matrix d d ℂ,
      lindbladGenerator H γ L ρ =
        lindbladGenerator (H - (γ : ℂ) • H_shift) γ
          (L - (L.trace / (Fintype.card d : ℂ)) • (1 : Matrix d d ℂ)) ρ := by
  obtain ⟨H_shift, hHs, hd⟩ := dissipatorTerm_sub_trace_smul_one L
  refine ⟨H_shift, hHs, fun ρ ↦ ?_⟩
  simp only [lindbladGenerator_apply, hamiltonianMap_apply, hd ρ]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_sub]
  module

/-- Simplified AGI slope formula (`eq:avEquditsLsimp`) when `L` is traceless. -/
theorem quditAGISlope_eq_of_trace_eq_zero {α : Type*} [Fintype α] {L : Matrix α α ℂ}
    (hL : L.trace = 0) :
    quditAGISlope L = ((Fintype.card α : ℝ) + 1)⁻¹ * RCLike.re (Lᴴ * L).trace := by
  rw [quditAGISlope_def, hL, norm_zero, sq, mul_zero, mul_zero, sub_zero]

/-- Dimension-robustness bound: if `Re Tr(L^\dagger L) ≤ C`, then
`quditAGISlope L ≤ C / (|α| + 1)`. -/
theorem quditAGISlope_le_of_re_trace_le {α : Type*} [Fintype α] {L : Matrix α α ℂ} {C : ℝ}
    (hL : RCLike.re (Lᴴ * L).trace ≤ C) :
    quditAGISlope L ≤ C / ((Fintype.card α : ℝ) + 1) := by
  rw [quditAGISlope_def, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  have hnonneg : 0 ≤ (Fintype.card α : ℝ)⁻¹ * ‖L.trace‖ ^ 2 := by positivity
  linarith

end GeneralSingleQuditAGI

/-! ### 3. Spin-j channels, pairwise orthogonality, and orthogonal traceless additivity -/

section SpinChannels

private lemma sum_fin_cast (n : ℕ) :
    ∑ k : Fin n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      push_cast
      ring

private lemma sum_fin_cast_sq (n : ℕ) :
    ∑ k : Fin n, (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      push_cast
      ring

/-- The spin-`j` dephasing matrix `J_z` is traceless: `\mathrm{Tr}(J_z) = 0`. -/
@[simp]
theorem trace_spinJz (d : ℕ) : (spinJz d).trace = 0 := by
  have htr : (spinJz d).trace = ∑ k : Fin d, (((d : ℂ) - 1 - 2 * (k : ℂ)) / 2) := by
    simp [Matrix.trace, Matrix.diag_apply]
  have hrev :
      (∑ k : Fin d, (((d : ℂ) - 1 - 2 * (k : ℂ)) / 2)) =
        ∑ k : Fin d, (((d : ℂ) - 1 - 2 * ((Fin.rev k : Fin d) : ℂ)) / 2) :=
    (Equiv.sum_comp Fin.revPerm _).symm
  have hneg (k : Fin d) :
      (((d : ℂ) - 1 - 2 * ((Fin.rev k : Fin d) : ℂ)) / 2) =
        -(((d : ℂ) - 1 - 2 * (k : ℂ)) / 2) := by
    have hk : (k : ℕ) < d := k.isLt
    have hrev_nat : (Fin.rev k : ℕ) = d - 1 - (k : ℕ) := by
      rw [Fin.val_rev]
      omega
    have hrev_c : ((Fin.rev k : Fin d) : ℂ) = (d : ℂ) - 1 - (k : ℂ) := by
      rw [hrev_nat]
      have hd1 : 1 ≤ d := by omega
      have hle : (k : ℕ) ≤ d - 1 := by omega
      rw [Nat.cast_sub hle, Nat.cast_sub hd1, Nat.cast_one]
    rw [hrev_c]
    ring
  have h2 : 2 * (spinJz d).trace = 0 := by
    calc
      2 * (spinJz d).trace = (spinJz d).trace + (spinJz d).trace := by ring
      _ = (∑ k : Fin d, (((d : ℂ) - 1 - 2 * (k : ℂ)) / 2)) +
            ∑ k : Fin d, (((d : ℂ) - 1 - 2 * ((Fin.rev k : Fin d) : ℂ)) / 2) := by
            rw [htr]; nth_rw 2 [hrev]
      _ = ∑ k : Fin d,
            ((((d : ℂ) - 1 - 2 * (k : ℂ)) / 2) +
              (((d : ℂ) - 1 - 2 * ((Fin.rev k : Fin d) : ℂ)) / 2)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ _k : Fin d, (0 : ℂ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hneg k, add_neg_cancel]
      _ = 0 := Finset.sum_const_zero
  exact mul_eq_zero.mp h2 |>.resolve_left two_ne_zero

/-- Exact real Frobenius norm-square of `spinJz d`:
`\mathrm{Re}\,\mathrm{Tr}(J_z^\dagger J_z) = d (d^2 - 1) / 12`. -/
theorem re_trace_spinJz_conjTranspose_mul_self (d : ℕ) :
    RCLike.re ((spinJz d)ᴴ * spinJz d).trace = (d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 := by
  rw [(isHermitian_spinJz d).eq]
  have htr :
      (spinJz d * spinJz d).trace =
        ∑ k : Fin d, (((((d : ℝ) - 1 - 2 * (k : ℝ)) / 2) ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, spinJz_apply, mul_ite, mul_zero,
      ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]; push_cast; ring
    · intro j _ hjk; simp [hjk]
    · simp
  rw [htr, ← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
  have hexp :
      (∑ k : Fin d, (((d : ℝ) - 1 - 2 * (k : ℝ)) / 2) ^ 2) =
        (1 / 4 : ℝ) *
          ((d : ℝ) * ((d : ℝ) - 1) ^ 2 - 4 * ((d : ℝ) - 1) * (∑ k : Fin d, (k : ℝ)) +
            4 * ∑ k : Fin d, (k : ℝ) ^ 2) := by
    have hterm (k : Fin d) :
        (((d : ℝ) - 1 - 2 * (k : ℝ)) / 2) ^ 2 =
          (1 / 4 : ℝ) * (((d : ℝ) - 1) ^ 2 - 4 * ((d : ℝ) - 1) * (k : ℝ) + 4 * (k : ℝ) ^ 2) := by
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hexp, sum_fin_cast, sum_fin_cast_sq]
  ring

/-- Exact complex trace square `\mathrm{Tr}(J_z^2) = d (d^2 - 1) / 12` (`apdx:puredephkraus`). -/
theorem trace_spinJz_sq (d : ℕ) :
    (spinJz d * spinJz d).trace = (d : ℂ) * ((d : ℂ) ^ 2 - 1) / 12 := by
  have h1 : (spinJz d * spinJz d).trace = ((spinJz d)ᴴ * spinJz d).trace := by
    rw [(isHermitian_spinJz d).eq]
  rw [h1, trace_conjTranspose_mul_self_eq_ofReal, re_trace_spinJz_conjTranspose_mul_self]
  push_cast
  ring

/-- Closed-form AGI slope for single-qudit spin-`j` dephasing (`eq:avEqudits`):
`quditAGISlope (spinJz d) = d (d - 1) / 12`. -/
theorem quditAGISlope_spinJz (d : ℕ) : quditAGISlope (spinJz d) = spinJzAGISlope d := by
  rw [quditAGISlope_eq_of_trace_eq_zero (trace_spinJz d), re_trace_spinJz_conjTranspose_mul_self,
    spinJzAGISlope_def, Fintype.card_fin]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd1]
  ring

/-- Exact appendix formula for `|\mathrm{Tr}(E_0)|^2` in pure dephasing (`eq:Error112`). -/
theorem normSq_trace_singleKrausOps_zero_spinJz (γ t : ℝ) (d : ℕ) :
    ‖(singleKrausOps γ t (spinJz d) 0).trace‖ ^ 2 =
      (d : ℝ) ^ 2 - (γ * t / 12) * (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) +
        (γ * t / 24) ^ 2 * (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) ^ 2 := by
  rw [normSq_trace_singleKrausOps_zero, re_trace_spinJz_conjTranspose_mul_self, Fintype.card_fin]
  ring

/-- First-order gate-independent average gate infidelity slope for the spin-`j` Kraus channel. -/
theorem hasDerivWithinAt_infidelity_singleTiltedKrausOps_spinJz {t : ℝ} (ht : 0 ≤ t) (d : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    HasDerivWithinAt
      (fun γ ↦ 1 - Matrix.averageGateFidelity
        (Matrix.krausChannel (singleTiltedKrausOps γ t (spinJz d) U)) U)
      (t * spinJzAGISlope d) (Set.Ici 0) 0 := by
  rw [← quditAGISlope_spinJz]
  exact hasDerivWithinAt_infidelity_singleTiltedKrausOps ht (spinJz d) U

/-- Exact derivative at `γ = 0` of the TP Lindblad semigroup AGI for spin-`j` dephasing (`J_z`). -/
theorem hasDerivAt_averageGateInfidelity_zero_ham_spinJz (d : ℕ) (t : ℝ) :
    HasDerivAt
      (fun γ ↦ 1 - Matrix.averageGateFidelity (expLindbladPropagator 0 γ (spinJz d) t) 1)
      (t * spinJzAGISlope d) 0 := by
  rw [← quditAGISlope_spinJz]
  exact hasDerivAt_averageGateInfidelity_zero_ham (spinJz d) t

/-- The spin-`j` raising operator `J_+` is traceless: `\mathrm{Tr}(J_+) = 0`. -/
@[simp]
theorem trace_spinJPlus (d : ℕ) : (spinJPlus d).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, spinJPlus_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp

/-- The spin-`j` component `J_x` is traceless: `\mathrm{Tr}(J_x) = 0`. -/
@[simp]
theorem trace_spinJx (d : ℕ) : (spinJx d).trace = 0 := by
  rw [spinJx_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose,
    trace_spinJPlus, star_zero, add_zero, smul_zero]

/-- The spin-`j` component `J_y` is traceless: `\mathrm{Tr}(J_y) = 0`. -/
@[simp]
theorem trace_spinJy (d : ℕ) : (spinJy d).trace = 0 := by
  rw [spinJy_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose,
    trace_spinJPlus, star_zero, sub_zero, smul_zero]

private lemma spinJPlus_mul_spinJPlus_trace (d : ℕ) :
    (spinJPlus d * spinJPlus d).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, spinJPlus_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : (i : ℕ) + 1 = (k : ℕ)
  · have h2 : (k : ℕ) + 1 ≠ (i : ℕ) := by omega
    simp [h2]
  · simp [h1]

private lemma trace_conjTranspose_mul_symm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (Bᴴ * A).trace = star ((Aᴴ * B).trace) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma conjTranspose_spinJPlus_mul_conjTranspose_trace (d : ℕ) :
    ((spinJPlus d)ᴴ * (spinJPlus d)ᴴ).trace = 0 := by
  rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, spinJPlus_mul_spinJPlus_trace,
    star_zero]

private lemma trace_diagonal_mul_zero_diag {n : ℕ} (f : Fin n → ℂ)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : ∀ i : Fin n, M i i = 0) :
    (Matrix.diagonal f * M).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [hM i]
  · intro k _ hk; simp [hk.symm]
  · simp

/-- Hilbert–Schmidt orthogonality `\mathrm{Tr}(J_x^\dagger J_y) = 0`. -/
theorem spinJx_orth_spinJy (d : ℕ) : ((spinJx d)ᴴ * spinJy d).trace = 0 := by
  rw [(isHermitian_spinJx d).eq, spinJx_def, spinJy_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.trace_add, Matrix.trace_sub, spinJPlus_mul_spinJPlus_trace,
    conjTranspose_spinJPlus_mul_conjTranspose_trace,
    Matrix.trace_mul_comm (spinJPlus d) (spinJPlus d)ᴴ]
  ring

/-- Hilbert–Schmidt orthogonality `\mathrm{Tr}(J_x^\dagger J_z) = 0`. -/
theorem spinJx_orth_spinJz (d : ℕ) : ((spinJx d)ᴴ * spinJz d).trace = 0 := by
  have hdiag : ∀ i : Fin d, spinJx d i i = 0 := fun i ↦ by
    simp [spinJx_def]
  have hzx : ((spinJz d)ᴴ * spinJx d).trace = 0 := by
    rw [(isHermitian_spinJz d).eq, spinJz_def]
    exact trace_diagonal_mul_zero_diag _ hdiag
  rw [trace_conjTranspose_mul_symm (spinJz d) (spinJx d), hzx, star_zero]

/-- Hilbert–Schmidt orthogonality `\mathrm{Tr}(J_y^\dagger J_z) = 0`. -/
theorem spinJy_orth_spinJz (d : ℕ) : ((spinJy d)ᴴ * spinJz d).trace = 0 := by
  have hdiag : ∀ i : Fin d, spinJy d i i = 0 := fun i ↦ by
    simp [spinJy_def]
  have hzy : ((spinJz d)ᴴ * spinJy d).trace = 0 := by
    rw [(isHermitian_spinJz d).eq, spinJz_def]
    exact trace_diagonal_mul_zero_diag _ hdiag
  rw [trace_conjTranspose_mul_symm (spinJz d) (spinJy d), hzy, star_zero]

/-- Exact Frobenius norm-square of the raising operator `J_+`:
`\mathrm{Re}\,\mathrm{Tr}(J_+^\dagger J_+) = d (d^2 - 1) / 6`. -/
theorem re_trace_spinJPlus_conjTranspose_mul_self (d : ℕ) :
    RCLike.re ((spinJPlus d)ᴴ * spinJPlus d).trace = (d : ℝ) * ((d : ℝ) ^ 2 - 1) / 6 := by
  rw [re_trace_conjTranspose_mul_self]
  have hrow (i : Fin d) :
      (∑ j : Fin d, ‖spinJPlus d i j‖ ^ 2) = ((i : ℝ) + 1) * ((d : ℝ) - 1 - (i : ℝ)) := by
    by_cases hlt : (i : ℕ) + 1 < d
    · let j₀ : Fin d := ⟨(i : ℕ) + 1, hlt⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [spinJPlus_apply, j₀, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        refine Real.sq_sqrt ?_
        have h1 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) ≤ (d : ℝ) - 1 - (i : ℝ) := by
          have : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hlt.le
          linarith
        exact mul_nonneg h1 h2
      · intro j _ hj
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [spinJPlus_apply, hne]
      · simp
    · have hid : (i : ℕ) + 1 = d := by omega
      have hsum0 : (∑ j : Fin d, ‖spinJPlus d i j‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
        simp [spinJPlus_apply, hne]
      have hd_eq : (d : ℝ) - 1 - (i : ℝ) = 0 := by
        have hidR : (i : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hid
        linarith
      rw [hsum0, hd_eq, mul_zero]
  simp_rw [hrow]
  have hexp :
      (∑ i : Fin d, ((i : ℝ) + 1) * ((d : ℝ) - 1 - (i : ℝ))) =
        (d : ℝ) * ((d : ℝ) - 1) + ((d : ℝ) - 2) * (∑ i : Fin d, (i : ℝ)) -
          ∑ i : Fin d, (i : ℝ) ^ 2 := by
    have hterm (i : Fin d) :
        ((i : ℝ) + 1) * ((d : ℝ) - 1 - (i : ℝ)) =
          ((d : ℝ) - 1) + ((d : ℝ) - 2) * (i : ℝ) - (i : ℝ) ^ 2 := by
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hexp, sum_fin_cast, sum_fin_cast_sq]
  ring

private lemma trace_spinJPlus_conjTranspose_mul_self (d : ℕ) :
    ((spinJPlus d)ᴴ * spinJPlus d).trace = (d : ℂ) * ((d : ℂ) ^ 2 - 1) / 6 := by
  rw [trace_conjTranspose_mul_self_eq_ofReal, re_trace_spinJPlus_conjTranspose_mul_self]
  push_cast
  ring

/-- Exact complex trace square `\mathrm{Tr}(J_x^2) = d (d^2 - 1) / 12`. -/
theorem trace_spinJx_sq (d : ℕ) :
    (spinJx d * spinJx d).trace = (d : ℂ) * ((d : ℂ) ^ 2 - 1) / 12 := by
  rw [spinJx_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, spinJPlus_mul_spinJPlus_trace,
    conjTranspose_spinJPlus_mul_conjTranspose_trace,
    Matrix.trace_mul_comm (spinJPlus d) (spinJPlus d)ᴴ,
    trace_spinJPlus_conjTranspose_mul_self]
  ring

/-- Exact complex trace square `\mathrm{Tr}(J_y^2) = d (d^2 - 1) / 12`. -/
theorem trace_spinJy_sq (d : ℕ) :
    (spinJy d * spinJy d).trace = (d : ℂ) * ((d : ℂ) ^ 2 - 1) / 12 := by
  rw [spinJy_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, spinJPlus_mul_spinJPlus_trace,
    conjTranspose_spinJPlus_mul_conjTranspose_trace,
    Matrix.trace_mul_comm (spinJPlus d) (spinJPlus d)ᴴ,
    trace_spinJPlus_conjTranspose_mul_self]
  have hI2 : -(Complex.I / 2) * -(Complex.I / 2) = -(1 / 4 : ℂ) := by
    calc
      -(Complex.I / 2) * -(Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
      _ = -(1 / 4 : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hI2]
  ring

/-- Exact real trace square `\mathrm{Re}\,\mathrm{Tr}(J_x^2) = d (d^2 - 1) / 12`. -/
theorem re_trace_spinJx_sq (d : ℕ) :
    RCLike.re (spinJx d * spinJx d).trace = (d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 := by
  rw [trace_spinJx_sq]
  have hcast :
      (d : ℂ) * ((d : ℂ) ^ 2 - 1) / 12 = (((d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, RCLike.re_to_complex, Complex.ofReal_re]

/-- Exact real trace square `\mathrm{Re}\,\mathrm{Tr}(J_y^2) = d (d^2 - 1) / 12`. -/
theorem re_trace_spinJy_sq (d : ℕ) :
    RCLike.re (spinJy d * spinJy d).trace = (d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 := by
  rw [trace_spinJy_sq]
  have hcast :
      (d : ℂ) * ((d : ℂ) ^ 2 - 1) / 12 = (((d : ℝ) * ((d : ℝ) ^ 2 - 1) / 12 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, RCLike.re_to_complex, Complex.ofReal_re]

/-- Additivity of `quditAGISlope` for pairwise Hilbert–Schmidt orthogonal traceless collapse
operators (`\mathrm{Tr}(l_k) = 0` and `\mathrm{Tr}(l_j^\dagger l_k) = 0` for `j ≠ k`). -/
theorem quditAGISlope_sum_of_orthogonal_traceless {α ι : Type*} [Fintype α] [Fintype ι]
    {l : ι → Matrix α α ℂ} (htr : ∀ k : ι, (l k).trace = 0)
    (horth : ∀ j k : ι, j ≠ k → ((l j)ᴴ * l k).trace = 0) :
    quditAGISlope (∑ k : ι, l k) = ∑ k : ι, quditAGISlope (l k) := by
  have hsum_tr : (∑ k : ι, l k).trace = 0 := by
    rw [Matrix.trace_sum]
    exact Finset.sum_eq_zero fun k _ ↦ htr k
  have hprod_tr :
      ((∑ k : ι, l k)ᴴ * ∑ k : ι, l k).trace = ∑ k : ι, ((l k)ᴴ * l k).trace := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single j]
    · intro k _ hkj
      exact horth j k hkj.symm
    · simp
  rw [quditAGISlope_eq_of_trace_eq_zero hsum_tr, hprod_tr, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quditAGISlope_eq_of_trace_eq_zero (htr k)]

/-- Exact AGI slope for spin-`j` `J_x` noise (`d (d - 1) / 12`). -/
theorem quditAGISlope_spinJx (d : ℕ) : quditAGISlope (spinJx d) = spinJzAGISlope d := by
  rw [quditAGISlope_eq_of_trace_eq_zero (trace_spinJx d), (isHermitian_spinJx d).eq,
    re_trace_spinJx_sq, spinJzAGISlope_def, Fintype.card_fin]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd1]
  ring

/-- Exact AGI slope for spin-`j` `J_y` noise (`d (d - 1) / 12`). -/
theorem quditAGISlope_spinJy (d : ℕ) : quditAGISlope (spinJy d) = spinJzAGISlope d := by
  rw [quditAGISlope_eq_of_trace_eq_zero (trace_spinJy d), (isHermitian_spinJy d).eq,
    re_trace_spinJy_sq, spinJzAGISlope_def, Fintype.card_fin]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd1]
  ring

/-- Exact AGI slope for spin-`j` raising / amplitude-damping noise `J_+ = J_x + i J_y`
(`d (d - 1) / 6 = 2 * spinJzAGISlope d`), proved via orthogonal traceless additivity. -/
theorem quditAGISlope_spinJPlus (d : ℕ) :
    quditAGISlope (spinJPlus d) = 2 * spinJzAGISlope d := by
  let l : Fin 2 → Matrix (Fin d) (Fin d) ℂ :=
    fun k ↦ if k = 0 then spinJx d else Complex.I • spinJy d
  have hl0 : l 0 = spinJx d := by simp [l]
  have hl1 : l 1 = Complex.I • spinJy d := by simp [l]
  have hsum : ∑ k : Fin 2, l k = spinJPlus d := by
    rw [Fin.sum_univ_two, hl0, hl1, spinJx_add_I_smul_spinJy]
  have htr : ∀ k : Fin 2, (l k).trace = 0 := by
    intro k
    fin_cases k
    · simp [l]
    · simp [l]
  have horth : ∀ j k : Fin 2, j ≠ k → ((l j)ᴴ * l k).trace = 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simp [l, spinJx_orth_spinJy]
    · have hyx : ((spinJy d)ᴴ * spinJx d).trace = 0 := by
        rw [trace_conjTranspose_mul_symm (spinJx d) (spinJy d), spinJx_orth_spinJy, star_zero]
      simp [l, Matrix.conjTranspose_smul, hyx]
    · exact absurd rfl hjk
  rw [← hsum, quditAGISlope_sum_of_orthogonal_traceless htr horth, Fin.sum_univ_two, hl0, hl1,
    quditAGISlope_smul, Complex.norm_I, one_pow, one_mul, quditAGISlope_spinJx,
    quditAGISlope_spinJy]
  ring

/-- Exact AGI slope for combined isotropic noise `J_x + J_y + J_z`
(`d (d - 1) / 4 = 3 * spinJzAGISlope d`), proved via orthogonal traceless additivity. -/
theorem quditAGISlope_spinJx_add_spinJy_add_spinJz (d : ℕ) :
    quditAGISlope (spinJx d + spinJy d + spinJz d) = 3 * spinJzAGISlope d := by
  let l : Fin 3 → Matrix (Fin d) (Fin d) ℂ := ![spinJx d, spinJy d, spinJz d]
  have hsum : ∑ k : Fin 3, l k = spinJx d + spinJy d + spinJz d := by
    rw [Fin.sum_univ_three]
    simp [l, add_assoc]
  have htr : ∀ k : Fin 3, (l k).trace = 0 := by
    intro k
    fin_cases k <;> simp [l]
  have hsym_orth {A B : Matrix (Fin d) (Fin d) ℂ} (hAB : (Aᴴ * B).trace = 0) :
      (Bᴴ * A).trace = 0 := by
    rw [trace_conjTranspose_mul_symm A B, hAB, star_zero]
  have horth : ∀ j k : Fin 3, j ≠ k → ((l j)ᴴ * l k).trace = 0 := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hjk
      | exact spinJx_orth_spinJy d
      | exact spinJx_orth_spinJz d
      | exact spinJy_orth_spinJz d
      | exact hsym_orth (spinJx_orth_spinJy d)
      | exact hsym_orth (spinJx_orth_spinJz d)
      | exact hsym_orth (spinJy_orth_spinJz d)
  rw [← hsum, quditAGISlope_sum_of_orthogonal_traceless htr horth, Fin.sum_univ_three]
  simp [l, quditAGISlope_spinJx, quditAGISlope_spinJy, quditAGISlope_spinJz]
  ring

end SpinChannels

end Papers.arxiv_2302_04543
