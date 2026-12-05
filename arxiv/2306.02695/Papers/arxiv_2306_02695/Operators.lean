module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, J. M. Isidro,
   Rudranil Roy, "Thermality of the zero-point length and gravitational selfduality",
   arXiv:2306.02695 (v1), https://arxiv.org/abs/2306.02695v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.QuantumFidelity
public import PaperLib.Analysis.PositiveTrace
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2306_02695.Basic

import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# Harmonic Operators, Rank-One Diagonal Operators, and Partition Functions

This module builds the quantum-mechanical operators ($Q$, $Q^2$, $H$), bounded spectral diagonal
operators `diagSumCLM` built from Mathlib's rank-one projections `InnerProductSpace.rankOne` (with
positivity, trace-class membership, canonical trace, and density-operator normalization), and the
complete, parity, and truncated oscillator partition functions (`zHo`, `zHoEven`, `zHoOdd`,
`zTrunc`) for `arXiv:2306.02695v1`.

## Main declarations

- `positionOp`, `positionSqOp`, `harmonicHamiltonian`: self-adjoint position operators $Q, Q^2$
  and harmonic Hamiltonian $H$ with eigenstate equation `H |n⟩ = (n + 1/2) ħ ω |n⟩` and
  position moments (`\ref{490}`).
- `diagSumCLM`, `isPositive_diagSumCLM_ofReal`, `nonneg_diagSumCLM_ofReal`,
  `mem_traceClass_diagSumCLM_ofReal`, `operatorTrace_diagSumCLM_ofReal`,
  `isDensityOperator_smul_diagSumCLM_ofReal`: norm-summable spectral diagonal operators
  `∑' n, μ n • InnerProductSpace.rankOne ℂ (b n) (b n)` and their trace-class / density-operator
  properties.
- `zHo`, `zHoEven`, `zHoOdd`, `zTrunc`: canonical partition functions, closed-form hyperbolic
  evaluations (`\ref{cientocatorce}`, `\ref{510}`, `\ref{doscientosveinte}`), and parity-tail
  splittings (`\ref{570}`, `\ref{576}`).

## Source correspondence

- `main.tex` (`arXiv:2306.02695v1`):
  - Section 1: `harmonicHamiltonian`, `harmonicHamiltonian_eigenstate`,
    `positionOp`, `positionSqOp`.
  - Section 2.1: `zHo_eq`, `zHoEven_eq`, `zHoOdd_eq`, `zTrunc_eq`,
    `zTrunc_eq_tsum_ite`.
  - Section 2.2.2: `inner_positionOp_eigenstate`, `inner_positionSqOp_eigenstate`.
  - Appendix 5.1: `zTrunc_eq_sub_even`, `zTrunc_eq_sub_odd`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2306_02695

/-! ### 1. Physical Hamiltonian $H$ and Position Operators $Q, Q^2$ -/

/-- Self-adjoint position operator $Q$ on `Lp ℂ 2 (volume : Measure ℝ)` acting by
`(Q f)(q) = q f(q)`. -/
def positionOp : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.l2MultOp (volume : Measure ℝ) (fun q : ℝ ↦ (q : ℂ))

/-- Self-adjoint squared position operator $Q^2$ on `Lp ℂ 2 (volume : Measure ℝ)` acting by
`(Q² f)(q) = q² f(q)`. -/
def positionSqOp : Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.l2MultOp (volume : Measure ℝ) (fun q : ℝ ↦ ((q ^ 2 : ℝ) : ℂ))

lemma isSelfAdjoint_positionOp : IsSelfAdjoint positionOp :=
  MeasureTheory.isSelfAdjoint_l2MultOp_ofReal (μ := volume) continuous_id.aemeasurable

lemma isSelfAdjoint_positionSqOp : IsSelfAdjoint positionSqOp :=
  MeasureTheory.isSelfAdjoint_l2MultOp_ofReal (μ := volume) (continuous_id.pow 2).aemeasurable

private lemma mul_sq_hermiteFunction (n : ℕ) (x : ℝ) :
    x ^ 2 * TauCeti.hermiteFunction n x =
      Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt (((n : ℝ) + 2) / 2) *
          TauCeti.hermiteFunction (n + 2) x +
        (((n : ℝ) + 1) / 2 + (n : ℝ) / 2) * TauCeti.hermiteFunction n x +
        Real.sqrt ((n : ℝ) / 2) * Real.sqrt (((n - 1 : ℕ) : ℝ) / 2) *
          TauCeti.hermiteFunction (n - 2) x := by
  have h0 := TauCeti.mul_hermiteFunction n x
  have hp := TauCeti.mul_hermiteFunction (n + 1) x
  have hm := TauCeti.mul_hermiteFunction (n - 1) x
  have h1 : x ^ 2 * TauCeti.hermiteFunction n x =
      Real.sqrt (((n : ℝ) + 1) / 2) * (x * TauCeti.hermiteFunction (n + 1) x) +
        Real.sqrt ((n : ℝ) / 2) * (x * TauCeti.hermiteFunction (n - 1) x) := by
    calc x ^ 2 * TauCeti.hermiteFunction n x
        = x * (x * TauCeti.hermiteFunction n x) := by ring
      _ = x * (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x +
            Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x) := by rw [h0]
      _ = _ := by ring
  rw [h1, hp, hm]
  rcases n with _ | n
  · simp only [Nat.cast_zero, zero_add, zero_div, Real.sqrt_zero, zero_mul, add_zero,
      Nat.zero_sub, mul_zero, Nat.cast_one, Nat.sub_self, show (1 + 1 : ℕ) = 2 from rfl]
    rw [mul_add, ← mul_assoc (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)),
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  · have hsub1 : n + 1 + 1 - 1 = n + 1 := rfl
    have hsub2 : n + 1 - 1 = n := rfl
    have hsub3 : n + 1 - 2 = n - 1 := by omega
    rw [hsub1, hsub2, hsub3]
    have ha1 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    have ha2 : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
    have ha3 : ((n + 1 + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 := by push_cast; ring
    have ha4 : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have ha5 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [ha1, ha2, ha3, ha4, ha5, show n + 1 + 2 = n + 3 from rfl]
    have hs1 : Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt (((n : ℝ) + 1) / 2) =
        ((n : ℝ) + 1) / 2 := Real.mul_self_sqrt (by positivity)
    have hs2 : Real.sqrt (((n : ℝ) + 2) / 2) * Real.sqrt (((n : ℝ) + 2) / 2) =
        ((n : ℝ) + 2) / 2 := Real.mul_self_sqrt (by positivity)
    calc Real.sqrt (((n : ℝ) + 2) / 2) *
          (Real.sqrt (((n : ℝ) + 3) / 2) * TauCeti.hermiteFunction (n + 3) x +
            Real.sqrt (((n : ℝ) + 2) / 2) * TauCeti.hermiteFunction (n + 1) x) +
          Real.sqrt (((n : ℝ) + 1) / 2) *
            (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x +
              Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x)
        = Real.sqrt (((n : ℝ) + 2) / 2) * Real.sqrt (((n : ℝ) + 3) / 2) *
              TauCeti.hermiteFunction (n + 3) x +
            (Real.sqrt (((n : ℝ) + 2) / 2) * Real.sqrt (((n : ℝ) + 2) / 2) +
              Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt (((n : ℝ) + 1) / 2)) *
              TauCeti.hermiteFunction (n + 1) x +
            Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt ((n : ℝ) / 2) *
              TauCeti.hermiteFunction (n - 1) x := by ring
      _ = _ := by rw [hs1, hs2]

lemma scaledHermiteEigenstate_mem_positionOp_domain {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    scaledHermiteEigenstate lam0 hlam n ∈ positionOp.domain := by
  rw [positionOp, MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  have hmul : (fun q : ℝ ↦ (q : ℂ) * (scaledHermiteEigenstate lam0 hlam n : ℝ → ℂ) q) =ᵐ[volume]
      fun q : ℝ ↦
        ((lam0 * Real.sqrt (((n : ℝ) + 1) / 2) : ℝ) : ℂ) *
            (scaledHermiteFunction lam0 (n + 1) q : ℂ) +
          ((lam0 * Real.sqrt ((n : ℝ) / 2) : ℝ) : ℂ) *
            (scaledHermiteFunction lam0 (n - 1) q : ℂ) := by
    filter_upwards [coeFn_scaledHermiteEigenstate_ae hlam n] with q hq
    rw [hq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    rw [scaledHermiteFunction_def, scaledHermiteFunction_def, scaledHermiteFunction_def]
    have hmul_x := TauCeti.mul_hermiteFunction n (q / lam0)
    calc q * ((Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0))
        = lam0 * (Real.sqrt lam0)⁻¹ * ((q / lam0) * TauCeti.hermiteFunction n (q / lam0)) := by
          field_simp [hlam.ne']
      _ = lam0 * (Real.sqrt lam0)⁻¹ *
          (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) (q / lam0) +
            Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) (q / lam0)) := by
          rw [hmul_x]
      _ = _ := by ring
  exact ((memLp_two_scaledHermiteFunction lam0 (n + 1)).const_mul _ |>.add
    ((memLp_two_scaledHermiteFunction lam0 (n - 1)).const_mul _)).ae_eq hmul.symm

lemma scaledHermiteEigenstate_mem_positionSqOp_domain {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    scaledHermiteEigenstate lam0 hlam n ∈ positionSqOp.domain := by
  rw [positionSqOp, MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  have hq :
      (fun q : ℝ ↦ ((q ^ 2 : ℝ) : ℂ) * (scaledHermiteEigenstate lam0 hlam n : ℝ → ℂ) q) =ᵐ[volume]
      fun q : ℝ ↦
        ((lam0 ^ 2 * Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt (((n : ℝ) + 2) / 2) : ℝ) : ℂ) *
            (scaledHermiteFunction lam0 (n + 2) q : ℂ) +
          ((lam0 ^ 2 * (((n : ℝ) + 1) / 2 + (n : ℝ) / 2) : ℝ) : ℂ) *
            (scaledHermiteFunction lam0 n q : ℂ) +
          ((lam0 ^ 2 * Real.sqrt ((n : ℝ) / 2) * Real.sqrt (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            (scaledHermiteFunction lam0 (n - 2) q : ℂ) := by
    filter_upwards [coeFn_scaledHermiteEigenstate_ae hlam n] with q hq
    rw [hq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 1
    simp only [scaledHermiteFunction_def]
    calc q ^ 2 * ((Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0))
        = lam0 ^ 2 * (Real.sqrt lam0)⁻¹ *
            ((q / lam0) ^ 2 * TauCeti.hermiteFunction n (q / lam0)) := by
          field_simp [hlam.ne']
      _ = _ := by rw [mul_sq_hermiteFunction]; ring
  exact (((memLp_two_scaledHermiteFunction lam0 (n + 2)).const_mul _).add
    ((memLp_two_scaledHermiteFunction lam0 n).const_mul _)).add
      ((memLp_two_scaledHermiteFunction lam0 (n - 2)).const_mul _) |>.ae_eq hq.symm

/-- Quantum eigenstate expectation $\langle n | Q | n \rangle = 0$. -/
theorem inner_positionOp_eigenstate {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    ⟪scaledHermiteEigenstate lam0 hlam n,
      positionOp ⟨scaledHermiteEigenstate lam0 hlam n,
        scaledHermiteEigenstate_mem_positionOp_domain hlam n⟩⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hcongr : ∫ q : ℝ, ⟪(scaledHermiteEigenstate lam0 hlam n : ℝ → ℂ) q,
      (positionOp ⟨scaledHermiteEigenstate lam0 hlam n,
        scaledHermiteEigenstate_mem_positionOp_domain hlam n⟩ : ℝ → ℂ) q⟫_ℂ =
      ∫ q : ℝ, ((q * scaledHermiteFunction lam0 n q ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_scaledHermiteEigenstate_ae hlam n,
      MeasureTheory.l2MultOp_apply_ae (volume : Measure ℝ) (fun q : ℝ ↦ (q : ℂ))
        ⟨scaledHermiteEigenstate lam0 hlam n,
          scaledHermiteEigenstate_mem_positionOp_domain hlam n⟩] with q hq1 hq2
    dsimp only [positionOp]
    rw [hq2, hq1, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  have hofReal : (∫ q : ℝ, ((q * scaledHermiteFunction lam0 n q ^ 2 : ℝ) : ℂ)) =
      ((∫ q : ℝ, q * scaledHermiteFunction lam0 n q ^ 2 : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hcongr, hofReal, integral_mul_scaledHermiteFunction_sq hlam n, Complex.ofReal_zero]

/-- Quantum eigenstate expectation $\langle n | Q^2 | n \rangle = (n + 1/2)\lambda_0^2$. -/
theorem inner_positionSqOp_eigenstate {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    ⟪scaledHermiteEigenstate lam0 hlam n,
      positionSqOp ⟨scaledHermiteEigenstate lam0 hlam n,
        scaledHermiteEigenstate_mem_positionSqOp_domain hlam n⟩⟫_ℂ =
      (((n : ℝ) + 1 / 2) * lam0 ^ 2 : ℂ) := by
  rw [L2.inner_def]
  have hcongr : ∫ q : ℝ, ⟪(scaledHermiteEigenstate lam0 hlam n : ℝ → ℂ) q,
      (positionSqOp ⟨scaledHermiteEigenstate lam0 hlam n,
        scaledHermiteEigenstate_mem_positionSqOp_domain hlam n⟩ : ℝ → ℂ) q⟫_ℂ =
      ∫ q : ℝ, ((q ^ 2 * scaledHermiteFunction lam0 n q ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_scaledHermiteEigenstate_ae hlam n,
      MeasureTheory.l2MultOp_apply_ae (volume : Measure ℝ) (fun q : ℝ ↦ ((q ^ 2 : ℝ) : ℂ))
        ⟨scaledHermiteEigenstate lam0 hlam n,
          scaledHermiteEigenstate_mem_positionSqOp_domain hlam n⟩] with q hq1 hq2
    dsimp only [positionSqOp]
    rw [hq2, hq1, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  have hofReal : (∫ q : ℝ, ((q ^ 2 * scaledHermiteFunction lam0 n q ^ 2 : ℝ) : ℂ)) =
      ((∫ q : ℝ, q ^ 2 * scaledHermiteFunction lam0 n q ^ 2 : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hcongr, hofReal, integral_sq_mul_scaledHermiteFunction_sq hlam n]
  push_cast; ring

/-- Self-adjoint 1D quantum harmonic oscillator Hamiltonian $H$ with eigenvalues
$(n + 1/2)\hbar\omega$ on the scaled Hermite eigenbasis `|n⟩`. -/
def harmonicHamiltonian (lam0 hbar omega : ℝ) (hlam : 0 < lam0) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearPMap.unitaryConj (scaledHermiteHilbertBasis lam0 hlam).repr.symm
    (MeasureTheory.lpDiagonalOp fun n : ℕ ↦ ((hoEnergy hbar omega n : ℝ) : ℂ))

/-- Definitional unfolding of `harmonicHamiltonian`. -/
theorem harmonicHamiltonian_def (lam0 hbar omega : ℝ) (hlam : 0 < lam0) :
    harmonicHamiltonian lam0 hbar omega hlam =
      LinearPMap.unitaryConj (scaledHermiteHilbertBasis lam0 hlam).repr.symm
        (MeasureTheory.lpDiagonalOp fun n : ℕ ↦ ((hoEnergy hbar omega n : ℝ) : ℂ)) := by
  rfl

theorem isSelfAdjoint_harmonicHamiltonian (lam0 hbar omega : ℝ) (hlam : 0 < lam0) :
    IsSelfAdjoint (harmonicHamiltonian lam0 hbar omega hlam) :=
  (MeasureTheory.isSelfAdjoint_hilbertBasis_diagonalOp_iff
    (scaledHermiteHilbertBasis lam0 hlam) _).mpr fun _ ↦ Complex.ofReal_im _

theorem scaledHermiteEigenstate_mem_harmonicHamiltonian_domain
    (lam0 hbar omega : ℝ) (hlam : 0 < lam0) (n : ℕ) :
    scaledHermiteEigenstate lam0 hlam n ∈ (harmonicHamiltonian lam0 hbar omega hlam).domain := by
  rw [harmonicHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, scaledHermiteEigenstate_def, HilbertBasis.repr_self]
  exact MeasureTheory.lpDiagonalOp_single_mem _ n 1

/-- Eigenvalue equation $H |n\rangle = (n + 1/2)\hbar\omega |n\rangle$. -/
@[simp]
theorem harmonicHamiltonian_eigenstate (lam0 hbar omega : ℝ) (hlam : 0 < lam0) (n : ℕ) :
    harmonicHamiltonian lam0 hbar omega hlam
      ⟨scaledHermiteEigenstate lam0 hlam n,
        scaledHermiteEigenstate_mem_harmonicHamiltonian_domain lam0 hbar omega hlam n⟩ =
      ((hoEnergy hbar omega n : ℝ) : ℂ) • scaledHermiteEigenstate lam0 hlam n := by
  change LinearPMap.unitaryConj (scaledHermiteHilbertBasis lam0 hlam).repr.symm
      (MeasureTheory.lpDiagonalOp fun k : ℕ ↦ ((hoEnergy hbar omega k : ℝ) : ℂ))
      ⟨scaledHermiteEigenstate lam0 hlam n,
        scaledHermiteEigenstate_mem_harmonicHamiltonian_domain lam0 hbar omega hlam n⟩ = _
  rw [LinearPMap.unitaryConj_apply]
  have harg :
      (⟨((scaledHermiteHilbertBasis lam0 hlam).repr.symm).symm
          (scaledHermiteEigenstate lam0 hlam n),
        (LinearPMap.mem_unitaryConj_domain_iff.mp
          (scaledHermiteEigenstate_mem_harmonicHamiltonian_domain lam0 hbar omega hlam n))⟩ :
        (MeasureTheory.lpDiagonalOp fun k : ℕ ↦ ((hoEnergy hbar omega k : ℝ) : ℂ)).domain) =
      ⟨lp.single 2 n (1 : ℂ), MeasureTheory.lpDiagonalOp_single_mem _ n 1⟩ := by
    apply Subtype.ext
    simpa only [LinearIsometryEquiv.symm_symm, scaledHermiteEigenstate_def] using
      (scaledHermiteHilbertBasis lam0 hlam).repr_self n
  rw [harg, MeasureTheory.lpDiagonalOp_single, map_smul, ← HilbertBasis.repr_self
    (scaledHermiteHilbertBasis lam0 hlam) n, LinearIsometryEquiv.symm_apply_apply,
    scaledHermiteEigenstate_def]

theorem inner_eigenstate_harmonicHamiltonian (lam0 hbar omega : ℝ) (hlam : 0 < lam0)
    (f : (harmonicHamiltonian lam0 hbar omega hlam).domain) (n : ℕ) :
    ⟪scaledHermiteEigenstate lam0 hlam n, harmonicHamiltonian lam0 hbar omega hlam f⟫_ℂ =
      ((hoEnergy hbar omega n : ℝ) : ℂ) *
        ⟪scaledHermiteEigenstate lam0 hlam n, (f : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ := by
  have hsym := (isSelfAdjoint_harmonicHamiltonian lam0 hbar omega hlam).isFormalAdjoint
    ⟨scaledHermiteEigenstate lam0 hlam n,
      scaledHermiteEigenstate_mem_harmonicHamiltonian_domain lam0 hbar omega hlam n⟩ f
  rw [← hsym, harmonicHamiltonian_eigenstate, inner_smul_left, Complex.conj_ofReal]

/-! ### 2. Spectral Diagonal Operators via Rank-One Projections -/

section DiagonalOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Norm-summable spectral diagonal operator
`∑' n, μ n • InnerProductSpace.rankOne ℂ (b n) (b n)` on a Hilbert space `H` for any summable
sequence of eigenvalues `μ : ℕ → ℂ`. -/
def diagSumCLM (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℂ) : H →L[ℂ] H :=
  ∑' n : ℕ, μ n • InnerProductSpace.rankOne ℂ (b n) (b n)

lemma summable_smul_rankOne (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℂ}
    (hμ : Summable fun n : ℕ ↦ ‖μ n‖) :
    Summable fun n : ℕ ↦ μ n • InnerProductSpace.rankOne ℂ (b n) (b n) := by
  refine Summable.of_norm_bounded hμ fun n ↦ ?_
  rw [norm_smul, InnerProductSpace.norm_rankOne, b.orthonormal.1 n, mul_one, mul_one]

lemma hasSum_diagSumCLM (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℂ}
    (hμ : Summable fun n : ℕ ↦ ‖μ n‖) :
    HasSum (fun n : ℕ ↦ μ n • InnerProductSpace.rankOne ℂ (b n) (b n)) (diagSumCLM b μ) :=
  (summable_smul_rankOne b hμ).hasSum

lemma diagSumCLM_apply_basis (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℂ}
    (hμ : Summable fun n : ℕ ↦ ‖μ n‖) (k : ℕ) :
    diagSumCLM b μ (b k) = μ k • b k := by
  have hev := (hasSum_diagSumCLM b hμ).mapL (ContinuousLinearMap.apply ℂ H (b k))
  have hsingle : (fun n : ℕ ↦ (ContinuousLinearMap.apply ℂ H (b k))
        (μ n • InnerProductSpace.rankOne ℂ (b n) (b n))) =
      fun n : ℕ ↦ if n = k then μ k • b k else 0 := by
    ext n
    by_cases hnk : n = k
    · subst hnk
      simp [b.orthonormal.1 n]
    · simp [b.orthonormal.2 hnk, hnk]
  rw [hsingle] at hev
  exact hev.unique (hasSum_ite_eq k (μ k • b k))

lemma inner_basis_diagSumCLM (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℂ}
    (hμ : Summable fun n : ℕ ↦ ‖μ n‖) (k : ℕ) (x : H) :
    ⟪b k, diagSumCLM b μ x⟫_ℂ = μ k * ⟪b k, x⟫_ℂ := by
  have hev := (hasSum_diagSumCLM b hμ).mapL (ContinuousLinearMap.apply ℂ H x)
  have hinner : HasSum (fun n : ℕ ↦ ⟪b k, (μ n • InnerProductSpace.rankOne ℂ (b n) (b n)) x⟫_ℂ)
      ⟪b k, diagSumCLM b μ x⟫_ℂ :=
    hev.mapL (innerSL ℂ (b k))
  have hsingle : (fun n : ℕ ↦ ⟪b k, (μ n • InnerProductSpace.rankOne ℂ (b n) (b n)) x⟫_ℂ) =
      fun n : ℕ ↦ if n = k then μ k * ⟪b k, x⟫_ℂ else 0 := by
    ext n
    by_cases hnk : n = k
    · subst hnk
      simp [inner_smul_right, b.orthonormal.1 n]
    · simp [inner_smul_right, b.orthonormal.2 (Ne.symm hnk), hnk]
  rw [hsingle] at hinner
  exact hinner.unique (hasSum_ite_eq k (μ k * ⟪b k, x⟫_ℂ))

private lemma summable_norm_ofReal_of_nonneg {μ : ℕ → ℝ}
    (hμ_nn : ∀ n, 0 ≤ μ n) (hμ : Summable μ) :
    Summable fun n : ℕ ↦ ‖(μ n : ℂ)‖ := by
  refine hμ.congr fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hμ_nn n)]

/-- Positivity of `diagSumCLM b (fun n ↦ (μ n : ℂ))` for nonnegative summable `μ`. -/
theorem isPositive_diagSumCLM_ofReal (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℝ}
    (hμ_nn : ∀ n, 0 ≤ μ n) (hμ : Summable μ) :
    (diagSumCLM b fun n ↦ (μ n : ℂ)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  let T : H →L[ℂ] H := diagSumCLM b fun n ↦ (μ n : ℂ)
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)
  have hsum : HasSum (fun n : ℕ ↦ ((μ n * ‖⟪b n, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪x, T x⟫_ℂ := by
    refine ((hasSum_diagSumCLM b (summable_norm_ofReal_of_nonneg hμ_nn hμ)).mapL L).congr_fun
      fun n ↦ ?_
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, smul_apply, inner_smul_right, InnerProductSpace.rankOne_apply]
    rw [← inner_conj_symm x (b n), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul]
  have him : Complex.im ⟪x, T x⟫_ℂ = 0 := by
    have h0 : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (Complex.im ⟪x, T x⟫_ℂ) := by
      simpa only [Complex.imCLM_apply, Complex.ofReal_im] using hsum.mapL Complex.imCLM
    exact h0.unique hasSum_zero
  have hre : 0 ≤ Complex.re ⟪x, T x⟫_ℂ := by
    have h1 : HasSum (fun n ↦ μ n * ‖⟪b n, x⟫_ℂ‖ ^ 2) (Complex.re ⟪x, T x⟫_ℂ) := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hsum.mapL Complex.reCLM
    exact h1.nonneg fun n ↦ mul_nonneg (hμ_nn n) (sq_nonneg _)
  have him' : (⟪T x, x⟫_ℂ).im = 0 := by
    have h1 : (starRingEnd ℂ ⟪T x, x⟫_ℂ).im = 0 := by
      rw [inner_conj_symm]
      exact him
    rw [Complex.conj_im, neg_eq_zero] at h1
    exact h1
  have hself : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ := by
    rw [← inner_conj_symm x (T x)]
    refine Complex.ext rfl ?_
    rw [Complex.conj_im, him', neg_zero]
  change (Complex.re ⟪T x, x⟫_ℂ : ℂ) = ⟪T x, x⟫_ℂ ∧ 0 ≤ Complex.re ⟪T x, x⟫_ℂ
  rw [hself]
  refine ⟨Complex.ext rfl ?_, hre⟩
  rw [Complex.ofReal_im, him]

/-- Loewner nonnegativity `0 ≤ diagSumCLM b (fun n ↦ (μ n : ℂ))` for nonnegative summable
`μ`. -/
theorem nonneg_diagSumCLM_ofReal (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℝ}
    (hμ_nn : ∀ n, 0 ≤ μ n) (hμ : Summable μ) :
    0 ≤ diagSumCLM b fun n ↦ (μ n : ℂ) :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_diagSumCLM_ofReal b hμ_nn hμ)

/-- Trace-class membership of `diagSumCLM b (fun n ↦ (μ n : ℂ))` for nonnegative summable
`μ`. -/
theorem mem_traceClass_diagSumCLM_ofReal (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℝ}
    (hμ_nn : ∀ n, 0 ≤ μ n) (hμ : Summable μ) :
    diagSumCLM b (fun n ↦ (μ n : ℂ)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  (ContinuousLinearMap.summable_eigenvalues_iff_mem_traceClass_of_hasSum_rankOne
    b.orthonormal hμ_nn (hasSum_diagSumCLM b (summable_norm_ofReal_of_nonneg hμ_nn hμ))).mp hμ

/-- Canonical trace evaluation
`(diagSumCLM b fun n ↦ (μ n : ℂ)).operatorTrace = ((∑' n, μ n : ℝ) : ℂ)` for nonnegative
summable `μ`. -/
theorem operatorTrace_diagSumCLM_ofReal (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℝ}
    (hμ_nn : ∀ n, 0 ≤ μ n) (hμ : Summable μ) :
    (diagSumCLM b fun n ↦ (μ n : ℂ)).operatorTrace = ((∑' n, μ n : ℝ) : ℂ) := by
  have hpos := isPositive_diagSumCLM_ofReal b hμ_nn hμ
  have hmem := mem_traceClass_diagSumCLM_ofReal b hμ_nn hμ
  have hre := ContinuousLinearMap.tsum_eigenvalues_eq_re_operatorTrace_of_hasSum_rankOne
    b.orthonormal (hasSum_diagSumCLM b (summable_norm_ofReal_of_nonneg hμ_nn hμ)) hmem
  rw [hpos.operatorTrace_eq_ofReal_re]
  exact congrArg (fun r : ℝ ↦ (r : ℂ)) hre.symm

/-- Normalization of `diagSumCLM b (fun n ↦ (μ n : ℂ))` by `(∑' n, μ n)⁻¹` yields a density
operator when `0 < ∑' n, μ n`. -/
theorem isDensityOperator_smul_diagSumCLM_ofReal (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℝ}
    (hμ_nn : ∀ n, 0 ≤ μ n) (hμ : Summable μ) (hsum_pos : 0 < ∑' n, μ n) :
    (((∑' n, μ n : ℝ) : ℂ)⁻¹ • diagSumCLM b fun n ↦ (μ n : ℂ)).IsDensityOperator := by
  let Z : ℝ := ∑' n, μ n
  let ν : ℕ → ℝ := fun n ↦ Z⁻¹ * μ n
  have hν_nn : ∀ n, 0 ≤ ν n := fun n ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hμ_nn n)
  have hν : Summable ν := hμ.mul_left Z⁻¹
  have hsmul : ((Z : ℝ) : ℂ)⁻¹ • diagSumCLM b (fun n ↦ (μ n : ℂ)) =
      diagSumCLM b (fun n ↦ (ν n : ℂ)) := by
    have h1 : HasSum (fun n : ℕ ↦ (ν n : ℂ) • InnerProductSpace.rankOne ℂ (b n) (b n))
        (((Z : ℝ) : ℂ)⁻¹ • diagSumCLM b fun n ↦ (μ n : ℂ)) := by
      refine ((hasSum_diagSumCLM b (summable_norm_ofReal_of_nonneg hμ_nn hμ)).const_smul
        ((Z : ℝ) : ℂ)⁻¹).congr_fun fun n ↦ ?_
      rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact h1.unique (hasSum_diagSumCLM b (summable_norm_ofReal_of_nonneg hν_nn hν))
  rw [hsmul, ContinuousLinearMap.isDensityOperator_iff]
  refine ⟨nonneg_diagSumCLM_ofReal b hν_nn hν, mem_traceClass_diagSumCLM_ofReal b hν_nn hν, ?_⟩
  rw [operatorTrace_diagSumCLM_ofReal b hν_nn hν, RCLike.re_to_complex, Complex.ofReal_re]
  simp only [ν, tsum_mul_left, Z, inv_mul_cancel₀ hsum_pos.ne']

end DiagonalOperators

/-! ### 3. Partition Functions of the Complete, Parity, and Truncated Oscillators -/

/-- Canonical partition function
$Z_{\mathrm{ho}}(\beta) = \sum_{n=0}^\infty e^{-(n+1/2)\beta\hbar\omega}$. -/
def zHo (beta hbar omega : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega))

/-- Definitional unfolding of `zHo`. -/
theorem zHo_def (beta hbar omega : ℝ) :
    zHo beta hbar omega = ∑' n : ℕ, Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  rfl

/-- Even-parity partition function $Z_{\mathrm{ho}}^{\mathrm{even}}(\beta)$. -/
def zHoEven (beta hbar omega : ℝ) : ℝ :=
  ∑' n : ℕ, if Even n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0

/-- Definitional unfolding of `zHoEven`. -/
theorem zHoEven_def (beta hbar omega : ℝ) :
    zHoEven beta hbar omega =
      ∑' n : ℕ, if Even n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 := by
  rfl

/-- Odd-parity partition function $Z_{\mathrm{ho}}^{\mathrm{odd}}(\beta)$. -/
def zHoOdd (beta hbar omega : ℝ) : ℝ :=
  ∑' n : ℕ, if Odd n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0

/-- Definitional unfolding of `zHoOdd`. -/
theorem zHoOdd_def (beta hbar omega : ℝ) :
    zHoOdd beta hbar omega =
      ∑' n : ℕ, if Odd n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 := by
  rfl

/-- Truncated oscillator partition function
$Z_d(\beta) = \sum_{n=0}^\infty e^{-(d+2n+1/2)\beta\hbar\omega}$. -/
def zTrunc (d : ℕ) (beta hbar omega : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega))

/-- Definitional unfolding of `zTrunc`. -/
theorem zTrunc_def (d : ℕ) (beta hbar omega : ℝ) :
    zTrunc d beta hbar omega =
      ∑' n : ℕ, Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega)) := by rfl

lemma summable_boltzmann_real {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1 / 2) * x) := by
  have heq : (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1 / 2) * x)) =
      fun n : ℕ ↦ Real.exp (-(x / 2)) * (Real.exp (-x)) ^ n := by
    ext n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).mul_left _

lemma summable_boltzmann_step2 {d : ℕ} {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ ↦ Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * x) := by
  have heq : (fun n : ℕ ↦ Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * x)) =
      fun n : ℕ ↦ Real.exp (-((d : ℝ) + 1 / 2) * x) * (Real.exp (-(2 * x))) ^ n := by
    ext n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [heq]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _

/-- Complete oscillator partition function identity:
$Z_{\mathrm{ho}}(\beta) = \frac{1}{2}\mathrm{csch}(\beta\hbar\omega / 2)$ for
`0 < beta * hbar * omega`. -/
theorem zHo_eq {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    zHo beta hbar omega = (1 / 2 : ℝ) * Real.csch (beta * hbar * omega / 2) := by
  set x : ℝ := beta * hbar * omega
  have heq : (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1 / 2) * x)) =
      fun n : ℕ ↦ Real.exp (-(x / 2)) * (Real.exp (-x)) ^ n := by
    ext n; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [zHo_def, heq, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)),
    Real.csch_def, Real.sinh_eq]
  have h1 : Real.exp (x / 2) - Real.exp (-(x / 2)) =
      Real.exp (x / 2) * (1 - Real.exp (-x)) := by
    have hmul : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_sub, mul_one, hmul]
  have h2 : 1 - Real.exp (-x) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)).ne'
  have hexp : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-(x / 2)) * (1 - Real.exp (-x))⁻¹
      = (Real.exp (-(x / 2)) * Real.exp (x / 2)) / (Real.exp (x / 2) * (1 - Real.exp (-x))) := by
        field_simp [h2, (Real.exp_pos (x / 2)).ne']
    _ = 1 / (Real.exp (x / 2) - Real.exp (-(x / 2))) := by rw [hexp, h1]
    _ = (1 / 2 : ℝ) * ((Real.exp (x / 2) - Real.exp (-(x / 2))) / 2)⁻¹ := by
        rw [inv_div]; ring

/-- Truncated oscillator partition function identity:
$Z_d(\beta) = \frac{1}{2} e^{-(d - 1/2)\beta\hbar\omega} \mathrm{csch}(\beta\hbar\omega)$
for `0 < beta * hbar * omega`. -/
theorem zTrunc_eq (d : ℕ) {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    zTrunc d beta hbar omega =
      (1 / 2 : ℝ) * Real.exp (-((d : ℝ) - 1 / 2) * (beta * hbar * omega)) *
        Real.csch (beta * hbar * omega) := by
  set x : ℝ := beta * hbar * omega
  have heq : (fun n : ℕ ↦ Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * x)) =
      fun n : ℕ ↦ Real.exp (-((d : ℝ) + 1 / 2) * x) * (Real.exp (-(2 * x))) ^ n := by
    ext n; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [zTrunc_def, heq, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)),
    Real.csch_def, Real.sinh_eq]
  have h1 : Real.exp x - Real.exp (-x) = Real.exp x * (1 - Real.exp (-(2 * x))) := by
    have hmul : Real.exp x * Real.exp (-(2 * x)) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_sub, mul_one, hmul]
  have h2 : 1 - Real.exp (-(2 * x)) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
  have hexp : Real.exp (-((d : ℝ) + 1 / 2) * x) * Real.exp x =
      Real.exp (-((d : ℝ) - 1 / 2) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-((d : ℝ) + 1 / 2) * x) * (1 - Real.exp (-(2 * x)))⁻¹
      = (Real.exp (-((d : ℝ) + 1 / 2) * x) * Real.exp x) /
          (Real.exp x * (1 - Real.exp (-(2 * x)))) := by
        field_simp [h2, (Real.exp_pos x).ne']
    _ = Real.exp (-((d : ℝ) - 1 / 2) * x) / (Real.exp x - Real.exp (-x)) := by rw [hexp, h1]
    _ = (1 / 2 : ℝ) * Real.exp (-((d : ℝ) - 1 / 2) * x) *
          ((Real.exp x - Real.exp (-x)) / 2)⁻¹ := by
        rw [inv_div]; ring

lemma zHoEven_eq_zTrunc_zero (beta hbar omega : ℝ) :
    zHoEven beta hbar omega = zTrunc 0 beta hbar omega := by
  rw [zHoEven_def, zTrunc_def]
  by_cases hsum : Summable (fun k : ℕ ↦
      Real.exp (-(((0 + 2 * k : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega)))
  · refine HasSum.tsum_eq ?_
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b (hab : 2 * a = 2 * b) ↦ by omega
    have htrans : HasSum ((fun n : ℕ ↦
        if Even n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0) ∘
        (fun k : ℕ ↦ 2 * k))
        (∑' k : ℕ, Real.exp (-(((0 + 2 * k : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega))) := by
      refine hsum.hasSum.congr_fun fun k ↦ ?_
      simp
    refine (Function.Injective.hasSum_iff hinj ?_).mp htrans
    intro n hn
    have hneven : ¬ Even n := by
      rintro hev
      rcases even_iff_exists_two_mul.mp hev with ⟨k, rfl⟩
      exact hn ⟨k, rfl⟩
    simp [hneven]
  · have hnsum2 : ¬ Summable (fun n : ℕ ↦
        if Even n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0) := by
      intro h
      apply hsum
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
        fun a b (hab : 2 * a = 2 * b) ↦ by omega
      refine (h.comp_injective hinj).congr fun k ↦ ?_
      simp
    rw [tsum_eq_zero_of_not_summable hnsum2, tsum_eq_zero_of_not_summable hsum]

lemma zHoOdd_eq_zTrunc_one (beta hbar omega : ℝ) :
    zHoOdd beta hbar omega = zTrunc 1 beta hbar omega := by
  rw [zHoOdd_def, zTrunc_def]
  by_cases hsum : Summable (fun k : ℕ ↦
      Real.exp (-(((1 + 2 * k : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega)))
  · refine HasSum.tsum_eq ?_
    have hinj : Function.Injective (fun k : ℕ ↦ 1 + 2 * k) :=
      fun a b (hab : 1 + 2 * a = 1 + 2 * b) ↦ by omega
    have htrans : HasSum ((fun n : ℕ ↦
        if Odd n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0) ∘
        (fun k : ℕ ↦ 1 + 2 * k))
        (∑' k : ℕ, Real.exp (-(((1 + 2 * k : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega))) := by
      refine hsum.hasSum.congr_fun fun k ↦ ?_
      have hodd : Odd (1 + 2 * k) := ⟨k, by omega⟩
      simp [hodd]
    refine (Function.Injective.hasSum_iff hinj ?_).mp htrans
    intro n hn
    have hnodd : ¬ Odd n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by dsimp only; ring⟩
    simp [hnodd]
  · have hnsum2 : ¬ Summable (fun n : ℕ ↦
        if Odd n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0) := by
      intro h
      apply hsum
      have hinj : Function.Injective (fun k : ℕ ↦ 1 + 2 * k) :=
        fun a b (hab : 1 + 2 * a = 1 + 2 * b) ↦ by omega
      refine (h.comp_injective hinj).congr fun k ↦ ?_
      have hodd : Odd (1 + 2 * k) := ⟨k, by omega⟩
      simp [hodd]
    rw [tsum_eq_zero_of_not_summable hnsum2, tsum_eq_zero_of_not_summable hsum]

/-- Series representation of the truncated partition function `Z_d(β)` summing over all excited
states `n ≥ d` with `n % 2 = d % 2` (`main.tex:95`). -/
theorem zTrunc_eq_tsum_ite (d : ℕ) (beta hbar omega : ℝ) :
    zTrunc d beta hbar omega = ∑' n : ℕ,
      if d ≤ n ∧ n % 2 = d % 2 then
        Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 := by
  rw [zTrunc_def]
  have hinj : Function.Injective (fun k : ℕ ↦ d + 2 * k) :=
    fun a b (hab : d + 2 * a = d + 2 * b) ↦ by omega
  have hzero : ∀ n ∉ Set.range (fun k : ℕ ↦ d + 2 * k),
      (if d ≤ n ∧ n % 2 = d % 2 then
        Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0) = 0 := by
    intro n hn
    have hnot : ¬ (d ≤ n ∧ n % 2 = d % 2) := by
      rintro ⟨hdn, hmod⟩
      exact hn ⟨(n - d) / 2, by dsimp only; omega⟩
    simp [hnot]
  symm
  refine (Function.Injective.tsum_eq hinj (Function.support_subset_iff'.mpr hzero)).symm.trans
    (tsum_congr fun k ↦ ?_)
  have hcond : d ≤ d + 2 * k ∧ (d + 2 * k) % 2 = d % 2 := by omega
  simp [hcond]

private lemma zTrunc_eq_sub_parity (d : ℕ) {beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, p n ↔ n % 2 = d % 2) :
    zTrunc d beta hbar omega =
      (∑' n : ℕ, if p n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0) -
        ∑ n ∈ (Finset.range d).filter p,
          Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  let f : ℕ → ℝ := fun n ↦ Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega))
  let a : ℕ → ℝ := fun n ↦ if p n then f n else 0
  have ha : Summable a :=
    (summable_boltzmann_real hpos).of_nonneg_of_le
      (fun n ↦ by dsimp only [a]; split_ifs <;> positivity)
      (fun n ↦ by dsimp only [a]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
  have hsplit := ha.sum_add_tsum_nat_add d
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
    fun x y (hxy : 2 * x = 2 * y) ↦ by omega
  have hzero : ∀ m ∉ Set.range (fun k : ℕ ↦ 2 * k), a (m + d) = 0 := by
    intro m hm
    have hnot : ¬ p (m + d) := by
      rw [hp]
      intro hmod
      exact hm ⟨m / 2, by dsimp only; omega⟩
    simp [a, hnot]
  have htail : (∑' m : ℕ, a (m + d)) = zTrunc d beta hbar omega := by
    rw [zTrunc_def]
    refine (Function.Injective.tsum_eq hinj
      (Function.support_subset_iff'.mpr hzero)).symm.trans (tsum_congr fun k ↦ ?_)
    have hpk : p (d + 2 * k) := (hp _).mpr (by omega)
    simp [a, f, add_comm (2 * k) d, hpk]
  have hhead : ∑ n ∈ Finset.range d, a n = ∑ n ∈ (Finset.range d).filter p, f n :=
    (Finset.sum_filter p f).symm
  rw [htail, hhead] at hsplit
  exact eq_sub_of_add_eq' hsplit

/-- Even-$d$ splitting identity for the truncated partition function:
$Z_{d=2k}(\beta) = Z_{\mathrm{ho}}^{\mathrm{even}}(\beta) -
\sum_{n=0,\,n\text{ even}}^{d-1} e^{-(n+1/2)\beta\hbar\omega}$. -/
theorem zTrunc_eq_sub_even {d : ℕ} (hd : Even d) {beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) :
    zTrunc d beta hbar omega = zHoEven beta hbar omega -
      ∑ n ∈ (Finset.range d).filter Even,
        Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  rw [zHoEven_def]
  exact zTrunc_eq_sub_parity d hpos Even fun n ↦ by rw [Nat.even_iff, Nat.even_iff.mp hd]

/-- Odd-$d$ splitting identity for the truncated partition function:
$Z_{d=2k+1}(\beta) = Z_{\mathrm{ho}}^{\mathrm{odd}}(\beta) -
\sum_{n=0,\,n\text{ odd}}^{d-1} e^{-(n+1/2)\beta\hbar\omega}$. -/
theorem zTrunc_eq_sub_odd {d : ℕ} (hd : Odd d) {beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) :
    zTrunc d beta hbar omega = zHoOdd beta hbar omega -
      ∑ n ∈ (Finset.range d).filter Odd,
        Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  rw [zHoOdd_def]
  exact zTrunc_eq_sub_parity d hpos Odd fun n ↦ by rw [Nat.odd_iff, Nat.odd_iff.mp hd]

/-- Even-parity partition function identity:
$Z_{\mathrm{ho}}^{\mathrm{even}}(\beta) =
\frac{1}{2} e^{\beta\hbar\omega / 2}\mathrm{csch}(\beta\hbar\omega)$ for
`0 < beta * hbar * omega`. -/
theorem zHoEven_eq {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    zHoEven beta hbar omega =
      (1 / 2 : ℝ) * Real.exp (beta * hbar * omega / 2) * Real.csch (beta * hbar * omega) := by
  rw [zHoEven_eq_zTrunc_zero, zTrunc_eq 0 hpos]
  congr 2
  rw [show -(((0 : ℕ) : ℝ) - 1 / 2) * (beta * hbar * omega) = beta * hbar * omega / 2 by
    norm_num; ring]

/-- Odd-parity partition function identity:
$Z_{\mathrm{ho}}^{\mathrm{odd}}(\beta) =
\frac{1}{2} e^{-\beta\hbar\omega / 2}\mathrm{csch}(\beta\hbar\omega)$ for
`0 < beta * hbar * omega`. -/
theorem zHoOdd_eq {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    zHoOdd beta hbar omega =
      (1 / 2 : ℝ) * Real.exp (-(beta * hbar * omega / 2)) * Real.csch (beta * hbar * omega) := by
  rw [zHoOdd_eq_zTrunc_one, zTrunc_eq 1 hpos]
  congr 2
  rw [show -(((1 : ℕ) : ℝ) - 1 / 2) * (beta * hbar * omega) = -(beta * hbar * omega / 2) by
    norm_num; ring]

/-- Splitting identity $Z_{\mathrm{ho}}^{\mathrm{even}}(\beta) +
Z_{\mathrm{ho}}^{\mathrm{odd}}(\beta) = Z_{\mathrm{ho}}(\beta)$ for `0 < beta * hbar * omega`. -/
theorem zHoEven_add_zHoOdd {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    zHoEven beta hbar omega + zHoOdd beta hbar omega = zHo beta hbar omega := by
  rw [zHoEven_eq hpos, zHoOdd_eq hpos, zHo_eq hpos,
    ← csch_half_add_sech_half hpos.ne', ← csch_half_sub_sech_half hpos.ne']
  ring

theorem zHo_pos {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    0 < zHo beta hbar omega := by
  rw [zHo_eq hpos]
  exact mul_pos (by norm_num) (csch_pos_of_pos (half_pos hpos))

theorem zHoEven_pos {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    0 < zHoEven beta hbar omega := by
  rw [zHoEven_eq hpos]
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (csch_pos_of_pos hpos)

theorem zHoOdd_pos {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    0 < zHoOdd beta hbar omega := by
  rw [zHoOdd_eq hpos]
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (csch_pos_of_pos hpos)

theorem zTrunc_pos (d : ℕ) {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    0 < zTrunc d beta hbar omega := by
  rw [zTrunc_eq d hpos]
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (csch_pos_of_pos hpos)

end Papers.arxiv_2306_02695

end
