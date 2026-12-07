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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Fluctuation-Dissipation Relation for Perturbed Pure Quantum States

Formalization of Section 2.1 and Appendix A.1 of `arXiv:2302.04543v4`
(Janković, Hartmann, Ruben, Hervieux, *Noisy Qudit vs Multiple Qubits : Conditions on Gate
Efficiency for Enhancing Fidelity*).

## Main results

* `IsPureState.eq_conj_single`, `IsPureState.mul_sandwich`,
  `jozsaFidelity_eq_re_trace_mul_of_pure_left`, `jozsaFidelity_eq_re_trace_mul_of_pure_right`,
  `infidelity_eq_one_sub_re_trace_mul_of_pure`: spectral rank-one projector decomposition of pure
  states and simplification of Jozsa fidelity to `\mathrm{Re}\,\mathrm{Tr}(\rho \sigma)`.
* `trace_mul_krausPerturbationM_of_pure`, `re_trace_mul_krausPerturbationM_of_pure`,
  `neg_re_trace_mul_dissipatorTerm_of_pure`, `collapseVariance_nonneg_of_posSemidef`,
  `collapseVariance_nonneg_of_isDensityMatrix`: algebraic fluctuation-dissipation identities and
  nonnegativity of collapse-operator variance.
* `hasDerivAt_expLindbladPropagator`, `hasDerivAt_expMultiLindbladPropagator`,
  `hasDerivAt_expLindbladPropagator_noise`, `PosSemidef.expLindbladPropagator`,
  `IsDensityMatrix.expLindbladPropagator`: Lindblad master equation ODE, Duhamel noise-rate
  derivative at `\gamma = 0`, and unconditional positivity/density-matrix preservation via
  Trotter-Euler Kraus steps.
* `expLindbladPropagator_zero_ham_first_order_bound`, `hasDerivAt_infidelity_trace_zero_time`,
  `hasDerivWithinAt_infidelity_zero_time`, `hasDerivAt_infidelity_trace_zero_noise`,
  `hasDerivWithinAt_infidelity_zero_noise`, `hasDerivAt_infidelity_zero_ham`,
  `hasDerivWithinAt_infidelity_zero_ham`, `infidelity_zero_ham_first_order_bound`:
  first-order fluctuation-dissipation theorems for general Hermitian Hamiltonians and exact
  `O((\gamma t)^2)` error bounds for `H = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04543

open MeasureTheory NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-! ### 1. Pure-state rank-one decomposition and Jozsa fidelity simplification -/

section PureStateFidelity

variable {d : Type*} [Fintype d]

/-- Spectral rank-one projector representation of a pure quantum state: any `IsPureState ρ`
equals `U * Matrix.single i₀ i₀ 1 * Uᴴ` for some unitary `U` and basis index `i₀`. -/
theorem IsPureState.eq_conj_single [DecidableEq d] {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) :
    ∃ (U : Matrix.unitaryGroup d ℂ) (i₀ : d),
      ρ = (U : Matrix d d ℂ) * Matrix.single i₀ i₀ (1 : ℂ) * (U : Matrix d d ℂ)ᴴ := by
  let hH := hρ.isHermitian
  let U := hH.eigenvectorUnitary
  let ev := hH.eigenvalues
  have hdiag_idem :
      (Matrix.diagonal (RCLike.ofReal ∘ ev) : Matrix d d ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ ev) =
        Matrix.diagonal (RCLike.ofReal ∘ ev) := by
    have hconj := hH.conjStarAlgAut_star_eigenvectorUnitary (𝕜 := ℂ)
    calc
      (Matrix.diagonal (RCLike.ofReal ∘ ev) : Matrix d d ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ ev)
        = Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (star U) ρ *
            Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (star U) ρ := by
          rw [hconj]
      _ = Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (star U) (ρ * ρ) := by
          rw [← map_mul]
      _ = Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (star U) ρ := by
          rw [hρ.mul_self]
      _ = Matrix.diagonal (RCLike.ofReal ∘ ev) := hconj
  have hev_zero_or_one : ∀ i : d, ev i = 0 ∨ ev i = 1 := by
    intro i
    have hEntry := congr_fun₂ hdiag_idem i i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Function.comp_apply] at hEntry
    have hReal : ev i * ev i = ev i := by
      change ((ev i : ℝ) : ℂ) * ((ev i : ℝ) : ℂ) = ((ev i : ℝ) : ℂ) at hEntry
      exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_mul] using hEntry)
    have hfac : ev i * (ev i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum_ev : ∑ i : d, ev i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace] at htr
    have hC : (∑ i : d, (ev i : ℂ)) = ((1 : ℝ) : ℂ) := by
      simpa using htr.symm
    exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_sum] using hC)
  have hex : ∃ i₀ : d, ev i₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ i : d, ev i = 0 := Finset.sum_eq_zero fun i _ ↦ hnone i
    rw [hzero] at hsum_ev
    exact zero_ne_one hsum_ev
  obtain ⟨i₀, hi₀⟩ := hex
  have hev_i₀ : ev i₀ = 1 := (hev_zero_or_one i₀).resolve_left hi₀
  have hev_nonneg : ∀ i : d, 0 ≤ ev i := fun i ↦ by
    rcases hev_zero_or_one i with h0 | h1 <;> linarith
  have hev_erase_sum : ∑ i ∈ Finset.univ.erase i₀, ev i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ ev (Finset.mem_univ i₀)
    rw [hev_i₀, hsum_ev] at hsplit
    linarith
  have hev_ne : ∀ i : d, i ≠ i₀ → ev i = 0 := fun i hi ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hev_nonneg j)).mp hev_erase_sum i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hdiag_single :
      (Matrix.diagonal (RCLike.ofReal ∘ ev) : Matrix d d ℂ) = Matrix.single i₀ i₀ (1 : ℂ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = i₀
      · subst ha
        simp [hev_i₀]
      · simp [hev_ne a ha, Ne.symm ha]
    · have hne : ¬(i₀ = a ∧ i₀ = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
      simp [hab, hne]
  refine ⟨U, i₀, ?_⟩
  have hspec := hH.spectral_theorem
  rw [hdiag_single] at hspec
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
    hspec

/-- Pure-state sandwich identity: `ρ * M * ρ = (ρ * M).trace • ρ` whenever `IsPureState ρ`. -/
theorem IsPureState.mul_sandwich {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) (M : Matrix d d ℂ) :
    ρ * M * ρ = (ρ * M).trace • ρ := by
  classical
  obtain ⟨U, i₀, rfl⟩ := hρ.eq_conj_single
  have hUU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
  let N : Matrix d d ℂ := (U : Matrix d d ℂ)ᴴ * M * (U : Matrix d d ℂ)
  have hs_mul :
      Matrix.single i₀ i₀ (1 : ℂ) * N * Matrix.single i₀ i₀ (1 : ℂ) =
        N i₀ i₀ • Matrix.single i₀ i₀ (1 : ℂ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single i₀]
      · by_cases ha : i₀ = a <;> by_cases hb : i₀ = b <;> simp [ha, hb]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  have htr :
      (((U : Matrix d d ℂ) * Matrix.single i₀ i₀ (1 : ℂ) * (U : Matrix d d ℂ)ᴴ) * M).trace =
        N i₀ i₀ := by
    calc
      (((U : Matrix d d ℂ) * Matrix.single i₀ i₀ (1 : ℂ) * (U : Matrix d d ℂ)ᴴ) * M).trace
        = ((U : Matrix d d ℂ) *
            (Matrix.single i₀ i₀ (1 : ℂ) * ((U : Matrix d d ℂ)ᴴ * M))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.single i₀ i₀ (1 : ℂ) * ((U : Matrix d d ℂ)ᴴ * M) *
            (U : Matrix d d ℂ)).trace := by
          rw [Matrix.trace_mul_comm]
      _ = (Matrix.single i₀ i₀ (1 : ℂ) * N).trace := by
          simp only [N, Matrix.mul_assoc]
      _ = N i₀ i₀ := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single i₀]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · simp
          · intro k _ hk; simp [Ne.symm hk]
          · simp
  calc
    ((U : Matrix d d ℂ) * Matrix.single i₀ i₀ (1 : ℂ) * (U : Matrix d d ℂ)ᴴ) * M *
        ((U : Matrix d d ℂ) * Matrix.single i₀ i₀ (1 : ℂ) * (U : Matrix d d ℂ)ᴴ)
      = (U : Matrix d d ℂ) *
          (Matrix.single i₀ i₀ (1 : ℂ) *
            (((U : Matrix d d ℂ)ᴴ * M * (U : Matrix d d ℂ))) *
            Matrix.single i₀ i₀ (1 : ℂ)) * (U : Matrix d d ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix d d ℂ) * (N i₀ i₀ • Matrix.single i₀ i₀ (1 : ℂ)) *
          (U : Matrix d d ℂ)ᴴ := by
        dsimp only [N] at hs_mul
        rw [hs_mul]
    _ = N i₀ i₀ •
          ((U : Matrix d d ℂ) * Matrix.single i₀ i₀ (1 : ℂ) * (U : Matrix d d ℂ)ᴴ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = (((U : Matrix d d ℂ) * Matrix.single i₀ i₀ (1 : ℂ) * (U : Matrix d d ℂ)ᴴ) * M).trace •
          ((U : Matrix d d ℂ) * Matrix.single i₀ i₀ (1 : ℂ) * (U : Matrix d d ℂ)ᴴ) := by
        rw [htr]

private lemma posSemidef_re_trace_nonneg {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.trace := by
  classical
  have htr := hA.isHermitian.trace_eq_sum_eigenvalues
  have hre : RCLike.re A.trace = ∑ i : d, hA.isHermitian.eigenvalues i := by
    rw [htr]
    simp [RCLike.re_to_complex]
  rw [hre]
  exact Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i

private lemma isHermitian_trace_eq_ofReal_re {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    A.trace = (RCLike.re A.trace : ℂ) := by
  have hstar : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    simpa using (by linarith : A.trace.im = 0)

/-- Jozsa fidelity simplifies to `\mathrm{Re}\,\mathrm{Tr}(\rho \sigma)` when `ρ` is pure and
`σ` is positive semidefinite. -/
theorem jozsaFidelity_eq_re_trace_mul_of_pure_left [DecidableEq d] {ρ σ : Matrix d d ℂ}
    (hρ : IsPureState ρ) (hσ : σ.PosSemidef) :
    jozsaFidelity ρ σ = RCLike.re (ρ * σ).trace := by
  let X : Matrix d d ℂ := CFC.sqrt ρ * σ * CFC.sqrt ρ
  have hsqrt_ρ : CFC.sqrt ρ = ρ := CFC.sqrt_unique hρ.mul_self hρ.posSemidef.nonneg
  have hX_psd : X.PosSemidef := by
    have hsq_herm : (CFC.sqrt ρ).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg ρ)).isHermitian
    simpa only [X, hsq_herm.eq] using hσ.mul_mul_conjTranspose_same (CFC.sqrt ρ)
  have hX_eq : X = (ρ * σ).trace • ρ := by
    simp only [X, hsqrt_ρ]
    exact hρ.mul_sandwich σ
  have htr_X : X.trace = (ρ * σ).trace := by
    rw [hX_eq, Matrix.trace_smul, hρ.trace, smul_eq_mul, mul_one]
  have htr_real : (ρ * σ).trace = (RCLike.re (ρ * σ).trace : ℂ) := by
    rw [← htr_X]
    exact isHermitian_trace_eq_ofReal_re hX_psd.isHermitian
  let r : ℝ := RCLike.re (ρ * σ).trace
  have hr_nonneg : 0 ≤ r := by
    simpa only [r, htr_X] using posSemidef_re_trace_nonneg hX_psd
  let Y : Matrix d d ℂ := (Real.sqrt r : ℂ) • ρ
  have hY_nonneg : 0 ≤ Y :=
    (hρ.posSemidef.smul (Real.sqrt_nonneg r)).nonneg
  have hY_sq : Y * Y = X := by
    have hsqrt : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr_nonneg]
    calc
      Y * Y = ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) • (ρ * ρ) := by
          simp only [Y, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (r : ℂ) • ρ := by rw [hsqrt, hρ.mul_self]
      _ = (ρ * σ).trace • ρ := by rw [htr_real]
      _ = X := hX_eq.symm
  have hcfc : CFC.sqrt X = Y := CFC.sqrt_unique hY_sq hY_nonneg
  rw [jozsaFidelity_def]
  change (RCLike.re (CFC.sqrt X).trace) ^ 2 = r
  rw [hcfc]
  simp only [Y, Matrix.trace_smul, hρ.trace, smul_eq_mul, mul_one, RCLike.re_to_complex,
    Complex.ofReal_re]
  exact Real.sq_sqrt hr_nonneg

/-- Jozsa fidelity simplifies to `\mathrm{Re}\,\mathrm{Tr}(\rho \sigma)` when `ρ` is positive
semidefinite and `σ` is pure. -/
theorem jozsaFidelity_eq_re_trace_mul_of_pure_right [DecidableEq d] {ρ σ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) (hσ : IsPureState σ) :
    jozsaFidelity ρ σ = RCLike.re (ρ * σ).trace := by
  let X : Matrix d d ℂ := CFC.sqrt ρ * σ * CFC.sqrt ρ
  have hsq_herm : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg ρ)).isHermitian
  have hX_psd : X.PosSemidef := by
    simpa only [X, hsq_herm.eq] using hσ.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt ρ)
  have htr_X : X.trace = (ρ * σ).trace := by
    calc
      X.trace = (σ * ρ).trace := hρ.trace_sqrt_mul_mul_sqrt σ
      _ = (ρ * σ).trace := Matrix.trace_mul_comm σ ρ
  let r : ℝ := RCLike.re (ρ * σ).trace
  have hr_nonneg : 0 ≤ r := by
    simpa only [r, htr_X] using posSemidef_re_trace_nonneg hX_psd
  have htr_real : X.trace = (r : ℂ) := by
    simpa only [r, htr_X] using isHermitian_trace_eq_ofReal_re hX_psd.isHermitian
  have hX_sq : X * X = (r : ℂ) • X := by
    have hsqrt_ρ : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
    have htr_comm : (σ * ρ).trace = (r : ℂ) := by
      rw [Matrix.trace_mul_comm, ← htr_X, htr_real]
    calc
      X * X = CFC.sqrt ρ * σ * (CFC.sqrt ρ * CFC.sqrt ρ) * σ * CFC.sqrt ρ := by
          simp only [X, Matrix.mul_assoc]
      _ = CFC.sqrt ρ * (σ * ρ * σ) * CFC.sqrt ρ := by
          rw [hsqrt_ρ]
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt ρ * ((σ * ρ).trace • σ) * CFC.sqrt ρ := by
          rw [hσ.mul_sandwich ρ]
      _ = (σ * ρ).trace • (CFC.sqrt ρ * σ * CFC.sqrt ρ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (r : ℂ) • X := by rw [htr_comm]
  rw [jozsaFidelity_def]
  change (RCLike.re (CFC.sqrt X).trace) ^ 2 = r
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · have hX_zero : X = 0 := by
      rw [← hX_psd.trace_eq_zero_iff, htr_real, ← hr0, Complex.ofReal_zero]
    rw [hX_zero, CFC.sqrt_zero, Matrix.trace_zero, map_zero, sq, mul_zero, ← hr0]
  · let c : ℝ := (Real.sqrt r)⁻¹
    have hc_nonneg : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg r)
    let Y : Matrix d d ℂ := (c : ℂ) • X
    have hY_nonneg : 0 ≤ Y := (hX_psd.smul hc_nonneg).nonneg
    have hY_sq : Y * Y = X := by
      have hcc : c * c * r = 1 := by
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_nonneg
        calc
          c * c * r = ((Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹) * (Real.sqrt r * Real.sqrt r) := by
              rw [hsq]
          _ = ((Real.sqrt r)⁻¹ * Real.sqrt r) * ((Real.sqrt r)⁻¹ * Real.sqrt r) := by ring
          _ = 1 := by
              rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hr_pos), one_mul]
      calc
        Y * Y = ((c * c : ℝ) : ℂ) • (X * X) := by
            simp only [Y, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
        _ = ((c * c * r : ℝ) : ℂ) • X := by
            rw [hX_sq, smul_smul, ← Complex.ofReal_mul]
        _ = X := by rw [hcc, Complex.ofReal_one, one_smul]
    have hcfc : CFC.sqrt X = Y := CFC.sqrt_unique hY_sq hY_nonneg
    rw [hcfc]
    simp only [Y, Matrix.trace_smul, htr_real, smul_eq_mul, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
    have hcr : c * r = Real.sqrt r := by
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_nonneg
      calc
        c * r = (Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r) := by rw [hsq]
        _ = ((Real.sqrt r)⁻¹ * Real.sqrt r) * Real.sqrt r := by ring
        _ = Real.sqrt r := by
            rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hr_pos), one_mul]
    rw [hcr, Real.sq_sqrt hr_nonneg]

/-- State infidelity simplifies to `1 - \mathrm{Re}\,\mathrm{Tr}(\rho \sigma)` when `ρ` is
positive semidefinite and the target state `σ` is pure. -/
theorem infidelity_eq_one_sub_re_trace_mul_of_pure [DecidableEq d] {ρ σ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) (hσ : IsPureState σ) :
    infidelity ρ σ = 1 - RCLike.re (ρ * σ).trace := by
  rw [infidelity_def, jozsaFidelity_eq_re_trace_mul_of_pure_right hρ hσ]

/-- State infidelity simplifies to `1 - \mathrm{Re}\,\mathrm{Tr}(\rho \sigma)` when `ρ` is pure
and `σ` is positive semidefinite. -/
theorem infidelity_eq_one_sub_re_trace_mul_of_pure_left [DecidableEq d] {ρ σ : Matrix d d ℂ}
    (hρ : IsPureState ρ) (hσ : σ.PosSemidef) :
    infidelity ρ σ = 1 - RCLike.re (ρ * σ).trace := by
  rw [infidelity_def, jozsaFidelity_eq_re_trace_mul_of_pure_left hρ hσ]

/-- Every pure state has unit Jozsa self-fidelity. -/
theorem jozsaFidelity_self_of_pure [DecidableEq d] {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) :
    jozsaFidelity ρ ρ = 1 := by
  rw [jozsaFidelity_eq_re_trace_mul_of_pure_left hρ hρ.posSemidef, hρ.mul_self, hρ.trace,
    RCLike.re_to_complex, Complex.one_re]

/-- Every pure state has zero self-infidelity. -/
theorem infidelity_self_of_pure [DecidableEq d] {ρ : Matrix d d ℂ} (hρ : IsPureState ρ) :
    infidelity ρ ρ = 0 := by
  rw [infidelity_def, jozsaFidelity_self_of_pure hρ, sub_self]

end PureStateFidelity

/-! ### 2. Fluctuation-dissipation algebraic identities and variance nonnegativity -/

section FluctuationDissipationAlgebra

variable {d : Type*} [Fintype d]

/-- The Hamiltonian commutator superoperator produces zero overlap `\mathrm{Tr}(\rho (-i[H,\rho]))`
with `ρ`. -/
theorem trace_mul_hamiltonianMap_self (H ρ : Matrix d d ℂ) :
    (ρ * hamiltonianMap H ρ).trace = 0 := by
  simp only [hamiltonianMap_apply, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul,
    Matrix.trace_sub]
  have hcyc : (ρ * (H * ρ)).trace = (ρ * (ρ * H)).trace := by
    calc
      (ρ * (H * ρ)).trace = ((H * ρ) * ρ).trace := Matrix.trace_mul_comm _ _
      _ = (H * (ρ * ρ)).trace := by rw [Matrix.mul_assoc]
      _ = (ρ * ρ * H).trace := Matrix.trace_mul_comm _ _
      _ = (ρ * (ρ * H)).trace := by rw [Matrix.mul_assoc]
  rw [hcyc, sub_self, smul_zero]

/-- For a pure state `ρ`, `\mathrm{Tr}(\rho M_L[\rho]) = \Delta_\rho L`. -/
theorem trace_mul_krausPerturbationM_of_pure (L : Matrix d d ℂ) {ρ : Matrix d d ℂ}
    (hρ : IsPureState ρ) :
    (ρ * krausPerturbationM L ρ).trace = (collapseVariance L ρ : ℂ) := by
  rw [krausPerturbationM_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  have h1 : (ρ * (Lᴴ * L * ρ)).trace = (ρ * (Lᴴ * L)).trace := by
    rw [Matrix.trace_mul_comm ρ (Lᴴ * L * ρ), Matrix.mul_assoc (Lᴴ * L) ρ ρ, hρ.mul_self,
      Matrix.trace_mul_comm]
  have h2 : (ρ * (ρ * (Lᴴ * L))).trace = (ρ * (Lᴴ * L)).trace := by
    rw [← Matrix.mul_assoc, hρ.mul_self]
  have h3 : (ρ * (L * ρ * Lᴴ)).trace = (ρ * Lᴴ).trace * (ρ * L).trace := by
    calc
      (ρ * (L * ρ * Lᴴ)).trace = ((ρ * L * ρ) * Lᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (((ρ * L).trace • ρ) * Lᴴ).trace := by rw [hρ.mul_sandwich L]
      _ = (ρ * Lᴴ).trace * (ρ * L).trace := by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [h1, h2, h3, ofReal_collapseVariance_of_isHermitian hρ.isHermitian]
  ring

/-- For a pure state `ρ`, `\mathrm{Re}\,\mathrm{Tr}(\rho M_L[\rho]) = \Delta_\rho L`. -/
theorem re_trace_mul_krausPerturbationM_of_pure (L : Matrix d d ℂ) {ρ : Matrix d d ℂ}
    (hρ : IsPureState ρ) :
    RCLike.re (ρ * krausPerturbationM L ρ).trace = collapseVariance L ρ := by
  rw [trace_mul_krausPerturbationM_of_pure L hρ, RCLike.re_to_complex, Complex.ofReal_re]

/-- For a pure state `ρ`, `-\mathrm{Re}\,\mathrm{Tr}(\rho \mathcal{D}_L[\rho]) = \Delta_\rho L`. -/
theorem neg_re_trace_mul_dissipatorTerm_of_pure (L : Matrix d d ℂ) {ρ : Matrix d d ℂ}
    (hρ : IsPureState ρ) :
    -RCLike.re (ρ * dissipatorTerm L ρ).trace = collapseVariance L ρ := by
  have hneg : dissipatorTerm L ρ = -krausPerturbationM L ρ := by
    rw [krausPerturbationM_eq_neg_dissipatorTerm, neg_neg]
  rw [hneg, Matrix.mul_neg, Matrix.trace_neg, map_neg, neg_neg]
  exact re_trace_mul_krausPerturbationM_of_pure L hρ

private theorem trace_deviation_conj_of_isHermitian [DecidableEq d] (L : Matrix d d ℂ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (c : ℂ) :
    ((L - c • (1 : Matrix d d ℂ)) * ρ * (L - c • (1 : Matrix d d ℂ))ᴴ).trace =
      (ρ * (Lᴴ * L)).trace - star c * (ρ * L).trace - c * star (ρ * L).trace +
        (star c * c) * ρ.trace := by
  let D := L - c • (1 : Matrix d d ℂ)
  have hcyc : (D * ρ * Dᴴ).trace = (ρ * (Dᴴ * D)).trace := by
    rw [Matrix.trace_mul_comm (D * ρ) Dᴴ, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Dᴴ * D) ρ]
  have hconj_tr : (ρ * Lᴴ).trace = star (ρ * L).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, Matrix.trace_mul_comm]
  rw [hcyc]
  simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hconj_tr]
  ring

/-- Cauchy-Schwarz inequality for positive semidefinite matrices:
`|\mathrm{Tr}(\rho L)|^2 \le \mathrm{Re}\,\mathrm{Tr}(\rho)\,\mathrm{Re}\,\mathrm{Tr}(\rho`
`L^\dagger L)`. -/
theorem norm_trace_mul_sq_le_of_posSemidef (L : Matrix d d ℂ) {ρ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) :
    ‖(ρ * L).trace‖ ^ 2 ≤ RCLike.re ρ.trace * RCLike.re (ρ * (Lᴴ * L)).trace := by
  classical
  by_cases hzero : ρ = 0
  · subst hzero
    simp
  · have htr_pos : 0 < RCLike.re ρ.trace := hρ.re_trace_pos_of_ne_zero hzero
    have htr_real : ρ.trace = (RCLike.re ρ.trace : ℂ) :=
      isHermitian_trace_eq_ofReal_re hρ.isHermitian
    let c : ℂ := (ρ * L).trace / ρ.trace
    let D : Matrix d d ℂ := L - c • (1 : Matrix d d ℂ)
    have hD_psd : (D * ρ * Dᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same D
    have hre_nonneg : 0 ≤ RCLike.re (D * ρ * Dᴴ).trace := posSemidef_re_trace_nonneg hD_psd
    have htr_eq := trace_deviation_conj_of_isHermitian L hρ.isHermitian c
    have htr_ne : ρ.trace ≠ 0 := fun h0 ↦ htr_pos.ne' (by simp [h0])
    have hstar_tr : star ρ.trace = ρ.trace := by
      rw [← Matrix.trace_conjTranspose, hρ.isHermitian.eq]
    have hstar_c : star c = star (ρ * L).trace / ρ.trace := by
      simp only [c, Complex.star_def, map_div₀]
      rw [← Complex.star_def, hstar_tr]
    have hcmul : star c * (ρ * L).trace =
        ((‖(ρ * L).trace‖ ^ 2 / RCLike.re ρ.trace : ℝ) : ℂ) := by
      rw [hstar_c, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      nth_rw 1 [htr_real]
      rw [← Complex.ofReal_div]
    have hcmul' : c * star (ρ * L).trace =
        ((‖(ρ * L).trace‖ ^ 2 / RCLike.re ρ.trace : ℝ) : ℂ) := by
      simp only [c, div_mul_eq_mul_div, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      nth_rw 1 [htr_real]
      rw [← Complex.ofReal_div]
    have hcc : star c * c * ρ.trace =
        ((‖(ρ * L).trace‖ ^ 2 / RCLike.re ρ.trace : ℝ) : ℂ) := by
      rw [hstar_c]
      have h1 : (star (ρ * L).trace / ρ.trace) * ((ρ * L).trace / ρ.trace) * ρ.trace =
          (star (ρ * L).trace * (ρ * L).trace) / ρ.trace := by
        field_simp [htr_ne]
      rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      nth_rw 1 [htr_real]
      rw [← Complex.ofReal_div]
    have hc_simp :
        (ρ * (Lᴴ * L)).trace - star c * (ρ * L).trace - c * star (ρ * L).trace +
            (star c * c) * ρ.trace =
          (ρ * (Lᴴ * L)).trace -
            ((‖(ρ * L).trace‖ ^ 2 / RCLike.re ρ.trace : ℝ) : ℂ) := by
      rw [hcmul, hcmul', hcc]
      ring
    rw [hc_simp] at htr_eq
    have hre :
        RCLike.re (D * ρ * Dᴴ).trace =
          RCLike.re (ρ * (Lᴴ * L)).trace - ‖(ρ * L).trace‖ ^ 2 / RCLike.re ρ.trace := by
      rw [htr_eq, map_sub]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
    rw [hre] at hre_nonneg
    have hdiv : ‖(ρ * L).trace‖ ^ 2 / RCLike.re ρ.trace ≤ RCLike.re (ρ * (Lᴴ * L)).trace := by
      linarith
    rwa [div_le_iff₀ htr_pos, mul_comm] at hdiv

/-- Nonnegativity of collapse-operator variance `\Delta_\rho L \ge 0` for positive semidefinite
`ρ` with `\mathrm{Re}\,\mathrm{Tr}(\rho) \le 1` (proved via positivity of
`(L - \mathrm{Tr}(\rho L) \cdot 1) \rho (L - \mathrm{Tr}(\rho L) \cdot 1)^\dagger`). -/
theorem collapseVariance_nonneg_of_posSemidef (L : Matrix d d ℂ) {ρ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) (htr : RCLike.re ρ.trace ≤ 1) :
    0 ≤ collapseVariance L ρ := by
  classical
  let c : ℂ := (ρ * L).trace
  let D : Matrix d d ℂ := L - c • (1 : Matrix d d ℂ)
  have hD_psd : (D * ρ * Dᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same D
  have hre_nonneg : 0 ≤ RCLike.re (D * ρ * Dᴴ).trace := posSemidef_re_trace_nonneg hD_psd
  have htr_eq := trace_deviation_conj_of_isHermitian L hρ.isHermitian c
  have htr_real : ρ.trace = (RCLike.re ρ.trace : ℂ) :=
    isHermitian_trace_eq_ofReal_re hρ.isHermitian
  have hident :
      (ρ * (Lᴴ * L)).trace - star c * (ρ * L).trace - c * star (ρ * L).trace +
          (star c * c) * ρ.trace =
        (ρ * (Lᴴ * L)).trace - ((2 * ‖c‖ ^ 2 : ℝ) : ℂ) +
          ((‖c‖ ^ 2 * RCLike.re ρ.trace : ℝ) : ℂ) := by
    dsimp only [c]
    simp only [Complex.star_def, Complex.conj_mul', Complex.mul_conj']
    nth_rw 1 [htr_real]
    push_cast
    ring
  rw [hident] at htr_eq
  have hre_eq :
      RCLike.re (D * ρ * Dᴴ).trace =
        RCLike.re (ρ * (Lᴴ * L)).trace - 2 * ‖c‖ ^ 2 + ‖c‖ ^ 2 * RCLike.re ρ.trace := by
    rw [htr_eq, map_add, map_sub]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
  have hle : RCLike.re (D * ρ * Dᴴ).trace ≤ collapseVariance L ρ := by
    rw [hre_eq, collapseVariance_def]
    have hmul : ‖c‖ ^ 2 * RCLike.re ρ.trace ≤ ‖c‖ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left htr (sq_nonneg _)
    change RCLike.re (ρ * (Lᴴ * L)).trace - 2 * ‖c‖ ^ 2 + ‖c‖ ^ 2 * RCLike.re ρ.trace ≤
      RCLike.re (ρ * (Lᴴ * L)).trace - ‖c‖ ^ 2
    linarith
  exact hre_nonneg.trans hle

/-- Nonnegativity of collapse-operator variance `\Delta_\rho L \ge 0` for any density matrix. -/
theorem collapseVariance_nonneg_of_isDensityMatrix (L : Matrix d d ℂ) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    0 ≤ collapseVariance L ρ :=
  collapseVariance_nonneg_of_posSemidef L hρ.posSemidef (by rw [hρ.re_trace])

end FluctuationDissipationAlgebra

/-! ### 3. Lindblad semigroup ODE, Duhamel derivative, and positivity -/

section LindbladODEAndPositivity

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Semigroup addition law for `expLindbladPropagator`. -/
theorem expLindbladPropagator_add (H : Matrix d d ℂ) (γ : ℝ) (L : Matrix d d ℂ) (s t : ℝ) :
    expLindbladPropagator H γ L (s + t) =
      (expLindbladPropagator H γ L s).comp (expLindbladPropagator H γ L t) := by
  simp only [expLindbladPropagator_def, expLinearMap_smul_add]

/-- Single-channel Lindblad master equation ODE: `t ↦ expLindbladPropagator H γ L t ρ₀` solves
`\dot{\rho} = \mathcal{L}(\rho)`. -/
theorem hasDerivAt_expLindbladPropagator (H : Matrix d d ℂ) (γ : ℝ) (L ρ₀ : Matrix d d ℂ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expLindbladPropagator H γ L s ρ₀)
      (lindbladGenerator H γ L (expLindbladPropagator H γ L t ρ₀)) t := by
  simpa only [expLindbladPropagator_def] using
    hasDerivAt_expLinearMap (lindbladGenerator H γ L) ρ₀ t

/-- Multi-channel Lindblad master equation ODE. -/
theorem hasDerivAt_expMultiLindbladPropagator {ι : Type*} [Fintype ι] (H : Matrix d d ℂ)
    (γ : ι → ℝ) (L : ι → Matrix d d ℂ) (ρ₀ : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expMultiLindbladPropagator H γ L s ρ₀)
      (multiLindbladGenerator H γ L (expMultiLindbladPropagator H γ L t ρ₀)) t := by
  simpa only [expMultiLindbladPropagator_def] using
    hasDerivAt_expLinearMap (multiLindbladGenerator H γ L) ρ₀ t

/-- Duhamel derivative of `γ ↦ expLindbladPropagator H γ L t ρ₀` at `γ = 0`. -/
theorem hasDerivAt_expLindbladPropagator_noise {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L ρ₀ : Matrix d d ℂ) (t : ℝ) :
    HasDerivAt (fun γ : ℝ ↦ expLindbladPropagator H γ L t ρ₀)
      (∫ s in (0 : ℝ)..1,
        t • Matrix.unitaryChannel (unitaryEvol H ((1 - s) * t))
          (dissipatorTerm L (Matrix.unitaryChannel (unitaryEvol H (s * t)) ρ₀))) 0 := by
  let Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := t • hamiltonianMap H
  let Ψ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ := t • dissipatorOp L
  have hd := hasDerivAt_expLinearMap_perturbation Φ Ψ ρ₀
  have hfun :
      (fun γ : ℝ ↦ expLinearMap (Φ + γ • Ψ) ρ₀) =
        fun γ : ℝ ↦ expLindbladPropagator H γ L t ρ₀ := by
    funext γ
    rw [expLindbladPropagator_def]
    congr 2
    ext1 X
    simp only [Φ, Ψ, LinearMap.add_apply, LinearMap.smul_apply, lindbladGenerator_apply,
      hamiltonianMap_apply, dissipatorOp_apply]
    simp only [smul_add, smul_smul]
    rw [mul_comm γ t, ← smul_smul, ← smul_one_smul ℂ γ (dissipatorTerm L X),
      Complex.real_smul, mul_one]
  have hderiv :
      (∫ s in (0 : ℝ)..1, expLinearMap ((1 - s) • Φ) (Ψ (expLinearMap (s • Φ) ρ₀))) =
        ∫ s in (0 : ℝ)..1,
          t • Matrix.unitaryChannel (unitaryEvol H ((1 - s) * t))
            (dissipatorTerm L (Matrix.unitaryChannel (unitaryEvol H (s * t)) ρ₀)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have h1 : expLinearMap ((1 - s) • Φ) =
        Matrix.unitaryChannel (unitaryEvol H ((1 - s) * t)) := by
      rw [show (1 - s) • Φ = ((1 - s) * t) • hamiltonianMap H by simp only [Φ, smul_smul]]
      exact expLinearMap_hamiltonianMap_eq_unitaryChannel hH ((1 - s) * t)
    have h2 : expLinearMap (s • Φ) = Matrix.unitaryChannel (unitaryEvol H (s * t)) := by
      rw [show s • Φ = (s * t) • hamiltonianMap H by simp only [Φ, smul_smul]]
      exact expLinearMap_hamiltonianMap_eq_unitaryChannel hH (s * t)
    rw [h1, h2]
    simp only [Ψ, LinearMap.smul_apply, dissipatorOp_apply]
    exact LinearMap.map_smul_of_tower _ t _
  rw [hfun, hderiv] at hd
  exact hd

/-- Unitary evolution preserves `IsPureState` when the Hamiltonian is Hermitian. -/
theorem IsPureState.unitaryChannel_unitaryEvol {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : IsPureState ρ₀) :
    IsPureState (Matrix.unitaryChannel (unitaryEvol H t) ρ₀) := by
  simpa only [Matrix.unitaryChannel_apply, coe_unitaryEvolUnitary] using
    hρ₀.conj_unitary (unitaryEvolUnitary hH t)

private lemma norm_exp_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1) (y : 𝔸) :
    ‖NormedSpace.exp y - 1‖ ≤ Real.exp ‖y‖ * ‖y‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hint := TauCeti.exp_add_sub_exp_eq_integral (0 : 𝔸) y
  simp only [zero_add, smul_zero, NormedSpace.exp_zero, mul_one] at hint
  rw [hint]
  have hle : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖NormedSpace.exp ((1 - u) • y) * y‖ ≤ Real.exp ‖y‖ * ‖y‖ := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have h0 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have h1 : 1 - u ≤ 1 := sub_le_self 1 hu.1.le
    have hnorm : ‖(1 - u) • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg y) h1
    calc
      ‖NormedSpace.exp ((1 - u) • y) * y‖
        ≤ ‖NormedSpace.exp ((1 - u) • y)‖ * ‖y‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖(1 - u) • y‖ * ‖y‖ := by
          gcongr
          exact TauCeti.norm_exp_le_exp_norm h_one _
      _ ≤ Real.exp ‖y‖ * ‖y‖ := by gcongr
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hle

private lemma norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ Real.exp ‖x‖ * ‖x‖ ^ 2 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hint : NormedSpace.exp x - (1 + x) =
      ∫ t in (0 : ℝ)..1, (NormedSpace.exp ((1 - t) • x) - 1) * x := by
    have h1 := TauCeti.exp_add_sub_exp_eq_integral (0 : 𝔸) x
    simp only [zero_add, smul_zero, NormedSpace.exp_zero, mul_one] at h1
    have h2 : (∫ _t in (0 : ℝ)..1, x) = x := by simp
    have hsub_eq : NormedSpace.exp x - (1 + x) = (NormedSpace.exp x - 1) - x := by abel
    rw [hsub_eq, h1]
    conv_lhs => rhs; rw [← h2]
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [sub_mul, one_mul]
  rw [hint]
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(NormedSpace.exp ((1 - t) • x) - 1) * x‖ ≤ Real.exp ‖x‖ * ‖x‖ ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1 : 1 - t ≤ 1 := sub_le_self 1 ht.1.le
    have hnorm : ‖(1 - t) • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg x) h1
    calc
      ‖(NormedSpace.exp ((1 - t) • x) - 1) * x‖
        ≤ ‖NormedSpace.exp ((1 - t) • x) - 1‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ (Real.exp ‖(1 - t) • x‖ * ‖(1 - t) • x‖) * ‖x‖ := by
          gcongr
          exact norm_exp_sub_one_le h_one _
      _ ≤ (Real.exp ‖x‖ * ‖x‖) * ‖x‖ := by gcongr
      _ = Real.exp ‖x‖ * ‖x‖ ^ 2 := by ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hle

private lemma norm_pow_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸] {B₁ B₂ : 𝔸} {M : ℝ}
    (hM : 1 ≤ M) (hB₁ : ‖B₁‖ ≤ M) (hB₂ : ‖B₂‖ ≤ M) :
    ∀ k : ℕ, ‖B₁ ^ k - B₂ ^ k‖ ≤ (k : ℝ) * M ^ k * ‖B₁ - B₂‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp only [zero_add, pow_one, Nat.cast_one, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hM
    | succ m =>
      have hpow1 : ‖B₁ ^ (m + 1)‖ ≤ M ^ (m + 1) :=
        (norm_pow_le' B₁ (Nat.succ_pos m)).trans
          (pow_le_pow_left₀ (norm_nonneg B₁) hB₁ (m + 1))
      have hsplit : B₁ ^ (m + 1 + 1) - B₂ ^ (m + 1 + 1) =
          B₁ ^ (m + 1) * (B₁ - B₂) + (B₁ ^ (m + 1) - B₂ ^ (m + 1)) * B₂ := by
        rw [pow_succ B₁ (m + 1), pow_succ B₂ (m + 1)]
        noncomm_ring
      rw [hsplit]
      have hM_nonneg : 0 ≤ M := zero_le_one.trans hM
      calc
        ‖B₁ ^ (m + 1) * (B₁ - B₂) + (B₁ ^ (m + 1) - B₂ ^ (m + 1)) * B₂‖
          ≤ ‖B₁ ^ (m + 1) * (B₁ - B₂)‖ + ‖(B₁ ^ (m + 1) - B₂ ^ (m + 1)) * B₂‖ :=
            norm_add_le _ _
        _ ≤ ‖B₁ ^ (m + 1)‖ * ‖B₁ - B₂‖ + ‖B₁ ^ (m + 1) - B₂ ^ (m + 1)‖ * ‖B₂‖ := by
            gcongr <;> exact norm_mul_le _ _
        _ ≤ M ^ (m + 1) * ‖B₁ - B₂‖ +
              (((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖B₁ - B₂‖) * M := by gcongr
        _ = (1 + ((m + 1 : ℕ) : ℝ) * M) * M ^ (m + 1) * ‖B₁ - B₂‖ := by ring
        _ ≤ (M + ((m + 1 : ℕ) : ℝ) * M) * M ^ (m + 1) * ‖B₁ - B₂‖ := by gcongr
        _ = ((m + 1 + 1 : ℕ) : ℝ) * M ^ (m + 1 + 1) * ‖B₁ - B₂‖ := by
            rw [pow_succ']
            push_cast
            ring

private lemma tendsto_pow_euler_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1) (A E : 𝔸) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((1 : 𝔸) + (N : ℝ)⁻¹ • A + ((N : ℝ)⁻¹ ^ 2) • E) ^ N)
      Filter.atTop (nhds (NormedSpace.exp A)) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let C : ℝ := ‖A‖ + ‖E‖
  let K : ℝ := Real.exp C * (Real.exp ‖A‖ * ‖A‖ ^ 2 + ‖E‖)
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      ‖((1 : 𝔸) + (N : ℝ)⁻¹ • A + ((N : ℝ)⁻¹ ^ 2) • E) ^ N - NormedSpace.exp A‖ ≤
        (N : ℝ)⁻¹ * K := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    let r : ℝ := (N : ℝ)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr hN_pos
    have hr_le_one : r ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN)
    have hr_sq_le : r ^ 2 ≤ r := by
      rw [sq]
      exact mul_le_of_le_one_left hr_pos.le hr_le_one
    let B₁ : 𝔸 := (1 : 𝔸) + r • A + r ^ 2 • E
    let B₂ : 𝔸 := NormedSpace.exp (r • A)
    let M : ℝ := Real.exp (r * C)
    have hC_nonneg : 0 ≤ C := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hM1 : 1 ≤ M := Real.one_le_exp (mul_nonneg hr_pos.le hC_nonneg)
    have hB₁_le : ‖B₁‖ ≤ M := by
      calc
        ‖B₁‖ ≤ ‖(1 : 𝔸) + r • A‖ + ‖r ^ 2 • E‖ := norm_add_le _ _
        _ ≤ (‖(1 : 𝔸)‖ + ‖r • A‖) + ‖r ^ 2 • E‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 1 + r * ‖A‖ + r ^ 2 * ‖E‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_pos.le,
              Real.norm_of_nonneg (sq_nonneg r)]
            gcongr
        _ ≤ 1 + r * ‖A‖ + r * ‖E‖ := by gcongr
        _ = r * C + 1 := by simp only [C]; ring
        _ ≤ Real.exp (r * C) := Real.add_one_le_exp (r * C)
    have hB₂_le : ‖B₂‖ ≤ M := by
      calc
        ‖B₂‖ ≤ Real.exp ‖r • A‖ := TauCeti.norm_exp_le_exp_norm h_one _
        _ = Real.exp (r * ‖A‖) := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        _ ≤ Real.exp (r * C) := by gcongr; exact le_add_of_nonneg_right (norm_nonneg _)
    have hB₂_pow : B₂ ^ N = NormedSpace.exp A := by
      have hnr : (N : ℝ) * r = 1 := mul_inv_cancel₀ hN_pos.ne'
      calc
        B₂ ^ N = NormedSpace.exp (N • (r • A)) := (NormedSpace.exp_nsmul N (r • A)).symm
        _ = NormedSpace.exp (((N : ℝ) * r) • A) := by
            rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        _ = NormedSpace.exp A := by rw [hnr, one_smul]
    have hMN : M ^ N = Real.exp C := by
      have hnr : (N : ℝ) * r = 1 := mul_inv_cancel₀ hN_pos.ne'
      calc
        M ^ N = Real.exp ((N : ℝ) * (r * C)) := (Real.exp_nat_mul (r * C) N).symm
        _ = Real.exp (((N : ℝ) * r) * C) := by ring_nf
        _ = Real.exp C := by rw [hnr, one_mul]
    have hdiff : ‖B₁ - B₂‖ ≤ r ^ 2 * (Real.exp ‖A‖ * ‖A‖ ^ 2 + ‖E‖) := by
      have hsplit : B₁ - B₂ = (1 + r • A - NormedSpace.exp (r • A)) + r ^ 2 • E := by
        simp only [B₁, B₂]; abel
      have hnorm_rA : ‖r • A‖ ≤ ‖A‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hr_le_one
      calc
        ‖B₁ - B₂‖ ≤ ‖1 + r • A - NormedSpace.exp (r • A)‖ + ‖r ^ 2 • E‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ = ‖NormedSpace.exp (r • A) - (1 + r • A)‖ + r ^ 2 * ‖E‖ := by
            rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
        _ ≤ Real.exp ‖r • A‖ * ‖r • A‖ ^ 2 + r ^ 2 * ‖E‖ := by
            gcongr
            exact norm_exp_sub_one_sub_le h_one (r • A)
        _ = Real.exp ‖r • A‖ * (r ^ 2 * ‖A‖ ^ 2) + r ^ 2 * ‖E‖ := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow]
        _ ≤ Real.exp ‖A‖ * (r ^ 2 * ‖A‖ ^ 2) + r ^ 2 * ‖E‖ := by gcongr
        _ = r ^ 2 * (Real.exp ‖A‖ * ‖A‖ ^ 2 + ‖E‖) := by ring
    have hpow_sub := norm_pow_sub_pow_le hM1 hB₁_le hB₂_le N
    rw [hB₂_pow, hMN] at hpow_sub
    have hnr : (N : ℝ) * r ^ 2 = r := by
      calc
        (N : ℝ) * r ^ 2 = ((N : ℝ) * r) * r := by ring
        _ = r := by rw [mul_inv_cancel₀ hN_pos.ne', one_mul]
    calc
      ‖B₁ ^ N - NormedSpace.exp A‖ ≤ (N : ℝ) * Real.exp C * ‖B₁ - B₂‖ := hpow_sub
      _ ≤ (N : ℝ) * Real.exp C * (r ^ 2 * (Real.exp ‖A‖ * ‖A‖ ^ 2 + ‖E‖)) := by gcongr
      _ = ((N : ℝ) * r ^ 2) * K := by simp only [K]; ring
      _ = r * K := by rw [hnr]
  have hzero : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * K) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_nhds_zero_nat.mul_const K
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero)

/-- Unconditional positivity preservation of the multi-channel Lindblad semigroup propagator for
Hermitian `H`, `0 ≤ γ k`, and `0 ≤ t`, proved via Trotter-Euler Kraus steps and closedness of
the positive semidefinite cone. -/
theorem PosSemidef.expMultiLindbladPropagator {ι : Type*} [Fintype ι] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) {γ : ι → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : ι → Matrix d d ℂ) {t : ℝ}
    (ht : 0 ≤ t) {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) :
    (Papers.arxiv_2302_04543.expMultiLindbladPropagator H γ L t ρ).PosSemidef := by
  let G : Matrix d d ℂ :=
    Complex.I • H + (1 / 2 : ℂ) • ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k)
  have hG_star : Gᴴ =
      -Complex.I • H + (1 / 2 : ℂ) • ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k) := by
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [Complex.star_def, map_div₀, map_one, map_ofNat]
    simp only [G, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, hhalf, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, neg_smul]
  let K₀ : ℝ → Matrix d d ℂ := fun δ ↦ (1 : Matrix d d ℂ) - (δ : ℂ) • G
  let K₁ : ℝ → ι → Matrix d d ℂ := fun δ k ↦ (Real.sqrt (γ k * δ) : ℂ) • L k
  let stepLM : ℝ → (Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) := fun δ ↦
    { toFun := fun X ↦ K₀ δ * X * (K₀ δ)ᴴ + ∑ k : ι, K₁ δ k * X * (K₁ δ k)ᴴ
      map_add' := fun X Y ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_add, RingHom.id_apply] }
  have hstep_psd : ∀ δ : ℝ, ∀ ⦃X : Matrix d d ℂ⦄, X.PosSemidef → (stepLM δ X).PosSemidef := by
    intro δ X hX
    exact (hX.mul_mul_conjTranspose_same (K₀ δ)).add
      (Matrix.posSemidef_sum Finset.univ fun k _ ↦ hX.mul_mul_conjTranspose_same (K₁ δ k))
  let R : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
    { toFun := fun X ↦ G * X * Gᴴ
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hstep_expand : ∀ {δ : ℝ}, 0 ≤ δ →
      stepLM δ = LinearMap.id + δ • multiLindbladGenerator H γ L + (δ ^ 2) • R := by
    intro δ hδ
    ext1 X
    simp only [stepLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, multiLindbladGenerator_apply, R]
    have hK₀_star : (K₀ δ)ᴴ = (1 : Matrix d d ℂ) - (δ : ℂ) • Gᴴ := by
      simp only [K₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal]
    have hterm0 : K₀ δ * X * (K₀ δ)ᴴ =
        X - (δ : ℂ) • (G * X + X * Gᴴ) + ((δ ^ 2 : ℝ) : ℂ) • (G * X * Gᴴ) := by
      rw [hK₀_star]
      simp only [K₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul, ← sq,
        ← Complex.ofReal_pow]
      abel
    have hterm1 : ∑ k : ι, K₁ δ k * X * (K₁ δ k)ᴴ =
        (δ : ℂ) • ∑ k : ι, (γ k : ℂ) • (L k * X * (L k)ᴴ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : (Real.sqrt (γ k * δ) : ℂ) * (Real.sqrt (γ k * δ) : ℂ) =
          ((γ k * δ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hγ k) hδ)]
      simp only [K₁, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, smul_smul, hsq, Complex.ofReal_mul]
      rw [mul_comm (γ k : ℂ) (δ : ℂ)]
    have hG_cancel :
        -(G * X + X * Gᴴ) + ∑ k : ι, (γ k : ℂ) • (L k * X * (L k)ᴴ) =
          hamiltonianMap H X + ∑ k : ι, (γ k : ℂ) • dissipatorTerm (L k) X := by
      rw [hG_star]
      simp only [G, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, hamiltonianMap_apply, dissipatorTerm_def,
        smul_sub, smul_add, neg_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hhalf_sum :
          ∑ k : ι, ((γ k : ℂ) * (1 / 2 : ℂ)) • ((L k)ᴴ * L k * X) =
            (1 / 2 : ℂ) • ∑ k : ι, (γ k : ℂ) • ((L k)ᴴ * L k * X) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm (γ k : ℂ) (1 / 2 : ℂ), smul_smul]
      have hhalf_sum' :
          ∑ k : ι, ((γ k : ℂ) * (1 / 2 : ℂ)) • (X * ((L k)ᴴ * L k)) =
            (1 / 2 : ℂ) • ∑ k : ι, (γ k : ℂ) • (X * ((L k)ᴴ * L k)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm (γ k : ℂ) (1 / 2 : ℂ), smul_smul]
      simp only [smul_smul] at hhalf_sum hhalf_sum' ⊢
      rw [hhalf_sum, hhalf_sum']
      abel
    rw [hterm0, hterm1, ← smul_one_smul ℂ δ _, ← smul_one_smul ℂ (δ ^ 2) _]
    simp only [Complex.real_smul, mul_one]
    calc
      X - (δ : ℂ) • (G * X + X * Gᴴ) + ((δ ^ 2 : ℝ) : ℂ) • (G * X * Gᴴ) +
          (δ : ℂ) • ∑ k : ι, (γ k : ℂ) • (L k * X * (L k)ᴴ)
        = X + (δ : ℂ) • (-(G * X + X * Gᴴ) + ∑ k : ι, (γ k : ℂ) • (L k * X * (L k)ᴴ)) +
            ((δ ^ 2 : ℝ) : ℂ) • (G * X * Gᴴ) := by
          simp only [smul_add, smul_neg]
          abel
      _ = X + (δ : ℂ) • (hamiltonianMap H X + ∑ k : ι, (γ k : ℂ) • dissipatorTerm (L k) X) +
            ((δ ^ 2 : ℝ) : ℂ) • (G * X * Gᴴ) := by
          rw [hG_cancel]
  let Φ : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := (multiLindbladGenerator H γ L).toContinuousLinearMap
  let Rclm : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := R.toContinuousLinearMap
  let A : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := t • Φ
  let E : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := (t ^ 2) • Rclm
  let B : ℕ → (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) :=
    fun N ↦ 1 + (N : ℝ)⁻¹ • A + ((N : ℝ)⁻¹ ^ 2) • E
  have hB_psd : ∀ N : ℕ, 1 ≤ N → ((B N ^ N) ρ).PosSemidef := by
    intro N hN
    have hδ : 0 ≤ t / (N : ℝ) := div_nonneg ht (Nat.cast_nonneg N)
    have hBN_eq : B N = (stepLM (t / (N : ℝ))).toContinuousLinearMap := by
      ext1 X
      rw [hstep_expand hδ]
      simp only [B, A, E, Φ, Rclm, add_apply, one_apply_eq_self, smul_apply]
      change X + (N : ℝ)⁻¹ • (t • (multiLindbladGenerator H γ L) X) +
          ((N : ℝ)⁻¹ ^ 2) • (t ^ 2 • R X) =
        X + (t / (N : ℝ)) • (multiLindbladGenerator H γ L) X + (t / (N : ℝ)) ^ 2 • R X
      rw [smul_smul, smul_smul, div_eq_inv_mul, ← mul_pow]
    have hpow_psd : ∀ k : ℕ, ((B N ^ k) ρ).PosSemidef := by
      intro k
      induction k with
      | zero => simpa using hρ
      | succ k ih =>
        have hstep_eq : (B N ^ (k + 1)) ρ = stepLM (t / (N : ℝ)) ((B N ^ k) ρ) := by
          rw [pow_succ', mul_apply_eq_comp, hBN_eq]
          rfl
        rw [hstep_eq]
        exact hstep_psd (t / (N : ℝ)) ih
    exact hpow_psd N
  have htend : Filter.Tendsto (fun N : ℕ ↦ (B N ^ N) ρ) Filter.atTop
      (nhds (Papers.arxiv_2302_04543.expMultiLindbladPropagator H γ L t ρ)) := by
    have hclm := tendsto_pow_euler_exp ContinuousLinearMap.norm_id_le A E
    have hev := ((ContinuousLinearMap.apply ℂ (Matrix d d ℂ) ρ).continuous.tendsto _).comp hclm
    have htarget :
        (NormedSpace.exp A) ρ =
          Papers.arxiv_2302_04543.expMultiLindbladPropagator H γ L t ρ := by
      have hsm : (t • multiLindbladGenerator H γ L).toContinuousLinearMap = A := by
        ext1 X; simp [A, Φ]
      rw [expMultiLindbladPropagator_def, expLinearMap_def, hsm]
      rfl
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, htarget] using hev
  exact Matrix.nonneg_iff_posSemidef.1 (ge_of_tendsto htend
    (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ (hB_psd N hN).nonneg⟩))

/-- Unconditional density-matrix preservation of `expMultiLindbladPropagator` for Hermitian `H`,
`0 ≤ γ k`, and `0 ≤ t`. -/
theorem IsDensityMatrix.expMultiLindbladPropagator {ι : Type*} [Fintype ι] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) {γ : ι → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : ι → Matrix d d ℂ) {t : ℝ}
    (ht : 0 ≤ t) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    (Papers.arxiv_2302_04543.expMultiLindbladPropagator H γ L t ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨PosSemidef.expMultiLindbladPropagator hH hγ L ht hρ.posSemidef, ?_⟩
  rw [(Matrix.isTracePreservingMap_iff.mp
    (isTracePreservingMap_expMultiLindbladPropagator H γ L t)) ρ, hρ.trace]

/-- Unconditional positivity preservation of the single-channel Lindblad semigroup propagator for
Hermitian `H`, `0 ≤ γ`, and `0 ≤ t`. -/
theorem PosSemidef.expLindbladPropagator {H : Matrix d d ℂ} (hH : H.IsHermitian) {γ : ℝ}
    (hγ : 0 ≤ γ) (L : Matrix d d ℂ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) :
    (Papers.arxiv_2302_04543.expLindbladPropagator H γ L t ρ).PosSemidef := by
  have heq : Papers.arxiv_2302_04543.expLindbladPropagator H γ L t =
      Papers.arxiv_2302_04543.expMultiLindbladPropagator H (fun _ : Unit ↦ γ) (fun _ : Unit ↦ L)
        t := by
    rw [expLindbladPropagator_def, expMultiLindbladPropagator_def,
      multiLindbladGenerator_unique]
  rw [heq]
  exact PosSemidef.expMultiLindbladPropagator hH (fun _ ↦ hγ) (fun _ ↦ L) ht hρ

/-- Unconditional density-matrix preservation of the single-channel Lindblad semigroup propagator
for Hermitian `H`, `0 ≤ γ`, and `0 ≤ t`. -/
theorem IsDensityMatrix.expLindbladPropagator {H : Matrix d d ℂ} (hH : H.IsHermitian) {γ : ℝ}
    (hγ : 0 ≤ γ) (L : Matrix d d ℂ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    (Papers.arxiv_2302_04543.expLindbladPropagator H γ L t ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨PosSemidef.expLindbladPropagator hH hγ L ht hρ.posSemidef, ?_⟩
  rw [(Matrix.isTracePreservingMap_iff.mp
    (isTracePreservingMap_expLindbladPropagator H γ L t)) ρ, hρ.trace]

end LindbladODEAndPositivity

/-! ### 4. Trajectory perturbation bounds and Fluctuation-Dissipation Theorem -/

section FluctuationDissipationTheorem

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma l2_opNorm_dissipatorTerm_le (L X : Matrix d d ℂ) :
    ‖dissipatorTerm L X‖ ≤ 2 * ‖L‖ ^ 2 * ‖X‖ := by
  rw [dissipatorTerm_def]
  have h1 : ‖L * X * Lᴴ‖ ≤ ‖L‖ ^ 2 * ‖X‖ := by
    calc
      ‖L * X * Lᴴ‖ ≤ ‖L * X‖ * ‖Lᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖L‖ * ‖X‖) * ‖L‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ = ‖L‖ ^ 2 * ‖X‖ := by ring
  have h2 : ‖Lᴴ * L * X‖ ≤ ‖L‖ ^ 2 * ‖X‖ := by
    calc
      ‖Lᴴ * L * X‖ ≤ ‖Lᴴ * L‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖L‖ * ‖L‖) * ‖X‖ := by
          gcongr
          simpa only [Matrix.l2_opNorm_conjTranspose] using Matrix.l2_opNorm_mul Lᴴ L
      _ = ‖L‖ ^ 2 * ‖X‖ := by ring
  have h3 : ‖X * (Lᴴ * L)‖ ≤ ‖L‖ ^ 2 * ‖X‖ := by
    calc
      ‖X * (Lᴴ * L)‖ ≤ ‖X‖ * ‖Lᴴ * L‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖X‖ * (‖L‖ * ‖L‖) := by
          gcongr
          simpa only [Matrix.l2_opNorm_conjTranspose] using Matrix.l2_opNorm_mul Lᴴ L
      _ = ‖L‖ ^ 2 * ‖X‖ := by ring
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  calc
    ‖L * X * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * X + X * (Lᴴ * L))‖
      ≤ ‖L * X * Lᴴ‖ + ‖(1 / 2 : ℂ) • (Lᴴ * L * X + X * (Lᴴ * L))‖ := norm_sub_le _ _
    _ ≤ ‖L‖ ^ 2 * ‖X‖ + (1 / 2 : ℝ) * ‖Lᴴ * L * X + X * (Lᴴ * L)‖ := by
        rw [norm_smul, hhalf]
        gcongr
    _ ≤ ‖L‖ ^ 2 * ‖X‖ + (1 / 2 : ℝ) * (‖Lᴴ * L * X‖ + ‖X * (Lᴴ * L)‖) := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖L‖ ^ 2 * ‖X‖ + (1 / 2 : ℝ) * (‖L‖ ^ 2 * ‖X‖ + ‖L‖ ^ 2 * ‖X‖) := by gcongr
    _ = 2 * ‖L‖ ^ 2 * ‖X‖ := by ring

private lemma opNorm_dissipatorOp_le (L : Matrix d d ℂ) :
    ‖(dissipatorOp L).toContinuousLinearMap‖ ≤ 2 * ‖L‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
  simpa only [LinearMap.coe_toContinuousLinearMap', dissipatorOp_apply] using
    l2_opNorm_dissipatorTerm_le L X

/-- Explicit `O((\gamma t)^2)` remainder bound for the `H = 0` Lindblad trajectory expansion
`\rho(t) = \rho_0 - \gamma t M + O((\gamma t)^2)` valid for all `γ, t : ℝ`. -/
theorem norm_expLindbladPropagator_zero_ham_sub_first_order_le (L ρ₀ : Matrix d d ℂ) (γ t : ℝ) :
    ‖expLindbladPropagator 0 γ L t ρ₀ - (ρ₀ - (γ * t : ℂ) • krausPerturbationM L ρ₀)‖ ≤
      Real.exp (|γ * t| * (2 * ‖L‖ ^ 2)) * (2 * ‖L‖ ^ 2) ^ 2 * ‖ρ₀‖ * (γ * t) ^ 2 := by
  let Ψ : Matrix d d ℂ →L[ℂ] Matrix d d ℂ := (dissipatorOp L).toContinuousLinearMap
  have hprop : expLindbladPropagator 0 γ L t ρ₀ = (NormedSpace.exp ((γ * t) • Ψ)) ρ₀ := by
    have hgen : t • lindbladGenerator 0 γ L = (γ * t) • dissipatorOp L := by
      ext1 X
      simp only [LinearMap.smul_apply, lindbladGenerator_apply, hamiltonianMap_zero,
        LinearMap.zero_apply, zero_add, dissipatorOp_apply]
      rw [← smul_one_smul ℂ t _, ← smul_one_smul ℂ (γ * t) _, Complex.real_smul,
        Complex.real_smul, mul_one, mul_one, smul_smul, mul_comm (t : ℂ) (γ : ℂ),
        ← Complex.ofReal_mul]
    have hclm : (t • lindbladGenerator 0 γ L).toContinuousLinearMap = (γ * t) • Ψ := by
      ext1 X
      simp [hgen, Ψ]
    rw [expLindbladPropagator_def, expLinearMap_def, hclm]
    rfl
  have hfirst : ρ₀ - (γ * t : ℂ) • krausPerturbationM L ρ₀ = (1 + (γ * t) • Ψ) ρ₀ := by
    rw [krausPerturbationM_eq_neg_dissipatorTerm, smul_neg, sub_neg_eq_add, add_apply,
      one_apply_eq_self, smul_apply]
    simp only [Ψ, LinearMap.coe_toContinuousLinearMap', dissipatorOp_apply]
    rw [← smul_one_smul ℂ (γ * t) _, Complex.real_smul, mul_one, Complex.ofReal_mul]
  rw [hprop, hfirst, ← sub_apply]
  have hΨ : ‖Ψ‖ ≤ 2 * ‖L‖ ^ 2 := opNorm_dissipatorOp_le L
  have hnorm_x : ‖(γ * t) • Ψ‖ ≤ |γ * t| * (2 * ‖L‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
  calc
    ‖(NormedSpace.exp ((γ * t) • Ψ) - (1 + (γ * t) • Ψ)) ρ₀‖
      ≤ ‖NormedSpace.exp ((γ * t) • Ψ) - (1 + (γ * t) • Ψ)‖ * ‖ρ₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Real.exp ‖(γ * t) • Ψ‖ * ‖(γ * t) • Ψ‖ ^ 2) * ‖ρ₀‖ := by
        gcongr
        exact norm_exp_sub_one_sub_le ContinuousLinearMap.norm_id_le ((γ * t) • Ψ)
    _ ≤ (Real.exp (|γ * t| * (2 * ‖L‖ ^ 2)) * (|γ * t| * (2 * ‖L‖ ^ 2)) ^ 2) * ‖ρ₀‖ := by
        gcongr
    _ = Real.exp (|γ * t| * (2 * ‖L‖ ^ 2)) * (2 * ‖L‖ ^ 2) ^ 2 * ‖ρ₀‖ * (γ * t) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring

/-- Quantitative `O((\gamma t)^2)` bound on the `H = 0` trajectory perturbation
`\rho(t) - (\rho_0 - \gamma t M)` when `|\gamma t| \le 1`. -/
theorem expLindbladPropagator_zero_ham_first_order_bound (L ρ₀ : Matrix d d ℂ) {γ t : ℝ}
    (hγt : |γ * t| ≤ 1) :
    ‖expLindbladPropagator 0 γ L t ρ₀ - (ρ₀ - (γ * t : ℂ) • krausPerturbationM L ρ₀)‖ ≤
      Real.exp (2 * ‖L‖ ^ 2) * (2 * ‖L‖ ^ 2) ^ 2 * ‖ρ₀‖ * (γ * t) ^ 2 := by
  refine (norm_expLindbladPropagator_zero_ham_sub_first_order_le L ρ₀ γ t).trans ?_
  have hle : |γ * t| * (2 * ‖L‖ ^ 2) ≤ 2 * ‖L‖ ^ 2 :=
    mul_le_of_le_one_left (by positivity) hγt
  gcongr

private def traceCLM (m : Type*) [Fintype m] [DecidableEq m] : Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace
      map_add' := fun _ _ ↦ Matrix.trace_add _ _
      map_smul' := fun _ _ ↦ Matrix.trace_smul _ _ }
    (Fintype.card m : ℝ) fun X ↦ by
      simpa [RingHom.id_apply] using Matrix.norm_trace_le_card_mul_l2_opNorm X

private lemma traceCLM_apply (X : Matrix d d ℂ) : traceCLM d X = X.trace := by rfl

omit [DecidableEq d] in
private lemma hasDerivAt_re_trace_mul_target
    {ρ : ℝ → Matrix d d ℂ} {ρ' : Matrix d d ℂ} {σ : ℝ → Matrix d d ℂ} {σ' : Matrix d d ℂ}
    {s₀ : ℝ} (hρ : HasDerivAt ρ ρ' s₀) (hσ : HasDerivAt σ σ' s₀) :
    HasDerivAt (fun s : ℝ ↦ 1 - RCLike.re (ρ s * σ s).trace)
      (-RCLike.re (ρ' * σ s₀ + ρ s₀ * σ').trace) s₀ := by
  classical
  have hprod : HasDerivAt (fun s : ℝ ↦ ρ s * σ s) (ρ' * σ s₀ + ρ s₀ * σ') s₀ :=
    hρ.mul hσ
  have htr := ((traceCLM d).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s₀ hprod
  have hre := ((RCLike.reCLM (K := ℂ)).hasFDerivAt.comp_hasDerivAt s₀ htr).const_sub (1 : ℝ)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_restrictScalars', RCLike.reCLM_apply, traceCLM_apply] using hre

/-- Time-0 derivative of `1 - \mathrm{Re}\,\mathrm{Tr}(\rho(s)\rho^*(s))` for a general
Hermitian Hamiltonian `H` and pure initial state `ρ₀`. -/
theorem hasDerivAt_infidelity_trace_zero_time {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (γ : ℝ) (L : Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : IsPureState ρ₀) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - RCLike.re (expLindbladPropagator H γ L s ρ₀ *
        Matrix.unitaryChannel (unitaryEvol H s) ρ₀).trace)
      (γ * collapseVariance L ρ₀) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ expLindbladPropagator H γ L s ρ₀)
      (lindbladGenerator H γ L ρ₀) 0 := by
    simpa only [expLindbladPropagator_zero, LinearMap.id_apply] using
      hasDerivAt_expLindbladPropagator H γ L ρ₀ 0
  have h2 : HasDerivAt (fun s : ℝ ↦ Matrix.unitaryChannel (unitaryEvol H s) ρ₀)
      (hamiltonianMap H ρ₀) 0 := by
    have heq : (fun s : ℝ ↦ expLinearMap (s • hamiltonianMap H) ρ₀) =
        fun s : ℝ ↦ Matrix.unitaryChannel (unitaryEvol H s) ρ₀ := by
      funext s
      rw [expLinearMap_hamiltonianMap_eq_unitaryChannel hH s]
    have hd := hasDerivAt_expLinearMap (hamiltonianMap H) ρ₀ 0
    rw [heq, zero_smul, expLinearMap_zero, LinearMap.id_apply] at hd
    exact hd
  have hd := hasDerivAt_re_trace_mul_target h1 h2
  have hsimp :
      -RCLike.re (lindbladGenerator H γ L ρ₀ *
          Matrix.unitaryChannel (unitaryEvol H 0) ρ₀ +
          expLindbladPropagator H γ L 0 ρ₀ * hamiltonianMap H ρ₀).trace =
        γ * collapseVariance L ρ₀ := by
    simp only [unitaryEvol_zero, Matrix.unitaryChannel_apply, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, expLindbladPropagator_zero, LinearMap.id_apply,
      lindbladGenerator_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    have htrH1 : (hamiltonianMap H ρ₀ * ρ₀).trace = 0 := by
      rw [Matrix.trace_mul_comm]
      exact trace_mul_hamiltonianMap_self H ρ₀
    have htrH2 : (ρ₀ * hamiltonianMap H ρ₀).trace = 0 := trace_mul_hamiltonianMap_self H ρ₀
    rw [htrH1, htrH2, zero_add, add_zero, Matrix.trace_mul_comm (dissipatorTerm L ρ₀) ρ₀]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    have hvar := neg_re_trace_mul_dissipatorTerm_of_pure L hρ₀
    simp only [RCLike.re_to_complex] at hvar
    rw [← mul_neg, hvar]
  rwa [hsimp] at hd

/-- Time-0 right-hand derivative of `infidelity (ρ(s)) (ρ*(s))` on `Set.Ici 0` for a general
Hermitian Hamiltonian `H`, `0 ≤ γ`, and pure initial state `ρ₀`. -/
theorem hasDerivWithinAt_infidelity_zero_time {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {γ : ℝ} (hγ : 0 ≤ γ) (L : Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : IsPureState ρ₀) :
    HasDerivWithinAt
      (fun s : ℝ ↦ infidelity (expLindbladPropagator H γ L s ρ₀)
        (Matrix.unitaryChannel (unitaryEvol H s) ρ₀))
      (γ * collapseVariance L ρ₀) (Set.Ici 0) 0 := by
  refine (hasDerivAt_infidelity_trace_zero_time hH γ L hρ₀).hasDerivWithinAt.congr_of_mem
    (fun s hs ↦ ?_) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  exact infidelity_eq_one_sub_re_trace_mul_of_pure
    (PosSemidef.expLindbladPropagator hH hγ L hs hρ₀.posSemidef)
    (hρ₀.unitaryChannel_unitaryEvol hH s)

/-- Noise-rate `\gamma = 0` derivative of `1 - \mathrm{Re}\,\mathrm{Tr}(\rho(t)\rho^*(t))` for
a general Hermitian Hamiltonian `H` and pure initial state `ρ₀`. -/
theorem hasDerivAt_infidelity_trace_zero_noise {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L : Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : IsPureState ρ₀) (t : ℝ) :
    HasDerivAt
      (fun γ : ℝ ↦ 1 - RCLike.re (expLindbladPropagator H γ L t ρ₀ *
        Matrix.unitaryChannel (unitaryEvol H t) ρ₀).trace)
      (∫ s in (0 : ℝ)..t,
        collapseVariance L (Matrix.unitaryChannel (unitaryEvol H s) ρ₀)) 0 := by
  let σt : Matrix d d ℂ := Matrix.unitaryChannel (unitaryEvol H t) ρ₀
  have hprop := hasDerivAt_expLindbladPropagator_noise hH L ρ₀ t
  have hd := hasDerivAt_re_trace_mul_target hprop (hasDerivAt_const 0 σt)
  simp only [Matrix.mul_zero, add_zero] at hd
  let φ : Matrix d d ℂ →L[ℝ] ℝ :=
    -((RCLike.reCLM (K := ℂ)).comp
      (((traceCLM d).restrictScalars ℝ).comp
        ((ContinuousLinearMap.mul ℝ (Matrix d d ℂ)).flip σt)))
  have hφ_apply : ∀ X : Matrix d d ℂ, φ X = -RCLike.re (X * σt).trace := fun X ↦ by
    simp [φ, traceCLM_apply]
  let f : ℝ → Matrix d d ℂ := fun s ↦
    t • Matrix.unitaryChannel (unitaryEvol H ((1 - s) * t))
      (dissipatorTerm L (Matrix.unitaryChannel (unitaryEvol H (s * t)) ρ₀))
  have hf_cont : Continuous f := by
    let +nondep : NormedAlgebra ℚ (Matrix d d ℂ) := .restrictScalars ℚ ℂ _
    have hU : Continuous fun r : ℝ ↦ unitaryEvol H r := by
      simp only [unitaryEvol_def]
      fun_prop
    have h1 : Continuous fun s : ℝ ↦ Matrix.unitaryChannel (unitaryEvol H (s * t)) ρ₀ := by
      simp only [Matrix.unitaryChannel_apply]
      fun_prop
    have hD : Continuous fun s : ℝ ↦
        dissipatorTerm L (Matrix.unitaryChannel (unitaryEvol H (s * t)) ρ₀) := by
      simp only [dissipatorTerm_def]
      fun_prop
    simp only [f, Matrix.unitaryChannel_apply]
    fun_prop
  have hf_int : IntervalIntegrable f volume (0 : ℝ) 1 := hf_cont.intervalIntegrable 0 1
  have hcomm := φ.intervalIntegral_comp_comm hf_int
  have htrace_simp : ∀ s : ℝ, φ (f s) =
      t * collapseVariance L (Matrix.unitaryChannel (unitaryEvol H (s * t)) ρ₀) := by
    intro s
    rw [hφ_apply]
    let U₁ : Matrix d d ℂ := unitaryEvol H ((1 - s) * t)
    let U₂ : Matrix d d ℂ := unitaryEvol H (s * t)
    let Ut : Matrix d d ℂ := unitaryEvol H t
    let σs : Matrix d d ℂ := Matrix.unitaryChannel U₂ ρ₀
    have hU₁_Ut : U₁ᴴ * Ut = U₂ := by
      rw [unitaryEvol_conjTranspose_of_isHermitian hH, ← unitaryEvol_add]
      congr 1
      ring
    have hUt_U₁ : Utᴴ * U₁ = U₂ᴴ := by
      rw [unitaryEvol_conjTranspose_of_isHermitian hH,
        unitaryEvol_conjTranspose_of_isHermitian hH, ← unitaryEvol_add]
      congr 1
      ring
    have htr_conj :
        (Matrix.unitaryChannel U₁ (dissipatorTerm L σs) * σt).trace =
          (σs * dissipatorTerm L σs).trace := by
      simp only [Matrix.unitaryChannel_apply, σt, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm U₁]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₁ᴴ Ut, hU₁_Ut, hUt_U₁, ← Matrix.mul_assoc U₂ ρ₀ U₂ᴴ]
      exact Matrix.trace_mul_comm (dissipatorTerm L σs) (U₂ * ρ₀ * U₂ᴴ)
    have hσs_pure : IsPureState σs := hρ₀.unitaryChannel_unitaryEvol hH (s * t)
    calc
      -RCLike.re ((t • Matrix.unitaryChannel U₁ (dissipatorTerm L σs)) * σt).trace
        = -RCLike.re (t • (Matrix.unitaryChannel U₁ (dissipatorTerm L σs) * σt)).trace := by
          rw [Matrix.smul_mul]
      _ = -RCLike.re ((t : ℂ) * (Matrix.unitaryChannel U₁ (dissipatorTerm L σs) * σt).trace) := by
          rw [Matrix.trace_smul, Complex.real_smul]
      _ = t * (-RCLike.re (σs * dissipatorTerm L σs).trace) := by
          rw [htr_conj, RCLike.re_to_complex, Complex.re_ofReal_mul, ← mul_neg]
          simp only [RCLike.re_to_complex]
      _ = t * collapseVariance L σs := by
          rw [neg_re_trace_mul_dissipatorTerm_of_pure L hσs_pure]
  have hcov :
      (∫ s in (0 : ℝ)..1,
        t * collapseVariance L (Matrix.unitaryChannel (unitaryEvol H (s * t)) ρ₀)) =
        ∫ u in (0 : ℝ)..t, collapseVariance L (Matrix.unitaryChannel (unitaryEvol H u) ρ₀) := by
    let g : ℝ → ℝ := fun u ↦ collapseVariance L (Matrix.unitaryChannel (unitaryEvol H u) ρ₀)
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_right g ht0]
      simp only [zero_mul, one_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht0]
      dsimp only [g]
  have hderiv_eq :
      -RCLike.re ((∫ s in (0 : ℝ)..1, f s) * σt).trace =
        ∫ u in (0 : ℝ)..t,
          collapseVariance L (Matrix.unitaryChannel (unitaryEvol H u) ρ₀) := by
    calc
      -RCLike.re ((∫ s in (0 : ℝ)..1, f s) * σt).trace
        = φ (∫ s in (0 : ℝ)..1, f s) := (hφ_apply _).symm
      _ = ∫ s in (0 : ℝ)..1, φ (f s) := hcomm.symm
      _ = ∫ s in (0 : ℝ)..1,
            t * collapseVariance L (Matrix.unitaryChannel (unitaryEvol H (s * t)) ρ₀) :=
          intervalIntegral.integral_congr fun s _ ↦ htrace_simp s
      _ = ∫ u in (0 : ℝ)..t,
            collapseVariance L (Matrix.unitaryChannel (unitaryEvol H u) ρ₀) := hcov
  simpa only [σt, f, hderiv_eq] using hd

/-- Noise-rate `\gamma = 0` right-hand derivative of `infidelity (ρ(t)) (ρ*(t))` on `Set.Ici 0`
for a general Hermitian Hamiltonian `H`, `0 ≤ t`, and pure initial state `ρ₀`. -/
theorem hasDerivWithinAt_infidelity_zero_noise {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (L : Matrix d d ℂ) {ρ₀ : Matrix d d ℂ} (hρ₀ : IsPureState ρ₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun γ : ℝ ↦ infidelity (expLindbladPropagator H γ L t ρ₀)
        (Matrix.unitaryChannel (unitaryEvol H t) ρ₀))
      (∫ s in (0 : ℝ)..t,
        collapseVariance L (Matrix.unitaryChannel (unitaryEvol H s) ρ₀)) (Set.Ici 0) 0 := by
  refine (hasDerivAt_infidelity_trace_zero_noise hH L hρ₀ t).hasDerivWithinAt.congr_of_mem
    (fun γ hγ ↦ ?_) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  exact infidelity_eq_one_sub_re_trace_mul_of_pure
    (PosSemidef.expLindbladPropagator hH hγ L ht hρ₀.posSemidef)
    (hρ₀.unitaryChannel_unitaryEvol hH t)

/-- Zero-Hamiltonian fluctuation-dissipation derivative in time `s` at `s = 0` for
`1 - \mathrm{Re}\,\mathrm{Tr}(\rho(s)\rho_0)`. -/
theorem hasDerivAt_infidelity_zero_ham (γ : ℝ) (L : Matrix d d ℂ) {ρ₀ : Matrix d d ℂ}
    (hρ₀ : IsPureState ρ₀) :
    HasDerivAt
      (fun s : ℝ ↦ 1 - RCLike.re (expLindbladPropagator 0 γ L s ρ₀ * ρ₀).trace)
      (γ * collapseVariance L ρ₀) 0 := by
  have hd := hasDerivAt_infidelity_trace_zero_time (H := (0 : Matrix d d ℂ))
    Matrix.isHermitian_zero γ L hρ₀
  have heq :
      (fun s : ℝ ↦ 1 - RCLike.re (expLindbladPropagator 0 γ L s ρ₀ *
        Matrix.unitaryChannel (unitaryEvol 0 s) ρ₀).trace) =
        fun s : ℝ ↦ 1 - RCLike.re (expLindbladPropagator 0 γ L s ρ₀ * ρ₀).trace := by
    funext s
    have hU : unitaryEvol (0 : Matrix d d ℂ) s = 1 := by
      simp [unitaryEvol_def]
    simp [hU, Matrix.unitaryChannel_apply]
  rwa [heq] at hd

/-- Zero-Hamiltonian fluctuation-dissipation right-hand derivative of `infidelity (ρ(s)) ρ₀` on
`Set.Ici 0` at `s = 0` when `0 ≤ γ`. -/
theorem hasDerivWithinAt_infidelity_zero_ham {γ : ℝ} (hγ : 0 ≤ γ) (L : Matrix d d ℂ)
    {ρ₀ : Matrix d d ℂ} (hρ₀ : IsPureState ρ₀) :
    HasDerivWithinAt
      (fun s : ℝ ↦ infidelity (expLindbladPropagator 0 γ L s ρ₀) ρ₀)
      (γ * collapseVariance L ρ₀) (Set.Ici 0) 0 := by
  refine (hasDerivAt_infidelity_zero_ham γ L hρ₀).hasDerivWithinAt.congr_of_mem
    (fun s hs ↦ ?_) (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  exact infidelity_eq_one_sub_re_trace_mul_of_pure
    (PosSemidef.expLindbladPropagator Matrix.isHermitian_zero hγ L hs hρ₀.posSemidef) hρ₀

/-- Zero-Hamiltonian fluctuation-dissipation right-hand derivative of `infidelity (ρ(t)) ρ₀` with
respect to noise rate `γ` on `Set.Ici 0` at `γ = 0` when `0 ≤ t`. -/
theorem hasDerivWithinAt_infidelity_zero_ham_noise (L : Matrix d d ℂ) {ρ₀ : Matrix d d ℂ}
    (hρ₀ : IsPureState ρ₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun γ : ℝ ↦ infidelity (expLindbladPropagator 0 γ L t ρ₀) ρ₀)
      (t * collapseVariance L ρ₀) (Set.Ici 0) 0 := by
  have hd := hasDerivWithinAt_infidelity_zero_noise (H := (0 : Matrix d d ℂ))
    Matrix.isHermitian_zero L hρ₀ ht
  have heq :
      (fun γ : ℝ ↦ infidelity (expLindbladPropagator 0 γ L t ρ₀)
        (Matrix.unitaryChannel (unitaryEvol 0 t) ρ₀)) =
        fun γ : ℝ ↦ infidelity (expLindbladPropagator 0 γ L t ρ₀) ρ₀ := by
    funext γ
    have hU : unitaryEvol (0 : Matrix d d ℂ) t = 1 := by simp [unitaryEvol_def]
    simp [hU, Matrix.unitaryChannel_apply]
  have hint :
      (∫ s in (0 : ℝ)..t,
        collapseVariance L (Matrix.unitaryChannel (unitaryEvol (0 : Matrix d d ℂ) s) ρ₀)) =
        t * collapseVariance L ρ₀ := by
    have hconst :
        (fun s : ℝ ↦ collapseVariance L (Matrix.unitaryChannel (unitaryEvol (0 : Matrix d d ℂ) s)
          ρ₀)) = fun _ ↦ collapseVariance L ρ₀ := by
      funext s
      have hU : unitaryEvol (0 : Matrix d d ℂ) s = 1 := by simp [unitaryEvol_def]
      simp [hU, Matrix.unitaryChannel_apply]
    rw [hconst]
    simp [smul_eq_mul]
  rwa [heq, hint] at hd

/-- Explicit first-order bound for the `H = 0` fluctuation-dissipation theorem
`\mathscr{E}(\rho(t), \rho_0) = \gamma t \Delta_{\rho_0} L + O((\gamma t)^2)`. -/
theorem abs_infidelity_zero_ham_sub_first_order_le (L : Matrix d d ℂ) {ρ₀ : Matrix d d ℂ}
    (hρ₀ : IsPureState ρ₀) {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hγt : γ * t ≤ 1) :
    |infidelity (expLindbladPropagator 0 γ L t ρ₀) ρ₀ - γ * t * collapseVariance L ρ₀| ≤
      (Fintype.card d : ℝ) * ‖ρ₀‖ ^ 2 *
        (Real.exp (2 * ‖L‖ ^ 2) * (2 * ‖L‖ ^ 2) ^ 2) * (γ * t) ^ 2 := by
  have hpsd : (expLindbladPropagator 0 γ L t ρ₀).PosSemidef :=
    PosSemidef.expLindbladPropagator Matrix.isHermitian_zero hγ L ht hρ₀.posSemidef
  rw [infidelity_eq_one_sub_re_trace_mul_of_pure hpsd hρ₀]
  let R : Matrix d d ℂ :=
    expLindbladPropagator 0 γ L t ρ₀ - (ρ₀ - (γ * t : ℂ) • krausPerturbationM L ρ₀)
  have hdecomp :
      expLindbladPropagator 0 γ L t ρ₀ =
        ρ₀ - (γ * t : ℂ) • krausPerturbationM L ρ₀ + R := by
    simp only [R]; abel
  have htr :
      (expLindbladPropagator 0 γ L t ρ₀ * ρ₀).trace =
        1 - (γ * t : ℂ) * (collapseVariance L ρ₀ : ℂ) + (R * ρ₀).trace := by
    rw [hdecomp, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hρ₀.mul_self, hρ₀.trace,
      Matrix.trace_mul_comm (krausPerturbationM L ρ₀) ρ₀,
      trace_mul_krausPerturbationM_of_pure L hρ₀]
  have hre :
      RCLike.re (expLindbladPropagator 0 γ L t ρ₀ * ρ₀).trace =
        1 - γ * t * collapseVariance L ρ₀ + RCLike.re (R * ρ₀).trace := by
    rw [htr, map_add, map_sub, ← Complex.ofReal_mul γ t,
      ← Complex.ofReal_mul (γ * t) (collapseVariance L ρ₀)]
    simp only [RCLike.re_to_complex, Complex.one_re, Complex.ofReal_re]
  have hdiff :
      (1 - RCLike.re (expLindbladPropagator 0 γ L t ρ₀ * ρ₀).trace) -
          γ * t * collapseVariance L ρ₀ =
        -RCLike.re (R * ρ₀).trace := by
    rw [hre]
    ring
  rw [hdiff, abs_neg]
  have habs_γt : |γ * t| ≤ 1 := by rwa [abs_of_nonneg (mul_nonneg hγ ht)]
  have hR := expLindbladPropagator_zero_ham_first_order_bound L ρ₀ habs_γt
  calc
    |RCLike.re (R * ρ₀).trace|
      ≤ ‖(R * ρ₀).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (Fintype.card d : ℝ) * ‖R * ρ₀‖ := Matrix.norm_trace_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card d : ℝ) * (‖R‖ * ‖ρ₀‖) := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (Fintype.card d : ℝ) *
          ((Real.exp (2 * ‖L‖ ^ 2) * (2 * ‖L‖ ^ 2) ^ 2 * ‖ρ₀‖ * (γ * t) ^ 2) * ‖ρ₀‖) := by
        gcongr
    _ = (Fintype.card d : ℝ) * ‖ρ₀‖ ^ 2 *
          (Real.exp (2 * ‖L‖ ^ 2) * (2 * ‖L‖ ^ 2) ^ 2) * (γ * t) ^ 2 := by ring

/-- First-order Fluctuation-Dissipation Theorem (`H = 0`): for any pure state `ρ₀` and collapse
operator `L`, `|\mathscr{E}(\rho(t), \rho_0) - \gamma t \Delta_{\rho_0} L| \le C (\gamma t)^2`
uniformly for `0 ≤ γ`, `0 ≤ t`, `γ * t ≤ 1`. -/
theorem infidelity_zero_ham_first_order_bound (L : Matrix d d ℂ) {ρ₀ : Matrix d d ℂ}
    (hρ₀ : IsPureState ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ t : ℝ}, 0 ≤ γ → 0 ≤ t → γ * t ≤ 1 →
      |infidelity (expLindbladPropagator 0 γ L t ρ₀) ρ₀ - γ * t * collapseVariance L ρ₀| ≤
        C * (γ * t) ^ 2 :=
  ⟨(Fintype.card d : ℝ) * ‖ρ₀‖ ^ 2 * (Real.exp (2 * ‖L‖ ^ 2) * (2 * ‖L‖ ^ 2) ^ 2),
    by positivity, fun hγ ht hγt ↦
      abs_infidelity_zero_ham_sub_first_order_le L hρ₀ hγ ht hγt⟩

end FluctuationDissipationTheorem

end Papers.arxiv_2302_04543
