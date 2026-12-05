module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitar Trenev, Pauline J Ollitrault,
   Stuart M. Harwood, Tanvi P. Gujarati, Sumathy Raman, Antonio Mezzacapo, Sarah Mostame,
   "Refining resource estimation for the quantum computation of vibrational molecular spectra
   through Trotter error analysis", arXiv:2311.03719, https://arxiv.org/abs/2311.03719, DOI:
   https://doi.org/10.22331/q-2025-02-11-1630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_03719.CommutatorScaling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QPE Scaling, Trotter-QPE Resource Analysis, and VSCF Stationarity

This module formalizes Sections 2.3, 2.4, and Appendix A of Trenev et al., `arXiv:2311.03719`:

* Shifted and rescaled Hamiltonians `H̃ = (H + β I) / (2 β)` with spectrum in `[0, 1]`
  (`main.tex:393-396`), ancilla qubit counts `k = ⌈log_2(2 β ε_ν⁻¹)⌉` and
  `n = k + 2 = ⌈log_2(8 β ε_ν⁻¹)⌉` (`main.tex:400-402`), and exact inverse-QFT phase kickback
  (`main.tex:384-390`).
* Both QPE Trotter-error analyses (`eq:trotter_step`, `eq:trotter_number_1`, `eq:total_depth_1`,
  `eq:trotter_number_2`, `main.tex:422-523`), unit-rescaling invariance (`main.tex:431`), and
  Table 1 complexity relations (`\label{tab:complexitysummary}`, `main.tex:475-499`).
* Appendix A VSCF unitarity of `exp(κ)` for anti-Hermitian `κ`, first-order variational energy
  derivative `d/dt |_{t=0} ⟨Φ| e^{-tκ} H e^{tκ} |Φ⟩ = ⟨Φ| [H, κ] |Φ⟩`
  (`eq:derivative_VSCF_Energy`, `eq:Optimal_Criterion`, `main.tex:1159-1172`), and the one-body
  effective mean-field operator `[[a_k, H], a_l^\dagger]` (`eq:EMF`, `main.tex:1174-1180`).

## Main definitions

* `Papers.arxiv_2311_03719.scaledHamiltonian`: `H̃ = (2 β)⁻¹ (H + β I)`.
* `Papers.arxiv_2311_03719.qpePrecisionBits`, `Papers.arxiv_2311_03719.qpeAncillaQubits`:
  the QPE precision and ancilla register sizes `k` and `n`.
* `Papers.arxiv_2311_03719.qftMatrix`, `Papers.arxiv_2311_03719.qpePhaseState`: the unitary
  `2^n`-dimensional QFT matrix and normalized `n`-qubit QPE phase state on `Fin (2^n)`.
* `Papers.arxiv_2311_03719.trotterStepFormula`: the Trotter step-count scaling expression
  `α^{1/p} t^{1 + 1/p} / ε_T^{1/p}`.
* `Papers.arxiv_2311_03719.vscfEnergy`: variational energy `⟨Φ| e^{-tκ} H e^{tκ} |Φ⟩`.

## Main results

* `Papers.arxiv_2311_03719.scaledHamiltonian_eigenvalue_mem_Icc`: spectrum normalization into
  `[0, 1]`.
* `Papers.arxiv_2311_03719.qpePrecisionBits_accuracy` and
  `Papers.arxiv_2311_03719.qpeAncillaQubits_eq_add_two`: spectroscopic precision and `n = k + 2`.
* `Papers.arxiv_2311_03719.qftMatrix_mem_unitaryGroup` and
  `Papers.arxiv_2311_03719.qftMatrix_mulVec_qpePhaseState_exact`: QFT unitarity and exact
  phase kickback.
* `Papers.arxiv_2311_03719.trotterStepFormula_scale_invariance`,
  `Papers.arxiv_2311_03719.trotter_approach1_per_power`,
  `Papers.arxiv_2311_03719.trotter_approach1_total`,
  `Papers.arxiv_2311_03719.trotter_approach2_per_power`, and
  `Papers.arxiv_2311_03719.trotter_approach2_total`: exact derivations of Eqs. (15)–(17).
* `Papers.arxiv_2311_03719.exp_mem_unitaryGroup_of_skewHermitian`,
  `Papers.arxiv_2311_03719.hasDerivAt_vscfEnergy_zero`, and
  `Papers.arxiv_2311_03719.emf_oneBody_eq`: Appendix A VSCF theorems.
-/

public section

namespace Papers.arxiv_2311_03719

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### Section 2.3: Shifted/scaled Hamiltonian and QPE ancilla requirements -/

/-- Shifted and rescaled Hamiltonian `H̃ = (1 / (2 β)) (H + β I)` (`main.tex:394`). -/
noncomputable def scaledHamiltonian {ι : Type*} [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ) :
    Matrix ι ι ℂ :=
  ((2 * β : ℝ)⁻¹ : ℂ) • (H + (β : ℂ) • (1 : Matrix ι ι ℂ))

/-- Scaling and shifting a Hermitian Hamiltonian by real `β` preserves Hermiticity. -/
theorem scaledHamiltonian_isHermitian {ι : Type*} [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (β : ℝ) : (scaledHamiltonian H β).IsHermitian := by
  rw [Matrix.IsHermitian, scaledHamiltonian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]
  simp

/-- Triangle-inequality bound `‖∑_{i ∈ S} c_i P_i‖ ≤ ∑_{i ∈ S} |c_i|` on a Pauli Hamiltonian
(`main.tex:396`). -/
theorem l2_opNorm_pauliHamiltonian_le {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : α → WeightedPauliString ι) (S : Finset α) :
    ‖∑ i ∈ S, (w i).toMatrix‖ ≤ ∑ i ∈ S, |(w i).coeff| := by
  calc
    ‖∑ i ∈ S, (w i).toMatrix‖ ≤ ∑ i ∈ S, ‖(w i).toMatrix‖ := norm_sum_le S _
    _ = ∑ i ∈ S, |(w i).coeff| := Finset.sum_congr rfl fun i _ ↦ (w i).l2_opNorm_toMatrix

/-- **Spectrum normalization (`main.tex:393-395`)**: if `‖H‖ ≤ β` (`0 < β`) and `v ≠ 0` is an
eigenvector of `H` with real eigenvalue `λ`, then `λ ∈ [-β, β]` and `v` is an eigenvector of
`scaledHamiltonian H β` with eigenvalue `(λ + β) / (2 β) ∈ [0, 1]`. -/
theorem scaledHamiltonian_eigenvalue_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {β : ℝ} (hβ : 0 < β) (hNorm : ‖H‖ ≤ β)
    {v : ι → ℂ} (hv : v ≠ 0) {lam : ℝ} (hEig : H *ᵥ v = (lam : ℂ) • v) :
    lam ∈ Set.Icc (-β) β ∧
      scaledHamiltonian H β *ᵥ v = (((lam + β) / (2 * β) : ℝ) : ℂ) • v ∧
      (lam + β) / (2 * β) ∈ Set.Icc (0 : ℝ) 1 := by
  let x : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm v
  have hxNe : x ≠ 0 := by
    intro hx0
    apply hv
    have := congrArg (EuclideanSpace.equiv ι ℂ) hx0
    simpa [x] using this
  have hxPos : 0 < ‖x‖ := norm_pos_iff.mpr hxNe
  have hLeOp : ‖(EuclideanSpace.equiv ι ℂ).symm (H *ᵥ v)‖ ≤ ‖H‖ * ‖x‖ :=
    Matrix.l2_opNorm_mulVec H x
  have hLhs : ‖(EuclideanSpace.equiv ι ℂ).symm (H *ᵥ v)‖ = |lam| * ‖x‖ := by
    rw [hEig, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hAbsLe : |lam| ≤ β := by
    have hMul : |lam| * ‖x‖ ≤ β * ‖x‖ := by
      calc
        |lam| * ‖x‖ ≤ ‖H‖ * ‖x‖ := by linarith
        _ ≤ β * ‖x‖ := mul_le_mul_of_nonneg_right hNorm (le_of_lt hxPos)
    exact le_of_mul_le_mul_right hMul hxPos
  have hMem : lam ∈ Set.Icc (-β) β := abs_le.mp hAbsLe
  have hScaledEig :
      scaledHamiltonian H β *ᵥ v = (((lam + β) / (2 * β) : ℝ) : ℂ) • v := by
    rw [scaledHamiltonian, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hEig, ← add_smul, smul_smul]
    congr 1
    push_cast
    rw [div_eq_inv_mul]
  have hScaledMem : (lam + β) / (2 * β) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [hMem.1]) (by linarith)
    · exact (div_le_one (by linarith)).mpr (by linarith [hMem.2])
  exact ⟨hMem, hScaledEig, hScaledMem⟩

/-- Precision bits `k = ⌈log_2(2 β ε_ν⁻¹)⌉` needed to resolve eigenvalues of `H` to accuracy
`ε_ν` (`main.tex:400`). -/
noncomputable def qpePrecisionBits (β ε_ν : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (2 * β / ε_ν))

/-- Total QPE ancilla qubits `n = ⌈log_2(8 β ε_ν⁻¹)⌉` (`main.tex:402`). -/
noncomputable def qpeAncillaQubits (β ε_ν : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (8 * β / ε_ν))

/-- **Spectroscopic precision guarantee (`main.tex:400`)**: evaluating eigenvalues of `H̃` to
precision `2^{-k}` with `k = qpePrecisionBits β ε_ν` resolves eigenvalues of `H` to within
`2 β · 2^{-k} ≤ ε_ν`. -/
theorem qpePrecisionBits_accuracy {β ε_ν : ℝ} (hβ : 0 < β) (hε : 0 < ε_ν) :
    2 * β * (2 : ℝ) ^ (-(qpePrecisionBits β ε_ν : ℤ)) ≤ ε_ν := by
  have hRatioPos : 0 < 2 * β / ε_ν := by positivity
  have hCeil : Real.logb 2 (2 * β / ε_ν) ≤ (qpePrecisionBits β ε_ν : ℝ) :=
    Nat.le_ceil _
  have hExp : 2 * β / ε_ν ≤ (2 : ℝ) ^ (qpePrecisionBits β ε_ν : ℝ) := by
    calc
      2 * β / ε_ν = (2 : ℝ) ^ Real.logb 2 (2 * β / ε_ν) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hRatioPos).symm
      _ ≤ (2 : ℝ) ^ (qpePrecisionBits β ε_ν : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hCeil
  have hPowPos : (0 : ℝ) < (2 : ℝ) ^ (qpePrecisionBits β ε_ν) := by positivity
  have hNatPow : (2 : ℝ) ^ (qpePrecisionBits β ε_ν : ℝ) = (2 : ℝ) ^ (qpePrecisionBits β ε_ν) :=
    Real.rpow_natCast 2 _
  rw [hNatPow] at hExp
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ hPowPos]
  have hMul := (div_le_iff₀ hε).mp hExp
  linarith

/-- **Ancilla qubit relation (`main.tex:391, 402`)**: when `ε_ν ≤ 2 β`,
`n = ⌈log_2(8 β ε_ν⁻¹)⌉ = ⌈log_2(2 β ε_ν⁻¹)⌉ + 2 = k + 2`. -/
theorem qpeAncillaQubits_eq_add_two {β ε_ν : ℝ} (hε : 0 < ε_ν) (hLe : ε_ν ≤ 2 * β) :
    qpeAncillaQubits β ε_ν = qpePrecisionBits β ε_ν + 2 := by
  have hRatioGe : 1 ≤ 2 * β / ε_ν := (one_le_div hε).mpr hLe
  have hRatioPos : 0 < 2 * β / ε_ν := lt_of_lt_of_le zero_lt_one hRatioGe
  have hLogNonneg : 0 ≤ Real.logb 2 (2 * β / ε_ν) :=
    Real.logb_nonneg (by norm_num) hRatioGe
  have hLogShift : Real.logb 2 (8 * β / ε_ν) = Real.logb 2 (2 * β / ε_ν) + 2 := by
    have hEq : 8 * β / ε_ν = (2 * β / ε_ν) * 4 := by ring
    have hLog4 : Real.logb 2 4 = 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hEq, Real.logb_mul (ne_of_gt hRatioPos) (by norm_num), hLog4]
  unfold qpeAncillaQubits qpePrecisionBits
  rw [hLogShift]
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by push_cast; linarith [Nat.le_ceil (Real.logb 2 (2 * β / ε_ν))])
  · have hGe2 : 2 ≤ Nat.ceil (Real.logb 2 (2 * β / ε_ν) + 2) := by
      have h2 : ((2 : ℕ) : ℝ) ≤ Real.logb 2 (2 * β / ε_ν) + 2 := by push_cast; linarith
      have hCeil := h2.trans (Nat.le_ceil _)
      exact_mod_cast hCeil
    have hSub : Nat.ceil (Real.logb 2 (2 * β / ε_ν)) ≤
        Nat.ceil (Real.logb 2 (2 * β / ε_ν) + 2) - 2 := by
      refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_sub hGe2]
      push_cast
      linarith [Nat.le_ceil (Real.logb 2 (2 * β / ε_ν) + 2)]
    omega

/-- The `2^n`-dimensional quantum Fourier transform matrix with entries
`F(j, k) = exp(2π i j k / 2^n) / √(2^n)`. -/
noncomputable def qftMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun j k ↦
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℕ)) /
      (Real.sqrt (2 ^ n : ℕ) : ℂ)

/-- Normalized `n`-qubit QPE ancilla state `(1 / 2^{n/2}) ∑_{x=0}^{2^n - 1} e^{-2π i λ x} |x⟩`
on `Fin (2 ^ n)` (`main.tex:385`, with the corrected upper limit `2^n - 1`). -/
noncomputable def qpePhaseState (n : ℕ) (lam : ℝ) : Fin (2 ^ n) → ℂ :=
  fun x ↦ Complex.exp (-2 * Real.pi * Complex.I * (lam : ℂ) * (x.val : ℂ)) /
    (Real.sqrt (2 ^ n : ℕ) : ℂ)

private lemma geom_sum_eq_of_ne_one {ω : ℂ} (hω : ω ≠ 1) (N : ℕ) :
    (∑ x ∈ Finset.range N, ω ^ x) = (ω ^ N - 1) / (ω - 1) := by
  have hMul : (ω - 1) * (∑ x ∈ Finset.range N, ω ^ x) = ω ^ N - 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hSubNe : ω - 1 ≠ 0 := sub_ne_zero.mpr hω
  exact eq_div_of_mul_eq hSubNe (by rw [mul_comm]; exact hMul)

private lemma sum_fourier_orthogonality {N : ℕ} (hN : 0 < N) (a b : Fin N) :
    ∑ x : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) * (x.val : ℂ) /
          (N : ℕ)) =
      if a = b then (N : ℂ) else 0 := by
  let ω : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℕ))
  have hPow : ∀ x : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) * (x : ℂ) / (N : ℕ)) =
        ω ^ x := by
    intro x
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hSum :
      (∑ x : Fin N,
          Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) * (x.val : ℂ) /
            (N : ℕ))) =
        ∑ x ∈ Finset.range N, ω ^ x := by
    rw [Fin.sum_univ_eq_sum_range
      (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) * (x : ℂ) /
        (N : ℕ)))]
    exact Finset.sum_congr rfl fun x _ ↦ hPow x
  rw [hSum]
  by_cases hab : a = b
  · subst hab
    have hω1 : ω = 1 := by simp [ω]
    simp [hω1]
  · simp only [hab, ↓reduceIte]
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
    have hωPow : ω ^ N = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hArg :
          (N : ℂ) * (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℕ)) =
            (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hNC]
      rw [hArg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a.val : ℤ) - (b.val : ℤ))
    have hωNe : ω ≠ 1 := by
      intro hEq
      rcases Complex.exp_eq_one_iff.mp hEq with ⟨m, hm⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hPi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hPi) Complex.I_ne_zero
      have hDiv : ((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ) = (m : ℂ) := by
        have hFactor :
            (2 * Real.pi * Complex.I : ℂ) * (((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ)) =
              (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by
          calc
            (2 * Real.pi * Complex.I : ℂ) * (((a.val : ℂ) - (b.val : ℂ)) / (N : ℂ))
                = 2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) / (N : ℕ) := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
            _ = (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by ring
        exact mul_left_cancel₀ h2piI hFactor
      have hMulC : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
        push_cast
        exact (div_eq_iff hNC).mp hDiv
      have hMulZ : (a.val : ℤ) - (b.val : ℤ) = m * (N : ℤ) := Int.cast_injective hMulC
      have haLt : (a.val : ℤ) < (N : ℤ) := by exact_mod_cast a.isLt
      have hbLt : (b.val : ℤ) < (N : ℤ) := by exact_mod_cast b.isLt
      have hNPosZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
      have hm0 : m = 0 := by nlinarith
      rw [hm0, zero_mul] at hMulZ
      have hValEq : a.val = b.val := by omega
      exact hab (Fin.ext hValEq)
    rw [geom_sum_eq_of_ne_one hωNe, hωPow, sub_self, zero_div]

/-- The `2^n`-dimensional QFT matrix is unitary. -/
theorem qftMatrix_mem_unitaryGroup (n : ℕ) :
    qftMatrix n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hNPos : 0 < 2 ^ n := by positivity
  have hNC : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNPos)
  have hSqrtSq : (Real.sqrt (2 ^ n : ℕ) : ℂ) * (Real.sqrt (2 ^ n : ℕ) : ℂ) = (2 ^ n : ℕ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hTerm : ∀ x : Fin (2 ^ n),
      qftMatrix n a x * (qftMatrix n)ᴴ x b =
        (((2 ^ n : ℕ) : ℂ)⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℂ) - (b.val : ℂ)) * (x.val : ℂ) /
            (2 ^ n : ℕ)) := by
    intro x
    rw [Matrix.conjTranspose_apply, qftMatrix, Matrix.of_apply, Matrix.of_apply,
      star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hConjArg :
        (starRingEnd ℂ) (2 * Real.pi * Complex.I * (b.val : ℂ) * (x.val : ℂ) / (2 ^ n : ℕ)) =
          -(2 * Real.pi * Complex.I * (b.val : ℂ) * (x.val : ℂ) / (2 ^ n : ℕ)) := by
      simp [Complex.conj_ofReal, map_ofNat]
      ring
    rw [hConjArg, div_mul_div_comm, hSqrtSq, ← Complex.exp_add, div_eq_inv_mul]
    congr 2
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ hTerm x, ← Finset.mul_sum,
    sum_fourier_orthogonality hNPos a b]
  split_ifs
  · exact inv_mul_cancel₀ hNC
  · simp

/-- The QPE phase state `qpePhaseState n lam` has unit `ℓ²` norm. -/
theorem qpePhaseState_norm_sq (n : ℕ) (lam : ℝ) :
    ∑ x : Fin (2 ^ n), ‖qpePhaseState n lam x‖ ^ 2 = 1 := by
  have hPowPos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hTerm : ∀ x : Fin (2 ^ n), ‖qpePhaseState n lam x‖ ^ 2 = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    intro x
    unfold qpePhaseState
    have hArg : -2 * Real.pi * Complex.I * (lam : ℂ) * (x.val : ℂ) =
        ((-2 * Real.pi * lam * (x.val : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_div, hArg, Complex.norm_exp_ofReal_mul_I, one_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (le_of_lt hPowPos)]
  rw [Finset.sum_congr rfl fun x _ ↦ hTerm x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hPowPos)]

/-- **Exact QPE inverse-QFT phase kickback (`main.tex:389-390`)**:
when the phase is an exact `n`-bit dyadic fraction `λ = y / 2^n`, applying `qftMatrix n`
to `qpePhaseState n λ` yields the computational basis state `|y⟩` with probability `1`. -/
theorem qftMatrix_mulVec_qpePhaseState_exact (n : ℕ) (y : Fin (2 ^ n)) :
    qftMatrix n *ᵥ qpePhaseState n ((y.val : ℝ) / (2 ^ n : ℕ)) = Pi.single y 1 := by
  have hNPos : 0 < 2 ^ n := by positivity
  have hNC : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hNPos)
  have hSqrtSq : (Real.sqrt (2 ^ n : ℕ) : ℂ) * (Real.sqrt (2 ^ n : ℕ) : ℂ) = (2 ^ n : ℕ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  ext z
  rw [mulVec, dotProduct]
  have hEntry : ∀ x : Fin (2 ^ n),
      qftMatrix n z x * qpePhaseState n ((y.val : ℝ) / (2 ^ n : ℕ)) x =
        (((2 ^ n : ℕ) : ℂ)⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℂ) - (y.val : ℂ)) * (x.val : ℂ) /
            (2 ^ n : ℕ)) := by
    intro x
    rw [qftMatrix, Matrix.of_apply, qpePhaseState, div_mul_div_comm, hSqrtSq, ← Complex.exp_add,
      div_eq_inv_mul]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ hEntry x, ← Finset.mul_sum,
    sum_fourier_orthogonality hNPos z y]
  by_cases hzy : z = y
  · subst hzy
    simp
  · simp [hzy]

/-! ### Section 2.4: Trotter-QPE error and gate-complexity scaling -/

/-- The `p`-th order Trotter step-count scaling expression (`eq:trotter_step`, `main.tex:428`):
`α^{1/p} t^{1 + 1/p} / ε_T^{1/p}`. -/
noncomputable def trotterStepFormula (α t ε_T : ℝ) (p : ℕ) : ℝ :=
  α ^ ((1 : ℝ) / (p : ℝ)) * t ^ (1 + (1 : ℝ) / (p : ℝ)) / ε_T ^ ((1 : ℝ) / (p : ℝ))

/-- **Unit-rescaling invariance (`main.tex:431`)**: rescaling energy by `c > 0`
(`α ↦ c^{p+1} α`) and time inversely (`t ↦ t / c`) leaves `trotterStepFormula` invariant. -/
theorem trotterStepFormula_scale_invariance {α t ε_T c : ℝ} {p : ℕ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hc : 0 < c) (hp : 1 ≤ p) :
    trotterStepFormula (c ^ (p + 1) * α) (t / c) ε_T p = trotterStepFormula α t ε_T p := by
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpNe : (p : ℝ) ≠ 0 := ne_of_gt hpPos
  unfold trotterStepFormula
  have h1 : (c ^ (p + 1) * α) ^ ((1 : ℝ) / (p : ℝ)) =
      c ^ (1 + (1 : ℝ) / (p : ℝ)) * α ^ ((1 : ℝ) / (p : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hα, ← Real.rpow_natCast c (p + 1),
      ← Real.rpow_mul (le_of_lt hc)]
    congr 2
    push_cast
    field_simp [hpNe]
  have h2 : (t / c) ^ (1 + (1 : ℝ) / (p : ℝ)) =
      t ^ (1 + (1 : ℝ) / (p : ℝ)) / c ^ (1 + (1 : ℝ) / (p : ℝ)) :=
    Real.div_rpow ht (le_of_lt hc) _
  have hcPowNe : c ^ (1 + (1 : ℝ) / (p : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hc _)
  rw [h1, h2]
  field_simp [hcPowNe]

/-- **Approach 1 success-probability guarantee (`main.tex:456-458`)**:
if `|0.75 - P_approx| ≤ 2 n ε_T` with `ε_T ≤ 1 / (8 n)` (`n > 0`), then `P_approx ≥ 0.5`. -/
theorem qpe_success_prob_lower_bound {P_approx ε_T : ℝ} {n : ℕ} (hn : 0 < n)
    (hPert : |(3 / 4 : ℝ) - P_approx| ≤ 2 * (n : ℝ) * ε_T)
    (hEps : ε_T ≤ 1 / (8 * (n : ℝ))) :
    (1 / 2 : ℝ) ≤ P_approx := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBound : 2 * (n : ℝ) * ε_T ≤ 1 / 4 := by
    calc
      2 * (n : ℝ) * ε_T ≤ 2 * (n : ℝ) * (1 / (8 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hEps (by positivity)
      _ = 1 / 4 := by field_simp [ne_of_gt hnPos]; ring
  have hAbs : (3 / 4 : ℝ) - P_approx ≤ 2 * (n : ℝ) * ε_T := (abs_le.mp hPert).2
  linarith

/-- **Approach 1 per-power Trotter count (`eq:trotter_number_1`, `main.tex:461-467`)**:
substituting `α̃(H̃) = (2 β)^{-(p+1)} α`, `t = 4 β / ε_ν`, and `ε_T = 1 / (8 n)` cancels `β`
completely, yielding `8^{1/p} α^{1/p} (2 ε_ν⁻¹)^{1 + 1/p} n^{1/p}`. -/
theorem trotter_approach1_per_power {α β ε_ν n : ℝ} {p : ℕ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε_ν) (hn : 0 < n) (hp : 1 ≤ p) :
    trotterStepFormula (((2 * β) ^ (p + 1))⁻¹ * α) (4 * β / ε_ν) (1 / (8 * n)) p =
      (8 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) * α ^ ((1 : ℝ) / (p : ℝ)) *
        (2 * ε_ν⁻¹) ^ (1 + (1 : ℝ) / (p : ℝ)) * n ^ ((1 : ℝ) / (p : ℝ)) := by
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpNe : (p : ℝ) ≠ 0 := ne_of_gt hpPos
  have h2β : 0 < 2 * β := by positivity
  have hScale : (((2 * β) ^ (p + 1))⁻¹ * α) ^ ((1 : ℝ) / (p : ℝ)) =
      ((2 * β) ^ (1 + (1 : ℝ) / (p : ℝ)))⁻¹ * α ^ ((1 : ℝ) / (p : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hα, Real.inv_rpow (by positivity),
      ← Real.rpow_natCast (2 * β) (p + 1), ← Real.rpow_mul (le_of_lt h2β)]
    congr 3
    push_cast
    field_simp [hpNe]
  have hTime : (4 * β / ε_ν) ^ (1 + (1 : ℝ) / (p : ℝ)) =
      (2 * β) ^ (1 + (1 : ℝ) / (p : ℝ)) * (2 * ε_ν⁻¹) ^ (1 + (1 : ℝ) / (p : ℝ)) := by
    have hEq : 4 * β / ε_ν = (2 * β) * (2 * ε_ν⁻¹) := by ring
    rw [hEq, Real.mul_rpow (le_of_lt h2β) (by positivity)]
  have hEps : (1 / (8 * n)) ^ ((1 : ℝ) / (p : ℝ)) =
      ((8 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) * n ^ ((1 : ℝ) / (p : ℝ)))⁻¹ := by
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) (le_of_lt hn)]
  have h2βPowNe : (2 * β) ^ (1 + (1 : ℝ) / (p : ℝ)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos h2β _)
  unfold trotterStepFormula
  rw [hScale, hTime, hEps, div_inv_eq_mul]
  field_simp [h2βPowNe]

/-- **Approach 1 total Trotter steps (`eq:total_depth_1`, `main.tex:472`)**:
multiplying the per-power Trotter count by `n` gives
`8^{1/p} α^{1/p} (2 ε_ν⁻¹)^{1 + 1/p} n^{1 + 1/p}`. -/
theorem trotter_approach1_total {α β ε_ν n : ℝ} {p : ℕ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε_ν) (hn : 0 < n) (hp : 1 ≤ p) :
    n * trotterStepFormula (((2 * β) ^ (p + 1))⁻¹ * α) (4 * β / ε_ν) (1 / (8 * n)) p =
      (8 : ℝ) ^ ((1 : ℝ) / (p : ℝ)) * α ^ ((1 : ℝ) / (p : ℝ)) *
        (2 * ε_ν⁻¹) ^ (1 + (1 : ℝ) / (p : ℝ)) * n ^ (1 + (1 : ℝ) / (p : ℝ)) := by
  rw [trotter_approach1_per_power hα hβ hε hn hp, Real.rpow_add hn, Real.rpow_one]
  ring

/-- **Approach 2 per-power Trotter count (`eq:trotter_number_2`, `main.tex:515`)**:
substituting `α̃(H̃) = (2 β)^{-(p+1)} α`, `t = 1`, and `ε_T = ε_ν / (2 β)` yields
`(2 β)⁻¹ α^{1/p} (ε_ν⁻¹)^{1/p}`. -/
theorem trotter_approach2_per_power {α β ε_ν : ℝ} {p : ℕ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε_ν) (hp : 1 ≤ p) :
    trotterStepFormula (((2 * β) ^ (p + 1))⁻¹ * α) 1 (ε_ν / (2 * β)) p =
      (2 * β)⁻¹ * α ^ ((1 : ℝ) / (p : ℝ)) * (ε_ν⁻¹) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpNe : (p : ℝ) ≠ 0 := ne_of_gt hpPos
  have h2β : 0 < 2 * β := by positivity
  have hScale : (((2 * β) ^ (p + 1))⁻¹ * α) ^ ((1 : ℝ) / (p : ℝ)) =
      ((2 * β) ^ (1 + (1 : ℝ) / (p : ℝ)))⁻¹ * α ^ ((1 : ℝ) / (p : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hα, Real.inv_rpow (by positivity),
      ← Real.rpow_natCast (2 * β) (p + 1), ← Real.rpow_mul (le_of_lt h2β)]
    congr 3
    push_cast
    field_simp [hpNe]
  have hEps : (ε_ν / (2 * β)) ^ ((1 : ℝ) / (p : ℝ)) =
      ε_ν ^ ((1 : ℝ) / (p : ℝ)) / (2 * β) ^ ((1 : ℝ) / (p : ℝ)) :=
    Real.div_rpow (le_of_lt hε) (le_of_lt h2β) _
  have hSplit : (2 * β) ^ (1 + (1 : ℝ) / (p : ℝ)) =
      (2 * β) * (2 * β) ^ ((1 : ℝ) / (p : ℝ)) := by
    rw [Real.rpow_add h2β, Real.rpow_one]
  have h2βPowNe : (2 * β) ^ ((1 : ℝ) / (p : ℝ)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos h2β _)
  have hEpsPowNe : ε_ν ^ ((1 : ℝ) / (p : ℝ)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hε _)
  unfold trotterStepFormula
  rw [hScale, Real.one_rpow, mul_one, hEps, hSplit, Real.inv_rpow (le_of_lt hε)]
  field_simp [ne_of_gt h2β, h2βPowNe, hEpsPowNe]

/-- Geometric repetition count `2^0 + 2^1 + ... + 2^{n-1} = 2^n - 1` in QPE (`main.tex:517`). -/
theorem qpe_controlled_repetitions (n : ℕ) :
    ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hPos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hPow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- **Approach 2 total Trotter steps (`main.tex:520`)**:
multiplying `2^n = 8 β / ε_ν` by `eq:trotter_number_2` cancels `β` completely and yields
`4 α^{1/p} (ε_ν⁻¹)^{1 + 1/p}`. -/
theorem trotter_approach2_total {α β ε_ν : ℝ} {p : ℕ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 < ε_ν) (hp : 1 ≤ p) :
    (8 * β / ε_ν) *
        trotterStepFormula (((2 * β) ^ (p + 1))⁻¹ * α) 1 (ε_ν / (2 * β)) p =
      4 * α ^ ((1 : ℝ) / (p : ℝ)) * (ε_ν⁻¹) ^ (1 + (1 : ℝ) / (p : ℝ)) := by
  rw [trotter_approach2_per_power hα hβ hε hp, Real.rpow_add (inv_pos.mpr hε), Real.rpow_one]
  field_simp [ne_of_gt hβ, ne_of_gt hε]
  ring

/-- **Table 1 (`\label{tab:complexitysummary}`, `main.tex:485-496`)**:
asymptotic gate complexity prefactor for the unary encoding. -/
noncomputable def unaryGateComplexity (p D L d : ℕ) (α ε_ν : ℝ) : ℝ :=
  (p : ℝ) * 2 * (D : ℝ) * ((L : ℝ) * (d : ℝ) ^ 2) ^ D *
    α ^ ((1 : ℝ) / (p : ℝ)) * (ε_ν⁻¹) ^ (1 + (1 : ℝ) / (p : ℝ))

/-- Binary-encoding gate complexity `C_G^{binary} = C_G^{unary} (log_2 d)^2` (Table 1). -/
noncomputable def binaryGateComplexity (p D L d : ℕ) (α ε_ν : ℝ) : ℝ :=
  unaryGateComplexity p D L d α ε_ν * Real.logb 2 (d : ℝ) ^ 2

/-- Unary-encoding circuit depth `(D / (2 L)) C_G^{unary}` (Table 1). -/
noncomputable def unaryDepthComplexity (p D L d : ℕ) (α ε_ν : ℝ) : ℝ :=
  ((D : ℝ) / (2 * (L : ℝ))) * unaryGateComplexity p D L d α ε_ν

/-- Binary-encoding circuit depth `(D / L) C_G^{binary}` (Table 1). -/
noncomputable def binaryDepthComplexity (p D L d : ℕ) (α ε_ν : ℝ) : ℝ :=
  ((D : ℝ) / (L : ℝ)) * binaryGateComplexity p D L d α ε_ν

/-- Exact depth ratio between binary and unary encodings from Table 1:
`depth^{binary} = 2 (log_2 d)^2 depth^{unary}`. -/
theorem binaryDepth_eq_two_mul_log_sq_mul_unaryDepth (p D L d : ℕ) (α ε_ν : ℝ) :
    binaryDepthComplexity p D L d α ε_ν =
      2 * Real.logb 2 (d : ℝ) ^ 2 * unaryDepthComplexity p D L d α ε_ν := by
  unfold binaryDepthComplexity unaryDepthComplexity binaryGateComplexity
  ring

/-! ### Appendix A: VSCF unitarity, variational stationarity, and mean-field Fock matrix -/

/-- **Appendix A (`main.tex:1159`)**: the exponential `exp(κ)` of an anti-Hermitian matrix
(`κᴴ = -κ`) is unitary. -/
theorem exp_mem_unitaryGroup_of_skewHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Matrix ι ι ℂ} (hSkew : κᴴ = -κ) :
    NormedSpace.exp κ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    hSkew, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp κ))

/-- VSCF variational energy along the one-parameter modal-rotation curve `t ↦ exp(t κ)`
(`main.tex:1160-1164`): `E(t) = ⟨Φ | exp(-t κ) H exp(t κ) | Φ⟩`. -/
noncomputable def vscfEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H κ : Matrix ι ι ℂ) (Φ : EuclideanSpace ℂ ι) (t : ℝ) : ℂ :=
  ⟪Φ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
    (NormedSpace.exp (-(t • κ)) * H * NormedSpace.exp (t • κ)) Φ⟫_ℂ

/-- **Appendix A Eqs. (31)–(32) (`\label{eq:derivative_VSCF_Energy}`, `main.tex:1163-1171`)**:
the derivative of `t ↦ ⟨Φ | exp(-t κ) H exp(t κ) | Φ⟩` at `t = 0` equals `⟨Φ | [H, κ] | Φ⟩`. -/
theorem hasDerivAt_vscfEnergy_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H κ : Matrix ι ι ℂ) (Φ : EuclideanSpace ℂ ι) :
    HasDerivAt (vscfEnergy H κ Φ)
      ⟪Φ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ⁅H, κ⁆ Φ⟫_ℂ 0 := by
  have hExpPos : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • κ)) κ 0 := by
    simpa [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (𝕂 := ℝ) κ (0 : ℝ)
  have hExpNeg : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-(t • κ))) (-κ) 0 := by
    have hEq : (fun t : ℝ ↦ NormedSpace.exp (-(t • κ))) =
        (fun t : ℝ ↦ NormedSpace.exp (t • (-κ))) := by
      ext t
      simp [smul_neg]
    rw [hEq]
    simpa [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (-κ) (0 : ℝ)
  have hLeft :
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-(t • κ)) * H) (-κ * H) 0 := by
    simpa using hExpNeg.mul_const H
  have hConj :
      HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-(t • κ)) * H * NormedSpace.exp (t • κ))
        ⁅H, κ⁆ 0 := by
    have hMul := hLeft.mul hExpPos
    have hVal : -κ * H * NormedSpace.exp ((0 : ℝ) • κ) +
        NormedSpace.exp (-((0 : ℝ) • κ)) * H * κ = ⁅H, κ⁆ := by
      rw [zero_smul, neg_zero, NormedSpace.exp_zero, mul_one, one_mul, Ring.lie_def, neg_mul]
      abel
    rwa [hVal] at hMul
  let Llin : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M ↦ ⟪Φ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M Φ⟫_ℂ
      map_add' := fun M N ↦ by simp [map_add, inner_add_right]
      map_smul' := fun r M ↦ by
        simp only [RingHom.id_apply, ← algebraMap_smul ℂ r M, map_smul,
          FunLike.coe_smul, Pi.smul_apply, inner_smul_right,
          Complex.coe_algebraMap, Complex.real_smul] }
  let L : Matrix ι ι ℂ →L[ℝ] ℂ := Llin.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hConj

/-- **VSCF stationarity criterion (`\label{eq:Optimal_Criterion}`, `main.tex:1168-1172`)**:
the energy gradient at `κ = 0` vanishes if and only if `⟨Φ | [H, κ] | Φ⟩ = 0`. -/
theorem vscf_stationarity_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H κ : Matrix ι ι ℂ) (Φ : EuclideanSpace ℂ ι) :
    deriv (vscfEnergy H κ Φ) 0 = 0 ↔
      ⟪Φ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ⁅H, κ⁆ Φ⟫_ℂ = 0 := by
  rw [(hasDerivAt_vscfEnergy_zero H κ Φ).deriv]

/-- **Appendix A Eq. (33) (`\label{eq:EMF}`, `main.tex:1174-1180`)**:
in any associative `ℂ`-algebra equipped with bosonic ladder operators satisfying canonical
commutation relations (`[a_k, a_h] = 0`, `[a_k^\dagger, a_h^\dagger] = 0`,
`[a_k, a_h^\dagger] = δ_{k,h} · 1`), the double commutator `[[a_k, H], a_l^\dagger]` of a one-body
Hamiltonian `H = ∑_{p,q} h_{p,q} a_p^\dagger a_q` equals `h_{k,l} · 1`. -/
theorem emf_oneBody_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℂ R]
    (a aDag : ι → R)
    (hAA : ∀ p q, ⁅a p, a q⁆ = 0)
    (hAD : ∀ p q, ⁅a p, aDag q⁆ = if p = q then 1 else 0)
    (h : ι → ι → ℂ) (k l : ι) :
    ⁅⁅a k, ∑ p : ι, ∑ q : ι, h p q • (aDag p * a q)⁆, aDag l⁆ = h k l • (1 : R) := by
  have hLieProd : ∀ x y z : R, ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := fun x y z ↦ by
    simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
    abel
  have hInnerTerm : ∀ p q : ι, ⁅a k, h p q • (aDag p * a q)⁆ =
      if k = p then h p q • a q else 0 := by
    intro p q
    have hSmul : ⁅a k, h p q • (aDag p * a q)⁆ = h p q • ⁅a k, aDag p * a q⁆ := by
      simp only [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
    rw [hSmul, hLieProd, hAD k p, hAA k q, mul_zero, add_zero]
    split_ifs <;> simp
  have hLieSum : ∀ (s : Finset ι) (x : R) (f : ι → R),
      ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
    intro s x f
    simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have hLieSumLeft : ∀ (s : Finset ι) (f : ι → R) (y : R),
      ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
    intro s f y
    simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have hInner :
      ⁅a k, ∑ p : ι, ∑ q : ι, h p q • (aDag p * a q)⁆ = ∑ q : ι, h k q • a q := by
    rw [hLieSum Finset.univ]
    simp_rw [hLieSum Finset.univ, hInnerTerm]
    rw [Finset.sum_eq_single k]
    · simp
    · intro p _ hpk
      have hkp : k ≠ p := Ne.symm hpk
      simp [hkp]
    · intro hAbs
      exact absurd (Finset.mem_univ k) hAbs
  rw [hInner, hLieSumLeft Finset.univ]
  rw [Finset.sum_eq_single l]
  · simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    change h k l • ⁅a l, aDag l⁆ = h k l • (1 : R)
    rw [hAD l l]
    simp
  · intro q _ hql
    simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    change h k q • ⁅a q, aDag l⁆ = 0
    rw [hAD q l]
    simp [hql]
  · intro hAbs
    exact absurd (Finset.mem_univ l) hAbs

end Papers.arxiv_2311_03719
