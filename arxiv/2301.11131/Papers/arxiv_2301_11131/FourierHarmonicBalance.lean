module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivangi Mittal, Yogesh M. Joshi, Sachin
   Shanbhag, "The Method of Harmonic Balance for the Giesekus Model under Oscillatory Shear",
   arXiv:2301.11131, https://arxiv.org/abs/2301.11131v1, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Harmonic Balance Fourier Framework and Spectral Convergence

Formalizes the Fourier harmonic balance (HB) framework of Mittal, Joshi, and Shanbhag
(*The Method of Harmonic Balance for the Giesekus Model under Oscillatory Shear*,
`arXiv:2301.11131v1`): symmetric truncated Fourier bases on `AddCircle (2 * Real.pi / ω)`, exact
coefficient recovery and uniqueness, differentiation matrix `D` and general HB algebraic residual,
discrete convolution with parity closure, Hermitian conjugate symmetry and real sine/cosine form,
and exponential spectral convergence in a holomorphic strip.

## Main declarations

* Basis & synthesis: `harmonicIdx`, `neg_le_harmonicIdx`, `harmonicIdx_le`, `harmonicIdxEquiv`,
  `fourierBasisVec`, `cexp_I_mul_int_eq_fourier`, `fourierBasisVec_eq_fourier`, `trigPolyEval`,
  `rowCoeff`, `trigPolyVecEval`, `trigPolyVecEval_eq_trigPolyEval`, `periodic_trigPolyEval`,
  `periodic_trigPolyVecEval`.
* Recovery & differentiation: `fourierCoeffOn_eq_exp_integral`, `fourierCoeffOn_trigPolyEval`,
  `trigPolyEval_eq_iff`, `fourierCoeffOn_trigPolyVecEval`,
  `fourierCoeffOn_eq_zero_of_half_period_eq`, `fourierCoeffOn_eq_zero_of_half_period_neg`,
  `fourierDerivMatrix`, `hasDerivAt_fourierBasisVec`, `hasDerivAt_trigPolyEval`,
  `hasDerivAt_trigPolyVecEval`, `generalHBResidual`, `generalHBResidual_eq_fourierCoeffOn`,
  `generalHBResidual_eq_zero_iff`.
* Convolution & symmetry: `discreteConv`, `trigPolyEval_mul`, `fourierCoeffOn_trigPolyEval_mul`,
  `discreteConv_even_even_odd_eq_zero`, `discreteConv_odd_odd_odd_eq_zero`,
  `discreteConv_even_odd_even_eq_zero`, `discreteConv_odd_even_even_eq_zero`,
  `IsConjugateSymmetric`, `trigPolyEval_im_eq_zero_of_isConjugateSymmetric`,
  `isConjugateSymmetric_iff_trigPolyEval_im_eq_zero`, `trigPolyEval_eq_real_sincos`,
  `conjSymm_sinCoeff_im_eq_zero`, `conjSymm_cosCoeff_im_eq_zero`, `conjSymm_sinCoeff_re`,
  `conjSymm_cosCoeff_re`, `isConjugateSymmetric_discreteConv`.
* Convergence & strip witness: `bddAbove_norm_sub_image_Icc`,
  `norm_trigPolyEval_sub_le_exp_decay`, `sSup_norm_trigPolyEval_sub_le_exp_decay`,
  `sSup_norm_trigPolyEval_sub_le_exp_decay_even`, `sSup_norm_trigPolyEval_sub_le_exp_decay_odd`,
  `sSup_norm_even_trunc_le_exp_decay`, `sSup_norm_odd_trunc_le_exp_decay`,
  `analyticEvenStripWitness`, `sSup_norm_even_trunc_analyticEvenStripWitness_le`.

## Source correspondence

Corresponds to `giesekus.latex` (`arXiv:2301.11131v1`) and
`Supplementary_material.pdf`:
* Eqs. `eq:FourierSeries`–`eq:h`: `trigPolyEval`, `fourierCoeffOn_eq_exp_integral`,
  `fourierCoeffOn_trigPolyEval`, `trigPolyEval_eq_iff`, `fourierBasisVec`, `trigPolyVecEval`,
  `trigPolyVecEval_eq_trigPolyEval`; Eqs. `eq:FourierSeriesDvt`, `eq:residual_eqn` & Supp.
  Eqs. (7)–(9): `fourierDerivMatrix`, `hasDerivAt_trigPolyVecEval`, `generalHBResidual`,
  `generalHBResidual_eq_fourierCoeffOn`, `generalHBResidual_eq_zero_iff`, `discreteConv`,
  `trigPolyEval_mul`, `fourierCoeffOn_trigPolyEval_mul`.
* Parity & conjugate symmetry (Eq. `eq:stress_fourier_series`, ll. 478–500, 543–545):
  `fourierCoeffOn_eq_zero_of_half_period_eq`, `fourierCoeffOn_eq_zero_of_half_period_neg`,
  `IsConjugateSymmetric`, `trigPolyEval_im_eq_zero_of_isConjugateSymmetric`,
  `isConjugateSymmetric_iff_trigPolyEval_im_eq_zero`, `trigPolyEval_eq_real_sincos`,
  `conjSymm_sinCoeff_re`, `conjSymm_cosCoeff_re`, `isConjugateSymmetric_discreteConv`;
  Eqs. `eq:error`, `eq:norm`: `bddAbove_norm_sub_image_Icc`,
  `norm_trigPolyEval_sub_le_exp_decay`, `sSup_norm_trigPolyEval_sub_le_exp_decay`,
  `sSup_norm_trigPolyEval_sub_le_exp_decay_even`, `sSup_norm_trigPolyEval_sub_le_exp_decay_odd`,
  `sSup_norm_even_trunc_le_exp_decay`, `sSup_norm_odd_trunc_le_exp_decay`,
  `analyticEvenStripWitness`, `sSup_norm_even_trunc_analyticEvenStripWitness_le`.

## Formalization notes

None.
-/

public section

open Complex MeasureTheory
open scoped BigOperators Real

namespace Papers.arxiv_2301_11131

/-! ### 1. Truncated Fourier Basis & Synthesis -/

/-- Signed harmonic index `(j : ℤ) - H` for `j : Fin (2 * H + 1)`, ranging over `[-H, H]`. -/
def harmonicIdx (H : ℕ) (j : Fin (2 * H + 1)) : ℤ := (j : ℤ) - (H : ℤ)

theorem harmonicIdx_def (H : ℕ) :
    harmonicIdx H = fun (j : Fin (2 * H + 1)) ↦ (j : ℤ) - (H : ℤ) := by rfl

theorem harmonicIdx_apply (H : ℕ) (j : Fin (2 * H + 1)) :
    harmonicIdx H j = (j : ℤ) - (H : ℤ) := by rfl

@[simp] theorem neg_le_harmonicIdx (H : ℕ) (j : Fin (2 * H + 1)) :
    -(H : ℤ) ≤ harmonicIdx H j := by rw [harmonicIdx_apply]; omega

@[simp] theorem harmonicIdx_le (H : ℕ) (j : Fin (2 * H + 1)) :
    harmonicIdx H j ≤ (H : ℤ) := by rw [harmonicIdx_apply]; omega

theorem harmonicIdx_mem_Icc (H : ℕ) (j : Fin (2 * H + 1)) :
    harmonicIdx H j ∈ Finset.Icc (-(H : ℤ)) H :=
  Finset.mem_Icc.mpr ⟨neg_le_harmonicIdx H j, harmonicIdx_le H j⟩

theorem harmonicIdx_injective (H : ℕ) : Function.Injective (harmonicIdx H) := fun _ _ h ↦ by
  rw [harmonicIdx_apply, harmonicIdx_apply] at h; ext; omega

@[simp] theorem harmonicIdx_rev (H : ℕ) (j : Fin (2 * H + 1)) :
    harmonicIdx H j.rev = -harmonicIdx H j := by
  rw [harmonicIdx_apply, harmonicIdx_apply, Fin.val_rev]; omega

@[simp] theorem harmonicIdx_center (H : ℕ) : harmonicIdx H ⟨H, by omega⟩ = 0 := by
  rw [harmonicIdx_apply]; simp

/-- Canonical bijection between `Fin (2 * H + 1)` and `Finset.Icc (-(H : ℤ)) H`. -/
def harmonicIdxEquiv (H : ℕ) : Fin (2 * H + 1) ≃ Finset.Icc (-(H : ℤ)) H where
  toFun j := ⟨harmonicIdx H j, harmonicIdx_mem_Icc H j⟩
  invFun k := ⟨(k.1 + (H : ℤ)).toNat, by have hk := Finset.mem_Icc.mp k.2; omega⟩
  left_inv j := by ext; dsimp only; rw [harmonicIdx_apply]; omega
  right_inv k := by
    ext; dsimp only; rw [harmonicIdx_apply]
    change ((k.1 + (H : ℤ)).toNat : ℤ) - (H : ℤ) = k.1
    have hk := Finset.mem_Icc.mp k.2; omega

@[simp] theorem harmonicIdxEquiv_coe (H : ℕ) (j : Fin (2 * H + 1)) :
    (harmonicIdxEquiv H j : ℤ) = harmonicIdx H j := by rfl

@[simp] theorem harmonicIdx_harmonicIdxEquiv_symm (H : ℕ) (k : Finset.Icc (-(H : ℤ)) H) :
    harmonicIdx H ((harmonicIdxEquiv H).symm k) = k.1 := by
  rw [← harmonicIdxEquiv_coe]; exact congrArg Subtype.val ((harmonicIdxEquiv H).apply_symm_apply k)

/-- Reindexing a `Fin (2 * H + 1)` sum along `harmonicIdx` as a sum over `Finset.Icc (-H) H`. -/
theorem sum_fin_harmonicIdx {M : Type*} [AddCommMonoid M] (H : ℕ) (f : ℤ → M) :
    ∑ j : Fin (2 * H + 1), f (harmonicIdx H j) = ∑ k ∈ Finset.Icc (-(H : ℤ)) H, f k := by
  rw [Fintype.sum_equiv (harmonicIdxEquiv H) (fun j ↦ f (harmonicIdx H j))
    (fun k ↦ f k.1) (fun _ ↦ rfl)]
  exact Finset.sum_coe_sort (Finset.Icc (-(H : ℤ)) H) f

/-- Column vector of complex Fourier basis functions `e^{i k ω t}` for `k ∈ [-H, H]`. -/
noncomputable def fourierBasisVec (H : ℕ) (ω t : ℝ) : Fin (2 * H + 1) → ℂ :=
  fun j ↦ Complex.exp (Complex.I * (harmonicIdx H j : ℂ) * ω * t)

theorem fourierBasisVec_def (H : ℕ) (ω t : ℝ) : fourierBasisVec H ω t =
    fun j ↦ Complex.exp (Complex.I * (harmonicIdx H j : ℂ) * ω * t) := by rfl

@[simp] theorem fourierBasisVec_apply (H : ℕ) (ω t : ℝ) (j : Fin (2 * H + 1)) :
    fourierBasisVec H ω t j = Complex.exp (Complex.I * (harmonicIdx H j : ℂ) * ω * t) := by rfl

/-- Identification of `e^{i k ω t}` with Mathlib's `fourier k` on `AddCircle (2 * Real.pi / ω)`. -/
theorem cexp_I_mul_int_eq_fourier {ω : ℝ} (hω : ω ≠ 0) (k : ℤ) (t : ℝ) :
    Complex.exp (Complex.I * k * ω * t) = fourier k (t : AddCircle (2 * Real.pi / ω)) := by
  rw [fourier_coe_apply]
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1; push_cast; field_simp

/-- Identification of `fourierBasisVec` entries with `fourier` on `AddCircle (2 * Real.pi / ω)`. -/
theorem fourierBasisVec_eq_fourier {ω : ℝ} (hω : ω ≠ 0) (H : ℕ) (t : ℝ) (j : Fin (2 * H + 1)) :
    fourierBasisVec H ω t j = fourier (harmonicIdx H j) (t : AddCircle (2 * Real.pi / ω)) := by
  rw [fourierBasisVec_apply, cexp_I_mul_int_eq_fourier hω]

/-- Scalar truncated Fourier series `∑ k ∈ [-H, H], c k * e^{i k ω t}`. -/
noncomputable def trigPolyEval (H : ℕ) (c : ℤ → ℂ) (ω t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(H : ℤ)) H, c k * Complex.exp (Complex.I * k * ω * t)

theorem trigPolyEval_def (H : ℕ) (c : ℤ → ℂ) (ω t : ℝ) : trigPolyEval H c ω t =
    ∑ k ∈ Finset.Icc (-(H : ℤ)) H, c k * Complex.exp (Complex.I * k * ω * t) := by rfl

theorem trigPolyEval_eq_sum_fourier {ω : ℝ} (hω : ω ≠ 0) (H : ℕ) (c : ℤ → ℂ) (t : ℝ) :
    trigPolyEval H c ω t =
      ∑ k ∈ Finset.Icc (-(H : ℤ)) H, c k * fourier k (t : AddCircle (2 * Real.pi / ω)) := by
  rw [trigPolyEval_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [cexp_I_mul_int_eq_fourier hω]

@[simp] theorem trigPolyEval_zero (H : ℕ) (ω t : ℝ) : trigPolyEval H 0 ω t = 0 := by
  simp [trigPolyEval_def]

theorem trigPolyEval_add (H : ℕ) (c₁ c₂ : ℤ → ℂ) (ω t : ℝ) :
    trigPolyEval H (fun k ↦ c₁ k + c₂ k) ω t = trigPolyEval H c₁ ω t + trigPolyEval H c₂ ω t := by
  simp only [trigPolyEval_def, add_mul, Finset.sum_add_distrib]

theorem trigPolyEval_sub (H : ℕ) (c₁ c₂ : ℤ → ℂ) (ω t : ℝ) :
    trigPolyEval H (fun k ↦ c₁ k - c₂ k) ω t = trigPolyEval H c₁ ω t - trigPolyEval H c₂ ω t := by
  simp only [trigPolyEval_def, sub_mul, Finset.sum_sub_distrib]

theorem trigPolyEval_const_mul (H : ℕ) (a : ℂ) (c : ℤ → ℂ) (ω t : ℝ) :
    trigPolyEval H (fun k ↦ a * c k) ω t = a * trigPolyEval H c ω t := by
  simp only [trigPolyEval_def, mul_assoc, ← Finset.mul_sum]

theorem trigPolyEval_congr {H : ℕ} {c₁ c₂ : ℤ → ℂ} (ω t : ℝ)
    (h : ∀ k ∈ Finset.Icc (-(H : ℤ)) H, c₁ k = c₂ k) :
    trigPolyEval H c₁ ω t = trigPolyEval H c₂ ω t := by
  rw [trigPolyEval_def, trigPolyEval_def]; exact Finset.sum_congr rfl fun k hk ↦ by rw [h k hk]

@[continuity, fun_prop] theorem continuous_trigPolyEval (H : ℕ) (c : ℤ → ℂ) (ω : ℝ) :
    Continuous (trigPolyEval H c ω) := by unfold trigPolyEval; fun_prop

/-- Extracts the `ℤ → ℂ` Fourier coefficient sequence from row `r` of `M`, zero off `[-H, H]`. -/
def rowCoeff {N H : ℕ} (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (r : Fin N) (k : ℤ) : ℂ :=
  if hk : k ∈ Finset.Icc (-(H : ℤ)) H then M r ((harmonicIdxEquiv H).symm ⟨k, hk⟩) else 0

theorem rowCoeff_def {N H : ℕ} (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (r : Fin N) (k : ℤ) :
    rowCoeff M r k = if hk : k ∈ Finset.Icc (-(H : ℤ)) H then
      M r ((harmonicIdxEquiv H).symm ⟨k, hk⟩) else 0 := by rfl

@[simp] theorem rowCoeff_harmonicIdx {N H : ℕ} (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (r : Fin N)
    (j : Fin (2 * H + 1)) : rowCoeff M r (harmonicIdx H j) = M r j := by
  rw [rowCoeff_def]; split_ifs with hk
  exacts [congrArg (M r) ((harmonicIdxEquiv H).symm_apply_apply j),
    (hk (harmonicIdx_mem_Icc H j)).elim]

theorem rowCoeff_eq_zero_of_not_mem {N H : ℕ} (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (r : Fin N)
    {k : ℤ} (hk : k ∉ Finset.Icc (-(H : ℤ)) H) : rowCoeff M r k = 0 := by
  rw [rowCoeff_def]; simp only [hk, ↓reduceDIte]

theorem rowCoeff_eq_zero_of_lt {N H : ℕ} (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (r : Fin N)
    {k : ℤ} (hk : (H : ℤ) < |k|) : rowCoeff M r k = 0 := by
  apply rowCoeff_eq_zero_of_not_mem; rw [Finset.mem_Icc]; rw [lt_abs] at hk; omega

/-- Vector-valued truncated Fourier synthesis `M *ᵥ fourierBasisVec H ω t`. -/
noncomputable def trigPolyVecEval (N H : ℕ) (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ)
    (ω t : ℝ) : Fin N → ℂ := M.mulVec (fourierBasisVec H ω t)

theorem trigPolyVecEval_def (N H : ℕ) (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (ω t : ℝ) :
    trigPolyVecEval N H M ω t = M.mulVec (fourierBasisVec H ω t) := by rfl

@[simp] theorem trigPolyVecEval_zero (N H : ℕ) (ω t : ℝ) : trigPolyVecEval N H 0 ω t = 0 := by
  simp [trigPolyVecEval_def]

theorem trigPolyVecEval_add (N H : ℕ) (M₁ M₂ : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (ω t : ℝ) :
    trigPolyVecEval N H (M₁ + M₂) ω t =
      trigPolyVecEval N H M₁ ω t + trigPolyVecEval N H M₂ ω t := by
  simp [trigPolyVecEval_def, Matrix.add_mulVec]

theorem trigPolyVecEval_sub (N H : ℕ) (M₁ M₂ : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (ω t : ℝ) :
    trigPolyVecEval N H (M₁ - M₂) ω t =
      trigPolyVecEval N H M₁ ω t - trigPolyVecEval N H M₂ ω t := by
  simp [trigPolyVecEval_def, Matrix.sub_mulVec]

theorem trigPolyVecEval_mul_left (N H : ℕ) (K : Matrix (Fin N) (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (ω t : ℝ) :
    K.mulVec (trigPolyVecEval N H M ω t) = trigPolyVecEval N H (K * M) ω t := by
  simp [trigPolyVecEval_def, Matrix.mulVec_mulVec]

/-- Equivalence between `(M *ᵥ h(ω t)) r` and `trigPolyEval H (rowCoeff M r) ω t`. -/
theorem trigPolyVecEval_eq_trigPolyEval (N H : ℕ) (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ)
    (ω t : ℝ) (r : Fin N) : trigPolyVecEval N H M ω t r = trigPolyEval H (rowCoeff M r) ω t := by
  rw [trigPolyVecEval_def, Matrix.mulVec_apply_eq_sum]
  have hterm : ∀ j : Fin (2 * H + 1), M r j * fourierBasisVec H ω t j =
      rowCoeff M r (harmonicIdx H j) * Complex.exp (Complex.I * harmonicIdx H j * ω * t) :=
    fun j ↦ by rw [rowCoeff_harmonicIdx, fourierBasisVec_apply]
  simp_rw [hterm]
  rw [sum_fin_harmonicIdx H (fun k ↦ rowCoeff M r k * Complex.exp (Complex.I * k * ω * t)),
    trigPolyEval_def]

/-- Every scalar truncated Fourier series is `(2 * Real.pi / ω)`-periodic when `ω ≠ 0`. -/
theorem periodic_trigPolyEval (H : ℕ) (c : ℤ → ℂ) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (trigPolyEval H c ω) (2 * Real.pi / ω) := fun t ↦ by
  rw [trigPolyEval_eq_sum_fourier hω, trigPolyEval_eq_sum_fourier hω]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [AddCircle.coe_add_period]

/-- Every vector truncated Fourier series is `(2 * Real.pi / ω)`-periodic when `ω ≠ 0`. -/
theorem periodic_trigPolyVecEval (N H : ℕ) (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) {ω : ℝ}
    (hω : ω ≠ 0) : Function.Periodic (trigPolyVecEval N H M ω) (2 * Real.pi / ω) := fun t ↦ by
  ext r; rw [trigPolyVecEval_eq_trigPolyEval, trigPolyVecEval_eq_trigPolyEval]
  exact periodic_trigPolyEval H (rowCoeff M r) hω t

/-! ### 2. Exact Fourier Recovery & Uniqueness -/

/-- Explicit exponential-integral formula for `fourierCoeffOn` over `[0, 2 * π / ω]`. -/
theorem fourierCoeffOn_eq_exp_integral {ω : ℝ} (hω : ω ≠ 0) (hT : (0 : ℝ) < 2 * Real.pi / ω)
    (f : ℝ → ℂ) (k : ℤ) : fourierCoeffOn hT f k = ((1 / (2 * Real.pi / ω) : ℝ) : ℂ) *
      ∫ t in (0 : ℝ)..(2 * Real.pi / ω), f t * Complex.exp (-(Complex.I * k * ω * t)) := by
  rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul, mul_comm, ← cexp_I_mul_int_eq_fourier hω (-k) t]; congr 2; push_cast; ring

private theorem fourierCoeffOn_finset_sum {a b : ℝ} (hab : a < b) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) (n : ℤ) :
    fourierCoeffOn hab (fun t ↦ ∑ i ∈ s, f i t) n = ∑ i ∈ s, fourierCoeffOn hab (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierCoeffOn_eq_integral]
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      rw [← Finset.sum_fn]; exact IntervalIntegrable.sum s hfs
    rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t from
        funext fun _ ↦ Finset.sum_insert hi,
      TauCeti.fourierCoeffOn_add hab (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih hfs, Finset.sum_insert hi]

/-- Exact recovery of coefficients of a truncated Fourier series via `fourierCoeffOn`. -/
theorem fourierCoeffOn_trigPolyEval (H : ℕ) (c : ℤ → ℂ) {ω : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (n : ℤ) :
    fourierCoeffOn hT (trigPolyEval H c ω) n =
      if n ∈ Finset.Icc (-(H : ℤ)) H then c n else 0 := by
  have hfun : trigPolyEval H c ω = fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) H,
      c k * fourier k (t : AddCircle (2 * Real.pi / ω - 0)) := by
    ext t; rw [sub_zero]; exact trigPolyEval_eq_sum_fourier hω.ne' H c t
  have hint : ∀ k ∈ Finset.Icc (-(H : ℤ)) H, IntervalIntegrable
      (fun t : ℝ ↦ c k * fourier k (t : AddCircle (2 * Real.pi / ω - 0))) volume 0
      (2 * Real.pi / ω) := fun k _ ↦ (continuous_const.mul ((fourier k).continuous.comp
    (AddCircle.continuous_mk' _))).intervalIntegrable 0 (2 * Real.pi / ω)
  rw [hfun, fourierCoeffOn_finset_sum hT _ _ hint n]
  simp_rw [show ∀ k : ℤ, fourierCoeffOn hT
      (fun t : ℝ ↦ c k * fourier k (t : AddCircle (2 * Real.pi / ω - 0))) n =
      if n = k then c k else 0 from fun k ↦ by
    rw [fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier hT k n, Pi.single_apply]
    split_ifs <;> simp]
  simp

/-- Pointwise equality of two truncated Fourier series for `ω > 0` holds iff their coefficients
agree on `[-H, H]`. -/
theorem trigPolyEval_eq_iff (H : ℕ) (c₁ c₂ : ℤ → ℂ) {ω : ℝ} (hω : 0 < ω) :
    (∀ t, trigPolyEval H c₁ ω t = trigPolyEval H c₂ ω t) ↔
      (∀ k ∈ Finset.Icc (-(H : ℤ)) H, c₁ k = c₂ k) := by
  refine ⟨fun ht k hk ↦ ?_, fun hc t ↦ trigPolyEval_congr ω t hc⟩
  have hT : (0 : ℝ) < 2 * Real.pi / ω := div_pos Real.two_pi_pos hω
  have hcoeff := congrArg (fun f ↦ fourierCoeffOn hT f k) (funext ht)
  simpa [fourierCoeffOn_trigPolyEval H _ hω hT k, hk] using hcoeff

/-- Vanishing of a truncated Fourier series for `ω > 0` holds iff all coefficients vanish on
`[-H, H]`. -/
theorem trigPolyEval_eq_zero_iff (H : ℕ) (c : ℤ → ℂ) {ω : ℝ} (hω : 0 < ω) :
    (∀ t, trigPolyEval H c ω t = 0) ↔ (∀ k ∈ Finset.Icc (-(H : ℤ)) H, c k = 0) := by
  simpa only [trigPolyEval_zero, Pi.zero_apply] using trigPolyEval_eq_iff H c 0 hω

/-- Exact Fourier-coefficient recovery for every component of `trigPolyVecEval`. -/
theorem fourierCoeffOn_trigPolyVecEval (N H : ℕ) (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ)
    {ω : ℝ} (hω : 0 < ω) (hT : (0 : ℝ) < 2 * Real.pi / ω) (r : Fin N) (n : ℤ) :
    fourierCoeffOn hT (fun t ↦ trigPolyVecEval N H M ω t r) n = rowCoeff M r n := by
  have hfun : (fun t ↦ trigPolyVecEval N H M ω t r) = trigPolyEval H (rowCoeff M r) ω :=
    funext fun t ↦ trigPolyVecEval_eq_trigPolyEval N H M ω t r
  rw [hfun, fourierCoeffOn_trigPolyEval H (rowCoeff M r) hω hT n]
  split_ifs with hn; exacts [rfl, (rowCoeff_eq_zero_of_not_mem M r hn).symm]

/-- Recovery of `M r j` as the `harmonicIdx H j`-th Fourier coefficient of component `r`. -/
theorem fourierCoeffOn_trigPolyVecEval_harmonicIdx (N H : ℕ)
    (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) {ω : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (r : Fin N) (j : Fin (2 * H + 1)) :
    fourierCoeffOn hT (fun t ↦ trigPolyVecEval N H M ω t r) (harmonicIdx H j) = M r j := by
  rw [fourierCoeffOn_trigPolyVecEval N H M hω hT r (harmonicIdx H j), rowCoeff_harmonicIdx]

private theorem integral_two_mul_eq_zero_of_add_neg {a : ℝ} {F : ℝ → ℂ} (hF : Continuous F)
    (hneg : ∀ t : ℝ, F (t + a) = -F t) : ∫ t in (0 : ℝ)..(2 * a), F t = 0 := by
  have h2 : ∫ t in a..(2 * a), F t = ∫ t in (0 : ℝ)..a, F (t + a) := by simp [two_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 a)
    (hF.intervalIntegrable a (2 * a)), h2]
  simp_rw [hneg]; rw [intervalIntegral.integral_neg, add_neg_cancel]

/-- For a continuous function `f : ℝ → ℂ` invariant under the half-period shift `t ↦ t + π / ω`
(`ω > 0`), all odd Fourier coefficients on `[0, 2 * π / ω]` vanish. -/
theorem fourierCoeffOn_eq_zero_of_half_period_eq {ω : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) {f : ℝ → ℂ} (hf : Continuous f)
    (hsym : ∀ t : ℝ, f (t + Real.pi / ω) = f t) {k : ℤ} (hk : Odd k) :
    fourierCoeffOn hT f k = 0 := by
  rcases hk with ⟨m, rfl⟩; have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  rw [fourierCoeffOn_eq_exp_integral hω.ne' hT, mul_div_assoc]
  refine mul_eq_zero_of_right _ (integral_two_mul_eq_zero_of_add_neg (by fun_prop) fun t ↦ ?_)
  have hexp : -(Complex.I * ((2 * m + 1 : ℤ) : ℂ) * ω * ((t + Real.pi / ω : ℝ) : ℂ)) =
      -(Complex.I * ((2 * m + 1 : ℤ) : ℂ) * ω * t) +
        (((-m - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) := by
    push_cast; rw [mul_assoc _ (ω : ℂ), mul_add (ω : ℂ), mul_div_cancel₀ _ hωc]; ring
  rw [hsym t, hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I]; ring

/-- For a continuous function `f : ℝ → ℂ` anti-periodic under the half-period shift `t ↦ t + π / ω`
(`ω > 0`), all even Fourier coefficients on `[0, 2 * π / ω]` vanish. -/
theorem fourierCoeffOn_eq_zero_of_half_period_neg {ω : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) {f : ℝ → ℂ} (hf : Continuous f)
    (hsym : ∀ t : ℝ, f (t + Real.pi / ω) = -f t) {k : ℤ} (hk : Even k) :
    fourierCoeffOn hT f k = 0 := by
  rcases hk with ⟨m, rfl⟩; have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  rw [fourierCoeffOn_eq_exp_integral hω.ne' hT, mul_div_assoc]
  refine mul_eq_zero_of_right _ (integral_two_mul_eq_zero_of_add_neg (by fun_prop) fun t ↦ ?_)
  have hexp : -(Complex.I * ((m + m : ℤ) : ℂ) * ω * ((t + Real.pi / ω : ℝ) : ℂ)) =
      -(Complex.I * ((m + m : ℤ) : ℂ) * ω * t) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; rw [mul_assoc _ (ω : ℂ), mul_add (ω : ℂ), mul_div_cancel₀ _ hωc]; ring
  rw [hsym t, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]; ring

/-! ### 3. Frequency-Domain Differentiation Matrix & General Residual Projection -/

/-- Diagonal differentiation matrix `D = diag(-i H ω, ..., 0, ..., i H ω)` on `Fin (2 * H + 1)`. -/
def fourierDerivMatrix (H : ℕ) (ω : ℝ) : Matrix (Fin (2 * H + 1)) (Fin (2 * H + 1)) ℂ :=
  Matrix.diagonal (fun j ↦ Complex.I * (harmonicIdx H j : ℂ) * ω)

theorem fourierDerivMatrix_def (H : ℕ) (ω : ℝ) : fourierDerivMatrix H ω =
    Matrix.diagonal (fun j ↦ Complex.I * (harmonicIdx H j : ℂ) * ω) := by rfl

theorem fourierDerivMatrix_apply (H : ℕ) (ω : ℝ) (i j : Fin (2 * H + 1)) :
    fourierDerivMatrix H ω i j =
      if i = j then Complex.I * (harmonicIdx H i : ℂ) * ω else 0 := by rfl

@[simp] theorem fourierDerivMatrix_apply_eq (H : ℕ) (ω : ℝ) (j : Fin (2 * H + 1)) :
    fourierDerivMatrix H ω j j = Complex.I * (harmonicIdx H j : ℂ) * ω :=
  Matrix.diagonal_apply_eq _ j

@[simp] theorem fourierDerivMatrix_apply_ne (H : ℕ) (ω : ℝ) {i j : Fin (2 * H + 1)} (h : i ≠ j) :
    fourierDerivMatrix H ω i j = 0 := Matrix.diagonal_apply_ne _ h

@[simp] theorem mul_fourierDerivMatrix_apply {N H : ℕ} (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ)
    (ω : ℝ) (r : Fin N) (j : Fin (2 * H + 1)) :
    (M * fourierDerivMatrix H ω) r j = M r j * (Complex.I * (harmonicIdx H j : ℂ) * ω) := by
  rw [fourierDerivMatrix_def, Matrix.mul_diagonal]

theorem rowCoeff_mul_fourierDerivMatrix {N H : ℕ} (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ)
    (ω : ℝ) (r : Fin N) (k : ℤ) :
    rowCoeff (M * fourierDerivMatrix H ω) r k = (Complex.I * k * ω) * rowCoeff M r k := by
  by_cases hk : k ∈ Finset.Icc (-(H : ℤ)) H
  · set j := (harmonicIdxEquiv H).symm ⟨k, hk⟩
    have hkj : harmonicIdx H j = k := harmonicIdx_harmonicIdxEquiv_symm H ⟨k, hk⟩
    rw [← hkj, rowCoeff_harmonicIdx, rowCoeff_harmonicIdx, mul_fourierDerivMatrix_apply]; ring
  · rw [rowCoeff_eq_zero_of_not_mem _ r hk, rowCoeff_eq_zero_of_not_mem _ r hk, mul_zero]

private theorem hasDerivAt_cexp_I_mul_int (k : ℤ) (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * k * ω * s))
      (Complex.I * k * ω * Complex.exp (Complex.I * k * ω * t)) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ z * (Complex.I * k * ω)) (Complex.I * k * ω) (t : ℂ) :=
    hasDerivAt_mul_const (Complex.I * (k : ℂ) * (ω : ℂ))
  convert (hlin.cexp).comp_ofReal using 1
  · ext1 s; congr 1; ring
  · rw [mul_comm (Complex.exp _)]; congr 2; ring

/-- Termwise derivative of each component of `fourierBasisVec`. -/
theorem hasDerivAt_fourierBasisVec (H : ℕ) (ω t : ℝ) (j : Fin (2 * H + 1)) :
    HasDerivAt (fun s ↦ fourierBasisVec H ω s j)
      (Complex.I * (harmonicIdx H j : ℂ) * ω * fourierBasisVec H ω t j) t :=
  hasDerivAt_cexp_I_mul_int (harmonicIdx H j) ω t

/-- Vector-valued derivative of `fourierBasisVec` as multiplication by `fourierDerivMatrix`. -/
theorem hasDerivAt_fourierBasisVec_pi (H : ℕ) (ω t : ℝ) :
    HasDerivAt (fun s ↦ fourierBasisVec H ω s)
      ((fourierDerivMatrix H ω).mulVec (fourierBasisVec H ω t)) t := by
  rw [hasDerivAt_pi]; intro j; rw [fourierDerivMatrix_def, Matrix.mulVec_diagonal]
  exact hasDerivAt_fourierBasisVec H ω t j

/-- Termwise derivative of a scalar truncated Fourier series `trigPolyEval`. -/
theorem hasDerivAt_trigPolyEval (H : ℕ) (c : ℤ → ℂ) (ω t : ℝ) :
    HasDerivAt (fun s ↦ trigPolyEval H c ω s)
      (trigPolyEval H (fun k ↦ Complex.I * k * ω * c k) ω t) t := by
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ k ∈ Finset.Icc (-(H : ℤ)) H, c k * Complex.exp (Complex.I * k * ω * s))
      (∑ k ∈ Finset.Icc (-(H : ℤ)) H,
        c k * (Complex.I * k * ω * Complex.exp (Complex.I * k * ω * t))) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_cexp_I_mul_int k ω t).const_mul (c k)
  simpa only [trigPolyEval_def, mul_left_comm, mul_assoc] using hsum

/-- Time derivative of a component of `trigPolyVecEval` corresponds to `M * fourierDerivMatrix`. -/
theorem hasDerivAt_trigPolyVecEval (N H : ℕ) (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ)
    (ω t : ℝ) (r : Fin N) :
    HasDerivAt (fun s ↦ trigPolyVecEval N H M ω s r)
      (trigPolyVecEval N H (M * fourierDerivMatrix H ω) ω t r) t := by
  simp_rw [trigPolyVecEval_eq_trigPolyEval,
    trigPolyEval_congr ω t fun k _ ↦ rowCoeff_mul_fourierDerivMatrix M ω r k]
  exact hasDerivAt_trigPolyEval H (rowCoeff M r) ω t

/-- Vector-valued time derivative of `trigPolyVecEval`: `d/dt (M *ᵥ h(ω t)) = (M * D) *ᵥ h(ω t)`. -/
theorem hasDerivAt_trigPolyVecEval_pi (N H : ℕ) (M : Matrix (Fin N) (Fin (2 * H + 1)) ℂ)
    (ω t : ℝ) : HasDerivAt (fun s ↦ trigPolyVecEval N H M ω s)
      (trigPolyVecEval N H (M * fourierDerivMatrix H ω) ω t) t := by
  rw [hasDerivAt_pi]; exact fun r ↦ hasDerivAt_trigPolyVecEval N H M ω t r

/-- Algebraic harmonic-balance residual matrix `M * D + K * M + Fnl - Fex`. -/
def generalHBResidual {N H : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (M Fnl Fex : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (ω : ℝ) :
    Matrix (Fin N) (Fin (2 * H + 1)) ℂ := M * fourierDerivMatrix H ω + K * M + Fnl - Fex

theorem generalHBResidual_def {N H : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (M Fnl Fex : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (ω : ℝ) :
    generalHBResidual K M Fnl Fex ω = M * fourierDerivMatrix H ω + K * M + Fnl - Fex := by rfl

theorem generalHBResidual_apply {N H : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (M Fnl Fex : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (ω : ℝ) (r : Fin N) (j : Fin (2 * H + 1)) :
    generalHBResidual K M Fnl Fex ω r j =
      M r j * (Complex.I * (harmonicIdx H j : ℂ) * ω) + (K * M) r j + Fnl r j - Fex r j := by
  rw [generalHBResidual_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, mul_fourierDerivMatrix_apply]

/-- Time-domain synthesis of `generalHBResidual` equals `dy_H + K *ᵥ y_H + f_nl,H - f_ex,H`. -/
theorem trigPolyVecEval_generalHBResidual {N H : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (M Fnl Fex : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) (ω t : ℝ) :
    trigPolyVecEval N H (generalHBResidual K M Fnl Fex ω) ω t =
      trigPolyVecEval N H (M * fourierDerivMatrix H ω) ω t +
        K.mulVec (trigPolyVecEval N H M ω t) +
        trigPolyVecEval N H Fnl ω t - trigPolyVecEval N H Fex ω t := by
  rw [generalHBResidual_def, trigPolyVecEval_sub, trigPolyVecEval_add, trigPolyVecEval_add,
    trigPolyVecEval_mul_left]

/-- Exact projection of the time-domain ODE residual onto harmonic `harmonicIdx H j` gives the
`(r, j)` entry of `generalHBResidual`. -/
theorem generalHBResidual_eq_fourierCoeffOn {N H : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (M Fnl Fex : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) {ω : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (r : Fin N) (j : Fin (2 * H + 1)) :
    generalHBResidual K M Fnl Fex ω r j =
      fourierCoeffOn hT (fun t ↦
        (trigPolyVecEval N H (M * fourierDerivMatrix H ω) ω t +
          K.mulVec (trigPolyVecEval N H M ω t) +
          trigPolyVecEval N H Fnl ω t - trigPolyVecEval N H Fex ω t) r) (harmonicIdx H j) := by
  simp_rw [← fun t ↦ congrFun (trigPolyVecEval_generalHBResidual K M Fnl Fex ω t) r]
  exact (fourierCoeffOn_trigPolyVecEval_harmonicIdx N H
    (generalHBResidual K M Fnl Fex ω) hω hT r j).symm

/-- Vanishing of the algebraic HB residual matrix is equivalent to time-domain vanishing of the
truncated ODE residual for all `t : ℝ`. -/
theorem generalHBResidual_eq_zero_iff {N H : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (M Fnl Fex : Matrix (Fin N) (Fin (2 * H + 1)) ℂ) {ω : ℝ} (hω : 0 < ω) :
    generalHBResidual K M Fnl Fex ω = 0 ↔
      ∀ t, trigPolyVecEval N H (M * fourierDerivMatrix H ω) ω t +
        K.mulVec (trigPolyVecEval N H M ω t) +
        trigPolyVecEval N H Fnl ω t - trigPolyVecEval N H Fex ω t = 0 := by
  simp_rw [← trigPolyVecEval_generalHBResidual]
  refine ⟨fun h t ↦ by rw [h, trigPolyVecEval_zero], fun ht ↦ ?_⟩
  have hT : (0 : ℝ) < 2 * Real.pi / ω := div_pos Real.two_pi_pos hω
  ext r j; rw [Matrix.zero_apply, ← fourierCoeffOn_trigPolyVecEval_harmonicIdx N H
    (generalHBResidual K M Fnl Fex ω) hω hT r j]
  simp [fun t ↦ congrFun (ht t) r, fourierCoeffOn_eq_integral]

/-! ### 4. Discrete Convolution Theorem for Truncated Fourier Series -/

/-- Discrete convolution `∑ m ∈ [-M, M], U m * V (k - m)` of two Fourier coefficient sequences. -/
def discreteConv (M : ℕ) (U V : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(M : ℤ)) M, U m * V (k - m)

theorem discreteConv_def (M : ℕ) (U V : ℤ → ℂ) (k : ℤ) :
    discreteConv M U V k = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, U m * V (k - m) := by rfl

theorem discreteConv_eq_zero_of_lt {M N : ℕ} (U V : ℤ → ℂ)
    (hV : ∀ n : ℤ, (N : ℤ) < |n| → V n = 0) {k : ℤ} (hk : ((M + N : ℕ) : ℤ) < |k|) :
    discreteConv M U V k = 0 := by
  rw [discreteConv_def]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm; rw [lt_abs] at hk; rw [hV (k - m) (by rw [lt_abs]; omega), mul_zero]

/-- Discrete convolution product theorem: multiplying series of order `M` and `N` yields a series
of order `M + N` with coefficients `discreteConv M U V`. -/
theorem trigPolyEval_mul (M N : ℕ) (U V : ℤ → ℂ) (hV : ∀ n : ℤ, (N : ℤ) < |n| → V n = 0)
    (ω t : ℝ) : trigPolyEval M U ω t * trigPolyEval N V ω t =
      trigPolyEval (M + N) (discreteConv M U V) ω t := by
  rw [trigPolyEval_def, trigPolyEval_def, Finset.sum_mul]
  have hinner : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, U m * Complex.exp (Complex.I * m * ω * t) *
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, V n * Complex.exp (Complex.I * n * ω * t)) =
      ∑ k ∈ Finset.Icc (-((M + N : ℕ) : ℤ)) (M + N : ℕ),
        (U m * V (k - m)) * Complex.exp (Complex.I * k * ω * t) := by
    intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mul_sum]
    have hshift : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, U m * Complex.exp (Complex.I * m * ω * t) *
          (V n * Complex.exp (Complex.I * n * ω * t)) =
        ∑ k ∈ Finset.Icc (m - (N : ℤ)) (m + (N : ℤ)),
          (U m * V (k - m)) * Complex.exp (Complex.I * k * ω * t) := by
      refine Finset.sum_bij (fun n _ ↦ m + n) (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
        (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk; exact ⟨k - m, Finset.mem_Icc.mpr (by omega), by omega⟩)
        (fun n _ ↦ by
          rw [show U m * Complex.exp (Complex.I * m * ω * t) *
              (V n * Complex.exp (Complex.I * n * ω * t)) = (U m * V (m + n - m)) *
              (Complex.exp (Complex.I * m * ω * t) * Complex.exp (Complex.I * n * ω * t)) by
            ring_nf, ← Complex.exp_add]
          congr 3; push_cast; ring)
    rw [hshift]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k hk hnk ↦ ?_
    rw [Finset.mem_Icc] at hk hnk; rw [hV (k - m) (by rw [lt_abs]; omega), mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, trigPolyEval_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, discreteConv_def]

/-- Exact Fourier coefficients of the product of two truncated Fourier series on `[0, 2 * π / ω]`
equal `discreteConv M U V k` for all `k : ℤ`. -/
theorem fourierCoeffOn_trigPolyEval_mul (M N : ℕ) (U V : ℤ → ℂ) {ω : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (hV : ∀ n : ℤ, (N : ℤ) < |n| → V n = 0) (k : ℤ) :
    fourierCoeffOn hT (fun t ↦ trigPolyEval M U ω t * trigPolyEval N V ω t) k =
      discreteConv M U V k := by
  simp_rw [trigPolyEval_mul M N U V hV ω]
  rw [fourierCoeffOn_trigPolyEval (M + N) (discreteConv M U V) hω hT k]
  split_ifs with hk; exacts [rfl,
    (discreteConv_eq_zero_of_lt U V hV (by rw [Finset.mem_Icc] at hk; rw [lt_abs]; omega)).symm]

/-- Parity closure: the convolution of two even-harmonic sequences vanishes on odd harmonics. -/
theorem discreteConv_even_even_odd_eq_zero (M : ℕ) {U V : ℤ → ℂ} (hU : ∀ m : ℤ, Odd m → U m = 0)
    (hV : ∀ n : ℤ, Odd n → V n = 0) {k : ℤ} (hk : Odd k) : discreteConv M U V k = 0 := by
  rw [discreteConv_def]; refine Finset.sum_eq_zero fun m _ ↦ (Int.even_or_odd m).elim
    (fun hm ↦ by rw [hV (k - m) (hk.sub_even hm), mul_zero]) (fun hm ↦ by rw [hU m hm, zero_mul])

/-- Parity closure: the convolution of two odd-harmonic sequences vanishes on odd harmonics. -/
theorem discreteConv_odd_odd_odd_eq_zero (M : ℕ) {U V : ℤ → ℂ} (hU : ∀ m : ℤ, Even m → U m = 0)
    (hV : ∀ n : ℤ, Even n → V n = 0) {k : ℤ} (hk : Odd k) : discreteConv M U V k = 0 := by
  rw [discreteConv_def]; refine Finset.sum_eq_zero fun m _ ↦ (Int.even_or_odd m).elim
    (fun hm ↦ by rw [hU m hm, zero_mul]) (fun hm ↦ by rw [hV (k - m) (hk.sub_odd hm), mul_zero])

/-- Parity closure: convolution of even-harmonic and odd-harmonic sequences vanishes on even
harmonics. -/
theorem discreteConv_even_odd_even_eq_zero (M : ℕ) {U V : ℤ → ℂ} (hU : ∀ m : ℤ, Odd m → U m = 0)
    (hV : ∀ n : ℤ, Even n → V n = 0) {k : ℤ} (hk : Even k) : discreteConv M U V k = 0 := by
  rw [discreteConv_def]; refine Finset.sum_eq_zero fun m _ ↦ (Int.even_or_odd m).elim
    (fun hm ↦ by rw [hV (k - m) (hk.sub hm), mul_zero]) (fun hm ↦ by rw [hU m hm, zero_mul])

/-- Parity closure: convolution of odd-harmonic and even-harmonic sequences vanishes on even
harmonics. -/
theorem discreteConv_odd_even_even_eq_zero (M : ℕ) {U V : ℤ → ℂ} (hU : ∀ m : ℤ, Even m → U m = 0)
    (hV : ∀ n : ℤ, Odd n → V n = 0) {k : ℤ} (hk : Even k) : discreteConv M U V k = 0 := by
  rw [discreteConv_def]; refine Finset.sum_eq_zero fun m _ ↦ (Int.even_or_odd m).elim
    (fun hm ↦ by rw [hU m hm, zero_mul]) (fun hm ↦ by rw [hV (k - m) (hk.sub_odd hm), mul_zero])

/-! ### 5. Hermitian Conjugate Symmetry & Real Sine/Cosine Representation -/

/-- Hermitian conjugate symmetry of a bilateral sequence: `c (-k) = starRingEnd ℂ (c k)`. -/
def IsConjugateSymmetric (c : ℤ → ℂ) : Prop := ∀ k : ℤ, c (-k) = starRingEnd ℂ (c k)

theorem isConjugateSymmetric_iff (c : ℤ → ℂ) :
    IsConjugateSymmetric c ↔ ∀ k : ℤ, c (-k) = starRingEnd ℂ (c k) := Iff.rfl

theorem IsConjugateSymmetric.neg_apply {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) (k : ℤ) :
    c (-k) = starRingEnd ℂ (c k) := hc k

theorem IsConjugateSymmetric.zero_im {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) : (c 0).im = 0 := by
  have h0 := (hc 0).symm; rw [neg_zero] at h0; exact Complex.conj_eq_iff_im.mp h0

theorem IsConjugateSymmetric.re_neg {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) (k : ℤ) :
    (c (-k)).re = (c k).re := by rw [hc k, Complex.conj_re]
theorem IsConjugateSymmetric.im_neg {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) (k : ℤ) :
    (c (-k)).im = -(c k).im := by rw [hc k, Complex.conj_im]
@[simp] theorem isConjugateSymmetric_zero : IsConjugateSymmetric 0 := fun _ ↦ by simp
theorem IsConjugateSymmetric.add {c₁ c₂ : ℤ → ℂ} (h₁ : IsConjugateSymmetric c₁)
    (h₂ : IsConjugateSymmetric c₂) : IsConjugateSymmetric (fun k ↦ c₁ k + c₂ k) :=
  fun k ↦ by simp [h₁ k, h₂ k]
theorem IsConjugateSymmetric.sub {c₁ c₂ : ℤ → ℂ} (h₁ : IsConjugateSymmetric c₁)
    (h₂ : IsConjugateSymmetric c₂) : IsConjugateSymmetric (fun k ↦ c₁ k - c₂ k) :=
  fun k ↦ by simp [h₁ k, h₂ k]
theorem IsConjugateSymmetric.smul_real {a : ℝ} {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) :
    IsConjugateSymmetric (fun k ↦ (a : ℂ) * c k) := fun k ↦ by simp [hc k]

/-- Complex conjugation of a truncated Fourier series reflects and conjugates its coefficients. -/
theorem conj_trigPolyEval (H : ℕ) (c : ℤ → ℂ) (ω t : ℝ) :
    starRingEnd ℂ (trigPolyEval H c ω t) =
      trigPolyEval H (fun k ↦ starRingEnd ℂ (c (-k))) ω t := by
  rw [trigPolyEval_def, map_sum, trigPolyEval_def]
  have hterm : ∀ k ∈ Finset.Icc (-(H : ℤ)) H,
      starRingEnd ℂ (c k * Complex.exp (Complex.I * k * ω * t)) =
        starRingEnd ℂ (c k) * Complex.exp (Complex.I * (-k : ℤ) * ω * t) := fun k _ ↦ by
    rw [map_mul, ← Complex.exp_conj]; congr 2
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]; push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact ⟨-k, Finset.mem_Icc.mpr (by omega), neg_neg k⟩)
    (fun _ _ ↦ by simp)

/-- A conjugate-symmetric truncated Fourier series is real-valued for all `H`, `ω`, and `t`. -/
theorem trigPolyEval_im_eq_zero_of_isConjugateSymmetric {H : ℕ} {c : ℤ → ℂ}
    (hc : IsConjugateSymmetric c) (ω t : ℝ) : (trigPolyEval H c ω t).im = 0 := by
  apply Complex.conj_eq_iff_im.mp; rw [conj_trigPolyEval]
  exact trigPolyEval_congr ω t fun k _ ↦ by rw [hc k, Complex.conj_conj]

/-- For `ω > 0`, real-valuedness of `trigPolyEval H c ω t` for all `t` is equivalent to
conjugate symmetry of `c` on `[-H, H]`. -/
theorem isConjugateSymmetric_iff_trigPolyEval_im_eq_zero (H : ℕ) (c : ℤ → ℂ) {ω : ℝ}
    (hω : 0 < ω) : (∀ t, (trigPolyEval H c ω t).im = 0) ↔
      (∀ k ∈ Finset.Icc (-(H : ℤ)) H, c (-k) = starRingEnd ℂ (c k)) := by
  refine ⟨fun him k hk ↦ ?_, fun hc t ↦ ?_⟩
  · have hconj : ∀ t, trigPolyEval H (fun k ↦ starRingEnd ℂ (c (-k))) ω t =
        trigPolyEval H c ω t := fun t ↦ by
      rw [← conj_trigPolyEval]; exact Complex.conj_eq_iff_im.mpr (him t)
    simpa only [Complex.conj_conj] using
      congrArg (starRingEnd ℂ) ((trigPolyEval_eq_iff H _ c hω).mp hconj k hk)
  · apply Complex.conj_eq_iff_im.mp; rw [conj_trigPolyEval]
    exact trigPolyEval_congr ω t fun k hk ↦ by rw [hc k hk, Complex.conj_conj]

/-- Imaginary part vanishes for the conjugate-symmetric sine coefficient `i * (c k - c (-k))`. -/
theorem conjSymm_sinCoeff_im_eq_zero {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) (k : ℤ) :
    (Complex.I * (c k - c (-k))).im = 0 := by rw [hc k]; simp
/-- Imaginary part vanishes for the conjugate-symmetric cosine coefficient `c k + c (-k)`. -/
theorem conjSymm_cosCoeff_im_eq_zero {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) (k : ℤ) :
    (c k + c (-k)).im = 0 := by rw [hc k]; simp
/-- Real part formula `(i * (c k - c (-k))).re = -2 * (c k).im` under conjugate symmetry. -/
theorem conjSymm_sinCoeff_re {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) (k : ℤ) :
    (Complex.I * (c k - c (-k))).re = -2 * (c k).im := by rw [hc k]; simp; ring
/-- Real part formula `(c k + c (-k)).re = 2 * (c k).re` under conjugate symmetry. -/
theorem conjSymm_cosCoeff_re {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) (k : ℤ) :
    (c k + c (-k)).re = 2 * (c k).re := by rw [hc k]; simp; ring

private theorem sum_Icc_neg_eq_zero_add_sum_Icc_one {M : Type*} [AddCommMonoid M] (H : ℕ)
    (f : ℤ → M) : ∑ k ∈ Finset.Icc (-(H : ℤ)) H, f k =
      f 0 + ∑ n ∈ Finset.Icc 1 H, (f (n : ℤ) + f (-(n : ℤ))) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [show Finset.Icc (-((H + 1 : ℕ) : ℤ)) ((H + 1 : ℕ) : ℤ) =
        insert (-((H + 1 : ℕ) : ℤ)) (insert ((H + 1 : ℕ) : ℤ) (Finset.Icc (-(H : ℤ)) H)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp [Finset.mem_Icc]), ih,
      show Finset.Icc 1 (H + 1) = insert (H + 1) (Finset.Icc 1 H) by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc])]
    abel

/-- Under conjugate symmetry, a truncated complex Fourier series equals an explicit real
sine-and-cosine polynomial. -/
theorem trigPolyEval_eq_real_sincos {H : ℕ} {c : ℤ → ℂ} (hc : IsConjugateSymmetric c) (ω t : ℝ) :
    trigPolyEval H c ω t = (((c 0).re + ∑ n ∈ Finset.Icc 1 H,
      ((Complex.I * (c (n : ℤ) - c (-(n : ℤ)))).re * Real.sin ((n : ℝ) * ω * t) +
        (c (n : ℤ) + c (-(n : ℤ))).re * Real.cos ((n : ℝ) * ω * t)) : ℝ) : ℂ) := by
  rw [trigPolyEval_def, sum_Icc_neg_eq_zero_add_sum_Icc_one]
  have h0 : c 0 * Complex.exp (Complex.I * (0 : ℤ) * ω * t) = ((c 0).re : ℂ) := by
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact Complex.ext rfl hc.zero_im
  have hpair : ∀ n ∈ Finset.Icc 1 H,
      c (n : ℤ) * Complex.exp (Complex.I * ((n : ℤ) : ℂ) * ω * t) +
          c (-(n : ℤ)) * Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * ω * t) =
        (((Complex.I * (c (n : ℤ) - c (-(n : ℤ)))).re * Real.sin ((n : ℝ) * ω * t) +
          (c (n : ℤ) + c (-(n : ℤ))).re * Real.cos ((n : ℝ) * ω * t) : ℝ) : ℂ) := by
    intro n _; set θ : ℝ := (n : ℝ) * ω * t
    have hpos : Complex.I * ((n : ℕ) : ℂ) * (ω : ℂ) * (t : ℂ) = (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    have hneg : Complex.I * -((n : ℕ) : ℂ) * (ω : ℂ) * (t : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    have hsin : Complex.I * (c (n : ℤ) - c (-(n : ℤ))) =
        (((Complex.I * (c (n : ℤ) - c (-(n : ℤ)))).re : ℝ) : ℂ) :=
      Complex.ext rfl (conjSymm_sinCoeff_im_eq_zero hc n)
    have hcos : c (n : ℤ) + c (-(n : ℤ)) = (((c (n : ℤ) + c (-(n : ℤ))).re : ℝ) : ℂ) :=
      Complex.ext rfl (conjSymm_cosCoeff_im_eq_zero hc n)
    push_cast; rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← hsin, ← hcos]; ring
  rw [h0, Finset.sum_congr rfl fun n hn ↦ by
    simpa only [Int.cast_neg, Int.cast_natCast] using hpair n hn]; push_cast; rfl

/-- Conjugate symmetry is closed under discrete convolution `discreteConv M U V`. -/
theorem isConjugateSymmetric_discreteConv (M : ℕ) {U V : ℤ → ℂ}
    (hU : IsConjugateSymmetric U) (hV : IsConjugateSymmetric V) :
    IsConjugateSymmetric (discreteConv M U V) := by
  intro k; rw [discreteConv_def, discreteConv_def, map_sum]
  have hterm : ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
      starRingEnd ℂ (U m * V (k - m)) = U (-m) * V (-k - (-m)) := fun m _ ↦ by
    rw [map_mul, ← hU m, ← hV (k - m)]; congr 2; ring
  rw [Finset.sum_congr rfl hterm]
  exact (Finset.sum_bij (fun m _ ↦ -m) (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm; exact ⟨-m, Finset.mem_Icc.mpr (by omega), neg_neg m⟩)
    (fun _ _ ↦ by simp only [sub_neg_eq_add])).symm

/-! ### 6. Exponential Spectral Convergence for Analytic Periodic Functions -/

private def complIccEquivSumNat (H : ℕ) :
    ↥((Finset.Icc (-(H : ℤ)) H : Finset ℤ)ᶜ : Set ℤ) ≃ ℕ ⊕ ℕ where
  toFun k := if hk : (H : ℤ) < k.1 then Sum.inl (k.1 - (H + 1 : ℤ)).toNat
    else Sum.inr (-(H + 1 : ℤ) - k.1).toNat
  invFun
    | Sum.inl n => ⟨(H + 1 + n : ℕ), by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega⟩
    | Sum.inr n => ⟨-((H + 1 + n : ℕ) : ℤ), by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega⟩
  left_inv k := by
    have hk := k.2; simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc] at hk
    dsimp only; split_ifs with h <;> (ext; dsimp only; omega)
  right_inv
    | Sum.inl n => by dsimp only; split_ifs; exacts [congrArg Sum.inl (by omega), by omega]
    | Sum.inr n => by dsimp only; split_ifs; exacts [by omega, congrArg Sum.inr (by omega)]

private lemma complIccEquivSumNat_natAbs (H : ℕ) (x : ℕ ⊕ ℕ) :
    ((complIccEquivSumNat H).symm x).1.natAbs = H + 1 + Sum.elim id id x := by
  cases x <;> (simp [complIccEquivSumNat]; omega)

private lemma tsum_compl_Icc_geom_bound {M r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (H : ℕ) :
    ∑' k : ↥((Finset.Icc (-(H : ℤ)) H : Finset ℤ)ᶜ : Set ℤ), M * r ^ k.1.natAbs =
      2 * (M * r ^ (H + 1) * (1 - r)⁻¹) := by
  let g : ℕ → ℝ := fun n ↦ M * r ^ (H + 1 + n)
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  have hgs : Summable g := by
    simpa [g, Function.comp_def, add_comm] using
      (hgeom.comp_injective (add_right_injective (H + 1))).mul_left M
  rw [← (complIccEquivSumNat H).symm.tsum_eq]
  have hcongr : (fun x : ℕ ⊕ ℕ ↦ M * r ^ ((complIccEquivSumNat H).symm x).1.natAbs) =
      Sum.elim g g := by ext x; cases x <;> simp [g, complIccEquivSumNat_natAbs]
  have hhas := (HasSum.sum (f := Sum.elim g g) hgs.hasSum hgs.hasSum).tsum_eq
  rw [hcongr, hhas, ← two_mul, show g = fun n : ℕ ↦ (M * r ^ (H + 1)) * r ^ n from
    funext fun n ↦ by dsimp only [g]; rw [pow_add r (H + 1) n, mul_assoc], tsum_mul_left,
    tsum_geometric_of_lt_one hr0.le hr1]

/-- **Exponential spectral convergence (pointwise form)**: if `y : ℝ → ℂ` agrees on `ℝ` with a
`(2 * Real.pi / ω)`-periodic function `g : ℂ → ℂ` holomorphic and bounded by `M` on the strip
`{z : ℂ | |z.im| ≤ δ}` (`δ > 0`), then for every `H : ℕ` and `t : ℝ`,
`‖trigPolyEval H Y ω t - y t‖ ≤ (2 * M / (Real.exp (ω * δ) - 1)) * Real.exp (-(ω * δ) * H)`. -/
theorem norm_trigPolyEval_sub_le_exp_decay {ω δ M : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (hδ : 0 < δ) {y : ℝ → ℂ} {g : ℂ → ℂ}
    (hyg : ∀ x : ℝ, y x = g x)
    (hper : ∀ z : ℂ, |z.im| ≤ δ → g (z + ((2 * Real.pi / ω : ℝ) : ℂ)) = g z)
    (hg : DifferentiableOn ℂ g {z | |z.im| ≤ δ}) (hMb : ∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M)
    (H : ℕ) (t : ℝ) :
    ‖trigPolyEval H (fourierCoeffOn hT y) ω t - y t‖ ≤
      (2 * M / (Real.exp (ω * δ) - 1)) * Real.exp (-(ω * δ) * (H : ℝ)) := by
  set T : ℝ := 2 * Real.pi / ω
  have hy_per : Function.Periodic y T := fun x ↦ by
    rw [hyg (x + T), Complex.ofReal_add, hper (x : ℂ) (by simpa using hδ.le), ← hyg x]
  have hy_cont : Continuous y := by
    have hopen : IsOpen {z : ℂ | |z.im| < δ} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hg_cont : ∀ x : ℝ, ContinuousAt g (x : ℂ) := fun x ↦
      (hg.continuousOn (x : ℂ) (by simpa using hδ.le)).continuousAt
        (Filter.mem_of_superset (hopen.mem_nhds (by simpa using hδ)) fun z hz ↦ by
          rw [Set.mem_ofPred_eq] at hz ⊢; exact le_of_lt hz)
    exact (continuous_iff_continuousAt.mpr fun x ↦
      (hg_cont x).comp Complex.continuous_ofReal.continuousAt).congr fun x ↦ (hyg x).symm
  let f : C(AddCircle T, ℂ) := ⟨hy_per.lift, continuous_coinduced_dom.mpr hy_cont⟩
  have hf_coe : ∀ x : ℝ, f (x : AddCircle T) = y x := fun x ↦ hy_per.lift_coe x
  have hf_coeff : ∀ k : ℤ, @fourierCoeff T ⟨hT⟩ ℂ _ _ (⇑f) k = fourierCoeffOn hT y k := fun k ↦ by
    rw [@TauCeti.fourierCoeff_eq_fourierCoeffOn T ⟨hT⟩ 0 (⇑f) k]
    simp_rw [fourierCoeffOn_eq_integral, fourier_coe_apply]; simp only [zero_add, sub_zero, hf_coe]
  set a : ℝ := ω * δ; have ha : 0 < a := mul_pos hω hδ
  set r : ℝ := Real.exp (-a); have hr0 : 0 < r := Real.exp_pos (-a)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hY_bound : ∀ k : ℤ, ‖fourierCoeffOn hT y k‖ ≤ M * r ^ k.natAbs := fun k ↦ by
    have hstrip := @TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip T ⟨hT⟩ (⇑f) g δ M
      hδ.le (fun x ↦ (hf_coe x).trans (hyg x)) hper hg hMb k
    rw [hf_coeff k] at hstrip
    have hexp_eq : -(2 * Real.pi * |(k : ℝ)| * δ / T) = (k.natAbs : ℝ) * (-a) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; simp only [T, a]; field_simp
    rwa [hexp_eq, Real.exp_nat_mul] at hstrip
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  have hr_int : Summable (fun k : ℤ ↦ M * r ^ k.natAbs) :=
    (summable_int_iff_summable_nat_and_neg).mpr
      ⟨by simpa only [Int.natAbs_natCast] using hgeom.mul_left M,
        by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hgeom.mul_left M⟩
  have hf_sum : Summable (@fourierCoeff T ⟨hT⟩ ℂ _ _ (⇑f)) :=
    Summable.of_norm_bounded hr_int fun k ↦ by rw [hf_coeff k]; exact hY_bound k
  have hhasSum : HasSum
      (fun k : ℤ ↦ fourierCoeffOn hT y k * Complex.exp (Complex.I * k * ω * t)) (y t) := by
    have hs := @has_pointwise_sum_fourier_series_of_summable T ⟨hT⟩ f hf_sum (t : AddCircle T)
    rw [hf_coe t] at hs
    exact hs.congr_fun fun k ↦ by rw [hf_coeff k, smul_eq_mul, cexp_I_mul_int_eq_fourier hω.ne' k t]
  let u : ℤ → ℂ := fun k ↦ fourierCoeffOn hT y k * Complex.exp (Complex.I * k * ω * t)
  have hu_norm (k : ℤ) : ‖u k‖ = ‖fourierCoeffOn hT y k‖ := by
    rw [norm_mul, show ‖Complex.exp (Complex.I * k * ω * t)‖ = 1 by
      rw [cexp_I_mul_int_eq_fourier hω.ne' k t, fourier_apply, Circle.norm_coe], mul_one]
  have hu_sum : Summable u :=
    Summable.of_norm_bounded hr_int fun k ↦ by rw [hu_norm k]; exact hY_bound k
  let s : Finset ℤ := Finset.Icc (-(H : ℤ)) H
  have hsplit := hu_sum.sum_add_tsum_compl (s := s); rw [hhasSum.tsum_eq] at hsplit
  rw [show trigPolyEval H (fourierCoeffOn hT y) ω t - y t = -∑' k : ↥((s : Set ℤ)ᶜ), u k.1 by
    rw [trigPolyEval_def]; dsimp only [s, u]; linear_combination hsplit, norm_neg]
  have htsum_le : ‖∑' k : ↥((s : Set ℤ)ᶜ), u k.1‖ ≤ ∑' k : ↥((s : Set ℤ)ᶜ), ‖u k.1‖ :=
    norm_tsum_le_tsum_norm (hu_sum.norm.subtype _)
  have hbound_le : ∑' k : ↥((s : Set ℤ)ᶜ), ‖u k.1‖ ≤ ∑' k : ↥((s : Set ℤ)ᶜ), M * r ^ k.1.natAbs :=
    Summable.tsum_le_tsum (fun k ↦ by rw [hu_norm k.1]; exact hY_bound k.1)
      (hu_sum.norm.subtype _) (hr_int.subtype _)
  have halg : 2 * (M * r ^ (H + 1) * (1 - r)⁻¹) =
      (2 * M / (Real.exp a - 1)) * Real.exp (-a * (H : ℝ)) := by
    have hexp_ne : Real.exp a - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ha).ne'
    have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hmul : r * (Real.exp a - 1) = 1 - r := by
      rw [mul_sub_one]; simp only [r, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [pow_succ, show r ^ H = Real.exp (-a * (H : ℝ)) by
      simp only [r, ← Real.exp_nat_mul]; ring_nf]
    field_simp; rw [mul_assoc _ r _, hmul]
  exact htsum_le.trans <| hbound_le.trans <| ((tsum_compl_Icc_geom_bound hr0 hr1 H).trans halg).le

/-- For continuous functions `f g : ℝ → ℂ`, the pointwise error image
`(fun t ↦ ‖f t - g t‖) '' Set.Icc 0 T` on `[0, T]` is bounded above. -/
theorem bddAbove_norm_sub_image_Icc {T : ℝ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    BddAbove ((fun t ↦ ‖f t - g t‖) '' Set.Icc 0 T) :=
  isCompact_Icc.bddAbove_image ((hf.sub hg).norm.continuousOn)

/-- **Exponential spectral convergence (uniform `sSup` form)**: the uniform error over `[0, T]`
satisfies `(2 * M / (Real.exp (ω * δ) - 1)) * Real.exp (-(ω * δ) * H)`. -/
theorem sSup_norm_trigPolyEval_sub_le_exp_decay {ω δ M : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (hδ : 0 < δ) {y : ℝ → ℂ} {g : ℂ → ℂ} (hyg : ∀ x : ℝ, y x = g x)
    (hper : ∀ z : ℂ, |z.im| ≤ δ → g (z + ((2 * Real.pi / ω : ℝ) : ℂ)) = g z)
    (hg : DifferentiableOn ℂ g {z | |z.im| ≤ δ}) (hMb : ∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M) (H : ℕ) :
    sSup ((fun t ↦ ‖trigPolyEval H (fourierCoeffOn hT y) ω t - y t‖) ''
        Set.Icc 0 (2 * Real.pi / ω)) ≤
      (2 * M / (Real.exp (ω * δ) - 1)) * Real.exp (-(ω * δ) * (H : ℝ)) := by
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, _, rfl⟩; exact norm_trigPolyEval_sub_le_exp_decay hω hT hδ hyg hper hg hMb H t

/-- Uniform `sSup` error bound at normal-stress truncation order `2 * H - 2` (`H ≥ 1`). -/
theorem sSup_norm_trigPolyEval_sub_le_exp_decay_even {ω δ M : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (hδ : 0 < δ) {y : ℝ → ℂ} {g : ℂ → ℂ} (hyg : ∀ x : ℝ, y x = g x)
    (hper : ∀ z : ℂ, |z.im| ≤ δ → g (z + ((2 * Real.pi / ω : ℝ) : ℂ)) = g z)
    (hg : DifferentiableOn ℂ g {z | |z.im| ≤ δ}) (hMb : ∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M)
    {H : ℕ} (hH : 1 ≤ H) :
    sSup ((fun t ↦ ‖trigPolyEval (2 * H - 2) (fourierCoeffOn hT y) ω t - y t‖) ''
        Set.Icc 0 (2 * Real.pi / ω)) ≤
      (2 * M / (Real.exp (ω * δ) - 1)) * Real.exp (-(ω * δ) * (2 * (H : ℝ) - 2)) := by
  rw [show 2 * (H : ℝ) - 2 = ((2 * H - 2 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring]
  exact sSup_norm_trigPolyEval_sub_le_exp_decay hω hT hδ hyg hper hg hMb (2 * H - 2)

/-- Uniform `sSup` error bound at shear-stress truncation order `2 * H - 1` (`H ≥ 1`). -/
theorem sSup_norm_trigPolyEval_sub_le_exp_decay_odd {ω δ M : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (hδ : 0 < δ) {y : ℝ → ℂ} {g : ℂ → ℂ} (hyg : ∀ x : ℝ, y x = g x)
    (hper : ∀ z : ℂ, |z.im| ≤ δ → g (z + ((2 * Real.pi / ω : ℝ) : ℂ)) = g z)
    (hg : DifferentiableOn ℂ g {z | |z.im| ≤ δ}) (hMb : ∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M)
    {H : ℕ} (hH : 1 ≤ H) :
    sSup ((fun t ↦ ‖trigPolyEval (2 * H - 1) (fourierCoeffOn hT y) ω t - y t‖) ''
        Set.Icc 0 (2 * Real.pi / ω)) ≤
      (2 * M / (Real.exp (ω * δ) - 1)) * Real.exp (-(ω * δ) * (2 * (H : ℝ) - 1)) := by
  rw [show 2 * (H : ℝ) - 1 = ((2 * H - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring]
  exact sSup_norm_trigPolyEval_sub_le_exp_decay hω hT hδ hyg hper hg hMb (2 * H - 1)

/-- When `c` vanishes on odd integers and `H ≥ 1`, `trigPolyEval (2 * H - 2) c ω t` equals the
even-harmonic sum over `k ∈ [-(H - 1), H - 1]`. -/
theorem trigPolyEval_two_mul_sub_two_eq_sum_even {H : ℕ} (hH : 1 ≤ H) {c : ℤ → ℂ}
    (hc : ∀ k : ℤ, Odd k → c k = 0) (ω t : ℝ) :
    trigPolyEval (2 * H - 2) c ω t = ∑ k ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1),
      c (2 * k) * Complex.exp (Complex.I * (2 * k : ℤ) * ω * t) := by
  rw [trigPolyEval_def]
  have heven : ∀ m ∈ Finset.Icc (-((2 * H - 2 : ℕ) : ℤ)) ((2 * H - 2 : ℕ) : ℤ),
      m ∉ (Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1)).image (fun k : ℤ ↦ 2 * k) →
        c m * Complex.exp (Complex.I * m * ω * t) = 0 := fun m hm hnot ↦
    (Int.even_or_odd m).elim (fun ⟨k, hk⟩ ↦ absurd (Finset.mem_image.mpr
      ⟨k, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega), by omega⟩) hnot)
      fun hm_odd ↦ by rw [hc m hm_odd, zero_mul]
  rw [← Finset.sum_subset (fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; rw [Finset.mem_Icc] at hk ⊢; omega) heven,
    Finset.sum_image]; intro _ _ _ _ hk; dsimp only at hk; omega

/-- When `c` vanishes on even integers and `H ≥ 1`, `trigPolyEval (2 * H - 1) c ω t` equals the
odd-harmonic sum over `k ∈ [-H, H - 1]`. -/
theorem trigPolyEval_two_mul_sub_one_eq_sum_odd {H : ℕ} (hH : 1 ≤ H) {c : ℤ → ℂ}
    (hc : ∀ k : ℤ, Even k → c k = 0) (ω t : ℝ) :
    trigPolyEval (2 * H - 1) c ω t = ∑ k ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1),
      c (2 * k + 1) * Complex.exp (Complex.I * (2 * k + 1 : ℤ) * ω * t) := by
  rw [trigPolyEval_def]
  have hodd : ∀ m ∈ Finset.Icc (-((2 * H - 1 : ℕ) : ℤ)) ((2 * H - 1 : ℕ) : ℤ),
      m ∉ (Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1)).image (fun k : ℤ ↦ 2 * k + 1) →
        c m * Complex.exp (Complex.I * m * ω * t) = 0 := fun m hm hnot ↦
    (Int.even_or_odd m).elim (fun hm_even ↦ by rw [hc m hm_even, zero_mul]) fun ⟨k, hk⟩ ↦
      absurd (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
        (by rw [Finset.mem_Icc] at hm; omega), by omega⟩) hnot
  rw [← Finset.sum_subset (fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; rw [Finset.mem_Icc] at hk ⊢; omega) hodd,
    Finset.sum_image]; intro _ _ _ _ hk; dsimp only at hk; omega

/-- Uniform `sSup` exponential error bound for the even-harmonic stress ansatz (`H ≥ 1`). -/
theorem sSup_norm_even_trunc_le_exp_decay {ω δ M : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (hδ : 0 < δ) {y : ℝ → ℂ} {g : ℂ → ℂ} (hyg : ∀ x : ℝ, y x = g x)
    (hper : ∀ z : ℂ, |z.im| ≤ δ → g (z + ((2 * Real.pi / ω : ℝ) : ℂ)) = g z)
    (hg : DifferentiableOn ℂ g {z | |z.im| ≤ δ}) (hMb : ∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M)
    (hy_odd : ∀ k : ℤ, Odd k → fourierCoeffOn hT y k = 0) {H : ℕ} (hH : 1 ≤ H) :
    sSup ((fun t : ℝ ↦ ‖(∑ k ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1),
          fourierCoeffOn hT y (2 * k) * Complex.exp (Complex.I * (2 * k : ℤ) * ω * t)) - y t‖) ''
        Set.Icc 0 (2 * Real.pi / ω)) ≤
      (2 * M / (Real.exp (ω * δ) - 1)) * Real.exp (-(ω * δ) * ((2 * H - 2 : ℕ) : ℝ)) := by
  simp_rw [← trigPolyEval_two_mul_sub_two_eq_sum_even hH hy_odd ω]
  exact sSup_norm_trigPolyEval_sub_le_exp_decay hω hT hδ hyg hper hg hMb (2 * H - 2)

/-- Uniform `sSup` exponential error bound for the odd-harmonic stress ansatz (`H ≥ 1`). -/
theorem sSup_norm_odd_trunc_le_exp_decay {ω δ M : ℝ} (hω : 0 < ω)
    (hT : (0 : ℝ) < 2 * Real.pi / ω) (hδ : 0 < δ) {y : ℝ → ℂ} {g : ℂ → ℂ} (hyg : ∀ x : ℝ, y x = g x)
    (hper : ∀ z : ℂ, |z.im| ≤ δ → g (z + ((2 * Real.pi / ω : ℝ) : ℂ)) = g z)
    (hg : DifferentiableOn ℂ g {z | |z.im| ≤ δ}) (hMb : ∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M)
    (hy_even : ∀ k : ℤ, Even k → fourierCoeffOn hT y k = 0) {H : ℕ} (hH : 1 ≤ H) :
    sSup ((fun t : ℝ ↦ ‖(∑ k ∈ Finset.Icc (-(H : ℤ)) ((H : ℤ) - 1),
          fourierCoeffOn hT y (2 * k + 1) * Complex.exp (Complex.I * (2 * k + 1 : ℤ) * ω * t)) -
          y t‖) '' Set.Icc 0 (2 * Real.pi / ω)) ≤
      (2 * M / (Real.exp (ω * δ) - 1)) * Real.exp (-(ω * δ) * ((2 * H - 1 : ℕ) : ℝ)) := by
  simp_rw [← trigPolyEval_two_mul_sub_one_eq_sum_odd hH hy_even ω]
  exact sSup_norm_trigPolyEval_sub_le_exp_decay hω hT hδ hyg hper hg hMb (2 * H - 1)

/-- Non-degenerate infinite-harmonic analytic `π`-periodic function `(4 - e^{2 i z})⁻¹`,
holomorphic and bounded by `1` on the strip `{z : ℂ | |z.im| ≤ 1 / 2}`. -/
noncomputable def analyticEvenStripWitness (z : ℂ) : ℂ := (4 - Complex.exp (2 * Complex.I * z))⁻¹

theorem analyticEvenStripWitness_def :
    analyticEvenStripWitness = fun z : ℂ ↦ (4 - Complex.exp (2 * Complex.I * z))⁻¹ := by rfl

@[simp] theorem analyticEvenStripWitness_apply (z : ℂ) :
    analyticEvenStripWitness z = (4 - Complex.exp (2 * Complex.I * z))⁻¹ := by rfl

/-- Joint strip-holomorphy, half-period invariance, and exponential spectral convergence witness
for `sSup_norm_even_trunc_le_exp_decay` (`ω = 1`, `δ = 1 / 2`, `M = 1`). -/
theorem sSup_norm_even_trunc_analyticEvenStripWitness_le
    (hT : (0 : ℝ) < 2 * Real.pi / 1) {H : ℕ} (hH : 1 ≤ H) :
    sSup ((fun t : ℝ ↦ ‖(∑ k ∈ Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1),
          fourierCoeffOn hT (fun x : ℝ ↦ analyticEvenStripWitness x) (2 * k) *
            Complex.exp (Complex.I * (2 * k : ℤ) * (1 : ℝ) * t)) -
          analyticEvenStripWitness t‖) '' Set.Icc 0 (2 * Real.pi / 1)) ≤
      (2 * 1 / (Real.exp (1 * (1 / 2)) - 1)) *
        Real.exp (-(1 * (1 / 2)) * ((2 * H - 2 : ℕ) : ℝ)) := by
  have hpi (z : ℂ) : analyticEvenStripWitness (z + Real.pi) = analyticEvenStripWitness z := by
    simp only [analyticEvenStripWitness_apply,
      show 2 * Complex.I * (z + Real.pi) = 2 * Complex.I * z + 2 * Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hden (z : ℂ) (hz : |z.im| ≤ 1 / 2) : 1 ≤ ‖(4 : ℂ) - Complex.exp (2 * Complex.I * z)‖ := by
    have h1 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (-1 / 6)) 6
    rw [← Real.exp_nat_mul] at h1; norm_num at h1
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hexp1 : Real.exp 1 ≤ 3 := by nlinarith [Real.exp_pos 1, h1, hprod]
    have hre : ‖Complex.exp (2 * Complex.I * z)‖ ≤ 3 := by
      rw [Complex.norm_exp, show (2 * Complex.I * z).re = -2 * z.im by simp [Complex.mul_re]]
      exact (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hz).1])).trans hexp1
    exact (by norm_num; linarith : (1 : ℝ) ≤ ‖(4 : ℂ)‖ - ‖Complex.exp (2 * Complex.I * z)‖).trans
      (norm_sub_norm_le _ _)
  have hne (z : ℂ) (hz : |z.im| ≤ 1 / 2) : (4 : ℂ) - Complex.exp (2 * Complex.I * z) ≠ 0 :=
    fun h0 ↦ by
      linarith [hden z hz, show ‖(4 : ℂ) - Complex.exp (2 * Complex.I * z)‖ = 0 by simp [h0]]
  have hcont : Continuous (fun x : ℝ ↦ analyticEvenStripWitness x) :=
    Continuous.inv₀ (by fun_prop) fun x ↦ hne x (by simp)
  refine sSup_norm_even_trunc_le_exp_decay (g := analyticEvenStripWitness) zero_lt_one hT
    (by norm_num) (fun _ ↦ rfl) (fun z _ ↦ by
      rw [div_one, show z + ↑(2 * Real.pi) = z + Real.pi + Real.pi by push_cast; ring, hpi, hpi])
    (DifferentiableOn.inv (by fun_prop) fun z hz ↦ hne z hz)
    (fun z hz ↦ by
      rw [analyticEvenStripWitness_apply, norm_inv]; exact inv_le_one_of_one_le₀ (hden z hz))
    (fun k hk ↦ fourierCoeffOn_eq_zero_of_half_period_eq zero_lt_one hT hcont
      (fun t ↦ by rw [div_one, Complex.ofReal_add, hpi]) hk) hH

end Papers.arxiv_2301_11131

end
