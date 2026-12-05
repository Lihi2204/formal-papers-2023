module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengsheng Liu, Caishi Wang, Jijun Zhao,
   "Stationary Measures of Space-Inhomogeneous Three-State Quantum Walks on Line: Revisited",
   arXiv:2310.08898 (v1), https://arxiv.org/abs/2310.08898v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08898.ModelOne

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Model II: Space-Inhomogeneous Deformed Grover Walk

Formalizes Section 3.2 of Liu, Wang, and Zhao
(`arXiv:2310.08898v1`): the one-parameter unitary coin matrix $A^{(\gamma)}$, unitarity of
$A^{(\gamma)}$ and specialization $A^{(0)} = G$, the inhomogeneous coin family
$\mathfrak{A}^{(\gamma)} = \{e^{i v_x} A^{(\gamma)} \mid x \in \mathbb{Z}\}$, the explicit
expression for the reduced-matrix spectral parameter $e^{i\xi} = -C / a_{13}$, and the repaired
stationary measure theorem together with its defect-free homogeneous limit at $\theta = 0$ for
$\mathcal{U}_{\mathfrak{A}^{(\gamma)}}$.

## Main declarations

- `Papers.arxiv_2310_08898.modelTwoMatrix`, `modelTwoUnit`: the Model II coin matrix
  $A^{(\gamma)}$ (Section 3.2, line 463) and its unitarity proof.
- `Papers.arxiv_2310_08898.modelTwoCoin`, `modelTwoWalk`, `modelTwoCoin_zero_eq_wojcikCoin`:
  the inhomogeneous coin family
  $\mathfrak{A}^{(\gamma)} = \{e^{i v_x} A^{(\gamma)} \mid x \in \mathbb{Z}\}$, localized walk, and
  $\gamma = 0$ Wójcik specialization.
- `Papers.arxiv_2310_08898.modelTwo_spectralParam_eq`: identity between $-C / a_{13}$ and
  $\frac{10 - 26\cos(2\gamma) - 24i\sin(2\gamma)}{26 - 10\cos(2\gamma)}$.
- `Papers.arxiv_2310_08898.modelTwoStationaryDensity`, `thr_3_3`, `thr_3_3_measure`,
  `thr_3_3_homogeneous_limit`: repaired stationary measure theorem for
  $\mathcal{U}_{\mathfrak{A}^{(\gamma)}}$ (Section 3.2 Theorem).

## Source correspondence

- Section 3.2 (line 463), `\label{rem-3-2}`: `modelTwoMatrix`, `modelTwoUnit`,
  `modelTwoMatrix_zero`, `modelTwoCoin`, `modelTwoCoin_zero_eq_wojcikCoin`, `modelTwoWalk`.
- Section 3.2 Theorem, `\label{eq-3-5}`: `modelTwo_spectralParam_eq`, `modelTwoStationaryDensity`,
  `thr_3_3`, `thr_3_3_measure`, `thr_3_3_homogeneous_limit`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2310_08898/Counterexamples.lean`:
in Section 3.2 Theorem, $e^{i\xi} = -C / a_{13}$ is the reduced-matrix eigenvalue of
$\widetilde{\mathcal{U}_{A^{(\gamma)}}}$ rather than an eigenvalue of the $3 \times 3$ matrix
$A^{(\gamma)}$, the condition $\cos\gamma \ne 0$ is required for $a_{12} \ne 0$ and $\tan\gamma$,
and the defect at $x = 0$ induces reflected/transmitted amplitude mixing for $|x| \ge 1$ and
modifies the central site weight at $x = 0$ when $\theta \in (0, 1)$.
-/

public section

namespace Papers.arxiv_2310_08898

open scoped BigOperators ENNReal Matrix

/-- The Model II $3 \times 3$ coin matrix $A^{(\gamma)}$ (Section 3.2, line 463). -/
noncomputable def modelTwoMatrix (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let e : ℂ := Complex.exp (2 * Complex.I * (γ : ℂ))
  (1 / 6 : ℂ) • Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => -1 - e
    | 0, 1 => 2 * (1 + e)
    | 0, 2 => 5 - e
    | 1, 0 => 2 * (1 + e)
    | 1, 1 => 2 * (1 - 2 * e)
    | 1, 2 => 2 * (1 + e)
    | 2, 0 => 5 - e
    | 2, 1 => 2 * (1 + e)
    | 2, 2 => -1 - e

@[simp]
theorem modelTwoMatrix_00 (γ : ℝ) :
    modelTwoMatrix γ 0 0 = (1 / 6 : ℂ) * (-1 - Complex.exp (2 * Complex.I * (γ : ℂ))) := by rfl

@[simp]
theorem modelTwoMatrix_01 (γ : ℝ) :
    modelTwoMatrix γ 0 1 =
      (1 / 6 : ℂ) * (2 * (1 + Complex.exp (2 * Complex.I * (γ : ℂ)))) := by rfl

@[simp]
theorem modelTwoMatrix_02 (γ : ℝ) :
    modelTwoMatrix γ 0 2 = (1 / 6 : ℂ) * (5 - Complex.exp (2 * Complex.I * (γ : ℂ))) := by rfl

@[simp]
theorem modelTwoMatrix_10 (γ : ℝ) :
    modelTwoMatrix γ 1 0 =
      (1 / 6 : ℂ) * (2 * (1 + Complex.exp (2 * Complex.I * (γ : ℂ)))) := by rfl

@[simp]
theorem modelTwoMatrix_11 (γ : ℝ) :
    modelTwoMatrix γ 1 1 =
      (1 / 6 : ℂ) * (2 * (1 - 2 * Complex.exp (2 * Complex.I * (γ : ℂ)))) := by rfl

@[simp]
theorem modelTwoMatrix_12 (γ : ℝ) :
    modelTwoMatrix γ 1 2 =
      (1 / 6 : ℂ) * (2 * (1 + Complex.exp (2 * Complex.I * (γ : ℂ)))) := by rfl

@[simp]
theorem modelTwoMatrix_20 (γ : ℝ) :
    modelTwoMatrix γ 2 0 = (1 / 6 : ℂ) * (5 - Complex.exp (2 * Complex.I * (γ : ℂ))) := by rfl

@[simp]
theorem modelTwoMatrix_21 (γ : ℝ) :
    modelTwoMatrix γ 2 1 =
      (1 / 6 : ℂ) * (2 * (1 + Complex.exp (2 * Complex.I * (γ : ℂ)))) := by rfl

@[simp]
theorem modelTwoMatrix_22 (γ : ℝ) :
    modelTwoMatrix γ 2 2 = (1 / 6 : ℂ) * (-1 - Complex.exp (2 * Complex.I * (γ : ℂ))) := by rfl

@[simp]
theorem modelTwoMatrix_zero : modelTwoMatrix 0 = groverMatrix := by
  ext i j
  rw [groverMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private theorem exp_two_I_mul_norm (γ : ℝ) :
    ‖Complex.exp (2 * Complex.I * (γ : ℂ))‖ = 1 := by
  have heq : 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

/-- Unitarity of the Model II coin matrix $A^{(\gamma)}$ for all $\gamma \in \mathbb{R}$. -/
theorem modelTwoMatrix_isUnitary (γ : ℝ) :
    modelTwoMatrix γ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Unitary.mem_iff]
  have he_norm : ‖Complex.exp (2 * Complex.I * (γ : ℂ))‖ = 1 := exp_two_I_mul_norm γ
  have he_star :
      (starRingEnd ℂ) (Complex.exp (2 * Complex.I * (γ : ℂ))) *
        Complex.exp (2 * Complex.I * (γ : ℂ)) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, he_norm, one_pow,
      Complex.ofReal_one]
  have he_star' :
      Complex.exp (2 * Complex.I * (γ : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (2 * Complex.I * (γ : ℂ))) = 1 := by
    rw [mul_comm, he_star]
  have hstar_mul : star (modelTwoMatrix γ) * modelTwoMatrix γ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fin.sum_univ_three,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        modelTwoMatrix_00, modelTwoMatrix_01, modelTwoMatrix_02,
        modelTwoMatrix_10, modelTwoMatrix_11, modelTwoMatrix_12,
        modelTwoMatrix_20, modelTwoMatrix_21, modelTwoMatrix_22,
        RCLike.star_def, map_mul, map_div₀, map_one, map_ofNat, map_neg, map_sub, map_add]
    all_goals first
      | linear_combination (1 / 6 : ℂ) * he_star
      | linear_combination (2 / 3 : ℂ) * he_star
      | linear_combination -(1 / 3 : ℂ) * he_star
  have hmul_star : modelTwoMatrix γ * star (modelTwoMatrix γ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fin.sum_univ_three,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        modelTwoMatrix_00, modelTwoMatrix_01, modelTwoMatrix_02,
        modelTwoMatrix_10, modelTwoMatrix_11, modelTwoMatrix_12,
        modelTwoMatrix_20, modelTwoMatrix_21, modelTwoMatrix_22,
        RCLike.star_def, map_mul, map_div₀, map_one, map_ofNat, map_neg, map_sub, map_add]
    all_goals first
      | linear_combination (1 / 6 : ℂ) * he_star'
      | linear_combination (2 / 3 : ℂ) * he_star'
      | linear_combination -(1 / 3 : ℂ) * he_star'
  exact ⟨hstar_mul, hmul_star⟩

/-- The Model II coin matrix $A^{(\gamma)}$ packaged as an element of `Matrix.unitaryGroup`. -/
noncomputable def modelTwoUnit (γ : ℝ) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨modelTwoMatrix γ, modelTwoMatrix_isUnitary γ⟩

@[simp]
theorem modelTwoUnit_coe (γ : ℝ) : (modelTwoUnit γ).1 = modelTwoMatrix γ := by rfl

/-- The Model II inhomogeneous coin family
$\mathfrak{A}^{(\gamma)} = \{e^{i v_x} A^{(\gamma)} \mid x \in \mathbb{Z}\}$
(Section 3.2, line 471). -/
noncomputable def modelTwoCoin (θ γ : ℝ) : CoinFamily :=
  fun x ↦ phaseMulUnitary (defectFactor θ x) (defectFactor_norm θ x) (modelTwoUnit γ)

@[simp]
theorem modelTwoCoin_apply (θ γ : ℝ) (x : ℤ) :
    (modelTwoCoin θ γ x).1 = defectFactor θ x • modelTwoMatrix γ := by
  rw [modelTwoCoin, phaseMulUnitary_coe, modelTwoUnit_coe]

/-- **Remark 3.2**: at $\gamma = 0$, $A^{(0)} = G$, so the Model II coin
family $\mathfrak{A}^{(0)}$ specializes to the three-state Wójcik walk coin family
`wojcikCoin θ`. -/
@[simp]
theorem modelTwoCoin_zero_eq_wojcikCoin (θ : ℝ) :
    modelTwoCoin θ 0 = wojcikCoin θ := by
  rw [← modelOneCoin_zero_eq_wojcikCoin]
  ext x i j
  have h : (modelTwoCoin θ 0 x).1 = (modelOneCoin θ 0 x).1 := by
    rw [modelTwoCoin_apply, modelOneCoin_apply, modelTwoMatrix_zero, generalizedGroverMatrix_zero]
  exact congr_fun (congr_fun h i) j

/-- Canonical localized `ThreeStateWalk` instance for Model II initialized at `(0, 0)`. -/
noncomputable def modelTwoWalk (θ γ : ℝ) : ThreeStateWalk :=
  mkLocalizedWalk (modelTwoCoin θ γ) 0 0

theorem modelTwoCoin_eq_pointDefectCoin (θ γ : ℝ) :
    modelTwoCoin θ γ =
      pointDefectCoin (modelTwoUnit γ) (defectFactor θ 0) (defectFactor_norm θ 0) := by
  ext x i j
  have h : (modelTwoCoin θ γ x).1 =
      (pointDefectCoin (modelTwoUnit γ) (defectFactor θ 0) (defectFactor_norm θ 0) x).1 := by
    by_cases hx : x = 0
    · subst hx
      rw [pointDefectCoin_zero, modelTwoCoin_apply, phaseMulUnitary_coe, modelTwoUnit_coe]
    · rw [pointDefectCoin_of_ne_zero _ _ _ hx, modelTwoCoin_apply, defectFactor_of_ne_zero θ hx,
        one_smul, modelTwoUnit_coe]
  exact congr_fun (congr_fun h i) j

private theorem one_add_exp_two_I_mul_ne_zero {γ : ℝ} (hcos : Real.cos γ ≠ 0) :
    1 + Complex.exp (2 * Complex.I * (γ : ℂ)) ≠ 0 := by
  intro h0
  have hre := congr_arg Complex.re h0
  have heq : 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.add_re, Complex.one_re, heq, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul,
    Complex.zero_re] at hre
  have hcos_sq : Real.cos γ * Real.cos γ = 0 := by
    have : (Real.cos γ) ^ 2 = 0 := by linarith
    simpa [sq] using this
  exact hcos (mul_self_eq_zero.mp hcos_sq)

private theorem five_sub_exp_two_I_mul_ne_zero (γ : ℝ) :
    5 - Complex.exp (2 * Complex.I * (γ : ℂ)) ≠ 0 := by
  intro h0
  have heq : (5 : ℂ) = Complex.exp (2 * Complex.I * (γ : ℂ)) := sub_eq_zero.mp h0
  have hnorm : ‖(5 : ℂ)‖ = ‖Complex.exp (2 * Complex.I * (γ : ℂ))‖ := congr_arg norm heq
  rw [exp_two_I_mul_norm] at hnorm
  norm_num at hnorm

private theorem one_sub_two_exp_two_I_mul_ne_zero (γ : ℝ) :
    1 - 2 * Complex.exp (2 * Complex.I * (γ : ℂ)) ≠ 0 := by
  intro h0
  have heq : (1 : ℂ) = 2 * Complex.exp (2 * Complex.I * (γ : ℂ)) := sub_eq_zero.mp h0
  have hnorm : ‖(1 : ℂ)‖ = ‖2 * Complex.exp (2 * Complex.I * (γ : ℂ))‖ := congr_arg norm heq
  rw [norm_one, norm_mul, exp_two_I_mul_norm, mul_one] at hnorm
  norm_num at hnorm

/-- When $\cos\gamma \ne 0$, all nine entries of $A^{(\gamma)}$ are nonzero. -/
theorem modelTwo_entries_ne_zero {γ : ℝ} (hcos : Real.cos γ ≠ 0) (i j : Fin 3) :
    modelTwoMatrix γ i j ≠ 0 := by
  have h1p := one_add_exp_two_I_mul_ne_zero hcos
  have h1n : -1 - Complex.exp (2 * Complex.I * (γ : ℂ)) ≠ 0 :=
    fun h ↦ h1p (by linear_combination -h)
  have h5m := five_sub_exp_two_I_mul_ne_zero γ
  have h1m := one_sub_two_exp_two_I_mul_ne_zero γ
  fin_cases i <;> fin_cases j <;> simp [h1p, h1n, h5m, h1m]

theorem modelTwo_sym (γ : ℝ) :
    IsSymmetricCentrosymmetric (modelTwoMatrix γ) := by
  rw [isSymmetricCentrosymmetric_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem modelTwo_reducedA (γ : ℝ) :
    modelTwoMatrix γ 0 0 - modelTwoMatrix γ 0 2 = -1 := by
  simp only [modelTwoMatrix_00, modelTwoMatrix_02]
  ring

theorem modelTwo_reducedA_norm (γ : ℝ) :
    ‖modelTwoMatrix γ 0 0 - modelTwoMatrix γ 0 2‖ = 1 := by
  rw [modelTwo_reducedA, norm_neg, norm_one]

theorem modelTwo_entry11_norm_lt_one {γ : ℝ} (hcos : Real.cos γ ≠ 0) :
    ‖modelTwoMatrix γ 1 1‖ < 1 := by
  have heq : 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hnsq : Complex.normSq (modelTwoMatrix γ 1 1) =
      (1 / 9 : ℝ) * (5 - 4 * Real.cos (2 * γ)) := by
    simp only [modelTwoMatrix_11, Complex.normSq_mul, Complex.normSq_div, Complex.normSq_one,
      Complex.normSq_ofNat]
    have hsub : Complex.normSq (1 - 2 * Complex.exp (2 * Complex.I * (γ : ℂ))) =
        5 - 4 * Real.cos (2 * γ) := by
      rw [heq, Complex.exp_ofReal_mul_I, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im]
      have htrig := Real.cos_sq_add_sin_sq (2 * γ)
      linear_combination 4 * htrig
    rw [hsub]
    ring
  have hcos_pos : 0 < (Real.cos γ) ^ 2 := sq_pos_of_ne_zero hcos
  have h2g : Real.cos (2 * γ) = 2 * (Real.cos γ) ^ 2 - 1 := Real.cos_two_mul γ
  have hlt : Complex.normSq (modelTwoMatrix γ 1 1) < 1 := by
    rw [hnsq, h2g]
    linarith
  rw [Complex.normSq_eq_norm_sq] at hlt
  nlinarith [norm_nonneg (modelTwoMatrix γ 1 1)]

/-- Explicit algebraic formula for the reduced-matrix spectral parameter $e^{i\xi} = -C / a_{13}$
of $A^{(\gamma)}$ (Section 3.2, line 494). -/
theorem modelTwo_spectralParam_eq (γ : ℝ) :
    -minorC (modelTwoMatrix γ) / modelTwoMatrix γ 0 2 =
      (10 - 26 * (Real.cos (2 * γ) : ℂ) - 24 * Complex.I * (Real.sin (2 * γ) : ℂ)) /
        (26 - 10 * (Real.cos (2 * γ) : ℂ)) := by
  have h5m : 5 - Complex.exp (2 * Complex.I * (γ : ℂ)) ≠ 0 := five_sub_exp_two_I_mul_ne_zero γ
  have hden : (26 - 10 * (Real.cos (2 * γ) : ℂ)) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat,
      Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.cos_le_one (2 * γ)]
  have hfrac1 : -minorC (modelTwoMatrix γ) / modelTwoMatrix γ 0 2 =
      (1 - 5 * Complex.exp (2 * Complex.I * (γ : ℂ))) /
        (5 - Complex.exp (2 * Complex.I * (γ : ℂ))) := by
    rw [minorC_def]
    simp only [modelTwoMatrix_01, modelTwoMatrix_12, modelTwoMatrix_02, modelTwoMatrix_11]
    generalize hd : 5 - Complex.exp (2 * Complex.I * (γ : ℂ)) = d at h5m ⊢
    have hexp : Complex.exp (2 * Complex.I * (γ : ℂ)) = 5 - d := by linear_combination -hd
    rw [hexp]
    field_simp
    ring
  rw [hfrac1]
  have heq : 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [div_eq_div_iff h5m hden, heq, Complex.exp_ofReal_mul_I]
  have htrig : (Real.cos (γ * 2) : ℂ) ^ 2 + (Real.sin (γ * 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (γ * 2)
  ring_nf
  rw [Complex.I_sq]
  linear_combination 24 * htrig

theorem modelTwo_spectralParam_norm (γ : ℝ) :
    ‖-minorC (modelTwoMatrix γ) / modelTwoMatrix γ 0 2‖ = 1 := by
  have h5m : 5 - Complex.exp (2 * Complex.I * (γ : ℂ)) ≠ 0 := five_sub_exp_two_I_mul_ne_zero γ
  have hfrac1 : -minorC (modelTwoMatrix γ) / modelTwoMatrix γ 0 2 =
      (1 - 5 * Complex.exp (2 * Complex.I * (γ : ℂ))) /
        (5 - Complex.exp (2 * Complex.I * (γ : ℂ))) := by
    rw [minorC_def]
    simp only [modelTwoMatrix_01, modelTwoMatrix_12, modelTwoMatrix_02, modelTwoMatrix_11]
    generalize hd : 5 - Complex.exp (2 * Complex.I * (γ : ℂ)) = d at h5m ⊢
    have hexp : Complex.exp (2 * Complex.I * (γ : ℂ)) = 5 - d := by linear_combination -hd
    rw [hexp]
    field_simp
    ring
  rw [hfrac1]
  have heq : 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hnsq_num : Complex.normSq (1 - 5 * Complex.exp (2 * Complex.I * (γ : ℂ))) =
      26 - 10 * Real.cos (2 * γ) := by
    rw [heq, Complex.exp_ofReal_mul_I, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im]
    have htrig := Real.cos_sq_add_sin_sq (2 * γ)
    linear_combination 25 * htrig
  have hnsq_den : Complex.normSq (5 - Complex.exp (2 * Complex.I * (γ : ℂ))) =
      26 - 10 * Real.cos (2 * γ) := by
    rw [heq, Complex.exp_ofReal_mul_I, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im,
      Complex.im_ofNat, Complex.add_im, Complex.mul_im]
    have htrig := Real.cos_sq_add_sin_sq (2 * γ)
    linear_combination htrig
  have hnsq_div : Complex.normSq
      ((1 - 5 * Complex.exp (2 * Complex.I * (γ : ℂ))) /
        (5 - Complex.exp (2 * Complex.I * (γ : ℂ)))) = 1 := by
    rw [Complex.normSq_div, hnsq_num, hnsq_den, div_self (by linarith [Real.cos_le_one (2 * γ)])]
  rw [Complex.normSq_eq_norm_sq] at hnsq_div
  nlinarith [norm_nonneg ((1 - 5 * Complex.exp (2 * Complex.I * (γ : ℂ))) /
    (5 - Complex.exp (2 * Complex.I * (γ : ℂ))))]

theorem modelTwo_k_normSq {γ : ℝ} (hcos : Real.cos γ ≠ 0) :
    Complex.normSq (modelTwoMatrix γ 0 2 / modelTwoMatrix γ 0 1) =
      1 + (9 / 4 : ℝ) * (Real.tan γ) ^ 2 := by
  have hc : (Real.cos γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have h1p : 1 + Complex.exp (2 * Complex.I * (γ : ℂ)) ≠ 0 := one_add_exp_two_I_mul_ne_zero hcos
  have heq : 2 * Complex.I * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hk : modelTwoMatrix γ 0 2 / modelTwoMatrix γ 0 1 =
      1 - (3 / 2 : ℂ) * (Real.tan γ : ℂ) * Complex.I := by
    simp only [modelTwoMatrix_02, modelTwoMatrix_01, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    have hden1 : (1 / 6 : ℂ) * (2 * (1 + Complex.exp (2 * Complex.I * (γ : ℂ)))) ≠ 0 := by
      simp [h1p]
    rw [div_eq_iff hden1]
    generalize hc_var : (Real.cos γ : ℂ) = c at hc ⊢
    have hexp_eq : Complex.exp (2 * Complex.I * (γ : ℂ)) =
        (2 * c ^ 2 - 1) + 2 * (Real.sin γ : ℂ) * c * Complex.I := by
      rw [heq, Complex.exp_ofReal_mul_I]
      have hcos2 : (Real.cos (2 * γ) : ℂ) = 2 * c ^ 2 - 1 := by
        rw [← hc_var]
        exact_mod_cast Real.cos_two_mul γ
      have hsin2 : (Real.sin (2 * γ) : ℂ) = 2 * (Real.sin γ : ℂ) * c := by
        rw [← hc_var]
        exact_mod_cast Real.sin_two_mul γ
      rw [hcos2, hsin2]
    have htrig : c ^ 2 + (Real.sin γ : ℂ) ^ 2 = 1 := by
      rw [← hc_var]
      exact_mod_cast Real.cos_sq_add_sin_sq γ
    rw [hexp_eq]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    linear_combination -6 * c * htrig
  rw [hk, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.div_ofNat, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

/-- Repaired stationary measure of Section 3.2 Theorem for the
space-inhomogeneous walk $\mathcal{U}_{\mathfrak{A}^{(\gamma)}}$. -/
noncomputable def modelTwoStationaryDensity (θ γ : ℝ) (φ₁ φ₃ : ℂ) : ℤ → ℝ :=
  let A := modelTwoMatrix γ
  let η := defectFactor θ 0
  let lam₀ := -minorC A / A 0 2
  let β := (A 0 0 - A 0 2) / lam₀
  let denom := lam₀ - η * A 1 1
  let y₀ := η * A 1 0 / denom * (φ₁ + φ₃)
  let u₁ := η * β * φ₁ + η * (1 - η) * A 0 2 / denom * (φ₁ + φ₃)
  let w₁ := β⁻¹ * φ₃
  let uₘ₁ := β⁻¹ * φ₁
  let wₘ₁ := η * β * φ₃ + η * (1 - η) * A 0 2 / denom * (φ₁ + φ₃)
  let c₁ := 2 + (9 / 4 : ℝ) * (Real.tan γ) ^ 2
  let c₂ := 2 + (9 / 2 : ℝ) * (Real.tan γ) ^ 2
  fun x ↦
    if x = 0 then
      ‖φ₁‖ ^ 2 + ‖y₀‖ ^ 2 + ‖φ₃‖ ^ 2
    else if 1 ≤ x then
      c₁ * (‖u₁‖ ^ 2 + ‖w₁‖ ^ 2) + c₂ * (β ^ (2 * (x - 1)) * u₁ * star w₁).re
    else
      c₁ * (‖uₘ₁‖ ^ 2 + ‖wₘ₁‖ ^ 2) + c₂ * (β ^ (2 * (x + 1)) * uₘ₁ * star wₘ₁).re

@[simp]
theorem modelTwoStationaryDensity_zero (θ γ : ℝ) (φ₁ φ₃ : ℂ) :
    modelTwoStationaryDensity θ γ φ₁ φ₃ 0 =
      let A := modelTwoMatrix γ
      let η := defectFactor θ 0
      let lam₀ := -minorC A / A 0 2
      ‖φ₁‖ ^ 2 + ‖η * A 1 0 / (lam₀ - η * A 1 1) * (φ₁ + φ₃)‖ ^ 2 + ‖φ₃‖ ^ 2 := by
  simp [modelTwoStationaryDensity]

theorem modelTwoStationaryDensity_of_one_le (θ γ : ℝ) (φ₁ φ₃ : ℂ) {x : ℤ} (hx : 1 ≤ x) :
    modelTwoStationaryDensity θ γ φ₁ φ₃ x =
      let A := modelTwoMatrix γ
      let η := defectFactor θ 0
      let lam₀ := -minorC A / A 0 2
      let β := (A 0 0 - A 0 2) / lam₀
      let denom := lam₀ - η * A 1 1
      let u₁ := η * β * φ₁ + η * (1 - η) * A 0 2 / denom * (φ₁ + φ₃)
      let w₁ := β⁻¹ * φ₃
      (2 + (9 / 4 : ℝ) * (Real.tan γ) ^ 2) * (‖u₁‖ ^ 2 + ‖w₁‖ ^ 2) +
        (2 + (9 / 2 : ℝ) * (Real.tan γ) ^ 2) * (β ^ (2 * (x - 1)) * u₁ * star w₁).re := by
  have hx0 : x ≠ 0 := by omega
  simp [modelTwoStationaryDensity, hx0, hx]

theorem modelTwoStationaryDensity_of_le_neg_one (θ γ : ℝ) (φ₁ φ₃ : ℂ) {x : ℤ} (hx : x ≤ -1) :
    modelTwoStationaryDensity θ γ φ₁ φ₃ x =
      let A := modelTwoMatrix γ
      let η := defectFactor θ 0
      let lam₀ := -minorC A / A 0 2
      let β := (A 0 0 - A 0 2) / lam₀
      let denom := lam₀ - η * A 1 1
      let uₘ₁ := β⁻¹ * φ₁
      let wₘ₁ := η * β * φ₃ + η * (1 - η) * A 0 2 / denom * (φ₁ + φ₃)
      (2 + (9 / 4 : ℝ) * (Real.tan γ) ^ 2) * (‖uₘ₁‖ ^ 2 + ‖wₘ₁‖ ^ 2) +
        (2 + (9 / 2 : ℝ) * (Real.tan γ) ^ 2) * (β ^ (2 * (x + 1)) * uₘ₁ * star wₘ₁).re := by
  have hx0 : x ≠ 0 := by omega
  have hxn : ¬(1 ≤ x) := by omega
  simp [modelTwoStationaryDensity, hx0, hxn]

/-- **Section 3.2 Theorem (repaired)**: for any $\theta \in \mathbb{R}$, any
$\gamma \in \mathbb{R}$ with $\cos\gamma \ne 0$, and $\varphi_1, \varphi_3 \in \mathbb{C}$ with
$|\varphi_1| + |\varphi_3| > 0$, `modelTwoStationaryDensity θ γ φ₁ φ₃` is a nontrivial stationary
density of $\mathcal{U}_{\mathfrak{A}^{(\gamma)}}$ associated with the reduced-matrix eigenvalue
$e^{i\xi} = -C / a_{13}$. -/
theorem thr_3_3 (θ : ℝ) {γ : ℝ} (hcos : Real.cos γ ≠ 0) {φ₁ φ₃ : ℂ} (hφ : 0 < ‖φ₁‖ + ‖φ₃‖) :
    modelTwoStationaryDensity θ γ φ₁ φ₃ ∈ StationaryDensities (modelTwoCoin θ γ) ∧
      0 < modelTwoStationaryDensity θ γ φ₁ φ₃ 0 := by
  have hsd := single_defect_stationaryDensity (modelTwoUnit γ)
    (modelTwo_entries_ne_zero hcos) (modelTwo_sym γ)
    (modelTwo_entry11_norm_lt_one hcos) (modelTwo_spectralParam_norm γ)
    (modelTwo_reducedA_norm γ) (defectFactor θ 0) (defectFactor_norm θ 0) φ₁ φ₃
  rw [modelTwoUnit_coe] at hsd
  have hk := modelTwo_k_normSq hcos
  have hc₁ : 1 + Complex.normSq (modelTwoMatrix γ 0 2 / modelTwoMatrix γ 0 1) =
      2 + (9 / 4 : ℝ) * (Real.tan γ) ^ 2 := by
    rw [hk]; ring
  have hc₂ : 2 * Complex.normSq (modelTwoMatrix γ 0 2 / modelTwoMatrix γ 0 1) =
      2 + (9 / 2 : ℝ) * (Real.tan γ) ^ 2 := by
    rw [hk]; ring
  rw [modelTwoCoin_eq_pointDefectCoin]
  refine ⟨?_, ?_⟩
  · convert hsd using 1
    ext x
    dsimp only [modelTwoStationaryDensity]
    split_ifs with hx0 hx1
    · rfl
    · rw [hc₁, hc₂]
    · rw [hc₁, hc₂]
  · rw [modelTwoStationaryDensity_zero]
    have hpos : 0 < ‖φ₁‖ ^ 2 + ‖φ₃‖ ^ 2 := by
      rcases lt_or_ge 0 ‖φ₁‖ with h1 | h1
      · linarith [sq_pos_of_pos h1, sq_nonneg ‖φ₃‖]
      · have h3 : 0 < ‖φ₃‖ := by linarith
        linarith [sq_pos_of_pos h3, sq_nonneg ‖φ₁‖]
    dsimp only
    linarith [sq_nonneg ‖defectFactor θ 0 * modelTwoMatrix γ 1 0 /
      (-minorC (modelTwoMatrix γ) / modelTwoMatrix γ 0 2 -
        defectFactor θ 0 * modelTwoMatrix γ 1 1) * (φ₁ + φ₃)‖]

/-- Measure-level formulation of repaired Section 3.2 Theorem in
`StationaryMeasures`. -/
theorem thr_3_3_measure (θ : ℝ) {γ : ℝ} (hcos : Real.cos γ ≠ 0) {φ₁ φ₃ : ℂ}
    (hφ : 0 < ‖φ₁‖ + ‖φ₃‖) :
    (MeasureTheory.Measure.sum fun x : ℤ ↦
      ENNReal.ofReal (modelTwoStationaryDensity θ γ φ₁ φ₃ x) • MeasureTheory.Measure.dirac x) ∈
      StationaryMeasures (modelTwoCoin θ γ) := by
  obtain ⟨hstat, _⟩ := thr_3_3 θ hcos hφ
  obtain ⟨Ψ, hΨ, _⟩ := (mem_stationaryDensities_iff _ _).mp hstat
  have hnonneg : ∀ x : ℤ, 0 ≤ modelTwoStationaryDensity θ γ φ₁ φ₃ x := by
    intro x
    rw [← hΨ]
    exact positionDensity_nonneg Ψ x
  exact (stationaryMeasures_iff _ hnonneg).mp hstat

/-- In the defect-free limit $\theta = 0$ ($\eta = 1$), `modelTwoStationaryDensity 0 γ φ₁ φ₃`
simplifies uniformly on all of $\mathbb{Z}$ to the homogeneous formula corresponding to `(3.5)`. -/
theorem thr_3_3_homogeneous_limit {γ : ℝ} (hcos : Real.cos γ ≠ 0) (φ₁ φ₃ : ℂ) (x : ℤ) :
    let A := modelTwoMatrix γ
    let β := (A 0 0 - A 0 2) / (-minorC A / A 0 2)
    modelTwoStationaryDensity 0 γ φ₁ φ₃ x =
      (2 + (9 / 4 : ℝ) * (Real.tan γ) ^ 2) * (‖φ₁‖ ^ 2 + ‖φ₃‖ ^ 2) +
        (2 + (9 / 2 : ℝ) * (Real.tan γ) ^ 2) * (β ^ (2 * x) * φ₁ * star φ₃).re := by
  dsimp only
  set A := modelTwoMatrix γ
  set lam₀ : ℂ := -minorC A / A 0 2
  set β : ℂ := (A 0 0 - A 0 2) / lam₀
  have hlam_norm : ‖lam₀‖ = 1 := modelTwo_spectralParam_norm γ
  have hã_norm : ‖A 0 0 - A 0 2‖ = 1 := modelTwo_reducedA_norm γ
  have hβ_norm : ‖β‖ = 1 := by rw [norm_div, hã_norm, hlam_norm, div_one]
  have hβ0 : β ≠ 0 := by intro h0; rw [h0, norm_zero] at hβ_norm; norm_num at hβ_norm
  have hβ_star : star β = β⁻¹ := by
    have hmul : β * star β = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ_norm, one_pow,
        Complex.ofReal_one]
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [modelTwoStationaryDensity_of_le_neg_one 0 γ φ₁ φ₃ (by omega)]
    dsimp only [A, lam₀, β]
    simp only [defectFactor_zero_param, sub_self, mul_zero, zero_mul, zero_div, add_zero, one_mul]
    have hn1 : ‖β⁻¹ * φ₁‖ ^ 2 = ‖φ₁‖ ^ 2 := by rw [norm_mul, norm_inv, hβ_norm, inv_one, one_mul]
    have hn2 : ‖β * φ₃‖ ^ 2 = ‖φ₃‖ ^ 2 := by rw [norm_mul, hβ_norm, one_mul]
    have hcr : β ^ (2 * (x + 1)) * (β⁻¹ * φ₁) * star (β * φ₃) = β ^ (2 * x) * φ₁ * star φ₃ := by
      rw [star_mul, hβ_star]
      have hexp : β ^ (2 * (x + 1)) * β⁻¹ * β⁻¹ = β ^ (2 * x) := by
        have h1 : 2 * (x + 1) = 2 * x + 1 + 1 := by ring
        rw [h1, zpow_add_one₀ hβ0, mul_inv_cancel_right₀ hβ0, zpow_add_one₀ hβ0,
          mul_inv_cancel_right₀ hβ0]
      calc β ^ (2 * (x + 1)) * (β⁻¹ * φ₁) * (star φ₃ * β⁻¹)
        _ = (β ^ (2 * (x + 1)) * β⁻¹ * β⁻¹) * φ₁ * star φ₃ := by ring
        _ = β ^ (2 * x) * φ₁ * star φ₃ := by rw [hexp]
    rw [hn1, hn2, hcr]
  · rw [modelTwoStationaryDensity_zero]
    dsimp only [A, lam₀, β]
    simp only [defectFactor_zero_param, one_mul, mul_zero, zpow_zero]
    have h01 : A 0 1 ≠ 0 := modelTwo_entries_ne_zero hcos 0 1
    have h02 : A 0 2 ≠ 0 := modelTwo_entries_ne_zero hcos 0 2
    have hsym : A 0 0 = A 2 2 ∧ A 0 1 = A 1 0 ∧ A 1 0 = A 1 2 ∧ A 1 2 = A 2 1 ∧ A 0 2 = A 2 0 :=
      (isSymmetricCentrosymmetric_iff A).mp (modelTwo_sym γ)
    have hy0 : A 1 0 / (lam₀ - A 1 1) = -(A 0 2 / A 0 1) := by
      have hlam_sub : lam₀ - A 1 1 = -(A 0 1 ^ 2) / A 0 2 := by
        dsimp [lam₀]
        rw [minorC_def, ← hsym.2.2.1, ← hsym.2.1]
        field_simp
        ring
      rw [hlam_sub, ← hsym.2.1]
      field_simp
    have hk := modelTwo_k_normSq hcos
    have hnorm_mk : ‖φ₁‖ ^ 2 + ‖-(A 0 2 / A 0 1) * (φ₁ + φ₃)‖ ^ 2 + ‖φ₃‖ ^ 2 =
        ‖mkState φ₁ (-(A 0 2 / A 0 1) * (φ₁ + φ₃)) φ₃‖ ^ 2 := (mkState_norm_sq _ _ _).symm
    rw [hy0, hnorm_mk, norm_sq_ansatz, hk]
    ring
  · rw [modelTwoStationaryDensity_of_one_le 0 γ φ₁ φ₃ (by omega)]
    dsimp only [A, lam₀, β]
    simp only [defectFactor_zero_param, sub_self, mul_zero, zero_mul, zero_div, add_zero, one_mul]
    have hn1 : ‖β * φ₁‖ ^ 2 = ‖φ₁‖ ^ 2 := by rw [norm_mul, hβ_norm, one_mul]
    have hn2 : ‖β⁻¹ * φ₃‖ ^ 2 = ‖φ₃‖ ^ 2 := by rw [norm_mul, norm_inv, hβ_norm, inv_one, one_mul]
    have hcr : β ^ (2 * (x - 1)) * (β * φ₁) * star (β⁻¹ * φ₃) = β ^ (2 * x) * φ₁ * star φ₃ := by
      rw [star_mul, star_inv₀, hβ_star, inv_inv]
      have hexp : β ^ (2 * (x - 1)) * β * β = β ^ (2 * x) := by
        have h1 : 2 * x = 2 * (x - 1) + 1 + 1 := by ring
        rw [h1, zpow_add_one₀ hβ0, zpow_add_one₀ hβ0]
      calc β ^ (2 * (x - 1)) * (β * φ₁) * (star φ₃ * β)
        _ = (β ^ (2 * (x - 1)) * β * β) * φ₁ * star φ₃ := by ring
        _ = β ^ (2 * x) * φ₁ * star φ₃ := by rw [hexp]
    rw [hn1, hn2, hcr]

end Papers.arxiv_2310_08898
