module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Spectral Resolvent Decomposition and Exact Fourier Integrals

Formalization of the first half of Section 2.1 of Yan V. Fyodorov (`arXiv:2308.05682v1`):
spectral decomposition of the two-resolvent trace correlator (both for diagonal matrices and for
general conjugate-pair diagonalizable matrices $\mathbf{K}_+ = P D P^{-1}$,
$\mathbf{K}_- = \mathbf{K}_+^{\dagger}$) into diagonal and off-diagonal contributions,
partial-fractions expansion, and exact Fourier transforms of Lorentzian and Cauchy kernels.

## Main declarations

- `resolventTraceProduct_diagonal_eq`, `resolventTraceProduct_conj_diagonal_eq`: spectral
  decomposition of `resolventTraceProduct` for diagonal and similarity-diagonalizable reaction
  matrices $\mathbf{K}_+ = P\,\mathrm{diag}(u_c - i v_c)\,P^{-1}$ and
  $\mathbf{K}_- = \mathbf{K}_+^{\dagger}$ into `spectralDiagSum` and `spectralOffDiagSum`.
- `spectralOffDiagSum_eq_partial_fractions`: partial fractions decomposition of the off-diagonal
  spectral sum.
- `fourierIntegral_lorentzian`: exact Fourier transform of a shifted Lorentzian kernel.
- `fourierIntegral_cauchy_lower`, `fourierIntegral_cauchy_upper`: symmetric improper Fourier
  integrals of lower- and upper-half-plane Cauchy kernels.
- `fourierIntegral_spectralDiagSum`, `fourierIntegral_spectralOffDiagSum`: exact Fourier
  transforms of the diagonal and off-diagonal spectral sums.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`), Section 2.1:
  Eqs. `\ref{corr1}`, `\ref{corr2diag}`, `\ref{corr2off}`, `\ref{corr3diag}`, and
  `\ref{corr3off}`.

## Formalization notes

- None.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Matrix NNReal

/-! ### 1. Spectral decomposition and partial fractions -/

private lemma re_add_im_mul_I_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at him
  exact hy him

private lemma re_add_I_mul_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    (x : ℂ) + Complex.I * (y : ℂ) ≠ 0 := by
  rw [mul_comm Complex.I]; exact re_add_im_mul_I_ne_zero hy

private lemma re_sub_I_mul_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    (x : ℂ) - Complex.I * (y : ℂ) ≠ 0 := by
  rw [sub_eq_add_neg, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg]
  exact re_add_im_mul_I_ne_zero (neg_ne_zero.mpr hy)

private lemma lower_resolvent_entry_ne_zero {p q u v : ℝ} (hq : 0 < q) (hv : 0 ≤ v) :
    ((p : ℂ) + (q : ℂ) * Complex.I) - ((u : ℂ) - (v : ℂ) * Complex.I) ≠ 0 := by
  have heq : ((p : ℂ) + (q : ℂ) * Complex.I) - ((u : ℂ) - (v : ℂ) * Complex.I) =
      ((p - u : ℝ) : ℂ) + ((q + v : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq]; exact re_add_im_mul_I_ne_zero (by linarith)

private lemma upper_resolvent_entry_ne_zero {p q u v : ℝ} (hq : 0 < q) (hv : 0 ≤ v) :
    ((p : ℂ) - (q : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I) ≠ 0 := by
  have heq : ((p : ℂ) - (q : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((p - u : ℝ) : ℂ) + ((-(q + v) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq]; exact re_add_im_mul_I_ne_zero (by linarith)

private lemma diag_entry_prod_eq_lorentzian (p q u v : ℝ) :
    (((p : ℂ) + (q : ℂ) * Complex.I) - ((u : ℂ) - (v : ℂ) * Complex.I)) *
        (((p : ℂ) - (q : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I)) =
      (((p - u) ^ 2 + (q + v) ^ 2 : ℝ) : ℂ) := by
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma diagonal_inv_of_ne_zero {M : ℕ} (d : Fin M → ℂ) (hd : ∀ c : Fin M, d c ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun c ↦ (d c)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext c; exact mul_inv_cancel₀ (hd c)

/-- Spectral decomposition of the two-resolvent trace correlator for diagonal reaction
matrices $\mathbf{K}_+ = \mathrm{diag}(u_c - i v_c)$ and $\mathbf{K}_- = \mathrm{diag}(u_c + i v_c)$
with $q > 0$ and $v_c \ge 0$ into diagonal and off-diagonal sums. -/
theorem resolventTraceProduct_diagonal_eq {M : ℕ} (u v : Fin M → ℝ) {p q : ℝ}
    (hq : 0 < q) (hv : ∀ c : Fin M, 0 ≤ v c) :
    resolventTraceProduct
        (Matrix.diagonal (fun c ↦ (u c : ℂ) - (v c : ℂ) * Complex.I))
        (Matrix.diagonal (fun c ↦ (u c : ℂ) + (v c : ℂ) * Complex.I)) p q =
      (spectralDiagSum u v p q : ℂ) + spectralOffDiagSum u v p q := by
  rw [resolventTraceProduct_def, spectralDiagSum_def, spectralOffDiagSum_def]
  have hsmul1 :
      ((p : ℂ) + (q : ℂ) * Complex.I) • (1 : Matrix (Fin M) (Fin M) ℂ) -
        Matrix.diagonal (fun c ↦ (u c : ℂ) - (v c : ℂ) * Complex.I) =
      Matrix.diagonal (fun c ↦
        ((p : ℂ) + (q : ℂ) * Complex.I) - ((u c : ℂ) - (v c : ℂ) * Complex.I)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hsmul2 :
      ((p : ℂ) - (q : ℂ) * Complex.I) • (1 : Matrix (Fin M) (Fin M) ℂ) -
        Matrix.diagonal (fun c ↦ (u c : ℂ) + (v c : ℂ) * Complex.I) =
      Matrix.diagonal (fun c ↦
        ((p : ℂ) - (q : ℂ) * Complex.I) - ((u c : ℂ) + (v c : ℂ) * Complex.I)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hinv1 := diagonal_inv_of_ne_zero
    (fun c ↦ ((p : ℂ) + (q : ℂ) * Complex.I) - ((u c : ℂ) - (v c : ℂ) * Complex.I))
    (fun c ↦ lower_resolvent_entry_ne_zero hq (hv c))
  have hinv2 := diagonal_inv_of_ne_zero
    (fun c ↦ ((p : ℂ) - (q : ℂ) * Complex.I) - ((u c : ℂ) + (v c : ℂ) * Complex.I))
    (fun c ↦ upper_resolvent_entry_ne_zero hq (hv c))
  rw [hsmul1, hsmul2, hinv1, hinv2, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Fintype.sum_mul_sum]
  have hsplit :
      (∑ c : Fin M, ∑ c' : Fin M,
        (((p : ℂ) + (q : ℂ) * Complex.I) - ((u c : ℂ) - (v c : ℂ) * Complex.I))⁻¹ *
        (((p : ℂ) - (q : ℂ) * Complex.I) - ((u c' : ℂ) + (v c' : ℂ) * Complex.I))⁻¹) =
      (∑ c : Fin M,
        (((p : ℂ) + (q : ℂ) * Complex.I) - ((u c : ℂ) - (v c : ℂ) * Complex.I))⁻¹ *
        (((p : ℂ) - (q : ℂ) * Complex.I) - ((u c : ℂ) + (v c : ℂ) * Complex.I))⁻¹) +
      (∑ c : Fin M, ∑ c' ∈ Finset.univ.erase c,
        (((p : ℂ) + (q : ℂ) * Complex.I) - ((u c : ℂ) - (v c : ℂ) * Complex.I))⁻¹ *
        (((p : ℂ) - (q : ℂ) * Complex.I) - ((u c' : ℂ) + (v c' : ℂ) * Complex.I))⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ c)).symm
  rw [hsplit]
  congr 1
  · push_cast
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_inv, one_div, diag_entry_prod_eq_lorentzian]; push_cast; rfl
  · refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [← mul_inv, one_div]

private lemma trace_conj_inv_eq {M : ℕ} (P A : Matrix (Fin M) (Fin M) ℂ)
    (hP : IsUnit P) (hA : IsUnit A) :
    Matrix.trace (P * A * P⁻¹)⁻¹ = Matrix.trace A⁻¹ := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hinv : (P * A * P⁻¹)⁻¹ = P * A⁻¹ * P⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (P * A * P⁻¹) * (P * A⁻¹ * P⁻¹)
        = P * (A * ((P⁻¹ * P) * (A⁻¹ * P⁻¹))) := by simp only [Matrix.mul_assoc]
      _ = P * (A * (A⁻¹ * P⁻¹)) := by
        rw [Matrix.nonsing_inv_mul P hP_det, Matrix.one_mul]
      _ = P * ((A * A⁻¹) * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = P * (1 * P⁻¹) := by rw [Matrix.mul_nonsing_inv A hA_det]
      _ = P * P⁻¹ := by rw [Matrix.one_mul]
      _ = 1 := Matrix.mul_nonsing_inv P hP_det
  rw [hinv, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P hP_det, Matrix.one_mul]

/-- Spectral decomposition of `resolventTraceProduct` for arbitrary similarity-diagonalizable
reaction matrices $\mathbf{K}_+ = P\,\mathrm{diag}(u_c - i v_c)\,P^{-1}$ and
$\mathbf{K}_- = \mathbf{K}_+^{\dagger}$ with $q > 0$ and $v_c \ge 0$. -/
theorem resolventTraceProduct_conj_diagonal_eq {M : ℕ} (P : Matrix (Fin M) (Fin M) ℂ)
    (hP : IsUnit P) (u v : Fin M → ℝ) {p q : ℝ} (hq : 0 < q) (hv : ∀ c : Fin M, 0 ≤ v c) :
    let D := Matrix.diagonal (fun c ↦ (u c : ℂ) - (v c : ℂ) * Complex.I)
    let KPlus := P * D * P⁻¹
    resolventTraceProduct KPlus KPlusᴴ p q =
      (spectralDiagSum u v p q : ℂ) + spectralOffDiagSum u v p q := by
  dsimp only
  set D : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun c ↦ (u c : ℂ) - (v c : ℂ) * Complex.I)
  set D' : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal (fun c ↦ (u c : ℂ) + (v c : ℂ) * Complex.I)
  have hD_conj : Dᴴ = D' := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, D']
    · simp [D, D', hij, Ne.symm hij]
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPherm : IsUnit Pᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact hP_det.star
  have hPherm_det : IsUnit Pᴴ.det := (Matrix.isUnit_iff_isUnit_det Pᴴ).mp hPherm
  have hQ_unit : IsUnit (Pᴴ)⁻¹ := by
    refine ⟨⟨(Pᴴ)⁻¹, Pᴴ, Matrix.nonsing_inv_mul Pᴴ hPherm_det,
      Matrix.mul_nonsing_inv Pᴴ hPherm_det⟩, rfl⟩
  have hQ_inv : (Pᴴ)⁻¹⁻¹ = Pᴴ :=
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul Pᴴ hPherm_det)
  have hK_conj : (P * D * P⁻¹)ᴴ = (Pᴴ)⁻¹ * D' * (Pᴴ)⁻¹⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, hD_conj, hQ_inv, Matrix.mul_assoc]
  set z₁ : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  set z₂ : ℂ := (p : ℂ) - (q : ℂ) * Complex.I
  set A₁ : Matrix (Fin M) (Fin M) ℂ := z₁ • (1 : Matrix (Fin M) (Fin M) ℂ) - D
  set A₂ : Matrix (Fin M) (Fin M) ℂ := z₂ • (1 : Matrix (Fin M) (Fin M) ℂ) - D'
  have hA₁_diag : A₁ = Matrix.diagonal (fun c ↦ z₁ - ((u c : ℂ) - (v c : ℂ) * Complex.I)) := by
    ext i j; by_cases hij : i = j <;> simp [A₁, D, hij]
  have hA₂_diag : A₂ = Matrix.diagonal (fun c ↦ z₂ - ((u c : ℂ) + (v c : ℂ) * Complex.I)) := by
    ext i j; by_cases hij : i = j <;> simp [A₂, D', hij]
  have hA₁_unit : IsUnit A₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, hA₁_diag, Matrix.det_diagonal]
    exact Ne.isUnit
      (Finset.prod_ne_zero_iff.mpr fun c _ ↦ lower_resolvent_entry_ne_zero hq (hv c))
  have hA₂_unit : IsUnit A₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, hA₂_diag, Matrix.det_diagonal]
    exact Ne.isUnit
      (Finset.prod_ne_zero_iff.mpr fun c _ ↦ upper_resolvent_entry_ne_zero hq (hv c))
  have hconj1 : z₁ • (1 : Matrix (Fin M) (Fin M) ℂ) - P * D * P⁻¹ = P * A₁ * P⁻¹ := by
    dsimp [A₁]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv P hP_det]
  have hconj2 : z₂ • (1 : Matrix (Fin M) (Fin M) ℂ) - (P * D * P⁻¹)ᴴ =
      (Pᴴ)⁻¹ * A₂ * (Pᴴ)⁻¹⁻¹ := by
    rw [hK_conj]
    dsimp [A₂]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hQ_inv, Matrix.nonsing_inv_mul Pᴴ hPherm_det]
  rw [resolventTraceProduct_def, hconj1, hconj2, trace_conj_inv_eq P A₁ hP hA₁_unit,
    trace_conj_inv_eq (Pᴴ)⁻¹ A₂ hQ_unit hA₂_unit]
  have hres := resolventTraceProduct_diagonal_eq u v (p := p) hq hv
  rw [resolventTraceProduct_def] at hres
  simpa [z₁, z₂, A₁, A₂, D, D'] using hres

/-- Partial fractions decomposition of the off-diagonal spectral sum over distinct channel
indices $c \ne c'$. -/
theorem spectralOffDiagSum_eq_partial_fractions {M : ℕ} (u v : Fin M → ℝ) {p q : ℝ}
    (hq : 0 < q) (hv : ∀ c : Fin M, 0 ≤ v c) :
    spectralOffDiagSum u v p q =
      ∑ c : Fin M, ∑ c' ∈ Finset.univ.erase c,
        (1 / (((u c - u c' : ℝ) : ℂ) -
          Complex.I * ((2 * q + v c + v c' : ℝ) : ℂ))) *
          (1 / (((p - u c : ℝ) : ℂ) + Complex.I * ((q + v c : ℝ) : ℂ)) -
           1 / (((p - u c' : ℝ) : ℂ) - Complex.I * ((q + v c' : ℝ) : ℂ))) := by
  rw [spectralOffDiagSum_def]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  set A : ℂ := ((p - u c : ℝ) : ℂ) + Complex.I * ((q + v c : ℝ) : ℂ)
  set B : ℂ := ((p - u c' : ℝ) : ℂ) - Complex.I * ((q + v c' : ℝ) : ℂ)
  set D : ℂ := ((u c - u c' : ℝ) : ℂ) - Complex.I * ((2 * q + v c + v c' : ℝ) : ℂ)
  have hA : A ≠ 0 := re_add_I_mul_ne_zero (by linarith [hv c])
  have hB : B ≠ 0 := re_sub_I_mul_ne_zero (by linarith [hv c'])
  have hD : D ≠ 0 := re_sub_I_mul_ne_zero (by linarith [hv c, hv c'])
  have hBA : B - A = D := by simp only [A, B, D]; push_cast; ring
  have hLHS1 : (((p : ℂ) + (q : ℂ) * Complex.I) - ((u c : ℂ) - (v c : ℂ) * Complex.I)) = A := by
    simp only [A]; push_cast; ring
  have hLHS2 : (((p : ℂ) - (q : ℂ) * Complex.I) - ((u c' : ℂ) + (v c' : ℂ) * Complex.I)) = B := by
    simp only [B]; push_cast; ring
  rw [hLHS1, hLHS2, ← hBA]
  field_simp [hA, hB, hD, hBA ▸ hD]

/-! ### 2. Exact Fourier integrals over `p` -/

private lemma integrable_shifted_lorentzian {a : ℝ} (ha : 0 < a) (u : ℝ) :
    MeasureTheory.Integrable (fun p : ℝ ↦ ((p - u) ^ 2 + a ^ 2)⁻¹) := by
  have h0 : MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ 2 + a ^ 2)⁻¹) := by
    refine ((integrable_inv_one_add_mul_sq (b := a⁻¹) (inv_ne_zero ha.ne')).const_mul
      (a ^ 2)⁻¹).congr (.of_forall fun x ↦ ?_)
    dsimp only; field_simp [ha.ne']; ring
  simpa [sub_eq_add_neg] using h0.comp_sub_right u

private lemma integrable_exp_mul_I_div_shifted_lorentzian {a : ℝ} (ha : 0 < a) (u k : ℝ) :
    MeasureTheory.Integrable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) / ((((p - u) ^ 2 + a ^ 2 : ℝ) : ℂ))) := by
  have hden : ∀ p : ℝ, (((p - u) ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := fun _ ↦
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) / ((((p - u) ^ 2 + a ^ 2 : ℝ) : ℂ)))
      MeasureTheory.volume :=
    (by fun_prop (disch := exact hden) : Continuous fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
        ((((p - u) ^ 2 + a ^ 2 : ℝ) : ℂ))).aestronglyMeasurable
  refine (integrable_shifted_lorentzian ha u).mono' hmeas (.of_forall fun p ↦ ?_)
  rw [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  simp [one_div]

/-- Exact Fourier transform of a shifted Lorentzian kernel $(2\pi)^{-1} \int_{-\infty}^{\infty}
e^{i p k} / ((p - u)^2 + a^2) \, dp = e^{i k u - |k| a} / (2 a)$ for $a > 0$. -/
theorem fourierIntegral_lorentzian {a : ℝ} (ha : 0 < a) (u k : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
          ((((p - u) ^ 2 + a ^ 2 : ℝ) : ℂ)) =
      Complex.exp (((k * u : ℝ) : ℂ) * Complex.I - ((|k| * a : ℝ) : ℂ)) / ((2 * a : ℝ) : ℂ) := by
  have hshift :
      (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
        ((((p - u) ^ 2 + a ^ 2 : ℝ) : ℂ))) =
      Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) *
        ∫ x : ℝ, Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) /
          (((x ^ 2 + a ^ 2 : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_add_right_eq_self _ u, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, ← mul_div_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hshift]
  let γ : ℝ≥0 := ⟨a, ha.le⟩
  have hγ : γ ≠ 0 := NNReal.coe_ne_zero.mp ha.ne'
  have hcauchy := TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ k
  have hrel :
      (∫ x : ℝ, Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) /
        (((x ^ 2 + a ^ 2 : ℝ) : ℂ))) =
      ((Real.pi / a : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) *
          (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ProbabilityTheory.cauchyPDFReal_def]
    have hx : x ^ 2 + a ^ 2 ≠ 0 := by positivity
    have hdiv : (1 : ℝ) + (x / a) ^ 2 ≠ 0 := by positivity
    have hgam : (γ : ℝ) = a := rfl
    rw [hgam]; push_cast
    field_simp [ha.ne', Real.pi_ne_zero, hx, hdiv]; ring
  rw [hrel, hcauchy]
  have hgam : (γ : ℝ) = a := rfl
  rw [hgam, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℝ) : ℂ) (Complex.exp _), mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hconst : (1 / (2 * Real.pi)) * ((Real.pi / a) * Real.exp (-(a * |k|))) =
      Real.exp (-(|k| * a)) / (2 * a) := by
    rw [mul_comm a (|k|)]; field_simp [Real.pi_ne_zero, ha.ne']
  rw [hconst, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg, mul_div_assoc',
    ← Complex.exp_add, ← sub_eq_add_neg]

/-- Exact Fourier transform of the diagonal spectral contribution for $q > 0$ and
$v_c \ge 0$. -/
theorem fourierIntegral_spectralDiagSum {M : ℕ} (u v : Fin M → ℝ) (k : ℝ) {q : ℝ}
    (hq : 0 < q) (hv : ∀ c : Fin M, 0 ≤ v c) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          (spectralDiagSum u v p q : ℂ) =
      fourierSpectralDiag u v k (q : ℂ) := by
  simp only [spectralDiagSum_def, fourierSpectralDiag_def]
  have hrew :
      (fun p : ℝ ↦ Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((∑ c : Fin M, 1 / ((p - u c) ^ 2 + (q + v c) ^ 2) : ℝ) : ℂ)) =
      fun p : ℝ ↦ ∑ c : Fin M, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
        ((((p - u c) ^ 2 + (q + v c) ^ 2 : ℝ) : ℂ)) := by
    ext p; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [one_div, div_eq_mul_inv]
  rw [hrew, MeasureTheory.integral_finsetSum Finset.univ]
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have ha : 0 < q + v c := add_pos_of_pos_of_nonneg hq (hv c)
    rw [fourierIntegral_lorentzian ha (u c) k]
    have h1 : ((2 * (q + v c) : ℝ) : ℂ) = 2 * ((q : ℂ) + (v c : ℂ)) := by push_cast; ring
    have h2 : ((|k| * (q + v c) : ℝ) : ℂ) = ((|k| : ℝ) : ℂ) * ((q : ℂ) + (v c : ℂ)) := by
      push_cast; ring
    rw [h1, h2]
    have hden : (q : ℂ) + (v c : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp [hden]
  · intro c _
    exact integrable_exp_mul_I_div_shifted_lorentzian (add_pos_of_pos_of_nonneg hq (hv c)) (u c) k

/-! ### 2b. Symmetric improper Fourier integrals of Cauchy kernels and off-diagonal transform -/

private lemma integrable_cos_mul_div_lorentzian {a : ℝ} (ha : 0 < a) (k : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ Real.cos (k * t) / (t ^ 2 + a ^ 2)) := by
  refine (integrable_shifted_lorentzian ha 0).mono' ?_ (.of_forall fun t ↦ ?_)
  · have hden : ∀ t : ℝ, t ^ 2 + a ^ 2 ≠ 0 := fun _ ↦ by positivity
    exact (by fun_prop (disch := exact hden) : Continuous fun t : ℝ ↦
      Real.cos (k * t) / (t ^ 2 + a ^ 2)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ 2 + a ^ 2), sub_zero]
    rw [div_le_iff₀ (by positivity)]
    calc
      |Real.cos (k * t)| ≤ 1 := Real.abs_cos_le_one (k * t)
      _ = (t ^ 2 + a ^ 2)⁻¹ * (t ^ 2 + a ^ 2) := (inv_mul_cancel₀ (by positivity)).symm

private lemma integral_cos_mul_div_lorentzian_eq {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + a ^ 2) =
      (Real.pi / a) * Real.exp (-|k| * a) := by
  have hL := fourierIntegral_lorentzian ha 0 k
  have hL_simp :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
            (((p ^ 2 + a ^ 2 : ℝ) : ℂ)) =
        ((Real.exp (-|k| * a) / (2 * a) : ℝ) : ℂ) := by
    simpa [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero,
      neg_mul, mul_comm a (|k|)] using hL
  have hint : MeasureTheory.Integrable
      (fun p : ℝ ↦ Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) / (((p ^ 2 + a ^ 2 : ℝ) : ℂ))) :=
    by simpa [sub_zero] using integrable_exp_mul_I_div_shifted_lorentzian ha 0 k
  have hre := congrArg Complex.re hL_simp
  have hre_int :
      (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
        (((p ^ 2 + a ^ 2 : ℝ) : ℂ))).re =
      ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + a ^ 2) := by
    have hre' := (integral_re hint).symm
    simp only [RCLike.re_to_complex] at hre'
    rw [hre']
    refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmul_k : ((t * k : ℝ) : ℂ) = ((k * t : ℝ) : ℂ) := by push_cast; ring
    dsimp only
    rw [hmul_k, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      div_eq_mul_inv, ← Complex.ofReal_inv, add_mul, Complex.add_re, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_right_comm, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp [div_eq_mul_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hre_int] at hre
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ha0 : a ≠ 0 := ha.ne'
  have hmul := congrArg (fun x : ℝ ↦ (2 * Real.pi) * x) hre
  have hleft : (2 * Real.pi) * ((1 / (2 * Real.pi)) * ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + a ^ 2)) =
      ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + a ^ 2) := by field_simp [hpi.ne']
  have hright : (2 * Real.pi) * (Real.exp (-|k| * a) / (2 * a)) =
      (Real.pi / a) * Real.exp (-|k| * a) := by field_simp [ha0]
  rw [← hleft, ← hright]
  exact hmul

private lemma tendsto_integral_cos_mul_div_lorentzian_atTop {a : ℝ} (ha : 0 < a) (k : ℝ) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2))
      Filter.atTop
      (nhds ((Real.pi / a) * Real.exp (-|k| * a))) := by
  rw [← integral_cos_mul_div_lorentzian_eq ha k]
  exact MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_cos_mul_div_lorentzian ha k) Filter.tendsto_neg_atTop_atBot Filter.tendsto_id

private lemma integrable_cos_mul_div_lorentzian_sq {a : ℝ} (ha : 0 < a) (k : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2) := by
  refine ((integrable_shifted_lorentzian ha 0).const_mul (a ^ 2)⁻¹).mono' ?_
    (.of_forall fun t ↦ ?_)
  · have hden : ∀ t : ℝ, (t ^ 2 + a ^ 2) ^ 2 ≠ 0 := fun _ ↦ by positivity
    exact (by fun_prop (disch := exact hden) : Continuous fun t : ℝ ↦
      Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (t ^ 2 + a ^ 2) ^ 2),
      sub_zero]
    have hden_pos : 0 < t ^ 2 + a ^ 2 := by positivity
    have h1 : |Real.cos (k * t)| ≤ 1 := Real.abs_cos_le_one (k * t)
    have h2 : a ^ 2 ≤ t ^ 2 + a ^ 2 := by nlinarith [sq_nonneg t]
    rw [div_le_iff₀ (by positivity)]
    calc
      |Real.cos (k * t)| ≤ 1 := h1
      _ = (a ^ 2)⁻¹ * (t ^ 2 + a ^ 2)⁻¹ * (a ^ 2 * (t ^ 2 + a ^ 2)) := by
        field_simp [ha.ne', hden_pos.ne']
      _ ≤ (a ^ 2)⁻¹ * (t ^ 2 + a ^ 2)⁻¹ * ((t ^ 2 + a ^ 2) * (t ^ 2 + a ^ 2)) := by gcongr
      _ = (a ^ 2)⁻¹ * (t ^ 2 + a ^ 2)⁻¹ * (t ^ 2 + a ^ 2) ^ 2 := by ring

private lemma hasDerivAt_integral_cos_lorentzian {a : ℝ} (ha : 0 < a) (k : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + s ^ 2))
      (∫ t : ℝ, -2 * a * Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2) a := by
  let ε := a / 2
  have hε : 0 < ε := by positivity
  let s : Set ℝ := Set.Ioo (a - ε) (a + ε)
  have hs : s ∈ nhds a := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℝ := fun r t ↦ Real.cos (k * t) / (t ^ 2 + r ^ 2)
  let F' : ℝ → ℝ → ℝ := fun r t ↦ -2 * r * Real.cos (k * t) / (t ^ 2 + r ^ 2) ^ 2
  let bound : ℝ → ℝ := fun t ↦ (2 * (a + ε) / ε ^ 2) * (t ^ 2 + ε ^ 2)⁻¹
  have hbound_int : MeasureTheory.Integrable bound :=
    ((integrable_shifted_lorentzian hε 0).congr (.of_forall fun t ↦ by simp)).const_mul
      (2 * (a + ε) / ε ^ 2)
  have hF_meas : ∀ᶠ r in nhds a,
      MeasureTheory.AEStronglyMeasurable (F r) MeasureTheory.volume := by
    filter_upwards [hs] with r (hr : r ∈ s)
    have hr_pos : 0 < r := by linarith [hr.1, show a - ε = ε from by ring]
    have hden : ∀ t : ℝ, t ^ 2 + r ^ 2 ≠ 0 := fun _ ↦ by positivity
    exact (by fun_prop (disch := exact hden) : Continuous (F r)).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F a) MeasureTheory.volume :=
    integrable_cos_mul_div_lorentzian ha k
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' a) MeasureTheory.volume := by
    have hden : ∀ t : ℝ, (t ^ 2 + a ^ 2) ^ 2 ≠ 0 := fun _ ↦ by positivity
    exact (by fun_prop (disch := exact hden) : Continuous (F' a)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂MeasureTheory.volume, ∀ r ∈ s, ‖F' r t‖ ≤ bound t := by
    refine .of_forall fun t r hr ↦ ?_
    have hr_pos : 0 < r := by linarith [hr.1, show a - ε = ε from by ring]
    have hr_lt : r < a + ε := hr.2
    have hε_le_r : ε ≤ r := by linarith [hr.1, show a - ε = ε from by ring]
    have hden_ε : 0 < t ^ 2 + ε ^ 2 := by positivity
    have hden_le : (t ^ 2 + ε ^ 2) * ε ^ 2 ≤ (t ^ 2 + r ^ 2) ^ 2 := by
      have hte : t ^ 2 + ε ^ 2 ≤ t ^ 2 + r ^ 2 := by nlinarith
      nlinarith [sq_nonneg t]
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_pos hr_pos, abs_of_pos (by positivity : 0 < (t ^ 2 + r ^ 2) ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    calc
      2 * r * |Real.cos (k * t)| ≤ 2 * (a + ε) * 1 := by
        gcongr; exact Real.abs_cos_le_one (k * t)
      _ = (2 * (a + ε) / ε ^ 2) * ε ^ 2 := by field_simp [hε.ne']
      _ = (2 * (a + ε) / ε ^ 2) * ((t ^ 2 + ε ^ 2)⁻¹ * ((t ^ 2 + ε ^ 2) * ε ^ 2)) := by
        rw [inv_mul_cancel_left₀ hden_ε.ne']
      _ ≤ (2 * (a + ε) / ε ^ 2) * ((t ^ 2 + ε ^ 2)⁻¹ * (t ^ 2 + r ^ 2) ^ 2) := by gcongr
      _ = (2 * (a + ε) / ε ^ 2) * (t ^ 2 + ε ^ 2)⁻¹ * (t ^ 2 + r ^ 2) ^ 2 := by ring
  have h_diff : ∀ᵐ t ∂MeasureTheory.volume, ∀ r ∈ s,
      HasDerivAt (fun x ↦ F x t) (F' r t) r := by
    refine .of_forall fun t r hr ↦ ?_
    have hr_pos : 0 < r := by linarith [hr.1, show a - ε = ε from by ring]
    have hden : t ^ 2 + r ^ 2 ≠ 0 := by positivity
    have hd : HasDerivAt (fun x : ℝ ↦ t ^ 2 + x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (t ^ 2)
    convert (hd.inv hden).const_mul (Real.cos (k * t)) using 1
    · ext x; simp [F, div_eq_mul_inv]
    · dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2

private lemma integral_cos_mul_div_lorentzian_sq {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2 =
      (Real.pi / (2 * a ^ 3)) * (1 + |k| * a) * Real.exp (-|k| * a) := by
  have hd1 := hasDerivAt_integral_cos_lorentzian ha k
  have hfn : (fun s : ℝ ↦ ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + s ^ 2)) =ᶠ[nhds a]
      fun s : ℝ ↦ (Real.pi / s) * Real.exp (-|k| * s) := by
    filter_upwards [Ioi_mem_nhds ha] with s (hs : 0 < s)
    exact integral_cos_mul_div_lorentzian_eq hs k
  have hd2_expr : HasDerivAt (fun s : ℝ ↦ (Real.pi / s) * Real.exp (-|k| * s))
      (-(Real.pi / a ^ 2) * Real.exp (-|k| * a) +
        (Real.pi / a) * (-|k| * Real.exp (-|k| * a))) a := by
    have hd_inv : HasDerivAt (fun s : ℝ ↦ Real.pi / s) (-(Real.pi / a ^ 2)) a := by
      simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv ha.ne').const_mul Real.pi
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-|k| * s))
        (-|k| * Real.exp (-|k| * a)) a := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -|k| * s) (-|k|) a := by
        simpa using (hasDerivAt_id a).const_mul (-|k|)
      simpa [mul_comm] using hlin.exp
    exact hd_inv.mul hd_exp
  have heq := hd1.unique (hd2_expr.congr_of_eventuallyEq hfn)
  have hpull :
      (∫ t : ℝ, -2 * a * Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2) =
        (-2 * a) * ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ by ring)
  rw [hpull] at heq
  have ha0 : a ≠ 0 := ha.ne'
  have hmul := congrArg (fun x : ℝ ↦ (-2 * a)⁻¹ * x) heq
  have hleft : (-2 * a)⁻¹ * ((-2 * a) * ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2) =
      ∫ t : ℝ, Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2 := by field_simp [ha0]
  have hright :
      (-2 * a)⁻¹ * (-(Real.pi / a ^ 2) * Real.exp (-|k| * a) +
        Real.pi / a * (-|k| * Real.exp (-|k| * a))) =
      Real.pi / (2 * a ^ 3) * (1 + |k| * a) * Real.exp (-|k| * a) := by
    field_simp [ha0]; ring
  rw [← hleft, ← hright]
  exact hmul

private lemma intervalIntegral_cauchy_shifted_symm {a : ℝ} (ha : 0 < a) (u k R : ℝ) :
    ∫ p in (u - R)..(u + R),
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
          (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ)) =
      Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) *
        ∫ t in (-R)..R,
          Complex.exp (((t * k : ℝ) : ℂ) * Complex.I) *
            (((t : ℂ) - Complex.I * (a : ℂ)) / (((t ^ 2 + a ^ 2 : ℝ) : ℂ))) := by
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun p : ℝ ↦ Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
      (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ))) u (a := -R) (b := R)
  rw [show -R + u = u - R by ring, show R + u = u + R by ring] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hden1 : ((t : ℂ) + Complex.I * (a : ℂ)) ≠ 0 := re_add_I_mul_ne_zero ha.ne'
  have hden2 : (((t ^ 2 + a ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hinv : ((t : ℂ) + Complex.I * (a : ℂ))⁻¹ =
      ((t : ℂ) - Complex.I * (a : ℂ)) / (((t ^ 2 + a ^ 2 : ℝ) : ℂ)) := by
    rw [eq_div_iff hden2]
    have hsq : ((t : ℂ) + Complex.I * (a : ℂ)) * ((t : ℂ) - Complex.I * (a : ℂ)) =
        (((t ^ 2 + a ^ 2 : ℝ) : ℂ)) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [← hsq, ← mul_assoc, inv_mul_cancel₀ hden1, one_mul]
  have hexp :
      Complex.exp ((((t + u) * k : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * k : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [add_sub_cancel_right]
  rw [hexp, div_eq_mul_inv, hinv, mul_assoc]

private lemma intervalIntegral_cauchy_split {a : ℝ} (ha : 0 < a) (k R : ℝ) :
    ∫ t in (-R)..R,
        Complex.exp (((t * k : ℝ) : ℂ) * Complex.I) *
          (((t : ℂ) - Complex.I * (a : ℂ)) / (((t ^ 2 + a ^ 2 : ℝ) : ℂ))) =
      ((-a : ℂ) * Complex.I) *
          ((∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ) +
        Complex.I *
          ((∫ t in (-R)..R, t * Real.sin (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have hden_pos : ∀ t : ℝ, t ^ 2 + a ^ 2 ≠ 0 := fun _ ↦ by positivity
  have hint_c : IntervalIntegrable
      (fun t : ℝ ↦ (((Real.cos (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ)))
      MeasureTheory.volume (-R) R :=
    (by fun_prop (disch := exact hden_pos) : Continuous fun t : ℝ ↦
      (((Real.cos (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ))).intervalIntegrable _ _
  have hint_tsin : IntervalIntegrable
      (fun t : ℝ ↦ (((t * Real.sin (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ)))
      MeasureTheory.volume (-R) R :=
    (by fun_prop (disch := exact hden_pos) : Continuous fun t : ℝ ↦
      (((t * Real.sin (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ))).intervalIntegrable _ _
  have hint_tcos : IntervalIntegrable
      (fun t : ℝ ↦ (((t * Real.cos (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ)))
      MeasureTheory.volume (-R) R :=
    (by fun_prop (disch := exact hden_pos) : Continuous fun t : ℝ ↦
      (((t * Real.cos (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ))).intervalIntegrable _ _
  have hint_sin : IntervalIntegrable
      (fun t : ℝ ↦ (((Real.sin (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ)))
      MeasureTheory.volume (-R) R :=
    (by fun_prop (disch := exact hden_pos) : Continuous fun t : ℝ ↦
      (((Real.sin (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ))).intervalIntegrable _ _
  have hsplit :
      (fun t : ℝ ↦
        Complex.exp (((t * k : ℝ) : ℂ) * Complex.I) *
          (((t : ℂ) - Complex.I * (a : ℂ)) / (((t ^ 2 + a ^ 2 : ℝ) : ℂ)))) =
      fun t : ℝ ↦
        ((((t * Real.cos (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ)) +
          (a : ℂ) * (((Real.sin (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ))) +
        (((-a : ℂ) * Complex.I) * (((Real.cos (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ)) +
          Complex.I * (((t * Real.sin (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ))) := by
    ext t
    have hmul_k : ((t * k : ℝ) : ℂ) = ((k * t : ℝ) : ℂ) := by push_cast; ring
    rw [hmul_k, Complex.exp_mul_I]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (hden_pos t)]; ring_nf; rw [Complex.I_sq]; ring
  rw [hsplit, intervalIntegral.integral_add (hint_tcos.add (hint_sin.const_mul _))
    ((hint_c.const_mul _).add (hint_tsin.const_mul _)),
    intervalIntegral.integral_add hint_tcos (hint_sin.const_mul _),
    intervalIntegral.integral_add (hint_c.const_mul _) (hint_tsin.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hodd1 : Function.Odd (fun t : ℝ ↦ t * Real.cos (k * t) / (t ^ 2 + a ^ 2)) := by
    intro t; simp [Real.cos_neg]; ring
  have hodd2 : Function.Odd (fun t : ℝ ↦ Real.sin (k * t) / (t ^ 2 + a ^ 2)) := by
    intro t; simp [Real.sin_neg]; ring
  have hzero1 : ∫ t in (-R)..R, (((t * Real.cos (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_zero_of_odd hodd1 R]
    simp
  have hzero2 : ∫ t in (-R)..R, (((Real.sin (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_zero_of_odd hodd2 R]
    simp
  rw [hzero1, hzero2, mul_zero, zero_add, zero_add, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]

private lemma tendsto_integral_t_sin_div_lorentzian_of_pos {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ t in (-R)..R, t * Real.sin (k * t) / (t ^ 2 + a ^ 2))
      Filter.atTop
      (nhds (Real.pi * Real.exp (-k * a))) := by
  have hden : ∀ t : ℝ, t ^ 2 + a ^ 2 ≠ 0 := fun _ ↦ by positivity
  have hIbp :
      ∀ R : ℝ,
        ∫ t in (-R)..R, t * Real.sin (k * t) / (t ^ 2 + a ^ 2) =
          k⁻¹ * (Real.cos (k * R) * (-2 * R / (R ^ 2 + a ^ 2)) +
            (2 * a ^ 2 * (∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2) -
              ∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2))) := by
    intro R
    let u : ℝ → ℝ := fun t ↦ t / (t ^ 2 + a ^ 2)
    let u' : ℝ → ℝ := fun t ↦ (a ^ 2 - t ^ 2) / (t ^ 2 + a ^ 2) ^ 2
    let v : ℝ → ℝ := fun t ↦ -Real.cos (k * t) / k
    let v' : ℝ → ℝ := fun t ↦ Real.sin (k * t)
    have hu : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt u (u' x) x := by
      intro x _
      have hx : x ^ 2 + a ^ 2 ≠ 0 := hden x
      have hd1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + a ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (a ^ 2)
      convert hd1.div hd2 hx using 1
      dsimp only [u']; field_simp [hx]; ring
    have hv : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt v (v' x) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ k * t) k x := by
        simpa using (hasDerivAt_id x).const_mul k
      convert ((hd.cos).neg).div_const k using 1
      dsimp only [v']; field_simp [hk.ne']
    have hu' : IntervalIntegrable u' MeasureTheory.volume (-R) R :=
      (by fun_prop (disch := exact fun t ↦ pow_ne_zero 2 (hden t)) :
        Continuous u').intervalIntegrable _ _
    have hv' : IntervalIntegrable v' MeasureTheory.volume (-R) R :=
      (by fun_prop : Continuous v').intervalIntegrable _ _
    have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hL :
        (∫ x in (-R)..R, u x * v' x) =
          ∫ t in (-R)..R, t * Real.sin (k * t) / (t ^ 2 + a ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [u, v']; ring
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2)
        MeasureTheory.volume (-R) R :=
      (by fun_prop (disch := exact fun t ↦ pow_ne_zero 2 (hden t)) :
        Continuous fun t : ℝ ↦ Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (k * t) / (t ^ 2 + a ^ 2))
        MeasureTheory.volume (-R) R :=
      (by fun_prop (disch := exact hden) :
        Continuous fun t : ℝ ↦ Real.cos (k * t) / (t ^ 2 + a ^ 2)).intervalIntegrable _ _
    have hR :
        (∫ x in (-R)..R, u' x * v x) =
          -k⁻¹ * (2 * a ^ 2 * (∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2) -
            ∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2)) := by
      have hrew :
          (fun x : ℝ ↦ u' x * v x) =
            fun x : ℝ ↦ (-k⁻¹) * (2 * a ^ 2 * (Real.cos (k * x) / (x ^ 2 + a ^ 2) ^ 2) -
              Real.cos (k * x) / (x ^ 2 + a ^ 2)) := by
        ext x; dsimp only [u', v]; field_simp [hk.ne', hden x]; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hint1.const_mul _) hint2,
        intervalIntegral.integral_const_mul]
    rw [hL, hR] at hpart
    rw [hpart]
    dsimp only [u, v]
    have hcos_neg : Real.cos (k * -R) = Real.cos (k * R) := by rw [mul_neg, Real.cos_neg]
    have hsq_neg : (-R) ^ 2 + a ^ 2 = R ^ 2 + a ^ 2 := by ring
    rw [hcos_neg, hsq_neg]
    have hA : R / (R ^ 2 + a ^ 2) * (-Real.cos (k * R) / k) -
        (-R) / (R ^ 2 + a ^ 2) * (-Real.cos (k * R) / k) =
        k⁻¹ * (Real.cos (k * R) * (-2 * R / (R ^ 2 + a ^ 2))) := by
      field_simp [hk.ne', hden R]; ring
    rw [hA]
    have hlin : ∀ X Y : ℝ, k⁻¹ * X - -k⁻¹ * Y = k⁻¹ * (X + Y) := fun X Y ↦ by ring
    exact hlin _ _
  have hrew_fn :
      (fun R : ℝ ↦ ∫ t in (-R)..R, t * Real.sin (k * t) / (t ^ 2 + a ^ 2)) =
      fun R : ℝ ↦ k⁻¹ * (Real.cos (k * R) * (-2 * R / (R ^ 2 + a ^ 2)) +
        (2 * a ^ 2 * (∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2) -
          ∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2))) :=
    funext hIbp
  rw [hrew_fn]
  have hbd : Filter.Tendsto (fun R : ℝ ↦ Real.cos (k * R) * (-2 * R / (R ^ 2 + a ^ 2)))
      Filter.atTop (nhds 0) := by
    have hzero : Filter.Tendsto (fun R : ℝ ↦ (2 * |R|) / (R ^ 2 + a ^ 2)) Filter.atTop (nhds 0) :=
      by
        have hev : (fun R : ℝ ↦ (2 * |R|) / (R ^ 2 + a ^ 2)) =ᶠ[Filter.atTop]
            fun R : ℝ ↦ 2 / (R + a ^ 2 / R) := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
          rw [abs_of_pos hR]; field_simp [hR.ne']
        rw [Filter.tendsto_congr' hev]
        have hden_top : Filter.Tendsto (fun R : ℝ ↦ R + a ^ 2 / R) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add Filter.tendsto_id
            (tendsto_const_nhds.div_atTop Filter.tendsto_id)
        simpa using (tendsto_const_nhds.div_atTop hden_top)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hzero)
    intro R
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_neg, abs_two,
      abs_of_pos (by positivity : 0 < R ^ 2 + a ^ 2)]
    calc
      |Real.cos (k * R)| * (2 * |R| / (R ^ 2 + a ^ 2)) ≤ 1 * (2 * |R| / (R ^ 2 + a ^ 2)) := by
        gcongr; exact Real.abs_cos_le_one _
      _ = 2 * |R| / (R ^ 2 + a ^ 2) := one_mul _
  have hlim1 :
      Filter.Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2) ^ 2)
        Filter.atTop
        (nhds ((Real.pi / (2 * a ^ 3)) * (1 + |k| * a) * Real.exp (-|k| * a))) := by
    rw [← integral_cos_mul_div_lorentzian_sq ha k]
    exact MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_cos_mul_div_lorentzian_sq ha k) Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hlim2 := tendsto_integral_cos_mul_div_lorentzian_atTop ha k
  have hcomb := (hbd.add ((hlim1.const_mul (2 * a ^ 2)).sub hlim2)).const_mul k⁻¹
  refine hcomb.mono_right ?_
  rw [abs_of_pos hk]
  have hval :
      k⁻¹ * (0 + (2 * a ^ 2 * (Real.pi / (2 * a ^ 3) * (1 + k * a) * Real.exp (-k * a)) -
        Real.pi / a * Real.exp (-k * a))) = Real.pi * Real.exp (-k * a) := by
    field_simp [hk.ne', ha.ne']; ring
  rw [hval]

private lemma tendsto_integral_t_sin_div_lorentzian {a : ℝ} (ha : 0 < a) {k : ℝ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ t in (-R)..R, t * Real.sin (k * t) / (t ^ 2 + a ^ 2))
      Filter.atTop
      (nhds (if 0 < k then Real.pi * Real.exp (-k * a) else -Real.pi * Real.exp (k * a))) := by
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · simp only [not_lt.mpr hk_neg.le, ↓reduceIte]
    have h := (tendsto_integral_t_sin_div_lorentzian_of_pos ha (neg_pos.mpr hk_neg)).neg
    refine h.congr' (Filter.Eventually.of_forall fun R ↦ ?_) |>.mono_right ?_
    · rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [neg_mul, Real.sin_neg]; ring
    · have hexp_eq : -(-k) * a = k * a := by ring
      rw [hexp_eq, neg_mul]
  · exact absurd rfl hk
  · simp only [hk_pos, ↓reduceIte]
    exact tendsto_integral_t_sin_div_lorentzian_of_pos ha hk_pos

/-- Symmetric improper Fourier integral of the lower-half-plane Cauchy kernel
$(2\pi)^{-1} \lim_{R\to\infty} \int_{u-R}^{u+R} e^{i p k} / (p - u + i a) \, dp$ for $a > 0$
and $k \ne 0$. -/
theorem fourierIntegral_cauchy_lower {a : ℝ} (ha : 0 < a) (u : ℝ) {k : ℝ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun R : ℝ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p in (u - R)..(u + R),
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
            (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ)))
      Filter.atTop
      (nhds (if k < 0 then
        -Complex.I * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I + ((k * a : ℝ) : ℂ))
      else 0)) := by
  have hrew :
      ∀ R : ℝ,
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ p in (u - R)..(u + R),
              Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
                (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ)) =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) *
            (((-a : ℂ) * Complex.I) *
              ((∫ t in (-R)..R, Real.cos (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ) +
              Complex.I *
                ((∫ t in (-R)..R, t * Real.sin (k * t) / (t ^ 2 + a ^ 2) : ℝ) : ℂ)) := by
    intro R
    rw [intervalIntegral_cauchy_shifted_symm ha u k R, intervalIntegral_cauchy_split ha k R]
    ring
  simp_rw [hrew]
  have hcos := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_integral_cos_mul_div_lorentzian_atTop ha k)
  have hsin := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_integral_t_sin_div_lorentzian ha hk)
  have hcomb := (((hcos.const_mul ((-a : ℂ) * Complex.I)).add
    (hsin.const_mul Complex.I)).const_mul
    (((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I)))
  refine hcomb.congr' (Filter.Eventually.of_forall fun _ ↦ rfl) |>.mono_right ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · simp only [hk_neg, ↓reduceIte, not_lt.mpr hk_neg.le]
    rw [abs_of_neg hk_neg, neg_neg]
    have hexp_eq : Complex.exp (((k * u : ℝ) : ℂ) * Complex.I + ((k * a : ℝ) : ℂ)) =
        Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) * ((Real.exp (k * a) : ℝ) : ℂ) := by
      rw [Complex.exp_add, Complex.ofReal_exp]
    rw [hexp_eq]
    have hval :
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) *
          (((-a : ℂ) * Complex.I) * (((Real.pi / a) * Real.exp (k * a) : ℝ) : ℂ) +
            Complex.I * ((-Real.pi * Real.exp (k * a) : ℝ) : ℂ)) =
        -Complex.I * (Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (k * a) : ℝ) : ℂ)) := by
      push_cast; field_simp [hpi, ha']; ring
    rw [hval]
  · exact absurd rfl hk
  · simp only [not_lt.mpr hk_pos.le, ↓reduceIte, hk_pos]
    rw [abs_of_pos hk_pos]
    have hval :
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I) *
          (((-a : ℂ) * Complex.I) * (((Real.pi / a) * Real.exp (-k * a) : ℝ) : ℂ) +
            Complex.I * ((Real.pi * Real.exp (-k * a) : ℝ) : ℂ)) = 0 := by
      push_cast; field_simp [hpi, ha']; ring
    rw [hval]

private lemma intervalIntegral_conj_eq (a b : ℝ) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    ∫ x in a..b, (starRingEnd ℂ) (f x) = (starRingEnd ℂ) (∫ x in a..b, f x) :=
  Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf

private lemma tendsto_cauchy_upper_of_lower {a : ℝ} (ha : 0 < a) (u : ℝ) {k : ℝ} (hk : k ≠ 0)
    (α β : ℝ → ℝ)
    (hlow : Filter.Tendsto
      (fun R : ℝ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p in (α R)..(β R),
          Complex.exp (((p * (-k) : ℝ) : ℂ) * Complex.I) /
            (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ)))
      Filter.atTop
      (nhds (if -k < 0 then
        -Complex.I * Complex.exp (((-k * u : ℝ) : ℂ) * Complex.I + ((-k * a : ℝ) : ℂ))
      else 0))) :
    Filter.Tendsto
      (fun R : ℝ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p in (α R)..(β R),
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
            (((p - u : ℝ) : ℂ) - Complex.I * (a : ℂ)))
      Filter.atTop
      (nhds (if 0 < k then
        Complex.I * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I - ((k * a : ℝ) : ℂ))
      else 0)) := by
  have hden : ∀ p : ℝ, (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ)) ≠ 0 :=
    fun _ ↦ re_add_I_mul_ne_zero ha.ne'
  have hcont : Continuous fun p : ℝ ↦
      Complex.exp (((p * (-k) : ℝ) : ℂ) * Complex.I) /
        (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ)) := by
    fun_prop (disch := exact hden)
  have hconj := (Complex.continuous_conj.tendsto _).comp hlow
  refine hconj.congr' (Filter.Eventually.of_forall fun R ↦ ?_) |>.mono_right ?_
  · dsimp only [Function.comp_def]
    rw [map_mul, Complex.conj_ofReal, ← intervalIntegral_conj_eq (α R) (β R)
      (hcont.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun p _ ↦ ?_
    rw [map_div₀, ← Complex.exp_conj]
    congr 1
    · simp [Complex.conj_ofReal, mul_neg]
    · simp [Complex.conj_ofReal, sub_eq_add_neg]
  · rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have hpos : ¬ (-k < 0) := by linarith
      simp [not_lt.mpr hk_neg.le, hpos]
    · exact absurd rfl hk
    · have hneg : -k < 0 := by linarith
      simp only [hk_pos, hneg, ↓reduceIte, map_mul, map_neg, Complex.conj_I, neg_neg]
      have hexp :
          (starRingEnd ℂ) (Complex.exp (((-k * u : ℝ) : ℂ) * Complex.I + ((-k * a : ℝ) : ℂ))) =
          Complex.exp (((k * u : ℝ) : ℂ) * Complex.I - ((k * a : ℝ) : ℂ)) := by
        rw [← Complex.exp_conj]; congr 1
        rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      rw [hexp]

/-- Symmetric improper Fourier integral of the upper-half-plane Cauchy kernel
$(2\pi)^{-1} \lim_{R\to\infty} \int_{u-R}^{u+R} e^{i p k} / (p - u - i a) \, dp$ for $a > 0$
and $k \ne 0$. -/
theorem fourierIntegral_cauchy_upper {a : ℝ} (ha : 0 < a) (u : ℝ) {k : ℝ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun R : ℝ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p in (u - R)..(u + R),
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
            (((p - u : ℝ) : ℂ) - Complex.I * (a : ℂ)))
      Filter.atTop
      (nhds (if 0 < k then
        Complex.I * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I - ((k * a : ℝ) : ℂ))
      else 0)) :=
  tendsto_cauchy_upper_of_lower ha u hk _ _ (fourierIntegral_cauchy_lower ha u (neg_ne_zero.mpr hk))

private lemma tendsto_cauchy_tail_zero (a u k : ℝ) (α β : ℝ → ℝ)
    (hlen : ∀ R : ℝ, |β R - α R| = |u|)
    (hdist : ∀ R : ℝ, 2 * |u| < R → ∀ p ∈ Set.uIoc (α R) (β R), R - 2 * |u| ≤ |p - u|) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ p in (α R)..(β R),
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
          (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ)))
      Filter.atTop (nhds 0) := by
  have hbd_lim : Filter.Tendsto (fun R : ℝ ↦ |u| / (R - 2 * |u|)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add Filter.tendsto_id tendsto_const_nhds)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_lim)
  filter_upwards [Filter.eventually_gt_atTop (2 * |u|)] with R (hR : 2 * |u| < R)
  have hbound_int : ∀ p ∈ Set.uIoc (α R) (β R),
      ‖Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
        (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ))‖ ≤ (R - 2 * |u|)⁻¹ := by
    intro p hp
    have hnorm : R - 2 * |u| ≤ ‖((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ)‖ := by
      have hle := Complex.abs_re_le_norm (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, zero_sub, neg_zero, add_zero] at hle
      exact (hdist R hR p hp).trans hle
    rw [norm_div, Complex.norm_exp_ofReal_mul_I, one_div]
    exact inv_anti₀ (sub_pos.mpr hR) hnorm
  calc
    ‖∫ p in (α R)..(β R),
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
          (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ))‖ ≤
      (R - 2 * |u|)⁻¹ * |β R - α R| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hbound_int
    _ = |u| / (R - 2 * |u|) := by rw [hlen R, inv_mul_eq_div]

private lemma tendsto_intervalIntegral_cauchy_shift_zero_lower {a : ℝ} (ha : 0 < a) (u k : ℝ) :
    Filter.Tendsto
      (fun R : ℝ ↦
        (∫ p in (-R)..R,
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
            (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ))) -
        (∫ p in (u - R)..(u + R),
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
            (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ))))
      Filter.atTop
      (nhds 0) := by
  let f : ℝ → ℂ := fun p ↦
    Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) / (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ))
  have hcont : Continuous f := by
    fun_prop (disch := exact fun _ ↦ re_add_I_mul_ne_zero ha.ne')
  have hdiff :
      ∀ R : ℝ,
        (∫ p in (-R)..R, f p) - (∫ p in (u - R)..(u + R), f p) =
          (∫ p in (-R)..(u - R), f p) - (∫ p in R..(u + R), f p) := by
    intro R
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-R) (u - R))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (u - R) R)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (u - R) R)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) R (u + R))
    have hsub_id : ∀ A B C : ℂ, (A + B) - (B + C) = A - C := fun A B C ↦ by ring
    rw [← h1, ← h2]
    exact hsub_id (∫ p in (-R)..(u - R), f p)
      (∫ p in (u - R)..R, f p) (∫ p in R..(u + R), f p)
  have hrew_fn :
      (fun R : ℝ ↦ (∫ p in (-R)..R, f p) - (∫ p in (u - R)..(u + R), f p)) =
      fun R : ℝ ↦ (∫ p in (-R)..(u - R), f p) - (∫ p in R..(u + R), f p) :=
    funext hdiff
  change Filter.Tendsto (fun R : ℝ ↦ (∫ p in (-R)..R, f p) - (∫ p in (u - R)..(u + R), f p))
    Filter.atTop (nhds 0)
  rw [hrew_fn]
  have hleft_zero := tendsto_cauchy_tail_zero a u k (fun R ↦ -R) (fun R ↦ u - R)
    (fun R ↦ by ring_nf) fun R _ p hp ↦ by
      rw [Set.uIoc_eq_union] at hp
      rcases hp with hp | hp <;>
        exact le_trans (by linarith [hp.1, hp.2, neg_le_abs u, le_abs_self u]) (neg_le_abs (p - u))
  have hright_zero := tendsto_cauchy_tail_zero a u k (fun R ↦ R) (fun R ↦ u + R)
    (fun R ↦ by ring_nf) fun R _ p hp ↦ by
      rw [Set.uIoc_eq_union] at hp
      rcases hp with hp | hp <;>
        exact le_trans (by linarith [hp.1, hp.2, neg_le_abs u, le_abs_self u]) (le_abs_self (p - u))
  simpa [f] using hleft_zero.sub hright_zero

private lemma fourierIntegral_cauchy_lower_symm {a : ℝ} (ha : 0 < a) (u : ℝ) {k : ℝ}
    (hk : k ≠ 0) :
    Filter.Tendsto
      (fun R : ℝ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p in (-R)..R,
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
            (((p - u : ℝ) : ℂ) + Complex.I * (a : ℂ)))
      Filter.atTop
      (nhds (if k < 0 then
        -Complex.I * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I + ((k * a : ℝ) : ℂ))
      else 0)) := by
  have h1 := fourierIntegral_cauchy_lower ha u hk
  have h2 := (tendsto_intervalIntegral_cauchy_shift_zero_lower ha u k).const_mul
    ((1 / (2 * Real.pi) : ℝ) : ℂ)
  refine (h1.add h2).congr' (Filter.Eventually.of_forall fun R ↦ ?_) |>.mono_right ?_
  · simp only [mul_sub]; ring
  · simp

private lemma fourierIntegral_cauchy_upper_symm {a : ℝ} (ha : 0 < a) (u : ℝ) {k : ℝ}
    (hk : k ≠ 0) :
    Filter.Tendsto
      (fun R : ℝ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p in (-R)..R,
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
            (((p - u : ℝ) : ℂ) - Complex.I * (a : ℂ)))
      Filter.atTop
      (nhds (if 0 < k then
        Complex.I * Complex.exp (((k * u : ℝ) : ℂ) * Complex.I - ((k * a : ℝ) : ℂ))
      else 0)) :=
  tendsto_cauchy_upper_of_lower ha u hk _ _
    (fourierIntegral_cauchy_lower_symm ha u (neg_ne_zero.mpr hk))

/-- Symmetric improper Fourier transform of the off-diagonal spectral sum
`spectralOffDiagSum` for $q > 0$, $v_c \ge 0$, and $k \ne 0$, converging to
`fourierSpectralOffDiag`. -/
theorem fourierIntegral_spectralOffDiagSum {M : ℕ} (u v : Fin M → ℝ) {k q : ℝ}
    (hk : k ≠ 0) (hq : 0 < q) (hv : ∀ c : Fin M, 0 ≤ v c) :
    Filter.Tendsto
      (fun R : ℝ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ p in (-R)..R,
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * spectralOffDiagSum u v p q)
      Filter.atTop
      (nhds (fourierSpectralOffDiag u v k (q : ℂ))) := by
  let coeff : Fin M → Fin M → ℂ := fun c c' ↦
    1 / (((u c - u c' : ℝ) : ℂ) - Complex.I * ((2 * q + v c + v c' : ℝ) : ℂ))
  let fl : Fin M → ℝ → ℂ := fun c p ↦
    Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
      (((p - u c : ℝ) : ℂ) + Complex.I * ((q + v c : ℝ) : ℂ))
  let fu : Fin M → ℝ → ℂ := fun c' p ↦
    Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
      (((p - u c' : ℝ) : ℂ) - Complex.I * ((q + v c' : ℝ) : ℂ))
  have hden_l : ∀ c : Fin M, ∀ p : ℝ,
      (((p - u c : ℝ) : ℂ) + Complex.I * ((q + v c : ℝ) : ℂ)) ≠ 0 :=
    fun c _ ↦ re_add_I_mul_ne_zero (by linarith [hv c])
  have hden_u : ∀ c' : Fin M, ∀ p : ℝ,
      (((p - u c' : ℝ) : ℂ) - Complex.I * ((q + v c' : ℝ) : ℂ)) ≠ 0 :=
    fun c' _ ↦ re_sub_I_mul_ne_zero (by linarith [hv c'])
  have hcont_l : ∀ c : Fin M, Continuous (fl c) := fun c ↦ by fun_prop (disch := exact hden_l c)
  have hcont_u : ∀ c' : Fin M, Continuous (fu c') := fun c' ↦ by fun_prop (disch := exact hden_u c')
  have hrew :
      ∀ R : ℝ,
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ p in (-R)..R,
              Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * spectralOffDiagSum u v p q =
          ∑ c : Fin M, ∑ c' ∈ Finset.univ.erase c,
            coeff c c' *
              (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ p in (-R)..R, fl c p) -
               ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ p in (-R)..R, fu c' p)) := by
    intro R
    have hint_l : ∀ c : Fin M, IntervalIntegrable (fl c) MeasureTheory.volume (-R) R :=
      fun c ↦ (hcont_l c).intervalIntegrable _ _
    have hint_u : ∀ c' : Fin M, IntervalIntegrable (fu c') MeasureTheory.volume (-R) R :=
      fun c' ↦ (hcont_u c').intervalIntegrable _ _
    have hint_pair : ∀ c c' : Fin M,
        IntervalIntegrable (fun p : ℝ ↦ coeff c c' * (fl c p - fu c' p))
          MeasureTheory.volume (-R) R :=
      fun c c' ↦ ((hint_l c).sub (hint_u c')).const_mul _
    have hfun :
        (fun p : ℝ ↦
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * spectralOffDiagSum u v p q) =
        fun p : ℝ ↦ ∑ c : Fin M, ∑ c' ∈ Finset.univ.erase c, coeff c c' * (fl c p - fu c' p) := by
      ext p
      rw [spectralOffDiagSum_eq_partial_fractions u v hq hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      dsimp only [coeff, fl, fu]; ring
    rw [hfun, intervalIntegral.integral_finsetSum fun c _ ↦
      (by fun_prop : Continuous fun p : ℝ ↦
        ∑ c' ∈ Finset.univ.erase c, coeff c c' * (fl c p - fu c' p)).intervalIntegrable _ _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun c' _ ↦ hint_pair c c', Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hint_l c) (hint_u c')]
    ring
  simp_rw [hrew]
  rw [fourierSpectralOffDiag_def]
  refine tendsto_finsetSum Finset.univ fun c _ ↦
    tendsto_finsetSum (Finset.univ.erase c) fun c' _ ↦ ?_
  have hc : 0 < q + v c := add_pos_of_pos_of_nonneg hq (hv c)
  have hc' : 0 < q + v c' := add_pos_of_pos_of_nonneg hq (hv c')
  have hsub := ((fourierIntegral_cauchy_lower_symm hc (u c) hk).sub
    (fourierIntegral_cauchy_upper_symm hc' (u c') hk)).const_mul (coeff c c')
  refine hsub.congr' (Filter.Eventually.of_forall fun _ ↦ rfl) |>.mono_right ?_
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · simp only [hk_neg, ↓reduceIte, not_lt.mpr hk_neg.le, sub_zero, add_zero, coeff]
    have h1 : ((2 * q + v c + v c' : ℝ) : ℂ) = 2 * (q : ℂ) + ((v c + v c' : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : ((k * (q + v c) : ℝ) : ℂ) = (k : ℂ) * ((q : ℂ) + (v c : ℂ)) := by push_cast; ring
    rw [h1, h2]; ring_nf; exact le_rfl
  · exact absurd rfl hk
  · simp only [not_lt.mpr hk_pos.le, ↓reduceIte, hk_pos, zero_sub, zero_add, coeff]
    have h1 : ((2 * q + v c + v c' : ℝ) : ℂ) = 2 * (q : ℂ) + ((v c + v c' : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : ((k * (q + v c') : ℝ) : ℂ) = (k : ℂ) * ((q : ℂ) + (v c' : ℂ)) := by push_cast; ring
    rw [h1, h2]; ring_nf; exact le_rfl

end

end Papers.arxiv_2308_05682
