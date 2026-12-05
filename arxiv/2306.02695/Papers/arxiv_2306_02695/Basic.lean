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

public import PaperLib.Analysis.SpecialFunctions.Arcoth
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Hyperbolic Helpers, Oscillator Length Scale, and Scaled Hermite Eigenfunctions

This module sets up the hyperbolic helpers (half-angle and positivity lemmas for `Real.csch` and
`Real.sech`), the harmonic oscillator length scale $\lambda_0 = \sqrt{\hbar / (m\omega)}$, the
Compton frequency specialization $\lambda_0 = \hbar / (mc)$, the energy levels $\varepsilon_n$, the
scaled Hermite eigenfunctions $\psi_n^{(\lambda_0)}(q) = \lambda_0^{-1/2}\psi_n(q/\lambda_0)$ with
their position moments, and the unitary dilation equivalence yielding the orthonormal eigenbasis on
$L^2(\mathbb{R}; \mathbb{C})$ for `arXiv:2306.02695v1`.

## Main declarations

- `csch_pos_of_pos`, `csch_ne_zero_of_pos`, `csch_half_add_sech_half`, `csch_half_sub_sech_half`:
  half-angle and positivity identities for canonical `Real.csch` and `Real.sech` (with canonical
  `Real.arcoth` imported from `PaperLib.Analysis.SpecialFunctions.Arcoth`).
- `oscillatorLengthScale`, `comptonFrequency`, `oscillatorLengthScale_comptonFrequency`, `hoEnergy`:
  natural harmonic length scale $\lambda_0$, Compton frequency $\omega = mc^2/\hbar$, reduced
  Compton wavelength specialization $\lambda_0 = \hbar/(mc)$, and energy eigenvalues
  $\varepsilon_n = (n + 1/2)\hbar\omega$.
- `scaledHermiteFunction`: normalized eigenfunctions $\psi_n^{(\lambda_0)}$ on $\mathbb{R}$,
  together with orthonormality and first/second position moments.
- `dilationEquiv`, `scaledHermiteHilbertBasis`, `scaledHermiteEigenstate`: unitary spatial dilation
  on `Lp ℂ 2 (volume : Measure ℝ)` and the scaled orthonormal Hermite Hilbert basis `|n⟩`.

## Source correspondence

- `main.tex` (`arXiv:2306.02695v1`):
  - Section 1: `oscillatorLengthScale`,
    `comptonFrequency`, `oscillatorLengthScale_comptonFrequency`, `hoEnergy`,
    `scaledHermiteHilbertBasis`, `scaledHermiteEigenstate`.
  - Section 2.1: hyperbolic combination identities
    `csch_half_add_sech_half`, `csch_half_sub_sech_half`.
  - Section 2.2.2: `Real.arcoth`,
    `integral_mul_scaledHermiteFunction_sq`, `integral_sq_mul_scaledHermiteFunction_sq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2306_02695

/-! ### 1. Hyperbolic helpers (`Real.csch`, `Real.sech`) -/

lemma csch_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.csch x := by
  rw [Real.csch_def]
  exact inv_pos.mpr (Real.sinh_pos_iff.mpr hx)

lemma csch_ne_zero_of_pos {x : ℝ} (hx : 0 < x) : Real.csch x ≠ 0 :=
  (csch_pos_of_pos hx).ne'

/-- Double-angle identity $\frac{1}{4}\mathrm{csch}(x/2) + \frac{1}{4}\mathrm{sech}(x/2) =
\frac{1}{2}e^{x/2}\mathrm{csch}(x)$ for `x ≠ 0`. -/
theorem csch_half_add_sech_half {x : ℝ} (hx : x ≠ 0) :
    (1 / 4 : ℝ) * Real.csch (x / 2) + (1 / 4 : ℝ) * Real.sech (x / 2) =
      (1 / 2 : ℝ) * Real.exp (x / 2) * Real.csch x := by
  have hsh : Real.sinh (x / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hx two_ne_zero)
  have hch : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hdouble : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    simpa [two_mul] using Real.sinh_two_mul (x / 2)
  have hexp : Real.exp (x / 2) = Real.cosh (x / 2) + Real.sinh (x / 2) := by
    rw [Real.cosh_add_sinh]
  rw [Real.csch_def, Real.sech_def, Real.csch_def, hdouble, hexp]
  field_simp [hsh, hch]
  ring

/-- Double-angle identity $\frac{1}{4}\mathrm{csch}(x/2) - \frac{1}{4}\mathrm{sech}(x/2) =
\frac{1}{2}e^{-x/2}\mathrm{csch}(x)$ for `x ≠ 0`. -/
theorem csch_half_sub_sech_half {x : ℝ} (hx : x ≠ 0) :
    (1 / 4 : ℝ) * Real.csch (x / 2) - (1 / 4 : ℝ) * Real.sech (x / 2) =
      (1 / 2 : ℝ) * Real.exp (-(x / 2)) * Real.csch x := by
  have hsh : Real.sinh (x / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hx two_ne_zero)
  have hch : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hdouble : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    simpa [two_mul] using Real.sinh_two_mul (x / 2)
  have hexp : Real.exp (-(x / 2)) = Real.cosh (x / 2) - Real.sinh (x / 2) := by
    rw [Real.cosh_sub_sinh]
  rw [Real.csch_def, Real.sech_def, Real.csch_def, hdouble, hexp]
  field_simp [hsh, hch]
  ring

/-! ### 2. Oscillator Scale, Scaled Hermite Functions, and Eigenstate Moments -/

/-- Natural harmonic oscillator length scale $\lambda_0 = \sqrt{\hbar / (m\omega)}$. -/
def oscillatorLengthScale (hbar m omega : ℝ) : ℝ := Real.sqrt (hbar / (m * omega))

/-- Definitional unfolding of `oscillatorLengthScale`. -/
theorem oscillatorLengthScale_def (hbar m omega : ℝ) :
    oscillatorLengthScale hbar m omega = Real.sqrt (hbar / (m * omega)) := by rfl

lemma oscillatorLengthScale_pos {hbar m omega : ℝ}
    (hh : 0 < hbar) (hm : 0 < m) (ho : 0 < omega) :
    0 < oscillatorLengthScale hbar m omega :=
  Real.sqrt_pos.mpr (div_pos hh (mul_pos hm ho))

lemma oscillatorLengthScale_sq {hbar m omega : ℝ}
    (hh : 0 < hbar) (hm : 0 < m) (ho : 0 < omega) :
    oscillatorLengthScale hbar m omega ^ 2 = hbar / (m * omega) :=
  Real.sq_sqrt (div_pos hh (mul_pos hm ho)).le

/-- Compton angular frequency $\omega = m c^2 / \hbar$ of a particle of mass $m$. -/
def comptonFrequency (m c hbar : ℝ) : ℝ := m * c ^ 2 / hbar

/-- Definitional unfolding of `comptonFrequency`. -/
theorem comptonFrequency_def (m c hbar : ℝ) :
    comptonFrequency m c hbar = m * c ^ 2 / hbar := by rfl

lemma comptonFrequency_pos {m c hbar : ℝ} (hm : 0 < m) (hc : 0 < c) (hh : 0 < hbar) :
    0 < comptonFrequency m c hbar :=
  div_pos (mul_pos hm (sq_pos_of_pos hc)) hh

/-- At the Compton angular frequency $\omega = m c^2 / \hbar$, the harmonic oscillator length
scale specializes to the reduced Compton wavelength $\lambda_0 = \hbar / (m c)$. -/
theorem oscillatorLengthScale_comptonFrequency {m c hbar : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hh : 0 < hbar) :
    oscillatorLengthScale hbar m (comptonFrequency m c hbar) = hbar / (m * c) := by
  rw [oscillatorLengthScale_def, comptonFrequency_def]
  have hdiv : hbar / (m * (m * c ^ 2 / hbar)) = (hbar / (m * c)) ^ 2 := by
    field_simp [hm.ne', hc.ne', hh.ne']
  rw [hdiv, Real.sqrt_sq (div_pos hh (mul_pos hm hc)).le]

/-- Energy eigenvalue $\varepsilon_n = (n + 1/2)\hbar\omega$ of the 1D harmonic oscillator. -/
def hoEnergy (hbar omega : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * hbar * omega

/-- Definitional unfolding of `hoEnergy`. -/
theorem hoEnergy_def (hbar omega : ℝ) (n : ℕ) :
    hoEnergy hbar omega n = ((n : ℝ) + 1 / 2) * hbar * omega := by rfl

/-- Normalized $n$-th harmonic oscillator eigenfunction $\psi_n^{(\lambda_0)}(q) =
\lambda_0^{-1/2} \psi_n(q / \lambda_0)$ in position space $q \in \mathbb{R}$. -/
def scaledHermiteFunction (lam0 : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  (Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0)

/-- Definitional unfolding of `scaledHermiteFunction`. -/
theorem scaledHermiteFunction_def (lam0 : ℝ) (n : ℕ) (q : ℝ) :
    scaledHermiteFunction lam0 n q =
      (Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0) := by rfl

lemma continuous_scaledHermiteFunction (lam0 : ℝ) (n : ℕ) :
    Continuous (scaledHermiteFunction lam0 n) := by
  rw [show scaledHermiteFunction lam0 n =
    fun q ↦ (Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0) from
      funext (scaledHermiteFunction_def lam0 n)]
  exact continuous_const.mul
    ((TauCeti.continuous_hermiteFunction n).comp (continuous_id.div_const _))

lemma scaledHermiteFunction_neg (lam0 : ℝ) (n : ℕ) (q : ℝ) :
    scaledHermiteFunction lam0 n (-q) = (-1 : ℝ) ^ n * scaledHermiteFunction lam0 n q := by
  rw [scaledHermiteFunction_def, neg_div, TauCeti.hermiteFunction_neg, scaledHermiteFunction_def]
  ring

lemma scaledHermiteFunction_sq_neg (lam0 : ℝ) (n : ℕ) (q : ℝ) :
    scaledHermiteFunction lam0 n (-q) ^ 2 = scaledHermiteFunction lam0 n q ^ 2 := by
  rw [scaledHermiteFunction_neg, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

/-- Orthonormality of the scaled Hermite eigenfunctions on $\mathbb{R}$. -/
theorem integral_scaledHermiteFunction_mul {lam0 : ℝ} (hlam : 0 < lam0) (m n : ℕ) :
    ∫ q : ℝ, scaledHermiteFunction lam0 m q * scaledHermiteFunction lam0 n q =
      if m = n then 1 else 0 := by
  have hsq : (Real.sqrt lam0)⁻¹ * (Real.sqrt lam0)⁻¹ = lam0⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hlam.le]
  have hrew : (fun q : ℝ ↦ scaledHermiteFunction lam0 m q * scaledHermiteFunction lam0 n q) =
      fun q : ℝ ↦ lam0⁻¹ *
        (TauCeti.hermiteFunction m (q / lam0) * TauCeti.hermiteFunction n (q / lam0)) := by
    ext q
    rw [scaledHermiteFunction_def, scaledHermiteFunction_def]
    calc (Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction m (q / lam0) *
          ((Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0))
        = ((Real.sqrt lam0)⁻¹ * (Real.sqrt lam0)⁻¹) *
            (TauCeti.hermiteFunction m (q / lam0) *
              TauCeti.hermiteFunction n (q / lam0)) := by ring
      _ = lam0⁻¹ * (TauCeti.hermiteFunction m (q / lam0) *
            TauCeti.hermiteFunction n (q / lam0)) := by rw [hsq]
  rw [hrew, integral_const_mul,
    Measure.integral_comp_div
      (fun x : ℝ ↦ TauCeti.hermiteFunction m x * TauCeti.hermiteFunction n x) lam0,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction m n, abs_of_pos hlam, smul_eq_mul]
  split_ifs
  · simp [hlam.ne']
  · simp

private lemma integral_mul_hermiteFunction_mul (m n : ℕ) :
    ∫ x : ℝ, x * TauCeti.hermiteFunction m x * TauCeti.hermiteFunction n x =
      Real.sqrt (((m : ℝ) + 1) / 2) * (if m + 1 = n then 1 else 0) +
        Real.sqrt ((m : ℝ) / 2) * (if m - 1 = n then 1 else 0) := by
  have hfn : (fun x : ℝ ↦ x * TauCeti.hermiteFunction m x * TauCeti.hermiteFunction n x) =
      fun x : ℝ ↦
        Real.sqrt (((m : ℝ) + 1) / 2) *
            (TauCeti.hermiteFunction (m + 1) x * TauCeti.hermiteFunction n x) +
          Real.sqrt ((m : ℝ) / 2) *
            (TauCeti.hermiteFunction (m - 1) x * TauCeti.hermiteFunction n x) := by
    ext x
    rw [TauCeti.mul_hermiteFunction]
    ring
  have hint1 : Integrable (fun x : ℝ ↦
      Real.sqrt (((m : ℝ) + 1) / 2) *
        (TauCeti.hermiteFunction (m + 1) x * TauCeti.hermiteFunction n x)) :=
    ((TauCeti.memLp_two_hermiteFunction (m + 1)).integrable_mul
      (TauCeti.memLp_two_hermiteFunction n)).const_mul _
  have hint2 : Integrable (fun x : ℝ ↦
      Real.sqrt ((m : ℝ) / 2) *
        (TauCeti.hermiteFunction (m - 1) x * TauCeti.hermiteFunction n x)) :=
    ((TauCeti.memLp_two_hermiteFunction (m - 1)).integrable_mul
      (TauCeti.memLp_two_hermiteFunction n)).const_mul _
  rw [hfn, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction (m + 1) n,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction (m - 1) n]

/-- First-moment position integral in the $n$-th scaled eigenstate:
$\int_{-\infty}^\infty q \, \psi_n^{(\lambda_0)}(q)^2 \, dq = 0$. -/
theorem integral_mul_scaledHermiteFunction_sq {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    ∫ q : ℝ, q * scaledHermiteFunction lam0 n q ^ 2 = 0 := by
  have hfn : (fun q : ℝ ↦ q * scaledHermiteFunction lam0 n q ^ 2) =
      fun q : ℝ ↦
        (q / lam0) * TauCeti.hermiteFunction n (q / lam0) *
          TauCeti.hermiteFunction n (q / lam0) := by
    ext q
    rw [scaledHermiteFunction_def, mul_pow, inv_pow, Real.sq_sqrt hlam.le]
    field_simp [hlam.ne']
  rw [hfn, Measure.integral_comp_div (fun x ↦ x * TauCeti.hermiteFunction n x *
    TauCeti.hermiteFunction n x) lam0, smul_eq_mul, integral_mul_hermiteFunction_mul n n]
  rcases n with _ | n
  · simp
  · simp

/-- Second-moment position integral in the $n$-th scaled eigenstate:
$\int_{-\infty}^\infty q^2 \, \psi_n^{(\lambda_0)}(q)^2 \, dq = (n + 1/2)\lambda_0^2$. -/
theorem integral_sq_mul_scaledHermiteFunction_sq {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    ∫ q : ℝ, q ^ 2 * scaledHermiteFunction lam0 n q ^ 2 = ((n : ℝ) + 1 / 2) * lam0 ^ 2 := by
  have hfn : (fun q : ℝ ↦ q ^ 2 * scaledHermiteFunction lam0 n q ^ 2) =
      fun q : ℝ ↦ lam0 *
        ((q / lam0) * TauCeti.hermiteFunction n (q / lam0)) ^ 2 := by
    ext q
    rw [scaledHermiteFunction_def, mul_pow, inv_pow, Real.sq_sqrt hlam.le]
    field_simp [hlam.ne']
  rw [hfn, integral_const_mul, Measure.integral_comp_div
    (fun x : ℝ ↦ (x * TauCeti.hermiteFunction n x) ^ 2) lam0, smul_eq_mul, abs_of_pos hlam]
  have hsq : (fun x : ℝ ↦ (x * TauCeti.hermiteFunction n x) ^ 2) =
      fun x : ℝ ↦
        ((((n : ℝ) + 1) / 2) *
            (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n + 1) x) +
          2 * Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt ((n : ℝ) / 2) *
            (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n - 1) x)) +
          ((n : ℝ) / 2) *
            (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n - 1) x) := by
    ext x
    rw [TauCeti.mul_hermiteFunction, add_sq, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hi1 : Integrable (fun x : ℝ ↦ (((n : ℝ) + 1) / 2) *
      (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n + 1) x)) :=
    ((TauCeti.memLp_two_hermiteFunction (n + 1)).integrable_mul
      (TauCeti.memLp_two_hermiteFunction (n + 1))).const_mul _
  have hi2 : Integrable (fun x : ℝ ↦ 2 * Real.sqrt (((n : ℝ) + 1) / 2) *
      Real.sqrt ((n : ℝ) / 2) *
      (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n - 1) x)) :=
    ((TauCeti.memLp_two_hermiteFunction (n + 1)).integrable_mul
      (TauCeti.memLp_two_hermiteFunction (n - 1))).const_mul _
  have hi3 : Integrable (fun x : ℝ ↦ ((n : ℝ) / 2) *
      (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n - 1) x)) :=
    ((TauCeti.memLp_two_hermiteFunction (n - 1)).integrable_mul
      (TauCeti.memLp_two_hermiteFunction (n - 1))).const_mul _
  have hi12 : Integrable (fun x : ℝ ↦
      (((n : ℝ) + 1) / 2) *
          (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n + 1) x) +
        2 * Real.sqrt (((n : ℝ) + 1) / 2) * Real.sqrt ((n : ℝ) / 2) *
          (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n - 1) x)) :=
    hi1.add hi2
  rw [hsq, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction (n + 1) (n + 1),
    TauCeti.integral_hermiteFunction_mul_hermiteFunction (n + 1) (n - 1),
    TauCeti.integral_hermiteFunction_mul_hermiteFunction (n - 1) (n - 1)]
  have hne : n + 1 ≠ n - 1 := by omega
  simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero]
  rcases n with _ | n
  · simp; ring
  · simp; ring

lemma integrable_scaledHermiteFunction_mul (lam0 : ℝ) (m n : ℕ) :
    Integrable (fun q : ℝ ↦ scaledHermiteFunction lam0 m q * scaledHermiteFunction lam0 n q) := by
  by_cases hlam : lam0 = 0
  · subst hlam
    simp only [scaledHermiteFunction_def, Real.sqrt_zero, inv_zero, zero_mul, mul_zero]
    exact integrable_zero _ _ _
  have hfn : (fun q : ℝ ↦ scaledHermiteFunction lam0 m q * scaledHermiteFunction lam0 n q) =
      fun q : ℝ ↦ (Real.sqrt lam0)⁻¹ ^ 2 *
        (TauCeti.hermiteFunction m (q / lam0) * TauCeti.hermiteFunction n (q / lam0)) := by
    ext q; rw [scaledHermiteFunction_def, scaledHermiteFunction_def]; ring
  rw [hfn]
  have hint := (TauCeti.memLp_two_hermiteFunction m).integrable_mul
    (TauCeti.memLp_two_hermiteFunction n)
  exact ((integrable_comp_div_iff (fun x ↦
    TauCeti.hermiteFunction m x * TauCeti.hermiteFunction n x) hlam).mpr hint).const_mul _

lemma memLp_two_scaledHermiteFunction (lam0 : ℝ) (n : ℕ) :
    MemLp (fun q : ℝ ↦ (scaledHermiteFunction lam0 n q : ℂ)) 2 (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun q : ℝ ↦ (scaledHermiteFunction lam0 n q : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_scaledHermiteFunction lam0 n)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hnorm : (fun q : ℝ ↦ ‖(scaledHermiteFunction lam0 n q : ℂ)‖ ^ 2) =
      fun q : ℝ ↦ scaledHermiteFunction lam0 n q * scaledHermiteFunction lam0 n q := by
    ext q; simp [sq]
  rw [hnorm]
  exact integrable_scaledHermiteFunction_mul lam0 n n

/-! ### 3. Unitary Dilation Equivalence and Scaled Hilbert Basis on $L^2(\mathbb{R}; \mathbb{C})$ -/

private lemma qmp_div_const {c : ℝ} (hc : c ≠ 0) :
    MeasureTheory.QuasiMeasurePreserving (fun q : ℝ ↦ q / c)
      (volume : Measure ℝ) (volume : Measure ℝ) := by
  simpa [div_eq_inv_mul, smul_eq_mul] using
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)

private lemma dilation_memLp {c : ℝ} (hc : 0 < c) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun q : ℝ ↦ (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * f (q / c)) 2 (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun q : ℝ ↦ (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * f (q / c)) volume :=
    aestronglyMeasurable_const.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_div_const hc.ne'))
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hsq : (fun q : ℝ ↦ ‖(((Real.sqrt c)⁻¹ : ℝ) : ℂ) * f (q / c)‖ ^ 2) =
      fun q : ℝ ↦ c⁻¹ * ‖(f : ℝ → ℂ) (q / c)‖ ^ 2 := by
    ext q
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, Real.sq_sqrt hc.le]
  rw [hsq]
  have hint_f : Integrable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  exact ((integrable_comp_div_iff (fun x ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) hc.ne').mpr hint_f).const_mul _

private def dilationLinearMap {c : ℝ} (hc : 0 < c) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := (dilation_memLp hc f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(dilation_memLp hc (f + g)).coeFn_toLp,
      Lp.coeFn_add ((dilation_memLp hc f).toLp _) ((dilation_memLp hc g).toLp _),
      (dilation_memLp hc f).coeFn_toLp, (dilation_memLp hc g).coeFn_toLp,
      (qmp_div_const hc.ne').ae_eq_comp (Lp.coeFn_add f g)] with q h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    have h5' : (f + g : Lp ℂ 2 volume) (q / c) = f (q / c) + g (q / c) := h5
    rw [h5', mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(dilation_memLp hc (a • f)).coeFn_toLp,
      Lp.coeFn_smul a ((dilation_memLp hc f).toLp _),
      (dilation_memLp hc f).coeFn_toLp,
      (qmp_div_const hc.ne').ae_eq_comp (Lp.coeFn_smul a f)] with q h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
    have h4' : (a • f : Lp ℂ 2 volume) (q / c) = a * f (q / c) := h4
    rw [h4']; ring

private lemma dilationLinearMap_comp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    dilationLinearMap ha (dilationLinearMap hb f) = f := by
  apply Lp.ext
  have hmul : (((Real.sqrt a)⁻¹ : ℝ) : ℂ) * (((Real.sqrt b)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul ha.le, hab, Real.sqrt_one, inv_one,
      Complex.ofReal_one]
  filter_upwards [(dilation_memLp ha (dilationLinearMap hb f)).coeFn_toLp,
    (qmp_div_const ha.ne').ae_eq_comp (dilation_memLp hb f).coeFn_toLp] with q h1 h2
  have h1' : ((dilationLinearMap ha (dilationLinearMap hb f) : Lp ℂ 2 volume) : ℝ → ℂ) q =
      (((Real.sqrt a)⁻¹ : ℝ) : ℂ) * (dilationLinearMap hb f : ℝ → ℂ) (q / a) := h1
  have h2' : (dilationLinearMap hb f : ℝ → ℂ) (q / a) =
      (((Real.sqrt b)⁻¹ : ℝ) : ℂ) * (f : ℝ → ℂ) (q / a / b) := h2
  rw [h1', h2', ← mul_assoc, hmul, one_mul, div_div, hab, div_one]

private lemma l2_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ q : ℝ, ‖(g : ℝ → ℂ) q‖ ^ 2 := by
  calc ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    _ = Complex.re (∫ q : ℝ, ⟪(g : ℝ → ℂ) q, (g : ℝ → ℂ) q⟫_ℂ) := by rw [L2.inner_def]; rfl
    _ = Complex.re (∫ q : ℝ, ((‖(g : ℝ → ℂ) q‖ ^ 2 : ℝ) : ℂ)) := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
    _ = Complex.re ((((∫ q : ℝ, ‖(g : ℝ → ℂ) q‖ ^ 2 : ℝ) : ℂ))) := by
        congr 1
        exact integral_ofReal (𝕜 := ℂ) (f := fun q : ℝ ↦ ‖(g : ℝ → ℂ) q‖ ^ 2)
    _ = ∫ q : ℝ, ‖(g : ℝ → ℂ) q‖ ^ 2 := Complex.ofReal_re _

/-- Unitary spatial dilation equivalence `f ↦ (q ↦ λ₀⁻¹/² f (q / λ₀))` on
`Lp ℂ 2 (volume : Measure ℝ)` for `0 < λ₀`. -/
def dilationEquiv (lam0 : ℝ) (hlam : 0 < lam0) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearEquiv :=
    { toLinearMap := dilationLinearMap hlam
      invFun := dilationLinearMap (inv_pos.mpr hlam)
      left_inv := dilationLinearMap_comp (inv_pos.mpr hlam) hlam (inv_mul_cancel₀ hlam.ne')
      right_inv := dilationLinearMap_comp hlam (inv_pos.mpr hlam) (mul_inv_cancel₀ hlam.ne') }
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖dilationLinearMap hlam f‖ ^ 2 = ‖f‖ ^ 2
    rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
    have hcongr : ∫ q : ℝ, ‖((dilationLinearMap hlam f : Lp ℂ 2 volume) : ℝ → ℂ) q‖ ^ 2 =
        ∫ q : ℝ, lam0⁻¹ * ‖(f : ℝ → ℂ) (q / lam0)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(dilation_memLp hlam f).coeFn_toLp] with q hq
      have hq' : ((dilationLinearMap hlam f : Lp ℂ 2 volume) : ℝ → ℂ) q =
          (((Real.sqrt lam0)⁻¹ : ℝ) : ℂ) * (f : ℝ → ℂ) (q / lam0) := hq
      rw [hq', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt hlam.le]
    rw [hcongr, integral_const_mul,
      Measure.integral_comp_div (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) lam0,
      abs_of_pos hlam, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]

lemma coeFn_dilationEquiv_ae {lam0 : ℝ} (hlam : 0 < lam0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ((dilationEquiv lam0 hlam f : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun q ↦ (((Real.sqrt lam0)⁻¹ : ℝ) : ℂ) * f (q / lam0) :=
  (dilation_memLp hlam f).coeFn_toLp

/-- Scaled orthonormal Hermite Hilbert basis `|n⟩` of `Lp ℂ 2 (volume : Measure ℝ)` for scale
`0 < λ₀`. -/
def scaledHermiteHilbertBasis (lam0 : ℝ) (hlam : 0 < lam0) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (TauCeti.hermiteHilbertBasis ℂ).mapₗᵢ (dilationEquiv lam0 hlam)

/-- The $n$-th normalized energy eigenstate `|n⟩` in `Lp ℂ 2 (volume : Measure ℝ)` for length
scale `0 < λ₀`. -/
def scaledHermiteEigenstate (lam0 : ℝ) (hlam : 0 < lam0) (n : ℕ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  scaledHermiteHilbertBasis lam0 hlam n

/-- Definitional unfolding of `scaledHermiteEigenstate`. -/
theorem scaledHermiteEigenstate_def (lam0 : ℝ) (hlam : 0 < lam0) (n : ℕ) :
    scaledHermiteEigenstate lam0 hlam n = scaledHermiteHilbertBasis lam0 hlam n := by rfl

lemma coeFn_scaledHermiteEigenstate_ae {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    ((scaledHermiteEigenstate lam0 hlam n : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun q ↦ (scaledHermiteFunction lam0 n q : ℂ) := by
  have h1 : scaledHermiteEigenstate lam0 hlam n =
      dilationEquiv lam0 hlam (TauCeti.hermiteFunctionLp ℂ n) := by
    rw [scaledHermiteEigenstate_def, scaledHermiteHilbertBasis, HilbertBasis.mapₗᵢ_apply,
      TauCeti.coe_hermiteHilbertBasis]
  rw [h1]
  filter_upwards [coeFn_dilationEquiv_ae hlam (TauCeti.hermiteFunctionLp ℂ n),
    (qmp_div_const hlam.ne').ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n)]
    with q hq1 hq2
  have hq2' : ((TauCeti.hermiteFunctionLp ℂ n : Lp ℂ 2 volume) : ℝ → ℂ) (q / lam0) =
      ((TauCeti.hermiteFunction n (q / lam0) : ℝ) : ℂ) := hq2
  rw [hq1, hq2', scaledHermiteFunction_def, Complex.ofReal_mul]

lemma norm_scaledHermiteEigenstate {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    ‖scaledHermiteEigenstate lam0 hlam n‖ = 1 :=
  (scaledHermiteHilbertBasis lam0 hlam).orthonormal.1 n

lemma scaledHermiteEigenstate_ne_zero {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    scaledHermiteEigenstate lam0 hlam n ≠ 0 := by
  intro h
  have h1 := congrArg norm h
  rw [norm_scaledHermiteEigenstate hlam n, norm_zero] at h1
  norm_num at h1

end Papers.arxiv_2306_02695

end
