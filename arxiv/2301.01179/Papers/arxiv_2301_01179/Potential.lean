module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Michael J. Carley, "A Fast Multipole Method for axisymmetric
domains", arXiv:2301.01179 (2023), https://arxiv.org/abs/2301.01179v1. Original
paper copyright (c) 2023 Michael J. Carley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ToroidalLegendre.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import PaperLib.Analysis.SpecialFunctions.ToroidalLegendre.Asymptotics
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-!
# Cylindrical Ring Potentials, Modal Green's Functions, and Cohl-Tohline Expansion

This module formalizes the axisymmetric potential analysis from Section 2 and the first part of
Appendix A of Michael J. Carley, "A Fast Multipole Method for axisymmetric domains"
(`arXiv:2301.01179`). Specifically, it embeds cylindrical coordinates `(r, θ, z)` into
three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`, relates the three-dimensional
Newtonian kernel to cylindrical distance, defines finite azimuthal ring sources and their 3D
potentials, characterizes real-valued ring sources via conjugate symmetry of Fourier modes,
establishes the modal Green's function decomposition and Cohl-Tohline Fourier expansion in terms of
half-integer toroidal Legendre functions `Real.legendreQHalf`, and proves the modal Green's
function symmetries, axial translation invariance, radial scaling law, and multi-ring modal
summation formula.

## Main declarations

* `Papers.arxiv_2301_01179.cylPoint`, `Papers.arxiv_2301_01179.dist_sq_cylPoint`,
  `Papers.arxiv_2301_01179.newtonianKernel_cylPoint_eq`: cylindrical embedding into
  `EuclideanSpace ℝ (Fin 3)`, squared Euclidean distance, and 3D Newtonian kernel formula.
* `Papers.arxiv_2301_01179.ringSource`,
  `Papers.arxiv_2301_01179.ringSource_im_eq_zero_of_conj_symm`,
  `Papers.arxiv_2301_01179.conj_symm_of_ringSource_im_eq_zero`: finite Fourier ring source and
  characterization of real-valued sources by conjugate symmetry `S (-n) = starRingEnd ℂ (S n)`.
* `Papers.arxiv_2301_01179.ringPotential`, `Papers.arxiv_2301_01179.modalGreens`,
  `Papers.arxiv_2301_01179.modalGreens_coe_eq_integral_exp`,
  `Papers.arxiv_2301_01179.ringPotential_eq_fourier_sum`,
  `Papers.arxiv_2301_01179.ringPotential_im_eq_zero_of_conj_symm`: 3D ring potential, modal
  Green's
  function, exponential integral representation, and Fourier mode expansion.
* `Papers.arxiv_2301_01179.ringPotential_ne_neg_exp_fourier_sum_witness`,
  `Papers.arxiv_2301_01179.ringPotential_ne_line255_witness`: concrete refutation of the
  intermediate
  sign slip `exp (-I * n * θ)` on line 255 of `carley2023.tex`.
* `Papers.arxiv_2301_01179.toroidalChi`, `Papers.arxiv_2301_01179.one_lt_toroidalChi_iff`,
  `Papers.arxiv_2301_01179.modalGreens_eq_legendreQHalf`,
  `Papers.arxiv_2301_01179.modalGreens_pos`,
  `Papers.arxiv_2301_01179.hasSum_inv_dist_cohlTohline`: toroidal parameter `χ`, identification
  with
  `Real.legendreQHalf n χ / (2 * π * √(r * r₁))`, strict positivity, and pointwise convergent
  Cohl-Tohline Fourier series for `1 / R`.
* `Papers.arxiv_2301_01179.modalGreens_neg`, `Papers.arxiv_2301_01179.modalGreens_comm`,
  `Papers.arxiv_2301_01179.modalGreens_neg_x`, `Papers.arxiv_2301_01179.modalGreens_scale`,
  `Papers.arxiv_2301_01179.directModalField`,
  `Papers.arxiv_2301_01179.sum_ringPotential_eq_fourier_directModalField`:
  modal Green's function symmetries, coordinate scaling invariance, and discrete multi-ring sum.

## Source correspondence

* `carley2023.tex` (`arXiv:2301.01179`):
  -  (lines 228-308): cylindrical ring source ,
    ring potential , modal Green's function ,
    and multi-ring modal summation .
  -  (line 679): homogeneous coordinate scaling of the modal Green's
    function of degree `-1`.
  -  (lines 951-979): modal Green's function ,
    Cohl-Tohline Fourier expansion , and Legendre identity
    .

## Formalization notes

* In `carley2023.tex` (`arXiv:2301.01179`), line 246 writes `r_{i}^{2}` in place of `r_{1}^{2}`
  for the single-ring radius in `R^{2}`; line 238 writes `\phi(r, z)` omitting `\theta`; and the
  intermediate display on line 255 prints `S^{(n)} \E^{-\I n \theta}` in place of
  `S^{(n)} \E^{\I n \theta}` (reverted back to `\E^{\I n \theta}` in  on
  line 267). `Papers.arxiv_2301_01179.ringPotential_ne_neg_exp_fourier_sum_witness` and
  `Papers.arxiv_2301_01179.ringPotential_ne_line255_witness` refute the `-I * n * θ` sign slip on
  a real
  ring source `s(θ₁) = sin θ₁`.
-/

@[expose] public section

namespace Papers.arxiv_2301_01179

open MeasureTheory intervalIntegral PaperLib.Analysis.SpecialFunctions

/-! ### Cylindrical embedding and 3D Newtonian kernel -/

/-- Embedding of cylindrical coordinates `(r, θ, z)` into `EuclideanSpace ℝ (Fin 3)` via
`(r cos θ, r sin θ, z)`. -/
noncomputable def cylPoint (r θ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]

/-- Unfolding identity for `Papers.arxiv_2301_01179.cylPoint`. -/
theorem cylPoint_def (r θ z : ℝ) :
    cylPoint r θ z = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z] :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2301_01179.cylPoint`. -/
@[simp, grind =]
theorem cylPoint_apply (r θ z : ℝ) (i : Fin 3) :
    cylPoint r θ z i = ![r * Real.cos θ, r * Real.sin θ, z] i :=
  rfl

/-- Azimuthal `2π`-periodicity of `Papers.arxiv_2301_01179.cylPoint`. -/
@[simp, grind =]
theorem cylPoint_add_two_pi (r θ z : ℝ) :
    cylPoint r (θ + 2 * Real.pi) z = cylPoint r θ z := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Squared Euclidean distance between two points in cylindrical coordinates. -/
theorem dist_sq_cylPoint (r θ z r₁ θ₁ z₁ : ℝ) :
    ‖cylPoint r θ z - cylPoint r₁ θ₁ z₁‖ ^ 2 =
      r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁) + (z - z₁) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, cylPoint_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [Real.cos_sub]
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  linear_combination r ^ 2 * h1 + r₁ ^ 2 * h2

/-- Evaluation of the three-dimensional Newtonian kernel `TauCeti.newtonianKernel 3` on the
difference of two cylindrical points. Holds unconditionally in Lean's totalized real arithmetic
(including at coinciding points, where both sides vanish). -/
theorem newtonianKernel_cylPoint_eq (r θ z r₁ θ₁ z₁ : ℝ) :
    TauCeti.newtonianKernel 3 (cylPoint r θ z - cylPoint r₁ θ₁ z₁) =
      (4 * Real.pi *
        Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁) + (z - z₁) ^ 2))⁻¹ := by
  rw [TauCeti.newtonianKernel_three, ← Real.sqrt_sq (norm_nonneg _), dist_sq_cylPoint]

/-! ### Ring source and conjugate symmetry of real sources -/

/-- Finite Fourier expansion of an azimuthal ring source of truncation order `N`:
`s(θ₁) = ∑ n ∈ [-N, N], S n * exp (I * n * θ₁)`. -/
noncomputable def ringSource (N : ℕ) (S : ℤ → ℂ) (θ₁ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, S n * Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ))

/-- Unfolding identity for `Papers.arxiv_2301_01179.ringSource`. -/
theorem ringSource_def (N : ℕ) (S : ℤ → ℂ) (θ₁ : ℝ) :
    ringSource N S θ₁ =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, S n * Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) :=
  rfl

/-- Azimuthal `2π`-periodicity of `Papers.arxiv_2301_01179.ringSource`. -/
@[simp, grind =]
theorem ringSource_add_two_pi (N : ℕ) (S : ℤ → ℂ) (θ₁ : ℝ) :
    ringSource N S (θ₁ + 2 * Real.pi) = ringSource N S θ₁ := by
  rw [ringSource_def, ringSource_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp : Complex.exp (Complex.I * (n : ℂ) * ((θ₁ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma conj_ringSource_eq (N : ℕ) (S : ℤ → ℂ) (θ₁ : ℝ) :
    starRingEnd ℂ (ringSource N S θ₁) =
      ringSource N (fun n ↦ starRingEnd ℂ (S (-n))) θ₁ := by
  rw [ringSource_def, ringSource_def, map_sum]
  refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun b hb ↦ ⟨-b, ?_, neg_neg b⟩) (fun n _ ↦ ?_)
  · simp only [Finset.mem_Icc] at hn ⊢; omega
  · simp only [Finset.mem_Icc] at hb ⊢; omega
  · simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      map_intCast, neg_mul, Int.cast_neg, mul_neg, neg_neg]

/-- If the Fourier coefficients of a ring source satisfy conjugate symmetry
`S (-n) = starRingEnd ℂ (S n)` on `[-N, N]`, then `ringSource N S θ₁` is real-valued for every
`θ₁ : ℝ`. -/
theorem ringSource_im_eq_zero_of_conj_symm (N : ℕ) (S : ℤ → ℂ)
    (hS : ∀ n ∈ Finset.Icc (-(N : ℤ)) N, S (-n) = starRingEnd ℂ (S n)) (θ₁ : ℝ) :
    (ringSource N S θ₁).im = 0 := by
  have hconj : starRingEnd ℂ (ringSource N S θ₁) = ringSource N S θ₁ := by
    rw [conj_ringSource_eq, ringSource_def, ringSource_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hneg : -n ∈ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc] at hn ⊢; omega
    have hSn := hS (-n) hneg
    rw [neg_neg] at hSn
    rw [← hSn]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma integral_exp_int_mul_zero_two_pi (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [two_mul]
  · have hm0 : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦
            Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * (m : ℂ) * z) (Complex.I * (m : ℂ))
          (θ : ℂ) := by
        simpa using (hasDerivAt_id' (θ : ℂ)).const_mul (Complex.I * (m : ℂ))
      have hexp : HasDerivAt
          (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (Complex.I * (m : ℂ))) θ :=
        (hlin.cexp).comp_ofReal
      simpa [mul_div_cancel_right₀ _ hm0] using hexp.div_const (Complex.I * (m : ℂ))
    have hc : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
    have h2pi : Complex.exp (Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show Complex.I * (m : ℂ) * (2 * (Real.pi : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul,
      Complex.ofReal_ofNat, h2pi, sub_self]

private lemma integral_ringSource_mul_exp_neg (N : ℕ) (T : ℤ → ℂ) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) N) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ringSource N T θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
      (2 * Real.pi : ℂ) * T k := by
  have hsum_eq : (fun θ : ℝ ↦ ringSource N T θ * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        T n * Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (θ : ℂ)) := by
    ext θ
    rw [ringSource_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsum_eq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_zero_two_pi, sub_eq_zero]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro n _ hnk
      simp [hnk]
    · intro hnk
      exact (hnk hk).elim
  · intro n _
    exact (by fun_prop : Continuous fun θ : ℝ ↦
      T n * Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (θ : ℂ))).intervalIntegrable _ _

/-- Conversely, if `ringSource N S θ₁` is real-valued for all `θ₁ : ℝ`, then its Fourier
coefficients satisfy conjugate symmetry `S (-n) = starRingEnd ℂ (S n)` on `[-N, N]`. -/
theorem conj_symm_of_ringSource_im_eq_zero (N : ℕ) (S : ℤ → ℂ)
    (hIm : ∀ θ₁ : ℝ, (ringSource N S θ₁).im = 0) :
    ∀ n ∈ Finset.Icc (-(N : ℤ)) N, S (-n) = starRingEnd ℂ (S n) := by
  intro n hn
  have hfn : ∀ θ₁ : ℝ,
      ringSource N (fun k ↦ starRingEnd ℂ (S (-k))) θ₁ = ringSource N S θ₁ := by
    intro θ₁
    rw [← conj_ringSource_eq, Complex.conj_eq_iff_im.mpr (hIm θ₁)]
  have hint :
      (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          ringSource N (fun k ↦ starRingEnd ℂ (S (-k))) θ₁ *
            Complex.exp (-Complex.I * (n : ℂ) * (θ₁ : ℂ))) =
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
          ringSource N S θ₁ * Complex.exp (-Complex.I * (n : ℂ) * (θ₁ : ℂ)) := by
    congr 1 with θ₁
    rw [hfn θ₁]
  rw [integral_ringSource_mul_exp_neg N _ hn, integral_ringSource_mul_exp_neg N S hn] at hint
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos zero_lt_two Real.pi_pos).ne'
  have hconj := mul_left_cancel₀ h2pi hint
  simpa using congrArg (starRingEnd ℂ) hconj

/-! ### Ring potential and modal Green's function -/

private lemma cyl_radicand_pos {r r₁ x : ℝ} (hr : 0 ≤ r) (hr₁ : 0 ≤ r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) (θ : ℝ) :
    0 < r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ + x ^ 2 := by
  have h1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hcos : 0 ≤ 2 * r * r₁ * (1 - Real.cos θ) := by positivity
  linarith [show r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ + x ^ 2 =
    (r - r₁) ^ 2 + x ^ 2 + 2 * r * r₁ * (1 - Real.cos θ) by ring]

private lemma cyl_denom_ne_zero {r r₁ x : ℝ} (hr : 0 ≤ r) (hr₁ : 0 ≤ r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) (θ : ℝ) :
    4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ + x ^ 2) ≠ 0 := by
  have hrad := cyl_radicand_pos hr hr₁ hsep θ
  positivity

private lemma sin_int_mul_add_two_pi (n : ℤ) (θ : ℝ) :
    Real.sin ((n : ℝ) * (θ + 2 * Real.pi)) = Real.sin ((n : ℝ) * θ) := by
  rw [mul_add, Real.sin_add,
    show (n : ℝ) * (2 * Real.pi) = 2 * ((n : ℝ) * Real.pi) by ring,
    show 2 * ((n : ℝ) * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi,
    show ((2 * n : ℤ) : ℝ) * Real.pi = 2 * ((n : ℝ) * Real.pi) by push_cast; ring,
    Real.cos_two_mul, Real.cos_int_mul_pi]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show n * ((2 : ℕ) : ℤ) = (2 : ℤ) * n by ring, zpow_mul]
    norm_num
  rw [hsq]
  ring

private lemma cos_int_mul_add_two_pi (n : ℤ) (θ : ℝ) :
    Real.cos ((n : ℝ) * (θ + 2 * Real.pi)) = Real.cos ((n : ℝ) * θ) := by
  rw [mul_add, Real.cos_add,
    show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi,
    show ((2 * n : ℤ) : ℝ) * Real.pi = 2 * ((n : ℝ) * Real.pi) by push_cast; ring,
    Real.cos_two_mul, Real.cos_int_mul_pi]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, show n * ((2 : ℕ) : ℤ) = (2 : ℤ) * n by ring, zpow_mul]
    norm_num
  rw [hsq]
  ring

/-- Three-dimensional potential `ϕ(r, θ, z)` generated by a single ring source at `(r₁, z₁)`
with azimuthal Fourier expansion `ringSource N S θ₁`. -/
noncomputable def ringPotential (N : ℕ) (S : ℤ → ℂ) (r θ z r₁ z₁ : ℝ) : ℂ :=
  ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
    ringSource N S θ₁ * (TauCeti.newtonianKernel 3 (cylPoint r θ z - cylPoint r₁ θ₁ z₁) : ℂ)

/-- Unfolding identity for `Papers.arxiv_2301_01179.ringPotential`. -/
theorem ringPotential_def (N : ℕ) (S : ℤ → ℂ) (r θ z r₁ z₁ : ℝ) :
    ringPotential N S r θ z r₁ z₁ =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        ringSource N S θ₁ * (TauCeti.newtonianKernel 3 (cylPoint r θ z - cylPoint r₁ θ₁ z₁) : ℂ) :=
  rfl

/-- The modal Green's function `G^{(n)}(r, r₁, x)` defined as the cosine integral
`∫ θ₁ in 0..2π, cos(n θ₁) / (4π √(r² + r₁² - 2 r r₁ cos θ₁ + x²))`. -/
noncomputable def modalGreens (n : ℤ) (r r₁ x : ℝ) : ℝ :=
  ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
    Real.cos ((n : ℝ) * θ₁) /
      (4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2))

/-- Unfolding identity for `Papers.arxiv_2301_01179.modalGreens`. -/
theorem modalGreens_def (n : ℤ) (r r₁ x : ℝ) :
    modalGreens n r r₁ x =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((n : ℝ) * θ₁) /
          (4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2)) :=
  rfl

/-- Complex exponential integral representation of `Papers.arxiv_2301_01179.modalGreens` away from
source-field collision (`0 ≤ r`, `0 ≤ r₁`, `0 < (r - r₁)² + x²`). -/
theorem modalGreens_coe_eq_integral_exp (n : ℤ) {r r₁ x : ℝ} (hr : 0 ≤ r) (hr₁ : 0 ≤ r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    (modalGreens n r r₁ x : ℂ) =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) /
          ((4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2)) : ℂ) := by
  have hden := cyl_denom_ne_zero hr hr₁ hsep
  let gsin : ℝ → ℝ := fun θ₁ ↦
    Real.sin ((n : ℝ) * θ₁) /
      (4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2))
  have hsin_per : Function.Periodic gsin (2 * Real.pi) := fun θ₁ ↦ by
    dsimp [gsin]
    rw [sin_int_mul_add_two_pi, Real.cos_add_two_pi]
  have hsin_int : (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), gsin θ₁) = 0 := by
    have hshift : (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), gsin θ₁) =
        ∫ θ₁ in (-Real.pi)..Real.pi, gsin θ₁ := by
      simpa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        hsin_per.intervalIntegral_add_eq 0 (-Real.pi)
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) gsin
    have hodd : ∀ θ₁ : ℝ, gsin (-θ₁) = -gsin θ₁ := fun θ₁ ↦ by
      dsimp [gsin]
      rw [mul_neg, Real.sin_neg, Real.cos_neg, neg_div]
    simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hcomp
    linarith
  have h_eq : ∀ θ₁ : ℝ,
      Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) /
          ((4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2)) : ℂ) =
        ((Real.cos ((n : ℝ) * θ₁) /
            (4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2)) : ℝ) :
          ℂ) +
          Complex.I * (gsin θ₁ : ℂ) := by
    intro θ₁
    have hexp : Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) =
        (Real.cos ((n : ℝ) * θ₁) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * θ₁) : ℂ) := by
      rw [show Complex.I * (n : ℂ) * (θ₁ : ℂ) = (((n : ℝ) * θ₁ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hexp, add_div, mul_div_assoc]
    dsimp [gsin]
    push_cast
    rfl
  simp_rw [h_eq]
  have hc1 : Continuous fun θ₁ : ℝ ↦
      ((Real.cos ((n : ℝ) * θ₁) /
          (4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) hden)
  have hc2 : Continuous fun θ₁ : ℝ ↦ Complex.I * (gsin θ₁ : ℂ) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) hden))
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hsin_int, modalGreens_def]
  simp

/-- Even parity of `Papers.arxiv_2301_01179.modalGreens` in the azimuthal mode `n`. -/
@[simp, grind =]
theorem modalGreens_neg (n : ℤ) (r r₁ x : ℝ) :
    modalGreens (-n) r r₁ x = modalGreens n r r₁ x := by
  rw [modalGreens_def, modalGreens_def]
  congr 1 with θ₁
  rw [Int.cast_neg, neg_mul, Real.cos_neg]

private lemma integral_exp_div_cyl_shift (n : ℤ) {r r₁ x : ℝ} (hr : 0 ≤ r) (hr₁ : 0 ≤ r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) (θ : ℝ) :
    (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) /
          ((4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁) + x ^ 2)) :
            ℂ)) =
      (modalGreens n r r₁ x : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  let f : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.I * (n : ℂ) * ((θ - u : ℝ) : ℂ)) /
      ((4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos u + x ^ 2)) : ℂ)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun u ↦ by
    dsimp [f]
    rw [Real.cos_add_two_pi]
    congr 1
    rw [show θ - (u + 2 * Real.pi) = (θ - u) - 2 * Real.pi by ring, Complex.ofReal_sub,
      mul_sub, Complex.exp_sub,
      show Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hcomp : (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) /
          ((4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁) + x ^ 2)) :
            ℂ)) =
      ∫ u in (θ - 2 * Real.pi)..θ, f u := by
    have hs := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * Real.pi) f θ
    simpa [f, sub_zero] using hs
  have hshift : (∫ u in (θ - 2 * Real.pi)..θ, f u) = ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
    simpa [sub_add_cancel, zero_add] using hf_per.intervalIntegral_add_eq (θ - 2 * Real.pi) 0
  have hfac : (∫ u in (0 : ℝ)..(2 * Real.pi), f u) =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        ∫ u in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (u : ℂ)) /
            ((4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos u + x ^ 2)) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with u
    dsimp [f]
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hcomp, hshift, hfac, ← modalGreens_coe_eq_integral_exp (-n) hr hr₁ hsep, modalGreens_neg,
    mul_comm]

/-- Fourier modal expansion of the ring potential `Papers.arxiv_2301_01179.ringPotential` in terms
of
`Papers.arxiv_2301_01179.modalGreens` away from source-field collision. -/
theorem ringPotential_eq_fourier_sum (N : ℕ) (S : ℤ → ℂ) (r θ z r₁ z₁ : ℝ)
    (hr : 0 ≤ r) (hr₁ : 0 ≤ r₁) (hsep : 0 < (r - r₁) ^ 2 + (z - z₁) ^ 2) :
    ringPotential N S r θ z r₁ z₁ =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (S n * (modalGreens n r r₁ (z - z₁) : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  have hden : ∀ θ₁ : ℝ,
      4 * Real.pi *
          Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁) + (z - z₁) ^ 2) ≠ 0 :=
    fun θ₁ ↦ cyl_denom_ne_zero hr hr₁ hsep (θ - θ₁)
  rw [ringPotential_def]
  have hrew : (fun θ₁ : ℝ ↦ ringSource N S θ₁ *
        (TauCeti.newtonianKernel 3 (cylPoint r θ z - cylPoint r₁ θ₁ z₁) : ℂ)) =
      fun θ₁ : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        S n * (Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) /
          ((4 * Real.pi *
            Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁) + (z - z₁) ^ 2)) :
            ℂ)) := by
    ext θ₁
    rw [ringSource_def, newtonianKernel_cylPoint_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast
    rw [mul_assoc, div_eq_mul_inv]
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_exp_div_cyl_shift n hr hr₁ hsep θ,
      ← mul_assoc]
  · intro n _
    have hrad_cont : Continuous fun θ₁ : ℝ ↦
        r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁) + (z - z₁) ^ 2 := by fun_prop
    have hden_cont : Continuous fun θ₁ : ℝ ↦
        (4 * (Real.pi : ℂ)) *
          (Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁) + (z - z₁) ^ 2) : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp hrad_cont.sqrt)
    refine (Continuous.mul continuous_const (Continuous.div (by fun_prop) hden_cont
      fun θ₁ ↦ ?_)).intervalIntegrable _ _
    exact_mod_cast hden θ₁

/-- If the source Fourier coefficients satisfy conjugate symmetry on `[-N, N]`, then
`ringPotential N S r θ z r₁ z₁` is real-valued. -/
theorem ringPotential_im_eq_zero_of_conj_symm (N : ℕ) (S : ℤ → ℂ)
    (hS : ∀ n ∈ Finset.Icc (-(N : ℤ)) N, S (-n) = starRingEnd ℂ (S n))
    (r θ z r₁ z₁ : ℝ) :
    (ringPotential N S r θ z r₁ z₁).im = 0 := by
  have hreal : ∀ θ₁ : ℝ,
      ringSource N S θ₁ *
          (TauCeti.newtonianKernel 3 (cylPoint r θ z - cylPoint r₁ θ₁ z₁) : ℂ) =
        (((ringSource N S θ₁).re *
            TauCeti.newtonianKernel 3 (cylPoint r θ z - cylPoint r₁ θ₁ z₁) : ℝ) : ℂ) := by
    intro θ₁
    have him := ringSource_im_eq_zero_of_conj_symm N S hS θ₁
    apply Complex.ext
    · simp [Complex.mul_re, him]
    · simp [Complex.mul_im, him]
  rw [ringPotential_def]
  simp_rw [hreal, intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-! ### Toroidal Legendre parameter and Cohl-Tohline expansion -/

/-- Toroidal Legendre argument `χ = (r² + r₁² + x²) / (2 r r₁)`. -/
noncomputable def toroidalChi (r r₁ x : ℝ) : ℝ :=
  (r ^ 2 + r₁ ^ 2 + x ^ 2) / (2 * r * r₁)

/-- Unfolding identity for `Papers.arxiv_2301_01179.toroidalChi`. -/
theorem toroidalChi_def (r r₁ x : ℝ) :
    toroidalChi r r₁ x = (r ^ 2 + r₁ ^ 2 + x ^ 2) / (2 * r * r₁) :=
  rfl

/-- Axial sign symmetry of `Papers.arxiv_2301_01179.toroidalChi`. -/
@[simp, grind =]
theorem toroidalChi_neg_x (r r₁ x : ℝ) :
    toroidalChi r r₁ (-x) = toroidalChi r r₁ x := by
  rw [toroidalChi_def, toroidalChi_def, neg_sq]

/-- Radial symmetry of `Papers.arxiv_2301_01179.toroidalChi`. -/
theorem toroidalChi_comm (r r₁ x : ℝ) :
    toroidalChi r r₁ x = toroidalChi r₁ r x := by
  rw [toroidalChi_def, toroidalChi_def]
  ring

/-- For `r, r₁ > 0`, `1 < toroidalChi r r₁ x` holds if and only if `(r - r₁)² + x² > 0`. -/
theorem one_lt_toroidalChi_iff {r r₁ : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁) (x : ℝ) :
    1 < toroidalChi r r₁ x ↔ 0 < (r - r₁) ^ 2 + x ^ 2 := by
  have hden : 0 < 2 * r * r₁ := by positivity
  rw [toroidalChi_def, one_lt_div hden]
  constructor <;> intro h <;> linarith

/-- Identification of the modal Green's function with the half-integer toroidal Legendre function
of the second kind: `G^{(n)}(r, r₁, x) = Q_{n - 1/2}(χ) / (2π √(r r₁))`. -/
theorem modalGreens_eq_legendreQHalf (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    modalGreens n r r₁ x =
      legendreQHalf n (toroidalChi r r₁ x) / (2 * Real.pi * Real.sqrt (r * r₁)) := by
  have hden_pos : 0 < 2 * Real.pi * Real.sqrt (r * r₁) := by positivity
  have hcos_per : Function.Periodic (fun θ₁ : ℝ ↦
      Real.cos ((n : ℝ) * θ₁) /
        (4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2)))
      (2 * Real.pi) := fun θ₁ ↦ by
    dsimp only
    rw [cos_int_mul_add_two_pi, Real.cos_add_two_pi]
  rw [modalGreens_def, legendreQHalf_def,
    show (∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((n : ℝ) * θ₁) /
          (4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2))) =
      ∫ θ₁ in (-Real.pi)..Real.pi,
        Real.cos ((n : ℝ) * θ₁) /
          (4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2)) by
      simpa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        hcos_per.intervalIntegral_add_eq 0 (-Real.pi),
    ← intervalIntegral.integral_div]
  congr 1 with θ₁
  have hrad_pos := cyl_radicand_pos hr.le hr₁.le hsep θ₁
  have hrr1 : r * r₁ ≠ 0 := (mul_pos hr hr₁).ne'
  have h8 : 8 * (toroidalChi r r₁ x - Real.cos θ₁) =
      (4 / (r * r₁)) * (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2) := by
    rw [toroidalChi_def]
    field_simp
    ring
  have hsqrt : Real.sqrt (8 * (toroidalChi r r₁ x - Real.cos θ₁)) =
      (2 / Real.sqrt (r * r₁)) * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2) := by
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  have hsrr : Real.sqrt (r * r₁) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hr hr₁)).ne'
  have hsqrad : Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad_pos).ne'
  field_simp
  norm_num

/-- Strict positivity of `Papers.arxiv_2301_01179.modalGreens` for `r, r₁ > 0` and
`(r - r₁)² + x² > 0`. -/
theorem modalGreens_pos (n : ℤ) {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) :
    0 < modalGreens n r r₁ x := by
  rw [modalGreens_eq_legendreQHalf n hr hr₁ hsep]
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  exact div_pos (legendreQHalf_pos n hχ) (by positivity)

/-- Concrete witness refuting the intermediate sign slip `exp (-I * n * θ)` on line 255 of
`carley2023.tex`: for the real source `s(θ₁) = sin θ₁` (`N = 1`, `S 1 = -I/2`, `S (-1) = I/2`,
`S 0 = 0`) at `(r, θ, z) = (2, π / 2, 0)` and `(r₁, z₁) = (1, 0)`, `ringPotential` differs from
the negated-exponent Fourier sum. -/
theorem ringPotential_ne_neg_exp_fourier_sum_witness :
    let S : ℤ → ℂ := fun n ↦ if n = 1 then -Complex.I / 2 else if n = -1 then Complex.I / 2 else 0
    ringPotential 1 S 2 (Real.pi / 2) 0 1 0 ≠
      ∑ n ∈ Finset.Icc (-1 : ℤ) 1,
        (S n * (modalGreens n 2 1 (0 - 0) : ℂ)) *
          Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) := by
  intro S heq
  have htrue := ringPotential_eq_fourier_sum 1 S 2 (Real.pi / 2) 0 1 0
    (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.cast_one] at htrue
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_neg : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : S 1 = -Complex.I / 2 := by simp [S]
  have hSm1 : S (-1) = Complex.I / 2 := by simp [S]
  have hlhs : ringPotential 1 S 2 (Real.pi / 2) 0 1 0 = (modalGreens 1 2 1 0 : ℂ) := by
    rw [htrue, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have hexp_m1 : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
        -Complex.I := by
      simpa [mul_assoc] using hexp_neg
    have hexp_1 : Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
        Complex.I := by
      simpa using hexp_pos
    rw [hS0, hS1, hSm1, hexp_m1, hexp_1, sub_self, modalGreens_neg]
    ring_nf
    simp [Complex.I_sq]
  have hrhs : (∑ n ∈ Finset.Icc (-1 : ℤ) 1,
        (S n * (modalGreens n 2 1 (0 - 0) : ℂ)) *
          Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) =
      -(modalGreens 1 2 1 0 : ℂ) := by
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hexp_m1 : Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
        Complex.I := by
      simpa [neg_mul, mul_assoc] using hexp_pos
    have hexp_1 : Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) =
        -Complex.I := by
      simpa using hexp_neg
    rw [hS0, hS1, hSm1, hexp_m1, hexp_1, sub_self, modalGreens_neg]
    ring_nf
    simp [Complex.I_sq]
  rw [hlhs, hrhs] at heq
  have hzero : (2 : ℂ) * (modalGreens 1 2 1 0 : ℂ) = 0 := by
    linear_combination heq
  have hreal0 : modalGreens 1 2 1 0 = 0 := by
    rcases mul_eq_zero.mp hzero with h2 | hG
    · norm_num at h2
    · exact Complex.ofReal_eq_zero.mp hG
  have hpos := modalGreens_pos 1 (r := 2) (r₁ := 1) (x := 0)
    (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Integral form of `Papers.arxiv_2301_01179.ringPotential_ne_neg_exp_fourier_sum_witness`
matching the
intermediate display on line 255 of `carley2023.tex`. -/
theorem ringPotential_ne_line255_witness :
    let S : ℤ → ℂ := fun n ↦ if n = 1 then -Complex.I / 2 else if n = -1 then Complex.I / 2 else 0
    ringPotential 1 S 2 (Real.pi / 2) 0 1 0 ≠
      ∑ n ∈ Finset.Icc (-1 : ℤ) 1,
        S n * Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) /
              ((4 * Real.pi *
                Real.sqrt (2 ^ 2 + 1 ^ 2 - 2 * 2 * 1 * Real.cos θ₁ + (0 - 0) ^ 2)) : ℂ) := by
  intro S
  have hrew :
      (∑ n ∈ Finset.Icc (-1 : ℤ) 1,
        S n * Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) *
          ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (n : ℂ) * (θ₁ : ℂ)) /
              ((4 * Real.pi *
                Real.sqrt (2 ^ 2 + 1 ^ 2 - 2 * 2 * 1 * Real.cos θ₁ + (0 - 0) ^ 2)) : ℂ)) =
      ∑ n ∈ Finset.Icc (-1 : ℤ) 1,
        (S n * (modalGreens n 2 1 (0 - 0) : ℂ)) *
          Complex.exp (-Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← modalGreens_coe_eq_integral_exp n (r := 2) (r₁ := 1) (x := 0 - 0)
      (by norm_num) (by norm_num) (by norm_num)]
    ring
  rw [hrew]
  exact ringPotential_ne_neg_exp_fourier_sum_witness

/-- Pointwise Cohl-Tohline Fourier series expansion of the inverse cylindrical distance `1 / R`
in terms of half-integer toroidal Legendre functions `legendreQHalf`. -/
theorem hasSum_inv_dist_cohlTohline {r r₁ x : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hsep : 0 < (r - r₁) ^ 2 + x ^ 2) (θ θ₁ : ℝ) :
    HasSum
      (fun m : ℤ ↦
        Complex.exp (Complex.I * (m : ℂ) * ((θ - θ₁ : ℝ) : ℂ)) *
          (legendreQHalf m (toroidalChi r r₁ x) : ℂ) /
            ((Real.pi * Real.sqrt (r * r₁) : ℝ) : ℂ))
      (((4 * Real.pi * TauCeti.newtonianKernel 3
          (cylPoint r θ x - cylPoint r₁ θ₁ 0)) : ℝ) : ℂ) := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let g : ℝ → ℂ := fun ψ ↦
    ((Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos ψ + x ^ 2))⁻¹ : ℂ)
  have hg_cont : Continuous g := by
    have hrad_cont : Continuous fun ψ : ℝ ↦
        r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos ψ + x ^ 2 := by fun_prop
    have hsqrt_cont : Continuous fun ψ : ℝ ↦
        (Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos ψ + x ^ 2) : ℂ) :=
      Complex.continuous_ofReal.comp hrad_cont.sqrt
    exact continuous_iff_continuousAt.2 fun ψ ↦ (hsqrt_cont.tendsto ψ).inv₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (cyl_radicand_pos hr.le hr₁.le hsep ψ)).ne')
  have hg_per : Function.Periodic g (2 * Real.pi) := fun ψ ↦ by
    dsimp [g]; rw [Real.cos_add_two_pi]
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hg_per.lift, continuous_coinduced_dom.mpr hg_cont⟩
  have hχ : 1 < toroidalChi r r₁ x := (one_lt_toroidalChi_iff hr hr₁ x).mpr hsep
  have hcoeff : ∀ m : ℤ, fourierCoeff F m =
      ((legendreQHalf m (toroidalChi r r₁ x) / (Real.pi * Real.sqrt (r * r₁)) : ℝ) : ℂ) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral F m (-Real.pi)]
    have h_eq : (fun ψ : ℝ ↦
          fourier (-m) (ψ : AddCircle (2 * Real.pi)) • F (ψ : AddCircle (2 * Real.pi))) =
        fun ψ : ℝ ↦ ((2 / Real.sqrt (r * r₁) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (ψ : ℂ)) /
            (Real.sqrt (8 * (toroidalChi r r₁ x - Real.cos ψ)) : ℂ)) := by
      ext ψ
      have hrr1 : r * r₁ ≠ 0 := (mul_pos hr hr₁).ne'
      have hrad_pos := cyl_radicand_pos hr.le hr₁.le hsep ψ
      have h8 : 8 * (toroidalChi r r₁ x - Real.cos ψ) =
          (4 / (r * r₁)) * (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos ψ + x ^ 2) := by
        rw [toroidalChi_def]; field_simp; ring
      have hsqrt : Real.sqrt (8 * (toroidalChi r r₁ x - Real.cos ψ)) =
          (2 / Real.sqrt (r * r₁)) *
            Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos ψ + x ^ 2) := by
        rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hfour : fourier (-m) (ψ : AddCircle (2 * Real.pi)) =
          Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (ψ : ℂ)) := by
        rw [fourier_coe_apply]
        congr 1
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (mul_pos zero_lt_two Real.pi_pos).ne'
        push_cast
        field_simp [hpi]
      have hFψ : F (ψ : AddCircle (2 * Real.pi)) = g ψ := Function.Periodic.lift_coe hg_per ψ
      rw [smul_eq_mul, hfour, hFψ, mul_div_assoc', hsqrt]
      dsimp [g]
      have hsrr : (Real.sqrt (r * r₁) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (mul_pos hr hr₁)).ne'
      have hsqrad :
          (Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos ψ + x ^ 2) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hrad_pos).ne'
      push_cast
      field_simp
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, h_eq, intervalIntegral.integral_const_mul,
      ← legendreQHalf_coe_eq_integral_exp (-m) hχ, legendreQHalf_neg]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsrr : (Real.sqrt (r * r₁) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hr hr₁)).ne'
    field_simp
    simp only [Complex.ofReal_one, one_mul]
  have hsum : Summable (fourierCoeff F) := by
    let δ : ℝ := Real.sqrt (toroidalChi r r₁ x - 1)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr hχ)
    have hχ_eq : toroidalChi r r₁ x = 1 + δ ^ 2 := by
      dsimp [δ]; rw [Real.sq_sqrt (sub_pos.mpr hχ).le]; ring
    obtain ⟨C, hC, hbd⟩ := legendreQHalf_le_inv_sq_mul_sq
    let A : ℝ := C / (δ ^ 2 * (Real.pi * Real.sqrt (r * r₁)))
    have hMaj : Summable fun m : ℤ ↦ A * (1 / (m : ℝ) ^ 2) :=
      (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left A
    refine Summable.of_norm_bounded_eventually hMaj ?_
    have hne : ∀ᶠ m : ℤ in Filter.cofinite, m ≠ 0 :=
      Filter.eventually_cofinite.mpr (by simp)
    refine hne.mono fun m hm ↦ ?_
    rw [hcoeff m, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (legendreQHalf_nonneg m hχ) (by positivity))]
    have hmQ := hbd m hm δ hδ
    rw [← hχ_eq, mul_pow, sq_abs] at hmQ
    have hden : 0 < Real.pi * Real.sqrt (r * r₁) := by positivity
    calc legendreQHalf m (toroidalChi r r₁ x) / (Real.pi * Real.sqrt (r * r₁))
        ≤ (C / ((m : ℝ) ^ 2 * δ ^ 2)) / (Real.pi * Real.sqrt (r * r₁)) :=
          div_le_div_of_nonneg_right hmQ hden.le
      _ = A * (1 / (m : ℝ) ^ 2) := by
          dsimp [A]; ring
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum
    ((θ - θ₁ : ℝ) : AddCircle (2 * Real.pi))
  have h_lhs : (fun m : ℤ ↦
        fourierCoeff F m • fourier m ((θ - θ₁ : ℝ) : AddCircle (2 * Real.pi))) =
      fun m : ℤ ↦
        Complex.exp (Complex.I * (m : ℂ) * ((θ - θ₁ : ℝ) : ℂ)) *
          (legendreQHalf m (toroidalChi r r₁ x) : ℂ) /
            ((Real.pi * Real.sqrt (r * r₁) : ℝ) : ℂ) := by
    ext m
    rw [smul_eq_mul, hcoeff m, fourier_coe_apply]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos zero_lt_two Real.pi_pos).ne'
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((θ - θ₁ : ℝ) : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((θ - θ₁ : ℝ) : ℂ)) := by
      congr 1
      push_cast
      field_simp [hpi]
    rw [hexp]
    push_cast
    ring
  have h_rhs : F ((θ - θ₁ : ℝ) : AddCircle (2 * Real.pi)) =
      (((4 * Real.pi * TauCeti.newtonianKernel 3 (cylPoint r θ x - cylPoint r₁ θ₁ 0)) : ℝ) :
        ℂ) := by
    change hg_per.lift ((θ - θ₁ : ℝ) : AddCircle (2 * Real.pi)) = _
    rw [Function.Periodic.lift_coe hg_per]
    dsimp [g]
    have hrhs_real : 4 * Real.pi * TauCeti.newtonianKernel 3
          (cylPoint r θ x - cylPoint r₁ θ₁ 0) =
        (Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁) + x ^ 2))⁻¹ := by
      rw [newtonianKernel_cylPoint_eq, sub_zero, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    rw [hrhs_real, Complex.ofReal_inv]
  rwa [h_lhs, h_rhs] at hpt

/-! ### Symmetries, scaling, and discrete multi-ring modal sum -/

/-- Radial symmetry of `Papers.arxiv_2301_01179.modalGreens` in `(r, r₁)`. -/
theorem modalGreens_comm (n : ℤ) (r r₁ x : ℝ) :
    modalGreens n r r₁ x = modalGreens n r₁ r x := by
  rw [modalGreens_def, modalGreens_def]
  congr 1 with θ₁
  ring_nf

/-- Axial reflection symmetry of `Papers.arxiv_2301_01179.modalGreens` in `x`. -/
@[simp, grind =]
theorem modalGreens_neg_x (n : ℤ) (r r₁ x : ℝ) :
    modalGreens n r r₁ (-x) = modalGreens n r r₁ x := by
  rw [modalGreens_def, modalGreens_def]
  congr 1 with θ₁
  rw [neg_sq]

/-- Coordinate scaling invariance of `Papers.arxiv_2301_01179.modalGreens`: for `σ > 0`,
`G^{(n)}(σ r, σ r₁, σ x) = σ⁻¹ * G^{(n)}(r, r₁, x)`. -/
theorem modalGreens_scale (n : ℤ) (r r₁ x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    modalGreens n (σ * r) (σ * r₁) (σ * x) = σ⁻¹ * modalGreens n r r₁ x := by
  rw [modalGreens_def, modalGreens_def, ← intervalIntegral.integral_const_mul]
  congr 1 with θ₁
  have hsq : (σ * r) ^ 2 + (σ * r₁) ^ 2 - 2 * (σ * r) * (σ * r₁) * Real.cos θ₁ + (σ * x) ^ 2 =
      σ ^ 2 * (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le,
    show 4 * Real.pi * (σ * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2)) =
      σ * (4 * Real.pi * Real.sqrt (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos θ₁ + x ^ 2)) by ring,
    div_mul_eq_div_div, div_eq_mul_inv (Real.cos _)]
  ring

/-- Direct modal field amplitude `Φ^{(n)}(r, z)` generated by a finite family of ring sources
indexed by `i ∈ sources` at `(r_s i, z_s i)` with modal source coefficients `S_n i`. -/
noncomputable def directModalField {ι : Type*} (sources : Finset ι) (r_s z_s : ι → ℝ)
    (S_n : ι → ℂ) (n : ℤ) (r z : ℝ) : ℂ :=
  ∑ i ∈ sources, S_n i * (modalGreens n r (r_s i) (z - z_s i) : ℂ)

/-- Unfolding identity for `Papers.arxiv_2301_01179.directModalField`. -/
theorem directModalField_def {ι : Type*} (sources : Finset ι) (r_s z_s : ι → ℝ)
    (S_n : ι → ℂ) (n : ℤ) (r z : ℝ) :
    directModalField sources r_s z_s S_n n r z =
      ∑ i ∈ sources, S_n i * (modalGreens n r (r_s i) (z - z_s i) : ℂ) :=
  rfl

/-- Empty-source identity for `Papers.arxiv_2301_01179.directModalField`. -/
@[simp, grind =]
theorem directModalField_empty {ι : Type*} (r_s z_s : ι → ℝ) (S_n : ι → ℂ) (n : ℤ)
    (r z : ℝ) :
    directModalField (∅ : Finset ι) r_s z_s S_n n r z = 0 := by
  rw [directModalField_def, Finset.sum_empty]

/-- Singleton-source identity for `Papers.arxiv_2301_01179.directModalField`. -/
@[simp, grind =]
theorem directModalField_singleton {ι : Type*} (i : ι) (r_s z_s : ι → ℝ) (S_n : ι → ℂ)
    (n : ℤ) (r z : ℝ) :
    directModalField ({i} : Finset ι) r_s z_s S_n n r z =
      S_n i * (modalGreens n r (r_s i) (z - z_s i) : ℂ) := by
  rw [directModalField_def, Finset.sum_singleton]

/-- Conjugate symmetry of `Papers.arxiv_2301_01179.directModalField` when each ring's Fourier
coefficients
satisfy `S i (-n) = starRingEnd ℂ (S i n)`. -/
theorem directModalField_neg_of_conj_symm {ι : Type*} (sources : Finset ι) (r_s z_s : ι → ℝ)
    (S : ι → ℤ → ℂ) (n : ℤ) (r z : ℝ)
    (hS : ∀ i ∈ sources, S i (-n) = starRingEnd ℂ (S i n)) :
    directModalField sources r_s z_s (fun i ↦ S i (-n)) (-n) r z =
      starRingEnd ℂ (directModalField sources r_s z_s (fun i ↦ S i n) n r z) := by
  rw [directModalField_def, directModalField_def, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_mul, Complex.conj_ofReal, modalGreens_neg, hS i hi]

/-- Discrete multi-ring modal potential identity: summing the 3D ring potentials of sources
`i ∈ sources` yields the Fourier expansion whose modal amplitudes are given by
`Papers.arxiv_2301_01179.directModalField`. -/
theorem sum_ringPotential_eq_fourier_directModalField {ι : Type*} (sources : Finset ι) (N : ℕ)
    (r_s z_s : ι → ℝ) (S : ι → ℤ → ℂ) (r θ z : ℝ) (hr : 0 ≤ r)
    (hr_s : ∀ i ∈ sources, 0 ≤ r_s i)
    (hsep : ∀ i ∈ sources, 0 < (r - r_s i) ^ 2 + (z - z_s i) ^ 2) :
    ∑ i ∈ sources, ringPotential N (S i) r θ z (r_s i) (z_s i) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        directModalField sources r_s z_s (fun i ↦ S i n) n r z *
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by
  have hterms : ∀ i ∈ sources, ringPotential N (S i) r θ z (r_s i) (z_s i) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (S i n * (modalGreens n r (r_s i) (z - z_s i) : ℂ)) *
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) :=
    fun i hi ↦ ringPotential_eq_fourier_sum N (S i) r θ z (r_s i) (z_s i)
      hr (hr_s i hi) (hsep i hi)
  rw [Finset.sum_congr rfl hterms, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [directModalField_def, Finset.sum_mul]

end Papers.arxiv_2301_01179

end
