module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Fahlaoui, Hakim Monaim, "General
   One-dimensional Clifford Fourier Transform and Application to Probability Theory",
   arXiv:2305.02048, https://arxiv.org/abs/2305.02048. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02048.Probability
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Clifford Algebra Gaussian Law (Section 5, Example ii)

This module formalizes Section 5, Example ii (`Eq. (48)–(54)`) of Said Fahlaoui and Hakim Monaim,
*General One-dimensional Clifford Fourier Transform and Application to Probability Theory*,
`arXiv:2305.02048`:

* `Papers.«arxiv-2305.02048».cliffGaussianDensity` and
  `Papers.«arxiv-2305.02048».isCliffordPDF_cliffGaussianDensity`: `Eq. (48)`, the Clifford
  algebra Gaussian density `g_Y(x) = ∑ Σ, e_Σ √(λ_Σ / π) e^{-λ_Σ x²}` for `λ_Σ > 0`.
* `Papers.«arxiv-2305.02048».cliffCharFun_cliffGaussianDensity`: `Eq. (49)`, its Clifford
  characteristic function `φ_Y(t) = ∑ Σ, e_Σ e^{-t² / (4λ_Σ)}`.
* `Papers.«arxiv-2305.02048».deriv_gaussianCharCoord` and
  `Papers.«arxiv-2305.02048».iteratedDeriv_two_gaussianCharCoord`: `Eq. (50)–(51)`, first and
  second derivatives of the Gaussian characteristic-function coordinates (with exponent
  `-t² / (4λ_Σ)` in `Eq. (51)`; see `Papers/arxiv-2305.02048/README.md`,
  `## Formalization Notes`).
* `Papers.«arxiv-2305.02048».cliffMoment_one_cliffGaussianDensity`,
  `Papers.«arxiv-2305.02048».cliffMoment_two_cliffGaussianDensity`, and
  `Papers.«arxiv-2305.02048».cliffVariance_cliffGaussianDensity`: `Eq. (52)–(54)`, moments
  `m_1 = 0`, `m_2 = ∑ Σ, e_Σ / (2λ_Σ)`, and variance `σ² = ∑ Σ, e_Σ / (2λ_Σ)`.
-/

public section

namespace Papers.arxiv_2305_02048

open scoped FourierTransform InnerProductSpace

private noncomputable def cliffCoordCLMG {p q : ℕ} (s : Finset (Fin (p + q))) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ] ℝ :=
  ((bladeBasis p q).coord s).toContinuousLinearMap

private theorem cliffCoordCLMG_apply {p q : ℕ} (s : Finset (Fin (p + q)))
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffCoordCLMG s x = cliffCoord p q x s := rfl

private theorem integrable_finset_sumG {ι M : Type*} [NormedAddCommGroup M]
    (s : Finset ι) (g : ι → ℝ → M) (hg : ∀ i ∈ s, MeasureTheory.Integrable (g i)) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.integrable_zero ℝ M MeasureTheory.volume
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a S)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem cliffCoord_blade_sumG {p q : ℕ} (c : Finset (Fin (p + q)) → ℝ)
    (s : Finset (Fin (p + q))) :
    cliffCoord p q (∑ u : Finset (Fin (p + q)), c u • blade p q u) s = c s := by
  rw [← cliffCoordCLMG_apply s, map_sum]
  have hsingle : ∀ u : Finset (Fin (p + q)),
      (cliffCoordCLMG (p := p) (q := q) s) (c u • blade p q u) = if u = s then c u else 0 := by
    intro u
    rw [cliffCoordCLMG_apply, cliffCoord_smul, cliffCoord_blade]
    split_ifs <;> ring
  simp [hsingle]

/-- The Clifford algebra Gaussian law density
`g_Y(x) = ∑ Σ, e_Σ √(λ_Σ / π) e^{-λ_Σ x²}` (Section 5, Example ii, Eq. (48)). -/
@[expose] noncomputable def cliffGaussianDensity (p q : ℕ)
    (lam : Finset (Fin (p + q)) → ℝ) (x : ℝ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  ∑ s : Finset (Fin (p + q)),
    (Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * x ^ 2)) • blade p q s

/-- Unfolding lemma for `cliffGaussianDensity`. -/
theorem cliffGaussianDensity_def (p q : ℕ)
    (lam : Finset (Fin (p + q)) → ℝ) (x : ℝ) :
    cliffGaussianDensity p q lam x =
      ∑ s : Finset (Fin (p + q)),
        (Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * x ^ 2)) • blade p q s := rfl

@[simp]
theorem cliffCoord_cliffGaussianDensity (p q : ℕ)
    (lam : Finset (Fin (p + q)) → ℝ) (x : ℝ) (s : Finset (Fin (p + q))) :
    cliffCoord p q (cliffGaussianDensity p q lam x) s =
      Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * x ^ 2) :=
  cliffCoord_blade_sumG _ s

private theorem integrable_pow_mul_gaussian {a : ℝ} (ha : 0 < a) (k : ℕ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-a * x ^ 2)) := by
  have h1 := integrable_rpow_mul_exp_neg_mul_sq ha
    (show (-1 : ℝ) < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [neg_mul]

/-- `cliffGaussianDensity p q lam` is a Clifford algebra PDF whenever `λ_Σ > 0` for all `Σ`. -/
theorem isCliffordPDF_cliffGaussianDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    IsCliffordPDF p q (cliffGaussianDensity p q lam) := by
  rw [isCliffordPDF_iff]
  intro s
  refine ⟨?_, ?_, ?_⟩
  · simp only [cliffCoord_cliffGaussianDensity]
    have h0 : MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (-lam s * x ^ 2)) := by
      simpa using integrable_pow_mul_gaussian (hlam s) 0
    exact h0.const_mul _
  · simp only [cliffCoord_cliffGaussianDensity]
    rw [MeasureTheory.integral_const_mul, integral_gaussian (lam s), ← Real.sqrt_mul]
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hlam_ne : lam s ≠ 0 := ne_of_gt (hlam s)
      have hprod : lam s / Real.pi * (Real.pi / lam s) = 1 := by field_simp [hpi, hlam_ne]
      rw [hprod, Real.sqrt_one]
    · exact div_nonneg (le_of_lt (hlam s)) (le_of_lt Real.pi_pos)
  · intro x
    simp only [cliffCoord_cliffGaussianDensity]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)

/-- Integrability of `x^k • cliffGaussianDensity p q lam x` for every `k : ℕ`. -/
theorem integrable_pow_smul_cliffGaussianDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) (k : ℕ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • cliffGaussianDensity p q lam x) := by
  have hpoint : (fun x : ℝ ↦ (x ^ k) • cliffGaussianDensity p q lam x) =
      fun x : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        (Real.sqrt (lam s / Real.pi) * (x ^ k * Real.exp (-lam s * x ^ 2))) • blade p q s := by
    ext x
    rw [cliffGaussianDensity_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  rw [hpoint]
  exact integrable_finset_sumG Finset.univ _ fun s _ ↦
    ((integrable_pow_mul_gaussian (hlam s) k).const_mul _).smul_const _

/-- Characteristic function of the Clifford algebra Gaussian law (Example ii, Eq. (49)):
`φ_Y(t) = ∑ Σ, e_Σ e^{-t² / (4λ_Σ)}`. -/
theorem cliffCharFun_cliffGaussianDensity {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) (t : ℝ) :
    cliffCharFun μ (cliffGaussianDensity p q lam) t =
      ∑ s : Finset (Fin (p + q)),
        Real.exp (-t ^ 2 / (4 * lam s)) • blade p q s := by
  have hpdf := isCliffordPDF_cliffGaussianDensity p q hlam
  rw [cliffCharFun_eq_sum_blade μ hpdf.integrable t]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs_int : MeasureTheory.Integrable
      (fun x : ℝ ↦ Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * x ^ 2)) := by
    simpa [cliffCoord_cliffGaussianDensity] using ((isCliffordPDF_iff _ _ _).mp hpdf s).1
  have hcoord :
      (fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (cliffCoord p q (cliffGaussianDensity p q lam x) s)) =
      fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * x ^ 2)) := by
    ext x
    simp
  rw [hcoord, cft1D_real_eq_complexLiftMu_fourier μ hs_int t, Real.fourier_eq]
  have hfg := fourierIntegral_gaussian (b := (lam s : ℂ)) (by simp [hlam s]) (t : ℂ)
  have hfour :
      (∫ x : ℝ, 𝐞 (-⟪x, -(t / (2 * Real.pi))⟫_ℝ) •
        ((Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * x ^ 2) : ℝ) : ℂ)) =
      ((Real.exp (-t ^ 2 / (4 * lam s)) : ℝ) : ℂ) := by
    have hrew :
        (fun x : ℝ ↦ 𝐞 (-⟪x, -(t / (2 * Real.pi))⟫_ℝ) •
          ((Real.sqrt (lam s / Real.pi) * Real.exp (-lam s * x ^ 2) : ℝ) : ℂ)) =
        fun x : ℝ ↦ ((Real.sqrt (lam s / Real.pi) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            Complex.exp (-(lam s : ℂ) * (x : ℂ) ^ 2)) := by
      ext x
      have hang : 2 * Real.pi * -⟪x, -(t / (2 * Real.pi))⟫_ℝ = x * t := by
        rw [RCLike.inner_apply, conj_trivial]
        field_simp [Real.pi_ne_zero]
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      have harg : ((2 * Real.pi * -⟪x, -(t / (2 * Real.pi))⟫_ℝ : ℝ) : ℂ) =
          ((x * t : ℝ) : ℂ) := congrArg (fun r : ℝ ↦ (r : ℂ)) hang
      rw [harg]
      push_cast
      rw [mul_left_comm]
      congr 1
      congr 1
      congr 1
      ring
    rw [hrew, MeasureTheory.integral_const_mul, hfg]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hlam_pos : 0 < lam s := hlam s
    have hcpow : ((Real.pi : ℂ) / (lam s : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / lam s) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (div_nonneg (le_of_lt hpi_pos) (le_of_lt hlam_pos))]
      push_cast
      rfl
    rw [hcpow, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul
      (div_nonneg (le_of_lt hlam_pos) (le_of_lt hpi_pos))]
    have hprod : lam s / Real.pi * (Real.pi / lam s) = 1 := by
      field_simp [Real.pi_ne_zero, ne_of_gt hlam_pos]
    rw [hprod, Real.sqrt_one, Complex.ofReal_one, one_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hfour]
  have hlift_r : complexLiftMu μ ((Real.exp (-t ^ 2 / (4 * lam s)) : ℝ) : ℂ) =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (Real.exp (-t ^ 2 / (4 * lam s))) := by
    rw [complexLiftMu_apply, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
  rw [hlift_r, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

private theorem hasDerivAt_gaussianCharCoord (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam)))
      (-(t / (2 * lam)) * Real.exp (-t ^ 2 / (4 * lam))) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (4 * lam)) (-(t / (2 * lam))) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t := by
      convert ((hasDerivAt_id t).pow 2).neg using 1
      · ext s
        simp
      · simp
    convert hp.div_const (4 * lam) using 1
    ring
  convert hinner.exp using 1
  ring

/-- First derivative of the Gaussian characteristic-function coordinate (Example ii, Eq. (50)):
`d/dt e^{-t² / (4λ)} = -(t / (2λ)) e^{-t² / (4λ)}`. -/
theorem deriv_gaussianCharCoord (lam t : ℝ) :
    deriv (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam))) t =
      -(t / (2 * lam)) * Real.exp (-t ^ 2 / (4 * lam)) :=
  (hasDerivAt_gaussianCharCoord lam t).deriv

/-- Second derivative of the Gaussian characteristic-function coordinate (Example ii, `Eq. (51)`;
see `Papers/arxiv-2305.02048/README.md`, `## Formalization Notes`, regarding the exponent):
`d²/dt² e^{-t² / (4λ)} = (t² / (4λ²) - 1 / (2λ)) e^{-t² / (4λ)}`. -/
theorem iteratedDeriv_two_gaussianCharCoord (lam t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam))) t =
      (t ^ 2 / (4 * lam ^ 2) - 1 / (2 * lam)) * Real.exp (-t ^ 2 / (4 * lam)) := by
  have hfun : deriv (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam))) =
      fun s : ℝ ↦ -(s / (2 * lam)) * Real.exp (-s ^ 2 / (4 * lam)) := by
    ext s
    exact deriv_gaussianCharCoord lam s
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ -(s / (2 * lam))) (-(1 / (2 * lam))) t := by
    convert ((hasDerivAt_id t).div_const (2 * lam)).neg using 1
    ext s
    simp [div_eq_mul_inv]
  have h2 := hasDerivAt_gaussianCharCoord lam t
  have hprod : HasDerivAt (fun s : ℝ ↦ -(s / (2 * lam)) * Real.exp (-s ^ 2 / (4 * lam)))
      ((t ^ 2 / (4 * lam ^ 2) - 1 / (2 * lam)) * Real.exp (-t ^ 2 / (4 * lam))) t := by
    convert h1.mul h2 using 1
    ring
  exact hprod.deriv

/-- First derivative at `0` of the Clifford Gaussian characteristic function (Example ii,
Eq. (52) intermediate step): `φ_Y'(0) = 0`. -/
theorem deriv_cliffCharFun_cliffGaussianDensity_zero {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    deriv (cliffCharFun μ (cliffGaussianDensity p q lam)) 0 = 0 := by
  have hfun : cliffCharFun μ (cliffGaussianDensity p q lam) =
      fun t : ℝ ↦ ∑ s : Finset (Fin (p + q)), Real.exp (-t ^ 2 / (4 * lam s)) • blade p q s := by
    ext t
    exact cliffCharFun_cliffGaussianDensity μ hlam t
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ s : Finset (Fin (p + q)), Real.exp (-t ^ 2 / (4 * lam s)) • blade p q s)
      (∑ s : Finset (Fin (p + q)),
        (-(0 / (2 * lam s)) * Real.exp (-0 ^ 2 / (4 * lam s))) • blade p q s) 0 :=
    HasDerivAt.fun_sum fun s _ ↦ (hasDerivAt_gaussianCharCoord (lam s) 0).smul_const (blade p q s)
  rw [hsum.deriv]
  simp

/-- Second derivative at `0` of the Clifford Gaussian characteristic function (Example ii,
Eq. (53) intermediate step): `φ_Y''(0) = ∑ Σ, -(1 / (2λ_Σ)) e_Σ`. -/
theorem iteratedDeriv_two_cliffCharFun_cliffGaussianDensity_zero {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    iteratedDeriv 2 (cliffCharFun μ (cliffGaussianDensity p q lam)) 0 =
      ∑ s : Finset (Fin (p + q)), (-(1 / (2 * lam s))) • blade p q s := by
  have hfun : cliffCharFun μ (cliffGaussianDensity p q lam) =
      fun t : ℝ ↦ ∑ s : Finset (Fin (p + q)), Real.exp (-t ^ 2 / (4 * lam s)) • blade p q s := by
    ext t
    exact cliffCharFun_cliffGaussianDensity μ hlam t
  have hder1 : deriv (cliffCharFun μ (cliffGaussianDensity p q lam)) =
      fun t : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        (-(t / (2 * lam s)) * Real.exp (-t ^ 2 / (4 * lam s))) • blade p q s := by
    ext t
    rw [hfun]
    have hsum : HasDerivAt
        (fun u : ℝ ↦ ∑ s : Finset (Fin (p + q)), Real.exp (-u ^ 2 / (4 * lam s)) • blade p q s)
        (∑ s : Finset (Fin (p + q)),
          (-(t / (2 * lam s)) * Real.exp (-t ^ 2 / (4 * lam s))) • blade p q s) t :=
      HasDerivAt.fun_sum fun s _ ↦ (hasDerivAt_gaussianCharCoord (lam s) t).smul_const (blade p q s)
    exact hsum.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hder1]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        (-(t / (2 * lam s)) * Real.exp (-t ^ 2 / (4 * lam s))) • blade p q s)
      (∑ s : Finset (Fin (p + q)),
        ((0 ^ 2 / (4 * lam s ^ 2) - 1 / (2 * lam s)) *
          Real.exp (-0 ^ 2 / (4 * lam s))) • blade p q s) 0 := by
    refine HasDerivAt.fun_sum fun s _ ↦ ?_
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u / (2 * lam s))) (-(1 / (2 * lam s))) 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).div_const (2 * lam s)).neg using 1
      ext u
      simp [div_eq_mul_inv]
    have h2 := hasDerivAt_gaussianCharCoord (lam s) 0
    convert (h1.mul h2).smul_const (blade p q s) using 1
    congr 1
    ring
  rw [hsum.deriv]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  simp

private theorem integral_mul_exp_neg_mul_sq_zero {a : ℝ} :
    (∫ x : ℝ, x * Real.exp (-a * x ^ 2)) = 0 := by
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ ↦ y * Real.exp (-a * y ^ 2)) (-1)
  have hneg : (∫ x : ℝ, (-1 * x) * Real.exp (-a * (-1 * x) ^ 2)) =
      -(∫ x : ℝ, x * Real.exp (-a * x ^ 2)) := by
    have hpt : (fun x : ℝ ↦ (-1 * x) * Real.exp (-a * (-1 * x) ^ 2)) =
        fun x : ℝ ↦ -(x * Real.exp (-a * x ^ 2)) := by
      ext x
      ring_nf
    rw [hpt, MeasureTheory.integral_neg]
  rw [hneg] at hcomp
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
  linarith

private theorem tendsto_pow_mul_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-a * x ^ 2)) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun y : ℝ ↦ y ^ k * Real.exp (-y)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have harg : Filter.Tendsto (fun x : ℝ ↦ a * x ^ 2) Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop ha ?_
    exact (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Filter.tendsto_id
  have hcomp := (hlim.comp harg).const_mul (a⁻¹ ^ k)
  have hpt :
      (fun x : ℝ ↦ a⁻¹ ^ k * ((fun y : ℝ ↦ y ^ k * Real.exp (-y)) ∘ (fun x : ℝ ↦ a * x ^ 2)) x) =
      fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-a * x ^ 2) := by
    ext x
    simp only [Function.comp_def]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    rw [mul_pow, ← mul_assoc (a⁻¹ ^ k), ← mul_assoc (a⁻¹ ^ k), ← mul_pow a⁻¹ a k,
      inv_mul_cancel₀ ha_ne, one_pow, one_mul, pow_mul, ← neg_mul]
  have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-a * x ^ 2))
      Filter.atTop (nhds 0) := by
    rw [← hpt]
    simpa only [mul_zero] using hcomp
  rcases k with _ | k
  · simpa using h0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (pow_nonneg hx _) (Real.exp_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      exact pow_le_pow_right₀ hx (by omega)

private theorem tendsto_pow_mul_exp_neg_mul_sq_atBot {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-a * x ^ 2)) Filter.atBot (nhds 0) := by
  have hcomp := (tendsto_pow_mul_exp_neg_mul_sq_atTop ha k).comp Filter.tendsto_neg_atBot_atTop
  have h1 := hcomp.const_mul ((-1 : ℝ) ^ k)
  have hpt2 :
      (fun x : ℝ ↦ (-1 : ℝ) ^ k * ((fun y : ℝ ↦ y ^ k * Real.exp (-a * y ^ 2)) ∘ Neg.neg) x) =
      fun x : ℝ ↦ x ^ k * Real.exp (-a * x ^ 2) := by
    ext x
    simp only [Function.comp_def]
    rw [neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]
  rw [hpt2] at h1
  simpa only [mul_zero] using h1

private theorem integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) = Real.sqrt (Real.pi / a) / (2 * a) := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  let F : ℝ → ℝ := fun x ↦ -(1 / (2 * a)) * x * Real.exp (-a * x ^ 2)
  let F' : ℝ → ℝ := fun x ↦ x ^ 2 * Real.exp (-a * x ^ 2) - (1 / (2 * a)) * Real.exp (-a * x ^ 2)
  have hder : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ ↦ -(1 / (2 * a)) * u) (-(1 / (2 * a))) x := by
      simpa using (hasDerivAt_id x).const_mul (-(1 / (2 * a)))
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u ^ 2))
        (Real.exp (-a * x ^ 2) * (-2 * a * x)) x := by
      have hp : HasDerivAt (fun u : ℝ ↦ -a * u ^ 2) (-2 * a * x) x := by
        convert ((hasDerivAt_id x).pow 2).const_mul (-a) using 1
        · ext u
          simp
        · simp
          ring
      exact hp.exp
    convert h1.mul h2 using 1
    dsimp only [F']
    field_simp [ha_ne]
    ring
  have h2 : MeasureTheory.Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x ^ 2)) :=
    integrable_pow_mul_gaussian ha 2
  have h0 : MeasureTheory.Integrable (fun x : ℝ ↦ (1 / (2 * a)) * Real.exp (-a * x ^ 2)) := by
    simpa using (integrable_pow_mul_gaussian ha 0).const_mul (1 / (2 * a))
  have hF'_int : MeasureTheory.Integrable F' := h2.sub h0
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hpt : F = fun x : ℝ ↦ -(1 / (2 * a)) * (x ^ 1 * Real.exp (-a * x ^ 2)) := by
      ext x
      dsimp only [F]
      ring
    rw [hpt]
    simpa only [mul_zero] using
      (tendsto_pow_mul_exp_neg_mul_sq_atTop ha 1).const_mul (-(1 / (2 * a)))
  have hbot : Filter.Tendsto F Filter.atBot (nhds 0) := by
    have hpt : F = fun x : ℝ ↦ -(1 / (2 * a)) * (x ^ 1 * Real.exp (-a * x ^ 2)) := by
      ext x
      dsimp only [F]
      ring
    rw [hpt]
    simpa only [mul_zero] using
      (tendsto_pow_mul_exp_neg_mul_sq_atBot ha 1).const_mul (-(1 / (2 * a)))
  have hibp := MeasureTheory.integral_of_hasDerivAt_of_tendsto hder hF'_int hbot htop
  rw [sub_self, MeasureTheory.integral_sub h2 h0, MeasureTheory.integral_const_mul,
    integral_gaussian a] at hibp
  have hdiv : (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) =
      1 / (2 * a) * Real.sqrt (Real.pi / a) := sub_eq_zero.mp hibp
  rw [hdiv]
  ring

/-- First moment of the Clifford algebra Gaussian law (Example ii, Eq. (52)): `m_1 = 0`. -/
theorem cliffMoment_one_cliffGaussianDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    cliffMoment p q (cliffGaussianDensity p q lam) 1 = 0 := by
  rw [cliffMoment_eq_sum_blade (integrable_pow_smul_cliffGaussianDensity p q hlam 1)]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hpt : (fun x : ℝ ↦ x ^ 1 * cliffCoord p q (cliffGaussianDensity p q lam x) s) =
      fun x : ℝ ↦ Real.sqrt (lam s / Real.pi) * (x * Real.exp (-lam s * x ^ 2)) := by
    ext x
    simp only [cliffCoord_cliffGaussianDensity, pow_one]
    ring
  rw [hpt, MeasureTheory.integral_const_mul, integral_mul_exp_neg_mul_sq_zero, mul_zero, zero_smul]

/-- Second moment of the Clifford algebra Gaussian law (Example ii, Eq. (53)):
`m_2 = ∑ Σ, e_Σ / (2λ_Σ)`. -/
theorem cliffMoment_two_cliffGaussianDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    cliffMoment p q (cliffGaussianDensity p q lam) 2 =
      ∑ s : Finset (Fin (p + q)), (1 / (2 * lam s)) • blade p q s := by
  rw [cliffMoment_eq_sum_blade (integrable_pow_smul_cliffGaussianDensity p q hlam 2)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hpt : (fun x : ℝ ↦ x ^ 2 * cliffCoord p q (cliffGaussianDensity p q lam x) s) =
      fun x : ℝ ↦ Real.sqrt (lam s / Real.pi) * (x ^ 2 * Real.exp (-lam s * x ^ 2)) := by
    ext x
    simp only [cliffCoord_cliffGaussianDensity]
    ring
  rw [hpt, MeasureTheory.integral_const_mul, integral_sq_mul_exp_neg_mul_sq (hlam s)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlam_ne : lam s ≠ 0 := ne_of_gt (hlam s)
  have hsqrt : Real.sqrt (lam s / Real.pi) * Real.sqrt (Real.pi / lam s) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg (le_of_lt (hlam s)) (le_of_lt Real.pi_pos))]
    have hprod : lam s / Real.pi * (Real.pi / lam s) = 1 := by field_simp [hpi, hlam_ne]
    rw [hprod, Real.sqrt_one]
  calc
    Real.sqrt (lam s / Real.pi) * (Real.sqrt (Real.pi / lam s) / (2 * lam s))
      = (Real.sqrt (lam s / Real.pi) * Real.sqrt (Real.pi / lam s)) / (2 * lam s) := by ring
    _ = 1 / (2 * lam s) := by rw [hsqrt]

/-- Variance of the Clifford algebra Gaussian law (Example ii, Eq. (54)):
`σ² = m_2 - m_1² = ∑ Σ, e_Σ / (2λ_Σ)`. -/
theorem cliffVariance_cliffGaussianDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    cliffVariance p q (cliffGaussianDensity p q lam) =
      ∑ s : Finset (Fin (p + q)), (1 / (2 * lam s)) • blade p q s := by
  rw [cliffVariance_def, cliffMoment_two_cliffGaussianDensity p q hlam,
    cliffMoment_one_cliffGaussianDensity p q hlam]
  simp

end Papers.arxiv_2305_02048
