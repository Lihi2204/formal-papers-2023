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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Examples of Clifford Probability Laws (Section 5)

This module formalizes Section 5 (`Eq. (42)–(47)` and `Eq. (55)–(61)`) of Said Fahlaoui and
Hakim Monaim, *General One-dimensional Clifford Fourier Transform and Application to Probability
Theory*, `arXiv:2305.02048`:

* **Example i (`Eq. (42)–(47)`)**: Clifford algebra uniform law
  `f_X(x) = ∑ Σ, e_Σ 𝟙_{[α_Σ, β_Σ]}(x)`, its characteristic function `φ_X(t)`, moments
  `m_1`, `m_2`, and Clifford variance `σ²`.
* **Example iii (`Eq. (55)–(61)`)**: Clifford algebra exponential law
  `h_Z(x) = ∑ Σ, e_Σ λ_Σ e^{-λ_Σ x} 𝟙_{[0, +∞)}(x)`, its characteristic function `φ_Z(t)`,
  moments `m_1`, `m_2`, and Clifford variance `σ² = m_2 - m_1²` (see
  `Papers/arxiv-2305.02048/README.md`, `## Formalization Notes`, for `Eq. (61)`).
-/

public section

namespace Papers.arxiv_2305_02048

open scoped FourierTransform InnerProductSpace

private noncomputable def cliffCoordCLME {p q : ℕ} (s : Finset (Fin (p + q))) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ] ℝ :=
  ((bladeBasis p q).coord s).toContinuousLinearMap

private theorem cliffCoordCLME_apply {p q : ℕ} (s : Finset (Fin (p + q)))
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffCoordCLME s x = cliffCoord p q x s := rfl

private noncomputable def algebraMapCLME (p q : ℕ) :
    ℝ →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (Algebra.linearMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))).toContinuousLinearMap

private theorem integrable_finset_sumE {ι M : Type*} [NormedAddCommGroup M]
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

private theorem cliffCoord_blade_sum {p q : ℕ} (c : Finset (Fin (p + q)) → ℝ)
    (s : Finset (Fin (p + q))) :
    cliffCoord p q (∑ u : Finset (Fin (p + q)), c u • blade p q u) s = c s := by
  rw [← cliffCoordCLME_apply s, map_sum]
  have hsingle : ∀ u : Finset (Fin (p + q)),
      (cliffCoordCLME (p := p) (q := q) s) (c u • blade p q u) = if u = s then c u else 0 := by
    intro u
    rw [cliffCoordCLME_apply, cliffCoord_smul, cliffCoord_blade]
    split_ifs <;> ring
  simp [hsingle]

/-! ### Example i: Clifford Algebra Uniform Law (`Eq. (42)–(47)`) -/

/-- The Clifford algebra uniform law density `f_X(x) = ∑ Σ, e_Σ 𝟙_{[α_Σ, β_Σ]}(x)`
(Section 5, Example i, Eq. (42)). -/
@[expose] noncomputable def cliffUniformDensity (p q : ℕ)
    (α β : Finset (Fin (p + q)) → ℝ) (x : ℝ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  ∑ s : Finset (Fin (p + q)),
    Set.indicator (Set.Icc (α s) (β s)) (fun _ ↦ (1 : ℝ)) x • blade p q s

/-- Unfolding lemma for `cliffUniformDensity`. -/
theorem cliffUniformDensity_def (p q : ℕ)
    (α β : Finset (Fin (p + q)) → ℝ) (x : ℝ) :
    cliffUniformDensity p q α β x =
      ∑ s : Finset (Fin (p + q)),
        Set.indicator (Set.Icc (α s) (β s)) (fun _ ↦ (1 : ℝ)) x • blade p q s := rfl

@[simp]
theorem cliffCoord_cliffUniformDensity (p q : ℕ)
    (α β : Finset (Fin (p + q)) → ℝ) (x : ℝ) (s : Finset (Fin (p + q))) :
    cliffCoord p q (cliffUniformDensity p q α β x) s =
      Set.indicator (Set.Icc (α s) (β s)) (fun _ ↦ (1 : ℝ)) x :=
  cliffCoord_blade_sum _ s

private theorem integrable_pow_mul_indicator_Icc (a b : ℝ) (k : ℕ) :
    MeasureTheory.Integrable
      (fun x : ℝ ↦ x ^ k * Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) x) := by
  have heq :
      (fun x : ℝ ↦ x ^ k * Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) x) =
      Set.indicator (Set.Icc a b) (fun x : ℝ ↦ x ^ k) := by
    ext x
    by_cases hx : x ∈ Set.Icc a b <;> simp [hx]
  rw [heq]
  exact ((continuous_pow k).integrableOn_Icc).integrable_indicator measurableSet_Icc

/-- Integrability of `x^k • cliffUniformDensity p q α β x` for every `k : ℕ`. -/
theorem integrable_pow_smul_cliffUniformDensity (p q : ℕ)
    (α β : Finset (Fin (p + q)) → ℝ) (k : ℕ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • cliffUniformDensity p q α β x) := by
  have hpoint : (fun x : ℝ ↦ (x ^ k) • cliffUniformDensity p q α β x) =
      fun x : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        (x ^ k * Set.indicator (Set.Icc (α s) (β s)) (fun _ ↦ (1 : ℝ)) x) • blade p q s := by
    ext x
    rw [cliffUniformDensity_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul]
  rw [hpoint]
  exact integrable_finset_sumE Finset.univ _ fun s _ ↦
    (integrable_pow_mul_indicator_Icc (α s) (β s) k).smul_const _

/-- `cliffUniformDensity p q α β` is a Clifford algebra PDF whenever each interval `[α_Σ, β_Σ]`
has unit length `β_Σ - α_Σ = 1`. -/
theorem isCliffordPDF_cliffUniformDensity (p q : ℕ)
    {α β : Finset (Fin (p + q)) → ℝ} (hab : ∀ s, α s ≤ β s) (hlen : ∀ s, β s - α s = 1) :
    IsCliffordPDF p q (cliffUniformDensity p q α β) := by
  rw [isCliffordPDF_iff]
  intro s
  refine ⟨?_, ?_, ?_⟩
  · simpa using integrable_pow_mul_indicator_Icc (α s) (β s) 0
  · simp only [cliffCoord_cliffUniformDensity]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      Real.volume_real_Icc_of_le (hab s), smul_eq_mul, mul_one, hlen s]
  · intro x
    simp only [cliffCoord_cliffUniformDensity]
    by_cases hx : x ∈ Set.Icc (α s) (β s) <;> simp [hx]

/-- 1DCFT of the indicator `𝟙_{[a, b]}` at `t = 0` when `a ≤ b` (Example i, `t = 0` branch). -/
theorem cft1D_indicator_Icc_zero {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) {a b : ℝ} (hab : a ≤ b) :
    cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
      (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) x)) 0 =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (b - a) := by
  have hint : MeasureTheory.Integrable
      (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ))) := by
    simpa using integrable_pow_mul_indicator_Icc a b 0
  rw [cft1D_def]
  have hpoint :
      (fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) x) * cexpMu μ (x * 0)) =
      fun x : ℝ ↦ (algebraMapCLME p q) (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) x) := by
    ext x
    simp [cexpMu_zero, algebraMapCLME]
  rw [hpoint, (algebraMapCLME p q).integral_comp_comm hint,
    MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_one]
  rfl

/-- 1DCFT of the indicator `𝟙_{[a, b]}` for `t ≠ 0` when `a ≤ b` and `μ² = -1`
(Example i, `t ≠ 0` branch). -/
theorem cft1D_indicator_Icc_ne_zero {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ≠ 0) :
    cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
      (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ)) x)) t =
      ((2 / t) * Real.sin ((b - a) * (t / 2))) • cexpMu μ ((b + a) * (t / 2)) := by
  have hint : MeasureTheory.Integrable
      (Set.indicator (Set.Icc a b) (fun _ ↦ (1 : ℝ))) := by
    simpa using integrable_pow_mul_indicator_Icc a b 0
  rw [cft1D_real_eq_complexLiftMu_fourier μ hint t, Real.fourier_eq]
  have hset :
      (∫ x : ℝ, 𝐞 (-⟪x, -(t / (2 * Real.pi))⟫_ℝ) •
        (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) x) =
      ∫ x in a..b, Complex.exp (((x * t : ℝ) : ℂ) * Complex.I) := by
    have hpoint :
        (fun x : ℝ ↦ 𝐞 (-⟪x, -(t / (2 * Real.pi))⟫_ℝ) •
          (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) x) =
        Set.indicator (Set.Icc a b) (fun x : ℝ ↦ Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)) := by
      ext x
      have hang : 2 * Real.pi * -⟪x, -(t / (2 * Real.pi))⟫_ℝ = x * t := by
        rw [RCLike.inner_apply, conj_trivial]
        field_simp [Real.pi_ne_zero]
      by_cases hx : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def,
          Real.fourierChar_apply]
        have harg : ((2 * Real.pi * -⟪x, -(t / (2 * Real.pi))⟫_ℝ : ℝ) : ℂ) =
            ((x * t : ℝ) : ℂ) := congrArg (fun r : ℝ ↦ (r : ℂ)) hang
        rw [harg]
        simp
      · simp [hx]
    rw [hpoint, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have htC : (t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hprim : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ ((t : ℂ) * Complex.I)⁻¹ *
          Complex.exp (((u * t : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)) x := by
    intro x _
    have hlin : HasDerivAt (fun u : ℝ ↦ ((u * t : ℝ) : ℂ) * Complex.I)
        ((t : ℂ) * Complex.I) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      convert (h1.mul_const ((t : ℂ) * Complex.I)) using 1
      · ext u
        push_cast
        ring
      · ring
    have hexp := (Complex.hasDerivAt_exp _).comp x hlin
    convert hexp.const_mul (((t : ℂ) * Complex.I)⁻¹) using 1
    · ext u
      simp
    · field_simp [htC]
      exact (div_self (Complex.ofReal_ne_zero.mpr ht)).symm
  have hcont_int : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)) MeasureTheory.volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    fun_prop
  have hint_val :
      (∫ x in a..b, Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)) =
      ((2 / t : ℝ) : ℂ) * (Real.sin ((b - a) * (t / 2)) : ℝ) *
        Complex.exp ((((b + a) * (t / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont_int]
    have hθ₁ : ((b * t : ℝ) : ℂ) = (((b + a) * (t / 2) : ℝ) : ℂ) +
        (((b - a) * (t / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    have hθ₂ : ((a * t : ℝ) : ℂ) = (((b + a) * (t / 2) : ℝ) : ℂ) -
        (((b - a) * (t / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hθ₁, hθ₂, add_mul _ _ Complex.I, sub_mul _ _ Complex.I,
      sub_eq_add_neg (↑((b + a) * (t / 2)) * Complex.I) (↑((b - a) * (t / 2)) * Complex.I),
      Complex.exp_add, Complex.exp_add, ← neg_mul,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I]
    have hti : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    field_simp [hti, hI]
    ring_nf
  have hcast_eq :
      (∫ v : ℝ, 𝐞 (-⟪v, -(t / (2 * Real.pi))⟫_ℝ) •
        Complex.ofReal ((Set.Icc a b).indicator (fun x ↦ (1 : ℝ)) v)) =
      ∫ x : ℝ, 𝐞 (-⟪x, -(t / (2 * Real.pi))⟫_ℝ) •
        (Set.Icc a b).indicator (fun _ ↦ (1 : ℂ)) x := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc a b <;> simp [hx]
  rw [hcast_eq, hset, hint_val, complexLiftMu_mul hμ, complexLiftMu_cexp_I_mul]
  have hlift_r : ∀ r : ℝ,
      complexLiftMu μ (r : ℂ) =
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) r := by
    intro r
    simp [complexLiftMu_apply]
  rw [← Complex.ofReal_mul, hlift_r, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Characteristic function of the Clifford algebra uniform law (Example i, `t ≠ 0` branch). -/
theorem cliffCharFun_cliffUniformDensity_ne_zero {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {α β : Finset (Fin (p + q)) → ℝ} (hab : ∀ s, α s ≤ β s) {t : ℝ} (ht : t ≠ 0) :
    cliffCharFun μ (cliffUniformDensity p q α β) t =
      ∑ s : Finset (Fin (p + q)),
        ((2 / t) * Real.sin ((β s - α s) * (t / 2))) •
          (blade p q s * cexpMu μ ((β s + α s) * (t / 2))) := by
  have hint := integrable_pow_smul_cliffUniformDensity p q α β 0
  simp only [pow_zero, one_smul] at hint
  rw [cliffCharFun_eq_sum_blade μ hint t]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcoord :
      (fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (cliffCoord p q (cliffUniformDensity p q α β x) s)) =
      fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (Set.indicator (Set.Icc (α s) (β s)) (fun _ ↦ (1 : ℝ)) x) := by
    ext x
    simp
  rw [hcoord, cft1D_indicator_Icc_ne_zero hμ (hab s) ht, mul_smul_comm]

/-- Characteristic function of the Clifford algebra uniform law at `t = 0`
(Example i, `t = 0` branch). -/
theorem cliffCharFun_cliffUniformDensity_zero {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {α β : Finset (Fin (p + q)) → ℝ} (hab : ∀ s, α s ≤ β s) :
    cliffCharFun μ (cliffUniformDensity p q α β) 0 =
      ∑ s : Finset (Fin (p + q)), (β s - α s) • blade p q s := by
  have hint := integrable_pow_smul_cliffUniformDensity p q α β 0
  simp only [pow_zero, one_smul] at hint
  rw [cliffCharFun_eq_sum_blade μ hint 0]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcoord :
      (fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (cliffCoord p q (cliffUniformDensity p q α β x) s)) =
      fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (Set.indicator (Set.Icc (α s) (β s)) (fun _ ↦ (1 : ℝ)) x) := by
    ext x
    simp
  rw [hcoord, cft1D_indicator_Icc_zero μ (hab s), Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one]

/-- First moment of the Clifford algebra uniform law (Example i, Eq. (45)):
`m_1 = ∑ Σ, e_Σ (β_Σ² - α_Σ²) / 2`. -/
theorem cliffMoment_one_cliffUniformDensity (p q : ℕ)
    {α β : Finset (Fin (p + q)) → ℝ} (hab : ∀ s, α s ≤ β s) :
    cliffMoment p q (cliffUniformDensity p q α β) 1 =
      ∑ s : Finset (Fin (p + q)), ((β s ^ 2 - α s ^ 2) / 2) • blade p q s := by
  rw [cliffMoment_eq_sum_blade (integrable_pow_smul_cliffUniformDensity p q α β 1)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hpoint :
      (fun x : ℝ ↦ x ^ 1 * cliffCoord p q (cliffUniformDensity p q α β x) s) =
      Set.indicator (Set.Icc (α s) (β s)) (fun x : ℝ ↦ x) := by
    ext x
    by_cases hx : x ∈ Set.Icc (α s) (β s) <;> simp [hx]
  rw [hpoint, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab s),
    integral_id]

/-- Second moment of the Clifford algebra uniform law (Example i, Eq. (46)):
`m_2 = ∑ Σ, e_Σ (β_Σ³ - α_Σ³) / 3`. -/
theorem cliffMoment_two_cliffUniformDensity (p q : ℕ)
    {α β : Finset (Fin (p + q)) → ℝ} (hab : ∀ s, α s ≤ β s) :
    cliffMoment p q (cliffUniformDensity p q α β) 2 =
      ∑ s : Finset (Fin (p + q)), ((β s ^ 3 - α s ^ 3) / 3) • blade p q s := by
  rw [cliffMoment_eq_sum_blade (integrable_pow_smul_cliffUniformDensity p q α β 2)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hpoint :
      (fun x : ℝ ↦ x ^ 2 * cliffCoord p q (cliffUniformDensity p q α β x) s) =
      Set.indicator (Set.Icc (α s) (β s)) (fun x : ℝ ↦ x ^ 2) := by
    ext x
    by_cases hx : x ∈ Set.Icc (α s) (β s) <;> simp [hx]
  rw [hpoint, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab s),
    integral_pow]
  norm_num

/-- Variance of the Clifford algebra uniform law (Example i, Eq. (47)):
`σ² = ∑ Σ, e_Σ (β_Σ³ - α_Σ³)/3 - (∑ Σ, e_Σ (β_Σ² - α_Σ²)/2)²`. -/
theorem cliffVariance_cliffUniformDensity (p q : ℕ)
    {α β : Finset (Fin (p + q)) → ℝ} (hab : ∀ s, α s ≤ β s) :
    cliffVariance p q (cliffUniformDensity p q α β) =
      (∑ s : Finset (Fin (p + q)), ((β s ^ 3 - α s ^ 3) / 3) • blade p q s) -
        (∑ s : Finset (Fin (p + q)), ((β s ^ 2 - α s ^ 2) / 2) • blade p q s) ^ 2 := by
  rw [cliffVariance_def, cliffMoment_two_cliffUniformDensity p q hab,
    cliffMoment_one_cliffUniformDensity p q hab]

/-! ### Example iii: Clifford Algebra Exponential Law (`Eq. (55)–(61)`) -/

/-- The Clifford algebra exponential law density
`h_Z(x) = ∑ Σ, e_Σ λ_Σ e^{-λ_Σ x} 𝟙_{[0, +∞)}(x)` (Section 5, Example iii, Eq. (55)). -/
@[expose] noncomputable def cliffExponentialDensity (p q : ℕ)
    (lam : Finset (Fin (p + q)) → ℝ) (x : ℝ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  ∑ s : Finset (Fin (p + q)),
    Set.indicator (Set.Ici (0 : ℝ))
      (fun u : ℝ ↦ lam s * Real.exp (-lam s * u)) x • blade p q s

/-- Unfolding lemma for `cliffExponentialDensity`. -/
theorem cliffExponentialDensity_def (p q : ℕ)
    (lam : Finset (Fin (p + q)) → ℝ) (x : ℝ) :
    cliffExponentialDensity p q lam x =
      ∑ s : Finset (Fin (p + q)),
        Set.indicator (Set.Ici (0 : ℝ))
          (fun u : ℝ ↦ lam s * Real.exp (-lam s * u)) x • blade p q s := rfl

@[simp]
theorem cliffCoord_cliffExponentialDensity (p q : ℕ)
    (lam : Finset (Fin (p + q)) → ℝ) (x : ℝ) (s : Finset (Fin (p + q))) :
    cliffCoord p q (cliffExponentialDensity p q lam x) s =
      Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ lam s * Real.exp (-lam s * u)) x :=
  cliffCoord_blade_sum _ s

private theorem integrable_pow_mul_exp_Ioi {a : ℝ} (ha : 0 < a) (k : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-a * x)) (Set.Ioi (0 : ℝ)) := by
  have h1 := TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha
  refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp [neg_mul]

private theorem integrable_pow_mul_exp_indicator_Ici {a : ℝ} (ha : 0 < a) (k : ℕ) :
    MeasureTheory.Integrable
      (Set.indicator (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ k * Real.exp (-a * x))) := by
  have hae :
      Set.indicator (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ k * Real.exp (-a * x))
        =ᵐ[MeasureTheory.volume]
      Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ k * Real.exp (-a * x)) := by
    filter_upwards [MeasureTheory.Ioi_ae_eq_Ici (μ := MeasureTheory.volume) (a := (0 : ℝ))]
      with x hx
    by_cases h1 : x ∈ Set.Ioi (0 : ℝ)
    · have h2 : x ∈ Set.Ici (0 : ℝ) := hx.mp h1
      simp [h1, h2]
    · have h2 : x ∉ Set.Ici (0 : ℝ) := fun h ↦ h1 (hx.mpr h)
      simp [h1, h2]
  exact ((integrable_pow_mul_exp_Ioi ha k).integrable_indicator measurableSet_Ioi).congr hae.symm

private theorem tendsto_poly_mul_exp_neg_atTop {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-a * x)) Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hcomp : Filter.Tendsto (fun x : ℝ ↦ (a * x) ^ k * Real.exp (-(a * x)))
      Filter.atTop (nhds 0) :=
    h1.comp (Filter.tendsto_id.const_mul_atTop ha)
  have hscale : (fun x : ℝ ↦ x ^ k * Real.exp (-a * x)) =
      fun x : ℝ ↦ a⁻¹ ^ k * ((a * x) ^ k * Real.exp (-(a * x))) := by
    ext x
    have ha_ne : a ≠ 0 := ne_of_gt ha
    rw [mul_pow, ← mul_assoc (a⁻¹ ^ k) (a ^ k * x ^ k), ← mul_assoc (a⁻¹ ^ k) (a ^ k) (x ^ k),
      ← mul_pow a⁻¹ a k, inv_mul_cancel₀ ha_ne, one_pow, one_mul, ← neg_mul]
  rw [hscale]
  simpa using hcomp.const_mul (a⁻¹ ^ k)

private theorem integral_exp_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x)) = 1 / a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hder : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(1 / a) * Real.exp (-a * u)) (Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    convert (h1.exp).const_mul (-(1 / a)) using 1
    field_simp [ha_ne]
  have htop : Filter.Tendsto (fun u : ℝ ↦ -(1 / a) * Real.exp (-a * u)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_poly_mul_exp_neg_atTop ha 0).const_mul (-(1 / a))
  have h0 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Set.Ioi 0) := by
    simpa using integrable_pow_mul_exp_Ioi ha 0
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hder h0 htop]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

private theorem integral_mul_exp_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-a * x)) = 1 / a ^ 2 := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hder : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(u / a + 1 / a ^ 2) * Real.exp (-a * u))
        (x * Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u / a + 1 / a ^ 2)) (-(1 / a)) x := by
      convert (((hasDerivAt_id x).div_const a).add_const (1 / a ^ 2)).neg using 1
      ext u
      simp [div_eq_mul_inv]
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (Real.exp (-a * x) * (-a)) x := by
      have hl : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      exact hl.exp
    convert h1.mul h2 using 1
    field_simp [ha_ne]
    ring
  have htop : Filter.Tendsto (fun u : ℝ ↦ -(u / a + 1 / a ^ 2) * Real.exp (-a * u))
      Filter.atTop (nhds 0) := by
    have hrew : (fun u : ℝ ↦ -(u / a + 1 / a ^ 2) * Real.exp (-a * u)) =
        fun u : ℝ ↦ -(1 / a) * (u ^ 1 * Real.exp (-a * u)) +
          -(1 / a ^ 2) * (u ^ 0 * Real.exp (-a * u)) := by
      ext u
      ring
    rw [hrew]
    simpa only [mul_zero, add_zero] using
      ((tendsto_poly_mul_exp_neg_atTop ha 1).const_mul (-(1 / a))).add
        ((tendsto_poly_mul_exp_neg_atTop ha 0).const_mul (-(1 / a ^ 2)))
  have h1 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x)) (Set.Ioi 0) := by
    simpa using integrable_pow_mul_exp_Ioi ha 1
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hder h1 htop]
  simp only [zero_div, zero_add, mul_zero, Real.exp_zero, mul_one]
  ring

private theorem integral_sq_mul_exp_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-a * x)) = 2 / a ^ 3 := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hder : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / a + 2 * u / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * u))
        (x ^ 2 * Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / a + 2 * u / a ^ 2 + 2 / a ^ 3))
        (-(2 * x / a + 2 / a ^ 2)) x := by
      have hp1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / a) (2 * x / a) x := by
        convert (((hasDerivAt_id x).pow 2).div_const a) using 1
        · ext u
          simp
        · simp [div_eq_mul_inv]
      have hp2 : HasDerivAt (fun u : ℝ ↦ 2 * u / a ^ 2) (2 / a ^ 2) x := by
        convert (((hasDerivAt_id x).const_mul 2).div_const (a ^ 2)) using 1
        · ext u
          simp [div_eq_mul_inv]
        · simp [div_eq_mul_inv]
      convert ((hp1.add hp2).add_const (2 / a ^ 3)).neg using 1
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * u)) (Real.exp (-a * x) * (-a)) x := by
      have hl : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) x := by
        simpa using (hasDerivAt_id x).const_mul (-a)
      exact hl.exp
    convert h1.mul h2 using 1
    field_simp [ha_ne]
    ring
  have htop : Filter.Tendsto
      (fun u : ℝ ↦ -(u ^ 2 / a + 2 * u / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * u))
      Filter.atTop (nhds 0) := by
    have hrew : (fun u : ℝ ↦ -(u ^ 2 / a + 2 * u / a ^ 2 + 2 / a ^ 3) * Real.exp (-a * u)) =
        fun u : ℝ ↦ -(1 / a) * (u ^ 2 * Real.exp (-a * u)) +
          (-(2 / a ^ 2) * (u ^ 1 * Real.exp (-a * u)) +
            -(2 / a ^ 3) * (u ^ 0 * Real.exp (-a * u))) := by
      ext u
      ring
    rw [hrew]
    simpa only [mul_zero, add_zero] using
      ((tendsto_poly_mul_exp_neg_atTop ha 2).const_mul (-(1 / a))).add
        (((tendsto_poly_mul_exp_neg_atTop ha 1).const_mul (-(2 / a ^ 2))).add
          ((tendsto_poly_mul_exp_neg_atTop ha 0).const_mul (-(2 / a ^ 3))))
  have h2 := integrable_pow_mul_exp_Ioi ha 2
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hder h2 htop]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    zero_add, Real.exp_zero, mul_one]
  ring

/-- `cliffExponentialDensity p q lam` is a Clifford algebra PDF whenever `λ_Σ > 0` for all `Σ`. -/
theorem isCliffordPDF_cliffExponentialDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    IsCliffordPDF p q (cliffExponentialDensity p q lam) := by
  rw [isCliffordPDF_iff]
  intro s
  refine ⟨?_, ?_, ?_⟩
  · simp only [cliffCoord_cliffExponentialDensity]
    have hrew : Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ lam s * Real.exp (-lam s * u)) =
        fun u : ℝ ↦ lam s *
          Set.indicator (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 0 * Real.exp (-lam s * x)) u := by
      ext u
      by_cases hu : u ∈ Set.Ici (0 : ℝ) <;> simp [hu]
    rw [hrew]
    exact (integrable_pow_mul_exp_indicator_Ici (hlam s) 0).const_mul _
  · simp only [cliffCoord_cliffExponentialDensity]
    rw [MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul,
      integral_exp_Ioi (hlam s), mul_one_div_cancel (ne_of_gt (hlam s))]
  · intro x
    simp only [cliffCoord_cliffExponentialDensity]
    by_cases hx : x ∈ Set.Ici (0 : ℝ)
    · simp only [hx, Set.indicator_of_mem]
      exact mul_nonneg (le_of_lt (hlam s)) (Real.exp_nonneg _)
    · simp [hx]

/-- Integrability of `x^k • cliffExponentialDensity p q lam x` for every `k : ℕ`. -/
theorem integrable_pow_smul_cliffExponentialDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) (k : ℕ) :
    MeasureTheory.Integrable (fun x : ℝ ↦ (x ^ k) • cliffExponentialDensity p q lam x) := by
  have hpoint : (fun x : ℝ ↦ (x ^ k) • cliffExponentialDensity p q lam x) =
      fun x : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        (lam s * Set.indicator (Set.Ici (0 : ℝ))
          (fun u : ℝ ↦ u ^ k * Real.exp (-lam s * u)) x) • blade p q s := by
    ext x
    rw [cliffExponentialDensity_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul]
    congr 1
    by_cases hx : x ∈ Set.Ici (0 : ℝ) <;> simp [hx]; ring
  rw [hpoint]
  exact integrable_finset_sumE Finset.univ _ fun s _ ↦
    ((integrable_pow_mul_exp_indicator_Ici (hlam s) k).const_mul _).smul_const _

/-- 1DCFT of the one-sided exponential density `a e^{-a x} 𝟙_{[0, +∞)}(x)` when `a > 0`
(Example iii, Eq. (56) coordinate formula). -/
theorem cft1D_exponentialCoord {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q))
    {a : ℝ} (ha : 0 < a) (t : ℝ) :
    cft1D μ (fun x ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
      (Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ a * Real.exp (-a * u)) x)) t =
      complexLiftMu μ ((a : ℂ) / ((a : ℂ) - (t : ℂ) * Complex.I)) := by
  have hs_int : MeasureTheory.Integrable
      (Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ a * Real.exp (-a * u))) := by
    have hrew : Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ a * Real.exp (-a * u)) =
        fun u : ℝ ↦ a *
          Set.indicator (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 0 * Real.exp (-a * x)) u := by
      ext u
      by_cases hu : u ∈ Set.Ici (0 : ℝ) <;> simp [hu]
    rw [hrew]
    exact (integrable_pow_mul_exp_indicator_Ici ha 0).const_mul _
  rw [cft1D_real_eq_complexLiftMu_fourier μ hs_int t, Real.fourier_eq]
  set z : ℂ := (-(a : ℂ)) + (t : ℂ) * Complex.I
  have hz_re : z.re = -a := by simp [z]
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [hz_re] at hre
    linarith
  have hpoint :
      (fun x : ℝ ↦ 𝐞 (-⟪x, -(t / (2 * Real.pi))⟫_ℝ) •
        ((Set.indicator (Set.Ici (0 : ℝ))
          (fun u : ℝ ↦ a * Real.exp (-a * u)) x : ℝ) : ℂ)) =
      Set.indicator (Set.Ici (0 : ℝ))
        (fun x : ℝ ↦ (a : ℂ) * Complex.exp (z * (x : ℂ))) := by
    ext x
    have hang : 2 * Real.pi * -⟪x, -(t / (2 * Real.pi))⟫_ℝ = x * t := by
      rw [RCLike.inner_apply, conj_trivial]
      field_simp [Real.pi_ne_zero]
    by_cases hx : x ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul,
        Real.fourierChar_apply]
      have harg : ((2 * Real.pi * -⟪x, -(t / (2 * Real.pi))⟫_ℝ : ℝ) : ℂ) =
          ((x * t : ℝ) : ℂ) := congrArg (fun r : ℝ ↦ (r : ℂ)) hang
      rw [harg]
      push_cast
      have hexp : Complex.exp (((x * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-↑a * ↑x) = Complex.exp (z * (x : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [z]
        push_cast
        ring
      calc
        Complex.exp (↑x * ↑t * Complex.I) * (↑a * Complex.exp (-↑a * ↑x))
          = ↑a * (Complex.exp (((x * t : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-↑a * ↑x)) := by
            push_cast
            ring
        _ = ↑a * Complex.exp (z * (x : ℂ)) := by rw [hexp]
    · simp [hx]
  have hdom : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (a : ℂ) * Complex.exp (z * (x : ℂ))) (Set.Ioi (0 : ℝ)) := by
    have h0 : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ a * Real.exp (-a * x)) (Set.Ioi 0) := by
      have h := (integrable_pow_mul_exp_Ioi ha 0).const_mul a
      simp only [pow_zero, one_mul] at h
      exact h
    refine h0.norm.mono' ?_ ?_
    · have hcont : Continuous (fun x : ℝ ↦ (a : ℂ) * Complex.exp (z * (x : ℂ))) := by
        fun_prop
      exact hcont.aestronglyMeasurable.restrict
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Complex.norm_exp]
      have hre : (z * (x : ℂ)).re = -a * x := by
        simp [z, Complex.mul_re]
      rw [hre]
      exact Real.le_norm_self _
  have hder : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ (a : ℂ) * z⁻¹ * Complex.exp (z * (u : ℂ)))
        ((a : ℂ) * Complex.exp (z * (x : ℂ))) x := by
    intro x _
    have hl : HasDerivAt (fun u : ℝ ↦ z * (u : ℂ)) z x := by
      simpa using (Complex.ofRealCLM.hasDerivAt).const_mul z
    convert ((Complex.hasDerivAt_exp (z * (x : ℂ))).comp x hl).const_mul
      ((a : ℂ) * z⁻¹) using 1
    · ext u
      simp
    · field_simp [hz_ne]
  have htop : Filter.Tendsto (fun u : ℝ ↦ (a : ℂ) * z⁻¹ * Complex.exp (z * (u : ℂ)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun u : ℝ ↦ ‖(a : ℂ) * z⁻¹ * Complex.exp (z * (u : ℂ))‖) =
        fun u : ℝ ↦ (a * ‖z⁻¹‖) * (u ^ 0 * Real.exp (-a * u)) := by
      ext u
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
        Complex.norm_exp]
      have hre : (z * (u : ℂ)).re = -a * u := by
        simp [z, Complex.mul_re]
      rw [hre]
      ring
    rw [hnorm]
    simpa using (tendsto_poly_mul_exp_neg_atTop ha 0).const_mul (a * ‖z⁻¹‖)
  have hfour :
      (∫ x : ℝ, 𝐞 (-⟪x, -(t / (2 * Real.pi))⟫_ℝ) •
        ((Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ a * Real.exp (-a * u)) x : ℝ) : ℂ)) =
      (a : ℂ) / ((a : ℂ) - (t : ℂ) * Complex.I) := by
    rw [hpoint, MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi,
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hder hdom htop]
    have hdenom : (a : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
      intro h0
      apply hz_ne
      simp only [z]
      linear_combination -h0
    field_simp [hz_ne, hdenom]
    simp only [z, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  rw [show (∫ v : ℝ, 𝐞 (-⟪v, -(t / (2 * Real.pi))⟫_ℝ) •
        ↑((Set.Ici 0).indicator (fun u ↦ a * Real.exp (-a * u)) v)) =
      ∫ x : ℝ, 𝐞 (-⟪x, -(t / (2 * Real.pi))⟫_ℝ) •
        ((Set.indicator (Set.Ici (0 : ℝ))
          (fun u : ℝ ↦ a * Real.exp (-a * u)) x : ℝ) : ℂ) from rfl,
    hfour]

/-- Characteristic function of the Clifford algebra exponential law (Example iii, Eq. (56)):
`φ_Z(t) = ∑ Σ, e_Σ (λ_Σ / (λ_Σ² + t²)) (λ_Σ + t μ)`, the exact inverse of `λ_Σ - μ t` in `ℂ_μ`. -/
theorem cliffCharFun_cliffExponentialDensity {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) (t : ℝ) :
    cliffCharFun μ (cliffExponentialDensity p q lam) t =
      ∑ s : Finset (Fin (p + q)),
        (lam s / (lam s ^ 2 + t ^ 2)) •
          (blade p q s * (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (lam s) +
            t • μ)) := by
  have hpdf := isCliffordPDF_cliffExponentialDensity p q hlam
  rw [cliffCharFun_eq_sum_blade μ hpdf.integrable t]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcoord :
      (fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (cliffCoord p q (cliffExponentialDensity p q lam x) s)) =
      fun x : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ lam s * Real.exp (-lam s * u)) x) := by
    ext x
    simp
  rw [hcoord, cft1D_exponentialCoord μ (hlam s) t]
  have hden_pos : 0 < lam s ^ 2 + t ^ 2 := by positivity [hlam s]
  have hden_ne : (lam s : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast ne_of_gt hden_pos
  have hdenom : (lam s : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [hlam s]
  have hdiv : (lam s : ℂ) / ((lam s : ℂ) - (t : ℂ) * Complex.I) =
      ((lam s / (lam s ^ 2 + t ^ 2) : ℝ) : ℂ) * ((lam s : ℂ) + (t : ℂ) * Complex.I) := by
    push_cast
    field_simp [hdenom, hden_ne]
    ring_nf
    simp [Complex.I_sq]
  rw [hdiv, complexLiftMu_mul hμ]
  have hlift_r : ∀ r : ℝ,
      complexLiftMu μ (r : ℂ) =
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) r := by
    intro r
    simp [complexLiftMu_apply]
  have hlift_lin : complexLiftMu μ ((lam s : ℂ) + (t : ℂ) * Complex.I) =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (lam s) + t • μ := by
    rw [map_add, hlift_r, complexLiftMu_apply]
    simp
  rw [hlift_r, hlift_lin, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]

/-- First moment of the Clifford algebra exponential law (Example iii, Eq. (59)):
`m_1 = ∑ Σ, e_Σ / λ_Σ`. -/
theorem cliffMoment_one_cliffExponentialDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    cliffMoment p q (cliffExponentialDensity p q lam) 1 =
      ∑ s : Finset (Fin (p + q)), (1 / lam s) • blade p q s := by
  rw [cliffMoment_eq_sum_blade (integrable_pow_smul_cliffExponentialDensity p q hlam 1)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hpt :
      (fun x : ℝ ↦ x ^ 1 * cliffCoord p q (cliffExponentialDensity p q lam x) s) =
      Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ lam s * (u * Real.exp (-lam s * u))) := by
    ext x
    by_cases hx : x ∈ Set.Ici (0 : ℝ) <;> simp [hx]; ring
  rw [hpt, MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul,
    integral_mul_exp_Ioi (hlam s)]
  have hne : lam s ≠ 0 := ne_of_gt (hlam s)
  field_simp [hne]

/-- Second moment of the Clifford algebra exponential law (Example iii, Eq. (60)):
`m_2 = ∑ Σ, 2 e_Σ / λ_Σ²`. -/
theorem cliffMoment_two_cliffExponentialDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    cliffMoment p q (cliffExponentialDensity p q lam) 2 =
      ∑ s : Finset (Fin (p + q)), (2 / lam s ^ 2) • blade p q s := by
  rw [cliffMoment_eq_sum_blade (integrable_pow_smul_cliffExponentialDensity p q hlam 2)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hpt :
      (fun x : ℝ ↦ x ^ 2 * cliffCoord p q (cliffExponentialDensity p q lam x) s) =
      Set.indicator (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ lam s * (u ^ 2 * Real.exp (-lam s * u))) := by
    ext x
    by_cases hx : x ∈ Set.Ici (0 : ℝ) <;> simp [hx]; ring
  rw [hpt, MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul,
    integral_sq_mul_exp_Ioi (hlam s)]
  have hne : lam s ≠ 0 := ne_of_gt (hlam s)
  field_simp [hne]

/-- Variance of the Clifford algebra exponential law (Example iii, `Eq. (61)`; see
`Papers/arxiv-2305.02048/README.md`, `## Formalization Notes`, regarding cross-blade terms):
`σ² = (∑ Σ, 2 e_Σ / λ_Σ²) - (∑ Σ, e_Σ / λ_Σ)²`. -/
theorem cliffVariance_cliffExponentialDensity (p q : ℕ)
    {lam : Finset (Fin (p + q)) → ℝ} (hlam : ∀ s, 0 < lam s) :
    cliffVariance p q (cliffExponentialDensity p q lam) =
      (∑ s : Finset (Fin (p + q)), (2 / lam s ^ 2) • blade p q s) -
        (∑ s : Finset (Fin (p + q)), (1 / lam s) • blade p q s) ^ 2 := by
  rw [cliffVariance_def, cliffMoment_two_cliffExponentialDensity p q hlam,
    cliffMoment_one_cliffExponentialDensity p q hlam]

end Papers.arxiv_2305_02048
