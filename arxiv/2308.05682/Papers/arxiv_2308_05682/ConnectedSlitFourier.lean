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
public import Papers.arxiv_2308_05682.ConnectedSlit
import Papers.arxiv_2308_05682.SpectralResolvent
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier Transform of the Connected Cauchy Quarter-Laplacian Kernel

Evaluation of the $p$-Fourier transform of
$\mathcal{L}_{p,q}\frac{2 q \gamma}{p^2 + q^2 + 2\gamma\lambda_1 q + \gamma^2}$ for $q > 0$,
$\gamma > 0$, and $\lambda_1 \ge 1$ in Section 2.2 of Yan V. Fyodorov (`arXiv:2308.05682v1`,
line 270).

## Main declarations

- `fourierIntegral_quarterLaplacian_cauchyKernel`: proves
  $\int_{-\infty}^{\infty} e^{i p k} \mathcal{L}_{p,q}
  \frac{2q\gamma}{p^2 + q^2 + 2\gamma\lambda_1 q + \gamma^2}\,dp = \phi(k, q)$ for $q > 0$.
- `fourierIntegral_quarterLaplacian_cauchyKernel_norm`: the $(2\pi)^{-1}$-normalized version
  matching Eq. `(2.1)` (`line 177`).

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 268–271).

## Formalization notes

- Line 270 defines $\phi(k, q)$ without the $(2\pi)^{-1}$ prefactor from line 177; both
  normalizations are proved here.
-/

namespace Papers.arxiv_2308_05682

public section

private noncomputable def cauchyKernel (γ lam1 p q : ℝ) : ℝ :=
  2 * q * γ / (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2)

private noncomputable def cauchyKernelDp (γ lam1 p q : ℝ) : ℝ :=
  -4 * q * γ * p / (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2

private noncomputable def cauchyKernelDpp (γ lam1 p q : ℝ) : ℝ :=
  4 * q * γ * (3 * p ^ 2 - (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2)) /
    (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3

private noncomputable def cauchyKernelDq (γ lam1 p q : ℝ) : ℝ :=
  2 * γ * (p ^ 2 + γ ^ 2 - q ^ 2) / (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2

private noncomputable def cauchyKernelDqq (γ lam1 p q : ℝ) : ℝ :=
  2 * γ * (-2 * q * (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) -
    2 * (p ^ 2 + γ ^ 2 - q ^ 2) * (2 * q + 2 * γ * lam1)) /
    (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3

private lemma cauchy_denom_ge {γ lam1 p q : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1) (hq : 0 < q) :
    p ^ 2 + γ ^ 2 ≤ p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 := by
  have h1 : 0 ≤ q ^ 2 + 2 * γ * lam1 * q := by positivity
  linarith

private lemma cauchy_denom_pos {γ lam1 p q : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1) (hq : 0 < q) :
    0 < p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 :=
  lt_of_lt_of_le (by positivity : 0 < p ^ 2 + γ ^ 2) (cauchy_denom_ge hγ hlam1 hq)

private lemma hasDerivAt_cauchyKernel_p {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (p : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun p' ↦ cauchyKernel γ lam1 p' q) (cauchyKernelDp γ lam1 p q) p := by
  have hden : p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 ≠ 0 :=
    (cauchy_denom_pos hγ hlam1 hq).ne'
  have hd : HasDerivAt (fun p' : ℝ ↦ p' ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) (2 * p) p := by
    convert ((((hasDerivAt_pow 2 p).add_const (q ^ 2)).add_const (2 * γ * lam1 * q)).add_const
      (γ ^ 2)) using 1
    simp
  convert (hd.inv hden).const_mul (2 * q * γ) using 1
  · ext p'; simp [cauchyKernel, div_eq_mul_inv]
  · dsimp [cauchyKernelDp]; field_simp [hden]; ring

private lemma hasDerivAt_cauchyKernelDp_p {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (p : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun p' ↦ cauchyKernelDp γ lam1 p' q) (cauchyKernelDpp γ lam1 p q) p := by
  have hden : p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 ≠ 0 :=
    (cauchy_denom_pos hγ hlam1 hq).ne'
  have hnum : HasDerivAt (fun p' : ℝ ↦ -4 * q * γ * p') (-4 * q * γ) p := by
    simpa using (hasDerivAt_id p).const_mul (-4 * q * γ)
  have hden_d : HasDerivAt (fun p' : ℝ ↦ (p' ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2)
      (2 * (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) * (2 * p)) p := by
    have hd1 : HasDerivAt (fun p' : ℝ ↦ p' ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) (2 * p) p := by
      convert ((((hasDerivAt_pow 2 p).add_const (q ^ 2)).add_const (2 * γ * lam1 * q)).add_const
        (γ ^ 2)) using 1
      simp
    refine ((hasDerivAt_pow 2 (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2)).comp p hd1).congr_deriv
      ?_
    simp
  refine ((hnum.div hden_d (pow_ne_zero 2 hden)).congr_of_eventuallyEq
    (.of_forall fun p' ↦ ?_)).congr_deriv ?_
  · simp [cauchyKernelDp]
  · simp only [cauchyKernelDpp]; field_simp [hden]; ring

private lemma hasDerivAt_cauchyKernel_q {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (p : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun q' ↦ cauchyKernel γ lam1 p q') (cauchyKernelDq γ lam1 p q) q := by
  have hden : p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 ≠ 0 :=
    (cauchy_denom_pos hγ hlam1 hq).ne'
  have hnum : HasDerivAt (fun q' : ℝ ↦ 2 * q' * γ) (2 * γ) q := by
    simpa using ((hasDerivAt_id q).const_mul 2).mul_const γ
  have hden_d : HasDerivAt (fun q' : ℝ ↦ p ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2)
      (2 * q + 2 * γ * lam1) q := by
    have h1 :=
      ((hasDerivAt_pow 2 q).const_add (p ^ 2)).add ((hasDerivAt_id q).const_mul (2 * γ * lam1))
    have h2 := h1.add_const (γ ^ 2)
    refine (h2.congr_of_eventuallyEq (.of_forall fun q' ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, id_eq]
    · norm_num
  refine ((hnum.div hden_d hden).congr_of_eventuallyEq (.of_forall fun q' ↦ ?_)).congr_deriv ?_
  · simp [cauchyKernel]
  · simp only [cauchyKernelDq]; field_simp [hden]; ring

private lemma hasDerivAt_cauchyKernelDq_q {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (p : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun q' ↦ cauchyKernelDq γ lam1 p q') (cauchyKernelDqq γ lam1 p q) q := by
  have hden : p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 ≠ 0 :=
    (cauchy_denom_pos hγ hlam1 hq).ne'
  have hnum : HasDerivAt (fun q' : ℝ ↦ 2 * γ * (p ^ 2 + γ ^ 2 - q' ^ 2)) (2 * γ * (-2 * q)) q := by
    have h1 := ((hasDerivAt_const q (p ^ 2 + γ ^ 2)).sub (hasDerivAt_pow 2 q)).const_mul (2 * γ)
    convert h1 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hden_d : HasDerivAt (fun q' : ℝ ↦ (p ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2) ^ 2)
      (2 * (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) * (2 * q + 2 * γ * lam1)) q := by
    have h1 :=
      ((hasDerivAt_pow 2 q).const_add (p ^ 2)).add ((hasDerivAt_id q).const_mul (2 * γ * lam1))
    have h2 : HasDerivAt (fun q' : ℝ ↦ p ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2)
        (2 * q + 2 * γ * lam1) q := by
      refine ((h1.add_const (γ ^ 2)).congr_of_eventuallyEq (.of_forall fun q' ↦ ?_)).congr_deriv ?_
      · simp only [Pi.add_apply, id_eq]
      · norm_num
    refine ((hasDerivAt_pow 2 (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2)).comp q h2).congr_deriv
      ?_
    norm_num
  convert hnum.div hden_d (pow_ne_zero 2 hden) using 1
  · ext q'; simp [cauchyKernelDq]
  · simp only [cauchyKernelDqq]; field_simp [hden]

private lemma quarterLaplacian_cauchyKernel_eq {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (p : ℝ) {q : ℝ} (hq : 0 < q) :
    quarterLaplacian (fun p' q' ↦ 2 * q' * γ / (p' ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2))
        p q =
      (1 / 4 : ℝ) * (cauchyKernelDpp γ lam1 p q + cauchyKernelDqq γ lam1 p q) := by
  rw [quarterLaplacian_def, planarLaplacian_def]
  have hp1 : (fun p' ↦ deriv (fun p'' ↦ cauchyKernel γ lam1 p'' q) p') =
      fun p' ↦ cauchyKernelDp γ lam1 p' q :=
    funext fun p' ↦ (hasDerivAt_cauchyKernel_p hγ hlam1 p' hq).deriv
  have hq1 : (fun q' ↦ deriv (fun q'' ↦ cauchyKernel γ lam1 p q'') q') =ᶠ[nhds q]
      fun q' ↦ cauchyKernelDq γ lam1 p q' :=
    (eventually_gt_nhds hq).mono fun q' hq' ↦ (hasDerivAt_cauchyKernel_q hγ hlam1 p hq').deriv
  change (1 / 4 : ℝ) *
      (deriv (fun p' ↦ deriv (fun p'' ↦ cauchyKernel γ lam1 p'' q) p') p +
        deriv (fun q' ↦ deriv (fun q'' ↦ cauchyKernel γ lam1 p q'') q') q) = _
  rw [hp1, hq1.deriv_eq, (hasDerivAt_cauchyKernelDp_p hγ hlam1 p hq).deriv,
    (hasDerivAt_cauchyKernelDq_q hγ hlam1 p hq).deriv]

private lemma integrable_inv_add_sq_gamma {γ : ℝ} (hγ : 0 < γ) :
    MeasureTheory.Integrable (fun p : ℝ ↦ (p ^ 2 + γ ^ 2)⁻¹) := by
  have h0 := (integrable_inv_one_add_mul_sq (b := γ⁻¹) (inv_ne_zero hγ.ne')).const_mul (γ ^ 2)⁻¹
  refine h0.congr (.of_forall fun p ↦ ?_)
  dsimp only; field_simp [hγ.ne']; ring

private lemma integrable_exp_mul_I_cauchyKernel {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℝ} (hq : 0 < q) :
    MeasureTheory.Integrable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 p q : ℂ)) := by
  have hden : ∀ p : ℝ, p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 ≠ 0 :=
    fun p ↦ (cauchy_denom_pos hγ hlam1 hq).ne'
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 p q : ℂ))
      MeasureTheory.volume := by
    dsimp only [cauchyKernel]
    exact (by fun_prop (disch := exact hden) : Continuous fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((2 * q * γ / (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) : ℝ) : ℂ)).aestronglyMeasurable
  refine ((integrable_inv_add_sq_gamma hγ).const_mul (2 * q * γ)).mono' hmeas
    (.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    cauchyKernel, abs_div, abs_of_pos (by positivity : 0 < 2 * q * γ),
    abs_of_pos (cauchy_denom_pos hγ hlam1 hq)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (cauchy_denom_ge hγ hlam1 hq) |>.trans_eq (by ring)

private lemma fourierIntegral_cauchyKernel_eq {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        (cauchyKernel γ lam1 p q : ℂ)) =
      (2 * (Real.pi : ℂ) * (γ : ℂ)) * slitKernelArg γ lam1 k (q : ℂ) := by
  let a : ℝ := Real.sqrt (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2)
  have ha_sq : a ^ 2 = q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hL := fourierIntegral_lorentzian ha_pos 0 k
  have hL2 := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * ((2 * q * γ : ℝ) : ℂ) * z) hL
  have hlhs :
      ((2 * Real.pi : ℝ) : ℂ) * ((2 * q * γ : ℝ) : ℂ) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) /
            ((((p - 0) ^ 2 + a ^ 2 : ℝ) : ℂ))) =
      ∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        (cauchyKernel γ lam1 p q : ℂ) := by
    have hcoeff : ((2 * Real.pi : ℝ) : ℂ) * ((2 * q * γ : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ) =
        ((2 * q * γ : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [← mul_assoc, hcoeff, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [cauchyKernel]
    rw [sub_zero, ha_sq, Complex.ofReal_div]
    push_cast; ring
  have hrhs :
      ((2 * Real.pi : ℝ) : ℂ) * ((2 * q * γ : ℝ) : ℂ) *
        (Complex.exp (((k * 0 : ℝ) : ℂ) * Complex.I - ((|k| * a : ℝ) : ℂ)) / ((2 * a : ℝ) : ℂ)) =
      (2 * (Real.pi : ℂ) * (γ : ℂ)) * slitKernelArg γ lam1 k (q : ℂ) := by
    rw [slitKernelArg_def, slitBranchRoot_ofReal_pos γ lam1 hγ hlam1 hq]
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have h1 : ((k * 0 : ℝ) : ℂ) * Complex.I - ((|k| * a : ℝ) : ℂ) =
        -((|k| : ℝ) : ℂ) * (a : ℂ) := by
      push_cast; ring
    change _ = (2 * (Real.pi : ℂ) * (γ : ℂ)) *
      ((q : ℂ) * Complex.exp (-((|k| : ℝ) : ℂ) * (a : ℂ)) / (a : ℂ))
    rw [h1]
    push_cast
    field_simp [ha_ne]
  rw [← hlhs, ← hrhs]
  exact hL2

private lemma integrable_exp_mul_I_cauchyKernelDp {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℝ} (hq : 0 < q) :
    MeasureTheory.Integrable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 p q : ℂ)) := by
  have hden : ∀ p : ℝ, (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2 ≠ 0 :=
    fun p ↦ pow_ne_zero 2 (cauchy_denom_pos hγ hlam1 hq).ne'
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 p q : ℂ))
      MeasureTheory.volume := by
    dsimp only [cauchyKernelDp]
    exact (by fun_prop (disch := exact hden) : Continuous fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((-4 * q * γ * p /
          (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2 : ℝ) : ℂ)).aestronglyMeasurable
  refine ((integrable_inv_add_sq_gamma hγ).const_mul (2 * q)).mono' hmeas
    (.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    cauchyKernelDp, abs_div, abs_of_pos (pow_pos (cauchy_denom_pos hγ hlam1 hq) 2)]
  have hD : p ^ 2 + γ ^ 2 ≤ p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2 :=
    cauchy_denom_ge hγ hlam1 hq
  have h2gp : 2 * γ * |p| ≤ p ^ 2 + γ ^ 2 := by
    nlinarith [sq_nonneg (|p| - γ), sq_abs p]
  have hnum : |-4 * q * γ * p| ≤ 2 * q * (p ^ 2 + γ ^ 2) := by
    rw [show -4 * q * γ * p = -(2 * q) * (2 * γ * p) by ring, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * q), abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
    exact mul_le_mul_of_nonneg_left h2gp (by positivity)
  have hD2 : (p ^ 2 + γ ^ 2) ^ 2 ≤ (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hD 2
  calc
    |-4 * q * γ * p| / (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2
      ≤ (2 * q * (p ^ 2 + γ ^ 2)) / (p ^ 2 + γ ^ 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hD2
    _ = 2 * q * (p ^ 2 + γ ^ 2)⁻¹ := by
        have hpos : (p ^ 2 + γ ^ 2) ≠ 0 := by positivity
        field_simp [hpos]

private lemma integrable_exp_mul_I_cauchyKernelDpp {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℝ} (hq : 0 < q) :
    MeasureTheory.Integrable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDpp γ lam1 p q : ℂ)) := by
  have hden : ∀ p : ℝ, (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3 ≠ 0 :=
    fun p ↦ pow_ne_zero 3 (cauchy_denom_pos hγ hlam1 hq).ne'
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDpp γ lam1 p q : ℂ))
      MeasureTheory.volume := by
    dsimp only [cauchyKernelDpp]
    exact (by fun_prop (disch := exact hden) : Continuous fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((4 * q * γ * (3 * p ^ 2 - (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2)) /
          (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3 : ℝ) : ℂ)).aestronglyMeasurable
  set C : ℝ := 12 * q * γ / γ ^ 2
  refine ((integrable_inv_add_sq_gamma hγ).const_mul C).mono' hmeas (.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    cauchyKernelDpp, abs_div, abs_of_pos (pow_pos (cauchy_denom_pos hγ hlam1 hq) 3)]
  set D := p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2
  have hD_pos : 0 < D := cauchy_denom_pos hγ hlam1 hq
  have hD_ge : p ^ 2 + γ ^ 2 ≤ D := cauchy_denom_ge hγ hlam1 hq
  have hD_g2 : γ ^ 2 ≤ D := by
    dsimp [D]; nlinarith [sq_nonneg p, show 0 ≤ q ^ 2 + 2 * γ * lam1 * q by positivity]
  have hsub_le : |3 * p ^ 2 - (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2)| ≤ 3 * D := by
    rw [abs_le]
    constructor <;> dsimp [D] <;>
      nlinarith [sq_nonneg p, show 0 ≤ q ^ 2 + 2 * γ * lam1 * q by positivity]
  have hnum : |4 * q * γ * (3 * p ^ 2 - (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2))| ≤
      (12 * q * γ) * D := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * q * γ)]
    calc 4 * q * γ * |3 * p ^ 2 - (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2)|
        ≤ 4 * q * γ * (3 * D) := by gcongr
      _ = 12 * q * γ * D := by ring
  calc
    |4 * q * γ * (3 * p ^ 2 - (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2))| / D ^ 3
      ≤ (12 * q * γ * D) / D ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (12 * q * γ) / D ^ 2 := by field_simp [hD_pos.ne']
    _ ≤ (12 * q * γ) / (γ ^ 2 * (p ^ 2 + γ ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hD_g2 hD_ge (by positivity) (by positivity) |>.trans_eq (by ring))
    _ = C * (p ^ 2 + γ ^ 2)⁻¹ := by dsimp [C]; field_simp [hγ.ne']

private lemma fourierIntegral_cauchyKernel_dpp {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        (cauchyKernelDpp γ lam1 p q : ℂ)) =
      -((k ^ 2 : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * (γ : ℂ)) * slitKernelArg γ lam1 k (q : ℂ)) := by
  have hibp1 : ∀ R : ℝ,
      (∫ p in (-R)..R,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDpp γ lam1 p q : ℂ)) =
      (Complex.exp (((R * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 R q : ℂ) -
        Complex.exp ((((-R) * k : ℝ) : ℂ) * Complex.I) *
          (cauchyKernelDp γ lam1 (-R) q : ℂ)) -
        ((k : ℂ) * Complex.I) *
          ∫ p in (-R)..R,
            Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 p q : ℂ) := by
    intro R
    have hu : ∀ p ∈ Set.uIcc (-R) R,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (((t * k : ℝ) : ℂ) * Complex.I))
          (((k : ℂ) * Complex.I) * Complex.exp (((p * k : ℝ) : ℂ) * Complex.I)) p := by
      intro p _
      have hlin : HasDerivAt (fun t : ℝ ↦ ((t * k : ℝ) : ℂ) * Complex.I)
          ((k : ℂ) * Complex.I) p := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((k : ℂ) * Complex.I))
            (1 * ((k : ℂ) * Complex.I)) p :=
          (Complex.ofRealCLM.hasDerivAt).mul_const ((k : ℂ) * Complex.I)
        convert h1 using 1
        · ext t; push_cast; ring
        · ring
      simpa [mul_comm] using hlin.cexp
    have hv : ∀ p ∈ Set.uIcc (-R) R,
        HasDerivAt (fun t : ℝ ↦ (cauchyKernelDp γ lam1 t q : ℂ))
          (cauchyKernelDpp γ lam1 p q : ℂ) p := by
      intro p _
      exact (hasDerivAt_cauchyKernelDp_p hγ hlam1 p hq).ofReal_comp
    have hden1 : ∀ p : ℝ, (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3 ≠ 0 :=
      fun p ↦ pow_ne_zero 3 (cauchy_denom_pos hγ hlam1 hq).ne'
    have hu' : IntervalIntegrable
        (fun p : ℝ ↦ ((k : ℂ) * Complex.I) * Complex.exp (((p * k : ℝ) : ℂ) * Complex.I))
        MeasureTheory.volume (-R) R :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hv' : IntervalIntegrable (fun p : ℝ ↦ (cauchyKernelDpp γ lam1 p q : ℂ))
        MeasureTheory.volume (-R) R := by
      dsimp only [cauchyKernelDpp]
      exact (by fun_prop (disch := exact hden1) : Continuous fun p : ℝ ↦
        ((4 * q * γ * (3 * p ^ 2 - (q ^ 2 + 2 * γ * lam1 * q + γ ^ 2)) /
          (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3 : ℝ) : ℂ)).intervalIntegrable _ _
    have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    rw [hpart, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun p _ ↦ ?_
    ring
  have hibp2 : ∀ R : ℝ,
      (∫ p in (-R)..R,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 p q : ℂ)) =
      (Complex.exp (((R * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 R q : ℂ) -
        Complex.exp ((((-R) * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 (-R) q : ℂ)) -
        ((k : ℂ) * Complex.I) *
          ∫ p in (-R)..R,
            Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 p q : ℂ) := by
    intro R
    have hu : ∀ p ∈ Set.uIcc (-R) R,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (((t * k : ℝ) : ℂ) * Complex.I))
          (((k : ℂ) * Complex.I) * Complex.exp (((p * k : ℝ) : ℂ) * Complex.I)) p := by
      intro p _
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((k : ℂ) * Complex.I))
          (1 * ((k : ℂ) * Complex.I)) p :=
        (Complex.ofRealCLM.hasDerivAt).mul_const ((k : ℂ) * Complex.I)
      have h2 : HasDerivAt (fun t : ℝ ↦ ((t * k : ℝ) : ℂ) * Complex.I) ((k : ℂ) * Complex.I) p := by
        convert h1 using 1
        · ext t; push_cast; ring
        · ring
      simpa [mul_comm] using h2.cexp
    have hv : ∀ p ∈ Set.uIcc (-R) R,
        HasDerivAt (fun t : ℝ ↦ (cauchyKernel γ lam1 t q : ℂ))
          (cauchyKernelDp γ lam1 p q : ℂ) p := by
      intro p _
      exact (hasDerivAt_cauchyKernel_p hγ hlam1 p hq).ofReal_comp
    have hden1 : ∀ p : ℝ, (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2 ≠ 0 :=
      fun p ↦ pow_ne_zero 2 (cauchy_denom_pos hγ hlam1 hq).ne'
    have hu' : IntervalIntegrable
        (fun p : ℝ ↦ ((k : ℂ) * Complex.I) * Complex.exp (((p * k : ℝ) : ℂ) * Complex.I))
        MeasureTheory.volume (-R) R :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hv' : IntervalIntegrable (fun p : ℝ ↦ (cauchyKernelDp γ lam1 p q : ℂ))
        MeasureTheory.volume (-R) R := by
      dsimp only [cauchyKernelDp]
      exact (by fun_prop (disch := exact hden1) : Continuous fun p : ℝ ↦
        ((-4 * q * γ * p /
          (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2 : ℝ) : ℂ)).intervalIntegrable _ _
    have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    rw [hpart, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun p _ ↦ ?_
    ring
  have hbd_dp : Filter.Tendsto (fun R : ℝ ↦
      Complex.exp (((R * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 R q : ℂ))
      Filter.atTop (nhds 0) := by
    have hz : Filter.Tendsto (fun R : ℝ ↦ 4 * q * γ * |R| / (R ^ 2 + γ ^ 2) ^ 2)
        Filter.atTop (nhds 0) := by
      have hzero : Filter.Tendsto (fun R : ℝ ↦ (4 * q * γ) / R ^ 3) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0))
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hzero
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
      rw [abs_of_pos hR]
      have hden : R ^ 4 ≤ (R ^ 2 + γ ^ 2) ^ 2 := by nlinarith [sq_nonneg γ, sq_nonneg R]
      calc 4 * q * γ * R / (R ^ 2 + γ ^ 2) ^ 2
          ≤ 4 * q * γ * R / R ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (4 * q * γ) / R ^ 3 := by field_simp [hR.ne']
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hz)
    intro R
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      cauchyKernelDp, abs_div, abs_of_pos (pow_pos (cauchy_denom_pos hγ hlam1 hq) 2)]
    rw [show -4 * q * γ * R = -(4 * q * γ) * R by ring, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 4 * q * γ)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (cauchy_denom_ge hγ hlam1 hq) 2)
  have hbd_dp_neg : Filter.Tendsto (fun R : ℝ ↦
      Complex.exp ((((-R) * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 (-R) q : ℂ))
      Filter.atTop (nhds 0) := by
    have hz : Filter.Tendsto (fun R : ℝ ↦ 4 * q * γ * |R| / (R ^ 2 + γ ^ 2) ^ 2)
        Filter.atTop (nhds 0) := by
      have hzero : Filter.Tendsto (fun R : ℝ ↦ (4 * q * γ) / R ^ 3) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0))
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hzero
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
      rw [abs_of_pos hR]
      have hden : R ^ 4 ≤ (R ^ 2 + γ ^ 2) ^ 2 := by nlinarith [sq_nonneg γ, sq_nonneg R]
      calc 4 * q * γ * R / (R ^ 2 + γ ^ 2) ^ 2
          ≤ 4 * q * γ * R / R ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (4 * q * γ) / R ^ 3 := by field_simp [hR.ne']
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hz)
    intro R
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      cauchyKernelDp, abs_div, abs_of_pos (pow_pos (cauchy_denom_pos hγ hlam1 hq) 2),
      show -4 * q * γ * (-R) = (4 * q * γ) * R by ring, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * q * γ), neg_sq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (cauchy_denom_ge hγ hlam1 hq) 2)
  have hbd_k : Filter.Tendsto (fun R : ℝ ↦
      Complex.exp (((R * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 R q : ℂ))
      Filter.atTop (nhds 0) := by
    have hz : Filter.Tendsto (fun R : ℝ ↦ 2 * q * γ / (R ^ 2 + γ ^ 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hz)
    intro R
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      cauchyKernel, abs_div, abs_of_pos (by positivity : 0 < 2 * q * γ),
      abs_of_pos (cauchy_denom_pos hγ hlam1 hq)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (cauchy_denom_ge hγ hlam1 hq)
  have hbd_k_neg : Filter.Tendsto (fun R : ℝ ↦
      Complex.exp ((((-R) * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 (-R) q : ℂ))
      Filter.atTop (nhds 0) := by
    have hz : Filter.Tendsto (fun R : ℝ ↦ 2 * q * γ / (R ^ 2 + γ ^ 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hz)
    intro R
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      cauchyKernel, abs_div, abs_of_pos (by positivity : 0 < 2 * q * γ),
      abs_of_pos (cauchy_denom_pos hγ hlam1 hq), neg_sq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (cauchy_denom_ge hγ hlam1 hq)
  have hlim_dpp : Filter.Tendsto (fun R : ℝ ↦
      ∫ p in (-R)..R,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDpp γ lam1 p q : ℂ))
      Filter.atTop (nhds (∫ p : ℝ,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDpp γ lam1 p q : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_exp_mul_I_cauchyKernelDpp hγ hlam1 k hq) Filter.tendsto_neg_atTop_atBot
      Filter.tendsto_id
  have hlim_dp : Filter.Tendsto (fun R : ℝ ↦
      ∫ p in (-R)..R,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 p q : ℂ))
      Filter.atTop (nhds (∫ p : ℝ,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 p q : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_exp_mul_I_cauchyKernelDp hγ hlam1 k hq) Filter.tendsto_neg_atTop_atBot
      Filter.tendsto_id
  have hlim_k : Filter.Tendsto (fun R : ℝ ↦
      ∫ p in (-R)..R,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 p q : ℂ))
      Filter.atTop (nhds (∫ p : ℝ,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 p q : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_exp_mul_I_cauchyKernel hγ hlam1 k hq) Filter.tendsto_neg_atTop_atBot
      Filter.tendsto_id
  have h1 := ((hbd_dp.sub hbd_dp_neg).sub (hlim_dp.const_mul ((k : ℂ) * Complex.I)))
  have h1' : Filter.Tendsto (fun R : ℝ ↦
      ∫ p in (-R)..R,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDpp γ lam1 p q : ℂ))
      Filter.atTop (nhds ((0 - 0) - ((k : ℂ) * Complex.I) *
        ∫ p : ℝ,
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 p q : ℂ))) :=
    h1.congr fun R ↦ (hibp1 R).symm
  have eq1 := tendsto_nhds_unique hlim_dpp h1'
  have h2 := ((hbd_k.sub hbd_k_neg).sub (hlim_k.const_mul ((k : ℂ) * Complex.I)))
  have h2' : Filter.Tendsto (fun R : ℝ ↦
      ∫ p in (-R)..R,
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDp γ lam1 p q : ℂ))
      Filter.atTop (nhds ((0 - 0) - ((k : ℂ) * Complex.I) *
        ∫ p : ℝ,
          Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 p q : ℂ))) :=
    h2.congr fun R ↦ (hibp2 R).symm
  have eq2 := tendsto_nhds_unique hlim_dp h2'
  rw [eq1, eq2, fourierIntegral_cauchyKernel_eq hγ hlam1 k hq]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma fourierIntegral_cauchyKernel_dq {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        (cauchyKernelDq γ lam1 p q : ℂ)) =
      (2 * (Real.pi : ℂ) * (γ : ℂ)) * slitKernelArgD1 γ lam1 k (q : ℂ) := by
  let s : Set ℝ := Set.Ioo (q / 2) (3 * q / 2)
  have hs : s ∈ nhds q := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℂ := fun q' p ↦
    Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernel γ lam1 p q' : ℂ)
  let F' : ℝ → ℝ → ℂ := fun q' p ↦
    Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDq γ lam1 p q' : ℂ)
  let C : ℝ := 2 * γ * (1 + (3 * q / (2 * γ)) ^ 2)
  have hC : 0 ≤ C := by positivity
  have hF_meas :
      ∀ᶠ q' in nhds q, MeasureTheory.AEStronglyMeasurable (F q') MeasureTheory.volume := by
    filter_upwards [hs] with q' (hq' : q' ∈ s)
    have hq'_pos : 0 < q' := by linarith [hq'.1]
    exact (integrable_exp_mul_I_cauchyKernel hγ hlam1 k hq'_pos).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F q) MeasureTheory.volume :=
    integrable_exp_mul_I_cauchyKernel hγ hlam1 k hq
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' q) MeasureTheory.volume := by
    have hden : ∀ p : ℝ, (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2 ≠ 0 :=
      fun p ↦ pow_ne_zero 2 (cauchy_denom_pos hγ hlam1 hq).ne'
    dsimp only [F', cauchyKernelDq]
    exact (by fun_prop (disch := exact hden) : Continuous fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((2 * γ * (p ^ 2 + γ ^ 2 - q ^ 2) /
          (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2 : ℝ) : ℂ)).aestronglyMeasurable
  have h_bound : ∀ᵐ p ∂MeasureTheory.volume, ∀ q' ∈ s, ‖F' q' p‖ ≤ C * (p ^ 2 + γ ^ 2)⁻¹ := by
    refine .of_forall fun p q' hq' ↦ ?_
    have hq'_pos : 0 < q' := by linarith [hq'.1]
    have hq'_hi : q' ≤ 3 * q / 2 := hq'.2.le
    dsimp only [F']
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      cauchyKernelDq, abs_div, abs_of_pos (pow_pos (cauchy_denom_pos hγ hlam1 hq'_pos) 2)]
    set D := p ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2
    have hD_pos : 0 < D := cauchy_denom_pos hγ hlam1 hq'_pos
    have hD_ge : p ^ 2 + γ ^ 2 ≤ D := cauchy_denom_ge hγ hlam1 hq'_pos
    have hq'2 : q' ^ 2 ≤ (3 * q / (2 * γ)) ^ 2 * γ ^ 2 := by
      have h1 : q' ^ 2 ≤ (3 * q / 2) ^ 2 :=
        pow_le_pow_left₀ hq'_pos.le hq'_hi 2
      have heq : (3 * q / 2) ^ 2 = (3 * q / (2 * γ)) ^ 2 * γ ^ 2 := by field_simp [hγ.ne']
      linarith
    have hnum : |2 * γ * (p ^ 2 + γ ^ 2 - q' ^ 2)| ≤ C * D := by
      have h1 : |p ^ 2 + γ ^ 2 - q' ^ 2| ≤ (1 + (3 * q / (2 * γ)) ^ 2) * (p ^ 2 + γ ^ 2) := by
        rw [abs_le]
        constructor
        · nlinarith [sq_nonneg p, sq_nonneg γ, sq_nonneg (3 * q / (2 * γ))]
        · nlinarith [sq_nonneg p, sq_nonneg γ, sq_nonneg (3 * q / (2 * γ)), sq_nonneg q']
      calc |2 * γ * (p ^ 2 + γ ^ 2 - q' ^ 2)|
          = 2 * γ * |p ^ 2 + γ ^ 2 - q' ^ 2| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
        _ ≤ 2 * γ * ((1 + (3 * q / (2 * γ)) ^ 2) * (p ^ 2 + γ ^ 2)) := by gcongr
        _ = C * (p ^ 2 + γ ^ 2) := by dsimp [C]; ring
        _ ≤ C * D := mul_le_mul_of_nonneg_left hD_ge hC
    calc |2 * γ * (p ^ 2 + γ ^ 2 - q' ^ 2)| / D ^ 2
        ≤ (C * D) / D ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = C * D⁻¹ := by field_simp [hD_pos.ne']
      _ ≤ C * (p ^ 2 + γ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hD_ge) hC
  have h_diff : ∀ᵐ p ∂MeasureTheory.volume, ∀ q' ∈ s,
      HasDerivAt (fun x ↦ F x p) (F' q' p) q' := by
    refine .of_forall fun p q' hq' ↦ ?_
    have hq'_pos : 0 < q' := by linarith [hq'.1]
    exact ((hasDerivAt_cauchyKernel_q hγ hlam1 p hq'_pos).ofReal_comp).const_mul _
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound ((integrable_inv_add_sq_gamma hγ).const_mul C) h_diff).2
  have hev : (fun q' : ℝ ↦ ∫ p : ℝ, F q' p) =ᶠ[nhds q]
      fun q' : ℝ ↦ (2 * (Real.pi : ℂ) * (γ : ℂ)) * slitKernelArg γ lam1 k (q' : ℂ) := by
    filter_upwards [eventually_gt_nhds hq] with q' hq'
    exact fourierIntegral_cauchyKernel_eq hγ hlam1 k hq'
  have hd_rhs : HasDerivAt
      (fun q' : ℝ ↦ (2 * (Real.pi : ℂ) * (γ : ℂ)) * slitKernelArg γ lam1 k (q' : ℂ))
      ((2 * (Real.pi : ℂ) * (γ : ℂ)) * slitKernelArgD1 γ lam1 k (q : ℂ)) q := by
    have hmem : (q : ℂ) ∈ slitCutCompl γ lam1 := by
      rw [slitCutCompl_def]
      exact Or.inr (Or.inr (by simpa using (slitRootMinus_le_slitRootPlus hγ hlam1).2.trans hq))
    exact ((hasDerivAt_slitKernelArg hγ hlam1 k hmem).comp_ofReal).const_mul _
  exact (hd_rhs.congr_of_eventuallyEq hev).unique hmain |>.symm

private lemma fourierIntegral_cauchyKernel_dqq {γ lam1 : ℝ} (hγ : 0 < γ) (hlam1 : 1 ≤ lam1)
    (k : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        (cauchyKernelDqq γ lam1 p q : ℂ)) =
      (2 * (Real.pi : ℂ) * (γ : ℂ)) *
        (slitKernelDiff γ lam1 k (q : ℂ) + ((k ^ 2 : ℝ) : ℂ) * slitKernelArg γ lam1 k (q : ℂ)) := by
  let s : Set ℝ := Set.Ioo (q / 2) (3 * q / 2)
  have hs : s ∈ nhds q := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℂ := fun q' p ↦
    Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDq γ lam1 p q' : ℂ)
  let F' : ℝ → ℝ → ℂ := fun q' p ↦
    Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDqq γ lam1 p q' : ℂ)
  let K1 : ℝ := 1 + (3 * q / (2 * γ)) ^ 2
  let C : ℝ := 2 * γ * (3 * q / γ ^ 2 + 2 * K1 * (3 * q + 2 * γ * lam1) / γ ^ 2)
  have hC : 0 ≤ C := by positivity
  have hF_meas :
      ∀ᶠ q' in nhds q, MeasureTheory.AEStronglyMeasurable (F q') MeasureTheory.volume := by
    filter_upwards [hs] with q' (hq' : q' ∈ s)
    have hq'_pos : 0 < q' := by linarith [hq'.1]
    have hden : ∀ p : ℝ, (p ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2) ^ 2 ≠ 0 :=
      fun p ↦ pow_ne_zero 2 (cauchy_denom_pos hγ hlam1 hq'_pos).ne'
    dsimp only [F, cauchyKernelDq]
    exact (by fun_prop (disch := exact hden) : Continuous fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((2 * γ * (p ^ 2 + γ ^ 2 - q' ^ 2) /
          (p ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2) ^ 2 : ℝ) : ℂ)).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F q) MeasureTheory.volume := by
    have hden : ∀ p : ℝ, (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2 ≠ 0 :=
      fun p ↦ pow_ne_zero 2 (cauchy_denom_pos hγ hlam1 hq).ne'
    have hmeas : MeasureTheory.AEStronglyMeasurable (F q) MeasureTheory.volume := by
      dsimp only [F, cauchyKernelDq]
      exact (by fun_prop (disch := exact hden) : Continuous fun p : ℝ ↦
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          ((2 * γ * (p ^ 2 + γ ^ 2 - q ^ 2) /
            (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 2 : ℝ) : ℂ)).aestronglyMeasurable
    refine ((integrable_inv_add_sq_gamma hγ).const_mul (2 * γ * K1)).mono' hmeas
      (.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      cauchyKernelDq, abs_div, abs_of_pos (pow_pos (cauchy_denom_pos hγ hlam1 hq) 2)]
    set D := p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2
    have hD_ge : p ^ 2 + γ ^ 2 ≤ D := cauchy_denom_ge hγ hlam1 hq
    have hq2 : q ^ 2 ≤ (3 * q / (2 * γ)) ^ 2 * γ ^ 2 := by
      have heq : (3 * q / (2 * γ)) ^ 2 * γ ^ 2 = (9 / 4) * q ^ 2 := by field_simp [hγ.ne']; ring
      rw [heq]; nlinarith [sq_nonneg q]
    have h1 : |p ^ 2 + γ ^ 2 - q ^ 2| ≤ K1 * (p ^ 2 + γ ^ 2) := by
      dsimp only [K1]; rw [abs_le]
      constructor <;> nlinarith [sq_nonneg p, sq_nonneg γ, sq_nonneg (3 * q / (2 * γ)), sq_nonneg q]
    calc |2 * γ * (p ^ 2 + γ ^ 2 - q ^ 2)| / D ^ 2
        = 2 * γ * |p ^ 2 + γ ^ 2 - q ^ 2| / D ^ 2 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
      _ ≤ 2 * γ * (K1 * (p ^ 2 + γ ^ 2)) / (p ^ 2 + γ ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity)
            (pow_le_pow_left₀ (by positivity) hD_ge 2)
      _ = 2 * γ * K1 * (p ^ 2 + γ ^ 2)⁻¹ := by
          have hpos : p ^ 2 + γ ^ 2 ≠ 0 := by positivity
          field_simp [hpos]
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' q) MeasureTheory.volume := by
    have hden : ∀ p : ℝ, (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3 ≠ 0 :=
      fun p ↦ pow_ne_zero 3 (cauchy_denom_pos hγ hlam1 hq).ne'
    dsimp only [F', cauchyKernelDqq]
    exact (by fun_prop (disch := exact hden) : Continuous fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        ((2 * γ * (-2 * q * (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) -
          2 * (p ^ 2 + γ ^ 2 - q ^ 2) * (2 * q + 2 * γ * lam1)) /
            (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3 : ℝ) : ℂ)).aestronglyMeasurable
  have h_bound : ∀ᵐ p ∂MeasureTheory.volume, ∀ q' ∈ s, ‖F' q' p‖ ≤ C * (p ^ 2 + γ ^ 2)⁻¹ := by
    refine .of_forall fun p q' hq' ↦ ?_
    have hq'_pos : 0 < q' := by linarith [hq'.1]
    have hq'_hi : q' ≤ 3 * q / 2 := hq'.2.le
    dsimp only [F']
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      cauchyKernelDqq, abs_div, abs_of_pos (pow_pos (cauchy_denom_pos hγ hlam1 hq'_pos) 3)]
    set D := p ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2
    have hD_pos : 0 < D := cauchy_denom_pos hγ hlam1 hq'_pos
    have hD_ge : p ^ 2 + γ ^ 2 ≤ D := cauchy_denom_ge hγ hlam1 hq'_pos
    have hD_g2 : γ ^ 2 ≤ D := by
      dsimp [D]; nlinarith [sq_nonneg p, show 0 ≤ q' ^ 2 + 2 * γ * lam1 * q' by positivity]
    have hq'2 : q' ^ 2 ≤ (3 * q / (2 * γ)) ^ 2 * γ ^ 2 := by
      have h1 : q' ^ 2 ≤ (3 * q / 2) ^ 2 := pow_le_pow_left₀ hq'_pos.le hq'_hi 2
      have heq : (3 * q / 2) ^ 2 = (3 * q / (2 * γ)) ^ 2 * γ ^ 2 := by field_simp [hγ.ne']
      linarith
    have hpq : |p ^ 2 + γ ^ 2 - q' ^ 2| ≤ K1 * D := by
      have h1 : |p ^ 2 + γ ^ 2 - q' ^ 2| ≤ K1 * (p ^ 2 + γ ^ 2) := by
        dsimp only [K1]; rw [abs_le]
        constructor <;>
          nlinarith [sq_nonneg p, sq_nonneg γ, sq_nonneg (3 * q / (2 * γ)), sq_nonneg q']
      exact h1.trans (mul_le_mul_of_nonneg_left hD_ge (by positivity))
    have hlin : |2 * q' + 2 * γ * lam1| ≤ 3 * q + 2 * γ * lam1 := by
      rw [abs_of_pos (by positivity)]
      linarith
    have hnum :
        |2 * γ * (-2 * q' * D - 2 * (p ^ 2 + γ ^ 2 - q' ^ 2) * (2 * q' + 2 * γ * lam1))| ≤
          (C * γ ^ 2) * D := by
      have ht1 : |-2 * q' * D| ≤ 3 * q * D := by
        rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hq'_pos, abs_of_pos hD_pos]
        nlinarith
      have ht2 : |2 * (p ^ 2 + γ ^ 2 - q' ^ 2) * (2 * q' + 2 * γ * lam1)| ≤
          2 * (K1 * D) * (3 * q + 2 * γ * lam1) := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpq zero_le_two) hlin (abs_nonneg _)
          (by positivity)
      have htri : |-2 * q' * D - 2 * (p ^ 2 + γ ^ 2 - q' ^ 2) * (2 * q' + 2 * γ * lam1)| ≤
          (3 * q + 2 * K1 * (3 * q + 2 * γ * lam1)) * D := by
        calc |-2 * q' * D - 2 * (p ^ 2 + γ ^ 2 - q' ^ 2) * (2 * q' + 2 * γ * lam1)|
            ≤ |-2 * q' * D| + |2 * (p ^ 2 + γ ^ 2 - q' ^ 2) * (2 * q' + 2 * γ * lam1)| :=
              abs_sub _ _
          _ ≤ 3 * q * D + 2 * (K1 * D) * (3 * q + 2 * γ * lam1) := add_le_add ht1 ht2
          _ = (3 * q + 2 * K1 * (3 * q + 2 * γ * lam1)) * D := by ring
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
      calc 2 * γ * |-2 * q' * D - 2 * (p ^ 2 + γ ^ 2 - q' ^ 2) * (2 * q' + 2 * γ * lam1)|
          ≤ 2 * γ * ((3 * q + 2 * K1 * (3 * q + 2 * γ * lam1)) * D) := by gcongr
        _ = (C * γ ^ 2) * D := by dsimp [C]; field_simp [hγ.ne']
    calc |2 * γ * (-2 * q' * D - 2 * (p ^ 2 + γ ^ 2 - q' ^ 2) * (2 * q' + 2 * γ * lam1))| / D ^ 3
        ≤ (C * γ ^ 2 * D) / D ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (C * γ ^ 2) / D ^ 2 := by field_simp [hD_pos.ne']
      _ ≤ (C * γ ^ 2) / (γ ^ 2 * (p ^ 2 + γ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul hD_g2 hD_ge (by positivity) (by positivity) |>.trans_eq (by ring))
      _ = C * (p ^ 2 + γ ^ 2)⁻¹ := by field_simp [hγ.ne']
  have h_diff : ∀ᵐ p ∂MeasureTheory.volume, ∀ q' ∈ s,
      HasDerivAt (fun x ↦ F x p) (F' q' p) q' := by
    refine .of_forall fun p q' hq' ↦ ?_
    have hq'_pos : 0 < q' := by linarith [hq'.1]
    exact ((hasDerivAt_cauchyKernelDq_q hγ hlam1 p hq'_pos).ofReal_comp).const_mul _
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound ((integrable_inv_add_sq_gamma hγ).const_mul C) h_diff).2
  have hev : (fun q' : ℝ ↦ ∫ p : ℝ, F q' p) =ᶠ[nhds q]
      fun q' : ℝ ↦ (2 * (Real.pi : ℂ) * (γ : ℂ)) * slitKernelArgD1 γ lam1 k (q' : ℂ) := by
    filter_upwards [eventually_gt_nhds hq] with q' hq'
    exact fourierIntegral_cauchyKernel_dq hγ hlam1 k hq'
  have hd_rhs : HasDerivAt
      (fun q' : ℝ ↦ (2 * (Real.pi : ℂ) * (γ : ℂ)) * slitKernelArgD1 γ lam1 k (q' : ℂ))
      ((2 * (Real.pi : ℂ) * (γ : ℂ)) *
        (slitKernelDiff γ lam1 k (q : ℂ) + ((k ^ 2 : ℝ) : ℂ) * slitKernelArg γ lam1 k (q : ℂ)))
      q := by
    have hmem : (q : ℂ) ∈ slitCutCompl γ lam1 := by
      rw [slitCutCompl_def]
      exact Or.inr (Or.inr (by simpa using (slitRootMinus_le_slitRootPlus hγ hlam1).2.trans hq))
    exact ((hasDerivAt_slitKernelArgD1 hγ hlam1 k hmem).comp_ofReal).const_mul _
  exact (hd_rhs.congr_of_eventuallyEq hev).unique hmain |>.symm

/-- Fourier transform over $p$ of
$\mathcal{L}_{p,q} \frac{2 q \gamma}{p^2 + q^2 + 2\gamma\lambda_1 q + \gamma^2}$ for
$q > 0$, $\gamma > 0$, and $\lambda_1 \ge 1$, yielding `phiKernel γ lam1 k (q : ℂ)`
(Section 2.2, line 270). -/
theorem fourierIntegral_quarterLaplacian_cauchyKernel (γ lam1 : ℝ) (hγ : 0 < γ)
    (hlam1 : 1 ≤ lam1) (k : ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
      (quarterLaplacian
        (fun p' q' ↦ 2 * q' * γ / (p' ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2)) p q : ℂ)) =
      phiKernel γ lam1 k (q : ℂ) := by
  have hmem : (q : ℂ) ∈ slitCutCompl γ lam1 := by
    rw [slitCutCompl_def]
    exact Or.inr (Or.inr (by simpa using (slitRootMinus_le_slitRootPlus hγ hlam1).2.trans hq))
  have hrew : (fun p : ℝ ↦ Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
      (quarterLaplacian
        (fun p' q' ↦ 2 * q' * γ / (p' ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2)) p q : ℂ)) =
      fun p : ℝ ↦ (1 / 4 : ℂ) *
        (Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDpp γ lam1 p q : ℂ) +
         Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDqq γ lam1 p q : ℂ)) := by
    ext p
    rw [quarterLaplacian_cauchyKernel_eq hγ hlam1 p hq]
    push_cast; ring
  have hdpp := integrable_exp_mul_I_cauchyKernelDpp hγ hlam1 k hq
  have hdqq : MeasureTheory.Integrable (fun p : ℝ ↦
      Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDqq γ lam1 p q : ℂ)) := by
    have hden : ∀ p : ℝ, (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3 ≠ 0 :=
      fun p ↦ pow_ne_zero 3 (cauchy_denom_pos hγ hlam1 hq).ne'
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun p : ℝ ↦
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) * (cauchyKernelDqq γ lam1 p q : ℂ))
        MeasureTheory.volume := by
      dsimp only [cauchyKernelDqq]
      exact (by fun_prop (disch := exact hden) : Continuous fun p : ℝ ↦
        Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          ((2 * γ * (-2 * q * (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) -
            2 * (p ^ 2 + γ ^ 2 - q ^ 2) * (2 * q + 2 * γ * lam1)) /
              (p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2) ^ 3 : ℝ) : ℂ)).aestronglyMeasurable
    let K1 : ℝ := 1 + (q / γ) ^ 2
    let C : ℝ := 2 * γ * (2 * q / γ ^ 2 + 2 * K1 * (2 * q + 2 * γ * lam1) / γ ^ 2)
    refine ((integrable_inv_add_sq_gamma hγ).const_mul C).mono' hmeas (.of_forall fun p ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      cauchyKernelDqq, abs_div, abs_of_pos (pow_pos (cauchy_denom_pos hγ hlam1 hq) 3)]
    set D := p ^ 2 + q ^ 2 + 2 * γ * lam1 * q + γ ^ 2
    have hD_pos : 0 < D := cauchy_denom_pos hγ hlam1 hq
    have hD_ge : p ^ 2 + γ ^ 2 ≤ D := cauchy_denom_ge hγ hlam1 hq
    have hD_g2 : γ ^ 2 ≤ D := by
      dsimp [D]; nlinarith [sq_nonneg p, show 0 ≤ q ^ 2 + 2 * γ * lam1 * q by positivity]
    have hq2 : q ^ 2 = (q / γ) ^ 2 * γ ^ 2 := by field_simp [hγ.ne']
    have hpq : |p ^ 2 + γ ^ 2 - q ^ 2| ≤ K1 * D := by
      have h1 : |p ^ 2 + γ ^ 2 - q ^ 2| ≤ K1 * (p ^ 2 + γ ^ 2) := by
        dsimp only [K1]; rw [abs_le]
        constructor <;> nlinarith [sq_nonneg p, sq_nonneg γ, sq_nonneg (q / γ), sq_nonneg q]
      exact h1.trans (mul_le_mul_of_nonneg_left hD_ge (by positivity))
    have ht1 : |-2 * q * D| ≤ 2 * q * D := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hq, abs_of_pos hD_pos]
    have ht2 : |2 * (p ^ 2 + γ ^ 2 - q ^ 2) * (2 * q + 2 * γ * lam1)| ≤
        2 * (K1 * D) * (2 * q + 2 * γ * lam1) := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : 0 < 2 * q + 2 * γ * lam1)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpq zero_le_two) (by positivity)
    have hnum :
        |2 * γ * (-2 * q * D - 2 * (p ^ 2 + γ ^ 2 - q ^ 2) * (2 * q + 2 * γ * lam1))| ≤
          (C * γ ^ 2) * D := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
      calc 2 * γ * |-2 * q * D - 2 * (p ^ 2 + γ ^ 2 - q ^ 2) * (2 * q + 2 * γ * lam1)|
          ≤ 2 * γ * (|-2 * q * D| + |2 * (p ^ 2 + γ ^ 2 - q ^ 2) * (2 * q + 2 * γ * lam1)|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
        _ ≤ 2 * γ * (2 * q * D + 2 * (K1 * D) * (2 * q + 2 * γ * lam1)) := by gcongr
        _ = (C * γ ^ 2) * D := by dsimp [C]; field_simp [hγ.ne']
    calc |2 * γ * (-2 * q * D - 2 * (p ^ 2 + γ ^ 2 - q ^ 2) * (2 * q + 2 * γ * lam1))| / D ^ 3
        ≤ (C * γ ^ 2 * D) / D ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (C * γ ^ 2) / D ^ 2 := by field_simp [hD_pos.ne']
      _ ≤ (C * γ ^ 2) / (γ ^ 2 * (p ^ 2 + γ ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul hD_g2 hD_ge (by positivity) (by positivity) |>.trans_eq (by ring))
      _ = C * (p ^ 2 + γ ^ 2)⁻¹ := by field_simp [hγ.ne']
  rw [hrew, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hdpp hdqq,
    fourierIntegral_cauchyKernel_dpp hγ hlam1 k hq, fourierIntegral_cauchyKernel_dqq hγ hlam1 k hq,
    phiKernel_eq_slitKernelDiff hγ hlam1 k hmem]
  push_cast
  ring

/-- The `(2π)⁻¹`-normalized Fourier transform corresponding to Eq. `(2.1)` (`line 177`). -/
theorem fourierIntegral_quarterLaplacian_cauchyKernel_norm (γ lam1 : ℝ) (hγ : 0 < γ)
    (hlam1 : 1 ≤ lam1) (k : ℝ) {q : ℝ} (hq : 0 < q) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
        (quarterLaplacian
          (fun p' q' ↦ 2 * q' * γ / (p' ^ 2 + q' ^ 2 + 2 * γ * lam1 * q' + γ ^ 2)) p q : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * phiKernel γ lam1 k (q : ℂ) := by
  rw [fourierIntegral_quarterLaplacian_cauchyKernel γ lam1 hγ hlam1 k hq]

end

end Papers.arxiv_2308_05682
