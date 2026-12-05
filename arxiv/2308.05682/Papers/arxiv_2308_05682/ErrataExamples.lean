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
import Papers.arxiv_2308_05682.SlitJumpInversion
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Counterexamples and Exact Verification for Source Discrepancies in `arXiv:2308.05682v1`

Genuine-carrier counterexamples and exact analytical identities documenting six discrepancies in
`K-eigenvalues.tex` (`arXiv:2308.05682v1`) together with their
corrected expressions in `Papers/arxiv-2308.05682/Defs.lean` and `SlitJumpInversion.lean`.

## Main declarations

- `corrGperf1_with_q_eq`, `sigmaKernelProd_equivChannels_eq`, `erratum_corrG_missing_q`:
  shows that restoring the missing factor $q$ in $2 \gamma q \lambda_1$ (and $2 \gamma q \lambda$)
  recovers $(( \tilde{x} + \lambda ) / ( \tilde{x} + \lambda_1 ))^M$ identically, whereas omitting
  $q$ as printed in Eq. `\ref{corrGperf1}` fails at $(p, q, \gamma, \lambda, \lambda_1) =
  (0, 2, 1, 0, 2)$ ($1/9 \ne 5/13$).
- `twoChannelPartialFraction_eq`, `erratum_twoChannel_index_typo`:
  derives the corrected two-channel integrand with denominators $x_1 - \lambda$ and
  $x_2 - \lambda$ from partial fractions and shows that the printed denominators
  $x_2 - \lambda_2$ and $x_1 - \lambda_1$ in Eq. `\ref{twochannonequiv}` disagree with
  `twoChannelDensity` on $F(\lambda, x) = 1$ at $(\gamma_1, \gamma_2, u, v) = (1, 2, 1, 2)$
  with $(\lambda_1, \lambda_2) = (0, 0)$ ($28/9 \ne \ln 5 + \ln 17$).
- `integral_densityZeroDimOneChannel_eq_one`, `erratum_zeroDimOneChannel_missing_y`:
  proves that `densityZeroDimOneChannel y γ u v` integrates to $1$ over $(u, v) \in
  \mathbb{R} \times (0, \infty)$ for all $y > 0, \gamma > 0$, whereas omitting $y$ in
  $\exp(-x_\gamma)$ as printed in Eq. `\ref{singlechan0d}` violates total eigenvalue
  normalization at $(y, \gamma) = (2, 1)$.
- `erratum_zeroDimTwoChannel_missing_y`:
  proves that omitting the $y$ factors in Eq. `\ref{2chan0dequiv}` disagrees with
  `densityZeroDimTwoChannel` at $(y, \gamma, u, v) = (2, 1, 0, 1)$.
- `erratum_offDiag_distinct_eigenvalues_midpoint_jump`,
  `erratum_offDiag_distinct_eigenvalues_distributional_limit`:
  shows that distinct eigenvalues $u_c - i v_c \ne u_{c'} - i v_{c'}$ do not prevent a nonzero
  off-diagonal slit jump at $w = (v_c + v_{c'})/2$ when $u_c = u_{c'}$, exhibiting a nonvanishing
  pointwise and distributional jump at $u = (0, 0)$, $v = (1, 3)$, $w = 2$.
- `erratum_corrSUSYdisc_gamma_c_typo`, `erratum_corrSUSYdisc_offdiag_equivChannels`:
  documents the $\gamma_c E / 2$ index typo in Eq. `\ref{corrSUSYdisc}` at $E = 2$ and shows
  that for $M = 2$ equivalent channels at $E = 0$, the double sum `sigmaDisconnectedKernel`
  equals $2 \cdot \mathrm{sigmaDisconnectedDiagKernel}$ and produces $M^2 \delta(u)\delta(v-\gamma)$
  rather than $M \delta(u)\delta(v-\gamma)$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.1 (lines 210–211) and Section 2.2 (Eqs. `\ref{corrSUSYdisc}`, `\ref{corrG}`,
  `\ref{corrGperf1}`, `\ref{corrGperf2}`, `\ref{twochannonequiv}`, `\ref{singlechan0d}`,
  `\ref{2chan0dequiv}`, lines 256, 363).

## Formalization notes

- Formal verification of all six discrepancies in `arXiv:2308.05682v1`.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Interval FourierTransform

/-! ### 1. Missing Factor $q$ in Eqs. `\ref{corrG}`, `\ref{corrGperf1}`, `\ref{corrGperf2}` -/

/-- With the factor $q$ restored in the linear-in-$\lambda_1$ denominator term,
$1 - \frac{2 q \gamma (\lambda_1 - \lambda)}{p^2 + q^2 + 2\gamma q \lambda_1 + \gamma^2} =
\frac{x_\gamma(p, q) + \lambda}{x_\gamma(p, q) + \lambda_1}$. -/
theorem corrGperf1_with_q_eq {γ p q lam lam1 : ℝ} (hγ : γ ≠ 0) (hq : q ≠ 0)
    (hden : p ^ 2 + q ^ 2 + 2 * γ * q * lam1 + γ ^ 2 ≠ 0) :
    1 - 2 * q * γ * (lam1 - lam) / (p ^ 2 + q ^ 2 + 2 * γ * q * lam1 + γ ^ 2) =
      (cartanVar γ p q + lam) / (cartanVar γ p q + lam1) := by
  rw [cartanVar_def]
  have h2gq : 2 * γ * q ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hγ) hq
  have hden_rhs : (p ^ 2 + q ^ 2 + γ ^ 2) + 2 * γ * q * lam1 ≠ 0 := by
    intro h0; apply hden; linarith
  have hlhs_eq :
      1 - 2 * q * γ * (lam1 - lam) / (p ^ 2 + q ^ 2 + 2 * γ * q * lam1 + γ ^ 2) =
        ((p ^ 2 + q ^ 2 + γ ^ 2) + 2 * γ * q * lam) /
          ((p ^ 2 + q ^ 2 + γ ^ 2) + 2 * γ * q * lam1) := by
    have heq_den : p ^ 2 + q ^ 2 + 2 * γ * q * lam1 + γ ^ 2 =
        (p ^ 2 + q ^ 2 + γ ^ 2) + 2 * γ * q * lam1 := by ring
    rw [heq_den, one_sub_div hden_rhs]
    congr 1
    ring
  have hrhs_eq :
      ((p ^ 2 + q ^ 2 + γ ^ 2) / (2 * γ * q) + lam) /
          ((p ^ 2 + q ^ 2 + γ ^ 2) / (2 * γ * q) + lam1) =
        ((p ^ 2 + q ^ 2 + γ ^ 2) + 2 * γ * q * lam) /
          ((p ^ 2 + q ^ 2 + γ ^ 2) + 2 * γ * q * lam1) := by
    have hmul1 : ((p ^ 2 + q ^ 2 + γ ^ 2) / (2 * γ * q) + lam) * (2 * γ * q) =
        (p ^ 2 + q ^ 2 + γ ^ 2) + 2 * γ * q * lam := by
      rw [add_mul, div_mul_cancel₀ _ h2gq]; ring
    have hmul2 : ((p ^ 2 + q ^ 2 + γ ^ 2) / (2 * γ * q) + lam1) * (2 * γ * q) =
        (p ^ 2 + q ^ 2 + γ ^ 2) + 2 * γ * q * lam1 := by
      rw [add_mul, div_mul_cancel₀ _ h2gq]; ring
    rw [← mul_div_mul_right _ _ h2gq, hmul1, hmul2]
  exact hlhs_eq.trans hrhs_eq.symm

/-- For $M$ equivalent channels ($\gamma_c = \gamma$) at $E = 0$, $\pi \nu(0) = 1$,
`sigmaKernelProd` reduces identically to $((x_\gamma(p, q) + \lambda) /
(x_\gamma(p, q) + \lambda_1))^M$. -/
theorem sigmaKernelProd_equivChannels_eq (M : ℕ) {γ p q lam lam1 : ℝ} (hγ : γ ≠ 0) (hq : q ≠ 0)
    (hden : p ^ 2 + q ^ 2 + 2 * γ * q * lam1 + γ ^ 2 ≠ 0) :
    sigmaKernelProd (fun _ : Fin M ↦ γ) 0 (1 / Real.pi) lam lam1 p q =
      ((cartanVar γ p q + lam) / (cartanVar γ p q + lam1)) ^ M := by
  rw [sigmaKernelProd_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_mul : Real.pi * (1 / Real.pi) = 1 := mul_one_div_cancel hpi
  have hterm :
      ((p - γ * 0 / 2) ^ 2 + q ^ 2 + 2 * Real.pi * (1 / Real.pi) * γ * q * lam +
          (Real.pi * (1 / Real.pi) * γ) ^ 2) /
        ((p - γ * 0 / 2) ^ 2 + q ^ 2 + 2 * Real.pi * (1 / Real.pi) * γ * q * lam1 +
          (Real.pi * (1 / Real.pi) * γ) ^ 2) =
      1 - 2 * q * γ * (lam1 - lam) / (p ^ 2 + q ^ 2 + 2 * γ * q * lam1 + γ ^ 2) := by
    have hmul2 : 2 * Real.pi * (1 / Real.pi) = 2 := by rw [mul_assoc, hpi_mul, mul_one]
    rw [hmul2, hpi_mul, one_mul, mul_zero, zero_div, sub_zero]
    rw [one_sub_div hden]
    congr 1
    ring
  rw [hterm, corrGperf1_with_q_eq hγ hq hden]

/-- Counterexample for Eq. `\ref{corrGperf1}`: omitting the factor $q$ in the denominator
$p^2 + q^2 + 2\gamma q \lambda_1 + \gamma^2$ yields $1/9 \ne 5/13$ at
$(p, q, \gamma, \lambda, \lambda_1) = (0, 2, 1, 0, 2)$. -/
theorem erratum_corrG_missing_q :
    1 - 2 * (2 : ℝ) * 1 * (2 - 0) /
        ((0 : ℝ) ^ 2 + 2 ^ 2 + 2 * 1 * 2 + 1 ^ 2) ≠
      (cartanVar 1 0 2 + 0) / (cartanVar 1 0 2 + 2) := by
  rw [cartanVar_def]
  norm_num

/-! ### 2. Denominator Index Typo in Eq. `\ref{twochannonequiv}` -/

/-- Partial-fraction identity deriving the corrected two-channel integrand
$-\frac{F(\lambda, x_1) - F(\lambda, x_2)}{x_1 - x_2} +
\frac{F(\lambda, x_1)}{x_1 - \lambda} + \frac{F(\lambda, x_2)}{x_2 - \lambda}$
from the residues at $\lambda_1 = x_1$ and $\lambda_1 = x_2$. -/
theorem twoChannelPartialFraction_eq (F : ℝ → ℝ → ℝ) {x₁ x₂ lam : ℝ}
    (hx12 : x₁ ≠ x₂) (hx1 : x₁ ≠ lam) (hx2 : x₂ ≠ lam) :
    ((x₁ - lam) * (x₂ - lam) / (x₂ - x₁)) * (F lam x₁ / (x₁ - lam) ^ 2) -
        ((x₁ - lam) * (x₂ - lam) / (x₂ - x₁)) * (F lam x₂ / (x₂ - lam) ^ 2) =
      -(F lam x₁ - F lam x₂) / (x₁ - x₂) +
        (F lam x₁ / (x₁ - lam) + F lam x₂ / (x₂ - lam)) := by
  have h1 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx12.symm
  have h2 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have h3 : x₁ - lam ≠ 0 := sub_ne_zero.mpr hx1
  have h4 : x₂ - lam ≠ 0 := sub_ne_zero.mpr hx2
  field_simp [h1, h2, h3, h4]
  ring

private lemma intervalIntegral_one_div_sub_left {x : ℝ} (hx : 1 < x) :
    (∫ lam in (-1 : ℝ)..1, 1 / (x - lam)) = Real.log ((x + 1) / (x - 1)) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ 1 / t) x (a := -1) (b := 1)
  have hpos1 : 0 < x - 1 := by linarith
  have hpos2 : 0 < x - (-1) := by linarith
  rw [hsub, integral_one_div_of_pos hpos1 hpos2]
  congr 1
  ring

/-- Counterexample for Eq. `\ref{twochannonequiv}`: on $F(\lambda, x) = 1$ at
$(\gamma_1, \gamma_2, u, v) = (1, 2, 1, 2)$ (where $x_1 = 3/2 > 1$ and $x_2 = 9/8 > 1$),
evaluating the printed denominators $x_2 - \lambda_2$ and $x_1 - \lambda_1$ with constants
$(\lambda_1, \lambda_2) = (0, 0)$ yields $28/9$, whereas the corrected radial integral in
`twoChannelDensity` equals $\ln 5 + \ln 17 \ne 28/9$. -/
theorem erratum_twoChannel_index_typo :
    let x₁ := cartanVar 1 1 2;
    let x₂ := cartanVar 2 1 2;
    -(∫ _lam in (-1 : ℝ)..1, ((1 : ℝ) - 1) / (x₁ - x₂)) +
        (∫ _lam in (-1 : ℝ)..1, ((1 : ℝ) / (x₂ - 0) + (1 : ℝ) / (x₁ - 0))) ≠
      -(∫ _lam in (-1 : ℝ)..1, ((1 : ℝ) - 1) / (x₁ - x₂)) +
        (∫ lam in (-1 : ℝ)..1, ((1 : ℝ) / (x₁ - lam) + (1 : ℝ) / (x₂ - lam))) := by
  dsimp only
  have hx1 : cartanVar 1 1 2 = 3 / 2 := by rw [cartanVar_def]; norm_num
  have hx2 : cartanVar 2 1 2 = 9 / 8 := by rw [cartanVar_def]; norm_num
  rw [hx1, hx2]
  have hzero : (∫ _lam in (-1 : ℝ)..1, ((1 : ℝ) - 1) / (3 / 2 - 9 / 8)) = 0 := by
    have hzero_fun : (fun _lam : ℝ ↦ ((1 : ℝ) - 1) / (3 / 2 - 9 / 8)) = fun _ ↦ (0 : ℝ) := by
      ext _; norm_num
    rw [hzero_fun, intervalIntegral.integral_zero]
  have hlhs :
      (∫ _lam in (-1 : ℝ)..1, ((1 : ℝ) / (9 / 8 - 0) + (1 : ℝ) / (3 / 2 - 0))) =
        28 / 9 := by
    rw [intervalIntegral.integral_const]
    norm_num
  have hint1 :
      IntervalIntegrable (fun lam ↦ (1 : ℝ) / (3 / 2 - lam))
        MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hlam
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div continuousAt_const
      (continuousAt_const.sub continuousAt_id) ?_)
    linarith [hlam.1, hlam.2]
  have hint2 :
      IntervalIntegrable (fun lam ↦ (1 : ℝ) / (9 / 8 - lam))
        MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hlam
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div continuousAt_const
      (continuousAt_const.sub continuousAt_id) ?_)
    linarith [hlam.1, hlam.2]
  have hrhs :
      (∫ lam in (-1 : ℝ)..1, ((1 : ℝ) / (3 / 2 - lam) + (1 : ℝ) / (9 / 8 - lam))) =
        Real.log 5 + Real.log 17 := by
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral_one_div_sub_left (by norm_num),
      intervalIntegral_one_div_sub_left (by norm_num)]
    norm_num
  rw [hzero, neg_zero, zero_add, hlhs, hrhs]
  intro heq
  have hzero_add : 0 + (Real.log 5 + Real.log 17) = Real.log 5 + Real.log 17 := zero_add _
  rw [hzero_add] at heq
  have hexp : Real.exp (28 / 9) = 85 := by
    rw [heq, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have hstep : Real.exp (1 / 9 : ℝ) ≤ 9 / 8 := by
    have h1 := Real.add_one_le_exp (-(1 / 9 : ℝ))
    have hpos : (0 : ℝ) < Real.exp (-(1 / 9 : ℝ)) := Real.exp_pos _
    rw [Real.exp_neg] at h1
    have h2 : (8 / 9 : ℝ) ≤ (Real.exp (1 / 9))⁻¹ := by linarith
    have hmul : (8 / 9 : ℝ) * Real.exp (1 / 9) ≤ (Real.exp (1 / 9))⁻¹ * Real.exp (1 / 9) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul
    linarith
  have hpow : Real.exp (28 / 9) ≤ (9 / 8 : ℝ) ^ 28 := by
    have h28 : (28 / 9 : ℝ) = (28 : ℕ) * (1 / 9 : ℝ) := by norm_num
    rw [h28, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hstep 28
  linarith [show (9 / 8 : ℝ) ^ 28 < 85 by norm_num]

/-! ### 3. Gaussian and Cartan Radial Integrals & Missing $y$ in Eqs. `\ref{singlechan0d}`,
`\ref{2chan0dequiv}` -/

private lemma integral_u_sq_mul_exp_neg_mul {b : ℝ} (hb : 0 < b) :
    (∫ u : ℝ, u ^ 2 * Real.exp (-b * u ^ 2)) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have hint : MeasureTheory.Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-b * u ^ 2)) := by
    simpa [mul_comm] using (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num))
  have hsplit : (∫ u : ℝ, u ^ 2 * Real.exp (-b * u ^ 2)) =
      2 * ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-b * u ^ 2) := by
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hint, hcompl,
      MeasureTheory.integral_Iic_eq_integral_Iio]
    have hneg :
        (∫ u in Set.Iio (0 : ℝ), u ^ 2 * Real.exp (-b * u ^ 2)) =
          ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-b * u ^ 2) := by
      have himg : Neg.neg '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨x, hx, rfl⟩; linarith
        · intro hu; exact ⟨-u, by linarith, neg_neg u⟩
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
        (fun _ _ _ _ h ↦ neg_injective h)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp
    rw [hneg, two_mul]
  have hsub :
      (∫ t in Set.Ioi (0 : ℝ), t ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(b * t))) =
        2 * ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-b * u ^ 2) := by
    have himg : (fun u : ℝ ↦ u ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact sq_pos_of_pos hu
      · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
    have hinj_sq : Set.InjOn (fun u : ℝ ↦ u ^ 2) (Set.Ioi (0 : ℝ)) := by
      intro u₁ hu₁ u₂ hu₂ h
      have h1 : 0 < u₁ := Set.mem_Ioi.mp hu₁
      have h2 : 0 < u₂ := Set.mem_Ioi.mp hu₂
      nlinarith
    have hderiv_sq : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * u ^ (2 - 1)) (Set.Ioi (0 : ℝ)) u :=
      fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt
    conv_lhs =>
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hderiv_sq hinj_sq]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    simp only [Nat.add_one_sub_one, pow_one, abs_of_pos (mul_pos two_pos hu_pos),
      smul_eq_mul]
    have hrpow : (u ^ 2) ^ ((3 / 2 : ℝ) - 1) = u := by
      have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow, Real.sqrt_sq hu_pos.le]
    rw [hrpow]
    ring_nf
  rw [hsplit, ← hsub, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hb]
  have hgamma : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hgamma, Real.sqrt_div Real.pi_nonneg]
  have hb_ne : b ≠ 0 := hb.ne'
  have hpow32 : (1 / b) ^ (3 / 2 : ℝ) = (1 / b) * (1 / Real.sqrt b) := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add (one_div_pos.mpr hb), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hpow32]
  field_simp [hb_ne, (Real.sqrt_pos.mpr hb).ne']

private lemma integral_exp_neg_mul_cartanVar {a γ v : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hv : 0 < v) :
    (∫ u : ℝ, Real.exp (-a * cartanVar γ u v)) =
      Real.sqrt (2 * Real.pi * γ * v / a) *
        Real.exp (-a * (v ^ 2 + γ ^ 2) / (2 * γ * v)) := by
  have hden : 2 * γ * v ≠ 0 := by positivity
  have hfactor : ∀ u : ℝ,
      Real.exp (-a * cartanVar γ u v) =
        Real.exp (-a * (v ^ 2 + γ ^ 2) / (2 * γ * v)) *
          Real.exp (-(a / (2 * γ * v)) * u ^ 2) := by
    intro u
    rw [cartanVar_def, ← Real.exp_add]
    congr 1
    field_simp [hden]
    ring
  simp_rw [hfactor]
  rw [MeasureTheory.integral_const_mul, integral_gaussian (a / (2 * γ * v))]
  have hdiv : Real.pi / (a / (2 * γ * v)) = 2 * Real.pi * γ * v / a := by
    field_simp [ha.ne', hden]
  rw [hdiv, mul_comm]

private lemma integral_cartanVar_mul_exp_neg_mul_cartanVar {a γ v : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hv : 0 < v) :
    (∫ u : ℝ, cartanVar γ u v * Real.exp (-a * cartanVar γ u v)) =
      (1 / (2 * a) + (v ^ 2 + γ ^ 2) / (2 * γ * v)) *
        Real.sqrt (2 * Real.pi * γ * v / a) *
          Real.exp (-a * (v ^ 2 + γ ^ 2) / (2 * γ * v)) := by
  have hden : 2 * γ * v ≠ 0 := by positivity
  have hb : 0 < a / (2 * γ * v) := by positivity
  have hsplit : ∀ u : ℝ,
      cartanVar γ u v * Real.exp (-a * cartanVar γ u v) =
        Real.exp (-a * (v ^ 2 + γ ^ 2) / (2 * γ * v)) *
          ((1 / (2 * γ * v)) * (u ^ 2 * Real.exp (-(a / (2 * γ * v)) * u ^ 2)) +
            ((v ^ 2 + γ ^ 2) / (2 * γ * v)) * Real.exp (-(a / (2 * γ * v)) * u ^ 2)) := by
    intro u
    have hexp : Real.exp (-a * cartanVar γ u v) =
        Real.exp (-a * (v ^ 2 + γ ^ 2) / (2 * γ * v)) *
          Real.exp (-(a / (2 * γ * v)) * u ^ 2) := by
      rw [cartanVar_def, ← Real.exp_add]
      congr 1
      field_simp [hden]
      ring
    rw [hexp, cartanVar_def]
    field_simp [hden]
    ring
  simp_rw [hsplit]
  rw [MeasureTheory.integral_const_mul]
  have hint1 :
      MeasureTheory.Integrable
        (fun u : ℝ ↦ (1 / (2 * γ * v)) * (u ^ 2 * Real.exp (-(a / (2 * γ * v)) * u ^ 2))) := by
    refine MeasureTheory.Integrable.const_mul ?_ _
    simpa [mul_comm] using (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num))
  have hint2 :
      MeasureTheory.Integrable
        (fun u : ℝ ↦ ((v ^ 2 + γ ^ 2) / (2 * γ * v)) * Real.exp (-(a / (2 * γ * v)) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_u_sq_mul_exp_neg_mul hb, integral_gaussian]
  have hdiv : Real.pi / (a / (2 * γ * v)) = 2 * Real.pi * γ * v / a := by
    field_simp [ha.ne', hden]
  rw [hdiv]
  field_simp [ha.ne', hden]

private lemma schlomilch_surj (s : ℝ) :
    ∃ t ∈ Set.Ioi (0 : ℝ), t - t⁻¹ = s := by
  let t : ℝ := (s + Real.sqrt (s ^ 2 + 4)) / 2
  have hdisc : s ^ 2 < s ^ 2 + 4 := by linarith
  have hsqrt_pos : |s| < Real.sqrt (s ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) hdisc
  have ht_pos : 0 < t := by
    dsimp [t]
    linarith [neg_abs_le s]
  refine ⟨t, ht_pos, ?_⟩
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hsq : Real.sqrt (s ^ 2 + 4) ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have ht_sq : t ^ 2 - s * t - 1 = 0 := by
    dsimp [t]
    nlinarith [hsq]
  have hmul : t - t⁻¹ = (t ^ 2 - 1) / t := by
    field_simp [ht_ne]
  rw [hmul, show t ^ 2 - 1 = s * t by linarith, mul_div_cancel_right₀ s ht_ne]

private lemma hasDerivWithinAt_schlomilch {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    HasDerivWithinAt (fun x : ℝ ↦ x - x⁻¹) (1 + t⁻¹ ^ 2) (Set.Ioi 0) t := by
  have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  have h := (hasDerivAt_id t).sub (hasDerivAt_inv ht0)
  have heq : (1 - -(t ^ 2)⁻¹ : ℝ) = 1 + t⁻¹ ^ 2 := by
    rw [sub_neg_eq_add, inv_pow]
  rw [heq] at h
  exact h.hasDerivWithinAt

private lemma cauchy_schlomilch_gaussian {c : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), t⁻¹ ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2)) =
      (1 / 2) * Real.sqrt (Real.pi / c) := by
  let φ : ℝ → ℝ := fun t ↦ t - t⁻¹
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (1 + t⁻¹ ^ 2) (Set.Ioi 0) t :=
    fun _ ht ↦ hasDerivWithinAt_schlomilch ht
  have hinj : Set.InjOn φ (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ h
    have ht1 : 0 < t₁ := Set.mem_Ioi.mp ht₁
    have ht2 : 0 < t₂ := Set.mem_Ioi.mp ht₂
    dsimp [φ] at h
    have hmul : (t₁ - t₂) * (t₁ * t₂ + 1) = 0 := by
      have h1 : t₁ - t₁⁻¹ = t₂ - t₂⁻¹ := h
      field_simp [ht1.ne', ht2.ne'] at h1
      linarith
    rcases mul_eq_zero.mp hmul with hsub | hpos
    · exact sub_eq_zero.mp hsub
    · nlinarith
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext s
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    exact schlomilch_surj s
  have hgauss_sub :
      (∫ s : ℝ, Real.exp (-c * s ^ 2)) =
        ∫ t in Set.Ioi (0 : ℝ), (1 + t⁻¹ ^ 2) * Real.exp (-c * (t - t⁻¹) ^ 2) := by
    have h1 : (∫ s : ℝ, Real.exp (-c * s ^ 2)) =
        ∫ s in φ '' Set.Ioi (0 : ℝ), Real.exp (-c * s ^ 2) := by
      rw [himg, MeasureTheory.Measure.restrict_univ]
    rw [h1, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hpos : 0 ≤ 1 + t⁻¹ ^ 2 := by positivity
    rw [abs_of_nonneg hpos]
    simp [φ, smul_eq_mul]
  have hinv_img : Inv.inv '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact inv_pos.mpr hu
    · intro ht; exact ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩
  have hinv_eq :
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * (t - t⁻¹) ^ 2)) =
        ∫ t in Set.Ioi (0 : ℝ), t⁻¹ ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2) := by
    conv_lhs =>
      rw [← hinv_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t ht ↦ (hasDerivAt_inv (Set.mem_Ioi.mp ht).ne').hasDerivWithinAt)
        (fun _ _ _ _ h ↦ inv_injective h)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have habs : |-(t ^ 2)⁻¹| = t⁻¹ ^ 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity), inv_pow]
    have hsq : (t⁻¹ - t) ^ 2 = (t - t⁻¹) ^ 2 := by ring
    simp only [habs, smul_eq_mul, inv_inv]
    rw [hsq]
  have hint_all :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 + t⁻¹ ^ 2) * Real.exp (-c * (t - t⁻¹) ^ 2))
        (Set.Ioi 0) := by
    have h1 : MeasureTheory.Integrable (fun s : ℝ ↦ Real.exp (-c * s ^ 2)) :=
      integrable_exp_neg_mul_sq hc
    rw [← MeasureTheory.integrableOn_univ, ← himg,
      MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hderiv hinj] at h1
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [φ]
    rw [abs_of_nonneg (by positivity), smul_eq_mul]
  have hint1 :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-c * (t - t⁻¹) ^ 2)) (Set.Ioi 0) := by
    refine hint_all.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    nlinarith [Real.exp_pos (-c * (t - t⁻¹) ^ 2), sq_nonneg t⁻¹]
  have hint2 :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ t⁻¹ ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2))
        (Set.Ioi 0) := by
    refine hint_all.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    nlinarith [Real.exp_pos (-c * (t - t⁻¹) ^ 2)]
  have hsum :
      (∫ t in Set.Ioi (0 : ℝ), (1 + t⁻¹ ^ 2) * Real.exp (-c * (t - t⁻¹) ^ 2)) =
        2 * ∫ t in Set.Ioi (0 : ℝ), t⁻¹ ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2) := by
    have hadd : (fun t : ℝ ↦ (1 + t⁻¹ ^ 2) * Real.exp (-c * (t - t⁻¹) ^ 2)) =
        fun t ↦ Real.exp (-c * (t - t⁻¹) ^ 2) + t⁻¹ ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2) := by
      ext t; ring
    rw [hadd, MeasureTheory.integral_add hint1 hint2, hinv_eq]
    ring
  rw [integral_gaussian c, hsum] at hgauss_sub
  linarith

private lemma cauchy_schlomilch_sq_gaussian {c : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2)) =
      (1 / (4 * c)) * Real.sqrt (Real.pi / c) := by
  let φ : ℝ → ℝ := fun t ↦ t - t⁻¹
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (1 + t⁻¹ ^ 2) (Set.Ioi 0) t :=
    fun _ ht ↦ hasDerivWithinAt_schlomilch ht
  have hinj : Set.InjOn φ (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ h
    have ht1 : 0 < t₁ := Set.mem_Ioi.mp ht₁
    have ht2 : 0 < t₂ := Set.mem_Ioi.mp ht₂
    dsimp [φ] at h
    have hmul : (t₁ - t₂) * (t₁ * t₂ + 1) = 0 := by
      have h1 : t₁ - t₁⁻¹ = t₂ - t₂⁻¹ := h
      field_simp [ht1.ne', ht2.ne'] at h1
      linarith
    rcases mul_eq_zero.mp hmul with hsub | hpos
    · exact sub_eq_zero.mp hsub
    · nlinarith
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext s
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    exact schlomilch_surj s
  have hgauss_sub :
      (∫ s : ℝ, s ^ 2 * Real.exp (-c * s ^ 2)) =
        ∫ t in Set.Ioi (0 : ℝ),
          (1 + t⁻¹ ^ 2) * (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2) := by
    have h1 : (∫ s : ℝ, s ^ 2 * Real.exp (-c * s ^ 2)) =
        ∫ s in φ '' Set.Ioi (0 : ℝ), s ^ 2 * Real.exp (-c * s ^ 2) := by
      rw [himg, MeasureTheory.Measure.restrict_univ]
    rw [h1, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hpos : 0 ≤ 1 + t⁻¹ ^ 2 := by positivity
    rw [abs_of_nonneg hpos]
    simp only [φ, smul_eq_mul]
    ring
  have hinv_img : Inv.inv '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact inv_pos.mpr hu
    · intro ht; exact ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩
  have hinv_eq :
      (∫ t in Set.Ioi (0 : ℝ), (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2)) =
        ∫ t in Set.Ioi (0 : ℝ), t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2) := by
    conv_lhs =>
      rw [← hinv_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t ht ↦ (hasDerivAt_inv (Set.mem_Ioi.mp ht).ne').hasDerivWithinAt)
        (fun _ _ _ _ h ↦ inv_injective h)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have habs : |-(t ^ 2)⁻¹| = t⁻¹ ^ 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity), inv_pow]
    have hsq : (t⁻¹ - t) ^ 2 = (t - t⁻¹) ^ 2 := by ring
    simp only [habs, smul_eq_mul, inv_inv]
    rw [hsq]
    ring
  have hint_all :
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (1 + t⁻¹ ^ 2) * (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2))
        (Set.Ioi 0) := by
    have h1 : MeasureTheory.Integrable (fun s : ℝ ↦ s ^ 2 * Real.exp (-c * s ^ 2)) := by
      simpa [mul_comm] using (integrable_rpow_mul_exp_neg_mul_sq hc (s := 2) (by norm_num))
    rw [← MeasureTheory.integrableOn_univ, ← himg,
      MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hderiv hinj] at h1
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [φ]
    rw [abs_of_nonneg (by positivity), smul_eq_mul, mul_assoc]
  have hint1 :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2))
        (Set.Ioi 0) := by
    refine hint_all.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    nlinarith [mul_nonneg (sq_nonneg (t - t⁻¹)) (Real.exp_nonneg (-c * (t - t⁻¹) ^ 2)),
      sq_nonneg t⁻¹]
  have hint2 :
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2)) (Set.Ioi 0) := by
    refine hint_all.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_nonneg _))]
    nlinarith [mul_nonneg (sq_nonneg (t - t⁻¹)) (Real.exp_nonneg (-c * (t - t⁻¹) ^ 2))]
  have hsum :
      (∫ t in Set.Ioi (0 : ℝ), (1 + t⁻¹ ^ 2) * (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2)) =
        2 * ∫ t in Set.Ioi (0 : ℝ), t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2) := by
    have hadd : (fun t : ℝ ↦ (1 + t⁻¹ ^ 2) * (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2)) =
        fun t ↦ (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2) +
          t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-c * (t - t⁻¹) ^ 2) := by
      ext t; ring
    rw [hadd, MeasureTheory.integral_add hint1 hint2, hinv_eq]
    ring
  rw [integral_u_sq_mul_exp_neg_mul hc, hsum] at hgauss_sub
  have hhalf :
      (1 / (2 * c)) * Real.sqrt (Real.pi / c) = 2 * ((1 / (4 * c)) * Real.sqrt (Real.pi / c)) := by
    ring
  linarith

private lemma integral_Ioi_u_exp_neg_mul_cartanVar {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
      (∫ u : ℝ, Real.exp (-a * cartanVar γ u v))) = Real.exp (-a) / a := by
  have himg : (fun t : ℝ ↦ γ * t ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; positivity
    · intro hv
      refine ⟨Real.sqrt (v / γ), Real.sqrt_pos.mpr (div_pos hv hγ), ?_⟩
      rw [Real.sq_sqrt (div_pos hv hγ).le, mul_div_cancel₀ _ hγ.ne']
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ γ * t ^ 2)
      (γ * ((2 : ℝ) * t ^ (2 - 1))) (Set.Ioi 0) t :=
    fun t _ ↦ ((hasDerivAt_pow 2 t).const_mul γ).hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ ↦ γ * t ^ 2) (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 : 0 < t₁ := Set.mem_Ioi.mp ht₁
    have h2 : 0 < t₂ := Set.mem_Ioi.mp ht₂
    have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_left_cancel₀ hγ.ne' h
    have hdiff : (t₁ - t₂) * (t₁ + t₂) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h0 | h0 <;> linarith
  have hsub :
      (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
        (∫ u : ℝ, Real.exp (-a * cartanVar γ u v))) =
      ∫ t in Set.Ioi (0 : ℝ), |γ * ((2 : ℝ) * t ^ (2 - 1))| •
        ((1 / (2 * Real.pi * (γ * t ^ 2) ^ 2)) *
          (∫ u : ℝ, Real.exp (-a * cartanVar γ u (γ * t ^ 2)))) := by
    conv_lhs =>
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hderiv hinj]
  have hcongr :
      (∫ t in Set.Ioi (0 : ℝ), |γ * ((2 : ℝ) * t ^ (2 - 1))| •
        ((1 / (2 * Real.pi * (γ * t ^ 2) ^ 2)) *
          (∫ u : ℝ, Real.exp (-a * cartanVar γ u (γ * t ^ 2))))) =
      (Real.exp (-a) * Real.sqrt (2 / (Real.pi * a))) *
        ∫ t in Set.Ioi (0 : ℝ), t⁻¹ ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [integral_exp_neg_mul_cartanVar ha hγ (by positivity)]
    have habs : |γ * ((2 : ℝ) * t ^ (2 - 1))| = 2 * γ * t := by
      simp only [Nat.add_one_sub_one, pow_one]
      rw [abs_of_pos (by positivity)]
      ring
    rw [habs, smul_eq_mul]
    have hexp_eq :
        Real.exp (-a * ((γ * t ^ 2) ^ 2 + γ ^ 2) / (2 * γ * (γ * t ^ 2))) =
          Real.exp (-a) * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hγ.ne', ht_pos.ne']
      ring
    rw [hexp_eq]
    have hsqrt_eq :
        Real.sqrt (2 * Real.pi * γ * (γ * t ^ 2) / a) =
          γ * t * Real.sqrt (2 * Real.pi / a) := by
      have hprod : 2 * Real.pi * γ * (γ * t ^ 2) / a = (γ * t) ^ 2 * (2 * Real.pi / a) := by
        ring
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul two_pos.le, Real.sqrt_mul Real.pi_pos.le]
    field_simp [hγ.ne', ht_pos.ne', (Real.sqrt_pos.mpr ha).ne', Real.pi_ne_zero,
      (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
    rw [Real.sq_sqrt Real.pi_pos.le]
  have hsqrt_half :
      Real.sqrt (Real.pi / (a / 2)) = Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt a := by
    rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_div ha.le]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr ha).ne']
  rw [hsub, hcongr, cauchy_schlomilch_gaussian (by positivity), hsqrt_half,
    Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrta_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp [ha.ne', hsqrt2_ne, hsqrtpi_ne, hsqrta_ne]
  rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt ha.le]

private lemma integral_Ioi_u_cartanVar_mul_exp_neg_mul_cartanVar {a γ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) :
    (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
      (∫ u : ℝ, cartanVar γ u v * Real.exp (-a * cartanVar γ u v))) =
      Real.exp (-a) * (1 / a + 1 / a ^ 2) := by
  have himg : (fun t : ℝ ↦ γ * t ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; positivity
    · intro hv
      refine ⟨Real.sqrt (v / γ), Real.sqrt_pos.mpr (div_pos hv hγ), ?_⟩
      rw [Real.sq_sqrt (div_pos hv hγ).le, mul_div_cancel₀ _ hγ.ne']
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ γ * t ^ 2)
      (γ * ((2 : ℝ) * t ^ (2 - 1))) (Set.Ioi 0) t :=
    fun t _ ↦ ((hasDerivAt_pow 2 t).const_mul γ).hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ ↦ γ * t ^ 2) (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 : 0 < t₁ := Set.mem_Ioi.mp ht₁
    have h2 : 0 < t₂ := Set.mem_Ioi.mp ht₂
    have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_left_cancel₀ hγ.ne' h
    have hdiff : (t₁ - t₂) * (t₁ + t₂) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h0 | h0 <;> linarith
  have hsub :
      (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
        (∫ u : ℝ, cartanVar γ u v * Real.exp (-a * cartanVar γ u v))) =
      ∫ t in Set.Ioi (0 : ℝ), |γ * ((2 : ℝ) * t ^ (2 - 1))| •
        ((1 / (2 * Real.pi * (γ * t ^ 2) ^ 2)) *
          (∫ u : ℝ, cartanVar γ u (γ * t ^ 2) * Real.exp (-a * cartanVar γ u (γ * t ^ 2)))) := by
    conv_lhs =>
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hderiv hinj]
  have hcongr :
      (∫ t in Set.Ioi (0 : ℝ), |γ * ((2 : ℝ) * t ^ (2 - 1))| •
        ((1 / (2 * Real.pi * (γ * t ^ 2) ^ 2)) *
          (∫ u : ℝ, cartanVar γ u (γ * t ^ 2) * Real.exp (-a * cartanVar γ u (γ * t ^ 2))))) =
      (Real.exp (-a) * Real.sqrt (2 / (Real.pi * a))) *
        ∫ t in Set.Ioi (0 : ℝ),
          ((1 / (2 * a) + 1) * (t⁻¹ ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2)) +
            (1 / 2) * (t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [integral_cartanVar_mul_exp_neg_mul_cartanVar ha hγ (by positivity)]
    have habs : |γ * ((2 : ℝ) * t ^ (2 - 1))| = 2 * γ * t := by
      simp only [Nat.add_one_sub_one, pow_one]
      rw [abs_of_pos (by positivity)]
      ring
    rw [habs, smul_eq_mul]
    have hexp_eq :
        Real.exp (-a * ((γ * t ^ 2) ^ 2 + γ ^ 2) / (2 * γ * (γ * t ^ 2))) =
          Real.exp (-a) * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hγ.ne', ht_pos.ne']
      ring
    have hsqrt_eq :
        Real.sqrt (2 * Real.pi * γ * (γ * t ^ 2) / a) =
          γ * t * Real.sqrt (2 * Real.pi / a) := by
      have hprod : 2 * Real.pi * γ * (γ * t ^ 2) / a = (γ * t) ^ 2 * (2 * Real.pi / a) := by
        ring
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hquad_eq :
        1 / (2 * a) + ((γ * t ^ 2) ^ 2 + γ ^ 2) / (2 * γ * (γ * t ^ 2)) =
          (1 / (2 * a) + 1) + (1 / 2) * (t - t⁻¹) ^ 2 := by
      field_simp [ha.ne', hγ.ne', ht_pos.ne']
      ring
    rw [hexp_eq, hsqrt_eq, hquad_eq, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul two_pos.le, Real.sqrt_mul Real.pi_pos.le]
    field_simp [ha.ne', hγ.ne', ht_pos.ne', (Real.sqrt_pos.mpr ha).ne', Real.pi_ne_zero,
      (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
    rw [Real.sq_sqrt Real.pi_pos.le]
  have hintA :
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (1 / (2 * a) + 1) * (t⁻¹ ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2)))
        (Set.Ioi 0) := by
    have hcs := cauchy_schlomilch_gaussian (c := a / 2) (by positivity)
    have hne : (∫ t in Set.Ioi (0 : ℝ), t⁻¹ ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2)) ≠ 0 := by
      rw [hcs]; positivity
    have h1 :
        MeasureTheory.IntegrableOn
          (fun t : ℝ ↦ (∫ s in Set.Ioi (0 : ℝ), s⁻¹ ^ 2 * Real.exp (-(a / 2) * (s - s⁻¹) ^ 2))⁻¹ *
            (t⁻¹ ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2))) (Set.Ioi 0) :=
      MeasureTheory.integrable_of_integral_eq_one (by
        rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hne])
    have h2 := h1.const_mul (∫ s in Set.Ioi (0 : ℝ), s⁻¹ ^ 2 * Real.exp (-(a / 2) * (s - s⁻¹) ^ 2))
    have heq :
        (fun t : ℝ ↦
          (∫ s in Set.Ioi (0 : ℝ), s⁻¹ ^ 2 * Real.exp (-(a / 2) * (s - s⁻¹) ^ 2)) *
            ((∫ s in Set.Ioi (0 : ℝ), s⁻¹ ^ 2 * Real.exp (-(a / 2) * (s - s⁻¹) ^ 2))⁻¹ *
              (t⁻¹ ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2)))) =
        fun t ↦ t⁻¹ ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2) := by
      ext t; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [heq] at h2
    exact h2.const_mul _
  have hintB :
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (1 / 2) * (t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2)))
        (Set.Ioi 0) := by
    have hcs := cauchy_schlomilch_sq_gaussian (c := a / 2) (by positivity)
    have hne :
        (∫ t in Set.Ioi (0 : ℝ), t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2)) ≠
          0 := by
      rw [hcs]; positivity
    have h1 :
        MeasureTheory.IntegrableOn
          (fun t : ℝ ↦
            (∫ s in Set.Ioi (0 : ℝ),
              s⁻¹ ^ 2 * (s - s⁻¹) ^ 2 * Real.exp (-(a / 2) * (s - s⁻¹) ^ 2))⁻¹ *
              (t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2))) (Set.Ioi 0) :=
      MeasureTheory.integrable_of_integral_eq_one (by
        rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hne])
    have h2 := h1.const_mul
      (∫ s in Set.Ioi (0 : ℝ), s⁻¹ ^ 2 * (s - s⁻¹) ^ 2 * Real.exp (-(a / 2) * (s - s⁻¹) ^ 2))
    have heq :
        (fun t : ℝ ↦
          (∫ s in Set.Ioi (0 : ℝ),
            s⁻¹ ^ 2 * (s - s⁻¹) ^ 2 * Real.exp (-(a / 2) * (s - s⁻¹) ^ 2)) *
            ((∫ s in Set.Ioi (0 : ℝ),
              s⁻¹ ^ 2 * (s - s⁻¹) ^ 2 * Real.exp (-(a / 2) * (s - s⁻¹) ^ 2))⁻¹ *
              (t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2)))) =
        fun t ↦ t⁻¹ ^ 2 * (t - t⁻¹) ^ 2 * Real.exp (-(a / 2) * (t - t⁻¹) ^ 2) := by
      ext t; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [heq] at h2
    exact h2.const_mul _
  have hsqrt_half :
      Real.sqrt (Real.pi / (a / 2)) = Real.sqrt 2 * Real.sqrt Real.pi / Real.sqrt a := by
    rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_div ha.le]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr ha).ne']
  rw [hsub, hcongr, MeasureTheory.integral_add hintA hintB, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, cauchy_schlomilch_gaussian (by positivity),
    cauchy_schlomilch_sq_gaussian (by positivity), hsqrt_half, Real.sqrt_div (by positivity),
    Real.sqrt_mul Real.pi_pos.le]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrta_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp [ha.ne', hsqrt2_ne, hsqrtpi_ne, hsqrta_ne]
  rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt ha.le]
  ring

private lemma integral_u_densityZeroDimOneChannel_eq {y γ v : ℝ} (hy : 0 < y) (hγ : 0 < γ)
    (hv : 0 < v) :
    (∫ u : ℝ, densityZeroDimOneChannel y γ u v) =
      (1 / (2 * Real.pi * v ^ 2)) *
        ((y * Real.cosh y - Real.sinh y) * (∫ u : ℝ, Real.exp (-y * cartanVar γ u v)) +
          (y * Real.sinh y) * (∫ u : ℝ, cartanVar γ u v * Real.exp (-y * cartanVar γ u v))) := by
  have hden : 2 * γ * v ≠ 0 := by positivity
  have hb : 0 < y / (2 * γ * v) := by positivity
  have hint1 : MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-y * cartanVar γ u v)) := by
    have hfac : (fun u : ℝ ↦ Real.exp (-y * cartanVar γ u v)) =
        fun u ↦ Real.exp (-y * (v ^ 2 + γ ^ 2) / (2 * γ * v)) *
          Real.exp (-(y / (2 * γ * v)) * u ^ 2) := by
      ext u; rw [cartanVar_def, ← Real.exp_add]; congr 1; field_simp [hden]; ring
    rw [hfac]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hint2 :
      MeasureTheory.Integrable (fun u : ℝ ↦ cartanVar γ u v * Real.exp (-y * cartanVar γ u v)) := by
    have hfac : (fun u : ℝ ↦ cartanVar γ u v * Real.exp (-y * cartanVar γ u v)) =
        fun u ↦ Real.exp (-y * (v ^ 2 + γ ^ 2) / (2 * γ * v)) *
          ((1 / (2 * γ * v)) * (u ^ 2 * Real.exp (-(y / (2 * γ * v)) * u ^ 2)) +
            ((v ^ 2 + γ ^ 2) / (2 * γ * v)) * Real.exp (-(y / (2 * γ * v)) * u ^ 2)) := by
      ext u
      have hexp : Real.exp (-y * cartanVar γ u v) =
          Real.exp (-y * (v ^ 2 + γ ^ 2) / (2 * γ * v)) *
            Real.exp (-(y / (2 * γ * v)) * u ^ 2) := by
        rw [cartanVar_def, ← Real.exp_add]; congr 1; field_simp [hden]; ring
      rw [hexp, cartanVar_def]; field_simp [hden]; ring
    rw [hfac]
    refine MeasureTheory.Integrable.const_mul (MeasureTheory.Integrable.add ?_ ?_) _
    · refine MeasureTheory.Integrable.const_mul ?_ _
      simpa [mul_comm] using (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num))
    · exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hpoint : (fun u : ℝ ↦ densityZeroDimOneChannel y γ u v) =
      fun u ↦ (1 / (2 * Real.pi * v ^ 2)) *
        ((y * Real.cosh y - Real.sinh y) * Real.exp (-y * cartanVar γ u v) +
          (y * Real.sinh y) * (cartanVar γ u v * Real.exp (-y * cartanVar γ u v))) := by
    ext u
    rw [densityZeroDimOneChannel_def]
    dsimp only
    ring
  rw [hpoint, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (hint1.const_mul _) (hint2.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

private lemma integrableOn_exp_neg_mul_cartanVar {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦ (1 / (2 * Real.pi * v ^ 2)) *
      (∫ u : ℝ, Real.exp (-a * cartanVar γ u v))) (Set.Ioi 0) := by
  have hval := integral_Ioi_u_exp_neg_mul_cartanVar ha hγ
  have hne : (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
      (∫ u : ℝ, Real.exp (-a * cartanVar γ u v))) ≠ 0 := by
    rw [hval]; positivity
  have h1 :
      MeasureTheory.IntegrableOn
        (fun v : ℝ ↦ (∫ s in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * s ^ 2)) *
          (∫ u : ℝ, Real.exp (-a * cartanVar γ u s)))⁻¹ *
          ((1 / (2 * Real.pi * v ^ 2)) * (∫ u : ℝ, Real.exp (-a * cartanVar γ u v))))
        (Set.Ioi 0) :=
    MeasureTheory.integrable_of_integral_eq_one (by
      rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hne])
  have h2 := h1.const_mul
    (∫ s in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * s ^ 2)) *
      (∫ u : ℝ, Real.exp (-a * cartanVar γ u s)))
  have heq :
      (fun v : ℝ ↦
        (∫ s in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * s ^ 2)) *
          (∫ u : ℝ, Real.exp (-a * cartanVar γ u s))) *
          ((∫ s in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * s ^ 2)) *
            (∫ u : ℝ, Real.exp (-a * cartanVar γ u s)))⁻¹ *
            ((1 / (2 * Real.pi * v ^ 2)) * (∫ u : ℝ, Real.exp (-a * cartanVar γ u v))))) =
      fun v ↦ (1 / (2 * Real.pi * v ^ 2)) * (∫ u : ℝ, Real.exp (-a * cartanVar γ u v)) := by
    ext v; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [heq] at h2
  exact h2

private lemma integrableOn_cartanVar_mul_exp_neg_mul_cartanVar {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    MeasureTheory.IntegrableOn (fun v : ℝ ↦ (1 / (2 * Real.pi * v ^ 2)) *
      (∫ u : ℝ, cartanVar γ u v * Real.exp (-a * cartanVar γ u v))) (Set.Ioi 0) := by
  have hval := integral_Ioi_u_cartanVar_mul_exp_neg_mul_cartanVar ha hγ
  have hne : (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
      (∫ u : ℝ, cartanVar γ u v * Real.exp (-a * cartanVar γ u v))) ≠ 0 := by
    rw [hval]; positivity
  have h1 :
      MeasureTheory.IntegrableOn
        (fun v : ℝ ↦ (∫ s in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * s ^ 2)) *
          (∫ u : ℝ, cartanVar γ u s * Real.exp (-a * cartanVar γ u s)))⁻¹ *
          ((1 / (2 * Real.pi * v ^ 2)) *
            (∫ u : ℝ, cartanVar γ u v * Real.exp (-a * cartanVar γ u v))))
        (Set.Ioi 0) :=
    MeasureTheory.integrable_of_integral_eq_one (by
      rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hne])
  have h2 := h1.const_mul
    (∫ s in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * s ^ 2)) *
      (∫ u : ℝ, cartanVar γ u s * Real.exp (-a * cartanVar γ u s)))
  have heq :
      (fun v : ℝ ↦
        (∫ s in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * s ^ 2)) *
          (∫ u : ℝ, cartanVar γ u s * Real.exp (-a * cartanVar γ u s))) *
          ((∫ s in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * s ^ 2)) *
            (∫ u : ℝ, cartanVar γ u s * Real.exp (-a * cartanVar γ u s)))⁻¹ *
            ((1 / (2 * Real.pi * v ^ 2)) *
              (∫ u : ℝ, cartanVar γ u v * Real.exp (-a * cartanVar γ u v))))) =
      fun v ↦ (1 / (2 * Real.pi * v ^ 2)) *
        (∫ u : ℝ, cartanVar γ u v * Real.exp (-a * cartanVar γ u v)) := by
    ext v; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [heq] at h2
  exact h2

/-- Total eigenvalue normalization for the corrected single-channel zero-dimensional density:
$\int_0^\infty \int_{-\infty}^\infty \rho_{0d, M=1}(u, v)\, du\, dv = 1$ for all $y > 0$ and
$\gamma > 0$. -/
theorem integral_densityZeroDimOneChannel_eq_one {y γ : ℝ} (hy : 0 < y) (hγ : 0 < γ) :
    (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, densityZeroDimOneChannel y γ u v) = 1 := by
  have hint0 := integrableOn_exp_neg_mul_cartanVar hy hγ
  have hint1 := integrableOn_cartanVar_mul_exp_neg_mul_cartanVar hy hγ
  have hcongr :
      (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, densityZeroDimOneChannel y γ u v) =
        (y * Real.cosh y - Real.sinh y) *
          (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
            (∫ u : ℝ, Real.exp (-y * cartanVar γ u v))) +
        (y * Real.sinh y) *
          (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
            (∫ u : ℝ, cartanVar γ u v * Real.exp (-y * cartanVar γ u v))) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hint0.const_mul _) (hint1.const_mul _)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    rw [integral_u_densityZeroDimOneChannel_eq hy hγ (Set.mem_Ioi.mp hv)]
    ring
  rw [hcongr, integral_Ioi_u_exp_neg_mul_cartanVar hy hγ,
    integral_Ioi_u_cartanVar_mul_exp_neg_mul_cartanVar hy hγ]
  have hy_ne : y ≠ 0 := hy.ne'
  have hcombine :
      (y * Real.cosh y - Real.sinh y) * (Real.exp (-y) / y) +
        (y * Real.sinh y) * (Real.exp (-y) * (1 / y + 1 / y ^ 2)) =
      Real.exp (-y) * (Real.cosh y + Real.sinh y) := by
    field_simp [hy_ne]
    ring
  rw [hcombine, Real.cosh_add_sinh, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Counterexample for Eq. `\ref{singlechan0d}`: omitting the factor $y$ in $\exp(-x_\gamma)$
breaks total eigenvalue normalization ($\int_0^\infty \int_{-\infty}^\infty \rho\,du\,dv \ne 1$)
at $(y, \gamma) = (2, 1)$. -/
theorem erratum_zeroDimOneChannel_missing_y :
    (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
      let x := cartanVar 1 u v
      (1 / (2 * Real.pi * v ^ 2)) * Real.exp (-x) *
        (2 * Real.cosh 2 - Real.sinh 2 * (1 - 2 * x))) ≠ 1 := by
  have hint0 := integrableOn_exp_neg_mul_cartanVar zero_lt_one zero_lt_one
  have hint1 := integrableOn_cartanVar_mul_exp_neg_mul_cartanVar zero_lt_one zero_lt_one
  have hval :
      (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        let x := cartanVar 1 u v
        (1 / (2 * Real.pi * v ^ 2)) * Real.exp (-x) *
          (2 * Real.cosh 2 - Real.sinh 2 * (1 - 2 * x))) =
      Real.exp (-1) * (2 * Real.cosh 2 + 3 * Real.sinh 2) := by
    have hstep :
        (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
          let x := cartanVar 1 u v
          (1 / (2 * Real.pi * v ^ 2)) * Real.exp (-x) *
            (2 * Real.cosh 2 - Real.sinh 2 * (1 - 2 * x))) =
        (2 * Real.cosh 2 - Real.sinh 2) *
          (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
            (∫ u : ℝ, Real.exp (-1 * cartanVar 1 u v))) +
        (2 * Real.sinh 2) *
          (∫ v in Set.Ioi (0 : ℝ), (1 / (2 * Real.pi * v ^ 2)) *
            (∫ u : ℝ, cartanVar 1 u v * Real.exp (-1 * cartanVar 1 u v))) := by
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add (hint0.const_mul _) (hint1.const_mul _)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv_pos : 0 < v := Set.mem_Ioi.mp hv
      have hb : 0 < (1 : ℝ) / (2 * 1 * v) := by positivity
      have hi1 : MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-1 * cartanVar 1 u v)) := by
        have hfac : (fun u : ℝ ↦ Real.exp (-1 * cartanVar 1 u v)) =
            fun u ↦ Real.exp (-1 * (v ^ 2 + 1 ^ 2) / (2 * 1 * v)) *
              Real.exp (-((1 : ℝ) / (2 * 1 * v)) * u ^ 2) := by
          ext u; rw [cartanVar_def, ← Real.exp_add]; congr 1; field_simp [hv_pos.ne']; ring
        rw [hfac]; exact (integrable_exp_neg_mul_sq hb).const_mul _
      have hi2 :
          MeasureTheory.Integrable
            (fun u : ℝ ↦ cartanVar 1 u v * Real.exp (-1 * cartanVar 1 u v)) := by
        have hfac : (fun u : ℝ ↦ cartanVar 1 u v * Real.exp (-1 * cartanVar 1 u v)) =
            fun u ↦ Real.exp (-1 * (v ^ 2 + 1 ^ 2) / (2 * 1 * v)) *
              ((1 / (2 * 1 * v)) * (u ^ 2 * Real.exp (-((1 : ℝ) / (2 * 1 * v)) * u ^ 2)) +
                ((v ^ 2 + 1 ^ 2) / (2 * 1 * v)) * Real.exp (-((1 : ℝ) / (2 * 1 * v)) * u ^ 2)) := by
          ext u
          have hexp : Real.exp (-1 * cartanVar 1 u v) =
              Real.exp (-1 * (v ^ 2 + 1 ^ 2) / (2 * 1 * v)) *
                Real.exp (-((1 : ℝ) / (2 * 1 * v)) * u ^ 2) := by
            rw [cartanVar_def, ← Real.exp_add]; congr 1; field_simp [hv_pos.ne']; ring
          rw [hexp, cartanVar_def]; field_simp [hv_pos.ne']; ring
        rw [hfac]
        refine MeasureTheory.Integrable.const_mul (MeasureTheory.Integrable.add ?_ ?_) _
        · refine MeasureTheory.Integrable.const_mul ?_ _
          simpa [mul_comm] using (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num))
        · exact (integrable_exp_neg_mul_sq hb).const_mul _
      have hinner :
          (∫ u : ℝ,
            let x := cartanVar 1 u v
            (1 / (2 * Real.pi * v ^ 2)) * Real.exp (-x) *
              (2 * Real.cosh 2 - Real.sinh 2 * (1 - 2 * x))) =
          (1 / (2 * Real.pi * v ^ 2)) *
            ((2 * Real.cosh 2 - Real.sinh 2) * (∫ u : ℝ, Real.exp (-1 * cartanVar 1 u v)) +
              (2 * Real.sinh 2) *
                (∫ u : ℝ, cartanVar 1 u v * Real.exp (-1 * cartanVar 1 u v))) := by
        have hp :
            (fun u : ℝ ↦
              let x := cartanVar 1 u v
              (1 / (2 * Real.pi * v ^ 2)) * Real.exp (-x) *
                (2 * Real.cosh 2 - Real.sinh 2 * (1 - 2 * x))) =
            fun u ↦ (1 / (2 * Real.pi * v ^ 2)) *
              ((2 * Real.cosh 2 - Real.sinh 2) * Real.exp (-1 * cartanVar 1 u v) +
                (2 * Real.sinh 2) * (cartanVar 1 u v * Real.exp (-1 * cartanVar 1 u v))) := by
          ext u; dsimp only; ring_nf
        rw [hp, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_add (hi1.const_mul _) (hi2.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [hinner]
      ring
    rw [hstep, integral_Ioi_u_exp_neg_mul_cartanVar zero_lt_one zero_lt_one,
      integral_Ioi_u_cartanVar_mul_exp_neg_mul_cartanVar zero_lt_one zero_lt_one]
    ring
  rw [hval]
  have he1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  have hcos : Real.cosh 2 = (Real.exp 2 + (Real.exp 2)⁻¹) / 2 := by
    rw [Real.cosh_eq 2, Real.exp_neg]
  have hsin : Real.sinh 2 = (Real.exp 2 - (Real.exp 2)⁻¹) / 2 := by
    rw [Real.sinh_eq 2, Real.exp_neg]
  have hinv_pos : 0 < (Real.exp 2)⁻¹ := inv_pos.mpr (Real.exp_pos 2)
  have hinv_lt : (Real.exp 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hexp_inv : (Real.exp 1)⁻¹ = Real.exp (-1) := (Real.exp_neg 1).symm
  have hmul_pos : 1 < Real.exp (-1) * (2 * Real.cosh 2 + 3 * Real.sinh 2) := by
    have hlin : (2 * Real.cosh 2 + 3 * Real.sinh 2) =
        (5 * Real.exp 2 - (Real.exp 2)⁻¹) / 2 := by rw [hcos, hsin]; ring
    rw [hlin, ← hexp_inv, inv_mul_eq_div, one_lt_div (Real.exp_pos 1)]
    have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  linarith

/-! ### 4. Missing $y$ Factors in Eq. `\ref{2chan0dequiv}` -/

/-- Counterexample for Eq. `\ref{2chan0dequiv}`: omitting the $y$ factors in
$\exp(-y x_\gamma)$, $y^2(x_\gamma^2 - 1) - 2 y x_\gamma$, and $\sinh y\,(1 - y x_\gamma)$
produces a strictly larger value than `densityZeroDimTwoChannel 2 1 0 1` at
$(y, \gamma, u, v) = (2, 1, 0, 1)$. -/
theorem erratum_zeroDimTwoChannel_missing_y :
    let x := cartanVar 1 0 1
    (1 / (2 * Real.pi * (1 : ℝ) ^ 2)) * Real.exp (-x) *
        (Real.sinh 2 * (2 * (x ^ 2 - 1) - 2 * x) +
          2 * (2 * Real.cosh 2 - Real.sinh (1 - 2 * x))) ≠
      densityZeroDimTwoChannel 2 1 0 1 := by
  dsimp only
  rw [densityZeroDimTwoChannel_def]
  dsimp only
  have hx : cartanVar 1 0 1 = 1 := by rw [cartanVar_def]; norm_num
  rw [hx]
  have hsinh_neg : Real.sinh (1 - 2 * (1 : ℝ)) = -Real.sinh 1 := by
    have h1 : (1 - 2 * (1 : ℝ)) = -1 := by norm_num
    rw [h1, Real.sinh_neg]
  rw [hsinh_neg]
  have he1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  have hcos2 : Real.cosh 2 = (Real.exp 2 + (Real.exp 2)⁻¹) / 2 := by
    rw [Real.cosh_eq 2, Real.exp_neg]
  have hsin2 : Real.sinh 2 = (Real.exp 2 - (Real.exp 2)⁻¹) / 2 := by
    rw [Real.sinh_eq 2, Real.exp_neg]
  have hsin1 : Real.sinh 1 = (Real.exp 1 - (Real.exp 1)⁻¹) / 2 := by
    rw [Real.sinh_eq 1, Real.exp_neg]
  have hinv1_lt : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv2_pos : 0 < (Real.exp 2)⁻¹ := inv_pos.mpr (Real.exp_pos 2)
  have hinv2_lt : (Real.exp 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hexp_m1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hexp_m2 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
  have hpi : 0 < 2 * Real.pi := by positivity
  intro heq
  have hcancel :
      Real.exp (-1) *
          (Real.sinh 2 * (2 * (1 ^ 2 - 1) - 2 * 1) +
            2 * (2 * Real.cosh 2 - -Real.sinh 1)) =
        Real.exp (-2) *
          (Real.sinh 2 * (2 ^ 2 * (1 ^ 2 - 1) - 2 * 2 * 1) +
            2 * (2 * Real.cosh 2 - Real.sinh 2 * (1 - 2 * 1))) := by
    have hmul := congrArg (fun t ↦ t * (2 * Real.pi)) heq
    field_simp [Real.pi_ne_zero] at hmul
    linarith
  rw [hcos2, hsin2, hsin1, hexp_m1, hexp_m2] at hcancel
  have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h1 : (Real.exp 1)⁻¹ * Real.exp 2 = Real.exp 1 := by
    rw [he2_eq, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos 1).ne', one_mul]
  have h2 : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ (Real.exp_pos 1).ne'
  have h3 : (Real.exp 2)⁻¹ * Real.exp 2 = 1 := inv_mul_cancel₀ (Real.exp_pos 2).ne'
  have h4 : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have hdiff_eq :
      (Real.exp 1)⁻¹ *
          ((Real.exp 2 - (Real.exp 2)⁻¹) / 2 * (2 * (1 ^ 2 - 1) - 2 * 1) +
            2 * (2 * ((Real.exp 2 + (Real.exp 2)⁻¹) / 2) -
              -((Real.exp 1 - (Real.exp 1)⁻¹) / 2))) -
        (Real.exp 2)⁻¹ *
          ((Real.exp 2 - (Real.exp 2)⁻¹) / 2 * (2 ^ 2 * (1 ^ 2 - 1) - 2 * 2 * 1) +
            2 * (2 * ((Real.exp 2 + (Real.exp 2)⁻¹) / 2) -
              (Real.exp 2 - (Real.exp 2)⁻¹) / 2 * (1 - 2 * 1))) =
      (Real.exp 1 + 3 * (Real.exp 1)⁻¹ * (Real.exp 2)⁻¹ + 1 - (Real.exp 1)⁻¹ ^ 2) -
        (1 + 3 * (Real.exp 2)⁻¹ ^ 2) := by
    have hsplit :
        (Real.exp 1)⁻¹ *
            ((Real.exp 2 - (Real.exp 2)⁻¹) / 2 * (2 * (1 ^ 2 - 1) - 2 * 1) +
              2 * (2 * ((Real.exp 2 + (Real.exp 2)⁻¹) / 2) -
                -((Real.exp 1 - (Real.exp 1)⁻¹) / 2))) -
          (Real.exp 2)⁻¹ *
            ((Real.exp 2 - (Real.exp 2)⁻¹) / 2 * (2 ^ 2 * (1 ^ 2 - 1) - 2 * 2 * 1) +
              2 * (2 * ((Real.exp 2 + (Real.exp 2)⁻¹) / 2) -
                (Real.exp 2 - (Real.exp 2)⁻¹) / 2 * (1 - 2 * 1))) =
        (Real.exp 1)⁻¹ * Real.exp 2 + 3 * (Real.exp 1)⁻¹ * (Real.exp 2)⁻¹ +
          (Real.exp 1)⁻¹ * Real.exp 1 - (Real.exp 1)⁻¹ ^ 2 -
          (Real.exp 2)⁻¹ * Real.exp 2 - 3 * (Real.exp 2)⁻¹ ^ 2 := by
      ring
    rw [hsplit, h1, h2, h3]
    ring
  have hpos_diff :
      0 < (Real.exp 1 + 3 * (Real.exp 1)⁻¹ * (Real.exp 2)⁻¹ + 1 - (Real.exp 1)⁻¹ ^ 2) -
        (1 + 3 * (Real.exp 2)⁻¹ ^ 2) := by
    nlinarith [sq_nonneg (Real.exp 1)⁻¹, sq_nonneg (Real.exp 2)⁻¹]
  have hdiv2 :
      (Real.exp 1)⁻¹ *
          ((Real.exp 2 - (Real.exp 2)⁻¹) / 2 * (2 * (1 ^ 2 - 1) - 2 * 1) +
            2 * (2 * ((Real.exp 2 + (Real.exp 2)⁻¹) / 2) -
              -((Real.exp 1 - (Real.exp 1)⁻¹) / 2))) -
        (Real.exp 2)⁻¹ *
          ((Real.exp 2 - (Real.exp 2)⁻¹) / 2 * (2 ^ 2 * (1 ^ 2 - 1) - 2 * 2 * 1) +
            2 * (2 * ((Real.exp 2 + (Real.exp 2)⁻¹) / 2) -
              (Real.exp 2 - (Real.exp 2)⁻¹) / 2 * (1 - 2 * 1))) = 0 := by
    rw [hcancel]
    ring
  linarith

/-! ### 5. Off-Diagonal Slit-Jump Non-Resonance Condition (`K-eigenvalues.tex`, lines 210–211) -/

private lemma offDiag_counterexample_eq_scaled_diag (q : ℂ) :
    let u : Fin 2 → ℝ := fun _ ↦ 0
    let v : Fin 2 → ℝ := fun c ↦ if c = 0 then 1 else 3
    fourierSpectralOffDiag u v 1 q =
      ((Real.exp 1 + Real.exp (-1) : ℝ) : ℂ) *
        fourierSpectralDiag (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) 1 q := by
  dsimp only
  rw [fourierSpectralOffDiag_def, fourierSpectralDiag_def, Fin.sum_univ_two, Fin.sum_univ_one]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [he0, he1, Finset.sum_singleton, Finset.sum_singleton]
  simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, zero_add, zero_sub,
    show ¬((1 : ℝ) < 0) by norm_num, ↓reduceIte, show (0 : ℝ) < 1 by norm_num,
    one_mul, Fin.isValue, one_ne_zero, Complex.ofReal_one, Complex.ofReal_ofNat,
    abs_one]
  norm_num
  have h1 : Complex.exp (-3 + -q) = Complex.exp (-1) * Complex.exp (-2 + -q) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-1 + -q) = Complex.exp 1 * Complex.exp (-2 + -q) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hinv_eq : Complex.I / (Complex.I * (2 * q + 4)) = (1 / 2 : ℂ) * (1 / (q + 2)) := by
    rw [show 2 * q + 4 = 2 * (q + 2) by ring]
    by_cases hq : q + 2 = 0
    · simp [hq]
    · field_simp [Complex.I_ne_zero, hq]
  rw [h1, h2, hinv_eq]
  ring

/-- Counterexample for `K-eigenvalues.tex` (Section 2.1, lines 210–211): distinctness of the
eigenvalues $u_c - i v_c \ne u_{c'} - i v_{c'}$ does not imply vanishing off-diagonal slit jumps.
For $u = (0, 0)$ and $v = (1, 3)$, the eigenvalues $-i \ne -3i$ are distinct, yet at the midpoint
$w = 2 > 0$ the pointwise off-diagonal jump at $k = 1$ equals
$i(e^1 + e^{-1})\cos(\varepsilon)/\varepsilon \ne 0$ for $\varepsilon = 1$. -/
theorem erratum_offDiag_distinct_eigenvalues_midpoint_jump :
    let u : Fin 2 → ℝ := fun _ ↦ 0
    let v : Fin 2 → ℝ := fun c ↦ if c = 0 then 1 else 3
    (∀ c c' : Fin 2, c ≠ c' →
      (u c : ℂ) - (v c : ℂ) * Complex.I ≠ (u c' : ℂ) - (v c' : ℂ) * Complex.I) ∧
      (∀ ε : ℝ, ε ≠ 0 →
        fourierSpectralOffDiag u v 1 ((-2 : ℂ) - (ε : ℂ) * Complex.I) -
          fourierSpectralOffDiag u v 1 ((-2 : ℂ) + (ε : ℂ) * Complex.I) =
        Complex.I * ((Real.exp 1 + Real.exp (-1) : ℝ) : ℂ) * ((Real.cos ε / ε : ℝ) : ℂ)) ∧
      fourierSpectralOffDiag u v 1 ((-2 : ℂ) - (1 : ℂ) * Complex.I) -
        fourierSpectralOffDiag u v 1 ((-2 : ℂ) + (1 : ℂ) * Complex.I) ≠ 0 := by
  dsimp only
  have hdist : ∀ c c' : Fin 2, c ≠ c' →
      ((0 : ℂ) - ((if c = 0 then (1 : ℝ) else 3 : ℝ) : ℂ) * Complex.I) ≠
        ((0 : ℂ) - ((if c' = 0 then (1 : ℝ) else 3 : ℝ) : ℂ) * Complex.I) := by
    intro c c' hcc'
    fin_cases c <;> fin_cases c' <;> simp_all [Complex.ext_iff]
  have hjump : ∀ ε : ℝ, ε ≠ 0 →
      fourierSpectralOffDiag (fun _ : Fin 2 ↦ (0 : ℝ))
          (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 3) 1 ((-2 : ℂ) - (ε : ℂ) * Complex.I) -
        fourierSpectralOffDiag (fun _ : Fin 2 ↦ (0 : ℝ))
          (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 3) 1 ((-2 : ℂ) + (ε : ℂ) * Complex.I) =
      Complex.I * ((Real.exp 1 + Real.exp (-1) : ℝ) : ℂ) * ((Real.cos ε / ε : ℝ) : ℂ) := by
    intro ε hε
    rw [offDiag_counterexample_eq_scaled_diag, offDiag_counterexample_eq_scaled_diag, ← mul_sub]
    have hd := fourierSpectralDiag_slit_jump
      (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) 1 2 hε
    simp only [Fin.sum_univ_one, mul_zero, Complex.ofReal_zero, zero_mul, abs_one, one_mul,
      sub_self, Complex.exp_zero, mul_one, sub_zero, zero_pow two_ne_zero, add_zero]
      at hd
    rw [show ((-2 : ℂ) - (ε : ℂ) * Complex.I) = ((-(2 : ℝ) : ℂ) - (ε : ℂ) * Complex.I) by norm_num,
      show ((-2 : ℂ) + (ε : ℂ) * Complex.I) = ((-(2 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) by norm_num]
    have hsq : ε * Real.cos ε / ε ^ 2 = Real.cos ε / ε := by
      rw [sq, mul_div_mul_left _ _ hε]
    rw [hd, hsq]
    push_cast
    ring
  refine ⟨hdist, hjump, ?_⟩
  have h1 := hjump 1 one_ne_zero
  rw [Complex.ofReal_one] at h1
  rw [h1]
  have hcos1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hexp_pos : 0 < Real.exp 1 + Real.exp (-1) := by positivity
  rw [div_one]
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'))
    (Complex.ofReal_ne_zero.mpr hcos1.ne')

/-- Distributional counterexample for `K-eigenvalues.tex` (Section 2.1, lines 210–211):
even when eigenvalues $-i \ne -3i$ are distinct, the off-diagonal slit jump for
$u = (0, 0)$, $v = (1, 3)$, $k = 1$ concentrates a nonzero delta mass
$i\pi(e^1 + e^{-1})\delta(w - 2)$ at the midpoint $w = 2$ (realized explicitly on a tent
test function supported on $[1, 3] \subset (0, \infty)$). -/
theorem erratum_offDiag_distinct_eigenvalues_distributional_limit :
    let u : Fin 2 → ℝ := fun _ ↦ 0
    let v : Fin 2 → ℝ := fun c ↦ if c = 0 then 1 else 3
    (∀ {φ : ℝ → ℂ}, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi 0 →
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ w in Set.Ioi (0 : ℝ),
          (fourierSpectralOffDiag u v 1 ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
            fourierSpectralOffDiag u v 1 ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (Complex.I * (Real.pi : ℂ) *
          ((Real.exp 1 + Real.exp (-1) : ℝ) : ℂ) * φ 2))) ∧
    ∃ φ : ℝ → ℂ, Continuous φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi 0 ∧
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ w in Set.Ioi (0 : ℝ),
          (fourierSpectralOffDiag u v 1 ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
            fourierSpectralOffDiag u v 1 ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (Complex.I * (Real.pi : ℂ) * ((Real.exp 1 + Real.exp (-1) : ℝ) : ℂ))) ∧
      Complex.I * (Real.pi : ℂ) * ((Real.exp 1 + Real.exp (-1) : ℝ) : ℂ) ≠ 0 := by
  dsimp only
  have hgen : ∀ {φ : ℝ → ℂ}, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi 0 →
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ w in Set.Ioi (0 : ℝ),
          (fourierSpectralOffDiag (fun _ : Fin 2 ↦ (0 : ℝ))
              (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 3) 1
              ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
            fourierSpectralOffDiag (fun _ : Fin 2 ↦ (0 : ℝ))
              (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 3) 1
              ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (Complex.I * (Real.pi : ℂ) *
          ((Real.exp 1 + Real.exp (-1) : ℝ) : ℂ) * φ 2)) := by
    intro φ hφ_cont hφ_supp hφ_pos
    let c₀ : ℂ := ((Real.exp 1 + Real.exp (-1) : ℝ) : ℂ)
    have hfun : ∀ ε : ℝ,
        (∫ w in Set.Ioi (0 : ℝ),
          (fourierSpectralOffDiag (fun _ : Fin 2 ↦ (0 : ℝ))
              (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 3) 1
              ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
            fourierSpectralOffDiag (fun _ : Fin 2 ↦ (0 : ℝ))
              (fun c : Fin 2 ↦ if c = 0 then (1 : ℝ) else 3) 1
              ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w) =
        c₀ * ∫ w in Set.Ioi (0 : ℝ),
          (fourierSpectralDiag (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) 1
              ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
            fourierSpectralDiag (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) 1
              ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w := by
      intro ε
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      rw [offDiag_counterexample_eq_scaled_diag, offDiag_counterexample_eq_scaled_diag]
      dsimp only [c₀]; ring
    simp_rw [hfun]
    have ht := (tendsto_integral_fourierSpectralDiag_slit_jump
      (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) 1 hφ_cont hφ_supp hφ_pos).const_mul c₀
    simp only [Fin.sum_univ_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul] at ht
    convert ht using 2
    dsimp only [c₀]; ring
  refine ⟨hgen, ?_⟩
  let φ₀ : ℝ → ℂ := fun w ↦ ((max (1 - |w - 2|) 0 : ℝ) : ℂ)
  have hφ₀_cont : Continuous φ₀ := by dsimp [φ₀]; fun_prop
  have hsupp_sub : Function.support φ₀ ⊆ Set.Icc (1 : ℝ) 3 := by
    intro w hw
    rw [Function.mem_support] at hw
    have hgt : 0 < max (1 - |w - 2|) 0 := by
      by_contra hle
      have h0 : max (1 - |w - 2|) 0 = 0 := le_antisymm (not_lt.mp hle) (le_max_right _ _)
      exact hw (by simp [φ₀, h0])
    have habs : |w - 2| < 1 := by
      rcases lt_max_iff.mp hgt with h | h
      · linarith
      · exact absurd h (lt_irrefl 0)
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hφ₀_supp : HasCompactSupport φ₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub
  have hφ₀_pos : tsupport φ₀ ⊆ Set.Ioi 0 :=
    (closure_minimal hsupp_sub isClosed_Icc).trans fun _ hw ↦ lt_of_lt_of_le zero_lt_one hw.1
  have hφ₀_val : φ₀ 2 = 1 := by simp [φ₀]
  have ht0 := hgen hφ₀_cont hφ₀_supp hφ₀_pos
  rw [hφ₀_val, mul_one] at ht0
  have hexp_pos : 0 < Real.exp 1 + Real.exp (-1) := by positivity
  exact ⟨φ₀, hφ₀_cont, hφ₀_supp, hφ₀_pos, ht0,
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hexp_pos.ne')⟩

/-! ### 6. Disconnected $\sigma$-Model Typo and Equivalent-Channel Multiplicity (`corrSUSYdisc`) -/

/-- Counterexample for Eq. `\ref{corrSUSYdisc}` (`K-eigenvalues.tex`, line 241): the printed
$b$-sum denominator contains $\gamma_c E / 2$ rather than $\gamma_b E / 2$. At $E = 2$,
$\nu = 1/\pi$, $M = 2$, $\gamma = (1, 2)$, $(p, q) = (1, 1)$, the printed formula evaluates to
$197/300 - i/50 \notin \mathbb{R}$, differing from `sigmaDisconnectedKernel γ 2 (1/π) 1 1 = 13/20`.
-/
theorem erratum_corrSUSYdisc_gamma_c_typo :
    let γ : Fin 2 → ℝ := fun c ↦ if c = 0 then 1 else 2
    (∑ c : Fin 2,
      (1 / (((1 - γ c * 2 / 2 : ℝ) : ℂ) -
        Complex.I * ((1 + Real.pi * (1 / Real.pi) * γ c : ℝ) : ℂ))) *
      ∑ b : Fin 2,
        (1 / (((1 - γ c * 2 / 2 : ℝ) : ℂ) +
          Complex.I * ((1 + Real.pi * (1 / Real.pi) * γ b : ℝ) : ℂ)))) ≠
      sigmaDisconnectedKernel γ 2 (1 / Real.pi) 1 1 := by
  dsimp only
  have hpi : Real.pi * (1 / Real.pi) = 1 := mul_one_div_cancel Real.pi_ne_zero
  rw [sigmaDisconnectedKernel_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, hpi, one_mul,
    mul_div_cancel_right₀ _ (two_ne_zero' ℝ)]
  intro h
  norm_num at h
  have h1 : (-1 : ℂ) - Complex.I * 3 ≠ 0 := by intro h0; simp [Complex.ext_iff] at h0
  have h2 : (-1 : ℂ) + 2 * Complex.I ≠ 0 := by intro h0; simp [Complex.ext_iff] at h0
  have h3 : (-1 : ℂ) + Complex.I * 3 ≠ 0 := by intro h0; simp [Complex.ext_iff] at h0
  field_simp [Complex.I_ne_zero, h1, h2, h3] at h
  have him := congrArg Complex.im h
  simp [Complex.I_sq] at him
  norm_num at him

/-- Equivalent-channel multiplicity counterexample (`K-eigenvalues.tex`, lines 241, 256, 363):
at $E = 0$, $\pi\nu(0) = 1$ with $M = 2$ equivalent channels $\gamma_1 = \gamma_2 = 1$, the full
double-sum `sigmaDisconnectedKernel` equals $2 \cdot \mathrm{sigmaDisconnectedDiagKernel}
= \frac{4}{p^2 + (q + 1)^2}$ rather than $\frac{2}{p^2 + (q + 1)^2}$, so its slit-jump Fourier
inversion produces $M^2 = 4$ times $\psi(0)\varphi(1)$ rather than
$\sum_{c=1}^2 \psi(0)\varphi(\gamma_c) = 2\psi(0)\varphi(1)$. -/
theorem erratum_corrSUSYdisc_offdiag_equivChannels :
    let γ : Fin 2 → ℝ := fun _ ↦ 1
    (∀ p q : ℝ, sigmaDisconnectedKernel γ 0 (1 / Real.pi) p q =
      2 * sigmaDisconnectedDiagKernel γ 0 (1 / Real.pi) p q) ∧
    (∀ p q : ℝ, sigmaDisconnectedKernel γ 0 (1 / Real.pi) p q =
      ((4 / (p ^ 2 + (q + 1) ^ 2) : ℝ) : ℂ)) ∧
    sigmaDisconnectedKernel γ 0 (1 / Real.pi) 0 1 ≠
      sigmaDisconnectedDiagKernel γ 0 (1 / Real.pi) 0 1 ∧
    (∀ {φ ψ : ℝ → ℂ}, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi 0 →
      Continuous ψ → MeasureTheory.Integrable ψ → MeasureTheory.Integrable (𝓕 ψ) →
      φ 1 ≠ 0 → ψ 0 ≠ 0 →
      (2 : ℂ) * ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) *
        ∫ k : ℝ,
          (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
            ∫ w in Set.Ioi (0 : ℝ),
              (fourierSpectralDiag 0 γ k ((-w : ℂ) - ((ε : ℝ) : ℂ) * Complex.I) -
                fourierSpectralDiag 0 γ k ((-w : ℂ) + ((ε : ℝ) : ℂ) * Complex.I)) * φ w) *
          ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * ψ r) ≠
        ∑ c : Fin 2, ψ 0 * φ (γ c)) := by
  dsimp only
  have hpi : Real.pi * (1 / Real.pi) = 1 := mul_one_div_cancel Real.pi_ne_zero
  have hdouble : ∀ p q : ℝ,
      sigmaDisconnectedKernel (fun _ : Fin 2 ↦ 1) 0 (1 / Real.pi) p q =
        2 * sigmaDisconnectedDiagKernel (fun _ : Fin 2 ↦ 1) 0 (1 / Real.pi) p q := by
    intro p q
    simpa using sigmaDisconnectedKernel_equivChannels_eq
      (γ := fun _ : Fin 2 ↦ 1) (γ₀ := 1) (fun _ ↦ rfl) 0 (1 / Real.pi) p q
  have hval : ∀ p q : ℝ,
      sigmaDisconnectedKernel (fun _ : Fin 2 ↦ 1) 0 (1 / Real.pi) p q =
        ((4 / (p ^ 2 + (q + 1) ^ 2) : ℝ) : ℂ) := by
    intro p q
    rw [hdouble, sigmaDisconnectedDiagKernel_eq_spectralDiagSum, spectralDiagSum_def,
      Fin.sum_univ_two]
    simp only [hpi, mul_one]
    push_cast; ring
  have hne :
      sigmaDisconnectedKernel (fun _ : Fin 2 ↦ 1) 0 (1 / Real.pi) 0 1 ≠
        sigmaDisconnectedDiagKernel (fun _ : Fin 2 ↦ 1) 0 (1 / Real.pi) 0 1 := by
    rw [hdouble, sigmaDisconnectedDiagKernel_eq_spectralDiagSum, spectralDiagSum_def,
      Fin.sum_univ_two]
    simp only [hpi, mul_one]
    norm_num
  refine ⟨hdouble, hval, hne, ?_⟩
  intro φ ψ hφ_c hφ_s hφ_p hψ_c hψ_i hψ_fi hφ1 hψ0
  have hinv := (tendsto_fourier_inversion_sigmaDisconnectedDiag (fun _ : Fin 2 ↦ 1)
    (fun _ ↦ zero_le_one) hφ_c hφ_s hφ_p hψ_c hψ_i hψ_fi).2
  rw [hinv, Fin.sum_univ_two]
  intro heq
  have hprod : ψ 0 * φ 1 = 0 := by
    apply mul_left_cancel₀ (two_ne_zero' ℂ)
    linear_combination heq
  exact (mul_ne_zero hψ0 hφ1) hprod

end

end Papers.arxiv_2308_05682
