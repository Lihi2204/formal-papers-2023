module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari,
   "Correction Factor of FWER for Normal Distribution in Nearly Independent Setup",
   arXiv:2306.10546 (v1), https://arxiv.org/abs/2306.10546. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MultivariateMills
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2306_10546.ProblemSetup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 4 (Part 1): Multivariate Mills' Ratio and Uniform Joint-Tail Asymptotic

This module formalizes in Lean with standard axioms the multivariate Mills' ratio reduction,
threshold scaling, small-perturbation linear algebra on correlation matrices, and uniform Lemma 4.3
from Section 4 of Das and Bhandari (`arXiv:2306.10546v1`):

1. **Multivariate Mills' ratio**: precision-matrix Gaussian density formula
   `multivariateGaussianPDFReal_eq_precision` and Savage's two-sided multivariate Mills' ratio
   inequality (`multivariate_mills_ratio`, `multivariate_mills_ratio_of_hasLaw`).
2. **Threshold and univariate Mills scaling**: $Q(c_n) \sim \alpha / n$,
   $\phi(c_n) / c_n \sim \alpha / n$, $n \sim \alpha \sqrt{2\pi}\, c_n e^{c_n^2 / 2}$,
   $c_n^2 = O(\log n)$, $c_n^2 = o(n^\gamma)$, and $c_n^2 \max_{i \ne j} |(R_n)_{ij}| \to 0$ under
   either $o(1 / \log n)$ decay (`tendsto_sq_mul_maxOffDiagAbs_zero_of_isLittleO_inv_log`) or
   polynomial decay `IsNearlyIndependentSeq R β`.
3. **Small-perturbation linear algebra on correlation matrices**: positive definiteness
   (`posDef_of_isCorrelationMatrix_small`), entrywise precision bounds
   (`abs_inv_apply_le_two_of_small`, `abs_one_sub_inv_apply_le_of_small`,
   `abs_one_sub_inv_sub_apply_le_of_small`), and determinant perturbation bounds
   (`abs_det_sub_one_le`, `det_rpow_neg_half_le_of_small`, `abs_det_rpow_neg_half_sub_one_le`).
4. **Uniform Lemma 4.3**: uniform convergence of the Savage multivariate Mills' ratio over all
   $k$-element coordinate embeddings (`tendsto_jointTail_div_mills_one_uniform`) and asymptotic
   equivalence along sequences of $k$-element subsets (`isEquivalent_jointTail_mills`,
   `isEquivalent_jointTail_mills_nearlyIndependent`).

## Main declarations

- `multivariateGaussianPDFReal_eq_precision`, `multivariate_mills_ratio`,
  `multivariate_mills_ratio_of_hasLaw`
- `isEquivalent_gaussianQ_const_div`, `isEquivalent_gaussianPDFReal_div_threshold`,
  `isEquivalent_natCast_mul_exp_sq`, `isBigO_sq_threshold_log`, `isLittleO_sq_threshold_rpow`,
  `tendsto_sq_mul_maxOffDiagAbs_zero_of_isLittleO_inv_log`,
  `IsNearlyIndependentSeq.tendsto_sq_mul_maxOffDiagAbs_zero`
- `posDef_of_isCorrelationMatrix_small`, `abs_inv_apply_le_two_of_small`,
  `abs_one_sub_inv_apply_le_of_small`, `abs_one_sub_inv_sub_apply_le_of_small`,
  `abs_det_sub_one_le`, `det_rpow_neg_half_le_of_small`, `abs_det_rpow_neg_half_sub_one_le`,
  `maxOffDiagAbs_submatrix_le`
- `constThreshold`, `eventually_submatrix_posDef_and_drift_pos`,
  `tendsto_jointTail_div_mills_one_uniform`, `isEquivalent_jointTail_mills`,
  `tendsto_jointTail_div_mills_one_uniform_nearlyIndependent`,
  `isEquivalent_jointTail_mills_nearlyIndependent`

## Source correspondence (`arXiv:2306.10546v1`, Section 4, lines 147–223, 274–276)

- Lines 147–159: `multivariateGaussianPDFReal_eq_precision`, `multivariate_mills_ratio`.
- Lines 175–189: `constThreshold`, `tendsto_jointTail_div_mills_one_uniform`,
  `isEquivalent_jointTail_mills`.
- Lines 191–223: `isEquivalent_gaussianPDFReal_div_threshold`, `isBigO_sq_threshold_log`,
  `isEquivalent_natCast_mul_exp_sq`.
- Lines 274–276: `tendsto_sq_mul_maxOffDiagAbs_zero_of_isLittleO_inv_log`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10546

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Topology NNReal RealInnerProductSpace

/-! ### 1. Multivariate Mills' Ratio in Section 4 -/

/-- Precision-matrix formula for the centered multivariate Gaussian density: for positive-definite
$V$ on a finite index type $\iota$,
$f_V(a) = \frac{(\det V^{-1})^{1/2}}{(2\pi)^{|\iota|/2}}
\exp(-\frac{1}{2} a^{\mathsf{T}} V^{-1} a)$. -/
theorem multivariateGaussianPDFReal_eq_precision {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) (a : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 V a =
      (V⁻¹).det ^ ((1 : ℝ) / 2) / (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp (-(1 / 2) * (a.ofLp ⬝ᵥ (V⁻¹).mulVec a.ofLp)) :=
  ProbabilityTheory.multivariateGaussianPDFReal_zero_eq_inv_det hV a

/-- Savage's multivariate Mills' ratio two-sided inequality for centered Gaussian upper orthant
probabilities $F(a, V) = \mathcal{N}(0, V)(\{x : \forall i,\, x_i > a_i\})$. -/
theorem multivariate_mills_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {a : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < ProbabilityTheory.multivariateMillsDrift V⁻¹ a i) :
    1 - ProbabilityTheory.multivariateMillsError V⁻¹ a <
        ProbabilityTheory.multivariateGaussianQ V a /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
            (∏ i, ProbabilityTheory.multivariateMillsDrift V⁻¹ a i)⁻¹) ∧
      ProbabilityTheory.multivariateGaussianQ V a /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
            (∏ i, ProbabilityTheory.multivariateMillsDrift V⁻¹ a i)⁻¹) < 1 :=
  ProbabilityTheory.savage_multivariate_mills_ratio hV hΔ

/-- Random-vector form of Savage's multivariate Mills' ratio inequality for any random vector $X$
with law $\mathcal{N}(0, V)$ under $P$. -/
theorem multivariate_mills_ratio_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {V : Matrix ι ι ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.multivariateGaussian 0 V) P)
    (hV : V.PosDef) {a : EuclideanSpace ℝ ι}
    (hΔ : ∀ i, 0 < ProbabilityTheory.multivariateMillsDrift V⁻¹ a i) :
    1 - ProbabilityTheory.multivariateMillsError V⁻¹ a <
        P.real {ω | ∀ i, a i < X ω i} /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
            (∏ i, ProbabilityTheory.multivariateMillsDrift V⁻¹ a i)⁻¹) ∧
      P.real {ω | ∀ i, a i < X ω i} /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 V a *
            (∏ i, ProbabilityTheory.multivariateMillsDrift V⁻¹ a i)⁻¹) < 1 :=
  hX.savage_multivariate_mills_ratio hV hΔ

/-! ### 2. Threshold and Univariate Mills Scaling -/

private lemma eventually_threshold_pos {c : ℕ → ℝ} {α : ℝ}
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < c n :=
  (tendsto_atTop_of_tendsto_gaussianQ_zero
    (tendsto_gaussianQ_zero_of_tendsto_mul hc)).eventually_gt_atTop 0

/-- Under $n Q(c_n) \to \alpha > 0$, the marginal tail satisfies $Q(c_n) \sim \alpha / n$. -/
theorem isEquivalent_gaussianQ_const_div {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    (fun n : ℕ ↦ ProbabilityTheory.gaussianQ (c n)) ~[Filter.atTop]
      (fun n : ℕ ↦ α / (n : ℝ)) := by
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n) / α)
      Filter.atTop (nhds 1) := by simpa [div_self hα.ne'] using hc.div_const α
  refine Asymptotics.isEquivalent_of_tendsto_one (hdiv.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]; field_simp [hn0, hα.ne']

/-- Under $n Q(c_n) \to \alpha > 0$, the standard normal Mills approximation gives
$\phi(c_n) / c_n \sim \alpha / n$ as $n \to \infty$. -/
theorem isEquivalent_gaussianPDFReal_div_threshold {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    (fun n : ℕ ↦ ProbabilityTheory.gaussianPDFReal 0 1 (c n) / c n) ~[Filter.atTop]
      (fun n : ℕ ↦ α / (n : ℝ)) := by
  have hcTop := tendsto_atTop_of_tendsto_gaussianQ_zero (tendsto_gaussianQ_zero_of_tendsto_mul hc)
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * ProbabilityTheory.gaussianQ (c n) / α) *
        (c n * ProbabilityTheory.millsRatio (c n))⁻¹) Filter.atTop (nhds 1) := by
    simpa [div_self hα.ne'] using
      (hc.div_const α).mul ((ProbabilityTheory.tendsto_mul_millsRatio_atTop.comp hcTop).inv₀
        one_ne_zero)
  refine Asymptotics.isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_threshold_pos hc] with n hn hcpos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ_ne : ProbabilityTheory.gaussianQ (c n) ≠ 0 := ProbabilityTheory.gaussianQ_ne_zero (c n)
  have hφ_ne : ProbabilityTheory.gaussianPDFReal 0 1 (c n) ≠ 0 :=
    (ProbabilityTheory.gaussianPDFReal_pos 0 1 (c n) one_ne_zero).ne'
  dsimp only [Pi.div_apply]; rw [ProbabilityTheory.millsRatio_def]
  field_simp [hn0, hα.ne', hcpos.ne', hQ_ne, hφ_ne]

/-- Under $n Q(c_n) \to \alpha > 0$, we have the threshold scaling equivalence
$n \sim \alpha \sqrt{2\pi}\, c_n e^{c_n^2 / 2}$ as $n \to \infty$. -/
theorem isEquivalent_natCast_mul_exp_sq {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    (fun n : ℕ ↦ (n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ α * Real.sqrt (2 * Real.pi) * c n * Real.exp (c n ^ 2 / 2)) := by
  have hcTop := tendsto_atTop_of_tendsto_gaussianQ_zero (tendsto_gaussianQ_zero_of_tendsto_mul hc)
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * ProbabilityTheory.gaussianQ (c n) / α) /
        (c n * ProbabilityTheory.millsRatio (c n))) Filter.atTop (nhds 1) := by
    have hdiv := (hc.div_const α).div
      (ProbabilityTheory.tendsto_mul_millsRatio_atTop.comp hcTop) one_ne_zero
    rw [div_self hα.ne', div_one] at hdiv; exact hdiv
  refine Asymptotics.isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [eventually_threshold_pos hc] with n hcpos
  have hQ_ne : ProbabilityTheory.gaussianQ (c n) ≠ 0 := ProbabilityTheory.gaussianQ_ne_zero (c n)
  have hsp_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hexp_mul : Real.exp (-(c n ^ 2 / 2)) * Real.exp (c n ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  dsimp only [Pi.div_apply]
  rw [ProbabilityTheory.millsRatio_def, TauCeti.Probability.gaussianPDFReal_zero_one]
  field_simp [hα.ne', hcpos.ne', hQ_ne, hsp_ne]
  rw [mul_assoc (n : ℝ), hexp_mul, mul_one]

/-- Under $n Q(c_n) \to \alpha > 0$, the squared threshold satisfies $c_n^2 = O(\log n)$. -/
theorem isBigO_sq_threshold_log {c : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    (fun n : ℕ ↦ (c n) ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2 + 2 * |Real.log α|, ?_⟩
  have hlow := hc.eventually (le_mem_nhds (show α / 2 < α by linarith))
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlow, eventually_threshold_pos hc, Filter.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop 1] with n hnQ hcpos hn2 hnlog
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hQ_lb : α / (2 * (n : ℝ)) ≤ ProbabilityTheory.gaussianQ (c n) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hQ_ub := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hcpos.le
  have hexp_le : Real.exp ((c n) ^ 2 / 2) ≤ (n : ℝ) / α := by
    have h1 : α / (n : ℝ) ≤ Real.exp (-(c n) ^ 2 / 2) := by
      calc α / (n : ℝ) = 2 * (α / (2 * (n : ℝ))) := by ring
        _ ≤ 2 * ProbabilityTheory.gaussianQ (c n) := by linarith
        _ ≤ Real.exp (-(c n) ^ 2 / 2) := by linarith
    rw [show Real.exp ((c n) ^ 2 / 2) = (Real.exp (-(c n) ^ 2 / 2))⁻¹ by
      rw [← Real.exp_neg, show -(-(c n) ^ 2 / 2) = (c n) ^ 2 / 2 by ring], ← one_div,
      div_le_div_iff₀ (Real.exp_pos _) hα]
    have h2 := (div_le_iff₀ hn_pos).mp h1
    nlinarith
  have hlog_le : (c n) ^ 2 / 2 ≤ Real.log ((n : ℝ) / α) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp_le)
  rw [Real.log_div hn_pos.ne' hα.ne'] at hlog_le
  have hcsq_le : (c n) ^ 2 ≤ 2 * Real.log (n : ℝ) + 2 * |Real.log α| := by
    linarith [neg_le_abs (Real.log α)]
  have h2le : 2 * |Real.log α| ≤ (2 * |Real.log α|) * Real.log (n : ℝ) := by
    nlinarith [abs_nonneg (Real.log α)]
  rw [Real.norm_of_nonneg (sq_nonneg (c n)), Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- Under $n Q(c_n) \to \alpha > 0$, we have $c_n^2 = o(n^\gamma)$ for every $\gamma > 0$. -/
theorem isLittleO_sq_threshold_rpow {c : ℕ → ℝ} {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    (fun n : ℕ ↦ (c n) ^ 2) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ γ) :=
  (isBigO_sq_threshold_log hα hc).trans_isLittleO
    ((isLittleO_log_rpow_atTop hγ).comp_tendsto tendsto_natCast_atTop_atTop)

/-- Remark (Section 4, p. 5): under $n Q(c_n) \to \alpha > 0$, any correlation decay
$\max_{i \ne j} |(R_n)_{ij}| = o(1 / \log n)$ suffices to ensure
$c_n^2 \max_{i \ne j} |(R_n)_{ij}| \to 0$. -/
theorem tendsto_sq_mul_maxOffDiagAbs_zero_of_isLittleO_inv_log
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {α : ℝ} {c : ℕ → ℝ} (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hR : (fun n : ℕ ↦ maxOffDiagAbs (R n)) =o[Filter.atTop]
      (fun n : ℕ ↦ 1 / Real.log (n : ℝ))) :
    Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) =o[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    ((isBigO_sq_threshold_log hα hc).mul_isLittleO hR).congr' EventuallyEq.rfl (by
      filter_upwards [hlog.eventually_gt_atTop 0] with n hnlog
      field_simp [hnlog.ne'])
  simpa using h1.tendsto_div_nhds_zero

/-- Under $n Q(c_n) \to \alpha > 0$, the condition $c_n^2 \max_{i \ne j} |(R_n)_{ij}| \to 0$
forces $\max_{i \ne j} |(R_n)_{ij}| \to 0$. -/
theorem tendsto_maxOffDiagAbs_zero_of_tendsto_sq_mul {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    {c : ℕ → ℝ} {α : ℝ}
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    (hc_r : Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ maxOffDiagAbs (R n)) Filter.atTop (nhds 0) := by
  have hcTop := tendsto_atTop_of_tendsto_gaussianQ_zero (tendsto_gaussianQ_zero_of_tendsto_mul hc)
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ maxOffDiagAbs_nonneg (R n)) ?_ hc_r
  filter_upwards [hcTop.eventually_ge_atTop 1] with n hn1
  exact le_mul_of_one_le_left (maxOffDiagAbs_nonneg (R n)) (by nlinarith)

/-- Under `IsNearlyIndependentSeq R β` and $n Q(c_n) \to \alpha > 0$, the product
$c_n^2 \max_{i \ne j} |(R_n)_{ij}|$ converges to $0$ as $n \to \infty$. -/
theorem IsNearlyIndependentSeq.tendsto_sq_mul_maxOffDiagAbs_zero
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    Filter.Tendsto (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) Filter.atTop (nhds 0) := by
  have h1 : (fun n : ℕ ↦ (c n) ^ 2 * maxOffDiagAbs (R n)) =o[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    ((isLittleO_sq_threshold_rpow hα hR.beta_pos hc).mul_isBigO
      hR.isBigO_maxOffDiagAbs).congr' EventuallyEq.rfl (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero])
  simpa using h1.tendsto_div_nhds_zero

/-- Under `IsNearlyIndependentSeq R β` and $n Q(c_n) \to \alpha > 0$,
$\max_{i \ne j} |(R_n)_{ij}| \to 0$. -/
theorem IsNearlyIndependentSeq.tendsto_maxOffDiagAbs_zero
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    Filter.Tendsto (fun n : ℕ ↦ maxOffDiagAbs (R n)) Filter.atTop (nhds 0) :=
  tendsto_maxOffDiagAbs_zero_of_tendsto_sq_mul hc (hR.tendsto_sq_mul_maxOffDiagAbs_zero hα hc)

/-! ### 3. Small-Perturbation Linear Algebra on Correlation Matrices -/

/-- Entrywise bound $|(W - I_k)_{ij}| \le \max_{a \ne b} |W_{ab}|$ for any correlation
matrix $W$. -/
theorem abs_sub_one_apply_le_maxOffDiagAbs {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (i j : Fin k) : |(W - 1) i j| ≤ maxOffDiagAbs W := by
  by_cases hij : i = j
  · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, hW.diag_eq_one, sub_self, abs_zero]
    exact maxOffDiagAbs_nonneg W
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
    exact abs_apply_le_maxOffDiagAbs W hij

private lemma dotProduct_mulVec_ge_one_sub_mul_maxOffDiagAbs {k : ℕ}
    {W : Matrix (Fin k) (Fin k) ℝ} (hW : IsCorrelationMatrix W) (x : Fin k → ℝ) :
    (1 - (k : ℝ) * maxOffDiagAbs W) * (∑ i : Fin k, x i ^ 2) ≤ x ⬝ᵥ (W *ᵥ x) := by
  let E : Matrix (Fin k) (Fin k) ℝ := W - 1
  have hsplit : x ⬝ᵥ (W *ᵥ x) = (∑ i : Fin k, x i ^ 2) + ∑ i : Fin k, ∑ j : Fin k,
      E i j * (x i * x j) := by
    have hrow : ∀ i : Fin k, x i * ∑ j : Fin k, W i j * x j =
        x i ^ 2 + ∑ j : Fin k, E i j * (x i * x j) := fun i ↦ by
      simp_rw [show ∀ j : Fin k, W i j * x j =
        (1 : Matrix (Fin k) (Fin k) ℝ) i j * x j + E i j * x j from fun j ↦ by simp [E]; ring,
        Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_add, Finset.mul_sum]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact (Finset.sum_congr rfl fun i _ ↦ hrow i).trans Finset.sum_add_distrib
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun i ↦ |x i|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  have hE_bound : |∑ i : Fin k, ∑ j : Fin k, E i j * (x i * x j)| ≤
      (k : ℝ) * maxOffDiagAbs W * ∑ i : Fin k, x i ^ 2 :=
    calc |∑ i : Fin k, ∑ j : Fin k, E i j * (x i * x j)|
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, |E i j * (x i * x j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, maxOffDiagAbs W * (|x i| * |x j|) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_sub_one_apply_le_maxOffDiagAbs hW i j)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = maxOffDiagAbs W * (∑ i : Fin k, |x i|) ^ 2 := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ ≤ maxOffDiagAbs W * ((k : ℝ) * ∑ i : Fin k, x i ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hcs]) (maxOffDiagAbs_nonneg W)
      _ = (k : ℝ) * maxOffDiagAbs W * ∑ i : Fin k, x i ^ 2 := by ring
  linarith [(abs_le.mp hE_bound).1]

/-- Any $k \times k$ correlation matrix $W$ with $k \max_{i \ne j} |W_{ij}| < 1$ is strictly
positive definite. -/
theorem posDef_of_isCorrelationMatrix_small {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (hr : (k : ℝ) * maxOffDiagAbs W < 1) : W.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hW.posSemidef.isHermitian fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hr)
    (Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩))
    (dotProduct_mulVec_ge_one_sub_mul_maxOffDiagAbs hW x)

private lemma mul_nonsing_inv_small {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (hr : (k : ℝ) * maxOffDiagAbs W ≤ 1 / 2) : W * W⁻¹ = 1 :=
  Matrix.mul_nonsing_inv W
    (isUnit_iff_ne_zero.mpr (posDef_of_isCorrelationMatrix_small hW (by linarith)).det_pos.ne')

/-- Whenever $k \max_{i \ne j} |W_{ij}| \le 1 / 2$ for a $k \times k$ correlation matrix $W$,
every entry of $W^{-1}$ satisfies $|(W^{-1})_{il}| \le 2$. -/
theorem abs_inv_apply_le_two_of_small {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (hr : (k : ℝ) * maxOffDiagAbs W ≤ 1 / 2) (i l : Fin k) :
    |(W⁻¹) i l| ≤ 2 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun j ↦ |(W⁻¹) j l|) ⟨i, Finset.mem_univ i⟩
  set M : ℝ := |(W⁻¹) i₀ l|
  have hrow : ∑ j : Fin k, W i₀ j * (W⁻¹) j l = (1 : Matrix (Fin k) (Fin k) ℝ) i₀ l := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (mul_nonsing_inv_small hW hr) i₀) l
  have hsum : ∑ j : Fin k, W i₀ j * (W⁻¹) j l =
      (W⁻¹) i₀ l + ∑ j : Fin k, (W - 1) i₀ j * (W⁻¹) j l := by
    simp_rw [show ∀ j : Fin k, W i₀ j * (W⁻¹) j l =
      (1 : Matrix (Fin k) (Fin k) ℝ) i₀ j * (W⁻¹) j l + (W - 1) i₀ j * (W⁻¹) j l from
        fun j ↦ by simp only [Matrix.sub_apply]; ring,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hE_sum : |∑ j : Fin k, (W - 1) i₀ j * (W⁻¹) j l| ≤ (k : ℝ) * maxOffDiagAbs W * M :=
    calc |∑ j : Fin k, (W - 1) i₀ j * (W⁻¹) j l|
      _ ≤ ∑ j : Fin k, |(W - 1) i₀ j * (W⁻¹) j l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, maxOffDiagAbs W * M := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_sub_one_apply_le_maxOffDiagAbs hW i₀ j)
            (hi₀ j (Finset.mem_univ j)) (abs_nonneg _) (maxOffDiagAbs_nonneg W)
      _ = (k : ℝ) * maxOffDiagAbs W * M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h1_le : |(1 : Matrix (Fin k) (Fin k) ℝ) i₀ l| ≤ 1 := by
    by_cases h : i₀ = l <;> simp [Matrix.one_apply, h]
  have hM_le : M ≤ 1 + (1 / 2) * M := by
    have hk_le := mul_le_mul_of_nonneg_right hr (abs_nonneg ((W⁻¹) i₀ l))
    have htri : M ≤ |(1 : Matrix (Fin k) (Fin k) ℝ) i₀ l| +
        |∑ j : Fin k, (W - 1) i₀ j * (W⁻¹) j l| := by
      dsimp only [M]; rw [show (W⁻¹) i₀ l = (1 : Matrix (Fin k) (Fin k) ℝ) i₀ l -
        ∑ j : Fin k, (W - 1) i₀ j * (W⁻¹) j l by linarith]
      exact abs_sub _ _
    linarith
  exact (hi₀ i (Finset.mem_univ i)).trans (by linarith)

private lemma one_sub_inv_eq_small {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (hr : (k : ℝ) * maxOffDiagAbs W ≤ 1 / 2) :
    1 - W⁻¹ = (W - 1) * W⁻¹ := by
  calc 1 - W⁻¹ = W * W⁻¹ - 1 * W⁻¹ := by rw [mul_nonsing_inv_small hW hr, one_mul]
    _ = (W - 1) * W⁻¹ := (Matrix.sub_mul W 1 W⁻¹).symm

/-- Whenever $k \max_{i \ne j} |W_{ij}| \le 1 / 2$, the precision perturbation $H = I_k - W^{-1}$
satisfies $|(I_k - W^{-1})_{il}| \le 2 k \max_{a \ne b} |W_{ab}|$. -/
theorem abs_one_sub_inv_apply_le_of_small {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (hr : (k : ℝ) * maxOffDiagAbs W ≤ 1 / 2) (i l : Fin k) :
    |(1 - W⁻¹) i l| ≤ 2 * (k : ℝ) * maxOffDiagAbs W := by
  rw [one_sub_inv_eq_small hW hr, Matrix.mul_apply]
  calc |∑ j : Fin k, (W - 1) i j * (W⁻¹) j l|
    _ ≤ ∑ j : Fin k, |(W - 1) i j * (W⁻¹) j l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, maxOffDiagAbs W * 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_sub_one_apply_le_maxOffDiagAbs hW i j)
          (abs_inv_apply_le_two_of_small hW hr j l) (abs_nonneg _) (maxOffDiagAbs_nonneg W)
    _ = 2 * (k : ℝ) * maxOffDiagAbs W := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Second-order error in $I_k - W^{-1} \approx W - I_k$: whenever
$k \max_{i \ne j} |W_{ij}| \le 1 / 2$, every entry satisfies
$|((I_k - W^{-1}) - (W - I_k))_{il}| \le 2 k^2 (\max_{a \ne b} |W_{ab}|)^2$. -/
theorem abs_one_sub_inv_sub_apply_le_of_small {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (hr : (k : ℝ) * maxOffDiagAbs W ≤ 1 / 2) (i l : Fin k) :
    |((1 - W⁻¹) - (W - 1)) i l| ≤ 2 * (k : ℝ) ^ 2 * maxOffDiagAbs W ^ 2 := by
  have herr_eq : (1 - W⁻¹) - (W - 1) = -((W - 1) * (1 - W⁻¹)) := by
    calc (1 - W⁻¹) - (W - 1) = (W - 1) * W⁻¹ - (W - 1) * 1 := by
          rw [one_sub_inv_eq_small hW hr, mul_one]
      _ = (W - 1) * (W⁻¹ - 1) := (Matrix.mul_sub _ _ _).symm
      _ = -((W - 1) * (1 - W⁻¹)) := by rw [← Matrix.mul_neg, neg_sub]
  rw [herr_eq, Matrix.neg_apply, abs_neg, Matrix.mul_apply]
  calc |∑ j : Fin k, (W - 1) i j * (1 - W⁻¹) j l|
    _ ≤ ∑ j : Fin k, |(W - 1) i j * (1 - W⁻¹) j l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, maxOffDiagAbs W * (2 * (k : ℝ) * maxOffDiagAbs W) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_sub_one_apply_le_maxOffDiagAbs hW i j)
            (abs_one_sub_inv_apply_le_of_small hW hr j l) (abs_nonneg _) (maxOffDiagAbs_nonneg W)
    _ = 2 * (k : ℝ) ^ 2 * maxOffDiagAbs W ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Second-order determinant perturbation bound for any $k \times k$ correlation matrix $W$:
$|\det W - 1| \le k!\, (\max_{i \ne j} |W_{ij}|)^2$. -/
theorem abs_det_sub_one_le {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ} (hW : IsCorrelationMatrix W) :
    |W.det - 1| ≤ (Nat.factorial k : ℝ) * maxOffDiagAbs W ^ 2 := by
  have hsub : W.det - 1 = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).erase 1,
      Equiv.Perm.sign σ • ∏ i : Fin k, W (σ i) i := by
    rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin k)))]
    simp [hW.diag_eq_one]
  rw [hsub]
  calc |∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).erase 1,
        Equiv.Perm.sign σ • ∏ i : Fin k, W (σ i) i|
    _ ≤ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).erase 1,
        |Equiv.Perm.sign σ • ∏ i : Fin k, W (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).erase 1, maxOffDiagAbs W ^ 2 := by
        refine Finset.sum_le_sum fun σ hσ ↦ ?_
        obtain ⟨i₁, hi₁⟩ : ∃ i : Fin k, σ i ≠ i := by
          by_contra h; push Not at h; exact (Finset.mem_erase.mp hσ).1 (Equiv.ext h)
        have hi₂ : σ (σ i₁) ≠ σ i₁ := fun h ↦ hi₁ (σ.injective h)
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
            (Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ (σ i₁)⟩)]
        have hprod1 : ∏ x ∈ (Finset.univ.erase i₁).erase (σ i₁), |W (σ x) x| ≤ 1 :=
          (Finset.prod_induction (fun x ↦ |W (σ x) x|) (fun p ↦ 0 ≤ p ∧ p ≤ 1)
            (fun _ _ ha hb ↦
              ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (by norm_num)⟩)
            ⟨zero_le_one, le_rfl⟩ fun x _ ↦ ⟨abs_nonneg _, hW.abs_le_one (σ x) x⟩).2
        calc |W (σ i₁) i₁| * (|W (σ (σ i₁)) (σ i₁)| *
              ∏ x ∈ (Finset.univ.erase i₁).erase (σ i₁), |W (σ x) x|)
          _ ≤ maxOffDiagAbs W * (maxOffDiagAbs W * 1) :=
              mul_le_mul (abs_apply_le_maxOffDiagAbs W hi₁)
                (mul_le_mul (abs_apply_le_maxOffDiagAbs W hi₂) hprod1
                  (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (maxOffDiagAbs_nonneg W))
                (by positivity) (maxOffDiagAbs_nonneg W)
          _ = maxOffDiagAbs W ^ 2 := by ring
    _ ≤ (Nat.factorial k : ℝ) * maxOffDiagAbs W ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hcard := Finset.card_le_univ ((Finset.univ : Finset (Equiv.Perm (Fin k))).erase 1)
        simp only [Fintype.card_perm, Fintype.card_fin] at hcard; exact_mod_cast hcard

private lemma det_ge_half_pow_of_small {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (hr : (k : ℝ) * maxOffDiagAbs W ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ k ≤ W.det := by
  have hH := hW.posSemidef.isHermitian
  rw [hH.det_eq_prod_eigenvalues]
  have heig : ∀ j : Fin k, (1 / 2 : ℝ) ≤ hH.eigenvalues j := fun j ↦ by
    let v : EuclideanSpace ℝ (Fin k) := hH.eigenvectorBasis j
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 : ⟪v, v⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.norm_eq_one j, one_pow]
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using h1
    have hq1 : v.ofLp ⬝ᵥ (W *ᵥ v.ofLp) = hH.eigenvalues j := by
      rw [hH.mulVec_eigenvectorBasis j, dotProduct_smul, hv_dot, smul_eq_mul, mul_one]
    have hq2 := dotProduct_mulVec_ge_one_sub_mul_maxOffDiagAbs hW v.ofLp
    have hsum1 : ∑ i : Fin k, v.ofLp i ^ 2 = 1 := by simpa only [dotProduct, sq] using hv_dot
    rw [hsum1, hq1, mul_one] at hq2; linarith
  calc (1 / 2 : ℝ) ^ k = ∏ _j : Fin k, (1 / 2 : ℝ) := by simp
    _ ≤ ∏ j : Fin k, hH.eigenvalues j := by gcongr with j _; exact heig j

/-- Upper bound $(\det W)^{-1/2} \le 2^{k/2}$ for any $k \times k$ correlation matrix $W$ with
$k \max_{i \ne j} |W_{ij}| \le 1 / 2$. -/
theorem det_rpow_neg_half_le_of_small {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (hr : (k : ℝ) * maxOffDiagAbs W ≤ 1 / 2) :
    W.det ^ (-(1 : ℝ) / 2) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) (det_ge_half_pow_of_small hW hr)
    (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  refine hrpow.trans_eq ?_
  rw [one_div, inv_pow, ← Real.rpow_natCast, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Second-order bound $|(\det W)^{-1/2} - 1| \le 2(2^{k/2} + 1) k!\, (\max_{i \ne j} |W_{ij}|)^2$
whenever $k \max_{i \ne j} |W_{ij}| \le 1 / 2$. -/
theorem abs_det_rpow_neg_half_sub_one_le {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : IsCorrelationMatrix W) (hr : (k : ℝ) * maxOffDiagAbs W ≤ 1 / 2) :
    |W.det ^ (-(1 : ℝ) / 2) - 1| ≤
      2 * ((2 : ℝ) ^ ((k : ℝ) / 2) + 1) * (Nat.factorial k : ℝ) * maxOffDiagAbs W ^ 2 := by
  have hdet_pos : 0 < W.det := (posDef_of_isCorrelationMatrix_small hW (by linarith)).det_pos
  have hub := det_rpow_neg_half_le_of_small hW hr
  have hdet_nonneg : 0 ≤ W.det ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hdet_pos.le _
  have hge1 : 1 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) + 1 := by
    linarith [Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) ((k : ℝ) / 2)]
  by_cases hsmall : (Nat.factorial k : ℝ) * maxOffDiagAbs W ^ 2 ≤ 1 / 2
  · have hw_half : 1 / 2 ≤ W.det := by
      linarith [(abs_le.mp ((abs_det_sub_one_le hW).trans hsmall)).1]
    set s : ℝ := Real.sqrt W.det
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdet_pos
    have hs_half : 1 / 2 < s := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have hs_eq : s⁻¹ - 1 = (1 - W.det) / (s * (1 + s)) := by
      field_simp [hs_pos.ne']; linarith [Real.sq_sqrt hdet_pos.le]
    have hden_ge : 1 / 2 ≤ s * (1 + s) := by nlinarith
    have hsub_le : |W.det ^ (-(1 : ℝ) / 2) - 1| ≤ 2 * |W.det - 1| := by
      rw [show W.det ^ (-(1 : ℝ) / 2) = s⁻¹ by
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hdet_pos.le,
          ← Real.sqrt_eq_rpow], hs_eq, abs_div, abs_of_pos (by positivity : 0 < s * (1 + s)),
        abs_sub_comm, div_le_iff₀ (by positivity : 0 < s * (1 + s))]
      nlinarith [abs_nonneg (W.det - 1)]
    have hfac := hsub_le.trans (mul_le_mul_of_nonneg_left (abs_det_sub_one_le hW) zero_le_two)
    exact (by linarith : |W.det ^ (-(1 : ℝ) / 2) - 1| ≤ 2 * (Nat.factorial k : ℝ) *
      maxOffDiagAbs W ^ 2).trans ((le_mul_of_one_le_left (by positivity) hge1).trans_eq (by ring))
  · have hlt : 1 / 2 < (Nat.factorial k : ℝ) * maxOffDiagAbs W ^ 2 := lt_of_not_ge hsmall
    have habs : |W.det ^ (-(1 : ℝ) / 2) - 1| ≤ (2 : ℝ) ^ ((k : ℝ) / 2) + 1 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hdet_nonneg, abs_one]; linarith)
    exact (habs.trans (le_mul_of_one_le_right (by positivity) le_rfl)).trans
      ((mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 2 * (Nat.factorial k : ℝ) *
        maxOffDiagAbs W ^ 2) (by positivity)).trans_eq (by ring))

/-! ### 4. Lemma 4.3 — Uniform Joint Upper-Tail Mills Asymptotic -/

/-- Equal-threshold vector $c \mathbf{1}_k \in \mathbb{R}^k$ with every coordinate equal to $c$. -/
def constThreshold (k : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun _ : Fin k ↦ c)

/-- Definitional unfolding of `constThreshold`. -/
theorem constThreshold_def (k : ℕ) (c : ℝ) :
    constThreshold k c = WithLp.toLp 2 (fun _ : Fin k ↦ c) := by
  rfl

/-- Coordinate evaluation of `constThreshold`. -/
@[simp, grind =]
theorem constThreshold_apply (k : ℕ) (c : ℝ) (j : Fin k) :
    constThreshold k c j = c := by
  rfl

/-- Extracting a principal submatrix along an embedding `e : Fin k ↪ Fin n` does not increase
`maxOffDiagAbs`. -/
theorem maxOffDiagAbs_submatrix_le {n k : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin k ↪ Fin n) :
    maxOffDiagAbs (R.submatrix e e) ≤ maxOffDiagAbs R := by
  refine (maxOffDiagAbs_le_iff (maxOffDiagAbs_nonneg R)).mpr fun i j hij ↦ ?_
  rw [Matrix.submatrix_apply]
  exact abs_apply_le_maxOffDiagAbs R (e.injective.ne hij)

private lemma submatrix_drift_lb_of_max_le {n k : ℕ} (hk : 1 ≤ k)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCorrelationMatrix R)
    {c : ℝ} (hc0 : 0 < c) (hrn : maxOffDiagAbs R ≤ 1 / (4 * (k : ℝ) ^ 2))
    (e : Fin k ↪ Fin n) :
    ((R.submatrix e e).PosDef ∧
      ∀ j : Fin k, c / 2 ≤ ProbabilityTheory.multivariateMillsDrift
        ((R.submatrix e e)⁻¹) (constThreshold k c) j) ∧
    ((k : ℝ) * maxOffDiagAbs (R.submatrix e e) ≤ 1 / 2) := by
  let W := R.submatrix e e
  have hW : IsCorrelationMatrix W := hR.submatrix e
  have hk_sq : 2 * (k : ℝ) ^ 2 * maxOffDiagAbs W ≤ 1 / 2 := by
    have hk0 : (k : ℝ) ^ 2 ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left ((maxOffDiagAbs_submatrix_le R e).trans hrn)
      (by positivity)).trans_eq (by field_simp [hk0]; norm_num)
  have hk_lin : (k : ℝ) * maxOffDiagAbs W ≤ 1 / 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [maxOffDiagAbs_nonneg W]
  refine ⟨⟨posDef_of_isCorrelationMatrix_small hW (by linarith), fun j ↦ ?_⟩, hk_lin⟩
  rw [ProbabilityTheory.multivariateMillsDrift_apply]
  have hsum_eq : (∑ i : Fin k, constThreshold k c i * (W⁻¹) i j) =
      c * (1 - ∑ i : Fin k, (1 - W⁻¹) i j) := by
    simp only [constThreshold_apply, ← Finset.mul_sum]; congr 1
    have hid : ∑ i : Fin k, ((1 - W⁻¹) i j + (W⁻¹) i j) = 1 := by
      simp [Matrix.sub_apply, Matrix.one_apply]
    linarith [Finset.sum_add_distrib (f := fun i ↦ (1 - W⁻¹) i j) (g := fun i ↦ (W⁻¹) i j)
      (s := Finset.univ)]
  have hH_sum : |∑ i : Fin k, (1 - W⁻¹) i j| ≤ 1 / 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      abs_one_sub_inv_apply_le_of_small hW hk_lin i j).trans (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith))
  rw [hsum_eq]; nlinarith [(abs_le.mp hH_sum).2]

/-- Uniform positivity of all $k \times k$ principal submatrices and precision drifts along any
sequence of correlation matrices with $\max_{i \ne j} |(R_n)_{ij}| \to 0$ and $c_n \to +\infty$. -/
theorem eventually_submatrix_posDef_and_drift_pos {k : ℕ} (hk : 1 ≤ k)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {c : ℕ → ℝ} (hcTop : Filter.Tendsto c Filter.atTop Filter.atTop)
    (hmax : Filter.Tendsto (fun n : ℕ ↦ maxOffDiagAbs (R n)) Filter.atTop (nhds 0)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ e : Fin k ↪ Fin n,
      ((R n).submatrix e e).PosDef ∧
        ∀ j : Fin k, 0 < ProbabilityTheory.multivariateMillsDrift
          (((R n).submatrix e e)⁻¹) (constThreshold k (c n)) j := by
  filter_upwards [hmax.eventually_le_const (show (0 : ℝ) < 1 / (4 * (k : ℝ) ^ 2) by positivity),
    hcTop.eventually_gt_atTop 0] with n hrn hcn e
  obtain ⟨⟨hpd, hlb⟩, _⟩ := submatrix_drift_lb_of_max_le hk (hR n) hcn hrn e
  exact ⟨hpd, fun j ↦ (div_pos hcn two_pos).trans_le (hlb j)⟩

/-- **Uniform Lemma 4.3**: for any fixed $k \ge 1$, if $R_n$ are correlation matrices with
$\max_{i \ne j} |(R_n)_{ij}| \to 0$ and $c_n \to +\infty$, then the Savage multivariate Mills'
ratio converges to $1$ uniformly over all $k$-element coordinate embeddings $e : \mathrm{Fin}\, k
\hookrightarrow \mathrm{Fin}\, n$. -/
theorem tendsto_jointTail_div_mills_one_uniform {k : ℕ} (hk : 1 ≤ k)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {c : ℕ → ℝ} (hcTop : Filter.Tendsto c Filter.atTop Filter.atTop)
    (hmax : Filter.Tendsto (fun n : ℕ ↦ maxOffDiagAbs (R n)) Filter.atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ e : Fin k ↪ Fin n,
      |subsetJointTail (R n) (c n) (Finset.univ.map e) /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 ((R n).submatrix e e)
              (constThreshold k (c n)) *
            (∏ j : Fin k, ProbabilityTheory.multivariateMillsDrift
              (((R n).submatrix e e)⁻¹) (constThreshold k (c n)) j)⁻¹) - 1| < ε := by
  intro ε hε
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  filter_upwards [hmax.eventually_le_const (show (0 : ℝ) < 1 / (4 * (k : ℝ) ^ 2) by positivity),
    hcTop.eventually_gt_atTop 0, hcTop.eventually_gt_atTop (Real.sqrt (8 * (k : ℝ) ^ 2 / ε))] with
      n hrn hcn hc_big e
  let W := (R n).submatrix e e
  have hW : IsCorrelationMatrix W := (hR n).submatrix e
  obtain ⟨⟨hW_pd, hΔ_lb⟩, hk_lin⟩ := submatrix_drift_lb_of_max_le hk (hR n) hcn hrn e
  have hΔ_pos : ∀ j : Fin k,
      0 < ProbabilityTheory.multivariateMillsDrift W⁻¹ (constThreshold k (c n)) j :=
    fun j ↦ (div_pos hcn two_pos).trans_le (hΔ_lb j)
  have hsav := ProbabilityTheory.savage_multivariate_mills_ratio hW_pd hΔ_pos
    (a := constThreshold k (c n))
  rw [show subsetJointTail (R n) (c n) (Finset.univ.map e) =
      ProbabilityTheory.multivariateGaussianQ W (constThreshold k (c n)) by
    rw [subsetJointTail_map_embedding (hR n).posSemidef (c n) e,
      ProbabilityTheory.multivariateGaussianQ_def]; rfl]
  have herr_le : ProbabilityTheory.multivariateMillsError W⁻¹ (constThreshold k (c n)) ≤
      8 * (k : ℝ) ^ 2 / c n ^ 2 := by
    rw [ProbabilityTheory.multivariateMillsError_def]
    have hterm : ∀ i j : Fin k,
        (W⁻¹) i j * (1 + if i = j then (1 : ℝ) else 0) /
          (ProbabilityTheory.multivariateMillsDrift W⁻¹ (constThreshold k (c n)) i *
            ProbabilityTheory.multivariateMillsDrift W⁻¹ (constThreshold k (c n)) j) ≤
          16 / c n ^ 2 := fun i j ↦ by
      have hnum : (W⁻¹) i j * (1 + if i = j then (1 : ℝ) else 0) ≤ 4 := by
        have hinv2 := (abs_le.mp (abs_inv_apply_le_two_of_small hW hk_lin i j)).2
        have hkr : (1 + if i = j then (1 : ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
        have hkr0 : 0 ≤ (1 + if i = j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        nlinarith
      have hden : c n ^ 2 / 4 ≤
          ProbabilityTheory.multivariateMillsDrift W⁻¹ (constThreshold k (c n)) i *
            ProbabilityTheory.multivariateMillsDrift W⁻¹ (constThreshold k (c n)) j := by
        have hi := hΔ_lb i; have hj := hΔ_lb j; nlinarith
      rw [div_le_div_iff₀ (mul_pos (hΔ_pos i) (hΔ_pos j)) (sq_pos_of_pos hcn)]; nlinarith
    calc (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j : Fin k, _
      _ ≤ (1 / 2 : ℝ) * ∑ _i : Fin k, ∑ _j : Fin k, (16 / c n ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j) (by norm_num)
      _ = 8 * (k : ℝ) ^ 2 / c n ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have herr_eps : 8 * (k : ℝ) ^ 2 / c n ^ 2 < ε := by
    rw [div_lt_iff₀ (sq_pos_of_pos hcn)]
    have h1 := mul_lt_mul_of_pos_right ((Real.sqrt_lt' hcn).mp hc_big) hε
    rw [div_mul_cancel₀ _ hε.ne'] at h1; linarith
  rw [abs_sub_lt_iff]; constructor <;> linarith [hsav.1, hsav.2]

private lemma mills_submatrix_eq_orderEmb {n k : ℕ} (hk : 1 ≤ k)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsCorrelationMatrix R)
    {c : ℝ} (hc0 : 0 < c) (hrn : maxOffDiagAbs R ≤ 1 / (4 * (k : ℝ) ^ 2))
    {S : Finset (Fin n)} (hSk : S.card = k) :
    let e : Fin k ↪ Fin n := (S.orderEmbOfFin hSk).toEmbedding
    let W : Matrix S S ℝ := R.submatrix Subtype.val Subtype.val
    let a : EuclideanSpace ℝ S := WithLp.toLp 2 fun _ ↦ c
    (TauCeti.Probability.multivariateGaussianPDFReal 0 W a *
        (∏ j : S, ProbabilityTheory.multivariateMillsDrift W⁻¹ a j)⁻¹) =
      (TauCeti.Probability.multivariateGaussianPDFReal 0 (R.submatrix e e)
          (constThreshold k c) *
        (∏ j : Fin k, ProbabilityTheory.multivariateMillsDrift
          ((R.submatrix e e)⁻¹) (constThreshold k c) j)⁻¹) := by
  intro e W a
  let eqv : Fin k ≃ S := (S.orderIsoOfFin hSk).toEquiv
  have heqv_val : ∀ i : Fin k, (eqv i : Fin n) = e i := fun _ ↦ rfl
  let W' : Matrix (Fin k) (Fin k) ℝ := R.submatrix e e
  have hW'_pd : W'.PosDef := (submatrix_drift_lb_of_max_le hk hR hc0 hrn e).1.1
  have hW_reindex : W = Matrix.reindex eqv eqv W' := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, W, W']
    rw [← heqv_val, ← heqv_val, eqv.apply_symm_apply, eqv.apply_symm_apply]
  have hW'_unit : IsUnit W'.det := isUnit_iff_ne_zero.mpr hW'_pd.det_pos.ne'
  have hinv_reindex : W⁻¹ = Matrix.reindex eqv eqv W'⁻¹ := by
    rw [hW_reindex]
    refine Matrix.inv_eq_right_inv ?_
    ext u v
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv eqv.symm _
      (fun k' : Fin k ↦ W' (eqv.symm u) k' * W'⁻¹ k' (eqv.symm v)) fun _ ↦ rfl]
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv W' hW'_unit) (eqv.symm u)) (eqv.symm v)
    simpa [Matrix.mul_apply, Matrix.one_apply, eqv.symm.injective.eq_iff] using h1
  have hdet_eq : W.det = W'.det := by rw [hW_reindex, Matrix.det_reindex_self]
  have hcard_eq : Fintype.card S = k := by rw [Fintype.card_coe, hSk]
  have hquad_eq : inner ℝ (a - 0) ((Matrix.toEuclideanLin W⁻¹) (a - 0)) =
      inner ℝ (constThreshold k c - 0) ((Matrix.toEuclideanLin W'⁻¹) (constThreshold k c - 0)) := by
    simp only [sub_zero, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial]
    have hsum1 : ∀ u : S, (∑ v : S, (W⁻¹) u v * a.ofLp v) * a.ofLp u =
        ∑ j : Fin k, ((W'⁻¹) (eqv.symm u) j * c) * c := fun u ↦ by
      have hs : (∑ v : S, (W⁻¹) u v * a.ofLp v) = ∑ j : Fin k, (W'⁻¹) (eqv.symm u) j * c := by
        rw [← Equiv.sum_comp eqv.symm (fun j : Fin k ↦ (W'⁻¹) (eqv.symm u) j * c)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [hinv_reindex, Matrix.reindex_apply, a]
      rw [hs, Finset.sum_mul]
    simp_rw [hsum1]
    rw [Fintype.sum_equiv eqv.symm _
      (fun i : Fin k ↦ ∑ j : Fin k, ((W'⁻¹) i j * c) * c) fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [constThreshold]
  have hpdf_eq : TauCeti.Probability.multivariateGaussianPDFReal 0 W a =
      TauCeti.Probability.multivariateGaussianPDFReal 0 W' (constThreshold k c) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [hcard_eq, Fintype.card_fin, hdet_eq, hquad_eq]
  have hdrift_eq : ∀ i : Fin k, ProbabilityTheory.multivariateMillsDrift W⁻¹ a (eqv i) =
      ProbabilityTheory.multivariateMillsDrift W'⁻¹ (constThreshold k c) i := fun i ↦ by
    rw [ProbabilityTheory.multivariateMillsDrift_apply,
      ProbabilityTheory.multivariateMillsDrift_apply]
    rw [← Equiv.sum_comp eqv.symm (fun j : Fin k ↦ (constThreshold k c).ofLp j * (W'⁻¹) j i)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [hinv_reindex, Matrix.reindex_apply, a, constThreshold]
  have hprod_eq : (∏ u : S, ProbabilityTheory.multivariateMillsDrift W⁻¹ a u) =
      ∏ i : Fin k, ProbabilityTheory.multivariateMillsDrift W'⁻¹ (constThreshold k c) i := by
    rw [← Equiv.prod_comp eqv (fun u : S ↦ ProbabilityTheory.multivariateMillsDrift W⁻¹ a u)]
    exact Finset.prod_congr rfl fun i _ ↦ hdrift_eq i
  rw [hpdf_eq, hprod_eq]

/-- **Lemma 4.3 (subset-sequence asymptotic equivalence)**: for any fixed $k \ge 1$ and any
sequence of coordinate subsets $S_n \subseteq \{0, \dots, n - 1\}$ with $|S_n| = k$ eventually,
$P(\forall u \in S_n,\, X_{n, u} > c_n) \sim f_{W_n}(c_n \mathbf{1}_{S_n})
(\prod_{j \in S_n} \Delta_{n, j})^{-1}$. -/
theorem isEquivalent_jointTail_mills {k : ℕ} (hk : 1 ≤ k)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} (hR : ∀ n, IsCorrelationMatrix (R n))
    {c : ℕ → ℝ} (hcTop : Filter.Tendsto c Filter.atTop Filter.atTop)
    (hmax : Filter.Tendsto (fun n : ℕ ↦ maxOffDiagAbs (R n)) Filter.atTop (nhds 0))
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ᶠ n : ℕ in Filter.atTop, (S n).card = k) :
    (fun n : ℕ ↦ subsetJointTail (R n) (c n) (S n)) ~[Filter.atTop]
      (fun n : ℕ ↦
        let W : Matrix (S n) (S n) ℝ := (R n).submatrix Subtype.val Subtype.val
        let a : EuclideanSpace ℝ (S n) := WithLp.toLp 2 fun _ ↦ c n
        TauCeti.Probability.multivariateGaussianPDFReal 0 W a *
          (∏ j : S n, ProbabilityTheory.multivariateMillsDrift W⁻¹ a j)⁻¹) := by
  refine Asymptotics.isEquivalent_of_tendsto_one (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  have hev := (tendsto_jointTail_div_mills_one_uniform hk hR hcTop hmax ε hε).and
    (hS.and ((hmax.eventually_le_const (show (0 : ℝ) < 1 / (4 * (k : ℝ) ^ 2) by positivity)).and
      (hcTop.eventually_gt_atTop 0)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hunif, hSn, hrn, hcn⟩ := hN n hn
  let e : Fin k ↪ Fin n := ((S n).orderEmbOfFin hSn).toEmbedding
  have hmap : (Finset.univ : Finset (Fin k)).map e = S n := by ext x; simp [e]
  have hden := mills_submatrix_eq_orderEmb hk (hR n) hcn hrn hSn
  have h1 := hunif e
  rw [hmap] at h1
  simpa only [Real.dist_eq, Pi.div_apply, hden] using h1

/-- Uniform Lemma 4.3 specialized to the nearly independent setup (`IsNearlyIndependentSeq R β`)
with $n Q(c_n) \to \alpha > 0$. -/
theorem tendsto_jointTail_div_mills_one_uniform_nearlyIndependent {k : ℕ} (hk : 1 ≤ k)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ e : Fin k ↪ Fin n,
      |subsetJointTail (R n) (c n) (Finset.univ.map e) /
          (TauCeti.Probability.multivariateGaussianPDFReal 0 ((R n).submatrix e e)
              (constThreshold k (c n)) *
            (∏ j : Fin k, ProbabilityTheory.multivariateMillsDrift
              (((R n).submatrix e e)⁻¹) (constThreshold k (c n)) j)⁻¹) - 1| < ε :=
  tendsto_jointTail_div_mills_one_uniform hk hR.isCorrelationMatrix
    (tendsto_atTop_of_tendsto_gaussianQ_zero (tendsto_gaussianQ_zero_of_tendsto_mul hc))
    (hR.tendsto_maxOffDiagAbs_zero hα hc)

/-- Subset-sequence Lemma 4.3 specialized to `IsNearlyIndependentSeq R β` and
$n Q(c_n) \to \alpha > 0$. -/
theorem isEquivalent_jointTail_mills_nearlyIndependent {k : ℕ} (hk : 1 ≤ k)
    {R : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {β α : ℝ} {c : ℕ → ℝ}
    (hR : IsNearlyIndependentSeq R β) (hα : 0 < α)
    (hc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ProbabilityTheory.gaussianQ (c n))
      Filter.atTop (nhds α))
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ᶠ n : ℕ in Filter.atTop, (S n).card = k) :
    (fun n : ℕ ↦ subsetJointTail (R n) (c n) (S n)) ~[Filter.atTop]
      (fun n : ℕ ↦
        let W : Matrix (S n) (S n) ℝ := (R n).submatrix Subtype.val Subtype.val
        let a : EuclideanSpace ℝ (S n) := WithLp.toLp 2 fun _ ↦ c n
        TauCeti.Probability.multivariateGaussianPDFReal 0 W a *
          (∏ j : S n, ProbabilityTheory.multivariateMillsDrift W⁻¹ a j)⁻¹) :=
  isEquivalent_jointTail_mills hk hR.isCorrelationMatrix
    (tendsto_atTop_of_tendsto_gaussianQ_zero (tendsto_gaussianQ_zero_of_tendsto_mul hc))
    (hR.tendsto_maxOffDiagAbs_zero hα hc) hS

end Papers.arxiv_2306_10546

end
end
