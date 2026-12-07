module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kryzhniy,
   "Exponential relaxation data analysis by parametrized regularization of
   severely ill-posed Fredholm integral equations of the first kind",
   arXiv:2307.05878 (v3), https://arxiv.org/abs/2307.05878v3.
   Original paper copyright (c) 2023 Vladimir V. Kryzhniy, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensor is implied.
   See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD

/-!
# Exponential Relaxation Fredholm Operators, Quadrature Discretization, and Truncated SVD

Continuous Fredholm integral operators of the first kind, quadrature matrix discretizations,
singular value decomposition (SVD) formal and truncated regularizing operators,
multiplicative-kernel integral regularizers, and nodal two-solution discrepancy from Sections 1, 2,
and 4 of Vladimir V. Kryzhniy, *Exponential relaxation data analysis by parametrized regularization
of severely ill-posed Fredholm integral equations of the first kind* (`arXiv:2307.05878v3`).

## Main declarations

* `laplaceRelaxationOp`, `abs_laplaceRelaxationOp_le`,
  `antitoneOn_laplaceRelaxationOp`,
  `tendsto_laplaceRelaxationOp_atTop_zero`: Laplace relaxation operator
  $g(s) = \int_0^\infty e^{-st} f(t)\,\mathrm{d}t$, contractivity, monotonicity, and $s \to \infty$
  smoothing decay.
* `nmrRelaxationOp`, `nmrReciprocalDensity`,
  `nmrRelaxationOp_eq_laplaceRelaxationOp_reciprocal`,
  `integrableOn_nmrKernel_iff_integrableOn_laplaceKernel_reciprocal`,
  `tendsto_exp_neg_div_div_pow_nhdsGT_zero`,
  `abs_nmrRelaxationOp_le_of_eq_zero_on_Ioi`: NMR relaxometry operator
  $g(s) = \int_0^\infty e^{-s/t} f(t)\,\mathrm{d}t$, exact $\tau = t^{-1}$ reduction, and
  small-$t$ kernel suppression.
* `fredholmQuadMatrix`, `laplaceQuadMatrix`, `nmrQuadMatrix`,
  `nmrQuadMatrix_mulVec_eq_laplaceQuadMatrix`: quadrature-discretized Fredholm matrices
  $K_{ij} = w_j \kappa(s_i, t_j)$ and discrete reciprocal-node identity.
* `isUnit_of_orthogonal_svd`, `inv_mulVec_of_orthogonal_svd`,
  `pinv_mulVec_eq_sum_of_isCompactSVD`, `tsvdFilterMatrix`,
  `tsvdFilterSol`, `tsvdFilterSol_eq_sum`, `tsvdFilterSol_eq_sum_beta_div`,
  `finrank_span_cols_V_le`, `finrank_range_tsvdFilterMatrix_le`,
  `tsvdFilterMatrix_eq_pinv_truncatedSVD`,
  `vecL2NormSq_tsvdFilterSol_add_smul_col_U`: formal SVD inverse, Moore--Penrose SVD
  expansion, truncated SVD regularizing operator, bridge to `Matrix.truncatedSVD`, subspace
  dimension bound, and singular-mode perturbation amplification.
* `mellinIntegralReg`, `mellinIntegralReg_mul_comp_mul_left`,
  `mellinIntegralReg_exp_neg_mul`, `twoSolDiscrepancy`,
  `twoSolDiscrepancy_eq_zero_iff`,
  `sqrt_twoSolDiscrepancy_triangle`,
  `nmrRelaxationOp_inv_sq_mul_exp_neg_div`,
  `laplaceQuadMatrix_fin_two_svd_witness`: multiplicative-kernel integral regularizer,
  nodal two-solution discrepancy, and continuous / `Fin 2` non-vacuity witnesses.

## Source correspondence

* Section 1, Eq. (1) (`kryzhniy_ArXiv_v3.tex`, lines 26--29, 40):
  `laplaceRelaxationOp`, `laplaceRelaxationOp_add`,
  `laplaceRelaxationOp_nonneg`,
  `integrableOn_laplaceKernel_of_integrableOn`,
  `abs_laplaceRelaxationOp_le`,
  `antitoneOn_laplaceRelaxationOp`,
  `tendsto_laplaceRelaxationOp_atTop_zero`.
* Section 1, Footnote 1 and Eq. (2) (lines 31--37), and Section 4 (line 207):
  `nmrRelaxationOp`, `nmrRelaxationOp_add`,
  `nmrRelaxationOp_nonneg`,
  `integrableOn_nmrKernel_of_integrableOn`,
  `abs_nmrRelaxationOp_le`, `nmrReciprocalDensity`,
  `nmrReciprocalDensity_involutive`,
  `nmrRelaxationOp_eq_laplaceRelaxationOp_reciprocal`,
  `integrableOn_nmrKernel_iff_integrableOn_laplaceKernel_reciprocal`,
  `tendsto_exp_neg_div_div_pow_nhdsGT_zero`,
  `abs_nmrRelaxationOp_le_of_eq_zero_on_Ioi`,
  `nmrRelaxationOp_inv_sq_mul_exp_neg_div`.
* Section 1, Eq. (3) (lines 43--50): `fredholmQuadMatrix`,
  `fredholmQuadMatrix_mulVec`, `laplaceQuadMatrix`, `nmrQuadMatrix`,
  `nmrQuadMatrix_eq_laplaceQuadMatrix_inv`,
  `nmrQuadMatrix_mulVec_eq_laplaceQuadMatrix`.
* Section 1, Eqs. (4)--(6) (lines 52--83):
  `isUnit_of_orthogonal_svd`, `inv_mulVec_of_orthogonal_svd`,
  `pinv_eq_of_isCompactSVD`, `pinv_mulVec_eq_sum_of_isCompactSVD`,
  `tsvdFilterMatrix`, `tsvdFilterSol`, `tsvdFilterSol_add`,
  `tsvdFilterSol_eq_sum`, `compactSVD_transpose_U_mulVec_apply`,
  `tsvdFilterSol_eq_sum_beta_div`, `tsvdFilterSol_mem_span_cols_V`,
  `finrank_span_cols_V_le`, `finrank_range_tsvdFilterMatrix_le`,
  `tsvdFilterMatrix_eq_pinv_truncatedSVD`,
  `tsvdFilterMatrix_eq_pinv_truncatedSVD_of_strictAnti`,
  `smul_tsvdFilterSol_add_smul_col_U_sub`,
  `vecL2NormSq_tsvdFilterSol_add_smul_col_U`, `laplaceQuadMatrix_fin_two_svd_witness`.
* Section 2, Eqs. (7)--(8) (lines 95--112): `mellinIntegralReg`,
  `mellinIntegralReg_add`,
  `mellinIntegralReg_mul_comp_mul_left`,
  `mellinIntegralReg_exp_neg_mul`, `twoSolDiscrepancy`,
  `twoSolDiscrepancy_eq_vecL2NormSq`,
  `twoSolDiscrepancy_nonneg`, `twoSolDiscrepancy_comm`,
  `twoSolDiscrepancy_eq_zero_iff`,
  `sqrt_twoSolDiscrepancy_triangle`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory PaperLib PaperLib.Matrix Set
open scoped Topology

namespace Papers.arxiv_2307_05878

/-! ### 1. Continuous Laplace and NMR Relaxation Fredholm Operators -/

private lemma abs_setIntegral_mul_le {E : Set ℝ} (hEm : MeasurableSet E) {κ f : ℝ → ℝ} {C : ℝ}
    (hκ : ∀ t ∈ E, 0 ≤ κ t ∧ κ t ≤ C)
    (hint : IntegrableOn (fun t ↦ κ t * f t) E volume)
    (hf : IntegrableOn f E volume) :
    |∫ t in E, κ t * f t| ≤ C * ∫ t in E, |f t| := by
  have hnorm : IntegrableOn (fun t ↦ |f t|) E volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs] using hf.norm
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint.norm (hnorm.const_mul C) hEm fun t ht ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hκ t ht).1, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hκ t ht).2 (abs_nonneg _)

section LaplaceRelaxation

/-- Continuous Laplace relaxation Fredholm operator of the first kind
$g(s) = \int_0^\infty e^{-st} f(t)\,\mathrm{d}t$ over $(0, \infty)$. -/
@[expose] noncomputable def laplaceRelaxationOp (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f t
theorem laplaceRelaxationOp_def (f : ℝ → ℝ) (s : ℝ) :
    laplaceRelaxationOp f s = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f t := rfl
@[simp, grind =] theorem laplaceRelaxationOp_zero (s : ℝ) : laplaceRelaxationOp 0 s = 0 := by
  simp [laplaceRelaxationOp_def]
@[simp, grind =] theorem laplaceRelaxationOp_smul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    laplaceRelaxationOp (c • f) s = c * laplaceRelaxationOp f s := by
  rw [laplaceRelaxationOp_def, laplaceRelaxationOp_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity of `laplaceRelaxationOp` for functions whose Laplace-weighted integrands are
integrable on $(0, \infty)$. -/
theorem laplaceRelaxationOp_add {f₁ f₂ : ℝ → ℝ} {s : ℝ}
    (hf₁ : IntegrableOn (fun t ↦ Real.exp (-s * t) * f₁ t) (Set.Ioi 0) volume)
    (hf₂ : IntegrableOn (fun t ↦ Real.exp (-s * t) * f₂ t) (Set.Ioi 0) volume) :
    laplaceRelaxationOp (f₁ + f₂) s = laplaceRelaxationOp f₁ s + laplaceRelaxationOp f₂ s := by
  rw [laplaceRelaxationOp_def, laplaceRelaxationOp_def, laplaceRelaxationOp_def]
  simp_rw [Pi.add_apply, mul_add]; exact integral_add hf₁ hf₂

/-- Nonnegativity of `laplaceRelaxationOp` for densities almost everywhere nonnegative on
$(0, \infty)$. -/
theorem laplaceRelaxationOp_nonneg {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] f) (s : ℝ) : 0 ≤ laplaceRelaxationOp f s :=
  integral_nonneg_of_ae (hf.mono fun _ ht ↦ mul_nonneg (Real.exp_pos _).le ht)

/-- For $s \ge 0$, every $L^1(0, \infty)$ density has an integrable Laplace-kernel integrand on
$(0, \infty)$. -/
theorem integrableOn_laplaceKernel_of_integrableOn {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hf : IntegrableOn f (Set.Ioi 0) volume) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Set.Ioi 0) volume := by
  refine Integrable.mono' hf.norm
    ((by fun_prop : Continuous fun t ↦ Real.exp (-s * t)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht]))

/-- $L^1$ contractivity of `laplaceRelaxationOp`: for $s \ge 0$ and $f \in L^1(0, \infty)$,
$|\int_0^\infty e^{-st} f(t)\,\mathrm{d}t| \le \int_0^\infty |f(t)|\,\mathrm{d}t$. -/
theorem abs_laplaceRelaxationOp_le {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hf : IntegrableOn f (Set.Ioi 0) volume) :
    |laplaceRelaxationOp f s| ≤ ∫ t in Set.Ioi (0 : ℝ), |f t| := by
  rw [laplaceRelaxationOp_def]
  simpa only [one_mul] using abs_setIntegral_mul_le (C := 1) measurableSet_Ioi
    (fun t ht ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])⟩)
    (integrableOn_laplaceKernel_of_integrableOn hs hf) hf

/-- For a density nonnegative and integrable on $(0, \infty)$, `laplaceRelaxationOp f` is antitone
on $[0, \infty)$. -/
theorem antitoneOn_laplaceRelaxationOp {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume) :
    AntitoneOn (laplaceRelaxationOp f) (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
  refine setIntegral_mono_on (integrableOn_laplaceKernel_of_integrableOn hs₂ hf_int)
    (integrableOn_laplaceKernel_of_integrableOn hs₁ hf_int) measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (hf_nonneg t ht)

/-- High-frequency smoothing decay of the Laplace relaxation operator: if $f \in L^1(0, \infty)$,
then $\lim_{s \to \infty} \int_0^\infty e^{-st} f(t)\,\mathrm{d}t = 0$. -/
theorem tendsto_laplaceRelaxationOp_atTop_zero {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0) volume) :
    Tendsto (laplaceRelaxationOp f) atTop (𝓝 0) := by
  rw [show laplaceRelaxationOp f = fun s ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * f t from
    funext (laplaceRelaxationOp_def f)]
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun s t ↦ Real.exp (-s * t) * f t) (f := fun _ ↦ (0 : ℝ)) (l := atTop) (fun t ↦ ‖f t‖)
      (Eventually.of_forall fun s ↦
        (by fun_prop : Continuous fun t ↦ Real.exp (-s * t)).aestronglyMeasurable.mul
          hf.aestronglyMeasurable)
      (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ici.mp hs, Set.mem_Ioi.mp ht])))
      hf.norm
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hlin : Tendsto (fun s : ℝ ↦ -s * t) atTop atBot :=
          (Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr (Set.mem_Ioi.mp ht)) tendsto_id).congr
            fun _ ↦ by simp [neg_mul]
        simpa only [Function.comp_apply, zero_mul] using
          (Real.tendsto_exp_atBot.comp hlin).mul_const (f t)))

end LaplaceRelaxation

section NMRRelaxation

/-- Continuous NMR relaxometry Fredholm operator of the first kind
$g(s) = \int_0^\infty e^{-s/t} f(t)\,\mathrm{d}t$ over $(0, \infty)$. -/
@[expose] noncomputable def nmrRelaxationOp (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s / t) * f t
theorem nmrRelaxationOp_def (f : ℝ → ℝ) (s : ℝ) :
    nmrRelaxationOp f s = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s / t) * f t := rfl
@[simp, grind =] theorem nmrRelaxationOp_zero (s : ℝ) : nmrRelaxationOp 0 s = 0 := by
  simp [nmrRelaxationOp_def]
@[simp, grind =] theorem nmrRelaxationOp_smul (c : ℝ) (f : ℝ → ℝ) (s : ℝ) :
    nmrRelaxationOp (c • f) s = c * nmrRelaxationOp f s := by
  rw [nmrRelaxationOp_def, nmrRelaxationOp_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity of `nmrRelaxationOp` for functions whose NMR-kernel integrands are integrable on
$(0, \infty)$. -/
theorem nmrRelaxationOp_add {f₁ f₂ : ℝ → ℝ} {s : ℝ}
    (hf₁ : IntegrableOn (fun t ↦ Real.exp (-s / t) * f₁ t) (Set.Ioi 0) volume)
    (hf₂ : IntegrableOn (fun t ↦ Real.exp (-s / t) * f₂ t) (Set.Ioi 0) volume) :
    nmrRelaxationOp (f₁ + f₂) s = nmrRelaxationOp f₁ s + nmrRelaxationOp f₂ s := by
  rw [nmrRelaxationOp_def, nmrRelaxationOp_def, nmrRelaxationOp_def]
  simp_rw [Pi.add_apply, mul_add]; exact integral_add hf₁ hf₂

/-- Nonnegativity of `nmrRelaxationOp` for densities almost everywhere nonnegative on
$(0, \infty)$. -/
theorem nmrRelaxationOp_nonneg {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] f) (s : ℝ) : 0 ≤ nmrRelaxationOp f s :=
  integral_nonneg_of_ae (hf.mono fun _ ht ↦ mul_nonneg (Real.exp_pos _).le ht)

private lemma integrableOn_nmrKernel_subset {E : Set ℝ} (hEm : MeasurableSet E)
    (hE : E ⊆ Set.Ioi 0) {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hf : IntegrableOn f E volume) :
    IntegrableOn (fun t ↦ Real.exp (-s / t) * f t) E volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-s / t)) E :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun _ ht ↦ (Set.mem_Ioi.mp (hE ht)).ne')
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-s / t) * f t) (volume.restrict E) :=
    (hcont.aestronglyMeasurable hEm).mul hf.aestronglyMeasurable
  refine Integrable.mono' hf.norm hmeas ?_
  filter_upwards [ae_restrict_mem hEm] with t ht
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (div_nonneg hs (Set.mem_Ioi.mp (hE ht)).le)

/-- For $s \ge 0$, every $L^1(0, \infty)$ density has an integrable NMR-kernel integrand on
$(0, \infty)$. -/
theorem integrableOn_nmrKernel_of_integrableOn {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hf : IntegrableOn f (Set.Ioi 0) volume) :
    IntegrableOn (fun t ↦ Real.exp (-s / t) * f t) (Set.Ioi 0) volume :=
  integrableOn_nmrKernel_subset measurableSet_Ioi Subset.rfl hs hf

/-- $L^1$ contractivity of `nmrRelaxationOp`: for $s \ge 0$ and $f \in L^1(0, \infty)$,
$|\int_0^\infty e^{-s/t} f(t)\,\mathrm{d}t| \le \int_0^\infty |f(t)|\,\mathrm{d}t$. -/
theorem abs_nmrRelaxationOp_le {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hf : IntegrableOn f (Set.Ioi 0) volume) :
    |nmrRelaxationOp f s| ≤ ∫ t in Set.Ioi (0 : ℝ), |f t| := by
  rw [nmrRelaxationOp_def]
  simpa only [one_mul] using abs_setIntegral_mul_le (C := 1) measurableSet_Ioi
    (fun t ht ↦ ⟨(Real.exp_pos _).le, by
      rw [Real.exp_le_one_iff, neg_div]
      exact neg_nonpos.mpr (div_nonneg hs (Set.mem_Ioi.mp ht).le)⟩)
    (integrableOn_nmrKernel_of_integrableOn hs hf) hf

/-- Reciprocal-rate density $(\mathcal{J} f)(\tau) = \tau^{-2} f(\tau^{-1})$ for $\tau > 0$ (and
$0$ for $\tau \le 0$), implementing the Jacobian change of variables $\tau = t^{-1}$ between the
NMR and Laplace relaxation operators. -/
@[expose] noncomputable def nmrReciprocalDensity (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if 0 < τ then τ⁻¹ ^ 2 * f τ⁻¹ else 0
theorem nmrReciprocalDensity_def (f : ℝ → ℝ) (τ : ℝ) :
    nmrReciprocalDensity f τ = if 0 < τ then τ⁻¹ ^ 2 * f τ⁻¹ else 0 := rfl
@[simp, grind =] theorem nmrReciprocalDensity_of_pos (f : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    nmrReciprocalDensity f τ = τ⁻¹ ^ 2 * f τ⁻¹ := by simp [nmrReciprocalDensity_def, hτ]
@[simp, grind =] theorem nmrReciprocalDensity_of_nonpos (f : ℝ → ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    nmrReciprocalDensity f τ = 0 := by simp [nmrReciprocalDensity_def, not_lt.mpr hτ]

/-- Involution property of `nmrReciprocalDensity` on $(0, \infty)$: applying the reciprocal-rate
density transform twice recovers $f(t)$ for every $t > 0$. -/
theorem nmrReciprocalDensity_involutive (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    nmrReciprocalDensity (nmrReciprocalDensity f) t = f t := by
  rw [nmrReciprocalDensity_of_pos _ ht, nmrReciprocalDensity_of_pos _ (inv_pos.mpr ht), inv_inv]
  field_simp [ht.ne']

private lemma image_inv_Ioi_zero : (fun τ : ℝ ↦ τ⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext y; simp only [Set.mem_image, Set.mem_Ioi]
  exact ⟨fun ⟨τ, hτ, hy⟩ ↦ hy ▸ inv_pos.mpr hτ, fun hy ↦ ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩⟩

private lemma nmrKernel_jacobian_eq (f : ℝ → ℝ) (s : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioi (0 : ℝ)) :
    |-(τ ^ 2)⁻¹| • (Real.exp (-s / τ⁻¹) * f τ⁻¹) =
      Real.exp (-s * τ) * nmrReciprocalDensity f τ := by
  have hτ_pos : 0 < τ := Set.mem_Ioi.mp hτ
  rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hτ_pos)), div_inv_eq_mul,
    nmrReciprocalDensity_of_pos f hτ_pos, inv_pow]; ring

/-- Integrability equivalence under $\tau = t^{-1}$: the NMR integrand $t \mapsto e^{-s/t} f(t)$ is
integrable on $(0, \infty)$ if and only if the Laplace integrand
$\tau \mapsto e^{-s\tau} (\mathrm{nmrReciprocalDensity}\, f)(\tau)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_nmrKernel_iff_integrableOn_laplaceKernel_reciprocal (f : ℝ → ℝ) (s : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-s / t) * f t) (Set.Ioi 0) volume ↔
      IntegrableOn (fun τ ↦ Real.exp (-s * τ) * nmrReciprocalDensity f τ) (Set.Ioi 0) volume := by
  have hcov := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun τ hτ ↦ (hasDerivAt_inv (Set.mem_Ioi.mp hτ).ne').hasDerivWithinAt)
    inv_injective.injOn (fun t ↦ Real.exp (-s / t) * f t)
  rw [image_inv_Ioi_zero] at hcov
  exact hcov.trans (integrableOn_congr_fun (fun _ hτ ↦ nmrKernel_jacobian_eq f s hτ)
    measurableSet_Ioi)

/-- Exact reciprocal-time reduction: for every $f : \mathbb{R} \to \mathbb{R}$ and
$s \in \mathbb{R}$, `nmrRelaxationOp f s = laplaceRelaxationOp (nmrReciprocalDensity f) s`. -/
theorem nmrRelaxationOp_eq_laplaceRelaxationOp_reciprocal (f : ℝ → ℝ) (s : ℝ) :
    nmrRelaxationOp f s = laplaceRelaxationOp (nmrReciprocalDensity f) s := by
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun τ hτ ↦ (hasDerivAt_inv (Set.mem_Ioi.mp hτ).ne').hasDerivWithinAt)
    inv_injective.injOn (fun t ↦ Real.exp (-s / t) * f t)
  rw [image_inv_Ioi_zero] at hcov
  rw [nmrRelaxationOp_def, laplaceRelaxationOp_def, hcov]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hτ ↦ nmrKernel_jacobian_eq f s hτ

/-- Super-polynomial small-$t$ vanishing of the NMR kernel: for every $s > 0$ and
$k \in \mathbb{N}$, $\lim_{t \to 0^+} t^{-k} e^{-s/t} = 0$. -/
theorem tendsto_exp_neg_div_div_pow_nhdsGT_zero {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-s / t) / t ^ k) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hexp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Tendsto.const_mul_atTop hs tendsto_inv_nhdsGT_zero)
  have hscaled : Tendsto (fun t : ℝ ↦ (s ^ k)⁻¹ * ((s * t⁻¹) ^ k * Real.exp (-(s * t⁻¹))))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hexp.const_mul (s ^ k)⁻¹
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero k hs.ne'), inv_pow,
    show -(s * t⁻¹) = -s / t by ring]; ring

/-- Quantitative small-$t$ NMR kernel suppression: if $s \ge 0$, $\delta > 0$, $f$ is integrable on
$(0, \delta]$, and $f(t) = 0$ for all $t > \delta$, then
$|\mathrm{nmrRelaxationOp}\, f\, s| \le e^{-s/\delta} \int_{(0, \delta]} |f(t)|\,\mathrm{d}t$. -/
theorem abs_nmrRelaxationOp_le_of_eq_zero_on_Ioi {f : ℝ → ℝ} {s δ : ℝ}
    (hs : 0 ≤ s) (hδ : 0 < δ) (hf_int : IntegrableOn f (Set.Ioc 0 δ) volume)
    (hf_zero : ∀ t > δ, f t = 0) :
    |nmrRelaxationOp f s| ≤ Real.exp (-s / δ) * ∫ t in Set.Ioc 0 δ, |f t| := by
  have hsupp : nmrRelaxationOp f s = ∫ t in Set.Ioc 0 δ, Real.exp (-s / t) * f t := by
    rw [nmrRelaxationOp_def, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht0 : 0 < t
    · by_cases htδ : t ≤ δ
      · simp [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht0),
          Set.indicator_of_mem (show t ∈ Set.Ioc 0 δ from ⟨ht0, htδ⟩)]
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht0),
          Set.indicator_of_notMem (show t ∉ Set.Ioc 0 δ from fun h ↦ htδ h.2),
          hf_zero t (lt_of_not_ge htδ), mul_zero]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht0),
        Set.indicator_of_notMem (show t ∉ Set.Ioc 0 δ from fun h ↦ ht0 h.1)]
  rw [hsupp]
  refine abs_setIntegral_mul_le measurableSet_Ioc (fun t ht ↦ ⟨(Real.exp_pos _).le, ?_⟩)
    (integrableOn_nmrKernel_subset measurableSet_Ioc Set.Ioc_subset_Ioi_self hs hf_int) hf_int
  have hdiv : s / δ ≤ s / t :=
    (div_le_div_iff₀ hδ ht.1).mpr (mul_le_mul_of_nonneg_left ht.2 hs)
  exact Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hdiv)

end NMRRelaxation

/-! ### 2. Quadrature-Discretized Fredholm Matrix Equation -/

section QuadratureMatrix

/-- Quadrature-discretized Fredholm integral operator matrix $K_{ij} = w_j \kappa(s_i, t_j)$ for
kernel $\kappa : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, collocation points
$s : m \to \mathbb{R}$, quadrature nodes $t : n \to \mathbb{R}$, and weights
$w : n \to \mathbb{R}$. -/
@[expose] def fredholmQuadMatrix {m n : Type*} (κ : ℝ → ℝ → ℝ) (s : m → ℝ) (t w : n → ℝ) :
    Matrix m n ℝ := Matrix.of fun i j ↦ w j * κ (s i) (t j)
theorem fredholmQuadMatrix_def {m n : Type*} (κ : ℝ → ℝ → ℝ) (s : m → ℝ) (t w : n → ℝ) :
    fredholmQuadMatrix κ s t w = Matrix.of fun i j ↦ w j * κ (s i) (t j) := rfl
@[simp, grind =] theorem fredholmQuadMatrix_apply {m n : Type*} (κ : ℝ → ℝ → ℝ) (s : m → ℝ)
    (t w : n → ℝ) (i : m) (j : n) : fredholmQuadMatrix κ s t w i j = w j * κ (s i) (t j) := rfl

/-- Coordinate expansion $(K f)_i = \sum_j w_j \kappa(s_i, t_j) f_j$ of the quadrature
matrix-vector product. -/
theorem fredholmQuadMatrix_mulVec {m n : Type*} [Fintype n] (κ : ℝ → ℝ → ℝ) (s : m → ℝ)
    (t w f : n → ℝ) (i : m) :
    (fredholmQuadMatrix κ s t w *ᵥ f) i = ∑ j : n, w j * κ (s i) (t j) * f j := rfl

/-- Quadrature-discretized Laplace relaxation matrix $K_{ij} = w_j e^{-s_i t_j}$. -/
@[expose]
noncomputable def laplaceQuadMatrix {m n : Type*} (s : m → ℝ) (t w : n → ℝ) : Matrix m n ℝ :=
  fredholmQuadMatrix (fun u v ↦ Real.exp (-u * v)) s t w
theorem laplaceQuadMatrix_def {m n : Type*} (s : m → ℝ) (t w : n → ℝ) :
    laplaceQuadMatrix s t w = fredholmQuadMatrix (fun u v ↦ Real.exp (-u * v)) s t w := rfl
@[simp, grind =] theorem laplaceQuadMatrix_apply {m n : Type*} (s : m → ℝ) (t w : n → ℝ)
    (i : m) (j : n) : laplaceQuadMatrix s t w i j = w j * Real.exp (-s i * t j) := rfl

/-- Quadrature-discretized NMR relaxation matrix $K_{ij} = w_j e^{-s_i / t_j}$. -/
@[expose] noncomputable def nmrQuadMatrix {m n : Type*} (s : m → ℝ) (t w : n → ℝ) : Matrix m n ℝ :=
  fredholmQuadMatrix (fun u v ↦ Real.exp (-u / v)) s t w
theorem nmrQuadMatrix_def {m n : Type*} (s : m → ℝ) (t w : n → ℝ) :
    nmrQuadMatrix s t w = fredholmQuadMatrix (fun u v ↦ Real.exp (-u / v)) s t w := rfl
@[simp, grind =] theorem nmrQuadMatrix_apply {m n : Type*} (s : m → ℝ) (t w : n → ℝ)
    (i : m) (j : n) : nmrQuadMatrix s t w i j = w j * Real.exp (-s i / t j) := rfl

/-- Direct node-inversion identity between `nmrQuadMatrix` and `laplaceQuadMatrix` at reciprocal
nodes $\tau_j = t_j^{-1}$. -/
theorem nmrQuadMatrix_eq_laplaceQuadMatrix_inv {m n : Type*} (s : m → ℝ) (t w : n → ℝ) :
    nmrQuadMatrix s t w = laplaceQuadMatrix s (fun j ↦ (t j)⁻¹) w := by
  ext i j; simp only [nmrQuadMatrix_apply, laplaceQuadMatrix_apply, div_eq_mul_inv]

/-- Discrete reciprocal-node identity mirroring $\tau = t^{-1}$: for strictly positive nodes
$t_j > 0$, applying `nmrQuadMatrix` to nodal samples $j \mapsto f(t_j)$ coincides with applying
`laplaceQuadMatrix` at reciprocal nodes $\tau_j = t_j^{-1}$ and Jacobian-transformed weights
$w_j / t_j^2$ to $j \mapsto \mathrm{nmrReciprocalDensity}\, f\, (t_j^{-1})$. -/
theorem nmrQuadMatrix_mulVec_eq_laplaceQuadMatrix {m n : Type*} [Fintype n]
    (s : m → ℝ) (t w : n → ℝ) (ht : ∀ j : n, 0 < t j) (f : ℝ → ℝ) :
    nmrQuadMatrix s t w *ᵥ (fun j ↦ f (t j)) =
      laplaceQuadMatrix s (fun j ↦ (t j)⁻¹) (fun j ↦ w j / (t j) ^ 2) *ᵥ
        (fun j ↦ nmrReciprocalDensity f (t j)⁻¹) := by
  ext i
  simp only [nmrQuadMatrix_def, laplaceQuadMatrix_def, fredholmQuadMatrix_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have htj : 0 < t j := ht j
  rw [nmrReciprocalDensity_of_pos f (inv_pos.mpr htj), inv_inv, div_eq_mul_inv]
  field_simp [htj.ne']

end QuadratureMatrix

/-! ### 3. SVD Formal Inverse and Truncated SVD Regularizer -/

section SVDRegularizer

private lemma mul_diagonal_mul_transpose_mulVec {m n r : ℕ}
    (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (g : Fin m → ℝ) :
    (V * Matrix.diagonal d * Uᵀ) *ᵥ g =
      ∑ i : Fin r, d i • (dotProduct (fun k ↦ U k i) g) • fun j ↦ V j i := by
  ext j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.transpose_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Closed-form Moore--Penrose pseudoinverse $A^+ = V \mathrm{diag}(s_i^{-1}) U^\top$ for any
compact SVD of $A$ with strictly positive singular values $s_i > 0$. -/
theorem pinv_eq_of_isCompactSVD {m n r : ℕ} {S : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD A) (hs : ∀ i : Fin r, 0 < S.s i) :
    A.pinv = S.V * Matrix.diagonal (fun i ↦ (S.s i)⁻¹) * S.Uᵀ := by
  rcases CompactSVD.isCompactSVD_iff S A |>.mp hS with ⟨hU, hV, hs_nn, hA⟩
  have hU_conj : S.Uᴴ * S.U = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hV_conj : S.Vᴴ * S.V = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hA_conj : A = S.U * Matrix.diagonal S.s * S.Vᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA, CompactSVD.eval_def]
  rw [← Matrix.truncSvdPinv_eq_pinv_of_nonpos A le_rfl,
    Matrix.truncSvdPinv_eq_of_svd hA_conj hU_conj hV_conj hs_nn 0,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  congr 2; exact congrArg Matrix.diagonal (funext fun i ↦ by simp [hs i, hs_nn i])

/-- Rectangular SVD pseudoinverse expansion: for any compact SVD `S` of `A` with strictly positive
singular values, $A^+ g = \sum_{i=1}^r s_i^{-1} (u_i^\top g) v_i$ (and in particular for
`A = S.eval`). -/
theorem pinv_mulVec_eq_sum_of_isCompactSVD {m n r : ℕ} {S : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD A) (hs : ∀ i : Fin r, 0 < S.s i)
    (g : Fin m → ℝ) :
    A.pinv *ᵥ g =
      ∑ i : Fin r, (S.s i)⁻¹ • (dotProduct (fun k ↦ S.U k i) g) • (fun j ↦ S.V j i) := by
  rw [pinv_eq_of_isCompactSVD hS hs, mul_diagonal_mul_transpose_mulVec]

/-- A square matrix $K = U \mathrm{diag}(s) V^\top$ with orthogonal factors $U, V$ and strictly
positive singular values $s_i > 0$ is nonsingular (`IsUnit`). -/
theorem isUnit_of_orthogonal_svd {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) {s : Fin n → ℝ}
    (hK : K = U.1 * Matrix.diagonal s * V.1ᵀ) (hs : ∀ i : Fin n, 0 < s i) : IsUnit K := by
  have hUu : IsUnit U.1 := ⟨⟨U.1, U.1ᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.2,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2⟩, rfl⟩
  have hVtu : IsUnit V.1ᵀ := ⟨⟨V.1ᵀ, V.1, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp V.2,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp V.2⟩, rfl⟩
  have hDu : IsUnit (Matrix.diagonal s) := ⟨⟨Matrix.diagonal s, Matrix.diagonal fun i ↦ (s i)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
       exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hs i).ne'),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
       exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hs i).ne')⟩, rfl⟩
  exact hK ▸ (hUu.mul hDu).mul hVtu

/-- Formal SVD inverse expansion for a square nonsingular matrix
$K = U \mathrm{diag}(s) V^\top$ with orthogonal $U, V$ and $s_i > 0$:
$K^{-1} g = \sum_{i=1}^n s_i^{-1} (u_i^\top g) v_i$. -/
theorem inv_mulVec_of_orthogonal_svd {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) {s : Fin n → ℝ}
    (hK : K = U.1 * Matrix.diagonal s * V.1ᵀ) (hs : ∀ i : Fin n, 0 < s i)
    (g : Fin n → ℝ) :
    K⁻¹ *ᵥ g = ∑ i : Fin n, (s i)⁻¹ • (dotProduct (fun k ↦ U.1 k i) g) • (fun j ↦ V.1 j i) := by
  let S : CompactSVD n n n := ⟨U.1, s, V.1⟩
  have hS : S.IsCompactSVD K := (CompactSVD.isCompactSVD_iff S K).mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp V.2, fun i ↦ (hs i).le, hK⟩
  rw [← Matrix.IsUnit.pinv_eq_inv (isUnit_of_orthogonal_svd U V hK hs)]
  exact pinv_mulVec_eq_sum_of_isCompactSVD hS hs g

/-- Truncated SVD regularizing operator matrix
$K_r^{-1} = \sum_{i < n_0} s_i^{-1} v_i u_i^\top \in \mathbb{R}^{n \times m}$ retaining the first
$n_0$ singular modes of `S : CompactSVD m n r`. -/
@[expose] noncomputable def tsvdFilterMatrix {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ) :
    Matrix (Fin n) (Fin m) ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 < n₀),
    (S.s i)⁻¹ • Matrix.vecMulVec (fun j ↦ S.V j i) (fun k ↦ S.U k i)
theorem tsvdFilterMatrix_def {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ) :
    tsvdFilterMatrix S n₀ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 < n₀),
        (S.s i)⁻¹ • Matrix.vecMulVec (fun j ↦ S.V j i) (fun k ↦ S.U k i) := rfl
@[simp, grind =] theorem tsvdFilterMatrix_zero {m n r : ℕ} (S : CompactSVD m n r) :
    tsvdFilterMatrix S 0 = 0 := by simp [tsvdFilterMatrix_def]

private lemma tsvdFilterMatrix_eq_mul_diagonal_mul_transpose {m n r : ℕ}
    (S : CompactSVD m n r) (n₀ : ℕ) :
    tsvdFilterMatrix S n₀ =
      S.V * Matrix.diagonal (fun i : Fin r ↦ if i.1 < n₀ then (S.s i)⁻¹ else 0) * S.Uᵀ := by
  ext j k
  rw [tsvdFilterMatrix_def, Matrix.sum_apply, Finset.sum_filter, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  split_ifs
  · simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring
  · ring

/-- Truncated SVD regularized solution $f_r = K_r^{-1} g$ for data vector
$g : \mathrm{Fin}\, m \to \mathbb{R}$. -/
@[expose] noncomputable def tsvdFilterSol {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ)
    (g : Fin m → ℝ) : Fin n → ℝ := tsvdFilterMatrix S n₀ *ᵥ g
theorem tsvdFilterSol_def {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ) (g : Fin m → ℝ) :
    tsvdFilterSol S n₀ g = tsvdFilterMatrix S n₀ *ᵥ g := rfl
@[simp, grind =] theorem tsvdFilterSol_zero_left {m n r : ℕ} (S : CompactSVD m n r)
    (g : Fin m → ℝ) : tsvdFilterSol S 0 g = 0 := by simp [tsvdFilterSol_def]
@[simp, grind =] theorem tsvdFilterSol_zero_right {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ) :
    tsvdFilterSol S n₀ 0 = 0 := by simp [tsvdFilterSol_def]
@[simp, grind =] theorem tsvdFilterSol_smul {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ) (c : ℝ)
    (g : Fin m → ℝ) : tsvdFilterSol S n₀ (c • g) = c • tsvdFilterSol S n₀ g :=
  Matrix.mulVec_smul _ c g

/-- Additivity of `tsvdFilterSol` in the right-hand side data vector `g`. -/
theorem tsvdFilterSol_add {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ) (g₁ g₂ : Fin m → ℝ) :
    tsvdFilterSol S n₀ (g₁ + g₂) = tsvdFilterSol S n₀ g₁ + tsvdFilterSol S n₀ g₂ :=
  Matrix.mulVec_add _ g₁ g₂

/-- Spectral expansion of the truncated SVD regularized solution:
$f_r = \sum_{i < n_0} s_i^{-1} (u_i^\top g) v_i$. -/
theorem tsvdFilterSol_eq_sum {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ) (g : Fin m → ℝ) :
    tsvdFilterSol S n₀ g =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 < n₀),
        (S.s i)⁻¹ • (dotProduct (fun k ↦ S.U k i) g) • (fun j ↦ S.V j i) := by
  rw [tsvdFilterSol_def, tsvdFilterMatrix_eq_mul_diagonal_mul_transpose,
    mul_diagonal_mul_transpose_mulVec, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Left singular Fourier coefficients $\beta = U^\top g$ satisfy $\beta_i = u_i^\top g$. -/
@[simp, grind =]
theorem compactSVD_transpose_U_mulVec_apply {m n r : ℕ} (S : CompactSVD m n r)
    (g : Fin m → ℝ) (i : Fin r) : (S.Uᵀ *ᵥ g) i = dotProduct (fun k ↦ S.U k i) g := rfl

/-- Expansion of `tsvdFilterSol` in left singular Fourier coefficients $\beta = U^\top g$:
$f_r = \sum_{i < n_0} (\beta_i / s_i) v_i$. -/
theorem tsvdFilterSol_eq_sum_beta_div {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ)
    (g : Fin m → ℝ) :
    tsvdFilterSol S n₀ g =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 < n₀),
        ((S.Uᵀ *ᵥ g) i / S.s i) • (fun j ↦ S.V j i) := by
  rw [tsvdFilterSol_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← compactSVD_transpose_U_mulVec_apply S g i, smul_smul, inv_mul_eq_div]

/-- Every truncated SVD regularized solution `tsvdFilterSol S n₀ g` lies in the span of the first
$n_0$ right singular vectors $\{v_i \mid i < n_0\}$. -/
theorem tsvdFilterSol_mem_span_cols_V {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ)
    (g : Fin m → ℝ) :
    tsvdFilterSol S n₀ g ∈
      Submodule.span ℝ ((fun i : Fin r ↦ fun j ↦ S.V j i) '' {i : Fin r | i.1 < n₀}) := by
  rw [tsvdFilterSol_eq_sum_beta_div]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)

/-- The span of the first $n_0$ right singular vectors $\{v_i \mid i < n_0\}$ has dimension at most
$n_0$. -/
theorem finrank_span_cols_V_le {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ) :
    Module.finrank ℝ
      (Submodule.span ℝ ((fun i : Fin r ↦ fun j ↦ S.V j i) '' {i : Fin r | i.1 < n₀})) ≤ n₀ := by
  classical
  let F : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.1 < n₀
  have himg : ((fun i : Fin r ↦ fun j ↦ S.V j i) '' {i : Fin r | i.1 < n₀}) =
      ↑(F.image fun i : Fin r ↦ fun j ↦ S.V j i) := by ext v; simp [F]
  rw [himg]
  exact (finrank_span_finset_le_card _).trans <|
    Finset.card_image_le.trans (Fin.card_filter_val_lt.trans_le (Nat.min_le_right r n₀))

/-- The range of `tsvdFilterMatrix S n₀` has dimension at most $n_0$. -/
theorem finrank_range_tsvdFilterMatrix_le {m n r : ℕ} (S : CompactSVD m n r) (n₀ : ℕ) :
    Module.finrank ℝ (LinearMap.range (tsvdFilterMatrix S n₀).mulVecLin) ≤ n₀ := by
  refine (Submodule.finrank_mono ?_).trans (finrank_span_cols_V_le S n₀)
  rintro _ ⟨g, rfl⟩; exact tsvdFilterSol_mem_span_cols_V S n₀ g

/-- Spectral-gap bridge to `Matrix.truncatedSVD`: for an ordered thin SVD `S` of `A` whose kept
singular values ($i < n_0$) are strictly positive and strictly separated from any discarded
singular values ($j \ge n_0$), `tsvdFilterMatrix S n₀ = (A.truncatedSVD n₀).pinv`. -/
theorem tsvdFilterMatrix_eq_pinv_truncatedSVD {m n : ℕ}
    {S : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (hS : S.IsOrderedThinSVD A) (n₀ : ℕ)
    (hpos : ∀ i : Fin (min m n), i.1 < n₀ → 0 < S.s i)
    (hgap : ∀ i j : Fin (min m n), i.1 < n₀ → n₀ ≤ j.1 → S.s j < S.s i) :
    tsvdFilterMatrix S n₀ = (A.truncatedSVD n₀).pinv := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀_pos
  · rw [tsvdFilterMatrix_zero, Matrix.truncatedSVD_zero, Matrix.pinv_zero]
  · rcases le_or_gt (min m n) n₀ with hmin_le | hn₀_lt
    · have hsing0 : (toEuclideanLin A).singularValues n₀ = 0 := by
        rcases min_cases m n with ⟨hm, _⟩ | ⟨hn, _⟩
        · exact (toEuclideanLin A).singularValues_of_finrank_le_right
            (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact hm ▸ hmin_le)
        · exact (toEuclideanLin A).singularValues_of_finrank_le
            (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact hn ▸ hmin_le)
      have htrunc : A.truncatedSVD n₀ = A := by
        open scoped Matrix.Norms.L2Operator in
        exact (sub_eq_zero.mp (norm_eq_zero.mp
          ((Matrix.l2_opNorm_sub_truncatedSVD A n₀).trans hsing0))).symm
      rw [htrunc, pinv_eq_of_isCompactSVD hS.1 (fun i ↦ hpos i (lt_of_lt_of_le i.2 hmin_le)),
        tsvdFilterMatrix_eq_mul_diagonal_mul_transpose]
      congr 2; exact congrArg Matrix.diagonal (funext fun a ↦ by simp [lt_of_lt_of_le a.2 hmin_le])
    · let i₀ : Fin (min m n) := ⟨n₀ - 1, by omega⟩
      let tol : ℝ := S.s i₀
      have hlo : ∀ k : ℕ, k < n₀ → tol ≤ (toEuclideanLin A).singularValues k := fun k hk ↦ by
        let ik : Fin (min m n) := ⟨k, lt_trans hk hn₀_lt⟩
        simpa only [ik] using (hS.2 (show ik ≤ i₀ by change k ≤ n₀ - 1; omega)).trans_eq
          (hS.singularValues_eq ik)
      have hhi : (toEuclideanLin A).singularValues n₀ < tol := by
        rw [← hS.singularValues_eq ⟨n₀, hn₀_lt⟩]
        exact hgap i₀ ⟨n₀, hn₀_lt⟩ (show n₀ - 1 < n₀ by omega) le_rfl
      rcases CompactSVD.isCompactSVD_iff S A |>.mp hS.1 with ⟨hU, hV, hs_nn, hA⟩
      have hU_conj : S.Uᴴ * S.U = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
      have hV_conj : S.Vᴴ * S.V = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
      have hA_conj : A = S.U * Matrix.diagonal S.s * S.Vᴴ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA, CompactSVD.eval_def]
      rw [← Matrix.truncSvdTol_eq_truncatedSVD A hlo hhi, ← Matrix.truncSvdPinv_eq_pinv_truncSvdTol,
        Matrix.truncSvdPinv_eq_of_svd hA_conj hU_conj hV_conj hs_nn tol,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        tsvdFilterMatrix_eq_mul_diagonal_mul_transpose]
      congr 2; refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
      by_cases hk : k.1 < n₀
      · have hcond : 0 < S.s k ∧ tol ≤ S.s k :=
          ⟨hpos k hk, hS.2 (show k ≤ i₀ by change k.1 ≤ n₀ - 1; omega)⟩
        simp [hk, hcond]
      · have hlt : S.s k < tol := hgap i₀ k (show n₀ - 1 < n₀ by omega) (not_lt.mp hk)
        simp [hk, show ¬ (0 < S.s k ∧ tol ≤ S.s k) from fun hc ↦ not_le_of_gt hlt hc.2]

/-- Strict-spectrum specialization of `tsvdFilterMatrix_eq_pinv_truncatedSVD` under `StrictAnti S.s`
and positive kept singular values (`i < n₀ → 0 < S.s i`). -/
theorem tsvdFilterMatrix_eq_pinv_truncatedSVD_of_strictAnti {m n : ℕ}
    {S : CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (hS : S.IsOrderedThinSVD A) (hanti : StrictAnti S.s) (n₀ : ℕ)
    (hpos : ∀ i : Fin (min m n), i.1 < n₀ → 0 < S.s i) :
    tsvdFilterMatrix S n₀ = (A.truncatedSVD n₀).pinv :=
  tsvdFilterMatrix_eq_pinv_truncatedSVD hS n₀ hpos fun _ _ hi hj ↦
    hanti (show (_ : ℕ) < _ from lt_of_lt_of_le hi hj)

/-- Singular-mode perturbation response scaled by $s_i$: for $i < n_0$ with $s_i \ne 0$, adding
$\varepsilon u_i$ to $g$ changes `tsvdFilterSol S n₀` by a vector whose $s_i$-multiple is
$\varepsilon v_i$. -/
theorem smul_tsvdFilterSol_add_smul_col_U_sub {m n r : ℕ} {S : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD A) {n₀ : ℕ} {i : Fin r}
    (hi : i.1 < n₀) (hsi : S.s i ≠ 0) (g : Fin m → ℝ) (ε : ℝ) :
    S.s i • (tsvdFilterSol S n₀ (g + ε • fun k ↦ S.U k i) - tsvdFilterSol S n₀ g) =
      ε • fun j ↦ S.V j i := by
  have hcol : tsvdFilterSol S n₀ (fun k ↦ S.U k i) = (S.s i)⁻¹ • fun j ↦ S.V j i := by
    rw [tsvdFilterSol_eq_sum, Finset.sum_eq_single i]
    · simp [hS.dotProduct_col_U i i]
    · intro l _ hli; simp [hS.dotProduct_col_U l i, hli]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hnot
  rw [tsvdFilterSol_add, add_sub_cancel_left, tsvdFilterSol_smul, hcol, smul_smul, smul_smul]
  congr 1; field_simp [hsi]

/-- Squared Euclidean perturbation amplification along the $i$-th left singular vector ($i < n_0$,
$s_i \ne 0$): perturbing $g$ by $\varepsilon u_i$ amplifies the squared $\ell_2$ norm of the
regularized solution by $(\varepsilon / s_i)^2$. -/
theorem vecL2NormSq_tsvdFilterSol_add_smul_col_U {m n r : ℕ} {S : CompactSVD m n r}
    {A : Matrix (Fin m) (Fin n) ℝ} (hS : S.IsCompactSVD A) {n₀ : ℕ} {i : Fin r}
    (hi : i.1 < n₀) (hsi : S.s i ≠ 0) (g : Fin m → ℝ) (ε : ℝ) :
    vecL2NormSq (tsvdFilterSol S n₀ (g + ε • fun k ↦ S.U k i) - tsvdFilterSol S n₀ g) =
      (ε / S.s i) ^ 2 := by
  have hscaled := congrArg vecL2NormSq (smul_tsvdFilterSol_add_smul_col_U_sub hS hi hsi g ε)
  have hv_norm : vecL2NormSq (fun j ↦ S.V j i) = 1 := by
    have hdot := hS.dotProduct_col_V i i; simp only [↓reduceIte] at hdot
    rw [vecL2NormSq_def]; simpa only [dotProduct, sq] using hdot
  rw [vecL2NormSq_smul, vecL2NormSq_smul, hv_norm, mul_one] at hscaled
  rw [div_pow]; exact (eq_div_iff (pow_ne_zero 2 hsi)).mpr (by linarith)

end SVDRegularizer

/-! ### 4. Multiplicative-Kernel Integral Regularizer and Nodal Two-Solution Discrepancy -/

section MellinRegularizerAndDiscrepancy

/-- Multiplicative-kernel (Mellin-type) integral regularizing operator
$f_r(t) = \int_0^\infty g(u)\,\Pi(tu)\,\mathrm{d}u$ for kernel $\Pi : \mathbb{R} \to \mathbb{R}$ and
data function $g : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def mellinIntegralReg (piKer g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), g u * piKer (t * u)
theorem mellinIntegralReg_def (piKer g : ℝ → ℝ) (t : ℝ) :
    mellinIntegralReg piKer g t = ∫ u in Set.Ioi (0 : ℝ), g u * piKer (t * u) := rfl
@[simp, grind =] theorem mellinIntegralReg_zero (piKer : ℝ → ℝ) (t : ℝ) :
    mellinIntegralReg piKer 0 t = 0 := by simp [mellinIntegralReg_def]
@[simp, grind =] theorem mellinIntegralReg_smul (piKer : ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    mellinIntegralReg piKer (c • g) t = c * mellinIntegralReg piKer g t := by
  rw [mellinIntegralReg_def, mellinIntegralReg_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Additivity of `mellinIntegralReg` in the input data function `g`. -/
theorem mellinIntegralReg_add (piKer : ℝ → ℝ) {g₁ g₂ : ℝ → ℝ} {t : ℝ}
    (hg₁ : IntegrableOn (fun u ↦ g₁ u * piKer (t * u)) (Set.Ioi 0) volume)
    (hg₂ : IntegrableOn (fun u ↦ g₂ u * piKer (t * u)) (Set.Ioi 0) volume) :
    mellinIntegralReg piKer (g₁ + g₂) t =
      mellinIntegralReg piKer g₁ t + mellinIntegralReg piKer g₂ t := by
  rw [mellinIntegralReg_def, mellinIntegralReg_def, mellinIntegralReg_def]
  simp_rw [Pi.add_apply, add_mul]; exact integral_add hg₁ hg₂

/-- Positive dilation equivariance of `mellinIntegralReg`: for every $c > 0$, rescaling data by
$u \mapsto c\,g(cu)$ evaluates `mellinIntegralReg` at $t / c$. -/
theorem mellinIntegralReg_mul_comp_mul_left (piKer g : ℝ → ℝ) (t : ℝ) {c : ℝ} (hc : 0 < c) :
    mellinIntegralReg piKer (fun u ↦ c * g (c * u)) t = mellinIntegralReg piKer g (t / c) := by
  let h : ℝ → ℝ := fun v ↦ g v * piKer ((t / c) * v)
  have hrew : (fun u : ℝ ↦ (c * g (c * u)) * piKer (t * u)) = fun u ↦ c * h (c * u) := by
    ext u; simp only [h]
    have htu : (t / c) * (c * u) = t * u := by field_simp [hc.ne']
    rw [htu, mul_assoc]
  rw [mellinIntegralReg_def, mellinIntegralReg_def, hrew, integral_const_mul]
  simpa only [h, smul_eq_mul, mul_zero] using integral_comp_mul_left_Ioi' h 0 hc

/-- Closed-form evaluation of `mellinIntegralReg` on exponential data $g(u) = e^{-au}$ and
exponential kernel $\Pi(w) = e^{-rw}$ ($a > 0$, $r > 0$, $t \ge 0$), yielding $(a + rt)^{-1}$. -/
theorem mellinIntegralReg_exp_neg_mul {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    mellinIntegralReg (fun w ↦ Real.exp (-r * w)) (fun u ↦ Real.exp (-a * u)) t =
      (a + r * t)⁻¹ := by
  have hneg : -(a + r * t) < 0 :=
    neg_lt_zero.mpr (add_pos_of_pos_of_nonneg ha (mul_nonneg hr.le ht))
  have hcongr : (fun u : ℝ ↦ Real.exp (-a * u) * Real.exp (-r * (t * u))) =
      fun u ↦ Real.exp (-(a + r * t) * u) := by
    ext u; rw [← Real.exp_add]; congr 1; ring
  rw [mellinIntegralReg_def, hcongr, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero,
    neg_div_neg_eq, one_div]

/-- Nodal two-solution discrepancy functional
$\sum_{i \in \iota} (f_1(t_i) - f_2(t_i))^2$ comparing two candidate regularized solutions on a
finite evaluation grid $t : \iota \to \mathbb{R}$. -/
@[expose] def twoSolDiscrepancy {ι : Type*} [Fintype ι] (f₁ f₂ : ℝ → ℝ) (t : ι → ℝ) : ℝ :=
  ∑ i : ι, (f₁ (t i) - f₂ (t i)) ^ 2
theorem twoSolDiscrepancy_def {ι : Type*} [Fintype ι] (f₁ f₂ : ℝ → ℝ) (t : ι → ℝ) :
    twoSolDiscrepancy f₁ f₂ t = ∑ i : ι, (f₁ (t i) - f₂ (t i)) ^ 2 := rfl
@[simp, grind =] theorem twoSolDiscrepancy_self {ι : Type*} [Fintype ι] (f : ℝ → ℝ)
    (t : ι → ℝ) : twoSolDiscrepancy f f t = 0 := by simp [twoSolDiscrepancy_def]

/-- `twoSolDiscrepancy` equals the squared Euclidean norm `Matrix.vecL2NormSq` of the nodal
difference vector $i \mapsto f_1(t_i) - f_2(t_i)$. -/
theorem twoSolDiscrepancy_eq_vecL2NormSq {ι : Type*} [Fintype ι] (f₁ f₂ : ℝ → ℝ) (t : ι → ℝ) :
    twoSolDiscrepancy f₁ f₂ t = Matrix.vecL2NormSq (fun i ↦ f₁ (t i) - f₂ (t i)) := by
  rw [twoSolDiscrepancy_def, Matrix.vecL2NormSq_def]

/-- Nonnegativity of `twoSolDiscrepancy`. -/
theorem twoSolDiscrepancy_nonneg {ι : Type*} [Fintype ι] (f₁ f₂ : ℝ → ℝ) (t : ι → ℝ) :
    0 ≤ twoSolDiscrepancy f₁ f₂ t := by
  rw [twoSolDiscrepancy_eq_vecL2NormSq]; exact Matrix.vecL2NormSq_nonneg _

/-- Symmetry of `twoSolDiscrepancy` in the two candidate solutions. -/
theorem twoSolDiscrepancy_comm {ι : Type*} [Fintype ι] (f₁ f₂ : ℝ → ℝ) (t : ι → ℝ) :
    twoSolDiscrepancy f₁ f₂ t = twoSolDiscrepancy f₂ f₁ t := by
  rw [twoSolDiscrepancy_def, twoSolDiscrepancy_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nodal coincidence characterization: `twoSolDiscrepancy f₁ f₂ t = 0` if and only if
$f_1(t_i) = f_2(t_i)$ at every grid point $i \in \iota$. -/
@[simp, grind =]
theorem twoSolDiscrepancy_eq_zero_iff {ι : Type*} [Fintype ι] {f₁ f₂ : ℝ → ℝ} {t : ι → ℝ} :
    twoSolDiscrepancy f₁ f₂ t = 0 ↔ ∀ i : ι, f₁ (t i) = f₂ (t i) := by
  rw [twoSolDiscrepancy_eq_vecL2NormSq, Matrix.vecL2NormSq_eq_zero_iff, funext_iff]
  exact forall_congr' fun _ ↦ sub_eq_zero

/-- Pseudometric triangle inequality for the root-discrepancy
$\sqrt{\mathrm{twoSolDiscrepancy}}$ over any finite grid $t : \iota \to \mathbb{R}$. -/
theorem sqrt_twoSolDiscrepancy_triangle {ι : Type*} [Fintype ι] (f₁ f₂ f₃ : ℝ → ℝ)
    (t : ι → ℝ) :
    Real.sqrt (twoSolDiscrepancy f₁ f₃ t) ≤
      Real.sqrt (twoSolDiscrepancy f₁ f₂ t) + Real.sqrt (twoSolDiscrepancy f₂ f₃ t) := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ f₁ (t i) - f₂ (t i))
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ f₂ (t i) - f₃ (t i))
  have hnorm_eq : ∀ g₁ g₂ : ℝ → ℝ,
      ‖(WithLp.toLp 2 (fun i ↦ g₁ (t i) - g₂ (t i)) : EuclideanSpace ℝ ι)‖ =
        Real.sqrt (twoSolDiscrepancy g₁ g₂ t) := fun g₁ g₂ ↦ by
    rw [EuclideanSpace.norm_eq, twoSolDiscrepancy_def]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hsum : u + v = WithLp.toLp 2 (fun i ↦ f₁ (t i) - f₃ (t i)) := by ext i; simp [u, v]
  calc Real.sqrt (twoSolDiscrepancy f₁ f₃ t)
      = ‖u + v‖ := by rw [hsum, hnorm_eq]
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ = Real.sqrt (twoSolDiscrepancy f₁ f₂ t) + Real.sqrt (twoSolDiscrepancy f₂ f₃ t) := by
          rw [hnorm_eq, hnorm_eq]

end MellinRegularizerAndDiscrepancy

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section ContinuousWitness

/-- Concrete evaluation of `nmrRelaxationOp` and `laplaceRelaxationOp` on $f(t) = t^{-2} e^{-1/t}$
for $s > -1$, confirming integrability and `nmrRelaxationOp f s = (s + 1)⁻¹`. -/
theorem nmrRelaxationOp_inv_sq_mul_exp_neg_div {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s / t) * (t⁻¹ ^ 2 * Real.exp (-1 / t)))
        (Set.Ioi 0) volume ∧
      nmrRelaxationOp (fun t : ℝ ↦ t⁻¹ ^ 2 * Real.exp (-1 / t)) s = (s + 1)⁻¹ ∧
      laplaceRelaxationOp (nmrReciprocalDensity (fun t : ℝ ↦ t⁻¹ ^ 2 * Real.exp (-1 / t))) s =
        (s + 1)⁻¹ := by
  let f : ℝ → ℝ := fun t ↦ t⁻¹ ^ 2 * Real.exp (-1 / t)
  have hneg : -(s + 1) < 0 := by linarith
  have hcongr : ∀ τ ∈ Set.Ioi (0 : ℝ),
      Real.exp (-s * τ) * nmrReciprocalDensity f τ = Real.exp (-(s + 1) * τ) := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := Set.mem_Ioi.mp hτ
    rw [nmrReciprocalDensity_of_pos f hτ_pos]; simp only [f, inv_inv, div_inv_eq_mul]
    rw [show τ⁻¹ ^ 2 * (τ ^ 2 * Real.exp (-1 * τ)) = Real.exp (-1 * τ) by field_simp [hτ_pos.ne'],
      ← Real.exp_add]; congr 1; ring
  have hint_lap := (integrableOn_exp_mul_Ioi hneg 0).congr_fun
    (fun τ hτ ↦ (hcongr τ hτ).symm) measurableSet_Ioi
  have hval_lap : laplaceRelaxationOp (nmrReciprocalDensity f) s = (s + 1)⁻¹ := by
    rw [laplaceRelaxationOp_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  exact ⟨(integrableOn_nmrKernel_iff_integrableOn_laplaceKernel_reciprocal f s).mpr hint_lap,
    (nmrRelaxationOp_eq_laplaceRelaxationOp_reciprocal f s).trans hval_lap, hval_lap⟩

end ContinuousWitness


section DiscreteWitness

/-- Concrete `Fin 2` non-vacuity witness on `K = laplaceQuadMatrix ![1, 2] ![1, 2] ![1, 1]`,
certifying `IsUnit K`, strictly positive and strictly decreasing singular values (`0 < s₂ < s₁`),
exact rank-1 TSVD agreement `tsvdFilterMatrix S 1 = (K.truncatedSVD 1).pinv ≠ 0`, and positive
perturbation amplification. -/
theorem laplaceQuadMatrix_fin_two_svd_witness :
    let K := laplaceQuadMatrix ![1, 2] ![1, 2] ![1, 1]
    let S := K.canonicalThinSVD
    IsUnit K ∧ S.IsOrderedThinSVD K ∧ (∀ i : Fin (min 2 2), 0 < S.s i) ∧ StrictAnti S.s ∧
      tsvdFilterMatrix S 1 = (K.truncatedSVD 1).pinv ∧ tsvdFilterMatrix S 1 ≠ 0 ∧
      0 < vecL2NormSq (tsvdFilterSol S 1 (fun k ↦ S.U k ⟨0, by decide⟩)) := by
  intro K S
  have hdet_lt : K.det < 0 := by
    rw [Matrix.det_fin_two]
    simp only [K, laplaceQuadMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, ← Real.exp_add]
    exact sub_neg.mpr (Real.exp_strictMono (by norm_num))
  have hK_unit : IsUnit K :=
    (Matrix.isUnit_iff_isUnit_det K).mpr (isUnit_iff_ne_zero.mpr hdet_lt.ne)
  have hS : S.IsOrderedThinSVD K := Matrix.isOrderedThinSVD_canonicalThinSVD K
  have hpos : ∀ i : Fin (min 2 2), 0 < S.s i := fun i ↦ by
    refine lt_of_le_of_ne (hS.1.2.2.1 i) fun h0 ↦ ?_
    have hv : K *ᵥ (fun j ↦ S.V j i) = 0 := by rw [hS.1.mulVec_col_V i, ← h0, zero_smul]
    have hdet_u : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK_unit
    have hv0 : (fun j ↦ S.V j i) = 0 := by
      rw [← Matrix.one_mulVec (fun j ↦ S.V j i), ← Matrix.nonsing_inv_mul K hdet_u,
        ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have hdot := hS.1.dotProduct_col_V i i; simp [hv0] at hdot
  have hanti : StrictAnti S.s := by
    let i₀ : Fin (min 2 2) := ⟨0, by decide⟩
    let i₁ : Fin (min 2 2) := ⟨1, by decide⟩
    have hneq : S.s i₁ ≠ S.s i₀ := fun heq ↦ by
      let S₂ : CompactSVD 2 2 2 := S.castRank rfl
      have hall : ∀ k : Fin 2, S₂.s k = S.s i₀ := fun k ↦ by fin_cases k; exacts [rfl, heq]
      rcases CompactSVD.isCompactSVD_iff S₂ K |>.mp (hS.1.castRank rfl) with ⟨hU, hV, _, hK_eq⟩
      have hVV : S₂.V * S₂.Vᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp
          ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr hV)
      have hdiag : Matrix.diagonal (fun k : Fin 2 ↦ S₂.s k * S₂.s k) =
          (S.s i₀ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [hall, sq]
      have hgram : Kᵀ * K = (S.s i₀ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hK_eq, CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.diagonal_transpose]
        calc S₂.V * (Matrix.diagonal S₂.s * S₂.Uᵀ) * (S₂.U * Matrix.diagonal S₂.s * S₂.Vᵀ)
            = S₂.V * Matrix.diagonal S₂.s * (S₂.Uᵀ * S₂.U) * Matrix.diagonal S₂.s * S₂.Vᵀ := by
                simp only [Matrix.mul_assoc]
          _ = (S.s i₀ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
                rw [hU, Matrix.mul_one, Matrix.mul_assoc S₂.V, Matrix.diagonal_mul_diagonal,
                  hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
      have h01_pos : 0 < (Kᵀ * K) 0 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.transpose_apply, K, laplaceQuadMatrix_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
        positivity
      rw [congrFun (congrFun hgram 0) 1] at h01_pos; simp at h01_pos
    have hlt : S.s i₁ < S.s i₀ := lt_of_le_of_ne (hS.2 (show i₀ ≤ i₁ by decide)) hneq
    intro a b hab
    fin_cases a <;> fin_cases b
    exacts [absurd rfl hab.ne, hlt, absurd hab (by decide), absurd rfl hab.ne]
  let i₀ : Fin (min 2 2) := ⟨0, by decide⟩
  have hamp : vecL2NormSq (tsvdFilterSol S 1 (fun k ↦ S.U k i₀)) = (1 / S.s i₀) ^ 2 := by
    simpa only [zero_add, one_smul, tsvdFilterSol_zero_right, sub_zero] using
      vecL2NormSq_tsvdFilterSol_add_smul_col_U hS.1 (i := i₀) (n₀ := 1)
        (by decide) (hpos i₀).ne' 0 1
  have hamp_pos : 0 < vecL2NormSq (tsvdFilterSol S 1 (fun k ↦ S.U k i₀)) :=
    hamp ▸ sq_pos_of_pos (one_div_pos.mpr (hpos i₀))
  refine ⟨hK_unit, hS, hpos, hanti,
    tsvdFilterMatrix_eq_pinv_truncatedSVD_of_strictAnti hS hanti 1 fun i _ ↦ hpos i, fun h0 ↦
      (lt_irrefl (0 : ℝ)) (by
        simpa only [tsvdFilterSol_def, h0, Matrix.zero_mulVec, vecL2NormSq_zero] using hamp_pos),
    hamp_pos⟩

end DiscreteWitness

end Papers.arxiv_2307_05878
