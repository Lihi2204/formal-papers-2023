module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10287.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Truncated Multivariate Normal Exponential Family: Parameter Space and Non-Regularity

Density normalization, parameter-space stratification
$\bigcup_{r=0}^d \Omega_r \subseteq \mathcal{D}$, non-regularity for all $d \ge 1$, exact
characterization $\mathcal{D} = \mathcal{D}_0 \cup \mathcal{D}_1$ for $d = 1$, and an explicit
indefinite counterexample showing $\bigcup_{r=0}^d \mathcal{D}_r \subsetneq \mathcal{D}$ for all
$d \ge 2$ (`arXiv:2303.10287v3`, where $\mathcal{D}_r$ were denoted $\Omega_r$ in `v1`).

## Main declarations

- `Papers.arxiv_2303_10287.integrable_nefDensity`,
  `Papers.arxiv_2303_10287.integral_nefDensity_eq_one`,
  `Papers.arxiv_2303_10287.isProbabilityMeasure_nefMeasure`:
  integrability and normalization of
  $p(\mathbf{t}; \boldsymbol{\theta}, \boldsymbol{\Theta})\,d\mathbf{t}$ on $\mathbb{R}_+^d$ for
  every $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathcal{D}$.
- `Papers.arxiv_2303_10287.laplaceTransform_zero_eq`,
  `Papers.arxiv_2303_10287.omegaZero_subset_naturalParamSpace`,
  `Papers.arxiv_2303_10287.omegaRank_subset_naturalParamSpace`,
  `Papers.arxiv_2303_10287.union_omega_subset_naturalParamSpace`:
  inclusion $\bigcup_{r=0}^d \Omega_r \subseteq \mathcal{D}$.
- `Papers.arxiv_2303_10287.naturalParamSpace_one_eq`,
  `Papers.arxiv_2303_10287.not_isOpen_omegaZero`,
  `Papers.arxiv_2303_10287.not_isOpen_omegaRank`,
  `Papers.arxiv_2303_10287.not_isRegularExpFamily`:
  equality $\mathcal{D} = \Omega_0 \cup \Omega_1$ in dimension $d = 1$ and failure of openness
  (non-regularity) of $\Omega_0$, $\Omega_r$, and $\mathcal{D}$ for all $d \ge 1$.
- `Papers.arxiv_2303_10287.erratumCounterexampleTheta`,
  `Papers.arxiv_2303_10287.erratumCounterexampleMat`,
  `Papers.arxiv_2303_10287.erratum_counterexample_mem_naturalParamSpace`,
  `Papers.arxiv_2303_10287.erratum_counterexample_notMem_strata`,
  `Papers.arxiv_2303_10287.strict_ssubset_naturalParamSpace_of_two_le`:
  explicit indefinite counterexample $(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_0) \in
  \mathcal{D} \setminus \bigcup_{r=0}^d \Omega_r$ for every $d \ge 2$.

## Source correspondence

- `truncated_multivariate_normal_TEST_v6.tex` (`arXiv:2303.10287v3`,
  Section 2 and Section 7.1):
  - `\label{eq_trunc_normal_nef_pdf}`: `integrable_nefDensity`, `integral_nefDensity_eq_one`,
    `isProbabilityMeasure_nefMeasure`.
  - `\label{eq_A_0}`, `\label{eq_A_d}`: `omegaZero_subset_naturalParamSpace`,
    `omegaRank_subset_naturalParamSpace`, `union_omega_subset_naturalParamSpace`.
  - `\label{thm_parameter_space}`: `naturalParamSpace_one_eq`, `not_isOpen_omegaZero`,
    `not_isOpen_omegaRank`, `not_isRegularExpFamily`, and
    `strict_ssubset_naturalParamSpace_of_two_le`.

## Formalization notes

- In `\label{thm_parameter_space}` (`truncated_multivariate_normal_TEST_v6.tex`, lines 387–395 and
  790–820), the source paper states $\mathcal{D} = \bigcup_{r=0}^d \mathcal{D}_r$ by claiming every
  symmetric matrix outside $\bigcup_{r=0}^d \mathcal{S}_r^{d \times d}$ has at least one negative
  eigenvalue and hence diverging Laplace transform, overlooking indefinite symmetric matrices that
  are copositive on $\mathbb{R}_+^d$. For $d \ge 2$, `erratum_counterexample_mem_naturalParamSpace`
  and `erratum_counterexample_notMem_strata` prove that $\boldsymbol{\theta}_0 = (-1,\ldots,-1)'$
  paired with $\boldsymbol{\Theta}_0 = \mathrm{diag}(\bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
  \end{smallmatrix}\bigr), \mathbf{I}_{d-2})$ lies in
  $\mathcal{D} \setminus \bigcup_{r=0}^d \mathcal{D}_r$. See `Papers/arxiv_2303_10287/README.md`
  (`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2303_10287

/-! ### Exponential Family Density Normalization -/

/-- For every $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathcal{D}$, the exponential-family
density $p(\cdot; \boldsymbol{\theta}, \boldsymbol{\Theta})$ is integrable with respect to
`orthantLebesgue d`. -/
theorem integrable_nefDensity {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d}
    (hp : p ∈ naturalParamSpace d) :
    Integrable (nefDensity d p.1 p.2) (orthantLebesgue d) := by
  have hp' := mem_naturalParamSpace_iff.mp hp
  have hmul : Integrable
      (fun t ↦ Real.exp (natLinearForm d p.1 p.2 t) * (laplaceTransform d p.1 p.2)⁻¹)
      (orthantLebesgue d) :=
    hp'.mul_const _
  rw [orthantLebesgue_def] at hmul ⊢
  refine hmul.congr (ae_restrict_of_forall_mem (measurableSet_posOrthant d) fun t ht ↦ ?_)
  rw [nefDensity_of_mem p.1 p.2 ht, Real.exp_sub, div_eq_mul_inv, cgf_def,
    Real.exp_log (laplaceTransform_pos_of_mem hp)]

/-- The natural exponential-family density integrates to $1$ on $\mathbb{R}_+^d$ for every
$(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathcal{D}$ (`eq_trunc_normal_nef_pdf`). -/
theorem integral_nefDensity_eq_one {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d}
    (hp : p ∈ naturalParamSpace d) :
    ∫ t, nefDensity d p.1 p.2 t ∂(orthantLebesgue d) = 1 := by
  have hpos : 0 < laplaceTransform d p.1 p.2 := laplaceTransform_pos_of_mem hp
  have heq : ∫ t, nefDensity d p.1 p.2 t ∂(orthantLebesgue d) =
      ∫ t, Real.exp (natLinearForm d p.1 p.2 t) * (laplaceTransform d p.1 p.2)⁻¹
        ∂(orthantLebesgue d) := by
    rw [orthantLebesgue_def]
    refine setIntegral_congr_fun (measurableSet_posOrthant d) fun t ht ↦ ?_
    rw [nefDensity_of_mem p.1 p.2 ht, Real.exp_sub, div_eq_mul_inv, cgf_def, Real.exp_log hpos]
  rw [heq, integral_mul_const, ← laplaceTransform_def, mul_inv_cancel₀ hpos.ne']

/-- For every $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathcal{D}$, `nefMeasure d p.1 p.2`
is a probability measure on $\mathbb{R}^d$ supported on $\mathbb{R}_+^d$. -/
theorem isProbabilityMeasure_nefMeasure {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × SymMat d}
    (hp : p ∈ naturalParamSpace d) :
    IsProbabilityMeasure (nefMeasure d p.1 p.2) := by
  refine ⟨?_⟩
  rw [nefMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_nefDensity hp) (ae_of_all _ fun t ↦ ?_),
    integral_nefDensity_eq_one hp, ENNReal.ofReal_one]
  by_cases ht : t ∈ posOrthant d
  · rw [nefDensity_of_mem p.1 p.2 ht]; exact Real.exp_nonneg _
  · rw [nefDensity_of_notMem p.1 p.2 ht]; simp

/-! ### Inclusion of Parameter Strata $\bigcup_{r=0}^d \Omega_r \subseteq \mathcal{D}$ -/

/-- Factoring the positive-orthant exponential integrand at $\boldsymbol{\Theta} = \mathbf{0}$
as a coordinate product of one-dimensional indicators on $(0, \infty)$. -/
private lemma indicator_posOrthant_exp_zero_eq_prod {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (x : Fin d → ℝ) :
    ({y : Fin d → ℝ | ∀ i, 0 < y i}).indicator
        (fun y ↦ Real.exp (natLinearForm d θ 0 (WithLp.toLp 2 y))) x =
      ∏ i : Fin d, (Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (θ i * t)) (x i) := by
  by_cases hx : ∀ i : Fin d, 0 < x i
  · have hxmem : x ∈ {y : Fin d → ℝ | ∀ i, 0 < y i} := hx
    rw [indicator_of_mem hxmem, natLinearForm_eq_sum]
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero,
      Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [indicator_of_mem (hx i)]
  · have hxnot : x ∉ {y : Fin d → ℝ | ∀ i, 0 < y i} := hx
    rw [indicator_of_notMem hxnot]
    push Not at hx
    obtain ⟨i₀, hi₀⟩ := hx
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem (not_lt.mpr hi₀) _)

/-- Explicit product evaluation of the Laplace transform on $\Omega_0$:
$L_T(\boldsymbol{\theta}, \mathbf{0}) = \prod_{i=1}^d (-\theta_i)^{-1}$ for
$\boldsymbol{\theta} < \mathbf{0}$. -/
theorem laplaceTransform_zero_eq {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} (hθ : ∀ i, θ i < 0) :
    laplaceTransform d θ 0 = ∏ i : Fin d, (-θ i)⁻¹ := by
  rw [laplaceTransform_def, orthantLebesgue_def,
    ← integral_indicator (measurableSet_posOrthant d)]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  rw [← hmp.symm.integral_comp']
  have hcongr :
      (fun x : Fin d → ℝ ↦
        (posOrthant d).indicator (fun w ↦ Real.exp (natLinearForm d θ 0 w))
          ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.symm x)) =
      fun x : Fin d → ℝ ↦
        ∏ i : Fin d, (Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (θ i * t)) (x i) := by
    ext x
    simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
    by_cases hx : ∀ i, 0 < x i
    · have hw : WithLp.toLp 2 x ∈ posOrthant d := mem_posOrthant_iff.mpr hx
      rw [indicator_of_mem hw, ← indicator_posOrthant_exp_zero_eq_prod θ x, indicator_of_mem hx]
    · have hw : WithLp.toLp 2 x ∉ posOrthant d :=
        fun h ↦ hx (mem_posOrthant_iff.mp h)
      rw [indicator_of_notMem hw, ← indicator_posOrthant_exp_zero_eq_prod θ x,
        indicator_of_notMem hx]
  rw [hcongr, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator measurableSet_Ioi, setIntegral_Ioi_exp_mul (hθ i)]

/-- Every pair $(\boldsymbol{\theta}, \mathbf{0}) \in \Omega_0$ lies in the natural parameter
space $\mathcal{D}$ (`eq_A_0`). -/
theorem omegaZero_subset_naturalParamSpace (d : ℕ) :
    omegaZero d ⊆ naturalParamSpace d := by
  rintro ⟨θ, M⟩ hmem
  rw [mem_omegaZero_iff, symPosSemidefRank_zero_eq, mem_singleton_iff] at hmem
  rcases hmem with ⟨rfl, hθ⟩
  rw [mem_naturalParamSpace_iff, orthantLebesgue_def]
  change IntegrableOn (fun w ↦ Real.exp (natLinearForm d θ 0 w)) (posOrthant d) volume
  rw [← integrable_indicator_iff (measurableSet_posOrthant d)]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  rw [← hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hprod_int : Integrable
      (fun x : Fin d → ℝ ↦
        ∏ i : Fin d, (Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (θ i * t)) (x i))
      volume := by
    rw [volume_pi]
    refine Integrable.fintype_prod fun i ↦ ?_
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_Ioi_exp_mul (hθ i)
  refine hprod_int.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Function.comp_def, MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
  by_cases hx : ∀ i, 0 < x i
  · have hw : WithLp.toLp 2 x ∈ posOrthant d := mem_posOrthant_iff.mpr hx
    rw [indicator_of_mem hw, ← indicator_posOrthant_exp_zero_eq_prod θ x, indicator_of_mem hx]
  · have hw : WithLp.toLp 2 x ∉ posOrthant d :=
      fun h ↦ hx (mem_posOrthant_iff.mp h)
    rw [indicator_of_notMem hw, ← indicator_posOrthant_exp_zero_eq_prod θ x,
      indicator_of_notMem hx]

/-- When $\boldsymbol{\Theta} = \mathbf{0}$, $(\boldsymbol{\theta}, \mathbf{0}) \in \mathcal{D}$
if and only if $\boldsymbol{\theta} < \mathbf{0}$
(`truncated_multivariate_normal_TEST_v6.tex:730`). -/
theorem mem_naturalParamSpace_zero_iff {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)} :
    (θ, (0 : SymMat d)) ∈ naturalParamSpace d ↔ ∀ i, θ i < 0 := by
  refine ⟨fun hp i₀ ↦ ?_, fun hθ ↦ omegaZero_subset_naturalParamSpace d (by
    rw [mem_omegaZero_iff, symPosSemidefRank_zero_eq, mem_singleton_iff]; exact ⟨rfl, hθ⟩)⟩
  by_contra hnonneg
  push Not at hnonneg
  rw [mem_naturalParamSpace_iff, orthantLebesgue_def] at hp
  let box : Fin d → Set ℝ := fun i ↦ if i = i₀ then Ioi (0 : ℝ) else Ioo (1 : ℝ) 2
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi box)
  have hS_sub : S ⊆ posOrthant d := fun w hw ↦ mem_posOrthant_iff.mpr fun i ↦ by
    have hi := mem_univ_pi.mp hw i
    dsimp only [box] at hi
    split_ifs at hi
    · exact hi
    · exact zero_lt_one.trans hi.1
  have hbox_meas : MeasurableSet (Set.univ.pi box) :=
    MeasurableSet.univ_pi fun i ↦ by dsimp only [box]; split_ifs <;> measurability
  have hS_meas : MeasurableSet S := hbox_meas.preimage (MeasurableEquiv.measurable _)
  let K : ℝ := ∑ i ∈ Finset.univ.erase i₀, (2 : ℝ) * |θ i|
  let c : ℝ := Real.exp (-K)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le : ∀ w ∈ S, c ≤ Real.exp (natLinearForm d θ 0 w) := fun w hw ↦ by
    dsimp only [c]; rw [Real.exp_le_exp, natLinearForm_eq_sum]
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : 0 ≤ θ i₀ * w i₀ := by
      have hi0 : 0 < w.ofLp i₀ := by simpa [box] using mem_univ_pi.mp hw i₀
      exact mul_nonneg hnonneg hi0.le
    have hrest : -K ≤ ∑ i ∈ Finset.univ.erase i₀, θ i * w i := by
      dsimp only [K]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hne := Finset.ne_of_mem_erase hi
      have hwi : w.ofLp i ∈ Ioo (1 : ℝ) 2 := by simpa [box, hne] using mem_univ_pi.mp hw i
      have habs : |θ i * w.ofLp i| ≤ 2 * |θ i| := by
        rw [abs_mul, abs_of_pos (zero_lt_one.trans hwi.1)]
        nlinarith [hwi.2, abs_nonneg (θ i)]
      exact (neg_le_neg habs).trans (neg_abs_le _)
    linarith
  have hfin : volume S < ⊤ := by
    have hp_on : IntegrableOn (fun w ↦ Real.exp (natLinearForm d θ 0 w)) (posOrthant d) volume :=
      hp
    have hS_int : IntegrableOn (fun w ↦ Real.exp (natLinearForm d θ 0 w)) S volume :=
      hp_on.mono_set hS_sub
    have hae : ∀ᵐ w ∂(volume.restrict S), ENNReal.ofReal c ≤
        ‖Real.exp (natLinearForm d θ 0 w)‖ₑ := by
      refine ae_restrict_of_forall_mem hS_meas fun w hw ↦ ?_
      rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hc_le w hw)
    have hle : ENNReal.ofReal c * volume S < ⊤ :=
      ((setLIntegral_const (μ := volume) S (ENNReal.ofReal c)).symm.trans_le
        (lintegral_mono_ae hae)).trans_lt hS_int.2
    by_contra htop
    have htop' : volume S = ⊤ := top_unique (not_lt.mp htop)
    rw [htop', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hle
    exact lt_irrefl ⊤ hle
  have hvol_top : volume S = ⊤ := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
    dsimp only [S]
    rw [hmp.measure_preimage hbox_meas.nullMeasurableSet]
    change volume (Set.univ.pi box) = ⊤
    rw [volume_pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ volume (box i)) (Finset.mem_univ i₀)]
    simp only [box, ↓reduceIte, Real.volume_Ioi, ENNReal.top_mul']
    have hne0 : (∏ i ∈ Finset.univ.erase i₀,
        volume (if i = i₀ then Ioi (0 : ℝ) else Ioo (1 : ℝ) 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
        rw [ite_eq_right fun h ↦ False.elim (Finset.ne_of_mem_erase hi h), Real.volume_Ioo]
        norm_num
    simp [hne0]
  rw [hvol_top] at hfin; exact lt_irrefl ⊤ hfin

/-- Every orthogonal matrix $\mathbf{H} \in O(d)$ has $|\det \mathbf{H}| = 1$. -/
private lemma abs_det_of_mem_orthogonalGroup {d : ℕ} (H : Matrix.orthogonalGroup (Fin d) ℝ) :
    |(H : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
  have hH : (H : Matrix (Fin d) (Fin d) ℝ) * Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_mul_star_self H
  have hdet_sq : (H : Matrix (Fin d) (Fin d) ℝ).det * (H : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
    calc (H : Matrix (Fin d) (Fin d) ℝ).det * (H : Matrix (Fin d) (Fin d) ℝ).det
        = (H : Matrix (Fin d) (Fin d) ℝ).det *
            (Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ)).det := by
          rw [Matrix.det_transpose]
      _ = ((H : Matrix (Fin d) (Fin d) ℝ) *
            Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ)).det := by
          rw [← Matrix.det_mul]
      _ = 1 := by rw [hH, Matrix.det_one]
  have habs_sq :
      |(H : Matrix (Fin d) (Fin d) ℝ).det| * |(H : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
    rw [← abs_mul, hdet_sq, abs_one]
  nlinarith [abs_nonneg (H : Matrix (Fin d) (Fin d) ℝ).det]

/-- Left multiplication by an orthogonal matrix preserves Lebesgue measure on `Fin d → ℝ`. -/
private lemma measurePreserving_toLin'_orthogonalGroup {d : ℕ}
    (H : Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (Matrix.toLin' (H : Matrix (Fin d) (Fin d) ℝ)) volume volume where
  measurable := LinearMap.continuous_of_finiteDimensional _ |>.measurable
  map_eq := by
    have habs : |(H : Matrix (Fin d) (Fin d) ℝ).det| = 1 := abs_det_of_mem_orthogonalGroup H
    have hne : (H : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by
      intro h0; rw [h0, abs_zero] at habs; exact zero_ne_one habs
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hne, abs_inv, habs, inv_one,
      ENNReal.ofReal_one, one_smul]

/-- Measurable equivalence splitting `Fin d → ℝ` into `(Fin r → ℝ) × (Fin (d - r) → ℝ)` for
`r ≤ d`. -/
private noncomputable def splitFinEquiv {d r : ℕ} (hr : r ≤ d) :
    (Fin r → ℝ) × (Fin (d - r) → ℝ) ≃ᵐ (Fin d → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin (d - r) ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ)
      ((finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))))

private lemma measurePreserving_splitFinEquiv {d r : ℕ} (hr : r ≤ d) :
    MeasurePreserving (splitFinEquiv hr) volume volume := by
  unfold splitFinEquiv
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) _).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ Fin (d - r) ↦ ℝ))

private lemma splitFinEquiv_apply_castLE {d r : ℕ} (hr : r ≤ d)
    (w1 : Fin r → ℝ) (w2 : Fin (d - r) → ℝ) (k : Fin r) :
    splitFinEquiv hr (w1, w2) (Fin.castLE hr k) = w1 k := by
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    (finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))
  have hidx : Fin.castLE hr k = e (Sum.inl k) := Fin.ext rfl
  rw [hidx]
  dsimp only [splitFinEquiv]
  rw [MeasurableEquiv.trans_apply]
  erw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private lemma splitFinEquiv_apply_inr {d r : ℕ} (hr : r ≤ d)
    (w1 : Fin r → ℝ) (w2 : Fin (d - r) → ℝ) (l : Fin (d - r)) :
    splitFinEquiv hr (w1, w2)
      ((finSumFinEquiv (m := r) (n := d - r) (Sum.inr l)).cast (Nat.add_sub_of_le hr)) = w2 l := by
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    (finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))
  change splitFinEquiv hr (w1, w2) (e (Sum.inr l)) = w2 l
  dsimp only [splitFinEquiv]
  rw [MeasurableEquiv.trans_apply]
  erw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- Block-column action $\mathbf{H}\mathbf{u} = \mathbf{H}_1\mathbf{w}_1 +
\mathbf{H}_2\mathbf{w}_2$ under `splitFinEquiv`. -/
private lemma mulVec_orthogonal_splitFinEquiv {d r : ℕ} (hr : r ≤ d)
    (H : Matrix.orthogonalGroup (Fin d) ℝ) (w1 : Fin r → ℝ) (w2 : Fin (d - r) → ℝ) :
    Matrix.mulVec (H : Matrix (Fin d) (Fin d) ℝ) (splitFinEquiv hr (w1, w2)) =
      Matrix.mulVec (orthBlockLeft hr H) w1 + Matrix.mulVec (orthBlockRight hr H) w2 := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    (finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : e (Sum.inl k) = Fin.castLE hr k := Fin.ext rfl
    rw [hidx, splitFinEquiv_apply_castLE, orthBlockLeft_apply]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hidx : e (Sum.inr l) =
        (finSumFinEquiv (m := r) (n := d - r) (Sum.inr l)).cast (Nat.add_sub_of_le hr) := rfl
    rw [hidx, splitFinEquiv_apply_inr, orthBlockRight_apply]

/-- Orthogonal change of variables and completing the square in the rank-$r$ block (`eq_A_r`). -/
private lemma natLinearForm_orthogonal_splitFinEquiv {d r : ℕ} (hr : r ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) (H : Matrix.orthogonalGroup (Fin d) ℝ)
    (lam : Fin r → ℝ) (hlam : ∀ k, 0 < lam k)
    (hdiag :
      Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ) * (M : Matrix (Fin d) (Fin d) ℝ) *
        (H : Matrix (Fin d) (Fin d) ℝ) =
        Matrix.diagonal (fun idx : Fin d ↦
          Sum.elim lam 0 ((finSumFinEquiv (m := r) (n := d - r)).symm
            (idx.cast (Nat.add_sub_of_le hr).symm))))
    (w1 : Fin r → ℝ) (w2 : Fin (d - r) → ℝ) :
    natLinearForm d θ M
        (WithLp.toLp 2 (Matrix.mulVec (H : Matrix (Fin d) (Fin d) ℝ)
          (splitFinEquiv hr (w1, w2)))) =
      (∑ k : Fin r,
        ((Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k ^ 2 / (4 * lam k) -
          lam k * (w1 k -
            (Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k /
              (2 * lam k)) ^ 2)) +
      θ.ofLp ⬝ᵥ Matrix.mulVec (orthBlockRight hr H) w2 := by
  set u := splitFinEquiv hr (w1, w2)
  set Hmat := (H : Matrix (Fin d) (Fin d) ℝ)
  set Mmat := (M : Matrix (Fin d) (Fin d) ℝ)
  have hlin : ⟪θ, WithLp.toLp 2 (Matrix.mulVec Hmat u)⟫ =
      (∑ k : Fin r, (Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k * w1 k) +
        θ.ofLp ⬝ᵥ Matrix.mulVec (orthBlockRight hr H) w2 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hdot : (∑ i : Fin d, (Hmat.mulVec u) i * θ.ofLp i) = θ.ofLp ⬝ᵥ Hmat.mulVec u := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hdot, mulVec_orthogonal_splitFinEquiv hr H w1 w2, dotProduct_add]
    congr 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  have hquad : ⟪WithLp.toLp 2 (Matrix.mulVec Hmat u),
      Mmat.toEuclideanLin (WithLp.toLp 2 (Matrix.mulVec Hmat u))⟫ =
      ∑ k : Fin r, lam k * (w1 k) ^ 2 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]
    have hquad_mat :
        (∑ i : Fin d, (Mmat.mulVec (Hmat.mulVec u)) i * (Hmat.mulVec u) i) =
          u ⬝ᵥ (Hmat.transpose * Mmat * Hmat).mulVec u := by
      calc (∑ i : Fin d, (Mmat.mulVec (Hmat.mulVec u)) i * (Hmat.mulVec u) i)
          = (Hmat.mulVec u) ⬝ᵥ (Mmat.mulVec (Hmat.mulVec u)) := by
            simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ = (Matrix.vecMul (Hmat.mulVec u) Mmat) ⬝ᵥ Hmat.mulVec u :=
            Matrix.dotProduct_mulVec _ _ _
        _ = (Matrix.vecMul (Matrix.vecMul u Hmat.transpose) Mmat) ⬝ᵥ Hmat.mulVec u := by
            rw [Matrix.vecMul_transpose]
        _ = (Matrix.vecMul u (Hmat.transpose * Mmat)) ⬝ᵥ Hmat.mulVec u := by
            rw [Matrix.vecMul_vecMul]
        _ = u ⬝ᵥ (Hmat.transpose * Mmat).mulVec (Hmat.mulVec u) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = u ⬝ᵥ (Hmat.transpose * Mmat * Hmat).mulVec u := by
            rw [Matrix.mulVec_mulVec]
    rw [hquad_mat, hdiag]
    let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
      (finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))
    simp only [dotProduct, Matrix.mulVec_diagonal]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hright : (∑ l : Fin (d - r),
        u (e (Sum.inr l)) *
          (Sum.elim lam 0 ((finSumFinEquiv (m := r) (n := d - r)).symm
            ((e (Sum.inr l)).cast (Nat.add_sub_of_le hr).symm)) * u (e (Sum.inr l)))) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have he : ((e (Sum.inr l)).cast (Nat.add_sub_of_le hr).symm) =
          finSumFinEquiv (m := r) (n := d - r) (Sum.inr l) := Fin.ext rfl
      rw [he, Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply]
      ring
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he1 : e (Sum.inl k) = Fin.castLE hr k := Fin.ext rfl
    have he2 : ((e (Sum.inl k)).cast (Nat.add_sub_of_le hr).symm) =
        finSumFinEquiv (m := r) (n := d - r) (Sum.inl k) := Fin.ext rfl
    dsimp only [u]
    rw [he2, Equiv.symm_apply_apply, Sum.elim_inl, he1, splitFinEquiv_apply_castLE]
    ring
  rw [natLinearForm_def, hlin, hquad, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlk : lam k ≠ 0 := (hlam k).ne'
  field_simp [hlk]
  ring

/-- Every pair $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \Omega_r$ ($1 \le r \le d - 1$)
lies in the natural parameter space $\mathcal{D}$ (`eq_A_r`). -/
theorem omegaRank_subset_naturalParamSpace (d r : ℕ) :
    omegaRank d r ⊆ naturalParamSpace d := by
  rintro ⟨θ, M⟩ hmem
  rw [mem_omegaRank_iff] at hmem
  rcases hmem with ⟨_, _, _, hr, H, lam, hlam, hdiag, hslice⟩
  rw [rankSliceIntegrable_iff] at hslice
  rcases hslice with ⟨hinner_int, houter_int⟩
  set H1 := orthBlockLeft hr H
  set H2 := orthBlockRight hr H
  set μ1 := Matrix.mulVec (Matrix.transpose H1) θ.ofLp
  let innerFn : (Fin r → ℝ) → (Fin (d - r) → ℝ) → ℝ := fun w1 w2 ↦
    ({v : Fin (d - r) → ℝ | ∀ i : Fin d,
        0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i}).indicator
      (fun v ↦ Real.exp (θ.ofLp ⬝ᵥ Matrix.mulVec H2 v)) w2
  let gaussWeight : (Fin r → ℝ) → ℝ := fun w1 ↦
    ∏ k : Fin r, Real.exp (-(lam k) * (w1 k - μ1 k / (2 * lam k)) ^ 2)
  let c : ℝ := Real.exp (∑ k : Fin r, μ1 k ^ 2 / (4 * lam k))
  let S : Set ((Fin r → ℝ) × (Fin (d - r) → ℝ)) :=
    {p | ∀ i : Fin d, 0 < (Matrix.mulVec H1 p.1 + Matrix.mulVec H2 p.2) i}
  have hlin1 : Continuous (Matrix.mulVec H1) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.toLin' H1)
  have hlin2 : Continuous (Matrix.mulVec H2) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.toLin' H2)
  have hS_open : IsOpen S := by
    have hS_eq : S = ⋂ i : Fin d,
        {p : (Fin r → ℝ) × (Fin (d - r) → ℝ) |
          0 < (Matrix.mulVec H1 p.1 + Matrix.mulVec H2 p.2) i} := by ext p; simp [S]
    rw [hS_eq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    exact ((continuous_apply i).comp (hlin1.comp continuous_fst)).add
      ((continuous_apply i).comp (hlin2.comp continuous_snd))
  have hF_meas : Measurable (fun p : (Fin r → ℝ) × (Fin (d - r) → ℝ) ↦
      gaussWeight p.1 * innerFn p.1 p.2) := by
    have hgw_cont : Continuous gaussWeight := by
      have hterm : ∀ k : Fin r, Continuous (fun w1 : Fin r → ℝ ↦
          Real.exp (-(lam k) * (w1 k - μ1 k / (2 * lam k)) ^ 2)) := fun k ↦
        Real.continuous_exp.comp
          (continuous_const.mul (((continuous_apply k).sub continuous_const).pow 2))
      dsimp only [gaussWeight]
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert k s hks ih =>
          convert (hterm k).mul ih using 1
          ext w1
          simp [Finset.prod_insert hks]
    have hbase_cont : Continuous (fun p : (Fin r → ℝ) × (Fin (d - r) → ℝ) ↦
        Real.exp (θ.ofLp ⬝ᵥ Matrix.mulVec H2 p.2)) := by
      refine Real.continuous_exp.comp ?_
      have hterm : ∀ i : Fin d, Continuous (fun p : (Fin r → ℝ) × (Fin (d - r) → ℝ) ↦
          θ.ofLp i * (Matrix.mulVec H2 p.2) i) := fun i ↦
        continuous_const.mul ((continuous_apply i).comp (hlin2.comp continuous_snd))
      simp only [dotProduct]
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i s his ih =>
          convert (hterm i).add ih using 1
          ext p
          simp [Finset.sum_insert his]
    have hpair_eq : (fun p : (Fin r → ℝ) × (Fin (d - r) → ℝ) ↦ innerFn p.1 p.2) =
        S.indicator (fun q ↦ Real.exp (θ.ofLp ⬝ᵥ Matrix.mulVec H2 q.2)) := by
      ext ⟨w1, w2⟩
      by_cases hp : (w1, w2) ∈ S
      · have hw2 : w2 ∈ {v | ∀ i, 0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i} := hp
        simp only [innerFn, indicator_of_mem hp, indicator_of_mem hw2]
      · have hw2 : w2 ∉ {v | ∀ i, 0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i} := hp
        simp only [innerFn, indicator_of_notMem hp, indicator_of_notMem hw2]
    exact (hgw_cont.comp continuous_fst).measurable.mul
      (hpair_eq ▸ hbase_cont.measurable.indicator hS_open.measurableSet)
  have hF_int : Integrable (fun p : (Fin r → ℝ) × (Fin (d - r) → ℝ) ↦
      gaussWeight p.1 * innerFn p.1 p.2) volume := by
    rw [Measure.volume_eq_prod, integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨by filter_upwards [hinner_int] with w1 hw1; exact hw1.const_mul _, ?_⟩
    refine houter_int.congr (ae_of_all _ fun w1 ↦ ?_)
    have hgw_nonneg : 0 ≤ gaussWeight w1 := Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hnorm : ∀ w2, ‖gaussWeight w1 * innerFn w1 w2‖ = gaussWeight w1 * innerFn w1 w2 :=
      fun w2 ↦ Real.norm_of_nonneg (mul_nonneg hgw_nonneg
        (indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) w2))
    simp_rw [hnorm]
    exact (integral_const_mul (gaussWeight w1) (innerFn w1)).symm
  have hcF_int := hF_int.const_mul c
  rw [mem_naturalParamSpace_iff, orthantLebesgue_def]
  change IntegrableOn (fun w ↦ Real.exp (natLinearForm d θ M w)) (posOrthant d) volume
  rw [← integrable_indicator_iff (measurableSet_posOrthant d)]
  have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  have hmp3 := measurePreserving_splitFinEquiv hr
  have h1 : (H : Matrix (Fin d) (Fin d) ℝ).transpose * (H : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self H
  have h2 : (H : Matrix (Fin d) (Fin d) ℝ) * (H : Matrix (Fin d) (Fin d) ℝ).transpose = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self H
  let hH : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) :=
    { toFun := Matrix.toLin' (H : Matrix (Fin d) (Fin d) ℝ)
      invFun := Matrix.toLin' (Matrix.transpose (H : Matrix (Fin d) (Fin d) ℝ))
      left_inv := fun u ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h1]
      right_inv := fun u ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h2]
      continuous_toFun := LinearMap.continuous_of_finiteDimensional _
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  have hmp2 : MeasurePreserving hH.toMeasurableEquiv volume volume :=
    measurePreserving_toLin'_orthogonalGroup H
  rw [← hmp1.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _),
    ← hmp2.integrable_comp_emb hH.toMeasurableEquiv.measurableEmbedding,
    ← hmp3.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine hcF_int.congr (ae_of_all _ fun ⟨w1, w2⟩ ↦ ?_)
  have hcoe : (hH.toMeasurableEquiv : (Fin d → ℝ) → (Fin d → ℝ)) =
      Matrix.toLin' (H : Matrix (Fin d) (Fin d) ℝ) := rfl
  simp only [Function.comp_def, hcoe, MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
    Matrix.toLin'_apply]
  have hmem_iff :
      WithLp.toLp 2 (Matrix.mulVec (H : Matrix (Fin d) (Fin d) ℝ) (splitFinEquiv hr (w1, w2))) ∈
        posOrthant d ↔
      w2 ∈ {v : Fin (d - r) → ℝ | ∀ i : Fin d,
        0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i} := by
    rw [mem_posOrthant_iff, mem_ofPred_eq, mulVec_orthogonal_splitFinEquiv hr H w1 w2]
  by_cases hw : w2 ∈ {v : Fin (d - r) → ℝ | ∀ i : Fin d,
      0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i}
  · have hw' : WithLp.toLp 2
        (Matrix.mulVec (H : Matrix (Fin d) (Fin d) ℝ) (splitFinEquiv hr (w1, w2))) ∈
        posOrthant d := hmem_iff.mpr hw
    rw [indicator_of_mem hw',
      natLinearForm_orthogonal_splitFinEquiv hr θ M H lam hlam hdiag w1 w2]
    simp only [innerFn, indicator_of_mem hw, gaussWeight, c, H1, H2, μ1]
    rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
    have hprod :
        (∏ k : Fin r, Real.exp
          ((Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k ^ 2 / (4 * lam k) -
            lam k * (w1 k -
              (Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k /
                (2 * lam k)) ^ 2)) =
        (∏ k : Fin r, Real.exp
          ((Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k ^ 2 / (4 * lam k))) *
        (∏ k : Fin r, Real.exp
          (-(lam k) * (w1 k -
            (Matrix.mulVec (Matrix.transpose (orthBlockLeft hr H)) θ.ofLp) k /
              (2 * lam k)) ^ 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod]; ring
  · have hw' : WithLp.toLp 2
        (Matrix.mulVec (H : Matrix (Fin d) (Fin d) ℝ) (splitFinEquiv hr (w1, w2))) ∉
        posOrthant d := fun h ↦ hw (hmem_iff.mp h)
    simp only [innerFn, indicator_of_notMem hw', indicator_of_notMem hw, mul_zero]

/-- Every parameter pair in the union $\Omega_0 \cup \bigcup_{r=1}^{d-1} \Omega_r \cup \Omega_d$
belongs to the natural parameter space $\mathcal{D}$ (`thm_parameter_space`). -/
theorem union_omega_subset_naturalParamSpace (d : ℕ) :
    omegaZero d ∪ (⋃ r ∈ Set.Icc 1 (d - 1), omegaRank d r) ∪ omegaFull d ⊆
      naturalParamSpace d := by
  refine union_subset (union_subset (omegaZero_subset_naturalParamSpace d) ?_)
    (omegaFull_subset_naturalParamSpace d)
  exact iUnion₂_subset fun r _ ↦ omegaRank_subset_naturalParamSpace d r

/-! ### Exact Characterization for $d = 1$ and Non-Regularity for $d \ge 1$ -/

/-- Pulling back a measurable set along `MeasurableEquiv.toLp 2` preserves Lebesgue volume. -/
private lemma volume_preimage_toLp {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) :
    volume (MeasurableEquiv.toLp 2 (Fin d → ℝ) ⁻¹' S) = volume S := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  rw [← hmp.symm.measure_preimage hS.nullMeasurableSet]
  rfl

/-- Any measurable set supporting an integrable function bounded below by a positive constant has
finite measure. -/
private lemma measure_lt_top_of_integrableOn_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) {f : α → ℝ} (hf : IntegrableOn f S μ)
    {c : ℝ} (hc : 0 < c) (hle : ∀ w ∈ S, c ≤ f w) :
    μ S < ⊤ := by
  have hae : ∀ᵐ w ∂(μ.restrict S), ENNReal.ofReal c ≤ ‖f w‖ₑ := by
    refine ae_restrict_of_forall_mem hS fun w hw ↦ ?_
    rw [Real.eNorm_eq_ofReal (le_trans hc.le (hle w hw))]
    exact ENNReal.ofReal_le_ofReal (hle w hw)
  have hle_lint : ∫⁻ _ in S, ENNReal.ofReal c ∂μ ≤ ∫⁻ w in S, ‖f w‖ₑ ∂μ :=
    lintegral_mono_ae hae
  rw [setLIntegral_const] at hle_lint
  have hfin : ENNReal.ofReal c * μ S < ⊤ := lt_of_le_of_lt hle_lint hf.2
  by_contra htop
  have htop' : μ S = ⊤ := top_unique (not_lt.mp htop)
  rw [htop', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hfin
  exact lt_irrefl ⊤ hfin

/-- In dimension $d = 1$, the natural parameter space equals $\Omega_0 \cup \Omega_1$
(`thm_parameter_space`). -/
theorem naturalParamSpace_one_eq :
    naturalParamSpace 1 = omegaZero 1 ∪ omegaFull 1 := by
  refine Subset.antisymm ?_
    (union_subset (omegaZero_subset_naturalParamSpace 1) (omegaFull_subset_naturalParamSpace 1))
  rintro ⟨θ, M⟩ hp
  rw [mem_naturalParamSpace_iff] at hp
  set m : ℝ := (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  rcases lt_trichotomy m 0 with hm_neg | hm_zero | hm_pos
  · exfalso
    let R : ℝ := max 1 (|θ 0| / (-m) + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {w | R < w 0}
    have hS_sub : S ⊆ posOrthant 1 := fun w hw ↦
      mem_posOrthant_iff.mpr fun i ↦ Unique.eq_default i ▸ lt_trans hR_pos hw
    have hS_meas : MeasurableSet S :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet
    have h1_le : ∀ w ∈ S, (1 : ℝ) ≤ Real.exp (natLinearForm 1 θ M w) := by
      intro w hw
      rw [Real.one_le_exp_iff, natLinearForm_eq_sum]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hwb : |θ 0| / (-m) < w 0 := by
        linarith [lt_of_le_of_lt (le_max_right (1 : ℝ) (|θ 0| / (-m) + 1)) hw]
      have hmul : |θ 0| < (-m) * w 0 := by linarith [(div_lt_iff₀ (neg_pos.mpr hm_neg)).mp hwb]
      have hlin_pos : 0 < θ 0 + (-m) * w 0 := by linarith [neg_abs_le (θ 0)]
      have hquad : θ 0 * w 0 - m * w 0 * w 0 = w 0 * (θ 0 + (-m) * w 0) := by ring
      rw [hquad]
      exact mul_nonneg (lt_trans hR_pos hw).le hlin_pos.le
    rw [orthantLebesgue_def] at hp
    have hp_on : IntegrableOn (fun w ↦ Real.exp (natLinearForm 1 θ M w))
        (posOrthant 1) volume := hp
    have hfin :=
      measure_lt_top_of_integrableOn_pos hS_meas (hp_on.mono_set hS_sub) zero_lt_one h1_le
    have hmp2 := volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
    have hpre : (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)) ⁻¹' Ioi R =
        MeasurableEquiv.toLp 2 (Fin 1 → ℝ) ⁻¹' S := by ext x; simp [S]
    have hvol_eq : volume (Ioi R) = volume S := by
      rw [← hmp2.measure_preimage measurableSet_Ioi.nullMeasurableSet, hpre,
        volume_preimage_toLp hS_meas]
    rw [Real.volume_Ioi] at hvol_eq
    rw [← hvol_eq] at hfin
    exact lt_irrefl ⊤ hfin
  · left
    have hM0 : M = 0 := by
      ext i j; rw [Unique.eq_default i, Unique.eq_default j]; exact hm_zero
    subst hM0
    rw [mem_omegaZero_iff, symPosSemidefRank_zero_eq, mem_singleton_iff]
    refine ⟨rfl, fun i ↦ ?_⟩
    rw [Unique.eq_default i]
    by_contra hnonneg
    push Not at hnonneg
    have h1_le : ∀ w ∈ posOrthant 1, (1 : ℝ) ≤ Real.exp (natLinearForm 1 θ 0 w) := by
      intro w hw
      rw [mem_posOrthant_iff] at hw
      rw [Real.one_le_exp_iff, natLinearForm_eq_sum]
      simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        sub_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact mul_nonneg hnonneg (hw 0).le
    rw [orthantLebesgue_def] at hp
    have hfin :=
      measure_lt_top_of_integrableOn_pos (measurableSet_posOrthant 1) hp zero_lt_one h1_le
    have hmp2 := volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
    have hpre : (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)) ⁻¹' Ioi (0 : ℝ) =
        MeasurableEquiv.toLp 2 (Fin 1 → ℝ) ⁻¹' posOrthant 1 := by
      ext x
      simp only [mem_preimage, MeasurableEquiv.piUnique_apply, Fin.default_eq_zero, mem_Ioi,
        MeasurableEquiv.coe_toLp, mem_posOrthant_iff, Unique.forall_iff]
    have hvol_eq : volume (Ioi (0 : ℝ)) = volume (posOrthant 1) := by
      rw [← hmp2.measure_preimage measurableSet_Ioi.nullMeasurableSet, hpre,
        volume_preimage_toLp (measurableSet_posOrthant 1)]
    rw [Real.volume_Ioi] at hvol_eq
    rw [← hvol_eq] at hfin
    exact lt_irrefl ⊤ hfin
  · right
    rw [mem_omegaFull_iff, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨M.2, fun x hx ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Unique.eq_default i ▸ h0)
    have hmul : 0 < m * (x 0 * x 0) := mul_pos hm_pos (mul_self_pos.mpr hx0)
    linarith

/-- For every $d \ge 1$, the rank-$0$ stratum $\Omega_0$ is not open (`thm_parameter_space`). -/
theorem not_isOpen_omegaZero (d : ℕ) (hd : 1 ≤ d) : ¬ IsOpen (omegaZero d) := by
  intro hopen
  let θ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let idSym : SymMat d := mkSymMat 1 Matrix.isSymm_one
  let f : ℝ → EuclideanSpace ℝ (Fin d) × SymMat d := fun ε ↦ (θ₀, ε • idSym)
  have hf_cont : Continuous f := continuous_const.prodMk
    (continuous_induced_rng.mpr (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ f ⁻¹' omegaZero d := by
    simp only [mem_preimage, f, zero_smul, mem_omegaZero_iff, symPosSemidefRank_zero_eq,
      mem_singleton_iff, true_and, θ₀]
    intro _; exact neg_one_lt_zero
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hf_cont) 0 h0_mem
  have heps_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hf_eps := hball heps_mem
  simp only [mem_preimage, f, mem_omegaZero_iff, symPosSemidefRank_zero_eq,
    mem_singleton_iff] at hf_eps
  have h00 := congrFun (congrFun (congrArg Subtype.val hf_eps.1) ⟨0, hd⟩) ⟨0, hd⟩
  change ((δ / 2) • ((idSym : SymMat d) : Matrix (Fin d) (Fin d) ℝ)) ⟨0, hd⟩ ⟨0, hd⟩ =
    ((0 : SymMat d) : Matrix (Fin d) (Fin d) ℝ) ⟨0, hd⟩ ⟨0, hd⟩ at h00
  simp [idSym] at h00
  linarith [half_pos hδ_pos]

/-- Explicit rank-$r$ witness in $\Omega_r$ for $1 \le r \le d - 1$. -/
private noncomputable def rankWitnessMat {d r : ℕ} (hr : r ≤ d) : SymMat d :=
  let diagVec : Fin d → ℝ := fun idx ↦
    Sum.elim (fun _ : Fin r ↦ (1 : ℝ)) 0 ((finSumFinEquiv (m := r) (n := d - r)).symm
      (idx.cast (Nat.add_sub_of_le hr).symm))
  mkSymMat (Matrix.diagonal diagVec) (Matrix.isSymm_diagonal diagVec)

private lemma rankWitnessMat_mem_symPosSemidefRank {d r : ℕ} (hr : r ≤ d) :
    rankWitnessMat hr ∈ symPosSemidefRank d r := by
  rw [mem_symPosSemidefRank_iff]
  dsimp only [rankWitnessMat]
  rw [coe_mkSymMat]
  set diagVec : Fin d → ℝ := fun idx ↦
    Sum.elim (fun _ : Fin r ↦ (1 : ℝ)) 0 ((finSumFinEquiv (m := r) (n := d - r)).symm
      (idx.cast (Nat.add_sub_of_le hr).symm))
  have hdiag_val : ∀ idx : Fin d, diagVec idx = if idx.1 < r then 1 else 0 := by
    intro idx
    dsimp only [diagVec]
    split_ifs with hlt
    · have he : ((finSumFinEquiv (m := r) (n := d - r)).symm
          (idx.cast (Nat.add_sub_of_le hr).symm)) = Sum.inl ⟨idx.1, hlt⟩ :=
        (finSumFinEquiv (m := r) (n := d - r)).injective (by
          simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left, Fin.castAdd_mk]
          ext; rfl)
      rw [he, Sum.elim_inl]
    · have he : ((finSumFinEquiv (m := r) (n := d - r)).symm
          (idx.cast (Nat.add_sub_of_le hr).symm)) = Sum.inr ⟨idx.1 - r, by omega⟩ :=
        (finSumFinEquiv (m := r) (n := d - r)).injective (by
          simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.natAdd_mk]
          ext; simp; omega)
      rw [he, Sum.elim_inr, Pi.zero_apply]
  refine ⟨Matrix.PosSemidef.diagonal fun idx ↦ ?_, ?_⟩
  · rw [hdiag_val]; split_ifs <;> norm_num
  · rw [Matrix.rank]
    let φ : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun w1 idx ↦ if h : idx.1 < r then w1 ⟨idx.1, h⟩ else 0
        map_add' := fun u v ↦ by ext idx; dsimp only [Pi.add_apply]; split_ifs <;> simp
        map_smul' := fun c u ↦ by
          ext idx; dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }
    have hφ_inj : Function.Injective φ := by
      intro u v huv; ext k
      simpa [φ, k.2] using congrFun huv (Fin.castLE hr k)
    have hrange : LinearMap.range (Matrix.diagonal diagVec).mulVecLin = LinearMap.range φ := by
      ext y
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨fun k ↦ u (Fin.castLE hr k), ?_⟩
        ext idx
        simp only [Matrix.mulVec_diagonal, hdiag_val, φ, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> simp [Fin.castLE]
      · rintro ⟨w1, rfl⟩
        refine ⟨φ w1, ?_⟩
        ext idx
        simp only [Matrix.mulVec_diagonal, hdiag_val, φ, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> simp
    rw [hrange, LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi, Fintype.card_fin]

private lemma rankWitness_rankSliceIntegrable {d r : ℕ} (hr : r ≤ d) :
    rankSliceIntegrable d r hr (WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))) 1 (fun _ ↦ (1 : ℝ)) := by
  rw [rankSliceIntegrable_iff]
  let θ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let lam : Fin r → ℝ := fun _ ↦ (1 : ℝ)
  set H1 := orthBlockLeft hr (1 : Matrix.orthogonalGroup (Fin d) ℝ)
  set H2 := orthBlockRight hr (1 : Matrix.orthogonalGroup (Fin d) ℝ)
  let e : Fin r ⊕ Fin (d - r) ≃ Fin d :=
    (finSumFinEquiv (m := r) (n := d - r)).trans (finCongr (Nat.add_sub_of_le hr))
  have he_inl : ∀ k : Fin r, Fin.castLE hr k = e (Sum.inl k) := fun _ ↦ Fin.ext rfl
  have he_inr : ∀ l : Fin (d - r),
      (finSumFinEquiv (m := r) (n := d - r) (Sum.inr l)).cast (Nat.add_sub_of_le hr) =
        e (Sum.inr l) := fun _ ↦ rfl
  have hH1_inl : ∀ (w1 : Fin r → ℝ) (k : Fin r), (Matrix.mulVec H1 w1) (e (Sum.inl k)) = w1 k := by
    intro w1 k
    simp only [H1, Matrix.mulVec, dotProduct, orthBlockLeft_apply, OneMemClass.coe_one,
      Matrix.one_apply, he_inl]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp
    · intro k' _ hne
      have hne' : e (Sum.inl k) ≠ e (Sum.inl k') := fun h ↦ hne (Sum.inl.inj (e.injective h.symm))
      simp [hne']
  have hH1_inr : ∀ (w1 : Fin r → ℝ) (l : Fin (d - r)),
      (Matrix.mulVec H1 w1) (e (Sum.inr l)) = 0 := by
    intro w1 l
    simp only [H1, Matrix.mulVec, dotProduct, orthBlockLeft_apply, OneMemClass.coe_one,
      Matrix.one_apply, he_inl]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne' : e (Sum.inr l) ≠ e (Sum.inl k) := fun h ↦ by cases e.injective h
    simp [hne']
  have hH2_inl : ∀ (w2 : Fin (d - r) → ℝ) (k : Fin r),
      (Matrix.mulVec H2 w2) (e (Sum.inl k)) = 0 := by
    intro w2 k
    simp only [H2, Matrix.mulVec, dotProduct, orthBlockRight_apply, OneMemClass.coe_one,
      Matrix.one_apply, he_inr]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne' : e (Sum.inl k) ≠ e (Sum.inr l) := fun h ↦ by cases e.injective h
    simp [hne']
  have hH2_inr : ∀ (w2 : Fin (d - r) → ℝ) (l : Fin (d - r)),
      (Matrix.mulVec H2 w2) (e (Sum.inr l)) = w2 l := by
    intro w2 l
    simp only [H2, Matrix.mulVec, dotProduct, orthBlockRight_apply, OneMemClass.coe_one,
      Matrix.one_apply, he_inr]
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · simp
    · intro l' _ hne
      have hne' : e (Sum.inr l) ≠ e (Sum.inr l') := fun h ↦ hne (Sum.inr.inj (e.injective h.symm))
      simp [hne']
  have hpos_iff : ∀ (w1 : Fin r → ℝ) (w2 : Fin (d - r) → ℝ),
      (∀ i : Fin d, 0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 w2) i) ↔
        (∀ k : Fin r, 0 < w1 k) ∧ (∀ l : Fin (d - r), 0 < w2 l) := by
    intro w1 w2
    refine ⟨fun h ↦ ⟨fun k ↦ by simpa [Pi.add_apply, hH1_inl, hH2_inl] using h (e (Sum.inl k)),
        fun l ↦ by simpa [Pi.add_apply, hH1_inr, hH2_inr] using h (e (Sum.inr l))⟩, ?_⟩
    rintro ⟨h1, h2⟩ i; obtain ⟨x, rfl⟩ := e.surjective i
    cases x with
    | inl k => simpa [Pi.add_apply, hH1_inl, hH2_inl] using h1 k
    | inr l => simpa [Pi.add_apply, hH1_inr, hH2_inr] using h2 l
  have hdot2 : ∀ w2 : Fin (d - r) → ℝ,
      θ₀.ofLp ⬝ᵥ Matrix.mulVec H2 w2 = ∑ l : Fin (d - r), (-1 : ℝ) * w2 l := by
    intro w2; simp only [dotProduct, θ₀]; rw [← e.sum_comp, Fintype.sum_sum_type]
    simp [hH2_inl, hH2_inr]
  let innerFn : (Fin r → ℝ) → (Fin (d - r) → ℝ) → ℝ := fun w1 w2 ↦
    ({v : Fin (d - r) → ℝ | ∀ i : Fin d,
        0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i}).indicator
      (fun v ↦ Real.exp (θ₀.ofLp ⬝ᵥ Matrix.mulVec H2 v)) w2
  have hinner_val : ∀ w1 : Fin r → ℝ,
      Integrable (innerFn w1) volume ∧
        (∫ w2, innerFn w1 w2) = if ∀ k : Fin r, 0 < w1 k then 1 else 0 := by
    intro w1
    by_cases hw1 : ∀ k : Fin r, 0 < w1 k
    · have heq : innerFn w1 = fun w2 : Fin (d - r) → ℝ ↦
          ∏ l : Fin (d - r), (Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp ((-1 : ℝ) * t)) (w2 l) := by
        ext w2
        by_cases hw2 : ∀ l : Fin (d - r), 0 < w2 l
        · have hmem : w2 ∈ {v | ∀ i, 0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i} :=
            (hpos_iff w1 w2).mpr ⟨hw1, hw2⟩
          simp only [innerFn, indicator_of_mem hmem, hdot2, Real.exp_sum]
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          rw [indicator_of_mem (hw2 l)]
        · have hnot : w2 ∉ {v | ∀ i, 0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i} :=
            fun h ↦ hw2 ((hpos_iff w1 w2).mp h).2
          simp only [innerFn, indicator_of_notMem hnot]
          push Not at hw2; obtain ⟨l₀, hl₀⟩ := hw2
          have hl₀' : w2 l₀ ∉ Ioi (0 : ℝ) := not_lt.mpr hl₀
          exact (Finset.prod_eq_zero (Finset.mem_univ l₀) (indicator_of_notMem hl₀' _)).symm
      rw [heq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hw1))]
      refine ⟨?_, ?_⟩
      · rw [volume_pi]; refine Integrable.fintype_prod fun l ↦ ?_
        rw [integrable_indicator_iff measurableSet_Ioi]
        exact integrableOn_Ioi_exp_mul neg_one_lt_zero
      · rw [integral_fintype_prod_volume_eq_prod]; refine Finset.prod_eq_one fun l _ ↦ ?_
        rw [integral_indicator measurableSet_Ioi, setIntegral_Ioi_exp_mul neg_one_lt_zero]; norm_num
    · have heq : innerFn w1 = fun _ ↦ (0 : ℝ) := by
        ext w2
        have hnot : w2 ∉ {v | ∀ i, 0 < (Matrix.mulVec H1 w1 + Matrix.mulVec H2 v) i} :=
          fun h ↦ hw1 ((hpos_iff w1 w2).mp h).1
        simp only [innerFn, indicator_of_notMem hnot]
      rw [heq, ite_eq_right_iff.mpr (fun h ↦ False.elim (hw1 h))]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  refine ⟨ae_of_all _ fun w1 ↦ (hinner_val w1).1, ?_⟩
  let gaussWeight : (Fin r → ℝ) → ℝ := fun w1 ↦
    ∏ k : Fin r,
      Real.exp (-(lam k) *
        (w1 k - (Matrix.mulVec (Matrix.transpose H1) θ₀.ofLp) k / (2 * lam k)) ^ 2)
  have hgw_int : Integrable gaussWeight volume := by
    rw [volume_pi]
    refine Integrable.fintype_prod
      (f := fun k (x : ℝ) ↦ Real.exp (-(lam k) *
        (x - (Matrix.mulVec (Matrix.transpose H1) θ₀.ofLp) k / (2 * lam k)) ^ 2)) fun k ↦ ?_
    have h1d := (integrable_exp_neg_mul_sq (b := lam k) (by simp [lam])).comp_sub_right
      ((Matrix.mulVec (Matrix.transpose H1) θ₀.ofLp) k / (2 * lam k))
    refine h1d.congr (ae_of_all _ fun t ↦ ?_); simp
  let posR : Set (Fin r → ℝ) := {w1 | ∀ k : Fin r, 0 < w1 k}
  have hposR_open : IsOpen posR := by
    have hposR_eq : posR = ⋂ k : Fin r, {w1 : Fin r → ℝ | 0 < w1 k} := by ext w1; simp [posR]
    rw [hposR_eq]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (continuous_apply k)
  refine (hgw_int.indicator hposR_open.measurableSet).congr (ae_of_all _ fun w1 ↦ ?_)
  dsimp only [gaussWeight]; rw [(hinner_val w1).2]
  by_cases hw1 : ∀ k : Fin r, 0 < w1 k
  · have hw1_mem : w1 ∈ posR := hw1
    rw [indicator_of_mem hw1_mem, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hw1)), mul_one]
  · have hw1_not : w1 ∉ posR := hw1
    rw [indicator_of_notMem hw1_not, ite_eq_right_iff.mpr (fun h ↦ False.elim (hw1 h)), mul_zero]

/-- For every $1 \le r \le d - 1$, the rank-$r$ stratum $\Omega_r$ is not open
(`thm_parameter_space`). -/
theorem not_isOpen_omegaRank (d r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ d - 1) :
    ¬ IsOpen (omegaRank d r) := by
  intro hopen
  have hr : r ≤ d := by omega
  have hr_ne_d : r ≠ d := by omega
  let θ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let M₀ : SymMat d := rankWitnessMat hr
  have h0_mem_omega : (θ₀, M₀) ∈ omegaRank d r := by
    rw [mem_omegaRank_iff]
    refine ⟨hr1, hr2, rankWitnessMat_mem_symPosSemidefRank hr, hr, 1, fun _ ↦ (1 : ℝ),
      fun _ ↦ zero_lt_one, ?_, rankWitness_rankSliceIntegrable hr⟩
    simp [M₀, rankWitnessMat]
  let idSym : SymMat d := mkSymMat 1 Matrix.isSymm_one
  let f : ℝ → EuclideanSpace ℝ (Fin d) × SymMat d := fun ε ↦ (θ₀, M₀ + ε • idSym)
  have hf_cont : Continuous f := continuous_const.prodMk
    (continuous_const.add (continuous_induced_rng.mpr (continuous_id.smul continuous_const)))
  have h0_mem : (0 : ℝ) ∈ f ⁻¹' omegaRank d r := by simpa [f] using h0_mem_omega
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hf_cont) 0 h0_mem
  have heps_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hf_eps := hball heps_mem
  simp only [mem_preimage, f, mem_omegaRank_iff, mem_symPosSemidefRank_iff] at hf_eps
  have hM0_psd : (M₀ : Matrix (Fin d) (Fin d) ℝ).PosSemidef :=
    (mem_symPosSemidefRank_iff.mp (rankWitnessMat_mem_symPosSemidefRank hr)).1
  have hpd : ((M₀ + (δ / 2) • idSym : SymMat d) : Matrix (Fin d) (Fin d) ℝ).PosDef := by
    have hsmul : ((δ / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (half_pos hδ_pos)
    simpa [idSym] using hsmul.posSemidef_add hM0_psd
  have hrank_d : ((M₀ + (δ / 2) • idSym : SymMat d) : Matrix (Fin d) (Fin d) ℝ).rank = d :=
    (mem_symPosSemidefRank_iff.mp (mem_symPosSemidefRank_full_iff.mpr hpd)).2
  rcases hf_eps with ⟨_, _, ⟨_, hrank_r⟩, _⟩
  exact hr_ne_d (hrank_r.symm.trans hrank_d)

/-- For every dimension $d \ge 1$, the natural parameter space $\mathcal{D}$ is not open, so the
truncated multivariate normal exponential family is not regular (`thm_parameter_space`). -/
theorem not_isRegularExpFamily (d : ℕ) (hd : 1 ≤ d) : ¬ IsRegularExpFamily d := by
  rw [isRegularExpFamily_iff]
  intro hopen
  let θ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let idSym : SymMat d := mkSymMat 1 Matrix.isSymm_one
  let f : ℝ → EuclideanSpace ℝ (Fin d) × SymMat d := fun ε ↦ (θ₀, (-ε) • idSym)
  have hf_cont : Continuous f := continuous_const.prodMk
    (continuous_induced_rng.mpr (continuous_id.neg.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ f ⁻¹' naturalParamSpace d := by
    simp only [mem_preimage, f, neg_zero, zero_smul]
    refine omegaZero_subset_naturalParamSpace d ?_
    rw [mem_omegaZero_iff, symPosSemidefRank_zero_eq, mem_singleton_iff]
    exact ⟨rfl, fun _ ↦ neg_one_lt_zero⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hf_cont) 0 h0_mem
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have heps_mem : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact half_lt_self hδ_pos
  have hf_eps := hball heps_mem
  simp only [mem_preimage, f, mem_naturalParamSpace_iff] at hf_eps
  let i₀ : Fin d := ⟨0, hd⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {w | (2 / ε + 1 < w i₀) ∧ ∀ i : Fin d, i ≠ i₀ → 1 < w i ∧ w i < 2}
  have hS_sub : S ⊆ posOrthant d := by
    intro w hw; rw [mem_posOrthant_iff]; intro i
    by_cases hi : i = i₀
    · subst hi; exact lt_trans (by positivity) hw.1
    · exact lt_trans zero_lt_one (hw.2 i hi).1
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = {w : EuclideanSpace ℝ (Fin d) | 2 / ε + 1 < w i₀} ∩
        ⋂ (i : Fin d) (_ : i ≠ i₀),
          ({w : EuclideanSpace ℝ (Fin d) | 1 < w i} ∩
            {w : EuclideanSpace ℝ (Fin d) | w i < 2}) := by ext w; simp [S]
    rw [hS_eq]
    refine MeasurableSet.inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀)).measurableSet
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.inter
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).measurableSet
        (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const).measurableSet)
  let c : ℝ := Real.exp (-(2 * (d : ℝ)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le : ∀ w ∈ S, c ≤ Real.exp (natLinearForm d θ₀ ((-ε) • idSym) w) := by
    intro w hw; dsimp only [c]; rw [Real.exp_le_exp, natLinearForm_eq_sum]; dsimp only [θ₀]
    change -(2 * (d : ℝ)) ≤
      ∑ i : Fin d, (-1 : ℝ) * w i -
        ∑ i : Fin d, ∑ j : Fin d,
          ((-ε) • ((idSym : SymMat d) : Matrix (Fin d) (Fin d) ℝ)) i j * w i * w j
    simp only [idSym, coe_mkSymMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsum_eq :
        (∑ i : Fin d, (-1 : ℝ) * w i) - ∑ i : Fin d, (-ε) * w i * w i =
          ∑ i : Fin d, (-w i + ε * (w i * w i)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    have hterm : ∀ i : Fin d, (-2 : ℝ) ≤ -w i + ε * (w i * w i) := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hwi : 2 / ε + 1 < w i₀ := hw.1
        have h1 : 2 + ε < ε * w i₀ := by
          have h := (div_lt_iff₀ hε_pos).mp (by linarith : 2 / ε < w i₀ - 1); linarith
        have hquad : -w i₀ + ε * (w i₀ * w i₀) = w i₀ * (ε * w i₀ - 1) := by ring
        rw [hquad]; have hwi_pos : 0 < w i₀ := lt_trans (by positivity) hwi
        have hfac : 1 ≤ ε * w i₀ - 1 := by linarith
        nlinarith
      · have hwi := hw.2 i hi
        have hsq : 0 ≤ ε * (w i * w i) := mul_nonneg hε_pos.le (mul_self_nonneg _)
        linarith [hwi.2]
    calc -(2 * (d : ℝ)) = ∑ _i : Fin d, (-2 : ℝ) := by simp; ring
      _ ≤ ∑ i : Fin d, (-w i + ε * (w i * w i)) := Finset.sum_le_sum fun i _ ↦ hterm i
  rw [orthantLebesgue_def] at hf_eps
  have hf_eps_on : IntegrableOn (fun w ↦ Real.exp (natLinearForm d θ₀ ((-ε) • idSym) w))
      (posOrthant d) volume := hf_eps
  have hfin := measure_lt_top_of_integrableOn_pos hS_meas (hf_eps_on.mono_set hS_sub) hc_pos hc_le
  let box : Fin d → Set ℝ := fun i ↦ if i = i₀ then Ioi (2 / ε + 1) else Ioo 1 2
  have hpre : Set.univ.pi box = MeasurableEquiv.toLp 2 (Fin d → ℝ) ⁻¹' S := by
    ext x
    simp only [Set.mem_pi, mem_univ, forall_true_left, box, mem_preimage, MeasurableEquiv.coe_toLp,
      S, mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨by simpa using hx i₀, fun i hi ↦ by simpa [hi] using hx i⟩, ?_⟩
    rintro ⟨h0, hrest⟩ i
    by_cases hi : i = i₀
    · subst hi; simpa using h0
    · simpa [hi] using hrest i hi
  have hvol_eq : volume (Set.univ.pi box) = volume S := by rw [hpre, volume_preimage_toLp hS_meas]
  rw [volume_pi_pi] at hvol_eq
  have hprod_top : (∏ i : Fin d, volume (box i)) = ⊤ := by
    rw [Finset.prod_eq_single_of_mem i₀ (Finset.mem_univ _)]
    · simp [box, Real.volume_Ioi]
    · intro i _ hi; dsimp only [box]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h))]; simp [Real.volume_Ioo]; norm_num
  rw [hprod_top] at hvol_eq; rw [← hvol_eq] at hfin; exact lt_irrefl ⊤ hfin

/-! ### Compiled Source Erratum Counterexample for $d \ge 2$ -/

/-- Counterexample location/linear parameter $\boldsymbol{\theta}_0 = (-1, \ldots, -1)' \in
\mathbb{R}^d$ showing $\bigcup_{r=0}^d \Omega_r \subsetneq \mathcal{D}$ for $d \ge 2$
(`thm_parameter_space`). -/
noncomputable def erratumCounterexampleTheta (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))

@[simp]
theorem erratumCounterexampleTheta_apply {d : ℕ} (i : Fin d) :
    erratumCounterexampleTheta d i = -1 := by
  rw [erratumCounterexampleTheta]

/-- Counterexample indefinite symmetric matrix
$\boldsymbol{\Theta}_0 = \mathrm{diag}(\bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr), \mathbf{I}_{d-2}) \in \mathcal{S}^{d \times d}$ for $d \ge 2$
(`thm_parameter_space`). -/
def erratumCounterexampleMat (d : ℕ) : SymMat d :=
  mkSymMat (Matrix.of fun i j : Fin d ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then (1 : ℝ)
    else if 2 ≤ i.1 ∧ i = j then 1
    else 0) (by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h01 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
    · have h10 : (j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0) := by tauto
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h01)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h h10))]
    · have h10 : ¬ ((j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0)) := by tauto
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h01 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h10 h))]
      by_cases hij : 2 ≤ i.1 ∧ i = j
      · rcases hij with ⟨hi2, rfl⟩; simp [hi2]
      · have hji : ¬ (2 ≤ j.1 ∧ j = i) := fun h ↦ hij ⟨h.2 ▸ h.1, h.2.symm⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h))])

@[simp]
theorem erratumCounterexampleMat_apply {d : ℕ} (i j : Fin d) :
    (erratumCounterexampleMat d : Matrix (Fin d) (Fin d) ℝ) i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 1
      else if 2 ≤ i.1 ∧ i = j then 1
      else 0 := by
  dsimp only [erratumCounterexampleMat]; erw [coe_mkSymMat]; rfl

/-- For every $d \ge 2$, the indefinite pair
$(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_0)$ belongs to the natural parameter space
$\mathcal{D}$ because $\mathbf{w}'\boldsymbol{\Theta}_0\mathbf{w} = 2 w_1 w_2 +
\sum_{i=3}^d w_i^2 \ge 0$ on $\mathbb{R}_+^d$. -/
theorem erratum_counterexample_mem_naturalParamSpace {d : ℕ} (hd : 2 ≤ d) :
    (erratumCounterexampleTheta d, erratumCounterexampleMat d) ∈ naturalParamSpace d := by
  have h0_mem : (erratumCounterexampleTheta d, (0 : SymMat d)) ∈ naturalParamSpace d := by
    refine omegaZero_subset_naturalParamSpace d ?_
    rw [mem_omegaZero_iff, symPosSemidefRank_zero_eq, mem_singleton_iff]
    exact ⟨rfl, fun _ ↦ by simp⟩
  rw [mem_naturalParamSpace_iff, orthantLebesgue_def] at h0_mem ⊢; dsimp only
  have hcont : Continuous
      (fun w ↦ Real.exp (natLinearForm d (erratumCounterexampleTheta d)
        (erratumCounterexampleMat d) w)) :=
    Real.continuous_exp.comp (continuous_natLinearForm _ _)
  refine h0_mem.mono' (hcont.continuousOn.aestronglyMeasurable (measurableSet_posOrthant d))
    (ae_restrict_of_forall_mem (measurableSet_posOrthant d) fun w hw ↦ ?_)
  rw [mem_posOrthant_iff] at hw
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, natLinearForm_def,
    natLinearForm_def]
  have hzero : ⟪w, ((0 : SymMat d) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w⟫ = 0 := by simp
  rw [hzero, sub_zero, sub_le_self_iff, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, erratumCounterexampleMat_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi0 : i.1 = 0
  · let i₁ : Fin d := ⟨1, hd⟩
    rw [Finset.sum_eq_single_of_mem i₁ (Finset.mem_univ _)]
    · dsimp only [i₁]
      simp only [hi0, and_true, one_ne_zero, and_false, or_false, ite_mul, one_mul, zero_mul,
        ge_iff_le]
      exact mul_nonneg (hw i₁).le (hw i).le
    · intro j _ hne; have hj1 : j.1 ≠ 1 := fun hj ↦ hne (Fin.ext hj); simp [hi0, hj1]
  · by_cases hi1 : i.1 = 1
    · let i₀ : Fin d := ⟨0, by omega⟩
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
      · dsimp only [i₀]
        simp only [hi1, zero_ne_one, and_false, and_true, false_or, ite_mul, one_mul, zero_mul,
          ge_iff_le]
        exact mul_nonneg (hw i₀).le (hw i).le
      · intro j _ hne; have hj0 : j.1 ≠ 0 := fun hj ↦ hne (Fin.ext hj); simp [hi1, hj0]
    · have hi2 : 2 ≤ i.1 := by omega
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp only [hi0, hi1, hi2, and_true, ite_mul, one_mul, zero_mul, ge_iff_le]
        exact mul_self_nonneg _
      · intro j _ hne; simp [hi0, hi1, hne.symm]

/-- For every $d \ge 2$, $\boldsymbol{\Theta}_0$ is indefinite (taking quadratic value $-2 < 0$ on
$(1, -1, 0, \ldots, 0)'$), so $(\boldsymbol{\theta}_0, \boldsymbol{\Theta}_0) \notin
\bigcup_{r=0}^d \Omega_r$. -/
theorem erratum_counterexample_notMem_strata {d : ℕ} (hd : 2 ≤ d) :
    (erratumCounterexampleTheta d, erratumCounterexampleMat d) ∉
      omegaZero d ∪ (⋃ r ∈ Set.Icc 1 (d - 1), omegaRank d r) ∪ omegaFull d := by
  intro hmem
  have hpsd : ((erratumCounterexampleMat d : SymMat d) : Matrix (Fin d) (Fin d) ℝ).PosSemidef := by
    rcases hmem with (h0 | hr) | hd_mem
    · rw [mem_omegaZero_iff, mem_symPosSemidefRank_iff] at h0; exact h0.1.1
    · simp only [mem_iUnion, exists_prop] at hr; rcases hr with ⟨r, _, hrank⟩
      rw [mem_omegaRank_iff, mem_symPosSemidefRank_iff] at hrank; exact hrank.2.2.1.1
    · rw [mem_omegaFull_iff] at hd_mem; exact hd_mem.posSemidef
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, hd⟩
  let v : Fin d → ℝ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, dotProduct, Matrix.mulVec, erratumCounterexampleMat_apply] at hnonneg
  have hsum_v :
      (∑ i : Fin d, v i * ∑ j : Fin d,
        (if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then (1 : ℝ)
         else if 2 ≤ i.1 ∧ i = j then 1 else 0) * v j) = -2 := by
    have hne10 : i₁ ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
    have hrest : (∑ i ∈ (Finset.univ.erase i₀).erase i₁, v i * ∑ j : Fin d,
        (if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then (1 : ℝ)
         else if 2 ≤ i.1 ∧ i = j then 1 else 0) * v j) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hi0 : i.1 ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
      have hi1 : i.1 ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
      simp [v, hi0, hi1]
    have hterm0 : (∑ j : Fin d,
        (if (i₀.1 = 0 ∧ j.1 = 1) ∨ (i₀.1 = 1 ∧ j.1 = 0) then (1 : ℝ)
         else if 2 ≤ i₀.1 ∧ i₀ = j then 1 else 0) * v j) = -1 := by
      rw [Finset.sum_eq_single_of_mem i₁ (Finset.mem_univ _)]
      · simp [i₀, i₁, v]
      · intro j _ hne; have hj1 : j.1 ≠ 1 := fun h ↦ hne (Fin.ext h); simp [i₀, hj1]
    have hterm1 : (∑ j : Fin d,
        (if (i₁.1 = 0 ∧ j.1 = 1) ∨ (i₁.1 = 1 ∧ j.1 = 0) then (1 : ℝ)
         else if 2 ≤ i₁.1 ∧ i₁ = j then 1 else 0) * v j) = 1 := by
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
      · simp [i₀, i₁, v]
      · intro j _ hne; have hj0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h); simp [i₁, hj0]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ i₁⟩),
      hrest, add_zero, hterm0, hterm1]
    simp only [i₀, i₁, v, ↓reduceIte, one_mul]; norm_num
  linarith

/-- For every dimension $d \ge 2$, the union of positive semidefinite strata
$\bigcup_{r=0}^d \Omega_r$ is a strict subset of the natural parameter space $\mathcal{D}$
(`thm_parameter_space`). -/
theorem strict_ssubset_naturalParamSpace_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    omegaZero d ∪ (⋃ r ∈ Set.Icc 1 (d - 1), omegaRank d r) ∪ omegaFull d ⊂
      naturalParamSpace d := by
  refine ⟨union_omega_subset_naturalParamSpace d, fun hsub ↦ ?_⟩
  exact erratum_counterexample_notMem_strata hd
    (hsub (erratum_counterexample_mem_naturalParamSpace hd))

end Papers.arxiv_2303_10287
