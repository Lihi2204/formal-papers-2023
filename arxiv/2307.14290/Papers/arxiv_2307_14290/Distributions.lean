module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v2), https://arxiv.org/abs/2307.14290v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14290.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import PaperLib.Probability.Distributions.RayleighFading.Erlang
public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Notable Distributions for the CIGF (Table 2)

Formalizes Table 2 (`\label{tableCIGF}`, `paper_arXiv.tex`,
lines 705–732) of Capaldo–Di Crescenzo–Meoli (`arXiv:2307.14290v2`) under standard Lean axioms,
reusing canonical `Mathlib`, `TauCeti`, and `PaperLib` distributions:
- $\mathrm{Bernoulli}(p)$: `ProbabilityTheory.bernoulliMeasure 1 0 p`
- $\mathrm{Unif}(l, r)$: `TauCeti.Probability.uniformMeasure l r`
- $\mathrm{Power}(\theta)$: `ProbabilityTheory.betaMeasure θ 1`
  (`ProbabilityTheory.isProbabilityMeasureBeta hθ one_pos`)
- $\mathrm{Exp}(\lambda)$: `ProbabilityTheory.expMeasure r` (coinciding with
  `ProbabilityTheory.erlangMeasure 1 r` by `ProbabilityTheory.erlangMeasure_one`)
- $\mathrm{Laplace}(0, \lambda)$: `TauCeti.Probability.laplaceMeasure 0 r`
  (`TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hr 0`)

Examples 2.1 and 3.1 ($\mathrm{Erlang}(2, \lambda)$) are formalized in
`Papers/arxiv_2307_14290/ErlangExamples.lean`.

## Main declarations

- **Table 2, Row 1 ($\mathrm{Bernoulli}(p)$)**: `cdf_bernoulliMeasure_one_zero`,
  `survivalFun_bernoulliMeasure_one_zero`, `supportInterval_bernoulliMeasure_one_zero`,
  `cigfDomain_bernoulliMeasure_one_zero`, `oddsCigfDomain_bernoulliMeasure_one_zero`,
  `cigf_bernoulliMeasure_one_zero`, `hasDerivAt_incompleteBeta_cigf_bernoulli`,
  `incompleteBeta_bernoulli_eq_real_incompleteBeta`,
  `hasDerivAt_real_incompleteBeta_cigf_bernoulli`,
  `cigf_bernoulliMeasure_one_zero_eq_deriv_incompleteBeta`,
  `cigf_bernoulliMeasure_one_zero_eq_deriv_real_incompleteBeta`.
- **Table 2, Row 2 ($\mathrm{Unif}(l, r)$)**: `supportInterval_uniformMeasure`,
  `cigfDomain_uniformMeasure`, `oddsCigfDomain_uniformMeasure`, `cigf_uniformMeasure`.
- **Table 2, Row 3 ($\mathrm{Power}(\theta)$ as `ProbabilityTheory.betaMeasure θ 1`)**:
  `cdf_powerMeasure`, `survivalFun_powerMeasure`, `supportInterval_powerMeasure`,
  `cigfDomain_powerMeasure`, `mem_cigfDomain_powerMeasure_iff`,
  `oddsCigfDomain_powerMeasure`, `cigf_powerMeasure`, `cigf_neg_self_powerMeasure`.
- **Table 2, Row 4 ($\mathrm{Exp}(\lambda)$ / `ProbabilityTheory.erlangMeasure 1 r`)**:
  `supportInterval_expMeasure`, `cigfDomain_expMeasure`, `oddsCigfDomain_expMeasure`,
  `cigf_expMeasure`, `expMeasure_eq_erlangMeasure_one`, `cigf_erlangMeasure_one`.
- **Table 2, Row 5 ($\mathrm{Laplace}(0, \lambda)$ as
  `TauCeti.Probability.laplaceMeasure 0 r`)**:
  `cdf_laplaceMeasure`, `survivalFun_laplaceMeasure`, `supportInterval_laplaceMeasure`,
  `cigfDomain_laplaceMeasure`, `mem_cigfDomain_laplaceMeasure_iff`,
  `oddsCigfDomain_laplaceMeasure`, `cigf_laplaceMeasure`.

## Source correspondence

Formalizes `paper_arXiv.tex` (`arXiv:2307.14290v2`):
- Table 2: Rows 1–5 for Bernoulli, Uniform, Power, Exponential, and Laplace.

## Source notes

- **Table 2, Row 1 ($\mathrm{Bernoulli}(p)$, `paper_arXiv.tex:716`)**: Differentiates
  $B(p; \beta + 1, \alpha + 1)$, which converges as an improper Beta integral (`incompleteBeta`)
  for all $\alpha \in \mathbb{R}$ and $\beta > -1$ (`hasDerivAt_incompleteBeta_cigf_bernoulli`),
  whereas at $\alpha > -1, \beta > -1$ ($0 < \alpha + 1, 0 < \beta + 1$) it equals
  `Real.incompleteBeta (β + 1) (α + 1) p` (`incompleteBeta_bernoulli_eq_real_incompleteBeta`,
  `hasDerivAt_real_incompleteBeta_cigf_bernoulli`).

Two domain/constant formulas in Table 2 are repaired here and witnessed by counterexamples
in `Papers/arxiv_2307_14290/ErrataCounterexamples.lean` (see `Papers/arxiv_2307_14290/README.md`):
- **Table 2, Row 3 ($\mathrm{Power}(\theta)$)**: $D_{X,\theta} = (-1, 1/\theta)$ (the source prints
  $(-1/\theta, 1/\theta)$).
- **Table 2, Row 5 ($\mathrm{Laplace}(0, \lambda)$)**:
  $G_X(\alpha, \beta) = \lambda [B(1/2; \alpha, \beta + 1) + B(1/2; \beta, \alpha + 1)]$ (the
  source prints $\frac{\lambda}{2} [B(1/2; \alpha, \beta + 1) + B(1/2; \alpha + 1, \beta)]$).
-/

public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2307_14290

/-! ### Table 2, Row 1: Bernoulli distribution -/

section BernoulliDistribution

/-- Cumulative distribution function of $\mathrm{Bernoulli}(p)$ supported on $\{0, 1\}$. -/
theorem cdf_bernoulliMeasure_one_zero (p : I) (x : ℝ) :
    cdf (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) x =
      if x < 0 then 0 else if x < 1 then 1 - (p : ℝ) else 1 := by
  rw [cdf_eq_real]
  split_ifs with hx0 hx1
  · exact bernoulliMeasure_real_apply_of_notMem_of_notMem p measurableSet_Iic
      (by simp; linarith) (by simp; linarith)
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem p measurableSet_Iic
      (by simp; linarith) (by simp; linarith)
  · exact bernoulliMeasure_real_apply_of_mem_of_mem p measurableSet_Iic
      (by simp; linarith) (by simp; linarith)

/-- Survival function of $\mathrm{Bernoulli}(p)$ supported on $\{0, 1\}$. -/
theorem survivalFun_bernoulliMeasure_one_zero (p : I) (x : ℝ) :
    survivalFun (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) x =
      if x < 0 then 1 else if x < 1 then (p : ℝ) else 0 := by
  rw [survivalFun_def, cdf_bernoulliMeasure_one_zero]
  split_ifs <;> ring

/-- Active support locus of a nondegenerate $\mathrm{Bernoulli}(p)$ law ($0 < p < 1$) is
$[0, 1)$. -/
theorem supportInterval_bernoulliMeasure_one_zero {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    supportInterval (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) = Set.Ico 0 1 := by
  ext x
  simp only [mem_supportInterval_iff, cdf_bernoulliMeasure_one_zero,
    survivalFun_bernoulliMeasure_one_zero, Set.mem_Ico]
  split_ifs with hx0 hx1
  · simp [not_le.mpr hx0]
  · simp [not_lt.mp hx0, hx1, hp0, hp1]
  · simp [not_lt.mp hx0, hx1]

/-- Table 2, Row 1 ($D_X$): for $0 < p < 1$, the CIGF finiteness domain of
$\mathrm{Bernoulli}(p)$ is all of $\mathbb{R}^2$. -/
theorem cigfDomain_bernoulliMeasure_one_zero {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    cigfDomain (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) = Set.univ := by
  ext ⟨α, β⟩
  simp only [mem_cigfDomain_iff, supportInterval_bernoulliMeasure_one_zero hp0 hp1,
    Set.mem_univ, iff_true]
  refine IntegrableOn.congr_fun
    (integrableOn_const (C := (1 - (p : ℝ)) ^ α * (p : ℝ) ^ β) (hs := measure_Ico_lt_top.ne))
    (fun x hx ↦ ?_) measurableSet_Ico
  rw [cdf_bernoulliMeasure_one_zero, survivalFun_bernoulliMeasure_one_zero,
    ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2,
    ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]

/-- Table 2, Row 1 ($D_{X,\theta}$): for $0 < p < 1$, the odds-function domain of
$\mathrm{Bernoulli}(p)$ is all of $\mathbb{R}$. -/
theorem oddsCigfDomain_bernoulliMeasure_one_zero {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    oddsCigfDomain (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) = Set.univ := by
  ext β
  simp [mem_oddsCigfDomain_iff, cigfDomain_bernoulliMeasure_one_zero hp0 hp1]

/-- Table 2, Row 1 ($G_X(\alpha, \beta)$): for $0 < p < 1$ and $(\alpha, \beta) \in \mathbb{R}^2$,
$G_X(\alpha, \beta) = (1 - p)^\alpha p^\beta$. -/
theorem cigf_bernoulliMeasure_one_zero {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (α β : ℝ) :
    cigf (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) α β = (1 - (p : ℝ)) ^ α * (p : ℝ) ^ β := by
  rw [cigf_def, supportInterval_bernoulliMeasure_one_zero hp0 hp1]
  have hcongr : EqOn
      (fun x ↦ cdf (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) x ^ α *
        survivalFun (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) x ^ β)
      (fun _ ↦ (1 - (p : ℝ)) ^ α * (p : ℝ) ^ β) (Set.Ico 0 1) := fun x hx ↦ by
    dsimp only
    rw [cdf_bernoulliMeasure_one_zero, survivalFun_bernoulliMeasure_one_zero,
      ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2,
      ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_const, Measure.real,
    Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]

/-- Table 2, Row 1 (incomplete Beta derivative identity): for $0 < p < 1$, $\alpha \in \mathbb{R}$,
and $\beta > -1$, $\frac{\mathrm{d}}{\mathrm{d}p} B(p; \beta + 1, \alpha + 1) =
(1 - p)^\alpha p^\beta$. -/
theorem hasDerivAt_incompleteBeta_cigf_bernoulli {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (α : ℝ) {β : ℝ} (hβ : -1 < β) :
    HasDerivAt (fun q ↦ incompleteBeta q (β + 1) (α + 1))
      ((1 - (p : ℝ)) ^ α * (p : ℝ) ^ β) (p : ℝ) := by
  let f : ℝ → ℝ := fun t ↦ t ^ ((β + 1) - 1) * (1 - t) ^ ((α + 1) - 1)
  have hf_int : IntervalIntegrable f volume 0 (p : ℝ) := by
    have hr1 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((β + 1) - 1)) volume 0 (p : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ ((α + 1) - 1)) (Set.uIcc 0 (p : ℝ)) := by
      rw [Set.uIcc_of_le hp0.le]
      refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
      linarith [ht.2]
    exact hr1.mul_continuousOn hc2
  have hf_cont : ContinuousAt f (p : ℝ) := by
    refine ContinuousAt.mul ?_ ?_
    · exact ContinuousAt.rpow_const continuousAt_id (Or.inl hp0.ne')
    · exact ContinuousAt.rpow_const (continuousAt_const.sub continuousAt_id)
        (Or.inl (sub_ne_zero.mpr hp1.ne'))
  have hf_meas : Measurable f :=
    (measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)
  have hd := intervalIntegral.integral_hasDerivAt_right hf_int
    hf_meas.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont
  have heq : (fun q ↦ ∫ t in (0 : ℝ)..q, f t) = fun q ↦ incompleteBeta q (β + 1) (α + 1) :=
    funext fun q ↦ (incompleteBeta_def q (β + 1) (α + 1)).symm
  rw [heq] at hd
  convert hd using 1
  simp only [f, add_sub_cancel_right]
  ring

/-- Bridge between the improper Beta integral `incompleteBeta q (β + 1) (α + 1)` and the canonical
`Real.incompleteBeta (β + 1) (α + 1) q` when `0 ≤ q ≤ 1`, `0 < α + 1`, and `-1 < β`. -/
theorem incompleteBeta_bernoulli_eq_real_incompleteBeta {q α β : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hα : 0 < α + 1) (hβ : -1 < β) :
    incompleteBeta q (β + 1) (α + 1) = Real.incompleteBeta (β + 1) (α + 1) q :=
  incompleteBeta_eq_real_incompleteBeta (by linarith) hα hq0 hq1

/-- Table 2, Row 1 (canonical `Real.incompleteBeta` derivative identity): for $0 < p < 1$,
$0 < \alpha + 1$, and $\beta > -1$,
$\frac{\mathrm{d}}{\mathrm{d}p} \mathrm{B}(\beta + 1, \alpha + 1; p) =
(1 - p)^\alpha p^\beta$. -/
theorem hasDerivAt_real_incompleteBeta_cigf_bernoulli {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α β : ℝ} (hα : 0 < α + 1) (hβ : -1 < β) :
    HasDerivAt (fun q ↦ Real.incompleteBeta (β + 1) (α + 1) q)
      ((1 - (p : ℝ)) ^ α * (p : ℝ) ^ β) (p : ℝ) := by
  refine (hasDerivAt_incompleteBeta_cigf_bernoulli hp0 hp1 α hβ).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hp0 hp1] with q hq
  exact (incompleteBeta_bernoulli_eq_real_incompleteBeta hq.1.le hq.2.le hα hβ).symm

/-- Table 2, Row 1 (`cigf` as derivative of `incompleteBeta`): for $0 < p < 1$,
$\alpha \in \mathbb{R}$, and $\beta > -1$,
$G_X(\alpha, \beta) = \frac{\mathrm{d}}{\mathrm{d}p} B(p; \beta + 1, \alpha + 1)$. -/
theorem cigf_bernoulliMeasure_one_zero_eq_deriv_incompleteBeta {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (α : ℝ) {β : ℝ} (hβ : -1 < β) :
    cigf (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) α β =
      deriv (fun q ↦ incompleteBeta q (β + 1) (α + 1)) (p : ℝ) := by
  rw [cigf_bernoulliMeasure_one_zero hp0 hp1,
    (hasDerivAt_incompleteBeta_cigf_bernoulli hp0 hp1 α hβ).deriv]

/-- Table 2, Row 1 (`cigf` as derivative of `Real.incompleteBeta`): for $0 < p < 1$,
$0 < \alpha + 1$, and $\beta > -1$,
$G_X(\alpha, \beta) = \frac{\mathrm{d}}{\mathrm{d}p} \mathrm{B}(\beta + 1, \alpha + 1; p)$. -/
theorem cigf_bernoulliMeasure_one_zero_eq_deriv_real_incompleteBeta {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α β : ℝ} (hα : 0 < α + 1) (hβ : -1 < β) :
    cigf (bernoulliMeasure (1 : ℝ) (0 : ℝ) p) α β =
      deriv (fun q ↦ Real.incompleteBeta (β + 1) (α + 1) q) (p : ℝ) := by
  rw [cigf_bernoulliMeasure_one_zero hp0 hp1,
    (hasDerivAt_real_incompleteBeta_cigf_bernoulli hp0 hp1 hα hβ).deriv]

end BernoulliDistribution

/-! ### Table 2, Row 2: Uniform distribution -/

section UniformDistribution

/-- Active support locus of $\mathrm{Unif}(l, r)$ for $l < r$ is $(l, r)$. -/
theorem supportInterval_uniformMeasure {l r : ℝ} (hlr : l < r) :
    supportInterval (TauCeti.Probability.uniformMeasure l r) = Set.Ioo l r := by
  ext x
  simp only [mem_supportInterval_iff, survivalFun_def,
    TauCeti.Probability.cdf_uniformMeasure hlr, Set.mem_Ioo]
  split_ifs with hxl hxr
  · simp [hxl]
  · simp [hxr]
  · have hxl' : l < x := not_le.mp hxl
    have hxr' : x < r := not_le.mp hxr
    have hpos1 : 0 < (x - l) / (r - l) := div_pos (sub_pos.mpr hxl') (sub_pos.mpr hlr)
    have hpos2 : 0 < 1 - (x - l) / (r - l) := by
      rw [sub_pos, div_lt_one (sub_pos.mpr hlr)]
      linarith
    simp [hxl', hxr', hpos1, hpos2]

private lemma uniform_change_of_vars_integrable {l r α β : ℝ} (hlr : l < r) :
    IntegrableOn
      (fun x ↦ cdf (TauCeti.Probability.uniformMeasure l r) x ^ α *
        survivalFun (TauCeti.Probability.uniformMeasure l r) x ^ β) (Set.Ioo l r) ↔
      IntegrableOn
        (fun t : ℝ ↦ (r - l) * (t ^ ((α + 1) - 1) * (1 - t) ^ ((β + 1) - 1)))
        (Set.Ioo 0 1) := by
  let φ : ℝ → ℝ := fun t ↦ l + (r - l) * t
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo l r := by
    ext x
    simp only [φ, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro ⟨hxl, hxr⟩
      refine ⟨(x - l) / (r - l), ⟨div_pos (sub_pos.mpr hxl) (sub_pos.mpr hlr), ?_⟩, ?_⟩
      · rw [div_lt_one (sub_pos.mpr hlr)]
        linarith
      · field_simp [(sub_pos.mpr hlr).ne']
        ring
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (r - l) (Set.Ioo 0 1) t :=
    fun t _ ↦ by
      have hd : HasDerivAt φ (r - l) t := by
        simpa [φ] using ((hasDerivAt_id t).const_mul (r - l)).const_add l
      exact hd.hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo (0 : ℝ) 1) := fun t₁ _ t₂ _ h ↦ by
    dsimp [φ] at h
    exact mul_left_cancel₀ (sub_pos.mpr hlr).ne' (add_left_cancel h)
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have hx_mem : φ t ∈ Set.Ioo l r := himg ▸ Set.mem_image_of_mem φ ht
  have hcdf : cdf (TauCeti.Probability.uniformMeasure l r) (φ t) = t := by
    rw [TauCeti.Probability.cdf_uniformMeasure hlr, ite_eq_right (not_le.mpr hx_mem.1),
      ite_eq_right (not_le.mpr hx_mem.2)]
    dsimp [φ]
    field_simp [(sub_pos.mpr hlr).ne']
    ring
  have hsf : survivalFun (TauCeti.Probability.uniformMeasure l r) (φ t) = 1 - t := by
    rw [survivalFun_def, hcdf]
  simp only [smul_eq_mul, abs_of_pos (sub_pos.mpr hlr), hcdf, hsf, add_sub_cancel_right]

/-- Table 2, Row 2 ($D_X$): for $l < r$, the CIGF finiteness domain of $\mathrm{Unif}(l, r)$ is
$\{(\alpha, \beta) \in \mathbb{R}^2 : -1 < \alpha \land -1 < \beta\}$. -/
theorem cigfDomain_uniformMeasure {l r : ℝ} (hlr : l < r) :
    cigfDomain (TauCeti.Probability.uniformMeasure l r) = {p : ℝ × ℝ | -1 < p.1 ∧ -1 < p.2} := by
  ext ⟨α, β⟩
  rw [mem_cigfDomain_iff, supportInterval_uniformMeasure hlr,
    uniform_change_of_vars_integrable hlr, IntegrableOn,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (sub_pos.mpr hlr).ne'),
    ← IntegrableOn, TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Table 2, Row 2 ($D_{X,\theta}$): for $l < r$, the odds-function domain of
$\mathrm{Unif}(l, r)$ is $(-1, 1)$. -/
theorem oddsCigfDomain_uniformMeasure {l r : ℝ} (hlr : l < r) :
    oddsCigfDomain (TauCeti.Probability.uniformMeasure l r) = Set.Ioo (-1) 1 := by
  ext β
  simp only [mem_oddsCigfDomain_iff, cigfDomain_uniformMeasure hlr, Set.mem_ofPred_eq,
    Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Table 2, Row 2 ($G_X(\alpha, \beta)$): for $l < r$, $-1 < \alpha$, and $-1 < \beta$,
$G_X(\alpha, \beta) = (r - l) B(\alpha + 1, \beta + 1)$. -/
theorem cigf_uniformMeasure {l r α β : ℝ} (hlr : l < r) (hα : -1 < α) (hβ : -1 < β) :
    cigf (TauCeti.Probability.uniformMeasure l r) α β =
      (r - l) * ProbabilityTheory.beta (α + 1) (β + 1) := by
  rw [cigf_def, supportInterval_uniformMeasure hlr]
  let φ : ℝ → ℝ := fun t ↦ l + (r - l) * t
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo l r := by
    ext x
    simp only [φ, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro ⟨hxl, hxr⟩
      refine ⟨(x - l) / (r - l), ⟨div_pos (sub_pos.mpr hxl) (sub_pos.mpr hlr), ?_⟩, ?_⟩
      · rw [div_lt_one (sub_pos.mpr hlr)]
        linarith
      · field_simp [(sub_pos.mpr hlr).ne']
        ring
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (r - l) (Set.Ioo 0 1) t :=
    fun t _ ↦ by
      have hd : HasDerivAt φ (r - l) t := by
        simpa [φ] using ((hasDerivAt_id t).const_mul (r - l)).const_add l
      exact hd.hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo (0 : ℝ) 1) := fun t₁ _ t₂ _ h ↦ by
    dsimp [φ] at h
    exact mul_left_cancel₀ (sub_pos.mpr hlr).ne' (add_left_cancel h)
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr : EqOn
      (fun t ↦ |r - l| •
        (cdf (TauCeti.Probability.uniformMeasure l r) (φ t) ^ α *
          survivalFun (TauCeti.Probability.uniformMeasure l r) (φ t) ^ β))
      (fun t ↦ (r - l) * (t ^ ((α + 1) - 1) * (1 - t) ^ ((β + 1) - 1))) (Set.Ioo 0 1) := by
    intro t ht
    have hx_mem : φ t ∈ Set.Ioo l r := himg ▸ Set.mem_image_of_mem φ ht
    have hcdf : cdf (TauCeti.Probability.uniformMeasure l r) (φ t) = t := by
      rw [TauCeti.Probability.cdf_uniformMeasure hlr, ite_eq_right (not_le.mpr hx_mem.1),
        ite_eq_right (not_le.mpr hx_mem.2)]
      dsimp [φ]
      field_simp [(sub_pos.mpr hlr).ne']
      ring
    have hsf : survivalFun (TauCeti.Probability.uniformMeasure l r) (φ t) = 1 - t := by
      rw [survivalFun_def, hcdf]
    simp only [smul_eq_mul, abs_of_pos (sub_pos.mpr hlr), hcdf, hsf, add_sub_cancel_right]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]

end UniformDistribution

/-! ### Table 2, Row 3: Power distribution (`ProbabilityTheory.betaMeasure θ 1`) -/

section PowerDistribution

/-- Cumulative distribution function of $\mathrm{Power}(\theta)$, realized canonically as
`ProbabilityTheory.betaMeasure θ 1` (a probability measure by
`ProbabilityTheory.isProbabilityMeasureBeta hθ one_pos`), for $\theta > 0$. -/
theorem cdf_powerMeasure {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    cdf (ProbabilityTheory.betaMeasure θ 1) x =
      if x ≤ 0 then 0 else if 1 ≤ x then 1 else x ^ θ := by
  split_ifs with hx0 hx1
  · rw [TauCeti.Probability.cdf_betaMeasure_eq hθ one_pos,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hθ.ne' 1 hx0]
  · rw [TauCeti.Probability.cdf_betaMeasure_eq hθ one_pos,
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hθ.le one_pos hx1]
  · exact TauCeti.Probability.cdf_betaMeasure_one_right hθ
      ⟨(not_le.mp hx0).le, (not_le.mp hx1).le⟩

/-- Survival function of $\mathrm{Power}(\theta)$ (`ProbabilityTheory.betaMeasure θ 1`) for
$\theta > 0$. -/
theorem survivalFun_powerMeasure {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    survivalFun (ProbabilityTheory.betaMeasure θ 1) x =
      if x ≤ 0 then 1 else if 1 ≤ x then 0 else 1 - x ^ θ := by
  rw [survivalFun_def, cdf_powerMeasure hθ]
  split_ifs <;> ring

/-- Active support locus of $\mathrm{Power}(\theta)$ (`ProbabilityTheory.betaMeasure θ 1`) for
$\theta > 0$ is $(0, 1)$. -/
theorem supportInterval_powerMeasure {θ : ℝ} (hθ : 0 < θ) :
    supportInterval (ProbabilityTheory.betaMeasure θ 1) = Set.Ioo 0 1 := by
  ext x
  simp only [mem_supportInterval_iff, cdf_powerMeasure hθ, survivalFun_powerMeasure hθ,
    Set.mem_Ioo]
  split_ifs with hx0 hx1
  · simp [hx0]
  · simp [hx1]
  · have hx0' : 0 < x := not_le.mp hx0
    have hx1' : x < 1 := not_le.mp hx1
    simp [hx0', hx1', Real.rpow_pos_of_pos hx0', sub_pos.mpr (Real.rpow_lt_one hx0'.le hx1' hθ)]

private lemma power_change_of_vars_integrable {θ α β : ℝ} (hθ : 0 < θ) :
    IntegrableOn
      (fun x ↦ cdf (ProbabilityTheory.betaMeasure θ 1) x ^ α *
        survivalFun (ProbabilityTheory.betaMeasure θ 1) x ^ β) (Set.Ioo 0 1) ↔
      IntegrableOn
        (fun u : ℝ ↦ (1 / θ) * (u ^ ((α + 1 / θ) - 1) * (1 - u) ^ ((β + 1) - 1)))
        (Set.Ioo 0 1) := by
  let φ : ℝ → ℝ := fun u ↦ u ^ θ⁻¹
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
    ext x
    simp only [φ, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨Real.rpow_pos_of_pos hu0 _, Real.rpow_lt_one hu0.le hu1 (inv_pos.mpr hθ)⟩
    · intro ⟨hx0, hx1⟩
      refine ⟨x ^ θ, ⟨Real.rpow_pos_of_pos hx0 _, Real.rpow_lt_one hx0.le hx1 hθ⟩, ?_⟩
      rw [← Real.rpow_mul hx0.le, mul_inv_cancel₀ hθ.ne', Real.rpow_one]
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (θ⁻¹ * u ^ (θ⁻¹ - 1)) (Set.Ioo 0 1) u := fun u hu ↦
    (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo (0 : ℝ) 1) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    change u₁ ^ θ⁻¹ = u₂ ^ θ⁻¹ at h
    have h1 := congrArg (fun z : ℝ ↦ z ^ θ) h
    rwa [← Real.rpow_mul hu₁.1.le, ← Real.rpow_mul hu₂.1.le, inv_mul_cancel₀ hθ.ne',
      Real.rpow_one, Real.rpow_one] at h1
  conv_lhs =>
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  have hx_mem : φ u ∈ Set.Ioo 0 1 := himg ▸ Set.mem_image_of_mem φ hu
  have hpow : φ u ^ θ = u := by
    change (u ^ θ⁻¹) ^ θ = u
    rw [← Real.rpow_mul hu.1.le, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  have hcdf : cdf (ProbabilityTheory.betaMeasure θ 1) (φ u) = u := by
    rw [cdf_powerMeasure hθ, ite_eq_right (not_le.mpr hx_mem.1),
      ite_eq_right (not_le.mpr hx_mem.2), hpow]
  have hsf : survivalFun (ProbabilityTheory.betaMeasure θ 1) (φ u) = 1 - u := by
    rw [survivalFun_def, hcdf]
  have hd_pos : 0 < θ⁻¹ * u ^ (θ⁻¹ - 1) :=
    mul_pos (inv_pos.mpr hθ) (Real.rpow_pos_of_pos hu.1 _)
  simp only [smul_eq_mul, abs_of_pos hd_pos, hcdf, hsf, one_div, add_sub_cancel_right]
  calc
    θ⁻¹ * u ^ (θ⁻¹ - 1) * (u ^ α * (1 - u) ^ β)
      = θ⁻¹ * ((u ^ (θ⁻¹ - 1) * u ^ α) * (1 - u) ^ β) := by ring
    _ = θ⁻¹ * (u ^ (α + θ⁻¹ - 1) * (1 - u) ^ β) := by
        rw [← Real.rpow_add hu.1]
        ring_nf

/-- Table 2, Row 3 ($D_X$): for $\theta > 0$, the CIGF finiteness domain of
$\mathrm{Power}(\theta)$ (`ProbabilityTheory.betaMeasure θ 1`) is
$\{(\alpha, \beta) \in \mathbb{R}^2 : -1/\theta < \alpha \land -1 < \beta\}$. -/
theorem cigfDomain_powerMeasure {θ : ℝ} (hθ : 0 < θ) :
    cigfDomain (ProbabilityTheory.betaMeasure θ 1) =
      {p : ℝ × ℝ | -(1 / θ) < p.1 ∧ -1 < p.2} := by
  ext ⟨α, β⟩
  rw [mem_cigfDomain_iff, supportInterval_powerMeasure hθ, power_change_of_vars_integrable hθ,
    IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (one_div_ne_zero hθ.ne')),
    ← IntegrableOn, TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Membership characterization for
`cigfDomain (ProbabilityTheory.betaMeasure θ 1)`. -/
theorem mem_cigfDomain_powerMeasure_iff {θ : ℝ} (hθ : 0 < θ) {p : ℝ × ℝ} :
    p ∈ cigfDomain (ProbabilityTheory.betaMeasure θ 1) ↔ -(1 / θ) < p.1 ∧ -1 < p.2 := by
  rw [cigfDomain_powerMeasure hθ, Set.mem_ofPred_eq]

/-- Table 2, Row 3 ($D_{X,\theta}$): for $\theta > 0$, the odds-function domain of
$\mathrm{Power}(\theta)$ (`ProbabilityTheory.betaMeasure θ 1`) is $(-1, 1/\theta)$. -/
theorem oddsCigfDomain_powerMeasure {θ : ℝ} (hθ : 0 < θ) :
    oddsCigfDomain (ProbabilityTheory.betaMeasure θ 1) = Set.Ioo (-1) (1 / θ) := by
  ext β
  simp only [mem_oddsCigfDomain_iff, cigfDomain_powerMeasure hθ, Set.mem_ofPred_eq,
    Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Table 2, Row 3 ($G_X(\alpha, \beta)$): for $\theta > 0$, $-1/\theta < \alpha$, and
$-1 < \beta$, $G_X(\alpha, \beta) = \frac{1}{\theta} B(\alpha + \frac{1}{\theta}, \beta + 1)$
for $\mathrm{Power}(\theta)$ (`ProbabilityTheory.betaMeasure θ 1`). -/
theorem cigf_powerMeasure {θ α β : ℝ} (hθ : 0 < θ) (hα : -(1 / θ) < α) (hβ : -1 < β) :
    cigf (ProbabilityTheory.betaMeasure θ 1) α β =
      (1 / θ) * ProbabilityTheory.beta (α + 1 / θ) (β + 1) := by
  rw [cigf_def, supportInterval_powerMeasure hθ]
  let φ : ℝ → ℝ := fun u ↦ u ^ θ⁻¹
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
    ext x
    simp only [φ, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨Real.rpow_pos_of_pos hu0 _, Real.rpow_lt_one hu0.le hu1 (inv_pos.mpr hθ)⟩
    · intro ⟨hx0, hx1⟩
      refine ⟨x ^ θ, ⟨Real.rpow_pos_of_pos hx0 _, Real.rpow_lt_one hx0.le hx1 hθ⟩, ?_⟩
      rw [← Real.rpow_mul hx0.le, mul_inv_cancel₀ hθ.ne', Real.rpow_one]
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (θ⁻¹ * u ^ (θ⁻¹ - 1)) (Set.Ioo 0 1) u := fun u hu ↦
    (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo (0 : ℝ) 1) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    change u₁ ^ θ⁻¹ = u₂ ^ θ⁻¹ at h
    have h1 := congrArg (fun z : ℝ ↦ z ^ θ) h
    rwa [← Real.rpow_mul hu₁.1.le, ← Real.rpow_mul hu₂.1.le, inv_mul_cancel₀ hθ.ne',
      Real.rpow_one, Real.rpow_one] at h1
  conv_lhs =>
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr : EqOn
      (fun u ↦ |θ⁻¹ * u ^ (θ⁻¹ - 1)| •
        (cdf (ProbabilityTheory.betaMeasure θ 1) (φ u) ^ α *
          survivalFun (ProbabilityTheory.betaMeasure θ 1) (φ u) ^ β))
      (fun u ↦ (1 / θ) * (u ^ ((α + 1 / θ) - 1) * (1 - u) ^ ((β + 1) - 1))) (Set.Ioo 0 1) := by
    intro u hu
    have hx_mem : φ u ∈ Set.Ioo 0 1 := himg ▸ Set.mem_image_of_mem φ hu
    have hpow : φ u ^ θ = u := by
      change (u ^ θ⁻¹) ^ θ = u
      rw [← Real.rpow_mul hu.1.le, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
    have hcdf : cdf (ProbabilityTheory.betaMeasure θ 1) (φ u) = u := by
      rw [cdf_powerMeasure hθ, ite_eq_right (not_le.mpr hx_mem.1),
        ite_eq_right (not_le.mpr hx_mem.2), hpow]
    have hsf : survivalFun (ProbabilityTheory.betaMeasure θ 1) (φ u) = 1 - u := by
      rw [survivalFun_def, hcdf]
    have hd_pos : 0 < θ⁻¹ * u ^ (θ⁻¹ - 1) :=
      mul_pos (inv_pos.mpr hθ) (Real.rpow_pos_of_pos hu.1 _)
    simp only [smul_eq_mul, abs_of_pos hd_pos, hcdf, hsf, one_div, add_sub_cancel_right]
    calc
      θ⁻¹ * u ^ (θ⁻¹ - 1) * (u ^ α * (1 - u) ^ β)
        = θ⁻¹ * ((u ^ (θ⁻¹ - 1) * u ^ α) * (1 - u) ^ β) := by ring
      _ = θ⁻¹ * (u ^ (α + θ⁻¹ - 1) * (1 - u) ^ β) := by
          rw [← Real.rpow_add hu.1]
          ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]

/-- Anti-diagonal specialization $G_X(-\beta, \beta)$ for $\mathrm{Power}(\theta)$
(`ProbabilityTheory.betaMeasure θ 1`) on the odds-function domain $\beta \in (-1, 1/\theta)$. -/
theorem cigf_neg_self_powerMeasure {θ β : ℝ} (hθ : 0 < θ) (hβ0 : -1 < β) (hβ1 : β < 1 / θ) :
    cigf (ProbabilityTheory.betaMeasure θ 1) (-β) β =
      (1 / θ) * ProbabilityTheory.beta (-β + 1 / θ) (β + 1) :=
  cigf_powerMeasure hθ (by linarith) hβ0

end PowerDistribution

/-! ### Table 2, Row 4: Exponential distribution -/

section ExponentialDistribution

/-- Active support locus of $\mathrm{Exp}(\lambda)$ for $\lambda > 0$ is $(0, +\infty)$. -/
theorem supportInterval_expMeasure {r : ℝ} (hr : 0 < r) :
    supportInterval (expMeasure r) = Set.Ioi 0 := by
  ext x
  simp only [mem_supportInterval_iff, cdf_expMeasure_eq hr, survivalFun_def, Set.mem_Ioi]
  split_ifs with hx
  · rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · have hexp : Real.exp (-(r * x)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      simp [hx_pos, sub_pos.mpr hexp, Real.exp_pos]
  · simp; linarith

private lemma exp_change_of_vars_integrable {r α β : ℝ} (hr : 0 < r) :
    IntegrableOn
      (fun x ↦ cdf (expMeasure r) x ^ α * survivalFun (expMeasure r) x ^ β) (Set.Ioi 0) ↔
      IntegrableOn
        (fun u : ℝ ↦ (1 / r) * (u ^ (β - 1) * (1 - u) ^ ((α + 1) - 1))) (Set.Ioo 0 1) := by
  let φ : ℝ → ℝ := fun u ↦ -Real.log u / r
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 := by
    ext x
    simp only [φ, Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos (neg_pos.mpr (Real.log_neg hu0 hu1)) hr
    · intro hx
      refine ⟨Real.exp (-r * x), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩, ?_⟩
      rw [Real.log_exp]
      field_simp [hr.ne']
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (-(r * u)⁻¹) (Set.Ioo 0 1) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-u⁻¹) u := (Real.hasDerivAt_log hu.1.ne').neg
    have hd2 : HasDerivAt φ (-u⁻¹ / r) u := hd1.div_const r
    have heq : -u⁻¹ / r = -(r * u)⁻¹ := by field_simp [hr.ne', hu.1.ne']
    rw [heq] at hd2
    exact hd2.hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo (0 : ℝ) 1) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    change -Real.log u₁ / r = -Real.log u₂ / r at h
    have h1 : Real.log u₁ = Real.log u₂ := by
      have := mul_left_cancel₀ (inv_ne_zero hr.ne') (by simpa [div_eq_inv_mul] using h)
      linarith
    exact Real.log_injOn_pos hu₁.1 hu₂.1 h1
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  have hx_mem : φ u ∈ Set.Ioi (0 : ℝ) := himg ▸ Set.mem_image_of_mem φ hu
  have hexp : Real.exp (-(r * φ u)) = u := by
    change Real.exp (-(r * (-Real.log u / r))) = u
    have hmul : -(r * (-Real.log u / r)) = Real.log u := by field_simp [hr.ne']
    rw [hmul, Real.exp_log hu.1]
  have hcdf : cdf (expMeasure r) (φ u) = 1 - u := by
    rw [cdf_expMeasure_eq hr, ite_eq_left hx_mem.le, hexp]
  have hsf : survivalFun (expMeasure r) (φ u) = u := by
    rw [survivalFun_def, hcdf]
    ring
  have habs : |-(r * u)⁻¹| = (r * u)⁻¹ := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hr hu.1))]
  simp only [smul_eq_mul, habs, hcdf, hsf, one_div, add_sub_cancel_right]
  calc
    (r * u)⁻¹ * ((1 - u) ^ α * u ^ β)
      = r⁻¹ * ((u⁻¹ * u ^ β) * (1 - u) ^ α) := by
          rw [mul_inv]
          ring
    _ = r⁻¹ * (u ^ (β - 1) * (1 - u) ^ α) := by
        rw [← Real.rpow_neg_one u, ← Real.rpow_add hu.1]
        ring_nf

/-- Table 2, Row 4 ($D_X$): for $\lambda > 0$, the CIGF finiteness domain of $\mathrm{Exp}(\lambda)$
is $\{(\alpha, \beta) \in \mathbb{R}^2 : -1 < \alpha \land 0 < \beta\}$. -/
theorem cigfDomain_expMeasure {r : ℝ} (hr : 0 < r) :
    cigfDomain (expMeasure r) = {p : ℝ × ℝ | -1 < p.1 ∧ 0 < p.2} := by
  ext ⟨α, β⟩
  rw [mem_cigfDomain_iff, supportInterval_expMeasure hr, exp_change_of_vars_integrable hr,
    IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (one_div_ne_zero hr.ne')),
    ← IntegrableOn, TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Table 2, Row 4 ($D_{X,\theta}$): for $\lambda > 0$, the odds-function domain of
$\mathrm{Exp}(\lambda)$ is $(0, 1)$. -/
theorem oddsCigfDomain_expMeasure {r : ℝ} (hr : 0 < r) :
    oddsCigfDomain (expMeasure r) = Set.Ioo 0 1 := by
  ext β
  simp only [mem_oddsCigfDomain_iff, cigfDomain_expMeasure hr, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Table 2, Row 4 ($G_X(\alpha, \beta)$): for $\lambda > 0$, $-1 < \alpha$, and $0 < \beta$,
$G_X(\alpha, \beta) = \frac{1}{\lambda} B(\alpha + 1, \beta)$. -/
theorem cigf_expMeasure {r α β : ℝ} (hr : 0 < r) (hα : -1 < α) (hβ : 0 < β) :
    cigf (expMeasure r) α β = (1 / r) * ProbabilityTheory.beta (α + 1) β := by
  rw [cigf_def, supportInterval_expMeasure hr]
  let φ : ℝ → ℝ := fun u ↦ -Real.log u / r
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 := by
    ext x
    simp only [φ, Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos (neg_pos.mpr (Real.log_neg hu0 hu1)) hr
    · intro hx
      refine ⟨Real.exp (-r * x), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩, ?_⟩
      rw [Real.log_exp]
      field_simp [hr.ne']
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (-(r * u)⁻¹) (Set.Ioo 0 1) u := fun u hu ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-u⁻¹) u := (Real.hasDerivAt_log hu.1.ne').neg
    have hd2 : HasDerivAt φ (-u⁻¹ / r) u := hd1.div_const r
    have heq : -u⁻¹ / r = -(r * u)⁻¹ := by field_simp [hr.ne', hu.1.ne']
    rw [heq] at hd2
    exact hd2.hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo (0 : ℝ) 1) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    change -Real.log u₁ / r = -Real.log u₂ / r at h
    have h1 : Real.log u₁ = Real.log u₂ := by
      have := mul_left_cancel₀ (inv_ne_zero hr.ne') (by simpa [div_eq_inv_mul] using h)
      linarith
    exact Real.log_injOn_pos hu₁.1 hu₂.1 h1
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr : EqOn
      (fun u ↦ |-(r * u)⁻¹| •
        (cdf (expMeasure r) (φ u) ^ α * survivalFun (expMeasure r) (φ u) ^ β))
      (fun u ↦ (1 / r) * (u ^ (β - 1) * (1 - u) ^ ((α + 1) - 1))) (Set.Ioo 0 1) := by
    intro u hu
    have hx_mem : φ u ∈ Set.Ioi (0 : ℝ) := himg ▸ Set.mem_image_of_mem φ hu
    have hexp : Real.exp (-(r * φ u)) = u := by
      change Real.exp (-(r * (-Real.log u / r))) = u
      have hmul : -(r * (-Real.log u / r)) = Real.log u := by field_simp [hr.ne']
      rw [hmul, Real.exp_log hu.1]
    have hcdf : cdf (expMeasure r) (φ u) = 1 - u := by
      rw [cdf_expMeasure_eq hr, ite_eq_left hx_mem.le, hexp]
    have hsf : survivalFun (expMeasure r) (φ u) = u := by
      rw [survivalFun_def, hcdf]
      ring
    have habs : |-(r * u)⁻¹| = (r * u)⁻¹ := by
      rw [abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hr hu.1))]
    simp only [smul_eq_mul, habs, hcdf, hsf, one_div, add_sub_cancel_right]
    calc
      (r * u)⁻¹ * ((1 - u) ^ α * u ^ β)
        = r⁻¹ * ((u⁻¹ * u ^ β) * (1 - u) ^ α) := by
            rw [mul_inv]
            ring
      _ = r⁻¹ * (u ^ (β - 1) * (1 - u) ^ α) := by
          rw [← Real.rpow_neg_one u, ← Real.rpow_add hu.1]
          ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hβ (by linarith), ProbabilityTheory.beta_comm]

/-- Identification of $\mathrm{Exp}(\lambda)$ (`ProbabilityTheory.expMeasure r`) with the shape-$1$
Erlang distribution `ProbabilityTheory.erlangMeasure 1 r`
(`ProbabilityTheory.erlangMeasure_one`). -/
theorem expMeasure_eq_erlangMeasure_one (r : ℝ) :
    expMeasure r = ProbabilityTheory.erlangMeasure 1 r :=
  (ProbabilityTheory.erlangMeasure_one r).symm

/-- Table 2, Row 4 ($G_X(\alpha, \beta)$) in Erlang notation: for $\lambda > 0$,
$-1 < \alpha$, and $0 < \beta$,
$G_{\mathrm{Erlang}(1, \lambda)}(\alpha, \beta) = \frac{1}{\lambda} B(\alpha + 1, \beta)$. -/
theorem cigf_erlangMeasure_one {r α β : ℝ} (hr : 0 < r) (hα : -1 < α) (hβ : 0 < β) :
    cigf (ProbabilityTheory.erlangMeasure 1 r) α β =
      (1 / r) * ProbabilityTheory.beta (α + 1) β := by
  rw [ProbabilityTheory.erlangMeasure_one, cigf_expMeasure hr hα hβ]

end ExponentialDistribution

/-! ### Table 2, Row 5: Laplace distribution (`TauCeti.Probability.laplaceMeasure 0 r`) -/

section LaplaceDistribution

/-- Cumulative distribution function of $\mathrm{Laplace}(0, \lambda)$, realized canonically as
`TauCeti.Probability.laplaceMeasure 0 r` (a probability measure by
`TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hr 0`), for $\lambda > 0$. -/
theorem cdf_laplaceMeasure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cdf (TauCeti.Probability.laplaceMeasure 0 r) x =
      if x < 0 then (1 / 2) * Real.exp (x / r) else 1 - (1 / 2) * Real.exp (-x / r) := by
  rw [TauCeti.Probability.cdf_laplaceMeasure_eq hr 0 x]
  simp only [sub_zero]
  split_ifs <;> ring

/-- Survival function of $\mathrm{Laplace}(0, \lambda)$
(`TauCeti.Probability.laplaceMeasure 0 r`) for $\lambda > 0$. -/
theorem survivalFun_laplaceMeasure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    survivalFun (TauCeti.Probability.laplaceMeasure 0 r) x =
      if x < 0 then 1 - (1 / 2) * Real.exp (x / r) else (1 / 2) * Real.exp (-x / r) := by
  rw [survivalFun_def, cdf_laplaceMeasure hr]
  split_ifs <;> ring

/-- Active support locus of $\mathrm{Laplace}(0, \lambda)$
(`TauCeti.Probability.laplaceMeasure 0 r`) for $\lambda > 0$ is all of $\mathbb{R}$. -/
theorem supportInterval_laplaceMeasure {r : ℝ} (hr : 0 < r) :
    supportInterval (TauCeti.Probability.laplaceMeasure 0 r) = Set.univ := by
  ext x
  simp only [mem_supportInterval_iff, cdf_laplaceMeasure hr, survivalFun_laplaceMeasure hr,
    Set.mem_univ, iff_true]
  split_ifs with hx
  · have hexp : Real.exp (x / r) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hx hr)
    exact ⟨mul_pos (by norm_num) (Real.exp_pos _), by linarith⟩
  · have hexp : Real.exp (-x / r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hx]) hr.le)
    exact ⟨by linarith, mul_pos (by norm_num) (Real.exp_pos _)⟩

private lemma integrableOn_Ioo_half_rpow_iff (α β : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * (1 - t) ^ β) (Set.Ioo 0 (1 / 2)) ↔ 0 < α := by
  constructor
  · intro hint
    by_contra hα_le
    push Not at hα_le
    have hlow : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        min (1 : ℝ) ((1 / 2 : ℝ) ^ β) ≤ (1 - t) ^ β := by
      intro t ht
      have h1t_ge : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
      rcases le_total 0 β with hβ | hβ
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow (by norm_num) h1t_ge hβ)
      · exact (min_le_left _ _).trans
          (by simpa using Real.rpow_le_rpow_of_nonpos (by linarith) h1t_le hβ)
    let c : ℝ := min (1 : ℝ) ((1 / 2 : ℝ) ^ β)
    have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
    have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Ioo 0 (1 / 2)) := by
      refine (hint.const_mul c⁻¹).mono'
        ((measurable_id.pow_const _).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
        le_inv_mul_iff₀ hc_pos, mul_comm]
      exact mul_le_mul_of_nonneg_left (hlow t ht) (Real.rpow_nonneg ht.1.le _)
    have hint_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Ioc 0 (1 / 2)) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint1
    let M : ℝ := ∫ t in Set.Ioc (0 : ℝ) (1 / 2), t ^ (α - 1)
    let ε : ℝ := min (1 / 4 : ℝ) (Real.exp (-(|M| + 2)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
    have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hsub : Set.Ioc ε (1 / 2) ⊆ Set.Ioc 0 (1 / 2) :=
      Set.Ioc_subset_Ioc_left hε_pos.le
    have hnot_zero : (0 : ℝ) ∉ Set.uIcc ε (1 / 2) := by
      rw [Set.uIcc_of_le hε_lt.le, Set.mem_Icc]
      push Not
      intro
      linarith
    have hlog_le : Real.log (1 / 2) - Real.log ε ≤ M := by
      calc
        Real.log (1 / 2) - Real.log ε
          = Real.log ((1 / 2) / ε) := (Real.log_div (by norm_num) hε_pos.ne').symm
        _ = ∫ t in ε..(1 / 2), t⁻¹ :=
              (integral_inv_of_pos hε_pos (by norm_num)).symm
        _ = ∫ t in Set.Ioc ε (1 / 2), t ^ (-1 : ℝ) := by
              rw [intervalIntegral.integral_of_le hε_lt.le]
              refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
              rw [Real.rpow_neg_one]
        _ ≤ ∫ t in Set.Ioc ε (1 / 2), t ^ (α - 1) := by
              refine setIntegral_mono_on
                ((intervalIntegral.intervalIntegrable_rpow (Or.inr hnot_zero)).1)
                (hint_ioc.mono_set hsub) measurableSet_Ioc fun t ht ↦ ?_
              exact Real.rpow_le_rpow_of_exponent_ge (hε_pos.trans ht.1) (ht.2.trans (by norm_num))
                (by linarith)
        _ ≤ M :=
              setIntegral_mono_set hint_ioc
                (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
                  Real.rpow_nonneg ht.1.le _)
                (Filter.Eventually.of_forall hsub)
    have hlog_eps : Real.log ε ≤ -(|M| + 2) := by
      calc
        Real.log ε ≤ Real.log (Real.exp (-(|M| + 2))) :=
              Real.log_le_log hε_pos (min_le_right _ _)
        _ = -(|M| + 2) := Real.log_exp _
    have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2) := by
      have h1 : Real.exp (-1) ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      calc
        -(1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
        _ ≤ Real.log (1 / 2) := Real.log_le_log (Real.exp_pos _) h1
    have hM_abs : M ≤ |M| := le_abs_self M
    linarith
  · intro hα
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hr1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ β) (Set.uIcc 0 (1 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
      linarith [ht.2]
    exact hr1.mul_continuousOn hc2

private lemma integral_Ioo_half_rpow {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∫ t in Set.Ioo (0 : ℝ) (1 / 2), t ^ (α - 1) * (1 - t) ^ β =
      incompleteBeta (1 / 2) α (β + 1) := by
  have _ := hα
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    incompleteBeta_def]
  simp only [add_sub_cancel_right]

private lemma laplace_left_change_of_vars {r α β : ℝ} (hr : 0 < r) :
    (IntegrableOn
      (fun x ↦ cdf (TauCeti.Probability.laplaceMeasure 0 r) x ^ α *
        survivalFun (TauCeti.Probability.laplaceMeasure 0 r) x ^ β)
      (Set.Iio 0) ↔
      IntegrableOn (fun t : ℝ ↦ r * (t ^ (α - 1) * (1 - t) ^ β)) (Set.Ioo 0 (1 / 2))) ∧
    (∫ x in Set.Iio 0,
      cdf (TauCeti.Probability.laplaceMeasure 0 r) x ^ α *
        survivalFun (TauCeti.Probability.laplaceMeasure 0 r) x ^ β =
      ∫ t in Set.Ioo (0 : ℝ) (1 / 2), r * (t ^ (α - 1) * (1 - t) ^ β)) := by
  let φ : ℝ → ℝ := fun t ↦ r * Real.log (2 * t)
  have himg : φ '' Set.Ioo (0 : ℝ) (1 / 2) = Set.Iio 0 := by
    ext x
    simp only [φ, Set.mem_image, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact mul_neg_of_pos_of_neg hr (Real.log_neg (by linarith) (by linarith))
    · intro hx
      refine ⟨(1 / 2) * Real.exp (x / r),
        ⟨mul_pos (by norm_num) (Real.exp_pos _), ?_⟩, ?_⟩
      · have hexp : Real.exp (x / r) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hx hr)
        linarith
      · have h2 : 2 * ((1 / 2) * Real.exp (x / r)) = Real.exp (x / r) := by ring
        rw [h2, Real.log_exp]
        field_simp [hr.ne']
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivWithinAt φ (r / t) (Set.Ioo 0 (1 / 2)) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (2 * s)) ((2 * t)⁻¹ * 2) t :=
      (Real.hasDerivAt_log (by linarith [ht.1])).comp t hd1
    have hd3 : HasDerivAt φ (r * ((2 * t)⁻¹ * 2)) t := hd2.const_mul r
    have heq : r * ((2 * t)⁻¹ * 2) = r / t := by field_simp [ht.1.ne']
    rw [heq] at hd3
    exact hd3.hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo (0 : ℝ) (1 / 2)) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    change r * Real.log (2 * t₁) = r * Real.log (2 * t₂) at h
    have hlog := Real.log_injOn_pos (Set.mem_Ioi.mpr (by linarith [ht₁.1]))
      (Set.mem_Ioi.mpr (by linarith [ht₂.1])) (mul_left_cancel₀ hr.ne' h)
    linarith
  have hcongr : EqOn
      (fun t : ℝ ↦ |r / t| •
        (cdf (TauCeti.Probability.laplaceMeasure 0 r) (φ t) ^ α *
          survivalFun (TauCeti.Probability.laplaceMeasure 0 r) (φ t) ^ β))
      (fun t : ℝ ↦ r * (t ^ (α - 1) * (1 - t) ^ β)) (Set.Ioo 0 (1 / 2)) := by
    intro t ht
    have hx_mem : φ t ∈ Set.Iio (0 : ℝ) := himg ▸ Set.mem_image_of_mem φ ht
    have hexp : Real.exp (φ t / r) = 2 * t := by
      change Real.exp (r * Real.log (2 * t) / r) = 2 * t
      rw [mul_div_cancel_left₀ _ hr.ne', Real.exp_log (by linarith [ht.1])]
    have hcdf : cdf (TauCeti.Probability.laplaceMeasure 0 r) (φ t) = t := by
      rw [cdf_laplaceMeasure hr, ite_eq_left (Set.mem_Iio.mp hx_mem), hexp]
      ring
    have hsf : survivalFun (TauCeti.Probability.laplaceMeasure 0 r) (φ t) = 1 - t := by
      rw [survivalFun_def, hcdf]
    simp only [smul_eq_mul, abs_of_pos (div_pos hr ht.1), hcdf, hsf]
    calc
      (r / t) * (t ^ α * (1 - t) ^ β)
        = r * ((t⁻¹ * t ^ α) * (1 - t) ^ β) := by
            rw [div_eq_mul_inv]
            ring
      _ = r * (t ^ (α - 1) * (1 - t) ^ β) := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_add ht.1]
          ring_nf
  refine ⟨?_, ?_⟩
  · conv_lhs =>
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact integrableOn_congr_fun hcongr measurableSet_Ioo
  · conv_lhs =>
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr

private lemma laplace_right_change_of_vars {r α β : ℝ} (hr : 0 < r) :
    (IntegrableOn
      (fun x ↦ cdf (TauCeti.Probability.laplaceMeasure 0 r) x ^ α *
        survivalFun (TauCeti.Probability.laplaceMeasure 0 r) x ^ β)
      (Set.Ioi 0) ↔
      IntegrableOn (fun t : ℝ ↦ r * (t ^ (β - 1) * (1 - t) ^ α)) (Set.Ioo 0 (1 / 2))) ∧
    (∫ x in Set.Ioi 0,
      cdf (TauCeti.Probability.laplaceMeasure 0 r) x ^ α *
        survivalFun (TauCeti.Probability.laplaceMeasure 0 r) x ^ β =
      ∫ t in Set.Ioo (0 : ℝ) (1 / 2), r * (t ^ (β - 1) * (1 - t) ^ α)) := by
  let φ : ℝ → ℝ := fun t ↦ -r * Real.log (2 * t)
  have himg : φ '' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioi 0 := by
    ext x
    simp only [φ, Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hlog : Real.log (2 * t) < 0 := Real.log_neg (by linarith) (by linarith)
      nlinarith
    · intro hx
      refine ⟨(1 / 2) * Real.exp (-x / r),
        ⟨mul_pos (by norm_num) (Real.exp_pos _), ?_⟩, ?_⟩
      · have hexp : Real.exp (-x / r) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hx) hr)
        linarith
      · have h2 : 2 * ((1 / 2) * Real.exp (-x / r)) = Real.exp (-x / r) := by ring
        rw [h2, Real.log_exp]
        field_simp [hr.ne']
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivWithinAt φ (-(r / t)) (Set.Ioo 0 (1 / 2)) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (2 * s)) ((2 * t)⁻¹ * 2) t :=
      (Real.hasDerivAt_log (by linarith [ht.1])).comp t hd1
    have hd3 : HasDerivAt φ (-r * ((2 * t)⁻¹ * 2)) t := hd2.const_mul (-r)
    have heq : -r * ((2 * t)⁻¹ * 2) = -(r / t) := by field_simp [ht.1.ne']
    rw [heq] at hd3
    exact hd3.hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioo (0 : ℝ) (1 / 2)) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    change -r * Real.log (2 * t₁) = -r * Real.log (2 * t₂) at h
    have hlog := Real.log_injOn_pos (Set.mem_Ioi.mpr (by linarith [ht₁.1]))
      (Set.mem_Ioi.mpr (by linarith [ht₂.1])) (mul_left_cancel₀ (neg_ne_zero.mpr hr.ne') h)
    linarith
  have hcongr : EqOn
      (fun t : ℝ ↦ |-(r / t)| •
        (cdf (TauCeti.Probability.laplaceMeasure 0 r) (φ t) ^ α *
          survivalFun (TauCeti.Probability.laplaceMeasure 0 r) (φ t) ^ β))
      (fun t : ℝ ↦ r * (t ^ (β - 1) * (1 - t) ^ α)) (Set.Ioo 0 (1 / 2)) := by
    intro t ht
    have hx_mem : φ t ∈ Set.Ioi (0 : ℝ) := himg ▸ Set.mem_image_of_mem φ ht
    have hexp : Real.exp (-φ t / r) = 2 * t := by
      change Real.exp (-(-r * Real.log (2 * t)) / r) = 2 * t
      have hdiv : -(-r * Real.log (2 * t)) / r = Real.log (2 * t) := by field_simp [hr.ne']
      rw [hdiv, Real.exp_log (by linarith [ht.1])]
    have hcdf : cdf (TauCeti.Probability.laplaceMeasure 0 r) (φ t) = 1 - t := by
      rw [cdf_laplaceMeasure hr, ite_eq_right (not_lt.mpr (Set.mem_Ioi.mp hx_mem).le), hexp]
      ring
    have hsf : survivalFun (TauCeti.Probability.laplaceMeasure 0 r) (φ t) = t := by
      rw [survivalFun_def, hcdf]
      ring
    have habs : |-(r / t)| = r / t := by
      rw [abs_neg, abs_of_pos (div_pos hr ht.1)]
    simp only [smul_eq_mul, habs, hcdf, hsf]
    calc
      (r / t) * ((1 - t) ^ α * t ^ β)
        = r * ((t⁻¹ * t ^ β) * (1 - t) ^ α) := by
            rw [div_eq_mul_inv]
            ring
      _ = r * (t ^ (β - 1) * (1 - t) ^ α) := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_add ht.1]
          ring_nf
  refine ⟨?_, ?_⟩
  · conv_lhs =>
      rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact integrableOn_congr_fun hcongr measurableSet_Ioo
  · conv_lhs =>
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr

private lemma univ_ae_eq_Iio_union_Ioi_zero :
    (Set.univ : Set ℝ) =ᵐ[volume] Set.Iio 0 ∪ Set.Ioi 0 := by
  rw [Filter.eventuallyEqSet_iff, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (Real.volume_singleton (a := 0))
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_iff, Set.mem_union, Set.mem_Iio,
    Set.mem_Ioi, not_or, not_lt] at hx
  simp only [Set.mem_singleton_iff]
  linarith

/-- Table 2, Row 5 ($D_X$): for $\lambda > 0$, the CIGF finiteness domain of
$\mathrm{Laplace}(0, \lambda)$ (`TauCeti.Probability.laplaceMeasure 0 r`) is
$\{(\alpha, \beta) \in \mathbb{R}^2 : 0 < \alpha \land 0 < \beta\}$. -/
theorem cigfDomain_laplaceMeasure {r : ℝ} (hr : 0 < r) :
    cigfDomain (TauCeti.Probability.laplaceMeasure 0 r) =
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  ext ⟨α, β⟩
  rw [mem_cigfDomain_iff, supportInterval_laplaceMeasure hr,
    integrableOn_congr_set_ae univ_ae_eq_Iio_union_Ioi_zero, integrableOn_union,
    (laplace_left_change_of_vars hr).1, (laplace_right_change_of_vars hr).1]
  rw [IntegrableOn, IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hr.ne'),
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hr.ne'), ← IntegrableOn, ← IntegrableOn,
    integrableOn_Ioo_half_rpow_iff, integrableOn_Ioo_half_rpow_iff]
  rfl

/-- Membership characterization for
`cigfDomain (TauCeti.Probability.laplaceMeasure 0 r)`. -/
theorem mem_cigfDomain_laplaceMeasure_iff {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} :
    p ∈ cigfDomain (TauCeti.Probability.laplaceMeasure 0 r) ↔ 0 < p.1 ∧ 0 < p.2 := by
  rw [cigfDomain_laplaceMeasure hr, Set.mem_ofPred_eq]

/-- Table 2, Row 5 ($D_{X,\theta}$): for $\lambda > 0$, the odds-function domain of
$\mathrm{Laplace}(0, \lambda)$ (`TauCeti.Probability.laplaceMeasure 0 r`) is empty. -/
theorem oddsCigfDomain_laplaceMeasure {r : ℝ} (hr : 0 < r) :
    oddsCigfDomain (TauCeti.Probability.laplaceMeasure 0 r) = ∅ := by
  ext β
  simp only [mem_oddsCigfDomain_iff, cigfDomain_laplaceMeasure hr, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  linarith

/-- Table 2, Row 5 ($G_X(\alpha, \beta)$, corrected): for $\lambda > 0$, $0 < \alpha$, and
$0 < \beta$,
$G_X(\alpha, \beta) = \lambda [B(1/2; \alpha, \beta + 1) + B(1/2; \beta, \alpha + 1)]$
for `TauCeti.Probability.laplaceMeasure 0 r`. -/
theorem cigf_laplaceMeasure {r α β : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) :
    cigf (TauCeti.Probability.laplaceMeasure 0 r) α β =
      r * (incompleteBeta (1 / 2) α (β + 1) + incompleteBeta (1 / 2) β (α + 1)) := by
  rw [cigf_def, supportInterval_laplaceMeasure hr,
    setIntegral_congr_set univ_ae_eq_Iio_union_Ioi_zero]
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have hintL : IntegrableOn
      (fun x ↦ cdf (TauCeti.Probability.laplaceMeasure 0 r) x ^ α *
        survivalFun (TauCeti.Probability.laplaceMeasure 0 r) x ^ β)
      (Set.Iio 0) := by
    rw [(laplace_left_change_of_vars hr).1, IntegrableOn,
      integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hr.ne'), ← IntegrableOn,
      integrableOn_Ioo_half_rpow_iff]
    exact hα
  have hintR : IntegrableOn
      (fun x ↦ cdf (TauCeti.Probability.laplaceMeasure 0 r) x ^ α *
        survivalFun (TauCeti.Probability.laplaceMeasure 0 r) x ^ β)
      (Set.Ioi 0) := by
    rw [(laplace_right_change_of_vars hr).1, IntegrableOn,
      integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hr.ne'), ← IntegrableOn,
      integrableOn_Ioo_half_rpow_iff]
    exact hβ
  rw [setIntegral_union hdisj measurableSet_Ioi hintL hintR,
    (laplace_left_change_of_vars hr).2, (laplace_right_change_of_vars hr).2,
    integral_const_mul, integral_const_mul, integral_Ioo_half_rpow hα β,
    integral_Ioo_half_rpow hβ α, mul_add]

end LaplaceDistribution

end Papers.arxiv_2307_14290
