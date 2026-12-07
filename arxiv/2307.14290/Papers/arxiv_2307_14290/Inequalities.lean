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
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inequalities for the CIGF: Chernoff, Bernoulli, and Minkowski Bounds

Formalizes the first half of Section 3 of
`paper_arXiv.tex` (`arXiv:2307.14290v2`), deriving upper and
lower bounds for the cumulative information generating function (CIGF) $G_X(\alpha, \beta)$ under
standard Lean axioms (Propositions 3.4–3.6 appear in `InequalitiesRepresentations.lean`):

- **Chernoff MGF bounds** (Proposition 3.1, and
  Corollary 3.1): bounding
  $G_X(\alpha, \beta)$ on $(0, r)$ and $(0, +\infty)$ via the moment generating function $M_X(s)$,
  and showing that Corollary 3.1(ii) has empty applicability domain
  $D_X \cap (\mathbb{R}^-)^2 = \emptyset$ whenever $\mathrm{supp}(X) = (0, +\infty)$.
- **Bernoulli bounds** (Proposition 3.2): bounding $G_X(\alpha, \beta)$ for $\alpha \in [0, 1]$ or
  $\beta \in [0, 1]$ by linear combinations of $K_X$ or $H_X$.
- **Minkowski bounds** (Proposition 3.3): $L^\gamma$ triangle-inequality bounds relating
  $H_X(\gamma)$, $K_X(\gamma)$, $(r - l)^{1/\gamma}$, and $G_X(\gamma, \gamma)$ for $\gamma \ge 1$.

## Main declarations

- `Papers.arxiv_2307_14290.chernoffBoundFactor`,
  `Papers.arxiv_2307_14290.cigf_le_chernoffBoundFactor`,
  `Papers.arxiv_2307_14290.chernoffBoundFactor_le_cigf`,
  `Papers.arxiv_2307_14290.cigf_le_inv_mul_mgf`,
  `Papers.arxiv_2307_14290.not_mem_cigfDomain_of_volume_supportInterval_eq_top`,
  `Papers.arxiv_2307_14290.not_mem_cigfDomain_of_supportInterval_ae_eq_Ioi`
- `Papers.arxiv_2307_14290.cigf_le_cumResInfoGen_sub`,
  `Papers.arxiv_2307_14290.cigf_le_cumInfoGen_sub`
- `Papers.arxiv_2307_14290.cumResInfoGen_mem_Icc_minkowski`,
  `Papers.arxiv_2307_14290.cumInfoGen_mem_Icc_minkowski`,
  `Papers.arxiv_2307_14290.cigf_diag_le_minkowski_cumResInfoGen`,
  `Papers.arxiv_2307_14290.cigf_diag_le_minkowski_cumInfoGen`

## Source notes

Corollary 3.1(ii) (`paper_arXiv.tex:801-804`) asserts a lower bound for $G_X(\alpha, \beta)$ when
$\mathrm{supp}(X) = (0, +\infty)$ and $(\alpha, \beta) \in D_X \cap (\mathbb{R}^-)^2$; however,
Corollary 3.1(ii) has empty domain $D_X \cap (\mathbb{R}^-)^2 = \emptyset$ whenever
$\mathrm{supp}(X) = (0, +\infty)$ (and more generally whenever `volume (supportInterval μ) = ⊤`
and $\alpha, \beta \le 0$), proved in `not_mem_cigfDomain_of_volume_supportInterval_eq_top` and
`not_mem_cigfDomain_of_supportInterval_ae_eq_Ioi` since
$[F(x)]^\alpha [\overline{F}(x)]^\beta \ge 1$ on `supportInterval μ`. See
`Papers/arxiv_2307_14290/README.md` (`## Formalization Notes`) for domain and constant notes in
Section 2 and Table 2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Chernoff MGF bounds (Proposition 3.1 and Corollary 3.1) -/

section ChernoffBounds

/-- Auxiliary exponential integral factor
$g(r; \alpha, \beta, \mathbf{s}) = \int_0^r e^{-(\alpha s_1 + \beta s_2)x}\,\mathrm{d}x$
appearing in Proposition 3.1. -/
noncomputable def chernoffBoundFactor (r α β s₁ s₂ : ℝ) : ℝ :=
  if α * s₁ + β * s₂ = 0 then r
  else (1 - Real.exp (-(α * s₁ + β * s₂) * r)) / (α * s₁ + β * s₂)

/-- Definitional expansion of `chernoffBoundFactor`. -/
theorem chernoffBoundFactor_def (r α β s₁ s₂ : ℝ) :
    chernoffBoundFactor r α β s₁ s₂ =
      if α * s₁ + β * s₂ = 0 then r
      else (1 - Real.exp (-(α * s₁ + β * s₂) * r)) / (α * s₁ + β * s₂) := by rfl

/-- Integral representation
$g(r; \alpha, \beta, \mathbf{s}) = \int_0^r e^{-(\alpha s_1 + \beta s_2)x}\,\mathrm{d}x$
for $r > 0$. -/
theorem chernoffBoundFactor_eq_integral {r : ℝ} (hr : 0 < r) (α β s₁ s₂ : ℝ) :
    chernoffBoundFactor r α β s₁ s₂ =
      ∫ x in Set.Ioo (0 : ℝ) r, Real.exp (-(α * s₁ + β * s₂) * x) := by
  rw [chernoffBoundFactor_def, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le]
  set c := α * s₁ + β * s₂
  split_ifs with hc
  · simp [hc]
  · have hderiv : ∀ x ∈ Set.uIcc 0 r,
        HasDerivAt (fun t ↦ -Real.exp (-(c * t)) / c) (Real.exp (-c * x)) x := fun x _ ↦ by
      have hd := (hasDerivAt_neg_exp_mul_exp (r := c) (x := x)).div_const c
      rwa [mul_div_cancel_left₀ _ hc, ← neg_mul] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 r)]
    simp only [mul_zero, neg_zero, Real.exp_zero, neg_mul]
    ring

/-- `chernoffBoundFactor r α β s₁ s₂` is nonnegative for `0 ≤ r`. -/
theorem chernoffBoundFactor_nonneg {r : ℝ} (hr : 0 ≤ r) (α β s₁ s₂ : ℝ) :
    0 ≤ chernoffBoundFactor r α β s₁ s₂ := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [chernoffBoundFactor_def]
  · rw [chernoffBoundFactor_eq_integral hr_pos]
    exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ (Real.exp_pos _).le

private lemma cdf_le_exp_mul_mgf {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ} (hs : s ≤ 0)
    (hint : Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ) (x : ℝ) :
    cdf μ x ≤ Real.exp (-s * x) * ProbabilityTheory.mgf id μ s := by
  rw [cdf_eq_real]
  simpa [Set.Iic_def, neg_mul] using
    ProbabilityTheory.measure_le_le_exp_mul_mgf (X := id) x hs hint

private lemma survivalFun_le_exp_mul_mgf {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ}
    (hs : 0 ≤ s) (hint : Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ) (x : ℝ) :
    survivalFun μ x ≤ Real.exp (-s * x) * ProbabilityTheory.mgf id μ s := by
  rw [survivalFun_eq_measureReal_Ioi]
  refine (measureReal_mono Set.Ioi_subset_Ici_self).trans ?_
  simpa [Set.Ici_def, neg_mul] using
    ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := id) x hs hint

private lemma supportInterval_subset_Ico_of_null {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ}
    (h0 : μ (Set.Iio 0) = 0) (hr : μ (Set.Ioi r) = 0) :
    supportInterval μ ⊆ Set.Ico 0 r := by
  intro x hx
  rw [mem_supportInterval_iff] at hx
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hcdf : cdf μ x = 0 := by
      rw [cdf_eq_real]
      exact measureReal_mono_null (Set.Iic_subset_Iio.mpr (not_le.mp hlt))
        (by simp [Measure.real, h0])
    exact hx.1.ne' hcdf
  · by_contra hge
    have hsf : survivalFun μ x = 0 := by
      rw [survivalFun_eq_measureReal_Ioi]
      exact measureReal_mono_null (Set.Ioi_subset_Ioi (not_lt.mp hge)) (by simp [Measure.real, hr])
    exact hx.2.ne' hsf

private lemma supportInterval_subset_Ici_of_null {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    supportInterval μ ⊆ Set.Ici 0 := by
  intro x hx
  rw [mem_supportInterval_iff] at hx
  by_contra hlt
  have hcdf : cdf μ x = 0 := by
    rw [cdf_eq_real]
    exact measureReal_mono_null (Set.Iic_subset_Iio.mpr (not_le.mp hlt))
      (by simp [Measure.real, h0])
  exact hx.1.ne' hcdf

private lemma chernoff_integrand_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s₀ α β s₁ s₂ : ℝ}
    (hmgf : ∀ s ∈ Set.Ioo (-s₀) s₀, Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ)
    (hs₁ : s₁ ∈ Set.Ioo (-s₀) 0) (hs₂ : s₂ ∈ Set.Ioo 0 s₀) (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf μ x ^ α * survivalFun μ x ^ β ≤
      Real.exp (-(α * s₁ + β * s₂) * x) *
        (ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β) := by
  have hs₁_mem : s₁ ∈ Set.Ioo (-s₀) s₀ := ⟨hs₁.1, hs₁.2.trans (hs₂.1.trans hs₂.2)⟩
  have hs₂_mem : s₂ ∈ Set.Ioo (-s₀) s₀ := ⟨(hs₁.1.trans hs₁.2).trans hs₂.1, hs₂.2⟩
  have h1 := Real.rpow_le_rpow (cdf_nonneg μ x)
    (cdf_le_exp_mul_mgf hs₁.2.le (hmgf s₁ hs₁_mem) x) hα.le
  have h2 := Real.rpow_le_rpow (survivalFun_nonneg μ x)
    (survivalFun_le_exp_mul_mgf hs₂.1.le (hmgf s₂ hs₂_mem) x) hβ.le
  rw [Real.mul_rpow (Real.exp_pos _).le ProbabilityTheory.mgf_nonneg, ← Real.exp_mul] at h1
  rw [Real.mul_rpow (Real.exp_pos _).le ProbabilityTheory.mgf_nonneg, ← Real.exp_mul] at h2
  calc
    cdf μ x ^ α * survivalFun μ x ^ β
      ≤ (Real.exp (-s₁ * x * α) * ProbabilityTheory.mgf id μ s₁ ^ α) *
          (Real.exp (-s₂ * x * β) * ProbabilityTheory.mgf id μ s₂ ^ β) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (survivalFun_nonneg μ x) _)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ProbabilityTheory.mgf_nonneg _))
    _ = (Real.exp (-s₁ * x * α) * Real.exp (-s₂ * x * β)) *
          (ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β) := by ring
    _ = Real.exp (-(α * s₁ + β * s₂) * x) *
          (ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma chernoff_integrand_lower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s₀ α β s₁ s₂ : ℝ}
    (hmgf : ∀ s ∈ Set.Ioo (-s₀) s₀, Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ)
    (hs₁ : s₁ ∈ Set.Ioo (-s₀) 0) (hs₂ : s₂ ∈ Set.Ioo 0 s₀) (hα : α < 0) (hβ : β < 0)
    {x : ℝ} (hx : x ∈ supportInterval μ) :
    Real.exp (-(α * s₁ + β * s₂) * x) *
      (ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β) ≤
      cdf μ x ^ α * survivalFun μ x ^ β := by
  have hx' := mem_supportInterval_iff.mp hx
  have hs₁_mem : s₁ ∈ Set.Ioo (-s₀) s₀ := ⟨hs₁.1, hs₁.2.trans (hs₂.1.trans hs₂.2)⟩
  have hs₂_mem : s₂ ∈ Set.Ioo (-s₀) s₀ := ⟨(hs₁.1.trans hs₁.2).trans hs₂.1, hs₂.2⟩
  have h1 := Real.rpow_le_rpow_of_nonpos hx'.1
    (cdf_le_exp_mul_mgf hs₁.2.le (hmgf s₁ hs₁_mem) x) hα.le
  have h2 := Real.rpow_le_rpow_of_nonpos hx'.2
    (survivalFun_le_exp_mul_mgf hs₂.1.le (hmgf s₂ hs₂_mem) x) hβ.le
  rw [Real.mul_rpow (Real.exp_pos _).le ProbabilityTheory.mgf_nonneg, ← Real.exp_mul] at h1
  rw [Real.mul_rpow (Real.exp_pos _).le ProbabilityTheory.mgf_nonneg, ← Real.exp_mul] at h2
  calc
    Real.exp (-(α * s₁ + β * s₂) * x) *
        (ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β)
      = (Real.exp (-s₁ * x * α) * Real.exp (-s₂ * x * β)) *
          (ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β) := by
        rw [← Real.exp_add]
        congr 2
        ring
    _ = (Real.exp (-s₁ * x * α) * ProbabilityTheory.mgf id μ s₁ ^ α) *
          (Real.exp (-s₂ * x * β) * ProbabilityTheory.mgf id μ s₂ ^ β) := by ring
    _ ≤ cdf μ x ^ α * survivalFun μ x ^ β :=
        mul_le_mul h1 h2
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ProbabilityTheory.mgf_nonneg _))
          (Real.rpow_nonneg hx'.1.le _)

/-- Proposition 3.1(i) (`\label{prop Chernoff's inequalities}`,
Eq. `\eqref{Chernoff's inequality for CIGF +}`): Chernoff MGF upper bound on $G_X(\alpha, \beta)$
for a nonnegative random variable supported in $(0, r)$ and $\alpha, \beta > 0$. -/
theorem cigf_le_chernoffBoundFactor {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r s₀ α β s₁ s₂ : ℝ} (hr : 0 < r) (h0 : μ (Set.Iio 0) = 0) (hr_top : μ (Set.Ioi r) = 0)
    (hmgf : ∀ s ∈ Set.Ioo (-s₀) s₀, Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ)
    (hs₁ : s₁ ∈ Set.Ioo (-s₀) 0) (hs₂ : s₂ ∈ Set.Ioo 0 s₀) (hα : 0 < α) (hβ : 0 < β) :
    cigf μ α β ≤
      chernoffBoundFactor r α β s₁ s₂ *
        ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β := by
  let M : ℝ := ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(α * s₁ + β * s₂) * x) * M
  have hg_int : IntegrableOn g (Set.Ioo 0 r) :=
    (Continuous.integrableOn_Ioc (by fun_prop)).mono_set Set.Ioo_subset_Ioc_self
  have hsub : supportInterval μ ⊆ Set.Ico 0 r := supportInterval_subset_Ico_of_null h0 hr_top
  have hsub_ae : supportInterval μ ≤ᵐ[volume] Set.Ioo 0 r := by
    filter_upwards [Filter.eventuallyEqSet_iff.mp (Ioo_ae_eq_Ico (a := (0 : ℝ)) (b := r))]
      with x hx hmem
    exact hx.mpr (hsub hmem)
  have hf_meas : AEStronglyMeasurable (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β)
      (volume.restrict (supportInterval μ)) :=
    (((monotone_cdf μ).measurable.pow_const α).mul
      ((measurable_survivalFun μ).pow_const β)).aestronglyMeasurable.restrict
  have hf_int : IntegrableOn (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β) (supportInterval μ) := by
    refine (hg_int.mono_set_ae hsub_ae).mono' hf_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) _)
      (Real.rpow_nonneg (survivalFun_nonneg μ x) _))]
    exact chernoff_integrand_upper hmgf hs₁ hs₂ hα hβ x
  rw [cigf_def]
  calc
    ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β
      ≤ ∫ x in supportInterval μ, g x :=
        setIntegral_mono_on hf_int (hg_int.mono_set_ae hsub_ae) (measurableSet_supportInterval μ)
          fun x _ ↦ chernoff_integrand_upper hmgf hs₁ hs₂ hα hβ x
    _ ≤ ∫ x in Set.Ioo 0 r, g x :=
        setIntegral_mono_set hg_int (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (Real.exp_pos _).le (mul_nonneg
            (Real.rpow_nonneg ProbabilityTheory.mgf_nonneg _)
            (Real.rpow_nonneg ProbabilityTheory.mgf_nonneg _))) hsub_ae
    _ = chernoffBoundFactor r α β s₁ s₂ *
          ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β := by
        rw [integral_mul_const, ← chernoffBoundFactor_eq_integral hr, mul_assoc]

/-- Proposition 3.1(ii) (`\label{prop Chernoff's inequalities}`,
Eq. `\eqref{Chernoff's inequality for CIGF -}`): Chernoff MGF lower bound on $G_X(\alpha, \beta)$
for a nonnegative random variable with support $(0, r)$ and $\alpha, \beta < 0$. -/
theorem chernoffBoundFactor_le_cigf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r s₀ α β s₁ s₂ : ℝ} (hr : 0 < r) (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo 0 r)
    (hmgf : ∀ s ∈ Set.Ioo (-s₀) s₀, Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ)
    (hs₁ : s₁ ∈ Set.Ioo (-s₀) 0) (hs₂ : s₂ ∈ Set.Ioo 0 s₀) (hα : α < 0) (hβ : β < 0)
    (hdom : (α, β) ∈ cigfDomain μ) :
    chernoffBoundFactor r α β s₁ s₂ *
      ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β ≤ cigf μ α β := by
  let M : ℝ := ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(α * s₁ + β * s₂) * x) * M
  have hg_int : IntegrableOn g (supportInterval μ) :=
    ((Continuous.integrableOn_Ioc (by fun_prop)).mono_set Set.Ioo_subset_Ioc_self).congr_set_ae
      hsupp
  rw [cigf_def, mem_cigfDomain_iff] at *
  calc
    chernoffBoundFactor r α β s₁ s₂ *
        ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β
      = ∫ x in Set.Ioo 0 r, g x := by
        rw [integral_mul_const, ← chernoffBoundFactor_eq_integral hr, mul_assoc]
    _ = ∫ x in supportInterval μ, g x := setIntegral_congr_set hsupp.symm
    _ ≤ ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β :=
        setIntegral_mono_on hg_int hdom (measurableSet_supportInterval μ)
          fun x hx ↦ chernoff_integrand_lower hmgf hs₁ hs₂ hα hβ hx

/-- Corollary 3.1(i) (`\label{Chernoff's inequality for CIGF + with r=inf}`,
Eq. `\eqref{Chernoff's inequality for CIGF + with r=inf}`): Chernoff MGF upper bound on
$G_X(\alpha, \beta)$ for a nonnegative random variable on $(0, +\infty)$ when
$\alpha s_1 + \beta s_2 > 0$ and $\alpha, \beta > 0$. -/
theorem cigf_le_inv_mul_mgf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s₀ α β s₁ s₂ : ℝ} (h0 : μ (Set.Iio 0) = 0)
    (hmgf : ∀ s ∈ Set.Ioo (-s₀) s₀, Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ)
    (hs₁ : s₁ ∈ Set.Ioo (-s₀) 0) (hs₂ : s₂ ∈ Set.Ioo 0 s₀) (hα : 0 < α) (hβ : 0 < β)
    (hc : 0 < α * s₁ + β * s₂) :
    cigf μ α β ≤
      (α * s₁ + β * s₂)⁻¹ *
        ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β := by
  let c := α * s₁ + β * s₂
  let M : ℝ := ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β
  let g : ℝ → ℝ := fun x ↦ Real.exp (-c * x) * M
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).mul_const M
  have hsub_ae : supportInterval μ ≤ᵐ[volume] Set.Ioi 0 := by
    filter_upwards [Filter.eventuallyEqSet_iff.mp (Ioi_ae_eq_Ici (a := (0 : ℝ)))] with x hx hmem
    exact hx.mpr (supportInterval_subset_Ici_of_null h0 hmem)
  have hf_meas : AEStronglyMeasurable (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β)
      (volume.restrict (supportInterval μ)) :=
    (((monotone_cdf μ).measurable.pow_const α).mul
      ((measurable_survivalFun μ).pow_const β)).aestronglyMeasurable.restrict
  have hf_int : IntegrableOn (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β) (supportInterval μ) := by
    refine (hg_int.mono_set_ae hsub_ae).mono' hf_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) _)
      (Real.rpow_nonneg (survivalFun_nonneg μ x) _))]
    exact chernoff_integrand_upper hmgf hs₁ hs₂ hα hβ x
  rw [cigf_def]
  calc
    ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β
      ≤ ∫ x in supportInterval μ, g x :=
        setIntegral_mono_on hf_int (hg_int.mono_set_ae hsub_ae) (measurableSet_supportInterval μ)
          fun x _ ↦ chernoff_integrand_upper hmgf hs₁ hs₂ hα hβ x
    _ ≤ ∫ x in Set.Ioi 0, g x :=
        setIntegral_mono_set hg_int (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (Real.exp_pos _).le (mul_nonneg
            (Real.rpow_nonneg ProbabilityTheory.mgf_nonneg _)
            (Real.rpow_nonneg ProbabilityTheory.mgf_nonneg _))) hsub_ae
    _ = (α * s₁ + β * s₂)⁻¹ *
          ProbabilityTheory.mgf id μ s₁ ^ α * ProbabilityTheory.mgf id μ s₂ ^ β := by
        rw [integral_mul_const, integral_exp_mul_Ioi (a := -c) (by linarith) 0,
          mul_zero, Real.exp_zero]
        dsimp only [c, M]
        field_simp [hc.ne']

/-- For any measure whose active support has infinite Lebesgue measure
(`volume (supportInterval μ) = ⊤`), no pair `(α, β)` with `α ≤ 0` and `β ≤ 0` belongs to
`cigfDomain μ`. In particular, Corollary 3.1(ii) (`paper_arXiv.tex:801-804`) has empty
applicability domain $D_X \cap (\mathbb{R}^-)^2 = \emptyset$ whenever
$\mathrm{supp}(X) = (0, +\infty)$. -/
theorem not_mem_cigfDomain_of_volume_supportInterval_eq_top {μ : Measure ℝ}
    (hvol : volume (supportInterval μ) = ⊤) {α β : ℝ} (hα : α ≤ 0) (hβ : β ≤ 0) :
    (α, β) ∉ cigfDomain μ := by
  intro hdom
  rw [mem_cigfDomain_iff] at hdom
  dsimp only at hdom
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (supportInterval μ) := by
    refine hdom.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x hx
    have hc := cdf_mem_Ioo_of_mem_supportInterval hx
    have hs := survivalFun_mem_Ioo_of_mem_supportInterval hx
    rw [Real.norm_of_nonneg zero_le_one]
    have hcdf_ge : (1 : ℝ) ≤ cdf μ x ^ α := by
      calc
        (1 : ℝ) = cdf μ x ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ cdf μ x ^ α := Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2.le hα
    have hsf_ge : (1 : ℝ) ≤ survivalFun μ x ^ β := by
      calc
        (1 : ℝ) = survivalFun μ x ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ survivalFun μ x ^ β := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le hβ
    calc
      (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ cdf μ x ^ α * survivalFun μ x ^ β :=
          mul_le_mul hcdf_ge hsf_ge zero_le_one (Real.rpow_nonneg hc.1.le _)
  have hlt : volume (supportInterval μ) < ⊤ :=
    ((integrableOn_const_iff (C := (1 : ℝ))).mp h1_int).resolve_left (by simp)
  exact hlt.ne hvol

/-- Corollary 3.1(ii) empty-domain theorem (`paper_arXiv.tex:801-804`): when
`supportInterval μ =ᵐ[volume] Set.Ioi 0`, the domain $D_X \cap (\mathbb{R}^-)^2$ is empty (more
generally, `(α, β) ∉ cigfDomain μ` for all `α ≤ 0`, `β ≤ 0`). -/
theorem not_mem_cigfDomain_of_supportInterval_ae_eq_Ioi {μ : Measure ℝ}
    (hsupp : supportInterval μ =ᵐ[volume] Set.Ioi 0) {α β : ℝ} (hα : α ≤ 0) (hβ : β ≤ 0) :
    (α, β) ∉ cigfDomain μ :=
  not_mem_cigfDomain_of_volume_supportInterval_eq_top
    ((measure_congr hsupp).trans Real.volume_Ioi) hα hβ

end ChernoffBounds

/-! ### Bernoulli bounds (Proposition 3.2) -/

section BernoulliBounds

/-- Proposition 3.2(i): for $\alpha \in [0, 1]$ and $(0, \beta) \in D_X$,
$G_X(\alpha, \beta) \le K_X(\beta) - \alpha K_X(\beta + 1)$. -/
theorem cigf_le_cumResInfoGen_sub {μ : Measure ℝ} {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : (0, β) ∈ cigfDomain μ) :
    cigf μ α β ≤ cumResInfoGen μ β - α * cumResInfoGen μ (β + 1) := by
  have hdom1 : (α, β) ∈ cigfDomain μ := cigfDomain_mono hα.1 le_rfl hβ
  have hdom2 : (0, β + 1) ∈ cigfDomain μ := cigfDomain_mono le_rfl (by linarith) hβ
  rw [cigf_def, cumResInfoGen_eq_integral, cumResInfoGen_eq_integral]
  rw [mem_cigfDomain_iff] at hdom1 hβ hdom2
  simp only [Real.rpow_zero, one_mul] at hβ hdom2
  have hrhs_int : IntegrableOn (fun x ↦ survivalFun μ x ^ β - α * survivalFun μ x ^ (β + 1))
      (supportInterval μ) := hβ.sub (hdom2.const_mul α)
  calc
    ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β
      ≤ ∫ x in supportInterval μ, (survivalFun μ x ^ β - α * survivalFun μ x ^ (β + 1)) := by
        refine setIntegral_mono_on hdom1 hrhs_int (measurableSet_supportInterval μ) fun x hx ↦ ?_
        have hs := survivalFun_mem_Ioo_of_mem_supportInterval hx
        have hcdf_eq : cdf μ x = 1 + (-survivalFun μ x) := by rw [survivalFun_def]; ring
        have hbern : cdf μ x ^ α ≤ 1 - α * survivalFun μ x := by
          rw [hcdf_eq]
          linarith [rpow_one_add_le_one_add_mul_self
            (s := -survivalFun μ x) (by linarith [hs.2]) hα.1 hα.2]
        have hmul := mul_le_mul_of_nonneg_right hbern (Real.rpow_pos_of_pos hs.1 β).le
        rw [sub_mul, one_mul, mul_assoc, mul_comm (survivalFun μ x) (survivalFun μ x ^ β),
          ← Real.rpow_add_one hs.1.ne'] at hmul
        exact hmul
    _ = (∫ x in supportInterval μ, survivalFun μ x ^ β) -
          α * ∫ x in supportInterval μ, survivalFun μ x ^ (β + 1) := by
        rw [integral_sub hβ (hdom2.const_mul α), integral_const_mul]

/-- Proposition 3.2(ii): for $\beta \in [0, 1]$ and $(\alpha, 0) \in D_X$,
$G_X(\alpha, \beta) \le H_X(\alpha) - \beta H_X(\alpha + 1)$. -/
theorem cigf_le_cumInfoGen_sub {μ : Measure ℝ} {α β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hα : (α, 0) ∈ cigfDomain μ) :
    cigf μ α β ≤ cumInfoGen μ α - β * cumInfoGen μ (α + 1) := by
  have hdom1 : (α, β) ∈ cigfDomain μ := cigfDomain_mono le_rfl hβ.1 hα
  have hdom2 : (α + 1, 0) ∈ cigfDomain μ := cigfDomain_mono (by linarith) le_rfl hα
  rw [cigf_def, cumInfoGen_eq_integral, cumInfoGen_eq_integral]
  rw [mem_cigfDomain_iff] at hdom1 hα hdom2
  simp only [Real.rpow_zero, mul_one] at hα hdom2
  have hrhs_int : IntegrableOn (fun x ↦ cdf μ x ^ α - β * cdf μ x ^ (α + 1))
      (supportInterval μ) := hα.sub (hdom2.const_mul β)
  calc
    ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β
      ≤ ∫ x in supportInterval μ, (cdf μ x ^ α - β * cdf μ x ^ (α + 1)) := by
        refine setIntegral_mono_on hdom1 hrhs_int (measurableSet_supportInterval μ) fun x hx ↦ ?_
        have hc := cdf_mem_Ioo_of_mem_supportInterval hx
        have hsf_eq : survivalFun μ x = 1 + (-cdf μ x) := by rw [survivalFun_def]; ring
        have hbern : survivalFun μ x ^ β ≤ 1 - β * cdf μ x := by
          rw [hsf_eq]
          linarith [rpow_one_add_le_one_add_mul_self
            (s := -cdf μ x) (by linarith [hc.2]) hβ.1 hβ.2]
        have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_pos_of_pos hc.1 α).le
        rw [mul_sub, mul_one, mul_left_comm, ← Real.rpow_add_one hc.1.ne'] at hmul
        exact hmul
    _ = (∫ x in supportInterval μ, cdf μ x ^ α) -
          β * ∫ x in supportInterval μ, cdf μ x ^ (α + 1) := by
        rw [integral_sub hα (hdom2.const_mul β), integral_const_mul]

end BernoulliBounds

/-! ### Minkowski bounds (Proposition 3.3) -/

section MinkowskiBounds

private lemma rpow_integral_add_le {S : Set ℝ} {f g : ℝ → ℝ} {γ : ℝ} (hγ : 1 ≤ γ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict S))
    (hg_meas : AEStronglyMeasurable g (volume.restrict S))
    (hf_nn : ∀ᵐ x ∂volume.restrict S, 0 ≤ f x)
    (hg_nn : ∀ᵐ x ∂volume.restrict S, 0 ≤ g x)
    (hf_int : IntegrableOn (fun x ↦ f x ^ γ) S)
    (hg_int : IntegrableOn (fun x ↦ g x ^ γ) S) :
    (∫ x in S, (f x + g x) ^ γ) ^ γ⁻¹ ≤
      (∫ x in S, f x ^ γ) ^ γ⁻¹ + (∫ x in S, g x ^ γ) ^ γ⁻¹ := by
  let ν := volume.restrict S
  let p : ℝ≥0∞ := ENNReal.ofReal γ
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hγ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : p.toReal = γ := ENNReal.toReal_ofReal hγ_pos.le
  have h_eLpNorm_eq : ∀ {h : ℝ → ℝ}, AEStronglyMeasurable h ν → (∀ᵐ x ∂ν, 0 ≤ h x) →
      Integrable (fun x ↦ h x ^ γ) ν → (eLpNorm h p ν).toReal = (∫ x in S, h x ^ γ) ^ γ⁻¹ := by
    intro h hh_meas hh_nn hh_int
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hh_meas, hp_toReal,
      ← ENNReal.toReal_rpow, one_div]
    congr 1
    have hcongr : (∫⁻ x, ‖h x‖ₑ ^ γ ∂ν) = ∫⁻ x, ENNReal.ofReal (h x ^ γ) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hh_nn] with x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx, ENNReal.ofReal_rpow_of_nonneg hx hγ_pos.le]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hh_int
      (hh_nn.mono fun x hx ↦ Real.rpow_nonneg hx _),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (hh_nn.mono fun x hx ↦ Real.rpow_nonneg hx _))]
  have h_memLp : ∀ {h : ℝ → ℝ}, AEStronglyMeasurable h ν → (∀ᵐ x ∂ν, 0 ≤ h x) →
      Integrable (fun x ↦ h x ^ γ) ν → eLpNorm h p ν ≠ ⊤ := by
    intro h hh_meas hh_nn hh_int
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hh_meas, hp_toReal]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have hcongr : (∫⁻ x, ‖h x‖ₑ ^ γ ∂ν) = ∫⁻ x, ENNReal.ofReal (h x ^ γ) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hh_nn] with x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx, ENNReal.ofReal_rpow_of_nonneg hx hγ_pos.le]
    rw [hcongr]
    exact ((lintegral_ofReal_ne_top_iff_integrable
      (hh_meas.aemeasurable.pow_const γ).aestronglyMeasurable
      (hh_nn.mono fun x hx ↦ Real.rpow_nonneg hx _)).mpr hh_int)
  have hfg_nn : ∀ᵐ x ∂ν, 0 ≤ (f + g) x := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact add_nonneg hfx hgx
  have hfg_int : Integrable (fun x ↦ (f + g) x ^ γ) ν := by
    refine ((hf_int.add hg_int).const_mul ((2 : ℝ) ^ γ)).mono'
      ((hf_meas.add hg_meas).aemeasurable.pow_const γ).aestronglyMeasurable ?_
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    rw [Pi.add_apply, Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg hfx hgx) _)]
    dsimp only [Pi.add_apply]
    have hmax : f x + g x ≤ 2 * max (f x) (g x) := by
      linarith [le_max_left (f x) (g x), le_max_right (f x) (g x)]
    calc
      (f x + g x) ^ γ ≤ (2 * max (f x) (g x)) ^ γ :=
        Real.rpow_le_rpow (add_nonneg hfx hgx) hmax hγ_pos.le
      _ = (2 : ℝ) ^ γ * max (f x) (g x) ^ γ := Real.mul_rpow zero_le_two (le_max_of_le_left hfx)
      _ ≤ (2 : ℝ) ^ γ * (f x ^ γ + g x ^ γ) := by
        gcongr
        rcases le_total (f x) (g x) with hle | hle
        · rw [max_eq_right hle]
          linarith [Real.rpow_nonneg hfx γ]
        · rw [max_eq_left hle]
          linarith [Real.rpow_nonneg hgx γ]
  change (∫ x in S, (f + g) x ^ γ) ^ γ⁻¹ ≤
    (∫ x in S, f x ^ γ) ^ γ⁻¹ + (∫ x in S, g x ^ γ) ^ γ⁻¹
  rw [← h_eLpNorm_eq (hf_meas.add hg_meas) hfg_nn hfg_int,
    ← h_eLpNorm_eq hf_meas hf_nn hf_int, ← h_eLpNorm_eq hg_meas hg_nn hg_int]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h_memLp hf_meas hf_nn hf_int,
    h_memLp hg_meas hg_nn hg_int⟩) (eLpNorm_add_le hp1)).trans_eq ?_
  exact ENNReal.toReal_add (h_memLp hf_meas hf_nn hf_int) (h_memLp hg_meas hg_nn hg_int)

private lemma setIntegral_one_rpow_supportInterval {μ : Measure ℝ} {l r : ℝ} (hlr : l < r)
    (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r) (γ : ℝ) :
    ∫ _ in supportInterval μ, (1 : ℝ) ^ γ = r - l := by
  rw [setIntegral_congr_set hsupp]
  simp [hlr.le]

private lemma integrableOn_one_rpow_supportInterval {μ : Measure ℝ} {l r : ℝ}
    (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r) (γ : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) ^ γ) (supportInterval μ) := by
  rw [IntegrableOn, Measure.restrict_congr_set hsupp]
  exact integrableOn_const (hs := measure_Ioo_lt_top.ne)

/-- Proposition 3.3(i) (bounds on $K_X(\gamma)$): for $\gamma \ge 1$ and finite support $(l, r)$,
$[(r - l)^{1/\gamma} - H_X(\gamma)^{1/\gamma}]^\gamma \le K_X(\gamma) \le
[(r - l)^{1/\gamma} + H_X(\gamma)^{1/\gamma}]^\gamma$. -/
theorem cumResInfoGen_mem_Icc_minkowski {μ : Measure ℝ} {l r γ : ℝ} (hlr : l < r) (hγ : 1 ≤ γ)
    (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r)
    (hH : (γ, 0) ∈ cigfDomain μ) (hK : (0, γ) ∈ cigfDomain μ) :
    ((r - l) ^ γ⁻¹ - cumInfoGen μ γ ^ γ⁻¹) ^ γ ≤ cumResInfoGen μ γ ∧
      cumResInfoGen μ γ ≤ ((r - l) ^ γ⁻¹ + cumInfoGen μ γ ^ γ⁻¹) ^ γ := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  rw [mem_cigfDomain_iff] at hH hK
  simp only [Real.rpow_zero, mul_one, one_mul] at hH hK
  have h1_int := integrableOn_one_rpow_supportInterval hsupp γ
  have h1_val := setIntegral_one_rpow_supportInterval hlr hsupp γ
  have hupper_rpow : cumResInfoGen μ γ ^ γ⁻¹ ≤ (r - l) ^ γ⁻¹ + cumInfoGen μ γ ^ γ⁻¹ := by
    rw [cumResInfoGen_eq_integral, cumInfoGen_eq_integral, ← h1_val]
    calc
      (∫ x in supportInterval μ, survivalFun μ x ^ γ) ^ γ⁻¹
        ≤ (∫ x in supportInterval μ, ((1 : ℝ) + cdf μ x) ^ γ) ^ γ⁻¹ := by
          refine Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_supportInterval μ)
            fun x _ ↦ Real.rpow_nonneg (survivalFun_nonneg μ x) _) ?_ (inv_nonneg.mpr hγ_pos.le)
          refine setIntegral_mono_on hK (((h1_int.add hH).const_mul ((2 : ℝ) ^ γ)).mono'
            (((measurable_const.add
              (monotone_cdf μ).measurable).pow_const γ).aestronglyMeasurable.restrict)
            (Filter.Eventually.of_forall fun x ↦ ?_)) (measurableSet_supportInterval μ) fun x _ ↦ ?_
          · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [cdf_nonneg μ x]) _)]
            have hle1 : 1 + cdf μ x ≤ 2 * max 1 (cdf μ x) := by
              linarith [le_max_left (1 : ℝ) (cdf μ x), le_max_right (1 : ℝ) (cdf μ x)]
            calc
              (1 + cdf μ x) ^ γ ≤ (2 * max 1 (cdf μ x)) ^ γ :=
                Real.rpow_le_rpow (by linarith [cdf_nonneg μ x]) hle1 hγ_pos.le
              _ = (2 : ℝ) ^ γ * max 1 (cdf μ x) ^ γ :=
                Real.mul_rpow zero_le_two (zero_le_one.trans (le_max_left _ _))
              _ ≤ (2 : ℝ) ^ γ * ((1 : ℝ) ^ γ + cdf μ x ^ γ) := by
                gcongr
                rcases le_total 1 (cdf μ x) with hle | hle
                · rw [max_eq_right hle, Real.one_rpow]
                  linarith [Real.rpow_nonneg (cdf_nonneg μ x) γ]
                · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (cdf_nonneg μ x) γ]
          · exact Real.rpow_le_rpow (survivalFun_nonneg μ x)
              (by rw [survivalFun_def]; linarith [cdf_nonneg μ x]) hγ_pos.le
      _ ≤ (∫ x in supportInterval μ, (1 : ℝ) ^ γ) ^ γ⁻¹ +
            (∫ x in supportInterval μ, cdf μ x ^ γ) ^ γ⁻¹ :=
          rpow_integral_add_le hγ aestronglyMeasurable_const
            (monotone_cdf μ).measurable.aestronglyMeasurable.restrict
            (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
            (Filter.Eventually.of_forall fun x ↦ cdf_nonneg μ x) h1_int hH
  have hlower_rpow : (r - l) ^ γ⁻¹ - cumInfoGen μ γ ^ γ⁻¹ ≤ cumResInfoGen μ γ ^ γ⁻¹ := by
    have htri := rpow_integral_add_le hγ
      (monotone_cdf μ).measurable.aestronglyMeasurable.restrict
      (measurable_survivalFun μ).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun x ↦ cdf_nonneg μ x)
      (Filter.Eventually.of_forall fun x ↦ survivalFun_nonneg μ x) hH hK
    have hsum1 : ∫ x in supportInterval μ, (cdf μ x + survivalFun μ x) ^ γ = r - l := by
      rw [← h1_val]
      refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
      rw [survivalFun_def, add_sub_cancel]
    rw [hsum1, ← cumInfoGen_eq_integral, ← cumResInfoGen_eq_integral] at htri
    linarith
  have hH_le : cumInfoGen μ γ ≤ r - l := by
    rw [cumInfoGen_eq_integral, ← h1_val]
    exact setIntegral_mono_on hH h1_int (measurableSet_supportInterval μ) fun x _ ↦
      (Real.rpow_le_one (cdf_nonneg μ x) (cdf_le_one μ x) hγ_pos.le).trans_eq
        (Real.one_rpow γ).symm
  have hdiff_nn : 0 ≤ (r - l) ^ γ⁻¹ - cumInfoGen μ γ ^ γ⁻¹ :=
    sub_nonneg.mpr (Real.rpow_le_rpow (cumInfoGen_nonneg μ γ) hH_le (inv_nonneg.mpr hγ_pos.le))
  refine ⟨?_, ?_⟩
  · calc
      ((r - l) ^ γ⁻¹ - cumInfoGen μ γ ^ γ⁻¹) ^ γ
        ≤ (cumResInfoGen μ γ ^ γ⁻¹) ^ γ := Real.rpow_le_rpow hdiff_nn hlower_rpow hγ_pos.le
      _ = cumResInfoGen μ γ := Real.rpow_inv_rpow (cumResInfoGen_nonneg μ γ) hγ_pos.ne'
  · calc
      cumResInfoGen μ γ = (cumResInfoGen μ γ ^ γ⁻¹) ^ γ :=
        (Real.rpow_inv_rpow (cumResInfoGen_nonneg μ γ) hγ_pos.ne').symm
      _ ≤ ((r - l) ^ γ⁻¹ + cumInfoGen μ γ ^ γ⁻¹) ^ γ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (cumResInfoGen_nonneg μ γ) _) hupper_rpow hγ_pos.le

/-- Proposition 3.3(i) (bounds on $H_X(\gamma)$): for $\gamma \ge 1$ and finite support $(l, r)$,
$[(r - l)^{1/\gamma} - K_X(\gamma)^{1/\gamma}]^\gamma \le H_X(\gamma) \le
[(r - l)^{1/\gamma} + K_X(\gamma)^{1/\gamma}]^\gamma$. -/
theorem cumInfoGen_mem_Icc_minkowski {μ : Measure ℝ} {l r γ : ℝ} (hlr : l < r) (hγ : 1 ≤ γ)
    (hsupp : supportInterval μ =ᵐ[volume] Set.Ioo l r)
    (hH : (γ, 0) ∈ cigfDomain μ) (hK : (0, γ) ∈ cigfDomain μ) :
    ((r - l) ^ γ⁻¹ - cumResInfoGen μ γ ^ γ⁻¹) ^ γ ≤ cumInfoGen μ γ ∧
      cumInfoGen μ γ ≤ ((r - l) ^ γ⁻¹ + cumResInfoGen μ γ ^ γ⁻¹) ^ γ := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  rw [mem_cigfDomain_iff] at hH hK
  simp only [Real.rpow_zero, mul_one, one_mul] at hH hK
  have h1_int := integrableOn_one_rpow_supportInterval hsupp γ
  have h1_val := setIntegral_one_rpow_supportInterval hlr hsupp γ
  have hupper_rpow : cumInfoGen μ γ ^ γ⁻¹ ≤ (r - l) ^ γ⁻¹ + cumResInfoGen μ γ ^ γ⁻¹ := by
    rw [cumInfoGen_eq_integral, cumResInfoGen_eq_integral, ← h1_val]
    calc
      (∫ x in supportInterval μ, cdf μ x ^ γ) ^ γ⁻¹
        ≤ (∫ x in supportInterval μ, ((1 : ℝ) + survivalFun μ x) ^ γ) ^ γ⁻¹ := by
          refine Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_supportInterval μ)
            fun x _ ↦ Real.rpow_nonneg (cdf_nonneg μ x) _) ?_ (inv_nonneg.mpr hγ_pos.le)
          refine setIntegral_mono_on hH (((h1_int.add hK).const_mul ((2 : ℝ) ^ γ)).mono'
            (((measurable_const.add
              (measurable_survivalFun μ)).pow_const γ).aestronglyMeasurable.restrict)
            (Filter.Eventually.of_forall fun x ↦ ?_)) (measurableSet_supportInterval μ) fun x _ ↦ ?_
          · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [survivalFun_nonneg μ x]) _)]
            have hle1 : 1 + survivalFun μ x ≤ 2 * max 1 (survivalFun μ x) := by
              linarith [le_max_left (1 : ℝ) (survivalFun μ x),
                le_max_right (1 : ℝ) (survivalFun μ x)]
            calc
              (1 + survivalFun μ x) ^ γ ≤ (2 * max 1 (survivalFun μ x)) ^ γ :=
                Real.rpow_le_rpow (by linarith [survivalFun_nonneg μ x]) hle1 hγ_pos.le
              _ = (2 : ℝ) ^ γ * max 1 (survivalFun μ x) ^ γ :=
                Real.mul_rpow zero_le_two (zero_le_one.trans (le_max_left _ _))
              _ ≤ (2 : ℝ) ^ γ * ((1 : ℝ) ^ γ + survivalFun μ x ^ γ) := by
                gcongr
                rcases le_total 1 (survivalFun μ x) with hle | hle
                · rw [max_eq_right hle, Real.one_rpow]
                  linarith [Real.rpow_nonneg (survivalFun_nonneg μ x) γ]
                · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (survivalFun_nonneg μ x) γ]
          · exact Real.rpow_le_rpow (cdf_nonneg μ x)
              (by rw [survivalFun_def]; linarith [cdf_le_one μ x]) hγ_pos.le
      _ ≤ (∫ x in supportInterval μ, (1 : ℝ) ^ γ) ^ γ⁻¹ +
            (∫ x in supportInterval μ, survivalFun μ x ^ γ) ^ γ⁻¹ :=
          rpow_integral_add_le hγ aestronglyMeasurable_const
            (measurable_survivalFun μ).aestronglyMeasurable.restrict
            (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
            (Filter.Eventually.of_forall fun x ↦ survivalFun_nonneg μ x) h1_int hK
  have hlower_rpow : (r - l) ^ γ⁻¹ - cumResInfoGen μ γ ^ γ⁻¹ ≤ cumInfoGen μ γ ^ γ⁻¹ := by
    have htri := rpow_integral_add_le hγ
      (monotone_cdf μ).measurable.aestronglyMeasurable.restrict
      (measurable_survivalFun μ).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun x ↦ cdf_nonneg μ x)
      (Filter.Eventually.of_forall fun x ↦ survivalFun_nonneg μ x) hH hK
    have hsum1 : ∫ x in supportInterval μ, (cdf μ x + survivalFun μ x) ^ γ = r - l := by
      rw [← h1_val]
      refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
      rw [survivalFun_def, add_sub_cancel]
    rw [hsum1, ← cumInfoGen_eq_integral, ← cumResInfoGen_eq_integral] at htri
    linarith
  have hK_le : cumResInfoGen μ γ ≤ r - l := by
    rw [cumResInfoGen_eq_integral, ← h1_val]
    exact setIntegral_mono_on hK h1_int (measurableSet_supportInterval μ) fun x _ ↦
      (Real.rpow_le_one (survivalFun_nonneg μ x) (survivalFun_le_one μ x) hγ_pos.le).trans_eq
        (Real.one_rpow γ).symm
  have hdiff_nn : 0 ≤ (r - l) ^ γ⁻¹ - cumResInfoGen μ γ ^ γ⁻¹ :=
    sub_nonneg.mpr (Real.rpow_le_rpow (cumResInfoGen_nonneg μ γ) hK_le (inv_nonneg.mpr hγ_pos.le))
  refine ⟨?_, ?_⟩
  · calc
      ((r - l) ^ γ⁻¹ - cumResInfoGen μ γ ^ γ⁻¹) ^ γ
        ≤ (cumInfoGen μ γ ^ γ⁻¹) ^ γ := Real.rpow_le_rpow hdiff_nn hlower_rpow hγ_pos.le
      _ = cumInfoGen μ γ := Real.rpow_inv_rpow (cumInfoGen_nonneg μ γ) hγ_pos.ne'
  · calc
      cumInfoGen μ γ = (cumInfoGen μ γ ^ γ⁻¹) ^ γ :=
        (Real.rpow_inv_rpow (cumInfoGen_nonneg μ γ) hγ_pos.ne').symm
      _ ≤ ((r - l) ^ γ⁻¹ + cumResInfoGen μ γ ^ γ⁻¹) ^ γ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (cumInfoGen_nonneg μ γ) _) hupper_rpow hγ_pos.le

/-- Proposition 3.3(ii): for $\gamma \ge 1$ and $(0, \gamma) \in D_X$,
$G_X(\gamma, \gamma) \le [K_X(\gamma)^{1/\gamma} + K_X(2\gamma)^{1/\gamma}]^\gamma$. -/
theorem cigf_diag_le_minkowski_cumResInfoGen {μ : Measure ℝ} {γ : ℝ} (hγ : 1 ≤ γ)
    (hK : (0, γ) ∈ cigfDomain μ) :
    cigf μ γ γ ≤ (cumResInfoGen μ γ ^ γ⁻¹ + cumResInfoGen μ (2 * γ) ^ γ⁻¹) ^ γ := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hK2 : (0, 2 * γ) ∈ cigfDomain μ := cigfDomain_mono le_rfl (by linarith) hK
  have hdiag : (γ, γ) ∈ cigfDomain μ := cigfDomain_mono (by linarith) le_rfl hK
  rw [mem_cigfDomain_iff] at hK hK2 hdiag
  simp only [Real.rpow_zero, one_mul] at hK hK2
  have hg2_int : IntegrableOn (fun x ↦ (survivalFun μ x ^ 2) ^ γ) (supportInterval μ) := by
    refine hK2.congr_fun (fun x _ ↦ ?_) (measurableSet_supportInterval μ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (survivalFun_nonneg μ x), Nat.cast_ofNat, mul_comm]
  have htri := rpow_integral_add_le hγ
    (measurable_survivalFun μ).aestronglyMeasurable.restrict
    ((measurable_survivalFun μ).pow_const (2 : ℕ)).aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall fun x ↦ survivalFun_nonneg μ x)
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg (survivalFun μ x)) hK hg2_int
  have hle_sum : ∫ x in supportInterval μ, cdf μ x ^ γ * survivalFun μ x ^ γ ≤
      ∫ x in supportInterval μ, (survivalFun μ x + survivalFun μ x ^ 2) ^ γ := by
    refine setIntegral_mono_on hdiag
      (((hK.add hg2_int).const_mul ((2 : ℝ) ^ γ)).mono'
        (((measurable_survivalFun μ).add
          ((measurable_survivalFun μ).pow_const (2 : ℕ))).aemeasurable.pow_const
            γ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_))
      (measurableSet_supportInterval μ) fun x _ ↦ ?_
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (add_nonneg (survivalFun_nonneg μ x) (sq_nonneg _)) _)]
      have hmax : survivalFun μ x + survivalFun μ x ^ 2 ≤
          2 * max (survivalFun μ x) (survivalFun μ x ^ 2) := by
        linarith [le_max_left (survivalFun μ x) (survivalFun μ x ^ 2),
          le_max_right (survivalFun μ x) (survivalFun μ x ^ 2)]
      calc
        (survivalFun μ x + survivalFun μ x ^ 2) ^ γ
          ≤ (2 * max (survivalFun μ x) (survivalFun μ x ^ 2)) ^ γ :=
            Real.rpow_le_rpow (add_nonneg (survivalFun_nonneg μ x) (sq_nonneg _)) hmax hγ_pos.le
        _ = (2 : ℝ) ^ γ * max (survivalFun μ x) (survivalFun μ x ^ 2) ^ γ :=
            Real.mul_rpow zero_le_two (le_max_of_le_left (survivalFun_nonneg μ x))
        _ ≤ (2 : ℝ) ^ γ * (survivalFun μ x ^ γ + (survivalFun μ x ^ 2) ^ γ) := by
            gcongr
            rcases le_total (survivalFun μ x) (survivalFun μ x ^ 2) with hle | hle
            · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (survivalFun_nonneg μ x) γ]
            · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (sq_nonneg (survivalFun μ x)) γ]
    · rw [← Real.mul_rpow (cdf_nonneg μ x) (survivalFun_nonneg μ x)]
      refine Real.rpow_le_rpow (mul_nonneg (cdf_nonneg μ x) (survivalFun_nonneg μ x)) ?_ hγ_pos.le
      have hsf_le1 : survivalFun μ x ≤ 1 := survivalFun_le_one μ x
      have hcdf_eq : cdf μ x = 1 - survivalFun μ x := by rw [survivalFun_def]; ring
      rw [hcdf_eq]
      nlinarith [survivalFun_nonneg μ x]
  have h1 : (∫ x in supportInterval μ, (survivalFun μ x ^ 2) ^ γ) ^ γ⁻¹ =
      cumResInfoGen μ (2 * γ) ^ γ⁻¹ := by
    rw [cumResInfoGen_eq_integral]
    congr 1
    refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (survivalFun_nonneg μ x), Nat.cast_ofNat, mul_comm]
  rw [h1, ← cumResInfoGen_eq_integral] at htri
  have hrpow : cigf μ γ γ ^ γ⁻¹ ≤ cumResInfoGen μ γ ^ γ⁻¹ + cumResInfoGen μ (2 * γ) ^ γ⁻¹ := by
    rw [cigf_def]
    exact (Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_supportInterval μ) fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) _)
        (Real.rpow_nonneg (survivalFun_nonneg μ x) _))
      hle_sum (inv_nonneg.mpr hγ_pos.le)).trans htri
  calc
    cigf μ γ γ = (cigf μ γ γ ^ γ⁻¹) ^ γ :=
      (Real.rpow_inv_rpow (cigf_nonneg μ γ γ) hγ_pos.ne').symm
    _ ≤ (cumResInfoGen μ γ ^ γ⁻¹ + cumResInfoGen μ (2 * γ) ^ γ⁻¹) ^ γ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (cigf_nonneg μ γ γ) _) hrpow hγ_pos.le

/-- Proposition 3.3(iii): for $\gamma \ge 1$ and $(\gamma, 0) \in D_X$,
$G_X(\gamma, \gamma) \le [H_X(\gamma)^{1/\gamma} + H_X(2\gamma)^{1/\gamma}]^\gamma$. -/
theorem cigf_diag_le_minkowski_cumInfoGen {μ : Measure ℝ} {γ : ℝ} (hγ : 1 ≤ γ)
    (hH : (γ, 0) ∈ cigfDomain μ) :
    cigf μ γ γ ≤ (cumInfoGen μ γ ^ γ⁻¹ + cumInfoGen μ (2 * γ) ^ γ⁻¹) ^ γ := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hH2 : (2 * γ, 0) ∈ cigfDomain μ := cigfDomain_mono (by linarith) le_rfl hH
  have hdiag : (γ, γ) ∈ cigfDomain μ := cigfDomain_mono le_rfl (by linarith) hH
  rw [mem_cigfDomain_iff] at hH hH2 hdiag
  simp only [Real.rpow_zero, mul_one] at hH hH2
  have hg2_int : IntegrableOn (fun x ↦ (cdf μ x ^ 2) ^ γ) (supportInterval μ) := by
    refine hH2.congr_fun (fun x _ ↦ ?_) (measurableSet_supportInterval μ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (cdf_nonneg μ x), Nat.cast_ofNat, mul_comm]
  have htri := rpow_integral_add_le hγ
    (monotone_cdf μ).measurable.aestronglyMeasurable.restrict
    ((monotone_cdf μ).measurable.pow_const (2 : ℕ)).aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall fun x ↦ cdf_nonneg μ x)
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg (cdf μ x)) hH hg2_int
  have hle_sum : ∫ x in supportInterval μ, cdf μ x ^ γ * survivalFun μ x ^ γ ≤
      ∫ x in supportInterval μ, (cdf μ x + cdf μ x ^ 2) ^ γ := by
    refine setIntegral_mono_on hdiag
      (((hH.add hg2_int).const_mul ((2 : ℝ) ^ γ)).mono'
        (((monotone_cdf μ).measurable.add
          ((monotone_cdf μ).measurable.pow_const (2 : ℕ))).aemeasurable.pow_const
            γ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_))
      (measurableSet_supportInterval μ) fun x _ ↦ ?_
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (add_nonneg (cdf_nonneg μ x) (sq_nonneg _)) _)]
      have hmax : cdf μ x + cdf μ x ^ 2 ≤ 2 * max (cdf μ x) (cdf μ x ^ 2) := by
        linarith [le_max_left (cdf μ x) (cdf μ x ^ 2), le_max_right (cdf μ x) (cdf μ x ^ 2)]
      calc
        (cdf μ x + cdf μ x ^ 2) ^ γ
          ≤ (2 * max (cdf μ x) (cdf μ x ^ 2)) ^ γ :=
            Real.rpow_le_rpow (add_nonneg (cdf_nonneg μ x) (sq_nonneg _)) hmax hγ_pos.le
        _ = (2 : ℝ) ^ γ * max (cdf μ x) (cdf μ x ^ 2) ^ γ :=
            Real.mul_rpow zero_le_two (le_max_of_le_left (cdf_nonneg μ x))
        _ ≤ (2 : ℝ) ^ γ * (cdf μ x ^ γ + (cdf μ x ^ 2) ^ γ) := by
            gcongr
            rcases le_total (cdf μ x) (cdf μ x ^ 2) with hle | hle
            · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (cdf_nonneg μ x) γ]
            · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (sq_nonneg (cdf μ x)) γ]
    · rw [← Real.mul_rpow (cdf_nonneg μ x) (survivalFun_nonneg μ x)]
      refine Real.rpow_le_rpow (mul_nonneg (cdf_nonneg μ x) (survivalFun_nonneg μ x)) ?_ hγ_pos.le
      have hcdf_le1 : cdf μ x ≤ 1 := cdf_le_one μ x
      rw [survivalFun_def]
      nlinarith [cdf_nonneg μ x]
  have h1 : (∫ x in supportInterval μ, (cdf μ x ^ 2) ^ γ) ^ γ⁻¹ =
      cumInfoGen μ (2 * γ) ^ γ⁻¹ := by
    rw [cumInfoGen_eq_integral]
    congr 1
    refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (cdf_nonneg μ x), Nat.cast_ofNat, mul_comm]
  rw [h1, ← cumInfoGen_eq_integral] at htri
  have hrpow : cigf μ γ γ ^ γ⁻¹ ≤ cumInfoGen μ γ ^ γ⁻¹ + cumInfoGen μ (2 * γ) ^ γ⁻¹ := by
    rw [cigf_def]
    exact (Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_supportInterval μ) fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (cdf_nonneg μ x) _)
        (Real.rpow_nonneg (survivalFun_nonneg μ x) _))
      hle_sum (inv_nonneg.mpr hγ_pos.le)).trans htri
  calc
    cigf μ γ γ = (cigf μ γ γ ^ γ⁻¹) ^ γ :=
      (Real.rpow_inv_rpow (cigf_nonneg μ γ γ) hγ_pos.ne').symm
    _ ≤ (cumInfoGen μ γ ^ γ⁻¹ + cumInfoGen μ (2 * γ) ^ γ⁻¹) ^ γ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (cigf_nonneg μ γ γ) _) hrpow hγ_pos.le

end MinkowskiBounds

end Papers.arxiv_2307_14290
