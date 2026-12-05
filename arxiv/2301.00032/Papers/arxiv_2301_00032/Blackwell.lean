module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, Peng Guan, "Bayesian Learning for
   Dynamic Inference", arXiv:2301.00032 (v1), https://arxiv.org/abs/2301.00032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.Probability.Quantile

/-!
# Generalized Blackwell's Principle of Irrelevant Information

This module formalizes the measure-theoretic sufficiency reduction, risk-infimum and
attained-minimum identities, and classical irrelevant-information specialization for
`arXiv:2301.00032v1` (*Bayesian Learning for Dynamic Inference*, Aolin Xu and Peng Guan).

## Main declarations

* `Papers.«arxiv-2301.00032».exists_measurable_comp_integral_le` and
  `Papers.«arxiv-2301.00032».exists_measurable_comp_expectation_le`: deterministic measurable
  reduction of an estimator $g : X \to \widehat{Y}$ to a measurable estimator $h : Y \to
  \widehat{Y}$ factoring through $f : X \to Y$ without increasing expected loss, proved via
  Borel isomorphism to $\mathbb{R}$, kernel disintegration, and inverse-transform quantile
  derandomization.
* `Papers.«arxiv-2301.00032».measurableRiskSet` and
  `Papers.«arxiv-2301.00032».sufficientRiskSet`: sets of expected risks achieved by general
  measurable estimators $g : X \to \widehat{Y}$ and factored estimators $h \circ f$.
* `Papers.«arxiv-2301.00032».generalized_blackwell_sInf_eq`,
  `Papers.«arxiv-2301.00032».generalized_blackwell_iInf_eq`,
  `Papers.«arxiv-2301.00032».generalized_blackwell_min_iff`, and
  `Papers.«arxiv-2301.00032».generalized_blackwell_isLeast_of_selector`: infimum and
  attained-minimum formulations of the generalized Blackwell principle of irrelevant information.
* `Papers.«arxiv-2301.00032».blackwell_irrelevant_info_sInf_eq`,
  `Papers.«arxiv-2301.00032».blackwell_irrelevant_info_iInf_eq`, and
  `Papers.«arxiv-2301.00032».blackwell_irrelevant_info_min_iff`: specialization to jointly
  distributed $(X, Y)$ and second projection $(x, y) \mapsto y$.

## Source correspondence

* `BL_DI_v1.tex`, Section 3.1.2, Lemma 3 (`lm:gen_Blackwell`, Eq. `eq:gen_Blackwell`,
  lines 352–357) and Appendix C (`appd:lm:gen_Blackwell`, lines 941–955).
* `BL_DI_v1.tex`, Section 3.1.2, Remark (`BL_DI_v1.tex:358-363`).

## Formalization notes

On non-compact estimate spaces $\widehat{Y}$, the infimum over measurable estimators need not be
attained without lower-attainment assumptions; we formalize both the unconditional infimum equality
(`sInf` / `iInf`) under bounded measurable loss and the exact `IsLeast` equivalence for attained
minima. See `Papers/arxiv-2301.00032/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

section SufficiencyReduction

variable {Ω X Y YHat : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Extended quantile selector on $Y \times \mathbb{R}$ associated with a Markov kernel
$\kappa : \mathrm{Kernel}\; Y\; \mathbb{R}$, agreeing with $(\kappa y).\mathrm{quantile}$ on the
open unit interval $(0, 1)$ and defaulting to $0$ outside $(0, 1)$. -/
private def kernelQuantileReal (κ : Kernel Y ℝ) (p : Y × ℝ) : ℝ :=
  if h : p.2 ∈ Ioo (0 : ℝ) 1 then (κ p.1).quantile (⟨p.2, h⟩ : Ioo (0 : ℝ) 1) else 0

private lemma measurable_kernelQuantileReal (κ : Kernel Y ℝ) [IsMarkovKernel κ] :
    Measurable (kernelQuantileReal κ) := by
  classical
  have hS : MeasurableSet {p : Y × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage measurable_snd
  have hq : Measurable (fun q : Y × Ioo (0 : ℝ) 1 ↦ (κ q.1).quantile q.2) :=
    Measure.measurable_quantile_cdf_family κ κ.measurable fun y ↦ inferInstance
  refine Measurable.dite (s := {p : Y × ℝ | p.2 ∈ Ioo (0 : ℝ) 1})
    (f := fun p ↦ (κ p.1.1).quantile (⟨p.1.2, p.2⟩ : Ioo (0 : ℝ) 1))
    (g := fun _ ↦ (0 : ℝ)) ?_ measurable_const hS
  exact hq.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
    (Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe)))

private lemma map_kernelQuantileReal_volume_Ioo (κ : Kernel Y ℝ) [IsMarkovKernel κ] (y : Y) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ kernelQuantileReal κ (y, u)) = κ y := by
  have hae : (fun u : ℝ ↦ kernelQuantileReal κ (y, u))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (κ y).quantile := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp [kernelQuantileReal, hu]
  rw [Measure.map_congr hae]
  exact Measure.map_quantile_volume_Ioo (κ y)

private lemma map_prod_kernelQuantileReal_eq_compProd (ν_Y : Measure Y) [IsProbabilityMeasure ν_Y]
    (κ : Kernel Y ℝ) [IsMarkovKernel κ] :
    (ν_Y.prod (volume.restrict (Ioo (0 : ℝ) 1))).map
        (fun p : Y × ℝ ↦ (p.1, kernelQuantileReal κ p)) = ν_Y ⊗ₘ κ := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hmap_meas : Measurable (fun p : Y × ℝ ↦ (p.1, kernelQuantileReal κ p)) :=
    measurable_fst.prodMk (measurable_kernelQuantileReal κ)
  ext s hs
  rw [Measure.map_apply hmap_meas hs, Measure.prod_apply (hmap_meas hs), Measure.compProd_apply hs]
  refine lintegral_congr fun y ↦ ?_
  have hslice : Prod.mk y ⁻¹' ((fun p : Y × ℝ ↦ (p.1, kernelQuantileReal κ p)) ⁻¹' s) =
      (fun u : ℝ ↦ kernelQuantileReal κ (y, u)) ⁻¹' (Prod.mk y ⁻¹' s) := rfl
  have hmeas_y : Measurable (fun u : ℝ ↦ kernelQuantileReal κ (y, u)) :=
    (measurable_kernelQuantileReal κ).comp measurable_prodMk_left
  rw [hslice, ← Measure.map_apply hmeas_y (hs.preimage measurable_prodMk_left)]
  change ((volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ kernelQuantileReal κ (y, u)))
      (Prod.mk y ⁻¹' s) = κ y (Prod.mk y ⁻¹' s)
  rw [map_kernelQuantileReal_volume_Ioo κ y]

/-- **Measurable sufficiency reduction on a probability space.**
Given a probability measure $\mu$ on $X$, measurable maps $f : X \to Y$ and $g : X \to \widehat{Y}$
into a nonempty standard Borel space $\widehat{Y}$, and a measurable loss
$\ell : Y \times \widehat{Y} \to \mathbb{R}$ such that $x \mapsto \ell(f(x), g(x))$ is
$\mu$-integrable, there exists a measurable map $h : Y \to \widehat{Y}$ such that
$x \mapsto \ell(f(x), h(f(x)))$ is $\mu$-integrable and achieves expected loss no larger than
$g$. -/
theorem exists_measurable_comp_integral_le [StandardBorelSpace YHat] [Nonempty YHat]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} {g : X → YHat} {ℓ : Y × YHat → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hℓ : Measurable ℓ)
    (hInt : Integrable (fun x ↦ ℓ (f x, g x)) μ) :
    ∃ h : Y → YHat, Measurable h ∧ Integrable (fun x ↦ ℓ (f x, h (f x))) μ ∧
      ∫ x, ℓ (f x, h (f x)) ∂μ ≤ ∫ x, ℓ (f x, g x) ∂μ := by
  let e : YHat → ℝ := embeddingReal YHat
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal YHat
  obtain ⟨inv_e, hinv_meas, hinv_comp⟩ :=
    he.exists_measurable_extend measurable_id (fun _ ↦ ‹Nonempty YHat›)
  have hinv : ∀ yhat : YHat, inv_e (e yhat) = yhat := congr_fun hinv_comp
  let pairMap : X → Y × ℝ := fun x ↦ (f x, e (g x))
  have hpair : Measurable pairMap := hf.prodMk (he.measurable.comp hg)
  let ρ : Measure (Y × ℝ) := μ.map pairMap
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr inferInstance
  have hρ_fst : ρ.fst = μ.map f := Measure.fst_map_prodMk hf (he.measurable.comp hg)
  let κ : Kernel Y ℝ := ρ.condKernel
  have hdis : (μ.map f) ⊗ₘ κ = ρ := by
    simpa [κ, hρ_fst] using Measure.disintegrate ρ ρ.condKernel
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have _ : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let q : Y × ℝ → YHat := fun p ↦ inv_e (kernelQuantileReal κ p)
  have hq_meas : Measurable q := hinv_meas.comp (measurable_kernelQuantileReal κ)
  have hmap_eq : ((μ.map f).prod ν).map (fun p : Y × ℝ ↦ (p.1, kernelQuantileReal κ p)) = ρ :=
    (map_prod_kernelQuantileReal_eq_compProd (μ.map f) κ).trans hdis
  let Φ : Y × ℝ → ℝ := fun yr ↦ ℓ (yr.1, inv_e yr.2)
  have hΦ_meas : Measurable Φ := hℓ.comp (measurable_fst.prodMk (hinv_meas.comp measurable_snd))
  have hΦ_comp : (fun x ↦ Φ (pairMap x)) = fun x ↦ ℓ (f x, g x) := by
    ext x
    simp [Φ, pairMap, hinv]
  have hΦ_int_ρ : Integrable Φ ρ := by
    rw [integrable_map_measure hΦ_meas.aestronglyMeasurable hpair.aemeasurable]
    simpa [Function.comp_def, hΦ_comp] using hInt
  have hΦ_eq_I : ∫ yr, Φ yr ∂ρ = ∫ x, ℓ (f x, g x) ∂μ := by
    rw [integral_map hpair.aemeasurable hΦ_meas.aestronglyMeasurable]
    simp [hΦ_comp]
  have hq_meas_pair : Measurable (fun p : Y × ℝ ↦ (p.1, kernelQuantileReal κ p)) :=
    measurable_fst.prodMk (measurable_kernelQuantileReal κ)
  have hΨ_int : Integrable (fun p : Y × ℝ ↦ ℓ (p.1, q p)) ((μ.map f).prod ν) := by
    have h1 : Integrable Φ
        (((μ.map f).prod ν).map (fun p : Y × ℝ ↦ (p.1, kernelQuantileReal κ p))) := by
      rwa [hmap_eq]
    rw [integrable_map_measure hΦ_meas.aestronglyMeasurable hq_meas_pair.aemeasurable] at h1
    simpa [Function.comp_def, Φ, q] using h1
  have hΨ_eq_I : ∫ p, ℓ (p.1, q p) ∂((μ.map f).prod ν) = ∫ x, ℓ (f x, g x) ∂μ := by
    have h1 : ∫ yr, Φ yr
        ∂(((μ.map f).prod ν).map (fun p : Y × ℝ ↦ (p.1, kernelQuantileReal κ p))) =
        ∫ yr, Φ yr ∂ρ := by
      rw [hmap_eq]
    rw [integral_map hq_meas_pair.aemeasurable hΦ_meas.aestronglyMeasurable] at h1
    simpa [Φ, q, hΦ_eq_I] using h1
  have hae_mapf : ∀ᵐ u ∂ν, Integrable (fun y ↦ ℓ (y, q (y, u))) (μ.map f) :=
    ((integrable_prod_iff' hΨ_int.aestronglyMeasurable).mp hΨ_int).1
  have hslice_meas : ∀ u : ℝ, Measurable (fun y : Y ↦ ℓ (y, q (y, u))) := fun u ↦
    hℓ.comp (measurable_id.prodMk (hq_meas.comp measurable_prodMk_right))
  have hae_int : ∀ᵐ u ∂ν, Integrable (fun x ↦ ℓ (f x, q (f x, u))) μ := by
    filter_upwards [hae_mapf] with u hu
    rwa [integrable_map_measure (hslice_meas u).aestronglyMeasurable hf.aemeasurable] at hu
  have hslice_eq : ∀ u : ℝ,
      ∫ y, ℓ (y, q (y, u)) ∂(μ.map f) = ∫ x, ℓ (f x, q (f x, u)) ∂μ := fun u ↦
    integral_map hf.aemeasurable (hslice_meas u).aestronglyMeasurable
  let J : ℝ → ℝ := fun u ↦ ∫ x, ℓ (f x, q (f x, u)) ∂μ
  let I : ℝ := ∫ x, ℓ (f x, g x) ∂μ
  have hJ_int : Integrable J ν := by
    simpa [J, hslice_eq] using hΨ_int.integral_prod_right
  have hJ_integral : ∫ u, J u ∂ν = I := by
    calc
      ∫ u, J u ∂ν = ∫ u, (∫ y, ℓ (y, q (y, u)) ∂(μ.map f)) ∂ν := by
        simp_rw [J, hslice_eq]
      _ = ∫ p, ℓ (p.1, q p) ∂((μ.map f).prod ν) := (integral_prod_symm _ hΨ_int).symm
      _ = I := hΨ_eq_I
  have hex : ∃ u₀ : ℝ, Integrable (fun x ↦ ℓ (f x, q (f x, u₀))) μ ∧ J u₀ ≤ I := by
    by_contra hno
    push Not at hno
    have hae_gt : ∀ᵐ u ∂ν, 0 < J u - I := by
      filter_upwards [hae_int] with u hu
      exact sub_pos.mpr (hno u hu)
    have hae_nonneg : 0 ≤ᵐ[ν] fun u ↦ J u - I := hae_gt.mono fun _ hu ↦ hu.le
    have hsupp : ν (Function.support fun u ↦ J u - I) ≠ 0 := by
      intro hzero
      have hae_zero : ∀ᵐ u ∂ν, J u - I = 0 := by
        rw [ae_iff]
        exact hzero
      have hfalse : ∀ᵐ _ ∂ν, False := by
        filter_upwards [hae_gt, hae_zero] with u hpos hz
        exact hpos.ne' hz
      simp [ae_iff] at hfalse
    have hpos_int : 0 < ∫ u, (J u - I) ∂ν :=
      (integral_pos_iff_support_of_nonneg_ae hae_nonneg (hJ_int.sub (integrable_const I))).mpr
        (pos_iff_ne_zero.mpr hsupp)
    have hzero_int : ∫ u, (J u - I) ∂ν = 0 := by
      rw [integral_sub hJ_int (integrable_const I), hJ_integral, integral_const, probReal_univ,
        one_smul, sub_self]
    exact hpos_int.ne' hzero_int
  obtain ⟨u₀, hu₀_int, hu₀_le⟩ := hex
  refine ⟨fun y ↦ q (y, u₀), hq_meas.comp measurable_prodMk_right, hu₀_int, hu₀_le⟩

/-- Bounded-loss specialization of `exists_measurable_comp_integral_le`. -/
theorem exists_measurable_comp_integral_le_of_bdd [StandardBorelSpace YHat] [Nonempty YHat]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → Y} {g : X → YHat} {ℓ : Y × YHat → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) :
    ∃ h : Y → YHat, Measurable h ∧ Integrable (fun x ↦ ℓ (f x, h (f x))) μ ∧
      ∫ x, ℓ (f x, h (f x)) ∂μ ≤ ∫ x, ℓ (f x, g x) ∂μ := by
  obtain ⟨M, hM⟩ := hbdd
  have hInt : Integrable (fun x ↦ ℓ (f x, g x)) μ :=
    Integrable.of_bound (hℓ.comp (hf.prodMk hg)).aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM (f x, g x))
  exact exists_measurable_comp_integral_le μ hf hg hℓ hInt

/-- Random-variable formulation of `exists_measurable_comp_integral_le` for $X : \Omega \to X_0$ on
$(\Omega, P)$. -/
theorem exists_measurable_comp_expectation_le [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {f : X → Y} {g : X → YHat}
    {ℓ : Y × YHat → ℝ} (hX : Measurable X_rv) (hf : Measurable f) (hg : Measurable g)
    (hℓ : Measurable ℓ) (hInt : Integrable (fun ω ↦ ℓ (f (X_rv ω), g (X_rv ω))) P) :
    ∃ h : Y → YHat, Measurable h ∧
      Integrable (fun ω ↦ ℓ (f (X_rv ω), h (f (X_rv ω)))) P ∧
      ∫ ω, ℓ (f (X_rv ω), h (f (X_rv ω))) ∂P ≤ ∫ ω, ℓ (f (X_rv ω), g (X_rv ω)) ∂P := by
  have _ : IsProbabilityMeasure (P.map X_rv) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hfg_meas : Measurable (fun x ↦ ℓ (f x, g x)) := hℓ.comp (hf.prodMk hg)
  have hInt_map : Integrable (fun x ↦ ℓ (f x, g x)) (P.map X_rv) := by
    rwa [integrable_map_measure hfg_meas.aestronglyMeasurable hX.aemeasurable]
  obtain ⟨h, hh_meas, hh_int_map, hh_le⟩ :=
    exists_measurable_comp_integral_le (P.map X_rv) hf hg hℓ hInt_map
  have hfh_meas : Measurable (fun x ↦ ℓ (f x, h (f x))) :=
    hℓ.comp (hf.prodMk (hh_meas.comp hf))
  have hh_int : Integrable (fun ω ↦ ℓ (f (X_rv ω), h (f (X_rv ω)))) P := by
    rwa [integrable_map_measure hfh_meas.aestronglyMeasurable hX.aemeasurable] at hh_int_map
  refine ⟨h, hh_meas, hh_int, ?_⟩
  rw [integral_map hX.aemeasurable hfh_meas.aestronglyMeasurable,
    integral_map hX.aemeasurable hfg_meas.aestronglyMeasurable] at hh_le
  exact hh_le

/-- Bounded-loss random-variable specialization of `exists_measurable_comp_expectation_le`. -/
theorem exists_measurable_comp_expectation_le_of_bdd [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {f : X → Y} {g : X → YHat}
    {ℓ : Y × YHat → ℝ} (hX : Measurable X_rv) (hf : Measurable f) (hg : Measurable g)
    (hℓ : Measurable ℓ) (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) :
    ∃ h : Y → YHat, Measurable h ∧
      Integrable (fun ω ↦ ℓ (f (X_rv ω), h (f (X_rv ω)))) P ∧
      ∫ ω, ℓ (f (X_rv ω), h (f (X_rv ω))) ∂P ≤ ∫ ω, ℓ (f (X_rv ω), g (X_rv ω)) ∂P := by
  obtain ⟨M, hM⟩ := hbdd
  have hInt : Integrable (fun ω ↦ ℓ (f (X_rv ω), g (X_rv ω))) P :=
    Integrable.of_bound (hℓ.comp ((hf.comp hX).prodMk (hg.comp hX))).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM (f (X_rv ω), g (X_rv ω)))
  exact exists_measurable_comp_expectation_le P hX hf hg hℓ hInt

end SufficiencyReduction

section MeasurableRiskSetDefs

variable {Ω X Y YHat : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace YHat]

/-- Set of expected risks $\mathbb{E}[\ell(f(X), g(X))]$ attained by measurable estimators
$g : X \to \widehat{Y}$. -/
def measurableRiskSet (P : Measure Ω) (X_rv : Ω → X) (f : X → Y) (ℓ : Y × YHat → ℝ) : Set ℝ :=
  {r | ∃ g : X → YHat, Measurable g ∧ r = ∫ ω, ℓ (f (X_rv ω), g (X_rv ω)) ∂P}

lemma measurableRiskSet_def (P : Measure Ω) (X_rv : Ω → X) (f : X → Y) (ℓ : Y × YHat → ℝ) :
    measurableRiskSet P X_rv f ℓ =
      {r | ∃ g : X → YHat, Measurable g ∧ r = ∫ ω, ℓ (f (X_rv ω), g (X_rv ω)) ∂P} := by
  rfl

@[simp]
lemma mem_measurableRiskSet_iff {P : Measure Ω} {X_rv : Ω → X} {f : X → Y} {ℓ : Y × YHat → ℝ}
    {r : ℝ} :
    r ∈ measurableRiskSet P X_rv f ℓ ↔
      ∃ g : X → YHat, Measurable g ∧ r = ∫ ω, ℓ (f (X_rv ω), g (X_rv ω)) ∂P := by
  rfl

/-- `measurableRiskSet` is nonempty whenever $\widehat{Y}$ is nonempty. -/
theorem nonempty_measurableRiskSet [Nonempty YHat] (P : Measure Ω) (X_rv : Ω → X) (f : X → Y)
    (ℓ : Y × YHat → ℝ) :
    (measurableRiskSet P X_rv f ℓ).Nonempty := by
  obtain ⟨y₀⟩ := ‹Nonempty YHat›
  exact ⟨_, fun _ ↦ y₀, measurable_const, rfl⟩

/-- Under a uniform bound $|\ell(p)| \le M$ on a probability space, `measurableRiskSet` is bounded
below. -/
theorem bddBelow_measurableRiskSet (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → X)
    (f : X → Y) {ℓ : Y × YHat → ℝ} (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) :
    BddBelow (measurableRiskSet P X_rv f ℓ) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨-|M|, ?_⟩
  rintro r ⟨g, -, rfl⟩
  have hnorm : ‖∫ ω, ℓ (f (X_rv ω), g (X_rv ω)) ∂P‖ ≤ |M| := by
    refine (norm_integral_le_of_norm_le_const (C := |M|)
      (Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact (hM _).trans (le_abs_self M)
  rw [Real.norm_eq_abs] at hnorm
  exact neg_le_of_abs_le hnorm

end MeasurableRiskSetDefs

section SufficientRiskSetDefs

variable {Ω X Y YHat : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Set of expected risks $\mathbb{E}[\ell(f(X), h(f(X)))]$ attained by measurable estimators
$h : Y \to \widehat{Y}$ depending only on $f(X)$. -/
def sufficientRiskSet (P : Measure Ω) (X_rv : Ω → X) (f : X → Y) (ℓ : Y × YHat → ℝ) : Set ℝ :=
  {r | ∃ h : Y → YHat, Measurable h ∧ r = ∫ ω, ℓ (f (X_rv ω), h (f (X_rv ω))) ∂P}

lemma sufficientRiskSet_def (P : Measure Ω) (X_rv : Ω → X) (f : X → Y) (ℓ : Y × YHat → ℝ) :
    sufficientRiskSet P X_rv f ℓ =
      {r | ∃ h : Y → YHat, Measurable h ∧ r = ∫ ω, ℓ (f (X_rv ω), h (f (X_rv ω))) ∂P} := by
  rfl

@[simp]
lemma mem_sufficientRiskSet_iff {P : Measure Ω} {X_rv : Ω → X} {f : X → Y} {ℓ : Y × YHat → ℝ}
    {r : ℝ} :
    r ∈ sufficientRiskSet P X_rv f ℓ ↔
      ∃ h : Y → YHat, Measurable h ∧ r = ∫ ω, ℓ (f (X_rv ω), h (f (X_rv ω))) ∂P := by
  rfl

/-- `sufficientRiskSet` is nonempty whenever $\widehat{Y}$ is nonempty. -/
theorem nonempty_sufficientRiskSet [Nonempty YHat] (P : Measure Ω) (X_rv : Ω → X) (f : X → Y)
    (ℓ : Y × YHat → ℝ) :
    (sufficientRiskSet P X_rv f ℓ).Nonempty := by
  obtain ⟨y₀⟩ := ‹Nonempty YHat›
  exact ⟨_, fun _ ↦ y₀, measurable_const, rfl⟩

end SufficientRiskSetDefs

section GeneralizedBlackwell

variable {Ω X Y YHat : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Every factored measurable estimator $h \circ f$ is in particular a measurable estimator on $X$,
so `sufficientRiskSet ⊆ measurableRiskSet`. -/
theorem sufficientRiskSet_subset_measurableRiskSet (P : Measure Ω) (X_rv : Ω → X)
    {f : X → Y} (hf : Measurable f) (ℓ : Y × YHat → ℝ) :
    sufficientRiskSet P X_rv f ℓ ⊆ measurableRiskSet P X_rv f ℓ := by
  rintro r ⟨h, hh, rfl⟩
  exact ⟨h ∘ f, hh.comp hf, rfl⟩

/-- Under a uniform bound $|\ell(p)| \le M$ on a probability space, `sufficientRiskSet` is bounded
below. -/
theorem bddBelow_sufficientRiskSet (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → X)
    {f : X → Y} (hf : Measurable f) {ℓ : Y × YHat → ℝ} (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) :
    BddBelow (sufficientRiskSet P X_rv f ℓ) :=
  (bddBelow_measurableRiskSet P X_rv f hbdd).mono
    (sufficientRiskSet_subset_measurableRiskSet P X_rv hf ℓ)

/-- **Generalized Blackwell's principle of irrelevant information (`sInf` form).**
For bounded measurable $\ell : Y \times \widehat{Y} \to \mathbb{R}$, measurable $f : X \to Y$, and
measurable $X : \Omega \to X_0$ on a probability space, taking the infimum of
$\mathbb{E}[\ell(f(X), g(X))]$ over all measurable $g : X \to \widehat{Y}$ equals the infimum over
all measurable $h : Y \to \widehat{Y}$ applied to $f(X)$. -/
theorem generalized_blackwell_sInf_eq [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {f : X → Y} {ℓ : Y × YHat → ℝ}
    (hX : Measurable X_rv) (hf : Measurable f) (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) :
    sInf (measurableRiskSet P X_rv f ℓ) = sInf (sufficientRiskSet P X_rv f ℓ) := by
  apply le_antisymm
  · refine le_csInf (nonempty_sufficientRiskSet P X_rv f ℓ) fun r hr ↦ ?_
    exact csInf_le (bddBelow_measurableRiskSet P X_rv f hbdd)
      (sufficientRiskSet_subset_measurableRiskSet P X_rv hf ℓ hr)
  · refine le_csInf (nonempty_measurableRiskSet P X_rv f ℓ) ?_
    rintro r ⟨g, hg, rfl⟩
    obtain ⟨h, hh, -, hle⟩ := exists_measurable_comp_expectation_le_of_bdd P hX hf hg hℓ hbdd
    exact (csInf_le (bddBelow_sufficientRiskSet P X_rv hf hbdd) ⟨h, hh, rfl⟩).trans hle

/-- **Generalized Blackwell's principle of irrelevant information (`iInf` form).**
Indexed-infimum formulation over the subtypes `{g : X → YHat // Measurable g}` and
`{h : Y → YHat // Measurable h}`. -/
theorem generalized_blackwell_iInf_eq [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {f : X → Y} {ℓ : Y × YHat → ℝ}
    (hX : Measurable X_rv) (hf : Measurable f) (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) :
    (⨅ g : {g : X → YHat // Measurable g}, ∫ ω, ℓ (f (X_rv ω), g.1 (X_rv ω)) ∂P) =
      ⨅ h : {h : Y → YHat // Measurable h}, ∫ ω, ℓ (f (X_rv ω), h.1 (f (X_rv ω))) ∂P := by
  have h1 : range (fun g : {g : X → YHat // Measurable g} ↦
      ∫ ω, ℓ (f (X_rv ω), g.1 (X_rv ω)) ∂P) = measurableRiskSet P X_rv f ℓ := by
    ext r
    simp [eq_comm]
  have h2 : range (fun h : {h : Y → YHat // Measurable h} ↦
      ∫ ω, ℓ (f (X_rv ω), h.1 (f (X_rv ω))) ∂P) = sufficientRiskSet P X_rv f ℓ := by
    ext r
    simp [eq_comm]
  rw [iInf, iInf, h1, h2]
  exact generalized_blackwell_sInf_eq P hX hf hℓ hbdd

/-- **Attained-minimum equivalence for generalized Blackwell's principle (integrable form).**
Whenever every measurable estimator yields an integrable loss, a real value $v$ is the least
element of `measurableRiskSet` if and only if $v$ is the least element of `sufficientRiskSet`. -/
theorem generalized_blackwell_min_iff_of_integrable [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {f : X → Y} {ℓ : Y × YHat → ℝ}
    (hX : Measurable X_rv) (hf : Measurable f) (hℓ : Measurable ℓ)
    (hInt : ∀ g : X → YHat, Measurable g → Integrable (fun ω ↦ ℓ (f (X_rv ω), g (X_rv ω))) P)
    (v : ℝ) :
    IsLeast (measurableRiskSet P X_rv f ℓ) v ↔ IsLeast (sufficientRiskSet P X_rv f ℓ) v := by
  have hsub := sufficientRiskSet_subset_measurableRiskSet P X_rv hf ℓ
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hmin⟩
    obtain ⟨h, hh, -, hle⟩ :=
      exists_measurable_comp_expectation_le P hX hf hg hℓ (hInt g hg)
    have hmem : (∫ ω, ℓ (f (X_rv ω), h (f (X_rv ω))) ∂P) ∈ sufficientRiskSet P X_rv f ℓ :=
      ⟨h, hh, rfl⟩
    have heq : ∫ ω, ℓ (f (X_rv ω), g (X_rv ω)) ∂P = ∫ ω, ℓ (f (X_rv ω), h (f (X_rv ω))) ∂P :=
      le_antisymm (hmin (hsub hmem)) hle
    exact ⟨heq ▸ hmem, fun r hr ↦ hmin (hsub hr)⟩
  · rintro ⟨hv_mem, hv_lb⟩
    refine ⟨hsub hv_mem, ?_⟩
    rintro r ⟨g, hg, rfl⟩
    obtain ⟨h, hh, -, hle⟩ :=
      exists_measurable_comp_expectation_le P hX hf hg hℓ (hInt g hg)
    exact (hv_lb ⟨h, hh, rfl⟩).trans hle

/-- **Attained-minimum equivalence for generalized Blackwell's principle (bounded loss).**
Under bounded measurable loss $\ell$, $v$ is the minimum expected risk over all measurable
$g : X \to \widehat{Y}$ if and only if $v$ is the minimum expected risk over all measurable
$h : Y \to \widehat{Y}$ applied to $f(X)$. -/
theorem generalized_blackwell_min_iff [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {f : X → Y} {ℓ : Y × YHat → ℝ}
    (hX : Measurable X_rv) (hf : Measurable f) (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) (v : ℝ) :
    IsLeast (measurableRiskSet P X_rv f ℓ) v ↔ IsLeast (sufficientRiskSet P X_rv f ℓ) v := by
  obtain ⟨M, hM⟩ := hbdd
  refine generalized_blackwell_min_iff_of_integrable P hX hf hℓ (fun g hg ↦ ?_) v
  exact Integrable.of_bound (hℓ.comp ((hf.comp hX).prodMk (hg.comp hX))).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM (f (X_rv ω), g (X_rv ω)))

/-- If $h_* : Y \to \widehat{Y}$ is a measurable pointwise minimizer satisfying
$\ell(y, h_*(y)) \le \ell(y, \hat y)$ for all $(y, \hat y)$ and all measurable estimators yield
integrable losses, then $h_*$ attains the minimum of both `sufficientRiskSet` and
`measurableRiskSet`. -/
theorem generalized_blackwell_isLeast_of_selector_of_integrable
    (P : Measure Ω) {X_rv : Ω → X} {f : X → Y} {ℓ : Y × YHat → ℝ} {h_star : Y → YHat}
    (hf : Measurable f) (hh_star : Measurable h_star)
    (hsel : ∀ y yhat, ℓ (y, h_star y) ≤ ℓ (y, yhat))
    (hInt : ∀ g : X → YHat, Measurable g → Integrable (fun ω ↦ ℓ (f (X_rv ω), g (X_rv ω))) P) :
    IsLeast (sufficientRiskSet P X_rv f ℓ) (∫ ω, ℓ (f (X_rv ω), h_star (f (X_rv ω))) ∂P) ∧
      IsLeast (measurableRiskSet P X_rv f ℓ) (∫ ω, ℓ (f (X_rv ω), h_star (f (X_rv ω))) ∂P) := by
  have hInt_star : Integrable (fun ω ↦ ℓ (f (X_rv ω), h_star (f (X_rv ω)))) P :=
    hInt (h_star ∘ f) (hh_star.comp hf)
  have hmeas_least :
      IsLeast (measurableRiskSet P X_rv f ℓ) (∫ ω, ℓ (f (X_rv ω), h_star (f (X_rv ω))) ∂P) := by
    refine ⟨⟨h_star ∘ f, hh_star.comp hf, rfl⟩, ?_⟩
    rintro r ⟨g, hg, rfl⟩
    exact integral_mono hInt_star (hInt g hg) fun ω ↦ hsel (f (X_rv ω)) (g (X_rv ω))
  refine ⟨⟨⟨h_star, hh_star, rfl⟩, fun r hr ↦
    hmeas_least.2 (sufficientRiskSet_subset_measurableRiskSet P X_rv hf ℓ hr)⟩, hmeas_least⟩

/-- Bounded-loss version of `generalized_blackwell_isLeast_of_selector_of_integrable`: a measurable
pointwise selector $h_* : Y \to \widehat{Y}$ attains the minimum of both `sufficientRiskSet` and
`measurableRiskSet`. -/
theorem generalized_blackwell_isLeast_of_selector (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → X} {f : X → Y} {ℓ : Y × YHat → ℝ} {h_star : Y → YHat}
    (hX : Measurable X_rv) (hf : Measurable f) (hℓ : Measurable ℓ) (hh_star : Measurable h_star)
    (hsel : ∀ y yhat, ℓ (y, h_star y) ≤ ℓ (y, yhat)) (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) :
    IsLeast (sufficientRiskSet P X_rv f ℓ) (∫ ω, ℓ (f (X_rv ω), h_star (f (X_rv ω))) ∂P) ∧
      IsLeast (measurableRiskSet P X_rv f ℓ) (∫ ω, ℓ (f (X_rv ω), h_star (f (X_rv ω))) ∂P) := by
  obtain ⟨M, hM⟩ := hbdd
  refine generalized_blackwell_isLeast_of_selector_of_integrable P hf hh_star hsel fun g hg ↦ ?_
  exact Integrable.of_bound (hℓ.comp ((hf.comp hX).prodMk (hg.comp hX))).aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM (f (X_rv ω), g (X_rv ω)))

end GeneralizedBlackwell

/-! ### Classical Blackwell's principle of irrelevant information (`BL_DI_v1.tex:358-363`) -/

section ClassicalBlackwellRemark

variable {Ω X Y YHat : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- For jointly distributed random variables $X : \Omega \to X_0$ and $Y : \Omega \to Y_0$, any
measurable estimator $g : X_0 \times Y_0 \to \widehat{Y}$ can be replaced by a measurable estimator
$h : Y_0 \to \widehat{Y}$ depending only on $Y$ without increasing $\mathbb{E}[\ell(Y, \cdot)]$. -/
theorem exists_measurable_snd_expectation_le [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {Y_rv : Ω → Y}
    {g : X × Y → YHat} {ℓ : Y × YHat → ℝ} (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (hg : Measurable g) (hℓ : Measurable ℓ)
    (hInt : Integrable (fun ω ↦ ℓ (Y_rv ω, g (X_rv ω, Y_rv ω))) P) :
    ∃ h : Y → YHat, Measurable h ∧ Integrable (fun ω ↦ ℓ (Y_rv ω, h (Y_rv ω))) P ∧
      ∫ ω, ℓ (Y_rv ω, h (Y_rv ω)) ∂P ≤ ∫ ω, ℓ (Y_rv ω, g (X_rv ω, Y_rv ω)) ∂P :=
  exists_measurable_comp_expectation_le (X_rv := fun ω ↦ (X_rv ω, Y_rv ω)) (f := Prod.snd)
    P (hX.prodMk hY) measurable_snd hg hℓ hInt

/-- **Classical Blackwell's principle of irrelevant information (`sInf` form).**
Specializing the generalized Blackwell principle to the pair $(X, Y)$ and second projection
$\mathrm{Prod.snd} : X_0 \times Y_0 \to Y_0$ shows that conditioning an estimator on $X$ in
addition to $Y$ cannot lower the infimum Bayes risk of estimating a loss depending only on
$(Y, \widehat{Y})$. -/
theorem blackwell_irrelevant_info_sInf_eq [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {Y_rv : Ω → Y} {ℓ : Y × YHat → ℝ}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) :
    sInf {r : ℝ | ∃ g : X × Y → YHat, Measurable g ∧
        r = ∫ ω, ℓ (Y_rv ω, g (X_rv ω, Y_rv ω)) ∂P} =
      sInf {r : ℝ | ∃ h : Y → YHat, Measurable h ∧ r = ∫ ω, ℓ (Y_rv ω, h (Y_rv ω)) ∂P} :=
  generalized_blackwell_sInf_eq (X_rv := fun ω ↦ (X_rv ω, Y_rv ω)) (f := Prod.snd)
    P (hX.prodMk hY) measurable_snd hℓ hbdd

/-- **Classical Blackwell's principle of irrelevant information (`iInf` form).** -/
theorem blackwell_irrelevant_info_iInf_eq [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {Y_rv : Ω → Y} {ℓ : Y × YHat → ℝ}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) :
    (⨅ g : {g : X × Y → YHat // Measurable g}, ∫ ω, ℓ (Y_rv ω, g.1 (X_rv ω, Y_rv ω)) ∂P) =
      ⨅ h : {h : Y → YHat // Measurable h}, ∫ ω, ℓ (Y_rv ω, h.1 (Y_rv ω)) ∂P :=
  generalized_blackwell_iInf_eq (X_rv := fun ω ↦ (X_rv ω, Y_rv ω)) (f := Prod.snd)
    P (hX.prodMk hY) measurable_snd hℓ hbdd

/-- **Classical Blackwell's principle of irrelevant information (attained-minimum form).** -/
theorem blackwell_irrelevant_info_min_iff [StandardBorelSpace YHat] [Nonempty YHat]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → X} {Y_rv : Ω → Y} {ℓ : Y × YHat → ℝ}
    (hX : Measurable X_rv) (hY : Measurable Y_rv) (hℓ : Measurable ℓ)
    (hbdd : ∃ M : ℝ, ∀ p, |ℓ p| ≤ M) (v : ℝ) :
    IsLeast {r : ℝ | ∃ g : X × Y → YHat, Measurable g ∧
        r = ∫ ω, ℓ (Y_rv ω, g (X_rv ω, Y_rv ω)) ∂P} v ↔
      IsLeast {r : ℝ | ∃ h : Y → YHat, Measurable h ∧
        r = ∫ ω, ℓ (Y_rv ω, h (Y_rv ω)) ∂P} v :=
  generalized_blackwell_min_iff (X_rv := fun ω ↦ (X_rv ω, Y_rv ω)) (f := Prod.snd)
    P (hX.prodMk hY) measurable_snd hℓ hbdd v

end ClassicalBlackwellRemark

end Papers.arxiv_2301_00032
