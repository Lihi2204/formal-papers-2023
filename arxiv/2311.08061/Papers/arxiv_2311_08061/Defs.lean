module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital Saha and Suchandan Kayal,
"Copula-based extropy measures, properties and dependence in bivariate distributions",
arXiv:2311.08061 (v1), https://arxiv.org/abs/2311.08061.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.08061/README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Dependence.Concordance.GradeCorrelation
public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar

import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.Real

/-!
# Copula Reflections, Sklar Pushforwards, Density Bridges, and Copula Extropy

Core definitions and transformation laws for Sections 1--2 of Saha and Kayal (`arXiv:2311.08061v1`),
including mixed-monotone coordinate reflections (`Copula.flipFst`, `Copula.flipSnd`), Sklar and
survival copula pushforward identities, Radon--Nikodym copula densities, bivariate and multivariate
copula extropy (`CEx`), copula entropy (`S_c`), continuous-density evaluation bridges, and
reflection/transposition invariance of copula extropy.

## Main declarations

* `Papers.«arxiv-2311.08061».Copula.flipFst`, `Papers.«arxiv-2311.08061».Copula.flipSnd`:
  mixed-monotone copula transformations together with involutions, survival/transpose commutation,
  and Sklar/survival pushforward identities under strict monotone-antitone coordinate maps.
* `Papers.«arxiv-2311.08061».nullSingletonClass_of_absolutelyContinuous`: atom-freeness of Borel
  measures on `ℝ` absolutely continuous with respect to Lebesgue measure.
* `Papers.«arxiv-2311.08061».Copula.density`, `Papers.«arxiv-2311.08061».Copula.copulaExtropy`,
  `Papers.«arxiv-2311.08061».copulaExtropy`, `Papers.«arxiv-2311.08061».copulaExtropyFun`,
  `Papers.«arxiv-2311.08061».multivarCopulaExtropy`,
  `Papers.«arxiv-2311.08061».Copula.copulaEntropy`, `Papers.«arxiv-2311.08061».copulaEntropy`,
  `Papers.«arxiv-2311.08061».copulaEntropyFun`: copula density, bivariate and multivariate copula
  extropy, copula entropy, continuous-density evaluation bridges, and reflection/transpose
  invariance of `Copula.copulaExtropy`.

## Source correspondence

* `\label{eq1.8}`, `\label{de2.1}`, `\label{eq2.1}`, `\label{eq2.4*}`, and the multivariate
  remark in Section 2 of `paper-ss-modified.tex`:
  `Copula.flipFst`, `Copula.flipSnd`, `Copula.density`, `Copula.copulaExtropy`, `copulaExtropy`,
  `copulaExtropyFun`, `multivarCopulaExtropy`, `Copula.copulaEntropy`, `copulaEntropy`,
  `copulaEntropyFun`.

-/

public section

noncomputable section

namespace Papers.arxiv_2311_08061

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open ProbabilityTheory.Copula
open scoped ENNReal MeasureTheory ProbabilityTheory

/-! ### 1. Mixed-Monotone Copula Transformations and Sklar Pushforward Identities -/

namespace Copula

/-- First-coordinate reflection transformation `(flipFst C)(u, v) = v - C(1 - u, v)` of a bivariate
copula `C`. -/
def flipFst (C : Copula) : Copula where
  toFun u v := (v : ℝ) - C (unitInterval.symm u) v
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp [unitInterval.coe_symm_eq]
  one_left' v := by simp
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have h := C.rectVol_nonneg (unitInterval.symm_le_symm.mpr hu) hv
    rw [rectVol_def] at h; linarith

/-- Pointwise evaluation of `Copula.flipFst`. -/
@[simp, grind =] theorem flipFst_apply (C : Copula) (u v : unitInterval) :
    flipFst C u v = (v : ℝ) - C (unitInterval.symm u) v := by rw [← toFun_eq_coe]; rfl

/-- Second-coordinate reflection transformation `(flipSnd C)(u, v) = u - C(u, 1 - v)` of a bivariate
copula `C`. -/
def flipSnd (C : Copula) : Copula where
  toFun u v := (u : ℝ) - C u (unitInterval.symm v)
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp
  one_left' v := by simp [unitInterval.coe_symm_eq]
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have h := C.rectVol_nonneg hu (unitInterval.symm_le_symm.mpr hv)
    rw [rectVol_def] at h; linarith

/-- Pointwise evaluation of `Copula.flipSnd`. -/
@[simp, grind =] theorem flipSnd_apply (C : Copula) (u v : unitInterval) :
    flipSnd C u v = (u : ℝ) - C u (unitInterval.symm v) := by rw [← toFun_eq_coe]; rfl

@[simp] theorem flipFst_flipFst (C : Copula) : flipFst (flipFst C) = C := by ext u v; simp

@[simp] theorem flipSnd_flipSnd (C : Copula) : flipSnd (flipSnd C) = C := by ext u v; simp

/-- Reflecting the second coordinate and then the first yields the survival copula. -/
@[simp] theorem flipFst_flipSnd (C : Copula) : flipFst (flipSnd C) = C.survival := by
  ext u v; simp only [flipFst_apply, flipSnd_apply, survival_apply, unitInterval.coe_symm_eq]; ring

/-- Reflecting the first coordinate and then the second yields the survival copula. -/
@[simp] theorem flipSnd_flipFst (C : Copula) : flipSnd (flipFst C) = C.survival := by
  ext u v; simp only [flipSnd_apply, flipFst_apply, survival_apply, unitInterval.coe_symm_eq]; ring

/-- The survival copula of `flipFst C` is `flipSnd C`. -/
@[simp] theorem survival_flipFst (C : Copula) : (flipFst C).survival = flipSnd C := by
  ext u v; simp only [survival_apply, flipFst_apply, flipSnd_apply, unitInterval.symm_symm,
    unitInterval.coe_symm_eq]; ring

/-- The survival copula of `flipSnd C` is `flipFst C`. -/
@[simp] theorem survival_flipSnd (C : Copula) : (flipSnd C).survival = flipFst C := by
  ext u v; simp only [survival_apply, flipSnd_apply, flipFst_apply, unitInterval.symm_symm,
    unitInterval.coe_symm_eq]; ring

/-- Reflecting the first coordinate of `C.survival` recovers `flipSnd C`. -/
@[simp] theorem flipFst_survival (C : Copula) : flipFst C.survival = flipSnd C := by
  ext u v; simp only [flipFst_apply, survival_apply, flipSnd_apply, unitInterval.symm_symm,
    unitInterval.coe_symm_eq]; ring

/-- Reflecting the second coordinate of `C.survival` recovers `flipFst C`. -/
@[simp] theorem flipSnd_survival (C : Copula) : flipSnd C.survival = flipFst C := by
  ext u v; simp only [flipSnd_apply, survival_apply, flipFst_apply, unitInterval.symm_symm,
    unitInterval.coe_symm_eq]; ring

/-- Coordinate transposition intertwines `flipFst` and `flipSnd`. -/
theorem swap_flipFst (C : Copula) : (flipFst C).swap = flipSnd C.swap := by ext u v; simp

/-- Coordinate transposition intertwines `flipSnd` and `flipFst`. -/
theorem swap_flipSnd (C : Copula) : (flipSnd C).swap = flipFst C.swap := by ext u v; simp

@[simp] theorem flipFst_indep : flipFst indep = indep := by
  ext u v; simp only [flipFst_apply, indep_apply, unitInterval.coe_symm_eq]; ring

@[simp] theorem flipSnd_indep : flipSnd indep = indep := by
  ext u v; simp only [flipSnd_apply, indep_apply, unitInterval.coe_symm_eq]; ring

end Copula

/-- Every Borel measure on `ℝ` absolutely continuous with respect to Lebesgue measure has null
singletons (`NullSingletonClass`). -/
theorem nullSingletonClass_of_absolutelyContinuous {μ : Measure ℝ}
    (h : Measure.AbsolutelyContinuous μ volume) : NullSingletonClass μ :=
  ⟨fun x ↦ h (measure_singleton x)⟩

private lemma fst_map_prodMap_aux (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).fst = π.fst.map φ := by
  rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hφ.prodMap hψ),
    Measure.map_map hφ measurable_fst]; rfl

private lemma snd_map_prodMap_aux (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).snd = π.snd.map ψ := by
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hφ.prodMap hψ),
    Measure.map_map hψ measurable_snd]; rfl

private lemma cdfUnit_map_strictMono_aux (μ : Measure ℝ) [IsProbabilityMeasure μ] {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (x : ℝ) : cdfUnit (μ.map φ) (φ x) = cdfUnit μ x := by
  ext
  rw [coe_cdfUnit, coe_cdfUnit, μ.cdf_map φ hφ.monotone.measurable.aemeasurable, cdf_eq_real]
  congr 1; ext z; simp [hφ.le_iff_le]

private lemma cdfUnit_map_strictAnti_aux (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {φ : ℝ → ℝ} (hφ : StrictAnti φ) (x : ℝ) :
    cdfUnit (μ.map φ) (φ x) = survivalUnit μ x := by
  ext
  rw [coe_cdfUnit, coe_survivalUnit, survivalFun_eq_measureReal_Ioi,
    μ.cdf_map φ hφ.antitone.measurable.aemeasurable]
  have hpre : φ ⁻¹' Set.Iic (φ x) = Set.Ici x := by ext t; simp [hφ.le_iff_ge]
  rw [hpre]
  refine (measureReal_eq_measureReal_of_null_sdiff Set.Ioi_subset_Ici_self ?_).symm
  have hsdiff : Set.Ici x \ Set.Ioi x = {x} := by ext t; simp [le_antisymm_iff]
  rw [hsdiff, measureReal_def, measure_singleton, ENNReal.toReal_zero]

/-- **Sklar copula under `(StrictAnti, StrictMono)` transformations**: pushing an atomless-marginal
bivariate probability law `π` forward along `Prod.map φ ψ` with `φ` strictly decreasing and `ψ`
strictly increasing sends `sklarCopula π` to `Copula.flipFst (sklarCopula π)`. -/
theorem sklarCopula_map_prodMap_of_strictAnti_strictMono (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @sklarCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.monotone.measurable
        hψ.injective) = Copula.flipFst (sklarCopula π) := by
  have hφm : Measurable φ := hφ.antitone.measurable
  have hψm : Measurable ψ := hψ.monotone.measurable
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).fst :=
    nullSingletonClass_fst_map_prodMap π hφm hφ.injective hψm
  let _ : NullSingletonClass (π.map (Prod.map φ ψ)).snd :=
    nullSingletonClass_snd_map_prodMap π hφm hψm hψ.injective
  have hd_prod : Dense (Set.range (Prod.map (survivalUnit π.fst) (cdfUnit π.snd))) := by
    rw [Set.range_prodMap]
    exact (dense_range_survivalUnit π.fst).prod (dense_range_cdfUnit π.snd)
  have hfun : Function.uncurry (sklarCopula (π.map (Prod.map φ ψ))) =
      Function.uncurry (Copula.flipFst (sklarCopula π)) := by
    refine Continuous.ext_on hd_prod (sklarCopula _).continuous_uncurry
      (Copula.flipFst (sklarCopula π)).continuous_uncurry ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, Prod.map_apply]
    have hrep := jointCdf_eq_sklarCopula (π.map (Prod.map φ ψ)) (φ x) (ψ y)
    rw [fst_map_prodMap_aux π hφm hψm, snd_map_prodMap_aux π hφm hψm,
      cdfUnit_map_strictAnti_aux π.fst hφ x, cdfUnit_map_strictMono_aux π.snd hψ y] at hrep
    rw [← hrep, Copula.flipFst_apply, symm_survivalUnit, ← jointCdf_eq_sklarCopula,
      coe_cdfUnit, jointCdf_def, jointCdf_def,
      map_measureReal_apply (hφm.prodMap hψm) (measurableSet_Iic.prod measurableSet_Iic)]
    have hpre : Prod.map φ ψ ⁻¹' (Set.Iic (φ x) ×ˢ Set.Iic (ψ y)) = Set.Ici x ×ˢ Set.Iic y := by
      ext ⟨a, b⟩; simp [hφ.le_iff_ge, hψ.le_iff_le]
    rw [hpre]
    have hae : (Set.Ici x ×ˢ Set.Iic y : Set (ℝ × ℝ)) =ᵐ[π] Set.Ioi x ×ˢ Set.Iic y := by
      have hmem : ({x} ×ˢ Set.univ : Set (ℝ × ℝ))ᶜ ∈ ae π := by
        rw [compl_mem_ae_iff, Set.prod_univ, ← Measure.fst_apply (measurableSet_singleton x)]
        exact measure_singleton x
      filter_upwards [hmem] with z hab
      simp only [mem_compl_iff, mem_prod, mem_singleton_iff, mem_univ, and_true] at hab
      simp only [mem_prod, mem_Ici, mem_Ioi, mem_Iic]
      exact ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hab), h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩
    rw [measureReal_congr hae]
    have hsplit : (Set.univ : Set ℝ) ×ˢ Set.Iic y =
        (Set.Iic x ×ˢ Set.Iic y) ∪ (Set.Ioi x ×ˢ Set.Iic y) := by
      rw [← Set.union_prod, Iic_union_Ioi]
    have hunion := measureReal_union (μ := π)
      (s₁ := Set.Iic x ×ˢ Set.Iic y) (s₂ := Set.Ioi x ×ˢ Set.Iic y)
      (disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.1) (measurableSet_Ioi.prod measurableSet_Iic)
    rw [← hsplit] at hunion
    have hcyl : π.real (Set.univ ×ˢ Set.Iic y) = cdf π.snd y := by
      rw [cdf_eq_real, Measure.snd, map_measureReal_apply measurable_snd measurableSet_Iic,
        Set.univ_prod]
    linarith
  ext u v; exact congrFun hfun (u, v)

private lemma nullSingletonClass_fst_map_swap (π : Measure (ℝ × ℝ)) [NullSingletonClass π.snd] :
    NullSingletonClass (π.map Prod.swap).fst := by
  have h : (π.map Prod.swap).fst = π.snd := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  rwa [h]

private lemma nullSingletonClass_snd_map_swap (π : Measure (ℝ × ℝ)) [NullSingletonClass π.fst] :
    NullSingletonClass (π.map Prod.swap).snd := by
  have h : (π.map Prod.swap).snd = π.fst := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; rfl
  rwa [h]

private lemma sklarCopula_map_swap_aux (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    @sklarCopula (π.map Prod.swap)
      ((Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance)
      (nullSingletonClass_fst_map_swap π) (nullSingletonClass_snd_map_swap π) =
    (sklarCopula π).swap := by
  let _ : IsProbabilityMeasure (π.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  let _ : NullSingletonClass (π.map Prod.swap).fst := nullSingletonClass_fst_map_swap π
  let _ : NullSingletonClass (π.map Prod.swap).snd := nullSingletonClass_snd_map_swap π
  symm; refine eq_sklarCopula_of_jointCdf_eq (π.map Prod.swap) fun x y ↦ ?_
  have hfst : (π.map Prod.swap).fst = π.snd := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
  have hsnd : (π.map Prod.swap).snd = π.fst := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; rfl
  rw [hfst, hsnd, Copula.swap_apply, ← jointCdf_eq_sklarCopula π y x, jointCdf_def, jointCdf_def,
    map_measureReal_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic)]
  congr 1; ext ⟨a, b⟩; simp [and_comm]

/-- **Sklar copula under `(StrictMono, StrictAnti)` transformations**: pushing an atomless-marginal
bivariate probability law `π` forward along `Prod.map φ ψ` with `φ` strictly increasing and `ψ`
strictly decreasing sends `sklarCopula π` to `Copula.flipSnd (sklarCopula π)`. -/
theorem sklarCopula_map_prodMap_of_strictMono_strictAnti (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @sklarCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.antitone.measurable
        hψ.injective) = Copula.flipSnd (sklarCopula π) := by
  have hφm : Measurable φ := hφ.monotone.measurable
  have hψm : Measurable ψ := hψ.antitone.measurable
  let _ : IsProbabilityMeasure (π.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  let _ : NullSingletonClass (π.map Prod.swap).fst := nullSingletonClass_fst_map_swap π
  let _ : NullSingletonClass (π.map Prod.swap).snd := nullSingletonClass_snd_map_swap π
  let _ : NullSingletonClass ((π.map Prod.swap).map (Prod.map ψ φ)).fst :=
    nullSingletonClass_fst_map_prodMap (π.map Prod.swap) hψm hψ.injective hφm
  let _ : NullSingletonClass ((π.map Prod.swap).map (Prod.map ψ φ)).snd :=
    nullSingletonClass_snd_map_prodMap (π.map Prod.swap) hψm hφm hφ.injective
  have hmap : π.map (Prod.map φ ψ) = ((π.map Prod.swap).map (Prod.map ψ φ)).map Prod.swap := by
    rw [Measure.map_map measurable_swap (hψm.prodMap hφm),
      Measure.map_map (measurable_swap.comp (hψm.prodMap hφm)) measurable_swap]; rfl
  have h1 := sklarCopula_map_prodMap_of_strictAnti_strictMono (π.map Prod.swap) hψ hφ
  have h2 := sklarCopula_map_swap_aux ((π.map Prod.swap).map (Prod.map ψ φ))
  have hcongr :
      @sklarCopula (π.map (Prod.map φ ψ)) inferInstance
        (nullSingletonClass_fst_map_prodMap π hφm hφ.injective hψm)
        (nullSingletonClass_snd_map_prodMap π hφm hψm hψ.injective) =
      @sklarCopula (((π.map Prod.swap).map (Prod.map ψ φ)).map Prod.swap)
        ((Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance)
        (nullSingletonClass_fst_map_swap _) (nullSingletonClass_snd_map_swap _) := by
    congr 1
  rw [hcongr, h2, h1, sklarCopula_map_swap_aux π, Copula.swap_flipFst, Copula.swap_swap]

/-- **Survival copula under `(StrictAnti, StrictMono)` transformations**: pushing an
atomless-marginal bivariate probability law `π` forward along `Prod.map φ ψ` with `φ` strictly
decreasing and `ψ` strictly increasing sends `survivalCopula π` to
`Copula.flipFst (survivalCopula π)` (`v - C̄(1 - u, v)`). -/
theorem survivalCopula_map_prodMap_of_strictAnti_strictMono (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @survivalCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.monotone.measurable
        hψ.injective) = Copula.flipFst (survivalCopula π) := by
  rw [survivalCopula_def, survivalCopula_def,
    sklarCopula_map_prodMap_of_strictAnti_strictMono π hφ hψ,
    Copula.survival_flipFst, Copula.flipFst_survival]

/-- Equivalently, under `(StrictAnti, StrictMono)` transformations, the survival copula equals
`Copula.flipSnd (sklarCopula π)`. -/
theorem survivalCopula_map_prodMap_of_strictAnti_strictMono_eq_sklar (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictAnti φ) (hψ : StrictMono ψ) :
    @survivalCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.antitone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.antitone.measurable hψ.monotone.measurable
        hψ.injective) = Copula.flipSnd (sklarCopula π) := by
  rw [survivalCopula_def, sklarCopula_map_prodMap_of_strictAnti_strictMono π hφ hψ,
    Copula.survival_flipFst]

/-- **Survival copula under `(StrictMono, StrictAnti)` transformations**: pushing an
atomless-marginal bivariate probability law `π` forward along `Prod.map φ ψ` with `φ` strictly
increasing and `ψ` strictly decreasing sends `survivalCopula π` to
`Copula.flipSnd (survivalCopula π)` (`u - C̄(u, 1 - v)`). -/
theorem survivalCopula_map_prodMap_of_strictMono_strictAnti (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @survivalCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.antitone.measurable
        hψ.injective) = Copula.flipSnd (survivalCopula π) := by
  rw [survivalCopula_def, survivalCopula_def,
    sklarCopula_map_prodMap_of_strictMono_strictAnti π hφ hψ,
    Copula.survival_flipSnd, Copula.flipSnd_survival]

/-- Equivalently, under `(StrictMono, StrictAnti)` transformations, the survival copula equals
`Copula.flipFst (sklarCopula π)`. -/
theorem survivalCopula_map_prodMap_of_strictMono_strictAnti_eq_sklar (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {φ ψ : ℝ → ℝ} (hφ : StrictMono φ) (hψ : StrictAnti ψ) :
    @survivalCopula (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.antitone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.antitone.measurable
        hψ.injective) = Copula.flipFst (sklarCopula π) := by
  rw [survivalCopula_def, sklarCopula_map_prodMap_of_strictMono_strictAnti π hφ hψ,
    Copula.survival_flipSnd]

/-! ### 2. Copula Density, Copula Extropy, Multivariate CEx, and Copula Entropy -/

private lemma integral_prod_unitInterval_eq_setIntegral (F : ℝ × ℝ → ℝ) :
    (∫ p : unitInterval × unitInterval, F (p.1, p.2)) =
      ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F z := by
  have hmp : MeasurePreserving (Prod.map ((↑) : unitInterval → ℝ) ((↑) : unitInterval → ℝ))
      (volume : Measure (unitInterval × unitInterval))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod unitInterval unitInterval, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict]
    exact unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
  have hme := unitInterval.measurableEmbedding_coe.prodMap unitInterval.measurableEmbedding_coe
  rw [← hmp.map_eq, hme.integral_map]; rfl

namespace Copula

/-- The canonical **copula density** `c(u, v) = (d(C.measure) / d(volume) (u, v)).toReal` on
`ℝ × ℝ`, extracted as the real-valued Lebesgue Radon--Nikodym derivative of `C.measure`. -/
def density (C : Copula) (z : ℝ × ℝ) : ℝ := (C.measure.rnDeriv volume z).toReal

theorem density_def (C : Copula) (z : ℝ × ℝ) :
    density C z = (C.measure.rnDeriv volume z).toReal := (rfl)

/-- Pointwise nonnegativity of `Copula.density`. -/
theorem density_nonneg (C : Copula) (z : ℝ × ℝ) : 0 ≤ density C z := ENNReal.toReal_nonneg

/-- Measurability of `Copula.density`. -/
@[fun_prop] theorem measurable_density (C : Copula) : Measurable (density C) :=
  (Measure.measurable_rnDeriv C.measure volume).ennreal_toReal

/-- **Copula extropy** `J_c(C) = (1 / 4) ∫ (density C z)^2 dz` of a bivariate copula `C`. -/
def copulaExtropy (C : Copula) : ℝ := (1 / 4 : ℝ) * ∫ z : ℝ × ℝ, (density C z) ^ 2

theorem copulaExtropy_def (C : Copula) :
    copulaExtropy C = (1 / 4 : ℝ) * ∫ z : ℝ × ℝ, (density C z) ^ 2 := (rfl)

/-- Nonnegativity of `Copula.copulaExtropy`. -/
theorem copulaExtropy_nonneg (C : Copula) : 0 ≤ copulaExtropy C :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Copula entropy** `S_c(C) = - ∫_{[0, 1]^2} c(u, v) log(c(u, v)) du dv` of a bivariate copula
`C`. -/
def copulaEntropy (C : Copula) : ℝ :=
  -∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, density C z * Real.log (density C z)

theorem copulaEntropy_def (C : Copula) :
    copulaEntropy C =
      -∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        density C z * Real.log (density C z) := (rfl)

end Copula

/-- **Copula extropy** of a bivariate probability measure `π` on `ℝ × ℝ` with atomless marginals,
defined as the copula extropy of `sklarCopula π`. -/
def copulaExtropy (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : ℝ :=
  Copula.copulaExtropy (sklarCopula π)

theorem copulaExtropy_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    copulaExtropy π = Copula.copulaExtropy (sklarCopula π) := (rfl)

/-- Nonnegativity of `copulaExtropy`. -/
theorem copulaExtropy_nonneg (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : 0 ≤ copulaExtropy π :=
  Copula.copulaExtropy_nonneg (sklarCopula π)

/-- **Copula extropy** of a pair `(X, Y)` of real random variables with atomless marginal laws on
a probability space `(Ω, μ)`. -/
def copulaExtropyFun {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] : ℝ :=
  @copulaExtropy (μ.map fun ω ↦ (X ω, Y ω))
    ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
    (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)

theorem copulaExtropyFun_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    copulaExtropyFun X Y μ hX hY =
      @copulaExtropy (μ.map fun ω ↦ (X ω, Y ω))
        ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
        (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY) := (rfl)

/-- **Multivariate copula extropy** `(-1 / 2)^k ∫ ((dμ / dλ)(x))^2 dx` of a Borel measure `μ` on
`Fin k → ℝ`. -/
def multivarCopulaExtropy (k : ℕ) (μ : Measure (Fin k → ℝ)) : ℝ :=
  (-1 / 2 : ℝ) ^ k * ∫ x : Fin k → ℝ, ((μ.rnDeriv volume x).toReal) ^ 2

theorem multivarCopulaExtropy_def (k : ℕ) (μ : Measure (Fin k → ℝ)) :
    multivarCopulaExtropy k μ =
      (-1 / 2 : ℝ) ^ k * ∫ x : Fin k → ℝ, ((μ.rnDeriv volume x).toReal) ^ 2 := (rfl)

/-- In dimension `k = 2`, the multivariate extropy prefactor `(-1 / 2)^2` equals `1 / 4`. -/
theorem neg_one_half_sq : (-1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num

/-- Planar bridge identifying `multivarCopulaExtropy 2` of the pushforward of `C.measure` to
`Fin 2 → ℝ` with `Copula.copulaExtropy C`. -/
theorem multivarCopulaExtropy_two_eq_copulaExtropy (C : Copula) :
    multivarCopulaExtropy 2 (C.measure.map (@MeasurableEquiv.finTwoArrow ℝ _).symm) =
      Copula.copulaExtropy C := by
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (@MeasurableEquiv.finTwoArrow ℝ _).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have hrn := e.measurableEmbedding.rnDeriv_map C.measure (volume : Measure (ℝ × ℝ))
  rw [hmp.map_eq] at hrn
  rw [multivarCopulaExtropy_def, neg_one_half_sq, Copula.copulaExtropy_def]; congr 1
  have hmap := integral_map_equiv (μ := (volume : Measure (ℝ × ℝ))) e
    (fun x : Fin 2 → ℝ ↦ (((C.measure.map e).rnDeriv volume x).toReal) ^ 2)
  rw [hmp.map_eq] at hmap; rw [hmap]
  refine integral_congr_ae (hrn.mono fun z hz ↦ ?_)
  have hz' : (C.measure.map e).rnDeriv volume (e z) = C.measure.rnDeriv volume z := hz
  change (((C.measure.map e).rnDeriv volume (e z)).toReal) ^ 2 = (Copula.density C z) ^ 2
  rw [hz', Copula.density_def]

/-- **Copula entropy** of a bivariate probability measure `π` on `ℝ × ℝ` with atomless
marginals. -/
def copulaEntropy (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : ℝ :=
  Copula.copulaEntropy (sklarCopula π)

theorem copulaEntropy_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    copulaEntropy π = Copula.copulaEntropy (sklarCopula π) := (rfl)

/-- **Copula entropy** of a pair `(X, Y)` of real random variables with atomless marginal laws on
a probability space `(Ω, μ)`. -/
def copulaEntropyFun {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] : ℝ :=
  @copulaEntropy (μ.map fun ω ↦ (X ω, Y ω))
    ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
    (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY)

theorem copulaEntropyFun_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    [NullSingletonClass (μ.map X)] [NullSingletonClass (μ.map Y)] :
    copulaEntropyFun X Y μ hX hY =
      @copulaEntropy (μ.map fun ω ↦ (X ω, Y ω))
        ((Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance)
        (nullSingletonClass_fst_map_prodMk hX hY) (nullSingletonClass_snd_map_prodMk hX hY) := (rfl)

namespace Copula

/-! #### Continuous Copula Density Bridge -/

private lemma lintegral_box_eq_of_continuousOn {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (u v : unitInterval) :
    (∫⁻ z in Set.Icc (0 : ℝ) u ×ˢ Set.Icc (0 : ℝ) v, ENNReal.ofReal (c z)) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) := by
  let R : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) u ×ˢ Set.Icc (0 : ℝ) v
  have hR_sub : R ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono (Set.Icc_subset_Icc_right (unitInterval.le_one u))
      (Set.Icc_subset_Icc_right (unitInterval.le_one v))
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hint_R : IntegrableOn c R volume :=
    (hc_cont.mono hR_sub).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hnn_R : 0 ≤ᵐ[volume.restrict R] c :=
    (ae_restrict_mem hR_meas).mono fun z hz ↦ hc_nn z (hR_sub hz)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_R hnn_R]
  congr 1
  have hprod_rest : (volume : Measure (ℝ × ℝ)).restrict R =
      (volume.restrict (Set.Icc (0 : ℝ) u)).prod (volume.restrict (Set.Icc (0 : ℝ) v)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict]
  change (∫ z, c z ∂(volume : Measure (ℝ × ℝ)).restrict R) =
    ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)
  rw [hprod_rest, integral_prod c (by rwa [← hprod_rest])]
  have h1 (x : ℝ) : (∫ y, c (x, y) ∂volume.restrict (Set.Icc (0 : ℝ) v)) =
      ∫ y in (0 : ℝ)..v, c (x, y) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (unitInterval.nonneg v)]
  simp_rw [h1]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (unitInterval.nonneg u)]

/-- **Measure-with-density representation of a copula**: if `c` is continuous and nonnegative on
`[0, 1]^2` and `C(u, v) = ∫_0^u ∫_0^v c(x, y) dy dx` on `unitInterval`, then `C.measure` equals
Lebesgue measure on `[0, 1]^2` weighted by `ENNReal.ofReal (c z)`. -/
theorem measure_eq_withDensity_of_continuousOn (C : Copula) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval, C u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    C.measure =
      (volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).withDensity
        (fun z ↦ ENNReal.ofReal (c z)) := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let ν : Measure (ℝ × ℝ) := (volume.restrict S).withDensity (fun z ↦ ENNReal.ofReal (c z))
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ z in Set.Icc (0 : ℝ) (1 : unitInterval) ×ˢ Set.Icc (0 : ℝ) (1 : unitInterval),
      ENNReal.ofReal (c z)) = 1
    rw [lintegral_box_eq_of_continuousOn hc_cont hc_nn 1 1, ← hC 1 1, C.one_one, ENNReal.ofReal_one]
  symm
  rw [eq_measure_iff_jointCdf]
  intro x y
  rw [jointCdf_def, measureReal_def, withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
    Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Iic)]
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hemp : (Set.Iic x ×ˢ Set.Iic y) ∩ S = ∅ :=
      Set.eq_empty_of_forall_notMem fun ⟨a, b⟩ ⟨⟨hax, _⟩, ⟨ha0, _⟩, _⟩ ↦ by
        change a ≤ x at hax; change 0 ≤ a at ha0; linarith
    rw [hemp, Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero,
      C.cdf_of_nonpos_left hx0.le]
  · rcases lt_or_ge y 0 with hy0 | hy0
    · have hemp : (Set.Iic x ×ˢ Set.Iic y) ∩ S = ∅ :=
        Set.eq_empty_of_forall_notMem fun ⟨a, b⟩ ⟨⟨_, hby⟩, _, ⟨hb0, _⟩⟩ ↦ by
          change b ≤ y at hby; change 0 ≤ b at hb0; linarith
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero,
        C.cdf_of_nonpos_right x hy0.le]
    · let u : unitInterval := Set.projIcc 0 1 zero_le_one x
      let v : unitInterval := Set.projIcc 0 1 zero_le_one y
      have hu_coe : (u : ℝ) = min x 1 := by
        rw [Set.coe_projIcc, min_comm, max_eq_right (le_min hx0 zero_le_one)]
      have hv_coe : (v : ℝ) = min y 1 := by
        rw [Set.coe_projIcc, min_comm, max_eq_right (le_min hy0 zero_le_one)]
      have hinter : (Set.Iic x ×ˢ Set.Iic y) ∩ S = Set.Icc (0 : ℝ) u ×ˢ Set.Icc (0 : ℝ) v := by
        ext ⟨a, b⟩
        change ((a ≤ x ∧ b ≤ y) ∧ (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1)) ↔
          (0 ≤ a ∧ a ≤ u) ∧ (0 ≤ b ∧ b ≤ v)
        rw [hu_coe, hv_coe, le_min_iff, le_min_iff]
        tauto
      rw [hinter, lintegral_box_eq_of_continuousOn hc_cont hc_nn u v, ← hC u v,
        ENNReal.toReal_ofReal (C.nonneg u v), C.cdf_def]

/-- Absolute continuity of `C.measure` with respect to planar Lebesgue measure when `C` is
represented by a continuous nonnegative density `c` on `[0, 1]^2`. -/
theorem absolutelyContinuous_measure_of_continuousOn (C : Copula) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval, C u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    Measure.AbsolutelyContinuous C.measure volume := by
  rw [measure_eq_withDensity_of_continuousOn C hc_cont hc_nn hC]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- Almost-everywhere identification of `density C` with `Set.indicator ([0, 1]^2) c` when `C` has
continuous nonnegative density `c` on `[0, 1]^2`. -/
theorem density_ae_eq_indicator_of_continuousOn (C : Copula) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval, C u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    density C =ᵐ[volume] Set.indicator (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) c := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hc_int : IntegrableOn c S volume :=
    hc_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hind_int : Integrable (S.indicator c) volume := (integrable_indicator_iff hS_meas).mpr hc_int
  have hmeas_eq : C.measure = volume.withDensity (fun z ↦ ENNReal.ofReal (S.indicator c z)) := by
    rw [measure_eq_withDensity_of_continuousOn C hc_cont hc_nn hC, ← withDensity_indicator hS_meas]
    congr 1; ext z; by_cases hz : z ∈ S <;> simp [hz]
  have hrn : C.measure.rnDeriv volume =ᵐ[volume] fun z ↦ ENNReal.ofReal (S.indicator c z) :=
    hmeas_eq ▸ Measure.rnDeriv_withDensity₀ volume hind_int.aemeasurable.ennreal_ofReal
  refine hrn.mono fun z hz ↦ ?_
  rw [density_def, hz, ENNReal.toReal_ofReal]
  by_cases hzs : z ∈ S
  · simp [hzs, hc_nn z hzs]
  · simp [hzs]

/-- **Unit-square integral evaluation of `Copula.copulaExtropy`** for a copula with continuous
nonnegative density `c` on `[0, 1]^2`. -/
theorem copulaExtropy_eq_integral_of_continuousOn (C : Copula) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval, C u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    copulaExtropy C = (1 / 4 : ℝ) * ∫ p : unitInterval × unitInterval, (c (p.1, p.2)) ^ 2 := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hae := density_ae_eq_indicator_of_continuousOn C hc_cont hc_nn hC
  have hsq_ae : (fun z ↦ (density C z) ^ 2) =ᵐ[volume] S.indicator (fun z ↦ (c z) ^ 2) := by
    refine hae.mono fun z hz ↦ ?_
    change (density C z) ^ 2 = S.indicator (fun w ↦ (c w) ^ 2) z
    have hz' : density C z = S.indicator c z := hz
    rw [hz']
    by_cases hzs : z ∈ S
    · rw [Set.indicator_of_mem hzs, Set.indicator_of_mem hzs]
    · rw [Set.indicator_of_notMem hzs, Set.indicator_of_notMem hzs, sq, zero_mul]
  rw [copulaExtropy_def, integral_congr_ae hsq_ae, integral_indicator hS_meas,
    ← integral_prod_unitInterval_eq_setIntegral (fun z ↦ (c z) ^ 2)]

/-- **Expectation representation `J_c(C) = (1 / 4) E[c(U, V)]`** of copula extropy for a copula
with continuous nonnegative density `c` on `[0, 1]^2`. -/
theorem copulaExtropy_eq_expectation_of_continuousOn (C : Copula) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval, C u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    copulaExtropy C = (1 / 4 : ℝ) * ∫ z, c z ∂C.measure := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hc_int : IntegrableOn c S volume :=
    hc_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [copulaExtropy_eq_integral_of_continuousOn C hc_cont hc_nn hC,
    integral_prod_unitInterval_eq_setIntegral (fun z ↦ (c z) ^ 2),
    measure_eq_withDensity_of_continuousOn C hc_cont hc_nn hC]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul₀ hc_int.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_ae hS_meas (Eventually.of_forall fun z hz ↦ ?_)
  rw [ENNReal.toReal_ofReal (hc_nn z hz), smul_eq_mul, sq]

/-- **Unit-square integral evaluation of `Copula.copulaEntropy`** for a copula with continuous
nonnegative density `c` on `[0, 1]^2`. -/
theorem copulaEntropy_eq_integral_of_continuousOn (C : Copula) {c : ℝ × ℝ → ℝ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hc_nn : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 ≤ c z)
    (hC : ∀ u v : unitInterval, C u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, c (x, y)) :
    copulaEntropy C =
      -∫ p : unitInterval × unitInterval, c (p.1, p.2) * Real.log (c (p.1, p.2)) := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hae := density_ae_eq_indicator_of_continuousOn C hc_cont hc_nn hC
  rw [copulaEntropy_def, integral_prod_unitInterval_eq_setIntegral
    (fun z ↦ c z * Real.log (c z))]
  congr 1
  refine setIntegral_congr_ae hS_meas (hae.mono fun z hz hzs ↦ ?_)
  rw [hz, Set.indicator_of_mem hzs]

/-- Evaluation of `Copula.copulaExtropy Copula.indep` (`= 1 / 4`). -/
@[simp] theorem copulaExtropy_indep : copulaExtropy Copula.indep = 1 / 4 := by
  have hC : ∀ u v : unitInterval,
      Copula.indep u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, (1 : ℝ) := fun u v ↦ by simp
  rw [copulaExtropy_eq_integral_of_continuousOn Copula.indep continuousOn_const
    (fun _ _ ↦ zero_le_one) hC]
  simp

/-- Evaluation of `Copula.copulaEntropy Copula.indep` (`= 0`). -/
@[simp] theorem copulaEntropy_indep : copulaEntropy Copula.indep = 0 := by
  have hC : ∀ u v : unitInterval,
      Copula.indep u v = ∫ x in (0 : ℝ)..u, ∫ y in (0 : ℝ)..v, (1 : ℝ) := fun u v ↦ by simp
  rw [copulaEntropy_eq_integral_of_continuousOn Copula.indep continuousOn_const
    (fun _ _ ↦ zero_le_one) hC]
  simp

/-! #### Pushforward Measures and Invariance of Copula Extropy under Reflections and Swap -/

/-- The canonical measure of `C.swap` is the pushforward of `C.measure` under `Prod.swap`. -/
theorem measure_swap (C : Copula) : C.swap.measure = C.measure.map Prod.swap := by
  have : IsProbabilityMeasure (C.measure.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  symm; rw [eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_def,
    map_measureReal_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : Prod.swap ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Iic y ×ˢ Set.Iic x := by
    ext ⟨a, b⟩; simp [and_comm]
  rw [hpre, ← jointCdf_def, C.jointCdf_measure, C.cdf_def, C.swap.cdf_def, swap_apply]

/-- The canonical measure of `flipFst C` is the pushforward of `C.measure` under
`z ↦ (1 - z.1, z.2)`. -/
theorem measure_flipFst (C : Copula) :
    (flipFst C).measure = C.measure.map (fun z : ℝ × ℝ ↦ (1 - z.1, z.2)) := by
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ (1 - z.1, z.2)) := by fun_prop
  have : IsProbabilityMeasure (C.measure.map (fun z : ℝ × ℝ ↦ (1 - z.1, z.2))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  symm; rw [eq_measure_iff_jointCdf]; intro x y
  rw [jointCdf_def, map_measureReal_apply hmeas (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : (fun z : ℝ × ℝ ↦ (1 - z.1, z.2)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =
      Set.Ici (1 - x) ×ˢ Set.Iic y := by
    ext ⟨a, b⟩; simp only [mem_preimage, mem_prod, mem_Iic, mem_Ici]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
  rw [hpre]
  have hae : (Set.Ici (1 - x) ×ˢ Set.Iic y : Set (ℝ × ℝ)) =ᵐ[C.measure]
      Set.Ioi (1 - x) ×ˢ Set.Iic y := by
    have hmem : ({1 - x} ×ˢ Set.univ : Set (ℝ × ℝ))ᶜ ∈ ae C.measure := by
      rw [compl_mem_ae_iff, Set.prod_univ, ← Measure.fst_apply (measurableSet_singleton (1 - x))]
      exact measure_singleton (1 - x)
    filter_upwards [hmem] with z hab
    simp only [mem_compl_iff, mem_prod, mem_singleton_iff, mem_univ, and_true] at hab
    simp only [mem_prod, mem_Ici, mem_Ioi, mem_Iic]
    exact ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hab), h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩
  rw [measureReal_congr hae]
  have hsplit : (Set.univ : Set ℝ) ×ˢ Set.Iic y =
      (Set.Iic (1 - x) ×ˢ Set.Iic y) ∪ (Set.Ioi (1 - x) ×ˢ Set.Iic y) := by
    rw [← Set.union_prod, Iic_union_Ioi]
  have hunion := measureReal_union (μ := C.measure)
    (s₁ := Set.Iic (1 - x) ×ˢ Set.Iic y) (s₂ := Set.Ioi (1 - x) ×ˢ Set.Iic y)
    (disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.1) (measurableSet_Ioi.prod measurableSet_Iic)
  rw [← hsplit] at hunion
  have hcyl : C.measure.real (Set.univ ×ˢ Set.Iic y) = (Set.projIcc 0 1 zero_le_one y : ℝ) := by
    rw [Set.univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Iic,
      ← Measure.snd, C.snd_measure, measureReal_Iic_unitUniformMeasure, Set.coe_projIcc, min_comm]
  have hsymm : unitInterval.symm (Set.projIcc 0 1 zero_le_one x) =
      Set.projIcc 0 1 zero_le_one (1 - x) := by
    ext; simp only [unitInterval.coe_symm_eq, Set.coe_projIcc]
    rcases le_total x 0 with hx0 | hx0 <;> rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0,
        min_eq_left (by linarith), max_eq_right zero_le_one]; ring
    · linarith
    · rw [min_eq_right hx1, max_eq_right hx0,
        min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_left hx1, max_eq_right zero_le_one, min_eq_right (by linarith),
        max_eq_left (by linarith)]; ring
  rw [← jointCdf_def, C.jointCdf_measure] at hunion
  rw [(flipFst C).cdf_def, flipFst_apply, hsymm, ← C.cdf_def]
  linarith

/-- The canonical measure of `flipSnd C` is the pushforward of `C.measure` under
`z ↦ (z.1, 1 - z.2)`. -/
theorem measure_flipSnd (C : Copula) :
    (flipSnd C).measure = C.measure.map (fun z : ℝ × ℝ ↦ (z.1, 1 - z.2)) := by
  have h1 : flipSnd C = (flipFst C.swap).swap := by rw [swap_flipFst, swap_swap]
  have hm1 : Measurable (fun z : ℝ × ℝ ↦ (1 - z.1, z.2)) := by fun_prop
  rw [h1, measure_swap, measure_flipFst, measure_swap,
    Measure.map_map measurable_swap hm1, Measure.map_map (measurable_swap.comp hm1) measurable_swap]
  rfl

/-- The canonical measure of `C.survival` is the pushforward of `C.measure` under
`z ↦ (1 - z.1, 1 - z.2)`. -/
theorem measure_survival (C : Copula) :
    C.survival.measure = C.measure.map (fun z : ℝ × ℝ ↦ (1 - z.1, 1 - z.2)) := by
  have hm1 : Measurable (fun z : ℝ × ℝ ↦ (1 - z.1, z.2)) := by fun_prop
  have hm2 : Measurable (fun z : ℝ × ℝ ↦ (z.1, 1 - z.2)) := by fun_prop
  rw [← flipSnd_flipFst, measure_flipSnd, measure_flipFst, Measure.map_map hm2 hm1]
  rfl

private lemma copulaExtropy_eq_of_measurePreserving_equiv {C₁ C₂ : Copula}
    (e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (hmp : MeasurePreserving e volume volume)
    (hmeas : C₁.measure = C₂.measure.map e) :
    copulaExtropy C₁ = copulaExtropy C₂ := by
  have hrn := e.measurableEmbedding.rnDeriv_map C₂.measure (volume : Measure (ℝ × ℝ))
  rw [hmp.map_eq, ← hmeas] at hrn
  rw [copulaExtropy_def, copulaExtropy_def]
  congr 1
  have hmap := integral_map_equiv (μ := (volume : Measure (ℝ × ℝ))) e
    (fun z : ℝ × ℝ ↦ (density C₁ z) ^ 2)
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (hrn.mono fun z hz ↦ ?_)
  have hz' : C₁.measure.rnDeriv volume (e z) = C₂.measure.rnDeriv volume z := hz
  change (density C₁ (e z)) ^ 2 = (density C₂ z) ^ 2
  rw [density_def, density_def, hz']

/-- Coordinate transposition preserves copula extropy:
`Copula.copulaExtropy C.swap = Copula.copulaExtropy C`. -/
@[simp] theorem copulaExtropy_swap (C : Copula) : copulaExtropy C.swap = copulaExtropy C :=
  copulaExtropy_eq_of_measurePreserving_equiv MeasurableEquiv.prodComm
    Measure.measurePreserving_swap (measure_swap C)

/-- First-coordinate reflection preserves copula extropy:
`Copula.copulaExtropy (flipFst C) = Copula.copulaExtropy C`. -/
@[simp] theorem copulaExtropy_flipFst (C : Copula) :
    copulaExtropy (flipFst C) = copulaExtropy C := by
  let e1 : ℝ ≃ᵐ ℝ :=
    { toFun x := 1 - x
      invFun x := 1 - x
      left_inv x := by ring
      right_inv x := by ring
      measurable_toFun := measurable_const.sub measurable_id
      measurable_invFun := measurable_const.sub measurable_id }
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := e1.prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (volume.measurePreserving_sub_left 1).prod (MeasurePreserving.id volume)
  exact copulaExtropy_eq_of_measurePreserving_equiv e hmp (measure_flipFst C)

/-- Second-coordinate reflection preserves copula extropy:
`Copula.copulaExtropy (flipSnd C) = Copula.copulaExtropy C`. -/
@[simp] theorem copulaExtropy_flipSnd (C : Copula) :
    copulaExtropy (flipSnd C) = copulaExtropy C := by
  have h : flipSnd C = (flipFst C.swap).swap := by rw [swap_flipFst, swap_swap]
  rw [h, copulaExtropy_swap, copulaExtropy_flipFst, copulaExtropy_swap]

/-- Survival duality preserves copula extropy:
`Copula.copulaExtropy C.survival = Copula.copulaExtropy C`. -/
@[simp] theorem copulaExtropy_survival (C : Copula) :
    copulaExtropy C.survival = copulaExtropy C := by
  rw [← flipSnd_flipFst, copulaExtropy_flipSnd, copulaExtropy_flipFst]

end Copula

end Papers.arxiv_2311_08061

end

end
