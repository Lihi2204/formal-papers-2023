module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.ProductKernel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_10083.Singular
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

import Mathlib.Probability.Kernel.RadonNikodym
import Papers.arxiv_2305_10083.KDS
import TauCeti.Probability.DeFinetti

/-!
# Hybrid Singular Example, Base Diffuseness, and Purely Atomic Singular Dichotomy

This module completes Section 3.3 (`Singular case`) and its proofs in Section 4 of Sariev and
Savov (`arXiv:2305.10083v4`) for exchangeable measure-valued Pólya urn sequences (MVPS):
1. **Hybrid singular / absolutely-continuous example**: piecewise kernel `hybridSingularKernel`,
   regime separation, reversibility, regular conditional distribution given `hybridSigma`,
   exchangeability, directing stick-breaking law, and $\mathcal{N}(0, 1)$ witness.
2. **Balance and diffuseness of $\nu$**: under $R_x \perp \nu$ $\nu$-a.e., any exchangeable MVPS
   is non-i.i.d., balanced, and has diffuse base measure (`NullSingletonClass ν`).
3. **Purely atomic singular dichotomy**: under $R_x \perp \nu$ and $(R_x).\mathrm{diffusePart} = 0$
   $\nu$-a.e., $R_x(\{x\}) > 0$ $\nu$-a.e. and $R_x = R_y \lor R_x \perp R_y$
   $(\nu \times \nu)$-a.e., witnessed by $R_x = \frac{1}{2}(\delta_x + \delta_{-x})$.

## Main declarations
- `hybridSingularKernel`, `hybridSigma`, `hybridSingularRCDKernel`,
  `isRegularCondDist_hybridSingularRCDKernel`, `IsMVPS.exchangeable_hybridSingularKernel`,
  `IsMVPS.ae_directing_eq_and_hasLaw_hybridSingularKernel`,
  `exists_hybridSingularKernel_gaussianReal_example`.
- `IsMVPS.isBalancedKernel_and_nullSingletonClass_of_ae_mutuallySingular`,
  `IsMVPS.isBalancedKernel_and_nullSingletonClass_of_mutuallySingular`.
- `diffusePart_eq_zero_iff_exists_countable_compl_eq_zero`,
  `IsMVPS.ae_singleton_pos_and_eq_or_mutuallySingular_of_ae_mutuallySingular_of_ae_diffusePart`,
  `IsMVPS.ae_singleton_pos_and_curried_eq_or_mutuallySingular_of_ae_diffusePart`,
  `IsMVPS.ae_singleton_pos_and_eq_or_mutuallySingular_of_mutuallySingular_of_discrete`,
  `symmDiracKernel`, `exists_symmDirac_gaussianReal_discrete_singular_example`.

## Source correspondence
- Section 3.3, Example 3.16 (lines 383–411) in `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `hybridSingularKernel`, `hybridSingularKernel_lebesgue_decomposition`,
  `setLIntegral_hybridSingularKernel_symm`, `compProd_hybridSingularKernel_symm`,
  `setLIntegral_iter_hybridSingularKernel_symm`, `hybridSigma`, `hybridSingularRCDKernel`,
  `isRegularCondDist_hybridSingularRCDKernel`, `IsMVPS.exchangeable_hybridSingularKernel`,
  `IsMVPS.ae_directing_eq_and_hasLaw_hybridSingularKernel`,
  `IsMVPS.ae_directing_eq_and_hasLaw_hybridSingularKernel_unit_theta`,
  `exists_hybridSingularKernel_gaussianReal_example`.
- Section 3.3 (lines 413–415) in `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `IsMVPS.isBalancedKernel_and_nullSingletonClass_of_ae_mutuallySingular`,
  `IsMVPS.isBalancedKernel_and_nullSingletonClass_of_mutuallySingular`.
- Section 3.3, Proposition 3.17 (lines 417–420, Section 4 proof lines 955–969) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `diffusePart_eq_zero_iff_exists_countable_compl_eq_zero`,
  `IsMVPS.ae_singleton_pos_and_eq_or_mutuallySingular_of_ae_mutuallySingular_of_ae_diffusePart`,
  `IsMVPS.ae_singleton_pos_and_curried_eq_or_mutuallySingular_of_ae_diffusePart`,
  `IsMVPS.ae_singleton_pos_and_eq_or_mutuallySingular_of_mutuallySingular_of_discrete`,
  `symmDiracKernel`, `exists_symmDirac_gaussianReal_discrete_singular_example`.

## Formalization Notes
None.
-/

public section
noncomputable section
open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_10083

private lemma isRegularCondDist_of_setLIntegral_eq {𝕏 : Type*} {𝒢 : MeasurableSpace 𝕏}
    [m𝕏 : MeasurableSpace 𝕏] (h𝒢 : 𝒢 ≤ m𝕏) {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏} (hκm : @IsMarkovKernel 𝕏 𝕏 𝒢 m𝕏 κ)
    (hlint : ∀ ⦃A B : Set 𝕏⦄, MeasurableSet[𝒢] A → MeasurableSet B →
      ∫⁻ x in A, κ x B ∂ν = ν (A ∩ B)) : IsRegularCondDist 𝒢 id κ ν := by
  have : SigmaFinite (ν.trim h𝒢) := by
    have : @IsProbabilityMeasure 𝕏 𝒢 (ν.trim h𝒢) :=
      ⟨by rw [trim_measurableSet_eq h𝒢 (@MeasurableSet.univ 𝕏 𝒢), measure_univ]⟩
    infer_instance
  rw [isRegularCondDist_iff]; refine ⟨hκm, fun B hB ↦ ?_⟩
  let g : 𝕏 → ℝ := fun x ↦ (κ x).real B
  have hprob : ∀ x, IsProbabilityMeasure (κ x) :=
    fun x ↦ @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ hκm x
  have hg_sm : StronglyMeasurable[𝒢] g :=
    ((@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ B hB).ennreal_toReal).stronglyMeasurable
  have hg_int : Integrable g ν := Integrable.of_mem_Icc 0 1 (hg_sm.mono h𝒢).aemeasurable
    (Eventually.of_forall fun x ↦ by
      have := hprob x; exact ⟨measureReal_nonneg, measureReal_le_one⟩)
  change g =ᵐ[ν] ν[B.indicator (fun _ ↦ (1 : ℝ)) | 𝒢]
  refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 ((integrable_const (1 : ℝ)).indicator hB)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_) hg_sm.aestronglyMeasurable
  have hAm : MeasurableSet A := h𝒢 A hA
  have hm_coe : Measurable fun x ↦ κ x B :=
    (@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ B hB).mono h𝒢 le_rfl
  have hlhs : ∫ x in A, g x ∂ν = ν.real (A ∩ B) := by
    have hto : ∫ x in A, g x ∂ν = (∫⁻ x in A, κ x B ∂ν).toReal := by
      dsimp only [g]; simp_rw [measureReal_def]
      exact integral_toReal hm_coe.aemeasurable.restrict
        (Eventually.of_forall fun x ↦ by have := hprob x; exact measure_lt_top (κ x) B)
    rw [hto, hlint hA hB, measureReal_def]
  have hrhs : ∫ x in A, B.indicator (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real (A ∩ B) := by
    rw [← integral_indicator hAm, indicator_indicator, integral_indicator (hAm.inter hB),
      setIntegral_const, smul_eq_mul, mul_one]
  exact hlhs.trans hrhs.symm

/-! ### 1. Hybrid Singular / Absolutely-Continuous Replacement Kernel Example -/
section HybridExample
variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

/-- The **hybrid singular / absolutely-continuous replacement kernel** on $\mathbb{X}$. -/
def hybridSingularKernel (ν : Measure 𝕏) {S : Set 𝕏} (hS : MeasurableSet S) : Kernel 𝕏 𝕏 :=
  @Kernel.piecewise 𝕏 𝕏 m𝕏 m𝕏 S (fun x ↦ Classical.propDecidable (x ∈ S)) hS
    Kernel.id (Kernel.const 𝕏 (cond ν Sᶜ))

/-- Unfolding formula for `hybridSingularKernel`. -/
lemma hybridSingularKernel_def (ν : Measure 𝕏) {S : Set 𝕏} (hS : MeasurableSet S) :
    hybridSingularKernel ν hS =
      @Kernel.piecewise 𝕏 𝕏 m𝕏 m𝕏 S (fun x ↦ Classical.propDecidable (x ∈ S)) hS
        Kernel.id (Kernel.const 𝕏 (cond ν Sᶜ)) := by rfl

/-- Evaluation of `hybridSingularKernel` on $x \in S$. -/
@[simp, grind =]
lemma hybridSingularKernel_of_mem (ν : Measure 𝕏) {S : Set 𝕏} (hS : MeasurableSet S) {x : 𝕏}
    (hx : x ∈ S) : hybridSingularKernel ν hS x = Measure.dirac x := by
  classical
  rw [hybridSingularKernel_def, Kernel.piecewise_apply, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
    Kernel.id_apply]

/-- Evaluation of `hybridSingularKernel` on $x \notin S$. -/
@[simp, grind =]
lemma hybridSingularKernel_of_notMem (ν : Measure 𝕏) {S : Set 𝕏} (hS : MeasurableSet S) {x : 𝕏}
    (hx : x ∉ S) : hybridSingularKernel ν hS x = cond ν Sᶜ := by
  classical
  rw [hybridSingularKernel_def, Kernel.piecewise_apply, ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
    Kernel.const_apply]

/-- Markov property of `hybridSingularKernel ν hS` when $\nu(S^{\mathrm{c}}) \ne 0$. -/
theorem isMarkovKernel_hybridSingularKernel (ν : Measure 𝕏) [IsProbabilityMeasure ν] {S : Set 𝕏}
    (hS : MeasurableSet S) (hSc : ν Sᶜ ≠ 0) : IsMarkovKernel (hybridSingularKernel ν hS) :=
  ⟨fun x ↦ by
    by_cases hx : x ∈ S
    · rw [hybridSingularKernel_of_mem ν hS hx]; infer_instance
    · rw [hybridSingularKernel_of_notMem ν hS hx]; exact cond_isProbabilityMeasure hSc⟩

/-- **Pointwise Lebesgue regime separation for `hybridSingularKernel`** under diffuse $\nu$. -/
theorem hybridSingularKernel_lebesgue_decomposition [MeasurableSingletonClass 𝕏]
    (ν : Measure 𝕏) [IsFiniteMeasure ν] [NullSingletonClass ν] {S : Set 𝕏}
    (hS : MeasurableSet S) (x : 𝕏) :
    (x ∈ S → hybridSingularKernel ν hS x = (hybridSingularKernel ν hS x).singularPart ν ∧
      ((hybridSingularKernel ν hS x).singularPart ν) Sᶜ = 0) ∧
    (x ∈ Sᶜ → hybridSingularKernel ν hS x =
        ν.withDensity ((hybridSingularKernel ν hS x).rnDeriv ν) ∧
      (ν.withDensity ((hybridSingularKernel ν hS x).rnDeriv ν)) S = 0) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [hybridSingularKernel_of_mem ν hS hx]
    have hsp : (Measure.dirac x).singularPart ν = Measure.dirac x :=
      Measure.singularPart_eq_self.mpr
        ⟨{x}ᶜ, (measurableSet_singleton x).compl, by simp, by simp [measure_singleton]⟩
    exact ⟨hsp.symm, by rw [hsp, Measure.dirac_apply' _ hS.compl]; simp [hx]⟩
  · rw [hybridSingularKernel_of_notMem ν hS hx]
    have : IsFiniteMeasure (cond ν Sᶜ) := by
      rcases eq_zero_or_isProbabilityMeasure (cond ν Sᶜ) with h0 | _
      · rw [h0]; infer_instance
      · infer_instance
    have hwd := (Measure.withDensity_rnDeriv_eq (cond ν Sᶜ) ν cond_absolutelyContinuous).symm
    have h0 : cond ν Sᶜ S = 0 := by
      rw [cond_apply hS.compl, compl_inter_self, measure_empty, mul_zero]
    exact ⟨hwd, hwd ▸ h0⟩

private lemma setLIntegral_hybridSingularKernel_eq (ν : Measure 𝕏) {S U V : Set 𝕏}
    (hS : MeasurableSet S) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    ∫⁻ x in U, hybridSingularKernel ν hS x V ∂ν =
      ν (U ∩ V ∩ S) + cond ν Sᶜ V * ν (U ∩ Sᶜ) := by
  have hdisj : Disjoint (U ∩ S) (U ∩ Sᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  conv_lhs => rw [(inter_union_compl U S).symm, lintegral_union (hU.inter hS.compl) hdisj]
  have h1 : ∫⁻ x in U ∩ S, hybridSingularKernel ν hS x V ∂ν = ν (U ∩ V ∩ S) := by
    have hcongr : ∀ x ∈ U ∩ S, hybridSingularKernel ν hS x V = V.indicator (fun _ ↦ 1) x :=
      fun x hx ↦ by rw [hybridSingularKernel_of_mem ν hS hx.2, Measure.dirac_apply' _ hV]; rfl
    rw [setLIntegral_congr_fun (hU.inter hS) hcongr, lintegral_indicator hV,
      Measure.restrict_restrict hV, setLIntegral_one,
      show V ∩ (U ∩ S) = U ∩ V ∩ S by ext; simp [and_left_comm, and_assoc]]
  have h2 : ∫⁻ x in U ∩ Sᶜ, hybridSingularKernel ν hS x V ∂ν = cond ν Sᶜ V * ν (U ∩ Sᶜ) := by
    have hcongr : ∀ x ∈ U ∩ Sᶜ, hybridSingularKernel ν hS x V = cond ν Sᶜ V :=
      fun x hx ↦ by rw [hybridSingularKernel_of_notMem ν hS hx.2]
    rw [setLIntegral_congr_fun (hU.inter hS.compl) hcongr, setLIntegral_const]
  rw [h1, h2]

/-- **First symmetry identity** for `hybridSingularKernel` under $\nu$. -/
theorem setLIntegral_hybridSingularKernel_symm (ν : Measure 𝕏) {S A B : Set 𝕏}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, hybridSingularKernel ν hS x B ∂ν =
      ∫⁻ x in B, hybridSingularKernel ν hS x A ∂ν := by
  rw [setLIntegral_hybridSingularKernel_eq ν hS hA hB,
    setLIntegral_hybridSingularKernel_eq ν hS hB hA, cond_apply hS.compl, cond_apply hS.compl,
    show A ∩ B ∩ S = B ∩ A ∩ S by ext; simp [and_comm], inter_comm Sᶜ B, inter_comm Sᶜ A]
  congr 1; ac_rfl

/-- **Joint reversibility of `hybridSingularKernel`** under $\nu$. -/
theorem compProd_hybridSingularKernel_symm (ν : Measure 𝕏) [IsProbabilityMeasure ν] {S : Set 𝕏}
    (hS : MeasurableSet S) (hSc : ν Sᶜ ≠ 0) :
    have : IsMarkovKernel (hybridSingularKernel ν hS) :=
      isMarkovKernel_hybridSingularKernel ν hS hSc
    ν ⊗ₘ hybridSingularKernel ν hS = (ν ⊗ₘ hybridSingularKernel ν hS).map Prod.swap := by
  have : IsMarkovKernel (hybridSingularKernel ν hS) :=
    isMarkovKernel_hybridSingularKernel ν hS hSc
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply measurable_swap (hA.prod hB),
    show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A by ext ⟨u, v⟩; simp [and_comm],
    Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hB hA]
  exact setLIntegral_hybridSingularKernel_symm ν hS hA hB

/-- **Iterated symmetry** for `hybridSingularKernel`. -/
theorem setLIntegral_iter_hybridSingularKernel_symm (ν : Measure 𝕏) {S A B : Set 𝕏}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hB : MeasurableSet B) (x : 𝕏) :
    ∫⁻ y in A, hybridSingularKernel ν hS y B ∂(hybridSingularKernel ν hS x) =
      ∫⁻ y in B, hybridSingularKernel ν hS y A ∂(hybridSingularKernel ν hS x) := by
  have hmR : ∀ C : Set 𝕏, MeasurableSet C → Measurable fun y ↦ hybridSingularKernel ν hS y C :=
    fun C hC ↦ (hybridSingularKernel ν hS).measurable_coe hC
  by_cases hx : x ∈ S
  · rw [hybridSingularKernel_of_mem ν hS hx, ← lintegral_indicator hA, ← lintegral_indicator hB,
      lintegral_dirac' _ ((hmR B hB).indicator hA), lintegral_dirac' _ ((hmR A hA).indicator hB)]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
      simp [hx, hxA, hxB, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB]
  · rw [hybridSingularKernel_of_notMem ν hS hx]
    have heval : ∀ U V : Set 𝕏, ∫⁻ y in U, hybridSingularKernel ν hS y V ∂(cond ν Sᶜ) =
        cond ν Sᶜ V * cond ν Sᶜ U := fun U V ↦ by
      have hae : ∀ᵐ y ∂(cond ν Sᶜ).restrict U, hybridSingularKernel ν hS y V = cond ν Sᶜ V :=
        ae_restrict_of_ae ((ae_cond_mem hS.compl).mono fun y hy ↦
          by rw [hybridSingularKernel_of_notMem ν hS hy])
      rw [lintegral_congr_ae hae, setLIntegral_const]
    rw [heval A B, heval B A, mul_comm]

/-- **Iterated `compProd` swap invariance for `hybridSingularKernel`**. -/
theorem compProd_iter_hybridSingularKernel_symm (ν : Measure 𝕏) [IsProbabilityMeasure ν]
    {S : Set 𝕏} (hS : MeasurableSet S) (hSc : ν Sᶜ ≠ 0) (x : 𝕏) :
    have : IsMarkovKernel (hybridSingularKernel ν hS) :=
      isMarkovKernel_hybridSingularKernel ν hS hSc
    (hybridSingularKernel ν hS x) ⊗ₘ hybridSingularKernel ν hS =
      ((hybridSingularKernel ν hS x) ⊗ₘ hybridSingularKernel ν hS).map Prod.swap := by
  have hm := isMarkovKernel_hybridSingularKernel ν hS hSc
  have : IsProbabilityMeasure (hybridSingularKernel ν hS x) := hm.isProbabilityMeasure x
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply measurable_swap (hA.prod hB),
    show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A by ext ⟨u, v⟩; simp [and_comm],
    Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hB hA]
  exact setLIntegral_iter_hybridSingularKernel_symm ν hS hA hB x

/-- The **zero-one conditioning $\sigma$-algebra**
$\mathcal{G} = \{A \in \mathcal{X} : \nu(A \mid S^{\mathrm{c}}) \in \{0, 1\}\}$. -/
@[instance_reducible]
def hybridSigma (ν : Measure 𝕏) (S : Set 𝕏) : MeasurableSpace 𝕏 where
  MeasurableSet' A := MeasurableSet A ∧ (cond ν Sᶜ A = 0 ∨ cond ν Sᶜ A = 1)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inl measure_empty⟩
  measurableSet_compl A hA := ⟨hA.1.compl, by
    let μ := cond ν Sᶜ
    rcases eq_zero_or_isProbabilityMeasure μ with h0 | _
    · exact Or.inl (by simp [μ, h0])
    · have hsum : μ A + μ Aᶜ = 1 := (measure_add_measure_compl hA.1).trans measure_univ
      rcases hA.2 with hA0 | hA1
      · rw [hA0, zero_add] at hsum; exact Or.inr hsum
      · rw [hA1] at hsum
        exact Or.inl ((ENNReal.add_right_inj ENNReal.one_ne_top).mp
          (hsum.trans (add_zero 1).symm))⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, by
    let μ := cond ν Sᶜ
    rcases eq_zero_or_isProbabilityMeasure μ with h0 | _
    · exact Or.inl (by simp [μ, h0])
    · by_cases hex : ∃ n, μ (f n) = 1
      · obtain ⟨n, hn⟩ := hex
        exact Or.inr (le_antisymm prob_le_one (hn ▸ measure_mono (subset_iUnion f n)))
      · push Not at hex
        exact Or.inl (measure_iUnion_null_iff.mpr fun n ↦ (hf n).2.resolve_right (hex n))⟩

/-- Membership of $A \subseteq \mathbb{X}$ in `hybridSigma ν S`. -/
lemma measurableSet_hybridSigma_iff {ν : Measure 𝕏} {S A : Set 𝕏} :
    MeasurableSet[hybridSigma ν S] A ↔ MeasurableSet A ∧ (cond ν Sᶜ A = 0 ∨ cond ν Sᶜ A = 1) :=
  Iff.rfl

/-- `hybridSigma ν S` is a sub-$\sigma$-algebra of the ambient measurable space. -/
lemma hybridSigma_le (ν : Measure 𝕏) (S : Set 𝕏) : hybridSigma ν S ≤ m𝕏 := fun _ hA ↦ hA.1

/-- Sublevel pieces $B \cap S$, $B^{\mathrm{c}} \cap S$, $B \cup S^{\mathrm{c}}$, and
$B^{\mathrm{c}} \cup S^{\mathrm{c}}$ belong to `hybridSigma ν S`. -/
theorem hybridSigma_sublevel_sets_mem (ν : Measure 𝕏) {S B : Set 𝕏} (hS : MeasurableSet S)
    (hB : MeasurableSet B) :
    MeasurableSet[hybridSigma ν S] (B ∩ S) ∧ MeasurableSet[hybridSigma ν S] (Bᶜ ∩ S) ∧
      MeasurableSet[hybridSigma ν S] (B ∪ Sᶜ) ∧ MeasurableSet[hybridSigma ν S] (Bᶜ ∪ Sᶜ) := by
  have hinter_S : ∀ U : Set 𝕏, MeasurableSet U → MeasurableSet[hybridSigma ν S] (U ∩ S) :=
    fun U hU ↦ ⟨hU.inter hS, Or.inl <| by
      rw [cond_apply hS.compl, show Sᶜ ∩ (U ∩ S) = ∅ by ext x; simp; tauto, measure_empty,
        mul_zero]⟩
  have h1 := hinter_S B hB; have h2 := hinter_S Bᶜ hB.compl
  exact ⟨h1, h2, (show B ∪ Sᶜ = (Bᶜ ∩ S)ᶜ by ext x; simp [or_iff_not_imp_left]) ▸ h2.compl,
    (show Bᶜ ∪ Sᶜ = (B ∩ S)ᶜ by ext x; simp) ▸ h1.compl⟩

/-- `hybridSingularKernel ν hS` viewed as `Kernel[hybridSigma ν S, m𝕏] 𝕏 𝕏`. -/
def hybridSingularRCDKernel (ν : Measure 𝕏) {S : Set 𝕏}
    (hS : MeasurableSet S) : Kernel[hybridSigma ν S, m𝕏] 𝕏 𝕏 :=
  @Kernel.mk 𝕏 𝕏 (hybridSigma ν S) m𝕏 (fun x ↦ hybridSingularKernel ν hS x) <| by
    refine @Measure.measurable_measure 𝕏 𝕏 (hybridSigma ν S) m𝕏 _ |>.mpr fun B hB ↦ ?_
    have hBS := (hybridSigma_sublevel_sets_mem ν hS hB).1
    have hSc_m : MeasurableSet[hybridSigma ν S] Sᶜ := by
      rw [show Sᶜ = (∅ᶜ ∩ S)ᶜ by ext x; simp]
      exact (hybridSigma_sublevel_sets_mem ν hS MeasurableSet.empty).2.1.compl
    have hfun : (fun x ↦ hybridSingularKernel ν hS x B) =
        fun x ↦ (B ∩ S).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
          Sᶜ.indicator (fun _ ↦ cond ν Sᶜ B) x := by
      ext x; by_cases hx : x ∈ S
      · rw [hybridSingularKernel_of_mem ν hS hx, Measure.dirac_apply' _ hB,
          indicator_of_notMem (fun hc : x ∈ Sᶜ ↦ hc hx), add_zero]
        by_cases hxB : x ∈ B <;> simp [hx, hxB]
      · rw [hybridSingularKernel_of_notMem ν hS hx,
          indicator_of_notMem (fun h : x ∈ B ∩ S ↦ hx h.2), indicator_of_mem (hx : x ∈ Sᶜ),
          zero_add]
    rw [hfun]
    exact ((@measurable_const ℝ≥0∞ 𝕏 _ (hybridSigma ν S) 1).indicator hBS).add
      ((@measurable_const ℝ≥0∞ 𝕏 _ (hybridSigma ν S) _).indicator hSc_m)

/-- Fiberwise evaluation of `hybridSingularRCDKernel`. -/
@[simp, grind =]
lemma hybridSingularRCDKernel_apply (ν : Measure 𝕏) {S : Set 𝕏} (hS : MeasurableSet S) (x : 𝕏) :
    hybridSingularRCDKernel ν hS x = hybridSingularKernel ν hS x := by rfl

/-- Markov property of `hybridSingularRCDKernel ν hS`. -/
theorem isMarkovKernel_hybridSingularRCDKernel (ν : Measure 𝕏) [IsProbabilityMeasure ν]
    {S : Set 𝕏} (hS : MeasurableSet S) (hSc : ν Sᶜ ≠ 0) :
    @IsMarkovKernel 𝕏 𝕏 (hybridSigma ν S) m𝕏 (hybridSingularRCDKernel ν hS) :=
  ⟨fun x ↦ (isMarkovKernel_hybridSingularKernel ν hS hSc).isProbabilityMeasure x⟩

/-- **Regular conditional distribution property of `hybridSingularRCDKernel`** under $\nu$. -/
theorem isRegularCondDist_hybridSingularRCDKernel (ν : Measure 𝕏) [IsProbabilityMeasure ν]
    {S : Set 𝕏} (hS : MeasurableSet S) (hSc : ν Sᶜ ≠ 0) :
    IsRegularCondDist (hybridSigma ν S) id (hybridSingularRCDKernel ν hS) ν := by
  refine isRegularCondDist_of_setLIntegral_eq (hybridSigma_le ν S)
    (isMarkovKernel_hybridSingularRCDKernel ν hS hSc) fun {A B} ⟨hAm, hA01⟩ hB ↦ ?_
  change ∫⁻ x in A, hybridSingularKernel ν hS x B ∂ν = ν (A ∩ B)
  have hpartS : ν (A ∩ B ∩ S) + ν (A ∩ B ∩ Sᶜ) = ν (A ∩ B) :=
    Set.sdiff_eq (A ∩ B) S ▸ measure_inter_add_sdiff (A ∩ B) hS
  rw [setLIntegral_hybridSingularKernel_eq ν hS hAm hB, ← hpartS]; congr 1
  have hinv0 : (ν Sᶜ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top ν Sᶜ)
  rcases hA01 with h0 | h1_cond
  · rw [cond_apply hS.compl, mul_eq_zero] at h0
    have hASc0 : ν (A ∩ Sᶜ) = 0 := by simpa [inter_comm] using h0.resolve_left hinv0
    have hsub1 : A ∩ B ∩ Sᶜ ⊆ A ∩ Sᶜ := fun x hx ↦ ⟨hx.1.1, hx.2⟩
    rw [hASc0, measure_mono_null hsub1 hASc0, mul_zero]
  · have : IsProbabilityMeasure (cond ν Sᶜ) := cond_isProbabilityMeasure hSc
    have hsum : cond ν Sᶜ A + cond ν Sᶜ Aᶜ = 1 :=
      (measure_add_measure_compl hAm).trans measure_univ
    rw [h1_cond] at hsum
    have hc0 : cond ν Sᶜ Aᶜ = 0 :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm)
    rw [cond_apply hS.compl, mul_eq_zero] at hc0
    have hAcSc0 : ν (Aᶜ ∩ Sᶜ) = 0 := by simpa [inter_comm] using hc0.resolve_left hinv0
    have hASc_eq : ν (A ∩ Sᶜ) = ν Sᶜ := by
      have hp : ν (Sᶜ ∩ A) + ν (Sᶜ ∩ Aᶜ) = ν Sᶜ :=
        Set.sdiff_eq Sᶜ A ▸ measure_inter_add_sdiff Sᶜ hAm
      rw [inter_comm Sᶜ A, inter_comm Sᶜ Aᶜ, hAcSc0, add_zero] at hp; exact hp
    have hABSc_eq : ν (B ∩ Sᶜ) = ν (A ∩ B ∩ Sᶜ) := by
      have hp : ν ((B ∩ Sᶜ) ∩ A) + ν ((B ∩ Sᶜ) ∩ Aᶜ) = ν (B ∩ Sᶜ) :=
        Set.sdiff_eq (B ∩ Sᶜ) A ▸ measure_inter_add_sdiff (B ∩ Sᶜ) hAm
      have hsub2 : (B ∩ Sᶜ) ∩ Aᶜ ⊆ Aᶜ ∩ Sᶜ := fun x hx ↦ ⟨hx.2, hx.1.2⟩
      rw [measure_mono_null hsub2 hAcSc0, add_zero,
        show (B ∩ Sᶜ) ∩ A = A ∩ B ∩ Sᶜ by ext x; simp; tauto] at hp
      exact hp.symm
    rw [hASc_eq, cond_apply hS.compl, mul_comm _ (ν Sᶜ), ← mul_assoc,
      ENNReal.mul_inv_cancel hSc (measure_ne_top ν Sᶜ), one_mul, inter_comm, hABSc_eq]

/-- **Exchangeability of `hybridSingularKernel` MVPSs** on standard Borel spaces. -/
theorem IsMVPS.exchangeable_hybridSingularKernel [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {S : Set 𝕏}
    (hS : MeasurableSet S) (hSc : ν Sᶜ ≠ 0) (h : IsMVPS P X θ ν (hybridSingularKernel ν hS)) :
    Exchangeable P X := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hm := isMarkovKernel_hybridSingularKernel ν hS hSc
  have hbal : IsBalancedKernel ν (hybridSingularKernel ν hS) :=
    isBalancedKernel_iff.mpr
      ⟨1, one_pos, Eventually.of_forall fun x ↦ by have := hm.isProbabilityMeasure x; simp⟩
  refine h.exchangeable_of_isBalanced_of_isRegularCondDist hbal (hybridSigma_le ν S)
    (isRegularCondDist_hybridSingularRCDKernel ν hS hSc) (Eventually.of_forall fun x ↦ ?_)
  have := hm.isProbabilityMeasure x
  rw [normalizeKernel_apply, measure_univ, inv_one, one_smul, hybridSingularRCDKernel_apply]

/-- Specialization of `IsMVPS.exchangeable_hybridSingularKernel` to $\theta = 1$. -/
theorem IsMVPS.exchangeable_hybridSingularKernel_unit_theta [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {ν : Measure 𝕏} {S : Set 𝕏}
    (hS : MeasurableSet S) (hSc : ν Sᶜ ≠ 0) (h : IsMVPS P X 1 ν (hybridSingularKernel ν hS)) :
    Exchangeable P X := h.exchangeable_hybridSingularKernel hS hSc

/-- Pointwise stick-breaking identity for `hybridSingularKernel`. -/
theorem kernelStickBreakingMeasure_hybridSingularKernel_eq (ν : Measure 𝕏) {S : Set 𝕏}
    (hS : MeasurableSet S) (v : ℕ → ℝ) (z : ℕ → 𝕏) :
    kernelStickBreakingMeasure (hybridSingularKernel ν hS) v z =
      (sethuramanMeasure v z).restrict S + (sethuramanMeasure v z Sᶜ) • cond ν Sᶜ := by
  ext B hB
  rw [kernelStickBreakingMeasure_apply _ _ _ hB, add_apply, Measure.restrict_apply hB, smul_apply,
    smul_eq_mul, sethuramanMeasure_apply _ _ (hB.inter hS), sethuramanMeasure_apply _ _ hS.compl,
    ← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_congr fun j ↦ ?_
  by_cases hzj : z j ∈ S
  · rw [hybridSingularKernel_of_mem ν hS hzj, Measure.dirac_apply' _ hB]
    have hnotSc : z j ∉ Sᶜ := fun hc ↦ hc hzj
    by_cases hzB : z j ∈ B <;> simp [hzj, hzB, hnotSc]
  · rw [hybridSingularKernel_of_notMem ν hS hzj,
      indicator_of_notMem (fun h : z j ∈ B ∩ S ↦ hzj h.2), indicator_of_mem (hzj : z j ∈ Sᶜ)]; simp

private lemma eq_of_tvSupDist_eq_zero {μ₁ μ₂ : Measure 𝕏} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (h0 : tvSupDist μ₁ μ₂ = 0) : μ₁ = μ₂ := by
  ext B hB; have hle := abs_measureReal_sub_le_tvSupDist (μ₁ := μ₁) (μ₂ := μ₂) hB
  rw [h0, abs_nonpos_iff, sub_eq_zero] at hle
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ B),
    ← ENNReal.ofReal_toReal (measure_ne_top μ₂ B), ← measureReal_def, ← measureReal_def, hle]

/-- **Almost-sure decomposition and stick-breaking law for the directing measure of
`hybridSingularKernel`**. -/
theorem IsMVPS.ae_directing_eq_and_hasLaw_hybridSingularKernel [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {S : Set 𝕏}
    (hS : MeasurableSet S) (hSc : ν Sᶜ ≠ 0) (h : IsMVPS P X θ ν (hybridSingularKernel ν hS))
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde) :
    (∀ᵐ ω ∂P, (P_tilde ω : Measure 𝕏) =
      (P_tilde ω : Measure 𝕏).restrict S + (P_tilde ω : Measure 𝕏) Sᶜ • cond ν Sᶜ) ∧
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((sethuramanSampleLaw (ENNReal.ofReal θ • ν)).map
        (fun p ↦ (sethuramanMeasure p.1 p.2).restrict S +
          sethuramanMeasure p.1 p.2 Sᶜ • cond ν Sᶜ)) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hm_mk := isMarkovKernel_hybridSingularKernel ν hS hSc
  have hexch := h.exchangeable_hybridSingularKernel hS hSc
  have hm1 : ∀ᵐ x ∂ν, (hybridSingularKernel ν hS x).real univ = 1 :=
    Eventually.of_forall fun x ↦ by have := hm_mk.isProbabilityMeasure x; simp
  have hlaw0 := h.hasLaw_directing_stickBreaking_of_exchangeable_of_unit_mass hexch hm1 hdir
  let proj : Measure 𝕏 → Measure 𝕏 := fun μ ↦ μ.restrict S + μ Sᶜ • cond ν Sᶜ
  have hfun_eq : (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦
      kernelStickBreakingMeasure (hybridSingularKernel ν hS) p.1 p.2) =
      fun p ↦ proj (sethuramanMeasure p.1 p.2) :=
    funext fun p ↦ kernelStickBreakingMeasure_hybridSingularKernel_eq ν hS p.1 p.2
  have hlaw : HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((sethuramanSampleLaw (ENNReal.ofReal θ • ν)).map
        (fun p ↦ proj (sethuramanMeasure p.1 p.2))) P := by rwa [← hfun_eq]
  refine ⟨?_, hlaw⟩
  have : IsProbabilityMeasure (cond ν Sᶜ) := cond_isProbabilityMeasure hSc
  have hm_proj : Measurable proj := Measure.measurable_measure.mpr fun B hB ↦ by
    simp_rw [proj, add_apply, Measure.restrict_apply hB, smul_apply, smul_eq_mul]
    exact (Measure.measurable_coe (hB.inter hS)).add
      ((Measure.measurable_coe hS.compl).mul_const _)
  have hprob_proj : ∀ μ : Measure 𝕏, IsProbabilityMeasure μ → IsProbabilityMeasure (proj μ) :=
    fun μ _ ↦ ⟨by
      simp only [proj, add_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact (measure_add_measure_compl hS).trans measure_univ⟩
  have hfin_proj : ∀ Q : ProbabilityMeasure 𝕏, IsFiniteMeasure (proj (Q : Measure 𝕏)) :=
    fun Q ↦ by have := hprob_proj (Q : Measure 𝕏) Q.prop; infer_instance
  have hm_eqQ : MeasurableSet {Q : ProbabilityMeasure 𝕏 |
      (Q : Measure 𝕏) = proj (Q : Measure 𝕏)} := by
    have htv_m := measurable_tvSupDist_of_measurable measurable_subtype_coe
      (hm_proj.comp measurable_subtype_coe)
      (fun Q : ProbabilityMeasure 𝕏 ↦ (inferInstance : IsFiniteMeasure (Q : Measure 𝕏))) hfin_proj
    have hset_eq : {Q : ProbabilityMeasure 𝕏 | (Q : Measure 𝕏) = proj (Q : Measure 𝕏)} =
        (fun Q : ProbabilityMeasure 𝕏 ↦ tvSupDist (Q : Measure 𝕏) (proj (Q : Measure 𝕏))) ⁻¹'
          {0} := by
      ext Q; have := hfin_proj Q; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun heq ↦ by rw [← heq, tvSupDist_self], eq_of_tvSupDist_eq_zero⟩
    exact hset_eq ▸ htv_m (measurableSet_singleton 0)
  obtain ⟨E₀, hE₀_m, hE₀_pre⟩ := MeasurableSpace.measurableSet_comap.mp hm_eqQ
  let α_meas : Measure 𝕏 := ENNReal.ofReal θ • ν
  have hDP := isDirichletProcess_canonical_sethuramanMeasure
    (by simp [α_meas, h.theta_pos] : α_meas univ ≠ 0) (by simp [α_meas] : α_meas univ < ∞)
  have hae_π : ∀ᵐ p ∂(sethuramanSampleLaw α_meas), proj (sethuramanMeasure p.1 p.2) ∈ E₀ := by
    filter_upwards [hDP.ae_isProbabilityMeasure] with p hp
    let Dp := sethuramanMeasure p.1 p.2
    have hcondS : cond ν Sᶜ S = 0 := by
      rw [cond_apply hS.compl, compl_inter_self, measure_empty, mul_zero]
    have hproj_idem : proj (proj Dp) = proj Dp := by
      ext B hB
      simp only [proj, add_apply, Measure.restrict_apply hB, Measure.restrict_apply (hB.inter hS),
        Measure.restrict_apply hS.compl, smul_apply, smul_eq_mul]
      rw [show B ∩ S ∩ S = B ∩ S by ext; simp, measure_mono_null inter_subset_right hcondS,
        compl_inter_self S, measure_empty, mul_zero, add_zero, zero_add,
        cond_apply_self hSc (measure_ne_top ν Sᶜ), mul_one]
    have hQp : (⟨proj Dp, hprob_proj Dp hp⟩ : ProbabilityMeasure 𝕏) ∈
        {Q : ProbabilityMeasure 𝕏 | (Q : Measure 𝕏) = proj (Q : Measure 𝕏)} := hproj_idem.symm
    rwa [← hE₀_pre] at hQp
  have hae_map : ∀ᵐ μ ∂(P.map (fun ω ↦ (P_tilde ω : Measure 𝕏))), μ ∈ E₀ := by
    rw [hlaw.map_eq]
    exact (ae_map_iff (hm_proj.comp measurable_sethuramanMeasure).aemeasurable hE₀_m).mpr hae_π
  filter_upwards [ae_of_ae_map hlaw.aemeasurable hae_map] with ω hω
  have hmem_pre : P_tilde ω ∈ (Subtype.val ⁻¹' E₀ : Set (ProbabilityMeasure 𝕏)) := hω
  rwa [hE₀_pre] at hmem_pre

/-- Unit-$\theta$ specialization of `IsMVPS.ae_directing_eq_and_hasLaw_hybridSingularKernel`. -/
theorem IsMVPS.ae_directing_eq_and_hasLaw_hybridSingularKernel_unit_theta [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {ν : Measure 𝕏} {S : Set 𝕏}
    (hS : MeasurableSet S) (hSc : ν Sᶜ ≠ 0) (h : IsMVPS P X 1 ν (hybridSingularKernel ν hS))
    {P_tilde : Ω → ProbabilityMeasure 𝕏} (hdir : ConditionallyIIDWith P X P_tilde) :
    (∀ᵐ ω ∂P, (P_tilde ω : Measure 𝕏) =
      (P_tilde ω : Measure 𝕏).restrict S + (P_tilde ω : Measure 𝕏) Sᶜ • cond ν Sᶜ) ∧
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((sethuramanSampleLaw ν).map (fun p ↦ (sethuramanMeasure p.1 p.2).restrict S +
        sethuramanMeasure p.1 p.2 Sᶜ • cond ν Sᶜ)) P := by
  simpa only [ENNReal.ofReal_one, one_smul] using
    h.ae_directing_eq_and_hasLaw_hybridSingularKernel hS hSc hdir

private lemma gaussianReal_std_Ici_zero_pos_and_compl_pos :
    gaussianReal 0 1 (Ici (0 : ℝ)) ≠ 0 ∧ gaussianReal 0 1 (Ici (0 : ℝ))ᶜ ≠ 0 := by
  let ν := gaussianReal 0 1
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have hmap : ν.map (fun x : ℝ ↦ -x) = ν := by
    simpa [ν] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hIic : ν (Iic (0 : ℝ)) = ν (Ici (0 : ℝ)) := by
    conv_rhs => rw [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Ici,
      show (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic 0 by ext x; simp]
  have hcompl : ν (Ici (0 : ℝ))ᶜ = ν (Ici (0 : ℝ)) := by
    rw [show Iic (0 : ℝ) = (Ici (0 : ℝ))ᶜ ∪ {0} by ext x; simp [le_iff_lt_or_eq],
      measure_union (by simp) (measurableSet_singleton 0), measure_singleton, add_zero] at hIic
    exact hIic
  have hsum : ν (Ici (0 : ℝ)) + ν (Ici (0 : ℝ))ᶜ = 1 :=
    (measure_add_measure_compl measurableSet_Ici).trans measure_univ
  exact ⟨fun h0 ↦ by rw [h0, hcompl, h0, add_zero] at hsum; exact zero_ne_one hsum,
    fun h0c ↦ by rw [← hcompl, h0c, add_zero] at hsum; exact zero_ne_one hsum⟩

/-- **Standard-normal trajectory witness for `hybridSingularKernel`** on $\mathbb{R}$. -/
theorem exists_hybridSingularKernel_gaussianReal_example :
    let ν : Measure ℝ := gaussianReal 0 1
    let R : Kernel ℝ ℝ := hybridSingularKernel ν (measurableSet_Ici (a := (0 : ℝ)))
    let P : Measure (ℕ → ℝ) := mvpsTrajLaw 1 ν R
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    NullSingletonClass ν ∧ ν (Ici (0 : ℝ)) ≠ 0 ∧ ν (Ici (0 : ℝ))ᶜ ≠ 0 ∧
      IsMVPS P X 1 ν R ∧ Exchangeable P X ∧
      ∃ P_tilde : (ℕ → ℝ) → ProbabilityMeasure ℝ, ConditionallyIIDWith P X P_tilde ∧
        (∀ᵐ ω ∂P, (P_tilde ω : Measure ℝ) = (P_tilde ω : Measure ℝ).restrict (Ici 0) +
          (P_tilde ω : Measure ℝ) (Ici 0)ᶜ • cond ν (Ici 0)ᶜ) ∧
        HasLaw (fun ω ↦ (P_tilde ω : Measure ℝ))
          ((sethuramanSampleLaw ν).map (fun p ↦ (sethuramanMeasure p.1 p.2).restrict (Ici 0) +
            sethuramanMeasure p.1 p.2 (Ici 0)ᶜ • cond ν (Ici 0)ᶜ)) P := by
  intro ν R P X; have hnull : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨hS_pos, hSc_pos⟩ := gaussianReal_std_Ici_zero_pos_and_compl_pos
  have hm : IsMarkovKernel R := isMarkovKernel_hybridSingularKernel ν measurableSet_Ici hSc_pos
  have hMVPS : IsMVPS P X 1 ν R :=
    isMVPS_mvpsTrajLaw one_pos ν (isReplacementKernel_of_isMarkovKernel R)
  have : IsProbabilityMeasure P := hMVPS.isProbabilityMeasure_P
  have hexch := hMVPS.exchangeable_hybridSingularKernel_unit_theta measurableSet_Ici hSc_pos
  obtain ⟨P_tilde, hdir⟩ :=
    (deFinetti (fun n ↦ (hMVPS.measurable_coord n).aemeasurable) hexch).exists_directing
  obtain ⟨hae, hlaw⟩ := hMVPS.ae_directing_eq_and_hasLaw_hybridSingularKernel_unit_theta
    measurableSet_Ici hSc_pos hdir
  exact ⟨hnull, hS_pos, hSc_pos, hMVPS, hexch, P_tilde, hdir, hae, hlaw⟩

/-- **Counterexample to the unnormalized split stick-breaking display when $m \ne 1$**: on
$\mathbb{X} = \mathbb{R}$ with diffuse base measure $\nu = \mathcal{N}(0, 1)$, separating set
$S = [0, \infty)$ satisfying $0 < \nu(S)$ and $0 < \nu(S^{\mathrm{c}})$, $\theta = 2$, and balanced
hybrid replacement kernel $R = 2 \cdot \mathrm{hybridSingularKernel}\,\nu\,S$ ($m = 2$), the
canonical trajectory process is an exchangeable $\mathrm{MVPS}(2, \nu, R)$ with non-trivial
singular and absolutely-continuous regimes, yet for every directing random probability measure
$\tilde{P}$ the Giry law of $\tilde{P}$ differs from the unnormalized split stick-breaking law. -/
theorem exists_mvps_directing_law_ne_unnormalized_singular_stickBreaking :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ) (θ m : ℝ) (ν : Measure ℝ) (R : Kernel ℝ ℝ)
      (S : Set ℝ),
      0 < m ∧ MeasurableSet S ∧ 0 < ν S ∧ 0 < ν Sᶜ ∧
      IsMVPS P X θ ν R ∧ Exchangeable P X ∧ (∀ x : ℝ, (R x).real univ = m) ∧
      (∀ x ∈ S, R x = (R x).singularPart ν ∧ (R x).singularPart ν Sᶜ = 0) ∧
      (∀ x ∈ Sᶜ, R x = ν.withDensity ((R x).rnDeriv ν) ∧
        (ν.withDensity ((R x).rnDeriv ν)) S = 0) ∧
      (∃ P_tilde : (ℕ → ℝ) → ProbabilityMeasure ℝ, ConditionallyIIDWith P X P_tilde) ∧
      (∀ P_tilde : (ℕ → ℝ) → ProbabilityMeasure ℝ,
        ConditionallyIIDWith P X P_tilde →
          P.map (fun ω ↦ (P_tilde ω : Measure ℝ)) ≠
            (sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)).map
              (fun p ↦
                (Measure.sum fun j ↦
                  S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
                    ENNReal.ofReal (sethuramanWeight p.1 j) • (R (p.2 j)).singularPart ν) +
                (Measure.sum fun j ↦
                  Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
                    ENNReal.ofReal (sethuramanWeight p.1 j) •
                      ν.withDensity ((R (p.2 j)).rnDeriv ν)))) := by
  let ν : Measure ℝ := gaussianReal 0 1
  let S : Set ℝ := Ici (0 : ℝ)
  have hS : MeasurableSet S := measurableSet_Ici
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨hS_ne, hSc_ne⟩ := gaussianReal_std_Ici_zero_pos_and_compl_pos
  let R₀ : Kernel ℝ ℝ := hybridSingularKernel ν hS
  have hm₀ : IsMarkovKernel R₀ := isMarkovKernel_hybridSingularKernel ν hS hSc_ne
  let R : Kernel ℝ ℝ := (2 : ℕ) • R₀
  let P : Measure (ℕ → ℝ) := mvpsTrajLaw 2 ν R
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hR_univ : ∀ x : ℝ, R x univ = 2 := fun x ↦ by
    have := hm₀.isProbabilityMeasure x
    simp [R, smul_apply, nsmul_eq_mul, measure_univ]
  have hm_real : ∀ x : ℝ, (R x).real univ = 2 := fun x ↦ by
    rw [measureReal_def, hR_univ x]; norm_num
  have hR_rep : IsReplacementKernel R :=
    isReplacementKernel_iff.mpr
      ⟨fun x ↦ ⟨by rw [hR_univ x]; exact ENNReal.ofNat_lt_top⟩,
        fun x ↦ ⟨fun h0 ↦ by have h2 := hR_univ x; rw [h0] at h2; simp at h2⟩⟩
  have hMVPS : IsMVPS P X 2 ν R := isMVPS_mvpsTrajLaw (by norm_num) ν hR_rep
  have : IsProbabilityMeasure P := hMVPS.isProbabilityMeasure_P
  have hnorm : normalizeKernel R = R₀ := by
    ext x B _
    rw [normalizeKernel_apply', hR_univ x]
    change (2 : ℝ≥0∞)⁻¹ * ((2 : ℕ) • (R₀ x B)) = R₀ x B
    rw [nsmul_eq_mul, Nat.cast_ofNat,
      ENNReal.inv_mul_cancel_left (by norm_num) ENNReal.ofNat_ne_top]
  have hMVPS₀ : IsMVPS P X 1 ν R₀ := by
    have h1 := hMVPS.of_forall_measureReal_univ_eq (by norm_num : (0 : ℝ) < 2) hm_real
    rwa [show (2 : ℝ) / 2 = 1 by norm_num, hnorm] at h1
  have hexch : Exchangeable P X := hMVPS₀.exchangeable_hybridSingularKernel_unit_theta hS hSc_ne
  have hex_dir : ∃ P_tilde : (ℕ → ℝ) → ProbabilityMeasure ℝ, ConditionallyIIDWith P X P_tilde :=
    (deFinetti (fun n ↦ (hMVPS.measurable_coord n).aemeasurable) hexch).exists_directing
  have hS_sing : ∀ x ∈ S, R x = (R x).singularPart ν ∧ (R x).singularPart ν Sᶜ = 0 := by
    intro x hx
    have hRx : R x = (2 : ℕ) • Measure.dirac x := by
      simp [R, R₀, hybridSingularKernel_of_mem ν hS hx]
    have hms : R x ⟂ₘ ν := by
      rw [hRx]
      exact ⟨{x}ᶜ, (measurableSet_singleton x).compl, by simp, by simp [measure_singleton]⟩
    have hsp : (R x).singularPart ν = R x := by
      have _ := hR_rep.isFiniteMeasure x
      exact Measure.singularPart_eq_self.mpr hms
    exact ⟨hsp.symm, by rw [hsp, hRx]; simp [Measure.dirac_apply' _ hS.compl, hx]⟩
  have hSc_ac : ∀ x ∈ Sᶜ, R x = ν.withDensity ((R x).rnDeriv ν) ∧
      (ν.withDensity ((R x).rnDeriv ν)) S = 0 := by
    intro x hx
    have hRx : R x = (2 : ℕ) • cond ν Sᶜ := by
      simp [R, R₀, hybridSingularKernel_of_notMem ν hS hx]
    have hac : R x ≪ ν :=
      Measure.AbsolutelyContinuous.mk fun _ _ h0 ↦ by
        rw [hRx, smul_apply, nsmul_eq_mul, cond_absolutelyContinuous h0, mul_zero]
    have _ := hR_rep.isFiniteMeasure x
    have hwd : ν.withDensity ((R x).rnDeriv ν) = R x := Measure.withDensity_rnDeriv_eq (R x) ν hac
    have h0 : R x S = 0 := by
      rw [hRx, smul_apply, nsmul_eq_mul, cond_apply hS.compl, compl_inter_self, measure_empty,
        mul_zero, mul_zero]
    exact ⟨hwd.symm, hwd.symm ▸ h0⟩
  refine ⟨P, X, 2, 2, ν, R, S, by norm_num, hS, pos_iff_ne_zero.mpr hS_ne,
    pos_iff_ne_zero.mpr hSc_ne, hMVPS, hexch, hm_real, hS_sing, hSc_ac, hex_dir,
    fun P_tilde hdir heq ↦ ?_⟩
  have hsplit_eq : (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
      (Measure.sum fun j ↦
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
          ENNReal.ofReal (sethuramanWeight p.1 j) • (R (p.2 j)).singularPart ν) +
      (Measure.sum fun j ↦
        Sᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 j) •
          ENNReal.ofReal (sethuramanWeight p.1 j) •
            ν.withDensity ((R (p.2 j)).rnDeriv ν))) =
      fun p ↦ kernelStickBreakingMeasure R p.1 p.2 := by
    ext p B hB
    rw [add_apply, Measure.sum_apply _ hB, Measure.sum_apply _ hB,
      kernelStickBreakingMeasure_apply R p.1 p.2 hB, ← tsum_add]
    refine tsum_congr fun j ↦ ?_
    by_cases hzj : p.2 j ∈ S
    · have hnot : p.2 j ∉ Sᶜ := fun hc ↦ hc hzj
      simp [hzj, hnot, ← (hS_sing (p.2 j) hzj).1]
    · have hmemc : p.2 j ∈ Sᶜ := hzj
      simp [hzj, hmemc, ← (hSc_ac (p.2 j) hmemc).1]
  rw [hsplit_eq] at heq
  let S₁ : Set (Measure ℝ) := {μ : Measure ℝ | μ univ = 1}
  have hS₁m : MeasurableSet S₁ := (Measure.measurable_coe .univ) (measurableSet_singleton 1)
  have hm_dir : Measurable (fun ω ↦ (P_tilde ω : Measure ℝ)) :=
    measurable_subtype_coe.comp hdir.measurable_directing
  have hlhs : (P.map (fun ω ↦ (P_tilde ω : Measure ℝ))) S₁ = 1 := by
    rw [Measure.map_apply hm_dir hS₁m,
      show (fun ω ↦ (P_tilde ω : Measure ℝ)) ⁻¹' S₁ = univ by ext ω; simp [S₁, measure_univ],
      measure_univ]
  let α_meas : Measure ℝ := ENNReal.ofReal (2 / 2 : ℝ) • ν
  have hDP := isDirichletProcess_canonical_sethuramanMeasure
    (by simp [α_meas] : α_meas univ ≠ 0) (by simp [α_meas] : α_meas univ < ∞)
  have hrhs : ((sethuramanSampleLaw α_meas).map
      (fun p ↦ kernelStickBreakingMeasure R p.1 p.2)) S₁ = 0 := by
    rw [Measure.map_apply (measurable_kernelStickBreakingMeasure R) hS₁m]
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hDP.ae_isProbabilityMeasure)
    intro hprob
    have hsum1 : sethuramanMeasure p.1 p.2 univ = 1 := @measure_univ ℝ _ _ hprob
    rw [sethuramanMeasure_apply _ _ .univ] at hsum1
    simp only [indicator_univ, Pi.one_apply, mul_one] at hsum1
    have hksb : kernelStickBreakingMeasure R p.1 p.2 univ = 2 := by
      rw [kernelStickBreakingMeasure_apply R p.1 p.2 .univ]
      simp_rw [hR_univ]; rw [ENNReal.tsum_mul_right, hsum1, one_mul]
    have hp1 : kernelStickBreakingMeasure R p.1 p.2 univ = 1 := hp
    rw [hksb] at hp1; norm_num at hp1
  exact one_ne_zero (hlhs.symm.trans ((congrArg (· S₁) heq).trans hrhs))
end HybridExample

/-! ### 2. Balance and Diffuseness of `ν` under `ν`-Mutual Singularity -/
section BalanceAndDiffuseness
variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

/-- **Balance and base diffuseness under $\nu$-mutual singularity**. -/
theorem IsMVPS.isBalancedKernel_and_nullSingletonClass_of_ae_mutuallySingular
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hsing : ∀ᵐ x ∂ν, R x ⟂ₘ ν) :
    ¬ iIndepFun X P ∧ IsBalancedKernel ν R ∧ NullSingletonClass ν := by
  let _ := upgradeStandardBorel 𝕏
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hR : IsReplacementKernel R := h.isReplacementKernel
  have hnot_iid : ¬ iIndepFun X P := fun hiid ↦ by
    have hid : ∀ m n : ℕ, IdentDistrib (X m) (X n) P P := fun m n ↦
      (hexch.contractable fun i ↦ (h.measurable_coord i).aemeasurable).identDistrib_coord
        (h.measurable_coord m).aemeasurable (h.measurable_coord n).aemeasurable
    have hRν : ∀ᵐ x ∂ν, normalizeKernel R x = ν := h.iIndepFun_and_identDistrib_iff.mp ⟨hiid, hid⟩
    have hae_false : ∀ᵐ _ : 𝕏 ∂ν, False := by
      filter_upwards [hsing, hRν] with x ⟨A, hAm, hRA, hνAc⟩ hx_norm
      have hsmul := hR.smul_normalizeKernel x
      rw [hx_norm] at hsmul; rw [← hsmul, smul_apply, smul_eq_mul, mul_eq_zero] at hRA
      have hνA : ν A = 0 := hRA.resolve_left (hR.measure_univ_ne_zero x)
      exact one_ne_zero ((measure_univ (μ := ν)).symm.trans
        ((measure_add_measure_compl hAm).symm.trans (by rw [hνA, hνAc, add_zero])))
    have hν_univ0 : ν univ = 0 := by simpa using ae_iff.mp hae_false
    exact one_ne_zero ((measure_univ (μ := ν)).symm.trans hν_univ0)
  have hbal : IsBalancedKernel ν R := (h.isBalancedKernel_or_iIndepFun_of_exchangeable
    hexch).resolve_right fun hiid ↦ hnot_iid hiid.1
  refine ⟨hnot_iid, hbal, ⟨fun z ↦ ?_⟩⟩
  by_contra hνz; obtain ⟨m, hm_pos, hm_ae⟩ := isBalancedKernel_iff.mp hbal
  let K : Kernel 𝕏 𝕏 := normalizeKernel R
  have : IsMarkovKernel K := hR.isMarkovKernel_normalizeKernel
  let θ' : ℝ := θ / m; have hθ' : 0 < θ' := div_pos h.theta_pos hm_pos
  have h' : IsMVPS P X θ' ν K :=
    h.normalize_of_exchangeable_of_ae_measureReal_univ_eq hexch hm_pos hm_ae
  have hae_Kz0 : ∀ᵐ x ∂ν, (K x).real {z} = 0 := by
    filter_upwards [hsing] with x ⟨A, _, hRA, hνAc⟩
    have hzA : z ∈ A := by_contra fun hzAc ↦
      hνz (measure_mono_null (singleton_subset_iff.mpr hzAc) hνAc)
    simp [K, measureReal_def, measure_mono_null (singleton_subset_iff.mpr hzA) hRA]
  have hm_z : MeasurableSet ({z} : Set 𝕏) := measurableSet_singleton z
  let f : Ω → ℝ := (X 1 ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ))
  have hce : P[f | prefixSigma X 1] =ᵐ[P] fun ω ↦
      (mvpsPredictiveKernel θ' ν K 1 (prefixTuple X 1 ω)).real {z} := h'.condExp_eq le_rfl hm_z
  have hint_lhs : ∫ ω, f ω ∂P = ν.real {z} := by
    rw [integral_indicator ((h.measurable_coord 1) hm_z), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, ← Measure.map_apply (h.measurable_coord 1) hm_z,
      h'.map_coord_eq_of_exchangeable hexch 1, ← measureReal_def]
  have hpred_ae : ∀ᵐ ω ∂P,
      (mvpsPredictiveKernel θ' ν K 1 (prefixTuple X 1 ω)).real {z} =
        (θ' / (θ' + 1)) * ν.real {z} := by
    have hae_X0 : ∀ᵐ ω ∂P, (K (X 0 ω)).real {z} = 0 :=
      ae_of_ae_map h'.hasLaw_zero.aemeasurable (by rwa [h'.hasLaw_zero.map_eq])
    filter_upwards [hae_X0] with ω hω0; have : IsProbabilityMeasure (K (X 0 ω)) := inferInstance
    rw [mvpsPredictiveKernel_real_apply hθ' ν (fun _ ↦ inferInstance) 1 (prefixTuple X 1 ω) {z}]
    simp only [Fin.sum_univ_one, prefixTuple_apply, Fin.val_zero, hω0, add_zero, probReal_univ]
    ring
  have hint_rhs : ∫ ω, P[f | prefixSigma X 1] ω ∂P = (θ' / (θ' + 1)) * ν.real {z} := by
    rw [integral_congr_ae (hce.trans hpred_ae), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have heq_real : ν.real {z} = (θ' / (θ' + 1)) * ν.real {z} :=
    hint_lhs.symm.trans ((integral_condExp (prefixSigma_le h.measurable_coord 1)).symm.trans
      hint_rhs)
  have hpos_z : 0 < ν.real {z} := ENNReal.toReal_pos hνz (measure_ne_top ν {z})
  have hden_pos : 0 < θ' + 1 := by linarith
  have hlin : (θ' + 1) * ν.real {z} = θ' * ν.real {z} :=
    calc (θ' + 1) * ν.real {z} = (θ' + 1) * ((θ' / (θ' + 1)) * ν.real {z}) := by
          conv_lhs => rw [heq_real]
      _ = θ' * ν.real {z} := by field_simp [hden_pos.ne']
  linarith

/-- Pointwise specialization of
`IsMVPS.isBalancedKernel_and_nullSingletonClass_of_ae_mutuallySingular`. -/
theorem IsMVPS.isBalancedKernel_and_nullSingletonClass_of_mutuallySingular [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hsing : ∀ x, R x ⟂ₘ ν) : ¬ iIndepFun X P ∧ IsBalancedKernel ν R ∧ NullSingletonClass ν :=
  h.isBalancedKernel_and_nullSingletonClass_of_ae_mutuallySingular hexch
    (Eventually.of_forall hsing)
end BalanceAndDiffuseness

/-! ### 3. Purely Atomic Singular Replacement Kernels and Symmetric-Dirac Example -/
section PurelyAtomicSingular
variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕏]

/-- **Countable-support characterization of purely atomic $s$-finite measures**. -/
theorem diffusePart_eq_zero_iff_exists_countable_compl_eq_zero [MeasurableSingletonClass 𝕏]
    (μ : Measure 𝕏) [SFinite μ] :
    μ.diffusePart = 0 ↔ ∃ D : Set 𝕏, D.Countable ∧ μ Dᶜ = 0 := by
  refine ⟨fun h0 ↦ ⟨μ.positiveSingletons, μ.countable_positiveSingletons, ?_⟩, ?_⟩
  · calc μ μ.positiveSingletonsᶜ
        = (μ.atomicPart + μ.diffusePart) μ.positiveSingletonsᶜ := by
          rw [μ.atomicPart_add_diffusePart]
      _ = μ.atomicPart μ.positiveSingletonsᶜ := by rw [h0, add_zero]
      _ = 0 := μ.atomicPart_apply_compl
  · rintro ⟨D, hD_cnt, hμDc⟩
    have hdiff_D : μ.diffusePart D = 0 := by
      conv_lhs => rw [← biUnion_of_singleton D]
      exact (measure_biUnion_null_iff hD_cnt).mpr fun z _ ↦ μ.diffusePart_apply_singleton z
    have hdiff_Dc : μ.diffusePart Dᶜ = 0 :=
      nonpos_iff_eq_zero.mp ((μ.diffusePart_le Dᶜ).trans_eq hμDc)
    exact Measure.measure_univ_eq_zero.mp
      ((measure_add_measure_compl hD_cnt.measurableSet).symm.trans (by simp [hdiff_D, hdiff_Dc]))

private lemma measurable_kernel_singleton [StandardBorelSpace 𝕏] {K : Kernel 𝕏 𝕏}
    (hfin : ∀ x, IsFiniteMeasure (K x)) : Measurable fun x : 𝕏 ↦ K x {x} := by
  let _ := upgradeStandardBorel 𝕏
  have hm := Kernel.measurable_kernel_prodMk_left_of_finite isClosed_diagonal.measurableSet hfin
  rwa [show (fun x : 𝕏 ↦ K x (Prod.mk x ⁻¹' diagonal 𝕏)) = fun x ↦ K x {x} by
    ext x; congr 1; ext y; simp [eq_comm]] at hm

private lemma exists_ae_set_atomic_singular_dichotomy [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hsing : ∀ᵐ x ∂ν, R x ⟂ₘ ν) (hdisc : ∀ᵐ x ∂ν, (R x).diffusePart = 0) :
    ∃ G : Set 𝕏, (∀ᵐ x ∂ν, x ∈ G) ∧ (∀ x ∈ G, 0 < R x {x}) ∧
      ∀ x ∈ G, ∀ y ∈ G, R x = R y ∨ R x ⟂ₘ R y := by
  let _ := upgradeStandardBorel 𝕏
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hR : IsReplacementKernel R := h.isReplacementKernel
  obtain ⟨_, hbal, _⟩ :=
    h.isBalancedKernel_and_nullSingletonClass_of_ae_mutuallySingular hexch hsing
  obtain ⟨m, hm_pos, hm_ae⟩ := isBalancedKernel_iff.mp hbal
  let K : Kernel 𝕏 𝕏 := normalizeKernel R
  have hKm : IsMarkovKernel K := hR.isMarkovKernel_normalizeKernel
  have hK : IsMVPS P X (θ / m) ν K :=
    h.normalize_of_exchangeable_of_ae_measureReal_univ_eq hexch hm_pos hm_ae
  have hjoint := hK.compProd_symm_of_exchangeable hexch
  obtain ⟨C₀, _, hνC₀, hC₀_fib⟩ := hK.exists_ae_univ_kernel_eq_on_fiber_of_exchangeable hexch
  have hpos_eq : ∀ x : 𝕏, (K x).positiveSingletons = (R x).positiveSingletons := fun x ↦ by
    have := hR.isFiniteMeasure x
    have hc0 : (R x univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top (R x) univ)
    ext y; simp [Measure.mem_positiveSingletons_iff, K, normalizeKernel_apply, smul_apply,
      smul_eq_mul, hc0]
  have hatom_compl : ∀ x : 𝕏, (R x).diffusePart = 0 → K x (K x).positiveSingletonsᶜ = 0 :=
    fun x hx0 ↦ by
      have := hR.isFiniteMeasure x
      have hR0 : R x (R x).positiveSingletonsᶜ = 0 :=
        calc R x (R x).positiveSingletonsᶜ
            = ((R x).atomicPart + (R x).diffusePart) (R x).positiveSingletonsᶜ := by
                rw [(R x).atomicPart_add_diffusePart]
          _ = (R x).atomicPart (R x).positiveSingletonsᶜ := by rw [hx0, add_zero]
          _ = 0 := (R x).atomicPart_apply_compl
      rw [hpos_eq x]; simp [K, normalizeKernel_apply, smul_apply, smul_eq_mul, hR0]
  have hfib_atom_eq : ∀ x ∈ C₀, ∀ y ∈ (K x).positiveSingletons, K y = K x :=
    fun x hxC y hy ↦ by_contra fun hne ↦
      (Measure.mem_positiveSingletons_iff (K x) y).mp hy
        (measure_mono_null (singleton_subset_iff.mpr hne) (ae_iff.mp (hC₀_fib x hxC).2))
  let D : Set 𝕏 := {x : 𝕏 | K x {x} ≠ 0}
  have hD_m : MeasurableSet D :=
    (measurable_kernel_singleton (K := K) fun _ ↦ inferInstance) (measurableSet_singleton 0).compl
  have hae_KD_one : ∀ᵐ x ∂ν, K x D = 1 := by
    filter_upwards [mem_ae_iff.mpr hνC₀, hdisc] with x hxC hx_disc
    have hsub : (K x).positiveSingletons ⊆ D := fun y hy ↦ by
      change K y {y} ≠ 0; rw [hfib_atom_eq x hxC y hy]
      exact (Measure.mem_positiveSingletons_iff (K x) y).mp hy
    have hDc0 : K x Dᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsub) (hatom_compl x hx_disc)
    have huniv : K x D + K x Dᶜ = 1 := (measure_add_measure_compl hD_m).trans
      (@measure_univ 𝕏 _ (K x) (hKm.isProbabilityMeasure x))
    rwa [hDc0, add_zero] at huniv
  have hνD_one : ν D = 1 := by
    have hswap : (ν ⊗ₘ K) (univ ×ˢ D) = (ν ⊗ₘ K) (D ×ˢ univ) := by
      conv_lhs => rw [hjoint]
      rw [Measure.map_apply measurable_swap (MeasurableSet.univ.prod hD_m),
        show Prod.swap ⁻¹' (univ ×ˢ D) = D ×ˢ univ by ext ⟨u, v⟩; simp]
    rw [Measure.compProd_apply_prod MeasurableSet.univ hD_m,
      Measure.compProd_apply_prod hD_m MeasurableSet.univ, Measure.restrict_univ] at hswap
    have hlhs : ∫⁻ x, K x D ∂ν = 1 := by
      rw [lintegral_congr_ae hae_KD_one, lintegral_one, measure_univ]
    have hrhs : ∫⁻ x in D, K x univ ∂ν = ν D := by
      have h1 : ∀ x, K x univ = 1 := fun x ↦ @measure_univ 𝕏 _ (K x) (hKm.isProbabilityMeasure x)
      simp [h1]
    exact hrhs.symm.trans (hswap.symm.trans hlhs)
  have hae_D : ∀ᵐ x ∂ν, x ∈ D := mem_ae_iff.mpr ((ENNReal.add_right_inj ENNReal.one_ne_top).mp
    ((hνD_one ▸ (measure_add_measure_compl hD_m).trans measure_univ).trans (add_zero 1).symm))
  let G : Set 𝕏 := {x : 𝕏 | x ∈ C₀ ∧ x ∈ D ∧ (R x).diffusePart = 0 ∧ (R x).real univ = m}
  have hae_G : ∀ᵐ x ∂ν, x ∈ G := by
    filter_upwards [mem_ae_iff.mpr hνC₀, hae_D, hdisc, hm_ae] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  refine ⟨G, hae_G, fun x ⟨_, hxD, _, _⟩ ↦ pos_iff_ne_zero.mpr
      ((Measure.mem_positiveSingletons_iff (R x) x).mp
        (hpos_eq x ▸ (Measure.mem_positiveSingletons_iff (K x) x).mpr hxD)),
    fun x ⟨hxC, hxD, hx_disc, hx_m⟩ y ⟨hyC, hyD, hy_disc, hy_m⟩ ↦ ?_⟩
  have hR_eq : ∀ z : 𝕏, (R z).real univ = m → R z = ENNReal.ofReal m • K z := fun z hz_m ↦ by
    have := hR.isFiniteMeasure z
    have huniv : R z univ = ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (R z) univ), ← measureReal_def, hz_m]
    simpa [K, huniv] using (hR.smul_normalizeKernel z).symm
  by_cases hy_in : y ∈ (K x).positiveSingletons
  · exact Or.inl (by rw [hR_eq x hx_m, hR_eq y hy_m, hfib_atom_eq x hxC y hy_in])
  · refine Or.inr ?_
    have hdisj : Disjoint (K x).positiveSingletons (K y).positiveSingletons :=
      disjoint_left.mpr fun z hzx hzy ↦ hy_in <| by
        rw [(hfib_atom_eq x hxC z hzx).symm.trans (hfib_atom_eq y hyC z hzy)]
        exact (Measure.mem_positiveSingletons_iff (K y) y).mpr hyD
    have hKy_Dx : K y (K x).positiveSingletons = 0 :=
      measure_mono_null (subset_compl_iff_disjoint_right.mpr hdisj) (hatom_compl y hy_disc)
    have hK_ms : K x ⟂ₘ K y := ⟨(K x).positiveSingletonsᶜ,
      (K x).measurableSet_positiveSingletons.compl, hatom_compl x hx_disc, by simpa using hKy_Dx⟩
    rw [hR_eq x hx_m, hR_eq y hy_m]; exact ((hK_ms.smul _).symm.smul _).symm

/-- **Purely atomic singular dichotomy**: $R_x(\{x\}) > 0$ $\nu$-a.e. and
$R_x = R_y \lor R_x \perp R_y$ $(\nu \times \nu)$-a.e. -/
theorem
    IsMVPS.ae_singleton_pos_and_eq_or_mutuallySingular_of_ae_mutuallySingular_of_ae_diffusePart
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hsing : ∀ᵐ x ∂ν, R x ⟂ₘ ν) (hdisc : ∀ᵐ x ∂ν, (R x).diffusePart = 0) :
    (∀ᵐ x ∂ν, 0 < R x {x}) ∧ (∀ᵐ p ∂(ν.prod ν), R p.1 = R p.2 ∨ R p.1 ⟂ₘ R p.2) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  obtain ⟨G, hae_G, hG_pos, hG_dichot⟩ :=
    exists_ae_set_atomic_singular_dichotomy h hexch hsing hdisc
  have hae_prod : ∀ᵐ p ∂(ν.prod ν), p.1 ∈ G ∧ p.2 ∈ G :=
    (MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_G).and
      (MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_G)
  exact ⟨hae_G.mono hG_pos, hae_prod.mono fun p ⟨hp1, hp2⟩ ↦ hG_dichot p.1 hp1 p.2 hp2⟩

/-- Curried $(\forall^{\mathrm{m}} x,\; \forall^{\mathrm{m}} y)$ companion to
`IsMVPS.ae_singleton_pos_and_eq_or_mutuallySingular_of_ae_mutuallySingular_of_ae_diffusePart`. -/
theorem IsMVPS.ae_singleton_pos_and_curried_eq_or_mutuallySingular_of_ae_diffusePart
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hsing : ∀ᵐ x ∂ν, R x ⟂ₘ ν) (hdisc : ∀ᵐ x ∂ν, (R x).diffusePart = 0) :
    (∀ᵐ x ∂ν, 0 < R x {x}) ∧ (∀ᵐ x ∂ν, ∀ᵐ y ∂ν, R x = R y ∨ R x ⟂ₘ R y) := by
  obtain ⟨G, hae_G, hG_pos, hG_dichot⟩ :=
    exists_ae_set_atomic_singular_dichotomy h hexch hsing hdisc
  exact ⟨hae_G.mono hG_pos, hae_G.mono fun x hx ↦ hae_G.mono fun y hy ↦ hG_dichot x hx y hy⟩

/-- Pointwise specialization (`∀ x, R x ⟂ₘ ν` and `∀ x, (R x).diffusePart = 0`) of the purely
atomic singular dichotomy. -/
theorem IsMVPS.ae_singleton_pos_and_eq_or_mutuallySingular_of_mutuallySingular_of_discrete
    [StandardBorelSpace 𝕏] {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    {R : Kernel 𝕏 𝕏} (h : IsMVPS P X θ ν R) (hexch : Exchangeable P X)
    (hsing : ∀ x, R x ⟂ₘ ν) (hdisc : ∀ x, (R x).diffusePart = 0) :
    (∀ᵐ x ∂ν, 0 < R x {x}) ∧ (∀ᵐ p ∂(ν.prod ν), R p.1 = R p.2 ∨ R p.1 ⟂ₘ R p.2) ∧
      (∀ᵐ x ∂ν, ∀ᵐ y ∂ν, R x = R y ∨ R x ⟂ₘ R y) := by
  obtain ⟨hpos, hprod⟩ :=
    h.ae_singleton_pos_and_eq_or_mutuallySingular_of_ae_mutuallySingular_of_ae_diffusePart
      hexch (Eventually.of_forall hsing) (Eventually.of_forall hdisc)
  obtain ⟨_, hcur⟩ := h.ae_singleton_pos_and_curried_eq_or_mutuallySingular_of_ae_diffusePart
    hexch (Eventually.of_forall hsing) (Eventually.of_forall hdisc)
  exact ⟨hpos, hprod, hcur⟩
end PurelyAtomicSingular

/-! ### 4. Symmetric Two-Atom Replacement Kernel Witness on `ℝ` -/
section SymmDiracExample

/-- The **symmetric two-atom Markov kernel** $R_x = \frac{1}{2}\delta_x + \frac{1}{2}\delta_{-x}$
on $\mathbb{R}$. -/
def symmDiracKernel : Kernel ℝ ℝ :=
  ⟨fun x ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac (-x),
    Measure.measurable_measure.mpr fun B hB ↦ by
      simp_rw [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
      exact (measurable_const.mul (measurable_const.indicator hB)).add
        (measurable_const.mul ((measurable_const.indicator hB).comp measurable_neg))⟩

/-- Unfolding formula for `symmDiracKernel`. -/
lemma symmDiracKernel_def (x : ℝ) :
    symmDiracKernel x =
      (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac (-x) := by rfl

/-- Evaluation of `symmDiracKernel` on a measurable set $B \subseteq \mathbb{R}$. -/
@[simp, grind =]
lemma symmDiracKernel_apply (x : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    symmDiracKernel x B =
      (1 / 2 : ℝ≥0∞) * B.indicator 1 x + (1 / 2 : ℝ≥0∞) * B.indicator 1 (-x) := by
  simp [symmDiracKernel_def, Measure.dirac_apply' _ hB, smul_apply, smul_eq_mul]

/-- `symmDiracKernel` is a Markov kernel on $\mathbb{R}$. -/
instance isMarkovKernel_symmDiracKernel : IsMarkovKernel symmDiracKernel :=
  ⟨fun x ↦ ⟨by
    rw [symmDiracKernel_apply x MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]; exact ENNReal.add_halves 1⟩⟩

@[instance_reducible]
private def evenBorelSigma : MeasurableSpace ℝ where
  MeasurableSet' A := MeasurableSet A ∧ (fun x : ℝ ↦ -x) ⁻¹' A = A
  measurableSet_empty := ⟨MeasurableSet.empty, rfl⟩
  measurableSet_compl _ hA := ⟨hA.1.compl, congrArg compl hA.2⟩
  measurableSet_iUnion f hf :=
    ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, by simp_rw [preimage_iUnion, (hf _).2]⟩

private lemma evenBorelSigma_le : evenBorelSigma ≤ (inferInstance : MeasurableSpace ℝ) :=
  fun _ hA ↦ hA.1

private def symmDiracRCDKernel : Kernel[evenBorelSigma, inferInstance] ℝ ℝ :=
  @Kernel.mk ℝ ℝ evenBorelSigma inferInstance (fun x ↦ symmDiracKernel x) <| by
    refine @Measure.measurable_measure ℝ ℝ evenBorelSigma inferInstance _ |>.mpr fun B hB ↦ ?_
    let B' : Set ℝ := (fun x : ℝ ↦ -x) ⁻¹' B; have hB' : MeasurableSet B' := measurable_neg hB
    have hBB'_inter : MeasurableSet[evenBorelSigma] (B ∩ B') :=
      ⟨hB.inter hB', by ext x; simp [B', and_comm]⟩
    have hBB'_union : MeasurableSet[evenBorelSigma] (B ∪ B') :=
      ⟨hB.union hB', by ext x; simp [B', or_comm]⟩
    have hfun : (fun x : ℝ ↦ symmDiracKernel x B) = fun x ↦ (1 / 2 : ℝ≥0∞) *
        ((B ∩ B').indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
          (B ∪ B').indicator (fun _ ↦ (1 : ℝ≥0∞)) x) := by
      ext x; rw [symmDiracKernel_apply x hB, ← mul_add]; congr 1
      by_cases hxB : x ∈ B <;> by_cases hnxB : -x ∈ B <;> simp [B', hxB, hnxB]
    rw [hfun]
    exact (@measurable_const ℝ≥0∞ ℝ _ evenBorelSigma _).mul
      (((@measurable_const ℝ≥0∞ ℝ _ evenBorelSigma 1).indicator hBB'_inter).add
        ((@measurable_const ℝ≥0∞ ℝ _ evenBorelSigma 1).indicator hBB'_union))

private lemma isRegularCondDist_symmDiracRCDKernel {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsymm : ν.map (fun x : ℝ ↦ -x) = ν) :
    IsRegularCondDist evenBorelSigma id symmDiracRCDKernel ν := by
  have hκm : @IsMarkovKernel ℝ ℝ evenBorelSigma inferInstance symmDiracRCDKernel :=
    ⟨fun x ↦ isMarkovKernel_symmDiracKernel.isProbabilityMeasure x⟩
  refine isRegularCondDist_of_setLIntegral_eq evenBorelSigma_le hκm
    fun {A B} ⟨hAm, hAsymm⟩ hB ↦ ?_
  change ∫⁻ x in A, symmDiracKernel x B ∂ν = ν (A ∩ B)
  have h1 : ∀ x : ℝ, symmDiracKernel x B = (1 / 2 : ℝ≥0∞) * B.indicator (fun _ ↦ 1) x +
      (1 / 2 : ℝ≥0∞) * ((fun y : ℝ ↦ -y) ⁻¹' B).indicator (fun _ ↦ 1) x :=
    fun x ↦ symmDiracKernel_apply x hB
  simp_rw [h1]
  rw [lintegral_add_left ((measurable_const.indicator hB).const_mul (1 / 2 : ℝ≥0∞)),
    lintegral_const_mul _ (measurable_const.indicator hB),
    lintegral_const_mul _ (measurable_const.indicator (measurable_neg hB)),
    lintegral_indicator hB, Measure.restrict_restrict hB, setLIntegral_one, inter_comm B A,
    lintegral_indicator (measurable_neg hB), Measure.restrict_restrict (measurable_neg hB),
    setLIntegral_one,
    show ((fun x : ℝ ↦ -x) ⁻¹' B) ∩ A = (fun x : ℝ ↦ -x) ⁻¹' (A ∩ B) by
      rw [preimage_inter, hAsymm, inter_comm],
    ← Measure.map_apply measurable_neg (hAm.inter hB), hsymm, ← add_mul, ENNReal.add_halves 1,
    one_mul]

/-- **Concrete standard-normal witness for purely atomic singular replacement kernels**. -/
theorem exists_symmDirac_gaussianReal_discrete_singular_example :
    let ν : Measure ℝ := gaussianReal 0 1
    let R : Kernel ℝ ℝ := symmDiracKernel
    let P : Measure (ℕ → ℝ) := mvpsTrajLaw 1 ν R
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    IsMVPS P X 1 ν R ∧ Exchangeable P X ∧ (∀ x : ℝ, R x ⟂ₘ ν) ∧
      (∀ x : ℝ, (R x).diffusePart = 0) ∧ ¬ iIndepFun X P ∧ IsBalancedKernel ν R ∧
      NullSingletonClass ν ∧ (∀ᵐ x ∂ν, 0 < R x {x}) ∧
      (∀ᵐ p ∂(ν.prod ν), R p.1 = R p.2 ∨ R p.1 ⟂ₘ R p.2) ∧
      R 1 ≠ Kernel.id 1 ∧ R 1 = R (-1) ∧ R 1 ⟂ₘ R 2 := by
  intro ν R P X; have hnull : NullSingletonClass ν := nullSingletonClass_gaussianReal one_ne_zero
  have hsymm : ν.map (fun x : ℝ ↦ -x) = ν := by
    simpa [ν] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hMVPS : IsMVPS P X 1 ν R :=
    isMVPS_mvpsTrajLaw one_pos ν (isReplacementKernel_of_isMarkovKernel R)
  have hbal1 : IsBalancedKernel ν R :=
    isBalancedKernel_iff.mpr ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩
  have hexch : Exchangeable P X :=
    hMVPS.exchangeable_of_isBalanced_of_isRegularCondDist hbal1 evenBorelSigma_le
      (isRegularCondDist_symmDiracRCDKernel hsymm)
      (Eventually.of_forall fun x ↦ by
        rw [normalizeKernel_apply, measure_univ, inv_one, one_smul]; rfl)
  have hR_compl : ∀ x : ℝ, R x ({x, -x} : Set ℝ)ᶜ = 0 := fun x ↦ by
    rw [symmDiracKernel_apply x ((toFinite ({x, -x} : Set ℝ)).measurableSet).compl]; simp
  have hsing : ∀ x : ℝ, R x ⟂ₘ ν := fun x ↦ by
    have hν_pair : ν ({x, -x} : Set ℝ) = 0 := by
      have hle := measure_union_le ({x} : Set ℝ) {-x} (μ := ν)
      rw [measure_singleton, measure_singleton, add_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    exact ⟨({x, -x} : Set ℝ)ᶜ, ((toFinite ({x, -x} : Set ℝ)).measurableSet).compl,
      hR_compl x, by simpa using hν_pair⟩
  have hdisc : ∀ x : ℝ, (R x).diffusePart = 0 := fun x ↦
    (diffusePart_eq_zero_iff_exists_countable_compl_eq_zero (R x)).mpr
      ⟨{x, -x}, (toFinite _).countable, hR_compl x⟩
  obtain ⟨hnot_iid, hbal, _⟩ :=
    hMVPS.isBalancedKernel_and_nullSingletonClass_of_mutuallySingular hexch hsing
  obtain ⟨hpos, hprod, _⟩ :=
    hMVPS.ae_singleton_pos_and_eq_or_mutuallySingular_of_mutuallySingular_of_discrete hexch
      hsing hdisc
  have hne_id : R 1 ≠ Kernel.id 1 := fun heq ↦ by
    have hval := congrArg (fun μ : Measure ℝ ↦ μ ({-1} : Set ℝ)) heq
    rw [symmDiracKernel_apply 1 (measurableSet_singleton (-1)), Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (-1))] at hval
    have h1not : (1 : ℝ) ∉ ({-1} : Set ℝ) := by norm_num
    simp [h1not] at hval
  have heq_neg : R 1 = R (-1) := by
    ext B hB; rw [symmDiracKernel_apply 1 hB, symmDiracKernel_apply (-1) hB, neg_neg, add_comm]
  have hms_12 : R 1 ⟂ₘ R 2 := by
    have hm_pair : MeasurableSet ({(1 : ℝ), -1} : Set ℝ) := (toFinite _).measurableSet
    refine ⟨({(1 : ℝ), -1} : Set ℝ)ᶜ, hm_pair.compl, hR_compl 1, ?_⟩
    rw [compl_compl, symmDiracKernel_apply 2 hm_pair]
    have h2 : (2 : ℝ) ∉ ({(1 : ℝ), -1} : Set ℝ) := by simp; norm_num
    have hn2 : (-2 : ℝ) ∉ ({(1 : ℝ), -1} : Set ℝ) := by simp; norm_num
    simp [h2, hn2]
  exact ⟨hMVPS, hexch, hsing, hdisc, hnot_iid, hbal, hnull, hpos, hprod, hne_id, heq_neg, hms_12⟩
end SymmDiracExample
end Papers.arxiv_2305_10083
