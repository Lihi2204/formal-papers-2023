module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_09456.EllipticOperators
public import Papers.arxiv_2311_09456.MartingaleFormulation
public import Papers.arxiv_2311_09456.SemimartingaleIto
public import Papers.arxiv_2311_09456.StieltjesLocalTime

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# $d$-Dimensional Reflected and Unreflected Elliptic Diffusion Itô Formulas

This module derives the $d$-dimensional $C^2$ Itô formulas for reflected and unreflected elliptic
Itô diffusions (`IsReflectedEllipticItoDiffusion` and `IsEllipticItoDiffusion`) from
`SemimartingaleIto` and `StieltjesLocalTime`, corresponding to Section 3 of `arXiv:2311.09456v2`
(`DeepMartDirichlet.tex`, eqs. (3.10)--(3.12)):

1. **Simultaneous `P`-a.e. reflected-diffusion SDE decomposition**:
   `IsReflectedEllipticItoDiffusion.free_eq_ae_simultaneous` and
   `IsReflectedEllipticItoDiffusion.reflected_eq_ae_simultaneous` using Tietze extension of the
   oblique reflection field `γ` from `frontier D`.
2. **Reflected elliptic diffusion Itô formulas**:
   global `ContDiff ℝ 2 u` (`ito_formula_reflected_diffusion`,
   `ito_formula_reflected_diffusion_all_time`) and domain-localized `ContDiffOn ℝ 2 u W` with
   `closure D ⊆ W` (`ito_formula_reflected_diffusion_on`,
   `ito_formula_reflected_diffusion_on_all_time`).
3. **Unreflected elliptic diffusion Itô formulas**:
   `ito_formula_elliptic_diffusion`, `ito_formula_elliptic_diffusion_of_continuous`, and
   `ito_formula_elliptic_diffusion_all_time`.

## Main declarations

* `Papers.arxiv_2311_09456.IsReflectedEllipticItoDiffusion.free_eq_ae_simultaneous`,
  `Papers.arxiv_2311_09456.IsReflectedEllipticItoDiffusion.reflected_eq_ae_simultaneous`.
* `Papers.arxiv_2311_09456.ito_formula_reflected_diffusion`,
  `Papers.arxiv_2311_09456.ito_formula_reflected_diffusion_all_time`,
  `Papers.arxiv_2311_09456.ito_formula_reflected_diffusion_on`,
  `Papers.arxiv_2311_09456.ito_formula_reflected_diffusion_on_all_time`.
* `Papers.arxiv_2311_09456.ito_formula_elliptic_diffusion`,
  `Papers.arxiv_2311_09456.ito_formula_elliptic_diffusion_of_continuous`,
  `Papers.arxiv_2311_09456.ito_formula_elliptic_diffusion_all_time`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 3, eqs. (3.10)--(3.12): reflected semimartingale Itô expansion for $du(\mathbf{X}_t)$
  in terms of the elliptic generator $\mathcal{L}u$, boundary conormal pairing
  $\langle \gamma, \nabla u \rangle\,L(ds)$, and stochastic integral against $dB_j(s)$.

## Formalization Notes

None (the column-index $dB_j(s)$ stochastic integral counterexample for the eq. (3.10)/(3.12)
source typo is formalized in `Papers.arxiv-2311.09456.RobinMartingale`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_09456

open Bornology Filter InnerProductSpace _root_.MeasureTheory Metric ProbabilityTheory Set
  Topology
open scoped ENNReal InnerProductSpace NNReal Topology
open TauCeti TauCeti.Probability

/-! ### Section 1: Simultaneous Reflected SDE Decomposition -/

section SimultaneousReflectedSDE

private lemma continuous_integral_Ioc_min {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : IntegrableOn f (Ioc 0 T) nnvolume) :
    Continuous (fun s : ℝ≥0 ↦ ∫ u in Ioc 0 (min s T), f u ∂nnvolume) := by
  let g : ℝ≥0 → ℝ := (Ioc 0 T).indicator f
  have hg_int : Integrable g nnvolume := (integrable_indicator_iff measurableSet_Ioc).mpr hf
  have h_eq (s : ℝ≥0) :
      ∫ u in Ioc 0 (min s T), f u ∂nnvolume = ∫ u in Ioc 0 s, g u ∂nnvolume := by
    dsimp only [g]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine congrArg (fun φ : ℝ≥0 → ℝ ↦ ∫ u, φ u ∂nnvolume) (funext fun u ↦ ?_)
    by_cases hu : u ∈ Ioc 0 (min s T)
    · rw [indicator_of_mem hu,
        indicator_of_mem (s := Ioc 0 s) ⟨hu.1, hu.2.trans (min_le_left _ _)⟩,
        indicator_of_mem (s := Ioc 0 T) ⟨hu.1, hu.2.trans (min_le_right _ _)⟩]
    · rw [indicator_of_notMem hu]; by_cases hu1 : u ∈ Ioc 0 s
      · rw [indicator_of_mem hu1,
          indicator_of_notMem (s := Ioc 0 T) fun h2 ↦ hu ⟨hu1.1, le_min hu1.2 h2.2⟩]
      · rw [indicator_of_notMem hu1]
  exact (continuous_integral_Ioc_of_forall_integrable fun _ ↦ hg_int.integrableOn).congr
    fun s ↦ (h_eq s).symm

/-- Simultaneous `P`-a.e. coordinate equation on `[0, T]` for the underlying free diffusion `X` of
an `IsReflectedEllipticItoDiffusion` when `γ` is continuous on `frontier D`. -/
theorem IsReflectedEllipticItoDiffusion.free_eq_ae_simultaneous {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ γ X Xref L)
    (hγ : ContinuousOn γ (frontier D)) (i : Fin d) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω i = X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), μ (Xref s.toNNReal ω) i) +
        multiLocalItoIntegral hB (fun k s ω' ↦ σ (Xref s ω') i k) t ω := by
  obtain ⟨γ_ext, hγ_cont, hγ_eq⟩ := continuous_extend_of_continuousOn_frontier hγ
  have hL_cont : ∀ ω, Continuous (fun t ↦ X t ω i) := fun ω ↦ by
    have heq (t : ℝ≥0) : X t ω i = Xref t ω i +
        stieltjesProcessIntegral (fun s ω' ↦ γ_ext (Xref s ω') i) L t ω := by
      have hst := hRef.skorohod.stieltjesProcessIntegral_congr_frontier
        (Y₁ := fun x ↦ γ_ext x i) (Y₂ := fun x ↦ γ x i)
        (fun x hx ↦ congrFun (congrArg _ (hγ_eq hx)) i) t ω
      linarith [hRef.skorohod.reflection_eq t ω i, hst]
    simp_rw [heq]
    have hcX : Continuous (fun t ↦ Xref t ω i) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).comp
        (hRef.skorohod.continuous_Xref ω)
    have hcγ : Continuous (fun s ↦ γ_ext (Xref s ω) i) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).comp
        (hγ_cont.comp (hRef.skorohod.continuous_Xref ω))
    exact hcX.add (continuous_stieltjesProcessIntegral hcγ (hRef.skorohod.continuous_L ω)
      (hRef.skorohod.locallyBoundedVariationOn_L ω))
  have hcL : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ X t ω i) (Icc 0 T) :=
    .of_forall fun ω ↦ (hL_cont ω).continuousOn
  have hcR : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦
      X 0 ω i + (∫ s in (0 : ℝ)..(t : ℝ), μ (Xref s.toNNReal ω) i) +
        multiLocalItoIntegral hB (fun k s ω' ↦ σ (Xref s ω') i k) t ω) (Icc 0 T) := by
    filter_upwards [hRef.ae_integrableOn_drift i T,
      hB.ae_continuous_multiLocalItoIntegral hRef.ae_continuous_B
        (fun k ↦ hRef.locallyBrownianIntegrable_diff i k)] with ω hb hcM
    have hdrift : ContinuousOn
        (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), μ (Xref s.toNNReal ω) i) (Icc 0 T) :=
      (continuous_integral_Ioc_min hb).continuousOn.congr fun t ht ↦ by
        dsimp only
        rw [intervalIntegral_toNNReal_eq_nnvolume (f := fun u ↦ μ (Xref u ω) i) t,
          min_eq_left ht.2]
    exact (continuousOn_const.add hdrift).add hcM.continuousOn
  exact ae_forall_Iic_of_rat_and_T hcL hcR (hRef.free_eq_ae T i) (hRef.free_eq_ae 0 i)
    fun q hq ↦ hRef.free_eq_ae ⟨q, hq.1⟩ i

/-- Simultaneous `P`-a.e. reflected-diffusion SDE decomposition on `[0, T]` across all
coordinates `i : Fin d`. -/
theorem IsReflectedEllipticItoDiffusion.reflected_eq_ae_simultaneous {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ γ X Xref L)
    (hγ : ContinuousOn γ (frontier D)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ∀ i : Fin d,
      Xref t ω i = Xref 0 ω i +
        (∫ s in (0 : ℝ)..(t : ℝ), μ (Xref s.toNNReal ω) i) -
        stieltjesProcessIntegral (fun s ω' ↦ γ (Xref s ω') i) L t ω +
        multiLocalItoIntegral hB (fun k s ω' ↦ σ (Xref s ω') i k) t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦ hRef.free_eq_ae_simultaneous hγ i T] with ω hω t ht i
  rw [hRef.skorohod.reflection_eq t ω i, hω i t ht, hRef.skorohod.Xref_zero_eq ω]
  ring

end SimultaneousReflectedSDE

/-! ### Section 2: $d$-Dimensional Reflected Diffusion Itô Formulas -/

section ReflectedDiffusionIto

private lemma inner_gradient_eq_fderiv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (v x : EuclideanSpace ℝ (Fin d)) : ⟪v, gradient u x⟫_ℝ = fderiv ℝ u x v := by
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

private lemma measurable_indicator_of_isOpen_continuousOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {V : Set E} (hV : IsOpen V)
    {g : E → ℝ} (hg : ContinuousOn g V) : Measurable (V.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : V.indicator g ⁻¹' U = (V ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Vᶜ else ∅) := by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma integrableOn_ito_generator_terms {d : ℕ} {Ω : Type*}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0} {ω : Ω}
    (hXc : Continuous (fun s ↦ X s ω))
    (hσ_meas : ∀ i k : Fin d, Measurable (fun s ↦ σ (X s ω) i k))
    (hμ : ∀ i : Fin d, IntegrableOn (fun s ↦ μ (X s ω) i) (Ioc 0 T) nnvolume)
    (hσ : ∀ i k : Fin d, IntegrableOn (fun s ↦ (σ (X s ω) i k) ^ 2) (Ioc 0 T) nnvolume) :
    (∀ i : Fin d, IntegrableOn
        (fun s ↦ fderiv ℝ u (X s ω) (EuclideanSpace.single i 1) * μ (X s ω) i)
        (Ioc 0 T) nnvolume) ∧
      IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (∑ k : Fin d, σ (X s ω) i k * σ (X s ω) j k) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) (Ioc 0 T) nnvolume := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hcont1 (i : Fin d) :
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ u z (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
      ((hu.fderiv_right (m := 1) le_rfl).continuous)
  have hcont2 (i j : Fin d) :
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fderiv ℝ u) z (e i) (e j)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (e i)).continuous.comp
        ((hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero))
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hcs : ContinuousOn (fun s ↦ fderiv ℝ u (X s ω) (e i)) (Icc 0 T) :=
      ((hcont1 i).comp hXc).continuousOn
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hcs
    refine ((hμ i).norm.const_mul C).mono'
      (((hcs.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self).mul
        (hμ i).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩)
      (abs_nonneg _)
  · refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ?_) (1 / 2 : ℝ)
    have hcs : ContinuousOn (fun s ↦ fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j)) (Icc 0 T) :=
      ((hcont2 i j).comp hXc).continuousOn
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hcs
    have hsum_int : IntegrableOn
        (fun s ↦ ∑ k : Fin d, σ (X s ω) i k * σ (X s ω) j k) (Ioc 0 T) nnvolume := by
      refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
      have hdom : IntegrableOn
          (fun s ↦ (σ (X s ω) i k) ^ 2 + (σ (X s ω) j k) ^ 2) (Ioc 0 T) nnvolume :=
        (hσ i k).add (hσ j k)
      refine hdom.mono' ((hσ_meas i k).mul (hσ_meas j k)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by nlinarith [sq_nonneg (σ (X s ω) i k + σ (X s ω) j k)],
        by nlinarith [sq_nonneg (σ (X s ω) i k - σ (X s ω) j k)]⟩
    refine (hsum_int.norm.const_mul C).mono'
      (hsum_int.aestronglyMeasurable.mul
        ((hcs.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩)
      (abs_nonneg _)

private lemma locallyBrownianIntegrable_finsetSum {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ))
    have h0 : (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = fun _ ω ↦ (0 : Ω → ℝ) ω := rfl
    rw [h0]
    exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := 0)).mpr
      stronglyMeasurable_const
  | insert a s' ha ih =>
    have hsum : (fun t ω ↦ ∑ i ∈ insert a s', H i t ω) =
        fun t ω ↦ H a t ω + ∑ i ∈ s', H i t ω := by
      ext t ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hH a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

private lemma localItoIntegral_finsetSum_indist {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    hW.localItoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ i ∈ s, hW.localItoIntegral (H i) t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun (t : ℝ≥0) (ω : Ω) ↦ ∑ i ∈ (∅ : Finset ι), H i t ω) = 0 := by ext; simp
    have hz' : (fun (t : ℝ≥0) (ω : Ω) ↦ ∑ i ∈ (∅ : Finset ι),
        hW.localItoIntegral (H i) t ω) = 0 := by ext; simp
    rw [hz, hz']
    exact hW.localItoIntegral_zero_indist hcW
  | insert a s' ha ih =>
    have hsum_in : (fun t ω ↦ ∑ i ∈ insert a s', H i t ω) =
        H a + fun t ω ↦ ∑ i ∈ s', H i t ω := by
      ext t ω; exact Finset.sum_insert ha
    have hsum_out : (fun t ω ↦ ∑ i ∈ insert a s', hW.localItoIntegral (H i) t ω) =
        hW.localItoIntegral (H a) + fun t ω ↦ ∑ i ∈ s', hW.localItoIntegral (H i) t ω := by
      ext t ω; exact Finset.sum_insert ha
    have hHs' : ∀ i ∈ s', LocallyBrownianIntegrable ℱ P (H i) :=
      fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    rw [hsum_in, hsum_out]
    refine (hW.localItoIntegral_add_indist hcW (hH a (Finset.mem_insert_self a s'))
      (locallyBrownianIntegrable_finsetSum s' hHs')).trans ?_
    filter_upwards [ih hHs'] with ω hω t
    simp only [Pi.add_apply, hω t]

/-- Linearity of `multiLocalItoIntegral` across a finite outer sum of locally Brownian-integrable
integrand families, up to `P`-indistinguishability. -/
theorem multiLocalItoIntegral_sum_indist {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {H : ι → κ → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i k, LocallyBrownianIntegrable ℱ P (H i k)) :
    (fun t ω ↦ ∑ i : ι, multiLocalItoIntegral hB (fun k s ω' ↦ H i k s ω') t ω) ≡ᵐ[P]
      multiLocalItoIntegral hB (fun k s ω' ↦ ∑ i : ι, H i k s ω') := by
  have hcoord (k : κ) := localItoIntegral_finsetSum_indist
    (hB.coord_isFilteredPreBrownianReal k) (hcB k) Finset.univ fun i _ ↦ hH i k
  filter_upwards [ae_all_iff.mpr hcoord] with ω hk t
  simp only [multiLocalItoIntegral_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (hk k t).symm

private lemma locallyBrownianIntegrable_fderiv_on_adapted {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_sa : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (hXW : ∀ t ω, X t ω ∈ W)
    {σ : ℝ≥0 → Ω → ℝ} (hσ : LocallyBrownianIntegrable ℱ P σ) (i : Fin d) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ u (X s ω) (EuclideanSpace.single i 1) * σ s ω) := by
  let g_fun : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fderiv ℝ u z (EuclideanSpace.single i 1)
  have hcont_W : ContinuousOn g_fun W :=
    ((hu.fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn).clm_apply
      continuousOn_const
  have hm_ind : Measurable (W.indicator g_fun) :=
    measurable_indicator_of_isOpen_continuousOn hW hcont_W
  have hg_sa : StronglyAdapted ℱ (fun s ω ↦ g_fun (X s ω)) := fun s ↦ by
    have heq : (fun ω ↦ g_fun (X s ω)) = fun ω ↦ W.indicator g_fun (X s ω) :=
      funext fun ω ↦ (Set.indicator_of_mem (hXW s ω) g_fun).symm
    let _ : MeasurableSpace Ω := ℱ s
    change StronglyMeasurable (fun ω ↦ g_fun (X s ω))
    rw [heq]
    exact (hm_ind.comp (hX_sa s).measurable).stronglyMeasurable
  have hg_cont : ∀ ω, Continuous (fun s ↦ g_fun (X s ω)) := fun ω ↦
    hcont_W.comp_continuous (hX_cont ω) fun s ↦ hXW s ω
  exact hσ.mul_continuous_adapted hg_sa hg_cont

/-- **Reflected elliptic diffusion Itô formula** on `[0, T]` for global `ContDiff ℝ 2 u`:
for `P`-a.e. `ω`, simultaneously for all `t ≤ T`,
$u(X^{\mathrm{ref}}_t) - u(X^{\mathrm{ref}}_0) =
\int_0^t \mathcal{L}u(X^{\mathrm{ref}}_s)\,ds -
\int_{(0, t]} \langle \gamma(X^{\mathrm{ref}}_s), \nabla u(X^{\mathrm{ref}}_s)\rangle\,L(ds) +
\sum_{j=0}^{d-1}\int_0^t \sum_{i=0}^{d-1} \partial_i u(X^{\mathrm{ref}}_s)
\sigma_{ij}(X^{\mathrm{ref}}_s)\,dB_j(s)$. -/
theorem ito_formula_reflected_diffusion {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ γ X Xref L)
    (hγ : ContinuousOn γ (frontier D))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      u (Xref t ω) - u (Xref 0 ω) =
        (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω)) -
        stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) L t ω +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) t ω := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  obtain ⟨γ_ext, hγ_cont, hγ_eq⟩ := continuous_extend_of_continuousOn_frontier hγ
  let drift : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω ↦ ∫ r in Ioc 0 s, μ (Xref r ω) i ∂nnvolume
  let lt_γ : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω ↦
    stieltjesProcessIntegral (fun r ω' ↦ γ_ext (Xref r ω') i) L s ω
  let A : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω ↦ drift i s ω - lt_γ i s ω
  have hdrift_all : ∀ i : Fin d, ∀ᵐ ω ∂P,
      ∀ S : ℝ≥0, IntegrableOn (fun s ↦ μ (Xref s ω) i) (Ioc 0 S) nnvolume := fun i ↦ by
    filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hRef.ae_integrableOn_drift i N] with ω hN S
    obtain ⟨N, hSN⟩ := exists_nat_ge (S : ℝ)
    exact (hN N).mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mp hSN))
  have hA_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun s ↦ A i s ω) := fun i ↦ by
    filter_upwards [hdrift_all i] with ω hω
    have hc_dr : Continuous (fun s ↦ drift i s ω) := continuous_integral_Ioc_of_forall_integrable hω
    have hc_γ : Continuous (fun s ↦ γ_ext (Xref s ω) i) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).comp
        (hγ_cont.comp (hRef.skorohod.continuous_Xref ω))
    have hc_lt : Continuous (fun s ↦ lt_γ i s ω) :=
      continuous_stieltjesProcessIntegral hc_γ (hRef.skorohod.continuous_L ω)
        (hRef.skorohod.locallyBoundedVariationOn_L ω)
    exact hc_dr.sub hc_lt
  have hA_bv : ∀ i : Fin d, ∀ᵐ ω ∂P, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 T) := fun i ↦ by
    filter_upwards [hdrift_all i] with ω hω
    have hbv_dr : BoundedVariationOn (fun s ↦ drift i s ω) (Icc 0 T) :=
      (continuousOn_and_boundedVariationOn_integral_Ioc (hω T)).2.congr fun s hs ↦ by
        dsimp only [drift]; rw [min_eq_left hs.2]
    have hc_γ : ContinuousOn (fun s ↦ γ_ext (Xref s ω) i) (Icc 0 T) :=
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).comp
        (hγ_cont.comp (hRef.skorohod.continuous_Xref ω))).continuousOn
    have hbv_lt : BoundedVariationOn (fun s ↦ lt_γ i s ω) (Icc 0 T) :=
      boundedVariationOn_stieltjesProcessIntegral hc_γ
        (hRef.skorohod.continuous_L ω).continuousOn
        (by simpa only [Set.univ_inter] using
          hRef.skorohod.locallyBoundedVariationOn_L ω 0 T (mem_univ _) (mem_univ _))
    exact hbv_dr.sub hbv_lt
  have hXref_eq : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i : Fin d,
      Xref s ω i = Xref 0 ω i + A i s ω +
        multiLocalItoIntegral hB (fun k r ω' ↦ σ (Xref r ω') i k) s ω := by
    filter_upwards [hRef.reflected_eq_ae_simultaneous hγ T] with ω hω s hs i
    have heq_lt : stieltjesProcessIntegral (fun r ω' ↦ γ (Xref r ω') i) L s ω = lt_γ i s ω :=
      hRef.skorohod.stieltjesProcessIntegral_congr_frontier
        (Y₁ := fun x ↦ γ x i) (Y₂ := fun x ↦ γ_ext x i)
        (fun x hx ↦ congrFun (congrArg _ (hγ_eq hx).symm) i) s ω
    have heq_dr : (∫ r in (0 : ℝ)..(s : ℝ), μ (Xref r.toNNReal ω) i) = drift i s ω :=
      intervalIntegral_toNNReal_eq_nnvolume (f := fun r ↦ μ (Xref r ω) i) s
    rw [hω s hs i, heq_lt, heq_dr]
    dsimp only [A]; ring
  have hito := ito_formula_semimartingale hB hRef.ae_continuous_B hu
    (fun s ↦ (hRef.skorohod.stronglyAdapted_Xref s).measurable)
    (.of_forall hRef.skorohod.continuous_Xref) hA_cont hA_bv
    (fun i k ↦ hRef.locallyBrownianIntegrable_diff i k) hXref_eq
  have hG_cont (i : Fin d) :
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ u z (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
      ((hu.fderiv_right (m := 1) le_rfl).continuous)
  have hpred_loc (i k : Fin d) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i k) :=
    locallyBrownianIntegrable_fderiv_on_adapted isOpen_univ hu.contDiffOn
      hRef.skorohod.stronglyAdapted_Xref hRef.skorohod.continuous_Xref (fun _ _ ↦ trivial)
      (hRef.locallyBrownianIntegrable_diff i k) i
  have hpred_congr (i k : Fin d) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ fderiv ℝ u (predictableLeftSample Xref s ω') (e i) * σ (Xref s ω') i k) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i k) := by
    have hLBI1 : LocallyBrownianIntegrable ℱ P
        (fun s ω' ↦ fderiv ℝ u (predictableLeftSample Xref s ω') (e i) * σ (Xref s ω') i k) :=
      (hRef.locallyBrownianIntegrable_diff i k).mul_continuous_predictable
        (by
          let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact (hG_cont i).stronglyMeasurable.comp_measurable
            (isStronglyPredictable_predictableLeftSample
              hRef.skorohod.stronglyAdapted_Xref).measurable)
        (.of_forall fun ω ↦ ((hG_cont i).comp (hRef.skorohod.continuous_Xref ω)).congr fun s ↦ by
          dsimp only [Function.comp_apply]
          rw [predictableLeftSample_eq_of_continuous (hRef.skorohod.continuous_Xref ω) s])
    exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist
      (hRef.ae_continuous_B k) hLBI1 (hpred_loc i k).isStronglyPredictable
      fun _ ↦ .of_forall fun ω ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
        rw [predictableLeftSample_eq_of_continuous (hRef.skorohod.continuous_Xref ω) s]
  have hsum_indist := multiLocalItoIntegral_sum_indist hB hRef.ae_continuous_B hpred_loc
  filter_upwards [hito, ae_all_iff.mpr hdrift_all,
    ae_all_iff.mpr fun p : Fin d × Fin d ↦
      (hRef.locallyBrownianIntegrable_diff p.1 p.2).ae_integrableOn_sq,
    ae_all_iff.mpr fun p : Fin d × Fin d ↦ hpred_congr p.1 p.2,
    hsum_indist] with ω hito_ω hdr_ω hsq_ω hpc_ω hsum_ω t ht
  rw [hito_ω t ht]
  have hσ_meas (i k : Fin d) : Measurable (fun s ↦ σ (Xref s ω) i k) :=
    ((hRef.locallyBrownianIntegrable_diff i k).isStronglyPredictable.mono
      ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk (measurable_const (a := ω)))
  obtain ⟨hgen_dr, hgen_hess⟩ := integrableOn_ito_generator_terms hu
    (hRef.skorohod.continuous_Xref ω) hσ_meas (fun i ↦ hdr_ω i T) (fun i k ↦ hsq_ω (i, k) T)
  have hdr_sub (i : Fin d) :
      stieltjesProcessIntegral (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i)) (A i) t ω =
        (∫ s in Ioc 0 t, fderiv ℝ u (Xref s ω) (e i) * μ (Xref s ω) i ∂nnvolume) -
        stieltjesProcessIntegral (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i) *
          γ_ext (Xref s ω') i) L t ω := by
    have hc_dr : ContinuousOn (fun s ↦ drift i s ω) (Icc 0 t) :=
      (continuous_integral_Ioc_of_forall_integrable (hdr_ω i)).continuousOn
    have hbv_dr : BoundedVariationOn (fun s ↦ drift i s ω) (Icc 0 t) :=
      (continuousOn_and_boundedVariationOn_integral_Ioc (hdr_ω i t)).2.congr fun s hs ↦ by
        dsimp only [drift]; rw [min_eq_left hs.2]
    have hc_γ : ContinuousOn (fun s ↦ γ_ext (Xref s ω) i) (Icc 0 t) :=
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).comp
        (hγ_cont.comp (hRef.skorohod.continuous_Xref ω))).continuousOn
    have hbv_L : BoundedVariationOn (fun s ↦ L s ω) (Icc 0 t) := by
      simpa only [Set.univ_inter] using
        hRef.skorohod.locallyBoundedVariationOn_L ω 0 t (mem_univ _) (mem_univ _)
    have hc_lt : ContinuousOn (fun s ↦ lt_γ i s ω) (Icc 0 t) :=
      continuousOn_stieltjesProcessIntegral hc_γ
        (hRef.skorohod.continuous_L ω).continuousOn hbv_L
    have hbv_lt : BoundedVariationOn (fun s ↦ lt_γ i s ω) (Icc 0 t) :=
      boundedVariationOn_stieltjesProcessIntegral hc_γ
        (hRef.skorohod.continuous_L ω).continuousOn hbv_L
    have hc_G : ContinuousOn (fun s ↦ fderiv ℝ u (Xref s ω) (e i)) (Icc 0 t) :=
      ((hG_cont i).comp (hRef.skorohod.continuous_Xref ω)).continuousOn
    have hA_eq_sub : A i = drift i - lt_γ i := rfl
    have h1 := stieltjesProcessIntegral_sub_right
      (Y := fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i)) (A₁ := drift i) (A₂ := lt_γ i)
      hc_G hc_dr hbv_dr hc_lt hbv_lt
    have h2 : stieltjesProcessIntegral (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i))
        (drift i) t ω =
        ∫ s in Ioc 0 t, fderiv ℝ u (Xref s ω) (e i) * μ (Xref s ω) i ∂nnvolume :=
      stieltjesProcessIntegral_eq_integral_mul
        (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i)) (A := drift i)
        (b := fun s ω' ↦ μ (Xref s ω') i) (hdr_ω i t) (fun _ _ ↦ rfl)
    have h3 : stieltjesProcessIntegral (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i))
        (lt_γ i) t ω =
        stieltjesProcessIntegral (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i) *
          γ_ext (Xref s ω') i) L t ω :=
      stieltjesProcessIntegral_assoc (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i))
        (fun s ω' ↦ γ_ext (Xref s ω') i) L hc_γ
        (hRef.skorohod.continuous_L ω).continuousOn hbv_L
    rw [hA_eq_sub, h1, h2, h3]
  have hsum_A :
      (∑ i : Fin d, stieltjesProcessIntegral
          (fun s ω' ↦ fderiv ℝ u (Xref s ω') (e i)) (A i) t ω) =
        (∫ s in Ioc 0 t, ⟪μ (Xref s ω), gradient u (Xref s ω)⟫_ℝ ∂nnvolume) -
        stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) L t ω := by
    simp_rw [hdr_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [← integral_finsetSum Finset.univ fun i _ ↦
        (hgen_dr i).mono_set (Ioc_subset_Ioc_right ht)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, ← inner_gradient_eq_fderiv (v := e i),
        real_inner_comm, EuclideanSpace.inner_single_right]; simp [mul_comm]
    · have hc_G (i : Fin d) (_ : i ∈ Finset.univ) : ContinuousOn
          (fun s ↦ fderiv ℝ u (Xref s ω) (e i) * γ_ext (Xref s ω) i) (Icc 0 t) :=
        (((hG_cont i).comp (hRef.skorohod.continuous_Xref ω)).mul
          (((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).comp
            (hγ_cont.comp (hRef.skorohod.continuous_Xref ω)))).continuousOn
      have hbv_L : BoundedVariationOn (fun s ↦ L s ω) (Icc 0 t) := by
        simpa only [Set.univ_inter] using
          hRef.skorohod.locallyBoundedVariationOn_L ω 0 t (mem_univ _) (mem_univ _)
      rw [← stieltjesProcessIntegral_sum_left Finset.univ
        (fun i s ω' ↦ fderiv ℝ u (Xref s ω') (e i) * γ_ext (Xref s ω') i)
        hc_G (hRef.skorohod.continuous_L ω).continuousOn hbv_L]
      refine (stieltjesProcessIntegral_congr_on_Icc
        (Y₁ := fun s ω' ↦ ∑ i : Fin d, fderiv ℝ u (Xref s ω') (e i) * γ_ext (Xref s ω') i)
        (Y₂ := fun s ω' ↦ ⟪γ_ext (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) (A₁ := L) (A₂ := L)
        (fun s _ ↦ ?_) (fun _ _ ↦ rfl)).trans
        (hRef.skorohod.stieltjesProcessIntegral_congr_frontier
          (Y₁ := fun x ↦ ⟪γ_ext x, gradient u x⟫_ℝ) (Y₂ := fun x ↦ ⟪γ x, gradient u x⟫_ℝ)
          (fun x hx ↦ ?_) t ω)
      · dsimp only
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, ← inner_gradient_eq_fderiv (v := e i),
          real_inner_comm, EuclideanSpace.inner_single_right]; simp [mul_comm]
      · simp only [hγ_eq hx]
  have hsum_B :
      (∑ i : Fin d, multiLocalItoIntegral hB
          (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample Xref s ω') (e i) *
            σ (Xref s ω') i k) t ω) =
        multiLocalItoIntegral hB (fun j s ω' ↦ ∑ i : Fin d,
          fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i j) t ω := by
    have h1 : (∑ i : Fin d, multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample Xref s ω') (e i) *
          σ (Xref s ω') i k) t ω) =
        ∑ i : Fin d, multiLocalItoIntegral hB
          (fun k s ω' ↦ fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i k) t ω := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hpc_ω (i, k) t
    exact h1.trans (hsum_ω t)
  have hgen_eq :
      (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω)) =
        (∫ s in Ioc 0 t, ⟪μ (Xref s ω), gradient u (Xref s ω)⟫_ℝ ∂nnvolume) +
        (1 / 2 : ℝ) * ∫ s in Ioc 0 t, (∑ i : Fin d, ∑ j : Fin d,
          (∑ k : Fin d, σ (Xref s ω) i k * σ (Xref s ω) j k) *
            fderiv ℝ (fderiv ℝ u) (Xref s ω) (e i) (e j)) ∂nnvolume := by
    rw [intervalIntegral_toNNReal_eq_nnvolume
      (f := fun s ↦ ellipticGenerator μ σ u (Xref s ω)) t, ← integral_const_mul]
    have hdrift_int : IntegrableOn
        (fun s ↦ ⟪μ (Xref s ω), gradient u (Xref s ω)⟫_ℝ) (Ioc 0 t) nnvolume := by
      have heq : (fun s ↦ ⟪μ (Xref s ω), gradient u (Xref s ω)⟫_ℝ) =
          fun s ↦ ∑ i : Fin d, fderiv ℝ u (Xref s ω) (e i) * μ (Xref s ω) i := by
        ext s; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, ← inner_gradient_eq_fderiv (v := e i),
          real_inner_comm, EuclideanSpace.inner_single_right]; simp [mul_comm]
      rw [heq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        (hgen_dr i).mono_set (Ioc_subset_Ioc_right ht)
    rw [← integral_add hdrift_int (hgen_hess.mono_set (Ioc_subset_Ioc_right ht))]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply, diffusionMatrix_apply]
  rw [hsum_A, hsum_B, hgen_eq]
  ring

/-- Global all-time reflected elliptic diffusion Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`) for
global `ContDiff ℝ 2 u`. -/
theorem ito_formula_reflected_diffusion_all_time {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ γ X Xref L)
    (hγ : ContinuousOn γ (frontier D))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      u (Xref t ω) - u (Xref 0 ω) =
        (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω)) -
        stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) L t ω +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) t ω := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    ito_formula_reflected_diffusion hRef hγ hu (N : ℝ≥0)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

private lemma exists_openExhaustion_cover_compact {E : Type*} [NormedAddCommGroup E]
    {U : Set E} (hU : IsOpen U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ n : ℕ, K ⊆ openExhaustion U n := by
  have hcov : K ⊆ ⋃ n : ℕ, openExhaustion U n := fun x hx ↦
    mem_iUnion.mpr (mem_openExhaustion_eventually hU (hKU hx))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (openExhaustion U) (isOpen_openExhaustion U) hcov
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, hs.trans ?_⟩; simp
  · refine ⟨s.max' hne, hs.trans (iUnion₂_subset fun i hi ↦ ?_)⟩
    exact monotone_openExhaustion U (Finset.le_max' s i hi)

private lemma ito_formula_reflected_diffusion_on_fixed_time {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ γ X Xref L)
    (hγ : ContinuousOn γ (frontier D))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W) (t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      u (Xref t ω) - u (Xref 0 ω) =
        (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω)) -
        stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) L t ω +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) t ω := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hexh (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hW
    (isCompact_closure_openExhaustion W n) (closure_openExhaustion_subset hW n) hu
  choose Wn un hWn_open hWn_sub _ hun_cd hun_eq using hexh
  let Hu : Fin d → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
    ∑ i : Fin d, fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i j
  let Hn (n : ℕ) : Fin d → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
    ∑ i : Fin d, fderiv ℝ (un n) (Xref s ω') (e i) * σ (Xref s ω') i j
  have hHu_lbi (j : Fin d) : LocallyBrownianIntegrable ℱ P (Hu j) :=
    locallyBrownianIntegrable_finsetSum Finset.univ fun i _ ↦
      locallyBrownianIntegrable_fderiv_on_adapted hW hu hRef.skorohod.stronglyAdapted_Xref
        hRef.skorohod.continuous_Xref (fun s ω' ↦ hDW (hRef.skorohod.mem_closure s ω'))
        (hRef.locallyBrownianIntegrable_diff i j) i
  have hHn_lbi (n : ℕ) (j : Fin d) : LocallyBrownianIntegrable ℱ P (Hn n j) :=
    locallyBrownianIntegrable_finsetSum Finset.univ fun i _ ↦
      locallyBrownianIntegrable_fderiv_on_adapted isOpen_univ (hun_cd n).contDiffOn
        hRef.skorohod.stronglyAdapted_Xref hRef.skorohod.continuous_Xref (fun _ _ ↦ trivial)
        (hRef.locallyBrownianIntegrable_diff i j) i
  have hloc_diff (n : ℕ) (j : Fin d) :
      ∀ᵐ ω ∂P, (∀ s ∈ Ioc 0 t, Hn n j s ω - Hu j s ω = 0) →
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (Hn n j) t ω =
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (Hu j) t ω := by
    have hsub := ((hB.coord_isFilteredPreBrownianReal j).localItoIntegral_sub_indist
      (hRef.ae_continuous_B j) (hHn_lbi n j) (hHu_lbi j)).ae_eq_eval t
    have hzero := (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_eq_zero_on_event_ae
      (hRef.ae_continuous_B j) ((hHn_lbi n j).sub (hHu_lbi j)) t
    filter_upwards [hsub, hzero] with ω hs hz hvan
    have hzω := hz hvan
    dsimp only [Pi.sub_apply] at hs
    linarith
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ ito_formula_reflected_diffusion hRef hγ (hun_cd n) t,
    ae_all_iff.mpr fun n : ℕ ↦ ae_all_iff.mpr fun j : Fin d ↦ hloc_diff n j]
    with ω hito_ω hloc_ω
  have hK : IsCompact ((fun s ↦ Xref s ω) '' Icc 0 t) :=
    isCompact_Icc.image (hRef.skorohod.continuous_Xref ω)
  have hKU : ((fun s ↦ Xref s ω) '' Icc 0 t) ⊆ W := by
    rintro _ ⟨s, _, rfl⟩; exact hDW (hRef.skorohod.mem_closure s ω)
  obtain ⟨n, hn⟩ := exists_openExhaustion_cover_compact hW hK hKU
  have hmem_Wn (s : ℝ≥0) (hs : s ∈ Icc 0 t) : Xref s ω ∈ Wn n :=
    hWn_sub n (subset_closure (hn ⟨s, hs, rfl⟩))
  have hun_ev (s : ℝ≥0) (hs : s ∈ Icc 0 t) : un n =ᶠ[𝓝 (Xref s ω)] u :=
    eventually_of_mem ((hWn_open n).mem_nhds (hmem_Wn s hs)) (hun_eq n)
  have hfd1 (s : ℝ≥0) (hs : s ∈ Icc 0 t) : fderiv ℝ (un n) (Xref s ω) = fderiv ℝ u (Xref s ω) :=
    (hun_ev s hs).fderiv_eq
  have hgrad (s : ℝ≥0) (hs : s ∈ Icc 0 t) : gradient (un n) (Xref s ω) = gradient u (Xref s ω) := by
    simp only [gradient, hfd1 s hs]
  have hfd2 (s : ℝ≥0) (hs : s ∈ Icc 0 t) :
      fderiv ℝ (fderiv ℝ (un n)) (Xref s ω) = fderiv ℝ (fderiv ℝ u) (Xref s ω) := by
    have hev' : fderiv ℝ (un n) =ᶠ[𝓝 (Xref s ω)] fderiv ℝ u :=
      eventually_of_mem ((hWn_open n).mem_nhds (hmem_Wn s hs)) fun y hy ↦
        (show un n =ᶠ[𝓝 y] u from
          eventually_of_mem ((hWn_open n).mem_nhds hy) (hun_eq n)).fderiv_eq
    exact hev'.fderiv_eq
  have hgen (s : ℝ≥0) (hs : s ∈ Icc 0 t) :
      ellipticGenerator μ σ (un n) (Xref s ω) = ellipticGenerator μ σ u (Xref s ω) := by
    simp only [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply, hgrad s hs, hfd2 s hs]
  have h0_eq : un n (Xref 0 ω) = u (Xref 0 ω) := hun_eq n _ (hmem_Wn 0 ⟨le_rfl, zero_le⟩)
  have ht_eq : un n (Xref t ω) = u (Xref t ω) := hun_eq n _ (hmem_Wn t ⟨zero_le, le_rfl⟩)
  have hint_eq : (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ (un n) (Xref s.toNNReal ω)) =
      ∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      exact hgen s.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  have hlt_eq :
      stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient (un n) (Xref s ω')⟫_ℝ) L t ω =
        stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) L t ω :=
    stieltjesProcessIntegral_congr_on_Icc
      (fun s hs ↦ by dsimp only; rw [hgrad s hs]) (fun _ _ ↦ rfl)
  have hstoch_eq : multiLocalItoIntegral hB (Hn n) t ω = multiLocalItoIntegral hB Hu t ω := by
    simp only [multiLocalItoIntegral_apply]
    refine Finset.sum_congr rfl fun j _ ↦ hloc_ω n j fun s hs ↦ ?_
    dsimp only [Hn, Hu]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfd1 s ⟨hs.1.le, hs.2⟩]
  have heq_n := hito_ω n t le_rfl
  rw [h0_eq, ht_eq, hint_eq, hlt_eq, hstoch_eq] at heq_n
  exact heq_n

/-- **Domain-localized reflected elliptic diffusion Itô formula** on `[0, T]` for `ContDiffOn ℝ 2 u`
on an open neighborhood `W ⊇ closure D`. -/
theorem ito_formula_reflected_diffusion_on {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ γ X Xref L)
    (hγ : ContinuousOn γ (frontier D))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      u (Xref t ω) - u (Xref 0 ω) =
        (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω)) -
        stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) L t ω +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) t ω := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  obtain ⟨γ_ext, hγ_cont, hγ_eq⟩ := continuous_extend_of_continuousOn_frontier hγ
  let Hu : Fin d → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
    ∑ i : Fin d, fderiv ℝ u (Xref s ω') (e i) * σ (Xref s ω') i j
  have hHu_lbi (j : Fin d) : LocallyBrownianIntegrable ℱ P (Hu j) :=
    locallyBrownianIntegrable_finsetSum Finset.univ fun i _ ↦
      locallyBrownianIntegrable_fderiv_on_adapted hW hu hRef.skorohod.stronglyAdapted_Xref
        hRef.skorohod.continuous_Xref (fun s ω' ↦ hDW (hRef.skorohod.mem_closure s ω'))
        (hRef.locallyBrownianIntegrable_diff i j) i
  have hexh (n : ℕ) := exists_contDiff_two_eq_on_open_nhds_of_isCompact hW
    (isCompact_closure_openExhaustion W n) (closure_openExhaustion_subset hW n) hu
  choose Wn un hWn_open hWn_sub _ hun_cd hun_eq using hexh
  have hcL : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u (Xref t ω) - u (Xref 0 ω)) (Icc 0 T) :=
    .of_forall fun ω ↦ ((hu.continuousOn.comp_continuous (hRef.skorohod.continuous_Xref ω)
      fun s ↦ hDW (hRef.skorohod.mem_closure s ω)).sub continuous_const).continuousOn
  have hcR : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦
      (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω)) -
      stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) L t ω +
      multiLocalItoIntegral hB Hu t ω) (Icc 0 T) := by
    filter_upwards [hB.ae_continuous_multiLocalItoIntegral hRef.ae_continuous_B hHu_lbi,
      ae_all_iff.mpr fun i : Fin d ↦ hRef.ae_integrableOn_drift i T,
      ae_all_iff.mpr fun p : Fin d × Fin d ↦
        (hRef.locallyBrownianIntegrable_diff p.1 p.2).ae_integrableOn_sq]
      with ω hcM hμ_ω hsq_ω
    have hK : IsCompact ((fun s ↦ Xref s ω) '' Icc 0 T) :=
      isCompact_Icc.image (hRef.skorohod.continuous_Xref ω)
    have hKU : ((fun s ↦ Xref s ω) '' Icc 0 T) ⊆ W := by
      rintro _ ⟨s, _, rfl⟩; exact hDW (hRef.skorohod.mem_closure s ω)
    obtain ⟨n, hn⟩ := exists_openExhaustion_cover_compact hW hK hKU
    have hmem_Wn (s : ℝ≥0) (hs : s ∈ Icc 0 T) : Xref s ω ∈ Wn n :=
      hWn_sub n (subset_closure (hn ⟨s, hs, rfl⟩))
    have hσ_meas (i k : Fin d) : Measurable (fun s ↦ σ (Xref s ω) i k) :=
      ((hRef.locallyBrownianIntegrable_diff i k).isStronglyPredictable.mono
        ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk (measurable_const (a := ω)))
    obtain ⟨hgen_dr, hgen_hess⟩ := integrableOn_ito_generator_terms (hun_cd n)
      (hRef.skorohod.continuous_Xref ω) hσ_meas hμ_ω (fun i k ↦ hsq_ω (i, k) T)
    have hgen_int_n :
        IntegrableOn (fun s ↦ ellipticGenerator μ σ (un n) (Xref s ω)) (Ioc 0 T) nnvolume := by
      have hdrift_int : IntegrableOn
          (fun s ↦ ⟪μ (Xref s ω), gradient (un n) (Xref s ω)⟫_ℝ) (Ioc 0 T) nnvolume := by
        have heq : (fun s ↦ ⟪μ (Xref s ω), gradient (un n) (Xref s ω)⟫_ℝ) =
            fun s ↦ ∑ i : Fin d, fderiv ℝ (un n) (Xref s ω) (e i) * μ (Xref s ω) i := by
          ext s; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, conj_trivial, ← inner_gradient_eq_fderiv (v := e i),
            real_inner_comm, EuclideanSpace.inner_single_right]; simp [mul_comm]
        rw [heq]; exact integrable_finsetSum Finset.univ fun i _ ↦ hgen_dr i
      refine (hdrift_int.add hgen_hess).congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
      simp only [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply,
        diffusionMatrix_apply, Pi.add_apply]
    have hgen_eq_T : ∀ s ∈ Ioc 0 T,
        ellipticGenerator μ σ (un n) (Xref s ω) =
          ellipticGenerator μ σ u (Xref s ω) := fun s hs ↦ by
      have hev : un n =ᶠ[𝓝 (Xref s ω)] u :=
        eventually_of_mem ((hWn_open n).mem_nhds (hmem_Wn s (Ioc_subset_Icc_self hs))) (hun_eq n)
      have hfd1 : fderiv ℝ (un n) (Xref s ω) = fderiv ℝ u (Xref s ω) := hev.fderiv_eq
      have hgrad : gradient (un n) (Xref s ω) = gradient u (Xref s ω) := by
        simp only [gradient, hfd1]
      have hfd2 : fderiv ℝ (fderiv ℝ (un n)) (Xref s ω) = fderiv ℝ (fderiv ℝ u) (Xref s ω) := by
        have hev' : fderiv ℝ (un n) =ᶠ[𝓝 (Xref s ω)] fderiv ℝ u :=
          eventually_of_mem ((hWn_open n).mem_nhds (hmem_Wn s (Ioc_subset_Icc_self hs)))
            fun y hy ↦ (show un n =ᶠ[𝓝 y] u from
              eventually_of_mem ((hWn_open n).mem_nhds hy) (hun_eq n)).fderiv_eq
        exact hev'.fderiv_eq
      simp only [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply, hgrad, hfd2]
    have hgen_int_u :
        IntegrableOn (fun s ↦ ellipticGenerator μ σ u (Xref s ω)) (Ioc 0 T) nnvolume :=
      hgen_int_n.congr_fun hgen_eq_T measurableSet_Ioc
    have hc1 : ContinuousOn
        (fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω))
        (Icc 0 T) := by
      refine (continuousOn_and_boundedVariationOn_integral_Ioc hgen_int_u).1.congr fun t ht ↦ ?_
      dsimp only
      rw [intervalIntegral_toNNReal_eq_nnvolume (f := fun s ↦ ellipticGenerator μ σ u (Xref s ω)) t,
        min_eq_left ht.2]
    have hgrad_W : ContinuousOn (gradient u) W :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
        (hu.fderiv_of_isOpen hW (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
    have hc_y : Continuous (fun s ↦ ⟪γ_ext (Xref s ω), gradient u (Xref s ω)⟫_ℝ) :=
      (hγ_cont.comp (hRef.skorohod.continuous_Xref ω)).inner
        (hgrad_W.comp_continuous (hRef.skorohod.continuous_Xref ω)
          fun s ↦ hDW (hRef.skorohod.mem_closure s ω))
    have hc2 : ContinuousOn (fun t : ℝ≥0 ↦
        stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) L t ω)
        (Icc 0 T) := by
      refine (continuous_stieltjesProcessIntegral
        (Y := fun s ω' ↦ ⟪γ_ext (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) (A := L)
        hc_y (hRef.skorohod.continuous_L ω)
        (hRef.skorohod.locallyBoundedVariationOn_L ω)).continuousOn.congr fun t _ ↦ ?_
      exact (hRef.skorohod.stieltjesProcessIntegral_congr_frontier
        (Y₁ := fun x ↦ ⟪γ_ext x, gradient u x⟫_ℝ) (Y₂ := fun x ↦ ⟪γ x, gradient u x⟫_ℝ)
        (fun x hx ↦ congrArg (⟪·, gradient u x⟫_ℝ) (hγ_eq hx)) t ω).symm
    exact (hc1.sub hc2).add hcM.continuousOn
  exact ae_forall_Iic_of_rat_and_T hcL hcR
    (ito_formula_reflected_diffusion_on_fixed_time hRef hγ hW hDW hu T)
    (ito_formula_reflected_diffusion_on_fixed_time hRef hγ hW hDW hu 0)
    fun q hq ↦ ito_formula_reflected_diffusion_on_fixed_time hRef hγ hW hDW hu ⟨q, hq.1⟩

/-- All-time domain-localized reflected elliptic diffusion Itô formula for `ContDiffOn ℝ 2 u W`
on an open neighborhood `W ⊇ closure D`. -/
theorem ito_formula_reflected_diffusion_on_all_time {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {D : Set (EuclideanSpace ℝ (Fin d))}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {γ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X Xref : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ≥0 → Ω → ℝ}
    (hRef : IsReflectedEllipticItoDiffusion hB D μ σ γ X Xref L)
    (hγ : ContinuousOn γ (frontier D))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hDW : closure D ⊆ W)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u W) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      u (Xref t ω) - u (Xref 0 ω) =
        (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (Xref s.toNNReal ω)) -
        stieltjesProcessIntegral (fun s ω' ↦ ⟪γ (Xref s ω'), gradient u (Xref s ω')⟫_ℝ) L t ω +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (Xref s ω') (EuclideanSpace.single i 1) * σ (Xref s ω') i j) t ω := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    ito_formula_reflected_diffusion_on hRef hγ hW hDW hu (N : ℝ≥0)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

end ReflectedDiffusionIto

/-! ### Section 3: Unreflected Elliptic Diffusion Itô Formulas -/

section UnreflectedEllipticIto

/-- **Unreflected elliptic diffusion Itô formula** on `[0, T]` for `IsEllipticItoDiffusion` and
global `ContDiff ℝ 2 u`. -/
theorem ito_formula_elliptic_diffusion {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      u (X t ω) - u (X 0 ω) =
        (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (X s.toNNReal ω)) +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (predictableLeftSample X s ω') (EuclideanSpace.single i 1) *
              σ (X s ω') i j) t ω := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  let drift : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω ↦ ∫ r in Ioc 0 s, μ (X r ω) i ∂nnvolume
  have hdrift_all : ∀ i : Fin d, ∀ᵐ ω ∂P,
      ∀ S : ℝ≥0, IntegrableOn (fun s ↦ μ (X s ω) i) (Ioc 0 S) nnvolume := fun i ↦ by
    filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hX.ae_integrableOn_drift i N] with ω hN S
    obtain ⟨N, hSN⟩ := exists_nat_ge (S : ℝ)
    exact (hN N).mono_set (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mp hSN))
  have hA_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun s ↦ drift i s ω) := fun i ↦
    (hdrift_all i).mono fun _ hω ↦ continuous_integral_Ioc_of_forall_integrable hω
  have hA_bv : ∀ i : Fin d, ∀ᵐ ω ∂P, BoundedVariationOn (fun s ↦ drift i s ω) (Icc 0 T) :=
    fun i ↦ (hdrift_all i).mono fun _ hω ↦
      (continuousOn_and_boundedVariationOn_integral_Ioc (hω T)).2.congr fun s hs ↦ by
        dsimp only [drift]; rw [min_eq_left hs.2]
  have hX_sim : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i : Fin d,
      X s ω i = X 0 ω i + drift i s ω +
        multiLocalItoIntegral hB (fun k r ω' ↦ σ (X r ω') i k) s ω := by
    filter_upwards [ae_all_iff.mpr fun i : Fin d ↦ hX.eq_ae_simultaneous i T] with ω hω s hs i
    rw [hω i s hs, intervalIntegral_toNNReal_eq_nnvolume (f := fun r ↦ μ (X r ω) i) s]
  have hito := ito_formula_semimartingale hB hX.ae_continuous_B hu
    (fun s ↦ (hX.stronglyAdapted_X s).measurable) hX.ae_continuous_X hA_cont hA_bv
    (fun i k ↦ hX.locallyBrownianIntegrable_diff i k) hX_sim
  have hG_cont (i : Fin d) :
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ u z (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
      ((hu.fderiv_right (m := 1) le_rfl).continuous)
  have hLBI (i k : Fin d) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ (X s ω') i k) :=
    (hX.locallyBrownianIntegrable_diff i k).mul_continuous_predictable
      (by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact (hG_cont i).stronglyMeasurable.comp_measurable
          (isStronglyPredictable_predictableLeftSample hX.stronglyAdapted_X).measurable)
      (hX.ae_continuous_X.mono fun _ hc ↦ ((hG_cont i).comp hc).congr fun s ↦ by
        dsimp only [Function.comp_apply]
        rw [predictableLeftSample_eq_of_continuous hc s])
  have hsum_indist := multiLocalItoIntegral_sum_indist hB hX.ae_continuous_B hLBI
  filter_upwards [hito, hX.ae_continuous_X, ae_all_iff.mpr hdrift_all,
    ae_all_iff.mpr fun p : Fin d × Fin d ↦
      (hX.locallyBrownianIntegrable_diff p.1 p.2).ae_integrableOn_sq,
    hsum_indist] with ω hito_ω hcX hdr_ω hsq_ω hsum_ω t ht
  rw [hito_ω t ht, hsum_ω t]
  have hσ_meas (i k : Fin d) : Measurable (fun s ↦ σ (X s ω) i k) :=
    ((hX.locallyBrownianIntegrable_diff i k).isStronglyPredictable.mono
      ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk (measurable_const (a := ω)))
  obtain ⟨hgen_dr, hgen_hess⟩ := integrableOn_ito_generator_terms hu hcX hσ_meas
    (fun i ↦ hdr_ω i T) (fun i k ↦ hsq_ω (i, k) T)
  have hdrift_int :
      IntegrableOn (fun s ↦ ⟪μ (X s ω), gradient u (X s ω)⟫_ℝ) (Ioc 0 t) nnvolume := by
    have heq : (fun s ↦ ⟪μ (X s ω), gradient u (X s ω)⟫_ℝ) =
        fun s ↦ ∑ i : Fin d, fderiv ℝ u (X s ω) (e i) * μ (X s ω) i := by
      ext s; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, ← inner_gradient_eq_fderiv (v := e i),
        real_inner_comm, EuclideanSpace.inner_single_right]; simp [mul_comm]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hgen_dr i).mono_set (Ioc_subset_Ioc_right ht)
  have hsum_A : (∑ i : Fin d, stieltjesProcessIntegral
        (fun s ω' ↦ fderiv ℝ u (X s ω') (e i)) (drift i) t ω) =
      ∫ s in Ioc 0 t, ⟪μ (X s ω), gradient u (X s ω)⟫_ℝ ∂nnvolume := by
    have hterm (i : Fin d) : stieltjesProcessIntegral
        (fun s ω' ↦ fderiv ℝ u (X s ω') (e i)) (drift i) t ω =
        ∫ s in Ioc 0 t, fderiv ℝ u (X s ω) (e i) * μ (X s ω) i ∂nnvolume :=
      stieltjesProcessIntegral_eq_integral_mul
        (fun s ω' ↦ fderiv ℝ u (X s ω') (e i)) (A := drift i) (b := fun s ω' ↦ μ (X s ω') i)
        (hdr_ω i t) (fun _ _ ↦ rfl)
    simp_rw [hterm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ (hgen_dr i).mono_set (Ioc_subset_Ioc_right ht)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, ← inner_gradient_eq_fderiv (v := e i),
      real_inner_comm, EuclideanSpace.inner_single_right]; simp [mul_comm]
  have hgen_eq : (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (X s.toNNReal ω)) =
      (∫ s in Ioc 0 t, ⟪μ (X s ω), gradient u (X s ω)⟫_ℝ ∂nnvolume) +
      (1 / 2 : ℝ) * ∫ s in Ioc 0 t, (∑ i : Fin d, ∑ j : Fin d,
        (∑ k : Fin d, σ (X s ω) i k * σ (X s ω) j k) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j)) ∂nnvolume := by
    rw [intervalIntegral_toNNReal_eq_nnvolume (f := fun s ↦ ellipticGenerator μ σ u (X s ω)) t,
      ← integral_const_mul,
      ← integral_add hdrift_int (hgen_hess.mono_set (Ioc_subset_Ioc_right ht))]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp [ellipticGenerator_apply, ellipticGeneratorWithMatrix_apply, diffusionMatrix_apply]
  rw [hsum_A, hgen_eq]; ring

/-- Specialization of `ito_formula_elliptic_diffusion` for an everywhere-continuous diffusion
`X`, evaluating `fderiv ℝ u` directly at `X s ω'` without `predictableLeftSample`. -/
theorem ito_formula_elliptic_diffusion_of_continuous {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      u (X t ω) - u (X 0 ω) =
        (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (X s.toNNReal ω)) +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (X s ω') (EuclideanSpace.single i 1) * σ (X s ω') i j) t ω := by
  have heq :
      (fun j s ω' ↦ ∑ i : Fin d,
        fderiv ℝ u (predictableLeftSample X s ω') (EuclideanSpace.single i 1) * σ (X s ω') i j) =
      fun j s ω' ↦ ∑ i : Fin d,
        fderiv ℝ u (X s ω') (EuclideanSpace.single i 1) * σ (X s ω') i j := by
    ext j s ω'
    simp only [predictableLeftSample_eq_of_continuous (hXc ω') s]
  simpa only [heq] using ito_formula_elliptic_diffusion hX hu T

/-- Global all-time unreflected elliptic diffusion Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`). -/
theorem ito_formula_elliptic_diffusion_all_time {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsEllipticItoDiffusion hB μ σ X)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      u (X t ω) - u (X 0 ω) =
        (∫ s in (0 : ℝ)..(t : ℝ), ellipticGenerator μ σ u (X s.toNNReal ω)) +
        multiLocalItoIntegral hB
          (fun j s ω' ↦ ∑ i : Fin d,
            fderiv ℝ u (predictableLeftSample X s ω') (EuclideanSpace.single i 1) *
              σ (X s ω') i j) t ω := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    ito_formula_elliptic_diffusion hX hu (N : ℝ≥0)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

end UnreflectedEllipticIto

end Papers.arxiv_2311_09456

end
