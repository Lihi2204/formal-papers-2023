module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2308_09207.AsymptoticNormalityFoldBounds
public import Papers.arxiv_2308_09207.AsymptoticNormalityCovBounds

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Measurability, Matrix Spectral Helpers, and Plug-In Covariance Consistency (`thm:clt`)

Auxiliary measurability, influence-function centering, matrix spectral perturbation, and plug-in
covariance convergence (`hatSigma - Sigma_P = o_𝒫(1)`) lemmas supporting Theorem 2 from Harvey
Klyne and Rajen D. Shah, *Average partial effect estimation using
double machine learning* (`main_aos.tex`, Section 2.1 and
Appendix A).

## Main declarations

- `aemeasurable_apeInfluence`, `integral_apeInfluence_eq_zero`
- `inv_cfc_sqrt_isHermitian`, `inv_cfc_sqrt_mul_self_mul_inv_cfc_sqrt`
- `aemeasurable_crossFittedApe`, `posDef_of_opNorm_sub_lt`, `opNorm_toEuclideanCLM_le_of_entry_le`
- `ape_cov_isLittleOUniform`: Part 2 of Theorem 2 (`hatSigma - Sigma_P = o_𝒫(1)`).
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MatrixOrder MeasureTheory NNReal ProbabilityTheory
open scoped RealInnerProductSpace Topology

/-! ### 1. Measurability, Orthogonality, and Spectral Helpers -/

section Helpers

/-- Coordinatewise `AEMeasurable` implies `AEMeasurable` into `EuclideanSpace ℝ ι`. -/
theorem aemeasurable_to_euclideanSpace {α ι : Type*} [MeasurableSpace α] [Finite ι]
    {μ : Measure α} {g : α → EuclideanSpace ℝ ι}
    (hg : ∀ j : ι, AEMeasurable (fun a ↦ g a j) μ) :
    AEMeasurable g μ := by
  have hpi : AEMeasurable (fun a j ↦ g a j) μ := aemeasurable_pi_iff.mpr hg
  have heq : (fun a ↦ WithLp.toLp 2 fun j ↦ g a j) = g := by
    ext a j; rfl
  rw [← heq]
  exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable hpi

/-- A `(2 + δ)`-moment bound on a probability space implies `MemLp Z 2 μ`. -/
theorem memLp_two_of_integrable_norm_rpow {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] {Z : Ω → E} {δ : ℝ} (hδ : 0 < δ)
    (hZ : AEStronglyMeasurable Z μ) (hint : Integrable (fun ω ↦ ‖Z ω‖ ^ (2 + δ)) μ) :
    MemLp Z 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hZ).mpr <|
    ((integrable_const (1 : ℝ)).add hint).mono' (hZ.norm.pow 2) (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg ‖Z ω‖)]
  have hnonneg : 0 ≤ ‖Z ω‖ ^ (2 + δ) := Real.rpow_nonneg (norm_nonneg _) _
  rcases le_or_gt ‖Z ω‖ 1 with hle | hgt
  · have hsq : ‖Z ω‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (Z ω)]
    linarith
  · have hsq : ‖Z ω‖ ^ 2 ≤ ‖Z ω‖ ^ (2 + δ) := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
    linarith

/-- Pullback of an `(X, Z)`-`AEMeasurable` function to the joint observation law `P_obs`. -/
theorem aemeasurable_condMean_comp {ι 𝒵 : Type*} [Fintype ι] [MeasurableSpace 𝒵]
    {P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} {P_Z : Measure 𝒵}
    {p f : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hXZ : P_obs.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hf_aem : AEMeasurable (Function.uncurry f) (volume.prod P_Z)) :
    AEMeasurable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ f yxz.2.1 yxz.2.2) P_obs := by
  have h1 : AEMeasurable (Function.uncurry f) (P_obs.map Prod.snd) := by
    rw [hXZ]; exact hf_aem.mono_ac (withDensity_absolutelyContinuous _ _)
  have hqmp : QuasiMeasurePreserving Prod.snd P_obs (P_obs.map Prod.snd) :=
    ⟨measurable_snd.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  exact h1.comp_quasiMeasurePreserving hqmp

/-- Joint `AEMeasurable` property of `apeInfluence f (condScore p) θ` under `P_obs`. -/
theorem aemeasurable_apeInfluence {ι 𝒵 : Type*} [Fintype ι] [MeasurableSpace 𝒵]
    {P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} {P_Z : Measure 𝒵} [SFinite P_Z]
    {p f : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hXZ : P_obs.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hf_aem : AEMeasurable (Function.uncurry f) (volume.prod P_Z))
    (hp_cond : ∀ j : ι, ∀ᵐ z ∂P_Z,
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p x z)
    (hf_diff : ∀ j : ι, ∀ᵐ z ∂P_Z,
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f (coordUpdate x j t) z))
    (θ : EuclideanSpace ℝ ι) :
    AEMeasurable (apeInfluence f (condScore p) θ) P_obs := by
  refine aemeasurable_to_euclideanSpace fun j ↦ ?_
  have hqmp : QuasiMeasurePreserving Prod.snd P_obs (P_obs.map Prod.snd) :=
    ⟨measurable_snd.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  have hgrad : AEMeasurable
      (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ condGrad f yxz.2.1 yxz.2.2 j) P_obs :=
    (aemeasurable_condGrad_of_diff j hXZ hf_aem (hf_diff j)).comp_quasiMeasurePreserving hqmp
  have hscore : AEMeasurable
      (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ condScore p yxz.2.1 yxz.2.2 j) P_obs := by
    have h1 : AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ condScore p xz.1 xz.2 j)
        (P_obs.map Prod.snd) := by
      rw [hXZ]
      exact (aemeasurable_condScore j hp_aem (hp_cond j)).mono_ac
        (withDensity_absolutelyContinuous _ _)
    exact h1.comp_quasiMeasurePreserving hqmp
  have hf_obs := aemeasurable_condMean_comp hXZ hf_aem
  have heq : (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ apeInfluence f (condScore p) θ yxz j) =
      fun yxz ↦ condGrad f yxz.2.1 yxz.2.2 j -
        (yxz.1 - f yxz.2.1 yxz.2.2) * condScore p yxz.2.1 yxz.2.2 j - θ j := by
    ext yxz; simp only [apeInfluence_apply_coord]
  rw [heq]
  exact (hgrad.sub ((measurable_fst.aemeasurable.sub hf_obs).mul hscore)).sub aemeasurable_const

/-- Zero expectation `E[ψ_P(Y, X, Z)] = 0` of the efficient influence function `apeInfluence`. -/
theorem integral_apeInfluence_eq_zero {ι 𝒵 : Type*} [Fintype ι] [MeasurableSpace 𝒵]
    {P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} [IsProbabilityMeasure P_obs]
    {P_Z : Measure 𝒵} [SFinite P_Z] {p f : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hY_int : Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1) P_obs)
    (hf_ce : P_obs[fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ yxz.1 |
      MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P_obs] fun yxz ↦ f yxz.2.1 yxz.2.2)
    (hXZ : P_obs.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hf_aem : AEMeasurable (Function.uncurry f) (volume.prod P_Z))
    (hp_cond : ∀ j : ι, ∀ᵐ z ∂P_Z,
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p x z)
    (hgrad_int : ∀ j : ι, Integrable
      (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ condGrad f yxz.2.1 yxz.2.2 j) P_obs)
    (hψ_int : Integrable (apeInfluence f (condScore p) (avgPartialEffect P_obs f)) P_obs) :
    ∫ yxz, apeInfluence f (condScore p) (avgPartialEffect P_obs f) yxz ∂P_obs = 0 := by
  let θ := avgPartialEffect P_obs f
  let ψ := apeInfluence f (condScore p) θ
  have hψ_coord (j : ι) : Integrable (fun yxz ↦ ψ yxz j) P_obs := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hψ_int
    exact hproj.congr (.of_forall fun _ ↦ rfl)
  refine PiLp.ext fun j ↦ ?_
  have heval : (∫ yxz, ψ yxz ∂P_obs) j = ∫ yxz, ψ yxz j ∂P_obs := eval_integral_piLp hψ_coord j
  rw [heval, PiLp.zero_apply]
  have hf_map : AEMeasurable (Function.uncurry f) (P_obs.map Prod.snd) := by
    rw [hXZ]; exact hf_aem.mono_ac (withDensity_absolutelyContinuous _ _)
  have hρ_map : AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ condScore p xz.1 xz.2 j)
      (P_obs.map Prod.snd) := by
    rw [hXZ]
    exact (aemeasurable_condScore j hp_aem (hp_cond j)).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hres_int : Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (yxz.1 - f yxz.2.1 yxz.2.2) * condScore p yxz.2.1 yxz.2.2 j) P_obs := by
    have heq : (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
        (yxz.1 - f yxz.2.1 yxz.2.2) * condScore p yxz.2.1 yxz.2.2 j) =
        fun yxz ↦ condGrad f yxz.2.1 yxz.2.2 j - θ j - ψ yxz j := by
      ext yxz; simp only [ψ, apeInfluence_apply_coord]; ring
    rw [heq]
    exact ((hgrad_int j).sub (integrable_const _)).sub (hψ_coord j)
  have hres0 : ∫ yxz : ℝ × EuclideanSpace ℝ ι × 𝒵,
      (yxz.1 - f yxz.2.1 yxz.2.2) * condScore p yxz.2.1 yxz.2.2 j ∂P_obs = 0 :=
    integral_sub_mul_eq_zero_of_condExp_eq hY_int hf_map hf_ce hρ_map hres_int
  have hsub_eq : (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ ψ yxz j) =
      fun yxz ↦ (condGrad f yxz.2.1 yxz.2.2 j -
        (yxz.1 - f yxz.2.1 yxz.2.2) * condScore p yxz.2.1 yxz.2.2 j) - θ j := by
    ext yxz; simp only [ψ, apeInfluence_apply_coord]
  rw [hsub_eq]
  have h1 : Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      condGrad f yxz.2.1 yxz.2.2 j -
        (yxz.1 - f yxz.2.1 yxz.2.2) * condScore p yxz.2.1 yxz.2.2 j) P_obs :=
    (hgrad_int j).sub hres_int
  rw [integral_sub h1 (integrable_const (θ j)), integral_sub (hgrad_int j) hres_int,
    hres0, sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul,
    avgPartialEffect_apply hgrad_int j, sub_self]

/-- Symmetry (`IsHermitian`) of `(CFC.sqrt B)⁻¹` for a real matrix `B`. -/
theorem inv_cfc_sqrt_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) : ((CFC.sqrt B)⁻¹).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq]

/-- Whitening identity `(CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹ = 1` for `B.PosDef`. -/
theorem inv_cfc_sqrt_mul_self_mul_inv_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹ = 1 := by
  have hsp : IsStrictlyPositive B := hB.isStrictlyPositive
  have hunit := hsp.isUnit_cfcSqrt B
  have hdet : IsUnit (CFC.sqrt B).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hL : (CFC.sqrt B)⁻¹ * CFC.sqrt B = 1 := Matrix.nonsing_inv_mul _ hdet
  have hR : CFC.sqrt B * (CFC.sqrt B)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  calc (CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹
      = (CFC.sqrt B)⁻¹ * (CFC.sqrt B * CFC.sqrt B) * (CFC.sqrt B)⁻¹ := by
        rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    _ = ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * (CFC.sqrt B * (CFC.sqrt B)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [hL, hR]
    _ = 1 := one_mul 1

/-- Pullback `AEMeasurable` of evaluating a fold-trained function at an in-fold observation. -/
theorem aemeasurable_eval_crossFit_pair {Ω ι 𝒵 α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {obs : ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵} (hobs_meas : ∀ i, Measurable (obs i))
    (hobs_ident : ∀ i, IdentDistrib (obs i) (obs 0) P P) {S : Finset ℕ} {D : Ω → α}
    (hD_meas : Measurable D)
    (hD_indep : IndepFun D (fun ω (i : ↥S) ↦ obs i.1 ω) P)
    {g : α × (EuclideanSpace ℝ ι × 𝒵) → ℝ}
    (hg : AEMeasurable g ((P.map D).prod ((P.map (obs 0)).map Prod.snd)))
    {i : ℕ} (hi : i ∈ S) :
    AEMeasurable (fun ω ↦ g (D ω, (obs i ω).2)) P := by
  let V : Ω → (↥S → ℝ × EuclideanSpace ℝ ι × 𝒵) := fun ω j ↦ obs j.1 ω
  have hV_meas : Measurable V := Measurable.of_eval fun j ↦ hobs_meas j.1
  let π_i : (↥S → ℝ × EuclideanSpace ℝ ι × 𝒵) → EuclideanSpace ℝ ι × 𝒵 :=
    fun v ↦ (v (⟨i, hi⟩ : ↥S)).2
  have hπ_i : Measurable π_i := measurable_snd.comp (measurable_pi_apply (⟨i, hi⟩ : ↥S))
  have hmap_i : (P.map V).map π_i = (P.map (obs 0)).map Prod.snd := by
    rw [Measure.map_map hπ_i hV_meas]
    change P.map (Prod.snd ∘ obs i) = (P.map (obs 0)).map Prod.snd
    rw [← Measure.map_map measurable_snd (hobs_meas i), (hobs_ident i).map_eq]
  have hqmp_i : QuasiMeasurePreserving π_i (P.map V) ((P.map (obs 0)).map Prod.snd) :=
    ⟨hπ_i.aemeasurable, hmap_i ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hqmp_prod : QuasiMeasurePreserving (Prod.map id π_i)
      ((P.map D).prod (P.map V)) ((P.map D).prod ((P.map (obs 0)).map Prod.snd)) :=
    (QuasiMeasurePreserving.id _).prodMap hqmp_i
  have hqmp_ω : QuasiMeasurePreserving (fun ω ↦ (D ω, V ω)) P ((P.map D).prod (P.map V)) := by
    refine ⟨(hD_meas.prodMk hV_meas).aemeasurable, ?_⟩
    rw [hD_indep.map_prod_eq_prod_map_map hD_meas.aemeasurable hV_meas.aemeasurable]
  have heq : (fun ω ↦ g (D ω, (obs i ω).2)) = fun ω ↦ g (Prod.map id π_i (D ω, V ω)) := rfl
  rw [heq]
  exact (hg.comp_quasiMeasurePreserving hqmp_prod).comp_quasiMeasurePreserving hqmp_ω

/-- `AEMeasurable` property of the cross-fitted APE estimator `crossFittedApe`. -/
theorem aemeasurable_crossFittedApe {Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Finite ι]
    [MeasurableSpace 𝒵] {K : ℕ} {I : ℕ → Fin K → Finset ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {obs : ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ i, Measurable (obs i))
    (hobs_ident : ∀ i, IdentDistrib (obs i) (obs 0) P P)
    {Δ : ℕ → Fin K → Type*} [∀ n k, MeasurableSpace (Δ n k)]
    {D : ∀ n k, Ω → Δ n k} (hD_meas : ∀ n k, Measurable (D n k))
    (hD_indep : ∀ n k, IndepFun (D n k) (fun ω (i : ↥(I n k)) ↦ obs i.1 ω) P)
    (fHatModel : ∀ n k, Δ n k → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHatModel : ∀ n k, Δ n k → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (hfHat_aem : ∀ n k, AEMeasurable
      (fun p' : Δ n k × (EuclideanSpace ℝ ι × 𝒵) ↦ fHatModel n k p'.1 p'.2.1 p'.2.2)
      ((P.map (D n k)).prod ((P.map (obs 0)).map Prod.snd)))
    (hgrad_fHat_aem : ∀ n k (j : ι), AEMeasurable
      (fun p' : Δ n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        condGrad (fHatModel n k p'.1) p'.2.1 p'.2.2 j)
      ((P.map (D n k)).prod ((P.map (obs 0)).map Prod.snd)))
    (hrhoHat_aem : ∀ n k (j : ι), AEMeasurable
      (fun p' : Δ n k × (EuclideanSpace ℝ ι × 𝒵) ↦ rhoHatModel n k p'.1 p'.2.1 p'.2.2 j)
      ((P.map (D n k)).prod ((P.map (obs 0)).map Prod.snd)))
    (n : ℕ) :
    AEMeasurable (crossFittedApe K I obs (fun n k ω ↦ fHatModel n k (D n k ω))
      (fun n k ω ↦ rhoHatModel n k (D n k ω)) n) P := by
  refine aemeasurable_to_euclideanSpace fun j ↦ ?_
  have heq : (fun ω ↦ crossFittedApe K I obs (fun n k ω ↦ fHatModel n k (D n k ω))
      (fun n k ω ↦ rhoHatModel n k (D n k ω)) n ω j) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k,
        (condGrad (fHatModel n k (D n k ω)) (obs i ω).2.1 (obs i ω).2.2 j -
          ((obs i ω).1 - fHatModel n k (D n k ω) (obs i ω).2.1 (obs i ω).2.2) *
            rhoHatModel n k (D n k ω) (obs i ω).2.1 (obs i ω).2.2 j) := by
    ext ω; simp [crossFittedApe_def]
  rw [heq]
  refine (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
    Finset.aemeasurable_fun_sum (I n k) fun i hi ↦ ?_).const_mul _
  have h1 := aemeasurable_eval_crossFit_pair hobs_meas hobs_ident (hD_meas n k) (hD_indep n k)
    (hgrad_fHat_aem n k j) hi
  have h2 := aemeasurable_eval_crossFit_pair hobs_meas hobs_ident (hD_meas n k) (hD_indep n k)
    (hfHat_aem n k) hi
  have h3 := aemeasurable_eval_crossFit_pair hobs_meas hobs_ident (hD_meas n k) (hD_indep n k)
    (hrhoHat_aem n k j) hi
  have hY : AEMeasurable (fun ω ↦ (obs i ω).1) P :=
    (measurable_fst.comp (hobs_meas i)).aemeasurable
  exact h1.sub ((hY.sub h2).mul h3)

/-- Any symmetric matrix `A` sufficiently close in operator norm to `B ≥ c₁ • 1` is `PosDef`. -/
theorem posDef_of_opNorm_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA_symm : A.IsSymm) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hB_lo : ∀ x : EuclideanSpace ℝ ι, c₁ * ‖x‖ ^ 2 ≤ ⟪x, B.toEuclideanLin x⟫)
    (hdiff : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B)‖ < c₁ / 2) :
    A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hA_symm) fun v hv ↦ ?_
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hx0 : x ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h1 : c₁ * ‖x‖ ^ 2 ≤ ⟪x, B.toEuclideanLin x⟫ := hB_lo x
  have h2 : ⟪x, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B) x⟫ ≥
      -(‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B)‖ * ‖x‖ ^ 2) := by
    have hcs := abs_real_inner_le_norm x (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B) x)
    have hle : |⟪x, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B) x⟫| ≤
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B)‖ * ‖x‖ ^ 2 :=
      hcs.trans (by
        calc ‖x‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B) x‖
            ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B)‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left
                ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B)).le_opNorm x) (norm_nonneg _)
          _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B)‖ * ‖x‖ ^ 2 := by ring)
    exact neg_le.mp (by linarith [(abs_le.mp hle).1])
  have hinner_eq : ⟪x, A.toEuclideanLin x⟫ =
      ⟪x, B.toEuclideanLin x⟫ + ⟪x, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B) x⟫ := by
    have hlin : A.toEuclideanLin x =
        B.toEuclideanLin x + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B) x := by
      change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B x +
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A - B) x
      rw [map_sub, sub_apply, add_sub_cancel]
    rw [hlin, inner_add_right]
  have hpos : 0 < ⟪x, A.toEuclideanLin x⟫ := by
    have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
    nlinarith
  have hdot : v ⬝ᵥ A *ᵥ v = ⟪x, A.toEuclideanLin x⟫ := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [x, Matrix.toLpLin_apply, mul_comm]
  simpa only [star_trivial, hdot] using hpos

/-- Entrywise `|A i j| ≤ C` bounds `‖toEuclideanCLM A‖ ≤ card ι * C`. -/
theorem opNorm_toEuclideanCLM_le_of_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ ≤ (Fintype.card ι : ℝ) * C := by
  by_cases hι : IsEmpty ι
  · have hA0 : A = 0 := by ext i j; exact (hι.false i).elim
    simp [hA0]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    exact Matrix.norm_toEuclideanLin_le_of_entry_le_square (fun i j ↦ hA i j) x

end Helpers

/-! ### 2. Plug-In Covariance Consistency (`hatSigma - Sigma_P = o_𝒫(1)`) -/

section CovarianceConsistency

private lemma cov_entry_wlln {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace 𝒵] {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_indep : ∀ p, iIndepFun (obs p) (P p))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {ψ_P : κ → ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι}
    {ψ_m : κ → ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι}
    (hψ_aem : ∀ p, AEMeasurable (ψ_P p) ((P p).map (obs p 0)))
    (hψm_meas : ∀ p, Measurable (ψ_m p))
    (hψm_ae : ∀ p, ψ_P p =ᵐ[(P p).map (obs p 0)] ψ_m p)
    (hψ_coord_lp : ∀ p (j : ι), MemLp (fun yxz ↦ ψ_P p yxz j) 2 ((P p).map (obs p 0)))
    {c₂ η c_Sigma : ℝ} (hc₂ : 0 < c₂) (hη : 0 < η) (hcSigma_pos : 0 < c_Sigma)
    (hmom_int : ∀ p, Integrable (fun yxz ↦ ‖ψ_P p yxz‖ ^ (2 + η)) ((P p).map (obs p 0)))
    (hmom_le : ∀ p, ∫ yxz, ‖ψ_P p yxz‖ ^ (2 + η) ∂((P p).map (obs p 0)) ≤ c₂)
    {Sigma_P : κ → Matrix ι ι ℝ}
    (hSigma_eq : ∀ p l m,
      Sigma_P p l m = ∫ yxz, ψ_P p yxz l * ψ_P p yxz m ∂((P p).map (obs p 0)))
    (hSigma_entry_le : ∀ p l m, |Sigma_P p l m| ≤ c_Sigma)
    (l m : ι) :
    IsLittleOUniform P (fun p n ω ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m -
        Sigma_P p l m) := by
  let P_obs : κ → Measure (ℝ × EuclideanSpace ℝ ι × 𝒵) := fun p ↦ (P p).map (obs p 0)
  let η' : ℝ := η / 2
  have hη'_pos : 0 < η' := half_pos hη
  let c_cov : ℝ := 2 ^ (1 + η') * (c₂ + c_Sigma ^ (1 + η')) + 1
  have hccov_pos : 0 < c_cov := by positivity
  let ζ_cov (p : κ) (i : ℕ) (ω : Ω) : ℝ :=
    ψ_m p (obs p i ω) l * ψ_m p (obs p i ω) m - Sigma_P p l m
  have hu_meas (p : κ) : Measurable (fun yxz ↦ ψ_m p yxz l * ψ_m p yxz m - Sigma_P p l m) := by
    have hl := ((continuous_apply l).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hψm_meas p)
    have hm := ((continuous_apply m).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hψm_meas p)
    exact (hl.mul hm).sub measurable_const
  have hindep_cov (p : κ) : iIndepFun (ζ_cov p) (P p) :=
    (hobs_indep p).comp (fun _ ↦ fun yxz ↦ ψ_m p yxz l * ψ_m p yxz m - Sigma_P p l m)
      (fun _ ↦ hu_meas p)
  have hident_cov (p : κ) (i : ℕ) : IdentDistrib (ζ_cov p i) (ζ_cov p 0) (P p) (P p) :=
    (hobs_ident p i).comp (hu_meas p)
  have hae0_cov (p : κ) : ζ_cov p 0 =ᵐ[P p]
      fun ω ↦ ψ_P p (obs p 0 ω) l * ψ_P p (obs p 0 ω) m - Sigma_P p l m :=
    (ae_of_ae_map (hobs_meas p 0).aemeasurable (hψm_ae p)).mono fun ω hω ↦ by
      dsimp only [ζ_cov]; rw [hω]
  have hmean_cov (p : κ) : ∫ ω, ζ_cov p 0 ω ∂P p = 0 := by
    rw [show ∫ ω, ζ_cov p 0 ω ∂P p =
        ∫ yxz, (ψ_m p yxz l * ψ_m p yxz m - Sigma_P p l m) ∂(P_obs p) from
      (integral_map (hobs_meas p 0).aemeasurable (hu_meas p).aestronglyMeasurable).symm]
    have heq_int : ∫ yxz, (ψ_m p yxz l * ψ_m p yxz m - Sigma_P p l m) ∂(P_obs p) =
        ∫ yxz, (ψ_P p yxz l * ψ_P p yxz m - Sigma_P p l m) ∂(P_obs p) :=
      integral_congr_ae ((hψm_ae p).mono fun yxz hyxz ↦ by simp [hyxz])
    have hint_prod : Integrable (fun yxz ↦ ψ_P p yxz l * ψ_P p yxz m) (P_obs p) :=
      (hψ_coord_lp p l).integrable_mul (hψ_coord_lp p m)
    rw [heq_int, integral_sub hint_prod (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, ← hSigma_eq p l m, sub_self]
  have hpt_bound (p : κ) (ω : Ω) :
      |ψ_P p (obs p 0 ω) l * ψ_P p (obs p 0 ω) m - Sigma_P p l m| ^ (1 + η') ≤
        2 ^ (1 + η') * (‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) + c_Sigma ^ (1 + η')) := by
    have habs_le : |ψ_P p (obs p 0 ω) l * ψ_P p (obs p 0 ω) m - Sigma_P p l m| ≤
        ‖ψ_P p (obs p 0 ω)‖ ^ 2 + c_Sigma := by
      have hl : |ψ_P p (obs p 0 ω) l| ≤ ‖ψ_P p (obs p 0 ω)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ψ_P p (obs p 0 ω)) l
      have hm : |ψ_P p (obs p 0 ω) m| ≤ ‖ψ_P p (obs p 0 ω)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ψ_P p (obs p 0 ω)) m
      have hprod : |ψ_P p (obs p 0 ω) l * ψ_P p (obs p 0 ω) m| ≤ ‖ψ_P p (obs p 0 ω)‖ ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hl hm (abs_nonneg _) (norm_nonneg _)
      exact (abs_sub _ _).trans (add_le_add hprod (hSigma_entry_le p l m))
    have hmax : ‖ψ_P p (obs p 0 ω)‖ ^ 2 + c_Sigma ≤
        2 * max (‖ψ_P p (obs p 0 ω)‖ ^ 2) c_Sigma := by
      have := le_max_left (‖ψ_P p (obs p 0 ω)‖ ^ 2) c_Sigma
      have := le_max_right (‖ψ_P p (obs p 0 ω)‖ ^ 2) c_Sigma
      linarith
    have hpow1 : (‖ψ_P p (obs p 0 ω)‖ ^ 2 + c_Sigma) ^ (1 + η') ≤
        2 ^ (1 + η') * (‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) + c_Sigma ^ (1 + η')) := by
      have hrpow_sq : (‖ψ_P p (obs p 0 ω)‖ ^ 2) ^ (1 + η') = ‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) := by
        rw [← Real.rpow_natCast ‖ψ_P p (obs p 0 ω)‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; dsimp only [η']; ring
      calc (‖ψ_P p (obs p 0 ω)‖ ^ 2 + c_Sigma) ^ (1 + η')
          ≤ (2 * max (‖ψ_P p (obs p 0 ω)‖ ^ 2) c_Sigma) ^ (1 + η') :=
            Real.rpow_le_rpow (by positivity) hmax (by positivity)
        _ = 2 ^ (1 + η') * (max (‖ψ_P p (obs p 0 ω)‖ ^ 2) c_Sigma) ^ (1 + η') :=
            Real.mul_rpow zero_le_two (le_max_of_le_right hcSigma_pos.le)
        _ ≤ 2 ^ (1 + η') * ((‖ψ_P p (obs p 0 ω)‖ ^ 2) ^ (1 + η') + c_Sigma ^ (1 + η')) := by
            gcongr
            rcases le_total (‖ψ_P p (obs p 0 ω)‖ ^ 2) c_Sigma with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (sq_nonneg _) _)
            · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hcSigma_pos.le _)
        _ = 2 ^ (1 + η') * (‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) + c_Sigma ^ (1 + η')) := by
            rw [hrpow_sq]
    exact (Real.rpow_le_rpow (abs_nonneg _) habs_le (by positivity)).trans hpow1
  have hmom_obs (p : κ) : Integrable (fun ω ↦ ‖ψ_P p (obs p 0 ω)‖ ^ (2 + η)) (P p) :=
    (integrable_map_measure
      ((continuous_norm.rpow_const (fun _ ↦ Or.inr (by positivity))).measurable.comp_aemeasurable
        (hψ_aem p)).aestronglyMeasurable (hobs_meas p 0).aemeasurable).mp (hmom_int p)
  have hmom_cov_int (p : κ) : Integrable (fun ω ↦ |ζ_cov p 0 ω| ^ (1 + η')) (P p) := by
    refine ((hmom_obs p).add (integrable_const (c_Sigma ^ (1 + η')))).const_mul (2 ^ (1 + η'))
      |>.mono' ?_ ?_
    · exact ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by positivity))).measurable.comp
        ((hu_meas p).comp (hobs_meas p 0))).aestronglyMeasurable
    · filter_upwards [hae0_cov p] with ω hω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hω]
      exact hpt_bound p ω
  have hmom_cov_le (p : κ) : ∫ ω, |ζ_cov p 0 ω| ^ (1 + η') ∂P p ≤ c_cov := by
    have hdom : Integrable (fun ω ↦
        2 ^ (1 + η') * (‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) + c_Sigma ^ (1 + η'))) (P p) :=
      ((hmom_obs p).add (integrable_const _)).const_mul _
    have h1 : ∫ ω, ‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) ∂P p ≤ c₂ := by
      rw [show ∫ ω, ‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) ∂P p =
          ∫ yxz, ‖ψ_P p yxz‖ ^ (2 + η) ∂(P_obs p) from
        (integral_map (hobs_meas p 0).aemeasurable
          ((continuous_norm.rpow_const
            (fun _ ↦ Or.inr (by positivity))).measurable.comp_aemeasurable
            (hψ_aem p)).aestronglyMeasurable).symm]
      exact hmom_le p
    calc ∫ ω, |ζ_cov p 0 ω| ^ (1 + η') ∂P p
        ≤ ∫ ω, 2 ^ (1 + η') * (‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) + c_Sigma ^ (1 + η')) ∂P p := by
          refine integral_mono_ae (hmom_cov_int p) hdom ?_
          filter_upwards [hae0_cov p] with ω hω
          rw [hω]; exact hpt_bound p ω
      _ = 2 ^ (1 + η') * (∫ ω, ‖ψ_P p (obs p 0 ω)‖ ^ (2 + η) ∂P p + c_Sigma ^ (1 + η')) := by
          rw [integral_const_mul]
          congr 1
          rw [integral_add (hmom_obs p) (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ 2 ^ (1 + η') * (c₂ + c_Sigma ^ (1 + η')) := by gcongr
      _ ≤ c_cov := le_add_of_nonneg_right zero_le_one
  have hcov_wlln := isLittleOUniform_inv_mul_sum hccov_pos hη'_pos hindep_cov hident_cov hmean_cov
    hmom_cov_int hmom_cov_le
  rw [isLittleOUniform_iff] at hcov_wlln ⊢
  intro ε hε δ hδ
  obtain ⟨N, hN⟩ := hcov_wlln ε hε δ hδ
  refine ⟨max N 1, fun n hn p ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h_i (i : ℕ) : ζ_cov p i =ᵐ[P p]
      fun ω ↦ ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m - Sigma_P p l m := by
    have hid := ae_of_ae_map (hobs_meas p i).aemeasurable
      (show ψ_P p =ᵐ[(P p).map (obs p i)] ψ_m p from by
        rw [(hobs_ident p i).map_eq]; exact hψm_ae p)
    exact hid.mono fun ω hω ↦ by dsimp only [ζ_cov]; rw [hω]
  have hfin : ∀ᵐ ω ∂P p, ∀ i ∈ Finset.range n,
      ζ_cov p i ω = ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m - Sigma_P p l m :=
    (ae_all_iff.mpr h_i).mono fun ω hω i _ ↦ hω i
  have hcongr : (P p).real {ω | ε < ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m - Sigma_P p l m‖} =
      (P p).real {ω | ε < ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ζ_cov p i ω‖} := by
    refine measureReal_congr ?_
    filter_upwards [hfin] with ω hω
    have hsum_eq : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ζ_cov p i ω =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m -
          Sigma_P p l m := by
      rw [Finset.sum_congr rfl hω, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne',
        one_mul]
    simp only [hsum_eq]
  rw [hcongr]
  exact hN n (le_trans (le_max_left _ _) hn) p

/-- Uniform operator-norm consistency `hatSigma - Sigma_P = o_𝒫(1)` (Part 2 of Theorem 2). -/
theorem ape_cov_isLittleOUniform {κ Ω ι 𝒵 : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒵] {K : ℕ} {I : ℕ → Fin K → Finset ℕ}
    (hI_cover : ∀ n, Finset.univ.biUnion (I n) = Finset.range n)
    (hI_disj : ∀ n, Pairwise fun k₁ k₂ ↦ Disjoint (I n k₁) (I n k₂))
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {P_Z : κ → Measure 𝒵} [∀ p, SFinite (P_Z p)]
    {obs : κ → ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵}
    (hobs_meas : ∀ p i, Measurable (obs p i))
    (hobs_indep : ∀ p, iIndepFun (obs p) (P p))
    (hobs_ident : ∀ p i, IdentDistrib (obs p i) (obs p 0) (P p) (P p))
    {p_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {f_P : κ → EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hξ_sq : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (yxz.1 - f_P p yxz.2.1 yxz.2.2) ^ 2) ((P p).map (obs p 0)))
    (hXZ : ∀ p, ((P p).map (obs p 0)).map Prod.snd =
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (p_P p xz.1 xz.2)))
    (hp_aem : ∀ p, AEMeasurable (Function.uncurry (p_P p)) (volume.prod (P_Z p)))
    (hfP_aem : ∀ p, AEMeasurable (Function.uncurry (f_P p)) (volume.prod (P_Z p)))
    (hp_cond : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p_P p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p_P p x z)
    (hfP_diff : ∀ p (j : ι), ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f_P p (coordUpdate x j t) z))
    {c₂ η : ℝ} (hc₂ : 0 < c₂) (hη : 0 < η)
    (hmom_int : ∀ p, Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      ‖apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) yxz‖ ^ (2 + η))
      ((P p).map (obs p 0)))
    (hmom_le : ∀ p, ∫ yxz : ℝ × EuclideanSpace ℝ ι × 𝒵,
      ‖apeInfluence (f_P p) (condScore (p_P p))
        (avgPartialEffect ((P p).map (obs p 0)) (f_P p)) yxz‖ ^ (2 + η)
      ∂((P p).map (obs p 0)) ≤ c₂)
    {Δ : κ → ℕ → Fin K → Type*} [∀ p n k, MeasurableSpace (Δ p n k)]
    {D : ∀ p n k, Ω → Δ p n k} (hD_meas : ∀ p n k, Measurable (D p n k))
    (hD_indep : ∀ p n k, IndepFun (D p n k) (fun ω (i : ↥(I n k)) ↦ obs p i.1 ω) (P p))
    (fHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHatModel : ∀ p n k, Δ p n k → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (hfHat_aem : ∀ p n k, AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ fHatModel p n k p'.1 p'.2.1 p'.2.2)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hgrad_fHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦
        condGrad (fHatModel p n k p'.1) p'.2.1 p'.2.2 j)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hrhoHat_aem : ∀ p n k (j : ι), AEMeasurable
      (fun p' : Δ p n k × (EuclideanSpace ℝ ι × 𝒵) ↦ rhoHatModel p n k p'.1 p'.2.1 p'.2.2 j)
      (((P p).map (D p n k)).prod (((P p).map (obs p 0)).map Prod.snd)))
    (hA_prod : ∀ k : Fin K, IsLittleOUniformENNReal P
      (fun p n ω ↦ (n : ℝ≥0∞) *
        apeErrorA_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω)) *
        apeErrorA_rho ((P p).map (obs p 0)) (condScore (p_P p))
          (rhoHatModel p n k (D p n k ω))))
    (hE_f : ∀ k : Fin K, IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_f ((P p).map (obs p 0)) (f_P p) (fHatModel p n k (D p n k ω))
        (condScore (p_P p))))
    (hE_ρ : ∀ k : Fin K, IsLittleOUniformENNReal P
      (fun p n ω ↦ apeErrorE_rho ((P p).map (obs p 0)) (f_P p) (condScore (p_P p))
        (rhoHatModel p n k (D p n k ω))))
    (hθ_o : IsLittleOUniform P (fun p n ω ↦
      crossFittedApe K I (obs p) (fun n k ω ↦ fHatModel p n k (D p n k ω))
        (fun n k ω ↦ rhoHatModel p n k (D p n k ω)) n ω -
      avgPartialEffect ((P p).map (obs p 0)) (f_P p))) :
    IsLittleOUniform P (fun p n ω ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (crossFittedCov K I (obs p) (fun n k ω ↦ fHatModel p n k (D p n k ω))
        (fun n k ω ↦ rhoHatModel p n k (D p n k ω)) n ω -
      apeEfficiencyCov ((P p).map (obs p 0))
        (apeInfluence (f_P p) (condScore (p_P p))
          (avgPartialEffect ((P p).map (obs p 0)) (f_P p))))) := by
  let P_obs : κ → Measure (ℝ × EuclideanSpace ℝ ι × 𝒵) := fun p ↦ (P p).map (obs p 0)
  let θ_P : κ → EuclideanSpace ℝ ι := fun p ↦ avgPartialEffect (P_obs p) (f_P p)
  let ψ_P : κ → ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι :=
    fun p ↦ apeInfluence (f_P p) (condScore (p_P p)) (θ_P p)
  let Sigma_P : κ → Matrix ι ι ℝ := fun p ↦ apeEfficiencyCov (P_obs p) (ψ_P p)
  let fHat (p : κ) (n : ℕ) (k : Fin K) (ω : Ω) := fHatModel p n k (D p n k ω)
  let rhoHat (p : κ) (n : ℕ) (k : Fin K) (ω : Ω) := rhoHatModel p n k (D p n k ω)
  let θHat : κ → ℕ → Ω → EuclideanSpace ℝ ι :=
    fun p ↦ crossFittedApe K I (obs p) (fHat p) (rhoHat p)
  let SigmaHat : κ → ℕ → Ω → Matrix ι ι ℝ :=
    fun p ↦ crossFittedCov K I (obs p) (fHat p) (rhoHat p)
  have hPobs_prob (p : κ) : IsProbabilityMeasure (P_obs p) :=
    ⟨by rw [Measure.map_apply (hobs_meas p 0) .univ, Set.preimage_univ, measure_univ]⟩
  have hψ_aem (p : κ) : AEMeasurable (ψ_P p) (P_obs p) :=
    aemeasurable_apeInfluence (hXZ p) (hp_aem p) (hfP_aem p) (hp_cond p) (hfP_diff p) (θ_P p)
  have hψ_lp (p : κ) : MemLp (ψ_P p) 2 (P_obs p) :=
    memLp_two_of_integrable_norm_rpow hη (hψ_aem p).aestronglyMeasurable (hmom_int p)
  have hψ_coord_lp (p : κ) (j : ι) : MemLp (fun yxz ↦ ψ_P p yxz j) 2 (P_obs p) := by
    have hproj : MemLp (fun yxz ↦ (EuclideanSpace.proj (𝕜 := ℝ) j) (ψ_P p yxz)) 2 (P_obs p) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hψ_lp p)
    exact hproj.ae_eq (.of_forall fun _ ↦ rfl)
  let ψ_m (p : κ) : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι := (hψ_aem p).mk (ψ_P p)
  have hψm_meas (p : κ) : Measurable (ψ_m p) := (hψ_aem p).measurable_mk
  have hψm_ae (p : κ) : ψ_P p =ᵐ[P_obs p] ψ_m p := (hψ_aem p).ae_eq_mk
  let c_Sigma : ℝ := 1 + c₂
  have hcSigma_pos : 0 < c_Sigma := by positivity
  have hSigma_eq (p : κ) (l m : ι) :
      Sigma_P p l m = ∫ yxz, ψ_P p yxz l * ψ_P p yxz m ∂(P_obs p) :=
    apeEfficiencyCov_apply (P_obs p) (ψ_P p) l m
  have hSigma_entry_le (p : κ) (l m : ι) : |Sigma_P p l m| ≤ c_Sigma := by
    have hint_lm : Integrable (fun yxz ↦ ψ_P p yxz l * ψ_P p yxz m) (P_obs p) :=
      (hψ_coord_lp p l).integrable_mul (hψ_coord_lp p m)
    have hsq_le (yxz : ℝ × EuclideanSpace ℝ ι × 𝒵) :
        |ψ_P p yxz l * ψ_P p yxz m| ≤ 1 + ‖ψ_P p yxz‖ ^ (2 + η) := by
      have hl : |ψ_P p yxz l| ≤ ‖ψ_P p yxz‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ψ_P p yxz) l
      have hm : |ψ_P p yxz m| ≤ ‖ψ_P p yxz‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ψ_P p yxz) m
      have hsq : |ψ_P p yxz l * ψ_P p yxz m| ≤ ‖ψ_P p yxz‖ ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hl hm (abs_nonneg _) (norm_nonneg _)
      rcases le_or_gt ‖ψ_P p yxz‖ 1 with hle1 | hgt1
      · have : ‖ψ_P p yxz‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ_P p yxz)]
        linarith [Real.rpow_nonneg (norm_nonneg (ψ_P p yxz)) (2 + η)]
      · have : ‖ψ_P p yxz‖ ^ 2 ≤ ‖ψ_P p yxz‖ ^ (2 + η) := by
          rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
        linarith
    calc |Sigma_P p l m|
        = |∫ yxz, ψ_P p yxz l * ψ_P p yxz m ∂(P_obs p)| := by rw [hSigma_eq]
      _ ≤ ∫ yxz, |ψ_P p yxz l * ψ_P p yxz m| ∂(P_obs p) := abs_integral_le_integral_abs
      _ ≤ ∫ yxz, (1 + ‖ψ_P p yxz‖ ^ (2 + η)) ∂(P_obs p) :=
          integral_mono hint_lm.abs ((integrable_const 1).add (hmom_int p)) hsq_le
      _ = 1 + ∫ yxz, ‖ψ_P p yxz‖ ^ (2 + η) ∂(P_obs p) := by
          rw [integral_add (integrable_const 1) (hmom_int p), integral_const, probReal_univ,
            smul_eq_mul, mul_one]
      _ ≤ 1 + c₂ := add_le_add le_rfl (hmom_le p)
  refine (isLittleOUniform_toEuclideanCLM_iff_entrywise
    (fun p n ω ↦ SigmaHat p n ω - Sigma_P p)).mpr fun l m ↦ ?_
  have hcov_emp := cov_entry_wlln hobs_meas hobs_indep hobs_ident hψ_aem hψm_meas hψm_ae
    hψ_coord_lp hc₂ hη hcSigma_pos hmom_int hmom_le hSigma_eq hSigma_entry_le l m
  have hdiag_emp_O (r : ι) : IsBigOUniform P (fun p n ω ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ_P p (obs p i ω) r ^ 2) := by
    have hcov_r := cov_entry_wlln hobs_meas hobs_indep hobs_ident hψ_aem hψm_meas hψm_ae
      hψ_coord_lp hc₂ hη hcSigma_pos hmom_int hmom_le hSigma_eq hSigma_entry_le r r
    have hconst_O : IsBigOUniform P (fun p _ _ ↦ Sigma_P p r r) :=
      isBigOUniform_of_bounded P (fun p _ _ ↦ by
        simpa only [Real.norm_eq_abs] using hSigma_entry_le p r r)
    have hadd := hcov_r.isBigOUniform.add hconst_O
    simpa only [sq, sub_add_cancel] using hadd
  let ψHat (p : κ) (n : ℕ) (k : Fin K) (i : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
    condGrad (fHat p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 -
      ((obs p i ω).1 - fHat p n k ω (obs p i ω).2.1 (obs p i ω).2.2) •
        rhoHat p n k ω (obs p i ω).2.1 (obs p i ω).2.2 - θHat p n ω
  let T₂ (p : κ) (n : ℕ) (k : Fin K) (r : ι) (ω : Ω) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i ∈ I n k, (ψHat p n k i ω r - ψ_P p (obs p i ω) r) ^ 2
  have hT₂_o (k : Fin K) (r : ι) : IsLittleOUniform P (fun p n ω ↦ T₂ p n k r ω) := by
    obtain ⟨ha, hbf, hbr⟩ := ape_cov_fold_remainder_isLittleO hI_cover hobs_meas hobs_ident hξ_sq
      hXZ hp_aem hfP_aem hp_cond hfP_diff hD_meas hD_indep fHatModel rhoHatModel hfHat_aem
      hgrad_fHat_aem hrhoHat_aem k (hA_prod k) (hE_f k) (hE_ρ k) r
    have hθr_sq : IsLittleOUniform P (fun p n ω ↦ (θHat p n ω r - θ_P p r) ^ 2) :=
      ((isLittleOUniform_euclideanSpace_iff_coord _).mp hθ_o r).sq
    have h4 := (((ha.add hbf).add hbr).add hθr_sq).const_mul 4
    refine h4.mono_norm fun p n ω ↦ ?_
    have hT₂_nn : 0 ≤ T₂ p n k r ω :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h4_nn : 0 ≤ 4 * ((n : ℝ)⁻¹ * ∑ i ∈ I n k,
          (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
            rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) ^ 2 *
          (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
            fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 +
        (n : ℝ)⁻¹ * ∑ i ∈ I n k,
          (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
            condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 r +
            condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r *
              (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
                fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) ^ 2 +
        (n : ℝ)⁻¹ * ∑ i ∈ I n k,
          (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
            rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) ^ 2 *
          ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 +
        (θHat p n ω r - θ_P p r) ^ 2) := by
      refine mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (sq_nonneg _))
      · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [Real.norm_of_nonneg hT₂_nn, Real.norm_of_nonneg h4_nn]
    have hterm_le (i : ℕ) : (ψHat p n k i ω r - ψ_P p (obs p i ω) r) ^ 2 ≤
        4 * ((condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
            rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) ^ 2 *
            (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
              fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 +
          (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
            condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 r +
            condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r *
              (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
                fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) ^ 2 +
          (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
            rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) ^ 2 *
            ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 +
          (θHat p n ω r - θ_P p r) ^ 2) := by
      let a := (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
          rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) *
        (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
          fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)
      let b := -(condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
          condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 r +
          condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r *
            (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
              fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2))
      let c := (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
          rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) *
        ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2)
      let d := -(θHat p n ω r - θ_P p r)
      have hdecomp : ψHat p n k i ω r - ψ_P p (obs p i ω) r = a + b + c + d := by
        simp only [ψHat, ψ_P, apeInfluence_apply_coord, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, fHat, rhoHat, a, b, c, d]
        ring
      have h4sq : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
          sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
      calc (ψHat p n k i ω r - ψ_P p (obs p i ω) r) ^ 2
          = (a + b + c + d) ^ 2 := by rw [hdecomp]
        _ ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := h4sq
        _ = _ := by dsimp only [a, b, c, d]; simp only [neg_sq, mul_pow]
    have hcard_le : (n : ℝ)⁻¹ * ∑ _ ∈ I n k, (θHat p n ω r - θ_P p r) ^ 2 ≤
        (θHat p n ω r - θ_P p r) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      by_cases hn0 : n = 0
      · subst hn0; simp [sq_nonneg]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hI_le : (I n k).card ≤ n := by
          have hsub : I n k ⊆ Finset.range n := by
            rw [← hI_cover n]; exact Finset.subset_biUnion_of_mem (I n) (Finset.mem_univ k)
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range n)
        have hfrac : (n : ℝ)⁻¹ * ((I n k).card : ℝ) ≤ 1 := by
          rw [inv_mul_le_one₀ hn_pos]; exact_mod_cast hI_le
        exact mul_le_of_le_one_left (sq_nonneg _) hfrac
    calc T₂ p n k r ω
        = (n : ℝ)⁻¹ * ∑ i ∈ I n k, (ψHat p n k i ω r - ψ_P p (obs p i ω) r) ^ 2 := rfl
      _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ I n k, (4 * ((condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
            rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) ^ 2 *
            (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
              fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 +
          (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
            condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 r +
            condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r *
              (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
                fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) ^ 2 +
          (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
            rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) ^ 2 *
            ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 +
          (θHat p n ω r - θ_P p r) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 4 * ((n : ℝ)⁻¹ * ∑ i ∈ I n k,
            (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
              rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) ^ 2 *
            (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
              fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 +
          (n : ℝ)⁻¹ * ∑ i ∈ I n k,
            (condGrad (f_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
              condGrad (fHatModel p n k (D p n k ω)) (obs p i ω).2.1 (obs p i ω).2.2 r +
              condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r *
                (f_P p (obs p i ω).2.1 (obs p i ω).2.2 -
                  fHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2)) ^ 2 +
          (n : ℝ)⁻¹ * ∑ i ∈ I n k,
            (condScore (p_P p) (obs p i ω).2.1 (obs p i ω).2.2 r -
              rhoHatModel p n k (D p n k ω) (obs p i ω).2.1 (obs p i ω).2.2 r) ^ 2 *
            ((obs p i ω).1 - f_P p (obs p i ω).2.1 (obs p i ω).2.2) ^ 2 +
          (n : ℝ)⁻¹ * ∑ _ ∈ I n k, (θHat p n ω r - θ_P p r) ^ 2) := by
          rw [← Finset.mul_sum, mul_left_comm (n : ℝ)⁻¹ 4]
          congr 1
          simp_rw [Finset.sum_add_distrib, mul_add]
      _ ≤ _ := by gcongr
  let T₁ (p : κ) (n : ℕ) (k : Fin K) (r : ι) (ω : Ω) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i ∈ I n k, ψ_P p (obs p i ω) r ^ 2
  have hT₁_O (k : Fin K) (r : ι) : IsBigOUniform P (fun p n ω ↦ T₁ p n k r ω) := by
    refine (hdiag_emp_O r).mono_norm fun p n ω ↦ ?_
    have hT₁_nn : 0 ≤ T₁ p n k r ω :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hR_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ_P p (obs p i ω) r ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg hT₁_nn, Real.norm_of_nonneg hR_nn]
    have hsub : I n k ⊆ Finset.range n := by
      rw [← hI_cover n]; exact Finset.subset_biUnion_of_mem (I n) (Finset.mem_univ k)
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  let S_fold (p : κ) (n : ℕ) (k : Fin K) (ω : Ω) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i ∈ I n k,
      (ψHat p n k i ω l * ψHat p n k i ω m - ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m)
  have hS_fold_o (k : Fin K) : IsLittleOUniform P (fun p n ω ↦ S_fold p n k ω) := by
    have hsqrt_T₂l : IsLittleOUniform P (fun p n ω ↦ Real.sqrt (T₂ p n k l ω)) :=
      (hT₂_o k l).sqrt fun _ _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsqrt_T₂m : IsLittleOUniform P (fun p n ω ↦ Real.sqrt (T₂ p n k m ω)) :=
      (hT₂_o k m).sqrt fun _ _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsqrt_T₁l : IsBigOUniform P (fun p n ω ↦ Real.sqrt (T₁ p n k l ω)) :=
      (hT₁_O k l).sqrt fun _ _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsqrt_T₁m : IsBigOUniform P (fun p n ω ↦ Real.sqrt (T₁ p n k m ω)) :=
      (hT₁_O k m).sqrt fun _ _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hbound_o : IsLittleOUniform P (fun p n ω ↦
        Real.sqrt (T₂ p n k l ω) * Real.sqrt (T₂ p n k m ω) +
          Real.sqrt (T₂ p n k l ω) * Real.sqrt (T₁ p n k m ω) +
          Real.sqrt (T₂ p n k m ω) * Real.sqrt (T₁ p n k l ω)) :=
      ((hsqrt_T₂l.mul hsqrt_T₂m).add (hsqrt_T₂l.mul_isBigOUniform hsqrt_T₁m)).add
        (hsqrt_T₂m.mul_isBigOUniform hsqrt_T₁l)
    refine hbound_o.mono_norm fun p n ω ↦ ?_
    have hcs_sum {a b : ℕ → ℝ} :
        |(n : ℝ)⁻¹ * ∑ i ∈ I n k, a i * b i| ≤
          Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ I n k, a i ^ 2) *
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ I n k, b i ^ 2) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have h1 : |∑ i ∈ I n k, a i * b i| ^ 2 ≤
          (∑ i ∈ I n k, a i ^ 2) * (∑ i ∈ I n k, b i ^ 2) := by
        rw [sq_abs]
        exact Finset.sum_mul_sq_le_sq_mul_sq (I n k) a b
      have h2 : ((n : ℝ)⁻¹ * |∑ i ∈ I n k, a i * b i|) ^ 2 ≤
          (Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ I n k, a i ^ 2) *
            Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ I n k, b i ^ 2)) ^ 2 := by
        have hsqA : (Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ I n k, a i ^ 2)) ^ 2 =
            (n : ℝ)⁻¹ * ∑ i ∈ I n k, a i ^ 2 :=
          Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        have hsqB : (Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ I n k, b i ^ 2)) ^ 2 =
            (n : ℝ)⁻¹ * ∑ i ∈ I n k, b i ^ 2 :=
          Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        rw [mul_pow, mul_pow, hsqA, hsqB]
        calc ((n : ℝ)⁻¹) ^ 2 * |∑ i ∈ I n k, a i * b i| ^ 2
            ≤ ((n : ℝ)⁻¹) ^ 2 * ((∑ i ∈ I n k, a i ^ 2) * (∑ i ∈ I n k, b i ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = ((n : ℝ)⁻¹ * ∑ i ∈ I n k, a i ^ 2) * ((n : ℝ)⁻¹ * ∑ i ∈ I n k, b i ^ 2) := by
              ring
      exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hrew : S_fold p n k ω =
        ((n : ℝ)⁻¹ * ∑ i ∈ I n k,
          (ψHat p n k i ω l - ψ_P p (obs p i ω) l) *
            (ψHat p n k i ω m - ψ_P p (obs p i ω) m)) +
        ((n : ℝ)⁻¹ * ∑ i ∈ I n k,
          (ψHat p n k i ω l - ψ_P p (obs p i ω) l) * ψ_P p (obs p i ω) m) +
        ((n : ℝ)⁻¹ * ∑ i ∈ I n k,
          (ψHat p n k i ω m - ψ_P p (obs p i ω) m) * ψ_P p (obs p i ω) l) := by
      dsimp only [S_fold]
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hrhs_nn : 0 ≤ Real.sqrt (T₂ p n k l ω) * Real.sqrt (T₂ p n k m ω) +
        Real.sqrt (T₂ p n k l ω) * Real.sqrt (T₁ p n k m ω) +
        Real.sqrt (T₂ p n k m ω) * Real.sqrt (T₁ p n k l ω) := by positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, hrew]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hcs_sum hcs_sum) hcs_sum)
  have hSigma_diff_eq (p : κ) (n : ℕ) (ω : Ω) :
      (SigmaHat p n ω - Sigma_P p) l m =
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m -
          Sigma_P p l m) + ∑ k : Fin K, S_fold p n k ω := by
    rw [Matrix.sub_apply]
    have hbi : ∑ k : Fin K, ∑ i ∈ I n k, ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m =
        ∑ i ∈ Finset.range n, ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m := by
      rw [← hI_cover n, Finset.sum_biUnion fun k₁ _ k₂ _ hk ↦ hI_disj n hk]
    have hcov_apply : SigmaHat p n ω l m =
        (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k, ψHat p n k i ω l * ψHat p n k i ω m := by
      dsimp only [SigmaHat]
      simp only [crossFittedCov_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
        smul_eq_mul, ψHat, fHat, rhoHat, θHat]
    rw [hcov_apply]
    dsimp only [S_fold]
    rw [← hbi]
    have hsum_eq : ∑ k : Fin K, ((∑ i ∈ I n k, ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m) +
          ∑ i ∈ I n k, (ψHat p n k i ω l * ψHat p n k i ω m -
            ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m)) =
        ∑ k : Fin K, ∑ i ∈ I n k, ψHat p n k i ω l * ψHat p n k i ω m := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k, ψHat p n k i ω l * ψHat p n k i ω m -
            Sigma_P p l m
        = (n : ℝ)⁻¹ * ∑ k : Fin K, ((∑ i ∈ I n k, ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m) +
            ∑ i ∈ I n k, (ψHat p n k i ω l * ψHat p n k i ω m -
              ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m)) - Sigma_P p l m := by
            rw [hsum_eq]
      _ = ((n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k, ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m -
            Sigma_P p l m) + ∑ k : Fin K, (n : ℝ)⁻¹ * ∑ i ∈ I n k,
              (ψHat p n k i ω l * ψHat p n k i ω m -
                ψ_P p (obs p i ω) l * ψ_P p (obs p i ω) m) := by
            simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]; ring
  have hsum_S := isLittleOUniform_sum Finset.univ fun k _ ↦ hS_fold_o k
  simpa only [← hSigma_diff_eq] using hcov_emp.add hsum_S

end CovarianceConsistency

end Papers.arxiv_2308_09207
