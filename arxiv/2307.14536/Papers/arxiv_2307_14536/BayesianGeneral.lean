module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.Defs
public import PaperLib.Statistics.Bayesian.HilbertInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4.1: General Bayesian Inverse Problems

Formalizes Section 4.1 of Masoumeh Dashti and Duc-Lam Duong, *Stability of particle
trajectories of scalar conservation laws and applications in Bayesian inverse problems*
(`arXiv:2307.14536v1`, lines 1066–1148):

1. General Bayes' theorem on measurable spaces (`bayes_gibbsPosterior_rnDeriv`,
   `bayes_condDistrib_gibbsPosterior`, `bayes_condDistrib_gaussianMisfit`, `\label{t:GenBay}`).
2. SPD quadratic-exponential global Lipschitz estimate (`lipschitzWith_exp_neg_quadForm`),
   Hellinger well-posedness in data `y` (`hellinger_tendsto_covMisfitPotential`,
   `\label{t:wpBay}`), exponential-moment Hellinger convergence rate
   (`hellinger_rate_covMisfitPotential_of_expMoment`, `\label{thm:app_gen}`), and reusable
   $L^2$-potential Hellinger stability (`paperHellingerDist_gibbsPosterior_le_of_l2`).

## Axioms and scope

* Every result in this module is proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
* In `hellinger_rate_covMisfitPotential_of_expMoment` (`\label{thm:app_gen}`), the source
  hypothesis $\psi(N) \to \infty$ (`main.tex:1126`) is repaired to $\psi(N) \to 0$.
-/

public section

namespace Papers.arxiv_2307_14536

open Bornology ENNReal Filter Function InnerProductSpace Matrix MeasureTheory
open Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: General Bayes' Theorem (`t:GenBay`) -/

section GeneralBayes

private lemma aemeasurable_exp_neg {X : Type*} [MeasurableSpace X] {μ₀ : Measure X}
    {Φ : X → ℝ} (hΦ : AEMeasurable Φ μ₀) :
    AEMeasurable (fun u ↦ Real.exp (-Φ u)) μ₀ :=
  (Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable hΦ

private lemma measurable_exp_neg {X : Type*} [MeasurableSpace X] {Φ : X → ℝ}
    (hΦ : Measurable Φ) : Measurable (fun u ↦ Real.exp (-Φ u)) :=
  (Real.continuous_exp.comp continuous_neg).measurable.comp hΦ

/-- **General Bayes' theorem (`\label{t:GenBay}`), Radon–Nikodym form**: for any probability prior
`μ₀` and `μ₀`-almost-everywhere measurable potential `Φ : X → ℝ` with integrable `exp (-Φ)`,
`0 < gibbsPartition μ₀ Φ`, `gibbsPosterior μ₀ Φ` is a probability measure absolutely continuous
with respect to `μ₀`, and its Radon–Nikodym derivative equals `Z⁻¹ * exp (-Φ)` `μ₀`-a.e. -/
theorem bayes_gibbsPosterior_rnDeriv {X : Type*} [MeasurableSpace X] {μ₀ : Measure X}
    [IsProbabilityMeasure μ₀] {Φ : X → ℝ} (hΦ_meas : AEMeasurable Φ μ₀)
    (hΦ_int : Integrable (fun u ↦ Real.exp (-Φ u)) μ₀) :
    0 < ProbabilityTheory.gibbsPartition μ₀ Φ ∧
      IsProbabilityMeasure (ProbabilityTheory.gibbsPosterior μ₀ Φ) ∧
      ProbabilityTheory.gibbsPosterior μ₀ Φ ≪ μ₀ ∧
      (ProbabilityTheory.gibbsPosterior μ₀ Φ).rnDeriv μ₀ =ᵐ[μ₀]
        fun u ↦ ENNReal.ofReal
          ((ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * Real.exp (-Φ u)) := by
  have hZ := ProbabilityTheory.gibbsPartition_pos hΦ_int
  have hprob := ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hΦ_int
  have hac : ProbabilityTheory.gibbsPosterior μ₀ Φ ≪ μ₀ := by
    rw [ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def]
    exact withDensity_absolutelyContinuous μ₀ _
  have hd_meas : AEMeasurable (fun u ↦ ENNReal.ofReal
      ((ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * Real.exp (-Φ u))) μ₀ :=
    ((aemeasurable_exp_neg hΦ_meas).const_mul _).ennreal_ofReal
  have hrn : (ProbabilityTheory.gibbsPosterior μ₀ Φ).rnDeriv μ₀ =ᵐ[μ₀]
      fun u ↦ ENNReal.ofReal ((ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ * Real.exp (-Φ u)) := by
    rw [ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def]
    refine (Measure.rnDeriv_withDensity₀ μ₀ ?_).trans (ae_of_all _ fun u ↦ ?_)
    · simpa only [ProbabilityTheory.weightedGibbsDensity_apply,
        ProbabilityTheory.weightedGibbsLikelihood_apply, one_mul,
        ← ProbabilityTheory.gibbsPartition_def] using hd_meas
    · simp only [ProbabilityTheory.weightedGibbsDensity_apply,
        ProbabilityTheory.weightedGibbsLikelihood_apply, one_mul,
        ← ProbabilityTheory.gibbsPartition_def]
  exact ⟨hZ, hprob, hac, hrn⟩

private lemma integrable_exp_neg_of_lintegral_lt_top {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {g : X → ℝ} (hg_meas : Measurable g)
    (hfin : ∫⁻ u, ENNReal.ofReal (Real.exp (-g u)) ∂μ₀ < ⊤) :
    Integrable (fun u ↦ Real.exp (-g u)) μ₀ :=
  ⟨(measurable_exp_neg hg_meas).aestronglyMeasurable, by
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (Real.exp_pos _)] using hfin⟩

/-- **General Bayes' theorem (`\label{t:GenBay}`), conditional distribution form**: given a
probability prior `μ₀` on a nonempty standard Borel space `X`, a `σ`-finite noise measure `ℚ₀` on
`Y`, and a jointly measurable potential `Φ : X × Y → ℝ` with `exp (-Φ)` integrable under
`μ₀.prod ℚ₀`, let `ν := (μ₀.prod ℚ₀).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-Φ p)))`.
Then `ν` is finite, `0 < Z(y) < ∞` `ℚ₀`-a.s., and `(ν.map Prod.snd)`-a.s. `condDistrib` equals
`gibbsPosterior μ₀ (fun u ↦ Φ (u, y))` with Radon–Nikodym density `Z(y)⁻¹ * exp (-Φ(·, y))`. -/
theorem bayes_condDistrib_gibbsPosterior {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] {μ₀ : Measure X}
    [IsProbabilityMeasure μ₀] {ℚ₀ : Measure Y} [SigmaFinite ℚ₀] {Φ : X × Y → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_int : Integrable (fun p ↦ Real.exp (-Φ p)) (μ₀.prod ℚ₀)) :
    let ν : Measure (X × Y) :=
      (μ₀.prod ℚ₀).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-Φ p)))
    IsFiniteMeasure ν ∧
      (∀ᵐ y ∂ℚ₀, 0 < ProbabilityTheory.gibbsPartition μ₀ (fun u ↦ Φ (u, y)) ∧
        Integrable (fun u ↦ Real.exp (-Φ (u, y))) μ₀) ∧
      ∀ [IsFiniteMeasure ν], ∀ᵐ y ∂(ν.map Prod.snd),
        condDistrib Prod.fst Prod.snd ν y =
          ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y)) ∧
        ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y)) ≪ μ₀ ∧
        (ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y))).rnDeriv μ₀ =ᵐ[μ₀]
          fun u ↦ ENNReal.ofReal
            ((ProbabilityTheory.gibbsPartition μ₀ (fun u ↦ Φ (u, y)))⁻¹ *
              Real.exp (-Φ (u, y))) := by
  intro ν
  let L : X × Y → ℝ := fun p ↦ Real.exp (-Φ p)
  have hL_meas : Measurable L := measurable_exp_neg hΦ_meas
  have hL_lt : ∫⁻ p, ENNReal.ofReal (L p) ∂(μ₀.prod ℚ₀) < ⊤ := by
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (Real.exp_pos _)] using hΦ_int.hasFiniteIntegral
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hL_lt⟩
  let I : Y → ℝ≥0∞ := fun y ↦ ∫⁻ u, ENNReal.ofReal (L (u, y)) ∂μ₀
  have hI_meas : Measurable I := (hL_meas.ennreal_ofReal.comp measurable_swap).lintegral_prod_right'
  let S : Set Y := {y : Y | I y < ⊤}
  have hS_meas : MeasurableSet S := measurableSet_lt hI_meas measurable_const
  have hI_lt_ae : ∀ᵐ y ∂ℚ₀, y ∈ S := by
    have hprod : ∫⁻ y, I y ∂ℚ₀ < ⊤ := by
      simpa only [I, ← lintegral_prod_symm _ hL_meas.ennreal_ofReal.aemeasurable] using hL_lt
    exact ae_lt_top hI_meas hprod.ne
  have hΦy_meas : ∀ y, Measurable (fun u ↦ Φ (u, y)) := fun y ↦
    hΦ_meas.comp (measurable_id.prodMk measurable_const)
  have hslice_int : ∀ y ∈ S, Integrable (fun u ↦ Real.exp (-Φ (u, y))) μ₀ := fun y hy ↦
    integrable_exp_neg_of_lintegral_lt_top (hΦy_meas y) hy
  have hℚ₀_ae : ∀ᵐ y ∂ℚ₀, 0 < ProbabilityTheory.gibbsPartition μ₀ (fun u ↦ Φ (u, y)) ∧
      Integrable (fun u ↦ Real.exp (-Φ (u, y))) μ₀ :=
    hI_lt_ae.mono fun y hy ↦
      ⟨ProbabilityTheory.gibbsPartition_pos (hslice_int y hy), hslice_int y hy⟩
  have hν_snd : ν.map Prod.snd = ℚ₀.withDensity I := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply measurable_snd hB,
      show (Prod.snd : X × Y → Y) ⁻¹' B = univ ×ˢ B by ext ⟨_, _⟩; simp,
      withDensity_apply _ (MeasurableSet.univ.prod hB),
      setLIntegral_prod_symm _ hL_meas.ennreal_ofReal.aemeasurable.restrict,
      withDensity_apply _ hB]
    exact setLIntegral_congr_fun hB fun y _ ↦ by rw [setLIntegral_univ]
  have hν_snd_ae : ∀ᵐ y ∂(ν.map Prod.snd), y ∈ S := by
    have hcompl : {a : Y | a ∉ S} = Sᶜ := rfl
    rw [ae_iff, hcompl, hν_snd, withDensity_apply _ hS_meas.compl]
    have hnull : ℚ₀ Sᶜ = 0 := ae_iff.mp hI_lt_ae
    simp [setLIntegral_measure_zero Sᶜ _ hnull]
  let κ : Kernel Y X :=
    { toFun := fun y ↦
        if y ∈ S then ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y)) else μ₀
      measurable' := Measure.measurable_measure.mpr fun A hA ↦ by
        have hZ_meas : Measurable (fun y ↦
            ProbabilityTheory.gibbsPartition μ₀ (fun u ↦ Φ (u, y))) := by
          have heq : (fun y ↦ ProbabilityTheory.gibbsPartition μ₀ (fun u ↦ Φ (u, y))) =
              fun y ↦ if y ∈ S then (I y).toReal else 0 := by
            ext y; split_ifs with hy
            · rw [ProbabilityTheory.gibbsPartition_eq_integral,
                integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
                  (measurable_exp_neg (hΦy_meas y)).aestronglyMeasurable]
            · rw [ProbabilityTheory.gibbsPartition_eq_integral, integral_undef]
              intro hint; apply hy; change I y < ⊤
              simpa only [I, L, HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
                abs_of_pos (Real.exp_pos _)] using hint.hasFiniteIntegral
          rw [heq]; exact Measurable.ite hS_meas hI_meas.ennreal_toReal measurable_const
        have hnum_meas : Measurable (fun y ↦ ∫⁻ u in A, ENNReal.ofReal (L (u, y)) ∂μ₀) := by
          have heq : (fun y ↦ ∫⁻ u in A, ENNReal.ofReal (L (u, y)) ∂μ₀) = fun y ↦
              ∫⁻ u, (univ ×ˢ A).indicator (fun p : Y × X ↦ ENNReal.ofReal (L (p.2, p.1)))
                (y, u) ∂μ₀ := by
            ext y; rw [← lintegral_indicator hA]
            exact lintegral_congr fun u ↦ by by_cases hu : u ∈ A <;> simp [hu]
          rw [heq]
          exact ((hL_meas.ennreal_ofReal.comp measurable_swap).indicator
            (MeasurableSet.univ.prod hA)).lintegral_prod_right'
        have hpost_meas : Measurable (fun y ↦
            ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y)) A) := by
          have heq : (fun y ↦ ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y)) A) =
              fun y ↦ ENNReal.ofReal
                  (ProbabilityTheory.gibbsPartition μ₀ (fun u ↦ Φ (u, y)))⁻¹ *
                ∫⁻ u in A, ENNReal.ofReal (L (u, y)) ∂μ₀ := by
            ext y
            rw [ProbabilityTheory.gibbsPosterior_apply _ _ hA,
              ← lintegral_const_mul _ (by fun_prop)]
            refine setLIntegral_congr_fun hA fun u _ ↦ ?_
            rw [ProbabilityTheory.gibbsDensity_apply, ProbabilityTheory.gibbsPartition_eq_integral,
              ENNReal.ofReal_mul (inv_nonneg.mpr (integral_nonneg fun _ ↦ (Real.exp_pos _).le)),
              ← ProbabilityTheory.gibbsPartition_eq_integral]
          rw [heq]; exact hZ_meas.inv.ennreal_ofReal.mul hnum_meas
        have hite : (fun y ↦ (if y ∈ S then
            ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y)) else μ₀) A) =
            fun y ↦ if y ∈ S then
              ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y)) A else μ₀ A := by
          ext y; split_ifs <;> rfl
        rw [hite]; exact Measurable.ite hS_meas hpost_meas measurable_const }
  have : IsMarkovKernel κ := ⟨fun y ↦ by
    dsimp [κ]; split_ifs with hy
    · exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior (hslice_int y hy)
    · infer_instance⟩
  have hcomp : ν.map Prod.swap = (ν.map Prod.snd) ⊗ₘ κ := by
    refine Measure.ext fun C hC ↦ ?_
    rw [Measure.map_apply measurable_swap hC, withDensity_apply _ (measurable_swap hC),
      ← lintegral_indicator (measurable_swap hC),
      lintegral_prod_symm _ (hL_meas.ennreal_ofReal.indicator (measurable_swap hC)).aemeasurable,
      Measure.compProd_apply hC, hν_snd,
      lintegral_withDensity_eq_lintegral_mul _ hI_meas (Kernel.measurable_kernel_prodMk_left hC)]
    refine lintegral_congr_ae (hI_lt_ae.mono fun y hy ↦ ?_)
    dsimp only [Pi.mul_apply]
    have hZ_pos := ProbabilityTheory.gibbsPartition_pos (hslice_int y hy)
    have hI_eq : I y =
        ENNReal.ofReal (ProbabilityTheory.gibbsPartition μ₀ (fun u ↦ Φ (u, y))) := by
      rw [ProbabilityTheory.gibbsPartition_eq_integral,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          (measurable_exp_neg (hΦy_meas y)).aestronglyMeasurable,
        ENNReal.ofReal_toReal hy.ne]
    have hκ_eq : κ y = ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y)) :=
      ite_eq_left_iff.mpr fun h ↦ (h hy).elim
    have hdens_meas : Measurable (fun u ↦
        ENNReal.ofReal (ProbabilityTheory.gibbsDensity μ₀ (fun u ↦ Φ (u, y)) u)) :=
      (ProbabilityTheory.measurable_gibbsDensity μ₀ (hΦy_meas y)).ennreal_ofReal
    have hC_meas : MeasurableSet (Prod.mk y ⁻¹' C) :=
      hC.preimage (measurable_const.prodMk measurable_id)
    rw [hκ_eq, ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def,
      withDensity_apply _ hC_meas, ← lintegral_indicator hC_meas, hI_eq]
    simp_rw [← ProbabilityTheory.gibbsDensity_def]
    rw [← lintegral_const_mul _ (hdens_meas.indicator hC_meas)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hmem : (y, u) ∈ C
    · have h1 : u ∈ Prod.mk y ⁻¹' C := hmem
      have h2 : (u, y) ∈ Prod.swap ⁻¹' C := hmem
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        ProbabilityTheory.gibbsDensity_apply,
        ← ENNReal.ofReal_mul hZ_pos.le, ← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul, L]
    · have h1 : u ∉ Prod.mk y ⁻¹' C := hmem
      have h2 : (u, y) ∉ Prod.swap ⁻¹' C := hmem
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  refine ⟨hν_fin, hℚ₀_ae, ?_⟩
  intro _
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := ν) measurable_snd measurable_fst hcomp
  filter_upwards [hcd, hν_snd_ae] with y hy_cd hyS
  have hκ_eq : κ y = ProbabilityTheory.gibbsPosterior μ₀ (fun u ↦ Φ (u, y)) :=
    ite_eq_left_iff.mpr fun h ↦ (h hyS).elim
  obtain ⟨-, -, hac, hrn⟩ :=
    bayes_gibbsPosterior_rnDeriv (hΦy_meas y).aemeasurable (hslice_int y hyS)
  exact ⟨hy_cd.trans hκ_eq, hac, hrn⟩

/-- **General Bayes' theorem (`\label{t:GenBay}`), Gaussian additive-noise observation form**:
for `Y = G(Θ) + E_noise` with `Θ ~ μ₀` independent of `E_noise ~ 𝒩(0, γ² I)`, `condDistrib Θ Y P`
coincides `P.map Y`-a.s. with `gibbsPosterior μ₀ (gaussianMisfitPotential γ G y)`, having
Radon–Nikodym density `Z(y)⁻¹ * exp (-‖y - G(u)‖² / (2 γ²))` relative to `μ₀`. -/
theorem bayes_condDistrib_gaussianMisfit {X : Type*} {J : ℕ} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    [μ₀.IsOpenPosMeasure] {γ : ℝ} (hγ : 0 < γ) {G : X → EuclideanSpace ℝ (Fin J)}
    (hG : Continuous G) {Θ : Ω → X} {E_noise : Ω → EuclideanSpace ℝ (Fin J)}
    (hΘ_meas : Measurable Θ) (hE_meas : Measurable E_noise) (hΘ_law : P.map Θ = μ₀)
    (hE_law : P.map E_noise =
      ProbabilityTheory.multivariateGaussian 0 (γ ^ 2 • (1 : Matrix (Fin J) (Fin J) ℝ)))
    (hindep : IndepFun Θ E_noise P) :
    condDistrib Θ (fun s ↦ G (Θ s) + E_noise s) P =ᵐ[P.map (fun s ↦ G (Θ s) + E_noise s)]
      ProbabilityTheory.gibbsPosteriorKernel μ₀ hγ.ne' hG ∧
      ∀ y : EuclideanSpace ℝ (Fin J),
        ProbabilityTheory.gibbsPosterior μ₀ (ProbabilityTheory.gaussianMisfitPotential γ G y) ≪
          μ₀ ∧
        ((ProbabilityTheory.gibbsPosterior μ₀
          (ProbabilityTheory.gaussianMisfitPotential γ G y)).rnDeriv μ₀ =ᵐ[μ₀]
          fun u ↦ ENNReal.ofReal
            ((ProbabilityTheory.gibbsPartition μ₀
                (ProbabilityTheory.gaussianMisfitPotential γ G y))⁻¹ *
              Real.exp (-ProbabilityTheory.gaussianMisfitPotential γ G y u))) := by
  refine ⟨ProbabilityTheory.condDistrib_eq_gibbsPosteriorKernel hγ hG hΘ_meas hE_meas hΘ_law
    hE_law hindep, fun y ↦ ?_⟩
  have hΦ_meas := (ProbabilityTheory.continuous_gaussianMisfitPotential γ hG y).measurable
  have hΦ_int : Integrable
      (fun u ↦ Real.exp (-ProbabilityTheory.gaussianMisfitPotential γ G y u)) μ₀ := by
    simpa only [ProbabilityTheory.exp_neg_gaussianMisfitPotential] using
      ProbabilityTheory.integrable_gaussianMisfitLikelihood (π₀ := μ₀) γ hG y
  obtain ⟨-, -, hac, hrn⟩ := bayes_gibbsPosterior_rnDeriv hΦ_meas.aemeasurable hΦ_int
  exact ⟨hac, hrn⟩

end GeneralBayes

/-! ### Section 2: SPD Quadratic-Exponential Bounds, `t:wpBay`, and `thm:app_gen` -/

section WellPosednessAndRates

private lemma inner_toEuclideanLin_eq_dotProduct {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    (x y : EuclideanSpace ℝ (Fin J)) :
    inner ℝ x (Matrix.toEuclideanLin A y) = star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

/-- Nonnegativity of `covMisfitPotential Γ G y u` for symmetric positive definite `Γ`. -/
theorem covMisfitPotential_nonneg_of_posDef {X : Type*} {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ}
    (hΓ : Γ.PosDef) (G : X → EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin J)) (u : X) :
    0 ≤ covMisfitPotential Γ G y u := by
  rw [covMisfitPotential_apply, inner_toEuclideanLin_eq_dotProduct]
  exact mul_nonneg (by positivity) (hΓ.inv.posSemidef.dotProduct_mulVec_nonneg _)

private lemma aemeasurable_covMisfitPotential {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} (Γ : Matrix (Fin J) (Fin J) ℝ) (y : EuclideanSpace ℝ (Fin J))
    {G : X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀) :
    AEMeasurable (covMisfitPotential Γ G y) μ₀ := by
  have hL_cont : Continuous (Matrix.toEuclideanLin Γ⁻¹) :=
    (Matrix.toEuclideanLin Γ⁻¹).continuous_of_finiteDimensional
  have hq : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦
      (1 / 2 : ℝ) * inner ℝ (y - z) (Matrix.toEuclideanLin Γ⁻¹ (y - z))) :=
    continuous_const.mul ((continuous_const.sub continuous_id).inner
      (hL_cont.comp (continuous_const.sub continuous_id)))
  simpa only [covMisfitPotential_def, Function.comp_def] using hq.measurable.comp_aemeasurable hG

private lemma integrable_exp_neg_covMisfitPotential {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} [IsFiniteMeasure μ₀] {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin J)) {G : X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀) :
    Integrable (fun u ↦ Real.exp (-covMisfitPotential Γ G y u)) μ₀ := by
  refine (integrable_const (1 : ℝ)).mono'
    (aemeasurable_exp_neg (aemeasurable_covMisfitPotential Γ y hG)).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact covMisfitPotential_nonneg_of_posDef hΓ G y u

/-- Every SPD quadratic exponential `z ↦ exp (-c * ⟨z, A z⟩)` (`A.PosDef`, `0 < c`) is globally
Lipschitz on `EuclideanSpace ℝ (Fin J)`. -/
theorem lipschitzWith_exp_neg_quadForm {J : ℕ} {A : Matrix (Fin J) (Fin J) ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ≥0, LipschitzWith L (fun z : EuclideanSpace ℝ (Fin J) ↦
      Real.exp (-c * inner ℝ z (Matrix.toEuclideanLin A z))) := by
  by_cases hJ : Nonempty (Fin J)
  · let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
    let q : EuclideanSpace ℝ (Fin J) → ℝ := fun z ↦ inner ℝ z (T z)
    have hT_symm : ∀ x y : EuclideanSpace ℝ (Fin J), inner ℝ x (T y) = inner ℝ (T x) y := by
      intro x y
      change inner ℝ x (Matrix.toEuclideanLin A y) = inner ℝ (Matrix.toEuclideanLin A x) y
      have hsym : Aᵀ = A := by simpa using hA.isHermitian.eq
      rw [inner_toEuclideanLin_eq_dotProduct, real_inner_comm, inner_toEuclideanLin_eq_dotProduct,
        star_trivial, star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym,
        dotProduct_comm]
    have hs_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin J)) 1).Nonempty := by
      obtain ⟨j₀⟩ := hJ
      refine ⟨(PiLp.single 2 j₀ (1 : ℝ) : EuclideanSpace ℝ (Fin J)), ?_⟩
      simp [PiLp.norm_single]
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin J)) 1).exists_isMinOn hs_ne
        (Continuous.inner (𝕜 := ℝ) continuous_id T.continuous).continuousOn
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖z₀‖ = 1 := by simpa using hz₀_mem
      rw [h0, norm_zero] at h1; exact zero_ne_one h1
    let lam : ℝ := q z₀
    have hlam_pos : 0 < lam := by
      change 0 < inner ℝ z₀ (Matrix.toEuclideanLin A z₀)
      rw [inner_toEuclideanLin_eq_dotProduct]
      exact hA.dotProduct_mulVec_pos (fun h ↦ hz₀_ne (PiLp.ext fun i ↦ congrFun h i))
    have hq_lb : ∀ z : EuclideanSpace ℝ (Fin J), lam * ‖z‖ ^ 2 ≤ q z := fun z ↦ by
      by_cases hz : z = 0
      · subst hz; simp [q]
      · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hunit : (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin J)) 1 := by
          simp [norm_smul, hnorm_pos.ne']
        have hmin : lam ≤ q (‖z‖⁻¹ • z) := hz₀_min hunit
        have hscale : q (‖z‖⁻¹ • z) = (‖z‖ ^ 2)⁻¹ * q z := by
          simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
        rw [hscale] at hmin
        have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
        calc lam * ‖z‖ ^ 2 ≤ ((‖z‖ ^ 2)⁻¹ * q z) * ‖z‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hmin hsq_pos.le
          _ = q z := by field_simp [hsq_pos.ne']
    have hq_fderiv : ∀ z : EuclideanSpace ℝ (Fin J),
        HasFDerivAt q ((2 : ℝ) • innerSL ℝ (T z)) z := fun z ↦ by
      have h1 := (hasFDerivAt_id z).inner ℝ (T.hasFDerivAt (x := z))
      refine h1.congr_fderiv ?_
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
        smul_eq_mul, innerSL_apply_apply, id_eq]
      rw [hT_symm z h, real_inner_comm h (T z)]; ring
    let C₀ : ℝ := 2 * c * ‖T‖ * √((2 * (c * lam))⁻¹)
    refine ⟨NNReal.mk C₀ (by positivity), lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun z ↦ ((hq_fderiv z).const_mul (-c)).exp.differentiableAt) (fun z ↦ ?_)⟩
    · have hexp_fderiv : HasFDerivAt
          (fun w : EuclideanSpace ℝ (Fin J) ↦ Real.exp (-c * q w))
          ((-2 * c * Real.exp (-c * q z)) • innerSL ℝ (T z)) z := by
        convert ((hq_fderiv z).const_mul (-c)).exp using 1
        ext h; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
      change ‖fderiv ℝ (fun w ↦ Real.exp (-c * q w)) z‖₊ ≤ NNReal.mk C₀ (by positivity)
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, hexp_fderiv.fderiv, norm_smul,
        Real.norm_eq_abs, innerSL_apply_norm,
        show |-2 * c * Real.exp (-c * q z)| = 2 * c * Real.exp (-c * q z) by
          rw [show -2 * c * Real.exp (-c * q z) = -(2 * c * Real.exp (-c * q z)) by ring,
            abs_neg, abs_of_nonneg (by positivity)]]
      have ha_pos : 0 < c * lam := mul_pos hc hlam_pos
      have hr_bound : ‖z‖ * Real.exp (-(c * lam) * ‖z‖ ^ 2) ≤ √((2 * (c * lam))⁻¹) := by
        have hmul_le : ‖z‖ ^ 2 * (Real.exp (-(c * lam) * ‖z‖ ^ 2)) ^ 2 ≤ (2 * (c * lam))⁻¹ := by
          have hexp2 : (Real.exp (-(c * lam) * ‖z‖ ^ 2)) ^ 2 =
              (Real.exp (2 * (c * lam) * ‖z‖ ^ 2))⁻¹ := by
            rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
          rw [hexp2, ← div_eq_mul_inv]
          refine div_le_of_le_mul₀ (Real.exp_pos _).le (by positivity) ?_
          have hsq_exp : 2 * (c * lam) * ‖z‖ ^ 2 ≤ Real.exp (2 * (c * lam) * ‖z‖ ^ 2) := by
            linarith [Real.add_one_le_exp (2 * (c * lam) * ‖z‖ ^ 2)]
          calc ‖z‖ ^ 2 = (2 * (c * lam))⁻¹ * (2 * (c * lam) * ‖z‖ ^ 2) := by
                field_simp [ha_pos.ne']
            _ ≤ (2 * (c * lam))⁻¹ * Real.exp (2 * (c * lam) * ‖z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsq_exp (by positivity)
        have hsqrt := Real.sqrt_le_sqrt hmul_le
        rwa [← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg z) (Real.exp_pos _).le)] at hsqrt
      have hexp_le : Real.exp (-c * q z) ≤ Real.exp (-(c * lam) * ‖z‖ ^ 2) :=
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hq_lb z) hc.le])
      calc 2 * c * Real.exp (-c * q z) * ‖T z‖
          ≤ 2 * c * Real.exp (-(c * lam) * ‖z‖ ^ 2) * (‖T‖ * ‖z‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              (T.le_opNorm z) (norm_nonneg _) (by positivity)
        _ = 2 * c * ‖T‖ * (‖z‖ * Real.exp (-(c * lam) * ‖z‖ ^ 2)) := by ring
        _ ≤ C₀ := mul_le_mul_of_nonneg_left hr_bound (by positivity)
  · have : Subsingleton (EuclideanSpace ℝ (Fin J)) := by
      rw [not_nonempty_iff] at hJ
      exact ⟨fun x y ↦ PiLp.ext fun i ↦ (hJ.false i).elim⟩
    refine ⟨0, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Subsingleton.elim x y]; simp

/-- Squared quadratic-Hellinger stability bound for `gibbsPosterior`:
`d_Hell(μ_Φ, μ_{Φ'})² ≤ Z⁻¹ ∫ (exp(-Φ/2) - exp(-Φ'/2))² dμ₀ + (Z - Z')² / Z²`. -/
theorem sq_paperHellingerDist_gibbsPosterior_le {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {Φ Φ' : X → ℝ}
    (hΦ_meas : AEMeasurable Φ μ₀) (hΦ'_meas : AEMeasurable Φ' μ₀)
    (hL : Integrable (fun u ↦ Real.exp (-Φ u)) μ₀)
    (hL' : Integrable (fun u ↦ Real.exp (-Φ' u)) μ₀) :
    paperHellingerDist (ProbabilityTheory.gibbsPosterior μ₀ Φ)
        (ProbabilityTheory.gibbsPosterior μ₀ Φ') ^ 2 ≤
      (ProbabilityTheory.gibbsPartition μ₀ Φ)⁻¹ *
          ∫ u, (Real.exp (-Φ u / 2) - Real.exp (-Φ' u / 2)) ^ 2 ∂μ₀ +
        (ProbabilityTheory.gibbsPartition μ₀ Φ - ProbabilityTheory.gibbsPartition μ₀ Φ') ^ 2 /
          (ProbabilityTheory.gibbsPartition μ₀ Φ) ^ 2 := by
  let Z := ProbabilityTheory.gibbsPartition μ₀ Φ
  let Z' := ProbabilityTheory.gibbsPartition μ₀ Φ'
  have hZ := ProbabilityTheory.gibbsPartition_pos hL
  have hZ' := ProbabilityTheory.gibbsPartition_pos hL'
  let p : X → ℝ := ProbabilityTheory.gibbsDensity μ₀ Φ
  let q : X → ℝ := ProbabilityTheory.gibbsDensity μ₀ Φ'
  have hp_eq_fn : p = fun u ↦ Z⁻¹ * Real.exp (-Φ u) :=
    funext (ProbabilityTheory.gibbsDensity_apply μ₀ Φ)
  have hq_eq_fn : q = fun u ↦ Z'⁻¹ * Real.exp (-Φ' u) :=
    funext (ProbabilityTheory.gibbsDensity_apply μ₀ Φ')
  have hp_meas : AEMeasurable p μ₀ := by
    rw [hp_eq_fn]; exact (aemeasurable_exp_neg hΦ_meas).const_mul Z⁻¹
  have hq_meas : AEMeasurable q μ₀ := by
    rw [hq_eq_fn]; exact (aemeasurable_exp_neg hΦ'_meas).const_mul Z'⁻¹
  have hp_nn : 0 ≤ᵐ[μ₀] p := ae_of_all _ fun u ↦ by
    change 0 ≤ p u; rw [hp_eq_fn]; positivity
  have hq_nn : 0 ≤ᵐ[μ₀] q := ae_of_all _ fun u ↦ by
    change 0 ≤ q u; rw [hq_eq_fn]; positivity
  have hsq : paperHellingerDist (ProbabilityTheory.gibbsPosterior μ₀ Φ)
      (ProbabilityTheory.gibbsPosterior μ₀ Φ') ^ 2 =
      ProbabilityTheory.densityHellingerSq μ₀ p q := by
    rw [ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def,
      ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def]
    simp_rw [← ProbabilityTheory.gibbsDensity_def]
    exact sq_paperHellingerDist_withDensity_eq_densityHellingerSq hp_meas hq_meas hp_nn hq_nn
  let f : X → ℝ := fun u ↦ Real.exp (-Φ u / 2) - Real.exp (-Φ' u / 2)
  let g : X → ℝ := fun u ↦ Real.exp (-Φ' u / 2)
  have hexp_sq : ∀ (h : X → ℝ) u, Real.exp (-h u / 2) ^ 2 = Real.exp (-h u) := fun h u ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hf_int : Integrable (fun u ↦ f u ^ 2) μ₀ := by
    have hf_meas : AEStronglyMeasurable f μ₀ :=
      (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
        hΦ_meas.aestronglyMeasurable).sub
        (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
          hΦ'_meas.aestronglyMeasurable)
    refine ((hL.add hL').const_mul 2).mono' (hf_meas.pow 2) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have hsq2 : f u ^ 2 ≤ 2 * (Real.exp (-Φ u / 2) ^ 2 + Real.exp (-Φ' u / 2) ^ 2) := by
      dsimp only [f]; nlinarith [sq_nonneg (Real.exp (-Φ u / 2) + Real.exp (-Φ' u / 2))]
    linarith [hexp_sq Φ u, hexp_sq Φ' u]
  have hg_int : Integrable (fun u ↦ g u ^ 2) μ₀ :=
    hL'.congr (ae_of_all _ fun u ↦ (hexp_sq Φ' u).symm)
  have hpt : ∀ u : X, (√(p u) - √(q u)) ^ 2 ≤
      2 * (Z⁻¹ * f u ^ 2 + (1 / √Z - 1 / √Z') ^ 2 * g u ^ 2) := fun u ↦ by
    have hexp_half : ∀ r : ℝ, √(Real.exp (-r)) = Real.exp (-r / 2) := fun r ↦ by
      rw [← Real.sqrt_sq (Real.exp_nonneg (-r / 2)), ← Real.exp_nat_mul]; congr 2; ring
    have hp_eq : √(p u) = (1 / √Z) * Real.exp (-Φ u / 2) := by
      rw [hp_eq_fn, Real.sqrt_mul (inv_nonneg.mpr hZ.le), Real.sqrt_inv, hexp_half, one_div]
    have hq_eq : √(q u) = (1 / √Z') * Real.exp (-Φ' u / 2) := by
      rw [hq_eq_fn, Real.sqrt_mul (inv_nonneg.mpr hZ'.le), Real.sqrt_inv, hexp_half, one_div]
    rw [show √(p u) - √(q u) = (1 / √Z) * f u + (1 / √Z - 1 / √Z') * g u by
      rw [hp_eq, hq_eq]; dsimp only [f, g]; ring]
    have hsq_le : ((1 / √Z) * f u + (1 / √Z - 1 / √Z') * g u) ^ 2 ≤
        2 * (((1 / √Z) * f u) ^ 2 + ((1 / √Z - 1 / √Z') * g u) ^ 2) := by
      nlinarith [sq_nonneg ((1 / √Z) * f u - (1 / √Z - 1 / √Z') * g u)]
    refine hsq_le.trans_eq ?_
    rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hZ.le, one_div]
  have hrhs_int : Integrable
      (fun u ↦ 2 * (Z⁻¹ * f u ^ 2 + (1 / √Z - 1 / √Z') ^ 2 * g u ^ 2)) μ₀ := by
    simpa only [Pi.add_apply] using
      ((hf_int.const_mul Z⁻¹).add (hg_int.const_mul ((1 / √Z - 1 / √Z') ^ 2))).const_mul 2
  have hpq_int : Integrable (fun u ↦ (√(p u) - √(q u)) ^ 2) μ₀ := by
    refine hrhs_int.mono' (((Real.continuous_sqrt.comp_aestronglyMeasurable
      hp_meas.aestronglyMeasurable).sub (Real.continuous_sqrt.comp_aestronglyMeasurable
        hq_meas.aestronglyMeasurable)).pow 2) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt u
  have hint := integral_mono hpq_int hrhs_int hpt
  rw [integral_const_mul, integral_add (hf_int.const_mul Z⁻¹) (hg_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint
  have hg_eq : ∫ u, g u ^ 2 ∂μ₀ = Z' := by
    rw [show (fun u ↦ g u ^ 2) = fun u ↦ Real.exp (-Φ' u) from funext (hexp_sq Φ')]
    exact (ProbabilityTheory.gibbsPartition_eq_integral μ₀ Φ').symm
  have hZ_term : (1 / √Z - 1 / √Z') ^ 2 * Z' ≤ (Z - Z') ^ 2 / Z ^ 2 := by
    have hsZ : √Z ≠ 0 := (Real.sqrt_pos.mpr hZ).ne'
    have hsZ' : √Z' ≠ 0 := (Real.sqrt_pos.mpr hZ').ne'
    have hsqZ : √Z ^ 2 = Z := Real.sq_sqrt hZ.le
    have hsqZ' : √Z' ^ 2 = Z' := Real.sq_sqrt hZ'.le
    have heq1 : (1 / √Z - 1 / √Z') ^ 2 * Z' = (√Z' - √Z) ^ 2 / Z := by
      calc (1 / √Z - 1 / √Z') ^ 2 * Z'
          = ((√Z' - √Z) / (√Z * √Z')) ^ 2 * √Z' ^ 2 := by rw [hsqZ']; field_simp [hsZ, hsZ']
        _ = (√Z' - √Z) ^ 2 / √Z ^ 2 := by field_simp [hsZ, hsZ']
        _ = (√Z' - √Z) ^ 2 / Z := by rw [hsqZ]
    have hle1 : |√Z' - √Z| ≤ |Z - Z'| / √Z := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hZ)]
      calc |√Z' - √Z| * √Z ≤ |√Z' - √Z| * (√Z' + √Z) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_pos.mpr hZ']) (abs_nonneg _)
        _ = |(√Z' - √Z) * (√Z' + √Z)| := by
            rw [abs_mul, abs_of_pos (add_pos (Real.sqrt_pos.mpr hZ') (Real.sqrt_pos.mpr hZ))]
        _ = |Z - Z'| := by rw [show (√Z' - √Z) * (√Z' + √Z) = Z' - Z by nlinarith, abs_sub_comm]
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hle1 2
    rw [sq_abs, div_pow, sq_abs, hsqZ] at hsq1
    rw [heq1, div_le_div_iff₀ hZ (sq_pos_of_pos hZ)]
    calc (√Z' - √Z) ^ 2 * Z ^ 2 ≤ ((Z - Z') ^ 2 / Z) * Z ^ 2 :=
          mul_le_mul_of_nonneg_right hsq1 (sq_nonneg Z)
      _ = (Z - Z') ^ 2 * Z := by field_simp [hZ.ne']
  rw [hsq, ProbabilityTheory.densityHellingerSq_def]
  calc (1 / 2) * ∫ u, (√(p u) - √(q u)) ^ 2 ∂μ₀
      ≤ (1 / 2) * (2 * (Z⁻¹ * ∫ u, f u ^ 2 ∂μ₀ + (1 / √Z - 1 / √Z') ^ 2 * ∫ u, g u ^ 2 ∂μ₀)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = Z⁻¹ * ∫ u, f u ^ 2 ∂μ₀ + (1 / √Z - 1 / √Z') ^ 2 * Z' := by rw [hg_eq]; ring
    _ ≤ Z⁻¹ * ∫ u, f u ^ 2 ∂μ₀ + (Z - Z') ^ 2 / Z ^ 2 := add_le_add_right hZ_term _

/-- Reusable $L^2$-potential Hellinger stability bound for `gibbsPosterior`:
`d_Hell(μ_Φ, μ_{Φ'}) ≤ (√Z)⁻¹ * √(∫ (exp(-Φ/2) - exp(-Φ'/2))² dμ₀) + |Z - Z'| / Z`. -/
theorem paperHellingerDist_gibbsPosterior_le_of_l2 {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {Φ Φ' : X → ℝ}
    (hΦ_meas : AEMeasurable Φ μ₀) (hΦ'_meas : AEMeasurable Φ' μ₀)
    (hL : Integrable (fun u ↦ Real.exp (-Φ u)) μ₀)
    (hL' : Integrable (fun u ↦ Real.exp (-Φ' u)) μ₀) :
    paperHellingerDist (ProbabilityTheory.gibbsPosterior μ₀ Φ)
        (ProbabilityTheory.gibbsPosterior μ₀ Φ') ≤
      (√(ProbabilityTheory.gibbsPartition μ₀ Φ))⁻¹ *
          √(∫ u, (Real.exp (-Φ u / 2) - Real.exp (-Φ' u / 2)) ^ 2 ∂μ₀) +
        |ProbabilityTheory.gibbsPartition μ₀ Φ - ProbabilityTheory.gibbsPartition μ₀ Φ'| /
          ProbabilityTheory.gibbsPartition μ₀ Φ := by
  have hZ := ProbabilityTheory.gibbsPartition_pos hL
  have hsq := Real.sqrt_le_sqrt
    (sq_paperHellingerDist_gibbsPosterior_le hΦ_meas hΦ'_meas hL hL')
  rw [Real.sqrt_sq (paperHellingerDist_nonneg _ _)] at hsq
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := fun a b ha hb ↦
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sq_sqrt ha, Real.sq_sqrt hb]⟩
  refine hsq.trans ((hsqrt_add _ _ (by positivity) (by positivity)).trans_eq ?_)
  rw [Real.sqrt_mul (inv_nonneg.mpr hZ.le), Real.sqrt_inv,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hZ.le]

/-- Pointwise a.e. forward-map convergence `G_n u → G u` implies `paperHellingerDist` convergence
of covariance-weighted Gaussian-misfit posteriors (`Γ.PosDef`). -/
theorem hellinger_tendsto_of_pointwise_tendsto_covMisfitPotential {X : Type*} {J : ℕ}
    [MeasurableSpace X] {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin J))
    {G : X → EuclideanSpace ℝ (Fin J)} {G_n : ℕ → X → EuclideanSpace ℝ (Fin J)}
    (hG : AEMeasurable G μ₀) (hGn : ∀ n, AEMeasurable (G_n n) μ₀)
    (hconv : ∀ᵐ u ∂μ₀, Tendsto (fun n ↦ G_n n u) atTop (𝓝 (G u))) :
    Tendsto (fun n ↦ paperHellingerDist
      (ProbabilityTheory.gibbsPosterior μ₀ (covMisfitPotential Γ (G_n n) y))
      (ProbabilityTheory.gibbsPosterior μ₀ (covMisfitPotential Γ G y))) atTop (𝓝 0) := by
  have hΦ_meas := aemeasurable_covMisfitPotential Γ y hG
  have hΦn_meas := fun n ↦ aemeasurable_covMisfitPotential Γ y (hGn n)
  have hL := integrable_exp_neg_covMisfitPotential hΓ y hG
  have hLn := fun n ↦ integrable_exp_neg_covMisfitPotential hΓ y (hGn n)
  have hL_cont : Continuous (Matrix.toEuclideanLin Γ⁻¹) :=
    (Matrix.toEuclideanLin Γ⁻¹).continuous_of_finiteDimensional
  have hq_cont : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦
      (1 / 2 : ℝ) * inner ℝ (y - z) (Matrix.toEuclideanLin Γ⁻¹ (y - z))) :=
    continuous_const.mul ((continuous_const.sub continuous_id).inner
      (hL_cont.comp (continuous_const.sub continuous_id)))
  have hΦ_conv : ∀ᵐ u ∂μ₀, Tendsto (fun n ↦ covMisfitPotential Γ (G_n n) y u) atTop
      (𝓝 (covMisfitPotential Γ G y u)) :=
    hconv.mono fun u hu ↦ by
      simpa only [covMisfitPotential_def, Function.comp_def] using
        hq_cont.continuousAt.tendsto.comp hu
  have hZ_lim : Tendsto
      (fun n ↦ ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ (G_n n) y))
      atTop (𝓝 (ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y))) := by
    simp_rw [ProbabilityTheory.gibbsPartition_eq_integral]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (aemeasurable_exp_neg (hΦn_meas n)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        exact covMisfitPotential_nonneg_of_posDef hΓ (G_n n) y u)
      (hΦ_conv.mono fun u hu ↦ Real.continuous_exp.continuousAt.tendsto.comp hu.neg)
  have hI_lim : Tendsto (fun n ↦ ∫ u, (Real.exp (-covMisfitPotential Γ G y u / 2) -
      Real.exp (-covMisfitPotential Γ (G_n n) y u / 2)) ^ 2 ∂μ₀) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ₀ by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun u ↦ ?_) ?_
    · exact ((Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2))
        (by fun_prop) hΦ_meas.aestronglyMeasurable).sub
        (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2)) (by fun_prop)
          (hΦn_meas n).aestronglyMeasurable)).pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : Real.exp (-covMisfitPotential Γ G y u / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [covMisfitPotential_nonneg_of_posDef hΓ G y u])
      have h2 : Real.exp (-covMisfitPotential Γ (G_n n) y u / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [covMisfitPotential_nonneg_of_posDef hΓ (G_n n) y u])
      nlinarith [Real.exp_pos (-covMisfitPotential Γ G y u / 2),
        Real.exp_pos (-covMisfitPotential Γ (G_n n) y u / 2)]
    · filter_upwards [hΦ_conv] with u hu
      have hlim := Real.continuous_exp.continuousAt.tendsto.comp (hu.neg.div_const 2)
      simpa only [Function.comp_def, sub_self, sq, mul_zero] using
        ((tendsto_const_nhds (x := Real.exp (-covMisfitPotential Γ G y u / 2))).sub hlim).pow 2
  have hbound_lim : Tendsto (fun n ↦
      (√(ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y)))⁻¹ *
          √(∫ u, (Real.exp (-covMisfitPotential Γ G y u / 2) -
            Real.exp (-covMisfitPotential Γ (G_n n) y u / 2)) ^ 2 ∂μ₀) +
        |ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y) -
            ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ (G_n n) y)| /
          ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ √(∫ u, (Real.exp (-covMisfitPotential Γ G y u / 2) -
        Real.exp (-covMisfitPotential Γ (G_n n) y u / 2)) ^ 2 ∂μ₀)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hI_lim
    have h2 : Tendsto (fun n ↦ |ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y) -
        ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ (G_n n) y)|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using
        ((tendsto_const_nhds
          (x := ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y))).sub hZ_lim).abs
    simpa only [mul_zero, zero_div, add_zero] using (h1.const_mul _).add (h2.div_const _)
  refine squeeze_zero (fun n ↦ paperHellingerDist_nonneg _ _) (fun n ↦ ?_) hbound_lim
  rw [paperHellingerDist_comm]
  exact paperHellingerDist_gibbsPosterior_le_of_l2 hΦ_meas (hΦn_meas n) hL (hLn n)

/-- Pointwise a.e. forward-map convergence `G_n u → G u` implies `paperHellingerDist` convergence
of isotropic Gaussian-misfit posteriors (`γ ≠ 0`). -/
theorem hellinger_tendsto_of_pointwise_tendsto_gaussianMisfit {X : Type*} {J : ℕ}
    [MeasurableSpace X] {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : γ ≠ 0)
    (y : EuclideanSpace ℝ (Fin J)) {G : X → EuclideanSpace ℝ (Fin J)}
    {G_n : ℕ → X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀)
    (hGn : ∀ n, AEMeasurable (G_n n) μ₀)
    (hconv : ∀ᵐ u ∂μ₀, Tendsto (fun n ↦ G_n n u) atTop (𝓝 (G u))) :
    Tendsto (fun n ↦ paperHellingerDist
      (ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y))
      (ProbabilityTheory.gibbsPosterior μ₀
        (ProbabilityTheory.gaussianMisfitPotential γ G y))) atTop (𝓝 0) := by
  have hΓ : ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hγ)
  refine (hellinger_tendsto_of_pointwise_tendsto_covMisfitPotential hΓ y hG hGn hconv).congr
    fun n ↦ ?_
  have h1 : covMisfitPotential ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)) (G_n n) y =
      ProbabilityTheory.gaussianMisfitPotential γ (G_n n) y :=
    funext (covMisfitPotential_smul_one_eq_gaussianMisfitPotential hγ (G_n n) y)
  have h2 : covMisfitPotential ((γ ^ 2) • (1 : Matrix (Fin J) (Fin J) ℝ)) G y =
      ProbabilityTheory.gaussianMisfitPotential γ G y :=
    funext (covMisfitPotential_smul_one_eq_gaussianMisfitPotential hγ G y)
  rw [h1, h2]

/-- **Well-posedness of finite-data Gaussian Bayesian inverse problems (`\label{t:wpBay}`)**:
for a `μ₀`-measurable forward map `G : X → EuclideanSpace ℝ (Fin J)` and SPD noise covariance `Γ`,
the posterior `gibbsPosterior μ₀ (covMisfitPotential Γ G y)` is well-defined (`0 < Z ≤ 1` and a
probability measure) and continuous in `paperHellingerDist` as `y_k → y`. -/
theorem hellinger_tendsto_covMisfitPotential {X : Type*} {J : ℕ} [MeasurableSpace X]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀] {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.PosDef)
    {G : X → EuclideanSpace ℝ (Fin J)} (hG : AEMeasurable G μ₀)
    (y : EuclideanSpace ℝ (Fin J)) {y_k : ℕ → EuclideanSpace ℝ (Fin J)}
    (hy : Tendsto y_k atTop (𝓝 y)) :
    (0 < ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y) ∧
        ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y) ≤ 1) ∧
      IsProbabilityMeasure (ProbabilityTheory.gibbsPosterior μ₀ (covMisfitPotential Γ G y)) ∧
      Tendsto (fun k ↦ paperHellingerDist
        (ProbabilityTheory.gibbsPosterior μ₀ (covMisfitPotential Γ G y))
        (ProbabilityTheory.gibbsPosterior μ₀ (covMisfitPotential Γ G (y_k k)))) atTop (𝓝 0) := by
  have hL := integrable_exp_neg_covMisfitPotential hΓ y hG
  have hZ_pos := ProbabilityTheory.gibbsPartition_pos hL
  have hZ_le_one : ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y) ≤ 1 := by
    rw [ProbabilityTheory.gibbsPartition_eq_integral]
    calc ∫ u, Real.exp (-covMisfitPotential Γ G y u) ∂μ₀
        ≤ ∫ _ : X, (1 : ℝ) ∂μ₀ := integral_mono hL (integrable_const 1) fun u ↦
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (covMisfitPotential_nonneg_of_posDef hΓ G y u))
      _ = 1 := by simp
  have hprob := ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hL
  have heq : ∀ k, covMisfitPotential Γ G (y_k k) =
      covMisfitPotential Γ (fun u ↦ G u + (y - y_k k)) y := fun k ↦ funext fun u ↦ by
    simp only [covMisfitPotential_apply, show y - (G u + (y - y_k k)) = y_k k - G u by abel]
  have hlim := hellinger_tendsto_of_pointwise_tendsto_covMisfitPotential hΓ y hG
    (fun k ↦ hG.add_const (y - y_k k))
    (ae_of_all _ fun u ↦ show Tendsto (fun k ↦ G u + (y - y_k k)) atTop (𝓝 (G u)) from by
      simpa only [sub_self, add_zero] using
        (tendsto_const_nhds (x := G u)).add ((tendsto_const_nhds (x := y)).sub hy))
  refine ⟨⟨hZ_pos, hZ_le_one⟩, hprob, hlim.congr fun k ↦ ?_⟩
  rw [paperHellingerDist_comm, heq k]

/-- **Exponential-moment Hellinger convergence rate (`\label{thm:app_gen}`)**:
if `‖G u - G_n n u‖ ≤ M ‖u‖ * ψ n` with `M r ≥ 0`, `exp (M ‖·‖) ∈ L^1(μ₀)`, `0 ≤ ψ n`, and
`ψ n → 0` (repairing the `ψ(N) → ∞` typo at `main.tex:1126`), then there exists `C > 0` such that
`paperHellingerDist μ (μ_n n) ≤ C * ψ n` for all sufficiently large `n`. -/
theorem hellinger_rate_covMisfitPotential_of_expMoment {X : Type*} {J : ℕ}
    [NormedAddCommGroup X] [MeasurableSpace X] {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ (Fin J))
    {G : X → EuclideanSpace ℝ (Fin J)} {G_n : ℕ → X → EuclideanSpace ℝ (Fin J)}
    (hG : AEMeasurable G μ₀) (hGn : ∀ n, AEMeasurable (G_n n) μ₀)
    {M : ℝ → ℝ} (hM_nn : ∀ r ≥ 0, 0 ≤ M r)
    (hM_exp : Integrable (fun u : X ↦ Real.exp (M ‖u‖)) μ₀)
    {ψ : ℕ → ℝ} (hψ_nn : ∀ n, 0 ≤ ψ n) (hψ : Tendsto ψ atTop (𝓝 0))
    (hbound : ∀ n u, ‖G u - G_n n u‖ ≤ M ‖u‖ * ψ n) :
    ∃ C > 0, ∀ᶠ n in atTop, paperHellingerDist
      (ProbabilityTheory.gibbsPosterior μ₀ (covMisfitPotential Γ G y))
      (ProbabilityTheory.gibbsPosterior μ₀ (covMisfitPotential Γ (G_n n) y)) ≤ C * ψ n := by
  have hΦ_meas := aemeasurable_covMisfitPotential Γ y hG
  have hΦn_meas := fun n ↦ aemeasurable_covMisfitPotential Γ y (hGn n)
  have hL := integrable_exp_neg_covMisfitPotential hΓ y hG
  have hLn := fun n ↦ integrable_exp_neg_covMisfitPotential hΓ y (hGn n)
  have hM_meas : AEStronglyMeasurable (fun u : X ↦ M ‖u‖) μ₀ := by
    rw [show (fun u : X ↦ M ‖u‖) = fun u ↦ Real.log (Real.exp (M ‖u‖)) from
      funext fun _ ↦ (Real.log_exp _).symm]
    exact (Real.measurable_log.comp_aemeasurable
      hM_exp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hM_l1 : Integrable (fun u : X ↦ M ‖u‖) μ₀ := by
    refine hM_exp.mono' hM_meas (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hM_nn ‖u‖ (norm_nonneg u))]
    linarith [Real.add_one_le_exp (M ‖u‖)]
  have hM_l2 : Integrable (fun u : X ↦ (M ‖u‖) ^ 2) μ₀ := by
    refine (hM_exp.const_mul 2).mono' (hM_meas.pow 2) (ae_of_all _ fun u ↦ ?_)
    have hnn := hM_nn ‖u‖ (norm_nonneg u)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum := Real.sum_le_exp_of_nonneg hnn 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hMint_nn : 0 ≤ ∫ u, M ‖u‖ ∂μ₀ := integral_nonneg fun u ↦ hM_nn ‖u‖ (norm_nonneg u)
  obtain ⟨L₁, hL₁⟩ := lipschitzWith_exp_neg_quadForm hΓ.inv (c := 1 / 4) (by positivity)
  obtain ⟨L₂, hL₂⟩ := lipschitzWith_exp_neg_quadForm hΓ.inv (c := 1 / 2) (by positivity)
  let Z := ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ G y)
  let Z_n : ℕ → ℝ := fun n ↦ ProbabilityTheory.gibbsPartition μ₀ (covMisfitPotential Γ (G_n n) y)
  have hZ := ProbabilityTheory.gibbsPartition_pos hL
  have hZ_diff_le : ∀ n, |Z - Z_n n| ≤ (L₂ : ℝ) * (∫ u, M ‖u‖ ∂μ₀) * ψ n := fun n ↦ by
    have hpt : ∀ u, |Real.exp (-covMisfitPotential Γ G y u) -
        Real.exp (-covMisfitPotential Γ (G_n n) y u)| ≤ (L₂ : ℝ) * ψ n * M ‖u‖ := fun u ↦ by
      have heq1 : -covMisfitPotential Γ G y u =
          -(1 / 2 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u)) := by
        rw [covMisfitPotential_apply]; ring
      have heq2 : -covMisfitPotential Γ (G_n n) y u =
          -(1 / 2 : ℝ) * inner ℝ (y - G_n n u) (Matrix.toEuclideanLin Γ⁻¹ (y - G_n n u)) := by
        rw [covMisfitPotential_apply]; ring
      rw [heq1, heq2]
      have hdist := hL₂.dist_le_mul (y - G u) (y - G_n n u)
      rw [Real.dist_eq, dist_eq_norm, show (y - G u) - (y - G_n n u) = -(G u - G_n n u) by abel,
        norm_neg] at hdist
      exact hdist.trans ((mul_le_mul_of_nonneg_left (hbound n u) L₂.coe_nonneg).trans_eq (by ring))
    have hsub : Z - Z_n n = ∫ u, (Real.exp (-covMisfitPotential Γ G y u) -
        Real.exp (-covMisfitPotential Γ (G_n n) y u)) ∂μ₀ := by
      simp only [Z, Z_n, ProbabilityTheory.gibbsPartition_eq_integral, ← integral_sub hL (hLn n)]
    rw [hsub]
    calc |∫ u, (Real.exp (-covMisfitPotential Γ G y u) -
            Real.exp (-covMisfitPotential Γ (G_n n) y u)) ∂μ₀|
        ≤ ∫ u, |Real.exp (-covMisfitPotential Γ G y u) -
            Real.exp (-covMisfitPotential Γ (G_n n) y u)| ∂μ₀ := abs_integral_le_integral_abs
      _ ≤ ∫ u, (L₂ : ℝ) * ψ n * M ‖u‖ ∂μ₀ :=
          integral_mono (hL.sub (hLn n)).abs (hM_l1.const_mul _) hpt
      _ = (L₂ : ℝ) * (∫ u, M ‖u‖ ∂μ₀) * ψ n := by rw [integral_const_mul]; ring
  have hZ_lim : Tendsto Z_n atTop (𝓝 Z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hψ.const_mul ((L₂ : ℝ) * ∫ u, M ‖u‖ ∂μ₀))
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hZ_diff_le n
  have hZ_half : ∀ᶠ n in atTop, Z / 2 < Z_n n :=
    hZ_lim.eventually (Ioi_mem_nhds (half_lt_self hZ))
  let C : ℝ := (√(Z / 2))⁻¹ * (L₁ : ℝ) * √(∫ u, (M ‖u‖) ^ 2 ∂μ₀) +
    ((L₂ : ℝ) * ∫ u, M ‖u‖ ∂μ₀) / (Z / 2) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, hZ_half.mono fun n hn ↦ ?_⟩
  have hdiff_half : ∀ u, (Real.exp (-covMisfitPotential Γ (G_n n) y u / 2) -
      Real.exp (-covMisfitPotential Γ G y u / 2)) ^ 2 ≤ ((L₁ : ℝ) * ψ n) ^ 2 * (M ‖u‖) ^ 2 :=
    fun u ↦ by
      have heq1 : -covMisfitPotential Γ (G_n n) y u / 2 =
          -(1 / 4 : ℝ) * inner ℝ (y - G_n n u) (Matrix.toEuclideanLin Γ⁻¹ (y - G_n n u)) := by
        rw [covMisfitPotential_apply]; ring
      have heq2 : -covMisfitPotential Γ G y u / 2 =
          -(1 / 4 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u)) := by
        rw [covMisfitPotential_apply]; ring
      rw [heq1, heq2]
      have hdist := hL₁.dist_le_mul (y - G_n n u) (y - G u)
      rw [Real.dist_eq, dist_eq_norm, show (y - G_n n u) - (y - G u) = G u - G_n n u by abel]
        at hdist
      have hbd : |Real.exp (-(1 / 4 : ℝ) *
            inner ℝ (y - G_n n u) (Matrix.toEuclideanLin Γ⁻¹ (y - G_n n u))) -
          Real.exp (-(1 / 4 : ℝ) * inner ℝ (y - G u) (Matrix.toEuclideanLin Γ⁻¹ (y - G u)))| ≤
          (L₁ : ℝ) * ψ n * M ‖u‖ :=
        hdist.trans ((mul_le_mul_of_nonneg_left (hbound n u) L₁.coe_nonneg).trans_eq (by ring))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      rw [sq_abs] at hsq; exact hsq.trans_eq (by ring)
  have hI_le : √(∫ u, (Real.exp (-covMisfitPotential Γ (G_n n) y u / 2) -
      Real.exp (-covMisfitPotential Γ G y u / 2)) ^ 2 ∂μ₀) ≤
      (L₁ : ℝ) * √(∫ u, (M ‖u‖) ^ 2 ∂μ₀) * ψ n := by
    have hf_int : Integrable (fun u ↦ (Real.exp (-covMisfitPotential Γ (G_n n) y u / 2) -
        Real.exp (-covMisfitPotential Γ G y u / 2)) ^ 2) μ₀ := by
      refine (hM_l2.const_mul (((L₁ : ℝ) * ψ n) ^ 2)).mono' ?_ (ae_of_all _ fun u ↦ ?_)
      · exact ((Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2))
          (by fun_prop) (hΦn_meas n).aestronglyMeasurable).sub
          (Continuous.comp_aestronglyMeasurable (g := fun x : ℝ ↦ Real.exp (-x / 2))
            (by fun_prop) hΦ_meas.aestronglyMeasurable)).pow 2
      · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdiff_half u
    have hmono := integral_mono hf_int (hM_l2.const_mul (((L₁ : ℝ) * ψ n) ^ 2)) hdiff_half
    rw [integral_const_mul] at hmono
    have hsqrt := Real.sqrt_le_sqrt hmono
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg L₁.coe_nonneg (hψ_nn n))] at hsqrt
    exact hsqrt.trans_eq (by ring)
  have hmain := paperHellingerDist_gibbsPosterior_le_of_l2 (hΦn_meas n) hΦ_meas (hLn n) hL
  rw [paperHellingerDist_comm] at hmain
  have hsq_inv : (√(Z_n n))⁻¹ ≤ (√(Z / 2))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (half_pos hZ)) (Real.sqrt_le_sqrt hn.le)
  have hzn_div : |Z_n n - Z| / Z_n n ≤ ((L₂ : ℝ) * (∫ u, M ‖u‖ ∂μ₀) * ψ n) / (Z / 2) := by
    rw [abs_sub_comm]
    have hnum_nn : 0 ≤ (L₂ : ℝ) * (∫ u, M ‖u‖ ∂μ₀) * ψ n :=
      mul_nonneg (mul_nonneg L₂.coe_nonneg (integral_nonneg fun u ↦ hM_nn ‖u‖ (norm_nonneg u)))
        (hψ_nn n)
    exact div_le_div₀ hnum_nn (hZ_diff_le n) (half_pos hZ) hn.le
  have hC_ge : (√(Z / 2))⁻¹ * (L₁ : ℝ) * √(∫ u, (M ‖u‖) ^ 2 ∂μ₀) +
      ((L₂ : ℝ) * ∫ u, M ‖u‖ ∂μ₀) / (Z / 2) ≤ C := by dsimp only [C]; linarith
  calc paperHellingerDist (ProbabilityTheory.gibbsPosterior μ₀ (covMisfitPotential Γ G y))
        (ProbabilityTheory.gibbsPosterior μ₀ (covMisfitPotential Γ (G_n n) y))
      ≤ (√(Z_n n))⁻¹ * √(∫ u, (Real.exp (-covMisfitPotential Γ (G_n n) y u / 2) -
          Real.exp (-covMisfitPotential Γ G y u / 2)) ^ 2 ∂μ₀) + |Z_n n - Z| / Z_n n := hmain
    _ ≤ (√(Z / 2))⁻¹ * ((L₁ : ℝ) * √(∫ u, (M ‖u‖) ^ 2 ∂μ₀) * ψ n) +
        ((L₂ : ℝ) * (∫ u, M ‖u‖ ∂μ₀) * ψ n) / (Z / 2) :=
      add_le_add (mul_le_mul hsq_inv hI_le (Real.sqrt_nonneg _) (by positivity)) hzn_div
    _ = ((√(Z / 2))⁻¹ * (L₁ : ℝ) * √(∫ u, (M ‖u‖) ^ 2 ∂μ₀) +
        ((L₂ : ℝ) * ∫ u, M ‖u‖ ∂μ₀) / (Z / 2)) * ψ n := by ring
    _ ≤ C * ψ n := mul_le_mul_of_nonneg_right hC_ge (hψ_nn n)

end WellPosednessAndRates

end Papers.arxiv_2307_14536
