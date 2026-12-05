/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobst Ziebell, "$\theta$-splitting
   Densities and Reflection Positivity", arXiv:2308.01051, https://arxiv.org/abs/2308.01051v1,
   DOI: https://doi.org/10.1007/s11005-024-01799-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01051.ThetaModelSpaces

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Non-Vacuity Witnesses on `DistSpace d`, Schwartz Space, and Integer Lattice

Constructive non-degenerate intended-domain Gaussian, $\phi^4$, and lattice witnesses
demonstrating that all joint hypotheses of Theorem 3.5 (`thm:ReflectionPositivity`), Example 3.6,
Corollary 3.9, and Example 3.10 of Ziebell (*$\theta$-splitting Densities and Reflection
Positivity*, `arXiv:2308.01051v1`) are inhabited on non-degenerate measures in every spatial
dimension $d \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2308_01051.exists_nondegenerate_reflectionPositive_gaussian_distSpace`:
  concrete non-degenerate ($\mu \ne \delta_0$) $\theta$-invariant reflection positive centered
  Gaussian measure on $\mathcal{D}^*_\beta$ (Euclidean white noise).
* `Papers.arxiv_2308_01051.exists_nondegenerate_reflectionPositive_gaussian_schwartz`:
  concrete non-degenerate $\theta$-invariant reflection positive Gaussian measure on
  $\mathcal{S}(\mathbb{R}^{d+1})$ together with its nonzero reflection positive $\phi^4$ measure.
* `Papers.arxiv_2308_01051.intLattice`,
  `Papers.arxiv_2308_01051.exists_nondegenerate_reflectionPositive_lattice_model`: concrete
  non-degenerate $\theta$-invariant reflection positive Gaussian measure on the integer lattice
  configuration space $\mathbb{Z}^{d+1} \to \mathbb{R}$.

## Source correspondence

* Intended-domain inhabitation checks for Section 3 (Theorems 3.3 and 3.5, Example 3.6,
  Corollary 3.9, and Example 3.10) of `document.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_01051

open Complex Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ComplexConjugate ComplexOrder Distributions ENNReal Matrix Papers.arxiv_2308_01051
  SchwartzMap TestFunction Topology

/-- **Intended-domain non-vacuity on $\mathcal{D}^*_\beta$**: for every spatial dimension $d \in
\mathbb{N}$, there exists a non-degenerate ($\mu \ne \delta_0$) $\theta$-invariant reflection
positive centered Gaussian Borel measure $\mu$ on `DistSpace d` (specifically the Euclidean white
noise Gaussian measure with covariance $\|\phi\|_{L^2(\mathbb{R}^{d+1})}^2$). -/
theorem exists_nondegenerate_reflectionPositive_gaussian_distSpace (d : ℕ) :
    ∃ μ : Measure (DistSpace d),
      IsCenteredGaussian μ ∧
        μ ≠ Measure.dirac 0 ∧
        IsThetaInvariant μ ∧
        IsReflectionPositive μ ∧
        (∀ φ : TestSpace d,
          ∫ T : DistSpace d, (T φ) ^ 2 ∂μ = ∫ x : SpaceTime d, (φ x) ^ 2) := by
  have _ : IsNuclearSpace ℝ (TestSpace d) := TestFunction.isNuclearSpace ⊤
  let ιL2 : TestSpace d →L[ℝ] Lp ℝ 2 (volume : Measure (SpaceTime d)) :=
    (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure (SpaceTime d))).comp
      (TestFunction.toSchwartzRealCLM (E := SpaceTime d))
  let qWN : Seminorm ℝ (TestSpace d) :=
    (normSeminorm ℝ (Lp ℝ 2 (volume : Measure (SpaceTime d)))).comp ιL2.toLinearMap
  have hqWN_cont : Continuous qWN := continuous_norm.comp ιL2.continuous
  have hqWN_hilb : qWN.IsHilbert := fun φ ψ ↦ by
    change ‖ιL2 (φ + ψ)‖ * ‖ιL2 (φ + ψ)‖ + ‖ιL2 (φ - ψ)‖ * ‖ιL2 (φ - ψ)‖ =
      2 * (‖ιL2 φ‖ * ‖ιL2 φ‖ + ‖ιL2 ψ‖ * ‖ιL2 ψ‖)
    rw [map_add, map_sub]
    exact parallelogram_law_with_norm_mul ℝ (ιL2 φ) (ιL2 ψ)
  have hqWN_sq : ∀ φ : TestSpace d, qWN φ ^ 2 = ∫ x : SpaceTime d, (φ x) ^ 2 := fun φ ↦ by
    change ‖ιL2 φ‖ ^ 2 = ∫ x : SpaceTime d, (φ x) ^ 2
    dsimp only [ιL2, ContinuousLinearMap.comp_apply]
    rw [SchwartzMap.toLpCLM_apply]
    change ‖((TestFunction.toSchwartzRealCLM φ).memLp 2 volume).toLp
      (TestFunction.toSchwartzRealCLM φ)‖ ^ 2 = ∫ x : SpaceTime d, (φ x) ^ 2
    rw [MemLp.norm_toLp_sq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hev : (TestFunction.toSchwartzRealCLM φ) x = φ x :=
      TestFunction.toSchwartzRealCLM_apply φ x
    change ‖(TestFunction.toSchwartzRealCLM φ) x‖ ^ 2 = φ x ^ 2
    rw [Real.norm_eq_abs, sq_abs, hev]
  obtain ⟨μ, hμ_cg, hμ_char, hμ_sq⟩ :=
    exists_isCenteredGaussian_strongDual_of_isNuclearSpace hqWN_cont hqWN_hilb
  have hμ_sq' : ∀ φ : TestSpace d,
      ∫ T : DistSpace d, (T φ) ^ 2 ∂μ = ∫ x : SpaceTime d, (φ x) ^ 2 := fun φ ↦
    (hμ_sq φ).trans (hqWN_sq φ)
  have hμ_ne : μ ≠ Measure.dirac 0 := by
    intro hdirac
    obtain ⟨φ₀, -, hφ₀⟩ := TestFunction.exists_tsupport_subset_apply_eq
      (E := SpaceTime d) (Ω := ⊤) (n := ⊤) (x := 0) Filter.univ_mem (subset_refl _) (1 : ℝ)
    have hsq0 := hμ_sq' φ₀
    rw [hdirac] at hsq0
    have hdir0 : ∫ T : DistSpace d, (T φ₀) ^ 2 ∂(Measure.dirac 0) = 0 := by
      have hm : StronglyMeasurable (fun T : DistSpace d ↦ (T φ₀) ^ 2) :=
        ((continuous_eval_const φ₀).pow 2).measurable.stronglyMeasurable
      rw [integral_dirac' (fun T : DistSpace d ↦ (T φ₀) ^ 2) (0 : DistSpace d) hm]
      simp
    rw [hdir0] at hsq0
    have hpos : 0 < ∫ x : SpaceTime d, (φ₀ x) ^ 2 := by
      have hint : Integrable (fun x : SpaceTime d ↦ (φ₀ x) ^ 2) volume := by
        have hm := ((TestFunction.toSchwartzRealCLM φ₀).memLp 2 volume).integrable_norm_pow
          (by norm_num : 2 ≠ 0)
        refine hm.congr (ae_of_all _ fun x ↦ ?_)
        change ‖(TestFunction.toSchwartzRealCLM φ₀) x‖ ^ 2 = (φ₀ x) ^ 2
        rw [Real.norm_eq_abs, sq_abs, TestFunction.toSchwartzRealCLM_apply]
      have hne0 : (fun x : SpaceTime d ↦ (φ₀ x) ^ 2) 0 ≠ 0 := by
        change (φ₀ 0) ^ 2 ≠ 0
        rw [hφ₀]
        norm_num
      exact integral_pos_of_integrable_nonneg_ne_zero (φ₀.continuous.pow 2) hint
        (fun _ ↦ sq_nonneg _) hne0
    exact hpos.ne hsq0
  have hTheta : IsThetaInvariant μ := by
    let td : DistSpace d →L[ℝ] DistSpace d := (thetaDual d).toContinuousLinearMap
    refine ext_of_charFunStrongDual_eval fun φ ↦ ?_
    change charFunStrongDual (μ.map td) (StrongDual.evalCLM ℝ (TestSpace d) φ) =
      charFunStrongDual μ (StrongDual.evalCLM ℝ (TestSpace d) φ)
    rw [charFunStrongDual_map μ td (StrongDual.evalCLM ℝ (TestSpace d) φ)]
    have hcomp :
        (StrongDual.evalCLM ℝ (TestSpace d) φ).comp td =
          StrongDual.evalCLM ℝ (TestSpace d) (thetaTest d φ) := by
      ext T; rfl
    rw [hcomp, hμ_char (thetaTest d φ), hμ_char φ, hqWN_sq (thetaTest d φ), hqWN_sq φ]
    have hint_eq :
        ∫ x : SpaceTime d, (thetaTest d φ x) ^ 2 = ∫ x : SpaceTime d, (φ x) ^ 2 := by
      have hm := integral_map (timeReflectionCLE d).continuous.measurable.aemeasurable
        ((φ.continuous.pow 2).aestronglyMeasurable) (μ := (volume : Measure (SpaceTime d)))
      rw [measure_map_timeReflectionCLE] at hm
      calc
        ∫ x : SpaceTime d, (thetaTest d φ x) ^ 2
          = ∫ x : SpaceTime d, ((φ : SpaceTime d → ℝ) ^ 2) (timeReflectionCLE d x) := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            simp
        _ = ∫ y : SpaceTime d, (φ y) ^ 2 := hm.symm
    rw [hint_eq]
  have hRP : IsReflectionPositive μ := by
    rw [isReflectionPositive_iff_of_isCenteredGaussian_of_isThetaInvariant hTheta]
    intro φ
    have hpol :
        ∫ T : DistSpace d, T (inclPos d φ) * T (thetaTest d (inclPos d φ)) ∂μ = 0 := by
      have hmem1 : MemLp (fun T : DistSpace d ↦ T (inclPos d φ)) 2 μ :=
        IsGaussian.memLp_dual_of_opensMeasurableSpace μ
          (StrongDual.evalCLM ℝ (TestSpace d) (inclPos d φ)) 2 (by simp)
      have hmem2 : MemLp (fun T : DistSpace d ↦ T (thetaTest d (inclPos d φ))) 2 μ :=
        IsGaussian.memLp_dual_of_opensMeasurableSpace μ
          (StrongDual.evalCLM ℝ (TestSpace d) (thetaTest d (inclPos d φ))) 2 (by simp)
      have hint1 : Integrable (fun T : DistSpace d ↦ (T (inclPos d φ)) ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using hmem1.integrable_norm_pow (by norm_num)
      have hint2 : Integrable (fun T : DistSpace d ↦ (T (thetaTest d (inclPos d φ))) ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using hmem2.integrable_norm_pow (by norm_num)
      have hint12 : Integrable (fun T : DistSpace d ↦
          T (inclPos d φ) * T (thetaTest d (inclPos d φ))) μ :=
        memLp_one_iff_integrable.mp (show MemLp (fun T : DistSpace d ↦
          T (inclPos d φ) * T (thetaTest d (inclPos d φ))) 1 μ from hmem1.mul hmem2)
      have hsum_sq := hμ_sq' (inclPos d φ + thetaTest d (inclPos d φ))
      have hfun_lhs :
          (fun T : DistSpace d ↦ (T (inclPos d φ + thetaTest d (inclPos d φ))) ^ 2) =
            fun T ↦
              ((T (inclPos d φ)) ^ 2 +
                2 * (T (inclPos d φ) * T (thetaTest d (inclPos d φ)))) +
                (T (thetaTest d (inclPos d φ))) ^ 2 := funext fun T ↦ by
        rw [map_add]; ring
      have hadd_int : Integrable (fun T : DistSpace d ↦
          (T (inclPos d φ)) ^ 2 + 2 * (T (inclPos d φ) * T (thetaTest d (inclPos d φ)))) μ :=
        hint1.add (hint12.const_mul 2)
      rw [hfun_lhs, integral_add hadd_int hint2, integral_add hint1 (hint12.const_mul 2),
        integral_const_mul, hμ_sq' (inclPos d φ), hμ_sq' (thetaTest d (inclPos d φ))] at hsum_sq
      have hrhs :
          ∫ x : SpaceTime d, ((inclPos d φ + thetaTest d (inclPos d φ)) x) ^ 2 =
            (∫ x : SpaceTime d, (inclPos d φ x) ^ 2) +
              ∫ x : SpaceTime d, (thetaTest d (inclPos d φ) x) ^ 2 := by
        have hdisj_pt : ∀ x : SpaceTime d,
            ((inclPos d φ + thetaTest d (inclPos d φ)) x) ^ 2 =
              (inclPos d φ x) ^ 2 + (thetaTest d (inclPos d φ) x) ^ 2 := fun x ↦ by
          have h0 := thetaTest_inclPos_mul_eq_zero d φ φ x
          change (inclPos d φ x + thetaTest d (inclPos d φ) x) ^ 2 = _
          nlinarith
        simp_rw [hdisj_pt]
        have hi1 : Integrable (fun x : SpaceTime d ↦ (inclPos d φ x) ^ 2) volume := by
          have hm := ((TestFunction.toSchwartzRealCLM (inclPos d φ)).memLp 2
            volume).integrable_norm_pow (by norm_num : 2 ≠ 0)
          refine hm.congr (ae_of_all _ fun x ↦ ?_)
          change ‖(TestFunction.toSchwartzRealCLM (inclPos d φ)) x‖ ^ 2 = (inclPos d φ x) ^ 2
          rw [Real.norm_eq_abs, sq_abs, TestFunction.toSchwartzRealCLM_apply]
        have hi2 : Integrable (fun x : SpaceTime d ↦ (thetaTest d (inclPos d φ) x) ^ 2) volume := by
          have hm := ((TestFunction.toSchwartzRealCLM (thetaTest d (inclPos d φ))).memLp 2
            volume).integrable_norm_pow (by norm_num : 2 ≠ 0)
          refine hm.congr (ae_of_all _ fun x ↦ ?_)
          change ‖(TestFunction.toSchwartzRealCLM (thetaTest d (inclPos d φ))) x‖ ^ 2 =
            (thetaTest d (inclPos d φ) x) ^ 2
          rw [Real.norm_eq_abs, sq_abs, TestFunction.toSchwartzRealCLM_apply]
        exact integral_add hi1 hi2
      linarith
    rw [hpol]
  exact ⟨μ, hμ_cg, hμ_ne, hTheta, hRP, hμ_sq'⟩

/-- **Intended-domain non-vacuity on $\mathcal{S}(\mathbb{R}^{d+1})$**: for every spatial
dimension $d \in \mathbb{N}$ and $\lambda \ge 0$, there exists a non-degenerate centered Gaussian
Borel measure $\mu$ on $\mathcal{S}(\mathbb{R}^{d+1})$ whose distributional pushforward $j_* \mu$
is non-degenerate, $\theta$-invariant, and reflection positive, and whose $\phi^4$-tilted measure
$j_*(\exp[-\lambda \int \phi^4] \cdot \mu)$ is a nonzero reflection positive Borel measure on
$\mathcal{D}^*_\beta$. -/
theorem exists_nondegenerate_reflectionPositive_gaussian_schwartz (d : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃ μ : Measure 𝓢(SpaceTime d, ℝ),
      IsCenteredGaussian μ ∧
        μ.map (schwartzThetaModelSpace d).toDist ≠ Measure.dirac 0 ∧
        IsThetaInvariant (μ.map (schwartzThetaModelSpace d).toDist) ∧
        IsReflectionPositive (μ.map (schwartzThetaModelSpace d).toDist) ∧
        IsReflectionPositive
          ((μ.withDensity fun φ ↦ EReal.exp (phi4Interaction d lam φ)).map
            (schwartzThetaModelSpace d).toDist) ∧
        ((μ.withDensity fun φ ↦ EReal.exp (phi4Interaction d lam φ)).map
          (schwartzThetaModelSpace d).toDist) Set.univ ≠ 0 := by
  obtain ⟨χ₀, -, hχ₀⟩ := TestFunction.exists_tsupport_subset_apply_eq
    (E := SpaceTime d) (Ω := ⊤) (n := ⊤) (x := 0) Filter.univ_mem (subset_refl _) (1 : ℝ)
  let η : 𝓢(SpaceTime d, ℝ) :=
    TestFunction.toSchwartzRealCLM (χ₀ + thetaTest d χ₀)
  have hη_zero : η 0 = 2 := by
    dsimp only [η]
    rw [TestFunction.toSchwartzRealCLM_apply]
    change χ₀ 0 + thetaTest d χ₀ 0 = 2
    rw [thetaTest_apply]
    have h0 : timeReflectionCLE d 0 = 0 := map_zero _
    rw [h0, hχ₀]
    norm_num
  have hη_ne : η ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : 𝓢(SpaceTime d, ℝ) ↦ f 0) h
    simp [hη_zero] at h0
  have hη_theta : thetaSchwartz d η = η := by
    ext x
    rw [thetaSchwartz_apply]
    dsimp only [η]
    rw [TestFunction.toSchwartzRealCLM_apply, TestFunction.toSchwartzRealCLM_apply]
    simp [add_comm]
  let emb : ℝ →L[ℝ] 𝓢(SpaceTime d, ℝ) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) η
  have _ : IsCenteredGaussian (gaussianReal 0 1) := by
    refine isCenteredGaussian_iff.mpr ⟨inferInstance, fun L ↦ ?_⟩
    have hc : (L : ℝ → ℝ) = fun x ↦ L 1 * x := funext fun x ↦ by
      have h1 := L.map_smul x 1
      simpa [mul_comm] using h1
    rw [hc, integral_const_mul, integral_id_gaussianReal, mul_zero]
  let μ : Measure 𝓢(SpaceTime d, ℝ) := (gaussianReal 0 1).map emb
  have hμ_cg : IsCenteredGaussian μ := IsCenteredGaussian.map emb
  let ν : Measure (DistSpace d) := μ.map (schwartzThetaModelSpace d).toDist
  have _ : IsCenteredGaussian ν := IsCenteredGaussian.map (schwartzThetaModelSpace d).toDist
  have hν_eq : ν = (gaussianReal 0 1).map
      (((schwartzThetaModelSpace d).toDist).comp emb) :=
    Measure.map_map (schwartzThetaModelSpace d).toDist.continuous.measurable
      emb.continuous.measurable
  have hν_ne : ν ≠ Measure.dirac 0 := by
    intro hdirac
    have hinj := SchwartzMap.toTestFunctionDualCLM_injective (E := SpaceTime d) volume
    have hdist_ne : (schwartzThetaModelSpace d).toDist η ≠ 0 := fun h0 ↦ by
      rw [schwartzThetaModelSpace_toDist] at h0
      exact hη_ne (hinj (h0.trans (map_zero _).symm))
    obtain ⟨ψ, hψ_ne⟩ : ∃ ψ : TestSpace d, (schwartzThetaModelSpace d).toDist η ψ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdist_ne (ContinuousLinearMap.ext hall)
    have hsq : ∫ T : DistSpace d, (T ψ) ^ 2 ∂ν =
        ((schwartzThetaModelSpace d).toDist η ψ) ^ 2 := by
      have hae : AEStronglyMeasurable (fun T : DistSpace d ↦ (T ψ) ^ 2)
          ((gaussianReal 0 1).map (((schwartzThetaModelSpace d).toDist).comp emb)) :=
        ((continuous_eval_const ψ).pow 2).aestronglyMeasurable
      rw [hν_eq, integral_map (((schwartzThetaModelSpace d).toDist.comp
        emb).continuous.measurable.aemeasurable) hae]
      have hfun : (fun z : ℝ ↦ (((schwartzThetaModelSpace d).toDist.comp emb) z ψ) ^ 2) =
          fun z : ℝ ↦ ((schwartzThetaModelSpace d).toDist η ψ) ^ 2 * z ^ 2 := funext fun z ↦ by
        simp only [ContinuousLinearMap.comp_apply, emb, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_apply, smul_eq_mul]
        ring
      rw [hfun, integral_const_mul]
      have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
      have h1 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using hvar
      rw [h1, mul_one]
    rw [hdirac] at hsq
    have hdir0 : ∫ T : DistSpace d, (T ψ) ^ 2 ∂(Measure.dirac 0) = 0 := by
      have hm : StronglyMeasurable (fun T : DistSpace d ↦ (T ψ) ^ 2) :=
        ((continuous_eval_const ψ).pow 2).measurable.stronglyMeasurable
      rw [integral_dirac' (fun T : DistSpace d ↦ (T ψ) ^ 2) (0 : DistSpace d) hm]
      simp
    rw [hdir0] at hsq
    exact pow_ne_zero 2 hψ_ne hsq.symm
  have hTheta : IsThetaInvariant ν := by
    let td : DistSpace d → DistSpace d := thetaDual d
    have htd : Measurable td := (thetaDual d : DistSpace d →L[ℝ] DistSpace d).continuous.measurable
    change ν.map td = ν
    rw [hν_eq, Measure.map_map htd
      (((schwartzThetaModelSpace d).toDist).comp emb).continuous.measurable]
    have hcomp :
        td ∘ (((schwartzThetaModelSpace d).toDist).comp emb) =
          (((schwartzThetaModelSpace d).toDist).comp emb) := by
      ext z ψ
      simp only [Function.comp_apply, td, ContinuousLinearMap.comp_apply, emb,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
      rw [show (schwartzThetaModelSpace d).toDist (z • η) =
        z • (schwartzThetaModelSpace d).toDist η from map_smul _ _ _]
      rw [show thetaDual d (z • (schwartzThetaModelSpace d).toDist η) =
        z • thetaDual d ((schwartzThetaModelSpace d).toDist η) from map_smul _ _ _]
      rw [(schwartzThetaModelSpace d).thetaDual_toDist, schwartzThetaModelSpace_theta]
      change (z • (schwartzThetaModelSpace d).toDist (thetaSchwartz d η)) ψ =
        (z • (schwartzThetaModelSpace d).toDist η) ψ
      rw [hη_theta]
    rw [hcomp]
  have hRP : IsReflectionPositive ν := by
    rw [isReflectionPositive_iff_of_isCenteredGaussian_of_isThetaInvariant hTheta]
    intro φ
    have hae : AEStronglyMeasurable
        (fun T : DistSpace d ↦ T (inclPos d φ) * T (thetaTest d (inclPos d φ)))
        ((gaussianReal 0 1).map (((schwartzThetaModelSpace d).toDist).comp emb)) :=
      ((continuous_eval_const (inclPos d φ)).mul
        (continuous_eval_const (thetaTest d (inclPos d φ)))).aestronglyMeasurable
    rw [hν_eq, integral_map (((schwartzThetaModelSpace d).toDist.comp
      emb).continuous.measurable.aemeasurable) hae]
    have hsame :
        (schwartzThetaModelSpace d).toDist η (thetaTest d (inclPos d φ)) =
          (schwartzThetaModelSpace d).toDist η (inclPos d φ) := by
      calc
        (schwartzThetaModelSpace d).toDist η (thetaTest d (inclPos d φ))
          = thetaDual d ((schwartzThetaModelSpace d).toDist η) (inclPos d φ) := rfl
        _ = (schwartzThetaModelSpace d).toDist (thetaSchwartz d η) (inclPos d φ) := by
          rw [(schwartzThetaModelSpace d).thetaDual_toDist, schwartzThetaModelSpace_theta]
        _ = (schwartzThetaModelSpace d).toDist η (inclPos d φ) := by rw [hη_theta]
    refine integral_nonneg fun z ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, emb, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
    rw [show (schwartzThetaModelSpace d).toDist (z • η) =
      z • (schwartzThetaModelSpace d).toDist η from map_smul _ _ _]
    change (z • (schwartzThetaModelSpace d).toDist η) (inclPos d φ) *
      (z • (schwartzThetaModelSpace d).toDist η) (thetaTest d (inclPos d φ)) ≥ 0
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hsame]
    exact mul_self_nonneg _
  have hRP_phi4 := isReflectionPositive_phi4_schwartz hTheta hRP hlam
  have hmass_ne :
      ((μ.withDensity fun φ ↦ EReal.exp (phi4Interaction d lam φ)).map
        (schwartzThetaModelSpace d).toDist) Set.univ ≠ 0 := by
    rw [Measure.map_apply (schwartzThetaModelSpace d).toDist.continuous.measurable
      MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hcont : Continuous (fun φ : 𝓢(SpaceTime d, ℝ) ↦
        EReal.exp (phi4Interaction d lam φ)) :=
      ENNReal.continuous_exp.comp (continuous_phi4Interaction d lam)
    intro hzero
    have hae_zero : (fun φ : 𝓢(SpaceTime d, ℝ) ↦
        EReal.exp (phi4Interaction d lam φ)) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff hcont.measurable).mp hzero
    have hprob_ne : μ Set.univ ≠ 0 := by simp
    obtain ⟨φ₁, hφ₁⟩ := hae_zero.exists
    have hpos : EReal.exp (phi4Interaction d lam φ₁) ≠ 0 := by
      rw [phi4Interaction_apply, ne_eq, EReal.exp_eq_zero_iff]
      exact EReal.coe_ne_bot _
    exact hpos hφ₁
  exact ⟨μ, hμ_cg, hν_ne, hTheta, hRP, hRP_phi4, hmass_ne⟩

/-- Standard integer lattice $\mathbb{Z}^{d+1} \subseteq \mathbb{R}^{d+1}$. -/
@[expose] def intLattice (d : ℕ) : Set (SpaceTime d) :=
  {x : SpaceTime d | ∀ i : Fin (d + 1), ∃ k : ℤ, x i = (k : ℝ)}

/-- The integer lattice $\mathbb{Z}^{d+1}$ is closed in $\mathbb{R}^{d+1}$. -/
lemma intLattice_isClosed (d : ℕ) : IsClosed (intLattice d) := by
  have heq : intLattice d =
      ⋂ i : Fin (d + 1), (fun x : SpaceTime d ↦ x i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x
    simp [intLattice, eq_comm]
  rw [heq]
  exact isClosed_iInter fun i ↦
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (PiLp.continuous_apply 2 _ i)

/-- The integer lattice $\mathbb{Z}^{d+1}$ is discrete in $\mathbb{R}^{d+1}$. -/
lemma intLattice_isDiscrete (d : ℕ) : IsDiscrete (intLattice d) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  refine ⟨Metric.ball x 1, Metric.isOpen_ball, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy_ball, hy_lat⟩
    ext i
    obtain ⟨kx, hkx⟩ := hx i
    obtain ⟨ky, hky⟩ := hy_lat i
    have hlt : |y i - x i| < 1 := by
      have hle : |y i - x i| ≤ ‖y - x‖ := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le (p := 2) (y - x) i
      exact hle.trans_lt (by simpa [dist_eq_norm] using hy_ball)
    have hint : |((ky - kx : ℤ) : ℝ)| < 1 := by
      simpa [hkx, hky] using hlt
    have hk_eq : ky - kx = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |ky - kx| := Int.one_le_abs hne
      have h1r : (1 : ℝ) ≤ |((ky - kx : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast h1
      linarith
    have heq : ky = kx := sub_eq_zero.mp hk_eq
    rw [hky, hkx, heq]
  · rintro rfl
    exact ⟨Metric.mem_ball_self one_pos, hx⟩

/-- Time reflection $\theta$ maps $\mathbb{Z}^{d+1}$ into itself. -/
lemma intLattice_mapsTo_timeReflectionCLE (d : ℕ) :
    MapsTo (timeReflectionCLE d) (intLattice d) (intLattice d) := by
  intro x hx i
  obtain ⟨k, hk⟩ := hx i
  by_cases hi : i = 0
  · subst hi
    refine ⟨-k, ?_⟩
    simp [hk]
  · refine ⟨k, ?_⟩
    simp [hi, hk]

/-- **Intended-domain non-vacuity on the integer lattice $\mathbb{Z}^{d+1}$**: for every
dimension $d \in \mathbb{N}$ and $\lambda \ge 0$, the integer-lattice configuration space
`intLattice d → ℝ` forms a Suslin $\theta$-model space carrying a non-degenerate centered
Gaussian measure whose distributional pushforward is non-degenerate, $\theta$-invariant, and
reflection positive, together with a nonzero $\theta$-splitting exponential tilt
$\exp[-\lambda (f(e_0)^4 + f(-e_0)^4)]$. -/
theorem exists_nondegenerate_reflectionPositive_lattice_model (d : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    let Λ := intLattice d
    let M := latticeThetaModelSpace Λ (intLattice_isClosed d) (intLattice_isDiscrete d)
      (intLattice_mapsTo_timeReflectionCLE d)
    let p₀ : SpaceTime d := EuclideanSpace.single 0 (1 : ℝ)
    have hp₀ : p₀ ∈ Λ := fun i ↦ by
      by_cases hi : i = 0
      · subst hi; exact ⟨1, by simp [p₀]⟩
      · exact ⟨0, by simp [p₀, hi]⟩
    let x₁ : Λ := ⟨p₀, hp₀⟩
    let x₂ : Λ := ⟨timeReflectionCLE d p₀, intLattice_mapsTo_timeReflectionCLE d hp₀⟩
    let F : (Λ → ℝ) → EReal := fun f ↦ ((-lam * (f x₁ ^ 4 + f x₂ ^ 4) : ℝ) : EReal)
    ∃ μ : Measure (Λ → ℝ),
      IsCenteredGaussian μ ∧
        μ.map M.toDist ≠ Measure.dirac 0 ∧
        IsThetaInvariant (μ.map M.toDist) ∧
        IsReflectionPositive (μ.map M.toDist) ∧
        IsThetaSplittingOn M F ∧
        IsReflectionPositive ((μ.withDensity fun f ↦ EReal.exp (F f)).map M.toDist) ∧
        ((μ.withDensity fun f ↦ EReal.exp (F f)).map M.toDist) Set.univ ≠ 0 := by
  classical
  let Λ := intLattice d
  let M := latticeThetaModelSpace Λ (intLattice_isClosed d) (intLattice_isDiscrete d)
    (intLattice_mapsTo_timeReflectionCLE d)
  let p₀ : SpaceTime d := EuclideanSpace.single 0 (1 : ℝ)
  have hp₀ : p₀ ∈ Λ := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; exact ⟨1, by simp [p₀]⟩
    · exact ⟨0, by simp [p₀, hi]⟩
  let x₁ : Λ := ⟨p₀, hp₀⟩
  let x₂ : Λ := ⟨timeReflectionCLE d p₀, intLattice_mapsTo_timeReflectionCLE d hp₀⟩
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ by
    have h0 := congrArg (fun x : Λ ↦ (x : SpaceTime d) 0) h
    simp [x₁, x₂, p₀] at h0
    linarith
  have hdist_ge : ∀ x : Λ, x ≠ x₁ → (1 : ℝ) ≤ dist (x : SpaceTime d) p₀ := fun x hx ↦ by
    have hne : (x : SpaceTime d) ≠ p₀ := fun h ↦ hx (Subtype.ext h)
    have hex : ∃ i : Fin (d + 1), (x : SpaceTime d) i ≠ p₀ i := by
      by_contra hall
      push Not at hall
      exact hne (PiLp.ext hall)
    obtain ⟨i, hi⟩ := hex
    obtain ⟨kx, hkx⟩ := x.2 i
    obtain ⟨kp, hkp⟩ := hp₀ i
    have hk_ne : kx ≠ kp := fun hk ↦ hi (by rw [hkx, hkp, hk])
    have hk1 : (1 : ℤ) ≤ |kx - kp| := Int.one_le_abs (sub_ne_zero.mpr hk_ne)
    have h1r : (1 : ℝ) ≤ |(x : SpaceTime d) i - p₀ i| := by
      have hle1 : (1 : ℝ) ≤ |((kx - kp : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast hk1
      simpa [hkx, hkp] using hle1
    have hle : |(x : SpaceTime d) i - p₀ i| ≤ ‖(x : SpaceTime d) - p₀‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using
        PiLp.norm_apply_le (p := 2) ((x : SpaceTime d) - p₀) i
    exact h1r.trans (hle.trans_eq (dist_eq_norm _ _).symm)
  let F : (Λ → ℝ) → EReal := fun f ↦ ((-lam * (f x₁ ^ 4 + f x₂ ^ 4) : ℝ) : EReal)
  have hcount : Λ.Countable :=
    (HereditarilyLindelofSpace.isLindelof Λ).countable_of_isDiscrete (intLattice_isDiscrete d)
  have _ : Countable Λ := hcount.to_subtype
  have _ : IsSuslinSpace (Λ → ℝ) := isSuslinSpace_latticeSpace Λ (intLattice_isDiscrete d)
  let e : Λ → ℝ := fun x ↦ if x = x₁ ∨ x = x₂ then 1 else 0
  let emb : ℝ →L[ℝ] (Λ → ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e
  have _ : IsCenteredGaussian (gaussianReal 0 1) := by
    refine isCenteredGaussian_iff.mpr ⟨inferInstance, fun L ↦ ?_⟩
    have hc : (L : ℝ → ℝ) = fun x ↦ L 1 * x := funext fun x ↦ by
      have h1 := L.map_smul x 1
      simpa [mul_comm] using h1
    rw [hc, integral_const_mul, integral_id_gaussianReal, mul_zero]
  let μ : Measure (Λ → ℝ) := (gaussianReal 0 1).map emb
  have hμ_cg : IsCenteredGaussian μ := IsCenteredGaussian.map emb
  let ν : Measure (DistSpace d) := μ.map M.toDist
  have _ : IsCenteredGaussian ν := IsCenteredGaussian.map M.toDist
  have hν_eq : ν = (gaussianReal 0 1).map (M.toDist.comp emb) :=
    Measure.map_map M.toDist.continuous.measurable emb.continuous.measurable
  have hMe_eval (ψ : TestSpace d) : M.toDist e ψ = ψ x₁.1 + ψ x₂.1 := by
    rw [latticeThetaModelSpace_toDist, latticeToDistCLM_apply]
    rw [tsum_eq_sum (s := {x₁, x₂})]
    · rw [Finset.sum_pair hx₁₂]
      simp [e]
    · intro x hx
      have hx1 : x ≠ x₁ := fun h ↦ hx (by simp [h])
      have hx2 : x ≠ x₂ := fun h ↦ hx (by simp [h])
      simp [e, hx1, hx2]
  have hν_ne : ν ≠ Measure.dirac 0 := by
    intro hdirac
    have hball_mem : Metric.ball p₀ (1 / 2 : ℝ) ∈ 𝓝 p₀ :=
      Metric.ball_mem_nhds p₀ (by norm_num)
    obtain ⟨ψ, hψ_supp, hψ⟩ := TestFunction.exists_tsupport_subset_apply_eq
      (E := SpaceTime d) (Ω := ⊤) (n := ⊤) (x := p₀) hball_mem (Set.subset_univ _) (1 : ℝ)
    have hψ_x₂ : ψ x₂.1 = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hlt : dist x₂.1 p₀ < 1 / 2 := Metric.mem_ball.mp (hψ_supp hmem)
      have hge := hdist_ge x₂ hx₁₂.symm
      linarith
    have hMe_ψ : M.toDist e ψ = 1 := by
      rw [hMe_eval, hψ, hψ_x₂, add_zero]
    have hsq : ∫ T : DistSpace d, (T ψ) ^ 2 ∂ν = (M.toDist e ψ) ^ 2 := by
      have hae : AEStronglyMeasurable (fun T : DistSpace d ↦ (T ψ) ^ 2)
          ((gaussianReal 0 1).map (M.toDist.comp emb)) :=
        ((continuous_eval_const ψ).pow 2).aestronglyMeasurable
      rw [hν_eq, integral_map (M.toDist.comp emb).continuous.measurable.aemeasurable hae]
      have hfun : (fun z : ℝ ↦ ((M.toDist.comp emb) z ψ) ^ 2) =
          fun z : ℝ ↦ (M.toDist e ψ) ^ 2 * z ^ 2 := funext fun z ↦ by
        simp only [ContinuousLinearMap.comp_apply, emb, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_apply, smul_eq_mul]
        ring
      rw [hfun, integral_const_mul]
      have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
      have h1 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using hvar
      rw [h1, mul_one]
    rw [hMe_ψ, one_pow, hdirac] at hsq
    have hdir0 : ∫ T : DistSpace d, (T ψ) ^ 2 ∂(Measure.dirac 0) = 0 := by
      have hm : StronglyMeasurable (fun T : DistSpace d ↦ (T ψ) ^ 2) :=
        ((continuous_eval_const ψ).pow 2).measurable.stronglyMeasurable
      rw [integral_dirac' (fun T : DistSpace d ↦ (T ψ) ^ 2) (0 : DistSpace d) hm]
      simp
    rw [hdir0] at hsq
    norm_num at hsq
  have hθe : M.theta e = e := by
    ext x
    rw [latticeThetaModelSpace_theta_apply]
    have hiff : (⟨timeReflectionCLE d x.1, intLattice_mapsTo_timeReflectionCLE d x.2⟩ : Λ) = x₁ ∨
        (⟨timeReflectionCLE d x.1, intLattice_mapsTo_timeReflectionCLE d x.2⟩ : Λ) = x₂ ↔
        x = x₁ ∨ x = x₂ := by
      constructor <;> rintro (h | h)
      · right
        apply Subtype.ext
        have hval := congrArg Subtype.val h
        have hself := congrArg (timeReflectionCLE d) hval
        simpa [x₁, x₂] using hself
      · left
        apply Subtype.ext
        have hval := congrArg Subtype.val h
        have hself := congrArg (timeReflectionCLE d) hval
        simpa [x₁, x₂] using hself
      · right
        exact Subtype.ext (congrArg (timeReflectionCLE d) (congrArg Subtype.val h))
      · left
        apply Subtype.ext
        have hval := congrArg Subtype.val h
        simpa [x₁, x₂] using congrArg (timeReflectionCLE d) hval
    simp only [e, hiff]
  have hTheta : IsThetaInvariant ν := by
    let td : DistSpace d → DistSpace d := thetaDual d
    have htd : Measurable td := (thetaDual d : DistSpace d →L[ℝ] DistSpace d).continuous.measurable
    change ν.map td = ν
    rw [hν_eq, Measure.map_map htd (M.toDist.comp emb).continuous.measurable]
    have hcomp : td ∘ (M.toDist.comp emb) = M.toDist.comp emb := by
      ext z ψ
      simp only [Function.comp_apply, td, ContinuousLinearMap.comp_apply, emb,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
      rw [show M.toDist (z • e) = z • M.toDist e from map_smul _ _ _,
        show thetaDual d (z • M.toDist e) = z • thetaDual d (M.toDist e) from map_smul _ _ _,
        M.thetaDual_toDist, hθe]
    rw [hcomp]
  have hRP : IsReflectionPositive ν := by
    rw [isReflectionPositive_iff_of_isCenteredGaussian_of_isThetaInvariant hTheta]
    intro φ
    have hae : AEStronglyMeasurable
        (fun T : DistSpace d ↦ T (inclPos d φ) * T (thetaTest d (inclPos d φ)))
        ((gaussianReal 0 1).map (M.toDist.comp emb)) :=
      ((continuous_eval_const (inclPos d φ)).mul
        (continuous_eval_const (thetaTest d (inclPos d φ)))).aestronglyMeasurable
    rw [hν_eq, integral_map (M.toDist.comp emb).continuous.measurable.aemeasurable hae]
    refine integral_nonneg fun z ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, emb, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
    rw [show M.toDist (z • e) = z • M.toDist e from map_smul _ _ _]
    have hval : (z • M.toDist e) (thetaTest d (inclPos d φ)) =
        (z • M.toDist e) (inclPos d φ) := by
      have heq : M.toDist e (thetaTest d (inclPos d φ)) = M.toDist e (inclPos d φ) := by
        calc
          M.toDist e (thetaTest d (inclPos d φ))
            = thetaDual d (M.toDist e) (inclPos d φ) := rfl
          _ = M.toDist (M.theta e) (inclPos d φ) := by rw [M.thetaDual_toDist]
          _ = M.toDist e (inclPos d φ) := by rw [hθe]
      simp [heq]
    rw [hval]
    exact mul_self_nonneg _
  have hF_meas : NullMeasurable F μ := by
    have hcont : Continuous F := continuous_coe_real_ereal.comp
      (continuous_const.mul (((continuous_apply x₁).pow 4).add ((continuous_apply x₂).pow 4)))
    exact hcont.measurable.nullMeasurable
  have hF_split : IsThetaSplittingOn M F := by
    let U : Set (SpaceTime d) := (posHalfSpace d : Set (SpaceTime d)) ∩ Metric.ball p₀ (1 / 2 : ℝ)
    have hU_open : IsOpen U := (posHalfSpace d).isOpen.inter Metric.isOpen_ball
    have hp₀_U : p₀ ∈ U := ⟨by simp [p₀], Metric.mem_ball_self (by norm_num)⟩
    obtain ⟨ψ₁, hψ₁_supp, hψ₁_eq⟩ := TestFunction.exists_tsupport_subset_apply_eq
      (E := SpaceTime d) (Ω := posHalfSpace d) (n := ⊤) (x := p₀)
      (hU_open.mem_nhds hp₀_U) (fun _ hx ↦ hx.1) (1 : ℝ)
    have hpi_eval (f : Λ → ℝ) : piPlus d (M.toDist f) ψ₁ = f x₁ := by
      rw [piPlus_apply, latticeThetaModelSpace_toDist, latticeToDistCLM_apply]
      rw [tsum_eq_single x₁]
      · rw [inclPos_apply, hψ₁_eq, mul_one]
      · intro x hx
        have h0 : inclPos d ψ₁ x.1 = 0 := by
          rw [inclPos_apply]
          refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
          have hlt : dist x.1 p₀ < 1 / 2 := Metric.mem_ball.mp (hψ₁_supp hmem).2
          have hge := hdist_ge x hx
          linarith
        rw [h0, mul_zero]
    let gRaw : (Λ → ℝ) → EReal := fun f ↦ ((-lam * f x₁ ^ 4 : ℝ) : EReal)
    have hgRaw_wellDef : ∀ f₁ f₂ : Λ → ℝ,
        M.piPlusQuotient f₁ = M.piPlusQuotient f₂ → gRaw f₁ = gRaw f₂ := fun f₁ f₂ hq ↦ by
      have hpi := M.piPlusQuotient_eq_iff.mp hq
      have hfx : f₁ x₁ = f₂ x₁ := by
        rw [← hpi_eval f₁, ← hpi_eval f₂, hpi]
      simp [gRaw, hfx]
    let G : M.PosQuotient → EReal :=
      Quotient.lift gRaw fun f₁ f₂ hrel ↦
        hgRaw_wellDef f₁ f₂ ((Submodule.Quotient.eq M.posKerSubmodule).mpr (by
          simpa [Submodule.quotientRel_def] using hrel))
    refine ⟨G, fun f ↦ ?_⟩
    change F f = gRaw f + gRaw (M.theta f)
    have hθ_x1 : M.theta f x₁ = f x₂ := by
      rw [latticeThetaModelSpace_theta_apply]
    dsimp only [F, gRaw]
    rw [← EReal.coe_add, hθ_x1]
    congr 1
    ring
  have hF_int : ∫⁻ f, EReal.exp (F f) ∂μ < ∞ := by
    have hle : ∀ f : Λ → ℝ, EReal.exp (F f) ≤ 1 := fun f ↦ by
      rw [EReal.exp_le_one_iff]
      dsimp only [F]
      rw [EReal.coe_nonpos]
      have hnn : 0 ≤ f x₁ ^ 4 + f x₂ ^ 4 := by positivity
      nlinarith
    calc
      ∫⁻ f, EReal.exp (F f) ∂μ ≤ ∫⁻ _ : Λ → ℝ, (1 : ℝ≥0∞) ∂μ := lintegral_mono hle
      _ = μ Set.univ := by simp
      _ < ∞ := measure_lt_top μ Set.univ
  have hRP_tilt := isReflectionPositive_map_withDensity_exp_of_isThetaSplittingOn
    M hTheta hRP hF_meas hF_split hF_int
  have hmass_ne : ((μ.withDensity fun f ↦ EReal.exp (F f)).map M.toDist) Set.univ ≠ 0 := by
    rw [Measure.map_apply M.toDist.continuous.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcont : Continuous (fun f : Λ → ℝ ↦ EReal.exp (F f)) :=
      ENNReal.continuous_exp.comp (continuous_coe_real_ereal.comp
        (continuous_const.mul (((continuous_apply x₁).pow 4).add ((continuous_apply x₂).pow 4))))
    intro hzero
    have hae_zero : (fun f : Λ → ℝ ↦ EReal.exp (F f)) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff hcont.measurable).mp hzero
    obtain ⟨f₁, hf₁⟩ := hae_zero.exists
    have hpos : EReal.exp (F f₁) ≠ 0 := by
      dsimp only [F]
      rw [ne_eq, EReal.exp_eq_zero_iff]
      exact EReal.coe_ne_bot _
    exact hpos hf₁
  exact ⟨μ, hμ_cg, hν_ne, hTheta, hRP, hF_split, hRP_tilt, hmass_ne⟩

end Papers.arxiv_2308_01051
