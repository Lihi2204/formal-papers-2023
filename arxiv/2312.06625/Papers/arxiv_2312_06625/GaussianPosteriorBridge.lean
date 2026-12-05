module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v1), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2312_06625.VectorOptimalRecovery

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Gaussian Process Posterior Mean Bridge to RKHS Optimal Recovery

This module formalizes the exact Bayesian-optimization correspondence between Gaussian process
posterior conditional expectations and reproducing kernel Hilbert space (RKHS) optimal recovery
interpolants from Section 2 of Guo, Mou, Yang, and Zhou, "Decoding Mean Field Games from
Population and Environment Observations By Gaussian Processes" (`arXiv:2312.06625v1`), under
standard Lean axioms.

## Main declarations

* `condExp_eq_dotProduct_mulVec_of_hasGaussianLaw`: centered jointly Gaussian conditional
  expectation `E[Y | \sigma(Z)] = k_Y \cdot K_{ZZ}^{-1} Z` almost surely.
* `condExp_eq_dualInterpolant_of_hasGaussianLaw`: scalar posterior mean equals `dualInterpolant`
  for general dual linear functional observations (`\eqref{goprs}`).
* `condExp_eq_kernelInterpolant_of_isGaussianProcess`: pointwise Gaussian process posterior mean
  equals `RKHS.kernelInterpolant` (`\eqref{fpexpt}`, `\eqref{gprorp}`).
* `condExp_eq_diagProductInterpolant`: vector-valued independent-channel posterior mean for
  pointwise observations.
* `condExp_eq_diagProductInterpolant_of_dual`: vector-valued independent-channel posterior mean
  for general dual functional observations `[\Phi, \boldsymbol{f}] = \boldsymbol{Y}`
  (`\eqref{reprefmlve}`).

## Source correspondence

* Subsection `\ref{sub:GPR:DM}` (`\eqref{fptst}`, `\eqref{fpexpt}`, `\eqref{gprorp}`,
  `\eqref{goprs}`): `condExp_eq_dualInterpolant_of_hasGaussianLaw`,
  `condExp_eq_kernelInterpolant_of_isGaussianProcess`.
* Subsection `\ref{sub:GPR:LM}` (`\eqref{reprefmlve}`): `condExp_eq_diagProductInterpolant`,
  `condExp_eq_diagProductInterpolant_of_dual`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped InnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2312_06625

private lemma gp_kernel_one_symm {X U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [RKHS ℝ U X ℝ] (x y : X) :
    RKHS.kernel U x y 1 = RKHS.kernel U y x 1 := by
  have h1 : RKHS.kernel U x y 1 = ⟪RKHS.scalarKer U x, RKHS.scalarKer U y⟫_ℝ := by
    rw [RKHS.inner_scalarKer_left, RKHS.scalarKer_apply]
  have h2 : RKHS.kernel U y x 1 = ⟪RKHS.scalarKer U y, RKHS.scalarKer U x⟫_ℝ := by
    rw [RKHS.inner_scalarKer_left, RKHS.scalarKer_apply]
  rw [h1, h2, real_inner_comm]

section GaussianBridge

variable {Ω X ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι] [DecidableEq ι]

/-- General Gaussian conditional expectation formula: for a centered jointly Gaussian pair
`(Y, Z)` with measurable `Z`, positive-definite observation covariance `KZZ`, and
cross-covariance `kY`, the conditional expectation `P[Y | \sigma(Z)]` equals
`kY \cdot KZZ^{-1} Z` almost surely. -/
theorem condExp_eq_dotProduct_mulVec_of_hasGaussianLaw
    {Y : Ω → ℝ} {Z : ι → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hYZ : HasGaussianLaw (fun ω ↦ (Y ω, fun i ↦ Z i ω)) P)
    (hY_mean : ∫ ω, Y ω ∂P = 0) (hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {KZZ : Matrix ι ι ℝ} (hKZZ_cov : ∀ i j, cov[Z i, Z j; P] = KZZ i j)
    (hKZZ_pd : KZZ.PosDef) {kY : ι → ℝ} (hkY_cov : ∀ i, cov[Y, Z i; P] = kY i) :
    P[Y | MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance] =ᵐ[P]
      fun ω ↦ kY ⬝ᵥ (KZZ⁻¹ *ᵥ (fun i ↦ Z i ω)) := by
  have hP_prob : IsProbabilityMeasure P := hYZ.isProbabilityMeasure
  have hmZ : MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr hZ_meas).comap_le
  have hY_mem : MemLp Y 2 P := hYZ.fst.memLp_two
  have hY_int : Integrable Y P := hYZ.fst.integrable
  have hZ_mem : ∀ i, MemLp (Z i) 2 P := fun i ↦ (hYZ.snd.eval i).memLp_two
  have hZ_int : ∀ i, Integrable (Z i) P := fun i ↦ (hYZ.snd.eval i).integrable
  let w : ι → ℝ := KZZ⁻¹ *ᵥ kY
  let g : Ω → ℝ := fun ω ↦ kY ⬝ᵥ (KZZ⁻¹ *ᵥ (fun i ↦ Z i ω))
  let R : Ω → ℝ := fun ω ↦ Y ω - ∑ i, w i * Z i ω
  have hKZZ_symm : KZZᵀ = KZZ := by simpa using hKZZ_pd.isHermitian.eq
  have hg_eq : ∀ ω, g ω = ∑ i, w i * Z i ω := fun ω ↦ by
    change kY ⬝ᵥ (KZZ⁻¹ *ᵥ (fun i ↦ Z i ω)) = w ⬝ᵥ (fun i ↦ Z i ω)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv,
      hKZZ_symm]
  have hR_add_g : (fun ω ↦ R ω + g ω) = Y := by ext ω; simp [R, hg_eq ω]
  have hg_sm :
      StronglyMeasurable[MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance] g := by
    have hZ_mZ : @Measurable Ω (ι → ℝ)
        (MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance) _ (fun ω i ↦ Z i ω) :=
      measurable_iff_comap_le.mpr le_rfl
    have hcont : Continuous (fun z : ι → ℝ ↦ kY ⬝ᵥ (KZZ⁻¹ *ᵥ z)) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    exact Measurable.stronglyMeasurable (α := Ω) (β := ℝ)
      (mα := MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance) (hcont.measurable.comp hZ_mZ)
  have hg_int : Integrable g P := by
    rw [show g = fun ω ↦ ∑ i, w i * Z i ω from funext hg_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hZ_int i).const_mul (w i)
  have hsum_mem : MemLp (fun ω ↦ ∑ i, w i * Z i ω) 2 P := by
    convert memLp_finsetSum' Finset.univ fun i _ ↦ (hZ_mem i).const_mul (w i) using 1
    ext ω
    simp
  have hcov_R : ∀ j, cov[R, Z j; P] = 0 := fun j ↦ by
    rw [show R = fun ω ↦ Y ω - ∑ i, w i * Z i ω from rfl,
      covariance_fun_sub_left hY_mem hsum_mem (hZ_mem j),
      covariance_fun_sum_left (fun i ↦ (hZ_mem i).const_mul (w i)) (hZ_mem j)]
    simp_rw [covariance_const_mul_left, hKZZ_cov, hkY_cov]
    have hKw : (∑ i, w i * KZZ i j) = kY j := by
      have hK_mul : (KZZ *ᵥ w) j = kY j := by
        dsimp [w]
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKZZ_pd.isUnit),
          Matrix.one_mulVec]
      rw [← hK_mul]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Matrix.transpose_apply KZZ j i, hKZZ_symm, mul_comm]
    rw [hKw, sub_self]
  let L_res : (ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) -
      ∑ i, w i • ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)))
  let L : (ℝ × (ι → ℝ)) →L[ℝ] ((Unit → ℝ) × (ι → ℝ)) :=
    (ContinuousLinearMap.pi fun _ ↦ L_res).prod (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))
  have hRZ_gauss : HasGaussianLaw (fun ω ↦ (fun _ : Unit ↦ R ω, fun j ↦ Z j ω)) P := by
    have hL : (L ∘ fun ω ↦ (Y ω, fun i ↦ Z i ω)) =
        fun ω ↦ (fun _ : Unit ↦ R ω, fun j ↦ Z j ω) := by
      ext ω <;> simp [L, L_res, R, mul_comm]
    rw [← hL]
    exact hYZ.map L
  have hindep_R : IndepFun R (fun ω j ↦ Z j ω) P :=
    (HasGaussianLaw.indepFun_of_covariance_eval hRZ_gauss (fun _ j ↦ hcov_R j)).comp
      (measurable_pi_apply ()) measurable_id
  have hR_ae : AEMeasurable R P :=
    (hY_mem.aestronglyMeasurable.sub hsum_mem.aestronglyMeasurable).aemeasurable
  let R' : Ω → ℝ := hR_ae.mk R
  have hR'_meas : Measurable R' := hR_ae.measurable_mk
  have hRR' : R =ᵐ[P] R' := hR_ae.ae_eq_mk
  have hindep_R' : Indep (MeasurableSpace.comap R' inferInstance)
      (MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance) P :=
    (IndepFun_iff_Indep R' (fun ω j ↦ Z j ω) P).mp (hindep_R.congr hRR' Filter.EventuallyEq.rfl)
  have hR'_sm : StronglyMeasurable[MeasurableSpace.comap R' inferInstance] R' :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hce_R' : P[R' | MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance] =ᵐ[P]
      fun _ ↦ ∫ ω, R' ω ∂P :=
    MeasureTheory.condExp_indep_eq hR'_meas.comap_le hmZ hR'_sm hindep_R'
  have hR_int_zero : ∫ ω, R ω ∂P = 0 := by
    have hsum_int : Integrable (fun ω ↦ ∑ i, w i * Z i ω) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hZ_int i).const_mul (w i)
    rw [show R = fun ω ↦ Y ω - ∑ i, w i * Z i ω from rfl, integral_sub hY_int hsum_int,
      integral_finsetSum Finset.univ fun i _ ↦ (hZ_int i).const_mul (w i)]
    simp [integral_const_mul, hY_mean, hZ_mean]
  have hR'_int_zero : ∫ ω, R' ω ∂P = 0 := by rw [← integral_congr_ae hRR', hR_int_zero]
  have hce_R : P[R | MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance] =ᵐ[P] 0 :=
    (condExp_congr_ae hRR').trans
      (hce_R'.trans (Filter.Eventually.of_forall fun _ ↦ hR'_int_zero))
  have hR_int : Integrable R P :=
    hY_int.sub (integrable_finsetSum Finset.univ fun i _ ↦ (hZ_int i).const_mul (w i))
  have hce_g : P[g | MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance] = g :=
    condExp_of_stronglyMeasurable hmZ hg_sm hg_int
  calc
    P[Y | MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance]
      =ᵐ[P] P[R + g | MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance] :=
      condExp_congr_ae (Filter.Eventually.of_forall (congrFun hR_add_g.symm))
    _ =ᵐ[P] P[R | MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance] +
        P[g | MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance] :=
      condExp_add hR_int hg_int _
    _ =ᵐ[P] 0 + g := hce_R.add (Filter.Eventually.of_forall (congrFun hce_g))
    _ =ᵐ[P] g := by simp

/-- Gaussian process posterior mean bridge for dual linear observations: when `(f x, Z)` is
centered jointly Gaussian with covariance matching `dualGram U φ` and `dualKerVec U φ x`,
the conditional expectation `E[f(x) | \sigma(Z)]` equals `dualInterpolant U φ (Z ω) x` almost
surely. -/
theorem condExp_eq_dualInterpolant_of_hasGaussianLaw
    (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [RKHS ℝ U X ℝ]
    {f : X → Ω → ℝ} {Z : ι → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (x : X) (hXZ : HasGaussianLaw (fun ω ↦ (f x ω, fun i ↦ Z i ω)) P)
    (hf_mean : ∫ ω, f x ω ∂P = 0) (hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {φ : ι → (U →L[ℝ] ℝ)} (hGram : (dualGram U φ).PosDef)
    (hKZZ : ∀ i j, cov[Z i, Z j; P] = dualGram U φ i j)
    (hkx : ∀ i, cov[f x, Z i; P] = dualKerVec U φ x i) :
    P[f x | MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance] =ᵐ[P]
      fun ω ↦ dualInterpolant U φ (fun i ↦ Z i ω) x := by
  refine (condExp_eq_dotProduct_mulVec_of_hasGaussianLaw hZ_meas hXZ hf_mean hZ_mean
    hKZZ hGram hkx).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (dualInterpolant_apply U φ (fun i ↦ Z i ω) x).symm

/-- Gaussian process posterior mean bridge for pointwise observations: for a centered measurable
Gaussian process `f` with covariance kernel `RKHS.kernel U x y 1` and observation nodes `x_obs`
having positive-definite collocation matrix, `E[f(x) | \sigma(f(x_i))]` equals
`RKHS.kernelInterpolant U x_obs (fun i ↦ f (x_obs i) ω) x` almost surely. -/
theorem condExp_eq_kernelInterpolant_of_isGaussianProcess
    (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [RKHS ℝ U X ℝ]
    {f : X → Ω → ℝ} (hGP : IsGaussianProcess f P) (hf_meas : ∀ x, Measurable (f x))
    (hf_mean : ∀ x, ∫ ω, f x ω ∂P = 0)
    (hcov : ∀ x y : X, cov[f x, f y; P] = RKHS.kernel U x y 1)
    {x_obs : ι → X} (hpd : (RKHS.collocationMatrix U x_obs).PosDef) (x : X) :
    P[f x | MeasurableSpace.comap (fun ω i ↦ f (x_obs i) ω) inferInstance] =ᵐ[P]
      fun ω ↦ RKHS.kernelInterpolant U x_obs (fun i ↦ f (x_obs i) ω) x := by
  classical
  let I : Finset X := insert x (Finset.univ.image x_obs)
  let L : (I → ℝ) →L[ℝ] (ℝ × (ι → ℝ)) :=
    (ContinuousLinearMap.proj ⟨x, Finset.mem_insert_self _ _⟩).prod
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj
          ⟨x_obs i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
  have hXZ : HasGaussianLaw (fun ω ↦ (f x ω, fun i ↦ f (x_obs i) ω)) P := by
    have hL : (L ∘ fun ω ↦ I.restrict (f · ω)) =
        fun ω ↦ (f x ω, fun i ↦ f (x_obs i) ω) := by
      ext ω <;> simp [L, Finset.restrict_def]
    rw [← hL]
    exact (hGP.hasGaussianLaw I).map L
  have hGram : (dualGram U (fun i ↦ RKHS.eval U (x_obs i))).PosDef := by
    rwa [dualGram_eval]
  have hbridge := condExp_eq_dualInterpolant_of_hasGaussianLaw U
    (fun i ↦ hf_meas (x_obs i)) x hXZ (hf_mean x) (fun i ↦ hf_mean (x_obs i)) hGram
    (fun i j ↦ by simp [hcov, gp_kernel_one_symm])
    (fun i ↦ by simp [hcov, gp_kernel_one_symm])
  refine hbridge.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [dualInterpolant_eval]

/-- Vector-valued diagonal Gaussian process posterior mean bridge: for centered jointly Gaussian
channels `(f_j x)` and pointwise observations `(f_k (x_obs i))` with zero cross-channel covariance
and channelwise RKHS kernels `RKHS.kernel (U k)`, the conditional expectation of `f_j x` equals
the `j`-th coordinate of the `DiagProductRKHS X U` interpolant almost surely. -/
theorem condExp_eq_diagProductInterpolant
    {m : ℕ} (U : Fin m → Type*) [∀ j, NormedAddCommGroup (U j)]
    [∀ j, InnerProductSpace ℝ (U j)] [∀ j, CompleteSpace (U j)] [∀ j, RKHS ℝ (U j) X ℝ]
    {f : Fin m → X → Ω → ℝ} (hf_meas : ∀ j x, Measurable (f j x))
    (hf_mean : ∀ j x, ∫ ω, f j x ω ∂P = 0)
    (hcov : ∀ j₁ j₂ x y, cov[f j₁ x, f j₂ y; P] =
      if j₁ = j₂ then RKHS.kernel (U j₁) x y 1 else 0)
    {x_obs : ι → X} (hpd : ∀ j : Fin m, (RKHS.collocationMatrix (U j) x_obs).PosDef)
    (j : Fin m) (x : X)
    (hGauss : HasGaussianLaw
      (fun ω ↦ (f j x ω, fun p : ι × Fin m ↦ f p.2 (x_obs p.1) ω)) P) :
    P[f j x | MeasurableSpace.comap (fun ω (p : ι × Fin m) ↦ f p.2 (x_obs p.1) ω)
        inferInstance] =ᵐ[P]
      fun ω ↦ (dualInterpolant (DiagProductRKHS X U)
        (vecDualFamily (X := X) U (fun i k ↦ RKHS.eval (U k) (x_obs i)))
        (vecCols (Matrix.of fun k i ↦ f k (x_obs i) ω)) x) j := by
  let Φ : (i : ι) → (k : Fin m) → (U k →L[ℝ] ℝ) := fun i k ↦ RKHS.eval (U k) (x_obs i)
  let Z : ι × Fin m → Ω → ℝ := fun p ω ↦ f p.2 (x_obs p.1) ω
  have hGram : ∀ k : Fin m, (dualGram (U k) (fun i ↦ Φ i k)).PosDef := fun k ↦ by
    change (dualGram (U k) (fun i ↦ RKHS.eval (U k) (x_obs i))).PosDef
    rw [dualGram_eval]
    exact hpd k
  let KZZ := dualGram (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ)
  have hKZZ_pd : KZZ.PosDef := (posDef_dualGram_vecDualFamily_iff U Φ).mpr hGram
  have hKZZ_cov : ∀ p q : ι × Fin m, cov[Z p, Z q; P] = KZZ p q := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Z, KZZ, dualGram_vecDualFamily_apply, Φ]
    rw [hcov]
    by_cases h : j₁ = j₂
    · subst h; simp [gp_kernel_one_symm]
    · simp [h]
  let kx : ι × Fin m → ℝ := fun p ↦ if j = p.2 then RKHS.kernel (U j) x (x_obs p.1) 1 else 0
  have hkx_cov : ∀ p : ι × Fin m, cov[f j x, Z p; P] = kx p := by
    rintro ⟨i, k⟩
    simp only [Z, kx]
    exact hcov j k x (x_obs i)
  refine (condExp_eq_dotProduct_mulVec_of_hasGaussianLaw
    (fun p ↦ hf_meas p.2 (x_obs p.1)) hGauss (hf_mean j x) (fun p ↦ hf_mean p.2 (x_obs p.1))
    hKZZ_cov hKZZ_pd hkx_cov).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [dualInterpolant_vecDualFamily_apply U hGram]
  simp only [Matrix.mulVec, Matrix.of_apply, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨i, k⟩
  dsimp only [KZZ, Z]
  by_cases hjk : j = k
  · subst hjk
    simp only [kx, ↓reduceIte, Φ]
    rw [dualRep_vecDualFamily_apply, EuclideanSpace.single, PiLp.single_eq_same,
      dualKerVec_eval]
    simp [vecCols_def]
  · simp only [kx, hjk, ↓reduceIte, zero_mul, Φ]
    rw [dualRep_vecDualFamily_apply, EuclideanSpace.single, PiLp.single_eq_of_ne 2 hjk, zero_mul]

/-- Vector-valued diagonal Gaussian process posterior mean bridge for general dual linear
observations `Z (i, k) = [\phi_{i, k}, f_k]`: `E[f_j(x) | \sigma(Z)]` equals the `j`-th coordinate
of `dualInterpolant (DiagProductRKHS X U) (vecDualFamily U Φ) (vecCols Y)` almost surely. -/
theorem condExp_eq_diagProductInterpolant_of_dual
    {m : ℕ} (U : Fin m → Type*) [∀ j, NormedAddCommGroup (U j)]
    [∀ j, InnerProductSpace ℝ (U j)] [∀ j, CompleteSpace (U j)] [∀ j, RKHS ℝ (U j) X ℝ]
    {f : Fin m → X → Ω → ℝ} {Z : ι × Fin m → Ω → ℝ} (hZ_meas : ∀ p, Measurable (Z p))
    (hf_mean : ∀ j x, ∫ ω, f j x ω ∂P = 0) (hZ_mean : ∀ p, ∫ ω, Z p ω ∂P = 0)
    {Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)}
    (hGram : ∀ k : Fin m, (dualGram (U k) (fun i ↦ Φ i k)).PosDef)
    (hKZZ : ∀ i₁ i₂ j₁ j₂, cov[Z (i₁, j₁), Z (i₂, j₂); P] =
      if j₁ = j₂ then dualGram (U j₁) (fun i ↦ Φ i j₁) i₁ i₂ else 0)
    (j : Fin m) (x : X)
    (hkx : ∀ i k, cov[f j x, Z (i, k); P] =
      if j = k then dualKerVec (U j) (fun l ↦ Φ l j) x i else 0)
    (hGauss : HasGaussianLaw (fun ω ↦ (f j x ω, fun p : ι × Fin m ↦ Z p ω)) P) :
    P[f j x | MeasurableSpace.comap (fun ω (p : ι × Fin m) ↦ Z p ω) inferInstance] =ᵐ[P]
      fun ω ↦ (dualInterpolant (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ)
        (vecCols (Matrix.of fun k i ↦ Z (i, k) ω)) x) j := by
  let KZZ := dualGram (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ)
  have hKZZ_pd : KZZ.PosDef := (posDef_dualGram_vecDualFamily_iff U Φ).mpr hGram
  have hKZZ_cov : ∀ p q : ι × Fin m, cov[Z p, Z q; P] = KZZ p q := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    dsimp only [KZZ]
    rw [dualGram_vecDualFamily_apply]
    exact hKZZ i₁ i₂ j₁ j₂
  let kx : ι × Fin m → ℝ := fun p ↦ if j = p.2 then dualKerVec (U j) (fun l ↦ Φ l j) x p.1 else 0
  have hkx_cov : ∀ p : ι × Fin m, cov[f j x, Z p; P] = kx p := by
    rintro ⟨i, k⟩; exact hkx i k
  refine (condExp_eq_dotProduct_mulVec_of_hasGaussianLaw hZ_meas hGauss (hf_mean j x) hZ_mean
    hKZZ_cov hKZZ_pd hkx_cov).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [dualInterpolant_vecDualFamily_apply U hGram]
  simp only [Matrix.mulVec, Matrix.of_apply, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨i, k⟩
  dsimp only [KZZ]
  by_cases hjk : j = k
  · subst hjk
    simp only [kx, ↓reduceIte]
    rw [dualRep_vecDualFamily_apply, EuclideanSpace.single, PiLp.single_eq_same]
    simp [vecCols_def]
  · simp only [kx, hjk, ↓reduceIte, zero_mul]
    rw [dualRep_vecDualFamily_apply, EuclideanSpace.single, PiLp.single_eq_of_ne 2 hjk, zero_mul]

end GaussianBridge

end Papers.arxiv_2312_06625

end
