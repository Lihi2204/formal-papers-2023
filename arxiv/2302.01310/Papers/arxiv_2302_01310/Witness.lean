module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Sebastian Rojas
   Gonzalez, Juergen Branke, "Knowledge Gradient for Multi-Objective Bayesian Optimization with
   Decoupled Evaluations", arXiv:2302.01310 (v3), https://arxiv.org/abs/2302.01310, DOI:
   https://doi.org/10.1007/978-981-96-3538-2_9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_01310.ErrataCounterexamples

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance

/-!
# Joint Intended-Domain Non-Vacuity Witness for C-MOKG Consistency

Concrete, non-degenerate two-objective continuous-path Gaussian process model on the compact
domain `X = [0, 1]` with competing squared-exponential basis functions centered at `0` and `1`,
heterogeneous evaluation costs `c = [1, 10]`, strictly positive observation noise `σ = [1, 1]`,
uniform simplex preference measure `errRho`, and explicit measurable exact-maximizer sequential
designs satisfying `IsQuasiSurRandom` and `IsQuasiSurExpectation`.

## Main declarations

* Concrete multi-objective GP model: `witDomain`, `witZero`, `witOne`, `witPhi0`, `witPhi1`,
  `witCov`, `witNoiseScale`, `witCost`, `witEta`, `witΩ`, `witP`, `witGP`, `witLamSeq`,
  `witEpsSeq`.
* Standing-assumption certificates: `witP_isProbabilityMeasure`, `continuous_witCov`,
  `witCov_isMultiCovarianceKernel`, `measurable_witGP`, `witGP_isMeanCovMultiGaussianProcess`,
  `measurable_witLamSeq`, `hasLaw_witLamSeq`, `iIndepFun_witLamSeq`,
  `witLamSeq_ae_mem_stdSimplex`, `witGP_indepFun_witLamSeq`, `measurable_witEpsSeq`,
  `hasLaw_witEpsSeq`, `indepFun_histVal_witGP_witEpsSeq`.
* Exact measurable quasi-SUR policies and joint consistency certificates:
  `witMRuleRand`, `witXRuleRand`, `witMRuleExp`, `witXRuleExp`, `measurable_witMRuleRand`,
  `measurable_witXRuleRand`, `measurable_witMRuleExp`, `measurable_witXRuleExp`,
  `supCmokgAt_witRand_eq`, `isQuasiSurRandom_witRand`, `supCmokgExpAt_witExp_eq`,
  `isQuasiSurExpectation_witExp`, `witModel_joint_random_hypotheses`,
  `witModel_joint_expectation_hypotheses`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2302_01310

/-! ### 1. Concrete Competing Two-Objective GP Model and Product Probability Space -/

/-- Compact nonempty design space `X = [0, 1] ⊂ ℝ`. -/
abbrev witDomain : Type := errDomain

/-- Left boundary design point `0 ∈ [0, 1]`, maximizing objective `0`. -/
def witZero : witDomain := ⟨0, by norm_num⟩

/-- Right boundary design point `1 ∈ [0, 1]`, maximizing objective `1`. -/
def witOne : witDomain := ⟨1, by norm_num⟩

/-- First competing basis function `φ₀(x) = exp(-x² / 2)`, uniquely maximized at `x = 0`. -/
def witPhi0 (x : witDomain) : ℝ := Real.exp (-(x.1 ^ 2) / 2)

/-- Second competing basis function `φ₁(x) = exp(-(1 - x)² / 2)`, uniquely maximized at `x = 1`. -/
def witPhi1 (x : witDomain) : ℝ := Real.exp (-((1 - x.1) ^ 2) / 2)

/-- Prior diagonal covariance kernel `K₀(x, x') = diag(φ₀(x) φ₀(x'), φ₁(x) φ₁(x'))`. -/
def witCov (x x' : witDomain) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then witPhi0 x * witPhi0 x' else witPhi1 x * witPhi1 x') else 0

/-- Strictly positive observation noise standard deviations `σ = [1, 1]`. -/
def witNoiseScale : Fin 2 → ℝ := ![1, 1]

/-- Strictly positive heterogeneous evaluation costs `c = [1, 10]`. -/
def witCost : Fin 2 → ℝ := ![1, 10]

/-- Vanishing quasi-SUR tolerance schedule `η_n = 1 / (n + 1)`. -/
def witEta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Product sample space carrying latent GP Gaussian weights, i.i.d. simplex scalarization weights,
and i.i.d. observation noise vectors across all stages. -/
abbrev witΩ : Type :=
  EuclideanSpace ℝ (Fin 2) × (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → Fin 2 → ℝ)

private local instance instIsProbErrRhoWit : IsProbabilityMeasure errRho :=
  errRho_isProbabilityMeasure

private def witLamP : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) :=
  Measure.infinitePi fun _ : ℕ ↦ errRho

private def witNoiseSingleP : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1

private def witNoiseP : Measure (ℕ → Fin 2 → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ witNoiseSingleP

private local instance instIsProbWitLamP : IsProbabilityMeasure witLamP := by
  dsimp [witLamP]; infer_instance

private local instance instIsProbWitNoiseSingleP : IsProbabilityMeasure witNoiseSingleP := by
  dsimp [witNoiseSingleP]; infer_instance

private local instance instIsProbWitNoiseP : IsProbabilityMeasure witNoiseP := by
  dsimp [witNoiseP]; infer_instance

/-- Joint product probability measure on `witΩ` supporting the prior GP, i.i.d. simplex weights,
and i.i.d. Gaussian observation noise. -/
def witP : Measure witΩ :=
  (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
    ((Measure.infinitePi fun _ : ℕ ↦ errRho).prod
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1))

/-- Continuous-path two-output GP `f(ω)(x) = (φ₀(x) ω.1 0, φ₁(x) ω.1 1)`. -/
def witGP (ω : witΩ) : C(witDomain, EuclideanSpace ℝ (Fin 2)) where
  toFun x := WithLp.toLp 2 ![witPhi0 x * ω.1 0, witPhi1 x * ω.1 1]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (Real.continuous_exp.comp
        ((continuous_subtype_val.pow 2).neg.div_const 2)).mul continuous_const
    · exact (Real.continuous_exp.comp
        (((continuous_const.sub continuous_subtype_val).pow 2).neg.div_const 2)).mul
        continuous_const)

/-- I.i.d. random preference-weight sequence `λ_k(ω) = ω.2.1 k` distributed as `errRho`. -/
def witLamSeq (k : ℕ) (ω : witΩ) : EuclideanSpace ℝ (Fin 2) := ω.2.1 k

/-- I.i.d. Gaussian observation-noise sequence `ε_k(ω) = ω.2.2 k`. -/
def witEpsSeq (k : ℕ) (ω : witΩ) : Fin 2 → ℝ := ω.2.2 k

@[simp] theorem witZero_val : witZero.1 = 0 := by rfl
@[simp] theorem witOne_val : witOne.1 = 1 := by rfl

theorem witPhi0_def (x : witDomain) : witPhi0 x = Real.exp (-(x.1 ^ 2) / 2) := by rfl
theorem witPhi1_def (x : witDomain) : witPhi1 x = Real.exp (-((1 - x.1) ^ 2) / 2) := by rfl

theorem continuous_witPhi0 : Continuous witPhi0 :=
  Real.continuous_exp.comp ((continuous_subtype_val.pow 2).neg.div_const 2)

theorem continuous_witPhi1 : Continuous witPhi1 :=
  Real.continuous_exp.comp (((continuous_const.sub continuous_subtype_val).pow 2).neg.div_const 2)

theorem witPhi0_pos (x : witDomain) : 0 < witPhi0 x := Real.exp_pos _
theorem witPhi1_pos (x : witDomain) : 0 < witPhi1 x := Real.exp_pos _

@[simp] theorem witPhi0_zero : witPhi0 witZero = 1 := by simp [witPhi0, witZero]
@[simp] theorem witPhi1_one : witPhi1 witOne = 1 := by simp [witPhi1, witOne]

theorem witPhi0_le_one (x : witDomain) : witPhi0 x ≤ 1 := by
  rw [witPhi0, Real.exp_le_one_iff]; nlinarith [sq_nonneg x.1]

theorem witPhi1_le_one (x : witDomain) : witPhi1 x ≤ 1 := by
  rw [witPhi1, Real.exp_le_one_iff]; nlinarith [sq_nonneg (1 - x.1)]

theorem witPhi0_one_lt_zero : witPhi0 witOne < witPhi0 witZero := by
  rw [witPhi0_zero, witPhi0, witOne_val, Real.exp_lt_one_iff]; norm_num

theorem witPhi1_zero_lt_one : witPhi1 witZero < witPhi1 witOne := by
  rw [witPhi1_one, witPhi1, witZero_val, Real.exp_lt_one_iff]; norm_num

@[simp] theorem witCov_apply (x x' : witDomain) (i j : Fin 2) :
    witCov x x' i j =
      if i = j then (if i = 0 then witPhi0 x * witPhi0 x' else witPhi1 x * witPhi1 x')
      else 0 := by rfl

theorem continuous_witCov : Continuous fun p : witDomain × witDomain ↦ witCov p.1 p.2 :=
  continuous_matrix fun i j ↦ by
    dsimp [witCov]; split_ifs
    · exact (continuous_witPhi0.comp continuous_fst).mul (continuous_witPhi0.comp continuous_snd)
    · exact (continuous_witPhi1.comp continuous_fst).mul (continuous_witPhi1.comp continuous_snd)
    · exact continuous_const

@[simp] theorem witNoiseScale_apply (m : Fin 2) : witNoiseScale m = 1 := by fin_cases m <;> rfl
theorem witNoiseScale_pos (m : Fin 2) : 0 < witNoiseScale m := by simp

@[simp] theorem witCost_zero : witCost 0 = 1 := by rfl
@[simp] theorem witCost_one : witCost 1 = 10 := by rfl
theorem witCost_pos (m : Fin 2) : 0 < witCost m := by fin_cases m <;> norm_num [witCost]
theorem witCost_zero_ne_one : witCost 0 ≠ witCost 1 := by norm_num

theorem witEta_def (n : ℕ) : witEta n = 1 / ((n : ℝ) + 1) := by rfl
theorem witEta_pos (n : ℕ) : 0 < witEta n := by dsimp [witEta]; positivity
theorem witEta_nonneg (n : ℕ) : 0 ≤ witEta n := (witEta_pos n).le
theorem tendsto_witEta : Tendsto witEta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem witP_def :
    witP = (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
      ((Measure.infinitePi fun _ : ℕ ↦ errRho).prod
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) := by rfl

theorem witP_isProbabilityMeasure : IsProbabilityMeasure witP := by
  change IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
    (witLamP.prod witNoiseP))
  infer_instance

private local instance instIsProbWitP : IsProbabilityMeasure witP := witP_isProbabilityMeasure

@[simp] theorem witGP_apply (ω : witΩ) (x : witDomain) (i : Fin 2) :
    (witGP ω x).ofLp i = if i = 0 then witPhi0 x * ω.1 0 else witPhi1 x * ω.1 1 := by
  fin_cases i <;> rfl

@[simp] theorem witLamSeq_apply (k : ℕ) (ω : witΩ) : witLamSeq k ω = ω.2.1 k := by rfl
@[simp] theorem witEpsSeq_apply (k : ℕ) (ω : witΩ) : witEpsSeq k ω = ω.2.2 k := by rfl

/-! ### 2. GP Law, Scalarization Sequence, and Adaptive Noise-Independence Certificates -/

private lemma witP_eq_prod :
    witP = (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (witLamP.prod witNoiseP) := rfl

private lemma witP_map_fst : witP.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  rw [witP_eq_prod, Measure.map_fst_prod]; simp

private lemma witP_map_lam : witP.map (fun ω : witΩ ↦ ω.2.1) = witLamP := by
  rw [show (fun ω : witΩ ↦ ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
    ← Measure.map_map measurable_fst measurable_snd, witP_eq_prod, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private lemma witP_map_noise : witP.map (fun ω : witΩ ↦ ω.2.2) = witNoiseP := by
  rw [show (fun ω : witΩ ↦ ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
    ← Measure.map_map measurable_snd measurable_snd, witP_eq_prod, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

private def witGPLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] C(witDomain, EuclideanSpace ℝ (Fin 2)) where
  toFun v :=
    { toFun := fun x ↦ WithLp.toLp 2 ![witPhi0 x * v 0, witPhi1 x * v 1]
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_witPhi0.mul continuous_const
        · exact continuous_witPhi1.mul continuous_const) }
  map_add' _ _ := by ext x i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext x i; fin_cases i
    · change witPhi0 x * (c * v 0) = c * (witPhi0 x * v 0); ring
    · change witPhi1 x * (c * v 1) = c * (witPhi1 x * v 1); ring
  cont := ContinuousMap.continuous_of_continuous_uncurry _ ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_witPhi0.comp continuous_snd).mul
          (((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst)
      · exact (continuous_witPhi1.comp continuous_snd).mul
          (((continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst)))

private lemma posSemidef_one_fin2_wit : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun z ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply, RCLike.star_def, conj_trivial]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma hasGaussianLaw_fst_witP :
    HasGaussianLaw (Prod.fst : witΩ → EuclideanSpace ℝ (Fin 2)) witP where
  isGaussian_map := by rw [witP_map_fst]; infer_instance

private lemma hasLaw_fst_coord_wit (i : Fin 2) :
    HasLaw (fun ω : witΩ ↦ ω.1 i) (gaussianReal 0 1) witP where
  aemeasurable := by fun_prop
  map_eq := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      posSemidef_one_fin2_wit (i := i)
    rw [show (fun ω : witΩ ↦ ω.1 i) = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst, witP_map_fst,
      ← multivariateGaussian_zero_one]
    simpa [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] using hmp.map_eq

private lemma cov_fst_coord_wit (i j : Fin 2) :
    cov[fun ω : witΩ ↦ ω.1 i, fun ω : witΩ ↦ ω.1 j; witP] = if i = j then 1 else 0 := by
  rw [show (fun ω : witΩ ↦ ω.1 i) = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) ∘ Prod.fst from rfl,
    show (fun ω : witΩ ↦ ω.1 j) = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) ∘ Prod.fst from rfl,
    ← covariance_map (by fun_prop) (by fun_prop) measurable_fst.aemeasurable, witP_map_fst,
    ← multivariateGaussian_zero_one,
    covariance_eval_multivariateGaussian posSemidef_one_fin2_wit i j, Matrix.one_apply]

theorem measurable_witGP : Measurable witGP :=
  (witGPLin.continuous.comp continuous_fst).measurable

theorem witGP_isMeanCovMultiGaussianProcess :
    IsMeanCovMultiGaussianProcess (fun x ω ↦ witGP ω x) 0 witCov witP := by
  rw [isMeanCovMultiGaussianProcess_iff]
  refine ⟨⟨fun I ↦ ?_⟩, ?_, ?_⟩
  · classical
    let L_I : EuclideanSpace ℝ (Fin 2) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun p : I ↦
      (if p.1.2 = 0 then witPhi0 p.1.1 else witPhi1 p.1.1) • EuclideanSpace.proj p.1.2
    rw [show (fun ω : witΩ ↦ I.restrict (flattenMultiProcess (fun x ω ↦ witGP ω x) · ω)) =
        fun ω ↦ L_I ω.1 from by ext ω ⟨⟨x, i⟩, hi⟩; fin_cases i <;> rfl]
    exact hasGaussianLaw_fst_witP.map_fun L_I
  · rintro ⟨x, i⟩
    change ∫ ω : witΩ, (witGP ω x).ofLp i ∂witP = 0
    simp_rw [witGP_apply]; split_ifs <;>
      rw [integral_const_mul, (hasLaw_fst_coord_wit _).integral_eq, integral_id_gaussianReal,
        mul_zero]
  · rintro ⟨x, i⟩ ⟨x', j⟩
    change cov[fun ω : witΩ ↦ (witGP ω x).ofLp i, fun ω : witΩ ↦ (witGP ω x').ofLp j; witP] =
      witCov x x' i j
    fin_cases i <;> fin_cases j <;>
      simp [witGP_apply, witCov_apply, covariance_const_mul_left, covariance_const_mul_right,
        cov_fst_coord_wit, mul_comm]

theorem witCov_isMultiCovarianceKernel : IsMultiCovarianceKernel witCov :=
  witGP_isMeanCovMultiGaussianProcess.isMultiCovarianceKernel

theorem measurable_witLamSeq (k : ℕ) : Measurable (witLamSeq k) :=
  (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)

theorem hasLaw_witLamSeq (k : ℕ) : HasLaw (witLamSeq k) errRho witP where
  aemeasurable := (measurable_witLamSeq k).aemeasurable
  map_eq := by
    have hm : Measurable (fun ω : witΩ ↦ ω.2.1) := measurable_fst.comp measurable_snd
    rw [show witLamSeq k = (fun s : ℕ → EuclideanSpace ℝ (Fin 2) ↦ s k) ∘ (fun ω : witΩ ↦ ω.2.1)
      from rfl, ← Measure.map_map (measurable_pi_apply k) hm, witP_map_lam, witLamP,
      Measure.infinitePi_map_eval]

theorem iIndepFun_witLamSeq : iIndepFun witLamSeq witP := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_witLamSeq]
  exact witP_map_lam.trans
    (congrArg Measure.infinitePi (funext fun k ↦ (hasLaw_witLamSeq k).map_eq.symm))

theorem witLamSeq_ae_mem_stdSimplex (k : ℕ) :
    ∀ᵐ ω ∂witP, witLamSeq k ω ∈ Optimization.stdSimplex (Fin 2) := by
  have h : ∀ᵐ lam ∂(witP.map (witLamSeq k)), lam ∈ Optimization.stdSimplex (Fin 2) := by
    rw [(hasLaw_witLamSeq k).map_eq]; exact errRho_ae_mem_stdSimplex
  exact ae_of_ae_map (measurable_witLamSeq k).aemeasurable h

theorem witGP_indepFun_witLamSeq : IndepFun witGP (fun ω k ↦ witLamSeq k ω) witP :=
  (indepFun_prod (μ := stdGaussian (EuclideanSpace ℝ (Fin 2))) (ν := witLamP.prod witNoiseP)
    measurable_id measurable_id).comp witGPLin.continuous.measurable measurable_fst

theorem measurable_witEpsSeq (k : ℕ) : Measurable (witEpsSeq k) :=
  (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)

theorem hasLaw_witEpsSeq (k : ℕ) (m : Fin 2) :
    HasLaw (fun ω ↦ witEpsSeq k ω m) (gaussianReal 0 ((witNoiseScale m) ^ 2).toNNReal) witP where
  aemeasurable := ((measurable_pi_apply m).comp (measurable_witEpsSeq k)).aemeasurable
  map_eq := by
    have hvar : ((witNoiseScale m) ^ 2).toNNReal = 1 := by
      apply NNReal.eq; simp [witNoiseScale_apply]
    have hm : Measurable (fun ω : witΩ ↦ ω.2.2) := measurable_snd.comp measurable_snd
    rw [hvar,
      show (fun ω : witΩ ↦ witEpsSeq k ω m) =
        (fun v : Fin 2 → ℝ ↦ v m) ∘ ((fun e : ℕ → Fin 2 → ℝ ↦ e k) ∘ (fun ω : witΩ ↦ ω.2.2))
        from rfl,
      ← Measure.map_map (measurable_pi_apply m) ((measurable_pi_apply k).comp hm),
      ← Measure.map_map (measurable_pi_apply k) hm, witP_map_noise, witNoiseP,
      Measure.infinitePi_map_eval, witNoiseSingleP,
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) m).map_eq]

private lemma indepFun_prod_left_of_indepFun {α β γ₁ γ₂ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : β → γ₁} {g : β → γ₂} (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g ν) :
    IndepFun (fun p : α × β ↦ (p.1, f p.2)) (fun p : α × β ↦ g p.2) (μ.prod ν) := by
  have h1 : Measurable (fun p : α × β ↦ (p.1, f p.2)) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  have h2 : Measurable (fun p : α × β ↦ g p.2) := hg.comp measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable]
  have hmap_lhs : (μ.prod ν).map (fun p : α × β ↦ ((p.1, f p.2), g p.2)) =
      (μ.prod (ν.map f)).prod (ν.map g) := by
    rw [show (fun p : α × β ↦ ((p.1, f p.2), g p.2)) =
        (MeasurableEquiv.prodAssoc (α := α) (β := γ₁) (γ := γ₂)).symm ∘
          Prod.map id (fun b ↦ (f b, g b)) from rfl,
      ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        (measurable_id.prodMap (hf.prodMk hg)),
      ← Measure.map_prod_map μ ν measurable_id (hf.prodMk hg), Measure.map_id,
      h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable, ← Measure.prodAssoc_prod,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable,
      MeasurableEquiv.symm_comp_self, Measure.map_id]
  have hmap_1 : (μ.prod ν).map (fun p : α × β ↦ (p.1, f p.2)) = μ.prod (ν.map f) := by
    rw [show (fun p : α × β ↦ (p.1, f p.2)) = Prod.map id f from rfl,
      ← Measure.map_prod_map μ ν measurable_id hf, Measure.map_id]
  have hmap_2 : (μ.prod ν).map (fun p : α × β ↦ g p.2) = ν.map g := by
    rw [show (fun p : α × β ↦ g p.2) = g ∘ Prod.snd from rfl,
      ← Measure.map_map hg measurable_snd, Measure.map_snd_prod]; simp
  rw [hmap_lhs, hmap_1, hmap_2]

private lemma indepFun_prefix_noise (n : ℕ) :
    IndepFun (fun ω : witΩ ↦ (ω.1, ω.2.1, fun k : Fin n ↦ ω.2.2 k.1))
      (fun ω : witΩ ↦ ω.2.2 n) witP := by
  have hi : iIndepFun (fun (k : ℕ) (e : ℕ → Fin 2 → ℝ) ↦ e k) witNoiseP :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ witNoiseSingleP) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hfin := hi.indepFun_finset (Finset.range n) {n}
    (Finset.disjoint_singleton_right.2 Finset.notMem_range_self) (fun k ↦ measurable_pi_apply k)
  let projL : (∀ i : Finset.range n, Fin 2 → ℝ) → (Fin n → Fin 2 → ℝ) :=
    fun c k ↦ c ⟨k.1, Finset.mem_range.2 k.2⟩
  let projR : (∀ _ : ({n} : Finset ℕ), Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun c ↦ c ⟨n, Finset.mem_singleton_self n⟩
  have hmL : Measurable projL :=
    Measurable.of_eval fun k ↦
      measurable_pi_apply (⟨k.1, Finset.mem_range.2 k.2⟩ : Finset.range n)
  have hmR : Measurable projR :=
    measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))
  have hbase : IndepFun (fun e : ℕ → Fin 2 → ℝ ↦ fun k : Fin n ↦ e k.1)
      (fun e : ℕ → Fin 2 → ℝ ↦ e n) witNoiseP :=
    hfin.comp hmL hmR
  have hm_pre : Measurable fun e : ℕ → Fin 2 → ℝ ↦ fun k : Fin n ↦ e k.1 :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.1
  have hstep1 := indepFun_prod_left_of_indepFun (μ := witLamP) hm_pre (measurable_pi_apply n) hbase
  exact indepFun_prod_left_of_indepFun (μ := stdGaussian (EuclideanSpace ℝ (Fin 2)))
    (measurable_fst.prodMk (hm_pre.comp measurable_snd))
    ((measurable_pi_apply n).comp measurable_snd) hstep1

private def histFactor (xRule : ∀ n, Hist 2 n → witDomain) (mRule : ∀ n, Hist 2 n → Fin 2) :
    ∀ n : ℕ, EuclideanSpace ℝ (Fin 2) × (ℕ → EuclideanSpace ℝ (Fin 2)) × (Fin n → Fin 2 → ℝ) →
      Hist 2 n
  | 0, p => p.2.1
  | n + 1, p =>
      let h := histFactor xRule mRule n (p.1, p.2.1, fun k : Fin n ↦ p.2.2 k.castSucc)
      (h, (witGPLin p.1 (xRule n h)).ofLp (mRule n h) + p.2.2 (Fin.last n) (mRule n h))

private lemma measurable_histFactor {xRule : ∀ n, Hist 2 n → witDomain}
    {mRule : ∀ n, Hist 2 n → Fin 2} (hx : ∀ n, Measurable (xRule n))
    (hm : ∀ n, Measurable (mRule n)) : ∀ n : ℕ, Measurable (histFactor xRule mRule n)
  | 0 => measurable_fst.comp measurable_snd
  | n + 1 => by
      let prev : EuclideanSpace ℝ (Fin 2) × (ℕ → EuclideanSpace ℝ (Fin 2)) ×
          (Fin (n + 1) → Fin 2 → ℝ) → Hist 2 n :=
        fun p ↦ histFactor xRule mRule n (p.1, p.2.1, fun k : Fin n ↦ p.2.2 k.castSucc)
      have ih : Measurable prev := (measurable_histFactor hx hm n).comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (Measurable.of_eval fun k : Fin n ↦
            (measurable_pi_apply k.castSucc).comp (measurable_snd.comp measurable_snd))))
      refine ih.prodMk (Measurable.add ?_ ?_)
      · have heq : (fun p ↦ (witGPLin p.1 (xRule n (prev p))).ofLp (mRule n (prev p))) =
            fun p ↦ if mRule n (prev p) = 0 then witPhi0 (xRule n (prev p)) * p.1 0
            else witPhi1 (xRule n (prev p)) * p.1 1 := by
          ext p; generalize mRule n (prev p) = m; fin_cases m <;> rfl
        rw [heq]
        exact Measurable.ite (((hm n).comp ih) (MeasurableSet.singleton 0))
          ((continuous_witPhi0.measurable.comp ((hx n).comp ih)).mul
            ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp measurable_fst))
          ((continuous_witPhi1.measurable.comp ((hx n).comp ih)).mul
            ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp measurable_fst))
      · have heq : (fun p ↦ p.2.2 (Fin.last n) (mRule n (prev p))) =
            fun p ↦ if mRule n (prev p) = 0 then p.2.2 (Fin.last n) 0
            else p.2.2 (Fin.last n) 1 := by
          ext p; generalize mRule n (prev p) = m; fin_cases m <;> rfl
        rw [heq]
        exact Measurable.ite (((hm n).comp ih) (MeasurableSet.singleton 0))
          ((measurable_pi_apply (0 : Fin 2)).comp
            ((measurable_pi_apply (Fin.last n)).comp (measurable_snd.comp measurable_snd)))
          ((measurable_pi_apply (1 : Fin 2)).comp
            ((measurable_pi_apply (Fin.last n)).comp (measurable_snd.comp measurable_snd)))

private lemma histVal_eq_histFactor (xRule : ∀ n, Hist 2 n → witDomain)
    (mRule : ∀ n, Hist 2 n → Fin 2) :
    ∀ (n : ℕ) (ω : witΩ),
      histVal witGP witLamSeq witEpsSeq xRule mRule n ω =
        histFactor xRule mRule n (ω.1, ω.2.1, fun k : Fin n ↦ ω.2.2 k.1)
  | 0, _ => by simp [histVal_zero, histFactor]; rfl
  | n + 1, ω => by
      simp only [histVal_succ, histFactor, Fin.val_castSucc, Fin.val_last,
        histVal_eq_histFactor xRule mRule n ω]
      rfl

/-- For any measurable adaptive query rules `(xRule, mRule)`, stage-`n` observation noise
`witEpsSeq n` is independent of `(histVal n, witGP)` under `witP`. -/
theorem indepFun_histVal_witGP_witEpsSeq {xRule : ∀ n, Hist 2 n → witDomain}
    {mRule : ∀ n, Hist 2 n → Fin 2} (hx : ∀ n, Measurable (xRule n))
    (hm : ∀ n, Measurable (mRule n)) (n : ℕ) :
    IndepFun (fun ω ↦ (histVal witGP witLamSeq witEpsSeq xRule mRule n ω, witGP ω))
      (witEpsSeq n) witP := by
  have heq : (fun ω : witΩ ↦ (histVal witGP witLamSeq witEpsSeq xRule mRule n ω, witGP ω)) =
      (fun p : EuclideanSpace ℝ (Fin 2) × (ℕ → EuclideanSpace ℝ (Fin 2)) × (Fin n → Fin 2 → ℝ) ↦
        (histFactor xRule mRule n p, witGPLin p.1)) ∘
      (fun ω : witΩ ↦ (ω.1, ω.2.1, fun k : Fin n ↦ ω.2.2 k.1)) := by
    ext ω <;> [exact histVal_eq_histFactor xRule mRule n ω; rfl]
  rw [heq]
  exact (indepFun_prefix_noise n).comp
    ((measurable_histFactor hx hm n).prodMk (witGPLin.continuous.measurable.comp measurable_fst))
    measurable_id

/-! ### 3. Unified Diagonal Rank-1 Invariance, Monotonicity, and Exact Measurable Policies -/

private def witPhi (m : Fin 2) (x : witDomain) : ℝ := if m = 0 then witPhi0 x else witPhi1 x
private def witPeak (m : Fin 2) : witDomain := if m = 0 then witZero else witOne

private lemma continuous_witPhi (m : Fin 2) : Continuous (witPhi m) := by
  fin_cases m
  · exact continuous_witPhi0
  · exact continuous_witPhi1

private lemma witPhi_pos (m : Fin 2) (x : witDomain) : 0 < witPhi m x := by
  fin_cases m <;> simp [witPhi, witPhi0_pos, witPhi1_pos]

private lemma witPhi_le_one (m : Fin 2) (x : witDomain) : witPhi m x ≤ 1 := by
  fin_cases m <;> simp [witPhi, witPhi0_le_one, witPhi1_le_one]

private lemma witPhi_peak (m : Fin 2) : witPhi m (witPeak m) = 1 := by
  fin_cases m <;> simp [witPhi, witPeak]

private def diagMeanFun (a : Fin 2 → ℝ) (x : witDomain) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ a i * witPhi i x

private def diagMeanCont (a : Fin 2 → ℝ) : C(witDomain, EuclideanSpace ℝ (Fin 2)) where
  toFun := diagMeanFun a
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ continuous_const.mul (continuous_witPhi i))

private def diagCovFun (v : Fin 2 → ℝ) (x x' : witDomain) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then v i * witPhi i x * witPhi i x' else 0

private lemma diagMeanFun_zero :
    diagMeanFun (fun _ ↦ 0) = (0 : witDomain → EuclideanSpace ℝ (Fin 2)) := by
  ext x i; simp [diagMeanFun]

private lemma diagCovFun_one : diagCovFun (fun _ ↦ 1) = witCov := by
  ext x x' i j; fin_cases i <;> fin_cases j <;> simp [diagCovFun, witCov, witPhi]

private lemma gpStepCov_diag {v : Fin 2 → ℝ} (m : Fin 2) (hv : 0 ≤ v m) (x : witDomain) :
    gpStepCov (diagCovFun v) x m 1 =
      diagCovFun (Function.update v m (v m / (v m * witPhi m x ^ 2 + 1))) := by
  have hd : v m * witPhi m x ^ 2 + 1 ≠ 0 := by positivity
  ext u w i j
  simp only [gpStepCov_apply, diagCovFun, Matrix.of_apply]
  by_cases hi : i = m <;> by_cases hj : j = m
  · subst i; subst j
    simp only [↓reduceIte, Function.update_self]
    have hd' : v m * witPhi m x * witPhi m x + 1 = v m * witPhi m x ^ 2 + 1 := by ring
    rw [hd']; field_simp; ring
  · subst i; simp [Ne.symm hj]
  · subst j; simp [hi]
  · simp [hi, Function.update_of_ne]

private lemma gpStepMean_diag (a v : Fin 2 → ℝ) (m : Fin 2) (x : witDomain) (y : ℝ) :
    gpStepMean (diagMeanFun a) (diagCovFun v) x m 1 y =
      diagMeanFun (Function.update a m
        (a m + (v m * witPhi m x / (v m * witPhi m x ^ 2 + 1)) * (y - a m * witPhi m x))) := by
  ext u i
  simp only [gpStepMean_apply, diagMeanFun, diagCovFun, Matrix.of_apply]
  by_cases hi : i = m
  · subst i
    simp only [↓reduceIte, Function.update_self]
    rw [show v m * witPhi m x * witPhi m x + 1 = v m * witPhi m x ^ 2 + 1 by ring]
    ring
  · simp [hi, Function.update_of_ne]

private def mokgParam (m : Fin 2) (a : Fin 2 → ℝ) (s : ℝ) (lam : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ z : ℝ, maxScalarized (diagMeanFun (Function.update a m (a m + s * z))) lam
      ∂gaussianReal 0 1) -
    maxScalarized (diagMeanFun a) lam

private lemma continuous_diagMeanCont : Continuous fun a : Fin 2 → ℝ ↦ diagMeanCont a :=
  ContinuousMap.continuous_of_continuous_uncurry _ ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦
      ((continuous_apply i).comp continuous_fst).mul ((continuous_witPhi i).comp continuous_snd)))

private lemma continuous_maxScalarized_pair :
    Continuous fun p : C(witDomain, EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ↦
      maxScalarized p.1 p.2 := by
  refine Metric.continuous_iff.2 fun ⟨g, lam⟩ ε hε ↦ ?_
  let B : ℝ := ‖lam‖ + ‖g‖ + 1
  have hB : 0 < B := by positivity
  refine ⟨min 1 (ε / (2 * B)), lt_min one_pos (div_pos hε (by positivity)), fun ⟨h, lam'⟩ hh ↦ ?_⟩
  have hdg : ‖h - g‖ < min 1 (ε / (2 * B)) := by
    simpa [dist_eq_norm] using (le_max_left (dist h g) (dist lam' lam)).trans_lt hh
  have hdl : ‖lam' - lam‖ < min 1 (ε / (2 * B)) := by
    simpa [dist_eq_norm] using (le_max_right (dist h g) (dist lam' lam)).trans_lt hh
  have hnh : ‖h‖ ≤ ‖g‖ + 1 := by
    have := norm_sub_norm_le h g; linarith [hdg.trans_le (min_le_left _ _)]
  have h1 : ‖lam‖ * ‖h - g‖ < ε / 2 := by
    calc ‖lam‖ * ‖h - g‖ ≤ B * ‖h - g‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [norm_nonneg g]) (norm_nonneg _)
      _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left (hdg.trans_le (min_le_right _ _)) hB
      _ = ε / 2 := by field_simp
  have h2 : ‖lam' - lam‖ * ‖h‖ < ε / 2 := by
    calc ‖lam' - lam‖ * ‖h‖ ≤ ‖lam' - lam‖ * B :=
          mul_le_mul_of_nonneg_left (by dsimp [B]; linarith [norm_nonneg lam]) (norm_nonneg _)
      _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_right (hdl.trans_le (min_le_right _ _)) hB
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq]
  calc |maxScalarized h lam' - maxScalarized g lam|
      = |(maxScalarized h lam' - maxScalarized h lam) +
          (maxScalarized h lam - maxScalarized g lam)| := by ring_nf
    _ ≤ |maxScalarized h lam' - maxScalarized h lam| +
          |maxScalarized h lam - maxScalarized g lam| := abs_add_le _ _
    _ ≤ ‖lam' - lam‖ * ‖h‖ + ‖lam‖ * ‖h - g‖ :=
        add_le_add (abs_maxScalarized_sub_lam_le h lam' lam) (abs_maxScalarized_sub_path_le h g lam)
    _ < ε := by linarith

private lemma abs_maxScalarized_diagMean_le (b : Fin 2 → ℝ) (lam : EuclideanSpace ℝ (Fin 2)) :
    |maxScalarized (diagMeanFun b) lam| ≤ ∑ i : Fin 2, |lam i| * |b i| := by
  obtain ⟨x, hx⟩ := exists_eq_maxScalarized (diagMeanCont b) lam
  rw [show maxScalarized (diagMeanFun b) lam = linearScalarize lam (diagMeanFun b x) from hx.symm,
    linearScalarize_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  change |lam i * (b i * witPhi i x)| ≤ |lam i| * |b i|
  rw [abs_mul, abs_mul, abs_of_pos (witPhi_pos i x), ← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (witPhi_le_one i x)

private lemma continuous_update_diag (m : Fin 2) :
    Continuous fun q : ((Fin 2 → ℝ) × ℝ) × ℝ ↦ Function.update q.1.1 m (q.1.1 m + q.1.2 * q.2) :=
  continuous_pi fun i ↦ by
    by_cases hi : i = m
    · subst i; simp only [Function.update_self]
      exact (((continuous_apply m).comp (continuous_fst.comp continuous_fst)).add
        ((continuous_snd.comp continuous_fst).mul continuous_snd))
    · simp only [Function.update_of_ne hi]
      exact (continuous_apply i).comp (continuous_fst.comp continuous_fst)

private lemma integrable_maxScalarized_diag (m : Fin 2) (a : Fin 2 → ℝ) (s : ℝ)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z : ℝ ↦ maxScalarized (diagMeanFun (Function.update a m (a m + s * z))) lam)
      (gaussianReal 0 1) := by
  have hint_abs : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).integrable.norm
  have hcont : Continuous fun z : ℝ ↦
      maxScalarized (diagMeanFun (Function.update a m (a m + s * z))) lam := by
    have h1 : Continuous fun z : ℝ ↦ ((a, s), z) := continuous_const.prodMk continuous_id
    have h2 : Continuous fun z : ℝ ↦
        (diagMeanCont (Function.update a m (a m + s * z)), lam) :=
      (continuous_diagMeanCont.comp ((continuous_update_diag m).comp h1)).prodMk continuous_const
    exact continuous_maxScalarized_pair.comp h2
  refine ((integrable_const (∑ i : Fin 2, |lam i| * |a i|)).add
    (hint_abs.const_mul (|lam m| * |s|))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_maxScalarized_diagMean_le _ lam).trans ?_
  have hterm : ∀ i : Fin 2,
      |lam i| * |Function.update a m (a m + s * z) i| ≤
        |lam i| * |a i| + if i = m then |lam m| * |s| * |z| else 0 := fun i ↦ by
    by_cases hi : i = m
    · subst i; simp only [Function.update_self, ↓reduceIte]
      have htri : |a m + s * z| ≤ |a m| + |s| * |z| := (abs_add_le _ _).trans (by rw [abs_mul])
      nlinarith [abs_nonneg (lam m)]
    · simp only [Function.update_of_ne hi, hi, ↓reduceIte, add_zero, le_rfl]
  calc ∑ i : Fin 2, |lam i| * |Function.update a m (a m + s * z) i|
      ≤ ∑ i : Fin 2, (|lam i| * |a i| + if i = m then |lam m| * |s| * |z| else 0) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin 2, |lam i| * |a i|) + |lam m| * |s| * |z| := by
        rw [Finset.sum_add_distrib]; simp

private lemma gaussianReal_map_affine {μ d : ℝ} (hd : 0 ≤ d) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ μ + Real.sqrt d * z) = gaussianReal μ d.toNNReal := by
  rw [show (fun z : ℝ ↦ μ + Real.sqrt d * z) = (μ + ·) ∘ (Real.sqrt d * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add]
  congr 1; apply NNReal.eq; simp [Real.sq_sqrt hd, max_eq_left hd]

private lemma mokgOf_diag (m : Fin 2) {v : Fin 2 → ℝ} (hv : 0 ≤ v m) (a : Fin 2 → ℝ)
    (x : witDomain) (lam : EuclideanSpace ℝ (Fin 2)) :
    mokgOf (diagMeanFun a) (diagCovFun v) witNoiseScale x m lam =
      mokgParam m a (v m * witPhi m x / Real.sqrt (v m * witPhi m x ^ 2 + 1)) lam := by
  set d : ℝ := v m * witPhi m x ^ 2 + 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hvar : diagCovFun v x x m m + (witNoiseScale m) ^ 2 = d := by
    simp [diagCovFun, d]; ring
  rw [mokgOf_def, mokgParam, hvar, show (diagMeanFun a x).ofLp m = a m * witPhi m x from rfl,
    ← gaussianReal_map_affine hd.le]
  have hcont : Continuous fun y : ℝ ↦
      maxScalarized (gpStepMean (diagMeanFun a) (diagCovFun v) x m
        ((witNoiseScale m) ^ 2) y) lam := by
    have heq : (fun y : ℝ ↦ maxScalarized (gpStepMean (diagMeanFun a) (diagCovFun v) x m
        ((witNoiseScale m) ^ 2) y) lam) =
        fun y ↦ maxScalarized (diagMeanFun (Function.update a m
          (a m + (v m * witPhi m x / d) * (y - a m * witPhi m x)))) lam := by
      ext y; simp [witNoiseScale_apply, gpStepMean_diag, d]
    rw [heq]
    have h1 : Continuous fun y : ℝ ↦ ((a, v m * witPhi m x / d), y - a m * witPhi m x) :=
      continuous_const.prodMk (continuous_id.sub continuous_const)
    have h2 : Continuous fun y : ℝ ↦
        (diagMeanCont (Function.update a m
          (a m + (v m * witPhi m x / d) * (y - a m * witPhi m x))), lam) :=
      (continuous_diagMeanCont.comp ((continuous_update_diag m).comp h1)).prodMk continuous_const
    exact continuous_maxScalarized_pair.comp h2
  rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
  congr 1; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [witNoiseScale_apply, one_pow, gpStepMean_diag]
  have hmul : v m * witPhi m x / d * (a m * witPhi m x + Real.sqrt d * z - a m * witPhi m x) =
      v m * witPhi m x / Real.sqrt d * z := by
    rw [add_sub_cancel_left]; field_simp [hd.ne', hsd.ne']; rw [Real.sq_sqrt hd.le]
  rw [hmul]

private lemma integral_convex_symm_mono {ψ : ℝ → ℝ}
    (hconv : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ t₁ t₂ : ℝ,
      ψ (α * t₁ + (1 - α) * t₂) ≤ α * ψ t₁ + (1 - α) * ψ t₂)
    (hint : ∀ s : ℝ, Integrable (fun z : ℝ ↦ ψ (s * z)) (gaussianReal 0 1))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    ∫ z : ℝ, ψ (s₁ * z) ∂gaussianReal 0 1 ≤ ∫ z : ℝ, ψ (s₂ * z) ∂gaussianReal 0 1 := by
  rcases eq_or_lt_of_le (hs₁.trans hs) with h0 | hs₂
  · rw [le_antisymm (hs.trans_eq h0.symm) hs₁, ← h0]
  · set α : ℝ := (1 + s₁ / s₂) / 2
    have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by positivity) zero_le_two, ?_⟩
      have hle : s₁ / s₂ ≤ 1 := (div_le_one hs₂).2 hs
      dsimp [α]; linarith
    have hneg : ∫ z : ℝ, ψ (-(s₂ * z)) ∂gaussianReal 0 1 =
        ∫ z : ℝ, ψ (s₂ * z) ∂gaussianReal 0 1 := by
      have hsym : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      calc ∫ z : ℝ, ψ (-(s₂ * z)) ∂gaussianReal 0 1
          = ∫ z : ℝ, ψ (s₂ * (-z)) ∂gaussianReal 0 1 := by simp_rw [mul_neg]
        _ = ∫ z : ℝ, ψ (s₂ * z) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ -z)) :=
            (integral_map measurable_neg.aemeasurable
              (by rw [hsym]; exact (hint s₂).aestronglyMeasurable)).symm
        _ = ∫ z : ℝ, ψ (s₂ * z) ∂gaussianReal 0 1 := by rw [hsym]
    have hpt : ∀ z : ℝ, ψ (s₁ * z) ≤ α * ψ (s₂ * z) + (1 - α) * ψ (-(s₂ * z)) := fun z ↦ by
      have hlin : α * (s₂ * z) + (1 - α) * (-(s₂ * z)) = s₁ * z := by
        dsimp [α]; field_simp [hs₂.ne']; ring
      rw [← hlin]; exact hconv α hα (s₂ * z) (-(s₂ * z))
    have hint_neg : Integrable (fun z : ℝ ↦ ψ (-(s₂ * z))) (gaussianReal 0 1) := by
      simpa [neg_mul] using hint (-s₂)
    calc ∫ z : ℝ, ψ (s₁ * z) ∂gaussianReal 0 1
        ≤ ∫ z : ℝ, (α * ψ (s₂ * z) + (1 - α) * ψ (-(s₂ * z))) ∂gaussianReal 0 1 :=
          integral_mono (hint s₁)
            (((hint s₂).const_mul α).add (hint_neg.const_mul (1 - α))) hpt
      _ = α * ∫ z : ℝ, ψ (s₂ * z) ∂gaussianReal 0 1 +
            (1 - α) * ∫ z : ℝ, ψ (-(s₂ * z)) ∂gaussianReal 0 1 := by
          rw [integral_add ((hint s₂).const_mul α) (hint_neg.const_mul (1 - α)),
            integral_const_mul, integral_const_mul]
      _ = ∫ z : ℝ, ψ (s₂ * z) ∂gaussianReal 0 1 := by rw [hneg]; ring

private lemma mokgParam_mono (m : Fin 2) {a : Fin 2 → ℝ} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs : s₁ ≤ s₂) (lam : EuclideanSpace ℝ (Fin 2)) :
    mokgParam m a s₁ lam ≤ mokgParam m a s₂ lam := by
  refine sub_le_sub_right (integral_convex_symm_mono (ψ := fun t ↦
    maxScalarized (diagMeanFun (Function.update a m (a m + t))) lam) ?_
    (fun s ↦ integrable_maxScalarized_diag m a s lam) hs₁ hs) _
  intro α hα t₁ t₂
  refine (maxScalarized_le_iff
    (diagMeanCont (Function.update a m (a m + (α * t₁ + (1 - α) * t₂)))) lam _).2 fun x ↦ ?_
  have hlin :
      linearScalarize lam (diagMeanFun (Function.update a m (a m + (α * t₁ + (1 - α) * t₂))) x) =
        α * linearScalarize lam (diagMeanFun (Function.update a m (a m + t₁)) x) +
          (1 - α) * linearScalarize lam (diagMeanFun (Function.update a m (a m + t₂)) x) := by
    simp only [linearScalarize_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change lam i * (Function.update a m (a m + (α * t₁ + (1 - α) * t₂)) i * witPhi i x) =
      α * (lam i * (Function.update a m (a m + t₁) i * witPhi i x)) +
        (1 - α) * (lam i * (Function.update a m (a m + t₂) i * witPhi i x))
    by_cases hi : i = m
    · subst hi; simp only [Function.update_self]; ring
    · simp only [Function.update_of_ne hi]; ring
  change linearScalarize lam
    (diagMeanFun (Function.update a m (a m + (α * t₁ + (1 - α) * t₂))) x) ≤ _
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (le_maxScalarized (diagMeanCont (Function.update a m (a m + t₁))) lam x) hα.1)
    (mul_le_mul_of_nonneg_left
      (le_maxScalarized (diagMeanCont (Function.update a m (a m + t₂))) lam x) (sub_nonneg.2 hα.2))

private lemma scale_le_of_le_one {v t : ℝ} (hv : 0 ≤ v) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    v * t / Real.sqrt (v * t ^ 2 + 1) ≤ v / Real.sqrt (v + 1) := by
  have hd1 : 0 < Real.sqrt (v * t ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hd2 : 0 < Real.sqrt (v + 1) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ hd1 hd2]
  have hsq : (v * t * Real.sqrt (v + 1)) ^ 2 ≤ (v * Real.sqrt (v * t ^ 2 + 1)) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ v + 1),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ v * t ^ 2 + 1)]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg v]
  nlinarith [mul_nonneg (mul_nonneg hv ht0) hd2.le, mul_nonneg hv hd1.le]

private def scoreRand (m : Fin 2) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (lam : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (witCost m)⁻¹ * mokgParam m p.1 (p.2 m / Real.sqrt (p.2 m + 1)) lam

private def scoreExp (m : Fin 2) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  ∫ lam, scoreRand m p lam ∂errRho

private lemma cmokgOf_diag_le_scoreRand (m : Fin 2) {a v : Fin 2 → ℝ} (hv : 0 ≤ v m)
    (x : witDomain) (lam : EuclideanSpace ℝ (Fin 2)) :
    cmokgOf (diagMeanFun a) (diagCovFun v) witNoiseScale witCost x m lam ≤
      scoreRand m (a, v) lam := by
  rw [cmokgOf_def, scoreRand, mokgOf_diag m hv]
  have hphi := (witPhi_pos m x).le
  refine mul_le_mul_of_nonneg_left (mokgParam_mono m (by positivity)
    (scale_le_of_le_one hv hphi (witPhi_le_one m x)) lam) (inv_nonneg.2 (witCost_pos m).le)

private lemma cmokgOf_diag_peak_eq_scoreRand (m : Fin 2) {a v : Fin 2 → ℝ} (hv : 0 ≤ v m)
    (lam : EuclideanSpace ℝ (Fin 2)) :
    cmokgOf (diagMeanFun a) (diagCovFun v) witNoiseScale witCost (witPeak m) m lam =
      scoreRand m (a, v) lam := by
  rw [cmokgOf_def, scoreRand, mokgOf_diag m hv]; simp [witPhi_peak]

private lemma stronglyMeasurable_mokgParam (m : Fin 2) :
    StronglyMeasurable fun q : ((Fin 2 → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      mokgParam m q.1.1 q.1.2 q.2 := by
  have h1 : StronglyMeasurable fun r : (((Fin 2 → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 2)) × ℝ ↦
      maxScalarized (diagMeanFun (Function.update r.1.1.1 m (r.1.1.1 m + r.1.1.2 * r.2))) r.1.2 :=
    (continuous_maxScalarized_pair.comp
      ((continuous_diagMeanCont.comp
        ((continuous_update_diag m).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk
        (continuous_snd.comp continuous_fst))).stronglyMeasurable
  have h2 : StronglyMeasurable fun q : ((Fin 2 → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
      maxScalarized (diagMeanFun q.1.1) q.2 :=
    (continuous_maxScalarized_pair.comp
      ((continuous_diagMeanCont.comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd)).stronglyMeasurable
  exact h1.integral_prod_right'.sub h2

private lemma stronglyMeasurable_scoreRand (m : Fin 2) :
    StronglyMeasurable fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦
      scoreRand m q.1 q.2 := by
  have hv : Measurable fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦
      q.1.2 m :=
    (measurable_pi_apply m).comp (measurable_snd.comp measurable_fst)
  have hmap : Measurable fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦
      ((q.1.1, q.1.2 m / Real.sqrt (q.1.2 m + 1)), q.2) :=
    ((measurable_fst.comp measurable_fst).prodMk
      (hv.div (Real.continuous_sqrt.measurable.comp (hv.add measurable_const)))).prodMk
      measurable_snd
  exact ((stronglyMeasurable_mokgParam m).comp_measurable hmap).const_mul (witCost m)⁻¹

private lemma measurable_scoreExp (m : Fin 2) : Measurable (scoreExp m) :=
  (stronglyMeasurable_scoreRand m).integral_prod_right'.measurable

private lemma integrable_mokgParam_errRho (m : Fin 2) (a : Fin 2 → ℝ) (s : ℝ) :
    Integrable (fun lam ↦ mokgParam m a s lam) errRho := by
  have hint_abs : Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) :=
    (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).integrable.norm
  let S : ℝ := ∑ i : Fin 2, |a i|
  let C : ℝ := (S + |s| * ∫ z : ℝ, |z| ∂gaussianReal 0 1) + S
  have hm_pair : Measurable fun lam : EuclideanSpace ℝ (Fin 2) ↦ ((a, s), lam) :=
    measurable_const.prodMk measurable_id
  have hsm : StronglyMeasurable fun lam : EuclideanSpace ℝ (Fin 2) ↦ mokgParam m a s lam :=
    (stronglyMeasurable_mokgParam m).comp_measurable hm_pair
  refine (integrable_const C).mono' hsm.aestronglyMeasurable ?_
  filter_upwards [errRho_ae_mem_stdSimplex] with lam hlam
  have hli : ∀ i : Fin 2, |lam i| ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg (hlam.1 i)]
    calc lam i ≤ ∑ j : Fin 2, lam j := Finset.single_le_sum (fun j _ ↦ hlam.1 j) (Finset.mem_univ i)
      _ = 1 := hlam.2
  have hsum_le : ∀ b : Fin 2 → ℝ, ∑ i : Fin 2, |lam i| * |b i| ≤ ∑ i : Fin 2, |b i| := fun b ↦
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (abs_nonneg _) (hli i)
  have hbd_base : |maxScalarized (diagMeanFun a) lam| ≤ S :=
    (abs_maxScalarized_diagMean_le a lam).trans (hsum_le a)
  have hbd_int :
      |∫ z : ℝ, maxScalarized (diagMeanFun (Function.update a m (a m + s * z))) lam
          ∂gaussianReal 0 1| ≤ S + |s| * ∫ z : ℝ, |z| ∂gaussianReal 0 1 := by
    calc |∫ z : ℝ, maxScalarized (diagMeanFun (Function.update a m (a m + s * z))) lam
            ∂gaussianReal 0 1|
        ≤ ∫ z : ℝ, |maxScalarized (diagMeanFun (Function.update a m (a m + s * z))) lam|
            ∂gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, (S + |s| * |z|) ∂gaussianReal 0 1 := by
          refine integral_mono (integrable_maxScalarized_diag m a s lam).abs
            ((integrable_const S).add (hint_abs.const_mul |s|)) fun z ↦ ?_
          refine (abs_maxScalarized_diagMean_le _ lam).trans ((hsum_le _).trans ?_)
          have hterm : ∀ i : Fin 2,
              |Function.update a m (a m + s * z) i| ≤ |a i| + if i = m then |s| * |z| else 0 :=
            fun i ↦ by
              by_cases hi : i = m
              · subst i; simp only [Function.update_self, ↓reduceIte]
                exact (abs_add_le _ _).trans (by rw [abs_mul])
              · simp only [Function.update_of_ne hi, hi, ↓reduceIte, add_zero, le_rfl]
          calc ∑ i : Fin 2, |Function.update a m (a m + s * z) i|
              ≤ ∑ i : Fin 2, (|a i| + if i = m then |s| * |z| else 0) :=
                Finset.sum_le_sum fun i _ ↦ hterm i
            _ = S + |s| * |z| := by rw [Finset.sum_add_distrib]; simp [S]
      _ = S + |s| * ∫ z : ℝ, |z| ∂gaussianReal 0 1 := by
          rw [integral_add (integrable_const S) (hint_abs.const_mul |s|), integral_const,
            probReal_univ, one_smul, integral_const_mul]
  rw [Real.norm_eq_abs, mokgParam]
  exact (abs_sub _ _).trans (add_le_add hbd_int hbd_base)

private lemma cmokgExpOf_diag_le_scoreExp (m : Fin 2) {a v : Fin 2 → ℝ} (hv : ∀ i, 0 ≤ v i)
    (x : witDomain) :
    cmokgExpOf errRho (diagMeanFun a) (diagCovFun v) witNoiseScale witCost x m ≤
      scoreExp m (a, v) := by
  rw [cmokgExpOf_def, scoreExp]
  have hfun : cmokgOf (diagMeanFun a) (diagCovFun v) witNoiseScale witCost x m =
      fun lam ↦ (witCost m)⁻¹ *
        mokgParam m a (v m * witPhi m x / Real.sqrt (v m * witPhi m x ^ 2 + 1)) lam :=
    funext fun lam ↦ by rw [cmokgOf_def, mokgOf_diag m (hv m)]
  refine integral_mono ?_ ?_ fun lam ↦ cmokgOf_diag_le_scoreRand m (hv m) x lam
  · rw [hfun]; exact (integrable_mokgParam_errRho m _ _).const_mul _
  · exact (integrable_mokgParam_errRho m _ _).const_mul _

private lemma cmokgExpOf_diag_peak_eq_scoreExp (m : Fin 2) {a v : Fin 2 → ℝ} (hv : 0 ≤ v m) :
    cmokgExpOf errRho (diagMeanFun a) (diagCovFun v) witNoiseScale witCost (witPeak m) m =
      scoreExp m (a, v) := by
  rw [cmokgExpOf_def, scoreExp]
  exact integral_congr_ae (ae_of_all _ fun lam ↦ cmokgOf_diag_peak_eq_scoreRand m hv lam)

private def stepParams (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (m : Fin 2) (y : ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (Function.update p.1 m (p.1 m + (p.2 m / (p.2 m + 1)) * (y - p.1 m)),
    Function.update p.2 m (p.2 m / (p.2 m + 1)))

private lemma measurable_stepParams :
    Measurable fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Fin 2 × ℝ ↦ stepParams q.1 q.2.1 q.2.2 := by
  let Q := ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Fin 2 × ℝ
  have hm : Measurable fun q : Q ↦ q.2.1 := measurable_fst.comp measurable_snd
  have hy : Measurable fun q : Q ↦ q.2.2 := measurable_snd.comp measurable_snd
  have ha : ∀ i : Fin 2, Measurable fun q : Q ↦ q.1.1 i :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hv : ∀ i : Fin 2, Measurable fun q : Q ↦ q.1.2 i :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) (Measurable.of_eval fun i ↦ ?_)
  · change Measurable fun q : Q ↦ (stepParams q.1 q.2.1 q.2.2).1 i
    have heq : (fun q : Q ↦ (stepParams q.1 q.2.1 q.2.2).1 i) =
        fun q ↦ if q.2.1 = i then
          q.1.1 i + (q.1.2 i / (q.1.2 i + 1)) * (q.2.2 - q.1.1 i)
        else q.1.1 i := by
      ext q; by_cases h : q.2.1 = i
      · subst h; simp [stepParams]
      · simp [stepParams, Function.update_of_ne (Ne.symm h), h]
    rw [heq]
    exact Measurable.ite (hm (MeasurableSet.singleton i))
      ((ha i).add (((hv i).div ((hv i).add measurable_const)).mul (hy.sub (ha i)))) (ha i)
  · change Measurable fun q : Q ↦ (stepParams q.1 q.2.1 q.2.2).2 i
    have heq : (fun q : Q ↦ (stepParams q.1 q.2.1 q.2.2).2 i) =
        fun q ↦ if q.2.1 = i then q.1.2 i / (q.1.2 i + 1) else q.1.2 i := by
      ext q; by_cases h : q.2.1 = i
      · subst h; simp [stepParams]
      · simp [stepParams, Function.update_of_ne (Ne.symm h), h]
    rw [heq]
    exact Measurable.ite (hm (MeasurableSet.singleton i))
      ((hv i).div ((hv i).add measurable_const)) (hv i)

private def chooseMRand (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (lam : EuclideanSpace ℝ (Fin 2)) : Fin 2 :=
  if scoreRand 1 p lam ≤ scoreRand 0 p lam then 0 else 1

private def chooseMExp (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 :=
  if scoreExp 1 p ≤ scoreExp 0 p then 0 else 1

private def stateRand : ∀ n : ℕ, Hist 2 n → (Fin 2 → ℝ) × (Fin 2 → ℝ)
  | 0, _ => (fun _ ↦ 0, fun _ ↦ 1)
  | n + 1, (h, y) => stepParams (stateRand n h) (chooseMRand (stateRand n h) (histInit h n)) y

private def stateExp : ∀ n : ℕ, Hist 2 n → (Fin 2 → ℝ) × (Fin 2 → ℝ)
  | 0, _ => (fun _ ↦ 0, fun _ ↦ 1)
  | n + 1, (h, y) => stepParams (stateExp n h) (chooseMExp (stateExp n h)) y

/-- Exact measurable objective-selection policy for C-MOKG with random scalarizations. -/
def witMRuleRand (n : ℕ) (h : Hist 2 n) : Fin 2 :=
  chooseMRand (stateRand n h) (histInit h n)

/-- Exact measurable design-point policy for C-MOKG with random scalarizations. -/
def witXRuleRand (n : ℕ) (h : Hist 2 n) : witDomain :=
  if witMRuleRand n h = 0 then witZero else witOne

/-- Exact measurable objective-selection policy for C-MOKG with expectation over scalarizations. -/
def witMRuleExp (n : ℕ) (h : Hist 2 n) : Fin 2 :=
  chooseMExp (stateExp n h)

/-- Exact measurable design-point policy for C-MOKG with expectation over scalarizations. -/
def witXRuleExp (n : ℕ) (h : Hist 2 n) : witDomain :=
  if witMRuleExp n h = 0 then witZero else witOne

theorem witXRuleRand_def (n : ℕ) (h : Hist 2 n) :
    witXRuleRand n h = if witMRuleRand n h = 0 then witZero else witOne := by rfl

theorem witXRuleExp_def (n : ℕ) (h : Hist 2 n) :
    witXRuleExp n h = if witMRuleExp n h = 0 then witZero else witOne := by rfl

private lemma measurable_chooseMRand :
    Measurable fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × EuclideanSpace ℝ (Fin 2) ↦
      chooseMRand q.1 q.2 :=
  Measurable.ite (measurableSet_le (stronglyMeasurable_scoreRand 1).measurable
    (stronglyMeasurable_scoreRand 0).measurable) measurable_const measurable_const

private lemma measurable_chooseMExp : Measurable chooseMExp :=
  Measurable.ite (measurableSet_le (measurable_scoreExp 1) (measurable_scoreExp 0))
    measurable_const measurable_const

private lemma measurable_stateRand : ∀ n : ℕ, Measurable (stateRand n)
  | 0 => measurable_const
  | n + 1 => by
      have hp : Measurable fun q : Hist 2 n × ℝ ↦ stateRand n q.1 :=
        (measurable_stateRand n).comp measurable_fst
      have hlam : Measurable fun q : Hist 2 n × ℝ ↦ histInit q.1 n :=
        (measurable_pi_apply n).comp ((measurable_histInit n).comp measurable_fst)
      exact measurable_stepParams.comp
        (hp.prodMk ((measurable_chooseMRand.comp (hp.prodMk hlam)).prodMk measurable_snd))

private lemma measurable_stateExp : ∀ n : ℕ, Measurable (stateExp n)
  | 0 => measurable_const
  | n + 1 => by
      have hp : Measurable fun q : Hist 2 n × ℝ ↦ stateExp n q.1 :=
        (measurable_stateExp n).comp measurable_fst
      exact measurable_stepParams.comp
        (hp.prodMk ((measurable_chooseMExp.comp hp).prodMk measurable_snd))

theorem measurable_witMRuleRand (n : ℕ) : Measurable (witMRuleRand n) :=
  measurable_chooseMRand.comp
    ((measurable_stateRand n).prodMk ((measurable_pi_apply n).comp (measurable_histInit n)))

theorem measurable_witXRuleRand (n : ℕ) : Measurable (witXRuleRand n) :=
  Measurable.ite ((measurable_witMRuleRand n) (MeasurableSet.singleton 0))
    measurable_const measurable_const

theorem measurable_witMRuleExp (n : ℕ) : Measurable (witMRuleExp n) :=
  measurable_chooseMExp.comp (measurable_stateExp n)

theorem measurable_witXRuleExp (n : ℕ) : Measurable (witXRuleExp n) :=
  Measurable.ite ((measurable_witMRuleExp n) (MeasurableSet.singleton 0))
    measurable_const measurable_const

private lemma post_state_inv_step {xRule : ∀ n, Hist 2 n → witDomain}
    {mRule : ∀ n, Hist 2 n → Fin 2} (hx : ∀ n h, xRule n h = witPeak (mRule n h))
    {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hv : ∀ i, 0 ≤ p.2 i) (n : ℕ) (h : Hist 2 n) (y : ℝ)
    (hmean : postMean 0 witCov witNoiseScale xRule mRule n h = diagMeanFun p.1)
    (hcov : postCov witCov witNoiseScale xRule mRule n h = diagCovFun p.2) :
    let q := stepParams p (mRule n h) y
    (∀ i, 0 ≤ q.2 i) ∧
      postMean 0 witCov witNoiseScale xRule mRule (n + 1) (h, y) = diagMeanFun q.1 ∧
      postCov witCov witNoiseScale xRule mRule (n + 1) (h, y) = diagCovFun q.2 := by
  dsimp only
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · by_cases hi : i = mRule n h
    · subst i; simp only [stepParams, Function.update_self]
      have hvm := hv (mRule n h); positivity
    · simp only [stepParams, Function.update_of_ne hi]; exact hv i
  · rw [postMean_succ, hmean, hcov, hx, witNoiseScale_apply, one_pow, gpStepMean_diag,
      witPhi_peak, one_pow, mul_one, mul_one]; rfl
  · rw [postCov_succ, hcov, hx, witNoiseScale_apply, one_pow, gpStepCov_diag _ (hv _),
      witPhi_peak, one_pow, mul_one]; rfl

private lemma post_stateRand_inv :
    ∀ (n : ℕ) (h : Hist 2 n),
      let p := stateRand n h
      (∀ i, 0 ≤ p.2 i) ∧
        postMean 0 witCov witNoiseScale witXRuleRand witMRuleRand n h = diagMeanFun p.1 ∧
        postCov witCov witNoiseScale witXRuleRand witMRuleRand n h = diagCovFun p.2
  | 0, _ => by simp [postMean_zero, postCov_zero, stateRand, diagMeanFun_zero, diagCovFun_one]
  | n + 1, (h, y) => by
      obtain ⟨hv, hm, hc⟩ := post_stateRand_inv n h
      exact post_state_inv_step (fun _ _ ↦ rfl) hv n h y hm hc

private lemma post_stateExp_inv :
    ∀ (n : ℕ) (h : Hist 2 n),
      let p := stateExp n h
      (∀ i, 0 ≤ p.2 i) ∧
        postMean 0 witCov witNoiseScale witXRuleExp witMRuleExp n h = diagMeanFun p.1 ∧
        postCov witCov witNoiseScale witXRuleExp witMRuleExp n h = diagCovFun p.2
  | 0, _ => by simp [postMean_zero, postCov_zero, stateExp, diagMeanFun_zero, diagCovFun_one]
  | n + 1, (h, y) => by
      obtain ⟨hv, hm, hc⟩ := post_stateExp_inv n h
      exact post_state_inv_step (fun _ _ ↦ rfl) hv n h y hm hc

/-! ### 4. Quasi-SUR Certificates and Joint Intended-Domain Non-Vacuity Theorems -/

/-- Exact supremum attainment of the random-scalarization policy `(witXRuleRand, witMRuleRand)`
at every stage `n` and every sample point `ω`. -/
theorem supCmokgAt_witRand_eq (n : ℕ) (ω : witΩ) :
    supCmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq witXRuleRand witMRuleRand
        n ω (witLamSeq n ω) =
      cmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq witXRuleRand witMRuleRand
        n ω
        (witXRuleRand n (histVal witGP witLamSeq witEpsSeq witXRuleRand witMRuleRand n ω))
        (witMRuleRand n (histVal witGP witLamSeq witEpsSeq witXRuleRand witMRuleRand n ω))
        (witLamSeq n ω) := by
  set h := histVal witGP witLamSeq witEpsSeq witXRuleRand witMRuleRand n ω
  set p := stateRand n h
  set lam := witLamSeq n ω
  obtain ⟨hv, hmean, hcov⟩ := post_stateRand_inv n h
  have hinit : histInit h n = lam := by simp [h, histInit_histVal, lam]
  have hchosen : cmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq witXRuleRand
      witMRuleRand n ω (witXRuleRand n h) (witMRuleRand n h) lam =
      max (scoreRand 0 p lam) (scoreRand 1 p lam) := by
    rw [cmokgAt_def, hmean, hcov, show witXRuleRand n h = witPeak (witMRuleRand n h) from rfl,
      cmokgOf_diag_peak_eq_scoreRand _ (hv _), witMRuleRand, hinit, chooseMRand]
    split_ifs with hle
    · exact (max_eq_left hle).symm
    · exact (max_eq_right (le_of_not_ge hle)).symm
  have hle_all : ∀ q : witDomain × Fin 2,
      cmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq witXRuleRand witMRuleRand
        n ω q.1 q.2 lam ≤ max (scoreRand 0 p lam) (scoreRand 1 p lam) := fun ⟨x, m⟩ ↦ by
    rw [cmokgAt_def, hmean, hcov]
    fin_cases m
    · exact (cmokgOf_diag_le_scoreRand 0 (hv 0) x lam).trans (le_max_left _ _)
    · exact (cmokgOf_diag_le_scoreRand 1 (hv 1) x lam).trans (le_max_right _ _)
  have hbdd : BddAbove (Set.range fun q : witDomain × Fin 2 ↦
      cmokgAt witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq witXRuleRand witMRuleRand
        n ω q.1 q.2 lam) :=
    ⟨max (scoreRand 0 p lam) (scoreRand 1 p lam), by rintro _ ⟨q, rfl⟩; exact hle_all q⟩
  rw [supCmokgAt_def]
  exact le_antisymm (by rw [hchosen]; exact ciSup_le hle_all)
    (le_ciSup hbdd (witXRuleRand n h, witMRuleRand n h))

/-- The explicit measurable policy `(witXRuleRand, witMRuleRand)` satisfies `IsQuasiSurRandom`
under `witP` with tolerance schedule `witEta`. -/
theorem isQuasiSurRandom_witRand :
    IsQuasiSurRandom witP witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
      witXRuleRand witMRuleRand witEta := by
  rw [isQuasiSurRandom_iff]
  exact ⟨witEta_nonneg, tendsto_witEta, fun n ↦ ae_of_all _ fun ω ↦ by
    rw [supCmokgAt_witRand_eq n ω]; linarith [witEta_pos n]⟩

/-- Exact supremum attainment of the expectation-over-scalarizations policy
`(witXRuleExp, witMRuleExp)` at every stage `n` and every sample point `ω`. -/
theorem supCmokgExpAt_witExp_eq (n : ℕ) (ω : witΩ) :
    supCmokgExpAt errRho witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
        witXRuleExp witMRuleExp n ω =
      cmokgExpAt errRho witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
        witXRuleExp witMRuleExp n ω
        (witXRuleExp n (histVal witGP witLamSeq witEpsSeq witXRuleExp witMRuleExp n ω))
        (witMRuleExp n (histVal witGP witLamSeq witEpsSeq witXRuleExp witMRuleExp n ω)) := by
  set h := histVal witGP witLamSeq witEpsSeq witXRuleExp witMRuleExp n ω
  set p := stateExp n h
  obtain ⟨hv, hmean, hcov⟩ := post_stateExp_inv n h
  have hchosen : cmokgExpAt errRho witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
      witXRuleExp witMRuleExp n ω (witXRuleExp n h) (witMRuleExp n h) =
      max (scoreExp 0 p) (scoreExp 1 p) := by
    rw [cmokgExpAt_def, hmean, hcov, show witXRuleExp n h = witPeak (witMRuleExp n h) from rfl,
      cmokgExpOf_diag_peak_eq_scoreExp _ (hv _), witMRuleExp, chooseMExp]
    split_ifs with hle
    · exact (max_eq_left hle).symm
    · exact (max_eq_right (le_of_not_ge hle)).symm
  have hle_all : ∀ q : witDomain × Fin 2,
      cmokgExpAt errRho witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
        witXRuleExp witMRuleExp n ω q.1 q.2 ≤ max (scoreExp 0 p) (scoreExp 1 p) := fun ⟨x, m⟩ ↦ by
    rw [cmokgExpAt_def, hmean, hcov]
    fin_cases m
    · exact (cmokgExpOf_diag_le_scoreExp 0 hv x).trans (le_max_left _ _)
    · exact (cmokgExpOf_diag_le_scoreExp 1 hv x).trans (le_max_right _ _)
  have hbdd : BddAbove (Set.range fun q : witDomain × Fin 2 ↦
      cmokgExpAt errRho witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
        witXRuleExp witMRuleExp n ω q.1 q.2) :=
    ⟨max (scoreExp 0 p) (scoreExp 1 p), by rintro _ ⟨q, rfl⟩; exact hle_all q⟩
  rw [supCmokgExpAt_def]
  exact le_antisymm (by rw [hchosen]; exact ciSup_le hle_all)
    (le_ciSup hbdd (witXRuleExp n h, witMRuleExp n h))

/-- The explicit measurable policy `(witXRuleExp, witMRuleExp)` satisfies `IsQuasiSurExpectation`
under `witP` and `errRho` with tolerance schedule `witEta`. -/
theorem isQuasiSurExpectation_witExp :
    IsQuasiSurExpectation witP errRho witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
      witXRuleExp witMRuleExp witEta := by
  rw [isQuasiSurExpectation_iff]
  exact ⟨witEta_nonneg, tendsto_witEta, fun n ↦ ae_of_all _ fun ω ↦ by
    rw [supCmokgExpAt_witExp_eq n ω]; linarith [witEta_pos n]⟩

/-- **Joint intended-domain non-vacuity certificate (random scalarizations)**: the concrete
two-objective GP model on `[0, 1]` with competing squared-exponential basis functions and
heterogeneous costs `c = [1, 10]` jointly satisfies every standing, GP, preference-measure,
noise-independence, measurability, and `IsQuasiSurRandom` hypothesis of the paper's convergence
and consistency theorems. -/
theorem witModel_joint_random_hypotheses :
    IsProbabilityMeasure witP ∧
    IsProbabilityMeasure errRho ∧
    (∀ᵐ lam ∂errRho, lam ∈ Optimization.stdSimplex (Fin 2)) ∧
    (∀ lam ∈ Optimization.stdSimplex (Fin 2), ∀ r > 0,
      0 < errRho (Metric.ball lam r ∩ Optimization.stdSimplex (Fin 2))) ∧
    Continuous (0 : witDomain → EuclideanSpace ℝ (Fin 2)) ∧
    (Continuous fun p : witDomain × witDomain ↦ witCov p.1 p.2) ∧
    IsMultiCovarianceKernel witCov ∧
    (∀ m, 0 < witNoiseScale m) ∧
    (∀ m, 0 < witCost m) ∧
    witCost 0 ≠ witCost 1 ∧
    witPhi0 witOne < witPhi0 witZero ∧
    witPhi1 witZero < witPhi1 witOne ∧
    Measurable witGP ∧
    IsMeanCovMultiGaussianProcess (fun x ω ↦ witGP ω x) 0 witCov witP ∧
    (∀ k, Measurable (witLamSeq k)) ∧
    (∀ k, HasLaw (witLamSeq k) errRho witP) ∧
    iIndepFun witLamSeq witP ∧
    (∀ k, ∀ᵐ ω ∂witP, witLamSeq k ω ∈ Optimization.stdSimplex (Fin 2)) ∧
    IndepFun witGP (fun ω k ↦ witLamSeq k ω) witP ∧
    (∀ k, Measurable (witEpsSeq k)) ∧
    (∀ k m, HasLaw (fun ω ↦ witEpsSeq k ω m)
      (gaussianReal 0 ((witNoiseScale m) ^ 2).toNNReal) witP) ∧
    (∀ n, Measurable (witXRuleRand n)) ∧
    (∀ n, Measurable (witMRuleRand n)) ∧
    (∀ n, IndepFun
      (fun ω ↦ (histVal witGP witLamSeq witEpsSeq witXRuleRand witMRuleRand n ω, witGP ω))
      (witEpsSeq n) witP) ∧
    IsQuasiSurRandom witP witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
      witXRuleRand witMRuleRand witEta :=
  ⟨witP_isProbabilityMeasure, errRho_isProbabilityMeasure, errRho_ae_mem_stdSimplex,
    errRho_ball_inter_stdSimplex_pos, continuous_const, continuous_witCov,
    witCov_isMultiCovarianceKernel, witNoiseScale_pos, witCost_pos, witCost_zero_ne_one,
    witPhi0_one_lt_zero, witPhi1_zero_lt_one, measurable_witGP,
    witGP_isMeanCovMultiGaussianProcess, measurable_witLamSeq, hasLaw_witLamSeq,
    iIndepFun_witLamSeq, witLamSeq_ae_mem_stdSimplex, witGP_indepFun_witLamSeq,
    measurable_witEpsSeq, hasLaw_witEpsSeq, measurable_witXRuleRand, measurable_witMRuleRand,
    indepFun_histVal_witGP_witEpsSeq measurable_witXRuleRand measurable_witMRuleRand,
    isQuasiSurRandom_witRand⟩

/-- **Joint intended-domain non-vacuity certificate (expectation over scalarizations)**: the same
concrete two-objective GP model with heterogeneous costs `c = [1, 10]` jointly satisfies every
standing, GP, preference-measure, noise-independence, measurability, and `IsQuasiSurExpectation`
hypothesis of the paper's convergence and consistency theorems. -/
theorem witModel_joint_expectation_hypotheses :
    IsProbabilityMeasure witP ∧
    IsProbabilityMeasure errRho ∧
    (∀ᵐ lam ∂errRho, lam ∈ Optimization.stdSimplex (Fin 2)) ∧
    (∀ lam ∈ Optimization.stdSimplex (Fin 2), ∀ r > 0,
      0 < errRho (Metric.ball lam r ∩ Optimization.stdSimplex (Fin 2))) ∧
    Continuous (0 : witDomain → EuclideanSpace ℝ (Fin 2)) ∧
    (Continuous fun p : witDomain × witDomain ↦ witCov p.1 p.2) ∧
    IsMultiCovarianceKernel witCov ∧
    (∀ m, 0 < witNoiseScale m) ∧
    (∀ m, 0 < witCost m) ∧
    witCost 0 ≠ witCost 1 ∧
    witPhi0 witOne < witPhi0 witZero ∧
    witPhi1 witZero < witPhi1 witOne ∧
    Measurable witGP ∧
    IsMeanCovMultiGaussianProcess (fun x ω ↦ witGP ω x) 0 witCov witP ∧
    (∀ k, Measurable (witLamSeq k)) ∧
    (∀ k, HasLaw (witLamSeq k) errRho witP) ∧
    iIndepFun witLamSeq witP ∧
    (∀ k, ∀ᵐ ω ∂witP, witLamSeq k ω ∈ Optimization.stdSimplex (Fin 2)) ∧
    IndepFun witGP (fun ω k ↦ witLamSeq k ω) witP ∧
    (∀ k, Measurable (witEpsSeq k)) ∧
    (∀ k m, HasLaw (fun ω ↦ witEpsSeq k ω m)
      (gaussianReal 0 ((witNoiseScale m) ^ 2).toNNReal) witP) ∧
    (∀ n, Measurable (witXRuleExp n)) ∧
    (∀ n, Measurable (witMRuleExp n)) ∧
    (∀ n, IndepFun
      (fun ω ↦ (histVal witGP witLamSeq witEpsSeq witXRuleExp witMRuleExp n ω, witGP ω))
      (witEpsSeq n) witP) ∧
    IsQuasiSurExpectation witP errRho witGP 0 witCov witNoiseScale witCost witLamSeq witEpsSeq
      witXRuleExp witMRuleExp witEta :=
  ⟨witP_isProbabilityMeasure, errRho_isProbabilityMeasure, errRho_ae_mem_stdSimplex,
    errRho_ball_inter_stdSimplex_pos, continuous_const, continuous_witCov,
    witCov_isMultiCovarianceKernel, witNoiseScale_pos, witCost_pos, witCost_zero_ne_one,
    witPhi0_one_lt_zero, witPhi1_zero_lt_one, measurable_witGP,
    witGP_isMeanCovMultiGaussianProcess, measurable_witLamSeq, hasLaw_witLamSeq,
    iIndepFun_witLamSeq, witLamSeq_ae_mem_stdSimplex, witGP_indepFun_witLamSeq,
    measurable_witEpsSeq, hasLaw_witEpsSeq, measurable_witXRuleExp, measurable_witMRuleExp,
    indepFun_histVal_witGP_witEpsSeq measurable_witXRuleExp measurable_witMRuleExp,
    isQuasiSurExpectation_witExp⟩

end Papers.arxiv_2302_01310
